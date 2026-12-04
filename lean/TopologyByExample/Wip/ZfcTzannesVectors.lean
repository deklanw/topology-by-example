/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Basic
public import TopologyByExample.Theorems.ConnectednessExtremes
public import TopologyByExample.Theorems.DispersionPoint
public import TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# Finite vectors with ultrafilter boundary

An ordinary point is a finitely supported natural-valued vector. Neighbourhoods of a vector
fix its coordinates off a large set. Near the boundary point indexed by `k`, coordinate `k`
is large and exceeds every other coordinate outside a large set.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UltrafilterVectors

/-- Ordinary vectors and their boundary points indexed by coordinates. -/
inductive Space
  | vec (x : ℕ →₀ ℕ)
  | pole (k : ℕ)
  deriving Countable

open Space

instance : Nontrivial Space := ⟨pole 0, pole 1, by simp⟩

/-- A free ultrafilter on the coordinates. -/
abbrev F := hyperfilter ℕ

/-- Coordinate neighbourhood of an ordinary point. -/
def box (x : ℕ →₀ ℕ) (s : Set ℕ) : Set Space := {p | match p with
  | vec y => ∀ i ∉ s, y i = x i
  | pole _ => False}

/-- Dominating-coordinate neighbourhood of a boundary point. -/
def tip (k : ℕ) (s : Set ℕ) (n : ℕ) : Set Space := {p | match p with
  | vec y => n < y k ∧ ∀ i ∉ s, i ≠ k → y i < y k
  | pole j => j = k}

/-- The basic neighbourhood family, at either kind of point. -/
def base (x : Space) (s : Set ℕ) (n : ℕ) : Set Space :=
  match x with
  | vec y => box y s
  | pole k => tip k s n

private theorem base_self (x : Space) (s : Set ℕ) (n : ℕ) : x ∈ base x s n := by
  cases x with
  | vec y => exact fun _ _ ↦ rfl
  | pole k => rfl

private theorem base_mono (x : Space) {s t : Set ℕ} (h : s ⊆ t) {n m : ℕ} (hm : n ≤ m) :
    base x s m ⊆ base x t n := by
  intro y hy
  cases x <;> cases y
  · exact fun i hi ↦ hy i (fun his ↦ hi (h his))
  · exact hy
  · exact ⟨hm.trans_lt hy.1, fun i hi ↦ hy.2 i (fun his ↦ hi (h his))⟩
  · exact hy

instance : TopologicalSpace Space where
  IsOpen U := ∀ x ∈ U, ∃ s ∈ F, ∃ n, base x s n ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨univ, univ_mem, 0, subset_univ _⟩
  isOpen_inter _ _ ha hb := by
    intro x hx
    obtain ⟨s, hs, n, hn⟩ := ha x hx.1
    obtain ⟨t, ht, m, hm⟩ := hb x hx.2
    exact ⟨s ∩ t, inter_mem hs ht, max n m, fun y hy ↦
      ⟨hn (base_mono x inter_subset_left (le_max_left n m) hy),
       hm (base_mono x inter_subset_right (le_max_right n m) hy)⟩⟩
  isOpen_sUnion _ h := by
    rintro x ⟨U, hU, hx⟩
    obtain ⟨s, hs, n, hn⟩ := h U hU x hx
    exact ⟨s, hs, n, hn.trans (subset_sUnion_of_mem hU)⟩

private theorem compl_singleton_mem (i : ℕ) : ({i}ᶜ : Set ℕ) ∈ F :=
  hyperfilter_le_cofinite (finite_singleton i).compl_mem_cofinite

private theorem open_box (x : ℕ →₀ ℕ) {s : Set ℕ} (hs : s ∈ F) : IsOpen (box x s) := by
  rintro (y | j) hy
  · refine ⟨s, hs, 0, ?_⟩
    rintro (z | i) hz
    · exact fun k hk ↦ (hz k hk).trans (hy k hk)
    · exact hz
  · exact hy.elim

private theorem open_tip (k : ℕ) {s : Set ℕ} (hs : s ∈ F) (n : ℕ) : IsOpen (tip k s n) := by
  rintro (y | j) hy
  · refine ⟨s ∩ {k}ᶜ, inter_mem hs (compl_singleton_mem k), 0, ?_⟩
    rintro (z | i) hz
    · have he : z k = y k := hz k (by simp)
      change n < z k ∧ _
      rw [he]
      exact ⟨hy.1, fun i hi hik ↦ (hz i (fun h ↦ hi h.1)).trans_lt (hy.2 i hi hik)⟩
    · exact hz.elim
  · change j = k at hy
    subst j
    exact ⟨s, hs, n, Subset.rfl⟩

private theorem base_nhds (x : Space) {s : Set ℕ} (hs : s ∈ F) (n : ℕ) :
    base x s n ∈ 𝓝 x := by
  cases x with
  | vec y => exact (open_box y hs).mem_nhds (base_self (vec y) s n)
  | pole k => exact (open_tip k hs n).mem_nhds (base_self (pole k) s n)

private theorem box_tip_disjoint (x : ℕ →₀ ℕ) (k : ℕ) :
    Disjoint (box x {k}ᶜ) (tip k univ (x k)) := by
  rw [Set.disjoint_left]
  rintro (y | i) hy ht
  · exact (hy k (by simp)).not_gt ht.1
  · exact hy

instance : T2Space Space := by
  apply t2Space_iff_disjoint_nhds.mpr
  rintro (x | k) (y | j) hxy
  · have hne : x ≠ y := fun e ↦ hxy (e ▸ rfl)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hne (Finsupp.ext h)
    apply Filter.disjoint_iff.mpr ⟨_, base_nhds (vec x) (compl_singleton_mem i) 0, _,
      base_nhds (vec y) (compl_singleton_mem i) 0, ?_⟩
    rw [Set.disjoint_left]
    rintro (z | j) hx hy
    · exact hi ((hx i (by simp)).symm.trans (hy i (by simp)))
    · exact hx
  · exact Filter.disjoint_iff.mpr ⟨_, base_nhds (vec x) (compl_singleton_mem j) 0, _,
      base_nhds (pole j) univ_mem (x j), box_tip_disjoint x j⟩
  · exact (Filter.disjoint_iff.mpr ⟨_, base_nhds (vec y) (compl_singleton_mem k) 0, _,
      base_nhds (pole k) univ_mem (y k), box_tip_disjoint y k⟩).symm
  · have hkj : k ≠ j := fun e ↦ hxy (e ▸ rfl)
    have h := inter_mem (compl_singleton_mem k) (compl_singleton_mem j)
    apply Filter.disjoint_iff.mpr ⟨_, base_nhds (pole k) h 0, _, base_nhds (pole j) h 0, ?_⟩
    rw [Set.disjoint_left]
    rintro (z | l) ha hb
    · exact (ha.2 j (by simp) hkj.symm).not_gt (hb.2 k (by simp) hkj)
    · exact hkj (ha.symm.trans hb)

/-- Precise boundary of a basic vector neighbourhood. -/
private theorem pole_mem_closure_box (x : ℕ →₀ ℕ) (s : Set ℕ) (k : ℕ) :
    pole k ∈ closure (box x s) ↔ k ∈ s := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨z, hz, hbox⟩ := mem_closure_iff.mp h _ (open_tip k univ_mem (x k)) rfl
    cases z with
    | vec y => exact (hbox k hk).not_gt hz.1
    | pole j => exact hbox
  · intro hk
    rw [mem_closure_iff]
    intro U hU hUk
    obtain ⟨t, _, n, h⟩ := hU _ hUk
    obtain ⟨m, hm⟩ := x.finite_range.bddAbove
    let y := x.update k (max n m + 1)
    have hy : y k = max n m + 1 := by simp [y, Finsupp.update_apply]
    refine ⟨vec y, h ?_, ?_⟩
    · change n < y k ∧ _
      rw [hy]
      refine ⟨Nat.lt_succ_of_le (le_max_left _ _), fun i _ hik ↦ ?_⟩
      simpa [y, Finsupp.update_apply, hik] using
        (Nat.lt_succ_of_le ((hm (mem_range_self i)).trans (le_max_right n m)))
    · intro i hi
      have hik : i ≠ k := fun e ↦ hi (e ▸ hk)
      simp [y, Finsupp.update_apply, hik]


private theorem vec_mem_closure_box {x y : ℕ →₀ ℕ} {s : Set ℕ}
    (h : vec y ∈ closure (box x s)) : vec y ∈ box x s := by
  intro i hi
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp h _ (open_box y (compl_singleton_mem i))
    (base_self (vec y) _ 0)
  cases z with
  | vec v => exact (hz i (by simp)).symm.trans (hz' i hi)
  | pole k => exact hz.elim

private theorem exists_vec_mem {U : Set Space} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x, vec x ∈ U := by
  obtain ⟨x | k, hx⟩ := hne
  · exact ⟨x, hx⟩
  · obtain ⟨s, _, n, hs⟩ := hU (pole k) hx
    refine ⟨Finsupp.single k (n + 1), hs ?_⟩
    change n < (Finsupp.single k (n + 1)) k ∧ _
    refine ⟨by simp, fun i _ hik ↦ ?_⟩
    simp [hik.symm]

/-- Every nonempty open set accumulates at a large set of boundary points. -/
theorem large_boundary {U : Set Space} (hU : IsOpen U) (hne : U.Nonempty) :
    pole ⁻¹' closure U ∈ F := by
  obtain ⟨x, hx⟩ := exists_vec_mem hU hne
  obtain ⟨s, hs, n, hn⟩ := hU (vec x) hx
  exact mem_of_superset hs fun k hk ↦ closure_mono hn ((pole_mem_closure_box x s k).2 hk)

/-- Any open set containing a large set of boundary points is preconnected. -/
theorem isPreconnected_of_large {s : Set Space} (hs : IsOpen s) (hs' : pole ⁻¹' s ∈ F) :
    IsPreconnected s := by
  intro U V hU hV hcov hsu hsv
  have hu := large_boundary (hs.inter hU) hsu
  have hv := large_boundary (hs.inter hV) hsv
  obtain ⟨k, hks, hkU, hkV⟩ := Filter.nonempty_of_mem (inter_mem hs' (inter_mem hu hv))
  rcases hcov hks with hku | hkv
  · obtain ⟨z, hzU, hzs, hzV⟩ := mem_closure_iff.mp hkV U hU hku
    exact ⟨z, hzs, hzU, hzV⟩
  · obtain ⟨z, hzV, hzs, hzU⟩ := mem_closure_iff.mp hkU V hV hkv
    exact ⟨z, hzs, hzU, hzV⟩

instance : PreconnectedSpace Space :=
  ⟨isPreconnected_of_large isOpen_univ (by rw [preimage_univ]; exact univ_mem)⟩

/-- Nonempty open subsets always have intersecting closures. -/
theorem not_t25Space : ¬ T25Space Space := by
  intro h
  obtain ⟨u, hu, v, hv, hd⟩ := exists_nhds_disjoint_closure
    (x := pole 0) (y := pole 1) (by simp)
  obtain ⟨U, hUu, hU, h0⟩ := mem_nhds_iff.mp hu
  obtain ⟨V, hVv, hV, h1⟩ := mem_nhds_iff.mp hv
  obtain ⟨k, hkU, hkV⟩ := Filter.nonempty_of_mem
    (inter_mem (large_boundary hU ⟨_, h0⟩) (large_boundary hV ⟨_, h1⟩))
  exact hd.le_bot ⟨closure_mono hUu hkU, closure_mono hVv hkV⟩

/-- Removing any point leaves a preconnected nondegenerate subspace. -/
theorem not_hasDispersionPoint : ¬ HasDispersionPoint Space := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  have hpre : pole ⁻¹' ({p}ᶜ : Set Space) ∈ F := by
    cases p with
    | vec x =>
      have e : pole ⁻¹' ({vec x}ᶜ : Set Space) = univ := by ext; simp
      rw [e]
      exact univ_mem
    | pole k =>
      have e : pole ⁻¹' ({pole k}ᶜ : Set Space) = {k}ᶜ := by ext; simp
      rw [e]
      exact compl_singleton_mem k
  have hsub := hp _ Subset.rfl (isPreconnected_of_large isClosed_singleton.isOpen_compl hpre)
  obtain ⟨k, hk⟩ := Filter.nonempty_of_mem hpre
  obtain ⟨j, hj, hjk⟩ := Filter.nonempty_of_mem (inter_mem hpre (compl_singleton_mem k))
  exact hjk (Space.pole.inj (hsub hj hk))

/-- The boundary is closed. -/
theorem closed_poles : IsClosed (range pole) := by
  rw [← isOpen_compl_iff]
  rintro (x | k) hx
  · refine ⟨univ, univ_mem, 0, ?_⟩
    rintro y hy ⟨j, rfl⟩
    exact hy
  · exact (hx (mem_range_self k)).elim

/-- The boundary subspace is discrete. -/
theorem discrete_poles : IsDiscrete (range pole) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨tip k univ 0, open_tip k univ_mem 0, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, j, rfl⟩
    exact congrArg pole hz
  · rintro rfl
    exact ⟨rfl, mem_range_self k⟩

/-- Every nondegenerate preconnected set meets the boundary on an ultrafilter member. -/
theorem large_trace {C : Set Space} (hC : IsPreconnected C) (hne : ¬ C.Subsingleton) :
    pole ⁻¹' C ∈ F := by
  by_contra hsmall
  let s := (pole ⁻¹' C)ᶜ
  have hs : s ∈ F := Ultrafilter.compl_mem_iff_notMem.mpr hsmall
  have hex : ∃ x, vec x ∈ C := by
    by_contra! h
    apply hne
    apply hC.isDiscrete_iff_subsingleton.mp (discrete_poles.mono ?_)
    rintro (x | k) hx
    · exact (h x hx).elim
    · exact mem_range_self k
  obtain ⟨x, hx⟩ := hex
  have hinside (t : Set ℕ) (ht : t ∈ F) (hts : t ⊆ s) : C ⊆ box x t := by
    refine hC.subset_of_closure_inter_subset (open_box x ht) ⟨vec x, hx, base_self (vec x) t 0⟩ ?_
    rintro (y | k) ⟨hcl, hy⟩
    · exact vec_mem_closure_box hcl
    · exact (hts ((pole_mem_closure_box x t k).mp hcl) hy).elim
  apply hne
  suffices h : ∀ y ∈ C, y = vec x from fun y hy z hz ↦ (h y hy).trans (h z hz).symm
  rintro (y | k) hy
  · congr 1
    apply Finsupp.ext
    intro i
    exact hinside (s ∩ {i}ᶜ) (inter_mem hs (compl_singleton_mem i)) inter_subset_left hy
      i (by simp)
  · exact (hinside s hs Subset.rfl hy).elim

instance : BiconnectedSpace Space where
  partition_subsingleton s t hs ht hd _ := by
    by_contra! h
    obtain ⟨k, hks, hkt⟩ := Filter.nonempty_of_mem
      (inter_mem (large_trace hs h.1.not_subsingleton) (large_trace ht h.2.not_subsingleton))
    exact hd.le_bot ⟨hks, hkt⟩

instance : StronglyConnectedSpace Space := stronglyConnectedSpace_of_preconnectedSpace_of_countable

instance : CountablyMetacompactSpace Space := by
  obtain ⟨e, he⟩ := exists_surjective_nat Space
  apply countablyMetacompactSpace_of_countable_closed_cover (fun n ↦ {e n})
    (fun _ ↦ isClosed_singleton) _ (fun _ ↦ inferInstance)
  simpa only [iUnion_singleton_eq_range] using he.range_eq

end TopologyByExample.UltrafilterVectors
