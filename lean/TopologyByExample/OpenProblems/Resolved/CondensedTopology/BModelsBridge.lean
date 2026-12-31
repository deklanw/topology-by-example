/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsBoxes
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsReflection
public import TopologyByExample.Forcing.Principles.Coding
import TopologyByExample.Forcing.Sequence.Append
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# From the box reflection sentence to a topological obstruction

A point of Baire space is represented by the set of codes of its prefixes.
In a compact box, open sets are read from prefixes that respect the bounds.
Requiring the lengths of the surviving prefixes to grow ensures that a single
point hitting all of the tests actually belongs to the compact box.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

open MillerBridge UniverseCode Set Topology TopologicalSpace PiNat
open TopologyByExample.OpenProblems.Resolved.CompactBaireTests

private abbrev graph := nat.graph nat

private def word (x : ℕ → ℕ) (n : ℕ) := restrict (graph x) (zfNat n)

private theorem word_func (x : ℕ → ℕ) (n : ℕ) :
    ZFSet.IsFunc (zfNat n) ZFSet.omega (word x n) :=
  isFunc_restrict_of_subset (nat.isFunc_graph nat x)
    (isOrdinal_omega.isTransitive _ (zfNat_mem_omega n))

private theorem word_mem (x : ℕ → ℕ) (n : ℕ) : word x n ∈ strings :=
  mem_finSeqs.mpr ⟨_, zfNat_mem_omega n, word_func x n⟩

private theorem exists_word {s : ZFSet.{0}} (hs : s ∈ strings) : ∃ x n, word x n = s := by
  classical
  obtain ⟨l, hl, hf⟩ := mem_finSeqs.mp hs
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hl
  let x (i : ℕ) := if h : i < n then nat.decode ⟨_, apply_mem_codomain hf
    (zfNat_mem_iff.mpr h)⟩ else 0
  refine ⟨x, n, isFunc_ext (word_func _ _) hf fun a ha ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp (isOrdinal_omega.isTransitive _ (zfNat_mem_omega n) ha)
  have h := nat.isFunc_graph nat x
  rw [word, apply_restrict (isFunction_of_isFunc h)
    (by rw [dom_eq_of_isFunc h]; exact zfNat_mem_omega i) ha]
  change apply (nat.graph nat x) (nat.enc i) = _
  rw [nat.apply_graph, show x i = _ from dite_eq_left (zfNat_mem_iff.mp ha)]
  exact nat.enc_decode _

variable {x y : ℕ → ℕ} {n l : ℕ} {s p c : ZFSet.{0}}

private theorem word_iff : word x n ⊆ graph y ↔ y ∈ cylinder x n := by
  constructor
  · intro h i hi
    exact (nat.pair_mem_graph nat).mp (h (pair_mem_restrict.mpr
      ⟨(nat.pair_mem_graph nat).mpr rfl, zfNat_mem_iff.mpr hi⟩))
  intro h z hz
  obtain ⟨hxy, i, hi, a, rfl⟩ := mem_restrict.mp hz
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp (isOrdinal_omega.isTransitive _ (zfNat_mem_omega n) hi)
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp
    (ZFSet.pair_mem_prod.mp ((nat.isFunc_graph nat x).1 hxy)).2
  exact (nat.pair_mem_graph nat).mpr
    ((h k (zfNat_mem_iff.mp hi)).trans ((nat.pair_mem_graph nat).mp hxy))

private theorem word_le (h : word x n ⊆ graph y) (hn : n ≤ l) : word x n ⊆ word y l := by
  intro z hz
  obtain ⟨-, i, hi, a, rfl⟩ := mem_restrict.mp hz
  exact pair_mem_restrict.mpr ⟨h hz, (zfNat_subset_iff.mpr hn) hi⟩

private def cone (s : ZFSet.{0}) : Set (ℕ → ℕ) := {x | s ⊆ graph x}

private theorem cone_word (x : ℕ → ℕ) (n : ℕ) : cone (word x n) = cylinder x n :=
  Set.ext fun _ ↦ word_iff

private theorem cone_open (hs : s ∈ strings) : IsOpen (cone s) := by
  obtain ⟨x, n, rfl⟩ := exists_word hs
  rw [cone_word]
  exact isOpen_cylinder _ _ _

private theorem cone_nonempty (hs : s ∈ strings) : (cone s).Nonempty := by
  obtain ⟨x, n, rfl⟩ := exists_word hs
  exact ⟨x, word_iff.mpr (self_mem_cylinder _ _)⟩

private theorem cone_basis {V : Set (ℕ → ℕ)} (h : IsOpen V) (hx : x ∈ V) :
    ∃ n, cone (word x n) ⊆ V := by
  obtain ⟨_, ⟨_, n, rfl⟩, hn, hv⟩ := (isTopologicalBasis_cylinders fun _ ↦ ℕ
    ).exists_subset_of_mem_open hx h
  exact ⟨n, by rwa [cone_word, mem_cylinder_iff_eq.mp hn]⟩

private theorem cone_refine {V : Set (ℕ → ℕ)} (hs : s ∈ strings) (hx : x ∈ cone s)
    (h : IsOpen V) (hv : x ∈ V) (l : ℕ) :
    ∃ n ≥ l, s ⊆ word x n ∧ cone (word x n) ⊆ V := by
  obtain ⟨y, k, rfl⟩ := exists_word hs
  obtain ⟨n, hn⟩ := cone_basis h hv
  refine ⟨max l (max k n), le_max_left _ _, word_le hx (by omega), ?_⟩
  rw [cone_word] at hn ⊢
  exact (cylinder_anti x (by omega)).trans hn

private def trace (c : ZFSet.{0}) (x : ℕ → ℕ) : Set ℕ :=
  {i | ∃ t ∈ strings, ZFSet.pair t (nat.enc i) ∈ c ∧ t ⊆ graph x}

private def family (c : ZFSet.{0}) (A : Set (ℕ → ℕ)) := R.subsetCode (trace c '' A)

private theorem trace_iff {i : ZFSet.{0}} (hiω : i ∈ ZFSet.omega) :
    i ∈ R.enc (trace c x) ↔ ∃ t ∈ strings, ZFSet.pair t i ∈ c ∧ t ⊆ graph x := by
  constructor
  · intro h
    obtain ⟨k, ⟨t, ht, hk, htx⟩, rfl⟩ := nat.mem_subsetCode.mp h
    exact ⟨t, ht, hk, htx⟩
  rintro ⟨t, ht, hi, htx⟩
  obtain ⟨k, rfl⟩ := (nat.mem_iff i).mp hiω
  exact nat.enc_mem.mpr ⟨t, ht, hi, htx⟩

private theorem marks_iff (hc : IsInjection strings ZFSet.omega c) (hs : s ∈ strings) :
    Marks c (R.enc (trace c x)) s ↔ s ⊆ graph x := by
  constructor
  · rintro ⟨i, hi, hsi, hb⟩
    obtain ⟨t, ht, hti, htx⟩ := (trace_iff hi).mp hb
    have h := isFunction_of_isFunc hc.1
    exact (hc.apply_inj hs ht ((apply_eq_of_mem h hsi).trans
      (apply_eq_of_mem h hti).symm)) ▸ htx
  intro h
  have hp := pair_apply_mem (isFunction_of_isFunc hc.1) ((dom_eq_of_isFunc hc.1).symm ▸ hs)
  exact ⟨_, apply_mem_codomain hc.1 hs, hp,
    (trace_iff (apply_mem_codomain hc.1 hs)).mpr ⟨s, hs, hp, h⟩⟩

private theorem trace_coherent (hc : IsInjection strings ZFSet.omega c) (x : ℕ → ℕ) :
    Coherent c (R.enc (trace c x)) := by
  intro t ht h u hu
  have htx := (marks_iff hc ht).mp h
  rw [marks_iff hc hu]
  refine ⟨fun hux ↦ ?_, fun h _ hz ↦ htx (h hz)⟩
  obtain ⟨a, m, rfl⟩ := exists_word ht
  obtain ⟨b, n, rfl⟩ := exists_word hu
  rcases le_total m n with hmn | hnm
  · have he : word b n = word x n :=
      finSeqs_eq_of_subset_dom_eq (word_mem _ _) (word_mem _ _) (word_le hux le_rfl)
        (by rw [dom_eq_of_isFunc (word_func _ _), dom_eq_of_isFunc (word_func _ _)])
    exact Or.inl (he.symm ▸ word_le htx hmn)
  have he : word a m = word x m :=
    finSeqs_eq_of_subset_dom_eq (word_mem _ _) (word_mem _ _) (word_le htx le_rfl)
      (by rw [dom_eq_of_isFunc (word_func _ _), dom_eq_of_isFunc (word_func _ _)])
  exact Or.inr (he.symm ▸ word_le hux hnm)

private theorem cone_closed (hs : s ∈ strings) : IsClosed (cone s) := by
  obtain ⟨x, n, rfl⟩ := exists_word hs
  rw [cone_word, cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_singleton

variable {A : Set (ℕ → ℕ)}

private theorem family_large (hc : IsInjection strings ZFSet.omega c)
    (ha : EverywhereNonmeagre A) : Large U c (family c A) := by
  refine ⟨R.subsetCode_subset _, ?_, fun s hs _ D _ hd ↦ ?_⟩
  · intro B hB
    obtain ⟨_, ⟨x, _, rfl⟩, rfl⟩ := R.mem_subsetCode.mp hB
    exact trace_coherent hc x
  let O (n : ℕ) := (cone s)ᶜ ∪ {x | ∃ i ∈ ZFSet.omega, ZFSet.pair (nat.enc n) i ∈ D ∧
    i ∈ R.enc (trace c x)}
  have hO (n : ℕ) : O n ∈ residual (ℕ → ℕ) := by
    apply residual_of_dense_open
    · apply (cone_closed hs).isOpen_compl.union
      apply isOpen_iff_forall_mem_open.mpr
      rintro x ⟨i, hi, hD, hb⟩
      obtain ⟨t, ht, hti, htx⟩ := (trace_iff hi).mp hb
      exact ⟨cone t, fun y hy ↦ ⟨i, hi, hD, (trace_iff hi).mpr ⟨t, ht, hti, hy⟩⟩,
        cone_open ht, htx⟩
    rw [dense_iff_inter_open]
    rintro V hv ⟨x, hx⟩
    by_cases hxs : x ∈ cone s
    · obtain ⟨l, -, hsl, hlv⟩ := cone_refine hs hxs hv hx 0
      obtain ⟨i, hi, ⟨t, ht, hti, -, -, hlt⟩, hD⟩ :=
        hd _ (nat.mem n) _ (word_mem x l)
      obtain ⟨y, hy⟩ := cone_nonempty ht
      exact ⟨y, hlv (fun _ h ↦ hy (hlt hsl (fits_empty _) h)),
        Or.inr ⟨i, hi, hD, (trace_iff hi).mpr ⟨t, ht, hti, hy⟩⟩⟩
    exact ⟨x, hx, Or.inl hxs⟩
  by_contra! h
  apply ha (cone s) (cone_open hs) (cone_nonempty hs)
  apply Filter.mem_of_superset (countable_iInter_mem.mpr hO)
  intro x hx hxs
  exact h _ (R.enc_mem.mpr (mem_image_of_mem _ hxs.1))
    (nat.all_iff.mpr fun n ↦ (mem_iInter.mp hx n).resolve_left (fun he ↦ he hxs.2))

private def bound (g : ℕ → ℕ) (i : ℕ) := (Finset.range (i + 1)).sup g

private theorem fits_word (g : ℕ → ℕ) :
    Fits (graph g) (word x n) ↔ ∀ i < n, x i ≤ bound g i := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, hji, b, hb, hjb, hab⟩ :=
      h _ (nat.mem i) _ (nat.mem (x i))
        (pair_mem_restrict.mpr ⟨(nat.pair_mem_graph nat).mpr rfl, zfNat_mem_iff.mpr hi⟩)
        _ (nat.mem (g i)) ((nat.pair_mem_graph nat).mpr rfl)
    obtain ⟨k, rfl⟩ := (nat.mem_iff _).mp hj
    obtain ⟨v, rfl⟩ := (nat.mem_iff _).mp hb
    obtain rfl := (nat.pair_mem_graph nat).mp hjb
    exact (zfNat_subset_iff.mp hab).trans
      (Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le (zfNat_subset_iff.mp hji))))
  intro h i hi a ha hia _ _ _
  obtain ⟨k, rfl⟩ := (nat.mem_iff _).mp hi
  obtain ⟨v, rfl⟩ := (nat.mem_iff _).mp ha
  obtain ⟨hg, hk⟩ := pair_mem_restrict.mp hia
  obtain rfl := (nat.pair_mem_graph nat).mp hg
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.range (k + 1))
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩ g
  exact ⟨_, nat.mem j, zfNat_subset_iff.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    _, nat.mem (g j), (nat.pair_mem_graph nat).mpr rfl,
    zfNat_subset_iff.mpr ((h k (zfNat_mem_iff.mp hk)).trans_eq he)⟩

private theorem box_cone {g : ℕ → ℕ} (hs : s ∈ strings) (hf : Fits (graph g) s) :
    ∃ x : Iic (bound g), x.val ∈ cone s := by
  obtain ⟨x, n, rfl⟩ := exists_word hs
  refine ⟨⟨fun i ↦ if i < n then x i else 0, fun i ↦ ?_⟩, word_iff.mpr fun i hi ↦ ite_eq_left hi⟩
  dsimp
  split
  · exact (fits_word g).mp hf _ ‹_›
  exact Nat.zero_le _

private theorem reflect_family (hc : IsInjection strings ZFSet.omega c) (g : ℕ → ℕ)
    (h : Catches U c (graph g) (family c A)) :
    EverywhereNonmeagre ((Subtype.val : Iic (bound g) → ℕ → ℕ) ⁻¹' A) := by
  classical
  rintro V hv ⟨x, hx⟩ hm
  have : CompactSpace (Iic (bound g)) := isCompact_iff_compactSpace.mp
    (isCompact_pi_infinite fun n ↦ (finite_Iic (bound g n)).isCompact)
  obtain ⟨W, hw, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hv
  obtain ⟨l, hl⟩ := cone_basis hw (show x.val ∈ W from hx)
  let s := word x.val l
  have hs : s ∈ strings := word_mem _ _
  have hfit : Fits (graph g) s := (fits_word _).mpr fun i _ ↦ x.property i
  obtain ⟨T, ht, htG, htD⟩ := (mem_residual (X := Iic (bound g))).mp hm
  obtain ⟨E, he, rfl⟩ := htG.eq_iInter_nat
  let Rn (n : ℕ) (i : ZFSet.{0}) := ∃ y : Iic (bound g), ∃ k > n,
    ZFSet.pair (word y.val k) i ∈ c ∧ s ⊆ word y.val k ∧ Subtype.val ⁻¹' cone (word y.val k) ⊆ E n
  let D := ZFSet.pairSep (fun j i ↦ ∃ n : ℕ, nat.enc n = j ∧ Rn n i)
    ZFSet.omega ZFSet.omega
  have hd : Tests c (graph g) s D := by
    refine nat.all_iff.mpr ?_
    intro n p hp
    obtain ⟨q, hq, hsq, hfq, hpq⟩ : ∃ q ∈ strings, s ⊆ q ∧ Fits (graph g) q ∧
        (s ⊆ p → Fits (graph g) p → p ⊆ q) := by
      by_cases h : s ⊆ p ∧ Fits (graph g) p
      · exact ⟨p, hp, h.1, h.2, fun _ _ _ hz ↦ hz⟩
      exact ⟨s, hs, fun _ hz ↦ hz, hfit, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
    obtain ⟨y, hy, hye⟩ := (htD.mono (iInter_subset E n)).inter_open_nonempty
      (Subtype.val ⁻¹' cone q) ((cone_open hq).preimage continuous_subtypeVal) (box_cone hq hfq)
    obtain ⟨Y, hyO, hyE⟩ := IsInducing.subtypeVal.isOpen_iff.mp (he n)
    rw [← hyE] at hye
    obtain ⟨k, hk, hqk, hyk⟩ := cone_refine hq hy hyO hye (n + 1)
    have hsk : s ⊆ word y.val k := fun _ hz ↦ hqk (hsq hz)
    have hk' := word_mem y.val k
    have hi := apply_mem_codomain hc.1 hk'
    have hki := pair_apply_mem (isFunction_of_isFunc hc.1) ((dom_eq_of_isFunc hc.1).symm ▸ hk')
    refine ⟨_, hi, ⟨_, hk', hki, hsk, (fits_word g).mpr fun i _ ↦ y.property i,
      fun h1 h2 _ hz ↦ hqk (hpq h1 h2 hz)⟩, pair_mem_pairSep.mpr ⟨nat.mem _, hi,
        n, rfl, y, k, hk, hki, hsk, ?_⟩⟩
    rw [← hyE]
    exact preimage_mono hyk
  obtain ⟨B, hB, hb⟩ := h _ hs hfit _ (mem_univ D) hd
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := R.mem_subsetCode.mp hB
  have hz' (n : ℕ) : ∃ y : Iic (bound g), ∃ k > n, z ∈ cone (word y.val k) ∧
      s ⊆ word y.val k ∧ Subtype.val ⁻¹' cone (word y.val k) ⊆ E n := by
    obtain ⟨i, hi, hid, hbi⟩ := hb _ (nat.mem n)
    obtain ⟨-, -, m, hmn, y, k, hk, hki, hsk, hE⟩ := pair_mem_pairSep.mp hid
    obtain rfl := nat.inj hmn
    exact ⟨y, k, hk, (marks_iff hc (word_mem _ _)).mp ⟨i, hi, hki, hbi⟩, hsk, hE⟩
  have hzb : z ∈ Iic (bound g) := by
    intro i
    obtain ⟨y, k, hk, hy, -⟩ := hz' i
    exact (word_iff.mp hy i hk).trans_le (y.property i)
  have hze : (⟨z, hzb⟩ : Iic (bound g)) ∈ ⋂ n, E n := by
    refine mem_iInter.mpr fun n ↦ ?_
    obtain ⟨y, k, -, hy, -, hE⟩ := hz' n
    exact hE hy
  obtain ⟨y, k, -, hy, hsy, -⟩ := hz' 0
  exact ht hze ⟨hz, hl (fun _ h ↦ hy (hsy h))⟩

/-- The reflection sentence in the universe implies simultaneous reflection on Baire space. -/
theorem ReflectionIn.boxReflection (h : ReflectionIn U) : BoxReflection := by
  intro A ha hb
  obtain ⟨c, -, hc, h⟩ := h
  obtain ⟨m, hm, h1, h2⟩ := h _ (mem_univ _) _ (mem_univ _) (family_large hc ha)
    (family_large hc hb)
  obtain ⟨g, rfl⟩ := ((nat.maps nat).mem_iff m).mp
    ((mem_funsIn (mem_univ _) (mem_univ _)).mpr (mem_omegaFunsIn.mp hm))
  exact ⟨bound g, reflect_family hc g h1, reflect_family hc g h2⟩

/-- The negative answer to TBE-OP-11795 conditional on the coded reflection sentence. -/
theorem ReflectionIn.not_polish (h : ReflectionIn U) :
    ¬ OpenProblems.CondensedTopology.CompactHausdorffBaireNotPolishBaire :=
  not_polish_of_boxReflection h.boxReflection

end TopologyByExample.Forcing.CompactBaireBoxes
