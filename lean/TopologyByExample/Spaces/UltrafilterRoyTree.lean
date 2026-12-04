/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.RoyLattice
public import TopologyByExample.Spaces.KhalimskyLine
public import TopologyByExample.Theorems.ConnectednessExtremes
public import TopologyByExample.Theorems.CountableClosedMetacompactCover
public import Mathlib.Tactic.DeriveCountable

/-!
# An ultrafilter system of punctured Roy lattices

Each node has a copy of the punctured Roy lattice for each natural number. In every copy with
label `k`, one designated ordinary point is identified with the common boundary point `pole k`.
Neighbourhoods of the node contain a full Roy tail in an ultrafilter-large set of its copies.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UltrafilterRoyTree

open RoyLattice (Point)

/-- A chosen point on the lowest level. -/
def bottom : Point := ⟨(0, (RoyLattice.level_meets 0 (show (0:ℚ) < 1 by decide)).choose),
  (RoyLattice.level_meets 0 (show (0:ℚ) < 1 by decide)).choose_spec.1⟩

/-- The ordinary points of the tree. -/
inductive Node
  | root
  | child (parent : Node) (label : ℕ) (r : {r : Point // r ≠ bottom})
  deriving Countable

/-- The countable space, including the shared boundary. -/
inductive Space
  | node (v : Node)
  | pole (k : ℕ)
  deriving Countable

open Space

instance : Nontrivial Space := ⟨pole 0, pole 1, by simp⟩

/-- Inclusion of one ordinary Roy lattice. -/
def chart (v : Node) (k : ℕ) (r : Point) : Space := by
  classical
  exact if h : r = bottom then pole k else node (.child v k ⟨r, h⟩)

@[simp] theorem chart_bottom (v : Node) (k : ℕ) : chart v k bottom = pole k := by simp [chart]

private theorem chart_injective (v : Node) (k : ℕ) : Function.Injective (chart v k) := by
  intro r t h
  by_cases hr : r = bottom <;> by_cases ht : t = bottom <;> simp_all [chart]

/-- The free ultrafilter on labels. -/
abbrev F := hyperfilter ℕ

/-- Membership in a tail in the compactifying direction of a Roy lattice. -/
def Tail (r : Point) (n : ℕ) := 2*n+1 ≤ RoyLattice.idx r

private theorem tail_ne_bottom {r : Point} {n : ℕ} (h : Tail r n) : r ≠ bottom := by
  rintro rfl
  change 2*n+1 ≤ 0 at h
  omega

/-- The topology checks open traces in every lattice and tails at every node. -/
instance : TopologicalSpace Space where
  IsOpen U := (∀ v k, IsOpen (chart v k ⁻¹' U)) ∧
    ∀ v, node v ∈ U → ∃ s ∈ F, ∀ k ∈ s, ∃ n, ∀ r, Tail r n → chart v k r ∈ U
  isOpen_univ := ⟨fun _ _ ↦ isOpen_univ, fun _ _ ↦ ⟨univ, univ_mem,
    fun _ _ ↦ ⟨0, fun r _ ↦ mem_univ _⟩⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun v k ↦ (hU.1 v k).inter (hV.1 v k), fun v ⟨hu, hv⟩ ↦ ?_⟩
    obtain ⟨s, hs, hu⟩ := hU.2 v hu
    obtain ⟨t, ht, hv⟩ := hV.2 v hv
    refine ⟨s ∩ t, inter_mem hs ht, fun k ⟨hk, hk'⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu k hk
    obtain ⟨m, hm⟩ := hv k hk'
    exact ⟨max n m, fun r hr ↦ ⟨hn r (by unfold Tail at *; omega),
                                   hm r (by unfold Tail at *; omega)⟩⟩
  isOpen_sUnion t ht := by
    refine ⟨fun v k ↦ ?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (ht U hU).1 v k
    · rintro v ⟨U, hU, hv⟩
      obtain ⟨s, hs, h⟩ := (ht U hU).2 v hv
      refine ⟨s, hs, fun k hk ↦ ?_⟩
      obtain ⟨n, hn⟩ := h k hk
      exact ⟨n, fun r hr ↦ mem_sUnion_of_mem (hn r hr) hU⟩

/-- Every lattice inclusion is continuous. -/
theorem continuous_chart (v : Node) (k : ℕ) : Continuous (chart v k) :=
  continuous_def.mpr fun _ h ↦ h.1 v k

/-- An open half of a partition of an ordinary lattice containing a full tail occupies the
entire lattice, by connectedness of Roy's space. -/
private theorem clopen_of_tail {U : Set Point} (hU : IsClopen U) {n : ℕ}
    (h : ∀ r, Tail r n → r ∈ U) : U = univ := by
  let V : Set RoyLattice.Space := (RoyLattice.ordinary '' Uᶜ)
  have ho : IsOpen V := RoyLattice.isOpenEmbedding_ordinary.isOpenMap _ hU.isClosed.isOpen_compl
  have hc : IsClosed V := by
    rw [← isOpen_compl_iff]
    constructor
    · intro r hr
      have hru : r ∈ U := by
        by_contra hn
        exact hr ⟨r, hn, rfl⟩
      obtain ⟨⟨a,b⟩, hab, hh⟩ := (RoyLattice.hasBasis_point r).mem_iff.mp (hU.isOpen.mem_nhds hru)
      refine ⟨a,b,hab, ?_⟩
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
      exact hu (RoyLattice.isEmbedding_ordinary.injective he ▸ hh ht)
    · intro _
      refine ⟨n, ?_⟩
      rintro z hz ⟨r, hr, rfl⟩
      exact hr (h r (hz r rfl))
  rcases isClopen_iff.mp ⟨hc, ho⟩ with he | he
  · apply eq_univ_of_forall
    intro r
    by_contra hn
    have hv : RoyLattice.ordinary r ∈ V := ⟨r, hn, rfl⟩
    simp [he] at hv
  · have hv : RoyLattice.infinity ∈ V := he ▸ mem_univ _
    obtain ⟨r, _, hr⟩ := hv
    cases hr


/-- The open subspace containing all nodes and a prescribed subset of the boundary. -/
def active (A : Set ℕ) : Set Space := {z | ∀ k, z = pole k → k ∈ A}

private theorem chart_active (A : Set ℕ) (v : Node) (k : ℕ) :
    IsOpen (chart v k ⁻¹' active A) := by
  by_cases hk : k ∈ A
  · have h : chart v k ⁻¹' active A = univ := by
      ext r
      simp only [mem_preimage, mem_univ, iff_true]
      intro j he
      by_cases hr : r = bottom <;> simp_all [chart]
    rw [h]
    exact isOpen_univ
  · have h : chart v k ⁻¹' active A = {bottom}ᶜ := by
      ext r
      by_cases hr : r = bottom <;> simp [active, chart, hr, hk]
    rw [h]
    exact isClosed_singleton.isOpen_compl

private theorem finite_interpolation {P Y : Type*} [TopologicalSpace P] [TotallySeparatedSpace P]
    [TopologicalSpace Y] (m : P → Y) [Nonempty Y] {s : Set P} (hs : s.Finite) :
    ∃ f : P → Y, Continuous f ∧ ∀ x ∈ s, f x = m x := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.choice ‹Nonempty Y›, continuous_const, by simp⟩
  | @insert x s hxs hfin ih =>
    obtain ⟨f, hf, hm⟩ := ih
    have hh (y : s) : ∃ U : Set P, IsClopen U ∧ x ∈ U ∧ y.val ∉ U :=
      exists_isClopen_of_totally_separated fun he ↦ hxs (he ▸ y.property)
    choose U ho hx hy using hh
    let := hfin.fintype
    let T := ⋂ y : s, U y
    have ht : IsClopen T := isClopen_iInter_of_finite ho
    refine ⟨T.piecewise (fun _ ↦ m x) f,
      continuous_const.piecewise (by simp [ht.frontier_eq]) hf, ?_⟩
    intro y h
    rcases h with rfl | hy'
    · exact piecewise_eq_of_mem _ _ _ (mem_iInter.mpr hx)
    · have hyt : y ∉ T := fun h ↦ hy ⟨y, hy'⟩ (mem_iInter.mp h ⟨y,hy'⟩)
      rw [piecewise_eq_of_notMem _ _ _ hyt, hm y hy']

private def paintNode {Y : Type*} (m : Space → Y) (K : Set ℕ)
    (g : Node → ℕ → Point → Y) (b : Y → Y → Point → Y) : Node → Y := by
  classical
  exact fun
    | .root => m (node .root)
    | .child v k t => if k ∈ K then g v k t else b (paintNode m K g b v) (m (pole k)) t

private def paint {Y : Type*} (m : Space → Y) (K : Set ℕ)
    (g : Node → ℕ → Point → Y) (b : Y → Y → Point → Y) : Space → Y
  | node v => paintNode m K g b v
  | pole k => m (pole k)

private def lastLabel : Space → ℕ
  | node (.child _ k _) | pole k => k
  | node .root => 0

private theorem extension {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {A K : Set ℕ}
    (hK : Kᶜ ∈ F) (m : Space → Y) {D : Set Space} (hD : D.Finite) (hDK : lastLabel '' D ⊆ K)
    (b : Y → Y → Point → Y) (hb : ∀ a d, Continuous (b a d))
    (hbb : ∀ k ∈ A, k ∉ K → ∀ a, b a (m (pole k)) bottom = m (pole k))
    (hbt : ∀ a d, ∃ n, ∀ r, Tail r n → b a d r = a) :
    ∃ f : Space → Y, (∀ w ∈ D, f w = m w) ∧
      ∀ U : Set Y, IsOpen U → IsOpen (active A ∩ f ⁻¹' U) := by
  classical
  have hh (v : Node) (k : ℕ) := finite_interpolation (m ∘ chart v k)
    ((hD.insert (pole k)).preimage (chart_injective v k).injOn)
  choose g hg hm using hh
  let f := paint m K g b
  refine ⟨f, ?_, ?_⟩
  · rintro (v | k) hx
    · cases v with
      | root => rfl
      | child v k t =>
        have hk : k ∈ K := hDK (mem_image_of_mem lastLabel hx)
        have e : chart v k t = node (.child v k t) := by simp [chart, t.property]
        simpa [f, paint, paintNode, hk, Function.comp_apply, e] using
          hm v k t (Or.inr (e ▸ hx))
    · rfl
  · intro U hU
    constructor
    · intro v k
      let a := f (node v)
      let u : Point → Y := if k ∈ K then g v k else b a (m (pole k))
      have hu : Continuous u := by dsimp [u]; split <;> first | exact hg _ _ | exact hb _ _
      have h : chart v k ⁻¹' (active A ∩ f ⁻¹' U) = (chart v k ⁻¹' active A) ∩ u ⁻¹' U := by
        ext r
        simp only [preimage_inter, mem_inter_iff, mem_preimage, and_congr_right_iff]
        intro ha
        have ef : f (chart v k r) = u r := by
          by_cases hr : r = bottom
          · subst r
            rw [chart_bottom] at ha ⊢
            by_cases hk : k ∈ K
            · simpa [u, hk, f, paint] using
                (hm v k bottom (Or.inl (chart_bottom v k))).symm
            · simpa [u, hk, f, paint] using (hbb k (ha k rfl) hk a).symm
          · by_cases hk : k ∈ K <;> simp [u, f, paint, paintNode, a, chart, hr, hk]
        rw [ef]
      rw [h]
      exact (chart_active A _ _).inter (hU.preimage hu)
    · rintro v ⟨_, hv⟩
      refine ⟨Kᶜ, hK, fun k hk ↦ ?_⟩
      obtain ⟨n, hn⟩ := hbt (f (node v)) (m (pole k))
      refine ⟨n, fun r hr ↦ ?_⟩
      have hne := tail_ne_bottom hr
      have he : f (chart v k r) = f (node v) := by
        simpa [f, paint, paintNode, chart, hne, show k ∉ K from hk] using hn r hr
      exact ⟨by simp [active, chart, hne], show f (chart v k r) ∈ U by rwa [he]⟩

/-- Every sufficiently small collection of boundary points leaves all preconnected subsets
of its union with the nodes degenerate. -/
theorem large_trace {C : Set Space} (hC : IsPreconnected C) (hne : ¬ C.Subsingleton) :
    pole ⁻¹' C ∈ F := by
  classical
  by_contra hsmall
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hne
  let A := pole ⁻¹' C
  let D : Set Space := {x,y}
  have hD : D.Finite := (finite_singleton _).insert _
  let K := A ∪ lastLabel '' D
  have hK : Kᶜ ∈ F := by
    rw [show Kᶜ = Aᶜ ∩ (lastLabel '' D)ᶜ from compl_union _ _]
    exact inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hsmall)
      (hyperfilter_le_cofinite (hD.image lastLabel).compl_mem_cofinite)
  let m : Space → Bool := fun z ↦ decide (z = x)
  obtain ⟨f, hm, ho⟩ := extension (A := A) hK m hD subset_union_right
    (fun a _ _ ↦ a) (fun _ _ ↦ continuous_const)
    (fun _ ha hk ↦ (hk (Or.inl ha)).elim) (fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩)
  have hcov : C ⊆ active A := fun _ hz k he ↦ show pole k ∈ C by rwa [← he]
  let U := active A ∩ f ⁻¹' {true}
  let V := active A ∩ f ⁻¹' {false}
  have hx' : x ∈ U := ⟨hcov hx, by simp [hm x (by simp [D]), m]⟩
  have hy' : y ∈ V := ⟨hcov hy, by simp [hm y (by simp [D]), m, hxy.symm]⟩
  obtain ⟨z, _, hz1, hz2⟩ := hC U V (ho _ (isOpen_discrete _)) (ho _ (isOpen_discrete _))
    (fun z hz ↦ by cases h : f z <;> simp_all [U,V,hcov hz]) ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  exact Bool.noConfusion (hz1.2.symm.trans hz2.2)


private def ramp (a b : KhalimskyLine) (i : ℕ) : KhalimskyLine :=
  ⟨if b.toInt ≤ a.toInt then min a.toInt (max b.toInt (b.toInt - b.toInt % 2 + i))
    else max a.toInt (min b.toInt (b.toInt + b.toInt % 2 - i))⟩

private theorem ramp_zero (a b : KhalimskyLine) : ramp a b 0 = b := by
  apply KhalimskyLine.ext
  simp only [ramp, Nat.cast_zero, add_zero, sub_zero]
  split <;> omega

private theorem ramp_near (a b : KhalimskyLine) {i j : ℕ} (h : RoyLattice.Near i j) :
    ramp a b i ≤ ramp a b j := by
  rw [KhalimskyLine.le_def]
  rcases h with rfl | ⟨hi, hj, hij, hji⟩
  · exact Or.inl rfl
  · simp only [ramp]
    split <;> omega

private theorem continuous_ramp (a b : KhalimskyLine) :
    Continuous (fun r ↦ ramp a b (RoyLattice.idx r)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro r hr
  apply (RoyLattice.hasBasis_point r).mem_iff.mpr
  refine ⟨(RoyLattice.coord r - 1, RoyLattice.coord r + 1),
    ⟨by dsimp; linarith, by dsimp; linarith⟩,
    fun t ht ↦ Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU (ramp_near a b ht.1) hr⟩

private theorem ramp_eventually (a b : KhalimskyLine) :
    ∃ n, ∀ r, Tail r n → ramp a b (RoyLattice.idx r) = a := by
  refine ⟨(a.toInt - b.toInt).natAbs + 2, fun r hr ↦ ?_⟩
  apply KhalimskyLine.ext
  unfold Tail at hr
  simp only [ramp]
  split <;> omega

instance : T25Space Space := by
  classical
  apply t25Space_of_exists_nhds_disjoint_closure
  intro x y hxy
  let D : Set Space := {x,y}
  have hD : D.Finite := (finite_singleton _).insert _
  let m : Space → KhalimskyLine := fun z ↦ if z = x then ⟨0⟩ else ⟨8⟩
  let b := fun a d r ↦ ramp a d (RoyLattice.idx r)
  have hK : (lastLabel '' D)ᶜ ∈ F := hyperfilter_le_cofinite (hD.image _).compl_mem_cofinite
  obtain ⟨f, hm, ho⟩ := extension (A := univ) hK m hD Subset.rfl b continuous_ramp
    (fun _ _ _ a ↦ ramp_zero a _) ramp_eventually
  have hf : Continuous f := continuous_def.mpr fun U hU ↦ by
    have e : active univ = univ := by ext; simp [active]
    simpa only [e, univ_inter] using ho U hU
  have hx : f x = ⟨0⟩ := by simp [hm x (by simp [D]), m]
  have hy : f y = ⟨8⟩ := by simp [hm y (by simp [D]), m, hxy.symm]
  refine ⟨f ⁻¹' Ici ⟨0⟩, ((KhalimskyLine.isOpen_Ici _).preimage hf).mem_nhds
    (show (⟨0⟩ : KhalimskyLine) ≤ f x by rw [hx]),
    f ⁻¹' Ici ⟨8⟩, ((KhalimskyLine.isOpen_Ici _).preimage hf).mem_nhds
    (show (⟨8⟩ : KhalimskyLine) ≤ f y by rw [hy]), ?_⟩
  rw [Set.disjoint_left]
  intro z hz hz'
  have h₁ := KhalimskyLine.closure_Ici_subset ⟨0⟩ (hf.closure_preimage_subset _ hz)
  have h₂ := KhalimskyLine.closure_Ici_subset ⟨8⟩ (hf.closure_preimage_subset _ hz')
  change _ ≤ (f z).toInt ∧ (f z).toInt ≤ 0 + 2 at h₁
  change 8 - 2 ≤ (f z).toInt ∧ _ at h₂
  omega


private theorem exists_node_mem {U : Set Space} (hU : IsOpen U) (he : U.Nonempty) :
    ∃ v, node v ∈ U := by
  obtain ⟨v | k, h⟩ := he
  · exact ⟨v, h⟩
  · by_contra! hn
    apply RoyLattice.not_hasIsolatedPoint_point
    refine ⟨bottom, ?_⟩
    have e : chart .root k ⁻¹' U = {bottom} := by
      ext r
      by_cases hr : r = bottom
      · simp [hr, h]
      · simp [chart, hr, hn]
    exact e ▸ hU.1 .root k

private theorem large_half {S U V : Set Space} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : S ⊆ U ∪ V) (hn : ¬ (S ∩ (U ∩ V)).Nonempty)
    (v : Node) (hv : node v ∈ U)
    (hc : ∃ s ∈ F, ∀ k ∈ s, ∀ r, chart v k r ∈ S) : pole ⁻¹' U ∈ F := by
  obtain ⟨s, hs, h⟩ := hU.2 v hv
  obtain ⟨t, ht, ht'⟩ := hc
  refine mem_of_superset (inter_mem hs ht) fun k ⟨hk, hk'⟩ ↦ ?_
  have e : (chart v k ⁻¹' U)ᶜ = chart v k ⁻¹' V := by
    ext r
    specialize ht' k hk' r
    rcases hcov ht' with hu | hw
    · have hw' : chart v k r ∉ V := fun hw ↦ hn ⟨_, ht', hu, hw⟩
      simp [hu,hw']
    · have hu' : chart v k r ∉ U := fun hu ↦ hn ⟨_, ht', hu, hw⟩
      simp [hu',hw]
  have hc' : IsClosed (chart v k ⁻¹' U) := by
    rw [← isOpen_compl_iff, e]
    exact hV.1 v k
  obtain ⟨n, hn'⟩ := h k hk
  have eh := clopen_of_tail ⟨hc', hU.1 v k⟩ hn'
  have : bottom ∈ chart v k ⁻¹' U := eh ▸ mem_univ _
  simpa only [mem_preimage, chart_bottom] using this

private theorem connected_of_uncut {S : Set Space} (hs : IsOpen S)
    (hc : ∀ v, ∃ s ∈ F, ∀ k ∈ s, ∀ r, chart v k r ∈ S) : IsPreconnected S := by
  intro U V hU hV hcov hx hy
  by_contra hn
  obtain ⟨v, _, h₁⟩ := exists_node_mem (hs.inter hU) hx
  obtain ⟨w, _, h₂⟩ := exists_node_mem (hs.inter hV) hy
  have h₃ := large_half hU hV hcov hn v h₁ (hc v)
  have h₄ := large_half hV hU (union_comm _ _ ▸ hcov) (inter_comm V U ▸ hn) w h₂ (hc w)
  obtain ⟨s, hsf, hfull⟩ := hc .root
  obtain ⟨k, hk, hu, hv⟩ := Filter.nonempty_of_mem (inter_mem hsf (inter_mem h₃ h₄))
  exact hn ⟨pole k, by simpa using hfull k hk bottom, hu, hv⟩

instance : PreconnectedSpace Space :=
  ⟨connected_of_uncut isOpen_univ (fun _ ↦ ⟨univ, univ_mem, fun _ _ _ ↦ mem_univ _⟩)⟩

/-- Removing a single point leaves a preconnected space. -/
theorem isPreconnected_puncture (p : Space) : IsPreconnected ({p}ᶜ : Set Space) := by
  apply connected_of_uncut isClosed_singleton.isOpen_compl
  intro v
  refine ⟨{lastLabel p}ᶜ, hyperfilter_le_cofinite (finite_singleton _).compl_mem_cofinite,
    fun k hk r he ↦ hk ?_⟩
  change chart v k r = p at he
  have e : lastLabel (chart v k r) = k := by
    by_cases h : r = bottom <;> simp [chart, h, lastLabel]
  exact e.symm.trans (congrArg lastLabel he)

/-- There is no dispersion point. -/
theorem not_hasDispersionPoint : ¬ HasDispersionPoint Space := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  have hs := hp _ Subset.rfl (isPreconnected_puncture p)
  have ne (n : ℕ) (hn : n ≠ lastLabel p) : pole n ∈ ({p}ᶜ : Set Space) := by
    intro he
    exact hn (congrArg lastLabel (mem_singleton_iff.mp he))
  have h₁ := ne (lastLabel p + 1) (by omega)
  have h₂ := ne (lastLabel p + 2) (by omega)
  exact (by have := Space.pole.inj (hs h₁ h₂); omega)

/-- The boundary is closed. -/
theorem closed_poles : IsClosed (range pole) := by
  rw [← isOpen_compl_iff]
  have e : (range pole)ᶜ = active ∅ := by
    ext z
    cases z <;> simp [active]
  rw [e]
  exact ⟨chart_active _ , fun v _ ↦ ⟨univ, univ_mem, fun k _ ↦ ⟨0, fun r hr ↦ by
    simp [active, chart, tail_ne_bottom hr]⟩⟩⟩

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

/-- The countable Urysohn space fails regularity. -/
theorem not_regularSpace : ¬ RegularSpace Space := by
  intro h
  exact not_subsingleton (α := Space)
    subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace

end TopologyByExample.UltrafilterRoyTree
