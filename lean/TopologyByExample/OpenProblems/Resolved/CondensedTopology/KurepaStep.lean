/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.KurepaCore

/-!
# Simultaneous restrictions and extensions of compatible Kurepa families

The first step partitions the domains in a well-order of length at most κ.
This lets the simultaneous restriction lemma start at κ itself.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Cardinal Set

namespace TopologyByExample.OpenProblems.Resolved.Kurepa

variable {I X : Type} {κ μ : Cardinal.{0}} {C : Set (Set (Set X))}

/-- A bounded simultaneous restriction property. -/
def Restrict (κ μ : Cardinal.{0}) (X : Type) :=
  ∀ C : Set (Set (Set X)), Compatible κ C → ∀ A : Set X, #A ≤ μ →
    ∃ B, A ⊆ B ∧ #B ≤ μ ∧ Safe C B

/-- Extension on a safe domain of bounded cardinality. -/
def Enlarge (κ μ : Cardinal.{0}) (X : Type) :=
  ∀ C : Set (Set (Set X)), Compatible κ C → ∀ S : Set X, #S ≤ μ → Safe C S →
    ∃ F, Extends κ C S F

theorem Compatible.domain (hc : Compatible κ C) {F} (hf : F ∈ C) : Safe C (⋃₀ F) := by
  intro G hg y hy
  obtain ⟨x, hx, hxy⟩ := (hc.good hf).cover (y ∩ ⋃₀ F) inter_subset_right
    ((mk_le_mk_of_subset inter_subset_left).trans ((hc.good hg).small hy))
  have eq : y ∩ ⋃₀ F = y ∩ x := (inter_subset_inter_right _ (subset_sUnion_of_mem hx)).antisymm'
    (subset_inter inter_subset_left hxy)
  rw [eq]
  exact hc.safe hf hx hg hy

theorem restrictBase (h : ℵ₀ ≤ κ) : Restrict κ κ X := by
  intro C hc A ha
  obtain ⟨e⟩ := (le_def C κ.ord.ToType).mp (by rw [mk_toType, card_ord]; exact hc.card)
  let D (i : C) := ⋃₀ i.val
  let E (i : C) := {j : C | e j < e i}
  have short (i : C) : #(E i) < κ := by
    rw [← mk_image_eq e.injective]
    exact (mk_le_mk_of_subset (show e '' E i ⊆ Iio (e i) by
      rintro _ ⟨j, hj, rfl⟩; exact hj)).trans_lt (cardBefore _)
  choose z hz hz' using fun i : C ↦ (hc.good i.property).cover (A ∩ D i)
    inter_subset_right ((mk_le_mk_of_subset inter_subset_left).trans ha)
  let W (i : C) := z i \ ⋃ j : E i, D j.val
  have hw (i : C) : Safe C (W i) := hc.ring.diff (hc.safe i.property (hz i))
    (hc.ring.union (short i) fun j ↦ hc.domain j.val.property)
  let B := (A \ ⋃ i, D i) ∪ ⋃ i, W i
  refine ⟨B, ?_, cardPair h ((mk_le_mk_of_subset sdiff_subset).trans ha)
    (cardUnion h W hc.card fun i ↦
      (mk_le_mk_of_subset sdiff_subset).trans ((hc.good i.property).small (hz i))), ?_⟩
  · intro x hx
    by_cases hx' : x ∈ ⋃ i, D i
    · obtain ⟨i, hi, hmin⟩ := (InvImage.wf e wellFounded_lt).has_min
        {i | x ∈ D i} (mem_iUnion.mp hx')
      refine Or.inr (mem_iUnion.mpr ⟨i, hz' i ⟨hx, hi⟩, ?_⟩)
      intro hm
      obtain ⟨j, hj⟩ := mem_iUnion.mp hm
      exact hmin _ hj j.property
    exact Or.inl ⟨hx, hx'⟩
  · intro F hf y hy
    let i : C := ⟨F, hf⟩
    have he : #(insert i (E i) : Set C) < κ :=
      mk_insert_le.trans_lt (add_lt_of_lt h (short i) (one_lt_aleph0.trans_le h))
    have eq : y ∩ B = ⋃ j : (insert i (E i) : Set C), y ∩ W j.val := by
      refine Subset.antisymm ?_ (iUnion_subset fun j ↦
        inter_subset_inter_right _ ((subset_iUnion W j.val).trans subset_union_right))
      rintro x ⟨hyx, hx | hx⟩
      · exact (hx.2 (mem_iUnion.mpr ⟨i, mem_sUnion.mpr ⟨_, hy, hyx⟩⟩)).elim
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have hj' : j ∈ insert i (E i) := by
        rcases lt_trichotomy (e j) (e i) with hl | heq | hg
        · exact Or.inr hl
        · exact Or.inl (e.injective heq)
        exact (hj.2 (mem_iUnion.mpr ⟨⟨i, hg⟩, mem_sUnion.mpr ⟨_, hy, hyx⟩⟩)).elim
      exact mem_iUnion.mpr ⟨⟨j, hj'⟩, hyx, hj⟩
    rw [eq]
    exact (hc.good hf).union he fun j ↦ hw j.val hf hy

theorem enlargeBase (hp : κ ^< κ ≤ κ) (h : κ.IsRegular) : Enlarge κ κ X := by
  intro C hc S hs hs'
  let U (i : C) := (fun x ↦ x ∩ S) '' i.val
  let F := {S} ∪ ⋃ i, U i
  have hf : #F ≤ κ := cardPair h.aleph0_le
    (by rw [mk_singleton]; exact one_lt_aleph0.le.trans h.aleph0_le)
    (cardUnion h.aleph0_le _ hc.card fun i ↦ (hc.good i.property).thin _ hs)
  refine Extends.generate (F := F) hp h hc ?_ (fun _ _ ↦ mk_image_le.trans hf)
    ?_ ?_ (fun _ _ hfg _ ha _ ↦ ⟨S, hfg (Or.inl rfl), ha⟩) ?_
  · rintro x (rfl | hx)
    · exact hs
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact (mk_le_mk_of_subset inter_subset_right).trans hs
  · rintro x (rfl | hx)
    · exact Subset.rfl
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact inter_subset_right
  · rintro x (rfl | hx)
    · exact hs'
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact (hc.safe i.property hy).inter hs'
  · exact fun _ _ hfg H hh _ hy ↦
      hfg (Or.inr (mem_iUnion.mpr ⟨⟨H, hh⟩, _, hy, rfl⟩))

/-- A chain of small safe pieces covering a given set, with possible extra points. -/
theorem Restrict.chain {μ : Cardinal.{0}} (hr : Restrict κ μ X) (hμ : ℵ₀ ≤ μ)
    (hc : Compatible κ C) {A : Set X} (ha : #A ≤ Order.succ μ) :
    ∃ f : (Order.succ μ).ord.ToType → Set X, A ⊆ ⋃ i, f i ∧ Monotone f ∧
      ∀ i, #(f i) ≤ μ ∧ Safe C (f i) := by
  obtain ⟨e⟩ := (le_def A (Order.succ μ).ord.ToType).mp (by rw [mk_toType, card_ord]; exact ha)
  let D (i : (Order.succ μ).ord.ToType) := Subtype.val '' (e ⁻¹' {i})
  have small (i) : #(D i) ≤ μ :=
    mk_image_le.trans ((mk_preimage_of_injective _ _ e.injective).trans
      (by rw [mk_singleton]; exact one_lt_aleph0.le.trans hμ))
  let P (i) (B : Set X) := D i ⊆ B ∧ #B ≤ μ ∧ Safe C B
  have step i (g : Iio i → Set X) (hg : ∀ j, P j.val (g j))
      (_ : ∀ j k, j < k → g j ⊆ g k) : ∃ x, P i x ∧ ∀ j, g j ⊆ x := by
    obtain ⟨x, hx, hx'⟩ := hr C hc (D i ∪ ⋃ j, g j) (cardPair hμ (small i)
      (cardUnion hμ _ (Order.le_of_lt_succ (cardBefore i)) fun j ↦ (hg j).2.1))
    exact ⟨x, ⟨subset_union_left.trans hx, hx'⟩,
      fun j ↦ (subset_iUnion g j).trans (subset_union_right.trans hx)⟩
  obtain ⟨f, hf, ht⟩ := sequence P (· ⊆ ·) step
  refine ⟨f, ?_, monotone_iff_forall_lt.mpr ht, fun i ↦ (hf i).2⟩
  exact fun x hx ↦ mem_iUnion.mpr ⟨e ⟨x, hx⟩, (hf _).1 ⟨⟨x, hx⟩, rfl, rfl⟩⟩

theorem succCof {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (h : κ ≤ μ) :
    κ < Order.cof (Order.succ μ).ord.ToType := by
  rw [Ordinal.cof_toType, (isRegular_succ hμ).cof_ord]
  exact h.trans_lt (Order.lt_succ μ)

theorem Restrict.succ {μ : Cardinal.{0}} (hr : Restrict κ μ X) (hμ : ℵ₀ ≤ μ)
    (h : κ ≤ μ) : Restrict κ (Order.succ μ) X := by
  intro C hc A ha
  obtain ⟨f, hf, hm, hg⟩ := hr.chain hμ hc ha
  refine ⟨⋃ i, f i, hf, cardUnion (hμ.trans (Order.le_succ _)) _
    (by rw [mk_toType, card_ord]) (fun i ↦ (hg i).1.trans (Order.le_succ μ)), ?_⟩
  intro F hF y hy
  obtain ⟨i, hi⟩ := contains (A := y ∩ ⋃ i, f i) hm
    (((mk_le_mk_of_subset inter_subset_left).trans ((hc.good hF).small hy)).trans_lt
      (succCof hμ h)) inter_subset_right
  rw [show y ∩ ⋃ i, f i = y ∩ f i from Subset.antisymm
    (subset_inter inter_subset_left hi) (inter_subset_inter_right _ (subset_iUnion f i))]
  exact (hg i).2 hF hy

/-- Extension on an increasing pair of domains. -/
def Below (F G : Set (Set X)) := F ⊆ G ∧ ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ G → x ∩ y ∈ F

variable {F G H : Set (Set X)}

theorem Below.trans (h : Below F G) (h' : Below G H) : Below F H := by
  refine ⟨h.1.trans h'.1, ?_⟩
  intro x hx y hy
  simpa only [← inter_assoc, inter_self] using h.2 hx (h'.2 (h.1 hx) hy)

theorem Extends.below {S} (h : Extends κ C S F) (hg : G ∈ C) (hd : ⋃₀ G ⊆ S) :
    Below G F := by
  refine ⟨fun x hx ↦ ?_, fun _ hx _ hy ↦ h.safe hy hg hx⟩
  simpa only [inter_eq_left.mpr ((subset_sUnion_of_mem hx).trans hd)] using h.cuts hg hx

variable [LinearOrder I] {d : I → Set X} {f : I → Set (Set X)}

theorem weakBelow (hf : ∀ i, Extends κ C (d i) (f i))
    (ht : ∀ i j, i < j → Below (f i) (f j)) {i j} (hij : i ≤ j) : Below (f i) (f j) := by
  rcases hij.eq_or_lt with rfl | h
  · exact ⟨Subset.rfl, fun _ hx _ hy ↦ (hf i).inter hx hy⟩
  exact ht i j h

theorem Extends.longUnion (hc : Compatible κ C) (hi : κ < Order.cof I) (hd : Monotone d)
    (hf : ∀ i, Extends κ C (d i) (f i)) (ht : ∀ i j, i < j → Below (f i) (f j)) :
    Extends κ C (⋃ i, d i) (⋃ i, f i) := by
  have hm : Monotone f := fun _ _ h ↦ (weakBelow hf ht h).1
  have hdom : ⋃₀ (⋃ i, f i) = ⋃ i, d i := by
    ext x
    simp only [mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨y, ⟨i, hy⟩, hx⟩
      exact ⟨i, (hf i).sub hy hx⟩
    · rintro ⟨i, hx⟩
      rw [← (hf i).dom] at hx
      obtain ⟨y, hy, hx⟩ := mem_sUnion.mp hx
      exact ⟨y, ⟨i, hy⟩, hx⟩
  have hcov (A : Set X) (ha : A ⊆ ⋃ i, d i) (ha' : #A ≤ κ) :
      ∃ i, ∃ y ∈ f i, A ⊆ y := by
    obtain ⟨i, hi'⟩ := contains hd (ha'.trans_lt hi) ha
    exact ⟨i, (hf i).cover A (hi'.trans_eq (hf i).dom.symm) ha'⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hdom, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨j, hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨max i j, (hf _).diff (hm (le_max_left _ _) hx)
      (hm (le_max_right _ _) hy)⟩
  · intro A ha ha'
    obtain ⟨i, h⟩ := contains hm (ha'.trans hi) ha
    exact mem_iUnion.mpr ⟨i, (hf i).unions h ha'⟩
  · intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    exact (hf i).small hx
  · intro A ha
    obtain ⟨i, y, hy, hy'⟩ := hcov (A ∩ ⋃ i, d i) inter_subset_right
      ((mk_le_mk_of_subset inter_subset_left).trans ha)
    refine (mk_le_mk_of_subset ?_).trans ((hf i).thin _ ha)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    refine ⟨y ∩ x, (weakBelow hf ht (le_max_left i j)).2 hy
      (hm (le_max_right i j) hx), ?_⟩
    ext z
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦
      ⟨⟨hy' ⟨h.2, mem_iUnion.mpr ⟨j, (hf j).sub hx h.1⟩⟩, h.1⟩, h.2⟩⟩
  · rw [hdom]
    intro A ha ha'
    obtain ⟨i, y, hy, hy'⟩ := hcov _ ha ha'
    exact ⟨y, mem_iUnion.mpr ⟨i, hy⟩, hy'⟩
  · intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    exact (hf i).safe hx
  · intro G hg y hy
    obtain ⟨i, hi'⟩ := contains hd (A := y ∩ ⋃ j, d j)
      (((mk_le_mk_of_subset inter_subset_left).trans
        ((hc.good hg).small hy)).trans_lt hi) inter_subset_right
    rw [show y ∩ ⋃ j, d j = y ∩ d i from Subset.antisymm
      (subset_inter inter_subset_left hi') (inter_subset_inter_right _ (subset_iUnion d i))]
    exact mem_iUnion.mpr ⟨i, (hf i).cuts hg hy⟩

private theorem merge (h : ℵ₀ ≤ κ) (hc : Compatible κ C) {D : Set (Set (Set X))}
    (hd : #D ≤ κ) (he : ∀ F ∈ D, ∃ S, Extends κ C S F)
    (ht : ∀ F ∈ D, ∀ G ∈ D, Below F G ∨ Below G F) : Compatible κ (D ∪ C) := by
  refine ⟨cardPair h hd hc.card, ?_, ?_⟩
  · rintro F (hf | hf)
    · exact (he F hf).choose_spec.toGood
    exact hc.good hf
  · rintro F (hf | hf) x hx G (hg | hg) y hy
    · rcases ht F hf G hg with hfg | hgf
      · exact (he G hg).choose_spec.inter hy (hfg.1 hx)
      exact hgf.2 hy hx
    · exact (he F hf).choose_spec.safe hx hg hy
    · exact (he G hg).choose_spec.cross hf hy hx
    · exact hc.safe hf hx hg hy

/-- Retain only cofinally many earlier families, or their union at high cofinality. -/
private theorem constraints (h : ℵ₀ ≤ κ) (hc : Compatible κ C)
    (hd : Monotone d) (hf : ∀ i, Extends κ C (d i) (f i))
    (ht : ∀ i j, i < j → Below (f i) (f j)) {S} (hs : ∀ i, d i ⊆ S) :
    ∃ D, Compatible κ (D ∪ C) ∧ (∀ G ∈ D, ⋃₀ G ⊆ S) ∧ ∀ i, ∃ G ∈ D, Below (f i) G := by
  rcases le_or_gt (Order.cof I) κ with hi | hi
  · obtain ⟨A, ha, ha'⟩ := Order.exists_cof_eq I
    refine ⟨f '' A, merge h hc (mk_image_le.trans (ha'.le.trans hi)) ?_ ?_, ?_, ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      exact ⟨_, hf i⟩
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      exact (le_total i j).imp (weakBelow hf ht) (weakBelow hf ht)
    · rintro _ ⟨i, -, rfl⟩
      exact (hf i).dom.le.trans (hs i)
    · intro i
      obtain ⟨j, hj, hij⟩ := ha i
      exact ⟨_, mem_image_of_mem _ hj, weakBelow hf ht hij⟩
  · have he := Extends.longUnion hc hi hd hf ht
    refine ⟨{⋃ i, f i}, merge h hc (by rw [mk_singleton]; exact one_lt_aleph0.le.trans h)
      ?_ ?_, ?_, ?_⟩
    · rintro _ rfl
      exact ⟨_, he⟩
    · rintro _ rfl _ rfl
      exact Or.inl ⟨Subset.rfl, fun _ hx _ hy ↦ he.inter hx hy⟩
    · rintro _ rfl
      exact he.dom.le.trans (iUnion_subset hs)
    · intro i
      refine ⟨_, rfl, subset_iUnion f i, ?_⟩
      intro x hx y hy
      obtain ⟨j, hy⟩ := mem_iUnion.mp hy
      exact (weakBelow hf ht (le_max_left i j)).2 hx ((weakBelow hf ht (le_max_right i j)).1 hy)

theorem Enlarge.succ {μ : Cardinal.{0}} (he : Enlarge κ μ X) (hr : Restrict κ μ X)
    (h : ℵ₀ ≤ κ) (hμ : κ ≤ μ) : Enlarge κ (Order.succ μ) X := by
  intro C hc S hs hs'
  obtain ⟨a, ha, hm, hb⟩ := hr.chain (h.trans hμ) hc hs
  let d (i) := a i ∩ S
  have hd : Monotone d := fun _ _ hij ↦ inter_subset_inter_left _ (hm hij)
  let P (i) (F : Set (Set X)) := Extends κ C (d i) F
  have step i (g : Iio i → Set (Set X)) (hg : ∀ j, P j.val (g j))
      (ht : ∀ j k, j < k → Below (g j) (g k)) : ∃ F, P i F ∧ ∀ j, Below (g j) F := by
    obtain ⟨D, hD, hsub, hco⟩ := constraints (d := fun j : Iio i ↦ d j.val) h hc
      (fun _ _ hj ↦ hd hj) hg ht (S := d i) (fun j ↦ hd j.property.le)
    have hd' : Safe (D ∪ C) (d i) := by
      rintro G (hG | hG) y hy
      · rwa [inter_eq_left.mpr ((subset_sUnion_of_mem hy).trans (hsub G hG))]
      exact (hb i).2.inter hs' hG hy
    obtain ⟨F, hF⟩ := he _ hD _ ((mk_le_mk_of_subset inter_subset_left).trans (hb i).1) hd'
    refine ⟨F, ⟨hF.toGood, hF.dom, fun _ hx _ hG ↦ hF.safe hx (Or.inr hG),
      fun _ hG ↦ hF.cuts (Or.inr hG)⟩, ?_⟩
    intro j
    obtain ⟨G, hG, hj⟩ := hco j
    exact hj.trans (hF.below (Or.inl hG) (hsub G hG))
  obtain ⟨f, hf, ht⟩ := sequence P Below step
  have eq : ⋃ i, d i = S := by
    unfold d
    rw [← iUnion_inter, inter_eq_right.mpr ha]
  exact ⟨_, eq ▸ Extends.longUnion hc (succCof (h.trans hμ) hμ) hd hf ht⟩

section Limits

variable {J : Type} {v : J → Cardinal.{0}} {μ : Cardinal.{0}}

/-- A cover of a set of bounded size by pieces with prescribed sizes. -/
private theorem pieces (hμ : μ ≤ sum v) {A : Set X} (ha : #A ≤ μ) :
    ∃ f : J → Set X, A ⊆ ⋃ j, f j ∧ ∀ j, #(f j) ≤ v j := by
  obtain ⟨e⟩ := (le_def A (Σ j, (v j).out)).mp (ha.trans hμ)
  let U (j : J) := range (fun y : (v j).out ↦ (⟨j, y⟩ : Σ k, (v k).out))
  refine ⟨fun j ↦ Subtype.val '' (e ⁻¹' U j), ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨(e ⟨x, hx⟩).fst, ⟨x, hx⟩, ⟨(e ⟨x, hx⟩).snd, rfl⟩, rfl⟩
  · intro j
    exact mk_image_le.trans ((mk_preimage_of_injective _ _ e.injective).trans
      (mk_range_le.trans_eq (mk_out _)))

private theorem safePieces (hμ : μ ≤ sum v) (hr : ∀ j, Restrict κ (v j) X)
    (hc : Compatible κ C) {A : Set X} (ha : #A ≤ μ) :
    ∃ f : J → Set X, A ⊆ ⋃ j, f j ∧ ∀ j, #(f j) ≤ v j ∧ Safe C (f j) := by
  obtain ⟨g, hg, hg'⟩ := pieces hμ ha
  choose f hf hf' using fun j ↦ hr j _ hc _ (hg' j)
  exact ⟨f, hg.trans (iUnion_mono hf), hf'⟩

theorem restrictLimit (h : ℵ₀ ≤ κ) (hk : κ ≤ μ) (hj : #J < κ)
    (hμ : μ ≤ sum v) (hv : ∀ j, v j ≤ μ) (hr : ∀ j, Restrict κ (v j) X) :
    Restrict κ μ X := by
  intro C hc A ha
  obtain ⟨f, hf, hs⟩ := safePieces hμ hr hc ha
  exact ⟨_, hf, cardUnion (h.trans hk) _ (hj.le.trans hk) (fun j ↦ (hs j).1.trans (hv j)),
    hc.ring.union hj (fun j ↦ (hs j).2)⟩

theorem enlargeLimit (hp : κ ^< κ ≤ κ) (h : κ.IsRegular) (hj : #J < κ)
    (hμ : μ ≤ sum v) (hr : ∀ j, Restrict κ (v j) X) (he : ∀ j, Enlarge κ (v j) X) :
    Enlarge κ μ X := by
  intro C hc S hs hs'
  obtain ⟨a, ha, hb⟩ := safePieces hμ hr hc hs
  let d (j) := a j ∩ S
  choose f hf using fun j ↦ he j C hc (d j)
    ((mk_le_mk_of_subset inter_subset_left).trans (hb j).1) ((hb j).2.inter hs')
  have eq : ⋃ j, d j = S := by
    unfold d
    rw [← iUnion_inter, inter_eq_right.mpr ha]
  refine Extends.generate (F := ⋃ j, f j) hp h hc ?_
    (Thin.union h.aleph0_le hj.le (fun j ↦ (hf j).thin)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    exact (hf j).small hx
  · intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    exact ((hf j).sub hx).trans inter_subset_right
  · intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    exact (hf j).safe hx
  · intro G hg hfg A has ha'
    choose z hz hcov using fun j ↦ (hf j).cover (A ∩ d j)
      (inter_subset_right.trans_eq (hf j).dom.symm)
      ((mk_le_mk_of_subset inter_subset_left).trans ha')
    refine ⟨⋃ j, z j, hg.union hj (fun j ↦ hfg (mem_iUnion.mpr ⟨j, hz j⟩)), ?_⟩
    simpa only [← inter_iUnion, eq, inter_eq_left.mpr has] using iUnion_mono hcov
  · intro G hg hfg H hh y hy
    rw [← eq, inter_iUnion]
    exact hg.union hj fun j ↦ hfg (mem_iUnion.mpr ⟨j, (hf j).cuts hh hy⟩)

end Limits

open Ordinal

/-- Iterate simultaneous restrictions and extensions short of the κ-fold successor. -/
theorem iterate (i δ : Ordinal.{0}) (h : (aleph i).IsRegular)
    (hp : aleph i ^< aleph i ≤ aleph i) (hδ : δ < (aleph i).ord) :
    Restrict (aleph i) (aleph (i + δ)) X ∧ Enlarge (aleph i) (aleph (i + δ)) X := by
  have hn := isNormal_aleph.comp (isNormal_add_right i)
  have hle (j : Ordinal.{0}) : aleph i ≤ aleph (i + j) :=
    aleph_le_aleph.mpr le_self_add
  induction δ using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero]
    exact ⟨restrictBase h.aleph0_le, enlargeBase hp h⟩
  | add_one δ ih =>
    rw [← add_assoc, ← succ_aleph]
    obtain ⟨hr, he⟩ := ih ((Order.lt_succ _).trans hδ)
    exact ⟨hr.succ (aleph0_le_aleph _) (hle _), he.succ hr h.aleph0_le (hle _)⟩
  | limit δ hl ih =>
    let v (j : δ.ToType) := aleph (i + j.toOrd.val)
    have hv (j) : v j ≤ aleph (i + δ) := hn.monotone j.toOrd.property.le
    have hj : #δ.ToType < aleph i := by rw [mk_toType]; exact lt_ord.mp hδ
    have hs : aleph (i + δ) ≤ sum v := by
      apply (hn.le_iff_forall_le hl).mpr
      intro j hj
      simpa only [Function.comp_apply, v, ToType.toOrd, OrderIso.symm_apply_apply] using
        le_sum v (ToType.mk ⟨j, hj⟩)
    have hr (j) : Restrict (aleph i) (v j) X :=
      (ih _ j.toOrd.property (j.toOrd.property.trans hδ)).1
    have he (j) : Enlarge (aleph i) (v j) X :=
      (ih _ j.toOrd.property (j.toOrd.property.trans hδ)).2
    exact ⟨restrictLimit h.aleph0_le (hle _) hj hs hv hr, enlargeLimit hp h hj hs hr he⟩

end TopologyByExample.OpenProblems.Resolved.Kurepa
