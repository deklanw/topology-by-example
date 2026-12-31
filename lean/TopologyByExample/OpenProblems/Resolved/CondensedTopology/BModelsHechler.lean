/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Baire
public import TopologyByExample.Theorems.OrdinalCardinalities
public import TopologyByExample.Theorems.SparseTwin009

/-!
# Compact Hausdorff tests at small bounding number

An unbounded family of length ω₁ gives a partition of Baire space by the
first index at which eventual domination fails. Compact subsets meet only
countably many parts. In the Hechler topology all parts are meagre, and an
Ulam matrix gives a union lacking the Baire property in that topology.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

public section

open Set Filter TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Resolved.CompactBaireTests

open CondensedTopology CardinalCharacteristics

/-- Baire space with the Hechler topology. -/
private structure Hechler where
  seq : ℕ → ℕ

namespace Hechler

private instance : Nonempty Hechler := ⟨⟨fun _ ↦ 0⟩⟩

/-- Extensions agree with a finite stem and respect the entire lower bound. -/
private def cone (x : Hechler) (k : ℕ) : Set Hechler :=
  {y | x.seq ≤ y.seq ∧ ∀ i < k, y.seq i = x.seq i}

private theorem self_mem (x : Hechler) (k : ℕ) : x ∈ cone x k :=
  ⟨le_rfl, fun _ _ ↦ rfl⟩

private theorem cone_anti (x : Hechler) {i j : ℕ} (h : i ≤ j) : cone x j ⊆ cone x i :=
  fun _ hy ↦ ⟨hy.1, fun _ hm ↦ hy.2 _ (hm.trans_le h)⟩

private instance : TopologicalSpace Hechler where
  IsOpen U := ∀ x ∈ U, ∃ k, cone x k ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨0, subset_univ _⟩
  isOpen_inter U V hu hv x h := by
    obtain ⟨i, hi⟩ := hu x h.1
    obtain ⟨j, hj⟩ := hv x h.2
    exact ⟨max i j, subset_inter ((cone_anti x (le_max_left _ _)).trans hi)
      ((cone_anti x (le_max_right _ _)).trans hj)⟩
  isOpen_sUnion S h x hx := by
    obtain ⟨U, hu, hx⟩ := mem_sUnion.mp hx
    obtain ⟨k, hk⟩ := h U hu x hx
    exact ⟨k, hk.trans (subset_sUnion_of_mem hu)⟩

private theorem refine_open {U : Set Hechler} (hu : IsOpen U) {x : Hechler} (hx : x ∈ U) :
    ∃ k, cone x k ⊆ U := hu x hx

private theorem isOpen_cone (x : Hechler) (k : ℕ) : IsOpen (cone x k) :=
  fun _ hy ↦ ⟨k, fun _ hz ↦
    ⟨hy.1.trans hz.1, fun j hj ↦ (hz.2 j hj).trans (hy.2 j hj)⟩⟩

/-- The stems in a nested sequence determine a common extension when their lengths grow. -/
private theorem fusion (p : ℕ → Hechler × ℕ)
    (h : Antitone fun i ↦ cone (p i).1 (p i).2) (hl : ∀ i, i ≤ (p i).2) :
    (⋂ i, cone (p i).1 (p i).2).Nonempty := by
  let z : Hechler := ⟨fun k ↦ (p (k + 1)).1.seq k⟩
  have he (k i : ℕ) (hi : k + 1 ≤ i) : (p i).1.seq k = z.seq k :=
    (h hi (self_mem _ _)).2 k (hl _)
  refine ⟨z, mem_iInter.mpr fun i ↦ ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
  · rw [← he k (max (k + 1) i) (le_max_left _ _)]
    exact (h (le_max_right _ _) (self_mem _ _)).1 k
  · rw [← he k (max (k + 1) i) (le_max_left _ _)]
    exact (h (le_max_right _ _) (self_mem _ _)).2 k hk

private instance : BaireSpace Hechler where
  baire_property U ho hd := by
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨x, hx⟩
    obtain ⟨k, hk⟩ := refine_open hv hx
    have step (i : ℕ) (a : Hechler × ℕ) :
        ∃ b : Hechler × ℕ, i + 1 ≤ b.2 ∧ cone b.1 b.2 ⊆ cone a.1 a.2 ∩ U i := by
      obtain ⟨y, hy⟩ := (hd i).inter_open_nonempty _ (isOpen_cone a.1 a.2)
        ⟨a.1, self_mem _ _⟩
      obtain ⟨j, hj⟩ := refine_open ((isOpen_cone a.1 a.2).inter (ho i)) hy
      exact ⟨(y, max j (i + 1)), le_max_right _ _, (cone_anti y (le_max_left _ _)).trans hj⟩
    choose next hn using step
    let p : ℕ → Hechler × ℕ := Nat.rec (x, k) next
    have hp (i : ℕ) : cone (p (i + 1)).1 (p (i + 1)).2 ⊆ cone (p i).1 (p i).2 ∩ U i :=
      (hn i (p i)).2
    obtain ⟨y, hy⟩ := fusion p
      (antitone_nat_of_succ_le fun i ↦ (hp i).trans inter_subset_left)
      (by
        rintro (_ | i)
        · exact Nat.zero_le _
        · exact (hn i (p i)).1)
    exact ⟨y, hk (mem_iInter.mp hy 0), mem_iInter.mpr fun i ↦ (hp i (mem_iInter.mp hy (i + 1))).2⟩

private theorem continuous_seq : Continuous seq := by
  refine continuous_pi fun i ↦ continuous_def.mpr fun U _ x hx ↦ ⟨i + 1, ?_⟩
  intro y hy
  change y.seq i ∈ U
  rw [hy.2 i (Nat.lt_succ_self i)]
  exact hx

/-- In the Hechler topology eventual domination of any fixed sequence is residual. -/
private theorem residual_dominate (g : ℕ → ℕ) :
    {x : Hechler | g ≤ᶠ[atTop] x.seq} ∈ residual Hechler := by
  apply residual_of_dense_open
  · exact fun x hx ↦ ⟨0, fun _ hy ↦
      EventuallyLE.trans hx (Eventually.of_forall fun i ↦ hy.1 i)⟩
  · apply dense_iff_inter_open.mpr
    rintro U hu ⟨x, hx⟩
    obtain ⟨k, hk⟩ := refine_open hu hx
    let y : Hechler := ⟨fun i ↦ if i < k then x.seq i else max (x.seq i) (g i)⟩
    refine ⟨y, hk ⟨fun i ↦ ?_, fun i hi ↦ ite_eq_left hi⟩, ?_⟩
    · change x.seq i ≤ if i < k then x.seq i else max (x.seq i) (g i)
      split
      · exact le_rfl
      · exact le_max_left _ _
    · exact eventually_atTop.mpr ⟨k, fun i hi ↦
        (le_max_right _ _).trans_eq (ite_eq_right (not_lt.mpr hi)).symm⟩

/-- The finite stem of a cone. -/
private def stem (x : Hechler) (k : ℕ) : Σ n : ℕ, Fin n → ℕ :=
  ⟨k, fun j ↦ x.seq j⟩

/-- Two cones with the same stem meet. -/
private theorem compatible {x y : Hechler} {i j : ℕ} (h : stem x i = stem y j) :
    (cone x i ∩ cone y j).Nonempty := by
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have he : (fun l : Fin i ↦ x.seq l) = fun l : Fin i ↦ y.seq l :=
    eq_of_heq (Sigma.mk.inj h).2
  have hxy (l : ℕ) (hl : l < i) : x.seq l = y.seq l := congrFun he ⟨l, hl⟩
  refine ⟨⟨x.seq ⊔ y.seq⟩, ⟨le_sup_left, fun l hl ↦ ?_⟩, ⟨le_sup_right, fun l hl ↦ ?_⟩⟩
  · exact sup_eq_left.mpr (hxy l hl).ge
  · exact sup_eq_right.mpr (hxy l hl).le

/-- A map to the countable ordinals with residual upper tails has a preimage
lacking the Baire property. The proof uses the Ulam matrix. -/
private theorem bad_preimage (r : Hechler → OmegaOne)
    (hr : ∀ a : OmegaOne, {x | a < r x} ∈ residual Hechler) :
    ∃ S : Set OmegaOne, ¬ BaireMeasurableSet (r ⁻¹' S) := by
  classical
  by_contra! h
  have hex (a : OmegaOne) : Nonempty (Iio a ↪ ℕ) := by
    have : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
    rw [← Cardinal.le_def, Cardinal.mk_nat]
    exact Cardinal.mk_le_aleph0
  let e (a) := (hex a).some
  let cell (a : OmegaOne) (n : ℕ) := {b : OmegaOne | ∃ h : a < b, e b ⟨a, h⟩ = n}
  have pos (a : OmegaOne) : ∃ n, ¬ IsMeagre (r ⁻¹' cell a n) := by
    by_contra! hm
    apply not_isMeagre_of_mem_residual (hr a)
    refine (isMeagre_iUnion hm).mono ?_
    intro x hx
    exact mem_iUnion.mpr ⟨e (r x) ⟨a, hx⟩, hx, rfl⟩
  choose n hn using pos
  choose U hu he using fun a ↦ (h (cell a (n a))).residualEq_isOpen
  have ne (a : OmegaOne) : (U a).Nonempty := by
    by_contra hem
    apply hn a
    exact (Filter.eventuallyEqSet_iff.mp (he a)).mono fun x hx hxa ↦ hem ⟨x, hx.mp hxa⟩
  choose x hx using ne
  choose k hk using fun a ↦ refine_open (hu a) (hx a)
  let code (a : OmegaOne) := (n a, stem (x a) (k a))
  have inj : Function.Injective code := by
    intro a b hab
    obtain ⟨hs, hst⟩ := Prod.mk.inj hab
    have hc := compatible hst
    have ho := (isOpen_cone (x a) (k a)).inter (isOpen_cone (x b) (k b))
    have hd := dense_of_mem_residual
      ((Filter.eventuallyEqSet_iff.mp (he a)).and (Filter.eventuallyEqSet_iff.mp (he b)))
    obtain ⟨y, ⟨hya, hyb⟩, hea, heb⟩ := hd.inter_open_nonempty _ ho hc
    obtain ⟨ha, hna⟩ := hea.mpr (hk a hya)
    obtain ⟨hb, hnb⟩ := heb.mpr (hk b hyb)
    exact congrArg Subtype.val ((e (r y)).injective (hna.trans (hs.trans hnb.symm)))
  exact not_countable_univ (α := OmegaOne)
    (countable_of_injective_of_countable_image inj.injOn (to_countable _))

end Hechler

section Rank

variable (f : OmegaOne → ℕ → ℕ) (hu : IsUnbounded (range f))

include hu in
private theorem failure (x : ℕ → ℕ) : ∃ i, ¬ f i ≤ᶠ[atTop] x := by
  by_contra! hx
  exact hu ⟨x, by rintro _ ⟨i, rfl⟩; exact hx i⟩

/-- The first member of the family not eventually dominated by the argument. -/
private noncomputable def rank (x : ℕ → ℕ) : OmegaOne :=
  WellFoundedLT.min {i | ¬ f i ≤ᶠ[atTop] x} (failure f hu x)

private theorem rank_spec (x : ℕ → ℕ) : ¬ f (rank f hu x) ≤ᶠ[atTop] x :=
  wellFounded_lt.min_mem {i | ¬ f i ≤ᶠ[atTop] x} (failure f hu x)

private theorem rank_le {x : ℕ → ℕ} {i : OmegaOne} (h : ¬ f i ≤ᶠ[atTop] x) :
    rank f hu x ≤ i :=
  WellFoundedLT.min_le (s := {j | ¬ f j ≤ᶠ[atTop] x}) h

private theorem rank_eq (x : ℕ → ℕ) (i : OmegaOne) :
    rank f hu x = i ↔ (¬ f i ≤ᶠ[atTop] x) ∧ ∀ j < i, f j ≤ᶠ[atTop] x := by
  constructor
  · rintro rfl
    exact ⟨rank_spec f hu x, fun _ hj ↦ by_contra fun h ↦ hj.not_ge (rank_le f hu h)⟩
  · rintro ⟨hi, hj⟩
    exact (rank_le f hu hi).antisymm (not_lt.mp fun h ↦ rank_spec f hu x (hj _ h))

/-- Every continuous pullback of one rank fibre is Baire measurable. -/
private theorem rank_fibre {Y : Type} [TopologicalSpace Y] (g : Y → ℕ → ℕ) (hg : Continuous g)
    (i : OmegaOne) : BaireMeasurableSet {y | rank f hu (g y) = i} := by
  let D (a : OmegaOne) := {y | f a ≤ᶠ[atTop] g y}
  have hd (a) : BaireMeasurableSet (D a) := by
    have he : D a = ⋃ k : ℕ, ⋂ n ≥ k, {y | f a n ≤ g y n} := by
      ext y
      simp only [D, mem_ofPred_eq, mem_iUnion, mem_iInter, EventuallyLE, eventually_atTop]
    rw [he]
    exact .iUnion fun k ↦ .iInter fun n ↦ .iInter fun _ ↦
      ((isOpen_discrete (Ici (f a n))).preimage ((continuous_apply n).comp hg)).baireMeasurableSet
  have he : {y | rank f hu (g y) = i} = (D i)ᶜ ∩ ⋂ j ∈ Iio i, D j := by
    ext y
    simp only [D, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, mem_Iio, rank_eq]
  rw [he]
  exact (hd i).compl.inter (.biInter (OmegaOne.countable_Iio i) fun j _ ↦ hd j)

/-- Compactness bounds the rank, leaving only countably many fibres to test. -/
private theorem compact_test (S : Set OmegaOne) :
    IsCompactHausdorffUniversallyBaire (rank f hu ⁻¹' S) := by
  intro Y _ _ _ g hg
  have hbound (i : ℕ) : ∃ b : ℕ, ∀ y : Y, g y i ≤ b := by
    obtain ⟨b, hb⟩ := (isCompact_range ((continuous_apply i).comp hg)).finite_of_discrete.bddAbove
    exact ⟨b, fun y ↦ hb (mem_range_self y)⟩
  choose b hb using hbound
  obtain ⟨a, ha⟩ := failure f hu b
  have hr (y : Y) : rank f hu (g y) ≤ a :=
    rank_le f hu fun h ↦ ha (h.trans (Eventually.of_forall fun n ↦ hb n y))
  have he : g ⁻¹' (rank f hu ⁻¹' S) = ⋃ i ∈ Iic a ∩ S, {y | rank f hu (g y) = i} := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Iic, mem_ofPred_eq, exists_prop]
    exact ⟨fun h ↦ ⟨_, ⟨hr y, h⟩, rfl⟩, by rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h⟩
  rw [he]
  exact .biUnion ((OmegaOne.countable_Iic a).mono inter_subset_left) fun i _ ↦
    rank_fibre f hu g hg i

/-- Every fixed countable initial segment is avoided on a residual set. -/
private theorem residual_tail (i : OmegaOne) :
    {x : Hechler | i < rank f hu x.seq} ∈ residual Hechler := by
  have h : ∀ᶠ x : Hechler in residual Hechler, ∀ j ∈ Iic i, f j ≤ᶠ[atTop] x.seq :=
    (eventually_countable_ball (OmegaOne.countable_Iic i)).mpr fun j _ ↦
      Hechler.residual_dominate (f j)
  exact h.mono fun x hx ↦ lt_of_not_ge fun hle ↦ rank_spec f hu x.seq (hx _ hle)

end Rank

/-- The positive side of TBE-OP-11792 follows already from the small bounding number. -/
theorem topological_of_boundingNumber (hb : boundingNumber = ℵ₁) :
    CompactHausdorffBaireNotTopologicalBaire := by
  obtain ⟨F, hu, hc⟩ := exists_unbounded_cardinal_eq
  obtain ⟨e⟩ : Nonempty (OmegaOne ≃ F) :=
    Cardinal.eq.mp (OrdinalCardinalities.omegaOne.trans (hc.trans hb).symm)
  let f := (Subtype.val : F → ℕ → ℕ) ∘ e
  have hf : IsUnbounded (range f) := by
    simpa only [f, range_comp, e.surjective.range_eq, image_univ, Subtype.range_val] using hu
  obtain ⟨S, hs⟩ := Hechler.bad_preimage (rank f hf ∘ Hechler.seq) (residual_tail f hf)
  exact ⟨ℕ → ℕ, inferInstance, inferInstance, _, compact_test f hf S,
    fun ht ↦ hs (ht Hechler Hechler.seq Hechler.continuous_seq)⟩

end TopologyByExample.OpenProblems.Resolved.CompactBaireTests
