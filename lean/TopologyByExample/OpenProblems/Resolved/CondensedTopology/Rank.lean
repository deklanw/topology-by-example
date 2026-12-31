/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Baire.Lemmas
public import TopologyByExample.OpenProblems.CondensedTopology.Baire
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.RankDefs

/-!
# Baire preimages of sets defined by exhaustion ranks

Fix a continuous family of relations on the natural numbers over a Baire space
satisfying the countable chain condition. For each number the events of its
first deletion at different stages are disjoint, and at most countably many of
the events at countable stages can be nonmeagre. At some countable stage the
deletion process therefore stabilizes on a residual set. There the ranks of all
relations that are eventually exhausted have a common countable bound.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

public section

open Set Filter Ordinal Cardinal Topology

namespace TopologyByExample.OpenProblems.CondensedTopology

variable {Y : Type} [TopologicalSpace Y]

/-- On a Baire space satisfying the countable chain condition, a disjoint family of
sets with the Baire property has only countably many nonmeagre members. -/
private theorem countable_nonmeagre [BaireSpace Y]
    (hccc : ∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → Pairwise (fun i j ↦ Disjoint (U i) (U j)) → Countable ι)
    {ι : Type} (E : ι → Set Y) (hE : ∀ i, BaireMeasurableSet (E i))
    (hd : Pairwise (fun i j ↦ Disjoint (E i) (E j))) :
    {i | ¬ IsMeagre (E i)}.Countable := by
  choose U ho he using fun i ↦ (hE i).residualEq_isOpen
  apply hccc _ (fun i ↦ U i.val) (fun i ↦ ho i.val)
  · intro i
    by_contra h
    exact i.property (eventuallyEqSet_empty.mp
      ((he i.val).trans (not_nonempty_iff_eq_empty.mp h).eventuallyEqSet))
  · intro i j hij
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro h
    apply not_isMeagre_of_isOpen ((ho _).inter (ho _)) h
    exact eventuallyEqSet_empty.mp <|
      ((he i.val).symm.inter (he j.val).symm).trans
        (hd (Subtype.val_injective.ne hij)).inter_eq.eventuallyEqSet

/-- The parameters at which every predecessor of `n` has been deleted by stage `α`. -/
private def eligible (f : Y → RelCode) (α : Ordinal.{0}) (n : ℕ) : Set Y :=
  {y | ∀ m, f y (m, n) = true → Deleted (f y) α m}

/-- Eligibility for deletion requires only countably many comparisons. -/
private theorem eligible_baire {f : Y → RelCode} (hf : Continuous f) {α : Ordinal.{0}}
    (hα : ∀ m, BaireMeasurableSet {y | Deleted (f y) α m}) (n : ℕ) :
    BaireMeasurableSet (eligible f α n) := by
  have he : eligible f α n =
      ⋂ m, {y | f y (m, n) ≠ true} ∪ {y | Deleted (f y) α m} := by
    ext y
    simp only [eligible, mem_ofPred_eq, mem_iInter, mem_union, imp_iff_not_or, ne_eq]
  rw [he]
  exact .iInter fun m ↦
    (isOpen_ne_fun ((continuous_apply (m, n)).comp hf) continuous_const).baireMeasurableSet.union
      (hα m)

/-- The deletion events up to each countable ordinal have the Baire property. -/
private theorem deleted_baire {f : Y → RelCode} (hf : Continuous f)
    {α : Ordinal.{0}} (hα : α < ω₁) (n : ℕ) :
    BaireMeasurableSet {y | Deleted (f y) α n} := by
  induction α using WellFoundedLT.induction generalizing n with
  | ind α ih =>
    have he : {y | Deleted (f y) α n} = ⋃ β ∈ Iio α, eligible f β n := by
      ext y
      simp only [mem_ofPred_eq, deleted_iff _ α, mem_iUnion, mem_Iio, eligible, exists_prop]
    rw [he]
    exact .biUnion (countable_Iio_of_lt_omega_one hα) fun β hβ ↦
      eligible_baire hf (ih β hβ (lt_trans hβ hα)) n

/-- At a suitable countable stage, for each `n` the set where `n` is eligible for
deletion but has not yet been deleted is meagre. -/
private theorem exists_stable_stage [BaireSpace Y]
    (hccc : ∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → Pairwise (fun i j ↦ Disjoint (U i) (U j)) → Countable ι)
    {f : Y → RelCode} (hf : Continuous f) :
    ∃ β : Ordinal.{0}, β < ω₁ ∧
      ∀ n, IsMeagre (eligible f β n \ {y | Deleted (f y) β n}) := by
  let E (n : ℕ) (i : (ω₁ : Ordinal.{0}).ToType) :=
    eligible f i.toOrd.val n \ {y | Deleted (f y) i.toOrd.val n}
  have hc : (⋃ n, {i | ¬ IsMeagre (E n i)}).Countable := by
    apply countable_iUnion
    intro n
    apply countable_nonmeagre hccc (E n)
    · intro i
      have hi := deleted_baire hf i.toOrd.property
      exact (eligible_baire hf hi n).diff (hi n)
    · intro i j hij
      have hne : i.toOrd.val ≠ j.toOrd.val :=
        Subtype.val_injective.ne (ToType.mk.symm.injective.ne hij)
      apply disjoint_left.mpr
      intro y hy hy'
      rcases lt_or_gt_of_ne hne with h | h
      · exact hy'.2 ((deleted_iff _ _ _).mpr ⟨_, h, hy.1⟩)
      · exact hy.2 ((deleted_iff _ _ _).mpr ⟨_, h, hy'.1⟩)
  have : Uncountable (ω₁ : Ordinal.{0}).ToType := by
    rw [← aleph0_lt_mk_iff, mk_toType, card_omega]
    exact aleph0_lt_aleph_one
  by_contra! h
  apply not_countable_univ (α := (ω₁ : Ordinal.{0}).ToType)
  apply hc.mono
  intro i _
  obtain ⟨n, hn⟩ := h i.toOrd.val i.toOrd.property
  exact mem_iUnion.mpr ⟨n, hn⟩

omit [TopologicalSpace Y] in
/-- Once a stage adds no further deletions, no later stage can add any either. -/
private theorem deleted_of_stable (f : Y → RelCode) (y : Y) (β : Ordinal.{0})
    (h : ∀ n, y ∉ eligible f β n \ {x | Deleted (f x) β n})
    (α : Ordinal.{0}) (n : ℕ) (hn : Deleted (f y) α n) : Deleted (f y) β n := by
  induction α using WellFoundedLT.induction generalizing n with
  | ind α ih =>
    obtain ⟨γ, hγ, hm⟩ := (deleted_iff _ _ _).mp hn
    by_contra h'
    exact h n ⟨fun m hmn ↦ ih γ hγ m (hm m hmn), h'⟩

/-- Parameters for which the first exhaustion occurs at exactly `α`. -/
private def firstExhaustion (f : Y → RelCode) (α : Ordinal.{0}) : Set Y :=
  {y | (∀ n, Deleted (f y) α n) ∧ ∀ β < α, ¬ ∀ n, Deleted (f y) β n}

/-- First exhaustion at a fixed countable stage has the Baire property. -/
private theorem firstExhaustion_baire {f : Y → RelCode} (hf : Continuous f)
    {α : Ordinal.{0}} (hα : α < ω₁) : BaireMeasurableSet (firstExhaustion f α) := by
  let H (β : Ordinal.{0}) := ⋂ n, {y | Deleted (f y) β n}
  have hH : ∀ β < ω₁, BaireMeasurableSet (H β) := fun _ hβ ↦ .iInter (deleted_baire hf hβ)
  have he : firstExhaustion f α = H α \ ⋃ β ∈ Iio α, H β := by
    ext y
    simp only [firstExhaustion, H, mem_ofPred_eq, mem_iInter, Set.mem_sdiff, mem_iUnion,
      mem_Iio, not_exists]
  rw [he]
  exact (hH _ hα).diff <|
    .biUnion (countable_Iio_of_lt_omega_one hα) fun _ hβ ↦ hH _ (lt_trans hβ hα)

/-- Sets defined by exhaustion ranks pass every continuous test from a Baire space
satisfying the countable chain condition. -/
theorem rankSet_bairePreimagesFrom (S : Set Ordinal.{0}) (Y : Type) [TopologicalSpace Y]
    [BaireSpace Y]
    (hccc : ∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → Pairwise (fun i j ↦ Disjoint (U i) (U j)) → Countable ι) :
    BairePreimagesFrom Y (rankSet S) := by
  intro f hf
  obtain ⟨β, hβ, he⟩ := exists_stable_stage hccc hf
  have hc : (Iic β).Countable := by
    rw [← insert_Iio]
    exact (countable_Iio_of_lt_omega_one hβ).insert _
  have hm : BaireMeasurableSet (⋃ α ∈ S ∩ Iic β, firstExhaustion f α) :=
    .biUnion (hc.mono inter_subset_right) fun _ hα ↦
      firstExhaustion_baire hf (lt_of_le_of_lt hα.2 hβ)
  apply hm.congr
  rw [eventuallyEqSet_iff]
  have hres : ∀ᵇ y, ∀ n, y ∉ eligible f β n \ {x | Deleted (f x) β n} :=
    eventually_countable_forall.mpr he
  filter_upwards [hres] with y hy
  simp only [mem_iUnion, mem_inter_iff, mem_Iic, mem_preimage, rankSet, mem_ofPred_eq,
    firstExhaustion, exists_prop]
  constructor
  · rintro ⟨α, ⟨hα, _⟩, h⟩
    exact ⟨α, hα, h⟩
  · rintro ⟨α, hα, hall, hmin⟩
    refine ⟨α, ⟨hα, le_of_not_gt ?_⟩, hall, hmin⟩
    exact fun h ↦ hmin β h (fun n ↦ deleted_of_stable f y β hy α n (hall n))

end TopologyByExample.OpenProblems.CondensedTopology
