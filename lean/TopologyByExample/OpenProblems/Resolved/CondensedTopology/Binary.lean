/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.DoubleSplit

/-!
# A binary function with no extension from the open set of an ideal

Let an ideal on a row-finite set contain all finite subsets and have no countable
cofinal family. Each countable family of its patches misses another nonempty patch
of the ideal. Under CH, enumerate all subsets of the support. At each stage extend
the previous labels and then replace the label on a fresh patch by the opposite
of the current candidate. Use the same enumeration to ensure that every patch of
the ideal receives a locally constant label.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

open Cardinal Filter Set Topology

namespace TopologyByExample.OpenProblems.CondensedTopology.DoubleCover

variable {κ : Type}

local notation "Y" => RowFiniteRemainder κ
local notation "D" => ℕ × κ

/-- A countable family of patches misses a nonempty patch. Including all finite
subsets of the support in the list ensures that the diagonal set is infinite. -/
private theorem exists_disjoint_patch (A : Set D) (hA : IsRowFinite A) (J : Set (Set D))
    (hsub : ∀ B ∈ J, B ⊆ A) (hf : ∀ B ⊆ A, B.Finite → B ∈ J)
    (hd : ∀ B ∈ J, ∀ C ⊆ B, C ∈ J) (hu : ∀ B ∈ J, ∀ C ∈ J, B ∪ C ∈ J)
    (hn : ∀ C : Set (Set D), C.Countable → C ⊆ J → ∃ b ∈ J, ∀ c ∈ C, ¬ b ⊆ c)
    {ι : Type} [Countable ι] (B : ι → Set D) (hB : ∀ i, B i ∈ J) :
    ∃ d ∈ J, (star d).Nonempty ∧ ∀ i, Disjoint (star d) (star (B i)) := by
  let T := range B ∪ {s : Set D | s.Finite ∧ s ⊆ A}
  have ht : T.Countable := (countable_range B).union
    (countable_ofPred_finite_subset (row_countable hA))
  obtain ⟨e, he⟩ := ht.exists_eq_range ⟨∅, Or.inr ⟨finite_empty, empty_subset _⟩⟩
  have heJ (n : ℕ) : e n ∈ J := by
    have h : e n ∈ T := he.symm ▸ mem_range_self n
    rcases h with ⟨i, hi⟩ | ⟨h1, h2⟩
    · exact hi ▸ hB i
    · exact hf _ h2 h1
  have hunion (F : Finset ℕ) : (⋃ i ∈ F, e i) ∈ J := by
    induction F using Finset.induction_on with
    | empty =>
      simpa using hf ∅ (empty_subset A) finite_empty
    | @insert i F _ ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact hu _ (heJ i) _ ih
  let C (n : ℕ) := ⋃ i ∈ Finset.range (n + 1), e i
  have hC (i n : ℕ) (hi : i ≤ n) : e i ⊆ C n :=
    fun _ h ↦ mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), h⟩
  obtain ⟨b, hb, hbc⟩ := hn (range C) (countable_range C)
    (range_subset_iff.mpr fun _ ↦ hunion _)
  choose x hxb hxc using fun n ↦ not_subset.mp (hbc (C n) (mem_range_self n))
  have hxb' : range x ⊆ b := range_subset_iff.mpr hxb
  have hinf : (range x).Infinite := by
    intro hfin
    have hr : range x ∈ T := Or.inr ⟨hfin, hxb'.trans (hsub b hb)⟩
    rw [he] at hr
    obtain ⟨n, hn⟩ := hr
    exact hxc n (hC n n le_rfl (hn.symm ▸ mem_range_self n))
  refine ⟨range x, hd _ hb _ hxb', star_nonempty (row_mono hA (hxb'.trans (hsub b hb))) hinf, ?_⟩
  intro i
  have hi : B i ∈ T := Or.inl (mem_range_self i)
  rw [he] at hi
  obtain ⟨k, hk⟩ := hi
  have hfin : (range x ∩ B i).Finite := by
    refine ((finite_lt_nat k).image x).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hx⟩
    refine ⟨n, lt_of_not_ge fun h ↦ hxc n (hC k n h ?_), rfl⟩
    rwa [hk]
  apply disjoint_left.mpr
  intro u h1 h2
  exact infinite_of_mem_star (show u ∈ star (range x ∩ B i) by
    rw [star_inter]
    exact ⟨h1, h2⟩) hfin

/-- Glue compatible patch labels and retain local constancy throughout the union. -/
private theorem glue_labels {ι : Type} (a : ι → Set D × Set D)
    (hc : ∀ i j, EqOn (label (a i).2) (label (a j).2)
      (star (a i).1 ∩ star (a j).1)) :
    ∃ f : Y → Bool, (∀ i, EqOn f (label (a i).2) (star (a i).1)) ∧
      ∀ i, Local (star (a i).1) f := by
  obtain ⟨f, hf⟩ := glue (fun i ↦ star (a i).1) (fun i ↦ label (a i).2) hc
  refine ⟨f, hf, fun i x hx ↦ ?_⟩
  filter_upwards [(clopen_star _).isOpen.mem_nhds hx, local_label (a i).2 _ x hx] with y hy hl
  exact ((hf i hy).trans hl).trans (hf i hx).symm

/-- Preserve the preceding labels while opposing the candidate label on a fresh patch. -/
private theorem extend_and_avoid {ι : Type} [Countable ι] (a : ι → Set D × Set D)
    (hr : ∀ i, IsRowFinite (a i).1)
    (hc : ∀ i j, EqOn (label (a i).2) (label (a j).2)
      (star (a i).1 ∩ star (a j).1))
    (d : Set D) (hd : ∀ i, Disjoint (star d) (star (a i).1)) (B : Set D) :
    ∃ F : Set D, (∀ i, EqOn (label F) (label (a i).2) (star (a i).1)) ∧
      ∀ x ∈ star d, label F x ≠ label B x := by
  obtain ⟨f, hf, hl⟩ := glue_labels a hc
  obtain ⟨E, he⟩ := extend_countable (fun i ↦ (a i).1) hr hl
  refine ⟨(E \ d) ∪ (d \ B), ?_, ?_⟩
  · intro i x hx
    have hxd : x ∉ star d := fun h ↦ disjoint_left.mp (hd i) h hx
    refine Eq.trans ?_ ((he i hx).trans (hf i hx))
    apply Bool.eq_iff_iff.mpr
    rw [label_true, label_true, star_union, star_sdiff, star_sdiff]
    exact ⟨fun h ↦ h.elim And.left (fun h' ↦ (hxd h'.1).elim), fun h ↦ Or.inl ⟨h, hxd⟩⟩
  intro x hx heq
  have he' := (label_true _ x).symm.trans
    ((congrArg (· = true) heq).to_iff.trans (label_true B x))
  rw [star_union, star_sdiff, star_sdiff] at he'
  have hxB : x ∉ star B := by
    intro h
    exact (he'.mpr h).elim (fun h' ↦ h'.2 hx) (fun h' ↦ h'.2 h)
  exact hxB (he'.mp (Or.inr ⟨hx, hxB⟩))

/-- Agreement with earlier assignments implies compatibility on all pairwise overlaps. -/
private theorem compatible_labels {ι : Type} [LinearOrder ι] (a : ι → Set D × Set D)
    (h : ∀ i j, i < j → EqOn (label (a j).2) (label (a i).2) (star (a i).1)) :
    ∀ i j, EqOn (label (a i).2) (label (a j).2) (star (a i).1 ∩ star (a j).1) := by
  intro i j x hx
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (h i j hij hx.1).symm
  · rfl
  · exact h j i hji hx.2

/-- Under CH an ideal on a row-finite support with no countable cofinal family
admits a locally constant binary labelling on its open set that does not extend
to the full compact patch. -/
public theorem ideal_obstruction (hCH : continuum.{0} = ℵ₁) {κ : Type}
    (A : Set (ℕ × κ)) (hA : IsRowFinite A) (J : Set (Set (ℕ × κ)))
    (hsub : ∀ B ∈ J, B ⊆ A) (hf : ∀ B ⊆ A, B.Finite → B ∈ J)
    (hd : ∀ B ∈ J, ∀ C ⊆ B, C ∈ J) (hu : ∀ B ∈ J, ∀ C ∈ J, B ∪ C ∈ J)
    (hn : ∀ C : Set (Set (ℕ × κ)), C.Countable → C ⊆ J → ∃ b ∈ J, ∀ c ∈ C, ¬ b ⊆ c) :
    Obstruction (star A) (⋃ B ∈ J, star B) := by
  classical
  obtain ⟨B, -, hB⟩ := list_subsets hCH (row_countable hA)
  let P (i : Stage) (a : Iio i → Set (ℕ × κ) × Set (ℕ × κ))
      (c : Set (ℕ × κ) × Set (ℕ × κ)) : Prop :=
    c.1 ∈ J ∧ (B i ∈ J → B i ⊆ c.1) ∧
      (∀ j, EqOn (label c.2) (label (a j).2) (star (a j).1)) ∧
      ∃ x ∈ star c.1, label c.2 x ≠ label (B i) x
  have step (i : Stage) (a : Iio i → Set (ℕ × κ) × Set (ℕ × κ))
      (ha : ∀ j : Iio i, P j.val
        (fun k ↦ a ⟨k.val, lt_trans (a := k.val) (b := j.val) (c := i) k.property j.property⟩)
        (a j)) :
      ∃ c, P i a c := by
    have : Countable (Iio i) := countable_stages i
    obtain ⟨d, hdJ, ⟨x, hx⟩, hdis⟩ := exists_disjoint_patch A hA J hsub hf hd hu hn
      (fun j ↦ (a j).1) (fun j ↦ (ha j).1)
    obtain ⟨F, he, hnF⟩ := extend_and_avoid a
      (fun j ↦ row_mono hA (hsub _ (ha j).1))
      (compatible_labels a fun j k hjk ↦ (ha k).2.2.1 ⟨j.val, hjk⟩) d hdis (B i)
    by_cases hi : B i ∈ J
    · exact ⟨(d ∪ B i, F), hu _ hdJ _ hi, fun _ ↦ subset_union_right, he,
        x, star_mono subset_union_left hx, hnF x hx⟩
    exact ⟨(d, F), hdJ, fun h ↦ (hi h).elim, he, x, hx, hnF x hx⟩
  obtain ⟨a, ha⟩ := chooseStages P step
  obtain ⟨f, he, hl⟩ := glue_labels a (compatible_labels a fun j k hjk ↦
    (ha k).2.2.1 ⟨j, hjk⟩)
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨C, hc, hxc⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, rfl⟩ := hB C (hsub C hc)
    exact hl i x (star_mono ((ha i).2.1 hc) hxc)
  intro t ht htf
  obtain ⟨C, hc, hCt⟩ := representative hA ht
  obtain ⟨i, rfl⟩ := hB C hc
  obtain ⟨x, hx, hne⟩ := (ha i).2.2.2
  apply hne
  exact (he i hx).symm.trans ((htf (mem_iUnion₂.mpr ⟨_, (ha i).1, hx⟩)).symm.trans
    (hCt (star_mono (hsub _ (ha i).1) hx)).symm)

end TopologyByExample.OpenProblems.CondensedTopology.DoubleCover
