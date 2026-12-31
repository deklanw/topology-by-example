/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.DoubleStar
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Splitting binary atlases on countable supports under CH

The compact patches in an open cover of a countably supported piece can be
listed in order type at most the first uncountable ordinal. When the next
patch is reached, the labels of the preceding sections in the new chart form
a locally constant function on a countable union of compact patches.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Cardinal Filter Set Topology

namespace TopologyByExample.OpenProblems.CondensedTopology.DoubleCover

variable {X I : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- Glue functions agreeing on overlaps. They are unconstrained outside the union. -/
theorem glue (U : I → Set X) (a : I → X → Bool)
    (h : ∀ i j, EqOn (a i) (a j) (U i ∩ U j)) :
    ∃ f, ∀ i, EqOn f (a i) (U i) := by
  classical
  refine ⟨fun x ↦ if hx : ∃ i, x ∈ U i then a hx.choose x else false, ?_⟩
  intro i x hx
  have he : ∃ j, x ∈ U j := ⟨i, hx⟩
  simp only [dite_eq_left he]
  exact h _ i ⟨he.choose_spec, hx⟩

/-- Two assignments agreeing on an open neighbourhood give the same transitions there. -/
theorem match_of_eqOn {u : Set X} (hu : IsOpen u)
    {f g : X → Bool} (h : EqOn f g u) {x : X} (hx : x ∈ u) : Match f g x := by
  filter_upwards [hu.mem_nhds hx] with y hy
  rw [h hx, h hy, Bool.xor_self, Bool.xor_self]

/-- The well order used to enumerate subsets of a countable support. -/
abbrev Stage := (Ordinal.omega.{0} 1).ToType

/-- All proper initial segments are countable. -/
theorem countable_stages (a : Stage) : Countable (Iio a) := by
  apply Set.Countable.to_subtype
  refine MapsTo.countable_of_injOn (f := fun b ↦ (Ordinal.ToType.mk.symm b : Ordinal.{0}))
    (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ Ordinal.ToType.mk.symm.injective (Subtype.ext h))
    (countable_Iio_of_lt_omega_one (Ordinal.ToType.mk.symm a).property)
  exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr hb

omit [TopologicalSpace X] in
/-- Under CH there is a list of all subsets of a countable support. -/
theorem list_subsets (hCH : continuum.{0} = ℵ₁) {A : Set X} (hA : A.Countable) :
    ∃ B : Stage → Set X, (∀ i, B i ⊆ A) ∧ ∀ C ⊆ A, ∃ i, B i = C := by
  have : Countable A := hA.to_subtype
  have h : #(↥(𝒫 A)) ≤ #Stage := by
    rw [mk_powerset, mk_toType, Ordinal.card_omega, ← hCH, ← two_power_aleph0]
    exact power_le_power_left (by simp) mk_le_aleph0
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  have : Nonempty (↥(𝒫 A)) := ⟨⟨∅, empty_subset _⟩⟩
  refine ⟨fun i ↦ (Function.invFun e i).val, fun i ↦ (Function.invFun e i).property, ?_⟩
  intro C hC
  obtain ⟨i, hi⟩ := Function.invFun_surjective e.injective (⟨C, hC⟩ : ↥(𝒫 A))
  exact ⟨i, congrArg Subtype.val hi⟩

variable {κ : Type}

local notation "Y" => RowFiniteRemainder κ
local notation "D" => ℕ × κ

/-- Glue a section along an atlas of compact basic patches indexed by the
first uncountable ordinal. -/
theorem section_patches (B : Stage → Set D) (hB : ∀ i, IsRowFinite (B i))
    (d : Stage → Y → Bool) (hd : Atlas (star ∘ B) d) :
    ∃ f, SectionOn (star ∘ B) d univ f := by
  let P (i : Stage) (a : Iio i → Y → Bool) (c : Y → Bool) : Prop :=
    (∀ x ∈ star (B i), Match c (d i) x) ∧
      ∀ j, EqOn c (a j) (star (B i) ∩ star (B j.val))
  have step (i : Stage) (a : Iio i → Y → Bool)
      (ha : ∀ j : Iio i, P j.val (fun k ↦ a ⟨k.val,
        mem_Iio.mpr ((mem_Iio.mp k.property).trans (mem_Iio.mp j.property))⟩) (a j)) :
      ∃ c, P i a c := by
    have : Countable (Iio i) := countable_stages i
    obtain ⟨t, ht⟩ := glue (fun j : Iio i ↦ star (B j.val)) a (by
      intro j k x hx
      rcases lt_trichotomy j.val k.val with h|h|h
      · exact ((ha k).2 ⟨j.val, h⟩ ⟨hx.2, hx.1⟩).symm
      · rw [show j = k from Subtype.ext h]
      · exact (ha j).2 ⟨k.val, h⟩ hx)
    have hl (j : Iio i) : Local (star (B i ∩ B j.val)) (fun y ↦ t y ^^ d i y) := by
      rw [star_inter]
      intro x hx
      exact ((match_of_eqOn (clopen_star _).isOpen (ht j) hx.2).trans
        ((ha j).1 x hx.2)).trans (hd j.val i x hx.2 hx.1)
    obtain ⟨A, hA⟩ := extend_countable (fun j : Iio i ↦ B i ∩ B j.val)
      (fun _ ↦ row_mono (hB i) inter_subset_left) hl
    refine ⟨fun x ↦ label A x ^^ d i x, fun x hx ↦ ?_, fun j x hx ↦ ?_⟩
    · have aux (a b : Bool) : ((a ^^ b) ^^ b) = a := by
        cases a <;> cases b <;> decide
      simpa only [Match, aux] using (local_label A _ x hx)
    · have he := hA j (show x ∈ star (B i ∩ B j.val) from by rw [star_inter]; exact hx)
      simp only [he, ht j hx.2]
      cases a j x <;> cases d i x <;> decide
  obtain ⟨a, ha⟩ := chooseStages P step
  obtain ⟨f, hf⟩ := glue (star ∘ B) a (by
    intro i j x hx
    rcases lt_trichotomy i j with h|rfl|h
    · exact ((ha j).2 ⟨i, h⟩ ⟨hx.2, hx.1⟩).symm
    · rfl
    · exact (ha i).2 ⟨j, h⟩ hx)
  exact ⟨f, fun i x hx _ ↦ (match_of_eqOn (clopen_star _).isOpen (hf i) hx).trans
    ((ha i).1 x hx)⟩

/-- Under CH any binary atlas splits on a countably supported piece. -/
theorem splits_star (hCH : continuum.{0} = ℵ₁) {A : Set D} (hA : A.Countable) :
    Splits (star A) := by
  classical
  intro J U d hu hd
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨fun _ ↦ false, isEmptyElim⟩
  obtain ⟨B, -, hB⟩ := list_subsets hCH hA
  have he (i : Stage) : ∃ C : Set D, ∃ j, IsRowFinite C ∧ star C ⊆ U j ∧
      (IsRowFinite (B i) → (∃ k, star (B i) ⊆ U k) → C = B i) := by
    by_cases ha : IsRowFinite (B i) ∧ ∃ k, star (B i) ⊆ U k
    · obtain ⟨hc, j, hj⟩ := ha
      exact ⟨B i, j, hc, hj, fun _ _ ↦ rfl⟩
    · refine ⟨∅, h.some, fun _ ↦ by simp, ?_, fun h' h'' ↦ (ha ⟨h', h''⟩).elim⟩
      rw [star_empty]
      exact empty_subset _
  choose C j hC hs hc using he
  obtain ⟨f, hf⟩ := section_patches C hC (d ∘ j) (fun i k x hi hk ↦
    hd _ _ x (hs i hi) (hs k hk))
  refine ⟨f, fun k x hx hxA ↦ ?_⟩
  obtain ⟨R, hr, hxr⟩ := x.property.2
  obtain ⟨T, ht, hxt, hsub⟩ := star_nhds ((hu k).mem_nhds hx)
    (show x ∈ star (A ∩ R) from by rw [star_inter]; exact ⟨hxA, hxr⟩)
  obtain ⟨i, hi⟩ := hB T (ht.trans inter_subset_left)
  have hm : x ∈ star (C i) := by
    rw [hc i (hi.symm ▸ row_mono hr (ht.trans inter_subset_right)) ⟨k, by rwa [hi]⟩, hi]
    exact hxt
  exact (hf i x hm trivial).trans (hd (j i) k x (hs i hm) hx)

end TopologyByExample.OpenProblems.CondensedTopology.DoubleCover
