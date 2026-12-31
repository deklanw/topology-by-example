/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.DoublePrediction

/-!
# Binary functions on the row-finite remainder

A locally constant binary function on a countable union of compact basic sets
extends to the whole remainder. On each compact set a single subset of the
discrete product represents the function. In a sequence of representatives
we give priority to earlier terms.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.CondensedTopology.DoubleCover

variable {κ : Type}

local notation "Y" => RowFiniteRemainder κ
local notation "D" => ℕ × κ

/-- The trace on the row-finite remainder of a basic clopen set of the compactification. -/
def star (A : Set D) : Set Y := {u | A ∈ u.val}

/-- Traces of basic sets are clopen. -/
theorem clopen_star (A : Set D) : IsClopen (star A) :=
  ⟨(ultrafilter_isClosed_basic A).preimage continuous_subtypeVal,
    (ultrafilter_isOpen_basic A).preimage continuous_subtypeVal⟩

/-- The star operation is monotone. -/
theorem star_mono {A B : Set D} (h : A ⊆ B) : star A ⊆ star B :=
  fun _ hx ↦ mem_of_superset hx h

/-- Intersections of basic sets. -/
theorem star_inter (A B : Set D) : star (A ∩ B) = star A ∩ star B := by
  ext u
  exact inter_mem_iff

/-- Unions of basic sets. -/
theorem star_union (A B : Set D) : star (A ∪ B) = star A ∪ star B := by
  ext u
  exact u.val.union_mem_iff

/-- Differences of basic sets. -/
theorem star_sdiff (A B : Set D) : star (A \ B) = star A \ star B := by
  ext u
  exact u.val.sdiff_mem_iff

/-- Finite unions of basic sets. -/
theorem star_biUnion {J : Type} (B : J → Set D) (F : Finset J) :
    star (⋃ j ∈ F, B j) = ⋃ j ∈ F, star (B j) := by
  classical
  induction F using Finset.induction_on with
  | empty => ext u; simp [star]
  | @insert j F _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, star_union, ih]

/-- The empty set has empty trace. -/
theorem star_empty : star (∅ : Set D) = ∅ := by
  ext u
  simp [star]

/-- A free ultrafilter contains no finite set. -/
theorem infinite_of_mem_star {A : Set D} {u : Y} (h : u ∈ star A) : A.Infinite := by
  intro hA
  obtain ⟨n, _, hn⟩ := Ultrafilter.eq_pure_of_finite_mem hA (show A ∈ u.val from h)
  exact u.property.1 ⟨n, hn.symm⟩

/-- Subsets of row-finite sets are row-finite. -/
theorem row_mono {A B : Set D} (hB : IsRowFinite B) (h : A ⊆ B) : IsRowFinite A :=
  fun n ↦ (hB n).subset fun _ hx ↦ h hx

/-- A row-finite set is countable. -/
theorem row_countable {A : Set D} (hA : IsRowFinite A) : A.Countable := by
  refine (countable_iUnion fun n ↦ ((hA n).countable.image (Prod.mk n))).mono ?_
  rintro ⟨n, i⟩ h
  exact mem_iUnion.mpr ⟨n, i, h, rfl⟩

/-- Each infinite row-finite set contributes a nonempty patch. -/
theorem star_nonempty {A : Set D} (hA : IsRowFinite A) (hi : A.Infinite) :
    (star A).Nonempty := by
  have := hi.cofinite_inf_principal_neBot
  let u := Ultrafilter.of (cofinite ⊓ 𝓟 A)
  have hu : (u : Filter D) ≤ cofinite := (Ultrafilter.of_le _).trans inf_le_left
  have hm : A ∈ u := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self A))
  refine ⟨⟨u, ?_, A, hA, hm⟩, hm⟩
  rintro ⟨n, hn⟩
  have h := hu (finite_singleton n).compl_mem_cofinite
  rw [← hn] at h
  simp at h

/-- The star of a row-finite set is compact. -/
theorem compact_star {A : Set D} (hA : IsRowFinite A) : IsCompact (star A) := by
  have he : Subtype.val '' star A =
      {u : Ultrafilter D | A ∈ u} ∩ (range (pure : D → Ultrafilter D))ᶜ := by
    ext u
    constructor
    · rintro ⟨v, h, rfl⟩
      exact ⟨h, v.property.1⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨u, h', A, hA, h⟩, h, rfl⟩
  have hp : IsOpen (range (pure : D → Ultrafilter D)) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x, rfl⟩
    refine mem_of_superset ((ultrafilter_isOpen_basic {x}).mem_nhds (by simp)) ?_
    intro u hu
    obtain ⟨n, _, hn⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton x)
      (show {x} ∈ u from hu)
    exact ⟨n, hn.symm⟩
  rw [Subtype.isCompact_iff, he]
  exact ((ultrafilter_isClosed_basic A).inter hp.isClosed_compl).isCompact

/-- Star neighbourhoods may be chosen inside any given discrete support. -/
theorem star_nhds {u : Y} {s : Set Y} (hs : s ∈ 𝓝 u) {A : Set D} (hu : u ∈ star A) :
    ∃ B ⊆ A, u ∈ star B ∧ star B ⊆ s := by
  obtain ⟨_, ⟨_, ⟨B, rfl⟩, rfl⟩, hB, h⟩ :=
    (ultrafilterBasis_is_basis.induced (Subtype.val : Y → Ultrafilter D)).mem_nhds_iff.mp hs
  refine ⟨A ∩ B, inter_subset_left, ?_, ?_⟩
  · rw [star_inter]
    exact ⟨hu, hB⟩
  · exact (star_mono inter_subset_right).trans h

/-- The label specified by membership of an ordinary subset in the ultrafilter. -/
noncomputable def label (A : Set D) (u : Y) : Bool := by
  classical
  exact decide (u ∈ star A)

/-- Evaluation of a label. -/
theorem label_true (A : Set D) (u : Y) : label A u = true ↔ u ∈ star A := by
  simp [label]

/-- Every label is locally constant. -/
theorem local_label (A : Set D) (s : Set Y) : Local s (label A) := by
  intro x _
  by_cases h : x ∈ star A
  · filter_upwards [(clopen_star A).isOpen.mem_nhds h] with y hy
    rw [(label_true _ _).mpr hy, (label_true _ _).mpr h]
  · filter_upwards [(clopen_star A).isClosed.isOpen_compl.mem_nhds h] with y hy
    simp [label, h, show y ∉ star A from hy]

/-- Every locally constant binary function on a compact basic set has a representative
supported there. -/
theorem representative {A : Set D} (hA : IsRowFinite A)
    {f : Y → Bool} (hf : Local (star A) f) : ∃ B ⊆ A, EqOn (label B) f (star A) := by
  classical
  have h (x : star A) : ∃ B ⊆ A, x.val ∈ star B ∧ star B ⊆ {y | f y = f x.val} :=
    star_nhds (hf x.val x.property) x.property
  choose B hB hm hc using h
  obtain ⟨F, hF⟩ := (compact_star hA).elim_finite_subcover
    (fun x ↦ star (B x)) (fun _ ↦ (clopen_star _).isOpen)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hm _⟩)
  let G := F.filter fun x ↦ f x.val = true
  refine ⟨⋃ x ∈ G, B x, iUnion₂_subset fun x _ ↦ hB x, ?_⟩
  intro y hy
  apply Bool.eq_iff_iff.mpr
  rw [label_true, star_biUnion]
  constructor
  · intro h
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp h
    exact (show f y = f x.val from hc x hyx).trans (Finset.mem_filter.mp hx).2
  · intro h
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hF hy)
    exact mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,
      (show f y = f x.val from hc x hyx).symm.trans h⟩, hyx⟩

private theorem extend_sequence (A : ℕ → Set D) (hA : ∀ n, IsRowFinite (A n))
    {f : Y → Bool} (hf : ∀ n, Local (star (A n)) f) :
    ∃ B : Set D, ∀ n, EqOn (label B) f (star (A n)) := by
  choose P hP hp using fun n ↦ representative (hA n) (hf n)
  let N (n : ℕ) := A n \ P n
  let F (n : ℕ) := Finset.range (n + 1)
  let B := ⋃ n, P n \ ⋃ k ∈ F n, N k
  have hpos (n : ℕ) (x : Y) (h : x ∈ star (P n)) : f x = true :=
    (hp n (star_mono (hP n) h)).symm.trans ((label_true _ _).mpr h)
  have hneg (n : ℕ) (x : Y) (h : x ∈ star (N n)) : f x ≠ true := by
    rw [show N n = A n \ P n from rfl, star_sdiff] at h
    exact fun he ↦ h.2 ((label_true _ _).mp ((hp n h.1).trans he))
  refine ⟨B, fun n x hx ↦ Bool.eq_iff_iff.mpr ?_⟩
  rw [label_true]
  constructor
  · intro h
    by_contra hn
    have hNx : x ∈ star (N n) := by
      rw [show N n = A n \ P n from rfl, star_sdiff]
      exact ⟨hx, fun h ↦ hn (hpos n x h)⟩
    have hs : B ∩ N n ⊆ ⋃ k ∈ F n, P k := by
      rintro y ⟨hy, hym⟩
      obtain ⟨k, hk, hk'⟩ := mem_iUnion.mp hy
      have hkn : k < n := lt_of_not_ge fun hle ↦
        hk' (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hym⟩)
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hkn), hk⟩
    have ht := star_mono hs (show x ∈ star (B ∩ N n) from by rw [star_inter]; exact ⟨h, hNx⟩)
    rw [star_biUnion] at ht
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp ht
    exact hn (hpos k x hk)
  · intro h
    refine star_mono (subset_iUnion (fun n ↦ P n \ ⋃ k ∈ F n, N k) n) ?_
    rw [star_sdiff, star_biUnion]
    refine ⟨(label_true _ _).mp ((hp n hx).trans h), fun ht ↦ ?_⟩
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp ht
    exact hneg k x hk h

/-- A locally constant function on the union of countably many compact basic sets
extends to a single label on the entire remainder. -/
theorem extend_countable {J : Type} [Countable J] (A : J → Set D)
    (hA : ∀ j, IsRowFinite (A j)) {f : Y → Bool} (hf : ∀ j, Local (star (A j)) f) :
    ∃ B : Set D, ∀ j, EqOn (label B) f (star (A j)) := by
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨∅, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨B, hB⟩ := extend_sequence (A ∘ e) (fun n ↦ hA (e n)) (fun n ↦ hf (e n))
  refine ⟨B, fun j ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he j
  exact hB n

end TopologyByExample.OpenProblems.CondensedTopology.DoubleCover
