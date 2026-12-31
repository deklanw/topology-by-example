/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Separation.CompletelyRegular
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.RankDefs
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.Stationary

/-!
# Testing ordinal ranks with sequences in the discrete first uncountable ordinal

Code a sequence by strict comparison of its entries. Equal entries are deleted at
the same stage, so a sequence with range an ordinal has exactly that exhaustion
rank. The ranges realised on any dense Gδ set inside any nonempty open set meet
every stationary set. This prevents the test for a stationary costationary set
of ranks from having the Baire property.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Ordinal

namespace TopologyByExample.OpenProblems.CondensedTopology

section Sequences

variable {D : Type} (v : D → Ordinal.{0})

/-- The relation on the indices of a sequence given by strict comparison of the values. -/
noncomputable def sequenceRelation (x : ℕ → D) : RelCode :=
  fun p ↦ decide (v (x p.1) < v (x p.2))

/-- For an enumeration of an initial segment, every value disappears at the successor
of that value, regardless of repetitions. -/
theorem deleted_sequenceRelation_iff {δ : Ordinal.{0}} {x : ℕ → D}
    (hx : range (v ∘ x) = Iio δ) (α : Ordinal.{0}) (n : ℕ) :
    Deleted (sequenceRelation v x) α n ↔ v (x n) < α := by
  induction α using WellFoundedLT.induction generalizing n with
  | ind α ih =>
    rw [deleted_iff]
    simp only [sequenceRelation, decide_eq_true_eq]
    constructor
    · rintro ⟨β, hβα, hβ⟩
      suffices v (x n) ≤ β from this.trans_lt hβα
      by_contra! h
      have hn : v (x n) < δ := by
        change v (x n) ∈ Iio δ
        rw [← hx]
        exact mem_range_self (f := v ∘ x) n
      obtain ⟨m, hm : v (x m) = β⟩ := hx.symm ▸ (show β ∈ Iio δ from h.trans hn)
      exact (ih β hβα m |>.mp (hβ m (hm.trans_lt h))).ne hm
    · intro hn
      exact ⟨_, hn, fun m hmn ↦ (ih _ hn m).mpr hmn⟩

/-- The rank test reads the range of a sequence whenever that range is an initial segment. -/
theorem sequenceRelation_mem_rankSet {δ : Ordinal.{0}} {x : ℕ → D}
    (hx : range (v ∘ x) = Iio δ) (S : Set Ordinal.{0}) :
    sequenceRelation v x ∈ rankSet S ↔ δ ∈ S := by
  have doneAt (α : Ordinal.{0}) : (∀ n, Deleted (sequenceRelation v x) α n) ↔ δ ≤ α := by
    simp only [deleted_sequenceRelation_iff v hx]
    rw [← Iio_subset_Iio_iff, ← hx, range_subset_iff]
    rfl
  change (∃ α ∈ S, (∀ n, Deleted (sequenceRelation v x) α n) ∧
    ∀ β < α, ¬ ∀ n, Deleted (sequenceRelation v x) β n) ↔ _
  simp only [doneAt, not_le]
  constructor
  · rintro ⟨α, hα, hδα, h⟩
    exact le_antisymm hδα (le_of_not_gt fun hlt ↦ lt_irrefl _ (h δ hlt)) ▸ hα
  · exact fun h ↦ ⟨δ, h, le_rfl, fun _ hβ ↦ hβ⟩

variable [TopologicalSpace D] [DiscreteTopology D]

/-- Only two coordinates are consulted to decide each comparison. -/
theorem continuous_sequenceRelation : Continuous (sequenceRelation v) := by
  apply continuous_pi
  intro p
  let f : D × D → Bool := fun d ↦ decide (v d.1 < v d.2)
  have he (n : ℕ) : Continuous (fun y : ℕ → D ↦ y n) := continuous_apply n
  exact (continuous_of_discreteTopology (f := f)).comp
    ((he p.1).prodMk (he p.2))

open PiNat in
/-- In a sequence space over a countable discrete alphabet, a generic sequence
visits every letter. -/
theorem residual_surjections [Countable D] :
    {x : ℕ → D | Surjective x} ∈ residual (ℕ → D) := by
  have visits (d : D) : {x : ℕ → D | ∃ n, x n = d} ∈ residual (ℕ → D) := by
    apply residual_of_dense_open
    · rw [ofPred_exists]
      exact isOpen_iUnion fun n ↦
        (isOpen_discrete ({d} : Set D)).preimage
          (show Continuous (fun y : ℕ → D ↦ y n) from continuous_apply n)
    · rw [dense_iff_inter_open]
      rintro U hU ⟨x, hx⟩
      obtain ⟨_, ⟨y, n, rfl⟩, -, hsub⟩ :=
        (isTopologicalBasis_cylinders fun _ ↦ D).exists_subset_of_mem_open hx hU
      exact ⟨update y n d, hsub (update_mem_cylinder y n d), n, update_self n d y⟩
  rw [show {x : ℕ → D | Surjective x} = ⋂ d : D, {x : ℕ → D | ∃ n, x n = d} by
    ext x
    simp [Surjective]]
  exact countable_iInter_mem.mpr visits

open PiNat in
/-- Every finite word extends to a point in any given dense set. -/
private theorem exists_extension [Nonempty D] {G : Set (ℕ → D)} (hd : Dense G)
    (n : ℕ) (t : Fin n → D) : ∃ y ∈ G, ∀ k : Fin n, y k = t k := by
  let x (i : ℕ) := if hi : i < n then t ⟨i, hi⟩ else Classical.arbitrary D
  obtain ⟨y, hy, hyG⟩ := hd.inter_open_nonempty (cylinder x n)
    (isOpen_cylinder _ x n) ⟨x, self_mem_cylinder _ _⟩
  refine ⟨y, hyG, fun k ↦ ?_⟩
  rw [mem_cylinder_iff.mp hy k k.isLt]
  simp [x]

end Sequences

section OrdinalSequences

/-- Discrete topology on the alphabet of countable ordinals used by the test space. -/
local instance : TopologicalSpace CTOrd := ⊥
local instance : DiscreteTopology CTOrd := ⟨rfl⟩

open PiNat in
/-- In the intersection of a dense Gδ and a nonempty open set, a sequence enumerates an
initial segment whose order type lies in a prescribed stationary set. -/
private theorem CTStationary.exists_range {S : Set Ordinal.{0}} (hS : CTStationary S)
    {G U : Set (ℕ → CTOrd)} (hg : IsGδ G) (hd : Dense G) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U ∩ G, ∃ δ ∈ S, range (fun n ↦ (x n : Ordinal)) = Iio δ := by
  obtain ⟨x, hx⟩ := hne
  let : Nonempty CTOrd := ⟨x 0⟩
  choose F hFG hFt using exists_extension hd
  let R (i n : ℕ) (t : Fin n → CTOrd) := if i = 0 then x else F n t
  obtain ⟨δ, hδ, -, hδω, hc⟩ := hS.closed R _ (CTOrd.lt_omega_one (x 0))
  -- The smaller alphabet includes all letters of x and is closed under the chosen extensions.
  let D := {d : CTOrd // (d : Ordinal) < δ}
  have : Countable D := CTOrd.countable_below hδω
  let e (y : ℕ → D) : ℕ → CTOrd := fun n ↦ (y n).val
  have he : Continuous e :=
    continuous_pi fun n ↦ continuous_subtypeVal.comp
      (show Continuous (fun y : ℕ → D ↦ y n) from continuous_apply n)
  have hU : (e ⁻¹' U).Nonempty := by
    have h (n : ℕ) : (x n : Ordinal) < δ := hc 0 0 Fin.elim0 (fun i ↦ i.elim0) n
    exact ⟨fun n ↦ ⟨x n, h n⟩, hx⟩
  have hG : Dense (e ⁻¹' G) := by
    rw [dense_iff_inter_open]
    rintro V hV ⟨z, hz⟩
    obtain ⟨_, ⟨y, n, rfl⟩, -, hsub⟩ :=
      (isTopologicalBasis_cylinders fun _ ↦ D).exists_subset_of_mem_open hz hV
    let t (i : Fin n) : CTOrd := (y i).val
    have h (k : ℕ) : (F n t k : Ordinal) < δ :=
      hc 1 n t (fun i ↦ (y i).property) k
    refine ⟨fun k ↦ ⟨F n t k, h k⟩, hsub ?_, hFG n t⟩
    exact fun i hi ↦ Subtype.ext (hFt n t ⟨i, hi⟩)
  -- Baire category in the smaller sequence space supplies a surjection in the trace of G.
  have hres := inter_mem (residual_of_dense_Gδ (hg.preimage he) hG)
    (residual_surjections (D := D))
  obtain ⟨y, hyU, hyG, hy⟩ :=
    (dense_of_mem_residual hres).inter_open_nonempty _ (hu.preimage he) hU
  refine ⟨e y, ⟨hyU, hyG⟩, δ, hδ, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (y n).property
  · intro α hα
    obtain ⟨d, rfl⟩ := CTOrd.exists_eq (lt_trans hα hδω)
    obtain ⟨n, hn⟩ := hy ⟨d, hα⟩
    exact ⟨n, by simp [e, hn]⟩

/-- A stationary costationary choice of exhaustion ranks fails a Tychonoff test. -/
theorem exists_nonBaire_rankTest {S : Set Ordinal.{0}} (hS : CTStationary S)
    (hSc : CTStationary Sᶜ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (f : Y → RelCode),
      Continuous f ∧ ¬ BaireMeasurableSet (f ⁻¹' rankSet S) := by
  let v (d : CTOrd) : Ordinal := d
  refine ⟨ℕ → CTOrd, inferInstance, inferInstance, sequenceRelation v,
    continuous_sequenceRelation v, ?_⟩
  intro h
  obtain ⟨U, hu, he⟩ := h.residualEq_isOpen
  obtain ⟨G, hg, hd, hGU⟩ := eventually_residual.mp (eventuallyEqSet_iff.mp he)
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have : Nonempty CTOrd := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
    obtain ⟨x, ⟨-, hx⟩, δ, hδ, hr⟩ := hS.exists_range hg hd isOpen_univ univ_nonempty
    exact (hGU x hx).mp ((sequenceRelation_mem_rankSet v (x := x) hr S).mpr hδ)
  · obtain ⟨x, ⟨hxU, hx⟩, δ, hδ, hr⟩ := hSc.exists_range hg hd hu hU
    exact hδ ((sequenceRelation_mem_rankSet v (x := x) hr S).mp ((hGU x hx).mpr hxU))

end OrdinalSequences

end TopologyByExample.OpenProblems.CondensedTopology
