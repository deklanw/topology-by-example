/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeResolutions
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeExample
public import TopologyByExample.Spaces.UltrafilterRoyTree
public import TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage

/-!
# Exact profiles in the connectedness, separation and covering study

Each listed combination of checked signs selects exactly one of the possible
28-bit rows. The finite uniqueness tests run in the kernel.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.ZfcStudyProfiles

open Slices.ConnectednessSeparationCovering.Candidates

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique18 : ∀ j : Fin 934,
    candidates j 3 = true →
    candidates j 5 = false →
    candidates j 18 = true →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 27 = false →
    rowValue j = 853007 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterCorkTree.IrregularRudinResolution. -/
theorem row18 :
    (fun i ↦ topologyRow (UltrafilterCorkTree.IrregularRudinResolution) (projection i)) =
      fun i ↦ (853007 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterCorkTree.IrregularRudinResolution)
  have h3 : candidates j 3 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.1
  have h5 : candidates j 5 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.2.1
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.2.2.1
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.2.2.2.1
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.2.2.2.2.1
  have h27 : candidates j 27 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.irregular_rudin_profile.2.2.2.2.2.1
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique18 j h3 h5 h18 h16 h17 h27)

assert_standard_axioms row18

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique19 : ∀ j : Fin 934,
    candidates j 3 = true →
    candidates j 5 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = true →
    rowValue j = 135070735 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterRoyTree.Space. -/
theorem row19 :
    (fun i ↦ topologyRow (UltrafilterRoyTree.Space) (projection i)) =
      fun i ↦ (135070735 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterRoyTree.Space)
  have h3 : candidates j 3 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : T25Space (UltrafilterRoyTree.Space))
  have h5 : candidates j 5 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterRoyTree.not_regularSpace
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (UltrafilterRoyTree.Space))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterRoyTree.not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : StronglyConnectedSpace (UltrafilterRoyTree.Space))
  have h27 : candidates j 27 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : CountablyMetacompactSpace (UltrafilterRoyTree.Space))
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique19 j h3 h5 h16 h17 h18 h27)

assert_standard_axioms row19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique23 : ∀ j : Fin 934,
    candidates j 5 = true →
    candidates j 18 = true →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 27 = false →
    rowValue j = 853039 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterCorkTree.RudinResolution. -/
theorem row23 :
    (fun i ↦ topologyRow (UltrafilterCorkTree.RudinResolution) (projection i)) =
      fun i ↦ (853039 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterCorkTree.RudinResolution)
  have h5 : candidates j 5 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.rudin_profile.1
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.rudin_profile.2.2.1
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.rudin_profile.2.2.2.1
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.rudin_profile.2.2.2.2.1
  have h27 : candidates j 27 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.rudin_profile.2.2.2.2.2.1
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique23 j h5 h18 h16 h17 h27)

assert_standard_axioms row23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique24 : ∀ j : Fin 934,
    candidates j 3 = true →
    candidates j 5 = true →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = true →
    candidates j 4 = false →
    rowValue j = 135070767 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterCorkTree.Space. -/
theorem row24 :
    (fun i ↦ topologyRow (UltrafilterCorkTree.Space) (projection i)) =
      fun i ↦ (135070767 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterCorkTree.Space)
  have h3 : candidates j 3 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : T25Space (UltrafilterCorkTree.Space))
  have h5 : candidates j 5 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : RegularSpace (UltrafilterCorkTree.Space))
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (UltrafilterCorkTree.Space))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : StronglyConnectedSpace (UltrafilterCorkTree.Space))
  have h27 : candidates j 27 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterCorkTree.countablyMetacompactSpace
  have h4 : candidates j 4 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    intro h
    have : FunctionallyHausdorffSpace UltrafilterCorkTree.Space := h
    exact not_subsingleton (α := UltrafilterCorkTree.Space)
      subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique24 j h3 h5 h16 h17 h18 h27 h4)

assert_standard_axioms row24

end TopologyByExample.ZfcStudyProfiles
