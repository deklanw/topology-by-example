/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterVectorsDowkerFibres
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
private theorem unique12 : ∀ j : Fin 934,
    candidates j 2 = true →
    candidates j 3 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = false →
    rowValue j = 852999 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterVectors.RudinResolution. -/
theorem row12 :
    (fun i ↦ topologyRow (UltrafilterVectors.RudinResolution) (projection i)) =
      fun i ↦ (852999 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterVectors.RudinResolution)
  have h2 : candidates j 2 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.t2Space
  have h3 : candidates j 3 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.not_t25Space
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.biconnectedSpace
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.stronglyConnectedSpace
  have h27 : candidates j 27 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterVectors.RudinResolution.not_countablyMetacompactSpace
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique12 j h2 h3 h16 h17 h18 h27)

assert_standard_axioms row12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique13 : ∀ j : Fin 934,
    candidates j 2 = true →
    candidates j 3 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = true →
    rowValue j = 135070727 := by decide +kernel

/-- The 28 signed coordinates of UltrafilterVectors.Space. -/
theorem row13 :
    (fun i ↦ topologyRow (UltrafilterVectors.Space) (projection i)) =
      fun i ↦ (135070727 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (UltrafilterVectors.Space)
  have h2 : candidates j 2 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : T2Space (UltrafilterVectors.Space))
  have h3 : candidates j 3 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterVectors.not_t25Space
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (UltrafilterVectors.Space))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact UltrafilterVectors.not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : StronglyConnectedSpace (UltrafilterVectors.Space))
  have h27 : candidates j 27 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : CountablyMetacompactSpace (UltrafilterVectors.Space))
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique13 j h2 h3 h16 h17 h18 h27)

assert_standard_axioms row13

end TopologyByExample.ZfcStudyProfiles
