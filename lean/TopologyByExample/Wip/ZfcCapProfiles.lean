/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.RoyLatticeUltrafilterAttachment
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

open Slices.ConnectednessSeparationCovering.Candidates UltrafilterCap

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique4 : ∀ j : Fin 934,
    candidates j 2 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = false →
    candidates j 27 = false →
    rowValue j = 590851 := by decide +kernel

/-- The 28 signed coordinates of FanCap NaturalsContinuumPower. -/
theorem row4 :
    (fun i ↦ topologyRow (FanCap NaturalsContinuumPower) (projection i)) =
      fun i ↦ (590851 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (FanCap NaturalsContinuumPower)
  have h2 : candidates j 2 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_t2
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (FanCap NaturalsContinuumPower))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_hasDispersionPoint
  have h18 : candidates j 18 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_stronglyConnected_fan
  have h27 : candidates j 27 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_countablyMetacompact_sum _
      NaturalsPowerMetacompact.not_countablyMetacompactContinuum
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique4 j h2 h16 h17 h18 h27)

assert_standard_axioms row4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique5 : ∀ j : Fin 934,
    candidates j 2 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = false →
    candidates j 27 = true →
    rowValue j = 134808579 := by decide +kernel

/-- The 28 signed coordinates of FanCap PUnit.{1}. -/
theorem row5 :
    (fun i ↦ topologyRow (FanCap PUnit.{1}) (projection i)) =
      fun i ↦ (134808579 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (FanCap PUnit.{1})
  have h2 : candidates j 2 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_t2
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (FanCap PUnit.{1}))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_hasDispersionPoint
  have h18 : candidates j 18 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_stronglyConnected_fan
  have h27 : candidates j 27 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact countablyMetacompact_fan
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique5 j h2 h16 h17 h18 h27)

assert_standard_axioms row5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique6 : ∀ j : Fin 934,
    candidates j 2 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = false →
    candidates j 13 = false →
    rowValue j = 852995 := by decide +kernel

/-- The 28 signed coordinates of RoyCap NaturalsContinuumPower. -/
theorem row6 :
    (fun i ↦ topologyRow (RoyCap NaturalsContinuumPower) (projection i)) =
      fun i ↦ (852995 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (RoyCap NaturalsContinuumPower)
  have h2 : candidates j 2 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_t2
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (RoyCap NaturalsContinuumPower))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : StronglyConnectedSpace (RoyCap NaturalsContinuumPower))
  have h27 : candidates j 27 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_countablyMetacompact_sum _
      NaturalsPowerMetacompact.not_countablyMetacompactContinuum
  have h13 : candidates j 13 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_locallyConnected_roy
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique6 j h2 h16 h17 h18 h27 h13)

assert_standard_axioms row6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate the finite classification table inside the kernel.
private theorem unique7 : ∀ j : Fin 934,
    candidates j 2 = false →
    candidates j 16 = true →
    candidates j 17 = false →
    candidates j 18 = true →
    candidates j 27 = true →
    candidates j 13 = false →
    rowValue j = 135070723 := by decide +kernel

/-- The 28 signed coordinates of RoyCap PUnit.{1}. -/
theorem row7 :
    (fun i ↦ topologyRow (RoyCap PUnit.{1}) (projection i)) =
      fun i ↦ (135070723 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage (RoyCap PUnit.{1})
  have h2 : candidates j 2 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_t2
  have h16 : candidates j 16 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : BiconnectedSpace (RoyCap PUnit.{1}))
  have h17 : candidates j 17 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_hasDispersionPoint
  have h18 : candidates j 18 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact (inferInstance : StronglyConnectedSpace (RoyCap PUnit.{1}))
  have h27 : candidates j 27 = true := by
    rw [← hj]
    apply @decide_eq_true _ (Classical.propDecidable _)
    exact countablyMetacompact_roy
  have h13 : candidates j 13 = false := by
    rw [← hj]
    apply @decide_eq_false _ (Classical.propDecidable _)
    exact not_locallyConnected_roy
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique7 j h2 h16 h17 h18 h27 h13)

assert_standard_axioms row7

end TopologyByExample.ZfcStudyProfiles
