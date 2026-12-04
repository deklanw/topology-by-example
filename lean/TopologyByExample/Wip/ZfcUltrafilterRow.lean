/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterAttachment
public import TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage

/-!
# The study profile of the full ultrafilter cap

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.UltrafilterCap

open Slices.ConnectednessSeparationCovering.Candidates

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Check every entry in the verified table of candidate profiles.
private theorem unique_profile : ∀ j, candidates j 1 = true → candidates j 13 = true →
    candidates j 16 = true → candidates j 27 = false → rowValue j = 861187 := by decide +kernel

/-- The complete 28-property profile of the cap, with the first property in bit zero. -/
theorem power_profile :
    (fun i ↦ topologyRow power (projection i)) = fun i ↦ (861187 : ℕ).testBit i.val := by
  obtain ⟨j, hj⟩ := topology_coverage power
  obtain ⟨ht, hl, hb, hm⟩ := power_facts
  have h₁ : candidates j 1 = true := by
    rw [← hj]
    exact @decide_eq_true _ (Classical.propDecidable _) ht
  have h₁₃ : candidates j 13 = true := by
    rw [← hj]
    exact @decide_eq_true _ (Classical.propDecidable _) hl
  have h₁₆ : candidates j 16 = true := by
    rw [← hj]
    exact @decide_eq_true _ (Classical.propDecidable _) hb
  have h₂₇ : candidates j 27 = false := by
    rw [← hj]
    exact @decide_eq_false _ (Classical.propDecidable _) hm
  rw [hj]
  funext i
  exact congrArg (fun n : ℕ ↦ n.testBit i.val) (unique_profile j h₁ h₁₃ h₁₆ h₂₇)

assert_standard_axioms power_profile

end TopologyByExample.UltrafilterCap
