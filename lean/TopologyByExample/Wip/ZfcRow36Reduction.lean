/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage
public import TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessCore

/-!
# Completely metrizable biconnected spaces without dispersion points

For a fixed space the complete 28-coordinate profile with value 235472895 is equivalent
to nontriviality, complete metrizability, biconnectedness and absence of a dispersion point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.ZfcStudyProfiles

open Slices.ConnectednessSeparationCovering.Candidates
open Slices.ConnectednessSeparationCovering.Witnesses
open TopologicalSpace

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Evaluate every row of the table of possible profiles inside the kernel.
private theorem unique36 : ∀ j, candidates j 16 = true → candidates j 17 = false →
    candidates j 24 = false → candidates j 26 = true → rowValue j = 235472895 := by decide +kernel

/-- Four intrinsic properties characterise the complete profile on any space. -/
theorem row36_iff (X : Type*) [TopologicalSpace X] :
    (Core.studyRow X = fun i ↦ (235472895 : ℕ).testBit i.val) ↔
    Nontrivial X ∧ IsCompletelyMetrizableSpace X ∧ BiconnectedSpace X ∧ ¬HasDispersionPoint X := by
  constructor
  · intro h
    have pos (i : Fin 28) (hi : (235472895 : ℕ).testBit i.val = true) : Core.studyProperty X i :=
      (@decide_eq_true_eq _ (Classical.propDecidable _)).mp ((congrFun h i).trans hi)
    have neg (i : Fin 28) (hi : (235472895 : ℕ).testBit i.val = false) : ¬Core.studyProperty X i :=
      (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mp ((congrFun h i).trans hi)
    have hn : Nontrivial X := by
      rcases subsingleton_or_nontrivial X with hsub | hnt
      · exact (neg 24 rfl (inferInstance : DiscreteTopology X)).elim
      · exact hnt
    exact ⟨hn, pos 26 rfl, pos 16 rfl, neg 17 rfl⟩
  · rintro ⟨hnt, hcm, hb, hd⟩
    have hnd : ¬DiscreteTopology X := fun _ ↦ not_subsingleton X
      subsingleton_of_discreteTopology_of_preconnectedSpace
    have heq : Core.studyRow X = (fun i ↦ topologyRow X (projection i)) := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨j,hj⟩ := topology_coverage X
    have pos (i : Fin 28) (hi : Core.studyProperty X i) : candidates j i = true := by
      rw [← hj, ← heq]
      exact @decide_eq_true _ (Classical.propDecidable _) hi
    have neg (i : Fin 28) (hi : ¬Core.studyProperty X i) : candidates j i = false := by
      rw [← hj, ← heq]
      exact @decide_eq_false _ (Classical.propDecidable _) hi
    rw [heq, hj]
    funext i
    exact congrArg (fun n : ℕ ↦ n.testBit i.val)
      (unique36 j (pos 16 hb) (neg 17 hd) (neg 24 hnd) (pos 26 hcm))

assert_standard_axioms row36_iff

/-- Realisability of the profile is equivalent to the dispersion-point existence question
for nontrivial completely metrizable biconnected spaces, with no separability assumption. -/
theorem exists_row36_iff :
    (∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = fun i ↦ (235472895 : ℕ).testBit i.val) ↔
    ∃ X : Type, ∃ t : TopologicalSpace X,
      Nontrivial X ∧ @IsCompletelyMetrizableSpace X t ∧
      @BiconnectedSpace X t ∧ ¬@HasDispersionPoint X t := by
  constructor <;> rintro ⟨X,t,h⟩
  · exact ⟨X,t,(@row36_iff X t).mp h⟩
  · exact ⟨X,t,(@row36_iff X t).mpr h⟩

assert_standard_axioms exists_row36_iff

end TopologyByExample.ZfcStudyProfiles
