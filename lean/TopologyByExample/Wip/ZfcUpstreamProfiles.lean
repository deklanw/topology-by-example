/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01
public import TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02
public import TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04
public import TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05
public import TopologyByExample.Wip.ZfcScatteredCorollary

/-!
# Five existing witness profiles and two scattered-space exclusions

The integer in each statement encodes the 28 Boolean coordinates, least significant bit first.
The witnesses and their proofs come from the corresponding study certificates.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.ZfcStudyProfiles

open Slices.ConnectednessSeparationCovering.Witnesses

/-- Existence of a space with study profile 8389761. -/
theorem existingRow1 :
    ∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (8389761 : Nat).testBit i.val) :=
  Shard01.existsRow346

assert_standard_axioms existingRow1

/-- Existence of a space with study profile 984067. -/
theorem existingRow8 :
    ∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (984067 : Nat).testBit i.val) :=
  Shard04.existsRow458

assert_standard_axioms existingRow8

/-- Existence of a space with study profile 984071. -/
theorem existingRow14 :
    ∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (984071 : Nat).testBit i.val) :=
  Shard05.existsRow525

assert_standard_axioms existingRow14

/-- Existence of a space with study profile 135201799. -/
theorem existingRow15 :
    ∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (135201799 : Nat).testBit i.val) :=
  Shard02.existsRow526

assert_standard_axioms existingRow15

/-- Existence of a space with study profile 984079. -/
theorem existingRow20 :
    ∃ X : Type, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (984079 : Nat).testBit i.val) :=
  Shard05.existsRow571

assert_standard_axioms existingRow20

universe u

private theorem excluded_scattered (v : Nat) (h8 : v.testBit 8 = true)
    (h10 : v.testBit 10 = true) (h11 : v.testBit 11 = false) (h23 : v.testBit 23 = true) :
    ¬ ∃ X : Type u, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ v.testBit i.val) := by
  rintro ⟨X, t, h⟩
  have pos (i : Fin 28) (hi : v.testBit i.val = true) : Core.studyProperty X i :=
    (@decide_eq_true_eq _ (Classical.propDecidable _)).mp ((congrFun h i).trans hi)
  let : CompletelyNormalSpace X := pos 8 h8
  let : PreconnectedSpace X := pos 10 h10
  let : ScatteredSpace X := pos 23 h23
  have hp : Core.studyProperty X 11 :=
    pathPreconnectedSpace_of_completelyNormal_preconnected_scattered
  exact Bool.noConfusion ((Core.dec_true hp).symm.trans ((congrFun h 11).trans h11))

/-- No space has study profile 8390017. -/
theorem excludedRow2 :
    ¬ ∃ X : Type u, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (8390017 : Nat).testBit i.val) :=
  excluded_scattered 8390017 rfl rfl rfl rfl

assert_standard_axioms excludedRow2

/-- No space has study profile 142607745. -/
theorem excludedRow3 :
    ¬ ∃ X : Type u, ∃ t : TopologicalSpace X,
      @Core.studyRow X t = (fun i ↦ (142607745 : Nat).testBit i.val) :=
  excluded_scattered 142607745 rfl rfl rfl rfl

assert_standard_axioms excludedRow3

end TopologyByExample.ZfcStudyProfiles
