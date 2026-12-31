/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModels
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsBridge
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsStep
public import TopologyByExample.Axioms.Independence.CH
import TopologyByExample.Crosswalk.AssertDecl

/-!
# A split by consistent hypotheses for TBE-OP-11795

CH supplies a Luzin set which passes all compact Hausdorff tests and fails
the identity Polish test. Box reflection in the Miller model gives an
opposite hypothesis. The certificates concern these two hypotheses, with
Lean implications to the catalogue statement and its negation.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

namespace TopologyByExample.OpenProblems.Resolved.CompactBaireTests

open CondensedTopology Forcing Forcing.CompactBaireBoxes

/-- The Miller model certifies the coded box reflection sentence. -/
def reflectionConsistent :
    ConsistentWithZFC (ReflectionIn (Set.univ : Set ZFSet.{0})) :=
  Classical.choice reflection_consistent

/-- TBE-OP-11795 follows from CH, and its negation from simultaneous box reflection. -/
def polishSplit : SplitByConsistentHypotheses CompactHausdorffBaireNotPolishBaire where
  pos := Cardinal.continuum.{0} = Cardinal.aleph 1
  neg := ReflectionIn (Set.univ : Set ZFSet.{0})
  posConsistent := chIndependentOfZFC.toConsistentWithZFC
  negConsistent := reflectionConsistent
  of_pos := polish_of_ch
  not_of_neg := ReflectionIn.not_polish

assert_standard_axioms polish_of_ch
assert_standard_axioms ReflectionIn.not_polish
assert_standard_axioms reflectionConsistent
assert_standard_axioms polishSplit

end TopologyByExample.OpenProblems.Resolved.CompactBaireTests
