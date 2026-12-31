/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnCH
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnStatement
import TopologyByExample.Crosswalk.AssertDecl
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnBridge
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnCohen
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnSyntax

/-!
# Closed maps and σ-point-discrete sn-networks under two consistent hypotheses

The continuum hypothesis gives the positive answer to TBE-OP-11802.
A joint hypothesis on cardinal arithmetic, short traces and simultaneous
splitting holds in a Cohen extension and gives a counterexample.
The two model certificates concern the respective hypotheses.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

public noncomputable section

namespace TopologyByExample.OpenProblems.CondensedTopology

/-- A Cohen model of the hypothesis used for the counterexample. -/
def op11802CohenConsistent :
    Forcing.ConsistentWithZFC (Forcing.Sn.Hypothesis (Set.univ : Set ZFSet.{0})) :=
  Classical.choice <| by
    obtain ⟨φ, hs, he⟩ := Forcing.Sn.exists_sentence
    obtain ⟨N, hN⟩ := Forcing.Sn.exists_model.{0}
    exact ⟨⟨φ, hs, he Set.univ, N, (he N.carrier).mpr hN⟩⟩

/-- Under the Cohen hypothesis, there is a closed continuous surjection
onto a convergent sequence with no compact lift. -/
theorem not_op11802_of_cohen (h : Forcing.Sn.Hypothesis (Set.univ : Set ZFSet.{0})) :
    ¬ HausdorffClosedMapSnNetworkCompactCovering :=
  (Forcing.Sn.exists_diagram h).some.counterexample

/-- The same Hausdorff counterexample also answers the version without
explicit Hausdorff hypotheses, TBE-OP-4371, in the negative. -/
theorem not_op4371_of_cohen (h : Forcing.Sn.Hypothesis (Set.univ : Set ZFSet.{0})) :
    ¬ SpmAndArxivSurveys.LinZhangClosedMapRegularSigmaPointDiscreteSnCompactCovering := by
  intro h₁
  apply not_op11802_of_cohen h
  intro X Y _ _ _ _ f
  exact h₁ X Y f

/-- Two certified consistent hypotheses give opposite answers to TBE-OP-11802. -/
def op11802Split : Forcing.SplitByConsistentHypotheses
    HausdorffClosedMapSnNetworkCompactCovering where
  pos := Cardinal.continuum.{0} = Cardinal.aleph 1
  neg := Forcing.Sn.Hypothesis (Set.univ : Set ZFSet.{0})
  posConsistent := Forcing.chIndependentOfZFC.toConsistentWithZFC
  negConsistent := op11802CohenConsistent
  of_pos := op11802_of_ch
  not_of_neg := not_op11802_of_cohen

assert_standard_axioms op11802CohenConsistent
assert_standard_axioms not_op11802_of_cohen
assert_standard_axioms not_op4371_of_cohen
assert_standard_axioms op11802Split

end TopologyByExample.OpenProblems.CondensedTopology
