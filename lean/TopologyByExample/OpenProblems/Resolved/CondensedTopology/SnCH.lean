/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.Axioms.Independence.CH
public import TopologyByExample.OpenProblems.CondensedTopology.CompactCovering
import TopologyByExample.Crosswalk.AssertDecl
import TopologyByExample.OpenProblems.Resolved.ClosedCompactCovering

/-!
# Closed maps on regular Hausdorff spaces with a σ-point-discrete sn-network

The positive half of TBE-OP-11802 follows from TBE-OP-4371 under the same
continuum hypothesis.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

open Cardinal

namespace TopologyByExample.OpenProblems.CondensedTopology

/-- Under CH every such map is compact-covering. -/
public theorem op11802_of_ch (h : continuum.{0} = ℵ₁) :
    HausdorffClosedMapSnNetworkCompactCovering := by
  intro X Y _ _ _ _ f
  exact Resolved.ClosedCompactCovering.op4371_of_ch h X Y f

assert_standard_axioms op11802_of_ch

end TopologyByExample.OpenProblems.CondensedTopology
