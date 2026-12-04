/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompletelyNormalConnectedScattered
public import TopologyByExample.Theorems.ConnectednessExtremes
public import TopologyByExample.Crosswalk.AssertDecl

/-!
# Paths in completely normal connected scattered spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample

/-- In a completely normal connected scattered space any two points can be joined by a path. -/
theorem pathPreconnectedSpace_of_completelyNormal_preconnected_scattered {X : Type*}
    [TopologicalSpace X] [CompletelyNormalSpace X] [PreconnectedSpace X] [ScatteredSpace X] :
    PathPreconnectedSpace X := by
  let : StronglyConnectedSpace X :=
    stronglyConnectedSpace_of_completelyNormalSpace_preconnectedSpace_scatteredSpace
  let : UltraconnectedSpace X := ultraconnectedSpace_of_normalSpace_of_stronglyConnectedSpace
  infer_instance

assert_standard_axioms pathPreconnectedSpace_of_completelyNormal_preconnected_scattered

end TopologyByExample
