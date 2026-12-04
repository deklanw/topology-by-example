/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeCover
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeSeparation
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeTrace

/-!
# The ultrafilter corkscrew tree

The tree is a regular biconnected space with no dispersion point. It is countably
metacompact, and all continuous real functions on it are constant.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.UltrafilterCorkTree

instance : Nontrivial Space := ⟨.pole 0, .pole 1, fun h ↦ Nat.zero_ne_one (Space.pole.inj h)⟩

end TopologyByExample.UltrafilterCorkTree
