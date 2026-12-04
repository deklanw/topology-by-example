/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeResolutions

/-!
# Dowker fibres in the ultrafilter corkscrew tree

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.UltrafilterCorkTree.RudinResolution

/-- The resolution is regular. -/
theorem regularSpace : RegularSpace RudinResolution :=
  rudin_profile.1

/-- Every continuous real function is constant. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace RudinResolution :=
  rudin_profile.2.2.1

/-- Two nondegenerate connected sets share a pole. -/
theorem biconnectedSpace : BiconnectedSpace RudinResolution :=
  rudin_profile.2.2.2.1

/-- No single deletion destroys all nondegenerate connected subsets. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint RudinResolution :=
  rudin_profile.2.2.2.2.1

/-- A closed Dowker subspace obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RudinResolution :=
  rudin_profile.2.2.2.2.2.1

/-- Two distinct poles survive the resolution. -/
theorem not_subsingleton : ¬Subsingleton RudinResolution :=
  rudin_profile.2.2.2.2.2.2

instance : Nontrivial RudinResolution := not_subsingleton_iff_nontrivial.mp not_subsingleton

end TopologyByExample.UltrafilterCorkTree.RudinResolution
