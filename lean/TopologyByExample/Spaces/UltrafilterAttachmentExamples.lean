/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.RoyLatticeUltrafilterAttachment

/-!
# Fan and Roy lattice ultrafilter attachments

In each attachment the extra closed summand is either a single point or the continuum power
of the discrete naturals.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.UltrafilterCap

/-- The fan attachment with an extra marked point. -/
abbrev fanPoint := FanCap PUnit.{1}

/-- The fan attachment with the continuum power of the naturals attached. -/
abbrev fanPower := FanCap NaturalsContinuumPower

/-- The Roy lattice attachment with an extra marked point. -/
abbrev royPoint := RoyCap PUnit.{1}

/-- The Roy lattice attachment with the continuum power of the naturals attached. -/
abbrev royPower := RoyCap NaturalsContinuumPower

/-- A closed continuum power of the naturals precludes countable metacompactness. -/
theorem not_countablyMetacompact_power_summand {Y : Type*} [TopologicalSpace Y] {H : Set Y} :
    ¬ CountablyMetacompactSpace (UltrafilterCap (marks H NaturalsContinuumPower)) :=
  not_countablyMetacompact_sum _ NaturalsPowerMetacompact.not_countablyMetacompactContinuum

end TopologyByExample.UltrafilterCap
