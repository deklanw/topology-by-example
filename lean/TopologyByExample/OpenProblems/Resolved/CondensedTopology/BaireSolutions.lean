/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Baire
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BaireTests
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.CompactTest
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.Inject
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.Rank
import TopologyByExample.OpenProblems.Resolved.CondensedTopology.Stationary

/-!
# Separating test spaces for universal Baireness

The exhaustion ranks in a stationary costationary set give one witness.
A test on sequences of countable ordinals fails, and the Stone–Čech
compactification of its domain gives a compact Hausdorff test.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

namespace TopologyByExample.OpenProblems.Resolved.BaireDomains

open CondensedTopology

private theorem separations :
    PolishBaireNotTopologicalBaire ∧ CompactMetrizableBaireNotCompactHausdorffBaire ∧
    PolishBaireNotCompactHausdorffBaire ∧ CompactMetrizableBaireNotTopologicalBaire ∧
    ¬ CompactHausdorffBaireIffCantorCubeBaire := by
  let : PolishSpace RelCode := {}
  obtain ⟨S, hS, hSc⟩ := exists_ctStationary_split
  obtain ⟨Y, t, r, f, hf, hbad⟩ := exists_nonBaire_rankTest hS hSc
  exact baire_separations_of_ccc (rankSet_bairePreimagesFrom S)
    fun h ↦ hbad (h.bairePreimagesFrom Y f hf)

/-- Polish tests do not suffice for all topological domains. -/
public theorem op11791 : PolishBaireNotTopologicalBaire := separations.1

/-- Compact metrizable tests do not suffice for compact Hausdorff domains. -/
public theorem op11793 : CompactMetrizableBaireNotCompactHausdorffBaire := separations.2.1

/-- Polish tests do not suffice for compact Hausdorff domains. -/
public theorem op11794 : PolishBaireNotCompactHausdorffBaire := separations.2.2.1

/-- Compact metrizable tests do not suffice for all topological domains. -/
public theorem op11796 : CompactMetrizableBaireNotTopologicalBaire := separations.2.2.2.1

/-- Even testing all Cantor cubes misses some compact Hausdorff tests. -/
public theorem op11797 : ¬ CompactHausdorffBaireIffCantorCubeBaire := separations.2.2.2.2

end TopologyByExample.OpenProblems.Resolved.BaireDomains
