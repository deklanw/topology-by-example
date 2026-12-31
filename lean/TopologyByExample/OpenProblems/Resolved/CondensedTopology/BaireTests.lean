/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Baire
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import TopologyByExample.Theorems.CountableChainCondition
import TopologyByExample.Theorems.CpExtraDensity

/-!
# Separating universal Baireness tests by the countable chain condition

Polish spaces, compact metrizable spaces and arbitrary Cantor cubes are Baire
spaces satisfying the countable chain condition. A set passing all such tests
but failing a compact Hausdorff test therefore separates all three test classes
from compact Hausdorff spaces.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

public section

open Set TopologicalSpace

namespace TopologyByExample.OpenProblems.CondensedTopology

/-- Convert the countable chain condition for sets of open sets to the indexed form. -/
private theorem countable_index_of_ccc {Y : Type} [TopologicalSpace Y]
    (h : ∀ S : Set (Set Y), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable)
    (ι : Type) (U : ι → Set Y) (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hd : Pairwise fun i j ↦ Disjoint (U i) (U j)) : Countable ι := by
  have hc : (range U).Countable := by
    apply h
    · rintro _ ⟨i, rfl⟩
      exact ⟨ho i, hne i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hd fun e ↦ hij (congrArg U e)
  have : Countable (range U) := hc.to_subtype
  have hi : Function.Injective U := by
    intro i j hij
    by_contra hneij
    obtain ⟨x, hx⟩ := hne i
    exact disjoint_left.mp (hd hneij) hx (hij ▸ hx)
  exact Function.Injective.countable (rangeFactorization_injective.mpr hi)

/-- A single failed compact Hausdorff test and success on all Baire spaces satisfying
the countable chain condition answer Questions 14.1, 14.3, 14.4, 14.6 and 14.9. -/
theorem baire_separations_of_ccc {X : Type} [TopologicalSpace X] [PolishSpace X] {A : Set X}
    (h : ∀ (Y : Type) [TopologicalSpace Y] [BaireSpace Y],
      (∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
        (Pairwise fun i j ↦ Disjoint (U i) (U j)) → Countable ι) → BairePreimagesFrom Y A)
    (hbad : ¬ IsCompactHausdorffUniversallyBaire A) :
    PolishBaireNotTopologicalBaire ∧ CompactMetrizableBaireNotCompactHausdorffBaire ∧
    PolishBaireNotCompactHausdorffBaire ∧ CompactMetrizableBaireNotTopologicalBaire ∧
    ¬ CompactHausdorffBaireIffCantorCubeBaire := by
  have hp : IsPolishUniversallyBaire A := fun Y _ _ ↦
    h Y (countable_index_of_ccc countableChainCondition_of_separableSpace)
  have hm : IsCompactMetrizableUniversallyBaire A := fun Y _ _ _ ↦
    h Y (countable_index_of_ccc countableChainCondition_of_separableSpace)
  have hc : IsCantorCubeUniversallyBaire A := fun ι ↦
    h (ι → Bool) (countable_index_of_ccc (ccc_pi_of_separable (Y := fun _ : ι ↦ Bool)))
  have ht : ¬ IsTopologicallyUniversallyBaire A := fun ht ↦ hbad fun Y _ _ _ ↦ ht Y
  exact ⟨⟨X, inferInstance, inferInstance, A, hp, ht⟩,
    ⟨X, inferInstance, inferInstance, A, hm, hbad⟩,
    ⟨X, inferInstance, inferInstance, A, hp, hbad⟩,
    ⟨X, inferInstance, inferInstance, A, hm, ht⟩,
    fun he ↦ hbad ((he X A).mpr hc)⟩

end TopologyByExample.OpenProblems.CondensedTopology
