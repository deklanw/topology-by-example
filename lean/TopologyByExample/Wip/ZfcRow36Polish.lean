/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactClopenTransversal
public import TopologyByExample.Wip.Conj5Proof
public import TopologyByExample.Theorems.CompletelyMetrizableBiconnectedDispersion

/-!
# The separable completely metrizable profile

In the totally disconnected branch of the Polish dichotomy the closed countable
set meeting every nonempty clopen set must be noncompact.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace

namespace TopologyByExample.ZfcStudyProfiles

open Slices.ConnectednessSeparationCovering.Witnesses

/-- A separable witness for row 36 satisfies the Polish dichotomy with a noncompact
countable transversal in the first branch. -/
theorem row36_polish_dichotomy {X : Type*} [TopologicalSpace X] [SeparableSpace X]
    (h : Core.studyRow X = fun i ↦ (235472895 : ℕ).testBit i.val) :
    (∃ O : Set X, IsOpen O ∧ PolishSpace O ∧
      ∃ Z F : Set O, IsClosed Z ∧ IsTotallyDisconnected Z ∧ IsClosed F ∧ F ⊆ Z ∧
        F.Countable ∧ F.Infinite ∧ (Z \ F).Nonempty ∧ ¬IsCompact F ∧
        ∀ U : Set Z, IsClopen U → U.Nonempty → (U ∩ (Subtype.val ⁻¹' F)).Nonempty) ∨
    (∃ Y : Set X, IsClosed Y ∧ Nontrivial Y ∧ BiconnectedSpace Y ∧ ¬HasDispersionPoint Y ∧
      ∃ K : Set Y, IsClosed K ∧ K.Countable ∧ K.Infinite ∧ IsTotallyDisconnected Kᶜ) := by
  obtain ⟨hn, hm, hb, hd⟩ := (row36_iff X).mp h
  rcases polish_biconnected_not_dispersion_dichotomy hd with
    ⟨O,ho,hpo,Z,F,hz,ht,hf,hs,hct,hi,hn',hit⟩ | other
  · refine Or.inl ⟨O,ho,hpo,Z,F,hz,ht,hf,hs,hct,hi,hn',?_,hit⟩
    intro hk
    have : TotallyDisconnectedSpace Z := totallyDisconnectedSpace_subtype_iff.mpr ht
    have hfull := eq_univ_of_compact_countable_hits_clopen
      (hz.isClosedEmbedding_subtypeVal.isCompact_preimage hk) (hct.preimage Subtype.val_injective)
      hit
    obtain ⟨x,hx,hfx⟩ := hn'
    exact hfx (show (⟨x,hx⟩ : Z) ∈ Subtype.val ⁻¹' F from hfull ▸ trivial)
  · exact Or.inr other

assert_standard_axioms row36_polish_dichotomy

end TopologyByExample.ZfcStudyProfiles
