/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import TopologyByExample.Theorems.RoyLatticeAttachmentLocus
public import TopologyByExample.Theorems.CountableT1Metacompact

/-!
# Strongly connected caps with a non-locally-connected open subset

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.UltrafilterCap

variable {R : Type*} [TopologicalSpace R]

/-- The cap along the even and upper levels of the ordinary Roy lattice and a closed summand. -/
abbrev RoyCap (R : Type*) := UltrafilterCap (marks royLocus R)

instance : PreconnectedSpace (RoyCap R) := preconnected_of_hits (sumHits royLocus_hits)

instance [TotallyDisconnectedSpace R] : BiconnectedSpace (RoyCap R) :=
  biconnectedSpace inferInstance

instance : StronglyConnectedSpace (RoyCap R) := by
  apply stronglyConnected_of_countable_compl
  apply (countable_range (Sum.inl : RoyLattice.Point → RoyLattice.Point ⊕ R)).mono
  rintro (d | r) hx
  · exact mem_range_self d
  · exact (hx trivial).elim

/-- A locally connected cap cannot have a nonisolated point in a cold open
totally disconnected piece. -/
theorem not_locallyConnected_roy [TotallyDisconnectedSpace R] :
    ¬ LocallyConnectedSpace (RoyCap R) := by
  intro h
  obtain ⟨s, d, hs, hd, hdis, hnot⟩ := royLocus_cold_open
  let e : RoyLattice.Point → RoyCap R := basePt ∘ Sum.inl
  have he : Continuous e := isClosedEmbedding_basePt.continuous.comp continuous_inl
  let O : Set (RoyCap R) := basePt '' (Sum.inl '' s)
  have ho : IsOpen O := isOpen_cold (IsOpenEmbedding.inl.isOpenMap _ hs) (by
    apply disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact disjoint_left.mp hdis hy hy')
  have heO : e d ∈ O := ⟨_, ⟨d,hd,rfl⟩,rfl⟩
  obtain ⟨V,hVO,hVo,hVd,hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp h
    (e d) O (ho.mem_nhds heO)
  have hr : V ⊆ range (basePt (K := marks royLocus R)) := hVO.trans (image_subset_range ..)
  have hsub := (isClosedEmbedding_basePt.toIsEmbedding.isTotallyDisconnected_range.mpr
    (inferInstance : TotallyDisconnectedSpace (RoyLattice.Point ⊕ R))) V hr hVc.isPreconnected
  have hi : Function.Injective e := Sum.inr_injective.comp Sum.inl_injective
  have heq : e ⁻¹' V = {d} := by
    ext y
    constructor
    · intro hy
      exact hi (hsub hy hVd)
    · rintro rfl
      exact hVd
  exact hnot (heq ▸ hVo.preimage he)

/-- For a singleton extra summand the whole base is countable. -/
theorem countablyMetacompact_roy : CountablyMetacompactSpace (RoyCap PUnit) := by
  let : MetacompactSpace (RoyLattice.Point ⊕ PUnit) :=
    metacompactSpace_of_countable_of_t1Space
  exact countablyMetacompact

end TopologyByExample.UltrafilterCap
