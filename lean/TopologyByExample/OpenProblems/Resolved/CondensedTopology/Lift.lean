/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.CompactCovering
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Point-countable k-covers of compact-covering images

For a compact-covering map to a Hausdorff space, compact subsets of the image of a
sufficiently small neighbourhood lift inside a prescribed open set containing the
whole fibre. In the locally separable metric case with separable fibres, we can
choose this open set second countable. Images of a locally finite refinement
then give the cover in TBE-OP-11801.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

public section

open Set Filter Topology TopologicalSpace
open TopologyByExample.OpenProblems.SpmAndArxivSurveys
open TopologyByExample.OpenProblems.CondensedTopology

namespace TopologyByExample.OpenProblems.Resolved.CompactLifts

variable {M X : Type*} [TopologicalSpace X]

/-- A sequence of compact sets eventually contained in each neighbourhood of a point
has compact union after adjoining that point. -/
private theorem isCompact_insert_iUnion {x : X} {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (ht : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, K n ⊆ U) :
    IsCompact (insert x (⋃ n, K n)) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_insert x _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht _ ((hU i).mem_nhds hi))
  have hc : IsCompact (⋃ n ∈ Finset.range N, K n) :=
    (Finset.range N).isCompact_biUnion fun n _ => hK n
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover U hU
    ((iUnion₂_subset fun n _ => (subset_iUnion K n).trans (subset_insert x _)).trans hcov)
  refine ⟨insert i F, ?_⟩
  rintro y (rfl | hy)
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hi⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  rcases lt_or_ge n N with h | h
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hF (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr h, hn⟩))
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hyj⟩
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hN n h hn⟩

/-- Near each point of the source, compact sets in the image lift into any prescribed
open neighbourhood of the fibre. -/
theorem exists_open_compact_lifts [TopologicalSpace M] [FirstCountableTopology M] [T2Space X]
    {f : M → X} (hf : IsCompactCoveringMap f) (m : M) {V : Set M} (hV : IsOpen V)
    (hfib : f ⁻¹' {f m} ⊆ V) :
    ∃ B : Set M, IsOpen B ∧ m ∈ B ∧ ∀ K : Set X, IsCompact K → K ⊆ f '' B →
      ∃ L : Set M, IsCompact L ∧ L ⊆ V ∧ f '' L = K := by
  obtain ⟨B, hB, hb⟩ := (nhds_basis_opens m).exists_antitone_subbasis
  by_contra! h
  choose K hc hsub hbad using fun n => h (B n) (hB n).2 (hB n).1
  have ht : ∀ U ∈ 𝓝 (f m), ∀ᶠ n in atTop, K n ⊆ U := by
    intro U hU
    filter_upwards [hb.eventually_subset (hf.1.continuousAt.preimage_mem_nhds hU)] with n hn
    exact (hsub n).trans (image_subset_iff.mpr hn)
  obtain ⟨L, hL, hmap⟩ := hf.2.2 _ (isCompact_insert_iUnion hc ht)
  have hmiss : (f '' (L \ V))ᶜ ∈ 𝓝 (f m) := by
    apply ((hL.diff hV).image hf.1).isClosed.isOpen_compl.mem_nhds
    rintro ⟨z, hz, he⟩
    exact hz.2 (hfib he)
  obtain ⟨n, hn⟩ := (ht _ hmiss).exists
  apply hbad n (L ∩ f ⁻¹' K n) (hL.inter_right ((hc n).isClosed.preimage hf.1))
  · intro z hz
    exact by_contra fun hnot => hn hz.2 ⟨z, ⟨hz.1, hnot⟩, rfl⟩
  · rw [image_inter_preimage, hmap]
    exact inter_eq_self_of_subset_right ((subset_iUnion K n).trans (subset_insert _ _))

/-- A separable subset of a locally separable metric space has a second-countable
open neighbourhood. -/
private theorem exists_secondCountable_open [MetricSpace M] (hloc : IsLocallySeparable M)
    (s : Set M) [SeparableSpace s] :
    ∃ V : Set M, IsOpen V ∧ s ⊆ V ∧ SecondCountableTopology V := by
  choose U ho hu hs using hloc
  have : SecondCountableTopology s := (IsSeparable.of_subtype s).secondCountableTopology
  have hl : IsLindelof s := IsLindelof.of_coe
  obtain ⟨T, hT, -, hcov⟩ := hl.elim_nhds_subcover U fun x _ => (ho x).mem_nhds (hu x)
  have := hT.to_subtype
  rw [biUnion_eq_iUnion] at hcov
  refine ⟨_, isOpen_iUnion (fun i : T => ho i), hcov, ?_⟩
  apply IsSeparable.secondCountableTopology
  apply IsSeparable.iUnion
  intro i
  have := hs i
  exact IsSeparable.of_subtype _

/-- Tracing the images of basic open sets gives a countable k-network on any
subspace whose compact subsets lift to a second-countable space. -/
theorem hasCountableKNetwork_of_compact_lifts [TopologicalSpace M] [SecondCountableTopology M]
    {f : M → X} (hf : Continuous f) (P : Set X)
    (hlift : ∀ K : Set X, IsCompact K → K ⊆ P → ∃ L : Set M, IsCompact L ∧ f '' L = K) :
    HasCountableKNetwork P := by
  classical
  let N : Set M → Set P := fun D => Subtype.val ⁻¹' (f '' D)
  refine ⟨N '' countableBasis M, (countable_countableBasis M).image N, ?_⟩
  intro K U hK hU hKU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨L, hL, hmap⟩ := hlift _ (hK.image continuous_subtypeVal)
    (image_subset_iff.mpr fun p _ => p.property)
  have hLW : L ⊆ f ⁻¹' W := image_subset_iff.mp (hmap ▸ image_subset_iff.mpr hKU)
  let I := {D : Set M // D ∈ countableBasis M ∧ D ⊆ f ⁻¹' W}
  have hcov : L ⊆ ⋃ D : I, D.val := by
    intro z hz
    obtain ⟨D, hD, hzD, hsub⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
      (hLW hz) (hW.preimage hf)
    exact mem_iUnion.mpr ⟨⟨D, hD, hsub⟩, hzD⟩
  obtain ⟨F, hF⟩ := hL.elim_finite_subcover (fun D : I => D.val)
    (fun D => isOpen_of_mem_countableBasis D.property.1) hcov
  refine ⟨F.image (fun D => N D.val), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hA
    exact mem_image_of_mem _ D.property.1
  · intro p hp
    have hpm : p.val ∈ f '' L := hmap.symm ▸ mem_image_of_mem Subtype.val hp
    obtain ⟨z, hz, he⟩ := hpm
    obtain ⟨D, hD, hzD⟩ := mem_iUnion₂.mp (hF hz)
    exact mem_iUnion₂.mpr ⟨N D.val, Finset.mem_image_of_mem _ hD, z, hzD, he⟩
  · refine iUnion₂_subset ?_
    intro A hA
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hA
    exact preimage_mono (image_subset_iff.mpr D.property.2)

omit [TopologicalSpace X] in
/-- With separable fibres, the images of a locally finite open family are point-countable. -/
private theorem isPointCountableSet_image [TopologicalSpace M] {ι : Type*}
    {R : ι → Set M} (ho : ∀ i, IsOpen (R i)) (hlf : LocallyFinite R) {f : M → X}
    (hsep : ∀ x, SeparableSpace (f ⁻¹' {x} : Set M)) :
    IsPointCountableSet (range (fun i => f '' R i)) := by
  intro x
  let s := f ⁻¹' {x}
  have : SeparableSpace s := hsep x
  obtain ⟨D, hD, hd⟩ := exists_countable_dense s
  have hc : {i | x ∈ f '' R i}.Countable := by
    refine (hD.biUnion (fun z _ => (hlf.point_finite z.val).countable)).mono ?_
    rintro i ⟨m, hm, he⟩
    have hne : ((Subtype.val : s → M) ⁻¹' R i).Nonempty := ⟨⟨m, he⟩, hm⟩
    obtain ⟨z, hz, hzR⟩ := hd.exists_mem_open ((ho i).preimage continuous_subtypeVal) hne
    exact mem_iUnion₂.mpr ⟨z, hz, hzR⟩
  refine (hc.image (fun i => f '' R i)).mono ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨i, hi, rfl⟩

/-- The images of an open cover under a compact-covering map form a k-cover. -/
private theorem isKCover_image [TopologicalSpace M] {ι : Type*}
    {R : ι → Set M} (ho : ∀ i, IsOpen (R i)) (hcov : ⋃ i, R i = univ)
    {f : M → X} (hf : IsCompactCoveringMap f) :
    IsKCover (range (fun i => f '' R i)) := by
  classical
  intro K hK
  obtain ⟨L, hL, rfl⟩ := hf.2.2 K hK
  obtain ⟨F, hF⟩ := hL.elim_finite_subcover R ho (hcov.symm ▸ subset_univ L)
  refine ⟨F.image (fun i => f '' R i), ?_, ?_⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact mem_range_self i
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨i, hi, hmR⟩ := mem_iUnion₂.mp (hF hm)
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hi, mem_image_of_mem _ hmR⟩

/-- TBE-OP-11801, Lin and Zhang's Question 32(2), has an affirmative answer. -/
theorem op11801 : CompactCoveringImageHasPointCountableKCover := by
  intro M X _ _ _ f hloc hf hsep
  have hV : ∀ m : M, ∃ V : Set M, IsOpen V ∧ f ⁻¹' {f m} ⊆ V ∧ SecondCountableTopology V := by
    intro m
    have := hsep (f m)
    exact exists_secondCountable_open hloc _
  choose V hoV hsub hsc using hV
  choose B hoB hmB hlift using fun m => exists_open_compact_lifts hf m (hoV m) (hsub m)
  obtain ⟨R, hoR, hcov, hlf, hRB⟩ :=
    precise_refinement B hoB (iUnion_eq_univ_iff.mpr fun m => ⟨m, hmB m⟩)
  refine ⟨_, isPointCountableSet_image hoR hlf hsep, isKCover_image hoR hcov hf, ?_⟩
  rintro _ ⟨m, rfl⟩
  have := hsc m
  apply hasCountableKNetwork_of_compact_lifts
    (hf.1.comp (continuous_subtypeVal (p := fun z => z ∈ V m)))
  intro K hK hKP
  obtain ⟨L, hL, hLV, hmap⟩ := hlift m K hK (hKP.trans (image_mono (hRB m)))
  have he : (Subtype.val : V m → M) '' (Subtype.val ⁻¹' L) = L := by
    rw [Subtype.image_preimage_val, inter_eq_self_of_subset_right hLV]
  refine ⟨Subtype.val ⁻¹' L, IsEmbedding.subtypeVal.isCompact_iff.mpr (he.symm ▸ hL), ?_⟩
  rw [image_comp, he, hmap]

end TopologyByExample.OpenProblems.Resolved.CompactLifts
