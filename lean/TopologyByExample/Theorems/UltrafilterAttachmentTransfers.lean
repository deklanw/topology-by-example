/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterAttachment
public import TopologyByExample.Theorems.CountableClosedMetacompactCover
public import TopologyByExample.Theorems.ConnectednessExtremes

/-!
# Connectedness and coverings of ultrafilter attachments

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.UltrafilterCap

variable {D : Type*} [TopologicalSpace D] {K : Set D}

/-- Any two distinguished points have intersecting open neighbourhoods. -/
theorem meets_of_attached {x y : UltrafilterCap K} (hx : attached x) (hy : attached y)
    {U V : Set (UltrafilterCap K)} (hu : IsOpen U) (hv : IsOpen V) (hxu : x ∈ U)
    (hyv : y ∈ V) : (U ∩ V).Nonempty := by
  obtain ⟨n, hn, hn'⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem ((isOpen_iff.mp hu).2 x hxu hx) ((isOpen_iff.mp hv).2 y hyv hy))
  exact ⟨natPt n, hn, hn'⟩

/-- Distinct natural-number points cannot have disjoint neighbourhoods. -/
theorem not_t2 : ¬ T2Space (UltrafilterCap K) := by
  intro h
  have hn : (natPt 0 : UltrafilterCap K) ≠ natPt 1 := fun he ↦ Nat.zero_ne_one (Sum.inl.inj he)
  obtain ⟨U,V,hu,hv,h0,h1,hd⟩ := t2_separation hn
  obtain ⟨x, hx, hy⟩ := meets_of_attached (x := natPt 0) (y := natPt 1) trivial trivial hu hv h0 h1
  exact disjoint_left.mp hd hx hy

/-- Connectedness holds if every nonempty clopen part of the base meets the attachment set. -/
theorem preconnected_of_hits (hits : ∀ s : Set D, IsClopen s → s.Nonempty → (s ∩ K).Nonempty) :
    PreconnectedSpace (UltrafilterCap K) := by
  have emptySide (s : Set (UltrafilterCap K)) (hs : IsClopen s) (h0 : natPt 0 ∉ s) : s = ∅ := by
    have avoid (x : UltrafilterCap K) (hx : attached x) : x ∉ s := by
      intro hxs
      obtain ⟨z,hz,hz'⟩ := meets_of_attached hx (x := x) (y := natPt 0) trivial
        hs.isOpen hs.compl.isOpen hxs h0
      exact hz' hz
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    cases x with
    | inl n => exact avoid (natPt n) trivial hx
    | inr d =>
      obtain ⟨k,hks,hk⟩ := hits _ (hs.preimage isClosedEmbedding_basePt.continuous) ⟨d,hx⟩
      exact avoid (basePt k) hk hks
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  by_cases h : natPt 0 ∈ s
  · exact Or.inr (compl_empty_iff.mp (emptySide _ hs.compl (by simpa using h)))
  · exact Or.inl (emptySide _ hs h)

/-- Extend a function by zero on the natural-number part. -/
def extendZero (f : D → ℝ) (x : UltrafilterCap K) : ℝ := Sum.elim (fun _ ↦ 0) f x

/-- A continuous real function on the base vanishing on the attachment set extends by zero. -/
theorem continuous_zeroExtension {f : D → ℝ} (hf : Continuous f) (hK : ∀ d ∈ K, f d = 0) :
    Continuous (extendZero (K := K) f) := by
  apply continuous_def.mpr
  intro U hU
  refine ⟨hU.preimage hf, ?_⟩
  intro x hx ha
  have hzero : (0 : ℝ) ∈ U := by
    cases x with
    | inl n => exact hx
    | inr d =>
      change f d ∈ U at hx
      rwa [hK d ha] at hx
  apply mem_of_superset (univ_mem : (univ : Set ℕ) ∈ hyperfilter ℕ)
  exact fun _ _ ↦ hzero

/-- A countable closed cover consists of the base and the remaining singleton points. -/
theorem countablyMetacompact [T1Space D] [CountablyMetacompactSpace D] :
    CountablyMetacompactSpace (UltrafilterCap K) := by
  let C : ℕ → Set (UltrafilterCap K)
    | 0 => range basePt
    | n+1 => {natPt n}
  apply countablyMetacompactSpace_of_countable_closed_cover C
  · rintro (_ | n)
    · exact isClosedEmbedding_basePt.isClosed_range
    · exact isClosed_singleton
  · apply eq_univ_of_forall
    rintro (n | d)
    · exact mem_iUnion.mpr ⟨n+1, rfl⟩
    · exact mem_iUnion.mpr ⟨0,d,rfl⟩
  · rintro (_ | n)
    · exact (Homeomorph.countablyMetacompactSpace_iff
        (isClosedEmbedding_basePt (K := K)).toIsEmbedding.toHomeomorph).mp inferInstance
    · change CountablyMetacompactSpace ({natPt n} : Set (UltrafilterCap K))
      infer_instance

/-- Continuous real functions agree at points with large-trace neighbourhoods. -/
theorem eq_of_attached (f : C(UltrafilterCap K, ℝ)) {x y : UltrafilterCap K}
    (hx : attached x) (hy : attached y) : f x = f y := by
  by_contra hn
  obtain ⟨U,V,hu,hv,hxU,hyV,hd⟩ := t2_separation hn
  obtain ⟨z,hzu,hzv⟩ := meets_of_attached hx hy (hu.preimage f.continuous)
    (hv.preimage f.continuous) hxU hyV
  exact disjoint_left.mp hd hzu hzv

/-- If only countably many base points are unattached, a connected cap is strongly connected. -/
theorem stronglyConnected_of_countable_compl [PreconnectedSpace (UltrafilterCap K)]
    (hc : Kᶜ.Countable) : StronglyConnectedSpace (UltrafilterCap K) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hr : (range f).Countable := by
    apply ((hc.image (f ∘ basePt)).union (countable_singleton (f (natPt 0)))).mono
    rintro _ ⟨(n|d),rfl⟩
    · exact Or.inr (eq_of_attached f (x := natPt n) (y := natPt 0) trivial trivial)
    · by_cases h : d ∈ K
      · exact Or.inr (eq_of_attached f (x := basePt d) (y := natPt 0) h trivial)
      · exact Or.inl ⟨d,h,rfl⟩
  exact hr.isTotallyDisconnected _ subset_rfl (isPreconnected_range f.continuous)
    (mem_range_self x) (mem_range_self y)

/-- A cold open subset retains its original topology as an open subset of the cap. -/
theorem isOpen_cold {s : Set D} (hs : IsOpen s) (h : Disjoint s K) :
    IsOpen (basePt (K := K) '' s) := by
  apply isOpen_iff.mpr
  refine ⟨(preimage_image_eq _ (Sum.inr_injective : Function.Injective (basePt (K := K)))) ▸ hs,
    ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ha
  exact (disjoint_left.mp h hx ha).elim

end TopologyByExample.UltrafilterCap
