/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Operators.OpenExtension
public import TopologyByExample.Theorems.DispersionPoint
public import TopologyByExample.Theorems.Metacompactness
public import TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# Replacing the fibres over an open set

Replace the points in an open subset of a space by copies of a second space. Neighbourhoods
outside that subset contain entire fibres over a neighbourhood of their projection.
The constant sections share all points outside the open set.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Filter

namespace TopologyByExample

/-- The space with fibre `Y` on `U` and singleton fibres elsewhere. -/
abbrev OpenFibreResolution {X : Type*} (U : Set X) (Y : Type*) :=
  {p : X × OpenExtension Y // p.1 ∈ U ↔ p.2 ≠ OpenExtension.point}

namespace OpenFibreResolution

variable {X Y : Type*} {U : Set X}

/-- Projection to the original space. -/
def proj (z : OpenFibreResolution U Y) : X := z.val.1

/-- The point in the fibre over `x ∈ U` labelled by `y`. -/
def fibre {x : X} (hx : x ∈ U) (y : Y) : OpenFibreResolution U Y :=
  ⟨(x, OpenExtension.some y), iff_of_true hx (OpenExtension.some_ne_point _)⟩

/-- The unique point over a basepoint outside the replaced open subset. -/
def unsplit {x : X} (hx : x ∉ U) : OpenFibreResolution U Y :=
  ⟨(x, OpenExtension.point), iff_of_false hx (not_not_intro rfl)⟩

/-- Constant sections collapse together off the split locus. -/
noncomputable def lift (y : Y) (x : X) : OpenFibreResolution U Y := by
  classical exact if h : x ∈ U then fibre h y else unsplit h

@[simp] theorem proj_lift (y : Y) (x : X) : proj (lift (U := U) y x) = x := by
  classical unfold lift; split <;> rfl

theorem eq_unsplit {z : OpenFibreResolution U Y} (hz : proj z ∉ U) : z = unsplit hz := by
  apply Subtype.ext
  exact Prod.ext rfl (not_not.mp (mt z.property.mpr hz))

theorem mem_range_fibre_iff {x : X} (hx : x ∈ U) {z : OpenFibreResolution U Y} :
    z ∈ range (fibre (Y := Y) hx) ↔ proj z = x := by
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · rintro rfl
    obtain ⟨⟨x, s⟩, hs⟩ := z
    cases s with
    | point => exact (hs.mp hx rfl).elim
    | coe y => exact ⟨y, rfl⟩

theorem exists_lift [Nonempty Y] (z : OpenFibreResolution U Y) : ∃ y, z = lift y (proj z) := by
  classical
  by_cases h : proj z ∈ U
  · obtain ⟨y, hy⟩ := (mem_range_fibre_iff h).mpr rfl
    exact ⟨y, by simpa [lift, h] using hy.symm⟩
  · exact ⟨Classical.arbitrary Y, by simpa [lift, h] using eq_unsplit h⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

@[fun_prop] theorem continuous_proj : Continuous (proj (U := U) (Y := Y)) :=
  continuous_fst.comp continuous_subtypeVal

theorem continuous_lift (hU : IsOpen U) (y : Y) : Continuous (lift (U := U) y) := by
  classical
  apply continuous_induced_rng.mpr
  change Continuous (fun x ↦ ((lift (U := U) y x).val.1, (lift (U := U) y x).val.2))
  apply continuous_prodMk.mpr
  refine ⟨?_, ?_⟩
  · change Continuous (fun x ↦ proj (lift (U := U) y x))
    simp only [proj_lift]
    exact continuous_id
  apply continuous_def.mpr
  intro s hs
  by_cases hp : OpenExtension.point ∈ s
  · rw [OpenExtension.eq_univ_of_isOpen_of_point_mem hs hp, preimage_univ]; exact isOpen_univ
  · by_cases hy : OpenExtension.some y ∈ s
    · convert hU using 1
      ext x
      by_cases hx : x ∈ U <;> simp [lift, hx, fibre, unsplit, hy, hp]
    · convert (isOpen_empty : IsOpen (∅ : Set X)) using 1
      ext x
      by_cases hx : x ∈ U <;> simp [lift, hx, fibre, unsplit, hy, hp]

theorem isEmbedding_fibre {x : X} (hx : x ∈ U) : IsEmbedding (fibre (Y := Y) hx) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp <|
    (isEmbedding_prodMkRight x).comp OpenExtension.isEmbedding_some

theorem isClosedEmbedding_fibre [T1Space X] {x : X} (hx : x ∈ U) :
    IsClosedEmbedding (fibre (Y := Y) hx) := by
  refine ⟨isEmbedding_fibre hx, ?_⟩
  have heq : range (fibre (Y := Y) hx) = proj ⁻¹' {x} := by
    ext z; exact mem_range_fibre_iff hx
  rw [heq]
  exact isClosed_singleton.preimage continuous_proj

/-- Strong connectedness extends through the intersecting constant sections. -/
theorem stronglyConnectedSpace [Nonempty Y] [StronglyConnectedSpace X] (hU : IsOpen U)
    (hcore : Uᶜ.Nonempty) : StronglyConnectedSpace (OpenFibreResolution U Y) where
  apply_eq_apply f a b := by
    obtain ⟨p, hp⟩ := hcore
    obtain ⟨y, ha⟩ := exists_lift a
    obtain ⟨v, hb⟩ := exists_lift b
    let g (w : Y) : C(X, ℝ) := f.comp ⟨lift w, continuous_lift hU w⟩
    calc
      f a = g y (proj a) := congrArg f ha
      _ = g y p := StronglyConnectedSpace.apply_eq_apply _ _ _
      _ = g v p := by simp [g, lift, show p ∉ U from hp]
      _ = g v (proj b) := StronglyConnectedSpace.apply_eq_apply _ _ _
      _ = f b := congrArg f hb.symm

/-- Projecting a nondegenerate connected set cannot collapse it into a point. -/
theorem proj_image_nontrivial [TotallyDisconnectedSpace Y] {A : Set (OpenFibreResolution U Y)}
    (hA : IsPreconnected A) (hne : ¬A.Subsingleton) : ¬(proj '' A).Subsingleton := by
  intro hs
  apply hne
  intro a ha b hb
  have hab := hs (mem_image_of_mem proj ha) (mem_image_of_mem proj hb)
  by_cases hx : proj a ∈ U
  · let j := fibre (Y := Y) hx
    have hsub : A ⊆ range j := fun z hz ↦ (mem_range_fibre_iff hx).2
      (hs (mem_image_of_mem proj hz) (mem_image_of_mem proj ha))
    have himg := image_preimage_eq_of_subset hsub
    have hc : IsPreconnected (j ⁻¹' A) :=
      (isEmbedding_fibre hx).isInducing.isPreconnected_image.mp (himg.symm ▸ hA)
    obtain ⟨u, hu⟩ := hsub ha
    obtain ⟨v, hv⟩ := hsub hb
    have huv := hc.subsingleton (show u ∈ j ⁻¹' A from show j u ∈ A by rwa [hu])
      (show v ∈ j ⁻¹' A from show j v ∈ A by rwa [hv])
    exact hu.symm.trans ((congrArg j huv).trans hv)
  · have hb' : proj b ∉ U := hab ▸ hx
    have hu : (unsplit hx : OpenFibreResolution U Y) = unsplit hb' :=
      Subtype.ext (Prod.ext hab rfl)
    exact (eq_unsplit hx).trans (hu.trans (eq_unsplit hb').symm)


/-- Constant sections with a common point give connectedness even without real-function rigidity. -/
theorem preconnectedSpace [Nonempty Y] [PreconnectedSpace X] (hU : IsOpen U) (hF : Uᶜ.Nonempty) :
    PreconnectedSpace (OpenFibreResolution U Y) := by
  obtain ⟨p, hp⟩ := hF
  have hall : (⋃ y : Y, range (lift (U := U) y)) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨y, hy⟩ := exists_lift z
    exact mem_iUnion.mpr ⟨y, proj z, hy.symm⟩
  constructor
  rw [← hall]
  refine isPreconnected_iUnion ⟨unsplit hp, mem_iInter.mpr fun y ↦ ⟨p, ?_⟩⟩
    (fun y ↦ isPreconnected_range (continuous_lift hU y))
  simp [lift, show p ∉ U from hp]

/-- If nondegenerate connected subsets of the base meet off `U`, the resolution is biconnected. -/
theorem biconnectedSpace [Nonempty Y] [TotallyDisconnectedSpace Y] [PreconnectedSpace X]
    (hU : IsOpen U) (hF : Uᶜ.Nonempty)
    (hmeet : ∀ A B : Set X, IsPreconnected A → ¬A.Subsingleton → IsPreconnected B →
      ¬B.Subsingleton → ∃ p ∉ U, p ∈ A ∧ p ∈ B) :
    BiconnectedSpace (OpenFibreResolution U Y) where
  toPreconnectedSpace := preconnectedSpace hU hF
  partition_subsingleton A B hA hB hd _ := by
    by_contra! h
    obtain ⟨p, hp, ⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := hmeet _ _
      (hA.image proj continuous_proj.continuousOn) (proj_image_nontrivial hA h.1.not_subsingleton)
      (hB.image proj continuous_proj.continuousOn) (proj_image_nontrivial hB h.2.not_subsingleton)
    have eq (z : OpenFibreResolution U Y) (hz : proj z = p) : z = unsplit hp := by
      have hz' : proj z ∉ U := hz ▸ hp
      exact (eq_unsplit hz').trans (Subtype.ext (Prod.ext hz rfl))
    exact Set.disjoint_left.mp hd ha ((eq a hpa).trans (eq b hpb).symm ▸ hb)

/-- If deletion of a point leaves a totally disconnected resolution then its projection is
already a dispersion point of the base space. -/
theorem not_hasDispersionPoint [Nonempty Y] [PreconnectedSpace X] (hU : IsOpen U)
    (hn : ¬HasDispersionPoint X) : ¬HasDispersionPoint (OpenFibreResolution U Y) := by
  intro hd
  obtain ⟨p, hpc⟩ := hd.exists_point
  apply hn
  refine { (inferInstance : PreconnectedSpace X) with exists_point := ⟨proj p, ?_⟩ }
  intro A hA hAc a ha b hb
  let y := Classical.arbitrary Y
  have hsub : lift (U := U) y '' A ⊆ {p}ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ heq
    exact hA hv (mem_singleton_iff.mpr (by simpa only [proj_lift] using congrArg proj heq))
  have hab := hpc _ hsub (hAc.image _ (continuous_lift hU y).continuousOn)
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  simpa only [proj_lift] using congrArg proj hab

/-- Label coordinate in the open extension of the fibre. -/
def label (z : OpenFibreResolution U Y) : OpenExtension Y := z.val.2

@[fun_prop] theorem continuous_label : Continuous (label (U := U) (Y := Y)) :=
  continuous_snd.comp continuous_subtypeVal

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem sep_labels {a b : OpenFibreResolution U Y} (hne : a ≠ b)
    (hab : proj a = proj b) :
    ∃ y v : Y, y ≠ v ∧ label a = OpenExtension.some y ∧ label b = OpenExtension.some v := by
  have hx : proj a ∈ U := by
    by_contra h
    have hb' : proj b ∉ U := hab ▸ h
    have hu : (unsplit h : OpenFibreResolution U Y) = unsplit hb' :=
      Subtype.ext (Prod.ext hab rfl)
    exact hne ((eq_unsplit h).trans (hu.trans (eq_unsplit hb').symm))
  obtain ⟨y, hy⟩ := (mem_range_fibre_iff hx).2 (Eq.refl (proj a))
  obtain ⟨v, hv⟩ := (mem_range_fibre_iff hx).2 hab.symm
  exact ⟨y, v, fun e ↦ hne (hy.symm.trans ((congrArg _ e).trans hv)), congrArg label hy.symm,
    congrArg label hv.symm⟩

/-- Hausdorff base and fibre give a Hausdorff resolution. -/
instance [T2Space X] [T2Space Y] : T2Space (OpenFibreResolution U Y) where
  t2 a b hne := by
    by_cases hab : proj a = proj b
    · obtain ⟨y, v, hyv, ha, hb⟩ := sep_labels hne hab
      obtain ⟨S, T, hS, hT, hyS, hvT, hd⟩ := t2_separation hyv
      refine ⟨_, _, (OpenExtension.isOpen_image_some hS).preimage continuous_label,
        (OpenExtension.isOpen_image_some hT).preimage continuous_label, ?_, ?_,
        (Set.disjoint_image_of_injective OpenExtension.some_injective hd).preimage label⟩
      · exact ⟨y, hyS, ha.symm⟩
      · exact ⟨v, hvT, hb.symm⟩
    · obtain ⟨S, T, hS, hT, ha, hb, hd⟩ := t2_separation hab
      exact ⟨_, _, hS.preimage continuous_proj, hT.preimage continuous_proj, ha, hb,
        hd.preimage proj⟩

/-- Failure of Urysohn separation on the base persists on every section. -/
theorem not_t25Space_of_base [Nonempty Y] (hU : IsOpen U) (hn : ¬T25Space X) :
    ¬T25Space (OpenFibreResolution U Y) := by
  intro h
  let y := Classical.arbitrary Y
  exact hn (T25Space.of_injective_continuous
    (f := lift (U := U) y) (fun _ _ he ↦ by simpa only [proj_lift] using congrArg proj he)
    (continuous_lift hU y))

/-- Countable metacompactness fails if it fails on one of the closed fibres. -/
theorem not_countablyMetacompactSpace [T1Space X] (hU : U.Nonempty)
    (hn : ¬CountablyMetacompactSpace Y) : ¬CountablyMetacompactSpace (OpenFibreResolution U Y) :=
  fun _ ↦ hn (isClosedEmbedding_fibre hU.choose_spec).countablyMetacompactSpace

private def filled (S : Set Y) : Set (OpenExtension Y) :=
  OpenExtension.some '' S ∪ {OpenExtension.point}

private theorem isClosed_filled {S : Set Y} (hS : IsClosed S) : IsClosed (filled S) := by
  refine OpenExtension.isClosed_iff.mpr ⟨?_, fun _ ↦ Or.inr rfl⟩
  have heq : OpenExtension.some ⁻¹' filled S = S := by
    ext y; change (OpenExtension.some y ∈ OpenExtension.some '' S ∪ {OpenExtension.point}) ↔ _
    simp
  rw [heq]; exact hS

private theorem isClosed_rect {K : Set X} {L : Set Y} (hK : IsClosed K) (hL : IsClosed L)
    (hKU : K ⊆ U) :
    IsClosed (proj ⁻¹' K ∩ label ⁻¹' (OpenExtension.some '' L) :
      Set (OpenFibreResolution U Y)) := by
  have heq : (proj ⁻¹' K ∩ label ⁻¹' (OpenExtension.some '' L) : Set (OpenFibreResolution U Y)) =
      proj ⁻¹' K ∩ label ⁻¹' filled L := by
    ext z
    refine ⟨fun h ↦ ⟨h.1, Or.inl h.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    rcases h.2 with hs | hn
    · exact hs
    · exact (z.property.mp (hKU h.1) hn).elim
  rw [heq]
  exact (hK.preimage continuous_proj).inter ((isClosed_filled hL).preimage continuous_label)

private theorem rect_mem_nhds {z : OpenFibreResolution U Y} {y : Y}
    (hz : label z = OpenExtension.some y) {K : Set X} {L : Set Y}
    (hK : K ∈ 𝓝 (proj z)) (hL : L ∈ 𝓝 y) :
    proj ⁻¹' K ∩ label ⁻¹' (OpenExtension.some '' L) ∈ 𝓝 z := by
  have hk : proj ⁻¹' K ∈ 𝓝 z := continuous_proj.continuousAt hK
  apply inter_mem hk
  apply (show Tendsto label (𝓝 z) (𝓝 (label z)) from continuous_label.continuousAt)
  rw [hz, OpenExtension.nhds_some, Filter.mem_map, OpenExtension.preimage_some_image_some]
  exact hL

/-- The resolution is regular for a regular base and fibre. -/
theorem regularSpace [RegularSpace X] [RegularSpace Y] (hU : IsOpen U) :
    RegularSpace (OpenFibreResolution U Y) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro z W hz
  obtain ⟨G, hG, hGW⟩ := (mem_nhds_subtype
    {p : X × OpenExtension Y | p.1 ∈ U ↔ p.2 ≠ OpenExtension.point} z W).1 hz
  obtain ⟨A, B, hA, ha, hB, hb, hAB⟩ := mem_nhds_prod_iff'.1 hG
  by_cases hu : proj z ∈ U
  · obtain ⟨y, hy⟩ := (mem_range_fibre_iff hu).2 (Eq.refl (proj z))
    have he : label z = OpenExtension.some y := congrArg label hy.symm
    have hBy : OpenExtension.some y ∈ B := he ▸ hb
    obtain ⟨V, hv, hV⟩ := (hasBasis_opens_closure (proj z)).mem_iff.mp
      ((hA.inter hU).mem_nhds ⟨ha, hu⟩)
    obtain ⟨P, hp, hP⟩ := (hasBasis_opens_closure y).mem_iff.mp
      ((hB.preimage OpenExtension.continuous_some).mem_nhds hBy)
    refine ⟨_, rect_mem_nhds he (mem_of_superset (hv.2.mem_nhds hv.1) subset_closure)
      (mem_of_superset (hp.2.mem_nhds hp.1) subset_closure),
      isClosed_rect isClosed_closure isClosed_closure (hV.trans inter_subset_right), ?_⟩
    rintro w ⟨hw, v, hv', he'⟩
    apply hGW
    exact hAB ⟨(hV hw).1, show label w ∈ B by rw [← he']; exact hP hv'⟩
  · have he : label z = OpenExtension.point := congrArg label (eq_unsplit hu)
    have heB := OpenExtension.eq_univ_of_isOpen_of_point_mem hB (he ▸ hb)
    obtain ⟨V, hv, hV⟩ := (hasBasis_opens_closure (proj z)).mem_iff.mp (hA.mem_nhds ha)
    refine ⟨_, continuous_proj.continuousAt (mem_of_superset (hv.2.mem_nhds hv.1) subset_closure),
      isClosed_closure.preimage continuous_proj, fun w hw ↦ hGW (hAB ⟨hV hw, ?_⟩)⟩
    rw [heB]; exact mem_univ _

/-- A regular Hausdorff base and Urysohn fibres give a Urysohn resolution. -/
theorem t25Space [RegularSpace X] [T2Space X] [T25Space Y] (hU : IsOpen U) :
    T25Space (OpenFibreResolution U Y) where
  t2_5 a b hne := by
    by_cases hab : proj a = proj b
    · obtain ⟨y, v, hyv, ha, hb⟩ := sep_labels hne hab
      have hu : proj a ∈ U := a.property.mpr (show label a ≠ OpenExtension.point by rw [ha]; simp)
      obtain ⟨V, hv, hV⟩ := (hasBasis_opens_closure (proj a)).mem_iff.mp (hU.mem_nhds hu)
      obtain ⟨S, hS, T, hT, hd⟩ := exists_nhds_disjoint_closure hyv
      let K (S : Set Y) : Set (OpenFibreResolution U Y) :=
        proj ⁻¹' closure V ∩ label ⁻¹' (OpenExtension.some '' closure S)
      have hc (S : Set Y) : IsClosed (K S) :=
        isClosed_rect isClosed_closure isClosed_closure hV
      have hV' : closure V ∈ 𝓝 (proj a) :=
        mem_of_superset (hv.2.mem_nhds hv.1) subset_closure
      have hA : K S ∈ 𝓝 a := rect_mem_nhds ha hV' (mem_of_superset hS subset_closure)
      have hB : K T ∈ 𝓝 b := rect_mem_nhds hb (hab ▸ hV') (mem_of_superset hT subset_closure)
      apply ((𝓝 a).basis_sets.lift'_closure.disjoint_iff (𝓝 b).basis_sets.lift'_closure).mpr
      refine ⟨_, hA, _, hB, ?_⟩
      change Disjoint (closure (K S)) (closure (K T))
      rw [(hc S).closure_eq, (hc T).closure_eq]
      exact ((Set.disjoint_image_of_injective OpenExtension.some_injective hd).preimage label).mono
        inter_subset_right inter_subset_right
    · exact (tendsto_lift'_closure_nhds continuous_proj a).disjoint (T25Space.t2_5 hab)
        (tendsto_lift'_closure_nhds continuous_proj b)

/-- Failure of regularity reflects from each split fibre. -/
theorem not_regularSpace_of_fibre (hU : U.Nonempty) (hn : ¬RegularSpace Y) :
    ¬RegularSpace (OpenFibreResolution U Y) :=
  fun _ ↦ hn (isEmbedding_fibre hU.choose_spec).isInducing.regularSpace

/-- A constant section is a closed copy of the base when fibre singletons are closed. -/
theorem isClosedEmbedding_lift [T1Space Y] (hU : IsOpen U) (y : Y) :
    IsClosedEmbedding (lift (U := U) y) := by
  refine ⟨IsEmbedding.of_leftInverse (proj_lift y) continuous_proj (continuous_lift hU y), ?_⟩
  have heq : range (lift (U := U) y) = label ⁻¹' filled {y} := by
    ext z
    by_cases h : proj z ∈ U
    · obtain ⟨v, hv⟩ := (mem_range_fibre_iff h).2 (Eq.refl (proj z))
      have hl : label z = OpenExtension.some v := congrArg label hv.symm
      constructor
      · rintro ⟨u, he⟩
        have hp : u = proj z := by simpa only [proj_lift] using congrArg proj he
        subst u
        rw [Set.mem_preimage, ← he]
        simp [lift, h, label, fibre, filled]
      · intro hz
        obtain hmem | hp := (show label z ∈ filled {y} from hz)
        · obtain ⟨v', rfl : v' = y, hh⟩ := hmem
          exact ⟨proj z, by
            rw [lift, dite_eq_left h, OpenExtension.some_injective (hh.trans hl)]
            exact hv⟩
        · exact (z.property.mp h hp).elim
    · have he := eq_unsplit h
      have hs : lift y (proj z) = z := by simpa [lift, h] using he.symm
      exact iff_of_true ⟨_, hs⟩ (Or.inr (congrArg label he))
  rw [heq]
  exact (isClosed_filled isClosed_singleton).preimage continuous_label

/-- A countable fibre gives a countable closed cover by copies of the base. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace X] [T1Space Y]
    [Countable Y] [Nonempty Y] (hU : IsOpen U) :
    CountablyMetacompactSpace (OpenFibreResolution U Y) := by
  obtain ⟨e, he⟩ := exists_surjective_nat Y
  apply countablyMetacompactSpace_of_countable_closed_cover (fun i ↦ range (lift (U := U) (e i)))
    (fun i ↦ (isClosedEmbedding_lift hU (e i)).isClosed_range)
  · apply eq_univ_of_forall
    intro z
    obtain ⟨y, hy⟩ := exists_lift z
    obtain ⟨i, rfl⟩ := he y
    exact mem_iUnion.mpr ⟨i, proj z, hy.symm⟩
  · intro i
    exact (isClosedEmbedding_lift hU (e i)).isEmbedding.toHomeomorph.symm
      |>.isClosedEmbedding.countablyMetacompactSpace

end OpenFibreResolution

end TopologyByExample
