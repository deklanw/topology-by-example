/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTree

/-!
# Regularity of the corkscrew tree with an ultrafilter of ends

A neighbourhood is built one generation at a time. Its trace in each
corkscrew consists of a neighbourhood of the original point, when that point
is present, and a neighbourhood of the negative end when its parent is active.
Shrinking both traces inside the given open set also gives a closed neighbourhood.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UltrafilterCorkTree

private abbrev Traces := Node → ℕ → Set Cork

private def reached (p : Space) (S E : Traces) : Node → Prop
  | .root => Space.node .root = p
  | .child w n c => c.val ∈ S w n ∨ reached p S E w ∧ c.val ∈ E w n

private def region (p : Space) (S E : Traces) : Set Space := {x | match x with
  | .node w => reached p S E w
  | .pole n => Space.pole n = p}

private theorem trace_region (p : Space) (S E : Traces)
    (hs : ∀ w n, (.pos : Cork) ∈ S w n ↔ Space.pole n = p)
    (he : ∀ w n, (.pos : Cork) ∉ E w n) (w : Node) (n : ℕ) :
    copy w n ⁻¹' region p S E = S w n ∪ ⋃ (_ : reached p S E w), E w n := by
  ext c
  by_cases h : c = .pos
  · subst c
    simp [region, hs, he]
  · rw [mem_preimage, copy_ne_pos w n h]
    change (_ ∨ _ ∧ _) ↔ _
    simp

private theorem shrinkAt (q : Cork) (V : Set Cork) (hV : IsOpen V) :
    ∃ U : Set Cork, IsOpen U ∧ closure U ⊆ V ∧ (q ∈ V → q ∈ U) := by
  by_cases h : q ∈ V
  · obtain ⟨U,⟨hm,ho⟩,hs⟩ := (hasBasis_opens_closure q).mem_iff.mp (hV.mem_nhds h)
    exact ⟨U,ho,hs,fun _ ↦ hm⟩
  · exact ⟨∅,isOpen_empty,by simp,fun h' ↦ (h h').elim⟩

private theorem chooseSeed (p : Space) {G : Set Space} (hG : IsOpen G) (hp : p ∈ G)
    (w : Node) (n : ℕ) :
    ∃ S : Set Cork, IsOpen S ∧ closure S ⊆ copy w n ⁻¹' G ∧
      (∀ q, copy w n q = p → q ∈ S) ∧
      ((.pos : Cork) ∈ closure S → Space.pole n = p) ∧
      (p ∉ range (copy w n) → S = ∅) := by
  classical
  by_cases hm : p ∈ range (copy w n)
  · obtain ⟨c,hc⟩ := hm
    let V := (copy w n ⁻¹' G) ∩ (if c = .pos then univ else {(.pos : Cork)}ᶜ)
    have hV : IsOpen V := (hG.preimage (continuous_copy w n)).inter (by
      split <;> first | exact isOpen_univ | exact isOpen_compl_singleton)
    have hcV : c ∈ V := ⟨show copy w n c ∈ G from hc ▸ hp, by by_cases e : c = .pos <;> simp [e]⟩
    obtain ⟨S,ho,hs,hsc⟩ := shrinkAt c V hV
    refine ⟨S,ho,hs.trans inter_subset_left,?_,?_,fun h ↦ (h ⟨c,hc⟩).elim⟩
    · intro q hq
      exact (copy_injective w n (hq.trans hc.symm)) ▸ hsc hcV
    · intro hh
      by_cases e : c = .pos
      · simpa [e] using hc
      · simpa [e] using (hs hh).2
  · exact ⟨∅,isOpen_empty,by simp,fun q e ↦ (hm ⟨q,e⟩).elim,by simp,fun _ ↦ rfl⟩

private theorem chooseEnd {G : Set Space} (hG : IsOpen G) (w : Node) (n : ℕ) :
    ∃ E : Set Cork, IsOpen E ∧ closure E ⊆ copy w n ⁻¹' G ∧
      (.pos : Cork) ∉ closure E ∧ (copy w n .neg ∈ G → (.neg : Cork) ∈ E) := by
  let V := (copy w n ⁻¹' G) \ {(.pos : Cork)}
  have ho : IsOpen V := (hG.preimage (continuous_copy w n)).sdiff isClosed_singleton
  obtain ⟨E,hE,hs,hh⟩ := shrinkAt .neg V ho
  exact ⟨E,hE,hs.trans sdiff_subset,fun h ↦ (hs h).2 rfl,fun h ↦ hh ⟨h,by rintro ⟨⟩⟩⟩

/-- Open neighbourhoods in the tree contain closed neighbourhoods. -/
instance : RegularSpace Space := by
  classical
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro p V hV
  obtain ⟨G,hGV,hG,hp⟩ := mem_nhds_iff.mp hV
  choose S hSo hSG hpoint hpos hrare using chooseSeed p hG hp
  choose E hEo hEG hnegpos hneg using chooseEnd hG
  let SC : Traces := fun w n ↦ closure (S w n)
  let EC : Traces := fun w n ↦ closure (E w n)
  have seedPos w n : (.pos : Cork) ∈ S w n ↔ Space.pole n = p :=
    ⟨fun h ↦ hpos w n (subset_closure h),fun h ↦ hpoint w n _ (by simpa using h)⟩
  have clPos w n : (.pos : Cork) ∈ SC w n ↔ Space.pole n = p :=
    ⟨hpos w n, fun h ↦ subset_closure ((seedPos w n).2 h)⟩
  have traceO := trace_region p S E seedPos (fun w n h ↦ hnegpos w n (subset_closure h))
  have traceC := trace_region p SC EC clPos hnegpos
  have incl (w : Node) : reached p S E w → reached p SC EC w := by
    induction w with
    | root => exact id
    | child w n c ih =>
      rintro (h | ⟨hw,h⟩)
      · exact Or.inl (subset_closure h)
      · exact Or.inr ⟨ih hw,subset_closure h⟩
  have ho : IsOpen (region p S E) := by
    apply isOpen_iff.mpr
    refine ⟨fun w n ↦ traceO w n ▸ (hSo w n).union (isOpen_iUnion fun _ ↦ hEo w n), ?_⟩
    intro w hw
    have hwG : Space.node w ∈ G := by
      cases w with
      | root => exact (show Space.node .root = p from hw) ▸ hp
      | child w n c =>
        rw [← copy_ne_pos w n c.property]
        rcases (show _ ∨ _ ∧ _ from hw) with h | ⟨_,h⟩
        · exact hSG w n (subset_closure h)
        · exact hEG w n (subset_closure h)
    filter_upwards [(isOpen_iff.mp hG).2 w hwG] with n hn
    change (.neg : Cork) ∈ copy w n ⁻¹' region p S E
    rw [traceO]
    exact Or.inr (mem_iUnion.mpr ⟨hw,hneg w n hn⟩)
  have hc : IsClosed (region p SC EC) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff.mpr
    constructor
    · intro w n
      rw [preimage_compl,traceC]
      exact (isClosed_closure.union
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)).isOpen_compl
    · intro w hw
      filter_upwards [eventually_avoids w p] with n hn
      change (.neg : Cork) ∉ copy w n ⁻¹' region p SC EC
      rw [traceC]
      simpa only [SC, hrare w n hn, closure_empty, empty_union, mem_iUnion,
        not_exists] using (fun h : reached p SC EC w ↦ (hw h).elim : ∀ h : reached p SC EC w, _)
  have member : p ∈ region p S E := by
    cases p with
    | pole n => rfl
    | node w =>
      cases w with
      | root => rfl
      | child w n c => exact Or.inl (hpoint w n c.val (copy_ne_pos _ _ c.property))
  refine ⟨region p SC EC, mem_of_superset (ho.mem_nhds member) ?_, hc, ?_⟩
  · rintro (w | n)
    · exact incl w
    · exact id
  · rintro (w | n) hw
    · cases w with
      | root => exact hGV ((show Space.node .root = p from hw) ▸ hp)
      | child w n c =>
        apply hGV
        rw [← copy_ne_pos w n c.property]
        rcases (show _ ∨ _ ∧ _ from hw) with h | ⟨_,h⟩
        · exact hSG w n h
        · exact hEG w n h
    · exact hGV ((show Space.pole n = p from hw) ▸ hp)

end TopologyByExample.UltrafilterCorkTree
