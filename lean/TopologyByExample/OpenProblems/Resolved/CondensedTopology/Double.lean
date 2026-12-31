/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Remainders

/-!
# Double covers from binary charts

A chart gives a binary coordinate relative to an arbitrary labelling of the fibres.
The differences of coordinates must be locally constant on the overlaps. A global
trivialisation then supplies one labelling compatible with all coordinates.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Filter Set Topology

namespace TopologyByExample.OpenProblems.CondensedTopology.DoubleCover

variable {X I : Type} [TopologicalSpace X]

/-- The labels are constant in a neighbourhood of each point of the indicated set. -/
def Local (s : Set X) (f : X → Bool) : Prop :=
  ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x

/-- The transition between the two charts is continuous at this point. -/
def Match (f g : X → Bool) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, (f y ^^ g y) = (f x ^^ g x)

/-- Interchanging charts preserves continuity of the transition. -/
theorem Match.symm {f g : X → Bool} {x : X} (h : Match f g x) : Match g f x := by
  simpa only [Match, Bool.xor_comm] using h

/-- Transitions compose by adding in the group of order two. -/
theorem Match.trans {f g k : X → Bool} {x : X} (h : Match f g x) (h' : Match g k x) :
    Match f k x := by
  have aux (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
    cases a <;> cases b <;> cases c <;> decide
  filter_upwards [h, h'] with y hy hy'
  simpa only [aux] using congrArg₂ Bool.xor hy hy'

/-- A system of compatible binary coordinates on the given domains. -/
def Atlas (U : I → Set X) (d : I → X → Bool) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → Match (d i) (d j) x

/-- A compatible label assignment on a subdomain of the base. -/
def SectionOn (U : I → Set X) (d : I → X → Bool) (s : Set X) (f : X → Bool) : Prop :=
  ∀ i x, x ∈ U i → x ∈ s → Match f (d i) x

/-- The points of the cover. The second projection need not be continuous. -/
structure Sheet (U : I → Set X) (d : I → X → Bool) where
  /-- The point of the base. -/
  base : X
  /-- An arbitrary label in the fibre. -/
  tag : Bool

namespace Sheet

variable {U : I → Set X} {d : I → X → Bool}

/-- Transport along the sheet through the given point in chart `i`. -/
def move (e : Sheet U d) (i : I) (x : X) : Sheet U d :=
  ⟨x, (e.tag ^^ d i e.base) ^^ d i x⟩

instance : TopologicalSpace (Sheet U d) where
  IsOpen s := ∀ e ∈ s, ∀ i, e.base ∈ U i → ∀ᶠ y in 𝓝 e.base, move e i y ∈ s
  isOpen_univ := fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ trivial
  isOpen_inter _ _ hs ht e he i hi := (hs e he.1 i hi).and (ht e he.2 i hi)
  isOpen_sUnion S hS e he i hi := by
    obtain ⟨s, hs, h⟩ := he
    exact (hS s hs e h i hi).mono fun _ hy ↦ mem_sUnion_of_mem hy hs

/-- The projection to the base is continuous. -/
theorem continuous_base : Continuous (base : Sheet U d → X) :=
  continuous_def.mpr fun _ hs _ he _ _ ↦ hs.mem_nhds he

private theorem xor_cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> decide

/-- The coordinate in a chart is locally constant at all points over its domain. -/
theorem tag_eventually (hu : ∀ i, IsOpen (U i)) (hd : Atlas U d) (i : I)
    (e : Sheet U d) (he : e.base ∈ U i) :
    ∀ᶠ z in 𝓝 e, (z.tag ^^ d i z.base) = (e.tag ^^ d i e.base) := by
  let s := {z : Sheet U d | z.base ∈ U i ∧ (z.tag ^^ d i z.base) = (e.tag ^^ d i e.base)}
  have hs : IsOpen s := by
    intro z hz j hj
    filter_upwards [(hu i).mem_nhds hz.1, hd j i z.base hj hz.1] with y hy h
    refine ⟨hy, ?_⟩
    change (((z.tag ^^ d j z.base) ^^ d j y) ^^ d i y) = _
    rw [Bool.xor_assoc, h, ← Bool.xor_assoc, xor_cancel]
    exact hz.2
  exact (eventually_mem_set.mpr (hs.mem_nhds (show e ∈ s from ⟨he, rfl⟩))).mono
    fun _ hz ↦ hz.2

/-- A fixed binary coordinate in a chart specifies a continuous local section. -/
theorem continuous_lift (i : I) (b : Bool) :
    Continuous (fun x : U i ↦ (⟨x.val, b ^^ d i x.val⟩ : Sheet U d)) := by
  refine continuous_def.mpr fun s hs ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have he := hs _ hx i x.property
  have h := (continuous_subtypeVal.continuousAt (x := x)).eventually he
  filter_upwards [h] with y hy
  simpa only [move, xor_cancel, mem_preimage] using hy

/-- Each open chart is evenly covered. -/
theorem evenly (hu : ∀ i, IsOpen (U i)) (hd : Atlas U d) (i : I) (x : X) (hx : x ∈ U i) :
    IsEvenlyCovered (base : Sheet U d → X) x (Fin 2) := by
  let p : Sheet U d → X := base
  let r (z : p ⁻¹' U i) := z.val.tag ^^ d i z.val.base
  have hr : Continuous r := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    apply (continuousAt_const (y := r z)).congr
    exact ((continuous_subtypeVal.continuousAt (x := z)).eventually
      (tag_eventually hu hd i z.val z.property)).mono fun _ h ↦ h.symm
  refine ⟨inferInstance, U i, hx, hu i, (hu i).preimage continuous_base, ?_⟩
  refine ⟨{
    toFun := fun z ↦ (⟨p z.val, z.property⟩, finTwoEquiv.symm (r z))
    invFun := fun z ↦ ⟨⟨z.1.val, finTwoEquiv z.2 ^^ d i z.1.val⟩, z.1.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ ↦ rfl⟩
  · rintro ⟨⟨y, b⟩, hy⟩
    apply Subtype.ext
    simp only [r, p, Equiv.apply_symm_apply, xor_cancel]
  · rintro ⟨⟨y, hy⟩, b⟩
    simp only [r, xor_cancel, Equiv.symm_apply_apply]
    rfl
  · exact ((continuous_base.comp continuous_subtypeVal).subtype_mk _).prodMk
      (finTwoEquiv.toHomeomorphOfDiscrete.symm.continuous.comp hr)
  · exact continuous_prod_of_discrete_right.mpr fun b ↦
      (continuous_lift i (finTwoEquiv b)).subtype_mk _

end Sheet

/-- Any family of compatible charts covering the base has a common section if every
double cover of the base is trivial. -/
theorem section_of_trivial (h : AllDoubleCoversTrivial X)
    {U : I → Set X} {d : I → X → Bool} (hu : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hd : Atlas U d) :
    ∃ f, SectionOn U d univ f := by
  obtain ⟨t, ht⟩ := h (Sheet U d) Sheet.base (fun x ↦ by
    obtain ⟨i, hi⟩ := hc x
    exact Sheet.evenly hu hd i x hi)
  let g (x : X) := t.symm (x, 0)
  have hg : Continuous g := t.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hb (x : X) : (g x).base = x := by
    rw [← ht]
    simp only [g, Homeomorph.apply_symm_apply]
  refine ⟨fun x ↦ (g x).tag, fun i x hi _ ↦ ?_⟩
  have he := hg.continuousAt.eventually
    (Sheet.tag_eventually hu hd i (g x) (by rwa [hb]))
  simpa only [hb, Match] using he

end TopologyByExample.OpenProblems.CondensedTopology.DoubleCover
