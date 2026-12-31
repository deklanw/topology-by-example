/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.Forcing.LargeCardinals.Ultrapower.Agreement
public import TopologyByExample.Forcing.LargeCardinals.Ultrapower.CriticalPoint
public import TopologyByExample.Forcing.FormulaMeta.HTheta
public import TopologyByExample.Forcing.FormulaMeta.Tactic

/-!
# The embedding given by a supercompact cardinal

We collect the properties of the ultrapower of a transitive model by a normal
fine ultrafilter that are used to reflect a statement about a successor
cardinal above a supercompact cardinal: elementarity for uniformly definable
predicates, closure under small subsets of the ultrapower, the restriction of
the embedding to the given ordinal, and the pointwise images of small sets.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula

/-- An elementary embedding of `M` into an inner model `N` moving `κ` above `L`, such that
`N` contains the subsets of size at most `L`. -/
structure Emb (M N : Set ZFSet.{u}) [TransitiveModel M] [TransitiveModel N]
    (j : ZFSet.{u} → ZFSet.{u}) (κ L : ZFSet.{u}) : Prop where
  /-- The target is an inner model. -/
  sub : N ⊆ M
  /-- The embedding takes values in the target. -/
  map : ∀ x ∈ M, j x ∈ N
  /-- Elementarity. -/
  elem : ∀ (φ : ZFFormula) (ρ : ℕ → ZFSet.{u}), (∀ i, ρ i ∈ M) →
    (Realize M φ ρ ↔ Realize N φ (j ∘ ρ))
  /-- The restriction to `L` belongs to the target. -/
  graph : ∃ e ∈ N, IsFunction e ∧ dom e = L ∧ ∀ α ∈ L, Forcing.apply e α = j α
  /-- The critical ordinal is sent above `L`. -/
  large : L ∈ j κ
  /-- Closure under subsets of size at most `L`. -/
  closed : ∀ X ∈ M, (∀ y ∈ X, y ∈ N) → HasInjectionIn M X L → X ∈ N
  /-- Ordinals below the critical point are fixed. -/
  fixed : ∀ α ∈ κ, j α = α

/-- A supercompact cardinal gives such an embedding for every larger ordinal. -/
theorem exists_emb {M : Set ZFSet.{u}} [TransitiveModel M] {κ L : ZFSet.{u}}
    (hk : IsSupercompactIn M κ) (hL : L ∈ M) (hLo : L.IsOrdinal) (hkL : κ ⊆ L) :
    ∃ (N : Set ZFSet.{u}) (_ : TransitiveModel N) (j : ZFSet.{u} → ZFSet.{u}),
      Emb M N j κ L := by
  obtain ⟨hκ, hω, hr, hs⟩ := hk
  obtain ⟨U, -, hU⟩ := hs L hL hLo hkL
  let : TransitiveModel (ultrapowerCarrier M hκ hω hL hU) :=
    transitiveModel_ultrapowerCarrier hκ hω hL hU
  obtain ⟨-, -, ⟨e, he, heb, hea⟩, hl⟩ :=
    ultrapower_idCollapse_and_j_kappa_gt_lambda hκ hω hr.1 hL hLo hU
  exact ⟨ultrapowerCarrier M hκ hω hL hU, inferInstance, ultrapowerEmb M hκ hω hL hU, {
    sub := ultrapowerCarrier_subset hκ hω hL hU
    map := fun _ hx ↦ ultrapowerEmb_mem_carrier hκ hω hL hU hx
    elem := fun φ ρ hρ ↦ ultrapowerEmb_elementary hκ hω hL hU φ ρ hρ
    graph := ⟨e, he, isFunction_of_isFunc heb.1.1, dom_eq_of_isFunc heb.1.1, hea⟩
    large := hl
    closed := fun X hX hs hi ↦
      subset_mem_ultrapower_of_hasInjectionIn hκ hω hr.1 hL hLo hU hX hs hi
    fixed := fun α hα ↦ j_U_eq_self_of_lt_kappa hκ hω hr.1.1 hL hU hα }⟩

namespace Emb

variable {M N : Set ZFSet.{u}} [TransitiveModel M] [TransitiveModel N]
  {j : ZFSet.{u} → ZFSet.{u}} {κ L : ZFSet.{u}} (h : Emb M N j κ L)
include h

/-- Elementarity for predicates given by one formula in all transitive models. -/
theorem uniform {P : ∀ (V : Set ZFSet.{u}) [TransitiveModel V], (ℕ → ZFSet.{u}) → Prop}
    (hP : Uniform P) (ρ : ℕ → ZFSet.{u}) (hρ : ∀ i, ρ i ∈ M) : P M ρ ↔ P N (j ∘ ρ) := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ M ρ hρ).symm.trans ((h.elem φ ρ hρ).trans (hφ N _ fun i ↦ h.map _ (hρ i)))

/-- Elementarity with a list of six parameters. -/
theorem iff6 (P : ∀ (V : Set ZFSet.{u}) [TransitiveModel V], ZFSet.{u} → ZFSet.{u} → ZFSet.{u} →
      ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (hP : Uniform fun V _ ρ ↦ P V (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5))
    {a b c d e f : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M)
    (hf : f ∈ M) : P M a b c d e f ↔ P N (j a) (j b) (j c) (j d) (j e) (j f) :=
  h.uniform hP (fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f)
    fun | 0 => ha | 1 => hb | 2 => hc | 3 => hd | 4 => he | _ + 5 => hf

/-- Elementarity with three parameters. -/
theorem iff3 (P : ∀ (V : Set ZFSet.{u}) [TransitiveModel V], ZFSet.{u} → ZFSet.{u} → ZFSet.{u} →
      Prop)
    (hP : Uniform fun V _ ρ ↦ P V (ρ 0) (ρ 1) (ρ 2))
    {a b c : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    P M a b c ↔ P N (j a) (j b) (j c) :=
  h.uniform hP (fun | 0 => a | 1 => b | _ => c) fun | 0 => ha | 1 => hb | _ + 2 => hc

/-- The embedding preserves and reflects membership. -/
theorem mem_iff {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : j x ∈ j y ↔ x ∈ y :=
  (h.iff3 (fun _ _ x y _ ↦ x ∈ y) (by uform_auto) hx hy hy).symm

/-- The embedding is injective. -/
theorem inj {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (he : j x = j y) : x = y :=
  (h.iff3 (fun _ _ x y _ ↦ x = y) (by uform_auto) hx hy hy).mpr he

/-- The embedding preserves inclusion. -/
theorem subset {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hs : x ⊆ y) : j x ⊆ j y :=
  (h.iff3 (fun _ _ x y _ ↦ x ⊆ y) (by uform_auto) hx hy hy).mp hs

/-- The embedding preserves ordinals. -/
theorem ordinal {x : ZFSet.{u}} (hx : x ∈ M) (ho : x.IsOrdinal) : (j x).IsOrdinal :=
  (h.iff3 (fun _ _ x _ _ ↦ x.IsOrdinal) (by uform_auto) hx hx hx).mp ho

/-- The embedding preserves functions. -/
theorem isFunc {f A B : ZFSet.{u}} (hf : f ∈ M) (hA : A ∈ M) (hB : B ∈ M)
    (hff : ZFSet.IsFunc A B f) : ZFSet.IsFunc (j A) (j B) (j f) :=
  (h.iff3 (fun _ _ A B f ↦ ZFSet.IsFunc A B f) (by uform_auto) hA hB hf).mp hff

/-- The embedding commutes with evaluation. -/
theorem apply {f x : ZFSet.{u}} (hf : f ∈ M) (hx : x ∈ M) :
    j (Forcing.apply f x) = Forcing.apply (j f) (j x) :=
  (h.iff3 (fun _ _ y f x ↦ y = Forcing.apply f x) (by uform_auto) (apply_mem hf hx) hf hx).mp rfl

/-- The image of a set smaller than the critical point is its pointwise image. -/
theorem small {y γ : ZFSet.{u}} (hy : y ∈ M) (hκ : κ ∈ M) (hko : κ.IsOrdinal) (hγ : γ ∈ κ)
    (hi : HasInjectionIn M y γ) {z : ZFSet.{u}} (hz : z ∈ j y) : ∃ x ∈ y, j x = z := by
  have hγM := trans hκ hγ
  rcases ZFSet.eq_empty_or_nonempty y with rfl | ⟨a, ha⟩
  · have : j ∅ = (∅ : ZFSet.{u}) := by
      refine (h.iff3 (fun _ _ x _ _ ↦ ∀ z ∈ x, z ≠ z) (by uform_auto) hy hy hy).mp
        (fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim) |> fun h ↦ ?_
      exact (ZFSet.eq_empty _).mpr fun z hz ↦ h z hz rfl
    exact (ZFSet.notMem_empty _ (this ▸ hz)).elim
  · obtain ⟨f, hf, hff, hfs⟩ := hasSurjectionIn_of_hasInjectionIn hy hγM ha hi
    have he : ∀ z ∈ y, ∃ x ∈ γ, z = Forcing.apply f x := fun z hz ↦ by
      obtain ⟨x, hx, hp⟩ := hfs z hz
      exact ⟨x, hx, (apply_eq_of_mem (isFunction_of_isFunc hff) hp).symm⟩
    obtain ⟨x, hx, rfl⟩ := (h.iff3 (fun _ _ y γ f ↦ ∀ z ∈ y, ∃ x ∈ γ, z = Forcing.apply f x)
      (by uform_auto) hy hγM hf).mp he z hz
    rw [h.fixed γ hγ] at hx
    refine ⟨Forcing.apply f x, apply_mem_codomain hff hx, ?_⟩
    rw [h.apply hf (trans hγM hx), h.fixed x (hko.isTransitive.mem_trans hx hγ)]

end Emb

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
