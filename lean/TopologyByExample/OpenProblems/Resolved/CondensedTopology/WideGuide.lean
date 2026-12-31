/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideEmbed
public import TopologyByExample.Forcing.Cardinals.AlephOne

/-!
# Points of a list of sets where the generated ideal is large

Let `T` be a sequence of subsets of `W`, indexed by an ordinal. A point `δ` is
bad for `T` and `θ` if functions from `θ` to `δ` are bounded and there is a
subset `a` of `W`, of size at most `θ`, such that arbitrarily late members of the sequence
below `δ` are countably infinite subsets of `a` with finite intersection
with all members of a given earlier segment.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula

/-- The member `T ξ` is a countably infinite subset of `a` that has finite intersection with
the members of `T` below `β`. -/
def Escapes (V : Set ZFSet.{u}) (T β ξ a : ZFSet.{u}) : Prop :=
  Forcing.apply T ξ ⊆ a ∧ HasInjectionIn V ZFSet.omega (Forcing.apply T ξ) ∧
    HasInjectionIn V (Forcing.apply T ξ) ZFSet.omega ∧
    ∀ γ ∈ β, ¬ HasInjectionIn V ZFSet.omega (Forcing.apply T ξ ∩ Forcing.apply T γ)

/-- The point `δ` is bad for the sequence `T` of subsets of `W` and the size `θ`. -/
def Bad (V : Set ZFSet.{u}) (T W θ δ : ZFSet.{u}) : Prop :=
  ∅ ∈ δ ∧ (∀ f ∈ V, ZFSet.IsFunc θ δ f → ∃ β ∈ δ, ∀ i ∈ θ, Forcing.apply f i ∈ β) ∧
    ∃ a ∈ V, a ⊆ W ∧ HasInjectionIn V a θ ∧ ∀ β ∈ δ, ∃ ξ ∈ δ, β ∈ ξ ∧ Escapes V T β ξ a

theorem Escapes.mono {V : Set ZFSet.{u}} {T β β' ξ a a' : ZFSet.{u}} (h : Escapes V T β ξ a)
    (hβ : β' ⊆ β) (ha : Forcing.apply T ξ ⊆ a') : Escapes V T β' ξ a' :=
  ⟨ha, h.2.1, h.2.2.1, fun γ hγ ↦ h.2.2.2 γ (hβ hγ)⟩

/-- The size `θ` is an infinite cardinal with at most `θ⁺` subsets. -/
def GoodSize (V : Set ZFSet.{u}) [TransitiveModel V] (θ : ZFSet.{u}) : Prop :=
  IsCardinalIn V θ ∧ ZFSet.omega ⊆ θ ∧ HasInjectionIn V (powersetIn V θ) (cardSuccIn V θ)

/-- An internal formulation of the hypotheses of the topological argument. The ordinal `μ` is
the width, the regular cardinal `l` is its successor and has size `2 ^ μ`, the sequence `D`
shows that `μ` has countable cofinality, and `Y` lists a cofinal family of
countable subsets of `μ`. The bad points of this list form a stationary set. -/
def Guide (V : Set ZFSet.{u}) [TransitiveModel V] (μ l D Y : ZFSet.{u}) : Prop :=
  μ.IsOrdinal ∧ IsRegularCardinalIn V l ∧ ZFSet.omega ∈ l ∧ (∀ ξ ∈ l, HasInjectionIn V ξ μ) ∧
    HasInjectionIn V (powersetIn V μ) l ∧
    (∀ n ∈ ZFSet.omega, Forcing.apply D n ⊆ μ ∧ ¬ HasInjectionIn V μ (Forcing.apply D n)) ∧
    (∀ x ∈ μ, ∃ n ∈ ZFSet.omega, x ∈ Forcing.apply D n) ∧
    HasInjectionIn V (powersetIn V (powersetIn V ZFSet.omega)) μ ∧
    (∀ ξ ∈ l, Forcing.apply Y ξ ⊆ μ ∧ HasInjectionIn V (Forcing.apply Y ξ) ZFSet.omega) ∧
    (∀ y ∈ V, y ⊆ μ → HasInjectionIn V y ZFSet.omega → ∃ ξ ∈ l, y ⊆ Forcing.apply Y ξ) ∧
    ∀ C ∈ V, IsClubInAt l C → ∃ δ ∈ C, Bad V Y μ ZFSet.omega δ

/-- The continuum hypothesis together with the existence of the objects in `Guide`. -/
def GuideIn (V : Set ZFSet.{u}) [TransitiveModel V] : Prop :=
  CHIn V ∧ ∃ μ ∈ V, ∃ l ∈ V, ∃ D ∈ V, ∃ Y ∈ V, Guide V μ l D Y

theorem uniform_escapes :
    Uniform.{u} fun V _ ρ ↦ Escapes V (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  unfold Escapes
  uform_auto

theorem uniform_bad :
    Uniform.{u} fun V _ ρ ↦ Bad V (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  unfold Bad Escapes
  uform_auto

theorem uniform_goodSize : Uniform.{u} fun V _ ρ ↦ GoodSize V (ρ 0) := by
  unfold GoodSize
  uform_auto

theorem uniform_guideIn : Uniform.{u} fun V _ _ ↦ GuideIn V := by
  unfold GuideIn CHIn aleph1In Guide Bad Escapes IsClubInAt
  uform_auto

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
