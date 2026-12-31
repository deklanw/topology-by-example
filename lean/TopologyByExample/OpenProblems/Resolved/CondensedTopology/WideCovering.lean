/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideEmbed
public import TopologyByExample.Forcing.Combinatorics.ClubRegular
public import TopologyByExample.Forcing.Definability.Choice

/-!
# A short cofinal family of small sets above a supercompact cardinal

Let `κ` be supercompact and let `L ≥ κ` be regular. There is a family of `L`
many subsets of `L`, each of size less than `κ`, such that every subset of
size less than `κ` is contained in a member of the family. This is the main
part of Solovay's theorem on the singular cardinals hypothesis above a
supercompact cardinal.

Choose a short cofinal subset of each ordinal below `L` that has one. Applied to the supremum of
the pointwise image of `L`, the image of this choice meets the image of many
disjoint intervals. The set of intervals met by each chosen cofinal subset is small,
and these sets form the required family.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula

namespace Emb

variable {M N : Set ZFSet.{u}} [TransitiveModel M] [TransitiveModel N]
  {j : ZFSet.{u} → ZFSet.{u}} {κ L : ZFSet.{u}} (h : Emb M N j κ L)
include h

/-- The supremum of the pointwise image of `L` lies below the image of `L`. -/
theorem exists_sup (hκ : κ ∈ M) (hL : L ∈ M) (hr : IsRegularUncountableIn M L) (hkL : κ ⊆ L) :
    ∃ S ∈ N, ∃ δ ∈ j L, S ⊆ j L ∧ S ⊆ δ ∧ HasInjectionIn N S L ∧
      (∀ α ∈ L, j α ∈ S) ∧ (∀ x ∈ S, ∃ α ∈ L, j α = x) ∧ ∀ β ∈ δ, ∃ α ∈ L, β ∈ j α := by
  obtain ⟨e, he, hef, hed, hea⟩ := h.graph
  have ho := hr.1.1.1
  have hj : IsRegularUncountableIn N (j L) :=
    (h.iff3 (fun V _ L _ _ ↦ IsRegularCardinalIn V L ∧ ZFSet.omega ∈ L)
      (by uform_auto) hL hL hL).mp hr
  have hS : ran e ∈ N := ran_mem he
  have h₁ : ∀ α ∈ L, j α ∈ ran e := fun α hα ↦ by
    rw [← hea α hα]
    exact mem_ran.mpr ⟨α, pair_apply_mem hef (hed.symm ▸ hα)⟩
  have h₂ : ∀ x ∈ ran e, ∃ α ∈ L, j α = x := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := (mem_ran_iff hef).mp hx
    exact ⟨α, hed ▸ hα, (hea α (hed ▸ hα)).symm⟩
  have hsub : ran e ⊆ j L := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := h₂ x hx
    exact (h.mem_iff (trans hL hα) hL).mpr hα
  have hi : HasInjectionIn N (ran e) L := hed ▸ hasInjectionIn_ran_dom he hef
  obtain ⟨β, hβ, hb⟩ := exists_bound_lt_of_regular (h.map _ hL) hj.1 hj.2 hS hsub
    ⟨L, h.subset hκ hL hkL h.large, hi⟩
  have hso : (ZFSet.sUnion (ran e)).IsOrdinal :=
    isOrdinal_sUnion fun x hx ↦ hj.1.1.1.mem (hsub hx)
  have hlim := isLimitOrdinal_of_isCardinalIn hL hr.1.1 (ho.isTransitive _ hr.2)
  refine ⟨ran e, hS, ZFSet.sUnion (ran e), ?_, hsub, ?_, hi, h₁, h₂, ?_⟩
  · refine hso.mem_of_subset_of_mem hj.1.1.1 (fun x hx ↦ ?_) hβ
    obtain ⟨y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hx
    exact (hj.1.1.1.mem hβ).isTransitive.mem_trans hxy (hb y hy)
  · intro x hx
    obtain ⟨α, hα, rfl⟩ := h₂ x hx
    have hs := hlim.2.2 α hα
    exact ZFSet.mem_sUnion.mpr ⟨_, h₁ _ hs,
      (h.mem_iff (trans hL hα) (trans hL hs)).mpr (ZFSet.mem_insert _ _)⟩
  · intro β hβ
    obtain ⟨y, hy, hby⟩ := ZFSet.mem_sUnion.mp hβ
    obtain ⟨α, hα, rfl⟩ := h₂ y hy
    exact ⟨α, hα, hby⟩

/-- A regular cardinal above a supercompact cardinal carries a cofinal family of small sets
indexed by itself. -/
theorem exists_cofinal_family (hκ : κ ∈ M) (hκo : κ.IsOrdinal) (h0 : ∅ ∈ κ) (hL : L ∈ M)
    (hr : IsRegularUncountableIn M L) (hkL : κ ⊆ L) :
    ∃ F ∈ M, IsFunction F ∧ dom F = L ∧
      (∀ α ∈ L, Forcing.apply F α ∈ pKappaLambdaIn M κ L) ∧
      ∀ y ∈ pKappaLambdaIn M κ L, ∃ α ∈ L, y ⊆ Forcing.apply F α := by
  have ho := hr.1.1.1
  obtain ⟨S, hS, δ, hδ, hSL, hSδ, hSi, hS₁, hS₂, hδL⟩ := h.exists_sup hκ hL hr hkL
  obtain ⟨e, he, hef, hed, hea⟩ := h.graph
  let W := pKappaLambdaIn M κ L
  have hW : W ∈ M := pKappaLambdaIn_mem hκ hL
  have hNM := h.sub
  have hwf {x : ZFSet.{u}} (hx : x ∈ W) : x ∈ M ∧ x ⊆ L ∧ ∃ γ ∈ κ, HasInjectionIn M x γ :=
    (mem_pKappaLambdaIn hL).mp hx
  -- Choose short cofinal sets.
  obtain ⟨c, hc, hcf, hcp⟩ := exists_selector_of_definable hL hW
    (P := fun α x ↦ (∃ x' ∈ W, x' ⊆ α ∧ ∀ β ∈ α, ∃ γ ∈ x', β ⊆ γ) →
      x ⊆ α ∧ ∀ β ∈ α, ∃ γ ∈ x, β ⊆ γ) (by zfdef) fun α _ ↦ by
      by_cases hx : ∃ x' ∈ W, x' ⊆ α ∧ ∀ β ∈ α, ∃ γ ∈ x', β ⊆ γ
      · obtain ⟨x, hx, hx'⟩ := hx
        exact ⟨x, hx, fun _ ↦ hx'⟩
      · exact ⟨∅, empty_mem_pKappaLambdaIn hL h0, fun h ↦ (hx h).elim⟩
  -- The set chosen at the supremum of the pointwise image.
  let A := Forcing.apply (j c) δ
  have hAN : A ∈ N := apply_mem (h.map c hc) (trans (h.map L hL) hδ)
  have hA : A ⊆ δ ∧ ∀ β ∈ δ, ∃ γ ∈ A, β ⊆ γ := by
    have hSW : S ∈ j W := by
      refine (h.iff3 (fun V _ L κ W ↦ ∀ x ∈ V, x ⊆ L → (∃ γ ∈ κ, HasInjectionIn V x γ) → x ∈ W)
        (by uform_auto) hL hκ hW).mp
        (fun x hx hs hi ↦ (mem_pKappaLambdaIn hL).mpr ⟨hx, hs, hi⟩) S hS hSL ⟨L, h.large, hSi⟩
    refine (h.iff3 (fun V _ L c W ↦ ∀ α ∈ L, (∃ x' ∈ W, x' ⊆ α ∧ ∀ β ∈ α, ∃ γ ∈ x', β ⊆ γ) →
      Forcing.apply c α ⊆ α ∧ ∀ β ∈ α, ∃ γ ∈ Forcing.apply c α, β ⊆ γ)
        (by uform_auto) hL hc hW).mp hcp δ hδ ⟨S, hSW, hSδ, fun β hβ ↦ ?_⟩
    obtain ⟨α, hα, hb⟩ := hδL β hβ
    exact ⟨j α, hS₁ α hα, (h.ordinal (trans hL hα) (ho.mem hα)).isTransitive _ hb⟩
  -- The end of the first interval starting at a given ordinal which meets this set.
  have heM := hNM he
  have hAM := hNM hAN
  obtain ⟨b, hb, hbf, hbp⟩ := exists_selector_of_definable hL hL
    (P := fun η β ↦ ∃ a ∈ A, Forcing.apply e η ⊆ a ∧ a ∈ Forcing.apply e β) (by zfdef)
    fun η hη ↦ by
      obtain ⟨a, ha, hs⟩ := hA.2 (j η) (hSδ (hS₁ η hη))
      obtain ⟨β, hβ, hab⟩ := hδL a (hA.1 ha)
      exact ⟨β, hβ, a, ha, by rwa [hea η hη], by rwa [hea β hβ]⟩
  -- A set of starting points of disjoint intervals.
  obtain ⟨C, hC, hCc, hCb⟩ := exists_club_closed_at hL hr
    (R := fun γ β ↦ β = Forcing.apply b γ) (by zfdef)
    fun γ hγ ↦ ⟨_, apply_mem_codomain hbf hγ, rfl⟩
  have hdis : ∀ x ∈ C, ∀ y ∈ C, x ∈ y → Forcing.apply b x ∈ y := fun x _ y hy hxy ↦ by
    obtain ⟨β, hβ, -, _, hβ', rfl⟩ := (hCb y hy).2 x hxy
    exact (ho.mem (hCc.1 hy)).isTransitive.mem_trans hβ' hβ
  obtain ⟨g, hg, hgi⟩ : HasInjectionIn M L C := by
    refine hasInjectionIn_of_not_exists_lt_card hL hr.1.1 hC fun ⟨μ, hμ, hi⟩ ↦ ?_
    obtain ⟨β, hβ, hb'⟩ := exists_bound_lt_of_regular hL hr.1 hr.2 hC hCc.1 ⟨μ, hμ, hi⟩
    obtain ⟨γ, hγ, hβγ⟩ := hCc.2.1 β hβ
    exact ZFSet.mem_asymm hβγ (hb' γ hγ)
  have hgC {i : ZFSet.{u}} (hi : i ∈ L) : Forcing.apply g i ∈ C := apply_mem_codomain hgi.1 hi
  have hgL {i : ZFSet.{u}} (hi : i ∈ L) : Forcing.apply g i ∈ L := hCc.1 (hgC hi)
  -- The indices of the intervals met by each chosen cofinal set.
  let Q (i a : ZFSet.{u}) : Prop :=
    Forcing.apply g i ⊆ a ∧ a ∈ Forcing.apply b (Forcing.apply g i)
  let Fa (α : ZFSet.{u}) := ZFSet.sep (fun i ↦ ∃ a ∈ Forcing.apply c α, Q i a) L
  have hFd : Definable2 M fun x y ↦ y = Fa x := by
    have : Definable2 M fun x y ↦ ∀ i ∈ M, i ∈ y ↔ i ∈ L ∧ ∃ a ∈ Forcing.apply c x,
      Forcing.apply g i ⊆ a ∧ a ∈ Forcing.apply b (Forcing.apply g i) := by zfdef
    refine this.of_iff fun ρ hρ ↦ ?_
    refine ⟨fun h ↦ ZFSet.ext fun i ↦ ?_, fun h i _ ↦ ?_⟩
    · rw [ZFSet.mem_sep]
      exact ⟨fun hi ↦ (h i (trans (hρ 1) hi)).mp hi, fun hi ↦ (h i (trans hL hi.1)).mpr hi⟩
    · rw [show ρ 1 = Fa (ρ 0) from h, ZFSet.mem_sep]
  have hFM (α : ZFSet.{u}) (hα : α ∈ M) : Fa α ∈ M :=
    sep_mem_of_definable (P := fun i ↦ ∃ a ∈ Forcing.apply c α, Q i a)
      (by unfold Q; zfdef) hL
  obtain ⟨F, hF, hFf, hFdom, hFa⟩ := mkFuncIn_mem hL (fun α hα ↦ hFM α (trans hL hα)) hFd
  refine ⟨F, hF, hFf, hFdom, fun α hα ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hFa α hα]
    have hcW := hwf (apply_mem_codomain hcf hα)
    obtain ⟨γ, hγ, hi⟩ := hcW.2.2
    refine (mem_pKappaLambdaIn hL).mpr ⟨hFM α (trans hL hα), ZFSet.sep_subset, γ, hγ, ?_⟩
    refine hasInjectionIn_trans (hFM α (trans hL hα)) hcW.1 (trans hκ hγ) ?_ hi
    refine hasInjectionIn_of_selector (P := Q) (hFM α (trans hL hα)) hcW.1
      (by unfold Q; zfdef) (fun i hi ↦ (ZFSet.mem_sep.mp hi).2) ?_
    intro i hi i' hi' a ha ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    have hiL := (ZFSet.mem_sep.mp hi).1
    have hiL' := (ZFSet.mem_sep.mp hi').1
    refine hgi.apply_inj hiL hiL' ?_
    have hao := ho.mem (hcW.2.1 ha)
    have aux {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ∈ y)
        (hxa : a ∈ Forcing.apply b x) (hya : y ⊆ a) : False :=
      ZFSet.mem_irrefl a (hya ((ho.mem (hCc.1 hy)).isTransitive.mem_trans hxa (hdis x hx y hy hxy)))
    rcases (ho.mem (hgL hiL)).mem_trichotomous (ho.mem (hgL hiL')) with hlt | heq | hgt
    · exact (aux (hgC hiL) (hgC hiL') hlt h₂ h₃).elim
    · exact heq
    · exact (aux (hgC hiL') (hgC hiL) hgt h₄ h₁).elim
  · obtain ⟨hyM, hyL, γ, hγ, hyi⟩ := hwf hy
    have hin : ∀ α ∈ L, ∀ i ∈ L, (∃ a ∈ Forcing.apply c α, Forcing.apply g i ⊆ a ∧
        a ∈ Forcing.apply b (Forcing.apply g i)) → i ∈ Forcing.apply F α := fun α hα i hi hq ↦ by
      rw [hFa α hα]
      exact ZFSet.mem_sep.mpr ⟨hi, hq⟩
    have hin' := (h.iff6 (fun _ _ L c g b F _ ↦ ∀ α ∈ L, ∀ i ∈ L,
      (∃ a ∈ Forcing.apply c α, Forcing.apply g i ⊆ a ∧ a ∈ Forcing.apply b (Forcing.apply g i)) →
        i ∈ Forcing.apply F α) (by uform_auto) hL hc hg hb hF hF).mp hin δ hδ
    refine (h.iff3 (fun _ _ y F L ↦ ∃ α ∈ L, y ⊆ Forcing.apply F α)
      (by uform_auto) hyM hF hL).mpr ⟨δ, hδ, fun z hz ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := h.small hyM hκ hκo hγ hyi hz
    have hiL := hyL hi
    have hiM := trans hL hiL
    have hgiM := trans hL (hgL hiL)
    obtain ⟨a, ha, h₁, h₂⟩ := hbp _ (hgL hiL)
    refine hin' (j i) ((h.mem_iff hiM hL).mpr hiL) ⟨a, ha, ?_⟩
    rw [← h.apply hg hiM, ← h.apply hb hgiM, ← hea _ (hgL hiL),
      ← hea _ (apply_mem_codomain hbf (hgL hiL))]
    exact ⟨h₁, h₂⟩

end Emb

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
