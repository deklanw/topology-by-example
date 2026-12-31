/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideReflect
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.DoubleCollapse
public import TopologyByExample.Forcing.Preservation.CCCClubs

/-!
# Collapsing one small cardinal

Let `θ` be the size below the supercompact cardinal for which the bad points of
the list of small subsets of `μ` meet all closed unbounded subsets of `μ⁺`.
After adding a surjection from the natural numbers onto `θ` with finite conditions, the members of
the list of size at most `θ` form a cofinal family of countable subsets of `μ`, and the same
points are bad for this family. The continuum hypothesis holds in the extension.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula Forcing.Reflection
  ChangModel

/-- The ground objects used for the collapse. -/
structure Ready (M : CTM.{u}) (κ μ D T Y θ : ZFSet.{u}) : Prop where
  super : IsSupercompactIn M.carrier κ
  cuts : Cuts M.carrier κ μ D
  list : T ∈ M.carrier
  func : ZFSet.IsFunc (cardSuccIn M.carrier μ) (pKappaLambdaIn M.carrier κ μ) T
  onto : ∀ y ∈ pKappaLambdaIn M.carrier κ μ, ∃ ξ ∈ cardSuccIn M.carrier μ,
    Forcing.apply T ξ = y
  lt : θ ∈ κ
  size : GoodSize M.carrier θ
  bad : ∀ C ∈ M.carrier, IsClubInAt (cardSuccIn M.carrier μ) C →
    ∃ δ ∈ C, Bad M.carrier T μ θ δ
  short : Y ∈ M.carrier
  same : ∀ ξ ∈ cardSuccIn M.carrier μ, HasInjectionIn M.carrier (Forcing.apply T ξ) θ →
    Forcing.apply Y ξ = Forcing.apply T ξ
  sub : ∀ ξ ∈ cardSuccIn M.carrier μ, Forcing.apply Y ξ ⊆ Forcing.apply T ξ
  small : ∀ ξ ∈ cardSuccIn M.carrier μ, HasInjectionIn M.carrier (Forcing.apply Y ξ) θ

/-- A supercompact cardinal provides the ground objects. -/
theorem exists_ready (M : CTM.{u}) {κ : ZFSet.{u}} (hk : IsSupercompactIn M.carrier κ) :
    ∃ μ D T Y θ, Ready M κ μ D T Y θ := by
  obtain ⟨μ, D, c⟩ := exists_cuts hk.1 hk.2.2.1.1.1
  obtain ⟨T, hT, hTf, hTs⟩ := c.exists_list hk
  obtain ⟨θ, hθ, hg, hb⟩ := c.exists_size hk hT hTf hTs
  have hL := cardSuccIn_mem c.mem
  have hX := pKappaLambdaIn_mem hk.1 c.mem
  have hθM := trans hk.1 hθ
  have h0 : ∅ ∈ pKappaLambdaIn M.carrier κ μ := (mem_pKappaLambdaIn c.mem).mpr
    ⟨empty_mem _, ZFSet.empty_subset _, θ, hθ, hasInjectionIn_of_subset (empty_mem _)
      (ZFSet.empty_subset _)⟩
  obtain ⟨Y, hY, hYf, hYs⟩ := exists_selector_of_definable (M := M.carrier)
    (I := cardSuccIn M.carrier μ) (B := pKappaLambdaIn M.carrier κ μ)
    (P := fun ξ y ↦ (HasInjectionIn M.carrier (Forcing.apply T ξ) θ → y = Forcing.apply T ξ) ∧
      (¬ HasInjectionIn M.carrier (Forcing.apply T ξ) θ → y = ∅)) hL hX (by
        unfold HasInjectionIn IsInjection; zfdef) fun ξ hξ ↦ by
      by_cases h : HasInjectionIn M.carrier (Forcing.apply T ξ) θ
      · exact ⟨_, apply_mem_codomain hTf hξ, fun _ ↦ rfl, fun hn ↦ (hn h).elim⟩
      · exact ⟨∅, h0, fun h' ↦ (h h').elim, fun _ ↦ rfl⟩
  refine ⟨μ, D, T, Y, θ, hk, c, hT, hTf, hTs, hθ, hg, hb, hY, fun ξ hξ ↦ (hYs ξ hξ).1,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · by_cases h : HasInjectionIn M.carrier (Forcing.apply T ξ) θ
    · rw [(hYs ξ hξ).1 h]
    · rw [(hYs ξ hξ).2 h]
      exact ZFSet.empty_subset _
  · by_cases h : HasInjectionIn M.carrier (Forcing.apply T ξ) θ
    · rwa [(hYs ξ hξ).1 h]
    · rw [(hYs ξ hξ).2 h]
      exact hasInjectionIn_of_subset (empty_mem _) (ZFSet.empty_subset _)

namespace Ready

variable {M : CTM.{u}} {κ μ D T Y θ : ZFSet.{u}} (r : Ready M κ μ D T Y θ) {G : Set ZFSet.{u}}

include r in
theorem mem : θ ∈ M.carrier := trans r.super.1 r.lt

/-- The collapse of `θ` to a countable ordinal. -/
abbrev poset : ForcingPoset M.carrier := firstCollapse r.mem

theorem bound : SmallChange.Bound M r.poset θ :=
  ⟨r.mem, r.size.1, r.size.2.1, first_size r.mem r.size.1 r.size.2.1⟩

include r in
theorem omega_sub : ZFSet.omega ⊆ μ :=
  r.cuts.card.1.isTransitive _ (r.cuts.base_subset r.super.2.1)

include r in
theorem lt_top : θ ∈ μ := r.cuts.base_subset r.lt

include r in
theorem top_mem : cardSuccIn M.carrier μ ∈ M.carrier := cardSuccIn_mem r.cuts.mem

include r in
theorem top_ordinal : (cardSuccIn M.carrier μ).IsOrdinal := isOrdinal_cardSuccIn r.cuts.mem

include r in
theorem mem_top : μ ∈ cardSuccIn M.carrier μ :=
  mem_cardSuccIn_of_isOrdinal r.cuts.mem r.cuts.card.1

include r in
theorem top_regular : IsRegularUncountableIn M.carrier (cardSuccIn M.carrier μ) :=
  isRegularCardinalIn_cardSuccIn r.cuts.mem r.cuts.card r.omega_sub

variable (hg : IsGeneric r.poset G)

theorem sub_ext : M.carrier ⊆ (M.extend _ hg).carrier := subset_genericExtension _ hg.one_mem

theorem countable : HasInjectionIn (M.extend _ hg).carrier θ ZFSet.omega :=
  Collapse.injection (M := M) omega_mem omega_regular r.mem hg

theorem countable_of {x : ZFSet.{u}} (hx : x ∈ M.carrier) (h : HasInjectionIn M.carrier x θ) :
    HasInjectionIn (M.extend _ hg).carrier x ZFSet.omega :=
  hasInjectionIn_trans (r.sub_ext hg hx) (r.sub_ext hg r.mem) omega_mem (h.mono (r.sub_ext hg))
    (r.countable hg)

/-- Countable subsets of ground ordinals are covered by ground sets of size at most `θ`. -/
theorem cover {x z : ZFSet.{u}} (hz : z ∈ M.carrier) (hs : x ⊆ z)
    (hx : HasInjectionIn (M.extend _ hg).carrier x ZFSet.omega) :
    ∃ C ∈ M.carrier, x ⊆ C ∧ C ⊆ z ∧ HasInjectionIn M.carrier C θ := by
  have hθ := r.mem
  have ho := isOrdinal_cardSuccIn hθ
  have hl := mem_cardSuccIn_of_isOrdinal hθ r.size.1.1
  have hω : ZFSet.omega ∈ cardSuccIn M.carrier θ :=
    isOrdinal_omega.mem_of_subset_of_mem ho r.size.2.1 hl
  obtain ⟨δ, hδ, C, hC, h₁, h₂, h₃⟩ := r.bound.cover hg (cardSuccIn_mem hθ) ho hl hω hz hs hx
  exact ⟨C, hC, h₁, h₂, hasInjectionIn_trans hC (trans (cardSuccIn_mem hθ) hδ) hθ h₃
    (hasInjectionIn_of_mem_cardSuccIn hθ hδ)⟩

theorem card_ext : IsCardinalIn (M.extend _ hg).carrier μ :=
  r.bound.preserves hg r.cuts.mem r.cuts.card r.lt_top

theorem regular_ext : IsRegularCardinalIn (M.extend _ hg).carrier (cardSuccIn M.carrier μ) :=
  regular_after_small r.bound hg r.top_mem r.top_regular.1
    (r.top_ordinal.isTransitive.mem_trans r.lt_top r.mem_top)

theorem succ_ext : cardSuccIn (M.extend _ hg).carrier μ = cardSuccIn M.carrier μ :=
  cardSuccIn_eq_of_subset (r.sub_ext hg) r.cuts.mem ((r.regular_ext hg).1.2 _ r.mem_top)

theorem ch : CHIn (M.extend _ hg).carrier :=
  EventualGCHIn.power_bound hg r.mem r.size.1 r.size.2.1 r.size.2.2 r.bound.size omega_mem
    r.size.2.1 (r.countable hg)

theorem pow_ext : HasInjectionIn (M.extend _ hg).carrier (powersetIn (M.extend _ hg).carrier μ)
    (cardSuccIn M.carrier μ) := by
  rw [← r.succ_ext hg]
  exact EventualGCHIn.power_bound hg r.cuts.mem r.cuts.card r.omega_sub
    (r.cuts.hasInjectionIn_powersetIn_cardSuccIn r.super)
    (hasInjectionIn_trans r.poset.P_mem r.mem r.cuts.mem r.bound.size
      (hasInjectionIn_of_subset r.mem (r.cuts.card.1.isTransitive _ r.lt_top)))
    (r.sub_ext hg r.cuts.mem) (fun _ h ↦ h) (hasInjectionIn_refl (r.sub_ext hg r.cuts.mem))

/-- The double power set of the natural numbers is smaller than `μ`. -/
theorem double_ext : HasInjectionIn (M.extend _ hg).carrier
    (powersetIn (M.extend _ hg).carrier (powersetIn (M.extend _ hg).carrier ZFSet.omega)) μ := by
  have hθ := r.mem
  have hs := r.sub_ext hg
  have hκ := r.super.1
  have hT := cardSuccIn_mem (M := M.carrier) hθ
  have hin := isStronglyInaccessibleIn_of_isSupercompactIn r.super
  have hκo := r.super.2.2.1.1.1
  have hlt : cardSuccIn M.carrier θ ∈ κ := by
    refine ((isOrdinal_cardSuccIn hθ).mem_or_subset hκo).resolve_right fun h ↦ ?_
    obtain ⟨γ, hγ, hi⟩ := hin.2.1 θ r.lt
    exact r.super.2.2.1.1.2 γ hγ (hasInjectionIn_trans hκ hT (trans hκ hγ)
      (hasInjectionIn_of_subset hκ h) (hasInjectionIn_trans hT (powersetIn_mem hθ) (trans hκ hγ)
        (hasInjectionIn_cardSuccIn_powersetIn hθ) hi))
  have h1 : aleph1In (M.extend _ hg).carrier = cardSuccIn M.carrier θ :=
    (renumber_countable M _ hθ r.size.1 r.size.2.1 r.bound.size hg (r.countable hg) 0).symm
  have hch := r.ch hg
  rw [CHIn, h1] at hch
  have hP := powersetIn_mem (M := (M.extend _ hg).carrier) omega_mem
  have hc := isCardinalIn_cardSuccIn (M := M.carrier) hθ
  have hω : ZFSet.omega ⊆ cardSuccIn M.carrier θ := fun x hx ↦
    hc.1.isTransitive.mem_trans (r.size.2.1 hx) (mem_cardSuccIn_of_isOrdinal hθ r.size.1.1)
  refine hasInjectionIn_trans (powersetIn_mem hP) (powersetIn_mem (hs hT)) (hs r.cuts.mem)
    (hasInjectionIn_powersetIn_of_hasInjectionIn hP (hs hT) hch) ?_
  refine hasInjectionIn_trans (powersetIn_mem (hs hT)) (hs (powersetIn_mem hT)) (hs r.cuts.mem)
    (forcing_powersetIn_bound_of_small M _ hg hT hc hω (hasInjectionIn_trans r.poset.P_mem hθ hT
      r.bound.size (hasInjectionIn_self_cardSuccIn hθ))) ?_
  exact (hasInjectionIn_trans (powersetIn_mem hT) hκ r.cuts.mem (hin.2.2.1 _ hlt)
    (hasInjectionIn_of_subset hκ r.cuts.base_subset)).mono hs

/-- The bad points of the list remain bad. -/
theorem bad_ext {δ : ZFSet.{u}} (hδ : δ ∈ cardSuccIn M.carrier μ) (h : Bad M.carrier T μ θ δ) :
    Bad (M.extend _ hg).carrier Y μ ZFSet.omega δ := by
  have hs := r.sub_ext hg
  have hδM := trans r.top_mem hδ
  have hlt {ξ : ZFSet.{u}} (h : ξ ∈ δ) : ξ ∈ cardSuccIn M.carrier μ :=
    r.top_ordinal.isTransitive.mem_trans h hδ
  obtain ⟨h0, hcof, a, ha, haμ, haθ, hesc⟩ := h
  refine ⟨h0, fun f hf hff ↦ ?_, a, hs ha, haμ, r.countable_of hg ha haθ, fun β hβ ↦ ?_⟩
  · have hfF := isFunction_of_isFunc hff
    have hfd := dom_eq_of_isFunc hff
    have hr : ran f ⊆ δ := fun y hy ↦ by
      obtain ⟨n, hn, rfl⟩ := (mem_ran_iff hfF).mp hy
      exact apply_mem_codomain hff (hfd ▸ hn)
    obtain ⟨C, hC, hfC, hCδ, hCθ⟩ := r.cover hg hδM hr (hfd ▸ hasInjectionIn_ran_dom hf hfF)
    have hfr : ∀ n ∈ ZFSet.omega, Forcing.apply f n ∈ C := fun n hn ↦
      hfC ((mem_ran_iff hfF).mpr ⟨n, hfd.symm ▸ hn, rfl⟩)
    obtain ⟨g, hg', hgf, hgs⟩ := hasSurjectionIn_of_hasInjectionIn hC r.mem
      (hfr ∅ ZFSet.omega_zero) hCθ
    obtain ⟨β, hβ, hb⟩ := hcof g hg' ⟨fun p hp ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hgf.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hCδ hy⟩, hgf.2⟩
    refine ⟨β, hβ, fun n hn ↦ ?_⟩
    obtain ⟨i, hi, hp⟩ := hgs _ (hfr n hn)
    exact apply_eq_of_mem (isFunction_of_isFunc hgf) hp ▸ hb i hi
  · obtain ⟨ξ, hξ, hβξ, h₁, h₂, h₃, h₄⟩ := hesc β hβ
    have hTM {ξ : ZFSet.{u}} (h : ξ ∈ δ) : Forcing.apply T ξ ∈ M.carrier :=
      apply_mem r.list (trans hδM h)
    have he : Forcing.apply Y ξ = Forcing.apply T ξ := r.same ξ (hlt hξ)
      (hasInjectionIn_trans (hTM hξ) omega_mem r.mem h₃
        (hasInjectionIn_of_subset omega_mem r.size.2.1))
    refine ⟨ξ, hξ, hβξ, ?_⟩
    rw [Escapes, he]
    refine ⟨h₁, h₂.mono hs, h₃.mono hs, fun γ hγ hi ↦ ?_⟩
    have hγδ : γ ∈ δ := (r.top_ordinal.mem hδ).isTransitive.mem_trans hγ hβ
    have hz := inter_mem (hTM hξ) (hTM hγδ)
    obtain ⟨n, hn, hzn⟩ : ∃ n ∈ ZFSet.omega,
        HasInjectionIn M.carrier (Forcing.apply T ξ ∩ Forcing.apply T γ) n := by
      by_contra hn
      exact h₄ γ hγ (hasInjectionIn_of_not_exists_lt_card omega_mem isCardinalIn_omega hz hn)
    have hYM : Forcing.apply Y γ ∈ M.carrier := apply_mem r.short (trans hδM hγδ)
    have hz' := inter_mem (hTM hξ) hYM
    refine isCardinalIn_omega.2 n hn (hasInjectionIn_trans omega_mem (hs hz') (hs
      (trans omega_mem hn)) hi (hasInjectionIn_trans (hs hz') (hs hz) (hs (trans omega_mem hn))
        (hasInjectionIn_of_subset (hs hz') fun x hx ↦ ?_) (hzn.mono hs)))
    exact ZFSet.mem_inter.mpr ⟨(ZFSet.mem_inter.mp hx).1,
      r.sub γ (hlt hγδ) (ZFSet.mem_inter.mp hx).2⟩

/-- The collapse gives a model of the hypotheses of the topological argument. -/
theorem guide : GuideIn (M.extend _ hg).carrier := by
  have hs := r.sub_ext hg
  have hμ := r.cuts.mem
  have hL := r.top_mem
  have hX := pKappaLambdaIn_mem r.super.1 hμ
  have hTv : ∀ ξ ∈ cardSuccIn M.carrier μ, Forcing.apply T ξ ⊆ μ := fun ξ hξ ↦
    ((mem_pKappaLambdaIn hμ).mp (apply_mem_codomain r.func hξ)).2.1
  refine ⟨r.ch hg, μ, hs hμ, _, hs hL, D, hs r.cuts.seq, Y, hs r.short, r.cuts.card.1,
    r.regular_ext hg, r.top_regular.2, fun ξ hξ ↦ (hasInjectionIn_of_mem_cardSuccIn hμ hξ).mono hs,
    r.pow_ext hg, fun n hn ↦ ⟨r.cuts.sub n hn, (r.card_ext hg).2 _ (r.cuts.lt n hn)⟩, r.cuts.cover,
    r.double_ext hg, fun ξ hξ ↦ ⟨fun x hx ↦ hTv ξ hξ (r.sub ξ hξ hx),
      r.countable_of hg (apply_mem r.short (trans hL hξ)) (r.small ξ hξ)⟩,
    fun y hy hyμ hyω ↦ ?_, fun C hC hCc ↦ ?_⟩
  · obtain ⟨C, hC, hyC, hCμ, hCθ⟩ := r.cover hg hμ hyμ hyω
    obtain ⟨ξ, hξ, rfl⟩ := r.onto C ((mem_pKappaLambdaIn hμ).mpr ⟨hC, hCμ, θ, r.lt, hCθ⟩)
    exact ⟨ξ, hξ, (r.same ξ hξ hCθ).symm ▸ hyC⟩
  · have hcc : HasKappaCC M.carrier r.poset (cardSuccIn M.carrier μ) :=
      hasKappaCC_of_size _ hμ r.cuts.card.1 (hasInjectionIn_trans r.poset.P_mem r.mem hμ
        r.bound.size (hasInjectionIn_of_subset r.mem (r.cuts.card.1.isTransitive _ r.lt_top)))
    obtain ⟨C₀, hC₀, hC₀c, hsub⟩ :=
      hcc.club_contains_ground_club M _ hL r.top_regular hg hC hCc
    obtain ⟨δ, hδ, hb⟩ := r.bad C₀ hC₀ hC₀c
    exact ⟨δ, hsub hδ, r.bad_ext hg (hC₀c.1 hδ) hb⟩

end Ready

/-- A countable transitive model with a supercompact cardinal has a generic extension
satisfying the hypotheses of the topological argument. -/
theorem exists_guide_model (M : CTM.{u}) {κ : ZFSet.{u}} (hk : IsSupercompactIn M.carrier κ) :
    ∃ N : CTM.{u}, GuideIn N.carrier := by
  obtain ⟨μ, D, T, Y, θ, r⟩ := exists_ready M hk
  obtain ⟨G, hg, -⟩ := exists_generic M r.poset r.poset.one_mem_P
  exact ⟨M.extend _ hg, r.guide hg⟩

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
