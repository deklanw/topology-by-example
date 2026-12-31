/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.KurepaStep
public import TopologyByExample.OpenProblems.CondensedTopology.Cardinals
public import TopologyByExample.Cardinals.Inequalities
import TopologyByExample.Theorems.SparseTwin070

/-!
# Cofinal Kurepa families below the iterated successor

The conditional construction in Basak et al., *Higher derived limits, Kurepa families
and Chang's Conjecture*, Corollary 3.16, applies at every regular κ under GCH.
At κ = ℵ₀ the arithmetic hypothesis is automatic.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

open Cardinal Set Ordinal

namespace TopologyByExample.OpenProblems.Resolved.Kurepa

open CondensedTopology

/-- A cofinal family on any set of size below the κ-fold successor, assuming κ^<κ ≤ κ. -/
public theorem onSet {X : Type} (i : Ordinal.{0}) (h : (aleph i).IsRegular)
    (hp : aleph i ^< aleph i ≤ aleph i) (hx : #X < aleph (i + (aleph i).ord)) :
    ∃ F : Set (Set X), IsCofinalKurepaFamilyAt (aleph i) F := by
  have ex : ∃ δ < (aleph i).ord, #X ≤ aleph (i + δ) := by
    by_contra! hn
    apply hx.not_ge
    exact ((isNormal_aleph.comp (isNormal_add_right i)).le_iff_forall_le
      (isSuccLimit_ord h.aleph0_le)).mpr fun δ hδ ↦ (hn δ hδ).le
  obtain ⟨δ, hδ, ht⟩ := ex
  have hc : Compatible (aleph i) (∅ : Set (Set (Set X))) :=
    ⟨by simp, by simp, by simp⟩
  obtain ⟨F, hf⟩ := (iterate i δ h hp hδ).2 _ hc univ (mk_univ.trans_le ht) (by simp [Safe])
  exact ⟨F, fun _ hx ↦ hf.small hx,
    fun A ↦ hf.cover _ (hf.dom.symm ▸ subset_univ A), hf.thin⟩

/-- Basak et al., Corollary 3.16, with the interval as in Question 5.3. -/
public theorem of_powerlt (i : Ordinal.{0}) (h : (aleph i).IsRegular)
    (hp : aleph i ^< aleph i ≤ aleph i) {θ : Cardinal.{0}}
    (ht : θ < aleph (i + (aleph i).ord)) : HasCofinalKurepaFamilyAt (aleph i) θ :=
  onSet (X := θ.ord.ToType) i h hp (by rwa [mk_toType, card_ord])

/-- All finite successors of the countable cardinal are covered in ZFC. -/
public theorem alephZero {θ : Cardinal.{0}} (ht : θ < aleph omega0) :
    HasCofinalKurepaFamilyAt ℵ₀ θ := by
  simpa only [aleph_zero, zero_add, ord_aleph0] using
    of_powerlt 0 (by simpa using isRegular_aleph0)
      (by rw [aleph_zero, powerlt_aleph0 le_rfl]) (θ := θ)
      (by rwa [aleph_zero, zero_add, ord_aleph0])

/-- Regularity and GCH imply the required bound on short powers. -/
public theorem powerlt_of_gch (gch : Cardinals.GCH.{0}) {κ : Cardinal.{0}} (h : κ.IsRegular) :
    κ ^< κ ≤ κ := by
  rcases h.aleph0_le.eq_or_lt with rfl | hu
  · exact (powerlt_aleph0 le_rfl).le
  refine powerlt_le.mpr fun μ hμ ↦ ?_
  by_cases hz : μ = 0
  · rw [hz, power_zero]
    exact one_lt_aleph0.le.trans hu.le
  refine (KappaDowker.power_eq_self_of_isRegular h hμ hz fun b ↦ ?_).le
  let ν := max ℵ₀ (#(Iio b) * μ)
  have hn : ν < κ := max_lt hu (mul_lt_of_lt h.aleph0_le (cardBefore b) hμ)
  calc
    #(Iio b) ^ μ ≤ (2 ^ #(Iio b) : Cardinal) ^ μ := power_le_power_right (cantor _).le
    _ = 2 ^ (#(Iio b) * μ) := Cardinal.power_mul.symm
    _ ≤ 2 ^ ν := power_le_power_left (by simp) (le_max_right _ _)
    _ = Order.succ ν := gch ν (le_max_left _ _)
    _ ≤ κ := Order.succ_le_of_lt hn

/-- TBE-OP-11804 holds under the generalized continuum hypothesis. -/
public theorem of_gch (gch : Cardinals.GCH.{0}) : CofinalKurepaBelowIteratedSuccessor := by
  intro i κ h θ _ ht
  exact of_powerlt i h (powerlt_of_gch gch h) ht

/-- Specialisation of Question 5.3 to the first uncountable cardinal and ℵω. -/
public theorem special (h : CofinalKurepaBelowIteratedSuccessor) :
    CofinalAlephOneKurepaOnAlephOmega :=
  h 1 isRegular_aleph_one _ (aleph_le_aleph.mpr one_lt_omega0.le)
    (aleph_lt_aleph.mpr ((show omega0 < (ℵ₁ : Cardinal.{0}).ord from
      lt_ord.mpr (by rw [card_omega0]; exact aleph0_lt_aleph_one)).trans_le le_add_self))

/-- TBE-OP-11803 requires only CH for the same conditional argument. -/
public theorem of_ch (ch : continuum.{0} = ℵ₁) : CofinalAlephOneKurepaOnAlephOmega := by
  apply of_powerlt 1 isRegular_aleph_one
  · conv_lhs => rhs; rw [← succ_aleph0]
    rw [powerlt_succ isRegular_aleph_one.ne_zero, ← ch, ← two_power_aleph0,
      ← Cardinal.power_mul, mul_eq_self le_rfl]
  · exact aleph_lt_aleph.mpr ((show omega0 < (ℵ₁ : Cardinal.{0}).ord from
      lt_ord.mpr (by rw [card_omega0]; exact aleph0_lt_aleph_one)).trans_le le_add_self)

end TopologyByExample.OpenProblems.Resolved.Kurepa
