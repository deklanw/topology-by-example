/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.Forcing.Collapse.Poset
public import TopologyByExample.Forcing.PowerCollapse.Collapse
public import TopologyByExample.Forcing.PowerCollapse.Eventual
public import TopologyByExample.Forcing.Cichon.Renumber.Successor
public import TopologyByExample.Forcing.Cichon.SmallChange.Bound
public import TopologyByExample.Forcing.Cardinals.FiniteSubsetOperations
public import TopologyByExample.Forcing.Cardinals.RegularPowers
public import TopologyByExample.Forcing.Preservation.KappaCC

/-!
# The two collapses for the singular transfer

The first collapse makes a ground cardinal countable. The second collapses
a larger regular cardinal to the new second uncountable cardinal. Each
forcing preserves GCH, and the larger regular cardinal stays regular at the
intermediate stage.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.ChangModel

open Forcing Forcing.TransitiveModel Forcing.Reflection

/-- Regularity of the least infinite cardinal in a transitive model. -/
theorem omega_regular {V : Set ZFSet.{u}} [TransitiveModel V] :
    IsRegularCardinalIn V ZFSet.omega := by
  refine ⟨isCardinalIn_omega, fun _ h ↦ h, ?_⟩
  intro a ha f hf h
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp ha
  have hfin : {y | y ∈ ran f}.Finite := by
    refine ((finite_zfNat n).image (Forcing.apply f)).subset fun y hy ↦ ?_
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    exact ⟨x, (ZFSet.pair_mem_prod.mp (h.1 hxy)).1,
      apply_eq_of_mem (isFunction_of_isFunc h) hxy⟩
  have hsub : ran f ⊆ ZFSet.omega := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    exact (ZFSet.pair_mem_prod.mp (h.1 hxy)).2
  obtain ⟨b, hb, hu⟩ := finSubset_omega_bounded
    (mem_finSubsetsIn_of_finite (M := V) omega_mem hfin hsub)
  exact ⟨b, hb, fun x hx ↦ hu _ (mem_ran.mpr ⟨x, pair_apply_mem_of_isFunc h hx⟩)⟩

/-- Finite partial functions from the naturals into the cardinal to be collapsed. -/
def firstCollapse {V : Set ZFSet.{u}} [TransitiveModel V] {θ : ZFSet.{u}} (ht : θ ∈ V) :
    ForcingPoset V := Collapse.poset omega_mem omega_regular ht

variable {M : CTM.{u}} {θ κ : ZFSet.{u}} {G : Set ZFSet.{u}}

/-- The first forcing has size at most the cardinal it collapses. -/
theorem first_size (ht : θ ∈ M.carrier) (hc : IsCardinalIn M.carrier θ)
    (hw : ZFSet.omega ⊆ θ) : HasInjectionIn M.carrier (firstCollapse ht).P θ := by
  have hprod := prod_mem omega_mem ht
  refine hasInjectionIn_trans (firstCollapse ht).P_mem (finSubsetsIn_mem hprod) ht
    (hasInjectionIn_of_subset (firstCollapse ht).P_mem ?_)
    (hasInjectionIn_finSubsetsIn hprod ht hc hw (hasInjectionIn_prod_of_bounds ht hc hw
      omega_mem ht (hasInjectionIn_of_subset omega_mem hw) (hasInjectionIn_refl ht)))
  intro p hp
  obtain ⟨_, hs, hf, a, ha, hb⟩ := (Collapse.mem_conditions omega_mem ht).mp hp
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp ha
  refine mem_finSubsetsIn_of_finite hprod
    (((finite_zfNat n).image fun x ↦ ZFSet.pair x (Forcing.apply p x)).subset ?_) hs
  intro y hy
  obtain ⟨x, hx, z, hz, rfl⟩ := ZFSet.mem_prod.mp (hs hy)
  exact ⟨x, hb x hx z hz hy, congrArg _ (apply_eq_of_mem hf hy)⟩

/-- A forcing of size at most θ preserves the regularity of larger regular cardinals. -/
theorem regular_after_small {P : ForcingPoset M.carrier}
    (h : SmallChange.Bound M P θ) (hg : IsGeneric P G)
    (hk : κ ∈ M.carrier) (hr : IsRegularCardinalIn M.carrier κ) (hl : θ ∈ κ) :
    IsRegularCardinalIn (M.extend P hg).carrier κ := by
  refine ⟨h.preserves hg hk hr.1 hl, hr.2.1, fun a ha f hf hfn ↦ ?_⟩
  have hsub : ran f ⊆ κ := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    exact (ZFSet.pair_mem_prod.mp (hfn.1 hxy)).2
  have hma := subset_genericExtension P hg.one_mem (trans hk ha)
  have hi := hasInjectionIn_ran_of_func (M := (M.extend P hg).carrier) hma hf hfn
  obtain ⟨b, hb, C, hC, hs, ht, hj⟩ := h.cover hg hk hr.1.1 hl ha hk hsub hi
  have hw : ZFSet.omega ∈ κ := isOrdinal_omega.mem_of_subset_of_mem hr.1.1 h.infinite hl
  obtain ⟨d, hd, hu⟩ := exists_bound_lt_of_regular hk hr hw hC ht ⟨b, hb, hj⟩
  exact ⟨d, hd, fun x hx ↦ hu _ (hs (mem_ran.mpr ⟨x, pair_apply_mem_of_isFunc hfn hx⟩))⟩

/-- GCH at and above the new size of the cardinal bounding the forcing. -/
theorem power_after_small {P : ForcingPoset M.carrier}
    (h : SmallChange.Bound M P θ) (hg : IsGeneric P G) (hG : GCHIn M.carrier)
    {μ : ZFSet.{u}} (hm : μ ∈ (M.extend P hg).carrier)
    (hc : IsCardinalIn (M.extend P hg).carrier μ) (hw : ZFSet.omega ⊆ μ)
    (hi : HasInjectionIn (M.extend P hg).carrier θ μ) :
    HasInjectionIn (M.extend P hg).carrier (powersetIn (M.extend P hg).carrier μ)
      (cardSuccIn (M.extend P hg).carrier μ) := by
  rcases hc.1.mem_or_subset h.cardinal.1 with hl | hl
  · exact EventualGCHIn.power_bound hg h.mem h.cardinal h.infinite
      (hG θ h.mem h.cardinal h.infinite) h.size hm (h.cardinal.1.isTransitive _ hl) hi
  have hm' := (isOrdinal_mem_genericExtension_iff hg hc.1).mp hm
  have hs : M.carrier ⊆ (M.extend P hg).carrier := subset_genericExtension P hg.one_mem
  have hc' : IsCardinalIn M.carrier μ :=
    ⟨hc.1, fun _ ha ha' ↦ hc.2 _ ha (ha'.mono hs)⟩
  exact EventualGCHIn.power_bound hg hm' hc' hw (hG _ hm' hc' hw)
    (hasInjectionIn_trans P.P_mem h.mem hm' h.size (hasInjectionIn_of_subset h.mem hl))
    hm (fun _ h ↦ h) (hasInjectionIn_refl hm)

/-- GCH survives the collapse to a countable cardinal. -/
theorem first_gch (ht : θ ∈ M.carrier) (hc : IsCardinalIn M.carrier θ)
    (hw : ZFSet.omega ⊆ θ) (hG : GCHIn M.carrier) (hg : IsGeneric (firstCollapse ht) G) :
    GCHIn (M.extend _ hg).carrier := by
  have h : SmallChange.Bound M (firstCollapse ht) θ := ⟨ht, hc, hw, first_size ht hc hw⟩
  have hi := Collapse.injection (M := M) omega_mem omega_regular ht hg
  intro μ hm hu hω
  exact power_after_small h hg hG hm hu hω
    (hasInjectionIn_trans (subset_genericExtension _ hg.one_mem ht) omega_mem hm hi
      (hasInjectionIn_of_subset omega_mem hω))

/-- In the intermediate model the second forcing has size at most κ. -/
theorem second_size (hk : κ ∈ M.carrier) (hr : IsRegularCardinalIn M.carrier κ)
    (hl : aleph1In M.carrier ∈ κ) (hG : GCHIn M.carrier) :
    HasInjectionIn M.carrier (collapseAleph2Poset M.carrier κ hk).P κ := by
  have h2 : aleph2In M.carrier ⊆ κ := by
    rcases hr.1.1.mem_or_subset (isOrdinal_aleph2In (M := M.carrier)) with hu|hu
    · exact (hr.1.2 _ hl (hasInjectionIn_of_mem_cardSuccIn aleph1In_mem hu)).elim
    exact hu
  have hw := hr.1.1.isTransitive _ hl omega_mem_aleph1In
  refine hasInjectionIn_subsets_of_gch_regular hG hk hr hw hl (collapseConds_mem hk)
    (prod_mem aleph2In_mem hk) (hasInjectionIn_prod_of_bounds hk hr.1 hr.2.1 aleph2In_mem hk
      (hasInjectionIn_of_subset aleph2In_mem h2) (hasInjectionIn_refl hk)) ?_ ?_
  · exact fun _ h ↦ ((mem_collapseConds hk).mp h).2.1
  · exact fun _ h ↦ ((mem_collapseConds hk).mp h).2.2.2

/-- GCH survives the collapse to the new second uncountable cardinal. -/
theorem second_gch (hk : κ ∈ M.carrier) (hr : IsRegularCardinalIn M.carrier κ)
    (hl : aleph1In M.carrier ∈ κ) (hG : GCHIn M.carrier)
    (hg : IsGeneric (collapseAleph2Poset M.carrier κ hk) G) :
    GCHIn (M.extend _ hg).carrier := by
  have h : SmallChange.Bound M (collapseAleph2Poset M.carrier κ hk) κ :=
    ⟨hk, hr.1, hr.2.1, second_size hk hr hl hG⟩
  have hn := collapseAleph2_noNewAleph1Sequences M hk hg
  have hi := collapseAleph2_hasInjectionIn M hk hg
  intro μ hm hc hw
  rcases hc.1.mem_or_subset (isOrdinal_aleph2In (M := (M.extend _ hg).carrier)) with hu|hu
  · have h1 := hc.subset_of_mem_cardSuccIn aleph1In_mem isOrdinal_aleph1In hu
    rcases hc.1.mem_or_subset (isOrdinal_aleph1In (M := (M.extend _ hg).carrier)) with hu'|hu'
    · obtain rfl := (hc.subset_of_mem_cardSuccIn omega_mem isOrdinal_omega hu').antisymm hw
      exact hn.chIn_iff.mpr (gchIn_implies_chIn hG)
    obtain rfl := h1.antisymm hu'
    change HasInjectionIn _ _ (aleph2In _)
    rw [hn.powersetIn_aleph1In_eq, hn.aleph2In_eq]
    exact (hG _ aleph1In_mem isCardinalIn_aleph1In (omega_subset_alephNatIn 1)).mono hn.subset
  · exact power_after_small h hg hG hm hc hw
      (hasInjectionIn_trans (hn.subset hk) aleph2In_mem hm hi
        (hasInjectionIn_of_subset aleph2In_mem hu))

end TopologyByExample.OpenProblems.CondensedTopology.ChangModel
