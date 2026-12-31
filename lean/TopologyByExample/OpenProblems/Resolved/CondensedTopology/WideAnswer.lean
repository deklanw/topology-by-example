/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

import TopologyByExample.Crosswalk.AssertDecl
public import TopologyByExample.Axioms.Independence.CH
public import TopologyByExample.Axioms.Independence.DiamondStat
public import TopologyByExample.Axioms.Independence.PFA
public import TopologyByExample.Forcing.Ambient.Order
public import TopologyByExample.Forcing.Principles.Sentences
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideCharts
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideForcing

/-!
# A nontrivial double cover of a row-finite remainder is consistent with CH

We translate the internal guide principle to the hypotheses of the topological
argument. In the universe of sets the principle gives CH and an infinite set `K` whose row-finite
remainder has a double cover without a global trivialisation. The
principle is expressed by one sentence, and this sentence holds in a generic extension of
every countable transitive model with a supercompact cardinal.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Cardinal Forcing Set
open scoped Ordinal

/-! ### Codes for subsets of an ordinal -/

/-- The von Neumann ordinal corresponding to a position. -/
abbrev idx (o : Ordinal.{0}) (i : o.ToType) : ZFSet.{0} := (toZFSetOrderIso o i).val

/-- The set of positions whose ordinals belong to a given set. -/
def dec (o : Ordinal.{0}) (B : ZFSet.{0}) : Set o.ToType := {i | idx o i ∈ B}

theorem mem_dec {o : Ordinal.{0}} {B : ZFSet.{0}} {i : o.ToType} : i ∈ dec o B ↔ idx o i ∈ B :=
  Iff.rfl

theorem card_dec {o : Ordinal.{0}} {B : ZFSet.{0}} (h : B ⊆ o.toZFSet) : #(dec o B) = B.card := by
  rw [← card_setEquivSubset]
  congr 1
  ext x
  rw [mem_setEquivSubset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    obtain ⟨i, rfl⟩ := exists_toZFSetOrderIso_eq (h hx)
    exact ⟨i, hx, rfl⟩

theorem dec_mono {o : Ordinal.{0}} {A B : ZFSet.{0}} (h : A ⊆ B) : dec o A ⊆ dec o B :=
  fun _ hi ↦ mem_dec.mpr (h (mem_dec.mp hi))

theorem dec_inter {o : Ordinal.{0}} (A B : ZFSet.{0}) : dec o (A ∩ B) = dec o A ∩ dec o B := by
  ext i
  rw [Set.mem_inter_iff, mem_dec, mem_dec, mem_dec, ZFSet.mem_inter]

theorem infinite_iff {o : Ordinal.{0}} {B : ZFSet.{0}} (h : B ⊆ o.toZFSet) :
    HasInjectionIn univ ZFSet.omega B ↔ (dec o B).Infinite := by
  rw [hasInjectionIn_univ_iff, card_omega, ← card_dec h, aleph0_le_mk_iff, infinite_coe_iff]

theorem countable_iff {o : Ordinal.{0}} {B : ZFSet.{0}} (h : B ⊆ o.toZFSet) :
    HasInjectionIn univ B ZFSet.omega ↔ (dec o B).Countable := by
  rw [hasInjectionIn_univ_iff, card_omega, ← card_dec h, le_aleph0_iff_set_countable]

theorem dec_idx {o : Ordinal.{0}} (i : o.ToType) : dec o (idx o i) = Iio i := by
  ext j
  exact toZFSetOrderIso_mem_iff

/-! ### Bad points -/

/-- Bounded sequences in the internal sense give uncountable cofinality. -/
theorem uncountable_cof {o : Ordinal.{0}} {δ : o.ToType} (h0 : ∅ ∈ idx o δ)
    (h : ∀ f ∈ (univ : Set ZFSet.{0}), ZFSet.IsFunc ZFSet.omega (idx o δ) f →
      ∃ β ∈ idx o δ, ∀ i ∈ ZFSet.omega, Forcing.apply f i ∈ β) :
    ℵ₀ < Order.cof (Iio δ) := by
  by_contra! hle
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (Iio δ)
  have hSc : S.Countable := le_aleph0_iff_set_countable.mp (hcard.trans_le hle)
  obtain ⟨z, hz, -⟩ := mem_toZFSetOrderIso_iff.mp h0
  obtain ⟨s, hs, -⟩ := hS ⟨z, hz⟩
  obtain ⟨g, hg⟩ := hSc.exists_eq_range ⟨s, hs⟩
  let f : ZFSet.{0} := funGraph ZFSet.omega fun x ↦ idx o (g (Function.invFun zfNat x.val)).val
  obtain ⟨β, hβ, hb⟩ := h f trivial
    (isFunc_funGraph fun _ ↦ toZFSetOrderIso_mem_iff.mpr (g _).property)
  obtain ⟨b, hbδ, rfl⟩ := mem_toZFSetOrderIso_iff.mp hβ
  obtain ⟨t, ht, hbt⟩ := hS ⟨b, hbδ⟩
  obtain ⟨n, rfl⟩ := hg.le ht
  have hn := hb (zfNat n) (zfNat_mem_omega n)
  rw [apply_funGraph _ (zfNat_mem_omega n), Function.leftInverse_invFun zfNat_injective,
    toZFSetOrderIso_mem_iff] at hn
  exact hn.not_ge hbt

/-- An internal bad point is a bad point of the decoded family. -/
theorem badPoint_of_bad {o α : Ordinal.{0}} {Y : ZFSet.{0}}
    (hY : ∀ ξ ∈ o.toZFSet, Forcing.apply Y ξ ⊆ α.toZFSet) {δ : o.ToType}
    (h : Bad univ Y α.toZFSet ZFSet.omega (idx o δ)) :
    BadPoint (fun i ↦ dec α (Forcing.apply Y (idx o i))) δ := by
  obtain ⟨h0, hcof, a, -, ha, hac, h⟩ := h
  refine ⟨uncountable_cof h0 hcof, dec α a, (countable_iff ha).mp hac, fun β hβ ↦ ?_⟩
  obtain ⟨_, hξ, -, h₁, h₂, -, h₄⟩ := h _ (toZFSetOrderIso_mem_iff.mpr hβ)
  obtain ⟨ξ, hξδ, rfl⟩ := mem_toZFSetOrderIso_iff.mp hξ
  have hYξ := hY _ (toZFSetOrderIso o ξ).property
  refine ⟨ξ, hξδ, dec_mono h₁, (infinite_iff hYξ).mp h₂, fun γ hγ ↦ ?_⟩
  have hn := h₄ _ (toZFSetOrderIso_mem_iff.mpr hγ)
  rwa [infinite_iff fun x hx ↦ hYξ (ZFSet.mem_inter.mp hx).1, not_infinite, dec_inter] at hn

/-! ### The translation -/

/-- In the universe of sets the guide principle gives an infinite width whose row-finite
remainder has a nontrivial double cover. -/
theorem exists_nontrivial_of_guide (h : GuideIn (univ : Set ZFSet.{0})) :
    continuum.{0} = ℵ₁ ∧ ∃ K : Type, Infinite K ∧
      ¬ AllDoubleCoversTrivial (RowFiniteRemainder K) := by
  obtain ⟨hCH, μ, -, l, -, D, -, Y, -, hμ, hlr, hlω, hseg, hpow, hD, hDc, hdd, hY, hYc, hb⟩ := h
  replace hCH := chIn_univ_iff.mp hCH
  obtain ⟨c, hc, hreg, rfl⟩ := isRegularUncountableIn_univ_iff.mp ⟨hlr, hlω⟩
  obtain ⟨α, rfl⟩ : ∃ α : Ordinal.{0}, μ = α.toZFSet := ⟨μ.rank, hμ.toZFSet_rank_eq.symm⟩
  have hK : #α.ToType = (α.toZFSet : ZFSet.{0}).card := by
    rw [mk_toType, Ordinal.card_toZFSet]
  have hK2 : 2 ^ continuum.{0} ≤ #α.ToType := by
    rwa [hasInjectionIn_univ_iff, powersetIn_univ, powersetIn_univ, ZFSet.card_powerset,
      ZFSet.card_powerset, card_omega, two_power_aleph0, ← hK] at hdd
  have hinf : ℵ₀ ≤ #α.ToType := (aleph0_le_continuum.trans (cantor _).le).trans hK2
  have hL : #c.ord.ToType = c := mk_ord_toType c
  have hs (δ : c.ord.ToType) : #(Iio δ) ≤ #α.ToType := by
    rw [← dec_idx, card_dec (toZFSetOrderIso_subset δ), hK, ← hasInjectionIn_univ_iff]
    exact hseg _ (toZFSetOrderIso c.ord δ).property
  have hp : 2 ^ #α.ToType = #c.ord.ToType := by
    refine le_antisymm ?_ ?_
    · rwa [hasInjectionIn_univ_iff, powersetIn_univ, ZFSet.card_powerset, ← hK,
        Ordinal.card_toZFSet, ← mk_toType] at hpow
    · by_contra! hlt
      rw [hL] at hlt
      have hm : ((2 : Cardinal.{0}) ^ #α.ToType).ord.toZFSet ∈ c.ord.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr hlt)
      have := hseg _ hm
      rw [hasInjectionIn_univ_iff, Ordinal.card_toZFSet, card_ord, ← hK] at this
      exact this.not_gt (cantor _)
  have w : Width α.ToType c.ord.ToType := {
    infinite := hinf
    pow := hp
    regular := ⟨by rw [Ordinal.cof_toType, hreg.cof_ord, Ordinal.type_toType]⟩
    cof_eq := by rw [Ordinal.cof_toType, hreg.cof_ord, hL]
    segment := hs
    cuts := by
      refine ⟨fun n ↦ dec α (Forcing.apply D (zfNat n)), fun n ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨h₁, h₂⟩ := hD _ (zfNat_mem_omega n)
        rwa [card_dec h₁, hK, ← not_le, ← hasInjectionIn_univ_iff]
      · obtain ⟨n, hn, hx⟩ := hDc _ (toZFSetOrderIso α x).property
        obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
        exact ⟨n, hx⟩ }
  refine ⟨hCH, α.ToType, aleph0_le_mk_iff.mp hinf, w.not_trivial hCH hK2
    (Y := fun i ↦ dec α (Forcing.apply Y (idx c.ord i))) (fun i ↦ ?_) (fun b hb' ↦ ?_)
    fun C hC ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hY _ (toZFSetOrderIso c.ord i).property
    exact (countable_iff h₁).mp h₂
  · have hi := (setEquivSubset α b).property
    have he : HasInjectionIn univ (setEquivSubset α b).val ZFSet.omega := by
      rwa [hasInjectionIn_univ_iff, card_omega, card_setEquivSubset, le_aleph0_iff_set_countable]
    obtain ⟨ξ, hξ, hsub⟩ := hYc _ trivial hi he
    obtain ⟨i, rfl⟩ := exists_toZFSetOrderIso_eq hξ
    exact ⟨i, fun x hx ↦ hsub (toZFSetOrderIso_mem_setEquivSubset_iff.mpr hx)⟩
  · obtain ⟨δ, hδ, hbad⟩ := hb _ trivial ((isClubInAt_univ_iff hc).mpr hC)
    obtain ⟨d, hd, rfl⟩ := mem_setEquivSubset.mp hδ
    exact ⟨d, badPoint_of_bad (fun ξ hξ ↦ (hY ξ hξ).1) hbad, hd⟩

end TopologyByExample.OpenProblems.CondensedTopology.WideModel

namespace TopologyByExample.OpenProblems.CondensedTopology

open Forcing WideModel

/-- The guide principle in the universe of sets: CH holds, and a cofinal list of countable
subsets of a strong limit width of countable cofinality has stationarily many bad points. -/
def WideGuide : Prop := GuideIn (Set.univ : Set ZFSet.{0})

/-- The guide principle refutes the catalogue statement TBE-OP-11806. -/
theorem not_rowFiniteRemainderDoubleCoversOfCH_of_wideGuide :
    WideGuide → ¬ RowFiniteRemainderDoubleCoversOfCH := by
  intro h htriv
  obtain ⟨hCH, K, hK, hn⟩ := exists_nontrivial_of_guide h
  exact hn (htriv hCH K)

/-- The guide principle is expressed by one sentence in all transitive models. -/
theorem hasSentence_guide : ∃ φ : ZFFormula, φ.IsSentence ∧
    ∀ (V : Set ZFSet.{0}) [TransitiveModel V], Satisfies V φ ↔ GuideIn V :=
  HasSentence.of_uniform uniform_guideIn

/-- The guide principle is consistent relative to a supercompact cardinal. -/
def wideGuideConsistent : ConsistentRelativeToSupercompact WideGuide where
  sentence := hasSentence_guide.choose
  isSentence := hasSentence_guide.choose_spec.1
  faithful := hasSentence_guide.choose_spec.2 Set.univ
  model M _ h := by
    obtain ⟨N, hN⟩ := exists_guide_model M h
    exact ⟨N, (hasSentence_guide.choose_spec.2 N.carrier).mpr hN⟩

assert_standard_axioms not_rowFiniteRemainderDoubleCoversOfCH_of_wideGuide
assert_standard_axioms wideGuideConsistent

end TopologyByExample.OpenProblems.CondensedTopology
