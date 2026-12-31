/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsIteration
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsAnswer
import TopologyByExample.Forcing.Extension.Decisions
import TopologyByExample.Forcing.Iteration.FiniteSupport.Generic

/-!
# Reflection in the box bounded by the Miller real

If a condition forced that a test sequence in a basic neighbourhood
defeated the old family, we could use the sequence to make dense requests
in the ground model. The branch and tree obtained by fusion would then
give a generic extension contradicting the forced statement.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

variable {M : CTM.{u}} {c P F δ s : ZFSet.{u}} {G : Set ZFSet.{u}}

private def fitsIn (w m t : ZFSet.{u}) : Prop :=
  ∀ i ∈ w, ∀ a ∈ w, ZFSet.pair i a ∈ t → ∀ z ∈ w, ZFSet.pair i z ∈ m →
    ∃ j ∈ w, j ⊆ i ∧ ∃ b ∈ w, ZFSet.pair j b ∈ m ∧ a ⊆ b

/-- The assertion a condition would have to force for a counterexample. -/
private def fails (w J c m s D F : ZFSet.{u}) : Prop :=
  fitsIn w m s ∧
    (∀ n ∈ w, ∀ p ∈ J, ∃ i ∈ w, (∃ t ∈ J, ZFSet.pair t i ∈ c ∧ s ⊆ t ∧ fitsIn w m t ∧
      (s ⊆ p → fitsIn w m p → p ⊆ t)) ∧ ZFSet.pair n i ∈ D) ∧
    ¬ ∃ B ∈ F, RowHitting.MeetsAll w D B

private theorem fails_def : PureFormula fun _ ρ ↦
    fails.{u} (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) := by
  apply PureDelta0.toPureFormula
  unfold fails fitsIn RowHitting.MeetsAll
  pure_delta0

private theorem localize (hG : IsGeneric (millerPoset M.carrier) G)
    (hc : c ∈ M.carrier) (hs : s ∈ strings) (hF : F ∈ M.carrier)
    (hd : δ ∈ M.carrier) (hnd : IsName (millerP M.carrier) δ)
    (h : fails ZFSet.omega strings c (val G (millerRealName M.carrier)) s (val G δ) F) :
    ∃ P ∈ G, ∀ K, IsGeneric (millerPoset M.carrier) K → P ∈ K →
      fails ZFSet.omega strings c (val K (millerRealName M.carrier)) s (val K δ) F := by
  let Q := millerPoset M.carrier
  let ρ : ℕ → ZFSet.{u}
    | 0 => check Q.one ZFSet.omega
    | 1 => check Q.one strings
    | 2 => check Q.one c
    | 3 => millerRealName M.carrier
    | 4 => check Q.one s
    | 5 => δ
    | _ => check Q.one F
  have hm : ∀ i, ρ i ∈ M.carrier := by
    rintro (_ | _ | _ | _ | _ | _ | _)
    · exact check_mem Q.one_mem omega_mem
    · exact check_mem Q.one_mem strings_mem
    · exact check_mem Q.one_mem hc
    · exact millerRealName_mem _
    · exact check_mem Q.one_mem (trans strings_mem hs)
    · exact hd
    exact check_mem Q.one_mem hF
  have hn : ∀ i, IsName Q.P (ρ i) := by
    rintro (_ | _ | _ | _ | _ | _ | _) <;>
      first | exact isName_check Q.one_mem_P _ | exact isName_millerRealName _ | exact hnd
  have hv {K} (hK : IsGeneric Q K) (x : ZFSet.{u}) : val K (check Q.one x) = x :=
    val_check hK.one_mem x
  obtain ⟨P, hp, hf⟩ := RowHitting.exists_forces hG fails_def hm hn
    (by simpa only [Function.comp_apply, ρ, hv hG] using h)
  exact ⟨P, hp, fun K hK hpk ↦ by
    simpa only [Function.comp_apply, ρ, hv hK] using hf K hK hpk⟩

private def decisions (M : CTM.{u}) (δ : ZFSet.{u}) :=
  let Q := millerPoset M.carrier
  ZFSet.pairSep (fun T z ↦ ForcesMem Q T (check Q.one z) δ)
    Q.P (ZFSet.prod ZFSet.omega ZFSet.omega)

private theorem decisions_mem (hd : δ ∈ M.carrier) : decisions M δ ∈ M.carrier :=
  pairSep_mem (definable2_forcesCheckMem _ hd) millerP_mem (prod_mem omega_mem omega_mem)

private theorem decision_iff (hG : IsGeneric (millerPoset M.carrier) G)
    (hd : δ ∈ M.carrier) (hnd : IsName (millerP M.carrier) δ)
    {n i : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hi : i ∈ ZFSet.omega) :
    ZFSet.pair n i ∈ val G δ ↔ ∃ T ∈ G, ZFSet.pair T (ZFSet.pair n i) ∈ decisions M δ := by
  let Q := millerPoset M.carrier
  have hni : ZFSet.pair n i ∈ M.carrier := pair_mem (trans omega_mem hn) (trans omega_mem hi)
  have he := truth_mem hG (check_mem Q.one_mem hni) hd (isName_check Q.one_mem_P _) hnd
  rw [val_check hG.one_mem] at he
  exact he.trans ⟨fun ⟨T, ht, hf⟩ ↦ ⟨T, ht, pair_mem_pairSep.mpr
    ⟨hG.subset ht, ZFSet.pair_mem_prod.mpr ⟨hn, hi⟩, hf⟩⟩,
    fun ⟨T, ht, hf⟩ ↦ ⟨T, ht, (pair_mem_pairSep.mp hf).2.2⟩⟩

/-- A forced dense test produces ground requests above every extension of the base. -/
private theorem requests_of_forced (hd : δ ∈ M.carrier) (hnd : IsName (millerP M.carrier) δ)
    (hP : P ∈ millerP M.carrier) (h : ∀ K, IsGeneric (millerPoset M.carrier) K → P ∈ K →
      Tests c (val K (millerRealName M.carrier)) s (val K δ))
    {s' : ZFSet.{u}} (hss : s ⊆ s') : Requests M.carrier (decisions M δ) c P s' := by
  intro T hT htp a ha hsa n hn k hk t ht hst hf
  have htr := mem_millerP.mp hT
  have ha' := htr.2.1 ha
  obtain ⟨d, hd', hbd⟩ := exists_millerBounded ht
  obtain ⟨l, hl, hdl, hal⟩ := hsa _
    (union_mem_of_isOrdinal isOrdinal_omega hd' (ZFSet.omega_succ hk))
  have hkl : k ∈ l := (isOrdinal_omega.mem hl).isTransitive _ hdl
    (ZFSet.mem_union.mpr (.inr (ZFSet.mem_insert _ _)))
  have hbl : MillerBounded l t := hbd.mono fun _ hz ↦
    (isOrdinal_omega.mem hl).isTransitive _ hdl (ZFSet.mem_union.mpr (.inl hz))
  obtain ⟨v, hv, hav, hsv⟩ := htr.exists_split hal
  let Q := millerPoset M.carrier
  have hcone := millerSubtree_le htr hv
  obtain ⟨G, hG, hvg⟩ := exists_generic M Q hcone.mem_left
  have hpG := hG.upward hvg hP (hcone.trans
    (millerPoset_le_iff.mpr ⟨htr, mem_millerP.mp hP, htp⟩))
  have hvstem := hsv.stem_subtree hv
  have hfm := hf.child ha' hl hbl (fun _ hz ↦ hvstem.subset_real hG hvg (hav hz))
  obtain ⟨i, hi, ⟨w, hw, hwi, -, hfw, htw⟩, hid⟩ := h G hG hpG n hn t ht
  obtain ⟨D, hD, hdec⟩ := (decision_iff hG hd hnd hn hi).mp hid
  obtain ⟨U, hu, huv, hud⟩ := hG.directed hvg hD
  obtain ⟨hu', -, hus⟩ := millerPoset_le_iff.mp huv
  obtain ⟨b, hsb⟩ := hu'.exists_stem
  have hb := hu'.2.1 hsb.1
  have hvb := hsb.subset_of_tree_subset (htr.subtree hv).2.1 hus hvstem
  have halB : snoc a l ⊆ b := fun _ hz ↦ hvb (hav hz)
  have hwb := hfw.stem hb (isFunction_of_isFunc (isFunc_millerReal hG)) (hsb.subset_real hG hu)
  obtain ⟨r, hr, hwr, hfr, hlen⟩ := hwb.pad hw (finSeqs_dom_mem_omega hb)
  have hdec' := (pair_mem_pairSep.mp hdec).2.2
  refine ⟨r, hr, fun _ hz ↦ hwr (htw (fun _ hz ↦ hst (hss hz)) hfm hz), U, hG.subset hu,
    fun _ hz ↦ subtreeAt_subset (hus hz),
    ⟨b, hsb.1, hsb, hfr, hlen, l, hl, hkl, snoc a l,
      hu'.prefix_mem hsb.1 (snoc_mem_finSeqs ha' hl) halB, rfl, halB⟩,
    w, hw, hwr, i, hi, hwi, pair_mem_pairSep.mpr
      ⟨hG.subset hu, ZFSet.pair_mem_prod.mpr ⟨hn, hi⟩, ForcesMem.mono hdec' hud⟩⟩

/-- Every large family from the ground model is still large inside the box bounded
by the running maximum of the Miller real. -/
theorem miller_step : Step.{u} := by
  intro M G hG c hc hi F hF hf s hs hfs D hD htests
  obtain ⟨δ, hd, hnd, rfl⟩ := hD
  by_contra hmiss
  obtain ⟨P, hpG, hbad⟩ := localize hG hc hs hF hd hnd ⟨hfs, htests, hmiss⟩
  have hp := hG.subset hpG
  have hP := mem_millerP.mp hp
  obtain ⟨t, ht⟩ := hP.exists_stem
  have ht' := hP.2.1 ht.1
  have hft := hfs.stem ht' (isFunction_of_isFunc (isFunc_millerReal hG)) (ht.subset_real hG hpG)
  obtain ⟨s', hs', hss, hfs', hlen⟩ := hft.pad hs (finSeqs_dom_mem_omega ht')
  have hreq := requests_of_forced hd hnd hp (c := c)
    (fun K hK hpk ↦ (hbad K hK hpk).2.1) hss
  obtain ⟨B, hb, S, hsP, hmeet⟩ :=
    hreq.fuse (decisions_mem hd) hc hi hf hp ht hs' hfs' hlen
  obtain ⟨K, hK, hSK⟩ := exists_generic M (millerPoset M.carrier) hsP.mem_left
  have hbM := (mem_powersetIn omega_mem).mp (hf.1 hb)
  refine (hbad K hK (hK.upward hSK hp hsP)).2.2 ⟨B, hb, fun n hn ↦ ?_⟩
  obtain ⟨q, hq, A, ha, hqa⟩ := hK.exists_le_of_predense hSK
    (hit_mem (decisions_mem hd) hbM.1 hn) (fun U _ hu ↦ hmeet n hn U hu)
  obtain ⟨ha', T, ht, hat, i, hib, hiR⟩ := ZFSet.mem_sep.mp ha
  have hqT := hqa.trans (millerPoset_le_iff.mpr ⟨mem_millerP.mp ha', mem_millerP.mp ht, hat⟩)
  have hi := hbM.2 hib
  exact ⟨i, hi, (decision_iff hK hd hnd hn hi).mpr ⟨T, hK.upward hq ht hqT, hiR⟩, hib⟩

/-- Simultaneous reflection to boxes holds in a countable transitive model of ZFC. -/
theorem reflection_consistent :
    Nonempty (ConsistentWithZFC (ReflectionIn (Set.univ : Set ZFSet.{0}))) :=
  miller_step.consistent

end TopologyByExample.Forcing.CompactBaireBoxes
