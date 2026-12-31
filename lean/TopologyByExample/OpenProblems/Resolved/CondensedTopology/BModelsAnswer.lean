/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsPrune
public import TopologyByExample.Forcing.FormulaMeta.ElemTactic
import TopologyByExample.Forcing.NoNewReals.Base
import TopologyByExample.Forcing.Cardinals.FiniteSequences

/-!
# Meeting requests for refinements in a countable submodel

For a splitting node, a desired test number and a lower bound on the
successor, ask for prefixes witnessing some suitable condition or showing
that the splitting node does not fit the branch. A branch meeting these
requests simultaneously supplies all the refinements needed for pruning.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

variable {V : Set ZFSet.{u}} [TransitiveModel V] {N R c B P T U a n k t θ s : ZFSet.{u}}

/-- The response U has a compatible stem, decides a hit at a prefix of t,
and selects an immediate successor of a above k. -/
def Answer (R c T a n k t U : ZFSet.{u}) : Prop :=
  U ⊆ T ∧ (∃ b ∈ U, IsMillerStem U b ∧ Fits b t ∧ dom b ⊆ dom t ∧
    ∃ l ∈ ZFSet.omega, k ∈ l ∧ ∃ v ∈ U, v = snoc a l ∧ v ⊆ b) ∧
    ∃ w ∈ strings, w ⊆ t ∧ ∃ i ∈ ZFSet.omega,
      ZFSet.pair w i ∈ c ∧ ZFSet.pair U (ZFSet.pair n i) ∈ R

/-- The ground dense test for one such request. -/
def request (Q R c T a n k : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun i ↦ ∃ t ∈ strings, ZFSet.pair t i ∈ c ∧
    (¬ Fits a t ∨ ∃ U ∈ Q, Answer R c T a n k t U)) ZFSet.omega

variable {Q : ZFSet.{u}}

private theorem request_mem (hθ : θ ∈ V) (hr : IsRegularCardinalIn V θ)
    (hw : ZFSet.omega ∈ θ) (hel : IsElemSubmodel (heredCardLtIn V θ) N)
    (hwN : ZFSet.omega ∈ N) (hj : strings ∈ N) (hQ : Q ∈ N) (hR : R ∈ N) (hc : c ∈ N)
    (hT : T ∈ N) (ha : a ∈ N) (hn : n ∈ N) (hk : k ∈ N) :
    request Q R c T a n k ∈ N := by
  unfold request Answer Fits IsMillerStem MillerSplit
  elem_sep_mem [PureDelta0.millerStem, PureDelta0.isSnoc, PureDelta0.snoc_mem,
    NoNewReals.pureDelta0_dom_subset_dom, pair_pair_mem]

private theorem answer_in_model (hθ : θ ∈ V) (hr : IsRegularCardinalIn V θ)
    (hw : ZFSet.omega ∈ θ) (hel : IsElemSubmodel (heredCardLtIn V θ) N)
    (hwN : ZFSet.omega ∈ N) (hj : strings ∈ N) (hQ : Q ∈ N) (hR : R ∈ N) (hc : c ∈ N)
    (hT : T ∈ N) (ha : a ∈ N) (hn : n ∈ N) (hk : k ∈ N) (ht : t ∈ N)
    (hu : U ∈ Q) (h : Answer R c T a n k t U) :
    ∃ W ∈ N, W ∈ Q ∧ Answer R c T a n k t W := by
  unfold Answer Fits IsMillerStem MillerSplit
  elem_witness [PureDelta0.millerStem, PureDelta0.isSnoc, PureDelta0.snoc_mem,
    NoNewReals.pureDelta0_dom_subset_dom, pair_pair_mem]
  exact ⟨U, heredCardLtIn_isTransitive hθ hr.1 _ (hel.1 hQ) hu, hu, h⟩

/-- Dense requests for a branch above the given base. -/
def Requests (V : Set ZFSet.{u}) [TransitiveModel V] (R c P s : ZFSet.{u}) : Prop :=
  ∀ T ∈ millerP V, T ⊆ P → ∀ a ∈ T, MillerSplit T a →
    ∀ n ∈ ZFSet.omega, ∀ k ∈ ZFSet.omega, ∀ t ∈ strings, s ⊆ t → Fits a t →
      ∃ w ∈ strings, t ⊆ w ∧ ∃ U ∈ millerP V, Answer R c T a n k w U

private theorem meets_of_dense (hi : IsInjection strings ZFSet.omega c)
    (hs : s ∈ strings) {W : ZFSet.{u}} (hw : W ⊆ ZFSet.omega)
    (h : ∀ t ∈ strings, s ⊆ t → ∃ w ∈ strings, t ⊆ w ∧ apply c w ∈ W) :
    IndexedRows.MeetsSet strings (rows c ∅ s) W := by
  refine ⟨hw, fun p hp ↦ ?_⟩
  obtain ⟨t, ht, hst, hpt⟩ : ∃ t ∈ strings, s ⊆ t ∧ (s ⊆ p → p ⊆ t) := by
    by_cases h : s ⊆ p
    · exact ⟨p, hp, h, fun _ _ h ↦ h⟩
    exact ⟨s, hs, fun _ h ↦ h, fun h' ↦ (h h').elim⟩
  obtain ⟨w, hw', htw, hiw⟩ := h t ht hst
  exact ⟨_, hiw, pair_mem_pairSep.mpr ⟨hp, hw hiw, w, hw',
    pair_apply_mem (isFunction_of_isFunc hi.1) ((dom_eq_of_isFunc hi.1).symm ▸ hw'),
    fun _ h ↦ htw (hst h), fits_empty _, fun h _ _ hz ↦ htw (hpt h hz)⟩⟩

private theorem request_meets (hi : IsInjection strings ZFSet.omega c)
    (hs : s ∈ strings) (h : Requests V R c P s)
    (hT : T ∈ millerP V) (htp : T ⊆ P) (ha : a ∈ T) (hsa : MillerSplit T a)
    (hn : n ∈ ZFSet.omega) (hk : k ∈ ZFSet.omega) :
    IndexedRows.MeetsSet strings (rows c ∅ s) (request (millerP V) R c T a n k) := by
  refine meets_of_dense hi hs ZFSet.sep_subset fun t ht hst ↦ ?_
  have hp {w} (hw : w ∈ strings) := pair_apply_mem (isFunction_of_isFunc hi.1)
    ((dom_eq_of_isFunc hi.1).symm ▸ hw)
  by_cases hf : Fits a t
  · obtain ⟨w, hw, htw, hu⟩ := h T hT htp a ha hsa n hn k hk t ht hst hf
    exact ⟨w, hw, htw, ZFSet.mem_sep.mpr ⟨apply_mem_codomain hi.1 hw, w, hw, hp hw, .inr hu⟩⟩
  exact ⟨t, ht, fun _ h ↦ h,
    ZFSet.mem_sep.mpr ⟨apply_mem_codomain hi.1 ht, t, ht, hp ht, .inl hf⟩⟩

private theorem advance_of_answer (hinj : IsInjection strings ZFSet.omega c)
    (hcoh : Coherent c B)
    (hu : U ∈ millerP V) (hu' : U ∈ N) (ht : t ∈ strings) (hmark : Marks c B t)
    (h : Answer R c T a n k t U) :
    ∃ U ∈ N, U ∈ millerP V ∧ U ⊆ T ∧
      (∃ b ∈ U, IsMillerStem U b ∧ Good c B b ∧
        ∃ l ∈ ZFSet.omega, k ∈ l ∧ snoc a l ⊆ b) ∧
      ∃ i ∈ B, ZFSet.pair U (ZFSet.pair n i) ∈ R := by
  obtain ⟨hut, ⟨b, hb, hs, hf, hd, l, hl, hkl, _, _, rfl, hvb⟩,
    w, hw, hwt, i, hi, hwi, hiR⟩ := h
  obtain ⟨j, -, hwj, hj⟩ := (hcoh _ ht hmark w hw).2 hwt
  exact ⟨U, hu', hu, hut, ⟨b, hb, hs, good_of_mark hcoh ht hmark hf hd, l, hl, hkl, hvb⟩,
    i, ((isFunction_of_isFunc hinj.1).2 _ _ _ hwi hwj).symm ▸ hj, hiR⟩

variable {M : CTM.{u}} {F : ZFSet.{u}}

/-- Meeting all requests in a countable elementary submodel gives a single branch for fusion. -/
theorem Requests.fuse (h : Requests M.carrier R c P s)
    (hR : R ∈ M.carrier) (hc : c ∈ M.carrier) (hi : IsInjection strings ZFSet.omega c)
    (hf : Large M.carrier c F) (hP : P ∈ millerP M.carrier)
    (ht : IsMillerStem P t) (hs : s ∈ strings) (hfit : Fits t s) (hd : dom t ⊆ dom s) :
    ∃ B ∈ F, ∃ S, (millerPoset M.carrier).Le S P ∧
      ∀ n ∈ ZFSet.omega, IsPredenseBelow (millerPoset M.carrier) (hit M.carrier R B n) S := by
  let Q := millerPoset M.carrier
  obtain ⟨θ, N, H⟩ := LaverHitting.exists_parameters M Q Q strings_mem hP (pair_mem hR hc)
  have hθ := H.mem
  have hr := H.regular
  have hw := hr.1.1.isTransitive.mem_trans omega_mem_aleph1In H.large
  have hel := H.elem.2.2
  have hω := elemSubmodel_omega_mem hθ hr hw hel ⟨_, H.cond⟩
  have hn := elemSubmodel_omega_subset hθ hr hw hel ⟨_, H.cond⟩
  have hj := H.index
  have hstr := elemSubmodel_countable_subset hθ hr hw hel hj isCountableIn_finSeqs_omega
  obtain ⟨hrN, hcN⟩ := elemSubmodel_pair_proj_mem hθ hr hel H.name
  obtain ⟨B, hb, hhit⟩ := (catches_iff.mp hf.2.2 s hs (fits_empty _)).countable strings_mem
    (rows_mem hc (empty_mem _) (trans strings_mem hs)) (rows_nonempty hi hs (fits_empty _))
    H.elem.1 H.elem.2.1
  have hcoh := hf.2.1 B hb
  have hmark : Marks c B s := by
    let W := ZFSet.sep (fun i ↦ ∃ w ∈ strings, s ⊆ w ∧ ZFSet.pair w i ∈ c) ZFSet.omega
    have hsN := hstr hs
    have hwN : W ∈ N := by
      unfold W
      elem_sep_mem
    obtain ⟨i, hiW, hib⟩ := hhit W hwN (meets_of_dense hi hs ZFSet.sep_subset (by
      intro w hw hsw
      exact ⟨w, hw, fun _ h ↦ h, ZFSet.mem_sep.mpr ⟨apply_mem_codomain hi.1 hw, w, hw, hsw,
        pair_apply_mem (isFunction_of_isFunc hi.1) ((dom_eq_of_isFunc hi.1).symm ▸ hw)⟩⟩))
    obtain ⟨hi, w, hw, hsw, hwi⟩ := ZFSet.mem_sep.mp hiW
    exact (hcoh w hw ⟨i, hi, hwi, hib⟩ s hs).2 hsw
  have hadv : Advances M.carrier N R c B P := by
    intro T ht hT htp a ha hsa hga n hn' k hk
    have haN := hstr ((mem_millerP.mp hT).2.1 ha)
    obtain ⟨i, hiW, hib⟩ := hhit _
      (request_mem hθ hr hw hel hω hj H.fullSet hrN hcN ht haN (hn hn') (hn hk))
      (request_meets hi hs h hT htp ha hsa hn' hk)
    obtain ⟨hiω, w, hw', hwi, hh⟩ := ZFSet.mem_sep.mp hiW
    have hm : Marks c B w := ⟨i, hiω, hwi, hib⟩
    obtain ⟨U, hu, hU⟩ := hh.resolve_left (not_not.mpr (hga w hw' hm))
    obtain ⟨X, hx, hxq, hX⟩ := answer_in_model hθ hr hw hel hω hj H.fullSet hrN hcN
      ht haN (hn hn') (hn hk) (hstr hw') hu hU
    exact advance_of_answer hi hcoh hxq hx hw' hm hX
  exact ⟨B, hb, hadv.fuse H.elem.1 hR hc ((mem_powersetIn omega_mem).mp (hf.1 hb)).1
    H.cond hP ht (good_of_mark hcoh hs hmark hfit hd)⟩

end TopologyByExample.Forcing.CompactBaireBoxes
