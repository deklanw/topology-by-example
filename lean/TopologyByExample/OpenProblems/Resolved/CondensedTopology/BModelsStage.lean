/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsBoxes
public import TopologyByExample.Forcing.MillerModels.StageGrouping
import TopologyByExample.Forcing.Cardinals.FiniteSequences

/-!
# Reflecting two nonmeagre families to one iteration stage

For each coded sequence of dense sets, the witnesses for both families and
for every basic neighbourhood occur by a bounded stage. Simultaneously
reflect these witnesses to a single stage, taking only the family members
whose membership is already forced there.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

open StageReflect ProperIteration MillerReflect
open RowHitting (MeetsAll)

variable {M : CTM.{u}} {S : CSIterSpec M (aleph2In M.carrier)} {G : Set ZFSet.{u}}
  (hG : IsGeneric (full S) G) {C σ c D α β F L : ZFSet.{u}}

/-- Each ground open test has a witness whose membership is already decided. -/
private def Ready (C σ c D s α : ZFSet.{u}) : Prop :=
  Tests c ∅ s D → ∃ B ∈ powersetIn (finalModel hG).carrier ZFSet.omega,
    MeetsAll ZFSet.omega D B ∧ FamilyTrace S G C σ B α

private theorem ready_def (hC : C ∈ M.carrier) (hs : σ ∈ C) (hc : c ∈ M.carrier) :
    Definable3 (finalModel hG).carrier (Ready hG C σ c) := by
  let N := (finalModel hG).carrier
  have : TransitiveModel N := (finalModel hG).model
  have ht : Definable2 N (fun D s ↦ Tests c ∅ s D) := by
    have hj : strings.{u} ∈ N := strings_mem
    have hw : ZFSet.omega.{u} ∈ N := omega_mem
    have he : (∅ : ZFSet.{u}) ∈ N := empty_mem _
    have hcN : c ∈ N := ground_subset hG hc
    unfold Tests Row Fits
    zfdef
  have hm : Definable2 N (MeetsAll ZFSet.omega) :=
    (IndexedRows.def_meetsAll 0 1 2).toDefinablePred.spec omega_mem
  have hf := (familyTrace_def hG hC).spec (ground_subset hG (trans hC hs))
  exact ht.imp (DefinablePred.bex_const trans (powersetIn_mem omega_mem)
    ((hm.reindex (fun | 0 => 1 | _ => 0)).and
      (hf.reindex (fun | 0 => 0 | _ => 3))))

private theorem ready_mono (h : α ⊆ β) {s : ZFSet.{u}} (hr : Ready hG C σ c D s α) :
    Ready hG C σ c D s β := by
  intro ht
  obtain ⟨B, hb, hm, hf⟩ := hr ht
  exact ⟨B, hb, hm, hf.mono h⟩

private theorem ready_eventually (hAll : CHStages S) (hC : C ∈ M.carrier)
    (hs : σ ∈ C) (hn : IsName (full S).P σ) (hc : c ∈ M.carrier)
    (h : Large (finalModel hG).carrier c (val G σ)) (hD : D ∈ (finalModel hG).carrier) :
    ∃ α ∈ aleph2In M.carrier, ∀ s ∈ strings, Ready hG C σ c D s α := by
  refine uniform_of_chStages hG hAll strings_mem
    (hasInjectionIn_trans strings_mem omega_mem aleph1In_mem isCountableIn_finSeqs_omega
      (hasInjectionIn_of_subset omega_mem omega_subset_aleph1In))
    ((ready_def hG hC hs hc).spec hD) ?_ (fun _ _ _ _ h ↦ ready_mono hG h)
  intro s hs'
  by_cases ht : Tests c ∅ s D
  · obtain ⟨B, hb, hm⟩ := h.2.2 _ hs' (fits_empty _) D hD ht
    obtain ⟨α, hα, hf⟩ := familyTrace_eventually_of_chStages hG hAll hC hs hn hb (h.1 hb)
    exact ⟨α, hα, fun _ ↦ ⟨B, h.1 hb, hm, hf⟩⟩
  exact ⟨_, aleph1In_mem_aleph2In, fun h ↦ (ht h).elim⟩

private theorem ready_subfamily (hC : C ∈ M.carrier) (hs : σ ∈ C)
    (hn : IsName (full S).P σ) (h : Large (finalModel hG).carrier c (val G σ))
    (hα : α ∈ aleph2In M.carrier)
    (hr : ∀ D ∈ powersetIn (stage hG hα).carrier (ZFSet.prod ZFSet.omega ZFSet.omega),
      ∀ s ∈ strings, Ready hG C σ c D s α) :
    ∃ F ∈ (stage hG hα).carrier, F ⊆ val G σ ∧ Large (stage hG hα).carrier c F := by
  let E := ZFSet.sep (fun B ↦ FamilyTrace S G C σ B α)
    (powersetIn (stage hG hα).carrier ZFSet.omega)
  have hsub : E ⊆ val G σ := by
    intro B hb
    obtain ⟨hp, ht⟩ := ZFSet.mem_sep.mp hb
    exact (familyTrace_sound hG hα hC hs hn ht ((mem_powersetIn omega_mem).mp hp).2).1
  refine ⟨E, sep_mem_of_definable (familyTrace_early_def hG hα hC hs) (powersetIn_mem omega_mem),
    hsub, ZFSet.sep_subset, fun _ hb ↦ h.2.1 _ (hsub hb), fun s hs' _ D hD hd ↦ ?_⟩
  let D' := D ∩ ZFSet.prod ZFSet.omega ZFSet.omega
  have hd' : Tests c ∅ s D' := by
    intro n hn p hp
    obtain ⟨i, hi, hri, hdi⟩ := hd n hn p hp
    exact ⟨i, hi, hri, ZFSet.mem_inter.mpr ⟨hdi, ZFSet.pair_mem_prod.mpr ⟨hn, hi⟩⟩⟩
  have hD' : D' ∈ powersetIn (stage hG hα).carrier (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    (mem_powersetIn (prod_mem omega_mem omega_mem)).mpr
      ⟨inter_mem hD (prod_mem omega_mem omega_mem), fun _ hu ↦ (ZFSet.mem_inter.mp hu).2⟩
  obtain ⟨B, hb, hm, ht⟩ := hr D' hD' s hs' hd'
  have hbs := ((mem_powersetIn omega_mem).mp hb).2
  have hbm := (familyTrace_sound hG hα hC hs hn ht hbs).2
  refine ⟨B, ZFSet.mem_sep.mpr ⟨(mem_powersetIn omega_mem).mpr ⟨hbm, hbs⟩, ht⟩,
    fun n hn ↦ ?_⟩
  obtain ⟨i, hi, hdi, hbi⟩ := hm n hn
  exact ⟨i, hi, (ZFSet.mem_inter.mp hdi).1, hbi⟩

/-- Both families have subfamilies in the same initial stage that are large there. -/
theorem reflect_two (hAll : CHStages S) (hc : c ∈ M.carrier)
    (hF : F ∈ (finalModel hG).carrier) (hL : L ∈ (finalModel hG).carrier)
    (hf : Large (finalModel hG).carrier c F) (hl : Large (finalModel hG).carrier c L) :
    ∃ α, ∃ hα : α ∈ aleph2In M.carrier,
      (∃ E ∈ (stage hG hα).carrier, E ⊆ F ∧ Large (stage hG hα).carrier c E) ∧
      ∃ E ∈ (stage hG hα).carrier, E ⊆ L ∧ Large (stage hG hα).carrier c E := by
  obtain ⟨σ, hσ, hnσ, rfl⟩ := hF
  obtain ⟨τ, hτ, hnτ, rfl⟩ := hL
  let C := ({σ, τ} : ZFSet.{u})
  have hC : C ∈ M.carrier := insert_mem hσ (singleton_mem hτ)
  have hs : σ ∈ C := ZFSet.mem_insert _ _
  have ht : τ ∈ C := ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
  let T D α := (∀ s ∈ strings, Ready hG C σ c D s α) ∧ ∀ s ∈ strings, Ready hG C τ c D s α
  have hdef : Definable2 (finalModel hG).carrier T :=
    (DefinablePred.ball_const trans strings_mem ((ready_def hG hC hs hc).reindex
      (fun | 0 => 1 | 1 => 0 | _ => 2))).and
      (DefinablePred.ball_const trans strings_mem ((ready_def hG hC ht hc).reindex
        (fun | 0 => 1 | 1 => 0 | _ => 2)))
  have hev : ∀ D ∈ powersetIn (finalModel hG).carrier (ZFSet.prod ZFSet.omega ZFSet.omega),
      ∃ α ∈ aleph2In M.carrier, T D α := by
    intro D hD
    have hd := ((mem_powersetIn (prod_mem omega_mem omega_mem)).mp hD).1
    obtain ⟨α, hα, ha⟩ := ready_eventually hG hAll hC hs hnσ hc hf hd
    obtain ⟨β, hβ, hb⟩ := ready_eventually hG hAll hC ht hnτ hc hl hd
    have ho := isOrdinal_aleph2In.mem hα
    have ho' := isOrdinal_aleph2In.mem hβ
    rcases ho.mem_trichotomous ho' with h | rfl | h
    · exact ⟨β, hβ, fun s hs ↦ ready_mono hG (ho'.isTransitive _ h) (ha s hs), hb⟩
    · exact ⟨α, hα, ha, hb⟩
    exact ⟨α, hα, ha, fun s hs ↦ ready_mono hG (ho.isTransitive _ h) (hb s hs)⟩
  obtain ⟨α, hα, -, h⟩ := reflect_of_chStages hG hAll (prod_mem omega_mem omega_mem)
    hasInjectionIn_omega_prod_omega hdef hev (fun _ _ _ _ h ⟨ha, hb⟩ ↦
      ⟨fun s hs ↦ ready_mono hG h (ha s hs), fun s hs ↦ ready_mono hG h (hb s hs)⟩)
  exact ⟨α, hα, ready_subfamily hG hC hs hnσ hf hα (fun D hD ↦ (h D hD).1),
    ready_subfamily hG hC ht hnτ hl hα (fun D hD ↦ (h D hD).2)⟩

end TopologyByExample.Forcing.CompactBaireBoxes
