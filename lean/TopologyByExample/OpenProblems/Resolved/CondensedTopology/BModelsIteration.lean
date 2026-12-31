/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsStage
public import TopologyByExample.Forcing.Miller.Real
public import TopologyByExample.Forcing.Miller.Spec
import TopologyByExample.Forcing.Constructible.Consequences
import TopologyByExample.Forcing.Iteration.Succ
import TopologyByExample.Forcing.Miller.Proper
import TopologyByExample.Forcing.ProperIteration.Iterands
import TopologyByExample.Forcing.SouslinFree.Countable.MillerStep

/-!
# Reduction of box reflection in the Miller model to the successor step

Reflect to a common stage, use one Miller real for both families, and
preserve all the resulting tests through the remaining iteration.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

open StageReflect ProperIteration MillerReflect

/-- One Miller real bounds a box on which every old large family remains large. -/
def Step : Prop :=
  ∀ M : CTM.{u}, ∀ H, ∀ hH : IsGeneric (millerPoset M.carrier) H,
    ∀ c ∈ M.carrier, IsInjection strings ZFSet.omega c → ∀ F ∈ M.carrier,
    Large M.carrier c F →
      Catches (M.extend _ hH).carrier c (val H (millerRealName M.carrier)) F

variable {M : CTM.{u}} {G : Set ZFSet.{u}} (hG : IsGeneric (millerIterPoset M) G)
  {c F E m α : ZFSet.{u}}

private theorem step_eq (hα : α ∈ aleph2In M.carrier) :
    ∃ H, ∃ hH : IsGeneric (millerPoset (stage hG hα).carrier) H,
      (stage hG (isLimitOrdinal_aleph2In.2.2 _ hα)).carrier =
        ((stage hG hα).extend _ hH).carrier := by
  have hs := isLimitOrdinal_aleph2In.2.2 _ hα
  have hi := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hs
  let s : CSIterSucc.Stage := ⟨M, _, millerIterSpec M, α, hα, hi, _, generic_upTo hG hs⟩
  have hk : s.K = upTo (S := millerIterSpec M) α G := by
    refine Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
    exact csIterP_mono (millerIterSpec M) s.index_mem (csIter_mem_M (millerIterSpec M) hi)
      s.lo_subset h.1
  obtain ⟨H, hH, h, -⟩ := s.split (generic_upTo hG hα) hk
    (millerIterStageQ_eval M hα (generic_upTo hG hα))
  exact ⟨H, hH, h⟩

private theorem preserve (hα : α ∈ aleph2In M.carrier)
    (hc : c ∈ M.carrier) (hi : IsInjection strings ZFSet.omega c)
    (hm : m ∈ (stage hG hα).carrier) (he : E ∈ (stage hG hα).carrier)
    (hs : E ⊆ F) (h : Catches (stage hG hα).carrier c m E) :
    Catches (finalModel hG).carrier c m F := by
  refine catches_iff.mpr fun s hs' hf D hd ht ↦ ?_
  have hr := (supplies_miller (M := M)).mono (Ψ := fun N Q ↦ IndexedRows.RowPreserving N.carrier Q)
    (fun _ _ h ↦ h ▸ IndexedRows.rowPreserving_of_meetsTraces RowHitting.meetsTraces_miller)
  have hr' := (catches_iff.mp h s hs' hf).preserved (millerIterSpec_allProper M)
    isLimitOrdinal_aleph2In.2.2 hr.stage (ZFSet.mem_insert_of_mem _ hα) (ZFSet.mem_insert _ _)
    (isOrdinal_aleph2In.isTransitive _ hα) strings_mem hG
    (rows_mem (ground_stage hG hα hc) hm (trans strings_mem hs'))
    (rows_nonempty hi hs' hf) he
  obtain ⟨B, hb, hh⟩ := hr' D hd ht
  exact ⟨B, hs hb, hh⟩

/-- If the successor step holds, the Miller iteration yields simultaneous box reflection. -/
theorem Step.reflection (step : Step.{u}) (hCH : CHIn M.carrier) :
    ReflectionIn (finalModel hG).carrier := by
  obtain ⟨c, hc, hi⟩ := isCountableIn_finSeqs_omega (M := M.carrier)
  refine ⟨c, ground_subset hG hc, hi, fun F hF L hL hf hl ↦ ?_⟩
  obtain ⟨α, hα, ⟨A, hA, haf, ha⟩, B, hB, hbl, hb⟩ :=
    reflect_two hG (allPic_miller.chStages hCH) hc hF hL hf hl
  obtain ⟨H, hH, he⟩ := step_eq hG hα
  have hs := isLimitOrdinal_aleph2In.2.2 _ hα
  let m := val H (millerRealName (stage hG hα).carrier)
  have hm : m ∈ (stage hG hs).carrier := by
    rw [he]
    exact ⟨_, millerRealName_mem _, isName_millerRealName _, rfl⟩
  refine ⟨m, mem_omegaFunsIn.mpr ⟨stage_subset hG hs hm, isFunc_millerReal hH⟩,
    preserve hG hs hc hi hm ?_ haf ?_, preserve hG hs hc hi hm ?_ hbl ?_⟩
  · rw [he]
    exact subset_genericExtension _ hH.one_mem hA
  · rw [he]
    exact step _ H hH c (ground_stage hG hα hc) hi A hA ha
  · rw [he]
    exact subset_genericExtension _ hH.one_mem hB
  · rw [he]
    exact step _ H hH c (ground_stage hG hα hc) hi B hB hb

/-- A single forcing lemma suffices to certify the reflection sentence. -/
theorem Step.consistent (step : Step.{0}) :
    Nonempty (ConsistentWithZFC (ReflectionIn (Set.univ : Set ZFSet.{0}))) := by
  obtain ⟨M, hCH⟩ := exists_ctm_ch_constructible.{0}
  obtain ⟨G, hG, -⟩ := exists_generic M (millerIterPoset M) (millerIterPoset M).one_mem_P
  exact ReflectionIn.exists_sentence.consistent Iff.rfl ⟨finalModel hG, step.reflection hG hCH⟩

end TopologyByExample.Forcing.CompactBaireBoxes
