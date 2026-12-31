/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsStems
public import TopologyByExample.Forcing.SouslinFree.Countable.MillerStep

/-!
# Miller fusion in a family of pruned trees

This generalises the fusion of `RowHitting.meetsTraces_miller`. The family of
trees available at each step can be any internal set that supplies a refinement
in each cone. We use it for pruned versions of trees in a countable submodel.

Adapted from work by Claude (Anthropic's AI model) under the direction of David R. MacIver.
This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

/-- Every cone has a refinement in the family. -/
def Supported (V : Set ZFSet.{u}) [TransitiveModel V] (Z T : ZFSet.{u}) : Prop :=
  ∀ v ∈ T, ∃ W ∈ Z, (millerPoset V).Le W T ∧ ∀ x ∈ W, x ⊆ v ∨ v ⊆ x

variable {V : Set ZFSet.{u}} [TransitiveModel V] {Z R B T n : ZFSet.{u}}

/-- A refinement of some condition promising an entry in the nth set. -/
def hit (V : Set ZFSet.{u}) [TransitiveModel V] (R B n : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun S ↦ ∃ T ∈ millerP V, S ⊆ T ∧
    ∃ i ∈ B, ZFSet.pair T (ZFSet.pair n i) ∈ R) (millerP V)

theorem hit_mem (hR : R ∈ V) (hB : B ∈ V) (hn : n ∈ ZFSet.omega) : hit V R B n ∈ V := by
  have hP : millerP V ∈ V := millerP_mem
  have hnv : n ∈ V := trans omega_mem hn
  exact sep_mem_of_definable (by zfdef) hP

private theorem hit_graph (hR : R ∈ V) (hB : B ∈ V) :
    Definable2 V (fun j E ↦ E = hit V R B j) := by
  have hP : millerP V ∈ V := millerP_mem
  have hh : Definable2 V (fun j E ↦ E ⊆ millerP V ∧
      ∀ S ∈ millerP V, S ∈ E ↔ ∃ T ∈ millerP V, S ⊆ T ∧
        ∃ i ∈ B, ZFSet.pair T (ZFSet.pair j i) ∈ R) := by zfdef
  refine hh.of_iff fun ρ _ ↦ ?_
  change _ ↔ ρ 1 = hit V R B (ρ 0)
  constructor
  · rintro ⟨hs, h⟩
    exact ZFSet.ext fun S ↦ ⟨fun hz ↦ ZFSet.mem_sep.mpr ⟨hs hz, (h S (hs hz)).mp hz⟩,
      fun hz ↦ (h S (ZFSet.mem_sep.mp hz).1).mpr (ZFSet.mem_sep.mp hz).2⟩
  intro he
  change ρ 1 ⊆ millerP V ∧ ∀ S ∈ millerP V, S ∈ ρ 1 ↔ _
  rw [he]
  exact ⟨ZFSet.sep_subset, fun _ hz ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
    fun h ↦ ZFSet.mem_sep.mpr ⟨hz, h⟩⟩⟩

private theorem cones_def (hZ : Z ∈ V) : Definable1 V (Supported V Z) :=
  DefinablePred.ball trans 0 (DefinablePred.bex_const trans hZ
    (((millerPoset V).delta0_le 0 2).toDefinable.and
      (PureDelta0.ball 0 ((PureDelta0.subset 0 2).or (PureDelta0.subset 2 0))).toDefinablePred))

/-- Refine an entire level using a family that can be revisited on every cone. -/
private theorem refine_hits (hT : IsMillerTree V T) (hn : n ∈ ZFSet.omega)
    (hZ : Z ∈ V) (hR : R ∈ V) (hB : B ∈ V)
    (hcone : ∀ W ∈ Z, Supported V Z W)
    (hd : ∀ W ∈ Z, ∃ X ∈ Z, X ∈ hit V R B n ∧ (millerPoset V).Le X W)
    (h : Supported V Z T) : ∃ S, MillerLeAt V n S T ∧ Supported V Z S ∧
      IsPredenseBelow (millerPoset V) (hit V R B n) S := by
  obtain ⟨F, hF, hQ⟩ := (millerSites_all T hn).select hT (millerSite_mem (trans omega_mem hn) hT.1)
    (Q := fun X ↦ X ∈ Z ∧ X ∈ hit V R B n)
    ((DefinablePred.mem_const hZ 0).and (DefinablePred.mem_const (hit_mem hR hB hn) 0))
    fun v hv ↦ by
      obtain ⟨W, hw, hwt, hc⟩ := h v (ZFSet.mem_sep.mp hv).1
      obtain ⟨X, hx, he, hxw⟩ := hd W hw
      obtain ⟨hw', -, hs⟩ := millerPoset_le_iff.mp hwt
      exact ⟨X, hxw.trans (millerPoset_le_iff.mpr ⟨hw', hT.subtree (ZFSet.mem_sep.mp hv).1,
        fun x ht ↦ ZFSet.mem_sep.mpr ⟨hs ht, hc x ht⟩⟩), hx, he⟩
  refine ⟨_, hF.leAt, fun x hx ↦ ?_, fun W hW ↦ ?_⟩
  · obtain ⟨v, hv, hxv⟩ := hF.mem_iff.mp hx
    obtain ⟨W, hw, hle, hcomp⟩ := hcone _ (hQ v hv).1 x hxv
    obtain ⟨hw', -, hsub⟩ := millerPoset_le_iff.mp hle
    exact ⟨W, hw, millerPoset_le_iff.mpr ⟨hw', hF.union_tree,
      fun _ hy ↦ hF.mem_iff.mpr ⟨v, hv, hsub hy⟩⟩, hcomp⟩
  obtain ⟨v, hv, hc⟩ := hF.predense hn hW
  exact ⟨_, (hQ v hv).2, hc⟩

theorem fuse_hits (hT : IsMillerTree V T) (ht : T ∈ Z)
    (hZ : Z ∈ V) (hR : R ∈ V) (hB : B ∈ V)
    (hcone : ∀ W ∈ Z, Supported V Z W)
    (hd : ∀ n ∈ ZFSet.omega, ∀ W ∈ Z, ∃ X ∈ Z, X ∈ hit V R B n ∧ (millerPoset V).Le X W) :
    ∃ S, (millerPoset V).Le S T ∧
      ∀ n ∈ ZFSet.omega, IsPredenseBelow (millerPoset V) (hit V R B n) S := by
  let A := ZFSet.sep (Supported V Z) (millerP V)
  have ha : A ∈ V := sep_mem_of_definable (cones_def hZ) millerP_mem
  have hta : T ∈ A := ZFSet.mem_sep.mpr ⟨mem_millerP.mpr hT, hcone T ht⟩
  let P (j U W : ZFSet.{u}) := (j ∈ ZFSet.omega ∧ MillerLeAt V j W U) ∧
    ∃ E ∈ powersetIn V (millerP V), E = hit V R B j ∧ IsPredenseBelow (millerPoset V) E W
  have hP : Definable3 V P :=
    ((DefinablePred.mem_const omega_mem 0).and (DefinablePred.millerLeAt 0 2 1)).and
      (DefinablePred.bex_const trans (powersetIn_mem millerP_mem)
        (((hit_graph hR hB).reindex (fun | 0 => 1 | _ => 0)).and
          ((LaverHitting.definable2_predense (millerPoset V)).reindex (fun | 0 => 0 | _ => 3))))
  obtain ⟨f, hf, hF, hstart, hstep⟩ := exists_sequence_of_definable ha hta hP
    (fun j hj U hu ↦ by
      obtain ⟨hu', hu''⟩ := ZFSet.mem_sep.mp hu
      obtain ⟨W, hW, hWc, hWp⟩ := refine_hits (mem_millerP.mp hu') hj hZ hR hB hcone (hd j hj) hu''
      exact ⟨W, ZFSet.mem_sep.mpr ⟨hW.le.mem_left, hWc⟩, ⟨hj, hW⟩, _,
        (mem_powersetIn millerP_mem).mpr ⟨hit_mem hR hB hj, ZFSet.sep_subset⟩, rfl, hWp⟩)
  have hF' : ZFSet.IsFunc ZFSet.omega (millerP V) f := by
    refine ⟨fun p hp ↦ ?_, hF.2⟩
    obtain ⟨j, hj, U, hu, rfl⟩ := ZFSet.mem_prod.mp (hF.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨hj, (ZFSet.mem_sep.mp hu).1⟩
  obtain ⟨S, -, hs⟩ := miller_fusion hf hF' (fun j hj ↦ (hstep j hj).1.2)
  refine ⟨S, hstart ▸ (hs ∅ ZFSet.omega_zero).le, fun j hj ↦ ?_⟩
  obtain ⟨_, _, rfl, hh⟩ := (hstep j hj).2
  exact fun W hW ↦ hh W (hW.trans (hs _ (ZFSet.omega_succ hj)).le)

end TopologyByExample.Forcing.CompactBaireBoxes
