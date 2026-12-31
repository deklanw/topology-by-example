/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsFusion

/-!
# Pruning to stems compatible with a marked branch

Suppose every compatible splitting node in an available tree admits stronger
available trees, with compatible stems extending arbitrarily large children,
which promise the required hits. Keep just the prefixes of the compatible
splitting nodes. This retains the Miller property and supplies the refinements
required for fusion.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

variable {V : Set ZFSet.{u}} [TransitiveModel V] {N R c B P T U t : ZFSet.{u}}

/-- A family supplies refinements at every splitting node that respects the marks. -/
def Advances (V : Set ZFSet.{u}) [TransitiveModel V] (N R c B P : ZFSet.{u}) : Prop :=
  ∀ T ∈ N, T ∈ millerP V → T ⊆ P → ∀ a ∈ T, MillerSplit T a → Good c B a →
    ∀ n ∈ ZFSet.omega, ∀ k ∈ ZFSet.omega, ∃ U ∈ N, U ∈ millerP V ∧ U ⊆ T ∧
      (∃ b ∈ U, IsMillerStem U b ∧ Good c B b ∧
        ∃ l ∈ ZFSet.omega, k ∈ l ∧ snoc a l ⊆ b) ∧
      ∃ i ∈ B, ZFSet.pair U (ZFSet.pair n i) ∈ R

private def kept (c B T t : ZFSet.{u}) : Prop :=
  ∃ u ∈ T, t ⊆ u ∧ MillerSplit T u ∧ Good c B u

private def prune (c B T : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (kept c B T) T

private theorem kept_def (hc : c ∈ V) (hb : B ∈ V) : Definable2 V (kept c B) := by
  have hw : ZFSet.omega.{u} ∈ V := omega_mem
  have hj : strings.{u} ∈ V := strings_mem
  have hg : Definable1 V (Good c B) := by
    unfold Good Marks Fits
    zfdef
  exact DefinablePred.bex trans 0 ((PureDelta0.subset 2 0).toDefinablePred.and
    ((DefinablePred.millerSplit 1 0).and hg))

private theorem prune_graph (hc : c ∈ V) (hb : B ∈ V) :
    Definable2 V (fun T X ↦ X = prune c B T) := by
  refine ((PureDelta0.subset 1 0).toDefinablePred.and (DefinablePred.ball trans 0
    ((PureDelta0.mem 0 2).toDefinablePred.iff
      ((kept_def hc hb).reindex (fun | 0 => 1 | _ => 0))))).of_iff fun ρ _ ↦ ?_
  change (ρ 1 ⊆ ρ 0 ∧ ∀ t ∈ ρ 0, t ∈ ρ 1 ↔ kept c B (ρ 0) t) ↔ ρ 1 = prune c B (ρ 0)
  constructor
  · rintro ⟨hs, h⟩
    exact ZFSet.ext fun t ↦ ⟨fun hx ↦ ZFSet.mem_sep.mpr ⟨hs hx, (h t (hs hx)).mp hx⟩,
      fun hx ↦ (h t (ZFSet.mem_sep.mp hx).1).mpr (ZFSet.mem_sep.mp hx).2⟩
  intro he
  rw [he]
  exact ⟨ZFSet.sep_subset, fun _ ht ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
    fun h ↦ ZFSet.mem_sep.mpr ⟨ht, h⟩⟩⟩

private theorem prune_mono (h : U ⊆ T) : prune c B U ⊆ prune c B T := by
  intro t ht
  obtain ⟨ht, u, hu, htu, hs, hg⟩ := ZFSet.mem_sep.mp ht
  exact ZFSet.mem_sep.mpr ⟨h ht, u, h hu, htu, hs.mono h, hg⟩

private theorem Advances.prune_tree (h : Advances V N R c B P)
    (hc : c ∈ V) (hb : B ∈ V) (ht : T ∈ N) (hT : T ∈ millerP V) (hle : T ⊆ P)
    (ht' : t ∈ T) (hsp : MillerSplit T t) (hg : Good c B t) :
    IsMillerTree V (prune c B T) := by
  have htr := mem_millerP.mp hT
  have split (u) (hu : u ∈ T) (hs : MillerSplit T u) (hu' : Good c B u) :
      MillerSplit (prune c B T) u := by
    intro k hk
    obtain ⟨U, -, -, hut, ⟨b, hbu, hbs, hgb, l, hl, hkl, hlb⟩, -⟩ :=
      h T ht hT hle u hu hs hu' _ ZFSet.omega_zero k hk
    have hx := htr.prefix_mem (hut hbu) (snoc_mem_finSeqs (htr.2.1 hu) hl) hlb
    exact ⟨l, hl, hkl, ZFSet.mem_sep.mpr ⟨hx, b, hut hbu, hlb, hbs.2.2.mono hut, hgb⟩⟩
  have hk : Definable1 V (kept c B T) := (kept_def hc hb).spec htr.1
  refine ⟨sep_mem_of_definable hk htr.1,
    fun _ h ↦ htr.2.1 (ZFSet.sep_subset h),
    ZFSet.mem_sep.mpr ⟨htr.2.2.1, t, ht', ZFSet.empty_subset _, hsp, hg⟩, ?_, ?_, ?_⟩
  · intro u hu v hv hvu
    obtain ⟨hu, w, hw, huw, hsw, hgw⟩ := ZFSet.mem_sep.mp hu
    exact ZFSet.mem_sep.mpr ⟨htr.prefix_mem hu hv hvu, w, hw, fun _ h ↦ huw (hvu h), hsw, hgw⟩
  · intro u hu
    obtain ⟨-, w, hw, huw, hsw, hgw⟩ := ZFSet.mem_sep.mp hu
    exact ⟨w, ZFSet.mem_sep.mpr ⟨hw, w, hw, fun _ h ↦ h, hsw, hgw⟩, huw, split w hw hsw hgw⟩
  intro u hu i hi j hj hne hiu hju
  obtain ⟨hu, w, hw, huw, -, hgw⟩ := ZFSet.mem_sep.mp hu
  exact split u hu (htr.split_of_two hu hi hj hne (ZFSet.sep_subset hiu) (ZFSet.sep_subset hju))
    (hgw.stem (htr.2.1 hu) (htr.2.1 hw) huw)

/-- Prune and fuse trees to meet all tests for a single branch. -/
theorem Advances.fuse (h : Advances V N R c B P) (hN : N ∈ V) (hR : R ∈ V)
    (hc : c ∈ V) (hb : B ∈ V) (hp : P ∈ N) (hP : P ∈ millerP V)
    (ht : IsMillerStem P t) (hg : Good c B t) :
    ∃ S, (millerPoset V).Le S P ∧
      ∀ n ∈ ZFSet.omega, IsPredenseBelow (millerPoset V) (hit V R B n) S := by
  let Z := ZFSet.sep (fun X ↦ ∃ T ∈ N, T ∈ millerP V ∧ T ⊆ P ∧ X = prune c B T) (millerP V)
  have hP' := mem_millerP.mp hP
  have hz : Z ∈ V := by
    refine sep_mem_of_definable ?_ millerP_mem
    exact DefinablePred.bex_const trans hN
      ((DefinablePred.mem_const millerP_mem 0).and
        ((show Definable2 V (fun T _ ↦ T ⊆ P) from by
          have hpv := hP'.1
          zfdef).and (prune_graph hc hb)))
  have ht' := h.prune_tree hc hb hp hP (fun _ h ↦ h) ht.1 ht.2.2 hg
  have htz : prune c B P ∈ Z := ZFSet.mem_sep.mpr
    ⟨mem_millerP.mpr ht', P, hp, hP, fun _ h ↦ h, rfl⟩
  have step (n) (hn : n ∈ ZFSet.omega) (X) (hx : X ∈ Z) (v) (hv : v ∈ X) :
      ∃ Y ∈ Z, Y ∈ hit V R B n ∧ (millerPoset V).Le Y X ∧ ∀ w ∈ Y, w ⊆ v ∨ v ⊆ w := by
    obtain ⟨hX, T, ht, hT, htp, rfl⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨hvt, a, ha, hva, hsa, hga⟩ := ZFSet.mem_sep.mp hv
    obtain ⟨U, hu, hU, hut, ⟨b, hbu, hsb, hgb, l, -, -, hlb⟩, hi⟩ :=
      h T ht hT htp a ha hsa hga n hn _ ZFSet.omega_zero
    have hup : U ⊆ P := fun _ h ↦ htp (hut h)
    have hy := h.prune_tree hc hb hu hU hup hbu hsb.2.2 hgb
    refine ⟨_, ZFSet.mem_sep.mpr ⟨mem_millerP.mpr hy, U, hu, hU, hup, rfl⟩,
      ZFSet.mem_sep.mpr ⟨mem_millerP.mpr hy, U, hU, ZFSet.sep_subset, hi⟩,
      millerPoset_le_iff.mpr ⟨hy, mem_millerP.mp hX, prune_mono hut⟩, fun w hw ↦ ?_⟩
    have hvb : v ⊆ b := fun _ h ↦ hlb (subset_snoc _ _ (hva h))
    rcases hsb.2.1 w (ZFSet.sep_subset hw) with hwb | hbw
    · exact finSeqs_prefix_linear (hy.2.1 hw) ((mem_millerP.mp hT).2.1 hvt)
        ((mem_millerP.mp hU).2.1 hbu) hwb hvb
    exact Or.inr fun _ h ↦ hbw (hvb h)
  have hcone : ∀ W ∈ Z, Supported V Z W := by
    intro W hw v hv
    obtain ⟨Y, hy, -, hyw, hcomp⟩ := step _ ZFSet.omega_zero W hw v hv
    exact ⟨Y, hy, hyw, hcomp⟩
  obtain ⟨S, hs, hmeet⟩ := fuse_hits ht' htz hz hR hb hcone (by
    intro n hn W hw
    have he := (mem_millerP.mp (ZFSet.mem_sep.mp hw).1).2.2.1
    obtain ⟨Y, hy, hh, hyw, -⟩ := step n hn W hw _ he
    exact ⟨Y, hy, hh, hyw⟩)
  exact ⟨S, hs.trans (millerPoset_le_iff.mpr ⟨ht', hP', ZFSet.sep_subset⟩), hmeet⟩

end TopologyByExample.Forcing.CompactBaireBoxes
