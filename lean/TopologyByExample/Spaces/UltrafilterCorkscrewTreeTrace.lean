/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeConnected
public import TopologyByExample.Operators.OpenExtension

/-!
# Connected subsets of the ultrafilter corkscrew tree

After removing a large set of poles, maps to the scattered corkscrew distinguish any two
points. A map may read the coordinate of one specified attachment. At the remaining
attachments its value comes from the parent or from the surviving pole.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UltrafilterCorkTree

open Space

/-- Data for reading one chosen corkscrew coordinate while assigning fixed values to the
root and the surviving poles. -/
private structure Probe where
  rootVal : Cork
  poleVal : ℕ → Cork
  key : Option (Node × ℕ)
  key_pos : ∀ w n, key = some (w, n) → poleVal n = .pos

namespace Probe

private noncomputable def readNode (P : Probe) (s : Set ℕ) : Node → Cork := by
  classical exact fun w ↦ w.rec P.rootVal fun v n c z ↦
    if P.key = some (v,n) then c.val else if n ∈ s then P.poleVal n else z

private theorem readNode_child (P : Probe) (s : Set ℕ) (w : Node) (n : ℕ)
    (c : {p : Cork // p ≠ .pos}) [Decidable (P.key = some (w, n))] [Decidable (n ∈ s)] :
    P.readNode s (.child w n c) = (if P.key = some (w, n) then c.val
      else if n ∈ s then P.poleVal n else P.readNode s w) := by
  classical unfold readNode; by_cases hk : P.key = some (w, n) <;>
    by_cases hn : n ∈ s <;> simp [hk, hn]

private def read (P : Probe) (s : Set ℕ) : Space → Cork
  | node w => P.readNode s w
  | pole n => P.poleVal n

private noncomputable def extend (P : Probe) (s : Set ℕ) : Space → OpenExtension Cork := by
  classical exact fun x ↦ match x with
    | node w => OpenExtension.some (P.readNode s w)
    | pole n => if n ∈ s then OpenExtension.some (P.poleVal n) else OpenExtension.point

private theorem continuous_extend (P : Probe) {s : Set ℕ} (hs : sᶜ ∈ F) :
    Continuous (P.extend s) := by
  classical
  apply continuous_def.mpr
  intro V hV
  by_cases hbad : OpenExtension.point ∈ V
  · rw [OpenExtension.eq_univ_of_isOpen_of_point_mem hV hbad, preimage_univ]
    exact isOpen_univ
  apply isOpen_iff.mpr
  constructor
  · intro w n
    let f : Cork → Cork := if P.key = some (w, n) then id else
      fun _ ↦ if n ∈ s then P.poleVal n else P.readNode s w
    have hf : Continuous f := by dsimp [f]; split <;> fun_prop
    have eq : copy w n ⁻¹' (P.extend s ⁻¹' V) =
        f ⁻¹' (OpenExtension.some ⁻¹' V) ∩ (if n ∈ s then univ else {(.pos : Cork)}ᶜ) := by
      ext c
      by_cases hc : c = .pos
      · subst c
        by_cases hn : n ∈ s <;> by_cases hkey : P.key = some (w, n) <;>
          simp [extend, hn, f, hkey, hbad, P.key_pos w n]
      · rw [mem_preimage, copy_ne_pos _ _ hc]
        by_cases hn : n ∈ s <;> by_cases hkey : P.key = some (w, n) <;>
          simp [extend, hn, f, hkey, hc, readNode]
    rw [eq]
    apply IsOpen.inter ((hV.preimage OpenExtension.continuous_some).preimage hf)
    split <;> first | exact isOpen_univ | exact isOpen_compl_singleton
  · intro w hw
    have hkey : ∀ᶠ n in F, P.key ≠ some (w, n) := by
      cases e : P.key with
      | none => simp
      | some j => exact (eventually_ne j.2).mono fun n hn he ↦ hn (congrArg Prod.snd
          (Option.some.inj he)).symm
    filter_upwards [hs, hkey] with n hn hk
    have hneg : (.neg : Cork) ≠ .pos := by intro e; cases e
    simpa [copy_ne_pos w n hneg, extend, readNode, hk, show n ∉ s from hn] using hw

private theorem values_equal (P : Probe) {C : Set Space} (hC : IsPreconnected C)
    (hs : (pole ⁻¹' C)ᶜ ∈ F) {a b : Space} (ha : a ∈ C) (hb : b ∈ C) :
    P.read (pole ⁻¹' C) a = P.read (pole ⁻¹' C) b := by
  let s := pole ⁻¹' C
  have heq : EqOn (P.extend s) (OpenExtension.some ∘ P.read s) C := by
    intro x hx
    cases x with
    | node w => rfl
    | pole n => simp [extend, show n ∈ s from hx, read]
  have him := hC.image (P.extend s) (P.continuous_extend hs).continuousOn
  rw [heq.image_eq] at him
  have hi : IsPreconnected (OpenExtension.some '' (P.read s '' C)) := by
    simpa only [image_image, Function.comp_def] using him
  have hc := OpenExtension.isEmbedding_some.isInducing.isPreconnected_image.mp hi
  have : ScatteredSpace Cork := TychonoffCorkscrew.scatteredSpace
  have : TotallyDisconnectedSpace Cork := ScatteredSpace.totallyDisconnectedSpace
  exact hc.subsingleton (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

/-- Coordinate at one selected edge and the positive end elsewhere at that depth. -/
private def marker (w : Node) (n : ℕ) : Probe where
  rootVal := .pos
  poleVal _ := .pos
  key := some (w, n)
  key_pos _ _ _ := rfl

private theorem shallow (s : Set ℕ) (w : Node) (n : ℕ) (v : Node) (h : v.depth ≤ w.depth) :
    (marker w n).readNode s v = .pos := by
  classical
  induction v with
  | root => rfl
  | child u j c ih =>
    have hl : u.depth < w.depth := h
    have hne : w ≠ u := fun e ↦ (e ▸ hl).false
    rw [readNode_child]
    have hk : (marker w n).key ≠ some (u, j) := by simp [marker, hne]
    rw [ite_eq_right hk]
    split
    · rfl
    · exact ih hl.le

private theorem child_eq_of_read_eq {s : Set ℕ} {w : Node} {n : ℕ} {c : {p : Cork // p ≠ .pos}}
    {v : Node} (hd : v.depth ≤ w.depth + 1)
    (he : (marker w n).readNode s (.child w n c) = (marker w n).readNode s v) :
    .child w n c = v := by
  classical
  have hfirst : (marker w n).readNode s (.child w n c) = c.val := by simp [readNode, marker]
  rw [hfirst] at he
  cases v with
  | root => exact (c.property he).elim
  | child u m d =>
    have hu : u.depth ≤ w.depth := Nat.le_of_succ_le_succ hd
    by_cases huk : w = u ∧ n = m
    · rcases huk with ⟨rfl, rfl⟩
      have hcd : c.val = d.val := by simpa [readNode, marker] using he
      rw [Subtype.ext hcd]
    · have hread := shallow s w n u hu
      rw [readNode_child] at he
      have hnot : (marker w n).key ≠ some (u, m) := fun e ↦ huk (Prod.mk.inj (Option.some.inj e))
      simp only [ite_eq_right hnot] at he
      split at he
      · exact (c.property he).elim
      · exact (c.property (he.trans hread)).elim

/-- A probe with no selected edge and arbitrary root and pole colours. -/
private def colour (r : Cork) (v : ℕ → Cork) : Probe where
  rootVal := r
  poleVal := v
  key := none
  key_pos _ _ e := by cases e

end Probe

/-- Every connected subset with at least two points contains an ultrafilter-large set of poles. -/
theorem large_trace {C : Set Space} (hC : IsPreconnected C) (hn : ¬C.Subsingleton) :
    pole ⁻¹' C ∈ F := by
  classical
  by_contra h
  have hs : (pole ⁻¹' C)ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.mpr h
  have he (P : Probe) {a b : Space} (ha : a ∈ C) (hb : b ∈ C) :=
    P.values_equal hC hs ha hb
  apply hn
  intro a ha b hb
  have hnn {u v : Node} (hu : node u ∈ C) (hv : node v ∈ C) (hd : v.depth ≤ u.depth) :
      u = v := by
    cases u with
    | root =>
      cases v with
      | root => rfl
      | child w n d => simp [Node.depth] at hd
    | child w n c => exact Probe.child_eq_of_read_eq hd (he (.marker w n) hu hv)
  have hnp {u : Node} {k : ℕ} (hu : node u ∈ C) (hk : pole k ∈ C) : False := by
    cases u with
    | root =>
      have e := he (.colour .neg (fun _ ↦ .pos)) hu hk
      change (.neg : Cork) = .pos at e
      cases e
    | child w n c =>
      have e := he (.marker w n) hu hk
      exact c.property (by simpa [Probe.marker, Probe.read, Probe.readNode] using e)
  cases a with
  | node u =>
    cases b with
    | node v =>
      rcases le_total v.depth u.depth with h | h
      · exact congrArg node (hnn ha hb h)
      · exact congrArg node (hnn hb ha h).symm
    | pole k => exact (hnp ha hb).elim
  | pole i =>
    cases b with
    | node v => exact (hnp hb ha).elim
    | pole j =>
      by_contra hneq
      have hij : j ≠ i := fun e ↦ hneq (e ▸ rfl)
      have e := he (.colour .pos (fun n ↦ if n = i then .neg else .pos)) ha hb
      simp [Probe.colour, Probe.read, hij] at e

instance : BiconnectedSpace Space where
  partition_subsingleton A B hA hB hd _ := by
    by_contra! hn
    obtain ⟨n, hna, hnb⟩ := Filter.nonempty_of_mem
      (inter_mem (large_trace hA hn.1.not_subsingleton) (large_trace hB hn.2.not_subsingleton))
    exact Set.disjoint_left.mp hd hna hnb

/-- The pole set is closed. -/
theorem closed_poles : IsClosed (range pole) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  constructor
  · intro w n
    have eq : copy w n ⁻¹' (range pole)ᶜ = {(.pos : Cork)}ᶜ := by
      ext c
      by_cases h : c = .pos <;> simp [copy, h, mem_range]
    rw [eq]
    exact isOpen_compl_singleton
  · intro w _
    exact Eventually.of_forall fun n ↦ by simp [copy, mem_range]

end TopologyByExample.UltrafilterCorkTree
