/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CorkscrewDispersionTree
public import Mathlib.Order.Filter.FilterProduct

/-!
# A corkscrew tree with an ultrafilter of ends

Every node is approached, along a free ultrafilter, by the negative ends of a family of
Tychonoff corkscrews. The positive end of the corkscrew labelled by the natural number
`n` is the same boundary point at every node. Every point of each corkscrew other than
its positive end is the root of the next family.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UltrafilterCorkTree

/-- The two-ended Tychonoff corkscrew used for each attachment. -/
abbrev Cork := TychonoffCorkscrew.Space

/-- An interior node records the finite sequence of attachments leading to it. -/
inductive Node where
  | root
  | child (parent : Node) (n : ℕ) (c : {c : Cork // c ≠ .pos})

/-- The generation of an interior node. -/
def Node.depth : Node → ℕ
  | .root => 0
  | .child w _ _ => w.depth + 1

/-- Interior nodes together with the common boundary of the tree. -/
inductive Space where
  | node (w : Node)
  | pole (n : ℕ)

/-- Include the corkscrew labelled by `n` at node `w`. -/
def copy (w : Node) (n : ℕ) (c : Cork) : Space := by
  classical exact if h : c = .pos then .pole n else .node (.child w n ⟨c, h⟩)

@[simp] theorem copy_pos (w : Node) (n : ℕ) : copy w n .pos = .pole n := by simp [copy]

theorem copy_ne_pos (w : Node) (n : ℕ) {c : Cork} (h : c ≠ .pos) :
    copy w n c = .node (.child w n ⟨c, h⟩) := by simp [copy, h]

/-- The common free ultrafilter that controls convergence to the interior nodes. -/
abbrev F := hyperfilter ℕ

instance : TopologicalSpace Space where
  IsOpen A := (∀ w n, IsOpen (copy w n ⁻¹' A)) ∧
    ∀ w, Space.node w ∈ A → ∀ᶠ n in F, copy w n .neg ∈ A
  isOpen_univ := ⟨by simp, fun _ _ ↦ univ_mem⟩
  isOpen_inter A B h k :=
    ⟨fun w n ↦ (h.1 w n).inter (k.1 w n), fun w hw ↦ (h.2 w hw.1).and (k.2 w hw.2)⟩
  isOpen_sUnion A h := by
    constructor
    · intro w n
      rw [preimage_sUnion]
      exact isOpen_biUnion fun a ha ↦ (h a ha).1 w n
    · rintro w ⟨a, ha, hw⟩
      exact (h a ha).2 w hw |>.mono fun _ hn ↦ ⟨a, ha, hn⟩

/-- The tests for openness are continuity on each corkscrew and convergence at each node. -/
theorem isOpen_iff {A : Set Space} : IsOpen A ↔ (∀ w n, IsOpen (copy w n ⁻¹' A)) ∧
    ∀ w, Space.node w ∈ A → ∀ᶠ n in F, copy w n .neg ∈ A := Iff.rfl

@[fun_prop] theorem continuous_copy (w : Node) (n : ℕ) : Continuous (copy w n) :=
  continuous_def.mpr fun _ h ↦ h.1 w n

/-- Negative ends converge to their parent along the chosen ultrafilter. -/
theorem tendsto_neg (w : Node) : Tendsto (fun n ↦ copy w n .neg) F (𝓝 (.node w)) := by
  apply (nhds_basis_opens _).tendsto_right_iff.mpr
  rintro _ ⟨hw, h⟩
  exact (isOpen_iff.mp h).2 w hw

/-- All labels except any one of them form a large set. -/
theorem eventually_ne (n : ℕ) : ∀ᶠ k in F, k ≠ n :=
  hyperfilter_le_cofinite (finite_singleton n).compl_mem_cofinite

/-- Each attachment is injective, including at the positive end. -/
theorem copy_injective (w : Node) (n : ℕ) : Function.Injective (copy w n) := by
  intro c d he
  by_cases hc : c = .pos <;> by_cases hd : d = .pos
  · exact hc.trans hd.symm
  · simp [copy, hc, hd] at he
  · simp [copy, hc, hd] at he
  · simpa [copy, hc, hd] using he

/-- A point belongs to at most one labelled corkscrew attached at a fixed parent. -/
theorem disjoint_range_copy (w : Node) {i j : ℕ} (h : i ≠ j) :
    Disjoint (range (copy w i)) (range (copy w j)) := by
  rw [Set.disjoint_left]
  rintro a ⟨c, rfl⟩ ⟨d, he⟩
  by_cases hc : c = .pos <;> by_cases hd : d = .pos <;> simp_all [copy]

/-- Almost every labelled corkscrew at a given parent avoids a prescribed point. -/
theorem eventually_avoids (w : Node) (p : Space) : ∀ᶠ n in F, p ∉ range (copy w n) := by
  by_cases h : ∃ n, p ∈ range (copy w n)
  · obtain ⟨n, hn⟩ := h
    exact (eventually_ne n).mono fun k hk hpk ↦
      Set.disjoint_left.mp (disjoint_range_copy w hk) hpk hn
  · exact Eventually.of_forall (not_exists.mp h)

instance : T1Space Space := by
  constructor
  intro p
  rw [← isOpen_compl_iff]
  refine ⟨fun w n ↦ ?_, fun w _ ↦ (eventually_avoids w p).mono fun n h e ↦ h ⟨.neg, e⟩⟩
  exact ((finite_singleton p).preimage (copy_injective w n).injOn).isClosed.isOpen_compl

end TopologyByExample.UltrafilterCorkTree
