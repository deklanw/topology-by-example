/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Exhaustion ranks of binary relations on the natural numbers

At each successor stage we delete every number whose predecessors have all been
deleted. At a limit stage we take the union of all earlier deletions. The first
stage at which a well-order is exhausted is its order type.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.CondensedTopology

/-- A binary relation on the natural numbers, coded by its characteristic function. -/
abbrev RelCode := ℕ × ℕ → Bool

/-- A number has been deleted by stage `α` if all its predecessors had been deleted
by some earlier stage. -/
def Deleted (R : RelCode) (α : Ordinal.{0}) : ℕ → Prop :=
  wellFounded_lt.fix (C := fun _ : Ordinal.{0} ↦ ℕ → Prop)
    (fun α earlier n ↦ ∃ β, ∃ h : β < α, ∀ m, R (m, n) = true → earlier β h m) α

/-- The recursion equation for deletion. -/
theorem deleted_iff (R : RelCode) (α : Ordinal.{0}) (n : ℕ) :
    Deleted R α n ↔ ∃ β < α, ∀ m, R (m, n) = true → Deleted R β m := by
  unfold Deleted
  rw [WellFounded.fix_eq]
  exact ⟨fun ⟨β, h, H⟩ ↦ ⟨β, h, H⟩, fun ⟨β, h, H⟩ ↦ ⟨β, h, H⟩⟩

/-- Relations whose first stage of exhaustion belongs to `S`. -/
def rankSet (S : Set Ordinal.{0}) : Set RelCode :=
  {R | ∃ α ∈ S, (∀ n, Deleted R α n) ∧ ∀ β < α, ¬ ∀ n, Deleted R β n}

end TopologyByExample.OpenProblems.CondensedTopology
