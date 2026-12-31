/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.Forcing.Combinatorics.Axioms
public import TopologyByExample.OpenProblems.Resolved.CohenCompacta.Statement

/-!
# Short traces and simultaneous splitting inside a transitive model

The first condition gives a large set of branches through a tree of width
at most ℵ₁. The second says that each set of integers has a countable support
outside which a new row splits every infinite finite-coordinate trace.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.Sn

open TransitiveModel SmallSplitting

/-- A level of the chosen set satisfying two finite lists of bit requirements. -/
def Pattern (S G e o A B n : ZFSet.{u}) : Prop :=
  n ∈ S ∧ (∀ j ∈ A, Paint G j n e) ∧ ∀ j ∈ B, Paint G j n o

/-- A pattern seen at arbitrarily large levels. -/
def Unbounded (w S G e o A B : ZFSet.{u}) : Prop :=
  ∀ m ∈ w, ∃ n ∈ w, m ∈ n ∧ Pattern S G e o A B n

/-- Both possible refinements of an unbounded pattern are unbounded. -/
def SplitAt (w S G e o A B i : ZFSet.{u}) : Prop :=
  Unbounded w S G e o A B → ∀ m ∈ w,
    (∃ n ∈ w, m ∈ n ∧ Pattern S G e o A B n ∧ Paint G i n e) ∧
    (∃ n ∈ w, m ∈ n ∧ Pattern S G e o A B n ∧ Paint G i n o)

/-- Every set of integers has a countable exceptional set of rows. -/
def Splitting (N : Set ZFSet.{u}) (κ V w G e o : ZFSet.{u}) : Prop :=
  ∀ S ∈ V, ∃ J ∈ N, HasInjectionIn N J w ∧
    ∀ A ∈ N, ∀ B ∈ N, A ⊆ κ → B ⊆ κ → FiniteAt N w A → FiniteAt N w B →
      ∀ i ∈ κ, i ∉ J → i ∉ A → i ∉ B → SplitAt w S G e o A B i

/-- A family of subsets with at most ℵ₁ distinct traces at each level. -/
def ShortTraces (N : Set ZFSet.{u}) (O V : ZFSet.{u}) : Prop :=
  ∃ U ∈ N, HasInjectionIn N V U ∧ (∀ x ∈ U, x ⊆ O) ∧
    ∀ δ ∈ O, ∃ L ∈ N, HasInjectionIn N L O ∧ ∀ x ∈ U, ∃ y ∈ L, ∀ d ∈ δ, d ∈ x ↔ d ∈ y

/-- Joint statement with the four cardinal parameters supplied explicitly. -/
def Statement (N : Set ZFSet.{u}) (κ O V w : ZFSet.{u}) : Prop :=
  HasInjectionIn N V κ ∧ ShortTraces N O V ∧
    ∃ e ∈ N, e = ∅ ∧ ∃ o ∈ N, ∃ G ∈ N,
      (∀ i ∈ κ, ∀ n ∈ w, Paint G i n e ↔ ¬ Paint G i n o) ∧ Splitting N κ V w G e o

/-- The joint hypothesis in a transitive model. -/
def Hypothesis (N : Set ZFSet.{u}) [TransitiveModel N] : Prop :=
  PowerAleph1EqContinuumIn N ∧
    Statement N (aleph2In N) (aleph1In N) (powersetIn N ZFSet.omega) ZFSet.omega

end TopologyByExample.Forcing.Sn
