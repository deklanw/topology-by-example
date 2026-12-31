/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.Double

/-!
# Obstructing predicted global sections

On a chart where a locally constant function on the overlap fails to extend,
two possible choices of the next coordinate cannot both allow a predicted
section to extend. This gives an obstruction to triviality by transfinite recursion.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Filter Set Topology

namespace TopologyByExample.OpenProblems.CondensedTopology.DoubleCover

variable {X I : Type} [TopologicalSpace X]

/-- Local constancy is preserved by taking binary sums. -/
theorem Local.xor {f g : X → Bool} {s : Set X} (hf : Local s f) (hg : Local s g) :
    Local s (fun x ↦ f x ^^ g x) := by
  intro x hx
  filter_upwards [hf x hx, hg x hx] with y hy hy'
  exact congrArg₂ Bool.xor hy hy'

/-- Perturbing a coordinate by a locally constant label leaves its transitions continuous. -/
theorem Match.xor {f g k : X → Bool} {x : X} (h : Match f g x)
    (hk : ∀ᶠ y in 𝓝 x, k y = k x) : Match (fun y ↦ k y ^^ f y) g x := by
  filter_upwards [h, hk] with y hy hy'
  simpa only [Bool.xor_assoc] using congrArg₂ Bool.xor hy' hy

/-- A label assignment on the old part of a chart that cannot arise from any
locally constant assignment on the whole chart. -/
def Obstruction (u s : Set X) : Prop :=
  ∃ b, Local s b ∧ ∀ t, Local u t → ¬ EqOn t b s

/-- Of two identifications of the new chart, at least one blocks every continuation
of the prescribed partial assignment. -/
theorem Obstruction.block {u s : Set X} (h : Obstruction u s) (a g : X → Bool) :
    ∃ c, Local s c ∧
      ∀ f, EqOn f g s → ¬ Local u (fun x ↦ f x ^^ (c x ^^ a x)) := by
  obtain ⟨b, hb, hn⟩ := h
  by_cases hf : ∃ f, EqOn f g s ∧ Local u (fun x ↦ f x ^^ a x)
  · obtain ⟨f, hfg, hf⟩ := hf
    refine ⟨b, hb, fun k hkg hk ↦ hn _ (hf.xor hk) ?_⟩
    intro x hx
    change ((f x ^^ a x) ^^ (k x ^^ (b x ^^ a x))) = b x
    rw [hfg hx, hkg hx]
    cases g x <;> cases a x <;> cases b x <;> decide
  · refine ⟨fun _ ↦ false, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl, ?_⟩
    intro f hfg hl
    exact hf ⟨f, hfg, by simpa only [Bool.false_xor] using hl⟩

/-- Any family of compatible binary charts on open sets admits a section over its
intersection with this set. -/
def Splits (u : Set X) : Prop :=
  ∀ {J : Type} (V : J → Set X) (d : J → X → Bool), (∀ j, IsOpen (V j)) →
    Atlas V d → ∃ f, SectionOn V d u f

variable [LinearOrder I] [WellFoundedLT I]

/-- Transfinite choice for conditions on a label and the family of all previous labels. -/
theorem chooseStages {C : Type} [Nonempty C]
    (P : ∀ i : I, (Iio i → C) → C → Prop)
    (step : ∀ i a, (∀ j : Iio i, P j.val (fun k ↦ a ⟨k.val, k.property.trans j.property⟩)
      (a j)) → ∃ c, P i a c) :
    ∃ d : I → C, ∀ i, P i (fun j ↦ d j.val) (d i) := by
  classical
  let F (i : I) (rec : ∀ j, j < i → C) :=
    Classical.epsilon (P i (fun j ↦ rec j.val j.property))
  let d : I → C := wellFounded_lt.fix F
  refine ⟨d, fun i ↦ ?_⟩
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    have he : d i = F i (fun j _ ↦ d j) := WellFounded.fix_eq _ _ _
    rw [he]
    exact Classical.epsilon_spec (step i _ (fun j ↦ ih _ j.property))

/-- The part of a chart already covered at the given stage. -/
def overlap (U : I → Set X) (i : I) : Set X :=
  {x | x ∈ U i ∧ ∃ j < i, x ∈ U j}

/-- A diamond sequence predicting labels on obstructed overlaps gives a nontrivial
double cover. -/
theorem not_trivial_of_prediction (U : I → Set X) (hu : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hs : ∀ i, Splits (U i)) (g : I → X → Bool)
    (hg : ∀ f : X → Bool, ∃ i, Obstruction (U i) (overlap U i) ∧
      EqOn f (g i) (overlap U i)) : ¬ AllDoubleCoversTrivial X := by
  let P (i : I) (a : Iio i → X → Bool) (c : X → Bool) : Prop :=
    SectionOn (fun j : Iio i ↦ U j.val) a (U i) c ∧
    (Obstruction (U i) (overlap U i) →
      ∀ f, EqOn f (g i) (overlap U i) → ¬ Local (U i) (fun x ↦ f x ^^ c x))
  have step (i : I) (a : Iio i → X → Bool)
      (ha : ∀ j : Iio i, P j.val (fun k ↦ a ⟨k.val, k.property.trans j.property⟩) (a j)) :
      ∃ c, P i a c := by
    have hd : Atlas (fun j : Iio i ↦ U j.val) a := by
      intro j k x hj hk
      rcases lt_trichotomy j.val k.val with h|h|h
      · exact ((ha k).1 ⟨j.val, h⟩ x hj hk).symm
      · obtain rfl : j = k := Subtype.ext h
        exact Eventually.of_forall fun y ↦ by simp
      · exact (ha j).1 ⟨k.val, h⟩ x hk hj
    obtain ⟨t, ht⟩ := hs i (fun j : Iio i ↦ U j.val) a (fun j ↦ hu j.val) hd
    by_cases h : Obstruction (U i) (overlap U i)
    · obtain ⟨b, hb, hn⟩ := h.block t (g i)
      exact ⟨fun x ↦ b x ^^ t x, fun j x hj hi ↦
        (ht j x hj hi).xor (k := b) (hb x ⟨hi, j.val, j.property, hj⟩), fun _ ↦ hn⟩
    · exact ⟨t, ht, fun h' ↦ (h h').elim⟩
  obtain ⟨d, hd⟩ := chooseStages P step
  have hat : Atlas U d := by
    intro i j x hi hj
    rcases lt_trichotomy i j with h|rfl|h
    · exact ((hd j).1 ⟨i, h⟩ x hi hj).symm
    · exact Eventually.of_forall fun y ↦ by simp
    · exact (hd i).1 ⟨j, h⟩ x hj hi
  intro h
  obtain ⟨f, hf⟩ := section_of_trivial h hu hc hat
  obtain ⟨i, hi, he⟩ := hg f
  exact (hd i).2 hi f he fun x hx ↦ hf i x hx trivial

end TopologyByExample.OpenProblems.CondensedTopology.DoubleCover
