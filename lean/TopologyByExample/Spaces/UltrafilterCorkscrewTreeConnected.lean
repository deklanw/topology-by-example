/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTree

/-!
# Connectedness after a puncture of the ultrafilter corkscrew tree

On almost all corkscrews at a fixed node, a puncture does not affect either end. Any real
function continuous on the punctured space must take equal values at those ends. Its value
at the node is therefore the ultrafilter limit of its values on the surviving poles.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace TopologyByExample.UltrafilterCorkTree

open Space

private theorem constant_on {K : Set Space} (hK : IsOpen K)
    (hnode : ∀ w, node w ∈ K → ∀ᶠ n in F, range (copy w n) ⊆ K)
    (hpole : ∀ n, pole n ∈ K → ∃ w, range (copy w n) ⊆ K)
    {g : Space → ℝ} (hg : ContinuousOn g K) {a b : Space} (ha : a ∈ K) (hb : b ∈ K) :
    g a = g b := by
  have hends (w : Node) (n : ℕ) (h : range (copy w n) ⊆ K) :
      g (copy w n .neg) = g (pole n) := by
    have c : Continuous (g ∘ copy w n) := continuousOn_univ.mp
      (hg.comp (continuous_copy w n).continuousOn (fun x _ ↦ h (mem_range_self x)))
    simpa using TychonoffCorkscrew.ideal_values_eq c
  have hlim (x : Space) (hx : x ∈ K) : Tendsto (fun n ↦ g (pole n)) F (𝓝 (g x)) := by
    have hw (w : Node) (hw : node w ∈ K) : Tendsto (fun n ↦ g (pole n)) F (𝓝 (g (node w))) :=
      ((hg.continuousAt (hK.mem_nhds hw)).tendsto.comp (tendsto_neg w)).congr'
        ((hnode w hw).mono (hends w))
    cases x with
    | node w => exact hw w hx
    | pole n =>
      obtain ⟨w, h⟩ := hpole n hx
      rw [← hends w n h, copy_ne_pos w n (show (.neg : Cork) ≠ .pos by intro e; cases e)]
      apply hw
      simpa only [copy_ne_pos w n (show (.neg : Cork) ≠ .pos by intro e; cases e)] using
        h (mem_range_self (.neg : Cork))
  exact tendsto_nhds_unique (hlim a ha) (hlim b hb)

instance : StronglyConnectedSpace Space where
  apply_eq_apply f a b :=
    constant_on isOpen_univ (fun _ _ ↦ Eventually.of_forall fun _ ↦ subset_univ _)
      (fun _ _ ↦ ⟨.root, subset_univ _⟩) f.continuous.continuousOn (mem_univ a) (mem_univ b)

instance : PreconnectedSpace Space := StronglyConnectedSpace.preconnectedSpace

/-- Every pole except the puncture itself still terminates a complete corkscrew. -/
private theorem exists_avoiding {n : ℕ} {p : Space} (h : pole n ≠ p) :
    ∃ w : Node, p ∉ range (copy w n) := by
  cases p with
  | pole j =>
    refine ⟨.root, ?_⟩
    rintro ⟨c, hc⟩
    by_cases he : c = .pos <;> simp_all [copy]
  | node a =>
    refine ⟨a, ?_⟩
    rintro ⟨c, hc⟩
    by_cases he : c = .pos
    · simp [copy, he] at hc
    · rw [copy_ne_pos _ _ he] at hc
      have hn := congrArg Node.depth (Space.node.inj hc)
      simp [Node.depth] at hn

/-- Every continuous real function on a puncture is constant. -/
instance puncture_strong (p : Space) : StronglyConnectedSpace ({p}ᶜ : Set Space) where
  apply_eq_apply f a b := by
    classical
    let g : Space → ℝ := fun x ↦ if hx : x ∈ ({p}ᶜ : Set Space) then f ⟨x, hx⟩ else 0
    have hg : ContinuousOn g ({p}ᶜ : Set Space) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert f.continuous using 1
      funext z
      exact dite_eq_left z.property
    have hnode (w : Node) (_ : node w ∈ ({p}ᶜ : Set Space)) :
        ∀ᶠ n in F, range (copy w n) ⊆ ({p}ᶜ : Set Space) := by
      filter_upwards [eventually_avoids w p] with n hn
      exact fun x hx he ↦ hn (mem_singleton_iff.mp he ▸ hx)
    have hpole (n : ℕ) (hn : pole n ∈ ({p}ᶜ : Set Space)) :
        ∃ w, range (copy w n) ⊆ ({p}ᶜ : Set Space) := by
      obtain ⟨w, h⟩ := exists_avoiding hn
      exact ⟨w, fun x hx he ↦ h (mem_singleton_iff.mp he ▸ hx)⟩
    simpa only [g, dite_eq_left a.property, dite_eq_left b.property] using
      constant_on isOpen_compl_singleton hnode hpole hg a.property b.property

/-- Deleting any point leaves a connected nondegenerate space. -/
theorem not_hasDispersionPoint : ¬ HasDispersionPoint Space := by
  intro hd
  obtain ⟨p, hp⟩ := hd.exists_point
  have : PreconnectedSpace ({p}ᶜ : Set Space) := StronglyConnectedSpace.preconnectedSpace
  have h := hp _ Subset.rfl (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
  cases p with
  | node w =>
    have he := h (x := pole 0) (y := pole 1) (by simp) (by simp)
    cases he
  | pole n =>
    have he := h (x := pole (n+1)) (y := pole (n+2)) (by simp) (by simp)
    simp at he

end TopologyByExample.UltrafilterCorkTree
