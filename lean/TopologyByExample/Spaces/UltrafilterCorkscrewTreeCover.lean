/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.UltrafilterCorkscrewTree
public import TopologyByExample.Crosswalk.AssertDecl
public import TopologyByExample.Theorems.CountablyMetacompactProducts

/-!
# Countable metacompactness of the ultrafilter corkscrew tree

For a fixed label the corkscrews at all nodes share a single positive end. Their union is a
closed continuous image of their topological sum. Together with the root these unions form
a countable closed cover of the tree.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

/-- The range of a continuous closed map from a countably metacompact space is
countably metacompact. -/
theorem countablyMetacompactSpace_range_of_closedMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CountablyMetacompactSpace X]
    {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f) :
    CountablyMetacompactSpace (range f) := by
  let g := rangeFactorization f
  have hg : Continuous g := hf.subtype_mk _
  apply countablyMetacompactSpace_of_open_envelopes
  intro F hFc hFm hF
  have hnull : (⋂ n, g ⁻¹' F n) = ∅ := by rw [← preimage_iInter, hF, preimage_empty]
  obtain ⟨G, hGo, hFG, hG⟩ := exists_open_supersets_of_countablyMetacompactSpace
    (fun n ↦ g ⁻¹' F n) (fun n ↦ (hFc n).preimage hg)
    (fun _ _ h ↦ preimage_mono (hFm h)) hnull
  refine ⟨fun n ↦ ((↑) : range f → Y) ⁻¹' (f '' (G n)ᶜ)ᶜ,
    fun n ↦ (hc _ (hGo n).isClosed_compl).isOpen_compl.preimage continuous_subtypeVal, ?_, ?_⟩
  · rintro n y hy ⟨x, hx, he⟩
    exact hx (hFG n (show g x ∈ F n from (Subtype.ext he : g x = y).symm ▸ hy))
  · apply eq_empty_of_forall_notMem
    rintro ⟨_, x, rfl⟩ hx
    apply eq_empty_iff_forall_notMem.mp hG x
    exact mem_iInter.mpr fun n ↦ by_contra fun hn ↦ mem_iInter.mp hx n ⟨x, hn, rfl⟩

namespace UltrafilterCorkTree

/-- The corkscrews of a single label, with their positive ends identified. -/
def labelMap (n : ℕ) : (Σ _ : Node, Cork) → Space := fun z ↦ copy z.1 n z.2

private theorem label_eq_of_copy_eq {u v : Node} {i j : ℕ} {c d : Cork}
    (h : copy u i c = copy v j d) : i = j := by
  by_cases hc : c = .pos <;> by_cases hd : d = .pos <;> simp_all [copy]

private theorem eq_of_copy_eq_ne_pos {u v : Node} {n : ℕ} {c d : Cork} (hd : d ≠ .pos)
    (h : copy u n c = copy v n d) : u = v ∧ c = d := by
  by_cases hc : c = .pos <;> simp_all [copy]

/-- The labelled sum maps closed sets to closed subsets of the entire tree. -/
theorem isClosedMap_labelMap (n : ℕ) : IsClosedMap (labelMap n) := by
  intro A hA
  rw [← isOpen_compl_iff, isOpen_iff]
  constructor
  · intro w k
    rw [preimage_compl, isOpen_compl_iff]
    by_cases h : k = n
    · subst k
      let S := copy w n ⁻¹' (labelMap n '' A)
      let T := (fun c : Cork ↦ (⟨w, c⟩ : Σ _ : Node, Cork)) ⁻¹' A
      have hT : IsClosed T := hA.preimage continuous_sigmaMk
      have hTS : T ⊆ S := fun _ h ↦ ⟨_, h, rfl⟩
      have hfin : (S \ T).Finite := (finite_singleton .pos).subset (by
        rintro c ⟨⟨⟨v,d⟩, hd, he⟩, hc⟩
        by_contra hpos
        obtain ⟨rfl, rfl⟩ := eq_of_copy_eq_ne_pos hpos he
        exact hc hd)
      simpa only [union_sdiff_cancel hTS] using hT.union hfin.isClosed
    · have he : copy w k ⁻¹' (labelMap n '' A) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro c ⟨⟨v,d⟩, _, he⟩
        exact h (label_eq_of_copy_eq he).symm
      rw [he]
      exact isClosed_empty
  · intro w _
    filter_upwards [eventually_ne n] with k hk
    rintro ⟨⟨v,d⟩, _, he⟩
    exact hk (label_eq_of_copy_eq he).symm

/-- The root and the unions sharing each labelled end form a countable closed cover. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let C : ℕ → Set Space
    | 0 => {.node .root}
    | n + 1 => range (labelMap n)
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · intro k
    cases k with
    | zero => exact isClosed_singleton
    | succ n => exact (isClosedMap_labelMap n).isClosed_range
  · apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    cases x with
    | pole n => exact ⟨n+1, ⟨⟨.root, .pos⟩, copy_pos _ _⟩⟩
    | node w =>
      cases w with
      | root => exact ⟨0, rfl⟩
      | child w n c => exact ⟨n+1, ⟨⟨w, c.val⟩, copy_ne_pos w n c.property⟩⟩
  · intro k
    cases k with
    | zero =>
      have : CompactSpace ({.node .root} : Set Space) :=
        isCompact_iff_compactSpace.mp isCompact_singleton
      exact inferInstanceAs (CountablyMetacompactSpace ({.node .root} : Set Space))
    | succ n =>
      let _ : CountablyMetacompactSpace (Σ _ : Node, Cork) :=
        countablyMetacompactSpace_sigma fun _ ↦ TychonoffCorkscrew.countablyMetacompactSpace
      exact countablyMetacompactSpace_range_of_closedMap
        (continuous_sigma fun w ↦ continuous_copy w n) (isClosedMap_labelMap n)


assert_standard_axioms countablyMetacompactSpace

end UltrafilterCorkTree
end TopologyByExample
