/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Baire
import TopologyByExample.Axioms.CichonDiagram

/-!
# Reflection from Baire space to compact boxes

For Elekes and Pálfy's Question 14.5 it suffices to reflect one partition
of Baire space into two everywhere nonmeagre sets to a compact box, as in
§8 of *On various notions of universally Baire sets and reflection of
non-Baire property in Cantor sets*. A bad Polish test produces such a
partition in its domain. We first restrict to a suitable open set and then
to a dense Gδ copy of Baire space.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Resolved.CompactBaireTests

open CondensedTopology CardinalCharacteristics

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every nonempty open set meets the given set in a nonmeagre set. -/
def EverywhereNonmeagre (A : Set X) : Prop :=
  ∀ V : Set X, IsOpen V → V.Nonempty → ¬ IsMeagre (A ∩ V)

/-- A partition into two everywhere nonmeagre sets precludes the Baire property. -/
theorem not_baire_of_everywhere [Nonempty X] {A : Set X}
    (ha : EverywhereNonmeagre A) (hb : EverywhereNonmeagre Aᶜ) : ¬ BaireMeasurableSet A := by
  intro h
  obtain ⟨V, hv, he⟩ := h.residualEq_isOpen
  by_cases hn : V.Nonempty
  · apply hb V hv hn
    exact (eventuallyEqSet_iff.mp he).mono fun _ hx hy ↦ hy.1 (hx.mpr hy.2)
  · apply ha univ isOpen_univ univ_nonempty
    exact (eventuallyEqSet_iff.mp he).mono fun x hx hy ↦ hn ⟨x, hx.mp hy.1⟩

/-- The union of open sets on which the trace is meagre. -/
private def thin (A : Set X) : Set X :=
  ⋃ V ∈ {V : Set X | IsOpen V ∧ IsMeagre (A ∩ V)}, V

private theorem thin_open (A : Set X) : IsOpen (thin A) :=
  isOpen_biUnion fun _ h ↦ h.1

private theorem thin_meagre [SecondCountableTopology X] (A : Set X) : IsMeagre (A ∩ thin A) := by
  obtain ⟨T, hs, hc, he⟩ := isOpen_biUnion_countable
    {V : Set X | IsOpen V ∧ IsMeagre (A ∩ V)} id (fun V h ↦ h.1)
  unfold thin
  simp only [id_eq] at he
  rw [← he, inter_iUnion₂]
  exact isMeagre_biUnion hc fun _ h ↦ (hs h).2

/-- If the trace or its complement is locally meagre on a dense open set,
the whole set has the Baire property. -/
private theorem baire_of_dense_thin [SecondCountableTopology X] {A : Set X}
    (hd : Dense (thin A ∪ thin Aᶜ)) : BaireMeasurableSet A := by
  refine BaireMeasurableSet.iff_residualEq_isOpen.mpr ⟨thin Aᶜ, thin_open _, ?_⟩
  apply eventuallyEqSet_iff.mpr
  have hm := (thin_meagre A).union (thin_meagre Aᶜ)
  filter_upwards [residual_of_dense_open ((thin_open A).union (thin_open Aᶜ)) hd,
    show (A ∩ thin A ∪ Aᶜ ∩ thin Aᶜ)ᶜ ∈ residual X from hm] with x hx hy
  exact ⟨fun ha ↦ hx.resolve_left (fun h ↦ hy (.inl ⟨ha, h⟩)),
    fun h ↦ by_contra fun ha ↦ hy (.inr ⟨ha, h⟩)⟩

private theorem everywhere_on_open {U A : Set X} (hu : IsOpen U) (hs : U ⊆ (thin A)ᶜ) :
    EverywhereNonmeagre ((Subtype.val : U → X) ⁻¹' A) := by
  rintro V hv ⟨x, hx⟩ hm
  apply hs x.property
  refine mem_iUnion₂.mpr ⟨Subtype.val '' V, ⟨hu.isOpenMap_subtypeVal V hv, ?_⟩,
    mem_image_of_mem _ hx⟩
  refine hm.image_val.mono ?_
  rintro _ ⟨ha, y, hy, rfl⟩
  exact ⟨y, ⟨ha, hy⟩, rfl⟩

/-- Everywhere nonmeagreness passes to a dense Gδ subspace. -/
theorem EverywhereNonmeagre.preimage {A : Set X} (ha : EverywhereNonmeagre A)
    {e : Y → X} (he : IsEmbedding e) (hd : Dense (range e)) (hg : IsGδ (range e)) :
    EverywhereNonmeagre (e ⁻¹' A) := by
  intro V hv hn hm
  obtain ⟨W, hw, rfl⟩ := he.isInducing.isOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hn
  apply ha W hw ⟨e x, hx⟩
  refine ((he.isInducing.isMeagre_image hm).union (isMeagre_compl_of_dense_isGδ hd hg)).mono ?_
  intro y hy
  by_cases h : y ∈ range e
  · obtain ⟨z, rfl⟩ := h
    exact Or.inl ⟨z, ⟨hy.1, hy.2⟩, rfl⟩
  exact Or.inr h

/-- A failure of the Baire property on a Polish space can be localized to a
continuous test on Baire space with both traces everywhere nonmeagre. -/
theorem localize [PolishSpace X] {A : Set X} (h : ¬ BaireMeasurableSet A) :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ EverywhereNonmeagre (f ⁻¹' A) ∧
      EverywhereNonmeagre (f ⁻¹' A)ᶜ := by
  have hd : ¬ Dense (thin A ∪ thin Aᶜ) := fun h' ↦ h (baire_of_dense_thin h')
  rw [dense_iff_inter_open] at hd
  push Not at hd
  obtain ⟨U, hu, hn, he⟩ := hd
  have ha : EverywhereNonmeagre ((Subtype.val : U → X) ⁻¹' A) :=
    everywhere_on_open hu fun x hx ht ↦ eq_empty_iff_forall_notMem.mp he x ⟨hx, Or.inl ht⟩
  have hb : EverywhereNonmeagre ((Subtype.val : U → X) ⁻¹' A)ᶜ :=
    everywhere_on_open (A := Aᶜ) hu fun x hx ht ↦
      eq_empty_iff_forall_notMem.mp he x ⟨hx, Or.inr ht⟩
  have hno : ¬ HasIsolatedPoint U := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, ey⟩ := nonempty_of_not_isMeagre (ha _ hx (singleton_nonempty x))
    obtain ⟨z, hz, ez⟩ := nonempty_of_not_isMeagre (hb _ hx (singleton_nonempty x))
    have hyz := (mem_singleton_iff.mp ey).trans (mem_singleton_iff.mp ez).symm
    exact hz (hyz ▸ hy)
  have : Nonempty U := hn.to_subtype
  have : PolishSpace U := hu.isGδ.polishSpace
  obtain ⟨e, hem, hde, hge⟩ := exists_isEmbedding_baire_dense_gdelta hno
  exact ⟨Subtype.val ∘ e, continuous_subtypeVal.comp hem.continuous,
    ha.preimage hem hde hge, hb.preimage hem hde hge⟩

/-- The exact question reduces to a partition of Baire space into two
everywhere nonmeagre sets passing all compact Hausdorff tests. -/
theorem polish_iff :
    CompactHausdorffBaireNotPolishBaire ↔ ∃ A : Set (ℕ → ℕ),
      EverywhereNonmeagre A ∧ EverywhereNonmeagre Aᶜ ∧ IsCompactHausdorffUniversallyBaire A := by
  constructor
  · rintro ⟨X, t, p, A, ha, hn⟩
    unfold IsPolishUniversallyBaire BairePreimagesFrom at hn
    push Not at hn
    obtain ⟨Y, s, q, g, hg, hb⟩ := hn
    obtain ⟨f, hf, h1, h2⟩ := localize hb
    exact ⟨_, h1, h2, fun Z _ _ _ k hk ↦ ha Z (g ∘ f ∘ k) (hg.comp (hf.comp hk))⟩
  · rintro ⟨A, h1, h2, ha⟩
    exact ⟨ℕ → ℕ, inferInstance, inferInstance, A, ha,
      fun h ↦ not_baire_of_everywhere h1 h2 (h (ℕ → ℕ) id continuous_id)⟩

/-- The simultaneous reflection hypothesis for the two parts of a partition,
restricted to coordinatewise bounded boxes in Baire space. -/
def BoxReflection : Prop :=
  ∀ A : Set (ℕ → ℕ), EverywhereNonmeagre A → EverywhereNonmeagre Aᶜ →
    ∃ b : ℕ → ℕ, EverywhereNonmeagre ((Subtype.val : Iic b → ℕ → ℕ) ⁻¹' A) ∧
      EverywhereNonmeagre ((Subtype.val : Iic b → ℕ → ℕ) ⁻¹' A)ᶜ

/-- Simultaneous reflection to boxes excludes the witness sought in TBE-OP-11795. -/
theorem not_polish_of_boxReflection (h : BoxReflection) :
    ¬ CompactHausdorffBaireNotPolishBaire := by
  intro hp
  obtain ⟨A, h1, h2, ha⟩ := polish_iff.mp hp
  obtain ⟨b, hb, hc⟩ := h A h1 h2
  have hk : IsCompact (Iic b) := isCompact_pi_infinite fun n ↦ (finite_Iic (b n)).isCompact
  have : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp hk
  have : Nonempty (Iic b) := ⟨⟨b, mem_Iic.mpr le_rfl⟩⟩
  exact not_baire_of_everywhere hb hc (ha (Iic b) Subtype.val continuous_subtypeVal)

end TopologyByExample.OpenProblems.Resolved.CompactBaireTests
