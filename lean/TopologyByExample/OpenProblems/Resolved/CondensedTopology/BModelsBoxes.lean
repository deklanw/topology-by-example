/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.Forcing.SouslinFree.Countable.Preserved
public import TopologyByExample.Forcing.Principles.Sentences

/-!
# Box reflection as a statement about countable rows

An injection assigns each finite string a natural number. A point marks the codes of
all of its prefixes. Meeting each set in a countable list of dense open sets in a
basic neighbourhood amounts to meeting each set in a sequence of sets of numbers,
each meeting every row of a certain relation. This form of the test can be preserved
by proper iterations.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel TreePoset CaptureFormula FormulaMeta

open RowHitting (MeetsAll)

/-- Finite strings of natural numbers. -/
abbrev strings : ZFSet.{u} := finSeqs ZFSet.omega

theorem strings_mem {V : Set ZFSet.{u}} [TransitiveModel V] : strings ∈ V :=
  finSeqs_mem_of_mem omega_mem

/-- The string obeys the running maximum bound of m at all positions where m is defined. -/
def Fits (m t : ZFSet.{u}) : Prop :=
  ∀ i ∈ ZFSet.omega, ∀ a ∈ ZFSet.omega, ZFSet.pair i a ∈ t →
    ∀ z ∈ ZFSet.omega, ZFSet.pair i z ∈ m →
      ∃ j ∈ ZFSet.omega, j ⊆ i ∧ ∃ b ∈ ZFSet.omega, ZFSet.pair j b ∈ m ∧ a ⊆ b

/-- A string has its code among the marks of B. -/
def Marks (c B t : ZFSet.{u}) : Prop :=
  ∃ i ∈ ZFSet.omega, ZFSet.pair t i ∈ c ∧ i ∈ B

/-- The marked strings form a chain closed under initial segments. -/
def Coherent (c B : ZFSet.{u}) : Prop :=
  ∀ t ∈ strings, Marks c B t → ∀ u ∈ strings,
    (Marks c B u → t ⊆ u ∨ u ⊆ t) ∧ (u ⊆ t → Marks c B u)

/-- A code in row p describes some allowed extension of the base s. For an allowed
p above s we require it to extend p as well. -/
def Row (c m s p i : ZFSet.{u}) : Prop :=
  ∃ t ∈ strings, ZFSet.pair t i ∈ c ∧ s ⊆ t ∧ Fits m t ∧ (s ⊆ p → Fits m p → p ⊆ t)

/-- Each set in D contains codes for a dense family of cylinders above s in the box. -/
def Tests (c m s D : ZFSet.{u}) : Prop :=
  ∀ n ∈ ZFSet.omega, ∀ p ∈ strings, ∃ i ∈ ZFSet.omega, Row c m s p i ∧ ZFSet.pair n i ∈ D

/-- F catches each sequence of dense families in each basic neighbourhood. -/
def Catches (V : Set ZFSet.{u}) (c m F : ZFSet.{u}) : Prop :=
  ∀ s ∈ strings, Fits m s → ∀ D ∈ V, Tests c m s D → ∃ B ∈ F, MeetsAll ZFSet.omega D B

/-- A family of branches meeting every countable sequence of dense sets in every cylinder. -/
def Large (V : Set ZFSet.{u}) [TransitiveModel V] (c F : ZFSet.{u}) : Prop :=
  F ⊆ powersetIn V ZFSet.omega ∧ (∀ B ∈ F, Coherent c B) ∧ Catches V c ∅ F

/-- Two families as above simultaneously reflect to a box. -/
def ReflectionIn (V : Set ZFSet.{u}) [TransitiveModel V] : Prop :=
  ∃ c ∈ V, IsInjection strings ZFSet.omega c ∧ ∀ F ∈ V, ∀ G ∈ V, Large V c F → Large V c G →
    ∃ m ∈ omegaFunsIn V, Catches V c m F ∧ Catches V c m G

@[zf_term] theorem term_strings : Term.{u} fun _ _ _ ↦ strings := by
  refine ⟨fun _ _ _ _ ↦ strings_mem, .eq_value (F := fun _ _ ↦ strings)
    (fun _ _ ↦ strings_mem) ?_⟩
  have h : Uniform.{u} fun _ _ ρ ↦ ∃ n ∈ ZFSet.omega, ZFSet.IsFunc n ZFSet.omega (ρ 0) := by
    uform_auto
  exact h.of_iff fun _ _ _ _ ↦ mem_finSeqs.symm

@[zf_formula] theorem u_fits : Uniform.{u} fun _ _ ρ ↦ Fits (ρ 0) (ρ 1) := by
  unfold Fits
  uform_auto

@[zf_formula] theorem u_large : Uniform.{u} fun V _ ρ ↦ Large V (ρ 0) (ρ 1) := by
  unfold Large Coherent Marks Catches Tests Row MeetsAll
  uform_auto

@[zf_formula] theorem u_catches : Uniform.{u} fun V _ ρ ↦ Catches V (ρ 0) (ρ 1) (ρ 2) := by
  unfold Catches Tests Row MeetsAll
  uform_auto

theorem ReflectionIn.exists_sentence : HasSentence ReflectionIn.{u} :=
  HasSentence.of_uniform (by unfold ReflectionIn; uform_auto)

variable {V : Set ZFSet.{u}} [TransitiveModel V] {c s p m D F : ZFSet.{u}}

theorem fits_empty (s : ZFSet.{u}) : Fits ∅ s :=
  fun _ _ _ _ _ _ _ h ↦ (ZFSet.notMem_empty _ h).elim

/-- The rows whose preservation retains the Baire category test. -/
def rows (c m s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (Row c m s) strings ZFSet.omega

theorem rows_mem (hc : c ∈ V) (hm : m ∈ V) (hs : s ∈ V) : rows c m s ∈ V := by
  have hw : ZFSet.omega.{u} ∈ V := omega_mem
  have hj : strings.{u} ∈ V := strings_mem
  refine pairSep_mem ?_ hj hw
  unfold Row Fits
  zfdef

theorem rows_nonempty (hi : IsInjection strings ZFSet.omega c) (hs : s ∈ strings)
    (hfit : Fits m s) : IndexedRows.NonemptyRows ZFSet.omega strings (rows c m s) := by
  constructor
  · intro z hz
    obtain ⟨p, hp, i, hi, rfl, -⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hp, hi⟩
  intro p hp
  obtain ⟨t, ht, hst, hft, hpt⟩ : ∃ t ∈ strings, s ⊆ t ∧ Fits m t ∧
      (s ⊆ p → Fits m p → p ⊆ t) := by
    by_cases h : s ⊆ p ∧ Fits m p
    · exact ⟨p, hp, h.1, h.2, fun _ _ _ h ↦ h⟩
    exact ⟨s, hs, fun _ h ↦ h, hfit, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  have ha := apply_mem_codomain hi.1 ht
  exact ⟨_, ha, pair_mem_pairSep.mpr ⟨hp, ha, t, ht,
    pair_apply_mem (isFunction_of_isFunc hi.1) ((dom_eq_of_isFunc hi.1).symm ▸ ht), hst, hft, hpt⟩⟩

theorem tests_iff : Tests c m s D ↔ IndexedRows.Sequence ZFSet.omega strings (rows c m s) D := by
  unfold Tests IndexedRows.Sequence rows
  simp only [pair_mem_pairSep]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ hp ↦ exists_congr fun _ ↦
    and_congr_right fun hi ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ⟨hp, hi, h⟩, fun h ↦ h.2.2⟩

omit [TransitiveModel V] in
theorem catches_iff : Catches V c m F ↔ ∀ s ∈ strings, Fits m s →
    IndexedRows.CatchesRows V ZFSet.omega strings (rows c m s) F := by
  unfold Catches IndexedRows.CatchesRows
  simp only [tests_iff]

end TopologyByExample.Forcing.CompactBaireBoxes
