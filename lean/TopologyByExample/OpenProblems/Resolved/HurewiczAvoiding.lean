/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Definitions
public import TopologyByExample.OpenProblems.Resolved.SmallHitting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hereditarily Hurewicz sets of reals avoid sequences

Removing a sequence of points from a set of reals leaves a set that is covered, for each of the
points, by the complements of its closed neighbourhoods. The Hurewicz property bounds how close
the remaining points come to the removed ones.

This file was written by Claude Opus 5.6 (Anthropic's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.OpenProblems.Resolved.LaverSelections

open SelectionPrinciples

/-- A Hurewicz set disjoint from a sequence of points has positive radii such that each of its
points lies in only finitely many of the corresponding intervals. -/
theorem exists_radii {Y : Set ℝ} (hY : IsHurewiczSpace Y) {z : ℕ → ℝ} (hz : ∀ i, z i ∉ Y) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ ∀ x ∈ Y, ∀ᶠ i in atTop, ε i < |x - z i| := by
  classical
  let W (n m : ℕ) : Set Y := {x | ∀ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ m < |x.val - z j|}
  have hmono (n) {m m' : ℕ} (h : m ≤ m') : W n m ⊆ W n m' := fun x hx j hj ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans_lt (hx j hj)
  have hanti {n n' : ℕ} (h : n ≤ n') (m) : W n' m ⊆ W n m := fun x hx j hj ↦
    hx j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
  by_cases hall : ∀ n, ∃ m, W n m = univ
  · choose m hm using hall
    refine ⟨fun n ↦ (1 / 2) ^ m n, fun n ↦ by positivity,
      fun x hx ↦ Eventually.of_forall fun n ↦ ?_⟩
    have h1 : (⟨x, hx⟩ : Y) ∈ W n (m n) := by rw [hm]; trivial
    exact h1 n (Finset.mem_range.mpr n.lt_succ_self)
  push Not at hall
  obtain ⟨N, hN⟩ := hall
  have hN' (n m : ℕ) : W (N + n) m ≠ univ := fun h ↦
    hN m (eq_univ_of_univ_subset (h ▸ hanti (Nat.le_add_right N n) m))
  have hopen (n m : ℕ) : IsOpen (W n m) := by
    have : W n m = ⋂ j ∈ Finset.range (n + 1), {x : Y | (1 / 2 : ℝ) ^ m < |x.val - z j|} := by
      ext x
      simp [W]
    rw [this]
    exact isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (continuous_subtypeVal.sub continuous_const).abs
  have hcov (n : ℕ) (x : Y) : ∃ m, x ∈ W n m := by
    have h1 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ m < |x.val - z j| := by
      refine (eventually_all_finset _).mpr fun j _ ↦ ?_
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr fun h : x.val = z j ↦ hz j (h ▸ x.property))))
    exact h1.exists
  have hfin (n : ℕ) (F : Set (Set Y)) (hF : F.Finite) (hs : F ⊆ range (W n)) :
      ∃ m, ⋃₀ F ⊆ W n m := by
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a F _ _ ih =>
      obtain ⟨m, hm⟩ := ih fun b hb ↦ hs (mem_insert_of_mem _ hb)
      obtain ⟨m', rfl⟩ := hs (mem_insert _ _)
      refine ⟨max m m', ?_⟩
      rw [sUnion_insert]
      exact union_subset (hmono n (le_max_right _ _)) (hm.trans (hmono n (le_max_left _ _)))
  obtain ⟨F, hF, hg⟩ := hY (fun n ↦ range (W (N + n))) fun n ↦ by
    refine ⟨⟨⟨⟨_, mem_range_self 0⟩, fun x ↦ ?_, ?_⟩, ?_⟩, fun G hG hu ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hcov (N + n) x
      exact ⟨_, mem_range_self m, hm⟩
    · rintro ⟨m, hm⟩
      exact hN' n m hm
    · rintro _ ⟨m, rfl⟩
      exact hopen _ m
    · obtain ⟨m, hm⟩ := hfin (N + n) G G.finite_toSet hG
      exact hN' n m (eq_univ_of_univ_subset (hu ▸ hm))
  choose m hm using fun n ↦ hfin (N + n) (F n) (hF n).1 (hF n).2
  let V (n : ℕ) : Set Y := ⋃₀ F n
  have hex (i : ℕ) (D : Finset (Set Y)) : ∃ n, i ≤ n ∧ V n ∉ D := by
    by_contra! hc
    refine hg.2.infinite (((finite_Iio i).image V |>.union D.finite_toSet).subset ?_)
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < i
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr (hc n (not_lt.mp hn))
  choose c hc hc' using hex
  let S : ℕ → Finset (Set Y) := fun n ↦ Nat.rec ∅ (fun n D ↦ insert (V (c n D)) D) n
  let u (n : ℕ) : ℕ := c n (S n)
  have hS (n : ℕ) : S (n + 1) = insert (V (u n)) (S n) := rfl
  have hmem {i j : ℕ} (hij : i < j) : V (u i) ∈ S j := by
    induction j, hij using Nat.le_induction with
    | base => rw [hS]; exact Finset.mem_insert_self _ _
    | succ j _ ih => rw [hS]; exact Finset.mem_insert_of_mem ih
  have hinj : Function.Injective fun n ↦ V (u n) := by
    have key {i j : ℕ} (hij : i < j) : V (u i) ≠ V (u j) := fun he ↦
      hc' j (S j) (show V (u j) ∈ S j from he ▸ hmem hij)
    intro i j he
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (key hl he).elim
    · exact hl
    · exact (key hl he.symm).elim
  refine ⟨fun i ↦ (1 / 2) ^ m (u i), fun i ↦ by positivity, fun x hx ↦ ?_⟩
  have hf : {i | (⟨x, hx⟩ : Y) ∉ V (u i)}.Finite :=
    ((hg.2.finite_missing ⟨x, hx⟩).preimage hinj.injOn).subset fun i hi ↦
      ⟨mem_range_self (u i), hi⟩
  have hev : ∀ᶠ i in cofinite, i ∉ {i | (⟨x, hx⟩ : Y) ∉ V (u i)} := hf.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at hev
  filter_upwards [hev] with i hi
  exact hm (u i) (not_not.mp hi) i (Finset.mem_range.mpr (by
    have : i ≤ u i := hc i (S i)
    omega))

/-- A hereditarily Hurewicz set of reals avoids sequences. -/
theorem avoids_of_hurewicz {X : Set ℝ} (h : ∀ Y : Set ℝ, Y ⊆ X → IsHurewiczSpace Y) :
    Avoids X := by
  intro z
  obtain ⟨ε, hε, hY⟩ := exists_radii (h (X \ range z) sdiff_subset) (z := z)
    fun i hi ↦ hi.2 (mem_range_self i)
  have hex (i : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε i ∧
      ∀ j ∈ Finset.range (i + 1), z j = z i ∨ δ < |z j - z i| := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range (i + 1), z j = z i ∨ δ < |z j - z i| := by
      refine (eventually_all_finset _).mpr fun j _ ↦ ?_
      by_cases hj : z j = z i
      · exact Eventually.of_forall fun _ ↦ Or.inl hj
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hj)))).mono fun _ ↦ Or.inr
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε i :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hε i))
    obtain ⟨δ, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨δ, h5, h4.le, h3⟩
  choose δ hδ hδε hδz using hex
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  by_cases hxz : x ∈ range z
  · obtain ⟨j, rfl⟩ := hxz
    filter_upwards [eventually_ge_atTop j] with i hi
    exact hδz i j (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · filter_upwards [hY x ⟨hx, hxz⟩] with i hi
    exact Or.inr ((hδε i).trans_lt hi)

end TopologyByExample.OpenProblems.Resolved.LaverSelections
