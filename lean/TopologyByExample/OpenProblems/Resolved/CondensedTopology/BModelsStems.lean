/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.BModelsBoxes
public import TopologyByExample.Forcing.Miller.Fusion
public import TopologyByExample.Forcing.Miller.Real

/-!
# Bounding a prefix by a Miller stem

Bounds are running maxima. Thus a single sufficiently large new child of a
stem covers every previously unrestricted coordinate of a prescribed prefix.
Conversely, a marked prefix long enough to cover the whole stem determines
whether the full branch obeys its bounds.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.Forcing.CompactBaireBoxes

open TransitiveModel

variable {m m' s t u c B n : ZFSet.{u}}

theorem Fits.prefix (h : Fits m t) (hs : s ⊆ t) : Fits m s :=
  fun i hi a ha hp ↦ h i hi a ha (hs hp)

/-- Shortening the bound to a stem loses no satisfied requirement. -/
theorem Fits.stem (h : Fits m' t) (hm : m ∈ strings) (hf : IsFunction m') (hs : m ⊆ m') :
    Fits m t := by
  intro i hi a ha hia z hz hiz
  obtain ⟨j, hj, hji, b, hb, hjb, hab⟩ := h i hi a ha hia z hz (hs hiz)
  have hdi : i ∈ dom m := mem_dom.mpr ⟨_, hiz⟩
  have hdj : j ∈ dom m := by
    rcases (isOrdinal_omega.mem hj).mem_trichotomous (isOrdinal_omega.mem hi) with h | rfl | h
    · exact (isOrdinal_omega.mem (finSeqs_dom_mem_omega hm)).isTransitive _ hdi h
    · exact hdi
    exact (ZFSet.mem_irrefl _ (hji h)).elim
  obtain ⟨w, hw⟩ := mem_dom.mp hdj
  exact ⟨j, hj, hji, b, hb, (hf.2 _ _ _ hjb (hs hw)).symm ▸ hw, hab⟩

/-- Appending one zero to a prefix keeps all bounds. -/
theorem Fits.snoc_zero (h : Fits m t) : Fits m (snoc t ∅) := by
  intro i hi a ha hia z hz hiz
  rcases mem_snoc.mp hia with he | hp
  · exact ⟨i, hi, fun _ h ↦ h, z, hz, hiz,
      (ZFSet.pair_inj.mp he).2.symm ▸ ZFSet.empty_subset z⟩
  exact h i hi a ha hp z hz hiz

/-- Pad a prefix with zeros until it extends at least to a prescribed length. -/
theorem Fits.pad (h : Fits m t) (ht : t ∈ strings) (hn : n ∈ ZFSet.omega) :
    ∃ u ∈ strings, t ⊆ u ∧ Fits m u ∧ n ⊆ dom u := by
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hn
  induction j with
  | zero => exact ⟨t, ht, fun _ h ↦ h, h, ZFSet.empty_subset _⟩
  | succ j ih =>
    obtain ⟨u, hu, htu, hf, hd⟩ := ih (zfNat_mem_omega j)
    refine ⟨_, snoc_mem_finSeqs hu ZFSet.omega_zero,
      fun _ hz ↦ subset_snoc _ _ (htu hz), hf.snoc_zero, ?_⟩
    rw [dom_snoc hu ZFSet.omega_zero]
    obtain ⟨i, he⟩ := mem_omega_iff.mp (finSeqs_dom_mem_omega hu)
    rw [he] at hd ⊢
    exact zfNat_subset_iff.mpr (Nat.succ_le_succ (zfNat_subset_iff.mp hd))

/-- One sufficiently large new coordinate covers all the remaining positions of t. -/
theorem Fits.child (h : Fits m t) (hm : m ∈ strings) {l : ZFSet.{u}} (hl : l ∈ ZFSet.omega)
    (hb : MillerBounded l t) (hs : snoc m l ⊆ m') : Fits m' t := by
  intro i hi a ha hia z hz hiz
  by_cases hd : i ∈ dom m
  · obtain ⟨w, hw⟩ := mem_dom.mp hd
    obtain ⟨j, hj, hji, b, hb, hp, hab⟩ := h i hi a ha hia w
      (ZFSet.pair_mem_prod.mp ((finSeqs_isFunc_dom hm).1 hw)).2 hw
    exact ⟨j, hj, hji, b, hb, hs (subset_snoc _ _ hp), hab⟩
  have hdm := finSeqs_dom_mem_omega hm
  have hdi : dom m ⊆ i := by
    rcases (isOrdinal_omega.mem hi).mem_trichotomous (isOrdinal_omega.mem hdm) with h | h | h
    · exact (hd h).elim
    · exact h ▸ fun _ h ↦ h
    exact (isOrdinal_omega.mem hi).isTransitive _ h
  obtain ⟨_, _, b, hb, he⟩ := hb _ hia
  have hal : a ∈ l := (ZFSet.pair_inj.mp he).2.symm ▸ hb
  exact ⟨_, hdm, hdi, l, hl, hs (mem_snoc.mpr (.inl rfl)),
    (isOrdinal_omega.mem hl).isTransitive _ hal⟩

/-- Extending a candidate beyond the last coordinate of the bound does not matter. -/
theorem Fits.long (h : Fits m t) (hu : u ∈ strings)
    (hd : dom m ⊆ dom t) (hs : t ⊆ u) : Fits m u := by
  intro i hi a ha hia z hz hiz
  obtain ⟨b, hb⟩ := mem_dom.mp (hd (mem_dom.mpr ⟨_, hiz⟩))
  exact h i hi a ha (((finSeqs_isFunction hu).2 _ _ _ hia (hs hb)).symm ▸ hb) z hz hiz

/-- Every marked prefix respects the bounds of the stem. -/
def Good (c B m : ZFSet.{u}) : Prop :=
  ∀ t ∈ strings, Marks c B t → Fits m t

theorem Good.stem (h : Good c B m') (hm : m ∈ strings) (hn : m' ∈ strings)
    (hs : m ⊆ m') : Good c B m :=
  fun t ht hmark ↦ (h t ht hmark).stem hm (finSeqs_isFunction hn) hs

theorem good_of_mark (hb : Coherent c B) (ht : t ∈ strings) (hmark : Marks c B t)
    (hf : Fits m t) (hd : dom m ⊆ dom t) : Good c B m := by
  intro u hu hmu
  rcases (hb t ht hmark u hu).1 hmu with h | h
  · exact hf.long hu hd h
  exact hf.prefix h

end TopologyByExample.Forcing.CompactBaireBoxes
