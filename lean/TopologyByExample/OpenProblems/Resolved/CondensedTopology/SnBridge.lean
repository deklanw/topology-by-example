/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnStatement
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnDiagram
import TopologyByExample.Axioms.Diamond
import TopologyByExample.Forcing.Ambient.Ordinals
import TopologyByExample.Forcing.CohenSymmetry.Maps

/-!
# Reading the short traces and the splitting matrix

Two countable ordinals suffice to distinguish any given countable set of
branches. The first separates their initial segments and the second bounds
the codes for those initial segments. The rows in the joint hypothesis
give the finite pattern refinement used to build the diagram.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

noncomputable section

open Set Function Cardinal

namespace TopologyByExample.Forcing.Sn

open OrdinalCombinatorics TransitiveModel SmallSplitting
open CohenSymmetry (Coding)
open OpenProblems.CondensedTopology.Sn

private abbrev U := (univ : Set ZFSet.{0})
private abbrev O := aleph1In U
private abbrev V := powersetIn U ZFSet.omega
private abbrev Ω₁ := OrdinalCombinatorics.OmegaOne

private def levels : Ω₁ ≃o {x : ZFSet.{0} // x ∈ O} :=
  toZFSetOrderIsoOfEq (by simpa only [Nat.cast_zero, zero_add] using aleph1In_univ.{0})

private def ords : Coding Ω₁ O where
  enc i := (levels i).val
  inj := Subtype.val_injective.comp levels.injective
  mem i := (levels i).property
  onto z hz := ⟨levels.symm ⟨z, hz⟩, by simp⟩

private theorem indices {W : ZFSet.{0}} (h : HasInjectionIn U V W) :
    ∃ j : Set ℕ → ZFSet.{0}, Injective j ∧ ∀ i, j i ∈ W := by
  obtain ⟨a⟩ := (Coding.reals.injection_iff (Coding.small W)).mp h
  exact ⟨(Coding.small W).enc ∘ a, (Coding.small W).inj.comp a.injective,
    fun _ ↦ (Coding.small W).mem _⟩

private theorem branch_codes (h : ShortTraces U O V) :
    ∃ g : Ω₁ → Set ℕ → Ω₁,
      ∀ J : Set (Set ℕ), J.Countable → ∃ a, InjOn (g a) J := by
  classical
  obtain ⟨W, _, hw, hs, ht⟩ := h
  obtain ⟨j, hj, hjW⟩ := indices hw
  have hex (a : Ω₁) : ∃ f : Set ℕ → Ω₁, ∀ i k, f i = f k →
      ∀ d ∈ ords.enc a, d ∈ j i ↔ d ∈ j k := by
    obtain ⟨L, _, hl, hL⟩ := ht _ (ords.mem a)
    obtain ⟨e⟩ := ((Coding.small L).injection_iff ords).mp hl
    choose y hy he using fun i ↦ hL _ (hjW i)
    choose v hv using fun i ↦ (Coding.small L).onto (y i) (hy i)
    refine ⟨fun i ↦ e (v i), fun i k h d hd ↦ ?_⟩
    have hyk : y i = y k := (hv i).symm.trans
      ((congrArg (Coding.small L).enc (e.injective h)).trans (hv k))
    rw [he i d hd, he k d hd, hyk]
  choose g hg using hex
  have hd (i k : Set ℕ) : ∃ d : Ω₁, (ords.enc d ∈ j i ↔ ords.enc d ∈ j k) → i = k := by
    by_contra! hc
    refine (hc (Classical.arbitrary Ω₁)).2 (hj (ZFSet.ext fun x ↦ ?_))
    by_cases hx : x ∈ O
    · obtain ⟨d, rfl⟩ := ords.onto x hx
      exact (hc d).1
    exact iff_of_false (fun h ↦ hx (hs _ (hjW i) h)) (fun h ↦ hx (hs _ (hjW k) h))
  choose d hd using hd
  refine ⟨g, fun J hJ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_bound_of_countable (hJ.image2 hJ d)
  refine ⟨a, fun i hi k hk e ↦ hd i k (hg a i k e _ ?_)⟩
  exact show ords.enc (d i k) ∈ ords.enc a by
    simp only [ords, levels, coe_toZFSetOrderIsoOfEq, toZFSetOrderIso_mem_iff]
    exact ha (mem_image2_of_mem hi hk)

/-- Convert the short-trace condition to separating maps into the natural numbers. -/
private theorem separators (h : ShortTraces U O V) : Separators := by
  obtain ⟨g, hg⟩ := branch_codes h
  have hex (a : Ω₁) : ∃ f : Ω₁ → ℕ, InjOn f (Iio a) :=
    countable_iff_exists_injOn.mp (countable_coe_iff.mp inferInstance)
  choose f hf using hex
  refine ⟨Ω₁ × Ω₁, fun p ↦ f p.2 ∘ g p.1, ?_, ?_⟩
  · have ho : #Ω₁ = ℵ₁ := by
      simpa only [Nat.cast_zero, zero_add] using RudinDowker.cardinal_index 0
    rw [mk_prod, lift_id, ho, mul_eq_self aleph0_lt_aleph_one.le]
  intro J hJ
  obtain ⟨a, ha⟩ := hg J hJ
  obtain ⟨b, hb⟩ := exists_bound_of_countable (hJ.image (g a))
  exact ⟨(a, b), fun i hi k hk h ↦ ha hi hk
    (hf b (hb (mem_image_of_mem _ hi)) (hb (mem_image_of_mem _ hk)) h)⟩

private theorem read_countable {J : ZFSet.{0}} (hj : HasInjectionIn U J ZFSet.omega)
    {j : Set ℕ → ZFSet.{0}} (hi : Injective j) : {i | j i ∈ J}.Countable := by
  have : Countable J := by
    rw [hasInjectionIn_univ_iff, card_omega] at hj
    rw [← Cardinal.mk_le_aleph0_iff, ZFSet.cardinalMk_coe_sort]
    simpa using hj
  exact (show {x | x ∈ J}.Countable from countable_coe_iff.mp this).preimage hi

private theorem read_rows {κ G e o : ZFSet.{0}} (hk : HasInjectionIn U V κ)
    (hp : ∀ i ∈ κ, ∀ n ∈ ZFSet.omega, Paint G i n e ↔ ¬ Paint G i n o)
    (hs : Splitting U κ V ZFSet.omega G e o) : ∃ r, Refines r := by
  classical
  obtain ⟨j, hj, hjk⟩ := indices hk
  let r := fun n i ↦ decide (Paint G (j i) (zfNat n) e)
  have tr (n i) : r n i = true ↔ Paint G (j i) (zfNat n) e := by simp [r]
  have fa (n i) : r n i = false ↔ Paint G (j i) (zfNat n) o := by
    simp [r, hp _ (hjk i) _ (zfNat_mem_omega n)]
  refine ⟨r, fun S ↦ ?_⟩
  obtain ⟨J, _, hc, hJ⟩ := hs _ (Coding.reals.mem S)
  refine ⟨_, read_countable hc hj, fun x F hF i hij hi hinf ↦ ?_⟩
  let A := {k ∈ F | x k = true}
  let B := {k ∈ F | x k = false}
  let c := Coding.ofInjection hj
  have he (n : ℕ) : Pattern (Coding.reals.enc S) G e o (c.image A) (c.image B) (zfNat n) ↔
      n ∈ S ∧ ∀ k ∈ F, r n k = x k := by
    constructor
    · rintro ⟨hn, ha, hb⟩
      refine ⟨Coding.naturals.mem_image.mp hn, fun k h ↦ ?_⟩
      cases hx : x k with
      | true => exact (tr n k).mpr (ha _ (c.mem_image.mpr ⟨h, hx⟩))
      | false => exact (fa n k).mpr (hb _ (c.mem_image.mpr ⟨h, hx⟩))
    rintro ⟨hn, ha⟩
    refine ⟨Coding.naturals.mem_image.mpr hn, ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨k, hk, hx⟩, rfl⟩ := ZFSet.mem_range.mp hz
      exact (tr n k).mp ((ha k hk).trans hx)
    intro z hz
    obtain ⟨⟨k, hk, hx⟩, rfl⟩ := ZFSet.mem_range.mp hz
    exact (fa n k).mp ((ha k hk).trans hx)
  have hsub (T : Set (Set ℕ)) : c.image T ⊆ κ := by
    intro z hz
    obtain ⟨t, rfl⟩ := ZFSet.mem_range.mp hz
    exact hjk _
  have hu : Unbounded ZFSet.omega (Coding.reals.enc S) G e o (c.image A) (c.image B) := by
    intro m hm
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
    obtain ⟨n, hn, hkn⟩ := hinf.exists_gt k
    exact ⟨_, zfNat_mem_omega n, zfNat_mem_iff.mpr hkn, (he n).mpr hn⟩
  have hf := hJ _ (mem_univ _) _ (mem_univ _) (hsub A) (hsub B)
    (finiteAt_iff.mpr (c.image_finite (hF.sep _)))
    (finiteAt_iff.mpr (c.image_finite (hF.sep _))) _ (hjk i) hij
    (fun h ↦ hi (c.mem_image.mp h).1) (fun h ↦ hi (c.mem_image.mp h).1) hu
  refine fun b ↦ infinite_of_forall_exists_gt fun k ↦ ?_
  obtain ⟨ht, hf⟩ := hf _ (zfNat_mem_omega k)
  cases b with
  | true =>
    obtain ⟨z, hz, hlt, h, hbit⟩ := ht
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hz
    obtain ⟨hn, h'⟩ := (he n).mp h
    exact ⟨n, ⟨hn, h', (tr n i).mpr hbit⟩, zfNat_mem_iff.mp hlt⟩
  | false =>
    obtain ⟨z, hz, hlt, h, hbit⟩ := hf
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hz
    obtain ⟨hn, h'⟩ := (he n).mp h
    exact ⟨n, ⟨hn, h', (fa n i).mpr hbit⟩, zfNat_mem_iff.mp hlt⟩

/-- In the ambient universe, the joint hypothesis gives a diagram. -/
public theorem exists_diagram (h : Hypothesis (Set.univ : Set ZFSet.{0})) :
    Nonempty Diagram := by
  obtain ⟨hp, hk, ht, e, _, _, o, _, G, _, hb, hs⟩ := h
  obtain ⟨r, hr⟩ := read_rows hk hb hs
  rw [PowerAleph1EqContinuumIn, hasInjectionIn_univ_iff, powersetIn_univ,
    powersetIn_univ, ZFSet.card_powerset, card_aleph1In_univ, card_powerset_omega] at hp
  exact diagram hp (separators ht) hr

end TopologyByExample.Forcing.Sn
