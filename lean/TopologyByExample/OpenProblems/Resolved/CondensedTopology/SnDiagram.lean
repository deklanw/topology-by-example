/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnSpace
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A diagram from simultaneous splitting and separating coordinates

Use an independent family of reals for the sequence. Outside a countable
set of coordinates every finite pattern may be refined in both ways.
A Cantor block matching the exceptional coordinates therefore contains
an accumulation point. Each block reads one bit per coordinate and
flips it according to the transversal coded at that coordinate.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Filter Function Topology Cardinal

namespace TopologyByExample.OpenProblems.CondensedTopology.Sn

/-- For each countable set of coordinates, some map to ℕ separates them. -/
def Separators : Prop :=
  ∃ (B : Type) (f : B → Set ℕ → ℕ), #B ≤ ℵ₁ ∧
    ∀ J : Set (Set ℕ), J.Countable → ∃ b, InjOn (f b) J

/-- A new coordinate outside the support of a set splits every infinite
finite-coordinate trace on it. -/
def Refines (r : ℕ → Set ℕ → Bool) : Prop :=
  ∀ S : Set ℕ, ∃ J : Set (Set ℕ), J.Countable ∧
    ∀ (x : Set ℕ → Bool) (F : Set (Set ℕ)), F.Finite → ∀ i ∉ J, i ∉ F →
      {n ∈ S | ∀ j ∈ F, r n j = x j}.Infinite → ∀ b : Bool,
        {n ∈ S | (∀ j ∈ F, r n j = x j) ∧ r n i = b}.Infinite

variable {r : ℕ → Set ℕ → Bool}

/-- An infinite set admits at least one recurrent pattern by compactness. -/
theorem exists_recurs (r : ℕ → Set ℕ → Bool) {S : Set ℕ} (hS : S.Infinite) :
    ∃ x, Recurs r S x := by
  have := hS.cofinite_inf_principal_neBot
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map r (cofinite ⊓ 𝓟 S))
  refine ⟨x, fun F hF ↦ ?_⟩
  have hn : F.pi (fun i ↦ {x i}) ∈ 𝓝 x := by
    rw [nhds_pi]
    exact pi_mem_pi hF fun i _ ↦ by simp [nhds_discrete]
  have h := clusterPt_iff_frequently.mp hx _ hn
  rw [frequently_map, frequently_inf_principal, frequently_cofinite_iff_infinite] at h
  exact h

/-- A recurrent pattern can be changed arbitrarily outside a countable set. -/
theorem Refines.free (hr : Refines r) {S : Set ℕ} (hS : S.Infinite) :
    ∃ (J : Set (Set ℕ)) (x : Set ℕ → Bool), J.Countable ∧
      ∀ y, EqOn y x J → Recurs r S y := by
  obtain ⟨J, hJ, h⟩ := hr S
  obtain ⟨x, hx⟩ := exists_recurs r hS
  refine ⟨J, x, hJ, fun y hy F hF ↦ ?_⟩
  have aux (G : Set (Set ℕ)) (hg : G.Finite) (hd : Disjoint G J) :
      {n ∈ S | ∀ j ∈ G ∪ (F ∩ J), r n j = y j}.Infinite := by
    induction G, hg using Set.Finite.induction_on with
    | empty =>
      rw [empty_union]
      refine (hx _ (hF.inter_of_left J)).mono ?_
      rintro n ⟨hn, he⟩
      exact ⟨hn, fun j hj ↦ (he j hj).trans (hy hj.2).symm⟩
    | @insert i G hi hg ih =>
      have hiJ := disjoint_left.mp hd (mem_insert i G)
      have he : i ∉ G ∪ (F ∩ J) := fun h ↦ h.elim hi (fun t ↦ hiJ t.2)
      have h0 := ih (hd.mono_left (subset_insert i G))
      refine (h y _ (hg.union (hF.inter_of_left J)) i hiJ he h0 (y i)).mono ?_
      rintro n ⟨hn, hm, hi'⟩
      refine ⟨hn, fun j hj ↦ ?_⟩
      rw [insert_union] at hj
      exact hj.elim (fun e ↦ e.symm ▸ hi') (hm j)
  have ha := aux (F \ J) hF.sdiff disjoint_sdiff_left
  rwa [sdiff_union_inter] at ha

/-- A coordinate outside the support splits any infinite set. -/
theorem Refines.split (hr : Refines r) (S : Set ℕ) (hS : S.Infinite)
    (x : Set ℕ → Bool) : ∃ i, {n ∈ S | r n i ≠ x i}.Infinite := by
  obtain ⟨J, hJ, h⟩ := hr S
  obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
    by_contra! hall
    exact aleph0_lt_continuum.not_ge <| mk_set_nat.symm.trans_le <|
      mk_univ.symm.trans_le (le_aleph0_iff_set_countable.mpr (eq_univ_of_forall hall ▸ hJ))
  have hp := h x ∅ finite_empty i hi (notMem_empty i) (by simpa using hS) (!x i)
  refine ⟨i, hp.mono ?_⟩
  rintro n ⟨hn, _, he⟩
  exact ⟨hn, by rw [he]; simp⟩

/-- Discard finite ranges and re-enumerate the remaining ranges. Infinitely
many copies of each map ensure simultaneous accumulation in distinct blocks. -/
theorem Separators.onto (h : Separators) :
    ∃ (B : Type) (f : B → Set ℕ → ℕ), #B ≤ ℵ₁ ∧ (∀ b, Surjective (f b)) ∧
      ∀ J : Set (Set ℕ), J.Countable → {b | InjOn (f b) J}.Infinite := by
  classical
  obtain ⟨B, f, hb, hf⟩ := h
  let T := {b | (range (f b)).Infinite}
  have he (b : T) : Nonempty (range (f b.val) ≃ ℕ) := by
    have := infinite_coe_iff.mpr b.property
    exact nonempty_equiv_of_countable
  let e := fun b ↦ (he b).some
  let g : T × ℕ → Set ℕ → ℕ := fun b i ↦ e b.1 (rangeFactorization (f b.1.val) i)
  refine ⟨T × ℕ, g, ?_, ?_, ?_⟩
  · rw [mk_prod, lift_id, lift_id, mk_nat]
    exact mul_le_of_le aleph0_lt_aleph_one.le ((mk_set_le T).trans hb) aleph0_lt_aleph_one.le
  · rintro ⟨b, _⟩ n
    obtain ⟨⟨i, j, rfl⟩, h⟩ := (e b).surjective n
    exact ⟨j, h⟩
  intro J hJ
  let A : Set (Set ℕ) := range fun n : ℕ ↦ {n}
  obtain ⟨b, hb⟩ := hf (J ∪ A) (hJ.union (countable_range _))
  have hi : A.Infinite := infinite_range_of_injective singleton_injective
  have ht : b ∈ T := (hi.image (hb.mono subset_union_right)).mono (image_subset_range _ _)
  refine (infinite_range_of_injective
    (show Injective (fun n : ℕ ↦ ((⟨b, ht⟩ : T), n)) from fun _ _ h ↦ (Prod.mk.inj h).2)).mono ?_
  rintro _ ⟨k, rfl⟩ x hx y hy h
  exact hb (.inl hx) (.inl hy) (congrArg Subtype.val ((e ⟨b, ht⟩).injective h))

/-- The choice of a block, a point and a transversal fits in a single coordinate. -/
private theorem codes (hc : (2 : Cardinal.{0}) ^ ℵ₁ ≤ 𝔠) {B : Type} (hb : #B ≤ ℵ₁) :
    Nonempty ((B × Cantor × (B → Cantor)) ↪ Set ℕ) := by
  have ht : #Cantor = 𝔠 := by
    rw [Cantor, mk_arrow, lift_id, lift_id, mk_bool, mk_nat, two_power_aleph0]
  have hs : #(B → Cantor) ≤ 𝔠 := by
    rw [mk_arrow, lift_id, lift_id, ht, ← two_power_aleph0, ← power_mul]
    exact (power_le_power_left two_ne_zero
      (mul_le_of_le aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le hb)).trans hc
  rw [← Cardinal.le_def, mk_prod, lift_id, lift_id, mk_prod, lift_id, lift_id, mk_set_nat]
  exact mul_le_of_le aleph0_le_continuum (hb.trans aleph_one_le_continuum)
    (mul_le_of_le aleph0_le_continuum ht.le hs)

variable {B : Type}

/-- Flip one bit at each coordinate so that a single coordinate separates
the specified point from the transversal on all other blocks. -/
private theorem flips (hc : (2 : Cardinal.{0}) ^ ℵ₁ ≤ 𝔠) (hb : #B ≤ ℵ₁)
    (f : B → Set ℕ → ℕ) :
    ∃ h : B → Set ℕ → Bool, ∀ b (t : Cantor) (s : B → Cantor), ∃ i, ∀ c ≠ b,
      (s c (f c i) != h c i) ≠ (t (f b i) != h b i) := by
  classical
  obtain ⟨j⟩ := codes hc hb
  let v (c : B) (p : B × Cantor × (B → Cantor)) :=
    if c = p.1 then !p.2.1 (f c (j p)) else p.2.2 c (f c (j p))
  refine ⟨fun c ↦ Function.extend j (v c) (fun _ ↦ false), fun b t s ↦
    ⟨j (b, t, s), fun c hcb ↦ ?_⟩⟩
  simp [j.injective.extend_apply, v, hcb]

private def block (f : B → Set ℕ → ℕ) (h : B → Set ℕ → Bool)
    (b : B) (t : Cantor) (i : Set ℕ) : Bool := t (f b i) != h b i

private theorem continuous_block (f : B → Set ℕ → ℕ) (h : B → Set ℕ → Bool) (b : B) :
    Continuous (block f h b) :=
  continuous_pi fun i ↦ (continuous_of_discreteTopology
    (f := fun u : Bool ↦ u != h b i)).comp (continuous_apply (f b i))

private theorem inj_block (f : B → Set ℕ → ℕ) (h : B → Set ℕ → Bool)
    (b : B) (hs : Surjective (f b)) : Injective (block f h b) := by
  intro t u e
  funext n
  obtain ⟨i, rfl⟩ := hs n
  have he := congrFun e i
  unfold block at he
  cases hk : h b i <;> simpa [hk] using he

private theorem match_block (f : B → Set ℕ → ℕ) (h : B → Set ℕ → Bool)
    (b : B) {J : Set (Set ℕ)} (hj : InjOn (f b) J) (x : Set ℕ → Bool) :
    ∃ t, EqOn (block f h b t) x J := by
  let g : J → ℕ := fun i ↦ f b i.val
  have hg : Injective g := fun i j h ↦ Subtype.ext (hj i.property j.property h)
  let y : J → Bool := fun i ↦ x i.val != h b i.val
  refine ⟨Function.extend g y (fun _ ↦ false), fun i hi ↦ ?_⟩
  change (Function.extend g y (fun _ ↦ false) (g ⟨i, hi⟩) != h b i) = x i
  rw [hg.extend_apply]
  simp [y]

/-- A splitting matrix and a small separating family yield the required diagram. -/
theorem diagram (hc : (2 : Cardinal.{0}) ^ ℵ₁ ≤ 𝔠) (hs : Separators) (hr : Refines r) :
    Nonempty Diagram := by
  obtain ⟨B, f, hb, hf, hm⟩ := hs.onto
  obtain ⟨h, ha⟩ := flips hc hb f
  refine ⟨⟨B, r, block f h, continuous_block f h, fun b ↦ inj_block f h b (hf b),
    ha, hr.split, ?_⟩⟩
  intro S hS
  obtain ⟨J, x, hJ, hx⟩ := hr.free hS
  refine (hm J hJ).mono ?_
  intro b hh
  obtain ⟨t, ht⟩ := match_block f h b hh x
  exact ⟨t, hx _ ht⟩

end TopologyByExample.OpenProblems.CondensedTopology.Sn
