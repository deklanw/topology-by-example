/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Finset.Max

/-!
# Stationary sets of countable ordinals

We split the countable ordinals into two stationary pieces by coding the members
of each initial segment with natural numbers. A diagonal intersection of clubs
then gives, in either piece, ordinals closed under a prescribed countable family
of operations of finite arity.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set
open scoped Cardinal Ordinal

namespace TopologyByExample.OpenProblems.CondensedTopology

/-- A small type of countable ordinals. -/
abbrev CTOrd : Type := (ω₁ : Ordinal.{0}).ToType

/-- The ordinal associated to a code is countable. -/
theorem CTOrd.lt_omega_one (d : CTOrd) : (d : Ordinal) < ω₁ :=
  d.toOrd.property

/-- Every countable ordinal has a code. -/
theorem CTOrd.exists_eq {δ : Ordinal.{0}} (hδ : δ < ω₁) :
    ∃ d : CTOrd, (d : Ordinal) = δ :=
  ⟨Ordinal.ToType.mk ⟨δ, hδ⟩, congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)⟩

/-- The ordinal associated to a code determines that code. -/
theorem CTOrd.coe_injective : Function.Injective (fun d : CTOrd ↦ (d : Ordinal)) :=
  fun _ _ h ↦ Ordinal.ToType.mk.symm.injective (Subtype.ext h)

/-- The order on codes is the order of the corresponding ordinals. -/
theorem CTOrd.coe_lt_coe {x y : CTOrd} : (x : Ordinal) < (y : Ordinal) ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

/-- There are only countably many codes below each countable ordinal. -/
theorem CTOrd.countable_below {δ : Ordinal.{0}} (hδ : δ < ω₁) :
    Countable {d : CTOrd // (d : Ordinal) < δ} :=
  ((Cardinal.countable_Iio_of_lt_omega_one hδ).preimage CTOrd.coe_injective).to_subtype

/-- Stationarity on the first uncountable ordinal, expressed on ordinal values. -/
def CTStationary (S : Set Ordinal.{0}) : Prop :=
  IsStationary {d : CTOrd | (d : Ordinal) ∈ S}

private theorem countable_initial (d : CTOrd) : Countable (Iic d) := by
  have h : (Iio d).Countable :=
    ((Cardinal.countable_Iio_of_lt_omega_one d.lt_omega_one).preimage
      CTOrd.coe_injective).mono fun _ hx ↦ CTOrd.coe_lt_coe.mpr hx
  rw [← insert_Iio]
  exact (h.insert d).to_subtype

private theorem uncountable_cof : ℵ₀ < Order.cof CTOrd := by
  unfold CTOrd
  rw [Ordinal.cof_toType, Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one

/-- There is a stationary, costationary subset of the countable ordinals. -/
theorem exists_ctStationary_split : ∃ S : Set Ordinal.{0}, CTStationary S ∧ CTStationary Sᶜ := by
  have : Uncountable CTOrd :=
    Cardinal.aleph0_lt_mk_iff.mp (uncountable_cof.trans_le (Order.cof_le_cardinalMk _))
  have hc (a : CTOrd) : ∃ e : Iic a → ℕ, Function.Injective e := by
    let := countable_initial a
    exact Countable.exists_injective_nat _
  choose e he using hc
  let A (x : CTOrd) (i : ℕ) := {a : CTOrd | ∃ h : x ≤ a, e a ⟨x, h⟩ = i}
  have hs (x : CTOrd) : ∃ i, IsStationary (A x i) := by
    let : Nonempty CTOrd := ⟨x⟩
    apply (isStationary_iUnion_iff_of_countable uncountable_cof.ne').mp
    exact ((isClub_Ici x).isStationary uncountable_cof.ne').mono fun a ha ↦
      mem_iUnion.mpr ⟨_, ha, rfl⟩
  choose f hf using hs
  obtain ⟨x, y, hxy, hne⟩ :=
    Function.not_injective_iff.mp (not_injective_uncountable_countable f)
  refine ⟨(fun d : CTOrd ↦ (d : Ordinal)) '' A x (f x), ?_, ?_⟩
  · exact (hf x).mono fun d hd ↦ ⟨d, hd, rfl⟩
  · apply (hf y).mono
    rintro d ⟨hy, hey⟩ ⟨a, ha, had⟩
    obtain rfl := CTOrd.coe_injective had
    obtain ⟨hx, hex⟩ := ha
    exact hne (congrArg Subtype.val (he a (hex.trans (hxy.trans hey.symm))))

/-- Every stationary set contains arbitrarily large countable ordinals closed
under any prescribed countable family of finitary operations. -/
theorem CTStationary.closed {S : Set Ordinal.{0}} (h : CTStationary S)
    (F : ℕ → (n : ℕ) → (Fin n → CTOrd) → ℕ → CTOrd)
    (b : Ordinal.{0}) (hb : b < ω₁) :
    ∃ δ ∈ S, b < δ ∧ δ < ω₁ ∧ ∀ i n (t : Fin n → CTOrd),
      (∀ k, (t k : Ordinal) < δ) → ∀ k, (F i n t k : Ordinal) < δ := by
  obtain ⟨c, rfl⟩ := CTOrd.exists_eq hb
  let : Nonempty CTOrd := ⟨c⟩
  let : NoMaxOrder CTOrd := (noTopOrder_iff_noMaxOrder CTOrd).mp
    (Order.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans uncountable_cof))
  let : IsRegularCardinalOrder CTOrd :=
    ⟨by
      unfold CTOrd
      rw [Ordinal.type_toType, Ordinal.cof_toType, Cardinal.cof_omega_one, Cardinal.ord_aleph]⟩
  let C (a : CTOrd) : Set CTOrd :=
    ⋂ (i : ℕ) (n : ℕ) (t : Fin n → Iic a) (k : ℕ), Ioi (F i n (fun j ↦ t j) k)
  have hC (a : CTOrd) : IsClub (C a) := by
    let := countable_initial a
    exact IsClub.iInter_of_countable uncountable_cof.ne' fun _ ↦
      IsClub.iInter_of_countable uncountable_cof.ne' fun _ ↦
        IsClub.iInter_of_countable uncountable_cof.ne' fun _ ↦
          IsClub.iInter_of_countable uncountable_cof.ne' fun _ ↦ isClub_Ioi _
  obtain ⟨d, hd, hdc, hcd⟩ := h ((IsClub.diag uncountable_cof.ne' hC).inter_Ioi c)
  refine ⟨d, hd, CTOrd.coe_lt_coe.mpr hcd, d.lt_omega_one, ?_⟩
  intro i n t ht k
  have hbound : ∃ a < d, ∀ j, t j ≤ a := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl he => exact ⟨c, hcd, isEmptyElim⟩
    | inr hn =>
      obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
      exact ⟨t j, CTOrd.coe_lt_coe.mp (ht j), fun r ↦ hj r (Finset.mem_univ r)⟩
  obtain ⟨a, ha, hta⟩ := hbound
  have hall : d ∈ C a := hdc a ha
  simp only [C, mem_iInter, mem_Ioi] at hall
  exact CTOrd.coe_lt_coe.mpr (hall i n (fun j ↦ ⟨t j, hta j⟩) k)

end TopologyByExample.OpenProblems.CondensedTopology
