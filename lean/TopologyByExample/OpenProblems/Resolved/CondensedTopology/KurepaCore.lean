/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Closing a family of sets under short unions and differences

We use the compatible family argument of Basak et al., *Higher derived limits,
Kurepa families and Chang's Conjecture*, §3. All sizes here are in universe zero.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

open Cardinal Set

namespace TopologyByExample.OpenProblems.Resolved.Kurepa

variable {I X : Type} {κ : Cardinal.{0}}

/-- Well-ordered dependent choice with all earlier elements available at each step. -/
theorem sequence [LinearOrder I] [WellFoundedLT I] [Nonempty X]
    (P : I → X → Prop) (R : X → X → Prop)
    (step : ∀ i : I, ∀ g : Iio i → X, (∀ j, P j.val (g j)) →
      (∀ j k, j < k → R (g j) (g k)) → ∃ x, P i x ∧ ∀ j, R (g j) x) :
    ∃ f : I → X, (∀ i, P i (f i)) ∧ ∀ i j, i < j → R (f i) (f j) := by
  classical
  let Q (i : I) (g : Iio i → X) (x : X) := P i x ∧ ∀ j, R (g j) x
  let F (i : I) (g : ∀ j, j < i → X) :=
    if h : ∃ x, Q i (fun j ↦ g j.val j.property) x then h.choose else Classical.arbitrary X
  let f := wellFounded_lt.fix F
  have main (i : I) : P i (f i) ∧ ∀ j : Iio i, R (f j.val) (f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have ex : ∃ x, Q i (fun j ↦ f j.val) x :=
        step i _ (fun j ↦ (ih j.val j.property).1)
          fun j k hjk ↦ (ih k.val k.property).2 ⟨j.val, hjk⟩
      change Q i (fun j ↦ f j.val) (f i)
      have eq : f i = F i (fun j _ ↦ f j) := WellFounded.fix_eq _ _ _
      rw [eq]
      unfold F
      rw [dite_eq_left ex]
      exact ex.choose_spec
  exact ⟨f, fun i ↦ (main i).1, fun i j hij ↦ (main j).2 ⟨i, hij⟩⟩

theorem cardUnion (h : ℵ₀ ≤ κ) (f : I → Set X) (hi : #I ≤ κ)
    (hf : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le f).trans
    ((mul_le_mul' hi (ciSup_le' hf)).trans_eq (mul_eq_self h))

theorem cardPair (h : ℵ₀ ≤ κ) {A B : Set X} (ha : #A ≤ κ) (hb : #B ≤ κ) :
    #(A ∪ B : Set X) ≤ κ :=
  (mk_union_le _ _).trans ((add_le_add ha hb).trans_eq (add_eq_self h))

theorem cardBefore (i : κ.ord.ToType) : #(Iio i) < κ := by
  simpa only [mk_toType, card_ord] using
    mk_Iio_lt i (by rw [mk_toType, card_ord, Ordinal.type_toType])

theorem captures [LinearOrder I] {A : Set X} (f : I → Set X) (h : #A < Order.cof I)
    (hf : A ⊆ ⋃ i, f i) : ∃ i, A ⊆ ⋃ j : Iio i, f j.val := by
  choose g hg using fun x : A ↦ mem_iUnion.mp (hf x.property)
  have hs : ¬ IsCofinal (range g) := fun hs ↦ h.not_ge ((Order.cof_le hs).trans mk_range_le)
  unfold IsCofinal at hs
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, fun x hx ↦ ?_⟩
  exact mem_iUnion.mpr ⟨⟨g ⟨x, hx⟩, hi _ (mem_range_self _)⟩, hg ⟨x, hx⟩⟩

theorem contains [LinearOrder I] {A : Set X} {f : I → Set X} (hmono : Monotone f)
    (h : #A < Order.cof I) (hf : A ⊆ ⋃ i, f i) : ∃ i, A ⊆ f i := by
  obtain ⟨i, hi⟩ := captures f h hf
  exact ⟨i, hi.trans (iUnion_subset fun j ↦ hmono j.property.le)⟩

theorem cardShort (hp : κ ^< κ ≤ κ) (h : ℵ₀ ≤ κ) {A : Set X} (ha : #A ≤ κ) :
    #{S : Set X | S ⊆ A ∧ #S < κ} ≤ κ := by
  let B (i : κ.ord.ToType) := {S : Set X | S ⊆ A ∧ #S ≤ #(Iio i)}
  refine (mk_le_mk_of_subset (t := ⋃ i, B i) ?_).trans
    (cardUnion h B (by rw [mk_toType, card_ord]) fun i ↦ ?_)
  · rintro S ⟨hs, hs'⟩
    have lt : (#S).ord < Ordinal.type (α := κ.ord.ToType) (· < ·) := by
      rw [Ordinal.type_toType, ord_lt_ord]
      exact hs'
    let i := Ordinal.enum (α := κ.ord.ToType) (· < ·) ⟨_, lt⟩
    refine mem_iUnion.mpr ⟨i, hs, ?_⟩
    change #S ≤ (Ordinal.typein (α := κ.ord.ToType) (· < ·) i).card
    unfold i
    rw [Ordinal.typein_enum, card_ord]
  · exact (mk_bounded_subset_le A _).trans
      ((power_le_power_right (max_le ha h)).trans ((le_powerlt κ (cardBefore i)).trans hp))


/-- A ring of sets closed under unions of size below κ. -/
structure Ring (κ : Cardinal.{0}) (F : Set (Set X)) : Prop where
  diff : ∀ ⦃x y⦄, x ∈ F → y ∈ F → x \ y ∈ F
  unions : ∀ ⦃A⦄, A ⊆ F → #A < κ → ⋃₀ A ∈ F

variable {F G : Set (Set X)}

theorem Ring.inter (h : Ring κ F) {x y : Set X} (hx : x ∈ F) (hy : y ∈ F) :
    x ∩ y ∈ F := by
  simpa only [sdiff_sdiff_right_self] using h.diff hx (h.diff hx hy)

theorem Ring.union (h : Ring κ F) {f : I → Set X} (hi : #I < κ) (hf : ∀ i, f i ∈ F) :
    ⋃ i, f i ∈ F := by
  rw [← sUnion_range]
  exact h.unions (range_subset_iff.mpr hf) (mk_range_le.trans_lt hi)

theorem Ring.cut (h : Ring κ F) (b : Set X) : Ring κ {x | x ∩ b ∈ F} := by
  constructor
  · intro x y hx hy
    change (x \ y) ∩ b ∈ F
    rw [show (x \ y) ∩ b = (x ∩ b) \ (y ∩ b) by ext; simp; tauto]
    exact h.diff hx hy
  · intro A ha ha'
    change ⋃₀ A ∩ b ∈ F
    rw [sUnion_eq_iUnion, iUnion_inter]
    exact h.union ha' (fun x ↦ ha x.property)

private def grow (κ : Cardinal.{0}) (F : Set (Set X)) : Set (Set X) :=
  F ∪ image2 (· \ ·) F F ∪ sUnion '' {A | A ⊆ F ∧ #A < κ}

private theorem cardGrow (hp : κ ^< κ ≤ κ) (h : ℵ₀ ≤ κ) (hf : #F ≤ κ) :
    #(grow κ F) ≤ κ := by
  exact cardPair h (cardPair h hf
    (mk_image2_le.trans ((mul_le_mul' hf hf).trans_eq (mul_eq_self h))))
      (mk_image_le.trans (cardShort hp h hf))

theorem smallRing (hp : κ ^< κ ≤ κ) (h : κ.IsRegular) (hf : #F ≤ κ) :
    ∃ G, F ⊆ G ∧ Ring κ G ∧ #G ≤ κ := by
  let P (_ : κ.ord.ToType) (B : Set (Set X)) := F ⊆ B ∧ #B ≤ κ
  let R (A B : Set (Set X)) := grow κ A ⊆ B
  have step (i) (g : Iio i → Set (Set X)) (hg : ∀ j, P j.val (g j))
      (_ : ∀ j k, j < k → R (g j) (g k)) : ∃ x, P i x ∧ ∀ j, R (g j) x := by
    let B := ⋃ j, grow κ (g j)
    refine ⟨F ∪ B, ⟨subset_union_left, cardPair h.aleph0_le hf ?_⟩, ?_⟩
    · exact cardUnion h.aleph0_le _ (cardBefore i).le
        fun j ↦ cardGrow hp h.aleph0_le (hg j).2
    · exact fun j ↦ (subset_iUnion (fun j ↦ grow κ (g j)) j).trans subset_union_right
  obtain ⟨g, hg, hstep⟩ := sequence P R step
  have hc : Order.cof κ.ord.ToType = κ := by rw [Ordinal.cof_toType, h.cof_ord]
  have land (A : Set (Set X)) (ha : A ⊆ ⋃ i, g i) (ha' : #A < κ) :
      ∃ i, A ⊆ g i ∧ grow κ (g i) ⊆ ⋃ j, g j := by
    obtain ⟨i, hi⟩ := captures g (ha'.trans_eq hc.symm) ha
    obtain ⟨j, hj⟩ := captures (A := {i}) (fun i ↦ {i})
      (by rw [hc, mk_singleton]; exact one_lt_aleph0.trans_le h.aleph0_le)
      (subset_iUnion _ i)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hj (mem_singleton i))
    have hik : i < j := (mem_singleton_iff.mp hk).trans_lt k.property
    refine ⟨i, hi.trans ?_, (hstep i j hik).trans (subset_iUnion _ _)⟩
    exact iUnion_subset fun k ↦
      (show g k.val ⊆ grow κ (g k.val) from fun _ hx ↦ Or.inl (Or.inl hx)).trans
        (hstep _ _ k.property)
  refine ⟨⋃ i, g i, ?_, ⟨?_, ?_⟩, cardUnion h.aleph0_le _ (by rw [mk_toType, card_ord])
    (fun i ↦ (hg i).2)⟩
  · obtain ⟨i, _⟩ := land ∅ (empty_subset _) (by simp [h.pos])
    exact (hg i).1.trans (subset_iUnion _ i)
  · intro x y hx hy
    obtain ⟨i, hi, hi'⟩ := land {x, y} (insert_subset hx (singleton_subset_iff.mpr hy))
      ((mk_lt_aleph0_iff.mpr ((finite_singleton y).insert x)).trans_le h.aleph0_le)
    exact hi' (Or.inl (Or.inr (mem_image2_of_mem (hi (by simp)) (hi (by simp)))))
  · intro A ha ha'
    obtain ⟨i, hi, hi'⟩ := land _ ha ha'
    exact hi' (Or.inr ⟨_, ⟨hi, ha'⟩, rfl⟩)

/-- Sets with at most κ distinct traces on each test of size at most κ. -/
def Thin (κ : Cardinal.{0}) (F : Set (Set X)) :=
  ∀ A : Set X, #A ≤ κ → #((fun y ↦ y ∩ A) '' F) ≤ κ

/-- A cofinal Kurepa family on its own union, closed under differences and short unions. -/
structure Good (κ : Cardinal.{0}) (F : Set (Set X)) : Prop extends Ring κ F where
  small : ∀ ⦃x⦄, x ∈ F → #x ≤ κ
  thin : Thin κ F
  cover : ∀ A : Set X, A ⊆ ⋃₀ F → #A ≤ κ → ∃ x ∈ F, A ⊆ x

/-- Restriction to this set preserves all the families in C. -/
def Safe (C : Set (Set (Set X))) (x : Set X) :=
  ∀ ⦃F⦄, F ∈ C → ∀ ⦃y⦄, y ∈ F → y ∩ x ∈ F

/-- A short collection of good families closed under cross-intersections. -/
structure Compatible (κ : Cardinal.{0}) (C : Set (Set (Set X))) : Prop where
  card : #C ≤ κ
  good : ∀ ⦃F⦄, F ∈ C → Good κ F
  safe : ∀ ⦃F⦄, F ∈ C → ∀ ⦃x⦄, x ∈ F → Safe C x

/-- On domain S, a common extension of the restrictions of C. -/
structure Extends (κ : Cardinal.{0}) (C : Set (Set (Set X))) (S : Set X)
    (F : Set (Set X)) : Prop extends Good κ F where
  dom : ⋃₀ F = S
  safe : ∀ ⦃x⦄, x ∈ F → Safe C x
  cuts : ∀ ⦃G⦄, G ∈ C → ∀ ⦃y⦄, y ∈ G → y ∩ S ∈ F

variable {C : Set (Set (Set X))} {S : Set X}

theorem Safe.inter {x y : Set X} (hx : Safe C x) (hy : Safe C y) : Safe C (x ∩ y) := by
  intro F hf a ha
  rw [← inter_assoc]
  exact hy hf (hx hf ha)

theorem Compatible.ring (hc : Compatible κ C) : Ring κ {x | Safe C x} := by
  constructor
  · intro x y hx hy F hf a ha
    rw [show a ∩ (x \ y) = (a ∩ x) \ (a ∩ y) by ext; simp; tauto]
    exact (hc.good hf).diff (hx hf ha) (hy hf ha)
  · intro A ha ha' F hf a h
    rw [sUnion_eq_iUnion, inter_iUnion]
    exact (hc.good hf).union ha' fun j ↦ ha j.property hf h

theorem Extends.sub (h : Extends κ C S F) {x} (hx : x ∈ F) : x ⊆ S :=
  (subset_sUnion_of_mem hx).trans_eq h.dom

theorem Extends.cross (h : Extends κ C S F) (hg : G ∈ C) {x y}
    (hx : x ∈ F) (hy : y ∈ G) : x ∩ y ∈ F := by
  simpa only [← inter_assoc, inter_eq_left.mpr (h.sub hx)] using
    h.inter hx (show S ∩ y ∈ F by rw [inter_comm]; exact h.cuts hg hy)

theorem Thin.union (h : ℵ₀ ≤ κ) {f : I → Set (Set X)} (hi : #I ≤ κ)
    (hf : ∀ i, Thin κ (f i)) : Thin κ (⋃ i, f i) := by
  intro A ha
  rw [image_iUnion]
  exact cardUnion h _ hi fun i ↦ hf i _ ha

theorem Extends.generate (hp : κ ^< κ ≤ κ) (h : κ.IsRegular) (hc : Compatible κ C)
    (hsize : ∀ x ∈ F, #x ≤ κ) (hthin : Thin κ F) (hsub : ∀ x ∈ F, x ⊆ S)
    (hsafe : ∀ x ∈ F, Safe C x)
    (hcov : ∀ G, Ring κ G → F ⊆ G → ∀ A : Set X, A ⊆ S → #A ≤ κ → ∃ y ∈ G, A ⊆ y)
    (hcuts : ∀ G, Ring κ G → F ⊆ G → ∀ H ∈ C, ∀ y ∈ H, y ∩ S ∈ G) :
    ∃ G, Extends κ C S G := by
  let G := {x | ∀ H, Ring κ H → F ⊆ H → x ∈ H}
  have hfg : F ⊆ G := fun _ hx _ _ hfh ↦ hfh hx
  have hr : Ring κ G := by
    constructor
    · exact fun _ _ hx hy H hH hfh ↦ hH.diff (hx H hH hfh) (hy H hH hfh)
    · exact fun _ ha ha' H hH hfh ↦ hH.unions (fun _ hx ↦ ha hx H hH hfh) ha'
  have hb : Ring κ {x | #x ≤ κ ∧ x ⊆ S} := by
    constructor
    · intro x y hx _
      exact ⟨(mk_le_mk_of_subset sdiff_subset).trans hx.1, sdiff_subset.trans hx.2⟩
    · intro A ha ha'
      rw [sUnion_eq_iUnion]
      exact ⟨cardUnion h.aleph0_le _ ha'.le (fun j ↦ (ha j.property).1),
        iUnion_subset fun j ↦ (ha j.property).2⟩
  have hb' (x) (hx : x ∈ G) : #x ≤ κ ∧ x ⊆ S :=
    hx _ hb (fun y hy ↦ ⟨hsize y hy, hsub y hy⟩)
  have hd : ⋃₀ G = S := by
    refine (sUnion_subset fun x hx ↦ (hb' x hx).2).antisymm ?_
    intro x hx
    obtain ⟨y, hy, hx'⟩ := hcov G hr hfg {x} (singleton_subset_iff.mpr hx)
      (by rw [mk_singleton]; exact one_lt_aleph0.le.trans h.aleph0_le)
    exact mem_sUnion.mpr ⟨y, hy, hx' (mem_singleton _)⟩
  refine ⟨G, ⟨⟨hr, fun x hx ↦ (hb' x hx).1, ?_, ?_⟩, hd, ?_, hcuts G hr hfg⟩⟩
  · intro A ha
    obtain ⟨H, hfh, hh, hle⟩ := smallRing hp h (hthin _ ha)
    apply le_trans _ hle
    apply mk_le_mk_of_subset
    rintro _ ⟨x, hx, rfl⟩
    exact hx _ (hh.cut A) (fun _ hy ↦ hfh (mem_image_of_mem _ hy))
  · rw [hd]
    exact hcov _ hr hfg
  · exact fun _ hx ↦ hx _ hc.ring (fun x hy ↦ hsafe x hy)

end TopologyByExample.OpenProblems.Resolved.Kurepa
