/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Diamond at the successor of a cardinal of countable cofinality

Let `K` be a set of infinite size `μ`, a union of countably many smaller sets, and let
`2 ^ μ = μ⁺`. Shelah's theorem gives a diamond sequence on every stationary set of points
of uncountable cofinality in `μ⁺`. The argument is that of `CTDiamond`, where `μ` is
the cardinal `ℵω`, with the initial segments of `ℵω` replaced by an arbitrary countable
cover of `K` by smaller sets.

The argument for `ℵω` was written by Codex (OpenAI's AI model) and adapted to this generality by
Claude (Anthropic's AI model), both working under the direction of Deklan Webster (deklanw).
-/

@[expose] public section

open Cardinal Order Set
open scoped Ordinal

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

/-- The index set `L` is a well order of regular type `2 ^ #K`, its proper initial segments
embed into `K`, and `K` is covered by countably many smaller sets. -/
structure Width (K L : Type) [LinearOrder L] [WellFoundedLT L] : Prop where
  /-- The column set is infinite. -/
  infinite : ℵ₀ ≤ #K
  /-- The size of the index set. -/
  pow : 2 ^ #K = #L
  /-- The index set has the order type of a regular cardinal. -/
  regular : IsRegularCardinalOrder L
  /-- The cofinality of the index set is its size. -/
  cof_eq : Order.cof L = #L
  /-- Initial segments are no larger than the column set. -/
  segment : ∀ δ : L, #(Iio δ) ≤ #K
  /-- The column set has countable cofinality. -/
  cuts : ∃ D : ℕ → Set K, (∀ n, #(D n) < #K) ∧ ∀ x, ∃ n, x ∈ D n

namespace Width

variable {K L : Type} [LinearOrder L] [WellFoundedLT L] (w : Width K L)
include w

theorem large_cof : #K < Order.cof L := by
  rw [w.cof_eq, ← w.pow]
  exact cantor _

theorem large_cof_ne : Order.cof L ≠ ℵ₀ := (w.infinite.trans_lt w.large_cof).ne'

theorem embeds (δ : L) : Nonempty (Iio δ ↪ K) := (Cardinal.le_def _ _).mp (w.segment δ)

/-- One code names a full array restricted to a bounded initial segment. -/
theorem enumerate :
    ∃ X : L → ℕ → K → L → Prop, ∀ Z : ℕ → K → L → Prop, ∀ a : L,
      ∃ b : L, ∀ n i, ∀ y < a, X b n i y = Z n i y := by
  classical
  have hpow := w.pow
  have aleph0_le_K := w.infinite
  have hj : ℵ₀ ≤ #L := aleph0_le_K.trans ((cantor _).le.trans_eq hpow)
  have : Nonempty L := mk_ne_zero_iff.mp (aleph0_pos.trans_le hj).ne'
  have hm : #L ^ #K = #L := by rw [← hpow, ← power_mul, mul_eq_self aleph0_le_K]
  have he : #(L × (ℕ → K → K → Prop)) ≤ #L := by
    simp only [mk_prod, mk_arrow, lift_id, mk_Prop, hpow, hm, mk_nat]
    exact (mul_le_mul' le_rfl
      (power_le_power_left (aleph0_pos.trans_le hj).ne' aleph0_le_K)).trans_eq
      (by rw [hm, mul_eq_self hj])
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let f (a : L) := Classical.choice (w.embeds a)
  let read (p : L × (ℕ → K → K → Prop)) (n : ℕ) (i : K) (y : L) :=
    if h : y < p.1 then p.2 n i (f p.1 ⟨y, h⟩) else False
  refine ⟨fun b ↦ read (Function.invFun e b), fun Z a ↦ ?_⟩
  let g (n : ℕ) (i : K) :=
    Function.extend (f a) (fun y ↦ Z n i y.val) (fun _ ↦ False)
  refine ⟨e (a, g), fun n i y hy ↦ ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun e.injective]
  simp only [read, hy, dite_true, g, (f a).injective.extend_apply]

/-- Split the pairs below any cut into countably many small sets. -/
theorem lists :
    ∃ D : L → ℕ → Set (L × L), (∀ a n, #(D a n) < #K) ∧
      ∀ a, ∀ x < a, ∀ y < a, ∃ n, (x, y) ∈ D a n := by
  obtain ⟨b, hb, hcov⟩ := w.cuts
  have hc (a : L) : Nonempty ((Iio a × Iio a) ↪ K) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_prod, lift_id]
    exact (mul_le_mul' (w.segment a) (w.segment a)).trans_eq (mul_eq_self w.infinite)
  let f (a : L) := Classical.choice (hc a)
  let u (a : L) (p : Iio a × Iio a) : L × L := (p.1.val, p.2.val)
  refine ⟨fun a n ↦ u a '' ((f a) ⁻¹' b n), fun a n ↦ ?_, fun a x hx y hy ↦ ?_⟩
  · refine mk_image_le.trans_lt (lt_of_le_of_lt ?_ (hb n))
    let g : ((f a) ⁻¹' b n) → b n := fun x ↦ ⟨f a x.val, x.property⟩
    exact mk_le_of_injective (f := g) fun _ _ he ↦
      Subtype.ext ((f a).injective (congrArg Subtype.val he))
  · let p : Iio a × Iio a := (⟨x, hx⟩, ⟨y, hy⟩)
    obtain ⟨n, hn⟩ := hcov (f a p)
    exact ⟨n, p, hn, rfl⟩

/-- On a stationary set of cuts of uncountable cofinality, short lists can
guess arbitrarily long initial segments of every array. -/
theorem guess_segments {S : Set L}
    (hs : IsStationary S) (hc : ∀ δ ∈ S, ℵ₀ < cof (Iio δ)) :
    ∃ D : L → Set (L × L), (∀ a, #(D a) < #K) ∧
      ∃ W : L → K → L → Prop, ∀ Z : K → L → Prop, IsStationary
        {a | a ∈ S ∧ ∀ x < a, ∃ p ∈ D a, x < p.1 ∧
          ∀ i, ∀ y < p.1, W p.2 i y = Z i y} := by
  classical
  obtain ⟨X, hx⟩ := w.enumerate
  obtain ⟨D, hd, hcover⟩ := w.lists
  by_contra hn
  have bad (n : ℕ) : ∃ Z : K → L → Prop, ∃ C, IsClub C ∧
      Disjoint {a | a ∈ S ∧ ∀ x < a, ∃ p ∈ D a n, x < p.1 ∧
        ∀ i, ∀ y < p.1, X p.2 n i y = Z i y} C := by
    by_contra! he
    refine hn ⟨_, fun a ↦ hd a n, fun b ↦ X b n, fun Z ↦ ?_⟩
    by_contra h'
    obtain ⟨C, hC, hdis⟩ := not_isStationary_iff.mp h'
    exact he Z C hC hdis
  choose Z C hC hdis using bad
  choose f hf using hx Z
  have : NoMaxOrder L := (noTopOrder_iff_noMaxOrder L).mp
    (cof_ne_one_iff.mp (one_lt_aleph0.trans (w.infinite.trans_lt w.large_cof)).ne')
  have := w.regular
  have hh := IsClub.diag w.large_cof_ne (fun a ↦ isClub_Ioi (f a))
  obtain ⟨a, ha, h₁, h₂⟩ := hs (hh.inter w.large_cof_ne
    (IsClub.iInter_of_countable w.large_cof_ne hC))
  let P (n : ℕ) : Set (Iio a) := {x | (x.val, f x.val) ∈ D a n}
  have hP : IsCofinal (⋃ n, P n) := by
    intro x
    obtain ⟨n, hn⟩ := hcover a x.val x.property (f x.val) (h₁ _ x.property)
    exact ⟨x, mem_iUnion.mpr ⟨n, hn⟩, le_rfl⟩
  obtain ⟨n, hn⟩ := isCofinal_of_isCofinal_iUnion hP (mk_nat.trans_lt (hc a ha))
  have : NoMaxOrder (Iio a) := (noTopOrder_iff_noMaxOrder _).mp
    (cof_ne_one_iff.mp (one_lt_aleph0.trans (hc a ha)).ne')
  refine disjoint_left.mp (hdis n) ⟨ha, fun x hx ↦ ?_⟩ (mem_iInter.mp h₂ n)
  obtain ⟨u, hu⟩ := exists_gt (⟨x, hx⟩ : Iio a)
  obtain ⟨v, hv, huv⟩ := hn u
  exact ⟨(v.val, f v.val), hv, hu.trans_le huv, hf v.val n⟩

variable [LinearOrder K] [WellFoundedLT K]

omit w [LinearOrder L] [WellFoundedLT L] [WellFoundedLT K] in
/-- A list of fewer than #K entries cannot have a first failure at every test.
This does not require a bound on the set of first failures. -/
theorem survives {D : Set (L × L)} (hd : #D < #K)
    (R : (L × L) → K → Prop) :
    ∃ i, ∀ p ∈ D, (∀ j < i, R p j) → R p i := by
  by_contra! h
  choose p hp hprev hfail using h
  have hinj : Function.Injective (fun i ↦ (⟨p i, hp i⟩ : D)) := by
    intro i j he
    have hpij : p i = p j := congrArg Subtype.val he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hfail i (hpij ▸ hprev j i hij)).elim
    · exact hij
    · exact (hfail j (hpij ▸ hprev i j hij)).elim
  exact hd.not_ge (mk_le_of_injective hinj)

/-- Predict a Boolean value by asking if a candidate passing all earlier tests
assigns that value to the current position. -/
def predict (D : L → Set (L × L)) (W : L → K → L → Prop)
    (i : K) (v : ∀ j, j < i → L → Prop) (a x : L) : Prop :=
  ∃ p ∈ D a, x < p.1 ∧ (∀ j (h : j < i), ∀ y < p.1, W p.2 j y = v j h y) ∧ W p.2 i x

/-- Recursively test proposed predictors against counterexamples. A cut with a
correct list has some test at which the proposed prediction must succeed. -/
theorem guess {S : Set L}
    (hs : IsStationary S) (hc : ∀ δ ∈ S, ℵ₀ < cof (Iio δ)) :
    ∃ d : L → L → Prop, ∀ f : L → Prop,
      IsStationary {a | a ∈ S ∧ ∀ x < a, d a x = f x} := by
  classical
  obtain ⟨D, hd, W, hw⟩ := w.guess_segments hs hc
  by_contra! hn
  choose g hg using hn
  let step (i : K) (v : ∀ j, j < i → L → Prop) := g (predict D W i v)
  let Z := wellFounded_lt.fix (C := fun _ : K ↦ L → Prop) step
  have hbad (i : K) : ¬ IsStationary
      {a | a ∈ S ∧ ∀ x < a, predict D W i (fun j _ ↦ Z j) a x = Z i x} := by
    have hz : Z i = step i (fun j _ ↦ Z j) := WellFounded.fix_eq _ _ _
    rw [hz]
    exact hg _
  choose C hC hdis using fun i ↦ not_isStationary_iff.mp (hbad i)
  obtain ⟨a, ⟨ha, hgood⟩, haC⟩ := hw Z (IsClub.iInter w.large_cof_ne
    (by simpa only [lift_id] using w.large_cof) hC)
  obtain ⟨i, hi⟩ := survives (hd a) (fun p j ↦ ∀ y < p.1, W p.2 j y = Z j y)
  refine disjoint_left.mp (hdis i) ⟨ha, fun x hx ↦ propext ?_⟩ (mem_iInter.mp haC i)
  constructor
  · rintro ⟨p, hp, hxp, hprev, hp'⟩
    exact (hi p hp hprev x hxp).mp hp'
  · intro hzx
    obtain ⟨p, hp, hxp, he⟩ := hgood x hx
    exact ⟨p, hp, hxp, fun j _ ↦ he j, (he i x hxp).mpr hzx⟩

omit [LinearOrder K] [WellFoundedLT K] in
/-- Shelah's diamond on any stationary set of cuts of uncountable cofinality. -/
theorem diamond {S : Set L} (hs : IsStationary S) (hc : ∀ δ ∈ S, ℵ₀ < Order.cof (Iio δ)) :
    ∃ g : L → Set L, ∀ A : Set L, IsStationary {δ | δ ∈ S ∧ g δ = A ∩ Iio δ} := by
  classical
  let : LinearOrder K := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT K := (WellOrderingRel.isWellOrder (α := K)).wf
  obtain ⟨d, hd⟩ := w.guess hs hc
  refine ⟨fun a ↦ {x | d a x ∧ x < a}, fun A ↦ (hd (· ∈ A)).mono ?_⟩
  rintro a ⟨ha, he⟩
  refine ⟨ha, Set.ext fun x ↦ ?_⟩
  exact ⟨fun ⟨hx, hx'⟩ ↦ ⟨(he x hx').mp hx, hx'⟩,
    fun ⟨hx, hx'⟩ ↦ ⟨(he x hx').mpr hx, hx'⟩⟩

end Width

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
