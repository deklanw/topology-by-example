/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.Gluing

/-!
# A diagonal obstruction to gluing on deleted Fort cubes

For two infinite factors and an uncountable third factor, mark a countable diagonal
in the first two coordinates over one of two uncountable parts of the third.
The mark is clopen wherever one of the first two coordinates and the third are finite.

On the first chart a clopen label cannot distinguish suitably chosen values of the
third coordinate on countably many test points. On the third chart, two sequences
approaching the same limit eventually have the same label. Together these constraints
prevent the labels from recovering the mark by symmetric difference.

This file was written by Codex (OpenAI's AI model) working under the direction of
Deklan Webster.
-/

open Cardinal Filter OnePoint Set Topology

namespace TopologyByExample.OpenProblems.CondensedTopology

namespace FortDiagonal

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  [DiscreteTopology A] [DiscreteTopology B]

/-- Local constancy of membership characterizes clopen subsets. -/
private theorem clopen_iff_local {s : Set X} :
    IsClopen s ↔ ∀ x : X, ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s := by
  constructor
  · intro hs x
    by_cases hx : x ∈ s
    · exact (hs.2.eventually_mem hx).mono fun _ hy ↦ iff_of_true hy hx
    · exact (hs.1.isOpen_compl.eventually_mem hx).mono fun _ hy ↦ iff_of_false hy hx
  · intro h
    constructor
    · refine ⟨isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
      exact (h x).mono fun _ hy ↦ mt hy.mp hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx ↦ (h x).mono fun _ hy ↦ hy.mpr hx

/-- Near a point with a finite coordinate that coordinate stays fixed. -/
private theorem eventually_fixed {f : X → OnePoint A} (hf : Continuous f) {x : X}
    (hx : f x ≠ ∞) : ∀ᶠ y in 𝓝 x, f y = f x := by
  refine hf.continuousAt.eventually (p := fun z ↦ z = f x) ?_
  obtain ⟨a, ha⟩ := ne_infty_iff_exists.mp hx
  rw [← ha, nhds_coe_eq, nhds_discrete, map_pure]
  exact eventually_pure.mpr rfl

/-- The diagonal determined by two injections has locally constant membership as
soon as the first coordinate is finite. -/
private theorem eventually_diagonal (a : ℕ ↪ A) (b : ℕ ↪ B)
    {f : X → OnePoint A} {g : X → OnePoint B} (hf : Continuous f) (hg : Continuous g)
    {x : X} (hx : f x ≠ ∞) :
    ∀ᶠ y in 𝓝 x, (∃ n, f y = ↑(a n) ∧ g y = ↑(b n)) ↔
      ∃ n, f x = ↑(a n) ∧ g x = ↑(b n) := by
  by_cases h : ∃ n, f x = ↑(a n)
  · obtain ⟨n, hn⟩ := h
    have hg' : ∀ᶠ y in 𝓝 x, g y = ↑(b n) ↔ g x = ↑(b n) := by
      by_cases hgb : g x = ↑(b n)
      · have hn' : g x ≠ ∞ := hgb ▸ coe_ne_infty _
        exact (eventually_fixed hg hn').mono fun _ hy ↦ by rw [hy]
      · exact (hg.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hgb)).mono
          fun _ hy ↦ iff_of_false hy hgb
    have he (m : ℕ) (hm : f x = ↑(a m)) : m = n :=
      a.injective (coe_injective (hm.symm.trans hn))
    filter_upwards [eventually_fixed hf hx, hg'] with y hy heq
    rw [hy]
    constructor
    · rintro ⟨m, hm, hm'⟩
      exact ⟨n, hn, heq.mp ((he m hm) ▸ hm')⟩
    · rintro ⟨m, hm, hm'⟩
      exact ⟨n, hn, heq.mpr ((he m hm) ▸ hm')⟩
  · filter_upwards [eventually_fixed hf hx] with y hy
    rw [hy]
    exact iff_of_false (fun ⟨n, hn, _⟩ ↦ h ⟨n, hn⟩) (fun ⟨n, hn, _⟩ ↦ h ⟨n, hn⟩)

variable {κ : Fin 3 → Cardinal.{0}}

/-- The discrete space before adjoining infinity in coordinate `i`. -/
private abbrev Disc (κ : Fin 3 → Cardinal.{0}) (i : Fin 3) :=
  WithDiscreteTopology (InitialOrdinal (κ i))

/-- The marked diagonal over a prescribed set of finite third coordinates. -/
private def mark (a : ℕ ↪ Disc κ 0) (b : ℕ ↪ Disc κ 1) (S : Set (Disc κ 2)) :
    Set (MixedDeletedFortCube κ) :=
  {x | (∃ n, x.val 0 = ↑(a n) ∧ x.val 1 = ↑(b n)) ∧ ∃ c ∈ S, x.val 2 = ↑c}

/-- The mark is clopen in either of the two overlaps that involve the third chart. -/
private theorem clopen_mark (a : ℕ ↪ Disc κ 0) (b : ℕ ↪ Disc κ 1) (S : Set (Disc κ 2))
    {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    ClopenIn (fortChart κ i ∩ fortChart κ 2) (mark a b S) := by
  constructor
  · rintro x ⟨⟨n, hn, hm⟩, c, _, hc⟩
    refine ⟨?_, ne_of_eq_of_ne hc (coe_ne_infty c)⟩
    rcases hi with rfl | rfl
    · exact ne_of_eq_of_ne hn (coe_ne_infty (a n))
    · exact ne_of_eq_of_ne hm (coe_ne_infty (b n))
  · let U := fortChart κ i ∩ fortChart κ 2
    let f (j : Fin 3) (x : U) := x.val.val j
    have hf (j : Fin 3) : Continuous (f j) :=
      (continuous_apply j).comp (continuous_subtypeVal.comp continuous_subtypeVal)
    refine clopen_iff_local.mpr fun x ↦ ?_
    have hdiag : ∀ᶠ y in 𝓝 x, (∃ n, f 0 y = ↑(a n) ∧ f 1 y = ↑(b n)) ↔
        ∃ n, f 0 x = ↑(a n) ∧ f 1 x = ↑(b n) := by
      rcases hi with rfl | rfl
      · exact eventually_diagonal a b (hf 0) (hf 1) x.property.1
      · simpa only [and_comm] using eventually_diagonal b a (hf 1) (hf 0) x.property.1
    filter_upwards [hdiag, eventually_fixed (hf 2) x.property.2] with y hd ht
    refine and_congr hd ?_
    change (∃ c ∈ S, f 2 y = ↑c) ↔ ∃ c ∈ S, f 2 x = ↑c
    rw [ht]

/-- A point of the deleted cube given in coordinates. -/
private def point (x : OnePoint (Disc κ 0)) (y : OnePoint (Disc κ 1))
    (z : OnePoint (Disc κ 2)) (h : x ≠ ∞ ∨ z ≠ ∞) : MixedDeletedFortCube κ :=
  ⟨Fin.cases x (Fin.cases y (Fin.cases z fun i ↦ Fin.elim0 i)),
    by exact h.elim (fun hx ↦ ⟨0, hx⟩) (fun hz ↦ ⟨2, hz⟩)⟩

/-- Along a converging family in a chart, any clopen label eventually takes
the value at the limit. -/
private theorem eventually_label {I : Type} {l : Filter I} {U C : Set X}
    (hc : ClopenIn U C) {f : I → X} {x : X} (hf : Tendsto f l (𝓝 x))
    (hU : ∀ i, f i ∈ U) (hx : x ∈ U) :
    ∀ᶠ i in l, f i ∈ C ↔ x ∈ C := by
  have ht : Tendsto (fun i ↦ (⟨f i, hU i⟩ : U)) l (𝓝 ⟨x, hx⟩) :=
    tendsto_subtype_rng.mpr hf
  exact ht.eventually (clopen_iff_local.mp hc.2 _)

/-- An injective family in a discrete factor escapes to infinity. -/
private theorem tendsto_infty {I : Type} {f : I → A} (hf : Function.Injective f) :
    Tendsto (fun i ↦ (↑(f i) : OnePoint A)) cofinite (𝓝 ∞) := by
  have ht : Tendsto ((↑) : A → OnePoint A) cofinite (𝓝 ∞) :=
    (continuous_iff_from_discrete (id : OnePoint A → OnePoint A)).mp continuous_id
  exact ht.comp hf.tendsto_cofinite

/-- For fixed first and second coordinates, an injection into the third factor
eventually gives the label at infinity on the first chart. -/
private theorem first_label {C : Set (MixedDeletedFortCube κ)}
    (hc : ClopenIn (fortChart κ 0) C) (x : Disc κ 0) (y : OnePoint (Disc κ 1))
    (e : Disc κ 2 ↪ Disc κ 2) :
    ∀ᶠ i in cofinite, point x y (e i) (.inl (coe_ne_infty x)) ∈ C ↔
      point x y ∞ (.inl (coe_ne_infty x)) ∈ C := by
  refine eventually_label hc ?_ (fun _ ↦ coe_ne_infty x) (coe_ne_infty x)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_infty e.injective

/-- Comparing the diagonal with a sequence having second coordinate infinity
in a fixed slice of the third chart. Both sequences have the same limit. -/
private theorem third_label {C : Set (MixedDeletedFortCube κ)}
    (hc : ClopenIn (fortChart κ 2) C) (a : ℕ ↪ Disc κ 0) (b : ℕ ↪ Disc κ 1)
    (c : Disc κ 2) :
    ∀ᶠ n in cofinite, point (a n) (b n) c (.inr (coe_ne_infty c)) ∈ C ↔
      point (a n) ∞ c (.inr (coe_ne_infty c)) ∈ C := by
  have h (y : ℕ → OnePoint (Disc κ 1)) (hy : Tendsto y cofinite (𝓝 ∞)) :
      ∀ᶠ n in cofinite, point (a n) (y n) c (.inr (coe_ne_infty c)) ∈ C ↔
        point ∞ ∞ c (.inr (coe_ne_infty c)) ∈ C := by
    refine eventually_label hc ?_ (fun _ ↦ coe_ne_infty c) (coe_ne_infty c)
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_infty a.injective
    · exact hy
    · exact tendsto_const_nhds
  filter_upwards [h _ (tendsto_infty b.injective), h _ tendsto_const_nhds] with n hn hm
  exact hn.trans hm.symm

/-- A countable family of cofinite conditions on an uncountable set can be met
simultaneously. -/
private theorem exists_all_of_cofinite {I : Type} [Uncountable I] {P : ℕ → I → Prop}
    (h : ∀ n, ∀ᶠ i in cofinite, P n i) : ∃ i, ∀ n, P n i := by
  have hc : (⋃ n, {i | ¬ P n i}).Countable :=
    countable_iUnion fun n ↦ (mem_cofinite.mp (h n)).countable
  by_contra! hf
  apply not_countable_univ (α := I)
  refine hc.mono fun i _ ↦ ?_
  obtain ⟨n, hn⟩ := hf i
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- If the second label agrees at two points and the second point is unmarked,
the first point is marked precisely when their first labels differ. -/
private theorem compare_labels {Y : Type} {M U C D : Set Y} {x y : Y}
    (h : M = symmDiff C D ∩ U) (hx : x ∈ U) (hy : y ∈ U) (hm : y ∉ M)
    (hd : x ∈ D ↔ y ∈ D) : x ∈ M ↔ ¬ (x ∈ C ↔ y ∈ C) := by
  rw [h, mem_inter_iff, and_iff_left hx, mem_symmDiff, hd]
  rw [h, mem_inter_iff, and_iff_left hy, mem_symmDiff] at hm
  tauto

/-- Every injective family of third coordinates contains one whose membership
in `S` is read off eventually by the first label at third coordinate infinity. -/
private theorem read_mark [Uncountable (Disc κ 2)] {a : ℕ ↪ Disc κ 0}
    {b : ℕ ↪ Disc κ 1} {S : Set (Disc κ 2)} {C D : Set (MixedDeletedFortCube κ)}
    (hc : ClopenIn (fortChart κ 0) C) (hd : ClopenIn (fortChart κ 2) D)
    (h : mark a b S = symmDiff C D ∩ (fortChart κ 0 ∩ fortChart κ 2))
    (e : Disc κ 2 ↪ Disc κ 2) :
    ∃ i, ∀ᶠ n in cofinite, e i ∈ S ↔
      ¬ (point (a n) (b n) ∞ (.inl (coe_ne_infty _)) ∈ C ↔
          point (a n) ∞ ∞ (.inl (coe_ne_infty _)) ∈ C) := by
  obtain ⟨i, hi⟩ := exists_all_of_cofinite fun n ↦
    (first_label hc (a n) (b n) e).and (first_label hc (a n) ∞ e)
  refine ⟨i, ?_⟩
  filter_upwards [third_label hd a b (e i)] with n hn
  have hm : e i ∈ S ↔ point (a n) (b n) (e i) (.inl (coe_ne_infty _)) ∈ mark a b S := by
    refine ⟨fun hs ↦ ⟨⟨n, rfl, rfl⟩, e i, hs, rfl⟩, ?_⟩
    rintro ⟨_, c, hc', he⟩
    have he' : e i = c := coe_injective he
    exact he' ▸ hc'
  refine hm.trans ((compare_labels h ⟨coe_ne_infty _, coe_ne_infty _⟩
      ⟨coe_ne_infty _, coe_ne_infty _⟩ ?_ hn).trans ?_)
  · rintro ⟨⟨m, _, he⟩, _⟩
    exact coe_ne_infty (b m) he.symm
  · exact not_congr (iff_congr (hi n).1 (hi n).2)

/-- The underlying set of each discrete factor has the prescribed cardinality. -/
private theorem mk_disc (i : Fin 3) : #(Disc κ i) = κ i :=
  (mk_congr (WithTopology.equiv _ _)).trans InitialOrdinal.cardinality

end FortDiagonal

open FortDiagonal

/-- Binary clopen gluing fails on the deleted product of two infinite Fort spaces
and an uncountable Fort space. -/
public theorem not_fortCubeClopenGluing {κ : Fin 3 → Cardinal.{0}} (h₀ : ℵ₀ ≤ κ 0)
    (h₁ : ℵ₀ ≤ κ 1) (h₂ : ℵ₀ < κ 2) : ¬ FortCubeClopenGluing κ := by
  obtain ⟨a⟩ := (Cardinal.le_def ℕ (Disc κ 0)).mp (by rw [mk_nat, mk_disc]; exact h₀)
  obtain ⟨b⟩ := (Cardinal.le_def ℕ (Disc κ 1)).mp (by rw [mk_nat, mk_disc]; exact h₁)
  have : Uncountable (Disc κ 2) := aleph0_lt_mk_iff.mp (by rw [mk_disc]; exact h₂)
  have hsum : #(Disc κ 2 ⊕ Disc κ 2) = #(Disc κ 2) := add_mk_eq_self
  obtain ⟨e⟩ := Cardinal.eq.mp hsum
  let l : Disc κ 2 ↪ Disc κ 2 := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  let r : Disc κ 2 ↪ Disc κ 2 := ⟨e ∘ Sum.inr, e.injective.comp Sum.inr_injective⟩
  let M := mark a b (range l)
  intro hg
  obtain ⟨B, hB, _, he, _⟩ := hg ∅ M M ⟨empty_subset _, isClopen_empty⟩
    (clopen_mark a b _ (.inl rfl)) (clopen_mark a b _ (.inr rfl))
    (by rw [show symmDiff ∅ M = M from bot_symmDiff M])
  obtain ⟨i, hi⟩ := read_mark (hB 0) (hB 2) he l
  obtain ⟨j, hj⟩ := read_mark (hB 0) (hB 2) he r
  obtain ⟨n, hn, hm⟩ := (hi.and hj).exists
  obtain ⟨k, hk⟩ := hm.mpr (hn.mp (mem_range_self i))
  exact Sum.inl_ne_inr (e.injective (show e (Sum.inl k) = e (Sum.inr j) from hk))

/-- TBE-OP-11788, the tuple `(ℵ₁, ℵ₂, ℵ₂)`. -/
public theorem not_fortCubeGluing122 : ¬ FortCubeGluing122 :=
  not_fortCubeClopenGluing (κ := ![aleph 1, aleph 2, aleph 2])
    (aleph0_le_aleph 1) (aleph0_le_aleph 2) (aleph0_lt_aleph.mpr (by norm_num : 0 < (2 : Ordinal)))

/-- TBE-OP-11789, the tuple `(ℵ₂, ℵ₂, ℵ₂)`. -/
public theorem not_fortCubeGluing222 : ¬ FortCubeGluing222 :=
  not_fortCubeClopenGluing (κ := ![aleph 2, aleph 2, aleph 2])
    (aleph0_le_aleph 2) (aleph0_le_aleph 2) (aleph0_lt_aleph.mpr (by norm_num : 0 < (2 : Ordinal)))

/-- TBE-OP-11790, the tuple `(ℵ₁, ℵ₂, ℵ₃)`. -/
public theorem not_fortCubeGluing123 : ¬ FortCubeGluing123 :=
  not_fortCubeClopenGluing (κ := ![aleph 1, aleph 2, aleph 3])
    (aleph0_le_aleph 1) (aleph0_le_aleph 2) (aleph0_lt_aleph.mpr (by norm_num : 0 < (3 : Ordinal)))

end TopologyByExample.OpenProblems.CondensedTopology
