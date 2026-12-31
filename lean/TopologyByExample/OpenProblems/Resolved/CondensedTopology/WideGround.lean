/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideCovering

/-!
# A strong limit cardinal of countable cofinality above a supercompact cardinal

Let `κ` be supercompact. We take the least strong limit cardinal `μ` above `κ`
of the form `sup c n`, where `c (n + 1)` has at least as many elements as the
power set of `c n`. Solovay's covering family shows that `μ` has only `μ⁺`
subsets, and that its subsets of size less than `κ` can be listed in order type
`μ⁺`. For every initial segment of such a list there is a countably infinite
subset of `μ` that has finite intersection with every member of the segment.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula

/-! ### The cuts -/

/-- The recursion step: add the cardinality of the power set of the union of the earlier values. -/
def cutStep (M : Set ZFSet.{u}) [TransitiveModel M] (κ r : ZFSet.{u}) : ZFSet.{u} :=
  (κ ∪ ZFSet.sUnion (ran r)) ∪ cardIn M (powersetIn M (κ ∪ ZFSet.sUnion (ran r)))

/-- The increasing sequence of ordinals obtained by iterating power sets above `κ`. -/
def cut (M : Set ZFSet.{u}) [TransitiveModel M] (κ n : ZFSet.{u}) : ZFSet.{u} :=
  wfRec (fun _ r ↦ cutStep M κ r) n

variable {M : Set ZFSet.{u}} [TransitiveModel M] {κ : ZFSet.{u}}

theorem base_mem (hκ : κ ∈ M) {r : ZFSet.{u}} (hr : r ∈ M) : κ ∪ ZFSet.sUnion (ran r) ∈ M :=
  union_mem hκ (sUnion_mem (ran_mem hr))

theorem cutStep_mem (hκ : κ ∈ M) {r : ZFSet.{u}} (hr : r ∈ M) : cutStep M κ r ∈ M :=
  union_mem (base_mem hκ hr) (cardIn_mem (powersetIn_mem (base_mem hκ hr)))

theorem definable_cutStep (hκ : κ ∈ M) : Definable3 M fun _ r y ↦ y = cutStep M κ r := by
  have h : Definable3 M fun _ r y ↦ ∃ s ∈ M, ∃ p ∈ M, ∃ c ∈ M,
      s = κ ∪ ZFSet.sUnion (ran r) ∧ p = powersetIn M s ∧ c = cardIn M p ∧ y = s ∪ c := by
    zfdef [definable2_cardIn]
  refine DefinablePred.of_iff h fun ρ hρ ↦ ?_
  have hr := hρ 1
  constructor
  · rintro ⟨_, -, _, -, _, -, rfl, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, base_mem hκ hr, _, powersetIn_mem (base_mem hκ hr), _,
      cardIn_mem (powersetIn_mem (base_mem hκ hr)), rfl, rfl, rfl, h⟩

theorem cut_mem (hκ : κ ∈ M) {n : ZFSet.{u}} (hn : n ∈ M) : cut M κ n ∈ M :=
  wfRec_mem (fun _ _ _ hr ↦ cutStep_mem hκ hr) (definable_cutStep hκ) hn

theorem definable_cut (hκ : κ ∈ M) : Definable2 M fun n y ↦ y = cut M κ n :=
  wfRec_definable (fun _ _ _ hr ↦ cutStep_mem hκ hr) (definable_cutStep hκ)

theorem graph_mem (hκ : κ ∈ M) {n : ZFSet.{u}} (hn : n ∈ M) :
    wfRecGraph (fun _ r ↦ cutStep M κ r) n ∈ M :=
  wfRecGraph_mem (fun _ _ _ hr ↦ cutStep_mem hκ hr) (definable_cutStep hκ) hn

theorem mem_ran_graph {n x : ZFSet.{u}} :
    x ∈ ran (wfRecGraph (fun _ r ↦ cutStep M κ r) n) ↔ ∃ m ∈ n, x = cut M κ m := by
  rw [mem_ran]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨m', hm', he⟩ := mem_wfRecGraph.mp hm
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨m, hm', rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, mem_wfRecGraph.mpr ⟨m, hm, rfl⟩⟩

theorem isOrdinal_cut (hκ : κ ∈ M) (hκo : κ.IsOrdinal) {n : ZFSet.{u}} (hn : n ∈ M) :
    (cut M κ n).IsOrdinal := by
  induction n using ZFSet.inductionOn with
  | h n ih =>
    have hr := graph_mem (M := M) hκ hn
    rw [cut, wfRec_eq]
    refine isOrdinal_union (isOrdinal_union hκo (isOrdinal_sUnion fun x hx ↦ ?_))
      (isOrdinal_cardIn (powersetIn_mem (base_mem hκ hr)))
    obtain ⟨m, hm, rfl⟩ := mem_ran_graph.mp hx
    exact ih m hm (trans hn hm)

theorem base_subset_cut (n : ZFSet.{u}) : κ ⊆ cut M κ n := by
  rw [cut, wfRec_eq]
  exact fun x hx ↦ ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr (.inl hx)))

theorem cut_subset {m n : ZFSet.{u}} (hm : m ∈ n) : cut M κ m ⊆ cut M κ n := by
  intro x hx
  rw [cut, wfRec_eq]
  exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr (.inr
    (ZFSet.mem_sUnion.mpr ⟨_, mem_ran_graph.mpr ⟨m, hm, rfl⟩, hx⟩))))

theorem hasInjectionIn_powersetIn_cut (hκ : κ ∈ M) {m n : ZFSet.{u}} (hn : n ∈ M) (hm : m ∈ n) :
    HasInjectionIn M (powersetIn M (cut M κ m)) (cut M κ n) := by
  have hr := graph_mem (M := M) hκ hn
  have hb := base_mem hκ hr
  have hc := cut_mem (M := M) hκ (trans hn hm)
  refine hasInjectionIn_trans (powersetIn_mem hc) (powersetIn_mem hb) (cut_mem hκ hn)
    (hasInjectionIn_powersetIn_of_hasInjectionIn hc hb (hasInjectionIn_of_subset hc fun x hx ↦
      ZFSet.mem_union.mpr (.inr (ZFSet.mem_sUnion.mpr
        ⟨_, mem_ran_graph.mpr ⟨m, hm, rfl⟩, hx⟩)))) ?_
  refine hasInjectionIn_trans (powersetIn_mem hb) (cardIn_mem (powersetIn_mem hb)) (cut_mem hκ hn)
    (hasInjectionIn_cardIn (powersetIn_mem hb))
    (hasInjectionIn_of_subset (cardIn_mem (powersetIn_mem hb)) fun x hx ↦ ?_)
  rw [cut, wfRec_eq]
  exact ZFSet.mem_union.mpr (.inr hx)

/-! ### The strong limit cardinal -/

/-- A cardinal `μ` above `κ` with an increasing sequence `D` of cuts, indexed by the natural
numbers, such that the power set of each cut is no larger than the next cut. -/
structure Cuts (M : Set ZFSet.{u}) [TransitiveModel M] (κ μ D : ZFSet.{u}) : Prop where
  mem : μ ∈ M
  seq : D ∈ M
  card : IsCardinalIn M μ
  func : IsFunction D
  dom : dom D = ZFSet.omega
  base : ∀ n ∈ ZFSet.omega, κ ⊆ apply D n
  sub : ∀ n ∈ ZFSet.omega, apply D n ⊆ μ
  lt : ∀ n ∈ ZFSet.omega, apply D n ∈ μ
  mono : ∀ n ∈ ZFSet.omega, ∀ m ∈ n, apply D m ⊆ apply D n
  cover : ∀ x ∈ μ, ∃ n ∈ ZFSet.omega, x ∈ apply D n
  pow : ∀ n ∈ ZFSet.omega, ∀ m ∈ n,
    HasInjectionIn M (powersetIn M (apply D m)) (apply D n)

theorem exists_cuts (hκ : κ ∈ M) (hκo : κ.IsOrdinal) : ∃ μ D, Cuts M κ μ D := by
  obtain ⟨D, hD, hDf, hDd, hDa⟩ := mkFuncIn_mem (M := M) omega_mem
    (fun n hn ↦ cut_mem hκ (trans omega_mem hn)) (definable_cut hκ)
  have hn {n : ZFSet.{u}} (h : n ∈ ZFSet.omega) : n ∈ M := trans omega_mem h
  have hsub : ∀ n ∈ ZFSet.omega, apply D n ⊆ ZFSet.sUnion (ran D) := fun n h x hx ↦
    ZFSet.mem_sUnion.mpr ⟨_, (mem_ran_iff hDf).mpr ⟨n, hDd ▸ h, rfl⟩, hx⟩
  have hcov : ∀ x ∈ ZFSet.sUnion (ran D), ∃ n ∈ ZFSet.omega, x ∈ apply D n := fun x hx ↦ by
    obtain ⟨_, hy, hx⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨n, h, rfl⟩ := (mem_ran_iff hDf).mp hy
    exact ⟨n, hDd ▸ h, hx⟩
  have hmu : ZFSet.sUnion (ran D) ∈ M := sUnion_mem (ran_mem hD)
  have hpow : ∀ n ∈ ZFSet.omega, ∀ m ∈ n,
      HasInjectionIn M (powersetIn M (apply D m)) (apply D n) := fun n h m hm ↦ by
    rw [hDa n h, hDa m (isOrdinal_omega.isTransitive.mem_trans hm h)]
    exact hasInjectionIn_powersetIn_cut hκ (hn h) hm
  have hmo : (ZFSet.sUnion (ran D)).IsOrdinal := isOrdinal_sUnion fun x hx ↦ by
    obtain ⟨n, h, rfl⟩ := (mem_ran_iff hDf).mp hx
    rw [hDd] at h
    exact hDa n h ▸ isOrdinal_cut hκ hκo (hn h)
  have hno : ∀ n ∈ ZFSet.omega, ¬ HasInjectionIn M (ZFSet.sUnion (ran D)) (apply D n) :=
    fun n h hi ↦ by
      have hs := ZFSet.omega_succ h
      have hDn := apply_mem hD (hn h)
      have hDs := apply_mem hD (hn hs)
      exact not_hasInjectionIn_powersetIn hDn (hasInjectionIn_trans (powersetIn_mem hDn) hmu hDn
        (hasInjectionIn_trans (powersetIn_mem hDn) hDs hmu (hpow _ hs n (ZFSet.mem_insert n n))
          (hasInjectionIn_of_subset hDs (hsub _ hs))) hi)
  refine ⟨ZFSet.sUnion (ran D), D, hmu, hD, ⟨hmo, fun α hα hi ↦ ?_⟩,
    hDf, hDd, fun n h ↦ hDa n h ▸ base_subset_cut n, hsub, fun n h ↦ ?_, fun n h m hm ↦ ?_,
    hcov, hpow⟩
  · obtain ⟨n, h, hαn⟩ := hcov α hα
    have ho : (apply D n).IsOrdinal := hDa n h ▸ isOrdinal_cut hκ hκo (hn h)
    exact hno n h (hasInjectionIn_trans hmu (trans hmu hα) (apply_mem hD (hn h)) hi
      (hasInjectionIn_of_subset (trans hmu hα) (ho.isTransitive _ hαn)))
  · have ho : (apply D n).IsOrdinal := hDa n h ▸ isOrdinal_cut hκ hκo (hn h)
    exact (ho.mem_or_subset hmo).resolve_right fun hs ↦
      hno n h (hasInjectionIn_of_subset hmu hs)
  · rw [hDa n h, hDa m (isOrdinal_omega.isTransitive.mem_trans hm h)]
    exact cut_subset hm

namespace Cuts

variable {μ D : ZFSet.{u}} (c : Cuts M κ μ D)
include c

theorem base_subset : κ ⊆ μ := fun _ hx ↦
  c.sub ∅ ZFSet.omega_zero (c.base ∅ ZFSet.omega_zero hx)

theorem cut_mem {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega) : Forcing.apply D n ∈ M :=
  apply_mem c.seq (trans omega_mem hn)

/-- No cut has the size of `μ`. -/
theorem not_hasInjectionIn {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega) :
    ¬ HasInjectionIn M (Forcing.apply D (insert n n)) (Forcing.apply D n) := fun h ↦
  not_hasInjectionIn_powersetIn (c.cut_mem hn)
    (hasInjectionIn_trans (powersetIn_mem (c.cut_mem hn)) (c.cut_mem (ZFSet.omega_succ hn))
      (c.cut_mem hn) (c.pow _ (ZFSet.omega_succ hn) n (ZFSet.mem_insert n n)) h)

theorem not_hasInjectionIn_top {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega) :
    ¬ HasInjectionIn M μ (Forcing.apply D n) := fun h ↦
  c.not_hasInjectionIn hn (hasInjectionIn_trans (c.cut_mem (ZFSet.omega_succ hn)) c.mem
    (c.cut_mem hn) (hasInjectionIn_of_subset (c.cut_mem (ZFSet.omega_succ hn))
      (c.sub _ (ZFSet.omega_succ hn))) h)

/-- Every subset of `μ` is determined by a countable subset of `μ`. -/
theorem hasInjectionIn_powersetIn (hκ : κ ∈ M) (hω : ZFSet.omega ∈ κ) :
    HasInjectionIn M (powersetIn M μ) (pKappaLambdaIn M κ μ) := by
  have hμ := c.mem
  have hP := powersetIn_mem hμ
  have hωμ : ZFSet.omega ⊆ μ := (c.card.1.isTransitive _ (c.base_subset hω))
  obtain ⟨q, hq, hqi⟩ : HasInjectionIn M (ZFSet.prod ZFSet.omega μ) μ :=
    hasInjectionIn_prod_of_bounds hμ c.card hωμ omega_mem hμ
      (hasInjectionIn_of_subset omega_mem hωμ) (hasInjectionIn_refl hμ)
  obtain ⟨G, hG, hGf, hGi⟩ := exists_selector_of_definable (M := M) (I := ZFSet.omega)
    (B := powersetIn M (ZFSet.prod (powersetIn M μ) μ))
    (P := fun n g ↦ IsInjection (powersetIn M (Forcing.apply D n)) μ g) omega_mem
    (powersetIn_mem (prod_mem hP hμ)) (by have := c.seq; unfold IsInjection; zfdef) fun n hn ↦ by
      have hs := ZFSet.omega_succ hn
      obtain ⟨g, hg, hgi⟩ := hasInjectionIn_trans (powersetIn_mem (c.cut_mem hn))
        (c.cut_mem hs) hμ (c.pow _ hs n (ZFSet.mem_insert n n))
        (hasInjectionIn_of_subset (c.cut_mem hs) (c.sub _ hs))
      refine ⟨g, (mem_powersetIn (prod_mem hP hμ)).mpr ⟨hg, fun p hp ↦ ?_⟩, hgi⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hgi.1.1 hp)
      obtain ⟨hxM, hx⟩ := (mem_powersetIn (c.cut_mem hn)).mp hx
      exact ZFSet.pair_mem_prod.mpr
        ⟨(mem_powersetIn hμ).mpr ⟨hxM, fun _ h ↦ c.sub _ hn (hx h)⟩, hy⟩
  have hgi : ∀ n ∈ ZFSet.omega,
      IsInjection (powersetIn M (Forcing.apply D n)) μ (Forcing.apply G n) := hGi
  have hcut : ∀ B ∈ powersetIn M μ, ∀ n ∈ ZFSet.omega,
      B ∩ Forcing.apply D n ∈ powersetIn M (Forcing.apply D n) := fun B hB n hn ↦
    (mem_powersetIn (c.cut_mem hn)).mpr ⟨inter_mem (trans hP hB) (c.cut_mem hn),
      fun _ h ↦ (ZFSet.mem_inter.mp h).2⟩
  have hv : ∀ B ∈ powersetIn M μ, ∀ n ∈ ZFSet.omega,
      ZFSet.pair n (Forcing.apply (Forcing.apply G n) (B ∩ Forcing.apply D n)) ∈
        ZFSet.prod ZFSet.omega μ := fun B hB n hn ↦
    ZFSet.pair_mem_prod.mpr ⟨hn, apply_mem_codomain (hgi n hn).1 (hcut B hB n hn)⟩
  have hd := c.seq
  refine hasInjectionIn_of_selector (P := fun B y ↦ y ⊆ μ ∧ ∀ t ∈ μ, t ∈ y ↔ ∃ n ∈ ZFSet.omega,
    t = Forcing.apply q (ZFSet.pair n (Forcing.apply (Forcing.apply G n)
      (B ∩ Forcing.apply D n)))) hP (pKappaLambdaIn_mem hκ hμ) (by zfdef) (fun B hB ↦ ?_)
    fun B hB C hC y hy h₁ h₂ ↦ ?_
  · have hBM := trans hP hB
    have hy := sep_mem_of_definable (P := fun t ↦ ∃ n ∈ ZFSet.omega, t = Forcing.apply q
      (ZFSet.pair n (Forcing.apply (Forcing.apply G n) (B ∩ Forcing.apply D n)))) (by zfdef) hμ
    refine ⟨_, (mem_pKappaLambdaIn hμ).mpr ⟨hy, fun _ h ↦ (ZFSet.mem_sep.mp h).1, _, hω,
      ?_⟩, fun _ h ↦ (ZFSet.mem_sep.mp h).1, fun t ht ↦ ?_⟩
    · refine hasInjectionIn_of_selector (P := fun t n ↦ t = Forcing.apply q
        (ZFSet.pair n (Forcing.apply (Forcing.apply G n) (B ∩ Forcing.apply D n))))
        hy omega_mem (by zfdef) (fun t ht ↦ (ZFSet.mem_sep.mp ht).2)
        fun t _ t' _ n _ h h' ↦ h.trans h'.symm
    · rw [ZFSet.mem_sep]
      exact and_iff_right ht
  · have key : ∀ n ∈ ZFSet.omega, B ∩ Forcing.apply D n = C ∩ Forcing.apply D n := fun n hn ↦ by
      obtain ⟨m, hm, he⟩ := (h₂.2 _ (apply_mem_codomain hqi.1 (hv B hB n hn))).mp
        ((h₁.2 _ (apply_mem_codomain hqi.1 (hv B hB n hn))).mpr ⟨n, hn, rfl⟩)
      obtain ⟨rfl, he⟩ := ZFSet.pair_inj.mp (hqi.apply_inj (hv B hB n hn) (hv C hC m hm) he)
      exact (hgi n hn).apply_inj (hcut B hB n hn) (hcut C hC n hn) he
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨n, hn, hxn⟩ := c.cover x (((mem_powersetIn hμ).mp hB).2 hx)
      exact (ZFSet.mem_inter.mp (key n hn ▸ ZFSet.mem_inter.mpr ⟨hx, hxn⟩)).1
    · obtain ⟨n, hn, hxn⟩ := c.cover x (((mem_powersetIn hμ).mp hC).2 hx)
      exact (ZFSet.mem_inter.mp ((key n hn).symm ▸ ZFSet.mem_inter.mpr ⟨hx, hxn⟩)).1

/-- The subsets of `μ` of size less than `κ` can be listed in order type `μ⁺`. -/
theorem hasInjectionIn_pKappaLambdaIn (hk : IsSupercompactIn M κ) :
    HasInjectionIn M (pKappaLambdaIn M κ μ) (cardSuccIn M μ) := by
  have hμ := c.mem
  have hκ := hk.1
  have hL := cardSuccIn_mem hμ
  have hωμ : ZFSet.omega ⊆ μ := (c.card.1.isTransitive _ (c.base_subset hk.2.1))
  have hμL : μ ⊆ cardSuccIn M μ :=
    (isOrdinal_cardSuccIn hμ).isTransitive _ (mem_cardSuccIn_of_isOrdinal hμ c.card.1)
  have hkL : κ ⊆ cardSuccIn M μ := fun x hx ↦ hμL (c.base_subset hx)
  have hreg := isRegularCardinalIn_cardSuccIn hμ c.card hωμ
  obtain ⟨N, _, j, hj⟩ := exists_emb hk hL (isOrdinal_cardSuccIn hμ) hkL
  obtain ⟨F, hF, hFf, hFd, hFv, hFc⟩ := hj.exists_cofinal_family hκ hk.2.2.1.1.1
    (hk.2.2.1.1.1.isTransitive _ hk.2.1 ZFSet.omega_zero) hL hreg hkL
  have hX := pKappaLambdaIn_mem hκ hμ
  refine hasInjectionIn_of_cover (R := fun α y ↦ y ⊆ Forcing.apply F α) hL
    (isCardinalIn_cardSuccIn hμ) hreg.1.2.1 hX hL (hasInjectionIn_refl hL) (by zfdef)
    (fun y hy ↦ ?_) fun α hα ↦ ?_
  · obtain ⟨hyM, hyμ, hyκ⟩ := (mem_pKappaLambdaIn hμ).mp hy
    exact hFc y ((mem_pKappaLambdaIn hL).mpr ⟨hyM, fun _ h ↦ hμL (hyμ h), hyκ⟩)
  · obtain ⟨hyM, -, γ, hγ, hi⟩ := (mem_pKappaLambdaIn hL).mp (hFv α hα)
    have hγM := trans hκ hγ
    have hs : ZFSet.sep (fun y ↦ y ⊆ Forcing.apply F α) (pKappaLambdaIn M κ μ) ∈ M :=
      sep_mem_of_definable (by zfdef) hX
    have h₁ : HasInjectionIn M (ZFSet.sep (fun y ↦ y ⊆ Forcing.apply F α) (pKappaLambdaIn M κ μ))
        (powersetIn M (Forcing.apply F α)) :=
      hasInjectionIn_of_subset hs fun y hy ↦ (mem_powersetIn hyM).mpr
        ⟨trans hX (ZFSet.mem_sep.mp hy).1, (ZFSet.mem_sep.mp hy).2⟩
    refine hasInjectionIn_trans hs (powersetIn_mem hyM) hL h₁
      (hasInjectionIn_trans (powersetIn_mem hyM) (powersetIn_mem hγM) hL
        (hasInjectionIn_powersetIn_of_hasInjectionIn hyM hγM hi) ?_)
    exact hasInjectionIn_trans (powersetIn_mem hγM) hκ hL
      ((isStronglyInaccessibleIn_of_isSupercompactIn hk).2.2.1 γ hγ)
      (hasInjectionIn_of_subset hκ hkL)

theorem hasInjectionIn_powersetIn_cardSuccIn (hk : IsSupercompactIn M κ) :
    HasInjectionIn M (powersetIn M μ) (cardSuccIn M μ) :=
  hasInjectionIn_trans (powersetIn_mem c.mem) (pKappaLambdaIn_mem hk.1 c.mem)
    (cardSuccIn_mem c.mem) (c.hasInjectionIn_powersetIn hk.1 hk.2.1)
    (c.hasInjectionIn_pKappaLambdaIn hk)

theorem exists_list (hk : IsSupercompactIn M κ) :
    ∃ T ∈ M, ZFSet.IsFunc (cardSuccIn M μ) (pKappaLambdaIn M κ μ) T ∧
      ∀ y ∈ pKappaLambdaIn M κ μ, ∃ ξ ∈ cardSuccIn M μ, Forcing.apply T ξ = y := by
  have hX := pKappaLambdaIn_mem hk.1 c.mem
  have h0 : ∅ ∈ κ := hk.2.2.1.1.1.isTransitive _ hk.2.1 ZFSet.omega_zero
  obtain ⟨T, hT, hTf, hTs⟩ := hasSurjectionIn_of_hasInjectionIn hX (cardSuccIn_mem c.mem)
    ((mem_pKappaLambdaIn c.mem).mpr ⟨empty_mem M, ZFSet.empty_subset _, ∅, h0,
      hasInjectionIn_refl (empty_mem M)⟩) (c.hasInjectionIn_pKappaLambdaIn hk)
  refine ⟨T, hT, hTf, fun y hy ↦ ?_⟩
  obtain ⟨ξ, hξ, hp⟩ := hTs y hy
  exact ⟨ξ, hξ, apply_eq_of_mem (isFunction_of_isFunc hTf) hp⟩

end Cuts

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
