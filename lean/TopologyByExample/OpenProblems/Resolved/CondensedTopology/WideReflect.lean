/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideGround
public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.WideGuide

/-!
# Bad points of the list of small sets

Let `μ` be the strong limit cardinal of countable cofinality constructed above a
supercompact cardinal `κ`, and let `T` list its subsets of size less than `κ`. We show that
there is one size `θ < κ` such that every closed unbounded subset of `μ⁺` contains
a bad point for `T` and `θ`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Deklan Webster (deklanw).
-/

@[expose] public noncomputable section

universe u

namespace TopologyByExample.OpenProblems.CondensedTopology.WideModel

open Forcing Forcing.TransitiveModel Forcing.TreePoset Forcing.ZFFormula

variable {M : Set ZFSet.{u}} [TransitiveModel M] {κ μ D T : ZFSet.{u}}

/-! ### Escaping countable sets -/

/-- For each initial segment of the list `T` there is a later member of `T` that is countably
infinite and has finite intersection with all members of the segment. -/
theorem Cuts.exists_escapes (c : Cuts M κ μ D) (hk : IsSupercompactIn M κ) (hT : T ∈ M)
    (hTf : ZFSet.IsFunc (cardSuccIn M μ) (pKappaLambdaIn M κ μ) T)
    (hTs : ∀ y ∈ pKappaLambdaIn M κ μ, ∃ ξ ∈ cardSuccIn M μ, Forcing.apply T ξ = y) :
    ∀ β ∈ cardSuccIn M μ, ∃ ξ ∈ cardSuccIn M μ, β ∈ ξ ∧ Escapes M T β ξ μ := by
  have hμ := c.mem
  have hκ := hk.1
  have hL := cardSuccIn_mem hμ
  have hLo := isOrdinal_cardSuccIn hμ
  have hωμ : ZFSet.omega ⊆ μ := (c.card.1.isTransitive _ (c.base_subset hk.2.1))
  have hreg := isRegularCardinalIn_cardSuccIn hμ c.card hωμ
  have hX := pKappaLambdaIn_mem hκ hμ
  have hD := c.seq
  have key : ∀ β ∈ cardSuccIn M μ, ∃ b ∈ M, b ⊆ μ ∧ HasInjectionIn M ZFSet.omega b ∧
      HasInjectionIn M b ZFSet.omega ∧
      ∀ γ ∈ β, ¬ HasInjectionIn M ZFSet.omega (b ∩ Forcing.apply T γ) := fun β hβ ↦ by
    have hβM := trans hL hβ
    have hγ {γ : ZFSet.{u}} (h : γ ∈ β) : γ ∈ cardSuccIn M μ := hLo.isTransitive.mem_trans h hβ
    obtain ⟨e, he, hei⟩ := hasInjectionIn_of_mem_cardSuccIn hμ hβ
    obtain ⟨f, hf, hff, hfs⟩ := exists_selector_of_definable (M := M) (I := ZFSet.omega) (B := μ)
      (P := fun n x ↦ x ∈ Forcing.apply D (insert n n) ∧ x ∉ Forcing.apply D n ∧
        ∀ γ ∈ β, Forcing.apply e γ ∈ Forcing.apply D n → x ∉ Forcing.apply T γ)
      omega_mem hμ (by zfdef) fun n hn ↦ by
        have hs := ZFSet.omega_succ hn
        have hDn := c.cut_mem hn
        by_contra! hc
        have hA : ZFSet.sep (fun y ↦ ∃ γ ∈ β, Forcing.apply e γ ∈ Forcing.apply D n ∧
            y = Forcing.apply T γ) (pKappaLambdaIn M κ μ) ∈ M :=
          sep_mem_of_definable (by zfdef) hX
        have hωD : HasInjectionIn M ZFSet.omega (Forcing.apply D n) :=
          hasInjectionIn_of_subset omega_mem fun _ h ↦ c.base n hn
            (hk.2.2.1.1.1.isTransitive.mem_trans h hk.2.1)
        have hd := cardIn_mem (M := M) hDn
        have hU : HasInjectionIn M (ZFSet.sUnion (ZFSet.sep (fun y ↦ ∃ γ ∈ β,
            Forcing.apply e γ ∈ Forcing.apply D n ∧ y = Forcing.apply T γ)
            (pKappaLambdaIn M κ μ))) (Forcing.apply D n) := by
          refine hasInjectionIn_trans (sUnion_mem hA) hd hDn (hasInjectionIn_sUnion_of_card hA hd
            (isCardinalIn_cardIn hDn) (omega_subset_cardIn hDn hωD) ?_ fun y hy ↦ ?_)
            (hasInjectionIn_cardIn_rev hDn)
          · refine hasInjectionIn_trans hA hDn hd (hasInjectionIn_of_selector
              (P := fun y t ↦ ∃ γ ∈ β, t = Forcing.apply e γ ∧ y = Forcing.apply T γ) hA hDn
              (by zfdef) (fun y hy ↦ ?_) fun y _ y' _ t _ h h' ↦ ?_) (hasInjectionIn_cardIn hDn)
            · obtain ⟨γ, h, hγD, rfl⟩ := (ZFSet.mem_sep.mp hy).2
              exact ⟨_, hγD, γ, h, rfl, rfl⟩
            · obtain ⟨γ, h, rfl, rfl⟩ := h
              obtain ⟨γ', h', he', rfl⟩ := h'
              rw [hei.apply_inj h h' he']
          · obtain ⟨hyM, -, γ, hγ, hi⟩ := (mem_pKappaLambdaIn hμ).mp (ZFSet.mem_sep.mp hy).1
            refine hasInjectionIn_trans hyM (trans hκ hγ) hd hi
              (hasInjectionIn_trans (trans hκ hγ) hDn hd (hasInjectionIn_of_subset (trans hκ hγ)
                fun x hx ↦ c.base n hn (hk.2.2.1.1.1.isTransitive.mem_trans hx hγ))
                (hasInjectionIn_cardIn hDn))
        refine c.not_hasInjectionIn hn (hasInjectionIn_trans (c.cut_mem hs)
          (union_mem hDn (sUnion_mem hA)) hDn (hasInjectionIn_of_subset (c.cut_mem hs)
          fun x hx ↦ ?_) (hasInjectionIn_union_of_infinite hDn hωD hDn (sUnion_mem hA)
            (hasInjectionIn_refl hDn) hU))
        by_cases hxn : x ∈ Forcing.apply D n
        · exact ZFSet.mem_union.mpr (.inl hxn)
        · obtain ⟨γ, h, hγD, hxT⟩ := hc x (c.sub _ hs hx) hx hxn
          exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_sUnion.mpr
            ⟨_, ZFSet.mem_sep.mpr ⟨apply_mem_codomain hTf (hγ h), γ, h, hγD, rfl⟩, hxT⟩))
    have hfF := isFunction_of_isFunc hff
    have hfd := dom_eq_of_isFunc hff
    have hr : ran f ∈ M := ran_mem hf
    have hinj : ∀ n ∈ ZFSet.omega, ∀ m ∈ n, Forcing.apply f m ≠ Forcing.apply f n :=
      fun n hn m hm he ↦ by
        have hmω := isOrdinal_omega.isTransitive.mem_trans hm hn
        have h₁ := (hfs m hmω).1
        rcases (ZFSet.isOrdinal_succ (isOrdinal_omega.mem hmω)).mem_trichotomous
          (isOrdinal_omega.mem hn) with h | h | h
        · exact (hfs n hn).2.1 (he ▸ c.mono n hn _ h h₁)
        · exact (hfs n hn).2.1 (he ▸ h ▸ h₁)
        · rcases ZFSet.mem_insert_iff.mp h with rfl | h
          · exact ZFSet.mem_irrefl _ hm
          · exact ZFSet.mem_asymm h hm
    have hinj' : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega,
        Forcing.apply f m = Forcing.apply f n → m = n := fun n hn m hm he ↦ by
      rcases (isOrdinal_omega.mem hm).mem_trichotomous (isOrdinal_omega.mem hn) with h | h | h
      · exact (hinj n hn m h he).elim
      · exact h
      · exact (hinj m hm n h he.symm).elim
    refine ⟨ran f, hr, fun x hx ↦ ?_, ?_, ?_, fun γ h hi ↦ ?_⟩
    · obtain ⟨n, hn, rfl⟩ := (mem_ran_iff hfF).mp hx
      exact apply_mem_codomain hff (hfd ▸ hn)
    · exact hasInjectionIn_of_selector (P := fun n x ↦ x = Forcing.apply f n) omega_mem hr
        (by zfdef) (fun n hn ↦ ⟨_, (mem_ran_iff hfF).mpr ⟨n, hfd.symm ▸ hn, rfl⟩, rfl⟩)
        fun n hn m hm x _ h h' ↦ hinj' m hm n hn (h.symm.trans h')
    · exact hfd ▸ hasInjectionIn_ran_dom hf hfF
    · obtain ⟨m, hm, hγm⟩ := c.cover _ (apply_mem_codomain hei.1 h)
      refine isCardinalIn_omega.2 m hm (hasInjectionIn_trans omega_mem
        (inter_mem hr (apply_mem hT (trans hβM h))) (trans omega_mem hm) hi ?_)
      refine hasInjectionIn_of_selector (P := fun x n ↦ x = Forcing.apply f n)
        (inter_mem hr (apply_mem hT (trans hβM h))) (trans omega_mem hm) (by zfdef)
        (fun x hx ↦ ?_) fun x _ x' _ n _ h h' ↦ h.trans h'.symm
      obtain ⟨hx, hxT⟩ := ZFSet.mem_inter.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_ran_iff hfF).mp hx
      rw [hfd] at hn
      refine ⟨n, ?_, rfl⟩
      by_contra hnm
      refine (hfs n hn).2.2 γ h ?_ hxT
      rcases (isOrdinal_omega.mem hm).mem_trichotomous (isOrdinal_omega.mem hn) with h | h | h
      · exact c.mono n hn m h hγm
      · exact h ▸ hγm
      · exact (hnm h).elim
  intro β hβ
  have hsucc : insert β β ∈ cardSuccIn M μ := by
    have hβM := trans hL hβ
    exact (mem_cardSuccIn_iff hμ (insert_mem hβM hβM) (ZFSet.isOrdinal_succ (hLo.mem hβ))).mpr
      (hasInjectionIn_insert_of_infinite hμ (hasInjectionIn_of_subset omega_mem hωμ) hβM hβM
        (hasInjectionIn_of_mem_cardSuccIn hμ hβ))
  obtain ⟨b, hb, hbμ, h₁, h₂, h₃⟩ := key _ hsucc
  obtain ⟨ξ, hξ, rfl⟩ := hTs b ((mem_pKappaLambdaIn hμ).mpr ⟨hb, hbμ, _, hk.2.1, h₂⟩)
  refine ⟨ξ, hξ, ?_, hbμ, h₁, h₂, fun γ hγ ↦ h₃ γ (ZFSet.mem_insert_of_mem _ hγ)⟩
  have hn : ξ ∉ insert β β := fun h ↦ h₃ ξ h (by
    rw [show Forcing.apply T ξ ∩ Forcing.apply T ξ = Forcing.apply T ξ from by ext; simp]
    exact h₁)
  rcases (hLo.mem hβ).mem_trichotomous (hLo.mem hξ) with h | h | h
  · exact h
  · exact (hn (h ▸ ZFSet.mem_insert _ _)).elim
  · exact (hn (ZFSet.mem_insert_of_mem _ h)).elim

/-! ### Reflection -/

namespace Emb

variable {N : Set ZFSet.{u}} [TransitiveModel N] {j : ZFSet.{u} → ZFSet.{u}} {L : ZFSet.{u}}

/-- Injections of sets of size at most `L` belong to the target. -/
theorem hasInjectionIn (h : Emb M N j κ L) {X Y : ZFSet.{u}} (hX : X ∈ M) (hXN : X ∈ N)
    (hYN : Y ∈ N) (hXL : HasInjectionIn M X L) (hL : L ∈ M) (hi : HasInjectionIn M X Y) :
    HasInjectionIn N X Y := by
  obtain ⟨f, hf, hfi⟩ := hi
  refine ⟨f, h.closed f hf (fun p hp ↦ ?_) ?_, hfi⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfi.1.1 hp)
    exact pair_mem (trans hXN hx) (trans hYN hy)
  · refine hasInjectionIn_trans hf hX hL (hasInjectionIn_of_selector
      (P := fun p x ↦ p = ZFSet.pair x (Forcing.apply f x)) hf hX (by zfdef) (fun p hp ↦ ?_)
      fun p _ q _ x _ h h' ↦ h.trans h'.symm) hXL
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfi.1.1 hp)
    exact ⟨x, hx, by rw [apply_eq_of_mem (isFunction_of_isFunc hfi.1) hp]⟩

/-- In the target, the supremum of the pointwise image of `μ⁺` is a bad point. -/
theorem exists_bad (h : Emb M N j κ (cardSuccIn M μ)) (c : Cuts M κ μ D)
    (hk : IsSupercompactIn M κ) (hT : T ∈ M)
    (hTf : ZFSet.IsFunc (cardSuccIn M μ) (pKappaLambdaIn M κ μ) T)
    (hTs : ∀ y ∈ pKappaLambdaIn M κ μ, ∃ ξ ∈ cardSuccIn M μ, Forcing.apply T ξ = y)
    {C : ZFSet.{u}} (hC : C ∈ M) (hCc : IsClubInAt (cardSuccIn M μ) C) :
    ∃ θ ∈ j κ, ∃ δ ∈ j C, GoodSize N θ ∧ Bad N (j T) (j μ) θ δ := by
  have hμ := c.mem
  have hκ := hk.1
  have hL := cardSuccIn_mem hμ
  have hLo := isOrdinal_cardSuccIn hμ
  have hκo := hk.2.2.1.1.1
  have hωμ : ZFSet.omega ⊆ μ := (c.card.1.isTransitive _ (c.base_subset hk.2.1))
  have hreg := isRegularCardinalIn_cardSuccIn hμ c.card hωμ
  have hμL : μ ∈ cardSuccIn M μ := mem_cardSuccIn_of_isOrdinal hμ c.card.1
  have hkL : κ ⊆ cardSuccIn M μ := fun x hx ↦
    hLo.isTransitive.mem_trans (c.base_subset hx) hμL
  have hLN : cardSuccIn M μ ∈ N := trans (h.map κ hκ) h.large
  have hμN : μ ∈ N := trans hLN hμL
  have hP := powersetIn_mem hμ
  have hPi := c.hasInjectionIn_powersetIn_cardSuccIn hk
  -- the power set of `μ` and its size are the same in the two models
  have hPN : powersetIn N μ = powersetIn M μ := by
    ext x
    rw [mem_powersetIn hμN, mem_powersetIn hμ]
    refine ⟨fun hx ↦ ⟨h.sub hx.1, hx.2⟩, fun hx ↦
      ⟨h.closed x hx.1 (fun y hy ↦ trans hμN (hx.2 hy)) ?_, hx.2⟩⟩
    exact hasInjectionIn_of_subset hx.1 fun y hy ↦ hLo.isTransitive.mem_trans (hx.2 hy) hμL
  have hS : cardSuccIn N μ = cardSuccIn M μ :=
    (eq_cardSuccIn_of_char hμN hLo
      (fun hi ↦ not_hasInjectionIn_cardSuccIn hμ (hi.mono h.sub)) fun α hα ↦
        h.hasInjectionIn (trans hL hα) (trans hLN hα) hμN
          (hasInjectionIn_of_subset (trans hL hα) (hLo.isTransitive _ hα)) hL
          (hasInjectionIn_of_mem_cardSuccIn hμ hα)).symm
  have hgood : GoodSize N μ := by
    refine ⟨⟨c.card.1, fun α hα hi ↦ c.card.2 α hα (hi.mono h.sub)⟩, hωμ, ?_⟩
    rw [hPN, hS]
    exact h.hasInjectionIn hP (hPN ▸ powersetIn_mem hμN) hLN hPi hL hPi
  obtain ⟨S, hSN, δ, hδ, hSj, hSδ, -, hS₁, hS₂, hS₃⟩ := h.exists_sup hκ hL hreg hkL
  have hjC : IsClubInAt (j (cardSuccIn M μ)) (j C) :=
    (h.iff3 (fun _ _ L C _ ↦ IsClubInAt L C) (by unfold IsClubInAt; uform_auto) hL hC hC).mp hCc
  have h0 : ∅ ∈ cardSuccIn M μ := hLo.isTransitive.mem_trans ZFSet.omega_zero hreg.2
  have hδo : δ.IsOrdinal := (h.ordinal hL hLo).mem hδ
  have hδ0 : ∅ ∈ δ := by
    have h1 := hSδ (hS₁ ∅ h0)
    rcases (ZFSet.isOrdinal_empty).mem_trichotomous hδo with h | h | h
    · exact h
    · exact (ZFSet.notMem_empty (j ∅) (by rwa [← h] at h1)).elim
    · exact (ZFSet.notMem_empty _ h).elim
  refine ⟨μ, (h.ordinal hκ hκo).isTransitive.mem_trans hμL h.large, δ,
    hjC.2.2 δ hδ (fun he ↦ ZFSet.notMem_empty _ (he ▸ hδ0)) (fun β hβ ↦ ?_), hgood, hδ0,
    fun f hf hff ↦ ?_, ?_⟩
  · obtain ⟨α, hα, hβα⟩ := hS₃ β hβ
    obtain ⟨γ, hγ, hαγ⟩ := hCc.2.1 α hα
    have hγL := hCc.1 hγ
    refine ⟨j γ, (h.mem_iff (trans hL hγL) hC).mpr hγ, ?_, hSδ (hS₁ γ hγL)⟩
    exact (h.ordinal (trans hL hγL) (hLo.mem hγL)).isTransitive.mem_trans hβα
      ((h.mem_iff (trans hL hα) (trans hL hγL)).mpr hαγ)
  · obtain ⟨e, he, hef, hed, hea⟩ := h.graph
    have heM := h.sub he
    have hfM := h.sub hf
    obtain ⟨g, hg, hgf, hgs⟩ := exists_selector_of_definable (M := M)
      (P := fun i α ↦ Forcing.apply f i ∈ Forcing.apply e α) hμ hL (by zfdef) fun i hi ↦ by
        obtain ⟨α, hα, hi⟩ := hS₃ _ (apply_mem_codomain hff hi)
        exact ⟨α, hα, by rwa [hea α hα]⟩
    obtain ⟨β, hβ, hgβ⟩ := hreg.1.2.2 μ hμL g hg hgf
    refine ⟨j β, hSδ (hS₁ β hβ), fun i hi ↦ ?_⟩
    have hgi := apply_mem_codomain hgf hi
    have := hgs i hi
    rw [hea _ hgi] at this
    exact (h.ordinal (trans hL hβ) (hLo.mem hβ)).isTransitive.mem_trans this
      ((h.mem_iff (trans hL hgi) (trans hL hβ)).mpr (hgβ i hi))
  · obtain ⟨e, he, hef, hed, hea⟩ := h.graph
    have hμsub {α : ZFSet.{u}} (hα : α ∈ μ) : α ∈ cardSuccIn M μ :=
      hLo.isTransitive.mem_trans hα hμL
    have ha : ZFSet.sep (fun x ↦ ∃ α ∈ μ, x = Forcing.apply e α) S ∈ N :=
      sep_mem_of_definable (by zfdef) hSN
    refine ⟨_, ha, fun x hx ↦ ?_, ?_, fun β hβ ↦ ?_⟩
    · obtain ⟨α, hα, rfl⟩ := (ZFSet.mem_sep.mp hx).2
      rw [hea α (hμsub hα)]
      exact (h.mem_iff (trans hμ hα) hμ).mpr hα
    · exact hasInjectionIn_of_selector (P := fun x α ↦ x = Forcing.apply e α) ha hμN (by zfdef)
        (fun x hx ↦ (ZFSet.mem_sep.mp hx).2) fun x _ y _ α _ h h' ↦ h.trans h'.symm
    · obtain ⟨α, hα, hβα⟩ := hS₃ β hβ
      obtain ⟨ξ, hξ, hαξ, hes⟩ := c.exists_escapes hk hT hTf hTs α hα
      have hj := (h.iff6 (fun V _ T β ξ a _ _ ↦ Escapes V T β ξ a)
        (by unfold Escapes; uform_auto) hT (trans hL hα) (trans hL hξ) hμ hμ hμ).mp hes
      have hαo := h.ordinal (trans hL hα) (hLo.mem hα)
      refine ⟨j ξ, hSδ (hS₁ ξ hξ), ?_, hj.mono (hαo.isTransitive _ hβα) fun z hz ↦ ?_⟩
      · exact (h.ordinal (trans hL hξ) (hLo.mem hξ)).isTransitive.mem_trans hβα
          ((h.mem_iff (trans hL hα) (trans hL hξ)).mpr hαξ)
      · rw [← h.apply hT (trans hL hξ)] at hz
        obtain ⟨x, hx, rfl⟩ := h.small (apply_mem hT (trans hL hξ)) hκ hκo hk.2.1 hes.2.2.1 hz
        have hxμ := hes.1 hx
        exact ZFSet.mem_sep.mpr ⟨hS₁ x (hμsub hxμ), x, hxμ, (hea x (hμsub hxμ)).symm⟩

end Emb

/-! ### One size for all closed unbounded sets -/

/-- There is one infinite cardinal `θ < κ` with at most `θ⁺` subsets such that every closed
unbounded subset of `μ⁺` contains a bad point for `T` and `θ`. -/
theorem Cuts.exists_size (c : Cuts M κ μ D) (hk : IsSupercompactIn M κ) (hT : T ∈ M)
    (hTf : ZFSet.IsFunc (cardSuccIn M μ) (pKappaLambdaIn M κ μ) T)
    (hTs : ∀ y ∈ pKappaLambdaIn M κ μ, ∃ ξ ∈ cardSuccIn M μ, Forcing.apply T ξ = y) :
    ∃ θ ∈ κ, GoodSize M θ ∧
      ∀ C ∈ M, IsClubInAt (cardSuccIn M μ) C → ∃ δ ∈ C, Bad M T μ θ δ := by
  have hμ := c.mem
  have hκ := hk.1
  have hL := cardSuccIn_mem hμ
  have hLo := isOrdinal_cardSuccIn hμ
  have hωμ : ZFSet.omega ⊆ μ := (c.card.1.isTransitive _ (c.base_subset hk.2.1))
  have hreg := isRegularCardinalIn_cardSuccIn hμ c.card hωμ
  have hμL : μ ∈ cardSuccIn M μ := mem_cardSuccIn_of_isOrdinal hμ c.card.1
  have hkμ := c.base_subset
  have hkL : κ ⊆ cardSuccIn M μ := fun x hx ↦ hLo.isTransitive.mem_trans (hkμ hx) hμL
  have refl : ∀ C ∈ M, IsClubInAt (cardSuccIn M μ) C →
      ∃ θ ∈ κ, ∃ δ ∈ C, GoodSize M θ ∧ Bad M T μ θ δ := fun C hC hCc ↦ by
    obtain ⟨N, _, j, hj⟩ := exists_emb hk hL hLo hkL
    exact (hj.iff6 (fun V _ κ C T μ _ _ ↦ ∃ θ ∈ κ, ∃ δ ∈ C, GoodSize V θ ∧ Bad V T μ θ δ)
      (by unfold GoodSize Bad Escapes; uform_auto) hκ hC hT hμ hμ hμ).mpr
      (hj.exists_bad c hk hT hTf hTs hC hCc)
  by_contra! hn
  have hLc : IsClubInAt (cardSuccIn M μ) (cardSuccIn M μ) :=
    ⟨fun _ h ↦ h, fun α hα ↦ by
      obtain ⟨ξ, hξ, h, -⟩ := c.exists_escapes hk hT hTf hTs α hα
      exact ⟨ξ, hξ, h⟩, fun α hα _ _ ↦ hα⟩
  have hg : Definable1 M (GoodSize M) :=
    FormulaMeta.uniform_toDefinablePred uniform_goodSize M
  obtain ⟨F, hF, hFf, hFs⟩ := exists_selector_of_definable (M := M) (I := κ)
    (B := powersetIn M (cardSuccIn M μ))
    (P := fun θ C ↦ IsClubInAt (cardSuccIn M μ) C ∧ (GoodSize M θ → ∀ δ ∈ C, ¬ Bad M T μ θ δ))
    hκ (powersetIn_mem hL) (by
      unfold Bad Escapes HasInjectionIn IsInjection IsClubInAt
      zfdef [hg]) fun θ hθ ↦ by
      by_cases hg : GoodSize M θ
      · obtain ⟨C, hC, hCc, hb⟩ := hn θ hθ hg
        exact ⟨C, (mem_powersetIn hL).mpr ⟨hC, hCc.1⟩, hCc, fun _ ↦ hb⟩
      · exact ⟨_, (mem_powersetIn hL).mpr ⟨hL, fun _ h ↦ h⟩, hLc, fun h ↦ (hg h).elim⟩
  have hsep : ∀ θ ∈ κ, ZFSet.sep (fun δ ↦ δ ∈ Forcing.apply F θ) (cardSuccIn M μ) =
      Forcing.apply F θ := fun θ hθ ↦ by
    ext δ
    rw [ZFSet.mem_sep]
    exact and_iff_right_of_imp fun h ↦ (hFs θ hθ).1.1 h
  obtain ⟨hI, hIc⟩ := isClubInAt_iInter (R := fun θ δ ↦ δ ∈ Forcing.apply F θ) hL hreg hκ
    ⟨μ, hμL, hasInjectionIn_of_subset hκ hkμ⟩ (by zfdef) fun θ hθ ↦ by
      rw [hsep θ hθ]
      exact (hFs θ hθ).1
  obtain ⟨θ, hθ, δ, hδ, hg, hb⟩ := refl _ hI hIc
  exact (hFs θ hθ).2 hg δ ((ZFSet.mem_sep.mp hδ).2 θ hθ) hb

end TopologyByExample.OpenProblems.CondensedTopology.WideModel
