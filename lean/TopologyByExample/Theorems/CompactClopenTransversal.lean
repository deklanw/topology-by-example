/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Connected.TotallyDisconnected
public import TopologyByExample.Crosswalk.AssertDecl

/-!
# Compact countable sets meeting every clopen set

In a second countable normal Hausdorff totally disconnected space, a compact
countable subset meeting every nonempty clopen set is the whole space. This
rules out compact transversals in the totally disconnected Polish branch of
the complete-metric biconnected-space question.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- Disjoint closed sets with countable complement of their union are clopen-separable. -/
private theorem cut_closed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hc : (A ∪ B)ᶜ.Countable) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint B U := by
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  obtain ⟨r,hr',hr⟩ := ((hc.image f).dense_compl (𝕜 := ℝ)).exists_mem_open
    (isOpen_Ioo (a := (0:ℝ)) (b := 1)) (nonempty_Ioo.mpr zero_lt_one)
  have hne (x : X) : f x ≠ r := by
    intro he
    by_cases h : x ∈ A ∪ B
    · rcases h with ha | hb
      · exact hr.1.ne (show 0 = r from (h₀ ha).symm.trans he)
      · exact hr.2.ne (show r = 1 from he.symm.trans (h₁ hb))
    · exact hr' ⟨x,h,he⟩
  let U := f ⁻¹' Iio r
  refine ⟨U,⟨?_,isOpen_Iio.preimage f.continuous⟩,?_,disjoint_left.mpr ?_⟩
  · have eq : U = f ⁻¹' Iic r := by
      ext x
      exact ⟨le_of_lt,fun h ↦ lt_of_le_of_ne h (hne x)⟩
    exact eq ▸ isClosed_Iic.preimage f.continuous
  · intro x hx
    change f x < r
    simpa [h₀ hx] using hr.1
  · intro x hx h
    have hh : f x = 1 := h₁ hx
    exact (not_lt_of_ge hr.2.le) (hh ▸ (show f x < r from h))

/-- The clopen sets of a cocountable closed subspace extend to the whole space. -/
private theorem extend_clopen {P : Set X} (hp : IsClosed P) (hc : Pᶜ.Countable)
    {S : Set P} (hs : IsClopen S) :
    ∃ U : Set X, IsClopen U ∧ ((↑) : P → X) ⁻¹' U = S := by
  let A := ((↑) : P → X) '' S
  let B := ((↑) : P → X) '' Sᶜ
  have hu : A ∪ B = P := by
    simp [A,B]
  have hdis : Disjoint A B := disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U,hU,ha,hb⟩ := cut_closed (hp.isClosedEmbedding_subtypeVal.isClosedMap _ hs.isClosed)
    (hp.isClosedEmbedding_subtypeVal.isClosedMap _ hs.compl.isClosed) hdis (by
      change (A ∪ B)ᶜ.Countable
      rwa [hu])
  refine ⟨U,hU,?_⟩
  ext x
  exact ⟨fun h ↦ by_contra fun hx ↦ disjoint_left.mp hb (mem_image_of_mem _ hx) h,
    fun h ↦ ha (mem_image_of_mem _ h)⟩

/-- In a perfect closed kernel, a clopen set hitting the kernel can be shrunk while
excluding any prescribed point of the ambient space. -/
private theorem shrink_clopen [TotallyDisconnectedSpace X] {P W : Set X}
    (hp : Perfect P) (hc : Pᶜ.Countable) (hw : IsClopen W) (hne : (P ∩ W).Nonempty)
    (x : X) : ∃ V : Set X, IsClopen V ∧ V ⊆ W ∧ x ∉ V ∧ (P ∩ V).Nonempty := by
  let B := ((↑) : P → X) ⁻¹' W
  have hb : IsClopen B := hw.preimage continuous_subtypeVal
  obtain ⟨a,haP,haW⟩ := hne
  obtain ⟨b,⟨hbW,hbP⟩,hab⟩ := preperfect_iff_nhds.mp hp.preperfect a haP _ (hw.isOpen.mem_nhds haW)
  have hn : ¬ IsPreconnected B := by
    intro h
    have he : (⟨b,hbP⟩ : P) = ⟨a,haP⟩ := h.subsingleton (show _ ∈ B from hbW)
      (show _ ∈ B from haW)
    exact hab (congrArg Subtype.val he)
  obtain ⟨u,v,hu,hv,⟨j,hj⟩,⟨k,hk⟩,hd,he⟩ := hb.not_isPreconnected_iff.mp hn
  obtain ⟨U,hU,htr⟩ := extend_clopen hp.isClosed hc hu
  have hjW : j.val ∈ W := (show j ∈ B from he ▸ Or.inl hj)
  have hkW : k.val ∈ W := (show k ∈ B from he ▸ Or.inr hk)
  have hjU : j.val ∈ U := (show j ∈ ((↑) : P → X) ⁻¹' U from htr ▸ hj)
  have hkU : k.val ∉ U := fun h ↦ disjoint_left.mp hd
    (htr ▸ (show k ∈ ((↑) : P → X) ⁻¹' U from h)) hk
  by_cases hx : x ∈ U
  · exact ⟨W ∩ Uᶜ,hw.inter hU.compl,inter_subset_left,fun h ↦ h.2 hx,k.val,k.property,hkW,hkU⟩
  · exact ⟨W ∩ U,hw.inter hU,inter_subset_left,fun h ↦ hx h.2,j.val,j.property,hjW,hjU⟩

/-- A compact countable set meeting all nonempty clopen sets fills a second countable
normal Hausdorff totally disconnected space. -/
theorem eq_univ_of_compact_countable_hits_clopen [T2Space X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] {F : Set X} (hf : IsCompact F) (hct : F.Countable)
    (hits : ∀ W : Set X, IsClopen W → W.Nonempty → (W ∩ F).Nonempty) : F = univ := by
  classical
  by_contra h
  obtain ⟨x,hx⟩ := nonempty_compl.mpr h
  have hFne : F.Nonempty := by
    obtain ⟨z,_,hz⟩ := hits univ isClopen_univ ⟨x, trivial⟩
    exact ⟨z,hz⟩
  obtain ⟨Q,P,hQ,hP,hu⟩ := exists_countable_union_perfect_of_isClosed
    (isClosed_univ : IsClosed (univ : Set X))
  have hPc : Pᶜ.Countable := hQ.mono fun y hy ↦
    ((show y ∈ Q ∪ P from hu ▸ mem_univ y)).resolve_right hy
  have hPne : P.Nonempty := by
    by_contra hpn
    have hcX : (univ : Set X).Countable := by
      simpa [not_nonempty_iff_eq_empty.mp hpn] using hPc
    obtain ⟨W,hW,hxW,hd⟩ := cut_closed (isClosed_singleton (X := X) (x := x)) hf.isClosed
      (by simpa using hx) (hcX.mono (subset_univ _))
    obtain ⟨y,hy,hf'⟩ := hits W hW ⟨x,hxW rfl⟩
    exact disjoint_left.mp hd hf' hy
  obtain ⟨f,hf_range⟩ := hct.exists_eq_range hFne
  let T := {W : Set X // IsClopen W ∧ (P ∩ W).Nonempty}
  have step (W : T) (n : ℕ) : ∃ V : T, V.val ⊆ W.val ∧ f n ∉ V.val := by
    obtain ⟨V,hV,hs,hn,hn'⟩ := shrink_clopen hP hPc W.property.1 W.property.2 (f n)
    exact ⟨⟨V,hV,hn'⟩,hs,hn⟩
  let W : ℕ → T := Nat.rec ⟨univ,isClopen_univ,by simpa using hPne⟩
    (fun n prev ↦ (step prev n).choose)
  have hdec (n : ℕ) : (W (n+1)).val ⊆ (W n).val := (step (W n) n).choose_spec.1
  have havo (n : ℕ) : f n ∉ (W (n+1)).val := (step (W n) n).choose_spec.2
  let A (n : ℕ) := (W n).val ∩ F
  have hd : Antitone A := antitone_nat_of_succ_le fun n ↦ inter_subset_inter_left F (hdec n)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    hd.directed_ge (fun n ↦ hits _ (W n).property.1
      ((W n).property.2.mono inter_subset_right))
    (fun n ↦ hf.inter_left (W n).property.1.isClosed)
    (fun n ↦ (W n).property.1.isClosed.inter hf.isClosed)
  obtain ⟨n,rfl⟩ : z ∈ range f := hf_range ▸ (mem_iInter.mp hz 0).2
  exact havo n (mem_iInter.mp hz (n+1)).1

assert_standard_axioms eq_univ_of_compact_countable_hits_clopen

/-- When two closed totally disconnected sets cover a nontrivial connected metrizable
second countable space, their intersection cannot be both countable and compact. -/
theorem not_isCompact_inter_closed_totallyDisconnected_cover
    {M : Type*} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    [SecondCountableTopology M]
    [PreconnectedSpace M] [Nontrivial M] {A B : Set M} (ha : IsClosed A) (hb : IsClosed B)
    (hu : A ∪ B = univ) (hta : IsTotallyDisconnected A) (htb : IsTotallyDisconnected B)
    (hct : (A ∩ B).Countable) : ¬IsCompact (A ∩ B) := by
  intro hk
  have no_full (C : Set M) (h : IsTotallyDisconnected C) : C ≠ univ := by
    rintro rfl
    exact not_subsingleton (α := M)
      (Set.subsingleton_univ_iff.mp (h univ (Subset.rfl) isPreconnected_univ))
  have hBne : B.Nonempty := by
    by_contra! he
    exact no_full A hta (by simpa [he] using hu)
  let F : Set A := Subtype.val ⁻¹' (A ∩ B)
  have : TotallyDisconnectedSpace A := totallyDisconnectedSpace_subtype_iff.mpr hta
  have hF : F = univ := by
    apply eq_univ_of_compact_countable_hits_clopen
      (ha.isClosedEmbedding_subtypeVal.isCompact_preimage hk)
      (hct.preimage Subtype.val_injective)
    intro W hw hne
    by_contra! hdis
    let V : Set M := Subtype.val '' W
    have hd : Disjoint V B := by
      apply disjoint_left.mpr
      rintro x ⟨y,hy,rfl⟩ hyB
      exact (Set.disjoint_iff_inter_eq_empty.mpr hdis).le_bot ⟨hy,y.property,hyB⟩
    have hVclosed : IsClosed V := ha.isClosedEmbedding_subtypeVal.isClosedMap _ hw.isClosed
    have hVopen : IsOpen V := by
      have hcomp : Vᶜ = (Subtype.val '' Wᶜ : Set M) ∪ B := by
        ext x
        constructor
        · intro hx
          by_cases h : x ∈ B
          · exact Or.inr h
          · have hxa : x ∈ A := ((hu ▸ mem_univ x) : x ∈ A ∪ B).resolve_right h
            exact Or.inl ⟨⟨x,hxa⟩, fun hw ↦ hx ⟨_,hw,rfl⟩,rfl⟩
        · rintro (⟨y,hy,rfl⟩ | hy)
          · rintro ⟨z,hz,he⟩
            exact hy ((Subtype.val_injective he) ▸ hz)
          · exact fun h ↦ disjoint_left.mp hd h hy
      rw [← isClosed_compl_iff,hcomp]
      exact (ha.isClosedEmbedding_subtypeVal.isClosedMap _ hw.isOpen.isClosed_compl).union hb
    have heq := (IsClopen.eq_univ ⟨hVclosed,hVopen⟩ (hne.image Subtype.val))
    obtain ⟨x,hx⟩ := hBne
    exact disjoint_left.mp hd (heq ▸ mem_univ x) hx
  apply no_full B htb
  apply Set.eq_univ_of_forall
  intro x
  rcases (show x ∈ A ∪ B from hu ▸ mem_univ x) with hx | hx
  · exact (show (⟨x,hx⟩ : A) ∈ F from hF ▸ trivial).2
  · exact hx

assert_standard_axioms not_isCompact_inter_closed_totallyDisconnected_cover

end TopologyByExample
