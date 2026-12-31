/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.CondensedTopology.CompactCovering
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Cantor sets with discrete transversals

Attach a family of Cantor sets to a countable discrete set. Every compact
subset meets only finitely many Cantor sets. Every infinite subset of the
discrete part accumulates on infinitely many of them, but no injective
sequence of isolated points converges. Collapsing the remainder gives a
closed map onto a convergent sequence with no compact lift.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TopologicalSpace OnePoint

namespace TopologyByExample.OpenProblems.CondensedTopology.Sn

open SpmAndArxivSurveys

/-- The parameter space of each block. -/
abbrev Cantor := ℕ → Bool

/-- Every finite coordinate pattern about the point recurs on the indicated set. -/
def Recurs (r : ℕ → Set ℕ → Bool) (S : Set ℕ) (x : Set ℕ → Bool) : Prop :=
  ∀ F : Set (Set ℕ), F.Finite → {n ∈ S | ∀ i ∈ F, r n i = x i}.Infinite

/-- A countable sequence in a cube and a family of parametrised Cantor sets.
A coordinate separates any one point from a choice in all other blocks. -/
structure Diagram where
  /-- The labels of the Cantor sets. -/
  B : Type
  /-- The countable sequence. -/
  r : ℕ → Set ℕ → Bool
  /-- The blocks. -/
  a : B → Cantor → Set ℕ → Bool
  /-- Each block is continuous. -/
  cont : ∀ b, Continuous (a b)
  /-- Each block is injective. -/
  inj : ∀ b, Injective (a b)
  /-- A coordinate separating a point from a transversal of the remaining blocks. -/
  avoid : ∀ b t (s : B → Cantor), ∃ i, ∀ c ≠ b, a c (s c) i ≠ a b t i
  /-- No infinite set of isolated points converges. -/
  split : ∀ S : Set ℕ, S.Infinite → ∀ x : Set ℕ → Bool, ∃ i, {n ∈ S | r n i ≠ x i}.Infinite
  /-- Every infinite set of isolated points accumulates in infinitely many blocks. -/
  many : ∀ S : Set ℕ, S.Infinite → {b | ∃ t, Recurs r S (a b t)}.Infinite

namespace Diagram

variable (D : Diagram)

/-- The domain of the closed map. -/
inductive X
  /-- Isolated points. -/
  | dot (n : ℕ)
  /-- Points of Cantor blocks. -/
  | pt (b : D.B) (t : Cantor)

open X

variable {D}

/-- Collapse the union of all blocks to infinity. -/
def collapse : D.X → OnePoint ℕ
  | dot n => n
  | pt _ _ => ∞

/-- The cube coordinates. -/
def bits : D.X → Set ℕ → Bool
  | dot n => D.r n
  | pt b t => D.a b t

/-- Pairing the collapse with the cube coordinates. -/
def pair (x : D.X) : OnePoint ℕ × (Set ℕ → Bool) := (collapse x, bits x)

instance : TopologicalSpace D.X := induced pair inferInstance

variable (D)

/-- The two maps together embed the space in a compact Hausdorff space. -/
theorem embedding : IsEmbedding (pair (D := D)) := by
  apply IsEmbedding.induced
  rintro (n | ⟨b, t⟩) (m | ⟨c, u⟩) h
  · exact congrArg dot (OnePoint.coe_injective (congrArg Prod.fst h))
  · exact (OnePoint.coe_ne_infty n (congrArg Prod.fst h)).elim
  · exact (OnePoint.infty_ne_coe m (congrArg Prod.fst h)).elim
  · have e : D.a b t = D.a c u := congrArg Prod.snd h
    by_cases hb : c = b
    · subst c
      rw [D.inj _ e]
    obtain ⟨i, hi⟩ := D.avoid b t (fun _ ↦ u)
    exact (hi _ hb (congrFun e.symm i)).elim

instance : T3Space D.X := D.embedding.t3Space

/-- The first projection is the collapse map. -/
theorem continuous_collapse : Continuous (collapse (D := D)) := D.embedding.continuous.fst

/-- The second projection reads the cube coordinates. -/
theorem continuous_bits : Continuous (bits (D := D)) := D.embedding.continuous.snd

/-- Each block retains its continuous parametrisation in the induced topology. -/
theorem continuous_pt (b : D.B) : Continuous (pt (D := D) b) :=
  D.embedding.isInducing.continuous_iff.mpr
    ((continuous_const (y := (∞ : OnePoint ℕ))).prodMk (D.cont b))

/-- Compactness of Cantor space makes every block closed. -/
theorem closed_block (b : D.B) : IsClosed (range (pt (D := D) b)) :=
  (isCompact_range (D.continuous_pt b)).isClosed

/-- A finite point of the convergent sequence has a singleton open fibre. -/
theorem open_dot (n : ℕ) : IsOpen ({dot n} : Set D.X) := by
  have h : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
  convert h.preimage D.continuous_collapse using 1
  ext x
  cases x <;> simp [collapse]

/-- Every partial transversal of the Cantor blocks is closed discrete. -/
theorem transversal (S : Set D.X) (hd : ∀ n, dot n ∉ S)
    (hu : ∀ b t u, pt b t ∈ S → pt b u ∈ S → t = u) :
    IsClosed S ∧ IsDiscrete S := by
  classical
  let T := {b : D.B | ∃ t, pt b t ∈ S}
  choose! s hs using show ∀ b ∈ T, ∃ t, pt b t ∈ S from fun _ h ↦ h
  have he (b) (t) (ht : pt b t ∈ S) : t = s b := hu b _ _ ht (hs b ⟨t, ht⟩)
  refine isClosed_and_discrete_iff.mpr ?_
  rintro (n | ⟨b, t⟩)
  · exact disjoint_principal_right.mpr <| mem_nhdsWithin_of_mem_nhds <|
      mem_of_superset ((D.open_dot n).mem_nhds (mem_singleton _)) (singleton_subset_iff.mpr (hd n))
  obtain ⟨i, hi⟩ := D.avoid b t s
  have hc : Continuous (fun x : D.X ↦ bits x i) := (continuous_apply i).comp D.continuous_bits
  have H : ∀ᶠ x in 𝓝 (pt (D := D) b t), bits x i = D.a b t i :=
    (hc.tendsto (pt b t)).eventually (show ∀ᶠ y in 𝓝 (bits (pt b t) i), y = D.a b t i by
      simp [nhds_discrete, bits])
  refine disjoint_principal_right.mpr ?_
  by_cases h : t = s b
  · filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with x hx hn hS
    cases x with
    | dot n => exact hd n hS
    | pt c u =>
      rw [he c u hS] at hx hn
      by_cases hcb : c = b
      · subst c
        exact hn (congrArg (pt b) h.symm)
      exact hi c hcb hx
  · have hne : pt b t ≠ pt (D := D) b (s b) := fun h' ↦ h (X.pt.inj h').2
    filter_upwards [mem_nhdsWithin_of_mem_nhds H,
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with x hx hn hS
    cases x with
    | dot n => exact hd n hS
    | pt c u =>
      rw [he c u hS] at hx hn
      by_cases hcb : c = b
      · subst c
        exact hn rfl
      exact hi c hcb hx

/-- A compact set meets only finitely many Cantor blocks. -/
theorem finite_blocks {K : Set D.X} (hK : IsCompact K) :
    {b | ∃ t, pt b t ∈ K}.Finite := by
  classical
  let T := {b | ∃ t, pt b t ∈ K}
  choose! s hs using show ∀ b ∈ T, ∃ t, pt b t ∈ K from fun _ h ↦ h
  let f := fun b ↦ pt (D := D) b (s b)
  have he (b t) (h : pt b t ∈ f '' T) : t = s b := by
    obtain ⟨c, _, hc⟩ := h
    obtain ⟨rfl, rfl⟩ := X.pt.inj hc
    rfl
  obtain ⟨hc, hd⟩ := D.transversal (f '' T) (by simp [f])
    (fun b t u ht hu ↦ (he b t ht).trans (he b u hu).symm)
  exact Finite.of_finite_image ((hK.of_isClosed_subset hc
    (image_subset_iff.mpr hs)).finite hd) fun _ _ _ _ h ↦ (X.pt.inj h).1

/-- The isolated terms of a convergent sequence take only finitely many values. -/
theorem finite_dots {s : ℕ → D.X} {x : D.X} (hs : Tendsto s atTop (𝓝 x)) :
    {n | dot n ∈ range s}.Finite := by
  by_contra h
  obtain ⟨i, hi⟩ := D.split _ h (bits x)
  have hc : Continuous (fun x : D.X ↦ bits x i) := (continuous_apply i).comp D.continuous_bits
  have he : ∀ᶠ k in atTop, bits (s k) i = bits x i :=
    ((hc.tendsto _).comp hs).eventually (show ∀ᶠ y in 𝓝 (bits x i), y = bits x i by
      simp [nhds_discrete])
  obtain ⟨k, hk⟩ := eventually_atTop.1 he
  refine hi ((((finite_Iio k).image s).preimage
    (show Injective (dot (D := D)) from fun _ _ h ↦ X.dot.inj h).injOn).subset ?_)
  rintro n ⟨⟨m, hm⟩, hn⟩
  refine ⟨m, show m < k from lt_of_not_ge fun hmk ↦ hn ?_, hm⟩
  exact (congrArg (fun x ↦ bits x i) hm.symm).trans (hk m hmk)

/-- A sequence converging to a block point eventually belongs to its block. -/
theorem eventually_block {s : ℕ → D.X} {b : D.B} {t : Cantor}
    (hs : Tendsto s atTop (𝓝 (pt b t))) : ∀ᶠ n in atTop, s n ∈ range (pt b) := by
  let E := {n | dot n ∈ range s}
  let T := {c | ∃ u, pt c u ∈ insert (pt b t) (range s)} \ {b}
  have hT : T.Finite := (D.finite_blocks hs.isCompact_insert_range).sdiff
  have hc : IsClosed ((dot '' E) ∪ ⋃ c ∈ T, range (pt c)) :=
    ((D.finite_dots hs).image dot).isClosed.union
      (hT.isClosed_biUnion (fun c _ ↦ D.closed_block c))
  have hn : pt b t ∈ ((dot '' E) ∪ ⋃ c ∈ T, range (pt c))ᶜ := by
    simp [T]
  filter_upwards [hs.eventually (hc.isOpen_compl.eventually_mem hn)] with n h
  cases he : s n with
  | dot k => exact (h (.inl ⟨k, ⟨n, he⟩, he.symm⟩)).elim
  | pt c u =>
    by_cases hcb : c = b
    · exact ⟨u, hcb ▸ rfl⟩
    exact (h (.inr (mem_iUnion₂.mpr
      ⟨c, ⟨⟨u, .inr ⟨n, he⟩⟩, hcb⟩, u, he.symm⟩))).elim

/-- Singletons and the countable bases of the individual blocks. -/
def network : D.X → Set (Set D.X)
  | dot n => {{dot n}}
  | pt b t => {P | ∃ U ∈ countableBasis Cantor, t ∈ U ∧ pt b '' U = P}

/-- The block bases form an sn-network since a sequence converging to a
block point eventually belongs to that block. -/
theorem sn : IsSnNetwork D.network := by
  have hB := isBasis_countableBasis Cantor
  refine ⟨?_, ?_, ?_⟩
  · rintro (n | ⟨b,t⟩)
    · simp [network]
    obtain ⟨U, hU, ht, _⟩ := hB.exists_subset_of_mem_open (mem_univ t) isOpen_univ
    refine ⟨⟨_, U, hU, ht, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨V, _, hv, rfl⟩
      exact mem_image_of_mem _ hv
    rintro _ ⟨V, hV, tv, rfl⟩ _ ⟨W, hW, tw, rfl⟩
    obtain ⟨R, hR, tr, hr⟩ := hB.exists_subset_of_mem_open
      (show t ∈ V ∩ W from ⟨tv, tw⟩) ((hB.isOpen hV).inter (hB.isOpen hW))
    exact ⟨_, ⟨R, hR, tr, rfl⟩, (image_mono hr).trans (image_inter_subset _ _ _)⟩
  · rintro (n | ⟨b,t⟩) P hP s hs
    · obtain rfl : P = {dot n} := hP
      exact hs.eventually ((D.open_dot n).eventually_mem (mem_singleton _))
    obtain ⟨U, hU, ht, rfl⟩ := hP
    have hc := ((hB.isOpen hU).isClosed_compl.isCompact.image (D.continuous_pt b)).isClosed
    have hn : pt b t ∈ (pt b '' Uᶜ)ᶜ := by simp [ht]
    filter_upwards [D.eventually_block hs, hs.eventually (hc.isOpen_compl.eventually_mem hn)]
      with n h h'
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by_contra fun hh ↦ h' ⟨x, hh, hx⟩, hx⟩
  rintro (n | ⟨b,t⟩) U ho hu
  · exact ⟨_, rfl, singleton_subset_iff.mpr hu⟩
  obtain ⟨V, hV, ht, hv⟩ := hB.exists_subset_of_mem_open hu (ho.preimage (D.continuous_pt b))
  exact ⟨_, ⟨V, hV, ht, rfl⟩, image_subset_iff.mpr hv⟩

/-- The layer associated to a fixed basis element consists of one set per block. -/
def layer : ℕ ⊕ ↥(countableBasis Cantor) → Set (Set D.X)
  | .inl n => {{dot n}}
  | .inr U => range fun b ↦ pt b '' U.val

/-- Selecting one point from each set in a layer gives a partial transversal
or a singleton. -/
theorem layer_discrete (i) : IsPointDiscreteFamily (D.layer i) := by
  intro p hp
  cases i with
  | inl n =>
    have hf : (range p).Finite := (finite_singleton (dot n)).subset <| by
      rintro _ ⟨a, rfl⟩
      have ha : a.val = {dot n} := a.property.1
      exact ha ▸ hp a
    exact ⟨hf.isClosed, hf.isDiscrete⟩
  | inr U =>
    have hh (a) : ∃ b t, a.val = pt b '' U.val ∧ p a = pt b t := by
      obtain ⟨b, hb⟩ := a.property.1
      change pt b '' U.val = a.val at hb
      obtain ⟨t, _, ht⟩ := show p a ∈ pt b '' U.val from by rw [hb]; exact hp a
      exact ⟨b, t, hb.symm, ht.symm⟩
    apply D.transversal
    · rintro n ⟨a, ha⟩
      obtain ⟨_, _, _, h⟩ := hh a
      cases h.symm.trans ha
    rintro b t u ⟨a, ha⟩ ⟨c, hc⟩
    obtain ⟨b', _, he, h⟩ := hh a
    obtain ⟨b'', _, he', h'⟩ := hh c
    obtain rfl := (X.pt.inj (h.symm.trans ha)).1
    obtain rfl := (X.pt.inj (h'.symm.trans hc)).1
    exact (X.pt.inj (ha.symm.trans ((congrArg p (Subtype.ext (he.trans he'.symm))).trans hc))).2

/-- The layers cover the network and there are only countably many of them. -/
theorem sigma : IsSigmaPointDiscrete (⋃ x, D.network x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ ↥(countableBasis Cantor))
  refine ⟨D.layer ∘ e, ?_, fun n ↦ D.layer_discrete (e n)⟩
  ext P
  rw [mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨(n | ⟨b,t⟩), h⟩
    · obtain ⟨k, hk⟩ := he (.inl n)
      exact ⟨k, by rw [comp_apply, hk]; exact h⟩
    obtain ⟨U, hU, _, rfl⟩ := h
    obtain ⟨k, hk⟩ := he (.inr ⟨U, hU⟩)
    exact ⟨k, by rw [comp_apply, hk]; exact ⟨b, rfl⟩⟩
  rintro ⟨k, h⟩
  rw [comp_apply] at h
  cases hk : e k with
  | inl n => rw [hk] at h; exact ⟨dot n, h⟩
  | inr U =>
    rw [hk] at h
    obtain ⟨b, rfl⟩ := h
    obtain ⟨t, ht⟩ := nonempty_of_mem_countableBasis U.property
    exact ⟨pt b t, U.val, U.property, ht, rfl⟩

/-- Recurring cube patterns force membership in the closure. -/
theorem mem_of_recurs {K : Set D.X} (hK : IsClosed K) {b : D.B} {t : Cantor}
    (h : Recurs D.r (dot ⁻¹' K) (D.a b t)) : pt b t ∈ K := by
  obtain ⟨W, hW, rfl⟩ := D.embedding.isInducing.isClosed_iff.mp hK
  by_contra hn
  have hn' : ((∞ : OnePoint ℕ), D.a b t) ∈ Wᶜ := hn
  obtain ⟨U, V, hu, hi, hv, ht, huv⟩ := mem_nhds_prod_iff'.mp (hW.isOpen_compl.mem_nhds hn')
  have hf := ((OnePoint.isOpen_iff_of_mem hi).mp hu).2.finite_of_discrete
  have hV := hv.mem_nhds ht
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨F, hF, J, hJ, hJV⟩ := hV
  refine h F hF (hf.subset ?_)
  rintro n ⟨hWn, hn⟩ hun
  apply huv (show pair (dot (D := D) n) ∈ U ×ˢ V from ⟨hun, hJV ?_⟩) hWn
  intro i hii
  change D.r n i ∈ J i
  rw [hn i hii]
  exact mem_of_mem_nhds (hJ i)

/-- A closed set containing infinitely many isolated points meets infinitely many blocks. -/
theorem infinite_blocks {K : Set D.X} (hK : IsClosed K) (h : (dot ⁻¹' K).Infinite) :
    {b | ∃ t, pt b t ∈ K}.Infinite := by
  refine (D.many _ h).mono ?_
  rintro b ⟨t, ht⟩
  exact ⟨t, D.mem_of_recurs hK ht⟩

/-- All finite points and infinity occur as values of the collapse. -/
theorem surjective : Surjective (collapse (D := D)) := by
  intro y
  cases y with
  | coe n => exact ⟨dot n, rfl⟩
  | infty =>
    obtain ⟨b, t, _⟩ := (D.many _ infinite_univ).nonempty
    exact ⟨pt b t, rfl⟩

/-- A closed set avoiding every block contains only finitely many points. -/
theorem closed_map : IsClosedMap (collapse (D := D)) := by
  intro K hK
  by_cases h : ∞ ∈ collapse '' K
  · exact (OnePoint.isClosed_iff_of_mem h).mpr (isClosed_discrete _)
  refine (OnePoint.isClosed_iff_of_notMem h).mpr ⟨isClosed_discrete _, ?_⟩
  have hfin : (dot ⁻¹' K).Finite := by
    by_contra hi
    obtain ⟨b, t, ht⟩ := (D.infinite_blocks hK hi).nonempty
    exact h ⟨pt b t, ht, rfl⟩
  apply Finite.isCompact
  refine hfin.subset ?_
  rintro n ⟨(m | ⟨b,t⟩), hx, he⟩
  · obtain rfl := OnePoint.coe_injective he
    exact hx
  exact (OnePoint.infty_ne_coe n he).elim

/-- The entire convergent sequence has no compact lift. -/
theorem no_lift : ¬ IsCompactCoveringMap (collapse (D := D)) := by
  intro hf
  obtain ⟨K, hK, he⟩ := hf.2.2 _ isCompact_univ
  refine D.infinite_blocks hK.isClosed ?_ (D.finite_blocks hK)
  refine infinite_univ.mono fun n _ ↦ ?_
  have hn : (n : OnePoint ℕ) ∈ collapse '' K := he.symm ▸ mem_univ _
  obtain ⟨(m | ⟨b,t⟩), hx, hx'⟩ := hn
  · obtain rfl := OnePoint.coe_injective hx'
    exact hx
  exact (OnePoint.infty_ne_coe n hx').elim

include D in
/-- A diagram provides a counterexample to the Hausdorff question. -/
theorem counterexample : ¬ HausdorffClosedMapSnNetworkCompactCovering := by
  intro h
  exact D.no_lift (h D.X (OnePoint ℕ) collapse D.continuous_collapse D.closed_map
    D.surjective ⟨D.network, D.sn, D.sigma⟩)

end Diagram

end TopologyByExample.OpenProblems.CondensedTopology.Sn
