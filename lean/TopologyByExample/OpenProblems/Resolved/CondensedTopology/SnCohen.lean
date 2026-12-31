/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnStatement
import all TopologyByExample.OpenProblems.Resolved.CohenCompacta.Density
import TopologyByExample.Forcing.Cohen.SplittingNumber
import TopologyByExample.Forcing.Cohen.Reals
import TopologyByExample.Forcing.Cohen.AlephTwo
import TopologyByExample.Forcing.Constructible.Consequences

/-!
# Short traces and simultaneous splitting in the Cohen model

After adding ℵ₂ Cohen reals over GCH, the ground subsets of ω₁ have few
traces on each countable initial segment. For each new set of natural
numbers, a countable support for its name suffices to split all infinite
traces defined by finite lists of bit requirements.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

universe u

namespace TopologyByExample.Forcing.Sn

open TransitiveModel SmallSplitting

variable {M : Set ZFSet.{u}} [TransitiveModel M] {κ i n b m F A B S : ZFSet.{u}}
  {G : Set ZFSet.{u}} (hk : κ ∈ M)

/-- All the prescribed bits in a finite list occur together in one condition. -/
private theorem together (hG : IsGeneric (cohenPoset M κ hk) G)
    {T : Set ZFSet.{u}} (ht : T.Finite)
    (hp : ∀ j ∈ T, Paint (genericSet (cohenPoset M κ hk) G) j n b) :
    ∃ q ∈ G, ∀ j ∈ T, Entry q j n b := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨_, hG.one_mem, by simp⟩
  | @insert j T _ _ ih =>
    obtain ⟨p, hpG, hbit⟩ := hp j (Set.mem_insert _ _)
    obtain ⟨q, hqG, hq⟩ := ih (fun k h ↦ hp k (Set.mem_insert_of_mem _ h))
    refine ⟨_, union_in hk hG ((mem_genericSet hG.subset).mp hpG) hqG, ?_⟩
    rintro k (rfl | hk')
    · exact ZFSet.mem_union.mpr (.inl hbit)
    exact ZFSet.mem_union.mpr (.inr (hq k hk'))

/-- The two lists of requirements can be witnessed without assigning
anything on a row outside both lists. -/
private theorem restricted (hG : IsGeneric (cohenPoset M κ hk) G)
    (ha : A ∈ M) (hb : B ∈ M) (hfa : Set.Finite {x | x ∈ A}) (hfb : Set.Finite {x | x ∈ B})
    (hia : i ∉ A) (hib : i ∉ B)
    (h : Pattern S (genericSet (cohenPoset M κ hk) G) ∅ (zfNat 1) A B n) :
    ∃ q ∈ G, ZFSet.pair i n ∉ dom q ∧
      (∀ j ∈ A, Entry q j n ∅) ∧ ∀ j ∈ B, Entry q j n (zfNat 1) := by
  obtain ⟨a, hag, ha'⟩ := together hk hG hfa h.2.1
  obtain ⟨b, hbg, hb'⟩ := together hk hG hfb h.2.2
  have hab := union_in hk hG hag hbg
  let q := ZFSet.sep (fun z ↦ ∃ j ∈ A ∪ B, ∃ m ∈ ZFSet.omega, ∃ d ∈ zfNat 2,
    z = ZFSet.pair (ZFSet.pair j m) d) (a ∪ b)
  have hq : q ∈ (cohenPoset M κ hk).P :=
    (cohenPoset_restrict_coord_mem hk (union_mem ha hb) (hG.subset hab)).2
  have hqG := hG.upward hab hq ((cohenPoset_le_iff hk).mpr ⟨hG.subset hab, hq, ZFSet.sep_subset⟩)
  have copy {j d : ZFSet.{u}} (hj : j ∈ A ∪ B) (hbit : Entry (a ∪ b) j n d) :
      Entry q j n d := by
    obtain ⟨⟨_, hn⟩, hd⟩ := CohenSymmetry.bit_bounds hk (hG.subset hab) hbit
    exact ZFSet.mem_sep.mpr ⟨hbit, j, hj, n, hn, d, hd, rfl⟩
  refine ⟨q, hqG, ?_, fun j hj ↦ copy (ZFSet.mem_union.mpr (.inl hj))
    (ZFSet.mem_union.mpr (.inl (ha' j hj))), fun j hj ↦ copy (ZFSet.mem_union.mpr (.inr hj))
      (ZFSet.mem_union.mpr (.inr (hb' j hj)))⟩
  intro hd
  obtain ⟨d, he⟩ := mem_dom.mp hd
  obtain ⟨_, j, hj, _, _, _, _, heq⟩ := ZFSet.mem_sep.mp he
  obtain rfl := (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp heq).1).1
  exact (ZFSet.mem_union.mp hj).elim hia hib

/-- The condition witnesses membership in the real, both finite lists
of prescribed bits and the additional bit on the fresh row. -/
private def Decides (w m i b F A B e o p : ZFSet.{u}) : Prop :=
  ∃ n ∈ w, m ∈ n ∧ Entry p i n b ∧ (∀ j ∈ A, Entry p j n e) ∧
    (∀ j ∈ B, Entry p j n o) ∧ ∃ D ∈ ran F, ZFSet.pair n D ∈ F ∧ ∃ p' ∈ D, p' ⊆ p

open PureDelta0 in
private theorem decides_def :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
      Decides (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9)) :=
  bex 0 ((mem 2 0).and ((entry_def 10 3 0 4).and
    ((ball 6 (entry_def 11 0 1 9)).and ((ball 7 (entry_def 11 0 1 10)).and
      (bex_ran 5 ((pair_mem 1 0 6).and (bex 0 (subset 0 12))))))))

private theorem decides_definable (hm : m ∈ M) (hi : i ∈ M) (hb : b ∈ M)
    (hf : F ∈ M) (ha : A ∈ M) (hb' : B ∈ M) :
    Definable1 M (Decides ZFSet.omega m i b F A B ∅ (zfNat 1)) :=
  ((((((((decides_def.toDefinablePred.spec omega_mem).spec hm).spec hi).spec hb).spec
    hf).spec ha).spec hb').spec (empty_mem M)).spec (trans omega_mem (zfNat_mem_omega 1))

/-- Extend any unbounded pattern by a prescribed bit on one more row,
avoiding only the support of the nice name and the given lists. -/
private theorem refine_pattern (hG : IsGeneric (cohenPoset M κ hk) G)
    (hf : F ∈ funsIn M ZFSet.omega (antichainsIn M (cohenPoset M κ hk)))
    (hs : ∀ n ∈ ZFSet.omega, n ∈ S ↔ Hit F (genericSet (cohenPoset M κ hk) G) n)
    (ha : A ∈ M) (hb : B ∈ M) (hfa : Set.Finite {x | x ∈ A}) (hfb : Set.Finite {x | x ∈ B})
    (hi : i ∈ κ) (hif : i ∉ CohenSymmetry.support F) (hia : i ∉ A) (hib : i ∉ B)
    (hu : Unbounded ZFSet.omega S (genericSet (cohenPoset M κ hk) G) ∅ (zfNat 1) A B)
    (hm : m ∈ ZFSet.omega) (hbit : b ∈ zfNat 2) :
    ∃ n ∈ ZFSet.omega, m ∈ n ∧
      Pattern S (genericSet (cohenPoset M κ hk) G) ∅ (zfNat 1) A B n ∧
      Paint (genericSet (cohenPoset M κ hk) G) i n b := by
  let P := cohenPoset M κ hk
  obtain ⟨hfm, hff⟩ := (mem_funsIn omega_mem (antichainsIn_mem P)).mp hf
  have hbm := trans (trans (M := M) omega_mem (zfNat_mem_omega 2)) hbit
  have hex : ∃ p ∈ G, Decides ZFSet.omega m i b F A B ∅ (zfNat 1) p := by
    refine CohenSymmetry.meets_of_cofinal hG (decides_definable (trans omega_mem hm)
      (trans hk hi) hbm hfm ha hb) ?_
    intro p hp
    obtain ⟨n, hn, hmn, hpat, hnp⟩ := fresh hk (hG.subset hp) hm hu i
    obtain ⟨q, hq, hnq, ha', hb'⟩ := restricted hk hG ha hb hfa hfb hia hib hpat
    obtain ⟨D, hd, hnd, u, huD, hug⟩ := (hs n hn).mp hpat.1
    have hu' := (mem_genericSet hG.subset).mp hug
    have hr := union_in hk hG hp (union_in hk hG hq hu')
    have hfresh : ZFSet.pair i n ∉ dom (p ∪ (q ∪ u)) := by
      intro hd'
      obtain ⟨d, he⟩ := mem_dom.mp hd'
      rcases ZFSet.mem_union.mp he with h | h
      · exact hnp (mem_dom.mpr ⟨d, h⟩)
      rcases ZFSet.mem_union.mp h with h | h
      · exact hnq (mem_dom.mpr ⟨d, h⟩)
      exact hif (CohenSymmetry.mem_coordinates.mpr
        ⟨u, ZFSet.mem_sUnion.mpr ⟨D, hd, huD⟩, n, d, h⟩)
    obtain ⟨t, ht, hsub, he⟩ := write hk (hG.subset hr) hi hn hbit hfresh
    have hqt : q ⊆ t := fun _ hz ↦ hsub (ZFSet.mem_union.mpr
      (.inr (ZFSet.mem_union.mpr (.inl hz))))
    exact ⟨t, ht, (cohenPoset_le_iff hk).mpr ⟨ht, hG.subset hp,
      fun _ hz ↦ hsub (ZFSet.mem_union.mpr (.inl hz))⟩, n, hn, hmn, he,
      fun j hj ↦ hqt (ha' j hj), fun j hj ↦ hqt (hb' j hj), D, hd, hnd, u, huD,
      fun _ hz ↦ hsub (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inr hz))))⟩
  obtain ⟨p, hp, n, hn, hmn, he, ha', hb', D, _, hnd, u, huD, hup⟩ := hex
  have hg := (mem_genericSet hG.subset).mpr hp
  exact ⟨n, hn, hmn, ⟨(hs n hn).mpr (hit_below hk hG hp hff hn hnd huD hup),
    fun j hj ↦ ⟨p, hg, ha' j hj⟩, fun j hj ↦ ⟨p, hg, hb' j hj⟩⟩, p, hg, he⟩

include hk in
/-- Every finite subset of a ground set belongs to the ground. -/
private theorem ground {N : Set ZFSet.{u}} (hs : A ⊆ κ) (hf : FiniteAt N ZFSet.omega A) :
    A ∈ M := by
  obtain ⟨T, ht, _, he⟩ := exists_isFiniteIn_of_finite (finiteAt_iff.mp hf).finite
    (fun _ hx ↦ trans hk (hs hx))
  exact (show T = A from ZFSet.ext he) ▸ ht

variable (N : CTM.{u}) (hk' : κ ∈ N.carrier)
  (hG : IsGeneric (cohenPoset N.carrier κ hk') G)

/-- The exceptional set for a real is just the support of its nice name.
It works for all the finite lists in the generic extension. -/
private theorem splitting_extension :
    let T := (N.extend (cohenPoset N.carrier κ hk') hG).carrier
    Splitting T κ (powersetIn T ZFSet.omega) ZFSet.omega
      (genericSet (cohenPoset N.carrier κ hk') G) ∅ (zfNat 1) := by
  let P := cohenPoset N.carrier κ hk'
  intro T S hs
  obtain ⟨τ, ht, hn, rfl⟩ := ((mem_powersetIn (M := T) omega_mem).mp hs).1
  obtain ⟨F, hf, hsup, hv⟩ :=
    CohenSymmetry.countable_nice_name N hk' omega_mem isCountableIn_omega ht hn
  obtain ⟨hsm, _, hsc⟩ := (mem_cntSubsetsIn hk').mp hsup
  have hup := subset_genericExtension P hG.one_mem
  have hfun := ((mem_funsIn omega_mem (antichainsIn_mem P)).mp hf).2
  have he (n : ZFSet.{u}) (hw : n ∈ ZFSet.omega) :
      n ∈ val G τ ↔ Hit F (genericSet P G) n :=
    (hv n hw G hG).trans (hit_iff hG hfun hw).symm
  refine ⟨_, hup hsm, countable_up hup hsc, ?_⟩
  intro A _ B _ ha hb hfa hfb i hi his hia hib hu m hm
  have h (b : ZFSet.{u}) (hb' : b ∈ zfNat 2) :=
    refine_pattern hk' hG hf he (ground hk' ha hfa) (ground hk' hb hfb)
      (finiteAt_iff.mp hfa).finite (finiteAt_iff.mp hfb).finite hi his hia hib hu hm hb'
  exact ⟨h _ (mem_zfNat_two_iff.mpr (.inl rfl)), h _ (mem_zfNat_two_iff.mpr (.inr rfl))⟩

include hG in
/-- At every position the generic Cohen row displays exactly one bit. -/
private theorem unique_bit (hi : i ∈ κ) (hn : n ∈ ZFSet.omega) :
    Paint (genericSet (cohenPoset N.carrier κ hk') G) i n ∅ ↔
      ¬ Paint (genericSet (cohenPoset N.carrier κ hk') G) i n (zfNat 1) := by
  constructor
  · rintro ⟨p, hp, h0⟩ ⟨q, hq, h1⟩
    have hcomp := hG.toIsFilter.compat ((mem_genericSet hG.subset).mp hp)
      ((mem_genericSet hG.subset).mp hq)
    exact zfNat_ne_of_ne (show 0 ≠ 1 by decide) (CohenSymmetry.compatible_bits hk' hcomp h0 h1)
  intro h
  obtain ⟨hreal, _⟩ := cohenReal_mem_cantorRealsIn N hk' hi hG
  obtain ⟨b, hb, _⟩ := (mem_cantorRealsIn.mp hreal).2.2 n hn
  obtain ⟨_, _, _, _, hb', he, hf⟩ := (mem_cohenReal N hk').mp hb
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
  rcases mem_zfNat_two_iff.mp hb' with rfl | rfl
  · exact ZFSet.mem_sUnion.mp hf
  exact (h (ZFSet.mem_sUnion.mp hf)).elim

/-- The ground power set of ω₁ has at least as many members as there are new reals.
On each countable initial segment the traces can be coded by ground reals. -/
private theorem shortTraces_extension {T : Set ZFSet.{u}} [TransitiveModel T]
    (hup : M ⊆ T) (hch : CHIn M) (hc : HasInjectionIn T (powersetIn T ZFSet.omega)
      (aleph2In M)) :
    ShortTraces T (aleph1In M) (powersetIn T ZFSet.omega) := by
  have h₁ : aleph1In M ∈ M := aleph1In_mem
  have h₂ : aleph2In M ∈ M := aleph2In_mem
  obtain ⟨g, hg, hgi⟩ := hasInjectionIn_cardSuccIn_powersetIn h₁
  refine ⟨_, hup (powersetIn_mem h₁), hasInjectionIn_trans (powersetIn_mem omega_mem)
    (hup h₂) (hup (powersetIn_mem h₁)) hc ⟨g, hup hg, hgi⟩,
    fun _ hx ↦ ((mem_powersetIn h₁).mp hx).2, ?_⟩
  intro δ hδ
  have hd := trans h₁ hδ
  have hinj := hasInjectionIn_powersetIn_of_hasInjectionIn hd omega_mem
    (isCountableIn_of_mem_aleph1In hδ)
  obtain ⟨f, hf, hfi⟩ := hasInjectionIn_trans (powersetIn_mem hd) (powersetIn_mem omega_mem)
    h₁ hinj hch
  refine ⟨_, hup (powersetIn_mem hd), ⟨f, hup hf, hfi⟩, fun x hx ↦ ?_⟩
  have hxm := ((mem_powersetIn h₁).mp hx).1
  exact ⟨x ∩ δ, (mem_powersetIn hd).mpr ⟨inter_mem hxm hd,
    fun _ h ↦ (ZFSet.mem_inter.mp h).2⟩, fun d hd' ↦ by rw [ZFSet.mem_inter, and_iff_left hd']⟩

/-- Adding ℵ₂ Cohen reals to a constructible countable transitive model
gives the joint hypothesis for the counterexample to TBE-OP-11802. -/
public theorem exists_model : ∃ T : CTM.{u}, Hypothesis T.carrier := by
  obtain ⟨M, _, hGCH, _, _⟩ := exists_ctm_constructible.{u}
  have hk := aleph2In_mem (M := M.carrier)
  let P := cohenPoset M.carrier (aleph2In M.carrier) hk
  obtain ⟨G, hG, _⟩ := exists_generic M P P.one_mem_P
  obtain ⟨hc, hp, _, _⟩ := cohenPoset_aleph2_cardinal_axioms M hGCH hG
  have h₁ := ccc_aleph1In_eq M P (cohenPoset_hasCCC hk) hG
  have h₂ := ccc_aleph2In_eq M P (cohenPoset_hasCCC hk) hG
  have hup := subset_genericExtension P hG.one_mem
  refine ⟨M.extend P hG, hp, ?_⟩
  unfold ContinuumEqAleph2In at hc
  rw [h₂] at hc
  rw [h₂, h₁]
  exact ⟨hc.2, shortTraces_extension hup (gchIn_implies_chIn hGCH) hc.2,
    ∅, empty_mem _, rfl, _, trans omega_mem (zfNat_mem_omega 1),
    _, genericSet_mem_genericExtension P hG.toIsFilter,
    fun _ hi _ hn ↦ unique_bit M hk hG hi hn, splitting_extension M hk hG⟩

end TopologyByExample.Forcing.Sn
