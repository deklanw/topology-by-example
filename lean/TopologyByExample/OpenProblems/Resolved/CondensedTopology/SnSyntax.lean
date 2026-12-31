/-
Copyright (c) 2026 Deklan Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Deklan Webster
-/
module

public import TopologyByExample.OpenProblems.Resolved.CondensedTopology.SnStatement
public import TopologyByExample.Forcing.Certificates.Basic
import TopologyByExample.Forcing.CohenSymmetry.Syntax
import TopologyByExample.Forcing.Principles.Sentences
import TopologyByExample.Forcing.Sentences.Cardinals
import TopologyByExample.OpenProblems.Resolved.CohenCompacta.Syntax

/-!
# A sentence for short traces and simultaneous splitting

The syntax uses the four cardinal parameters supplied by the uniform
interpretation of ℵ₂, ℵ₁, the power set of ω and ω.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

namespace TopologyByExample.Forcing.Sn

open PureDelta0 SmallSplitting

private theorem paint_def (G i n b : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{0} ↦ Paint (ρ G) (ρ i) (ρ n) (ρ b)) :=
  bex G (entry_def 0 (i + 1) (n + 1) (b + 1))

private theorem pattern_def (S G e o A B n : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{0} ↦
      Pattern (ρ S) (ρ G) (ρ e) (ρ o) (ρ A) (ρ B) (ρ n)) :=
  (mem n S).and ((ball A (paint_def (G + 1) 0 (n + 1) (e + 1))).and
    (ball B (paint_def (G + 1) 0 (n + 1) (o + 1))))

private theorem splitAt_def (w S G e o A B i : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{0} ↦
      SplitAt (ρ w) (ρ S) (ρ G) (ρ e) (ρ o) (ρ A) (ρ B) (ρ i)) := by
  have p := pattern_def (S + 2) (G + 2) (e + 2) (o + 2) (A + 2) (B + 2) 0
  have q := paint_def (G + 2) (i + 2) 0
  exact (ball w (bex (w + 1) ((mem 1 0).and p))).imp (ball w
    ((bex (w + 1) ((mem 1 0).and (p.and (q (e + 2))))).and
      (bex (w + 1) ((mem 1 0).and (p.and (q (o + 2)))))))

private theorem splitting_def (κ V w G e o : ℕ) :
    PureFormula (fun T : Set ZFSet.{0} ↦ fun ρ ↦
      Splitting T (ρ κ) (ρ V) (ρ w) (ρ G) (ρ e) (ρ o)) :=
  PureFormula.ball V (PureFormula.ex ((PureFormula.hasInjectionIn 0 (w + 2)).and
    (PureFormula.all (PureFormula.all ((subset 1 (κ + 4)).toPureFormula.imp
      ((subset 0 (κ + 4)).toPureFormula.imp ((CohenSymmetry.finite_def (w + 4) 1).imp
        ((CohenSymmetry.finite_def (w + 4) 0).imp
          (ball (κ + 4) ((mem 0 3).not.imp ((mem 0 2).not.imp ((mem 0 1).not.imp
            (splitAt_def (w + 5) 4 (G + 5) (e + 5) (o + 5) 2 1 0))))).toPureFormula))))))))

private theorem shortTraces_def (O V : ℕ) :
    PureFormula (fun T : Set ZFSet.{0} ↦ fun ρ ↦ ShortTraces T (ρ O) (ρ V)) :=
  PureFormula.ex ((PureFormula.hasInjectionIn (V + 1) 0).and
    ((ball 0 (subset 0 (O + 2))).toPureFormula.and
      (PureFormula.ball (O + 1) (PureFormula.ex ((PureFormula.hasInjectionIn 0 (O + 3)).and
        (ball 2 (bex 1 (ball 3 ((mem 0 2).iff (mem 0 1))))).toPureFormula)))))

private theorem statement_def :
    PureFormula (fun T : Set ZFSet.{0} ↦ fun ρ ↦ Statement T (ρ 0) (ρ 1) (ρ 2) (ρ 3)) :=
  (PureFormula.hasInjectionIn 2 0).and ((shortTraces_def 1 2).and (PureFormula.ex
    ((isEmpty 0).toPureFormula.and (PureFormula.ex (PureFormula.ex
      ((ball 3 (ball 7 ((paint_def 2 1 0 4).iff (paint_def 2 1 0 3).not))).toPureFormula.and
        (splitting_def 3 5 6 0 2 1)))))))

/-- The joint assertion is expressed by a single sentence in every transitive model. -/
public theorem exists_sentence : ∃ φ : ZFFormula, φ.IsSentence ∧
    ∀ N : Set ZFSet.{0}, ∀ [TransitiveModel N], Satisfies N φ ↔ Hypothesis N := by
  obtain ⟨φ, hs, he⟩ := PureFormula.exists_sentence_aleph2 (P := Statement) statement_def
  exact ⟨powerAleph1EqContinuumSentence.and φ, by
    change max _ _ = 0
    rw [isSentence_powerAleph1EqContinuumSentence, hs]
    rfl, fun N _ ↦ and_congr satisfies_powerAleph1EqContinuumSentence_iff (he N)⟩

end TopologyByExample.Forcing.Sn
