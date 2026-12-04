/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Spaces.RoyLattice

/-!
# The attachment locus in the punctured Roy lattice

All levels except the second form the attachment locus. Each nonempty clopen set
meets that locus because the closure of an interval on the second level reaches the first.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.UltrafilterCap

open RoyLattice

/-- All levels of the punctured Roy lattice except the level indexed by one. -/
def royLocus : Set Point := {p | idx p ≠ 1}

/-- A nonempty clopen subset meets the attachment locus. -/
theorem royLocus_hits (s : Set Point) (hs : IsClopen s) (hne : s.Nonempty) :
    (s ∩ royLocus).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  by_cases hk : idx p ≠ 1
  · exact ⟨p, hp, hk⟩
  have hp1 := not_not.mp hk
  obtain ⟨v, hv, hvs⟩ := (hasBasis_point p).mem_iff.mp (hs.isOpen.mem_nhds hp)
  obtain ⟨r, hr, hrv⟩ := level_meets 0 (hv.1.trans hv.2)
  let q : Point := ⟨(0,r),hr⟩
  refine ⟨q, ?_, Nat.zero_ne_one⟩
  apply hs.isClosed.closure_subset
  apply closure_mono hvs
  rw [isEmbedding_ordinary.closure_eq_preimage_closure_image]
  exact mem_closure_strip (p := q) hrv 1 (Or.inl hp1) (show Near 0 1 by norm_num [Near])

/-- The complement of the attachment locus contains a nonempty open strip with no isolated point. -/
theorem royLocus_cold_open : ∃ (s : Set Point) (p : Point), IsOpen s ∧ p ∈ s ∧
    Disjoint s royLocus ∧ ¬IsOpen ({p} : Set Point) := by
  obtain ⟨r, hr, hrab⟩ := level_meets 1 (show (0:ℚ) < 1 by norm_num)
  let p : Point := ⟨(1,r),hr⟩
  have ho : IsOpen (strip 1 0 1) := by
    simpa only [preimage_image_eq _ isEmbedding_ordinary.injective] using
      (isOpen_strip 1 0 1).preimage isEmbedding_ordinary.continuous
  refine ⟨strip 1 0 1, p, ho, ⟨Or.inl rfl, hrab⟩, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hK
    have hn := hx.1
    change idx x ≠ 1 at hK
    unfold Near at hn
    omega
  · exact fun h ↦ not_hasIsolatedPoint_point ⟨p,h⟩

end TopologyByExample.UltrafilterCap
