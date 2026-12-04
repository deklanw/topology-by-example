/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Wip.ZfcRow36Polish
public import TopologyByExample.Wip.ZfcCapProfiles
public import TopologyByExample.Theorems.CompletelyMetrizableBiconnectedDispersion
public import TopologyByExample.Wip.ZfcTreeProfiles
public import TopologyByExample.Wip.ZfcUltrafilterRow
public import TopologyByExample.Wip.ZfcUpstreamProfiles
public import TopologyByExample.Wip.ZfcVectorProfiles

/-!
# ZFC results for the nineteen selected study profiles

The two finite lists below use the authoritative study row, with the first property in
the least significant bit. The remaining profile is characterised by
`ZfcStudyProfiles.exists_row36_iff`.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.ZfcStudyProfiles

open Slices.ConnectednessSeparationCovering Slices.ConnectednessSeparationCovering.Witnesses

/-- Some topological space has precisely the 28 properties encoded by this word. -/
def RealisesWord (word : ℕ) : Prop :=
  ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = fun i ↦ word.testBit i.val

private theorem realised_of_checked {word : ℕ} (X : Type) [TopologicalSpace X]
    (h : (fun i ↦ Candidates.topologyRow X (Candidates.projection i)) =
      fun i ↦ word.testBit i.val) : RealisesWord word := by
  refine ⟨X, inferInstance, ?_⟩
  have eq : Core.studyRow X = fun i ↦ Candidates.topologyRow X (Candidates.projection i) := by
    funext i
    fin_cases i <;> rfl
  exact eq.trans h

/-- All sixteen witness profiles in the selected group exist without extra axioms. -/
theorem sixteen_witnesses {w : ℕ}
    (hw : w ∈ ([8389761, 590851, 134808579, 852995, 135070723, 984067,
      861187, 852999, 135070727, 984071, 135201799, 853007,
      135070735, 984079, 853039, 135070767] : List ℕ)) :
    RealisesWord w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact existingRow1
  · exact realised_of_checked _ row4
  · exact realised_of_checked _ row5
  · exact realised_of_checked _ row6
  · exact realised_of_checked _ row7
  · exact existingRow8
  · exact realised_of_checked _ UltrafilterCap.power_profile
  · exact realised_of_checked _ row12
  · exact realised_of_checked _ row13
  · exact existingRow14
  · exact existingRow15
  · exact realised_of_checked _ row18
  · exact realised_of_checked _ row19
  · exact existingRow20
  · exact realised_of_checked _ row23
  · exact realised_of_checked _ row24

assert_standard_axioms sixteen_witnesses

/-- Neither of the two scattered profiles is realised. -/
theorem two_exclusions {w : ℕ} (hw : w = 8390017 ∨ w = 142607745) : ¬RealisesWord w := by
  rcases hw with rfl | rfl
  · exact excludedRow2
  · exact excludedRow3

assert_standard_axioms two_exclusions

/-- In a separable witness for the remaining profile, any countable intersection
of two closed totally disconnected sets covering the space is noncompact. -/
theorem row36_noncompact_overlap {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (h : Core.studyRow X = fun i ↦ (235472895 : ℕ).testBit i.val) {A B : Set X}
    (ha : IsClosed A) (hb : IsClosed B) (hu : A ∪ B = Set.univ)
    (hta : IsTotallyDisconnected A) (htb : IsTotallyDisconnected B) (hct : (A ∩ B).Countable) :
    ¬IsCompact (A ∩ B) := by
  obtain ⟨hn, hm, hbi, _⟩ := (row36_iff X).mp h
  have : PreconnectedSpace X := hbi.toPreconnectedSpace
  exact not_isCompact_inter_closed_totallyDisconnected_cover ha hb hu hta htb hct

assert_standard_axioms row36_noncompact_overlap

end TopologyByExample.ZfcStudyProfiles
