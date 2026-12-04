/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.OpenFibreResolution
public import TopologyByExample.Spaces.UltrafilterVectors
public import TopologyByExample.Spaces.RudinStatements
public import TopologyByExample.Theorems.NormalCountablyMetacompact
public import TopologyByExample.Theorems.PSpaces

/-!
# Ultrafilter vectors with Dowker fibres

Resolve each ordinary vector by a copy of Rudin's Dowker space, keeping each pole a single point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.UltrafilterVectors

/-- The open stratum of ordinary vectors. -/
def ordinary : Set Space := (range Space.pole)ᶜ

/-- The resolution with Dowker fibres over the ordinary vectors. -/
abbrev RudinResolution := OpenFibreResolution ordinary RudinDowker.Space

namespace RudinResolution

private theorem open_ordinary : IsOpen ordinary := closed_poles.isOpen_compl

private theorem poles_nonempty : ordinaryᶜ.Nonempty := ⟨Space.pole 0, fun h ↦ h ⟨0, rfl⟩⟩

/-- Distinct poles survive in the resolution. -/
theorem not_subsingleton : ¬Subsingleton RudinResolution := by
  intro h
  let a (n : ℕ) : RudinResolution :=
    OpenFibreResolution.unsplit (x := Space.pole n) (fun h ↦ h ⟨n, rfl⟩)
  have he := congrArg OpenFibreResolution.proj (h.elim (a 0) (a 1))
  cases he

instance : Nontrivial RudinResolution := not_subsingleton_iff_nontrivial.mp not_subsingleton

/-- The resolved space is Hausdorff. -/
theorem t2Space : T2Space RudinResolution := inferInstance

/-- No separation by disjoint closed neighbourhoods exists for some pair of points. -/
theorem not_t25Space : ¬T25Space RudinResolution :=
  OpenFibreResolution.not_t25Space_of_base open_ordinary UltrafilterVectors.not_t25Space

/-- Every continuous real-valued function is constant. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace RudinResolution :=
  OpenFibreResolution.stronglyConnectedSpace open_ordinary poles_nonempty

/-- Every two nondegenerate connected sets meet at a pole. -/
theorem biconnectedSpace : BiconnectedSpace RudinResolution := by
  let : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  apply OpenFibreResolution.biconnectedSpace open_ordinary poles_nonempty
  intro A B hA hnA hB hnB
  obtain ⟨n, ha, hb⟩ := Filter.nonempty_of_mem (inter_mem (large_trace hA hnA) (large_trace hB hnB))
  exact ⟨Space.pole n, fun hn ↦ hn ⟨n, rfl⟩, ha, hb⟩

/-- Removing one point leaves a nondegenerate connected subset. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint RudinResolution :=
  OpenFibreResolution.not_hasDispersionPoint open_ordinary UltrafilterVectors.not_hasDispersionPoint

/-- The closed Dowker fibre over the zero vector obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RudinResolution := by
  apply OpenFibreResolution.not_countablyMetacompactSpace (U := ordinary)
  · exact ⟨Space.vec 0, fun ⟨_, h⟩ ↦ by cases h⟩
  · intro h
    exact RudinDowker.not_countablyParacompactSpace
      countablyParacompactSpace_of_normal_countablyMetacompact

end RudinResolution

end TopologyByExample.UltrafilterVectors
