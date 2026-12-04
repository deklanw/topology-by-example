/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.OpenFibreResolution
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeTrace
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeSeparation
public import TopologyByExample.Spaces.UltrafilterCorkscrewTreeCover
public import TopologyByExample.Spaces.IrregularLattice
public import TopologyByExample.Spaces.RudinStatements
public import TopologyByExample.Theorems.CorkscrewDispersionTreeSeparation
public import TopologyByExample.Theorems.NormalCountablyMetacompact
public import TopologyByExample.Theorems.PSpaces

/-!
# Closed fibres in the ultrafilter corkscrew tree

Putting a closed copy of Rudin's Dowker space over each interior node destroys countable
metacompactness. An irregular lattice in the fibre also obstructs regularity while
preserving Urysohn separation. The countable lattice alone preserves countable metacompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.UltrafilterCorkTree

/-- The open complement of the pole set. -/
def ordinary : Set Space := (range Space.pole)ᶜ

/-- Resolution of all interior nodes, while retaining the shared poles. -/
abbrev Resolved (Y : Type*) := OpenFibreResolution ordinary Y

namespace Resolved

variable {Y : Type*}

private theorem open_ordinary : IsOpen ordinary := closed_poles.isOpen_compl

private theorem nonempty_ordinary : ordinary.Nonempty :=
  ⟨.node .root, fun ⟨_, h⟩ ↦ by cases h⟩

private theorem nonempty_poles : ordinaryᶜ.Nonempty := ⟨Space.pole 0, fun h ↦ h ⟨0, rfl⟩⟩

/-- Distinct poles survive every resolution. -/
theorem not_subsingleton : ¬ Subsingleton (Resolved Y) := by
  intro h
  let a (n : ℕ) : Resolved Y :=
    OpenFibreResolution.unsplit (x := Space.pole n) (fun h ↦ h ⟨n, rfl⟩)
  have he := congrArg OpenFibreResolution.proj (h.elim (a 0) (a 1))
  cases he

variable [TopologicalSpace Y]

/-- All continuous real functions on the resolution are constant. -/
theorem stronglyConnectedSpace [Nonempty Y] : StronglyConnectedSpace (Resolved Y) :=
  OpenFibreResolution.stronglyConnectedSpace open_ordinary nonempty_poles

/-- Every nondegenerate connected subset of the resolution still meets a large set of poles. -/
theorem biconnectedSpace [Nonempty Y] [TotallyDisconnectedSpace Y] :
    BiconnectedSpace (Resolved Y) := by
  apply OpenFibreResolution.biconnectedSpace open_ordinary nonempty_poles
  intro A B hA hnA hB hnB
  obtain ⟨n, hna, hnb⟩ := Filter.nonempty_of_mem
    (inter_mem (large_trace hA hnA) (large_trace hB hnB))
  exact ⟨Space.pole n, fun h ↦ h ⟨n, rfl⟩, hna, hnb⟩

/-- No point of the resolution is a dispersion point. -/
theorem not_hasDispersionPoint [Nonempty Y] : ¬HasDispersionPoint (Resolved Y) :=
  OpenFibreResolution.not_hasDispersionPoint open_ordinary
    UltrafilterCorkTree.not_hasDispersionPoint

/-- A closed Dowker fibre forces failure of countable metacompactness. -/
theorem not_countablyMetacompactSpace (hn : ¬CountablyMetacompactSpace Y) :
    ¬CountablyMetacompactSpace (Resolved Y) :=
  OpenFibreResolution.not_countablyMetacompactSpace nonempty_ordinary hn

/-- Regular fibres preserve regularity. -/
theorem regularSpace [RegularSpace Y] : RegularSpace (Resolved Y) :=
  OpenFibreResolution.regularSpace open_ordinary

/-- Urysohn fibres preserve Urysohn separation. -/
theorem t25Space [T25Space Y] : T25Space (Resolved Y) := OpenFibreResolution.t25Space open_ordinary

/-- A nonregular fibre obstructs regularity of the resolution. -/
theorem not_regularSpace (hn : ¬RegularSpace Y) : ¬RegularSpace (Resolved Y) :=
  OpenFibreResolution.not_regularSpace_of_fibre nonempty_ordinary hn

/-- The resolution over countable T₁ fibres is countably metacompact. -/
theorem countablyMetacompactSpace [Countable Y] [T1Space Y] [Nonempty Y] :
    CountablyMetacompactSpace (Resolved Y) := by
  have : CountablyMetacompactSpace Space := UltrafilterCorkTree.countablyMetacompactSpace
  exact OpenFibreResolution.countablyMetacompactSpace open_ordinary

end Resolved

/-- A regular non-countably-metacompact resolution. -/
abbrev RudinResolution := Resolved RudinDowker.Space

/-- A Urysohn nonregular non-countably-metacompact resolution. -/
abbrev IrregularRudinResolution := Resolved (IrregularLattice ⊕ RudinDowker.Space)

/-- A Urysohn nonregular countably metacompact resolution. -/
abbrev IrregularResolution := Resolved IrregularLattice

private theorem rudin_not_cm : ¬CountablyMetacompactSpace RudinDowker.Space :=
  fun _ ↦ RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

/-- The direct distinguishing properties for resolution by Rudin's Dowker space. -/
theorem rudin_profile :
    RegularSpace RudinResolution ∧ T2Space RudinResolution ∧
    StronglyConnectedSpace RudinResolution ∧ BiconnectedSpace RudinResolution ∧
    ¬HasDispersionPoint RudinResolution ∧
    ¬CountablyMetacompactSpace RudinResolution ∧ ¬Subsingleton RudinResolution := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact ⟨Resolved.regularSpace, inferInstance, Resolved.stronglyConnectedSpace,
    Resolved.biconnectedSpace, Resolved.not_hasDispersionPoint,
    Resolved.not_countablyMetacompactSpace rudin_not_cm, Resolved.not_subsingleton⟩

/-- The direct distinguishing properties with a disjoint lattice and Dowker fibre. -/
theorem irregular_rudin_profile :
    T25Space IrregularRudinResolution ∧ ¬RegularSpace IrregularRudinResolution ∧
    StronglyConnectedSpace IrregularRudinResolution ∧ BiconnectedSpace IrregularRudinResolution ∧
    ¬HasDispersionPoint IrregularRudinResolution ∧
    ¬CountablyMetacompactSpace IrregularRudinResolution ∧
    ¬Subsingleton IrregularRudinResolution := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  have : TotallyDisconnectedSpace (IrregularLattice ⊕ RudinDowker.Space) :=
    S1ClusterCTree.totallyDisconnectedSpace_sum
  have : T25Space (IrregularLattice ⊕ RudinDowker.Space) := S1ClusterCTree.t25Space_sum
  refine ⟨Resolved.t25Space, Resolved.not_regularSpace ?_, Resolved.stronglyConnectedSpace,
    Resolved.biconnectedSpace, Resolved.not_hasDispersionPoint,
    Resolved.not_countablyMetacompactSpace ?_, Resolved.not_subsingleton⟩
  · intro h
    have : RegularSpace IrregularLattice :=
      (IsOpenEmbedding.inl (X := IrregularLattice) (Y := RudinDowker.Space)).isInducing.regularSpace
    exact IrregularLattice.not_semiregularSpace inferInstance
  · intro h
    exact rudin_not_cm (IsClosedEmbedding.inr (X := IrregularLattice)).countablyMetacompactSpace

/-- The direct distinguishing properties with a countable irregular lattice fibre. -/
theorem irregular_profile :
    T25Space IrregularResolution ∧ ¬RegularSpace IrregularResolution ∧
    StronglyConnectedSpace IrregularResolution ∧ BiconnectedSpace IrregularResolution ∧
    ¬HasDispersionPoint IrregularResolution ∧ CountablyMetacompactSpace IrregularResolution ∧
    ¬Subsingleton IrregularResolution := by
  have : Nonempty IrregularLattice := ⟨.corner⟩
  refine ⟨Resolved.t25Space, Resolved.not_regularSpace (fun _ ↦ ?_),
    Resolved.stronglyConnectedSpace, Resolved.biconnectedSpace, Resolved.not_hasDispersionPoint,
    Resolved.countablyMetacompactSpace,
    Resolved.not_subsingleton⟩
  exact IrregularLattice.not_semiregularSpace inferInstance

end TopologyByExample.UltrafilterCorkTree
