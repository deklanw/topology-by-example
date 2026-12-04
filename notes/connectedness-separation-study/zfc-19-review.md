# ZFC audit of nineteen selected profiles

Sixteen profiles have witnesses, two are impossible, and one remains open. Five of the
sixteen witnesses and the two exclusions were already present in the study at
`7e8f5996`. The eleven additional witnesses exhaust eleven of the twelve candidate
profiles that had no witness under any of the assumptions in that checkpoint.
The [canonical manifest](../../content/certificates/connectedness-separation-covering/manifest.json)
now records 844 ZFC witnesses among 934 candidates. The two exclusions had already been removed
from the 934 candidates, so adding the witnesses leaves the denominator at 934.

[One Lean module](../../lean/TopologyByExample/Wip/ZfcStudyAudit.lean) brings the full
audit together. Its `sixteen_witnesses` and `two_exclusions` theorems use the study’s
official 28-coordinate definition and have transitive standard-axiom checks.
The IDs in the table are the original working IDs. The bit strings follow the
[property order](../../content/slices/connectedness-separation-covering.md)
from left to right, beginning with T₀. The source of each proof is linked.

| ID | Profile | ZFC | Witness or obstruction | Lean declaration |
|---:|---|---|---|---|
| 1 | `1000000100100000000000010000` | Witness | Scattered product of the interval and ω₁ with a natural-number tail | [existingRow1](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 2 | `1000000110100000000000010000` | Impossible | Completely normal, connected and scattered implies path connected | [excludedRow2](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 3 | `1000000110100000000000010001` | Impossible | Same implication, with countable metacompactness | [excludedRow3](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 4 | `1100000000100000100100000000` | Witness | Punctured Knaster fan attachment with an extra power of the natural numbers | [row4](../../lean/TopologyByExample/Wip/ZfcCapProfiles.lean) |
| 5 | `1100000000100000100100000001` | Witness | Punctured Knaster fan attachment with an extra singleton | [row5](../../lean/TopologyByExample/Wip/ZfcCapProfiles.lean) |
| 6 | `1100000000100000101100000000` | Witness | Roy lattice attachment with an extra power of the natural numbers | [row6](../../lean/TopologyByExample/Wip/ZfcCapProfiles.lean) |
| 7 | `1100000000100000101100000001` | Witness | Roy lattice attachment with an extra singleton | [row7](../../lean/TopologyByExample/Wip/ZfcCapProfiles.lean) |
| 8 | `1100000000100000111100000000` | Witness | Corkscrew dispersion tree over the two-limit space and Rudin’s space | [existingRow8](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 9 | `1100000000100100101100000000` | Witness | Full ultrafilter attachment to a power of the natural numbers | [power_profile](../../lean/TopologyByExample/Wip/ZfcUltrafilterRow.lean) |
| 12 | `1110000000100000101100000000` | Witness | Finite-vector ultrafilter space with Dowker fibres | [row12](../../lean/TopologyByExample/Wip/ZfcVectorProfiles.lean) |
| 13 | `1110000000100000101100000001` | Witness | Countable finite-vector ultrafilter space | [row13](../../lean/TopologyByExample/Wip/ZfcVectorProfiles.lean) |
| 14 | `1110000000100000111100000000` | Witness | Corkscrew dispersion tree with non-Urysohn and Rudin summands | [existingRow14](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 15 | `1110000000100000111100000001` | Witness | Corkscrew dispersion tree with a non-Urysohn summand | [existingRow15](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 18 | `1111000000100000101100000000` | Witness | Ultrafilter corkscrew tree with irregular lattice and Dowker fibres | [row18](../../lean/TopologyByExample/Wip/ZfcTreeProfiles.lean) |
| 19 | `1111000000100000101100000001` | Witness | Countable ultrafilter Roy tree | [row19](../../lean/TopologyByExample/Wip/ZfcTreeProfiles.lean) |
| 20 | `1111000000100000111100000000` | Witness | Corkscrew dispersion tree with irregular lattice and Rudin summands | [existingRow20](../../lean/TopologyByExample/Wip/ZfcUpstreamProfiles.lean) |
| 23 | `1111010000100000101100000000` | Witness | Ultrafilter corkscrew tree with Dowker fibres | [row23](../../lean/TopologyByExample/Wip/ZfcTreeProfiles.lean) |
| 24 | `1111010000100000101100000001` | Witness | Ultrafilter corkscrew tree | [row24](../../lean/TopologyByExample/Wip/ZfcTreeProfiles.lean) |
| 36 | `1111111111100000100100000111` | Open | Completely metrizable biconnected space without a dispersion point | [exists_row36_iff](../../lean/TopologyByExample/Theorems/CompletelyMetrizableBiconnectedDispersion.lean) |

## What the last two cases establish

The tree for row 24 is regular, T₁, biconnected, strongly connected, countably
metacompact, and has no dispersion point. Regularity comes from shrinking open
sets recursively along the tree. Each continuous real function is constant.
Two distinct poles therefore prevent functional Hausdorff separation, hence
complete regularity. This supplies a counterexample to the proposed implication.

For row 36 the [two-way reduction](../../lean/TopologyByExample/Theorems/CompletelyMetrizableBiconnectedDispersion.lean)
identifies the exact profile with the existence of a nontrivial completely
metrizable biconnected space without a dispersion point. The equivalence holds
without separability. Lipham explicitly asks the separable version in
[§7, Question 1](https://arxiv.org/pdf/1608.00292#page=13).

The [compact intersection theorem](../../lean/TopologyByExample/Theorems/CompactClopenTransversal.lean)
narrows the Polish case. In a second countable normal Hausdorff totally
disconnected space, a compact countable set meeting every nonempty clopen
set is the whole space. Consequently, if two closed totally disconnected sets
cover a nontrivial connected separable metrizable space and their intersection
is countable, that intersection is noncompact. Neither conclusion decides
the existence question. For a **separable** witness of this exact row, the
[formal Polish dichotomy](../../lean/TopologyByExample/Wip/ZfcRow36Polish.lean)
now yields a noncompact countable transversal in its first branch.

## Independent reviews

Claude Fable 5.2 (Claude Code) and Gemini 4 Neon (agy, medium) each reviewed the
proof sources for all 19 original IDs. Both returned the verdict in the first table for
every ID. Their reviews were source inspections. The compiler and standard-axiom checks
were run separately. The following are brief summaries of the individual reviews.

| ID | Fable 5.2 | Gemini 4 Neon |
|---:|---|---|
| 1 | Identified the ordinal-level space with a natural-number tail. | Matched the space to the official witness shard. |
| 2 | The three positive premises force path connectedness, contradicting bit 11. | Confirmed the exclusion and suggested allowing every universe. |
| 3 | The same proof is independent of the countable metacompactness bit. | Confirmed the exclusion for the second word. |
| 4 | Checked the height function. The extra factor is the power of the natural numbers. | Checked the fan attachment and the 28-bit word. |
| 5 | Checked the countably metacompact side of the fan pair. | Confirmed the singleton variant gives the second word. |
| 6 | Checked why the real image is countable and local connectedness fails. | Confirmed the attachment uses the Roy lattice. |
| 7 | Countability and T₁ give the covering property. | Confirmed the corresponding countably metacompact profile. |
| 8 | Identified the dispersion theorem needed for the two-limit base. | Matched the two-limit and Rudin sum to the official witness. |
| 9 | Checked hyperconnectedness and the closed power obstructing the covering property. | Verified the full attachment and its four determining signs. |
| 12 | Non-Urysohn separation comes from the vector base. The closed fibre carries the covering obstruction. | Matched the resolved space to its exact profile. |
| 13 | Checked the vector topology, intersection of closures and large traces. | Accepted the countable vector witness without a literature assumption. |
| 14 | Identified the non-Urysohn and covering obstructions in the two summands. | Matched the non-Urysohn/Rudin tree to its official shard. |
| 15 | Checked the countable T₁ base used on the positive covering side. | Matched the non-Urysohn tree to its official shard. |
| 18 | Confirmed the irregular lattice and Rudin fibres on the corkscrew tree. | Checked the six determining signs and exact word. |
| 19 | Verified the countable Roy tree as a self-contained witness. | Verified its Urysohn, nonregular profile. |
| 20 | Distinguished the irregular lattice from the Roy lattice in the earlier sketch. | Matched the irregular-lattice/Rudin tree to its official shard. |
| 23 | Found that five direct signs select the word uniquely. | Confirmed the regular resolution with a closed Dowker fibre. |
| 24 | Emphasized the role of the distinct poles in excluding the empty-space profile. | Checked the local typeclass argument witnessing failure of functional Hausdorffness. |
| 36 | Accepted both directions of the reduction and the compact-countable obstruction. | Confirmed that the equivalence is unrestricted and the compact obstruction uses second countability. |

The final proofs of the two exclusions work in every Lean universe. The common
witness theorem identifies both internal encodings with the official study row
on each coordinate. The constructions in the first table are those actually
checked by Lean. A further review of the eleven dossiers clarified where the small
ultrafilter-trace hypothesis enters the row 13 biconnectedness proof and how to
compute the boundaries of its basic neighbourhoods. It also corrected a link to
the finite-vector base, identified the closed Rudin summand in row 18, and made
the height-function witnesses in rows 4 and 5 explicit. Both reviewers checked
the strengthened Polish dichotomy separately.

## Review of the Lean proof bodies

At commit `29875683`, Claude Fable 5.2 and Gemini 4 Neon separately reviewed
797 declarations in 46 Lean files. Each reviewer recorded a proof step or
definition for every declaration and marked all 797 as passing. The
[review table](zfc-19-proof-reviews.tsv) gives the source file, line, and both
reviewers’ comments. Its paths and line numbers refer to commit `29875683`,
before promotion of the reviewed modules. It covers every declaration in the 29 new files (302),
plus 495 declarations from the original witness constructions, the Polish
dichotomy, the five existing witness certificates and supporting logic.
Imported results outside this inventory were used at their stated interfaces.

For row 8, both reviewers traced the proof that removing the apex leaves a
totally disconnected subspace, including the relatively clopen sets that
separate nodes with a common root (`D0312`, `D0313`, `D0368`). Fable also
checked the empty-base edge case. The resulting one-point space has a dispersion
point under [the study definition](../../content/properties/has-dispersion-point.md).

Fable sampled the 934 entries of the generated numeric lookup table by hand.
A separate comparison evaluated the Lean lookup at every index and matched
all 934 words to the manifest in order. The aggregate Lean target also built
successfully with warnings treated as errors.

## Reproducing the check

From the Lean directory, run the following commands.

```sh
lake build --wfail TopologyByExample.Wip.ZfcStudyAudit
lake lint -- --no-build TopologyByExample.Wip.ZfcStudyAudit
```

The eleven [canonical space dossiers](../../content/spaces/) give the constructions
and the direct property proofs. The content generator reproduced all 308 signs,
and all 63 generated direct property declarations compiled. The study includes
a [problem page](../../content/problems/completely-metrizable-biconnected-dispersion-point.md)
for the remaining candidate.

The regenerated certificate has input SHA-256
`d9071258f7bff76e3dbf0bec05d1b7d82d08f9a33c359e9c5ce26ac311356b41`.
The 833 earlier profiles retain their witness expressions and proof indices.
A clean library build with warnings treated as errors, the nineteen-profile
audit build and the full Lean lint passed on the promoted sources. All 1,363
tests passed, including certificate regeneration, the strict and draft site
builds, and the browser check of the remaining candidate's problem link.

This note was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
