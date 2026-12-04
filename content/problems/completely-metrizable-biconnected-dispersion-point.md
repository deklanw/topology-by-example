---
name: Dispersion points in completely metrizable biconnected spaces
origin: literature
status: open
studies: [connectedness-separation-covering]
properties: [completely-metrizable, biconnected, has-dispersion-point, discrete, separable]
combinations:
  - [completely-metrizable, biconnected, ~has-dispersion-point, ~discrete]
lean:
  - declaration: TopologyByExample.ZfcStudyProfiles.exists_row36_iff
    statement: The remaining combination in the study occurs if and only if there exists a completely metrizable biconnected space with at least two points and no dispersion point.
  - declaration: TopologyByExample.not_isCompact_inter_closed_totallyDisconnected_cover
    statement: In a connected second countable metrizable space with at least two points, if two closed totally disconnected sets cover the space and their intersection is countable, their intersection is noncompact.
references:
  - {source: lipham-2018-bucket-handle, locator: "Introduction and §7, Question 1", note: "The introduction asks the unrestricted question. Question 1 singles out the separable case."}
---
## Statement

Does there exist a [completely metrizable](../properties/completely-metrizable.md),
[biconnected](../properties/biconnected.md) space with at least two points and
no [dispersion point](../properties/has-dispersion-point.md)? The question also
remains open for [separable](../properties/separable.md) spaces.

## What is known

The [complete Erdős dispersion space](../spaces/complete-erdos-dispersion-space/index.md)
is completely metrizable and has a dispersion point, hence is
[biconnected](../theorems/dispersion-point-implies-biconnected.md).
Under [the continuum hypothesis](../axioms/ch.md),
[Miller's biconnected set](../spaces/miller-biconnected-set/index.md) is metrizable
and has no dispersion point, but fails complete metrizability.

A separable metrizable space is second countable. If a separable example for
this question is covered by two closed totally disconnected sets with countable
intersection, that intersection [must be noncompact](../theorems/countable-overlap-closed-totally-disconnected-cover.md).
