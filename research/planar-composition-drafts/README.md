# CVLab planar composition drafts (草稿)

> **Status update:** Both tracks from this archived snapshot have now been
> promoted, completed, and kernel-audited in the main Lean build:
> - Context-independent summary lower bound (`H × K` packing & area-law lower bounds):
>   [`CVLab/PlanarIndexTile.lean`](../../CVLab/PlanarIndexTile.lean) through
>   [`CVLab/PlanarIndexLower.lean`](../../CVLab/PlanarIndexLower.lean)
>   and [`docs/planar-index.md`](../../docs/planar-index.md).
> - Compositional sparse repair, automatic seam discovery, and `PlanarIndex` bridge:
>   [`CVLab/PlanarResidual.lean`](../../CVLab/PlanarResidual.lean) through
>   [`CVLab/PlanarIndexRepair.lean`](../../CVLab/PlanarIndexRepair.lean)
>   and [`docs/planar-residual.md`](../../docs/planar-residual.md).
>
> The snapshot files below are kept untouched as a historical archive.

Paused research snapshot. These files are deliberately outside the main Lean
build and are not advertised as completed results.

## Context-independent summary lower bound (draft)

`PlanarIndexTile.lean`, `PlanarIndexFlight.lean` and `PlanarIndexReader.lean`
contain finite collision certificates and the flight and reader lemmas for
Life and HighLife. The proposed packing stores one bit per optional ship.
A right-hand context supplies the address after the left side is summarized;
a marker at the seam reveals the selected bit at a fixed final generation.
If this construction is packaged for arbitrary H lanes and K slots, the
usual injectivity argument forces at least H × K bits in a static exact
summary that cannot re-read its input. The all-size packing and summary
lower-bound theorem are not formalized in this snapshot. This is not a
lower bound against interactive access or arbitrary fast-forwarding.

Run `python3 research/planar-composition-drafts/check_planar_index.py` for the
independent infinite-plane simulation audit (176 cases, both rules).

## Sparse repair when stitching tiles (draft)

`PlanarResidual.lean` develops exact mask updates for inherited defects, seam
ports, and changes propagated through a finite dependency neighborhood. It
proves a local repair bound given the residuals. This is not an end-to-end
event scheduler or a bound on the cost of finding the initial seam defects.
