# Quantitative Sendov Critical-Gap Bounds: Complex Quartic Lower Bound 31/100, Certified Refutation of the 3/10 Conjecture, and All-Degree Structural Barriers

Lean 4 + Mathlib formalization (`SendovGap`, 701 audited public declarations, zero `sorry`, zero `native_decide`, standard axioms only) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sendov-critical-gap
- **Repository:** https://github.com/mathdiscoveries/sendov-critical-gap
- **License:** Apache-2.0
- **Coverage:** All 29 of 29 numbered claims (all 13 of 13 main results, all 8 of 8 abstract claims, and all 16 of 16 supporting statements, with zero claims outside Lean) of the companion paper are formalized in `SendovGap` and restated among the 46 theorems in `Challenge.lean` / `comparator.json`, including `C24` (`companion_two_channel_bounds_4_to_20`, Borcea-independent pure-kernel Two-Channel certificates across `4 <= n <= 20`); `C28` (`borcea_two_variance_implies_inv_n`) takes Borcea's 2-variance inequality as an explicit parameter with zero custom axioms (documented in `SendovGap/BARRIERS.md`).

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Audited via `SendovGap/Verify.lean` (`701/701` public declarations across `18` receipt-tracked source files / `20` total `.lean` files, `26,812` lines, zero `sorry`, zero `native_decide`, standard axioms only), `SendovGap/Sanity.lean` (`90` tests), and official `lake comparator` (`46/46` PASS; `SendovGap/receipt.json` current `sources_sha256` `ddfb43a8...` via docstring-only rebind over full-kernel-build `base_sources_sha256` `2b03b932...`, `axioms_stdout_sha256` `8115e6e9...`, `packet_sha256` `70cfec6e...`). Palomar submission has not yet occurred.
