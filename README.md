# First-Order Metabolic Cognition Shutoff Thresholds Versus Smooth Bayesian Kalman Precision and Arbitrary-Run Action-Entropy Query-Depth Inversion

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25706479.svg)](https://doi.org/10.5281/zenodo.25706479)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Anchor Monograph](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25601138-blue)](https://doi.org/10.5281/zenodo.25601138)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) proving the sharp mathematical dichotomy between first-order metabolic cognition shutoff and smooth Bayesian precision weighting (predictive coding / active inference), paired with arbitrary-run action-entropy vs query-complexity inversion: (1) proves exact global and strict optimality of zero-information cortical shutoff for all metabolic coupling costs lambda >= uMax - uMin across arbitrary finite state-action decision tasks under total-variation information cost, together with a discontinuous first-order gain jump from g* = 1 (lambda < 1) to g* = 0 (lambda > 1) at lambda*_max = 1; (2) proves that quadratic Bayesian predictive-coding loss uniquely selects strictly positive smooth Kalman precision pi* = 1 / (sigma^2 + lambda) > 0 for every finite lambda, sigma^2 > 0 and never shuts off to zero; and (3) proves arbitrary-run Anti-Shannon query-tree inversion across all integers 2 <= r < m and s >= 2, where expanding the world-state space from 2^m to s*2^m and raising empirical action Shannon entropy from ln(2) to r*ln(2) strictly decreases optimal decision-tree depth (r < m) and node count (2^r - 1 < 2^m - 1) via contiguous safe-action run merging. Accompanies empirical validation across 33,958 Neuropixels neurons (31 sessions, 10 mice, Steinmetz et al. Nature 2019).

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `CorticalMetabolicShutoff.shutoff_global_opt`
- `CorticalMetabolicShutoff.shutoff_strict_opt`
- `CorticalMetabolicShutoff.first_order_shutoff_sharp_witness`
- `CorticalMetabolicShutoff.kalman_precision_unique_opt`
- `CorticalMetabolicShutoff.anti_shannon_arbitrary_run_inversion`
- `CorticalMetabolicShutoff.cortical_metabolic_shutoff_main`

## Reference Lineage (`L1`)

- **Foundational Theory:** Aleksei Voskresenskii, *Action Sufficiency, Resource Economy, and Distributed Intelligence*, Zenodo (2026), Concept DOI: [`10.5281/zenodo.25601138`](https://doi.org/10.5281/zenodo.25601138) (`v2`: [`10.5281/zenodo.25689517`](https://doi.org/10.5281/zenodo.25689517)).
- **Companion Empirical Study:** Pre-motor frontal cortical gating (`50–130 ms` on rotary-wheel-verified zero-movement trials) across `33,958` single neurons (`31` Neuropixels sessions, `10` mice, Steinmetz et al., *Nature* 2019).

## Independent 3-Kernel Verification

- Verified across `Lean v4.37.1`, `NanoDa`, and `con-ron` via `./scripts/verify-comparator.sh` (compatible with the [Palomar Registry](https://submit.palomar-registry.org/)).
