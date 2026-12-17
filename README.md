# Quadratic Power Content (QPC)

**Sharp Content Discrepancy Bounds in Quadratic Orders and Extremizers at Split Primes**

[![Preprint DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25336178-blue)](https://doi.org/10.5281/zenodo.25336178)
[![Lean](https://img.shields.io/badge/Lean-4.34.1-blue)](lean/lean-toolchain)
[![Lean proof check](https://github.com/VolMax-Studio/qpc-extremal-content/actions/workflows/lean-proof.yml/badge.svg)](https://github.com/VolMax-Studio/qpc-extremal-content/actions/workflows/lean-proof.yml)

Ivan Nestorov · [ORCID](https://orcid.org/0009-0006-7940-9539) · December 2026

QPC studies how rational divisibility of products changes between quadratic orders and their maximal orders. This repository contains the preprint **and the corresponding frozen coordinate-level Lean proof development**, including the mathematical foundations on which the multifactor theorems depend.

## Mathematical result

For a quadratic order $R_f=\mathbb{Z}+f\mathcal{O}_K$, a prime $p$, and a list of $m\ge 2$ locally primitive nonzero factors, set $h=v_p(f)$. Compare the order content of their product with the balanced subset sums of the individual norm valuations.

| Result | Exact statement |
|---|---|
| Split discrepancy | Maximum $(m-1)h$ |
| Inert or ramified discrepancy | Maximum $h$ |
| Split equality classification | For $m\ge3$, $h>0$: exact conditions on ambient contents, residual depths and orientations |
| Minimum aggregate norm valuation among split extremizers | $2m(m-1)h$ |
| Minimum among mixed-orientation extremizers | $4(m-1)^2h$ |

The equality theorem requires every residual depth to be at least $U=2(m-2)h$ and every ambient content to be $h$. Either all positive depths have the same orientation, or the larger orientation is a singleton and its total exceeds the smaller total by at least $U$.

### A concrete example

Take $K=\mathbb{Q}(i)$, $p=f=5$, $m=3$.

| Factors | Norm valuations | Product content | Discrepancy |
|---|---|---:|---:|
| Three copies of $5(7+i)$ | 4, 4, 4 | 2 | 2 |
| $5(7+i),5(7+i),5(1068+i)$ | 4, 4, 8 | 6 | 2 |

Both attain the split bound; the aggregate valuations are 12 and 16 respectively.

## Read or verify

- [Preprint PDF (Zenodo)](https://doi.org/10.5281/zenodo.25336178) · [GitHub release PDF](https://github.com/VolMax-Studio/qpc-extremal-content/releases/tag/v1.0) · [LaTeX source](main.tex)
- [Proof map and exact Lean declarations](lean/PROOF_MAP.md)
- [S1-E foundational modules](lean/QuadraticPowerContent/) and [abstract bridge](lean/QuadraticPowerContentAbstract/)
- [S0.16 multifactor proofs](lean/QpcMulti/), including [the complete coordinate extremizer theorem and aggregate minima](lean/QpcMulti/SplitCoordinateClosureS16.lean)
- [Witness and theorem-signature checks](lean/checks/)
- [Byte-level provenance](lean/SOURCE_PROVENANCE.json) · [Build and review evidence](lean/BUILD_EVIDENCE.md) · [Manifest](lean/SHA256SUMS)

## Reproduce the proofs

The original proof modules are unchanged. Only the public Lake configuration is new; it removes the private machine's absolute paths and pins Mathlib by commit.

```bash
cd lean
lake exe cache get   # optional dependency cache
./verify.sh
```

Lean **4.34.1**; Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Use the supplied lockfile, not `lake update`. The public CI checks this new packaging separately from the earlier frozen-build evidence.

## Scope and attribution

The pair law and local arithmetic have classical antecedents, notably Butts and Pall (1968, 1972). The focus here is the split equality classification and sharp aggregate minima. Historical originality is not established. The preprint contains conventional proofs, including the actual-order interpretation. The public Lean development proves the corresponding **coordinate** theorems; full intrinsic prime-ideal orientation transport and nonsplit intrinsic transport are not claimed.

The work used extensive AI assistance and independent AI review. It has not undergone human peer review. No algorithmic speedup, cryptographic application, or priority claim is made. The paper and mathematical proof code are the public artifacts; unrelated experiments, internal reviews and private research records are not included.

## Citation

Ivan Nestorov (2026), *Sharp Content Discrepancy Bounds in Quadratic Orders and Extremizers at Split Primes*, preprint v1.0. DOI: [10.5281/zenodo.25336178](https://doi.org/10.5281/zenodo.25336178).

The PDF is CC BY 4.0. No separate reuse license is granted for the Lean source code by this release; Mathlib is an external dependency under its own terms.
