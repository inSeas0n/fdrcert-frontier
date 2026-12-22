<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="FDRCert v1.1.0: Proof-Carrying Multiple-Testing, Shortlist ETD@K, Prior-Odds Transport, Benjamini-Bogomolov FDR, P-Carving and TV-Ball RIPr Certifier" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/VerifyAxioms.lean"><img src="https://img.shields.io/badge/Lean_4.37.0-254_Theorems_%C2%B7_0_Mathlib-1a73e8?style=flat-square" alt="Lean 4.37.0"></a>
  <a href="formalization.yaml"><img src="https://img.shields.io/badge/Kernels-5%2F5_Paranoid_%2B_Palomar-188038?style=flat-square" alt="5-Kernel Audit"></a>
  <a href="https://doi.org/10.5281/zenodo.25407628"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25407628.svg" alt="Zenodo Concept DOI"></a>
  <a href="https://github.com/inSeas0n/fdrcert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/fdrcert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0_%2F_CC--BY--4.0-5f6368?style=flat-square" alt="Licenses"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agent_Index-llms.txt-7472fe?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`statcert-frontier`](https://github.com/inSeas0n/statcert-frontier) · [`probcert-frontier`](https://github.com/inSeas0n/probcert-frontier) · [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`typeconfguard-frontier`](https://github.com/inSeas0n/typeconfguard-frontier) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# FDRCert (`v1.1.0`): Proof-Carrying Multiple-Testing, Shortlist Trust & Robust RIPr Certifier

**Author:** Jordan D. Endres (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **Concept DOI:** [10.5281/zenodo.25407628](https://doi.org/10.5281/zenodo.25407628) (`v1.0.0` archival: [10.5281/zenodo.25407629](https://doi.org/10.5281/zenodo.25407629)) · **Preprint:** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/fdrcert-frontier/releases/download/v1.0.0/fdrcert-frontier-v1.0.0.pdf) ([LaTeX Source](paper/main.tex), [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0))

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

## Eight Formal Pillars (`FD1`–`FD8`, Strictly `0 B` GPU)

`FDRCert v1.1.0` certifies finite-rational multiple-testing, shortlist-calibration, selective-inference, and robust composite-null invariants with **80/80 4-way bit-exact parity** across **Pure-`Init` Lean `4.37.0`**, **Python `Fraction`**, **Z3 (`QF_LRA`/`QF_NRA`)**, and **zero-FMA `C11/AVX-512F`** (`ABI 10100`, backward-compatible with `v1.0.0`), quarantining asymptotic assumptions in `analytic_bridge_assumptions`:

1. **`FD1` Weighted BH (`arXiv:2611.33892`):** Calibrated fallback `q0 = (q - beta)/(1 - beta)`, mixture risk `<= q`, `sum(w_i) = m`, TV margins (`ATK-01`/`02`).
2. **`FD2` Compound Local FDR (`arXiv:2611.24555`):** Compound `e`-CDF mass bounds, Support-Line slope optimality, subset-peeling BFDR tightening (`ATK-03`/`04`).
3. **`FD3` Ordered Fallback & BY (`arXiv:2611.20490`):** Proc. 1 `(i, r)` monotonicity, fallback mass conservation (`0` leak), exact `H_m >= 1` (`ATK-05`/`06`).
4. **`FD4` Post-Selection `p`-Carving (`arXiv:2611.07459`):** Carved `xi = max(b*alpha, alpha^2)`, Fisher conservation, Chebyshev dominance (`5.26x`; `ATK-07`).
5. **`FD5` TV-Ball `RIPr` (`arXiv:2611.02130`):** Clipped KKT `sum(R_U) = 1`, exact TV `eps_0`, composite `e`-validity, supermartingale closure (`ATK-08`).
6. **`FD6` Shortlist `ETD@K` & Singleton-Rescue (`doi:10.64898/2026.12.10.772706`):** `ETD@K = sum(p_j)`, `FDR@K = 1 - ETD@K/K` duality, 2D Pareto singleton rescue (`PINK1`) & diffuse abstention (`ATK-11`/`12`).
7. **`FD7` Bayes Prior-Odds & Soft Rerank (`doi:10.64898/2026.12.10.772706`):** Order-preserving `p' = p*r/(p*r+1-p)`, binomial-thinning rank shrink, `2B`-bounded non-elimination soft reranking (`ATK-13`).
8. **`FD8` 2-Stage Benjamini–Bogomolov FDR:** Stage-2 `q_eff = q * R_sel / M`, strict shrinkage (`R_sel < M`), BH reduction (`R_sel = M`), selective error `<= q`, step-up monotonicity (`ATK-14`).

## Verified Release Metrics (`v1.1.0`, `0 B` GPU)

| Gate | Verified Outcome | Source |
| :--- | :--- | :--- |
| **Lean `4.37.0`** | **254 pos / 245 pub thms** (`105` audited, `49` Challenge: `40 [propext]`, `9 [propext, Quot.sound]`; `0` Mathlib/`Classical.choice`/`sorryAx`/`native_decide`) | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **5-Kernel + Palomar** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `palomar_ready=true` | [formalization.yaml](formalization.yaml) |
| **Neg & Z3 SMT** | **16/16** Lean neg (`rc=1`) · **48/48** Z3 `QF_LRA`/`QF_NRA` (`0` `unknown`, `0.136 s`) | [verify_fdrcert_z3.py](proofs/symbolic/verify_fdrcert_z3.py) |
| **4-Way Parity** | **80/80** Lean ↔ Python `Fraction` ↔ Z3 ↔ `C11/AVX-512F` (`0` mismatches, SHA-256 locked) | [golden_vectors.json](artifacts/golden_vectors.json) |
| **Zen 5 AVX-512F** | **FD3:** `11.62x` · **FD1:** `4.52x` · **FD8:** `4.02x` · **FD2:** `3.12x` · **FD7:** `2.46x` · **FD5:** `2.45x` · **FD6:** `2.00x` (`0.0`-ULP, `p < 0.0002`) | [fdrcert_avx512.c](c/fdrcert_avx512.c) |
| **Channel-1 Audits** | Read-only (`?mode=ro&immutable=1`, `0` writes): `65` EV (`q0=1/19`), AAELI (`1/20`), `100` runs / `81` graveyard (`5.26x` `FD4` carve `19/2000`) | [benchmark_summary.json](artifacts/benchmark_summary.json) |
| **Red-Team Matrix** | **14/14** primary attacks + `8` seam probes (**22/22** blocked) + `48/48` benign (`0` FN, `0` FP) | [run_all_suites.py](bench/run_all_suites.py) |

## Quickstart & Sequential Verification (`0 B` GPU, `concurrency = 1`)

```bash
export CUDA_VISIBLE_DEVICES=-1
sha256sum -c SHA256SUMS.txt
(cd lean && lake build)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
bash c/build_native.sh              # Windows PowerShell: .\c\build_native.ps1
uv sync --locked --extra dev
uv run --no-sync python proofs/symbolic/verify_fdrcert_z3.py
uv run --no-sync fdrcert verify-golden
uv run --no-sync python bench/run_all_suites.py --no-write
uv run --no-sync pytest -v && uv run --no-sync ruff check . && uv run --no-sync ty check
```

## Licensing & AI Assistance

- **AI Assistance:** Assisted by **Gemini 4 Neon xHigh**; all theorems, certificates, native kernels, and numerical artifacts are machine-checked via Lean `4.37.0`, 5 independent proof kernels, Z3, and `pytest`.
- **Hybrid Licensing:** Code under **[MIT](LICENSE)**; Lean proofs, golden vectors, and sealed artifacts under **[CC0-1.0](LICENSE-DATA-CC0)**; technical report (`paper/`) under **[CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)**. Manifest: [SHA256SUMS.txt](SHA256SUMS.txt) · Metadata: [CITATION.cff](CITATION.cff), [codemeta.json](codemeta.json).
