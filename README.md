<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="FDRCert v1.0.0: Proof-Carrying Weighted Benjamini-Hochberg, Compound Local FDR, Ordered Fallback, P-Carving Selection and TV-Ball RIPr Certifier" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/VerifyAxioms.lean"><img src="https://img.shields.io/badge/Lean_4.37.0-199_Theorems_%C2%B7_0_Mathlib-1a73e8?style=flat-square" alt="Lean 4.37.0"></a>
  <a href="formalization.yaml"><img src="https://img.shields.io/badge/Kernels-5%2F5_Paranoid_%2B_Palomar-188038?style=flat-square" alt="5-Kernel Audit"></a>
  <a href="https://doi.org/10.5281/zenodo.25407629"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25407629.svg" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/fdrcert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/fdrcert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0_%2F_CC--BY--4.0-5f6368?style=flat-square" alt="Licenses"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agent_Index-llms.txt-7472fe?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`statcert-frontier`](https://github.com/inSeas0n/statcert-frontier) · [`probcert-frontier`](https://github.com/inSeas0n/probcert-frontier) · [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`typeconfguard-frontier`](https://github.com/inSeas0n/typeconfguard-frontier) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# FDRCert (`v1.0.0`): Proof-Carrying Multiple-Testing & Robust RIPr Certifier

**Author:** Jordan D. Endres (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **DOI:** [10.5281/zenodo.25407629](https://doi.org/10.5281/zenodo.25407629) · **Preprint:** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/fdrcert-frontier/releases/download/v1.0.0/fdrcert-frontier-v1.0.0.pdf) ([LaTeX Source](paper/main.tex), [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0))

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

## Five Formal Pillars (`FD1`–`FD5`, Strictly `0 B` GPU)

`FDRCert v1.0.0` certifies finite-rational multiple-testing, selective-inference, and robust composite-null invariants with **50/50 4-way bit-exact parity** across **Pure-`Init` Lean `4.37.0`**, **exact rational Python (`Fraction`)**, **Z3 (`QF_LRA`/`QF_NRA`)**, and **zero-FMA `C11/AVX-512F`**, while explicitly quarantining continuous asymptotic theorems inside `analytic_bridge_assumptions`:

1. **`FD1` Certified Weighted BH (`arXiv:2611.33892`):** Proves two-branch calibration `q0 = (q - alpha)/(1 - alpha)`, mixture risk `<= q`, learned weight budget `sum(w_i) <= m`, and TV boundary margins (`ATK-01`/`ATK-02`).
2. **`FD2` Compound Local FDR & Subset Peeling (`arXiv:2611.24555`):** Proves compound `e`-CDF mass bounds `sum(I(p_i <= t)) <= m*t`, Sun–Cai Support-Line slope optimality, and subset-peeling BFDR tightening (`ATK-03`/`ATK-04`).
3. **`FD3` Ordered Sequential Fallback & BY Harmonics (`arXiv:2611.20490`):** Proves Procedure 1 threshold `(i, r)` monotonicity, exact fallback mass conservation (`0` leak), and exact rational `H_m >= 1` (`ATK-05`/`ATK-06`).
4. **`FD4` Post-Selection `p`-Carving & Chebyshev Split (`arXiv:2611.07459`):** Proves exact carved threshold `xi = b * alpha`, Fisher information conservation `I_1 + I_2 = I`, and conditional dominance (`5.26x` file-drawer tightening on `100` runs / `81` graveyard; `ATK-07`).
5. **`FD5` TV-Ball Composite-Null `RIPr` (`arXiv:2611.02130`):** Proves clipped KKT normalization `sum(q_i^*) = 1`, exact TV distance `eps_0`, composite `e`-validity, and supermartingale closure (`ATK-08`).

## Verified Release Metrics (`v1.0.0`, `0 B` GPU)

| Gate | Verified Outcome | Source |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower** | **199 pos / 191 pub theorems** (`71` audited, `31` Challenge: `24 [propext]`, `7 [propext, Quot.sound]`; `0` Mathlib/`Classical.choice`/`sorryAx`/`native_decide`) | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **5-Kernel + Palomar** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `2.73–2.74 s`), `palomar_ready=true` | [formalization.yaml](formalization.yaml) |
| **Neg & Z3 SMT** | **10/10** Lean neg controls (`rc=1`) · **30/30** Z3 `QF_LRA`/`QF_NRA` (`0` `z3.unknown`, `0.101 s`) | [verify_fdrcert_z3.py](proofs/symbolic/verify_fdrcert_z3.py) |
| **4-Way Parity** | **50/50** Lean ↔ Python `Fraction` ↔ Z3 ↔ `C11/AVX-512F` (`0` mismatches, SHA-256 locked) | [golden_vectors.json](artifacts/golden_vectors.json) |
| **Zen 5 AVX-512F** | **FD3:** **`11.37x`** (`0.160 ms`) · **FD1:** **`4.57x`** (`0.079 ms`) · **FD2:** **`3.16x`** (`0.161 ms`) · **FD5:** **`2.07x`** (`0.067 ms`, `0.0`-ULP, `p < 0.0002`) | [fdrcert_avx512.c](c/fdrcert_avx512.c) |
| **Channel-1 Audits** | Read-only (`?mode=ro&immutable=1`, `0` writes): `65` EV (`q0=1/19`, BFDR `19/90`), `60` AAELI (`1/20`), `100` runs / `81` graveyard (**`5.26x`** `FD4` carve `19/2000`) | [benchmark_summary.json](artifacts/benchmark_summary.json) |
| **Red-Team Matrix** | **10/10** primary attack classes + `6` seam probes (**16/16** blocked fail-closed) + `30/30` benign (`0` FN, `0` FP) | [run_all_suites.py](bench/run_all_suites.py) |

## Quickstart & Sequential Verification (`0 B` GPU, `concurrency = 1`)

```bash
export CUDA_VISIBLE_DEVICES=-1
sha256sum -c SHA256SUMS.txt
lake -d lean build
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
