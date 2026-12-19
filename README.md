# FDRCert (`v1.0.0`)

**Proof-Carrying Certified Weighted Benjamini–Hochberg, Compound-$p$ Support-Line Local FDR, Ordered Sequential Fallback Procedures, Post-Selection $p$-Carving, and TV-Ball Composite-Null `RIPr` Oracles**

`FDRCert` is a strictly `0 B`-GPU, zero-float Trusted Computing Base (TCB) certifier combining a **Pure-`Init` Lean `4.37.0` constructive theorem tower** (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$), **Day-0 Palomar 5-kernel verification**, a **30/30 Z3 (`QF_LRA`/`QF_NRA`) symbolic verification suite**, a **zero-dependency C11/AVX-512F native DLL** (`0.0`-ULP raw `uint64` bit-identical portable scalar `#else` fallback), **Law 5A1 drop-in decision shims**, and **strictly read-only (`?mode=ro&immutable=1`) Channel-1 Connectome audits**.

---

## Verified Five-Pillar Mathematical Scope

All five pillars operate over exact cleared-denominator rational arithmetic (`RatQ` in Lean `4.37.0`, `fractions.Fraction` in Python, `z3.Real` in Z3) with zero floating-point arithmetic inside the TCB:

| Pillar | Primary Source | Kernel-Certified Laws (`Pure-Init` Lean `4.37.0`) | Refuted Failure Modes (`BUG*` / `lean/neg/`) |
| :---: | :--- | :--- | :--- |
| **`FD1`** | `arXiv:2611.33892` | Certified two-branch `wBH` blending $q^\circ = \frac{q - \beta}{1 - \beta}$ (`Eq. 3.1`, `Thm. 4.7`), weight budget $\sum w_i = m$, self-consistent step-up sum (`Lem. 3.1`), TV-Lipschitz boundary margin (`Thm. 4.8`) | `BUG1a` (uncalibrated fallback $f_0 = q$), `BUG1b` (inflated weight budget $\sum w_i > m$) |
| **`FD2`** | `arXiv:2611.24555` | Compound-$e$ null budget $\sum_{i \in \mathcal{N}_0} e_i \le m \implies \sum \min(1, e_i t) \le m t$ (`Prop. 2.2/2.4`), Support-Line (`SL`) slope optimality (`Eq. 4`), subset-peeling `bFDR` tightening (`Thm. 3.4`) | `BUG2a` (over-budgeted compound $e$-weights), `BUG2b` (`Prop. 3.3` inflation $1 - (1-\alpha)^k > \alpha$) |
| **`FD3`** | `arXiv:2611.20490` | Procedure 1 ordered threshold $\widetilde{\alpha}_i(r) = \frac{(r+1)\alpha}{i\alpha + (m-r)(1-\alpha)} \in (0, 1)$ with $(i, r)$ monotonicity (`Eq. 3`, `Thm. 1`), fallback $\alpha$-mass conservation $\sum(1-D_i)L_i + D_m L_m = \alpha$ (`Eq. 1/5`, `Proc. 3`), arbitrary-dependence harmonic shrinkage $c_i = 1 + H_m - H_{m-i+1} \ge 1$ (`Proc. 4`) | `BUG3a` (dropped $(m-r)(1-\alpha)$ denominator), `BUG3b` (non-reset fallback leaking $\alpha$ budget) |
| **`FD4`** | `arXiv:2611.07459` | Canonical $\epsilon = \frac{1}{2}$ $p$-carving file-drawer / winner's-curse threshold $\xi = \max\{b\alpha, \alpha^2\} \in [\alpha^2, \alpha]$ (`Cor. 8–9`, `Prop. 14`), additive Fisher-information conservation (`Prop. 3`), discrete monotone-density Chebyshev conditional Type-I dominance (`Lem. 6`, `Cor. 7`) | `BUG4a` (naive unadjusted $\xi = \alpha$ under $b < 1$), `BUG4b` (decreasing anti-conservative null density) |
| **`FD5`** | `arXiv:2611.02130` | Exact $O(d \log d)$ finite-simplex TV-ball `RIPr` KKT complementarity (`Eqs. 10–13`, `Thm. 2.2`), $\sum R_{U,i} = 1$, $D_{\mathrm{TV}}(R_U, P) = \epsilon_0$, $\sup_{R \in B_{\mathrm{TV}}(P, \epsilon_0)} \mathbb{E}_R[E_U] \le 1$, convex-mixture closure & non-negative supermartingale chains (`Thm. 2.5`) | `BUG5a` (unclipped $U/P$ failing $\mathbb{E}_R[E] \le 1$), `BUG5b` (mismatched $(a, b)$ breaking $\sum R_U = 1$) |

### Explicit Analytic-Bridge Quarantine

Every `FDRCertReceipt` strictly separates `kernel_certified_theorems` from `analytic_bridge_assumptions` and fails closed (`SOLVER_ZERO_TRUST_VETO`) if an analytic-bridge claim is omitted or tampered:

- `FD1`: `arXiv:2611.33892` `Prop. 2.7` / `Cor. 4.15` continuous multivariate Gaussian PRDS intersection–union correlation certification.
- `FD2`: `arXiv:2611.24555` `Thm. 3.1` / `Thm. 3.5` Lebesgue-measure density-compound expectations.
- `FD3`: `arXiv:2611.20490` `Thm. 1–4` continuous-measure history-based PRDS/PLTDN induction.
- `FD4`: `arXiv:2611.07459` `Lem. 2` / `Thm. 12` asymptotic pointwise-uniform $p$-thinning convergence.
- `FD5`: `arXiv:2611.02130` `Lem. 2.4` asymptotic KL growth-rate optimality of $M_n^{\mathrm{CK}}$.

---

## Verified `v1.0.0` Gate Telemetry (Strictly `0 B` GPU)

- **Pure-`Init` Lean `4.37.0` Tower (`lean/`):** `191` public constructive theorems across `7` core modules (`RatQ`, `FD1`–`FD5`, `Checkers`), `199` positive theorems total including `Challenge.lean`, `72` `#guard_msgs` `#print axioms` pins strictly $\subseteq \{\text{propext}, \text{Quot.sound}\}$, `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`.
- **Negative Controls (`lean/neg/neg_01.lean`..`neg_10.lean`):** `10 / 10` exit `rc = 1` strictly on genuine Lean kernel `decide` refutation.
- **Day-0 Palomar 5-Kernel Verification (`formalization.yaml` + `comparator.json` + `lean/Challenge.lean`):** All `5 / 5` kernels pass (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) in `2.73 s` (`< 90 s` gate), `palomar_ready: true`, `comparator_hash = 78080f2ceebb766d96fff0129d5fd5480a3cae9cf8fbdc8f216ecceec663aeab`.
- **4-Way Bit-Exact Semantic Fidelity (`artifacts/golden_vectors.json`):** `50 / 50` kernel-checked positive, boundary, and bug vectors match bit-for-bit across Pure-`Init` Lean `4.37.0`, C11 AVX-512F, C11 portable scalar `#else`, and exact Python `Fraction` (`sha256 = c520b4ea62013f55122a605379399e51713976c1b7b65703f67e69f16c76d5b0`).
- **Z3 Symbolic Verification (`proofs/symbolic/verify_fdrcert_z3.py`):** `30 / 30` pass (`10` `sat` anti-vacuity + `10` `unsat` negated soundness with alias-eliminated KKT complementarity for `FD5a` + `10` concrete `sat` bug witnesses) in `0.111 s`.
- **Zero-Dep C11/AVX-512F vs. Scalar Benchmark (`artifacts/fdrcert_avx512.dll`, Ryzen 7 9800X3D, `batch = 10,000`, `n_boot = 5,000`, `0.0`-ULP raw `uint64` bit-identical):**
  - `fd1_wbh_stepup` ($m = 64$): **`4.574×`** speedup (`95% CI [4.548×, 4.681×]`, `0.3614 ms -> 0.0790 ms`, `p < 0.0002`)
  - `fd2_sl_argmin` ($m = 64$): **`3.164×`** speedup (`95% CI [2.999×, 3.382×]`, `0.5105 ms -> 0.1614 ms`, `p < 0.0002`)
  - `fd3_fallback_harmonic` ($m = 64$): **`11.370×`** speedup (`95% CI [11.057×, 11.789×]`, `1.8140 ms -> 0.1595 ms`, `p < 0.0002`)
  - `fd5_tv_ripr_dot` ($d = 32$): **`2.072×`** speedup (`95% CI [2.043×, 2.096×]`, `0.1389 ms -> 0.0671 ms`, `p < 0.0002`)
- **Strictly Read-Only Channel-1 Connectome Audits (`?mode=ro&immutable=1`, `all_zero_writes: true`):**
  - `ev_calibration.sqlite` (`65` `ev_predictions`): `FD1` certified `wBH` (`q0 = 1/19`) + `FD2` compound-$e$ Support-Line peeling.
  - `aaeli_state.sqlite` (`60` `aaeli_observations`): `FD3` exact fallback $\alpha$-conservation (`spent = 1/20`) + `FD5` exact TV-ball `RIPr` (`eps0 = 97/1386`, `a = 840/937`, `b = 546/449`).
  - `ledger.sqlite` (`100` `runs`, `81` `graveyard_fts`): `FD4` exact $\epsilon = 1/2$ $p$-carving file-drawer audit (`b = 19/100`, $\xi = 19/2000 = 0.0095$, `5.263×` tightening over naive $\alpha = 0.05$).
- **10-Class Adversarial Red-Team Matrix (`ATK-01`..`ATK-10` + 6 secondary seam probes + 30 benign controls):** `0` false negatives, `0` false positives.

---

## Reproduction Commands (PowerShell 7, `0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'
$env:HIPPO_TELEMETRY = '0'
$env:CONNECTOME_DISABLE_LEDGER = '1'
$env:ELAN_NO_UPDATE = '1'
$env:PYTHONUTF8 = '1'

# 1. Phase 0: Sequential Pure-Init Lean 4.37.0 build, axiom check, golden vector emission
Set-Location C:\Antigravity\fdrcert-frontier\lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean

# 2. Native C11/AVX-512F DLL build (both scalar-only and AVX-512F + scalar fallback)
Set-Location C:\Antigravity\fdrcert-frontier
pwsh -NoLogo -NoProfile -NonInteractive -File c\build_native.ps1

# 3. 30/30 Z3, 4-way golden parity, read-only Channel-1 audits, benchmarks, linters & pytest
uv run python proofs/symbolic/verify_fdrcert_z3.py
uv run fdrcert verify-golden
uv run fdrcert audit-local
uv run python bench/run_all_suites.py
uv run python -m pytest -v
uv run ruff check .
uv run ruff format --check .
uv run ty check
```

---

## Author, License & Independent Disclaimer

- **Author:** Jordan D. Endres (`jdendres93@gmail.com`, Independent Researcher)
- **License:** MIT (`LICENSE`)
- **AI Assistance Disclosure:** Authored and verified with assistance from Gemini 4 Neon xHigh with machine-checked verification across Lean `4.37.0`, Palomar 5-kernel checkers, Z3, and automated test suites.
- **Non-Affiliation Disclaimer:** This repository is an independent research project and is not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
