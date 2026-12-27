# General-$(t, K)$ Lower Bounds and Exact Rational Upper Bounds ($t = 4, 5, 6, 7$) for Permutation-Invariant Quantum Codes

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID: [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Zenodo DOI:** [`10.5281/zenodo.25005409`](https://doi.org/10.5281/zenodo.25005409) (Concept DOI: [`10.5281/zenodo.25005408`](https://doi.org/10.5281/zenodo.25005408), [Record `25005409`](https://zenodo.org/records/25005409))  
**Companion Preprint DOI:** [`10.5281/zenodo.25005424`](https://doi.org/10.5281/zenodo.25005424)  
**Repository:** `https://github.com/xccElephant/pi-qec-general-t-lean`  
**Companion $t = 3$ Exact Closure Repository ($n_{\min}^{\mathrm{PI}}(3) = 37$):** [`xccElephant/pi-qec-t3-exact`](https://github.com/xccElephant/pi-qec-t3-exact) ([`10.5281/zenodo.25003938`](https://doi.org/10.5281/zenodo.25003938))

---

## Overview

This repository provides machine-checked **Lean 4.36.0 + Mathlib** proofs and standalone **zero-float pure-Python-stdlib** exact rational certificates backing two main results on permutation-invariant (PI) quantum error-correcting codes $\mathcal{C} \subseteq \mathrm{Sym}^n(\mathbb{C}^2)$ of logical dimension $K$ and distance $d$ (correcting $t$ arbitrary qubit errors when $d = 2t + 1$):

1. **Unconditional General-$t$ and General-$K$ Analytic Lower Bounds** (`PIQEC/Lower/GeneralT/` + `certs/general_t/`):
   Using an exact finite-$n$ discrete harmonic oscillator / spin-projector duality $H_n = \mathcal{L}_n + \mathcal{S}\mathcal{L}_n\mathcal{S}$ on $\mathrm{End}(\mathrm{Sym}^n(\mathbb{C}^2)^{\otimes 2})$, we prove uniform all-$n$, all-$d$ quadratic lower bounds via exact rational Markov–Lukács $LDL^T$ sum-of-squares (SOS) certificates, completely eliminating asymptotic gaps and finite exceptions. In particular:
   - For $K = 2$ (single logical qubit), $11\,d(d+1) < 20\,n$ for **all** $d \ge 2$, i.e. $44 t^2 + 66 t + 22 < 20 n$ for **all** $t \ge 1$ ($n \ge \lfloor 2.2 t^2 + 3.3 t + 1.1 \rfloor + 1$), within $0.24\%$ of the numerical continuum Laguerre–Gaussian dual value ($\approx 0.55133\,d^2$) and the 2D hexagonal-packing benchmark $\frac{\sqrt{3}}{\pi} d^2 \approx 0.551329\,d^2$.
   - For $K = 3$, $100\,d(d+1) < 123\,n$ for **all** $d \ge 2$ ($+22.0\%$ over the Zhang–Chen bound $\frac{2}{3} d(d+1)$).
   - For $K = 4$, $20\,d(d+1) < 19\,n$ for **all** $d \ge 2$, which strictly implies $d(d+1) < n$ and **shatters** the $1.0\,d^2$ large-$K$ saturation barrier of the degree-1 Zhang–Chen bound.
   - For $K = 8$, universal all-$K$, and the general-$q$ $\mathrm{SU}(q)$ oscillator algebra, exact rational verification in `certs/general_t/verify_general_t_stdlib.py` establishes $40\,d(d+1) < 21\,n$ ($K = 8$), the linear-in-$K$ convolution dual bound $n + 1 > (1 - 9/K^2)\,K(t+1)^2$ for all $K \ge 5, t \ge 1$ ($1 - 8/K^2$ for $K \ge 6$; and $n + 1 > \frac{16}{25} K(t+1)^2 = \frac{4}{25} K(d+1)^2$ for all $K \ge 2, t \ge 1$), and exact $\mathbb{Q}$ Fock-space checks of the general-$q$ tridiagonal oscillator recurrence and coherent-state eigenvalues. (The Lean 4 formalization covers qubit $q = 2$ codes with logical dimension $K \in \{2, 3, 4\}$ and degree-1 all $K \ge 2$.)

2. **Four New Rigorous Exact Rational Upper Bounds at $n = 3t^2 + 3t + 1$ for $t = 4, 5, 6, 7$** (`certs/upper_t4567/`):
   Using exact dyadic rational quadratic Banach contraction and Krawczyk interval-Newton certificates together with an exact $\mathbb{Q}$-span proof over all $\binom{2t+3}{3}$ weight-$\le 2t$ Pauli classes, we rigorously establish:
   $$n_{\min}^{\mathrm{PI}}(4) \le 61, \qquad n_{\min}^{\mathrm{PI}}(5) \le 91, \qquad n_{\min}^{\mathrm{PI}}(6) \le 127, \qquad n_{\min}^{\mathrm{PI}}(7) \le 169.$$
   Combined with the exact values $n_{\min}^{\mathrm{PI}}(1) = 7$, $n_{\min}^{\mathrm{PI}}(2) = 19$, and $n_{\min}^{\mathrm{PI}}(3) = 37$ (see [`xccElephant/pi-qec-t3-exact`](https://github.com/xccElephant/pi-qec-t3-exact)), this proves that $n = 3t^2 + 3t + 1$ is rigorously achievable for every $1 \le t \le 7$.

---

## Summary of Proved Theorems

### Part A — Unconditional General-$(t, K)$ Lower Bounds

| Theorem / Scope | Exact Proved Lower Bound (Zero Asymptotic Gaps) | $c_{d^2}$ | $c_{t^2}$ ($d = 2t+1$) | Uniform $n_0$ / Finite Cases | Pure-Stdlib $\mathbb{Q}$ | Lean 4.36.0 + `leanchecker` |
| :--- | :--- | :---: | :---: | :--- | :---: | :--- |
| **Degree 1** (All $K \ge 2, d \ge 2$) | $(K-1)\,d(d+1) < K\,n$ | $\frac{K-1}{K}$ | $\frac{4(K-1)}{K}$ | All $n \ge K$ (0 exceptions) | PASS | `zhang_chen_general_K`, `zhang_chen_qubit` |
| **$K = 2$, Degree 5** (All $d \ge 2$) | $6\,d(d+1) < 11\,n$ (implies $200\,d(d+1) < 367\,n$) | $\frac{6}{11} \approx 0.54545$ | $\frac{24}{11} \approx 2.18182$ | $n_0 = 6$ (0 exceptions) | PASS | `pi_code_lower_deg5_K2`, `pi_code_lower_deg5_K2_200_367` |
| **$K = 2$, Degree 7** (All $d \ge 2$ / All $t \ge 1$) | $11\,d(d+1) < 20\,n$; $44 t^2 + 66 t + 22 < 20 n$ | $\frac{11}{20} = 0.55000$ | $\frac{11}{5} = 2.20000$ | $n_0 = 8$ (0 exceptions) | PASS | `pi_code_lower_deg7_K2`, `pi_code_lower_general_t` |
| **$K = 3$, Degree 7** (All $d \ge 2$) | $100\,d(d+1) < 123\,n$ | $\frac{100}{123} \approx 0.81301$ | $\frac{400}{123} \approx 3.25203$ | $n_0 = 16$ + 3 finite pairs | PASS | `pi_code_lower_deg7_K3` |
| **$K = 4$, Degree 5** (All $d \ge 2$) | $20\,d(d+1) < 19\,n$ ($d(d+1) < n$) | $\frac{20}{19} \approx 1.05263$ | $\frac{80}{19} \approx 4.21053$ | $n_0 = 6$ + 1 finite pair | PASS | `pi_code_lower_deg5_K4`, `pi_code_shatters_d2_barrier_K4` |
| **$K = 8$, Degree 7** (All $d \ge 2$) | $40\,d(d+1) < 21\,n$ | $\frac{40}{21} \approx 1.90476$ | $\frac{160}{21} \approx 7.61905$ | $n_0 = 39$ + 51 finite pairs + 2 dim-excl. | PASS | Exact $\mathbb{Q}$ SOS verified |
| **Universal All-$K$, All-$t$** ($K \ge 2, t \ge 1$) | $n + 1 > \bigl(1 - \frac{9}{K^2}\bigr) K(t+1)^2$ ($K \ge 5$; $1 - \frac{8}{K^2}$ for $K \ge 6$); $n + 1 > \frac{16}{25} K(t+1)^2$ (all $K \ge 2$) | $\to \frac{1}{4} K$ | $\to K$ | All $K \ge 2, t \ge 1$ | PASS | Exact $\mathbb{Q}$ bootstrap verified |

All Lean 4 theorems are bundled into `PIQEC.Lower.GeneralT.pi_qec_general_t_master_bounds` in `PIQEC/Lower/GeneralT/Main.lean`, built directly from the computational-basis Pauli and permutation-invariance definitions (`PIQEC/Defs.lean` and `PIQEC/Lower/GeneralT/CodeK.lean`).

### Part B — Exact Zero-Float Rational Upper Bounds ($t = 4, 5, 6, 7$)

| $t$ | $d = 2t+1$ | Ouyang (2014) $(2t+1)^2$ | AAB (2024) $4t^2+2t+1$ | Certified Upper Bound $3t^2+3t+1$ | Gain vs. AAB (2024) | Pauli $\mathbb{Q}$-Span Classes (Rank) | Exact Radius $r$ | Banach $\kappa$ | Krawczyk $\max|K-z_0|/r$ | Cert Size (`.gz`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` | `9` | `81` | `73` | **`61`** | **`-12`** | `165 / 165` (`30`) | `1/32768` | `1.59e-02` | `1.59e-02` | `3.7 KB` |
| `5` | `11` | `121` | `111` | **`91`** | **`-20`** | `286 / 286` (`45`) | `1/65536` | `1.55e-02` | `1.55e-02` | `8.0 KB` |
| `6` | `13` | `169` | `157` | **`127`** | **`-30`** | `455 / 455` (`63`) | `1/131072` | `8.77e-03` | `8.73e-03` | `16.3 KB` |
| `7` | `15` | `225` | `211` | **`169`** | **`-42`** | `680 / 680` (`84`) | `1/524288` | `1.59e-02` | `1.59e-02` | `32.6 KB` |

*(For $t = 1, 2, 3$, the exact minimum lengths are $n_{\min}^{\mathrm{PI}}(1) = 7$, $n_{\min}^{\mathrm{PI}}(2) = 19$, and $n_{\min}^{\mathrm{PI}}(3) = 37$; see [`xccElephant/pi-qec-t3-exact`](https://github.com/xccElephant/pi-qec-t3-exact) for the complete exact closure of $n_{\min}^{\mathrm{PI}}(3) = 37$ across all $n = 1 \dots 37$.)*

---

## Independent Verification Instructions

### 1. Zero-Dependency Pure-Python-Stdlib Verification (~10 seconds total)

Requires only Python 3.12+ (**zero third-party packages** — no `numpy`, `scipy`, `sympy`, or `mpmath`, and zero floating-point arithmetic in any proof step):

```bash
# 1. Verify SHA-256 checksums of all source files, scripts, and certificates
sha256sum -c SHA256SUMS.txt

# 2. Static Lean source hygiene audit (0 sorry / admit / axiom / native_decide / unsafe / extern / ofReduceBool)
python3 -I scripts/check_hygiene.py

# 3. Verify general-(t, K) discrete harmonic oscillator theory, all 5 uniform SOS certificates, and universal-K bounds
python3 -I certs/general_t/verify_general_t_stdlib.py

# 4. Verify all 4 exact rational Banach/Krawczyk upper bounds (t = 4, 5, 6, 7) and Pauli Q-span proofs
python3 -I certs/upper_t4567/verify_upper_t456_stdlib.py
```

### 2. Full Lean 4.36.0 + `leanchecker` Kernel Verification

Requires `elan` / Lean `v4.36.0` (automatically selected via `lean-toolchain`):

```bash
# Fetch prebuilt Mathlib v4.36.0 oleans
lake exe cache get

# Build the master general-(t, K) theorem bundle and root library
lake build PIQEC.Lower.GeneralT.Main
lake build PIQEC

# Audit axioms of all 10 exported theorems (strictly [propext, Classical.choice, Quot.sound])
lake env lean scripts/audit_axioms.lean

# Independent kernel replay via leanchecker
lake env leanchecker --fresh PIQEC.Lower.GeneralT.Main
lake env leanchecker PIQEC.Lower.Singleton
```

---

## Repository Structure & Certificate Checksums

```text
.
├── .github/workflows/verify.yml          # Automated CI: pure-stdlib + Lean 4.36.0 + leanchecker
├── lean-toolchain                        # leanprover/lean4:v4.36.0
├── lakefile.toml / lake-manifest.json    # Pinned Mathlib v4.36.0 manifest
├── PIQEC.lean                            # Root Lean library entry point
├── PIQEC/
│   ├── Defs.lean                         # Computational-basis Pauli & PI QEC definitions
│   ├── PauliDicke.lean                   # Dicke basis & Pauli action
│   └── Lower/
│       ├── Singleton.lean, ScalarLP.lean, SpinCasimir.lean,
│       │   TwoCopyProjectors.lean, TwoCopyAdjoint.lean,
│       │   SU2Enumerators.lean, ThreeCopy/TensorId.lean
│       └── GeneralT/
│           ├── CodeK.lean                # General-K, general-d PI code definitions & dim bound
│           ├── HarmonicDual.lean         # Exact finite-n discrete harmonic oscillator duality
│           ├── RecPolyEval.lean          # Closed-form rational evaluations of R_0..R_7
│           ├── Degree1.lean              # Zhang-Chen general-K & qubit reproofs
│           ├── Degree5K2.lean            # K=2, deg 5 SOS: 6 d(d+1) < 11 n
│           ├── Degree7K2.lean            # K=2, deg 7 SOS: 11 d(d+1) < 20 n
│           ├── Degree5K4.lean            # K=4, deg 5 SOS: 20 d(d+1) < 19 n (shatters d^2)
│           ├── Degree7K3.lean            # K=3, deg 7 SOS: 100 d(d+1) < 123 n
│           └── Main.lean                 # Master certified theorem bundle
├── certs/
│   ├── general_t/
│   │   ├── sos_certificates.json         # Exact rational Markov-Lukacs LDL^T SOS certificates
│   │   └── verify_general_t_stdlib.py    # Zero-float pure-stdlib general-(t, K) verifier
│   └── upper_t4567/
│       ├── exact_rational_cert_n61_t4.json.gz
│       ├── exact_rational_cert_n91_t5.json.gz
│       ├── exact_rational_cert_n127_t6.json.gz
│       ├── exact_rational_cert_n169_t7.json.gz
│       └── verify_upper_t456_stdlib.py   # Zero-float pure-stdlib Banach/Krawczyk verifier
├── scripts/
│   ├── audit_axioms.lean                 # Axiom audit for all 10 exported theorems
│   └── check_hygiene.py                  # Static Lean source hygiene checker
├── SHA256SUMS.txt                        # Complete SHA-256 manifest
├── CITATION.cff                          # Machine-readable citation metadata
└── LICENSE                               # MIT License
```

| Certificate File | Size | SHA-256 |
| :--- | :---: | :--- |
| `certs/general_t/sos_certificates.json` | `545 KB` | `7509ce9b7118bf20fb370ff251a9996d6cc7e3421b37b33c0eaf0e70f868decb` |
| `certs/upper_t4567/exact_rational_cert_n61_t4.json.gz` | `3.7 KB` | `db63c4170f8816dbad28a26a87a653e65574a88f09adb09def2dcc4de3b7fb00` |
| `certs/upper_t4567/exact_rational_cert_n91_t5.json.gz` | `8.0 KB` | `fc5aa6f71f62bd6b0dd3500c7c7ba94957818facc7e1cfe78ffd7dc262dc6145` |
| `certs/upper_t4567/exact_rational_cert_n127_t6.json.gz` | `16.3 KB` | `0ba5ebcc01cac03a56f0abfae7294f24a2480ecf01cd99d702726fe117c67223` |
| `certs/upper_t4567/exact_rational_cert_n169_t7.json.gz` | `32.6 KB` | `7e62ef191963eec9f915feadcd63b2892141ba7460fe7d0df944b8a3d9e6e029` |

---

## Provenance and AI-Assistance Disclosure

AI-assisted coding and mathematical reasoning tools assisted with certificate extraction, Lean 4 proof engineering, and verification scripting under the direction and review of Chucheng Xiang. No mathematical claim relies on any AI system: every lower-bound and upper-bound certificate is checked in exact rational arithmetic with zero floating-point operations by standalone pure-Python-stdlib scripts, and every formalized theorem in `PIQEC.Lower.GeneralT.Main` is verified from first principles by the Lean 4.36.0 kernel and independently replayed by `leanchecker`.

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@software{xiang2026piqecgeneralt,
  author       = {Xiang, Chucheng},
  title        = {General-$(t, K)$ Lower Bounds and Exact Rational Upper Bounds ($t = 4, 5, 6, 7$) for Permutation-Invariant Quantum Codes in Lean 4},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25005409},
  url          = {https://github.com/xccElephant/pi-qec-general-t-lean}
}
```

## License

Released under the [MIT License](LICENSE).
