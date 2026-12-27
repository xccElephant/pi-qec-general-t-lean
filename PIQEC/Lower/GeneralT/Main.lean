import PIQEC.Lower.GeneralT.Degree1
import PIQEC.Lower.GeneralT.Degree5K2
import PIQEC.Lower.GeneralT.Degree7K2
import PIQEC.Lower.GeneralT.Degree5K4
import PIQEC.Lower.GeneralT.Degree7K3

/-!
# Master Theorem Module: Unconditional General-`t` and General-`K` Lower Bounds for PI QEC Codes

Exports completely verified, zero-`sorry`, zero-`native_decide`, standard-axiom-only Lean 4 theorems
for **qubit (`q = 2`)** permutation-invariant quantum codes, built directly on the exact definition
`PIQEC.IsAdmissiblePICode` / `PIQEC.piCodeExists` and its general-logical-dimension, general-distance
generalization `PIQEC.Lower.GeneralT.piCodeKDExists` (note: `K` is logical dimension for qubits
`q = 2`, not local qudit dimension `q`):

1. **Degree 1 (All `K ≥ 2, d ≥ 2`)**: `zhang_chen_general_K` — pure-algebraic reproof of
   `(K - 1) * d * (d + 1) < K * n` (and `2 * t^2 + 3 * t + 2 ≤ n` for `K = 2, d = 2t + 1`).
2. **Degree 5 (`K = 2`, All `d ≥ 2`)**: `pi_code_lower_deg5_K2` — `6 * d * (d + 1) < 11 * n`
   (`0.54545 d²`, implying `200 * d * (d + 1) < 367 * n`).
3. **Degree 7 (`K = 2`, All `d ≥ 2` / All `t ≥ 1`)**:
   - `pi_code_lower_deg7_K2`: `11 * d * (d + 1) < 20 * n` (`0.55 d²`).
   - `pi_code_lower_general_t`: `∀ t n, 1 ≤ t → piCodeExists n t → 44 * t^2 + 66 * t + 22 < 20 * n`
     (i.e. `n ≥ ⌊2.2 t² + 3.3 t + 1.1⌋ + 1`, within 0.24% of the numerical continuum Laguerre–Gaussian
     dual value `≈ 0.55133 d²` and the 2D hexagonal-packing reference `(√3 / π) d²`).
4. **Degree 7 (`K = 3`, All `d ≥ 2`)**: `pi_code_lower_deg7_K3` — `100 * d * (d + 1) < 123 * n`
   (`0.81301 d²`, beating Zhang–Chen's `0.66667 d²` by `+22.0%`).
5. **Degree 5 (`K = 4`, All `d ≥ 2`)**: `pi_code_lower_deg5_K4` — `20 * d * (d + 1) < 19 * n`
   (`1.05263 d²`, strictly shattering Zhang–Chen's `1.0 d²` large-`K` saturation barrier:
   `pi_code_shatters_d2_barrier_K4 : d * (d + 1) < n`).
-/

namespace PIQEC.Lower.GeneralT

open PIQEC

/-- **Master General-`t` and General-`K` Certified Theorem Bundle**. -/
theorem pi_qec_general_t_master_bounds :
    (∀ (n K d : ℕ), 2 ≤ K → 2 ≤ d → piCodeKDExists n K d → (K - 1) * d * (d + 1) < K * n) ∧
    (∀ (n d : ℕ), 2 ≤ d → piCodeKDExists n 2 d → 6 * d * (d + 1) < 11 * n) ∧
    (∀ (n d : ℕ), 2 ≤ d → piCodeKDExists n 2 d → 11 * d * (d + 1) < 20 * n) ∧
    (∀ (n t : ℕ), 1 ≤ t → piCodeExists n t → 44 * t ^ 2 + 66 * t + 22 < 20 * n) ∧
    (∀ (n d : ℕ), 2 ≤ d → piCodeKDExists n 3 d → 100 * d * (d + 1) < 123 * n) ∧
    (∀ (n d : ℕ), 2 ≤ d → piCodeKDExists n 4 d → 20 * d * (d + 1) < 19 * n) :=
  ⟨fun _ _ _ hK hd h => zhang_chen_general_K hK hd h,
   fun _ _ hd h => pi_code_lower_deg5_K2 hd h,
   fun _ _ hd h => pi_code_lower_deg7_K2 hd h,
   fun _ _ ht h => pi_code_lower_general_t ht h,
   fun _ _ hd h => pi_code_lower_deg7_K3 hd h,
   fun _ _ hd h => pi_code_lower_deg5_K4 hd h⟩

end PIQEC.Lower.GeneralT
