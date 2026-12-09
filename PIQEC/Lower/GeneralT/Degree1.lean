import PIQEC.Lower.GeneralT.HarmonicDual

/-!
# Degree-1 Pure-Algebraic Reproof of the Zhang–Chen Quadratic Lower Bound (All `K ≥ 2, d ≥ 2`)

Instantiates `no_pi_code_of_harmonic_dual_pos` at degree `D = 1` with
`c = (-1, -(K - 1) / (K + 1))` to prove in a few lines of pure algebra:
- `zhang_chen_general_K`: For every `K ≥ 2, d ≥ 2`, any `(n, K, d)` PI qubit code satisfies
  `(K - 1) * d * (d + 1) < K * n`.
- `zhang_chen_qubit`: For every `t ≥ 1`, any `t`-error-correcting PI qubit code satisfies
  `2 * t^2 + 3 * t + 2 ≤ n`.
-/

namespace PIQEC.Lower.GeneralT

open Polynomial PIQEC

/-- **Degree-1 Theorem (Pure-Algebraic Zhang–Chen Bound for All `K ≥ 2, d ≥ 2`)**:
Every `(n, K, d)` permutation-invariant qubit code with `K ≥ 2` and `d ≥ 2` satisfies
`(K - 1) * d * (d + 1) < K * n`. -/
theorem zhang_chen_general_K {n K d : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    (h : piCodeKDExists n K d) :
    (K - 1) * d * (d + 1) < K * n := by
  have hKn : K ≤ n := dim_le_n_of_piCodeKD hK hd h
  have hn1 : 1 ≤ n := by omega
  by_contra hle
  push_neg at hle
  let c : Fin 2 → ℚ := fun m => if m.1 = 0 then -1 else -((K - 1 : ℕ) : ℚ) / ((K + 1 : ℕ) : ℚ)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hKm1 : (((K - 1 : ℕ) : ℚ) : ℝ) = (K : ℝ) - 1 := by
    rw [Rat.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  have hKp1 : (((K + 1 : ℕ) : ℚ) : ℝ) = (K : ℝ) + 1 := by
    rw [Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  have hleR : ((K : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) ≥ (K : ℝ) * (n : ℝ) := by
    have hN : ((K * n : ℕ) : ℝ) ≤ (((K - 1) * d * (d + 1) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast [Nat.cast_sub (by omega : 1 ≤ K)] at hN
    linarith
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have heval0 : ∀ x : ℚ, (((recPoly n 0).eval x : ℚ) : ℝ) = 1 := fun x => by
    rw [recPoly_zero, Polynomial.eval_one, Rat.cast_one]
  have heval1 : ∀ x : ℚ, (((recPoly n 1).eval x : ℚ) : ℝ) = 1 - 2 * (x : ℝ) / (n : ℝ) := fun x => by
    rw [recPoly_one, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  refine no_pi_code_of_harmonic_dual_pos hK hd hn1 c ?_ ?_ ?_ h
  · intro l hl
    rw [Fin.sum_univ_two]
    dsimp only [c]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, heval0, heval1]
    push_cast
    rw [show ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    have hdl : (d : ℝ) * ((d : ℝ) + 1) ≤ (l.1 : ℝ) * ((l.1 : ℝ) + 1) := by
      have h1 : (d : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hl
      nlinarith
    have hden : (0 : ℝ) < (n : ℝ) * ((K : ℝ) + 1) := by positivity
    have hnum : 0 ≤ 2 * (((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) - (K : ℝ) * (n : ℝ)) := by
      have hKm1_nn : 0 ≤ (K : ℝ) - 1 := by linarith
      nlinarith
    have hid :
        (-1 : ℝ) * 1 + -((K : ℝ) - 1) / ((K : ℝ) + 1) *
          (1 - 2 * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) / (n : ℝ)) =
        2 * (((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) - (K : ℝ) * (n : ℝ)) /
          ((n : ℝ) * ((K : ℝ) + 1)) := by
      have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
      have hk1_ne : (K : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hn_ne, hk1_ne]; ring
    rw [hid]
    exact div_nonneg hnum (le_of_lt hden)
  · rw [Fin.sum_univ_two]
    dsimp only [c]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, heval0, heval1]
    push_cast
    rw [show ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    have hK_ne : (K : ℝ) ≠ 0 := hKpos.ne'
    have hk1_ne : (K : ℝ) + 1 ≠ 0 := by linarith
    have hz : ((1 - 1 / (K : ℝ)) * -1) * 1 +
        ((-1 - 1 / (K : ℝ)) * (-((K : ℝ) - 1) / ((K : ℝ) + 1))) * (1 - 2 * 0 / (n : ℝ)) = 0 := by
      field_simp [hK_ne, hk1_ne]; ring
    linarith
  · intro l hl1
    rw [Fin.sum_univ_two]
    dsimp only [c]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, heval0, heval1]
    push_cast
    rw [show ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    have hK_ne : (K : ℝ) ≠ 0 := hKpos.ne'
    have hk1_ne : (K : ℝ) + 1 ≠ 0 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
    have hpos : 0 < 2 * ((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) := by
      have hl1R : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hl1
      have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
      have hl_pos : (0 : ℝ) < (l.1 : ℝ) * ((l.1 : ℝ) + 1) := by nlinarith
      exact mul_pos (mul_pos (by norm_num) hKm1_pos) hl_pos
    have hden : 0 < (K : ℝ) * (n : ℝ) := mul_pos hKpos hnpos
    have hdiv : 0 < (2 * ((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1))) / ((K : ℝ) * (n : ℝ)) :=
      div_pos hpos hden
    have hneg : -(2 * ((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) / ((K : ℝ) * (n : ℝ))) < 0 :=
      neg_lt_zero.mpr hdiv
    calc _ = -(2 * ((K : ℝ) - 1) * ((l.1 : ℝ) * ((l.1 : ℝ) + 1)) / ((K : ℝ) * (n : ℝ))) := by
            field_simp [hK_ne, hk1_ne, hn_ne]; ring
      _ < 0 := hneg

/-- Specialization to single-qubit (`K = 2`) `t`-error-correcting PI codes:
`n ≥ 2 * t^2 + 3 * t + 2` for all `t ≥ 1`. -/
theorem zhang_chen_qubit {n t : ℕ} (ht : 1 ≤ t) (h : piCodeExists n t) :
    2 * t ^ 2 + 3 * t + 2 ≤ n := by
  have h1 := zhang_chen_general_K (by omega : 2 ≤ 2) (by omega : 2 ≤ 2 * t + 1)
    (piCodeKDExists_of_piCodeExists h)
  nlinarith

end PIQEC.Lower.GeneralT
