import PIQEC.Lower.GeneralT.HarmonicDual

/-!
# Exact Closed-Form Rational Evaluations of `recPoly n m` (`m = 0..7`)

Expresses `(((recPoly n m).eval x : ℚ) : ℝ)` in closed form as `num_m(r, u) / den_m(r)` where
`r = (n : ℝ)` and `u = 2 * (x : ℝ) / r`, proved inductively from `recPoly_succ_succ`.
-/

namespace PIQEC.Lower.GeneralT

open Polynomial

private lemma recAlpha_cast (n m : ℕ) (hmn : m ≤ n) :
    ((recAlpha n m : ℚ) : ℝ) =
      -(((n : ℝ) - (m : ℝ) + 1) * (m : ℝ) * (2 * (n : ℝ) - (m : ℝ) + 2)) /
        (2 * (2 * ((n : ℝ) - (m : ℝ)) + 1)) := by
  unfold recAlpha
  have h1 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have h2 : ((2 * n - m : ℕ) : ℝ) = 2 * (n : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [Nat.cast_add, Nat.cast_mul]
  rw [h1, h2]

private lemma recBeta_cast (n m : ℕ) (hmn : m ≤ n) :
    ((recBeta n m : ℚ) : ℝ) =
      ((n : ℝ) * ((n : ℝ) + 2) - ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) + 1)) / 2 := by
  unfold recBeta
  have h1 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  push_cast [Nat.cast_add, Nat.cast_mul]
  rw [h1]

private lemma recGamma_cast (n m : ℕ) (hmn : m ≤ n) :
    ((recGamma n m : ℚ) : ℝ) =
      -(((n : ℝ) - (m : ℝ)) * ((m : ℝ) + 1) * (2 * (n : ℝ) - (m : ℝ) + 1)) /
        (2 * (2 * ((n : ℝ) - (m : ℝ)) + 1)) := by
  unfold recGamma
  have h1 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have h2 : ((2 * n - m : ℕ) : ℝ) = 2 * (n : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [Nat.cast_add, Nat.cast_mul]
  rw [h1, h2]

private lemma clear_div_div (a b c d q : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) * (b * (d * q)) = a * c * q := by field_simp [hb, hd]

lemma clear_mul_div (a c d q : ℝ) (hd : d ≠ 0) :
    (a * (c / d)) * (d * q) = a * c * q := by field_simp [hd]

private lemma clear_div_one (a b c L : ℝ) (hb : b ≠ 0) :
    (a / b) * c * (b * L) = a * c * L := by field_simp [hb]

private lemma clear_half_div (a1 a2 c d g q : ℝ) (hd : d ≠ 0) :
    ((a1 / 2 - a2 / 2) * (c / d)) * (((2 : ℝ) * g) * (d * q)) = (a1 - a2) * c * g * q := by
  field_simp [hd]

private lemma recPoly_eval_step (n m : ℕ) (hm : m + 2 ≤ n) (x : ℚ) :
    ((recGamma n (m + 1) : ℚ) : ℝ) * (((recPoly n (m + 2)).eval x : ℚ) : ℝ) =
      (((x : ℚ) : ℝ) - ((recBeta n (m + 1) : ℚ) : ℝ)) * (((recPoly n (m + 1)).eval x : ℚ) : ℝ) -
        ((recAlpha n (m + 1) : ℚ) : ℝ) * (((recPoly n m).eval x : ℚ) : ℝ) := by
  have hgam_ne : ((recGamma n (m + 1) : ℚ) : ℝ) ≠ 0 := by
    rw [recGamma_cast n (m + 1) (by omega)]
    have hr_ge : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    push_cast at hr_ge ⊢
    have h1 : (n : ℝ) - ((m : ℝ) + 1) ≠ 0 := by linarith
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : 2 * (n : ℝ) - ((m : ℝ) + 1) + 1 ≠ 0 := by linarith
    have h4 : 2 * (2 * ((n : ℝ) - ((m : ℝ) + 1)) + 1) ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) h4
  rw [recPoly_succ_succ n m]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
  field_simp [hgam_ne]

lemma recPoly_eval_0 (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 0).eval x : ℚ) : ℝ) = (1 : ℝ) := by
  intro r u
  rw [recPoly_zero, Polynomial.eval_one]; norm_num

lemma recPoly_eval_1 (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 1).eval x : ℚ) : ℝ) = (-1 : ℝ) * u + (1 : ℝ) := by
  intro r u
  rw [recPoly_one, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [r, u] at hr ⊢
  push_cast; field_simp [hr]; ring

lemma recPoly_eval_2 (n : ℕ) (hn : 2 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 2).eval x : ℚ) : ℝ) = ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) / ((4 : ℝ) * (r - 1)) := by
  intro r u
  have hr_ge : (2 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 0 (by omega) x
  have hprev1 : (((recPoly n 1).eval x : ℚ) : ℝ) = (-1 : ℝ) * u + (1 : ℝ) := recPoly_eval_1 n (by omega) x
  have hprev0 : (((recPoly n 0).eval x : ℚ) : ℝ) = (1 : ℝ) := recPoly_eval_0 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 1 : ℚ) : ℝ) = -((r - 1) * (2 : ℝ) * (2 * r - 1 + 1)) / ((2 : ℝ) * (2 * (r - 1) + 1)) := by
    rw [recGamma_cast n 1 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 1 : ℚ) : ℝ) = (r * (r + 2) - (r - 1) * (r - 1 + 1)) / 2 := by
    rw [recBeta_cast n 1 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 1 : ℚ) : ℝ) = -((r - 1 + 1) * (1 : ℝ) * (2 * r - 1 + 2)) / ((2 : ℝ) * (2 * (r - 1) + 1)) := by
    rw [recAlpha_cast n 1 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 1) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 1 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 1 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((4 : ℝ) * (r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hd_ne : ((4 : ℝ) * (r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((4 : ℝ) * (r - 1)) = ((4 : ℝ) * (r - 1)) * ((1 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 1) * (2 : ℝ) * (2 * r - 1 + 1))) ((2 : ℝ) * (2 * (r - 1) + 1)) ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) ((4 : ℝ) * (r - 1)) ((1 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 : ((r * u / 2 - (r * (r + 2) - (r - 1) * (r - 1 + 1)) / 2) * ((-1 : ℝ) * u + (1 : ℝ))) * (((2 : ℝ) * (2 * (r - 1) + 1)) * ((4 : ℝ) * (r - 1))) =
      (r * u - (r * (r + 2) - (r - 1) * (r - 1 + 1))) * ((-1 : ℝ) * u + (1 : ℝ)) * (2 * (r - 1) + 1) * ((4 : ℝ) * (r - 1)) := by ring
  have hLHS0 := clear_div_one (-((r - 1 + 1) * (1 : ℝ) * (2 * r - 1 + 2))) ((2 : ℝ) * (2 * (r - 1) + 1)) ((1 : ℝ)) ((4 : ℝ) * (r - 1)) hdg_ne
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

lemma recPoly_eval_3 (n : ℕ) (hn : 3 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 3).eval x : ℚ) : ℝ) = ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) / ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) := by
  intro r u
  have hr_ge : (3 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 1 (by omega) x
  have hprev1 : (((recPoly n 2).eval x : ℚ) : ℝ) = ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) / ((4 : ℝ) * (r - 1)) := recPoly_eval_2 n (by omega) x
  have hprev0 : (((recPoly n 1).eval x : ℚ) : ℝ) = (-1 : ℝ) * u + (1 : ℝ) := recPoly_eval_1 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 2 : ℚ) : ℝ) = -((r - 2) * (3 : ℝ) * (2 * r - 2 + 1)) / ((2 : ℝ) * (2 * (r - 2) + 1)) := by
    rw [recGamma_cast n 2 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 2 : ℚ) : ℝ) = (r * (r + 2) - (r - 2) * (r - 2 + 1)) / 2 := by
    rw [recBeta_cast n 2 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 2 : ℚ) : ℝ) = -((r - 2 + 1) * (2 : ℝ) * (2 * r - 2 + 2)) / ((2 : ℝ) * (2 * (r - 2) + 1)) := by
    rw [recAlpha_cast n 2 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 2) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 2 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 2 ≠ 0 := by linarith
    have h2 : (3 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 2 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    positivity
  have hd_ne : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) = ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) * ((1 : ℝ)) := by ring
  have hd1_ne : ((4 : ℝ) * (r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_1 : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) = ((4 : ℝ) * (r - 1)) * ((6 : ℝ) * r ^ 2 + (-15 : ℝ) * r + (6 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 2) * (3 : ℝ) * (2 * r - 2 + 1))) ((2 : ℝ) * (2 * (r - 2) + 1)) ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ((1 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 := clear_half_div (r * u) (r * (r + 2) - (r - 2) * (r - 2 + 1)) ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) ((4 : ℝ) * (r - 1)) (2 * (r - 2) + 1) ((6 : ℝ) * r ^ 2 + (-15 : ℝ) * r + (6 : ℝ)) hd1_ne
  rw [← hL_1] at hLHS1
  have hLHS0 := clear_div_one (-((r - 2 + 1) * (2 : ℝ) * (2 * r - 2 + 2))) ((2 : ℝ) * (2 * (r - 2) + 1)) ((-1 : ℝ) * u + (1 : ℝ)) ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) hdg_ne
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

lemma recPoly_eval_4 (n : ℕ) (hn : 4 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 4).eval x : ℚ) : ℝ) = ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) / ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) := by
  intro r u
  have hr_ge : (4 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 2 (by omega) x
  have hprev1 : (((recPoly n 3).eval x : ℚ) : ℝ) = ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) / ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) := recPoly_eval_3 n (by omega) x
  have hprev0 : (((recPoly n 2).eval x : ℚ) : ℝ) = ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) / ((4 : ℝ) * (r - 1)) := recPoly_eval_2 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 3 : ℚ) : ℝ) = -((r - 3) * (4 : ℝ) * (2 * r - 3 + 1)) / ((2 : ℝ) * (2 * (r - 3) + 1)) := by
    rw [recGamma_cast n 3 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 3 : ℚ) : ℝ) = (r * (r + 2) - (r - 3) * (r - 3 + 1)) / 2 := by
    rw [recBeta_cast n 3 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 3 : ℚ) : ℝ) = -((r - 3 + 1) * (3 : ℝ) * (2 * r - 3 + 2)) / ((2 : ℝ) * (2 * (r - 3) + 1)) := by
    rw [recAlpha_cast n 3 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 3) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 3 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 3 ≠ 0 := by linarith
    have h2 : (4 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 3 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hd_ne : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) = ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) * ((1 : ℝ)) := by ring
  have hd1_ne : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    positivity
  have hL_1 : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) = ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) * ((8 : ℝ) * r ^ 2 + (-32 : ℝ) * r + (24 : ℝ)) := by ring
  have hd0_ne : ((4 : ℝ) * (r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_0 : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) = ((4 : ℝ) * (r - 1)) * ((48 : ℝ) * r ^ 4 + (-312 : ℝ) * r ^ 3 + (672 : ℝ) * r ^ 2 + (-552 : ℝ) * r + (144 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 3) * (4 : ℝ) * (2 * r - 3 + 1))) ((2 : ℝ) * (2 * (r - 3) + 1)) ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ((1 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 := clear_half_div (r * u) (r * (r + 2) - (r - 3) * (r - 3 + 1)) ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) (2 * (r - 3) + 1) ((8 : ℝ) * r ^ 2 + (-32 : ℝ) * r + (24 : ℝ)) hd1_ne
  rw [← hL_1] at hLHS1
  have hLHS0 := clear_div_div (-((r - 3 + 1) * (3 : ℝ) * (2 * r - 3 + 2))) ((2 : ℝ) * (2 * (r - 3) + 1)) ((2 : ℝ) * r * u ^ 2 + (-8 : ℝ) * r * u + (4 : ℝ) * r + (-1 : ℝ) * u ^ 2 + (4 : ℝ) * u + (-4 : ℝ)) ((4 : ℝ) * (r - 1)) ((48 : ℝ) * r ^ 4 + (-312 : ℝ) * r ^ 3 + (672 : ℝ) * r ^ 2 + (-552 : ℝ) * r + (144 : ℝ)) hdg_ne hd0_ne
  rw [← hL_0] at hLHS0
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

set_option maxHeartbeats 800000 in
lemma recPoly_eval_5 (n : ℕ) (hn : 5 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 5).eval x : ℚ) : ℝ) = ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) / ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) := by
  intro r u
  have hr_ge : (5 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 3 (by omega) x
  have hprev1 : (((recPoly n 4).eval x : ℚ) : ℝ) = ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) / ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) := recPoly_eval_4 n (by omega) x
  have hprev0 : (((recPoly n 3).eval x : ℚ) : ℝ) = ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) / ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) := recPoly_eval_3 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 4 : ℚ) : ℝ) = -((r - 4) * (5 : ℝ) * (2 * r - 4 + 1)) / ((2 : ℝ) * (2 * (r - 4) + 1)) := by
    rw [recGamma_cast n 4 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 4 : ℚ) : ℝ) = (r * (r + 2) - (r - 4) * (r - 4 + 1)) / 2 := by
    rw [recBeta_cast n 4 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 4 : ℚ) : ℝ) = -((r - 4 + 1) * (4 : ℝ) * (2 * r - 4 + 2)) / ((2 : ℝ) * (2 * (r - 4) + 1)) := by
    rw [recAlpha_cast n 4 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 4) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 4 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 4 ≠ 0 := by linarith
    have h2 : (5 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 4 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hd_ne : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) = ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) * ((1 : ℝ)) := by ring
  have hd1_ne : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_1 : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) = ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) * ((10 : ℝ) * r ^ 2 + (-55 : ℝ) * r + (60 : ℝ)) := by ring
  have hd0_ne : ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ≠ 0 := by
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    positivity
  have hL_0 : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) = ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) * ((80 : ℝ) * r ^ 4 + (-760 : ℝ) * r ^ 3 + (2480 : ℝ) * r ^ 2 + (-3240 : ℝ) * r + (1440 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 4) * (5 : ℝ) * (2 * r - 4 + 1))) ((2 : ℝ) * (2 * (r - 4) + 1)) ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ((1 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 := clear_half_div (r * u) (r * (r + 2) - (r - 4) * (r - 4 + 1)) ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) (2 * (r - 4) + 1) ((10 : ℝ) * r ^ 2 + (-55 : ℝ) * r + (60 : ℝ)) hd1_ne
  rw [← hL_1] at hLHS1
  have hLHS0 := clear_div_div (-((r - 4 + 1) * (4 : ℝ) * (2 * r - 4 + 2))) ((2 : ℝ) * (2 * (r - 4) + 1)) ((-4 : ℝ) * r ^ 3 * u ^ 3 + (36 : ℝ) * r ^ 3 * u ^ 2 + (-72 : ℝ) * r ^ 3 * u + (24 : ℝ) * r ^ 3 + (8 : ℝ) * r ^ 2 * u ^ 3 + (-80 : ℝ) * r ^ 2 * u ^ 2 + (180 : ℝ) * r ^ 2 * u + (-84 : ℝ) * r ^ 2 + (-3 : ℝ) * r * u ^ 3 + (43 : ℝ) * r * u ^ 2 + (-120 : ℝ) * r * u + (84 : ℝ) * r + (-6 : ℝ) * u ^ 2 + (24 : ℝ) * u + (-24 : ℝ)) ((12 : ℝ) * (r - 2) * (r - 1) * (2 * r - 1)) ((80 : ℝ) * r ^ 4 + (-760 : ℝ) * r ^ 3 + (2480 : ℝ) * r ^ 2 + (-3240 : ℝ) * r + (1440 : ℝ)) hdg_ne hd0_ne
  rw [← hL_0] at hLHS0
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

set_option maxHeartbeats 800000 in
lemma recPoly_eval_6 (n : ℕ) (hn : 6 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 6).eval x : ℚ) : ℝ) = ((32 : ℝ) * r ^ 9 * u ^ 6 + (-1152 : ℝ) * r ^ 9 * u ^ 5 + (14400 : ℝ) * r ^ 9 * u ^ 4 + (-76800 : ℝ) * r ^ 9 * u ^ 3 + (172800 : ℝ) * r ^ 9 * u ^ 2 + (-138240 : ℝ) * r ^ 9 * u + (23040 : ℝ) * r ^ 9 + (-400 : ℝ) * r ^ 8 * u ^ 6 + (15680 : ℝ) * r ^ 8 * u ^ 5 + (-210240 : ℝ) * r ^ 8 * u ^ 4 + (1190400 : ℝ) * r ^ 8 * u ^ 3 + (-2832000 : ℝ) * r ^ 8 * u ^ 2 + (2419200 : ℝ) * r ^ 8 * u + (-460800 : ℝ) * r ^ 8 + (1840 : ℝ) * r ^ 7 * u ^ 6 + (-82240 : ℝ) * r ^ 7 * u ^ 5 + (1219424 : ℝ) * r ^ 7 * u ^ 4 + (-7486464 : ℝ) * r ^ 7 * u ^ 3 + (19128000 : ℝ) * r ^ 7 * u ^ 2 + (-17683200 : ℝ) * r ^ 7 * u + (3888000 : ℝ) * r ^ 7 + (-3800 : ℝ) * r ^ 6 * u ^ 6 + (210400 : ℝ) * r ^ 6 * u ^ 5 + (-3618400 : ℝ) * r ^ 6 * u ^ 4 + (24819456 : ℝ) * r ^ 6 * u ^ 3 + (-69517536 : ℝ) * r ^ 6 * u ^ 2 + (70704000 : ℝ) * r ^ 6 * u + (-18144000 : ℝ) * r ^ 6 + (3378 : ℝ) * r ^ 5 * u ^ 6 + (-273608 : ℝ) * r ^ 5 * u ^ 5 + (5897380 : ℝ) * r ^ 5 * u ^ 4 + (-47186880 : ℝ) * r ^ 5 * u ^ 3 + (148853280 : ℝ) * r ^ 5 * u ^ 2 + (-169937280 : ℝ) * r ^ 5 * u + (51563520 : ℝ) * r ^ 5 + (-945 : ℝ) * r ^ 4 * u ^ 6 + (169140 : ℝ) * r ^ 4 * u ^ 5 + (-5250260 : ℝ) * r ^ 4 * u ^ 4 + (52348320 : ℝ) * r ^ 4 * u ^ 3 + (-192959520 : ℝ) * r ^ 4 * u ^ 2 + (253526400 : ℝ) * r ^ 4 * u + (-92448000 : ℝ) * r ^ 4 + (-37800 : ℝ) * r ^ 3 * u ^ 5 + (2349696 : ℝ) * r ^ 3 * u ^ 4 + (-32823456 : ℝ) * r ^ 3 * u ^ 3 + (149340000 : ℝ) * r ^ 3 * u ^ 2 + (-233251200 : ℝ) * r ^ 3 * u + (104400000 : ℝ) * r ^ 3 + (-408240 : ℝ) * r ^ 2 * u ^ 4 + (10548864 : ℝ) * r ^ 2 * u ^ 3 + (-65127744 : ℝ) * r ^ 2 * u ^ 2 + (126432000 : ℝ) * r ^ 2 * u + (-71424000 : ℝ) * r ^ 2 + (-1330560 : ℝ) * r * u ^ 3 + (14014080 : ℝ) * r * u ^ 2 + (-36218880 : ℝ) * r * u + (26749440 : ℝ) * r + (-1036800 : ℝ) * u ^ 2 + (4147200 : ℝ) * u + (-4147200 : ℝ)) / ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) := by
  intro r u
  have hr_ge : (6 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 4 (by omega) x
  have hprev1 : (((recPoly n 5).eval x : ℚ) : ℝ) = ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) / ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) := recPoly_eval_5 n (by omega) x
  have hprev0 : (((recPoly n 4).eval x : ℚ) : ℝ) = ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) / ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) := recPoly_eval_4 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 5 : ℚ) : ℝ) = -((r - 5) * (6 : ℝ) * (2 * r - 5 + 1)) / ((2 : ℝ) * (2 * (r - 5) + 1)) := by
    rw [recGamma_cast n 5 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 5 : ℚ) : ℝ) = (r * (r + 2) - (r - 5) * (r - 5 + 1)) / 2 := by
    rw [recBeta_cast n 5 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 5 : ℚ) : ℝ) = -((r - 5 + 1) * (5 : ℝ) * (2 * r - 5 + 2)) / ((2 : ℝ) * (2 * (r - 5) + 1)) := by
    rw [recAlpha_cast n 5 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 5) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 5 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 5 ≠ 0 := by linarith
    have h2 : (6 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 5 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 5 := by linarith
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hd_ne : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 5 := by linarith
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) * ((1 : ℝ)) := by ring
  have hd1_ne : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_1 : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) * ((12 : ℝ) * r ^ 2 + (-84 : ℝ) * r + (120 : ℝ)) := by ring
  have hd0_ne : ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_0 : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) * ((120 : ℝ) * r ^ 4 + (-1500 : ℝ) * r ^ 3 + (6540 : ℝ) * r ^ 2 + (-11640 : ℝ) * r + (7200 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 5) * (6 : ℝ) * (2 * r - 5 + 1))) ((2 : ℝ) * (2 * (r - 5) + 1)) ((32 : ℝ) * r ^ 9 * u ^ 6 + (-1152 : ℝ) * r ^ 9 * u ^ 5 + (14400 : ℝ) * r ^ 9 * u ^ 4 + (-76800 : ℝ) * r ^ 9 * u ^ 3 + (172800 : ℝ) * r ^ 9 * u ^ 2 + (-138240 : ℝ) * r ^ 9 * u + (23040 : ℝ) * r ^ 9 + (-400 : ℝ) * r ^ 8 * u ^ 6 + (15680 : ℝ) * r ^ 8 * u ^ 5 + (-210240 : ℝ) * r ^ 8 * u ^ 4 + (1190400 : ℝ) * r ^ 8 * u ^ 3 + (-2832000 : ℝ) * r ^ 8 * u ^ 2 + (2419200 : ℝ) * r ^ 8 * u + (-460800 : ℝ) * r ^ 8 + (1840 : ℝ) * r ^ 7 * u ^ 6 + (-82240 : ℝ) * r ^ 7 * u ^ 5 + (1219424 : ℝ) * r ^ 7 * u ^ 4 + (-7486464 : ℝ) * r ^ 7 * u ^ 3 + (19128000 : ℝ) * r ^ 7 * u ^ 2 + (-17683200 : ℝ) * r ^ 7 * u + (3888000 : ℝ) * r ^ 7 + (-3800 : ℝ) * r ^ 6 * u ^ 6 + (210400 : ℝ) * r ^ 6 * u ^ 5 + (-3618400 : ℝ) * r ^ 6 * u ^ 4 + (24819456 : ℝ) * r ^ 6 * u ^ 3 + (-69517536 : ℝ) * r ^ 6 * u ^ 2 + (70704000 : ℝ) * r ^ 6 * u + (-18144000 : ℝ) * r ^ 6 + (3378 : ℝ) * r ^ 5 * u ^ 6 + (-273608 : ℝ) * r ^ 5 * u ^ 5 + (5897380 : ℝ) * r ^ 5 * u ^ 4 + (-47186880 : ℝ) * r ^ 5 * u ^ 3 + (148853280 : ℝ) * r ^ 5 * u ^ 2 + (-169937280 : ℝ) * r ^ 5 * u + (51563520 : ℝ) * r ^ 5 + (-945 : ℝ) * r ^ 4 * u ^ 6 + (169140 : ℝ) * r ^ 4 * u ^ 5 + (-5250260 : ℝ) * r ^ 4 * u ^ 4 + (52348320 : ℝ) * r ^ 4 * u ^ 3 + (-192959520 : ℝ) * r ^ 4 * u ^ 2 + (253526400 : ℝ) * r ^ 4 * u + (-92448000 : ℝ) * r ^ 4 + (-37800 : ℝ) * r ^ 3 * u ^ 5 + (2349696 : ℝ) * r ^ 3 * u ^ 4 + (-32823456 : ℝ) * r ^ 3 * u ^ 3 + (149340000 : ℝ) * r ^ 3 * u ^ 2 + (-233251200 : ℝ) * r ^ 3 * u + (104400000 : ℝ) * r ^ 3 + (-408240 : ℝ) * r ^ 2 * u ^ 4 + (10548864 : ℝ) * r ^ 2 * u ^ 3 + (-65127744 : ℝ) * r ^ 2 * u ^ 2 + (126432000 : ℝ) * r ^ 2 * u + (-71424000 : ℝ) * r ^ 2 + (-1330560 : ℝ) * r * u ^ 3 + (14014080 : ℝ) * r * u ^ 2 + (-36218880 : ℝ) * r * u + (26749440 : ℝ) * r + (-1036800 : ℝ) * u ^ 2 + (4147200 : ℝ) * u + (-4147200 : ℝ)) ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) ((1 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 := clear_half_div (r * u) (r * (r + 2) - (r - 5) * (r - 5 + 1)) ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) (2 * (r - 5) + 1) ((12 : ℝ) * r ^ 2 + (-84 : ℝ) * r + (120 : ℝ)) hd1_ne
  rw [← hL_1] at hLHS1
  have hLHS0 := clear_div_div (-((r - 5 + 1) * (5 : ℝ) * (2 * r - 5 + 2))) ((2 : ℝ) * (2 * (r - 5) + 1)) ((8 : ℝ) * r ^ 5 * u ^ 4 + (-128 : ℝ) * r ^ 5 * u ^ 3 + (576 : ℝ) * r ^ 5 * u ^ 2 + (-768 : ℝ) * r ^ 5 * u + (192 : ℝ) * r ^ 5 + (-36 : ℝ) * r ^ 4 * u ^ 4 + (640 : ℝ) * r ^ 4 * u ^ 3 + (-3136 : ℝ) * r ^ 4 * u ^ 2 + (4608 : ℝ) * r ^ 4 * u + (-1440 : ℝ) * r ^ 4 + (46 : ℝ) * r ^ 3 * u ^ 4 + (-1024 : ℝ) * r ^ 3 * u ^ 3 + (5808 : ℝ) * r ^ 3 * u ^ 2 + (-9792 : ℝ) * r ^ 3 * u + (3936 : ℝ) * r ^ 3 + (-15 : ℝ) * r ^ 2 * u ^ 4 + (608 : ℝ) * r ^ 2 * u ^ 3 + (-4496 : ℝ) * r ^ 2 * u ^ 2 + (9216 : ℝ) * r ^ 2 * u + (-4896 : ℝ) * r ^ 2 + (-120 : ℝ) * r * u ^ 3 + (1440 : ℝ) * r * u ^ 2 + (-3840 : ℝ) * r * u + (2784 : ℝ) * r + (-144 : ℝ) * u ^ 2 + (576 : ℝ) * u + (-576 : ℝ)) ((96 : ℝ) * (r - 3) * (r - 2) * (2 * r - 1) * (r - 1) ^ 2) ((120 : ℝ) * r ^ 4 + (-1500 : ℝ) * r ^ 3 + (6540 : ℝ) * r ^ 2 + (-11640 : ℝ) * r + (7200 : ℝ)) hdg_ne hd0_ne
  rw [← hL_0] at hLHS0
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

set_option maxHeartbeats 800000 in
lemma recPoly_eval_7 (n : ℕ) (hn : 7 ≤ n) (x : ℚ) :
    let r : ℝ := (n : ℝ)
    let u : ℝ := 2 * (x : ℝ) / r
    (((recPoly n 7).eval x : ℚ) : ℝ) = ((-8 : ℝ) * r ^ 8 * u ^ 7 + (392 : ℝ) * r ^ 8 * u ^ 6 + (-7056 : ℝ) * r ^ 8 * u ^ 5 + (58800 : ℝ) * r ^ 8 * u ^ 4 + (-235200 : ℝ) * r ^ 8 * u ^ 3 + (423360 : ℝ) * r ^ 8 * u ^ 2 + (-282240 : ℝ) * r ^ 8 * u + (40320 : ℝ) * r ^ 8 + (108 : ℝ) * r ^ 7 * u ^ 7 + (-5852 : ℝ) * r ^ 7 * u ^ 6 + (114464 : ℝ) * r ^ 7 * u ^ 5 + (-1023120 : ℝ) * r ^ 7 * u ^ 4 + (4351200 : ℝ) * r ^ 7 * u ^ 3 + (-8302560 : ℝ) * r ^ 7 * u ^ 2 + (5927040 : ℝ) * r ^ 7 * u + (-967680 : ℝ) * r ^ 7 + (-478 : ℝ) * r ^ 6 * u ^ 7 + (30982 : ℝ) * r ^ 6 * u ^ 6 + (-692636 : ℝ) * r ^ 6 * u ^ 5 + (6873524 : ℝ) * r ^ 6 * u ^ 4 + (-31860192 : ℝ) * r ^ 6 * u ^ 3 + (65691360 : ℝ) * r ^ 6 * u ^ 2 + (-51085440 : ℝ) * r ^ 6 * u + (9676800 : ℝ) * r ^ 6 + (693 : ℝ) * r ^ 5 * u ^ 7 + (-67417 : ℝ) * r ^ 5 * u ^ 6 + (1918168 : ℝ) * r ^ 5 * u ^ 5 + (-22475388 : ℝ) * r ^ 5 * u ^ 4 + (118098624 : ℝ) * r ^ 5 * u ^ 3 + (-270559968 : ℝ) * r ^ 5 * u ^ 2 + (234541440 : ℝ) * r ^ 5 * u + (-52496640 : ℝ) * r ^ 5 + (48510 : ℝ) * r ^ 4 * u ^ 6 + (-2371936 : ℝ) * r ^ 4 * u ^ 5 + (37051288 : ℝ) * r ^ 4 * u ^ 4 + (-235517376 : ℝ) * r ^ 4 * u ^ 3 + (624611232 : ℝ) * r ^ 4 * u ^ 2 + (-622621440 : ℝ) * r ^ 4 * u + (168497280 : ℝ) * r ^ 4 + (1030176 : ℝ) * r ^ 3 * u ^ 5 + (-28678128 : ℝ) * r ^ 3 * u ^ 4 + (247674240 : ℝ) * r ^ 3 * u ^ 3 + (-809589120 : ℝ) * r ^ 3 * u ^ 2 + (968647680 : ℝ) * r ^ 3 * u + (-326833920 : ℝ) * r ^ 3 + (7941024 : ℝ) * r ^ 2 * u ^ 4 + (-123215616 : ℝ) * r ^ 2 * u ^ 3 + (554282496 : ℝ) * r ^ 2 * u ^ 2 + (-848655360 : ℝ) * r ^ 2 * u + (373363200 : ℝ) * r ^ 2 + (21047040 : ℝ) * r * u ^ 3 + (-169862400 : ℝ) * r * u ^ 2 + (371589120 : ℝ) * r * u + (-229340160 : ℝ) * r + (14515200 : ℝ) * u ^ 2 + (-58060800 : ℝ) * u + (58060800 : ℝ)) / ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (r - 2) ^ 2 * (r - 1) ^ 2) := by
  intro r u
  have hr_ge : (7 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hstep := recPoly_eval_step n 5 (by omega) x
  have hprev1 : (((recPoly n 6).eval x : ℚ) : ℝ) = ((32 : ℝ) * r ^ 9 * u ^ 6 + (-1152 : ℝ) * r ^ 9 * u ^ 5 + (14400 : ℝ) * r ^ 9 * u ^ 4 + (-76800 : ℝ) * r ^ 9 * u ^ 3 + (172800 : ℝ) * r ^ 9 * u ^ 2 + (-138240 : ℝ) * r ^ 9 * u + (23040 : ℝ) * r ^ 9 + (-400 : ℝ) * r ^ 8 * u ^ 6 + (15680 : ℝ) * r ^ 8 * u ^ 5 + (-210240 : ℝ) * r ^ 8 * u ^ 4 + (1190400 : ℝ) * r ^ 8 * u ^ 3 + (-2832000 : ℝ) * r ^ 8 * u ^ 2 + (2419200 : ℝ) * r ^ 8 * u + (-460800 : ℝ) * r ^ 8 + (1840 : ℝ) * r ^ 7 * u ^ 6 + (-82240 : ℝ) * r ^ 7 * u ^ 5 + (1219424 : ℝ) * r ^ 7 * u ^ 4 + (-7486464 : ℝ) * r ^ 7 * u ^ 3 + (19128000 : ℝ) * r ^ 7 * u ^ 2 + (-17683200 : ℝ) * r ^ 7 * u + (3888000 : ℝ) * r ^ 7 + (-3800 : ℝ) * r ^ 6 * u ^ 6 + (210400 : ℝ) * r ^ 6 * u ^ 5 + (-3618400 : ℝ) * r ^ 6 * u ^ 4 + (24819456 : ℝ) * r ^ 6 * u ^ 3 + (-69517536 : ℝ) * r ^ 6 * u ^ 2 + (70704000 : ℝ) * r ^ 6 * u + (-18144000 : ℝ) * r ^ 6 + (3378 : ℝ) * r ^ 5 * u ^ 6 + (-273608 : ℝ) * r ^ 5 * u ^ 5 + (5897380 : ℝ) * r ^ 5 * u ^ 4 + (-47186880 : ℝ) * r ^ 5 * u ^ 3 + (148853280 : ℝ) * r ^ 5 * u ^ 2 + (-169937280 : ℝ) * r ^ 5 * u + (51563520 : ℝ) * r ^ 5 + (-945 : ℝ) * r ^ 4 * u ^ 6 + (169140 : ℝ) * r ^ 4 * u ^ 5 + (-5250260 : ℝ) * r ^ 4 * u ^ 4 + (52348320 : ℝ) * r ^ 4 * u ^ 3 + (-192959520 : ℝ) * r ^ 4 * u ^ 2 + (253526400 : ℝ) * r ^ 4 * u + (-92448000 : ℝ) * r ^ 4 + (-37800 : ℝ) * r ^ 3 * u ^ 5 + (2349696 : ℝ) * r ^ 3 * u ^ 4 + (-32823456 : ℝ) * r ^ 3 * u ^ 3 + (149340000 : ℝ) * r ^ 3 * u ^ 2 + (-233251200 : ℝ) * r ^ 3 * u + (104400000 : ℝ) * r ^ 3 + (-408240 : ℝ) * r ^ 2 * u ^ 4 + (10548864 : ℝ) * r ^ 2 * u ^ 3 + (-65127744 : ℝ) * r ^ 2 * u ^ 2 + (126432000 : ℝ) * r ^ 2 * u + (-71424000 : ℝ) * r ^ 2 + (-1330560 : ℝ) * r * u ^ 3 + (14014080 : ℝ) * r * u ^ 2 + (-36218880 : ℝ) * r * u + (26749440 : ℝ) * r + (-1036800 : ℝ) * u ^ 2 + (4147200 : ℝ) * u + (-4147200 : ℝ)) / ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) := recPoly_eval_6 n (by omega) x
  have hprev0 : (((recPoly n 5).eval x : ℚ) : ℝ) = ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) / ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) := recPoly_eval_5 n (by omega) x
  have hx_eq : ((x : ℚ) : ℝ) = r * u / 2 := by
    have hr0 : r ≠ 0 := by linarith
    dsimp only [u]; field_simp [hr0]
  have hga : ((recGamma n 6 : ℚ) : ℝ) = -((r - 6) * (7 : ℝ) * (2 * r - 6 + 1)) / ((2 : ℝ) * (2 * (r - 6) + 1)) := by
    rw [recGamma_cast n 6 (by omega)]; dsimp only [r]; push_cast; ring
  have hbe : ((recBeta n 6 : ℚ) : ℝ) = (r * (r + 2) - (r - 6) * (r - 6 + 1)) / 2 := by
    rw [recBeta_cast n 6 (by omega)]; dsimp only [r]; push_cast; ring
  have hal : ((recAlpha n 6 : ℚ) : ℝ) = -((r - 6 + 1) * (6 : ℝ) * (2 * r - 6 + 2)) / ((2 : ℝ) * (2 * (r - 6) + 1)) := by
    rw [recAlpha_cast n 6 (by omega)]; dsimp only [r]; push_cast; ring
  have hdg_ne : ((2 : ℝ) * (2 * (r - 6) + 1)) ≠ 0 := by linarith
  have hgam_ne : ((recGamma n 6 : ℚ) : ℝ) ≠ 0 := by
    rw [hga]
    have h1 : r - 6 ≠ 0 := by linarith
    have h2 : (7 : ℝ) ≠ 0 := by norm_num
    have h3 : 2 * r - 6 + 1 ≠ 0 := by linarith
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) hdg_ne
  have hL_ne : ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 6 := by linarith
    have : (0 : ℝ) < r - 5 := by linarith
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hd_ne : ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (r - 2) ^ 2 * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 6 := by linarith
    have : (0 : ℝ) < r - 5 := by linarith
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hgam_ne
  apply mul_right_cancel₀ (mul_ne_zero hdg_ne hL_ne)
  rw [hstep, hprev1, hprev0, hga, hbe, hal, hx_eq]
  have hL_m : ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (r - 2) ^ 2 * (r - 1) ^ 2) * ((4 : ℝ) * r ^ 2 + (-8 : ℝ) * r + (3 : ℝ)) := by ring
  have hd1_ne : ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 5 := by linarith
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_1 : ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) * ((7 : ℝ) * r + (-42 : ℝ)) := by ring
  have hd0_ne : ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < r - 4 := by linarith
    have : (0 : ℝ) < r - 3 := by linarith
    have : (0 : ℝ) < r - 2 := by linarith
    have : (0 : ℝ) < 2 * r - 3 := by linarith
    have : (0 : ℝ) < 2 * r - 1 := by linarith
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hL_0 : ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) = ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) * ((84 : ℝ) * r ^ 3 + (-1092 : ℝ) * r ^ 2 + (4368 : ℝ) * r + (-5040 : ℝ)) := by ring
  have hRHS := clear_div_div (-((r - 6) * (7 : ℝ) * (2 * r - 6 + 1))) ((2 : ℝ) * (2 * (r - 6) + 1)) ((-8 : ℝ) * r ^ 8 * u ^ 7 + (392 : ℝ) * r ^ 8 * u ^ 6 + (-7056 : ℝ) * r ^ 8 * u ^ 5 + (58800 : ℝ) * r ^ 8 * u ^ 4 + (-235200 : ℝ) * r ^ 8 * u ^ 3 + (423360 : ℝ) * r ^ 8 * u ^ 2 + (-282240 : ℝ) * r ^ 8 * u + (40320 : ℝ) * r ^ 8 + (108 : ℝ) * r ^ 7 * u ^ 7 + (-5852 : ℝ) * r ^ 7 * u ^ 6 + (114464 : ℝ) * r ^ 7 * u ^ 5 + (-1023120 : ℝ) * r ^ 7 * u ^ 4 + (4351200 : ℝ) * r ^ 7 * u ^ 3 + (-8302560 : ℝ) * r ^ 7 * u ^ 2 + (5927040 : ℝ) * r ^ 7 * u + (-967680 : ℝ) * r ^ 7 + (-478 : ℝ) * r ^ 6 * u ^ 7 + (30982 : ℝ) * r ^ 6 * u ^ 6 + (-692636 : ℝ) * r ^ 6 * u ^ 5 + (6873524 : ℝ) * r ^ 6 * u ^ 4 + (-31860192 : ℝ) * r ^ 6 * u ^ 3 + (65691360 : ℝ) * r ^ 6 * u ^ 2 + (-51085440 : ℝ) * r ^ 6 * u + (9676800 : ℝ) * r ^ 6 + (693 : ℝ) * r ^ 5 * u ^ 7 + (-67417 : ℝ) * r ^ 5 * u ^ 6 + (1918168 : ℝ) * r ^ 5 * u ^ 5 + (-22475388 : ℝ) * r ^ 5 * u ^ 4 + (118098624 : ℝ) * r ^ 5 * u ^ 3 + (-270559968 : ℝ) * r ^ 5 * u ^ 2 + (234541440 : ℝ) * r ^ 5 * u + (-52496640 : ℝ) * r ^ 5 + (48510 : ℝ) * r ^ 4 * u ^ 6 + (-2371936 : ℝ) * r ^ 4 * u ^ 5 + (37051288 : ℝ) * r ^ 4 * u ^ 4 + (-235517376 : ℝ) * r ^ 4 * u ^ 3 + (624611232 : ℝ) * r ^ 4 * u ^ 2 + (-622621440 : ℝ) * r ^ 4 * u + (168497280 : ℝ) * r ^ 4 + (1030176 : ℝ) * r ^ 3 * u ^ 5 + (-28678128 : ℝ) * r ^ 3 * u ^ 4 + (247674240 : ℝ) * r ^ 3 * u ^ 3 + (-809589120 : ℝ) * r ^ 3 * u ^ 2 + (968647680 : ℝ) * r ^ 3 * u + (-326833920 : ℝ) * r ^ 3 + (7941024 : ℝ) * r ^ 2 * u ^ 4 + (-123215616 : ℝ) * r ^ 2 * u ^ 3 + (554282496 : ℝ) * r ^ 2 * u ^ 2 + (-848655360 : ℝ) * r ^ 2 * u + (373363200 : ℝ) * r ^ 2 + (21047040 : ℝ) * r * u ^ 3 + (-169862400 : ℝ) * r * u ^ 2 + (371589120 : ℝ) * r * u + (-229340160 : ℝ) * r + (14515200 : ℝ) * u ^ 2 + (-58060800 : ℝ) * u + (58060800 : ℝ)) ((40320 : ℝ) * (r - 6) * (r - 5) * (r - 4) * (r - 3) * (r - 2) ^ 2 * (r - 1) ^ 2) ((4 : ℝ) * r ^ 2 + (-8 : ℝ) * r + (3 : ℝ)) hdg_ne hd_ne
  rw [← hL_m] at hRHS
  have hLHS1 := clear_half_div (r * u) (r * (r + 2) - (r - 6) * (r - 6 + 1)) ((32 : ℝ) * r ^ 9 * u ^ 6 + (-1152 : ℝ) * r ^ 9 * u ^ 5 + (14400 : ℝ) * r ^ 9 * u ^ 4 + (-76800 : ℝ) * r ^ 9 * u ^ 3 + (172800 : ℝ) * r ^ 9 * u ^ 2 + (-138240 : ℝ) * r ^ 9 * u + (23040 : ℝ) * r ^ 9 + (-400 : ℝ) * r ^ 8 * u ^ 6 + (15680 : ℝ) * r ^ 8 * u ^ 5 + (-210240 : ℝ) * r ^ 8 * u ^ 4 + (1190400 : ℝ) * r ^ 8 * u ^ 3 + (-2832000 : ℝ) * r ^ 8 * u ^ 2 + (2419200 : ℝ) * r ^ 8 * u + (-460800 : ℝ) * r ^ 8 + (1840 : ℝ) * r ^ 7 * u ^ 6 + (-82240 : ℝ) * r ^ 7 * u ^ 5 + (1219424 : ℝ) * r ^ 7 * u ^ 4 + (-7486464 : ℝ) * r ^ 7 * u ^ 3 + (19128000 : ℝ) * r ^ 7 * u ^ 2 + (-17683200 : ℝ) * r ^ 7 * u + (3888000 : ℝ) * r ^ 7 + (-3800 : ℝ) * r ^ 6 * u ^ 6 + (210400 : ℝ) * r ^ 6 * u ^ 5 + (-3618400 : ℝ) * r ^ 6 * u ^ 4 + (24819456 : ℝ) * r ^ 6 * u ^ 3 + (-69517536 : ℝ) * r ^ 6 * u ^ 2 + (70704000 : ℝ) * r ^ 6 * u + (-18144000 : ℝ) * r ^ 6 + (3378 : ℝ) * r ^ 5 * u ^ 6 + (-273608 : ℝ) * r ^ 5 * u ^ 5 + (5897380 : ℝ) * r ^ 5 * u ^ 4 + (-47186880 : ℝ) * r ^ 5 * u ^ 3 + (148853280 : ℝ) * r ^ 5 * u ^ 2 + (-169937280 : ℝ) * r ^ 5 * u + (51563520 : ℝ) * r ^ 5 + (-945 : ℝ) * r ^ 4 * u ^ 6 + (169140 : ℝ) * r ^ 4 * u ^ 5 + (-5250260 : ℝ) * r ^ 4 * u ^ 4 + (52348320 : ℝ) * r ^ 4 * u ^ 3 + (-192959520 : ℝ) * r ^ 4 * u ^ 2 + (253526400 : ℝ) * r ^ 4 * u + (-92448000 : ℝ) * r ^ 4 + (-37800 : ℝ) * r ^ 3 * u ^ 5 + (2349696 : ℝ) * r ^ 3 * u ^ 4 + (-32823456 : ℝ) * r ^ 3 * u ^ 3 + (149340000 : ℝ) * r ^ 3 * u ^ 2 + (-233251200 : ℝ) * r ^ 3 * u + (104400000 : ℝ) * r ^ 3 + (-408240 : ℝ) * r ^ 2 * u ^ 4 + (10548864 : ℝ) * r ^ 2 * u ^ 3 + (-65127744 : ℝ) * r ^ 2 * u ^ 2 + (126432000 : ℝ) * r ^ 2 * u + (-71424000 : ℝ) * r ^ 2 + (-1330560 : ℝ) * r * u ^ 3 + (14014080 : ℝ) * r * u ^ 2 + (-36218880 : ℝ) * r * u + (26749440 : ℝ) * r + (-1036800 : ℝ) * u ^ 2 + (4147200 : ℝ) * u + (-4147200 : ℝ)) ((5760 : ℝ) * (r - 5) * (r - 4) * (r - 3) * (2 * r - 3) * (2 * r - 1) * (r - 2) ^ 2 * (r - 1) ^ 2) (2 * (r - 6) + 1) ((7 : ℝ) * r + (-42 : ℝ)) hd1_ne
  rw [← hL_1] at hLHS1
  have hLHS0 := clear_div_div (-((r - 6 + 1) * (6 : ℝ) * (2 * r - 6 + 2))) ((2 : ℝ) * (2 * (r - 6) + 1)) ((-16 : ℝ) * r ^ 7 * u ^ 5 + (400 : ℝ) * r ^ 7 * u ^ 4 + (-3200 : ℝ) * r ^ 7 * u ^ 3 + (9600 : ℝ) * r ^ 7 * u ^ 2 + (-9600 : ℝ) * r ^ 7 * u + (1920 : ℝ) * r ^ 7 + (128 : ℝ) * r ^ 6 * u ^ 5 + (-3520 : ℝ) * r ^ 6 * u ^ 4 + (30400 : ℝ) * r ^ 6 * u ^ 3 + (-97600 : ℝ) * r ^ 6 * u ^ 2 + (105600 : ℝ) * r ^ 6 * u + (-24960 : ℝ) * r ^ 6 + (-344 : ℝ) * r ^ 5 * u ^ 5 + (11160 : ℝ) * r ^ 5 * u ^ 4 + (-108512 : ℝ) * r ^ 5 * u ^ 3 + (383200 : ℝ) * r ^ 5 * u ^ 2 + (-458400 : ℝ) * r ^ 5 * u + (130080 : ℝ) * r ^ 5 + (352 : ℝ) * r ^ 4 * u ^ 5 + (-15680 : ℝ) * r ^ 4 * u ^ 4 + (184496 : ℝ) * r ^ 4 * u ^ 3 + (-746288 : ℝ) * r ^ 4 * u ^ 2 + (1015200 : ℝ) * r ^ 4 * u + (-351840 : ℝ) * r ^ 4 + (-105 : ℝ) * r ^ 3 * u ^ 5 + (9665 : ℝ) * r ^ 3 * u ^ 4 + (-156608 : ℝ) * r ^ 3 * u ^ 3 + (769904 : ℝ) * r ^ 3 * u ^ 2 + (-1234080 : ℝ) * r ^ 3 * u + (533280 : ℝ) * r ^ 3 + (-2100 : ℝ) * r ^ 2 * u ^ 4 + (62664 : ℝ) * r ^ 2 * u ^ 3 + (-412992 : ℝ) * r ^ 2 * u ^ 2 + (817440 : ℝ) * r ^ 2 * u + (-452640 : ℝ) * r ^ 2 + (-9360 : ℝ) * r * u ^ 3 + (103536 : ℝ) * r * u ^ 2 + (-270720 : ℝ) * r * u + (198720 : ℝ) * r + (-8640 : ℝ) * u ^ 2 + (34560 : ℝ) * u + (-34560 : ℝ)) ((480 : ℝ) * (r - 4) * (r - 3) * (r - 2) * (2 * r - 3) * (2 * r - 1) * (r - 1) ^ 2) ((84 : ℝ) * r ^ 3 + (-1092 : ℝ) * r ^ 2 + (4368 : ℝ) * r + (-5040 : ℝ)) hdg_ne hd0_ne
  rw [← hL_0] at hLHS0
  rw [sub_mul, hLHS1, hLHS0, hRHS]
  ring

end PIQEC.Lower.GeneralT
