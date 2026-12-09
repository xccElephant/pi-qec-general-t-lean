import PIQEC.Lower.GeneralT.CodeK
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Finite-`n` Discrete Harmonic Oscillator Dual Bridge (All `n`, All `K ≥ 2`, All `d ≥ 2`)

Establishes the exact finite-`n` algebraic duality completely without constructing numerical
`F` or `M` matrices:
1. Defines the 3-term recurrence polynomials `recPoly n m : Polynomial ℚ` (`R_m^{(n)}(x)`)
   directly from `tridiagL n`.
2. Proves `evalAdjL_recPoly_spinProj_top`:
   `R_m^{(n)}(adjL n) (Π_n) = ((2n + 1) / (2(n - m) + 1)) • Π_{n - m}` for all `m ≤ n`,
   and therefore `SWAP * R_m^{(n)}(adjL n) (Π_n) = (-1)^m • R_m^{(n)}(adjL n) (Π_n)`.
3. Proves that `reshuffleOp (Π_n)` acts on each `adjCasimir n` eigenspace `E_l` as a
   strictly positive real scalar `lamTop n l > 0`.
4. Proves the master contradiction theorems `no_pi_code_of_harmonic_dual` and
   `no_pi_code_of_harmonic_dual_pos` for arbitrary `(n, K, d)` PI codes.
-/

namespace PIQEC.Lower.GeneralT

open Matrix Polynomial PIQEC PIQEC.Lower PIQEC.Lower.ThreeCopy

/-! ### Part 1: Polynomials in `adjL n` and the Exact 3-Term Recurrence `recPoly n m` -/

/-- Exact rational recurrence coefficients `(α_m, β_m, γ_m)` of `adjL n` on
`S_m := ((2n + 1) / (2(n - m) + 1)) • Π_{n - m}`. -/
def recAlpha (n m : ℕ) : ℚ :=
  -(((n - m + 1 : ℕ) : ℚ) * (m : ℚ) * ((2 * n - m + 2 : ℕ) : ℚ)) /
    (2 * ((2 * (n - m) + 1 : ℕ) : ℚ))

def recBeta (n m : ℕ) : ℚ :=
  (((n * (n + 2) : ℕ) : ℚ) - (((n - m) * (n - m + 1) : ℕ) : ℚ)) / 2

def recGamma (n m : ℕ) : ℚ :=
  -(((n - m : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((2 * n - m + 1 : ℕ) : ℚ)) /
    (2 * ((2 * (n - m) + 1 : ℕ) : ℚ))

/-- Consecutive pair `(R_m^{(n)}, R_{m+1}^{(n)})` defined by structural recursion on `m`. -/
noncomputable def recPolyPair (n : ℕ) : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (1, 1 - Polynomial.C (2 / (n : ℚ)) * Polynomial.X)
  | m + 1 =>
    let p := recPolyPair n m
    (p.2, Polynomial.C (1 / recGamma n (m + 1)) *
      ((Polynomial.X - Polynomial.C (recBeta n (m + 1))) * p.2 -
        Polynomial.C (recAlpha n (m + 1)) * p.1))

/-- Exact finite-`n` discrete harmonic oscillator eigenpolynomial `R_m^{(n)}(x) ∈ ℚ[x]`. -/
noncomputable def recPoly (n m : ℕ) : Polynomial ℚ :=
  (recPolyPair n m).1

lemma recPoly_zero (n : ℕ) : recPoly n 0 = 1 := rfl

lemma recPoly_one (n : ℕ) : recPoly n 1 = 1 - Polynomial.C (2 / (n : ℚ)) * Polynomial.X := rfl

lemma recPoly_succ_succ (n m : ℕ) :
    recPoly n (m + 2) =
      Polynomial.C (1 / recGamma n (m + 1)) *
        ((Polynomial.X - Polynomial.C (recBeta n (m + 1))) * recPoly n (m + 1) -
          Polynomial.C (recAlpha n (m + 1)) * recPoly n m) := by
  simp only [recPoly, recPolyPair]

/-- Evaluate a rational polynomial `p ∈ ℚ[x]` on the linear superoperator `adjL n` applied to `Ω`. -/
noncomputable def evalAdjL (n : ℕ) (p : Polynomial ℚ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  p.sum (fun k c => ((c : ℚ) : ℂ) • ((adjL n)^[k] Ω))

private lemma adjL_zero (n : ℕ) : adjL n 0 = 0 := by
  unfold adjL; simp

private lemma adjL_add' (n : ℕ) (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (Ω₁ + Ω₂) = adjL n Ω₁ + adjL n Ω₂ := by
  unfold adjL; simp only [smul_add, Matrix.mul_add, Matrix.add_mul]; abel

private lemma adjL_smul' (n : ℕ) (c : ℂ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (c • Ω) = c • adjL n Ω := by
  unfold adjL; simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c]

lemma evalAdjL_zero (n : ℕ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n 0 Ω = 0 := by
  unfold evalAdjL; simp

lemma evalAdjL_C (n : ℕ) (c : ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (Polynomial.C c) Ω = ((c : ℚ) : ℂ) • Ω := by
  unfold evalAdjL
  rw [Polynomial.sum_C_index (by simp)]
  simp

lemma evalAdjL_one (n : ℕ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n 1 Ω = Ω := by
  rw [← Polynomial.C_1, evalAdjL_C]; simp

lemma evalAdjL_add (n : ℕ) (p q : Polynomial ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (p + q) Ω = evalAdjL n p Ω + evalAdjL n q Ω := by
  unfold evalAdjL
  exact Polynomial.sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by rw [Rat.cast_add, add_smul])

lemma evalAdjL_neg (n : ℕ) (p : Polynomial ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (-p) Ω = -evalAdjL n p Ω := by
  have h := evalAdjL_add n p (-p) Ω
  rw [add_neg_cancel, evalAdjL_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma evalAdjL_sub (n : ℕ) (p q : Polynomial ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (p - q) Ω = evalAdjL n p Ω - evalAdjL n q Ω := by
  rw [sub_eq_add_neg, evalAdjL_add, evalAdjL_neg, ← sub_eq_add_neg]

private lemma evalAdjL_monomial (n k : ℕ) (a : ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (Polynomial.monomial k a) Ω = ((a : ℚ) : ℂ) • ((adjL n)^[k] Ω) := by
  unfold evalAdjL Polynomial.sum
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial k ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma evalAdjL_C_mul (n : ℕ) (c : ℚ) (p : Polynomial ℚ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (Polynomial.C c * p) Ω = ((c : ℚ) : ℂ) • evalAdjL n p Ω := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, evalAdjL_add, evalAdjL_add, ihp, ihq, smul_add]
  | monomial k a =>
    rw [Polynomial.C_mul_monomial, evalAdjL_monomial, evalAdjL_monomial, Rat.cast_mul, smul_smul]

lemma evalAdjL_X_mul (n : ℕ) (p : Polynomial ℚ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (Polynomial.X * p) Ω = adjL n (evalAdjL n p Ω) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, evalAdjL_add, evalAdjL_add, ihp, ihq, adjL_add']
  | monomial k a =>
    have hx : Polynomial.X * Polynomial.monomial k a = Polynomial.monomial (k + 1) a := by
      rw [Polynomial.X_mul_monomial, add_comm]
    rw [hx, evalAdjL_monomial, evalAdjL_monomial, adjL_smul', Function.iterate_succ_apply']

lemma evalAdjL_finset_sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    evalAdjL n (∑ i ∈ s, f i) Ω = ∑ i ∈ s, evalAdjL n (f i) Ω := by
  induction s using Finset.cons_induction with
  | empty => simp [evalAdjL_zero]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, evalAdjL_add, ih]

/-- **Core Operator Identity**: For every `m ≤ n`, applying `R_m^{(n)}(adjL n)` to the top spin
projector `Π_n` produces `((2n + 1) / (2(n - m) + 1)) • Π_{n - m}` identically. -/
theorem evalAdjL_recPoly_spinProj_top (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      evalAdjL n (recPoly n m) (spinProj n ⟨n, Nat.lt_succ_self n⟩) =
        ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - m) + 1 : ℕ) : ℚ) : ℚ) : ℂ) •
          spinProj n ⟨n - m, by omega⟩ := by
  have hadj_top : ∀ (hn : 1 ≤ n),
      adjL n (spinProj n ⟨n, Nat.lt_succ_self n⟩) =
        (((n : ℚ) / 2 : ℚ) : ℂ) • spinProj n ⟨n, Nat.lt_succ_self n⟩ +
        (-(((n : ℚ) * ((2 * n + 1 : ℕ) : ℚ)) / (2 * ((2 * (n - 1) + 1 : ℕ) : ℚ)) : ℚ) : ℂ) •
          spinProj n ⟨n - 1, by omega⟩ := by
    intro hn
    rw [adjL_spinProj]
    let b₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let b₁ : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hne : b₀ ≠ b₁ := fun h => by have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega
    have hterm : ∀ b : Fin (n + 1),
        ((tridiagL n b b₀ : ℚ) : ℂ) • spinProj n b =
          (if b = b₀ then (((n : ℚ) / 2 : ℚ) : ℂ) • spinProj n b else 0) +
          (if b = b₁ then
            (-(((n : ℚ) * ((2 * n + 1 : ℕ) : ℚ)) / (2 * ((2 * (n - 1) + 1 : ℕ) : ℚ)) : ℚ) : ℂ) •
              spinProj n b else 0) := by
      intro b
      by_cases hb0 : b = b₀
      · subst hb0
        rw [if_pos rfl, if_neg hne, add_zero]
        congr 1; unfold tridiagL; dsimp [b₀]; simp only [↓reduceIte]; push_cast; ring
      · rw [if_neg hb0, zero_add]
        by_cases hb1 : b = b₁
        · subst hb1
          rw [if_pos rfl]
          congr 1
          have h1 : b₀.1 ≠ b₁.1 := fun h => hne (Fin.ext h)
          have h2 : b₀.1 + 1 ≠ b₁.1 := by dsimp [b₀, b₁]; omega
          have h3 : b₀.1 = b₁.1 + 1 := by dsimp [b₀, b₁]; omega
          unfold tridiagL
          rw [if_neg h1, if_neg h2, if_pos h3]
          have hcast : ((b₁.1 : ℚ) + 1) = (n : ℚ) := by
            have : b₁.1 + 1 = n := by dsimp [b₁]; omega
            exact_mod_cast this
          have hcast2 : (2 * (b₁.1 : ℚ) + 1) = ((2 * (n - 1) + 1 : ℕ) : ℚ) := by
            dsimp [b₁]; push_cast; ring
          push_cast
          rw [show ((b₁.1 : ℂ) + 1) = (n : ℂ) by exact_mod_cast hcast]
          rw [show (2 * (b₁.1 : ℂ) + 1) = ((2 * (n - 1) + 1 : ℕ) : ℂ) by exact_mod_cast hcast2]
          ring
        · rw [if_neg hb1]
          have h1 : b₀.1 ≠ b.1 := fun h => hb0 (Fin.ext h.symm)
          have h2 : b₀.1 + 1 ≠ b.1 := by dsimp [b₀]; omega
          have h3 : b₀.1 ≠ b.1 + 1 := fun h => hb1 (Fin.ext (by dsimp [b₀, b₁] at h ⊢; omega))
          unfold tridiagL; rw [if_neg h1, if_neg h2, if_neg h3]; simp
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ b₀),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ b₁)]
  have hadj_mid : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n),
      adjL n (spinProj n ⟨n - m, by omega⟩) =
        (((((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - m + 1) + 1 : ℕ) : ℚ) *
            recAlpha n m : ℚ) : ℂ)) • spinProj n ⟨n - m + 1, by omega⟩ +
        ((recBeta n m : ℚ) : ℂ) • spinProj n ⟨n - m, by omega⟩ +
        (((((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - (m + 1)) + 1 : ℕ) : ℚ) *
            recGamma n m : ℚ) : ℂ)) • spinProj n ⟨n - (m + 1), by omega⟩ := by
    intro m hm1 hmn
    rw [adjL_spinProj]
    let a : Fin (n + 1) := ⟨n - m, by omega⟩
    let ap : Fin (n + 1) := ⟨n - m + 1, by omega⟩
    let am : Fin (n + 1) := ⟨n - (m + 1), by omega⟩
    have hne_ap_a : ap ≠ a := fun h => by have := congrArg Fin.val h; dsimp [ap, a] at this; omega
    have hne_ap_am : ap ≠ am := fun h => by have := congrArg Fin.val h; dsimp [ap, am] at this; omega
    have hne_a_am : a ≠ am := fun h => by have := congrArg Fin.val h; dsimp [a, am] at this; omega
    have hterm : ∀ b : Fin (n + 1),
        ((tridiagL n b a : ℚ) : ℂ) • spinProj n b =
          (if b = ap then
            (((((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - m + 1) + 1 : ℕ) : ℚ) *
              recAlpha n m : ℚ) : ℂ)) • spinProj n b else 0) +
          (if b = a then ((recBeta n m : ℚ) : ℂ) • spinProj n b else 0) +
          (if b = am then
            (((((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - (m + 1)) + 1 : ℕ) : ℚ) *
              recGamma n m : ℚ) : ℂ)) • spinProj n b else 0) := by
      intro b
      by_cases hbp : b = ap
      · subst hbp
        rw [if_pos rfl, if_neg hne_ap_a, if_neg hne_ap_am, add_zero, add_zero]
        congr 1
        have hq : tridiagL n ap a =
            ((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - m + 1) + 1 : ℕ) : ℚ) * recAlpha n m := by
          unfold tridiagL recAlpha
          have h1 : a.1 ≠ ap.1 := fun h => hne_ap_a (Fin.ext h.symm)
          have h2 : a.1 + 1 = ap.1 := by dsimp [a, ap]
          rw [if_neg h1, if_pos h2]
          have hd1 : ((2 * (n - m) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hd2 : ((2 * (n - m + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hsub1 : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
          have hsub2 : ((2 * n - m + 2 : ℕ) : ℚ) = 2 * (n : ℚ) - (m : ℚ) + 2 := by
            rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
          have hsub3 : ((n - m + 1 : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) + 1 := by
            rw [Nat.cast_add, hsub1]; push_cast; ring
          have hap : (ap.1 : ℚ) = (n : ℚ) - (m : ℚ) + 1 := by dsimp [ap]; exact hsub3
          have h2ap : (2 * (ap.1 : ℚ) + 1) = ((2 * (n - m + 1) + 1 : ℕ) : ℚ) := by
            dsimp [ap]; push_cast; ring
          rw [h2ap, hap, hsub2]
          field_simp [hd1, hd2]
          ring
        exact_mod_cast hq
      · rw [if_neg hbp, zero_add]
        by_cases hba : b = a
        · subst hba
          rw [if_pos rfl, if_neg hne_a_am, add_zero]
          congr 1
          have hq : tridiagL n a a = recBeta n m := by
            unfold tridiagL recBeta; simp [a]
          exact_mod_cast hq
        · rw [if_neg hba, zero_add]
          by_cases hbm : b = am
          · subst hbm
            rw [if_pos rfl]
            congr 1
            have hq : tridiagL n am a =
                ((2 * (n - m) + 1 : ℕ) : ℚ) / ((2 * (n - (m + 1)) + 1 : ℕ) : ℚ) * recGamma n m := by
              unfold tridiagL recGamma
              have h1 : a.1 ≠ am.1 := fun h => hne_a_am (Fin.ext h)
              have h2 : a.1 + 1 ≠ am.1 := by dsimp [a, am]; omega
              have h3 : a.1 = am.1 + 1 := by dsimp [a, am]; omega
              rw [if_neg h1, if_neg h2, if_pos h3]
              have hd1 : ((2 * (n - m) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
              have hd2 : ((2 * (n - (m + 1)) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
              have hsub1 : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
              have hsub2 : ((2 * n - m + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - (m : ℚ) + 1 := by
                rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
              have ham1 : (am.1 : ℚ) + 1 = (n : ℚ) - (m : ℚ) := by
                have : am.1 + 1 = n - m := by dsimp [am]; omega
                rw [← hsub1]; exact_mod_cast this
              have h2am : (2 * (am.1 : ℚ) + 1) = ((2 * (n - (m + 1)) + 1 : ℕ) : ℚ) := by
                dsimp [am]; push_cast; ring
              rw [h2am, ham1, hsub1, hsub2]
              have hmp1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
              rw [hmp1]
              field_simp [hd1, hd2]
              ring
            exact_mod_cast hq
          · rw [if_neg hbm]
            have h1 : a.1 ≠ b.1 := fun h => hba (Fin.ext h.symm)
            have h2 : a.1 + 1 ≠ b.1 := fun h => hbp (Fin.ext (by dsimp [a, ap] at h ⊢; omega))
            have h3 : a.1 ≠ b.1 + 1 := fun h => hbm (Fin.ext (by dsimp [a, am] at h ⊢; omega))
            unfold tridiagL; rw [if_neg h1, if_neg h2, if_neg h3]; simp
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ ap),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ a),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ am)]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    match m with
    | 0 =>
      rw [recPoly_zero, evalAdjL_one]
      have hne : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h1 : (((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - 0) + 1 : ℕ) : ℚ)) = 1 := by
        rw [Nat.sub_zero, div_self hne]
      rw [h1, Rat.cast_one, one_smul]
      rfl
    | 1 =>
      have hn1 : 1 ≤ n := hm
      rw [recPoly_one, evalAdjL_sub, evalAdjL_one, evalAdjL_C_mul, ← mul_one Polynomial.X,
        evalAdjL_X_mul, evalAdjL_one, hadj_top hn1, smul_add, smul_smul, smul_smul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd_ne : ((2 * (n - 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1 : ((((2 / (n : ℚ)) : ℚ) : ℂ)) * ((((n : ℚ) / 2 : ℚ) : ℂ)) = 1 := by
        push_cast; field_simp [hn_ne]
      have hc2 : -(((((2 / (n : ℚ)) : ℚ) : ℂ)) *
          ((-(((n : ℚ) * ((2 * n + 1 : ℕ) : ℚ)) / (2 * ((2 * (n - 1) + 1 : ℕ) : ℚ)) : ℚ) : ℂ))) =
          ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - 1) + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
        push_cast; field_simp [hn_ne, hd_ne]
      rw [hc1, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, hc2]
    | k + 2 =>
      have hk1 : k + 1 < n := by omega
      have ih0 := ih k (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      rw [recPoly_succ_succ, evalAdjL_C_mul, evalAdjL_sub, sub_mul, evalAdjL_sub,
        evalAdjL_X_mul, evalAdjL_C_mul, evalAdjL_C_mul, ih0, ih1, adjL_smul',
        hadj_mid (k + 1) (by omega) hk1]
      have hidx : (⟨n - (k + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      simp only [smul_add, smul_smul]
      have hgam_ne : (recGamma n (k + 1) : ℚ) ≠ 0 := by
        unfold recGamma
        have h1 : ((n - (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : ((2 * n - (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h4 : (2 * ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)) h4
      have hd1 : ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hnk : (2 * (n - (k + 1) + 1) + 1 : ℕ) = 2 * (n - k) + 1 := by omega
      have hc_ap :
          ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
            (((((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1) + 1) + 1 : ℕ) : ℚ) *
              recAlpha n (k + 1) : ℚ) : ℂ)) =
          ((recAlpha n (k + 1) : ℚ) : ℂ) *
            ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - k) + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
        have hq : (((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ)) *
            (((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1) + 1) + 1 : ℕ) : ℚ) *
              recAlpha n (k + 1)) =
            recAlpha n (k + 1) * (((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - k) + 1 : ℕ) : ℚ)) := by
          rw [hnk]; field_simp [hd1]
        exact_mod_cast hq
      have hc_a :
          ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
            ((recBeta n (k + 1) : ℚ) : ℂ) =
          ((recBeta n (k + 1) : ℚ) : ℂ) *
            ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) := mul_comm _ _
      have hc_am :
          (((1 / recGamma n (k + 1) : ℚ) : ℂ)) *
            (((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
              (((((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1 + 1)) + 1 : ℕ) : ℚ) *
                recGamma n (k + 1) : ℚ) : ℂ))) =
          ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 2)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
        have hq : (1 / recGamma n (k + 1)) *
            ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ)) *
              (((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1 + 1)) + 1 : ℕ) : ℚ) *
                recGamma n (k + 1))) =
            ((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 2)) + 1 : ℕ) : ℚ) := by
          field_simp [hgam_ne, hd1]
        exact_mod_cast hq
      rw [hc_ap, hc_a]
      have hcancel :
          ((((recAlpha n (k + 1) : ℚ) : ℂ) *
              ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - k) + 1 : ℕ) : ℚ) : ℚ) : ℂ)) •
              spinProj n ⟨n - k, by omega⟩ +
            (((recBeta n (k + 1) : ℚ) : ℂ) *
              ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ)) •
              spinProj n ⟨n - (k + 1), by omega⟩ +
            (((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
              (((((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1 + 1)) + 1 : ℕ) : ℚ) *
                recGamma n (k + 1) : ℚ) : ℂ))) •
              spinProj n ⟨n - (k + 1 + 1), by omega⟩) -
            (((recBeta n (k + 1) : ℚ) : ℂ) *
              ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ)) •
              spinProj n ⟨n - (k + 1), by omega⟩ -
            (((recAlpha n (k + 1) : ℚ) : ℂ) *
              ((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - k) + 1 : ℕ) : ℚ) : ℚ) : ℂ)) •
              spinProj n ⟨n - k, by omega⟩ =
          (((((2 * n + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
              (((((2 * (n - (k + 1)) + 1 : ℕ) : ℚ) / ((2 * (n - (k + 1 + 1)) + 1 : ℕ) : ℚ) *
                recGamma n (k + 1) : ℚ) : ℂ))) •
              spinProj n ⟨n - (k + 1 + 1), by omega⟩ := by abel
      rw [hcancel, smul_smul, hc_am]

/-- **SWAP Parity Corollary**: `SWAP * R_m^{(n)}(adjL n)(Π_n) = (-1)^m • R_m^{(n)}(adjL n)(Π_n)`
for every `m ≤ n`. -/
theorem swapMat_mul_evalAdjL_recPoly (n m : ℕ) (hm : m ≤ n) :
    swapMat (Fin (n + 1)) * evalAdjL n (recPoly n m) (spinProj n ⟨n, Nat.lt_succ_self n⟩) =
      ((-1 : ℂ) ^ m) • evalAdjL n (recPoly n m) (spinProj n ⟨n, Nat.lt_succ_self n⟩) := by
  rw [evalAdjL_recPoly_spinProj_top n m hm, mul_smul_comm, swapMat_mul_spinProj, smul_comm]
  congr 1
  have hsub : n - (n - m) = m := by omega
  rw [hsub]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hev : m % 2 = 0 := by omega
    rw [if_pos hev, hk, ← two_mul, pow_mul]; norm_num
  · have hodd : m % 2 ≠ 0 := by omega
    rw [if_neg hodd, hk, pow_add, pow_mul]; norm_num

/-! ### Part 2: `reshuffleOp (spinProj n ⟨n, _⟩)` Acts as a Strictly Positive Scalar `lamTop n l > 0` on `E_l` -/

private lemma reshuffleOp_left_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * reshuffleOp Ω X = reshuffleOp (kron 1 A * Ω) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hL : ∀ r s : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ((if r = x then (1 : ℂ) else 0) * A u y) * Ω (x, y) (s, v)) =
      ∑ k : Fin (n + 1), A u k * Ω (r, k) (s, v) := by
    intro r s
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1), ((if r = x then (1 : ℂ) else 0) * A u y) * Ω (x, y) (s, v)) =
        if x = r then ∑ y : Fin (n + 1), A u y * Ω (x, y) (s, v) else 0 := by
      intro x; by_cases hx : x = r
      · subst hx; simp
      · have hx' : r ≠ x := Ne.symm hx; simp [hx, hx']
    simp_rw [hin]; simp
  simp_rw [hL, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun k _ => by ring))

private lemma reshuffleOp_right_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp Ω X * A = reshuffleOp (Ω * kron 1 A) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hR : ∀ r s : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), Ω (r, u) (x, y) * ((if x = s then (1 : ℂ) else 0) * A y v)) =
      ∑ k : Fin (n + 1), Ω (r, u) (s, k) * A k v := by
    intro r s
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1), Ω (r, u) (x, y) * ((if x = s then (1 : ℂ) else 0) * A y v)) =
        if x = s then ∑ y : Fin (n + 1), Ω (r, u) (x, y) * A y v else 0 := by
      intro x; by_cases hx : x = s
      · subst hx; simp
      · simp [hx]
    simp_rw [hin]; simp
  simp_rw [hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun k _ => by ring))

private lemma reshuffleOp_X_left_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp Ω (A * X) = reshuffleOp (Ω * kron A 1) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hR : ∀ r k : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), Ω (r, u) (x, y) * (A x k * if y = v then 1 else 0)) =
      ∑ s : Fin (n + 1), Ω (r, u) (s, v) * A s k := by
    intro r k
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have : ∀ y : Fin (n + 1), Ω (r, u) (s, y) * (A s k * if y = v then 1 else 0) =
        if y = v then Ω (r, u) (s, y) * A s k else 0 := by
      intro y; by_cases hy : y = v <;> simp [hy]
    simp_rw [this]; simp
  simp_rw [hR, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun s _ => by ring))

private lemma reshuffleOp_X_right_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp Ω (X * A) = reshuffleOp (kron A 1 * Ω) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hL : ∀ k s : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), (A k x * if u = y then 1 else 0) * Ω (x, y) (s, v)) =
      ∑ r : Fin (n + 1), A k r * Ω (r, u) (s, v) := by
    intro k s
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have : ∀ y : Fin (n + 1), (A k r * if u = y then 1 else 0) * Ω (r, y) (s, v) =
        if y = u then A k r * Ω (r, y) (s, v) else 0 := by
      intro y; by_cases hy : y = u
      · subst hy; simp
      · have hy' : u ≠ y := Ne.symm hy; simp [hy, hy']
    simp_rw [this]; simp
  simp_rw [hL, Finset.mul_sum, Finset.sum_mul]
  calc ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ∑ k : Fin (n + 1), Ω (r, u) (s, v) * (X s k * A k r)
      = ∑ r : Fin (n + 1), ∑ k : Fin (n + 1), ∑ s : Fin (n + 1), Ω (r, u) (s, v) * (X s k * A k r) :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ k : Fin (n + 1), ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), Ω (r, u) (s, v) * (X s k * A k r) :=
          Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ s : Fin (n + 1), ∑ r : Fin (n + 1), A k r * Ω (r, u) (s, v) * X s k :=
          Finset.sum_congr rfl (fun k _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => by ring)))

private lemma reshuffleOp_comm_ad {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hcomm : (kron A 1 + kron 1 A) * Ω = Ω * (kron A 1 + kron 1 A))
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * reshuffleOp Ω X - reshuffleOp Ω X * A = reshuffleOp Ω (A * X - X * A) := by
  have hXsub : reshuffleOp Ω (A * X - X * A) = reshuffleOp Ω (A * X) - reshuffleOp Ω (X * A) := by
    ext u v; simp only [reshuffleOp, Matrix.sub_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  rw [reshuffleOp_left_mul, reshuffleOp_right_mul, hXsub, reshuffleOp_X_left_mul, reshuffleOp_X_right_mul]
  apply sub_eq_zero.mp
  rw [← reshuffleOp_sub, ← reshuffleOp_sub, ← reshuffleOp_sub]
  have h0 : kron 1 A * Ω - Ω * kron 1 A - (Ω * kron A 1 - kron A 1 * Ω) = 0 := by
    have h1 : (kron A 1 + kron 1 A) * Ω - Ω * (kron A 1 + kron 1 A) = 0 := sub_eq_zero.mpr hcomm
    simp only [Matrix.add_mul, Matrix.mul_add] at h1
    calc kron 1 A * Ω - Ω * kron 1 A - (Ω * kron A 1 - kron A 1 * Ω)
        = (kron A 1 * Ω + kron 1 A * Ω) - (Ω * kron A 1 + Ω * kron 1 A) := by abel
      _ = 0 := h1
  rw [h0]; ext u v; simp [reshuffleOp]

private lemma comm_spinProj_Sm (n : ℕ) (a : Fin (n + 1)) :
    Sm n * spinProj n a = spinProj n a * Sm n := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, spinProj_mulVec_ladderVec]
  have hstep : (Sm n).mulVec (ladderVec n c r.1) = ladderVec n c (r.1 + 1) := by
    unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
  by_cases hrc : r.1 + 1 < 2 * c.1 + 1
  · rw [hstep, spinProj_mulVec_ladderVec n a c ⟨r.1 + 1, hrc⟩]
    by_cases hca : c = a
    · subst hca; simp [hstep]
    · simp [hca]
  · -- Top of ladder: `r = 2 * c`, so `Sm * ladderVec = 0`!
    have hzero : ladderVec n c (r.1 + 1) = 0 := by
      have hinner : vecInner (ladderVec n c (r.1 + 1)) (ladderVec n c (r.1 + 1)) = 0 := by
        conv_lhs => rw [← hstep]
        rw [vecInner_mulVec, Sm_conjTranspose, hstep, Sp_mulVec_ladderVec_succ]
        have hr_eq : r.1 = 2 * c.1 := by omega
        rw [hr_eq]
        have hz : (2 * (c.1 : ℂ) - ((2 * c.1 : ℕ) : ℂ)) = 0 := by push_cast; ring
        rw [hz, mul_zero, zero_smul]; simp [vecInner]
      exact vecInner_self_eq_zero hinner
    rw [hstep, hzero, Matrix.mulVec_zero]
    by_cases hca : c = a
    · subst hca; simp [hstep, hzero]
    · simp [hca]

private lemma comm_spinProj_Sp (n : ℕ) (a : Fin (n + 1)) :
    Sp n * spinProj n a = spinProj n a * Sp n := by
  have h := congrArg Matrix.conjTranspose (comm_spinProj_Sm n a)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Sm_conjTranspose, spinProj_conjTranspose] at h
  exact h.symm

private lemma comm_spinProj_Sz (n : ℕ) (a : Fin (n + 1)) :
    Sz n * spinProj n a = spinProj n a * Sz n := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, spinProj_mulVec_ladderVec,
    Sz_mulVec_ladderVec, Matrix.mulVec_smul, spinProj_mulVec_ladderVec]
  by_cases hca : c = a <;> simp [hca, Sz_mulVec_ladderVec]

lemma reshuffleOp_spinProj_adZ (n : ℕ) (a : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adZ n (reshuffleOp (spinProj n a) X) = reshuffleOp (spinProj n a) (adZ n X) :=
  reshuffleOp_comm_ad (dickeJz n) (spinProj n a) (comm_spinProj_Sz n a) X

lemma reshuffleOp_spinProj_adP (n : ℕ) (a : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adP n (reshuffleOp (spinProj n a) X) = reshuffleOp (spinProj n a) (adP n X) :=
  reshuffleOp_comm_ad (dickeJp n) (spinProj n a) (comm_spinProj_Sp n a) X

lemma reshuffleOp_spinProj_adM (n : ℕ) (a : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adM n (reshuffleOp (spinProj n a) X) = reshuffleOp (spinProj n a) (adM n X) :=
  reshuffleOp_comm_ad (dickeJm n) (spinProj n a) (comm_spinProj_Sm n a) X

lemma reshuffleOp_spinProj_adjCasimir (n : ℕ) (a : Fin (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adjCasimir n (reshuffleOp (spinProj n a) X) = reshuffleOp (spinProj n a) (adjCasimir n X) := by
  rw [adjCasimir_eq_ad, adjCasimir_eq_ad, reshuffleOp_spinProj_adZ, reshuffleOp_spinProj_adZ,
    reshuffleOp_spinProj_adP, reshuffleOp_spinProj_adM, ← reshuffleOp_X_add, ← reshuffleOp_X_add]

private lemma ofReal_sum_c {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : ℂ) = ∑ a ∈ s, (f a : ℂ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.ofReal_add, ih]

/-- Every `dickeJp^k` has nonnegative real entries, and its `(0, k)` entry is strictly positive. -/
private lemma dickeJp_pow_nonneg_real (n : ℕ) :
    ∀ k : ℕ, ∀ u v : Fin (n + 1), ∃ r : ℝ, 0 ≤ r ∧ ((dickeJp n) ^ k) u v = (r : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro u v; by_cases h : u = v
    · exact ⟨1, by norm_num, by simp [h]⟩
    · exact ⟨0, le_refl 0, by simp [h]⟩
  | succ k ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    choose r hr hreq using fun j : Fin (n + 1) => ih u j
    refine ⟨∑ j : Fin (n + 1), r j * (if v.1 = j.1 + 1 then Real.sqrt (((n - j.1) * (j.1 + 1) : ℕ) : ℝ) else (0 : ℝ)),
      Finset.sum_nonneg (fun j _ => mul_nonneg (hr j) (by split_ifs <;> positivity)), ?_⟩
    rw [ofReal_sum_c]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hreq j]; unfold dickeJp; simp only [Matrix.of_apply, Complex.ofReal_mul]; split_ifs <;> simp

private lemma dickeJm_pow_eq_conjTranspose (n k : ℕ) :
    ((dickeJp n) ^ k)ᴴ = (dickeJm n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ', Matrix.conjTranspose_mul, ih, dickeJp_conjTranspose]

private lemma dickeJp_pow_pos_0k (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∃ c : ℝ, 0 < c ∧ ((dickeJp n) ^ k) ⟨0, Nat.zero_lt_succ n⟩ ⟨k, by omega⟩ = (c : ℂ) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, by norm_num, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hcpos, hck⟩ := ih (by omega)
    refine ⟨c * Real.sqrt (((n - k) * (k + 1) : ℕ) : ℝ),
      mul_pos hcpos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega) (by omega))), ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    let j₀ : Fin (n + 1) := ⟨k, by omega⟩
    have hcongr : ∀ j : Fin (n + 1),
        ((dickeJp n) ^ k) ⟨0, Nat.zero_lt_succ n⟩ j * dickeJp n j ⟨k + 1, by omega⟩ =
        if j = j₀ then (c : ℂ) * (Real.sqrt (((n - k) * (k + 1) : ℕ) : ℝ) : ℂ) else 0 := by
      intro j; by_cases hj : j = j₀
      · subst hj
        rw [if_pos rfl, hck]
        simp [j₀, dickeJp]
      · have hj' : k + 1 ≠ j.1 + 1 := fun h => hj (Fin.ext (by dsimp [j₀]; omega))
        simp only [hj, ↓reduceIte, dickeJp, Matrix.of_apply, hj', mul_zero]
    rw [Finset.sum_congr rfl (fun j _ => hcongr j), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; push_cast; rfl

/-- Every entry of `ladderVec n ⟨n, _⟩ r` is a nonnegative real number, and for `r ≤ n`,
its `(0, r)` and `(r, 0)` entries are strictly positive. -/
private lemma ladderVec_top_nonneg_real (n : ℕ) :
    ∀ r : ℕ, ∀ p : TwoCopyIdx n,
      ∃ c : ℝ, 0 ≤ c ∧ ladderVec n ⟨n, Nat.lt_succ_self n⟩ r p = (c : ℂ) := by
  intro r
  induction r with
  | zero =>
    intro ⟨u, v⟩
    unfold ladderVec hwVec
    simp only [pow_zero, Matrix.one_mulVec, Nat.sub_self]
    by_cases h : u.1 + v.1 = 0
    · have hu0 : u.1 = 0 := by omega
      rw [if_pos h, hu0, pow_zero, one_mul]
      exact ⟨Real.sqrt (((Nat.factorial (n + 0) * Nat.factorial (n - 0) : ℕ) : ℝ) /
          ((Nat.factorial 0 * Nat.factorial (0 - 0) : ℕ) : ℝ)), Real.sqrt_nonneg _, rfl⟩
    · rw [if_neg h]; exact ⟨0, le_refl 0, by simp⟩
  | succ r ih =>
    intro ⟨u, v⟩
    have hstep : ladderVec n ⟨n, Nat.lt_succ_self n⟩ (r + 1) =
        (Sm n).mulVec (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep]
    simp only [Matrix.mulVec, dotProduct, Sm, Matrix.add_apply, kron, dickeJm, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    choose c hc hceq using fun p : TwoCopyIdx n => ih p
    refine ⟨∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u.1 = x.1 + 1 then Real.sqrt (((n - x.1) * (x.1 + 1) : ℕ) : ℝ) else (0 : ℝ)) *
          (if v = y then (1 : ℝ) else 0) +
         (if u = x then (1 : ℝ) else 0) *
          (if v.1 = y.1 + 1 then Real.sqrt (((n - y.1) * (y.1 + 1) : ℕ) : ℝ) else (0 : ℝ))) * c (x, y),
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => mul_nonneg (add_nonneg
        (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> norm_num))
        (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> positivity))) (hc (x, y)))), ?_⟩
    rw [ofReal_sum_c]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ofReal_sum_c]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hceq (x, y), Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp

private lemma ladderVec_top_pos_corners (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n),
      (∃ c₁ : ℝ, 0 < c₁ ∧ ladderVec n ⟨n, Nat.lt_succ_self n⟩ r (⟨0, Nat.zero_lt_succ n⟩, ⟨r, by omega⟩) = (c₁ : ℂ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ladderVec n ⟨n, Nat.lt_succ_self n⟩ r (⟨r, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) = (c₂ : ℂ)) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h0 : ∃ c : ℝ, 0 < c ∧
        ladderVec n ⟨n, Nat.lt_succ_self n⟩ 0 (⟨0, Nat.zero_lt_succ n⟩, ⟨0, Nat.zero_lt_succ n⟩) = (c : ℂ) := by
      unfold ladderVec hwVec
      simp only [pow_zero, Matrix.one_mulVec, Nat.sub_self, zero_add, ↓reduceIte, pow_zero, one_mul,
        add_zero, Nat.sub_zero]
      refine ⟨Real.sqrt (((Nat.factorial n * Nat.factorial n : ℕ) : ℝ) /
          ((Nat.factorial 0 * Nat.factorial 0 : ℕ) : ℝ)),
        Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n))
          (by norm_num)), rfl⟩
    exact ⟨h0, h0⟩
  | succ r ih =>
    intro hr
    obtain ⟨⟨c₁, hc₁_pos, hc₁⟩, ⟨c₂, hc₂_pos, hc₂⟩⟩ := ih (by omega)
    have hstep : ladderVec n ⟨n, Nat.lt_succ_self n⟩ (r + 1) =
        (Sm n).mulVec (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hnn := ladderVec_top_nonneg_real n r
    choose w hw hweq using hnn
    -- Helper: extract nonnegative real sum for `(Sm n).mulVec` and lower-bound by a single term.
    have hge_term : ∀ (u v x₀ y₀ : Fin (n + 1)),
        ∃ (tot : ℝ),
          ladderVec n ⟨n, Nat.lt_succ_self n⟩ (r + 1) (u, v) = (tot : ℂ) ∧
          ((if u.1 = x₀.1 + 1 then Real.sqrt (((n - x₀.1) * (x₀.1 + 1) : ℕ) : ℝ) else 0) *
            (if v = y₀ then 1 else 0) +
           (if u = x₀ then 1 else 0) *
            (if v.1 = y₀.1 + 1 then Real.sqrt (((n - y₀.1) * (y₀.1 + 1) : ℕ) : ℝ) else 0)) * w (x₀, y₀) ≤ tot := by
      intro u v x₀ y₀
      let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun x y =>
        ((if u.1 = x.1 + 1 then Real.sqrt (((n - x.1) * (x.1 + 1) : ℕ) : ℝ) else (0 : ℝ)) *
          (if v = y then (1 : ℝ) else 0) +
         (if u = x then (1 : ℝ) else 0) *
          (if v.1 = y.1 + 1 then Real.sqrt (((n - y.1) * (y.1 + 1) : ℕ) : ℝ) else (0 : ℝ))) * w (x, y)
      have hf_nn : ∀ x y, 0 ≤ f x y := fun x y => mul_nonneg (add_nonneg
        (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> norm_num))
        (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> positivity))) (hw (x, y))
      refine ⟨∑ x : Fin (n + 1), ∑ y : Fin (n + 1), f x y, ?_, ?_⟩
      · rw [hstep]
        simp only [Matrix.mulVec, dotProduct, Sm, Matrix.add_apply, kron, dickeJm, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [ofReal_sum_c]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [ofReal_sum_c]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        dsimp only [f]; rw [hweq (x, y), Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
        congr 1; congr 1
        · split_ifs <;> simp
        · split_ifs <;> simp
      · calc f x₀ y₀ ≤ ∑ y : Fin (n + 1), f x₀ y :=
              Finset.single_le_sum (fun y _ => hf_nn x₀ y) (Finset.mem_univ y₀)
          _ ≤ ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), f x y :=
              Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => hf_nn x y)) (Finset.mem_univ x₀)
    constructor
    · obtain ⟨tot, htot_eq, htot_ge⟩ :=
        hge_term ⟨0, Nat.zero_lt_succ n⟩ ⟨r + 1, by omega⟩ ⟨0, Nat.zero_lt_succ n⟩ ⟨r, by omega⟩
      have hw_eq : w (⟨0, Nat.zero_lt_succ n⟩, ⟨r, by omega⟩) = c₁ := by
        exact_mod_cast (hweq (⟨0, Nat.zero_lt_succ n⟩, ⟨r, by omega⟩)).symm.trans hc₁
      rw [hw_eq] at htot_ge
      simp only [↓reduceIte, one_mul, Nat.zero_ne_one, zero_mul, zero_add] at htot_ge
      have hpos : 0 < Real.sqrt (((n - r) * (r + 1) : ℕ) : ℝ) * c₁ :=
        mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega) (by omega))) hc₁_pos
      exact ⟨tot, lt_of_lt_of_le hpos htot_ge, htot_eq⟩
    · obtain ⟨tot, htot_eq, htot_ge⟩ :=
        hge_term ⟨r + 1, by omega⟩ ⟨0, Nat.zero_lt_succ n⟩ ⟨r, by omega⟩ ⟨0, Nat.zero_lt_succ n⟩
      have hw_eq : w (⟨r, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) = c₂ := by
        exact_mod_cast (hweq (⟨r, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩)).symm.trans hc₂
      rw [hw_eq] at htot_ge
      simp only [↓reduceIte, mul_one, Nat.zero_ne_add_one, mul_zero, add_zero] at htot_ge
      have hpos : 0 < Real.sqrt (((n - r) * (r + 1) : ℕ) : ℝ) * c₂ :=
        mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega) (by omega))) hc₂_pos
      exact ⟨tot, lt_of_lt_of_le hpos htot_ge, htot_eq⟩

/-- **Trace-in-Ladder-Basis Formula for `spinProj n a`**:
`Tr(M * Π_a) = ∑_{r : Fin (2a + 1)} ⟨w_r, M w_r⟩ / ⟨w_r, w_r⟩`. -/
private lemma trace_mul_spinProj_eq_sum_ladder (n : ℕ) (a : Fin (n + 1))
    (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    Matrix.trace (M * spinProj n a) =
      ∑ r : Fin (2 * a.1 + 1),
        vecInner (ladderVec n a r.1) (M.mulVec (ladderVec n a r.1)) /
          vecInner (ladderVec n a r.1) (ladderVec n a r.1) := by
  have hproj_eq : spinProj n a =
      ∑ r : Fin (2 * a.1 + 1),
        (1 / vecInner (ladderVec n a r.1) (ladderVec n a r.1)) •
          Matrix.of (fun p q : TwoCopyIdx n => ladderVec n a r.1 p * star (ladderVec n a r.1 q)) := by
    refine eq_of_mulVec_ladderVec _ _ (fun c r' => ?_)
    rw [spinProj_mulVec_ladderVec]
    have hsum_mv : (∑ r : Fin (2 * a.1 + 1),
        (1 / vecInner (ladderVec n a r.1) (ladderVec n a r.1)) •
          Matrix.of (fun p q : TwoCopyIdx n => ladderVec n a r.1 p * star (ladderVec n a r.1 q))).mulVec
          (ladderVec n c r'.1) =
        ∑ r : Fin (2 * a.1 + 1),
          ((vecInner (ladderVec n a r.1) (ladderVec n c r'.1)) /
            vecInner (ladderVec n a r.1) (ladderVec n a r.1)) • ladderVec n a r.1 := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      unfold vecInner
      rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [hsum_mv]
    by_cases hca : c = a
    · subst hca
      rw [if_pos rfl, Finset.sum_eq_single r']
      · have hne0 : vecInner (ladderVec n c r'.1) (ladderVec n c r'.1) ≠ 0 :=
          fun hz => ladderVec_ne_zero n c r'.1 (by omega) (vecInner_self_eq_zero hz)
        rw [div_self hne0, one_smul]
      · intro r _ hne
        have hne_idx : (⟨c, r⟩ : LadderIdx n) ≠ ⟨c, r'⟩ := by intro he; cases he; exact hne rfl
        rw [ladderVec_orthogonal n ⟨c, r⟩ ⟨c, r'⟩ hne_idx, zero_div, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ r')).elim
    · rw [if_neg hca]
      refine (Finset.sum_eq_zero (fun r _ => ?_)).symm
      have hne_idx : (⟨a, r⟩ : LadderIdx n) ≠ ⟨c, r'⟩ := by intro he; cases he; exact hca rfl
      rw [ladderVec_orthogonal n ⟨a, r⟩ ⟨c, r'⟩ hne_idx, zero_div, zero_smul]
  rw [hproj_eq, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, one_div, inv_mul_eq_div]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, vecInner, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

/-- **Strictly Positive Scalar Action of `reshuffleOp (spinProj n ⟨n, _⟩)` on Every `E_l`**:
There exists `lamTop : Fin (n + 1) → ℝ` with `∀ l, 0 < lamTop l` such that for every `l` and
every `X` in the `l(l + 1)`-eigenspace of `adjCasimir n`,
`reshuffleOp (spinProj n ⟨n, _⟩) X = (lamTop l : ℂ) • X`. -/
theorem exists_pos_eigenval_reshuffleOp_top (n : ℕ) :
    ∃ lamTop : Fin (n + 1) → ℝ,
      (∀ l : Fin (n + 1), 0 < lamTop l) ∧
      ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X →
        reshuffleOp (spinProj n ⟨n, Nat.lt_succ_self n⟩) X = (lamTop l : ℂ) • X := by
  let Ptop := spinProj n ⟨n, Nat.lt_succ_self n⟩
  have hsingle : ∀ l : Fin (n + 1),
      ∃ lam : ℝ, 0 < lam ∧
        ∀ r : ℕ, reshuffleOp Ptop (tBasis n l r) = (lam : ℂ) • tBasis n l r := by
    intro l
    let JpL := (dickeJp n) ^ l.1
    let Y := reshuffleOp Ptop JpL
    have hY_eig : adjCasimir n Y = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • Y := by
      dsimp only [Y, Ptop, JpL]
      rw [reshuffleOp_spinProj_adjCasimir]
      have h0 : adjCasimir n ((dickeJp n) ^ l.1) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • (dickeJp n) ^ l.1 := by
        simpa [tBasis] using adjCasimir_tBasis n l 0
      rw [h0]
      ext u v; simp only [reshuffleOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have hY_adZ : adZ n Y = (l.1 : ℂ) • Y := by
      dsimp only [Y, Ptop, JpL]
      rw [reshuffleOp_spinProj_adZ, adZ_dickeJp_pow]
      ext u v; simp only [reshuffleOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    obtain ⟨c, hc⟩ := mem_span_tBasis_of_adjCasimir_eig hY_eig
    have hc_other : ∀ r : Fin (2 * l.1 + 1), r.1 ≠ 0 → c r = 0 := by
      intro r hr
      have hadz_sum : adZ n (∑ j : Fin (2 * l.1 + 1), c j • tBasis n l j.1) =
          ∑ j : Fin (2 * l.1 + 1), (c j * ((l.1 : ℂ) - (j.1 : ℂ))) • tBasis n l j.1 := by
        have hlin : ∀ (s : Finset (Fin (2 * l.1 + 1))),
            adZ n (∑ j ∈ s, c j • tBasis n l j.1) = ∑ j ∈ s, adZ n (c j • tBasis n l j.1) := by
          intro s; induction s using Finset.cons_induction with
          | empty => unfold adZ; simp
          | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, adZ_add, ih]
        rw [hlin]; refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [adZ_smul, adZ_tBasis, smul_smul, mul_comm]
      have hdiff : (∑ j : Fin (2 * l.1 + 1), (c j * (j.1 : ℂ)) • tBasis n l j.1) = 0 := by
        have h1 : (l.1 : ℂ) • (∑ j : Fin (2 * l.1 + 1), c j • tBasis n l j.1) =
            ∑ j : Fin (2 * l.1 + 1), (c j * ((l.1 : ℂ) - (j.1 : ℂ))) • tBasis n l j.1 := by
          rw [← hc, ← hY_adZ, hc, hadz_sum]
        rw [Finset.smul_sum] at h1
        have h2 : (∑ j : Fin (2 * l.1 + 1), (l.1 : ℂ) • (c j • tBasis n l j.1)) -
            (∑ j : Fin (2 * l.1 + 1), (c j * ((l.1 : ℂ) - (j.1 : ℂ))) • tBasis n l j.1) = 0 :=
          sub_eq_zero.mpr h1
        rw [← Finset.sum_sub_distrib] at h2
        rw [← h2]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [smul_smul, ← sub_smul]; congr 1; ring
      have hcoeff0 : c r * (r.1 : ℂ) = 0 := by
        have hli := Fintype.linearIndependent_iff.mp (tBasis_linearIndependent n)
        let g : LadderIdx n → ℂ := fun idx =>
          if h : idx.1 = l then c ⟨idx.2.1, by rw [← h]; exact idx.2.2⟩ * (idx.2.1 : ℂ) else 0
        have hg : (∑ idx : LadderIdx n, g idx • tBasis n idx.1 idx.2.1) = 0 := by
          rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single l]
          · simpa [g] using hdiff
          · intro l' _ hne; exact Finset.sum_eq_zero (fun j _ => by simp [g, hne])
          · intro hm; exact (hm (Finset.mem_univ l)).elim
        simpa [g] using hli g hg ⟨l, r⟩
      exact (mul_eq_zero.mp hcoeff0).resolve_right (Nat.cast_ne_zero.mpr hr)
    let c0 : ℂ := c ⟨0, by omega⟩
    have hY_eq : Y = c0 • JpL := by
      rw [hc, Finset.sum_eq_single ⟨0, by omega⟩]
      · rfl
      · intro r _ hne
        have hr : r.1 ≠ 0 := fun h => hne (Fin.ext h)
        rw [hc_other r hr, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    -- Now prove `c0` is a strictly positive real number via `hsInner JpL Y = Tr(kron JpL JmL * Π_n)`!
    have htr_eq : c0 * hsInner JpL JpL = Matrix.trace (kron JpL JpLᴴ * Ptop) := by
      have h1 : hsInner JpL Y = c0 * hsInner JpL JpL := by
        rw [hY_eq]; unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      rw [← h1]
      exact hsInner_reshuffleOp Ptop JpL JpL
    -- Compute `Matrix.trace (kron JpL JpLᴴ * Ptop)` via `trace_mul_spinProj_eq_sum_ladder`:
    have htr_pos : ∃ num : ℝ, 0 < num ∧ Matrix.trace (kron JpL JpLᴴ * Ptop) = (num : ℂ) := by
      dsimp only [Ptop]
      rw [trace_mul_spinProj_eq_sum_ladder]
      have hterm_nn : ∀ r : Fin (2 * n + 1),
          ∃ val : ℝ, 0 ≤ val ∧
            vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)
                ((kron JpL JpLᴴ).mulVec (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)) /
              vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)
                (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1) = (val : ℂ) := by
        intro r
        choose wr hwr_nn hwr_eq using ladderVec_top_nonneg_real n r.1
        choose jp hjp_nn hjp_eq using dickeJp_pow_nonneg_real n l.1
        have hden : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)
            (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1) =
            ((∑ p : TwoCopyIdx n, wr p * wr p : ℝ) : ℂ) := by
          unfold vecInner; rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun p _ => by rw [hwr_eq p]; simp)
        have hden_pos : 0 < ∑ p : TwoCopyIdx n, wr p * wr p := by
          have hr_le : r.1 ≤ 2 * (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 := by dsimp; omega
          have hne0 : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)
              (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1) ≠ 0 :=
            fun hz => ladderVec_ne_zero n ⟨n, Nat.lt_succ_self n⟩ r.1 hr_le (vecInner_self_eq_zero hz)
          have hneR : (∑ p : TwoCopyIdx n, wr p * wr p) ≠ 0 := by
            intro hz; rw [hz, Complex.ofReal_zero] at hden; exact hne0 hden
          exact lt_of_le_of_ne (Finset.sum_nonneg (fun p _ => mul_nonneg (hwr_nn p) (hwr_nn p))) hneR.symm
        have hnum : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)
            ((kron JpL JpLᴴ).mulVec (ladderVec n ⟨n, Nat.lt_succ_self n⟩ r.1)) =
            ((∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q : ℝ) : ℂ) := by
          unfold vecInner Matrix.mulVec dotProduct kron
          simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
          rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          dsimp only [JpL]
          rw [hwr_eq p, hwr_eq q, hjp_eq p.1 q.1, hjp_eq q.2 p.2]
          simp [mul_assoc]
        refine ⟨(∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q) /
            (∑ p : TwoCopyIdx n, wr p * wr p),
          div_nonneg (Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
            mul_nonneg (mul_nonneg (hwr_nn p) (mul_nonneg (hjp_nn p.1 q.1) (hjp_nn q.2 p.2))) (hwr_nn q))))
            (le_of_lt hden_pos), ?_⟩
        rw [hnum, hden]; push_cast; rfl
      choose vals hvals_nn hvals_eq using hterm_nn
      -- Prove the `r = l` term is strictly positive!
      let rl : Fin (2 * n + 1) := ⟨l.1, by omega⟩
      have hrl_pos : 0 < vals rl := by
        choose wr hwr_nn hwr_eq using ladderVec_top_nonneg_real n rl.1
        choose jp hjp_nn hjp_eq using dickeJp_pow_nonneg_real n l.1
        obtain ⟨⟨c₁, hc₁_pos, hc₁⟩, ⟨c₂, hc₂_pos, hc₂⟩⟩ :=
          ladderVec_top_pos_corners n l.1 (Nat.lt_succ_iff.mp l.2)
        obtain ⟨cj, hcj_pos, hcj⟩ := dickeJp_pow_pos_0k n l.1 (Nat.lt_succ_iff.mp l.2)
        let p₀ : TwoCopyIdx n := (⟨0, Nat.zero_lt_succ n⟩, ⟨l.1, l.2⟩)
        let q₀ : TwoCopyIdx n := (⟨l.1, l.2⟩, ⟨0, Nat.zero_lt_succ n⟩)
        have hwr_p0 : wr p₀ = c₁ := by exact_mod_cast (hwr_eq p₀).symm.trans hc₁
        have hwr_q0 : wr q₀ = c₂ := by exact_mod_cast (hwr_eq q₀).symm.trans hc₂
        have hjp_0l : jp ⟨0, Nat.zero_lt_succ n⟩ ⟨l.1, l.2⟩ = cj := by
          exact_mod_cast (hjp_eq ⟨0, Nat.zero_lt_succ n⟩ ⟨l.1, l.2⟩).symm.trans hcj
        have hnum_eq : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1)
            ((kron JpL JpLᴴ).mulVec (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1)) =
            ((∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q : ℝ) : ℂ) := by
          unfold vecInner Matrix.mulVec dotProduct kron
          simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
          rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          dsimp only [JpL]
          rw [hwr_eq p, hwr_eq q, hjp_eq p.1 q.1, hjp_eq q.2 p.2]; simp [mul_assoc]
        have hden_eq : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1)
            (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1) =
            ((∑ p : TwoCopyIdx n, wr p * wr p : ℝ) : ℂ) := by
          unfold vecInner; rw [ofReal_sum_c]
          refine Finset.sum_congr rfl (fun p _ => by rw [hwr_eq p]; simp)
        have hden_pos : 0 < ∑ p : TwoCopyIdx n, wr p * wr p := by
          have hrl_le : rl.1 ≤ 2 * (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 := by dsimp [rl]; omega
          have hne0 : vecInner (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1)
              (ladderVec n ⟨n, Nat.lt_succ_self n⟩ rl.1) ≠ 0 :=
            fun hz => ladderVec_ne_zero n ⟨n, Nat.lt_succ_self n⟩ rl.1 hrl_le (vecInner_self_eq_zero hz)
          have hneR : (∑ p : TwoCopyIdx n, wr p * wr p) ≠ 0 := by
            intro hz; rw [hz, Complex.ofReal_zero] at hden_eq; exact hne0 hden_eq
          exact lt_of_le_of_ne (Finset.sum_nonneg (fun p _ => mul_nonneg (hwr_nn p) (hwr_nn p))) hneR.symm
        have hnum_pos : 0 < ∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q := by
          have hterm_pos : 0 < wr p₀ * (jp p₀.1 q₀.1 * jp q₀.2 p₀.2) * wr q₀ := by
            rw [hwr_p0, hwr_q0]; dsimp only [p₀, q₀]; rw [hjp_0l]
            exact mul_pos (mul_pos hc₁_pos (mul_pos hcj_pos hcj_pos)) hc₂_pos
          have hle1 : wr p₀ * (jp p₀.1 q₀.1 * jp q₀.2 p₀.2) * wr q₀ ≤
              ∑ q : TwoCopyIdx n, wr p₀ * (jp p₀.1 q.1 * jp q.2 p₀.2) * wr q :=
            Finset.single_le_sum (fun q _ => mul_nonneg (mul_nonneg (hwr_nn p₀)
              (mul_nonneg (hjp_nn p₀.1 q.1) (hjp_nn q.2 p₀.2))) (hwr_nn q)) (Finset.mem_univ q₀)
          have hle2 : (∑ q : TwoCopyIdx n, wr p₀ * (jp p₀.1 q.1 * jp q.2 p₀.2) * wr q) ≤
              ∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q :=
            Finset.single_le_sum (fun p _ => Finset.sum_nonneg (fun q _ => mul_nonneg (mul_nonneg (hwr_nn p)
              (mul_nonneg (hjp_nn p.1 q.1) (hjp_nn q.2 p.2))) (hwr_nn q))) (Finset.mem_univ p₀)
          linarith
        have hval_eq : vals rl =
            (∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q) /
              (∑ p : TwoCopyIdx n, wr p * wr p) := by
          have hC : (vals rl : ℂ) =
              (((∑ p : TwoCopyIdx n, ∑ q : TwoCopyIdx n, wr p * (jp p.1 q.1 * jp q.2 p.2) * wr q) /
                (∑ p : TwoCopyIdx n, wr p * wr p) : ℝ) : ℂ) := by
            rw [← hvals_eq rl, hnum_eq, hden_eq]; push_cast; rfl
          exact_mod_cast hC
        rw [hval_eq]
        exact div_pos hnum_pos hden_pos
      refine ⟨∑ r : Fin (2 * n + 1), vals r, ?_, ?_⟩
      · have hle : vals rl ≤ ∑ r : Fin (2 * n + 1), vals r :=
          Finset.single_le_sum (fun r _ => hvals_nn r) (Finset.mem_univ rl)
        linarith
      · rw [ofReal_sum_c]; exact Finset.sum_congr rfl (fun r _ => hvals_eq r)
    obtain ⟨num, hnum_pos, hnum_eq⟩ := htr_pos
    have hnorm_pos : 0 < (hsInner JpL JpL).re := by
      have hne : hsInner JpL JpL ≠ 0 := fun hz => dickeJp_pow_ne_zero n l (hsInner_self_eq_zero hz)
      have hre_ne : (hsInner JpL JpL).re ≠ 0 := by
        intro hz
        exact hne (Complex.ext hz (hsInner_self_re_nonneg JpL).2)
      exact lt_of_le_of_ne (hsInner_self_re_nonneg JpL).1 hre_ne.symm
    have hnorm_eq : hsInner JpL JpL = ((hsInner JpL JpL).re : ℂ) :=
      Complex.ext rfl (by simp [(hsInner_self_re_nonneg JpL).2])
    have hc0_eq : c0 = ((num / (hsInner JpL JpL).re : ℝ) : ℂ) := by
      rw [hnum_eq, hnorm_eq] at htr_eq
      have hneC : ((hsInner JpL JpL).re : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
      push_cast
      exact eq_div_of_mul_eq hneC htr_eq
    refine ⟨num / (hsInner JpL JpL).re, div_pos hnum_pos hnorm_pos, ?_⟩
    intro r
    induction r with
    | zero => simpa [tBasis, JpL, Y, hc0_eq] using hY_eq
    | succ r ihr =>
      have hstep : tBasis n l (r + 1) = adM n (tBasis n l r) := by
        unfold tBasis; rw [Function.iterate_succ_apply']
      rw [hstep, ← reshuffleOp_spinProj_adM, ihr, adM_smul]
  choose lamTop hlam_pos hlam_basis using hsingle
  refine ⟨lamTop, hlam_pos, fun l X heig => ?_⟩
  obtain ⟨c, rfl⟩ := mem_span_tBasis_of_adjCasimir_eig heig
  have hlin : ∀ (s : Finset (Fin (2 * l.1 + 1))),
      reshuffleOp Ptop (∑ r ∈ s, c r • tBasis n l r.1) =
        ∑ r ∈ s, c r • reshuffleOp Ptop (tBasis n l r.1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => ext u v; simp [reshuffleOp]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, reshuffleOp_X_add, ih]
      congr 1
      ext u v; simp only [reshuffleOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hlin, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [hlam_basis l r.1, smul_comm]

/-! ### Part 3: Spectral Enumerators `A_l`, `B_l` and Master Contradiction Theorems -/

/-- Orthogonal projection of `X : Mat_{n+1}(ℂ)` onto the `l(l + 1)`-eigenspace of `adjCasimir n`. -/
noncomputable def projE (n : ℕ) (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ r : Fin (2 * l.1 + 1),
    (hsInner (tBasis n l r.1) X / hsInner (tBasis n l r.1) (tBasis n l r.1)) • tBasis n l r.1

lemma projE_eig (n : ℕ) (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adjCasimir n (projE n l X) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • projE n l X := by
  have hadj_sum : ∀ (s : Finset (Fin (2 * l.1 + 1))) (f : Fin (2 * l.1 + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (∑ r ∈ s, f r) = ∑ r ∈ s, adjCasimir n (f r) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => unfold adjCasimir; simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      unfold adjCasimir; simp only [smul_add, Matrix.mul_add, Matrix.add_mul]; abel
  have hadj_smul : ∀ (c : ℂ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (c • M) = c • adjCasimir n M := by
    intro c M; unfold adjCasimir
    simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c]
  unfold projE
  rw [hadj_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [hadj_smul, adjCasimir_tBasis, smul_comm]

lemma sum_projE (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∑ l : Fin (n + 1), projE n l X) = X := by
  have hcard : Fintype.card (LadderIdx n) = Module.finrank ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [card_ladderIdx, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  let b := basisOfLinearIndependentOfCardEqFinrank (tBasis_linearIndependent n) hcard
  have hrep : X = ∑ idx : LadderIdx n, b.repr X idx • tBasis n idx.1 idx.2.1 := by
    simpa [b] using (b.sum_repr X).symm
  have hcoeff : ∀ idx : LadderIdx n,
      hsInner (tBasis n idx.1 idx.2.1) X / hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) =
        b.repr X idx := by
    intro idx
    have hexp : hsInner (tBasis n idx.1 idx.2.1) X =
        b.repr X idx * hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) := by
      conv_lhs => rw [hrep]
      unfold hsInner
      rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single idx]
      · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      · intro j _ hne
        rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        change b.repr X j * hsInner (tBasis n idx.1 idx.2.1) (tBasis n j.1 j.2.1) = 0
        rw [tBasis_orthogonal n idx j (Ne.symm hne), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ idx)).elim
    have hne0 : hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) ≠ 0 :=
      fun hz => tBasis_ne_zero n idx.1 idx.2.1 (by omega) (hsInner_self_eq_zero hz)
    rw [hexp, mul_div_cancel_right₀ _ hne0]
  conv_rhs => rw [hrep, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun r _ => ?_))
  rw [hcoeff ⟨l, r⟩]

lemma projE_add (n : ℕ) (l : Fin (n + 1)) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    projE n l (X + Y) = projE n l X + projE n l Y := by
  unfold projE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hhs : hsInner (tBasis n l r.1) (X + Y) = hsInner (tBasis n l r.1) X + hsInner (tBasis n l r.1) Y := by
    unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
  rw [hhs, add_div, add_smul]

lemma projE_finset_sum (n : ℕ) (l : Fin (n + 1)) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    projE n l (∑ i ∈ s, f i) = ∑ i ∈ s, projE n l (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    unfold projE
    exact Finset.sum_eq_zero (fun r _ => by unfold hsInner; simp)
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, projE_add, ih]

lemma hsInner_projE_orth (n : ℕ) {l l' : Fin (n + 1)} (hne : l ≠ l')
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner (projE n l X) (projE n l' Y) = 0 := by
  have h1 := hsInner_adjCasimir_symm (projE n l X) (projE n l' Y)
  rw [projE_eig, projE_eig] at h1
  have hL : hsInner (projE n l X) (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) • projE n l' Y) =
      ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) * hsInner (projE n l X) (projE n l' Y) := by
    unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hR : hsInner (((l.1 * (l.1 + 1) : ℕ) : ℂ) • projE n l X) (projE n l' Y) =
      ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (projE n l X) (projE n l' Y) := by
    unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; simp
  rw [hL, hR] at h1
  have hdiff : ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) ≠ 0 := by
    intro hc
    have hnat : l'.1 * (l'.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
    exact hne (Fin.ext (by nlinarith))
  exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff

lemma reshuffleOp_evalAdjL_top_eig (n : ℕ) (p : Polynomial ℚ)
    {l : Fin (n + 1)} {lam : ℝ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (heig : adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X)
    (htop : reshuffleOp (spinProj n ⟨n, Nat.lt_succ_self n⟩) X = (lam : ℂ) • X) :
    reshuffleOp (evalAdjL n p (spinProj n ⟨n, Nat.lt_succ_self n⟩)) X =
      (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lam : ℂ)) • X := by
  let Ptop := spinProj n ⟨n, Nat.lt_succ_self n⟩
  have hadj_smul : ∀ (c : ℂ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (c • M) = c • adjCasimir n M := by
    intro c M; unfold adjCasimir
    simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c]
  have hiter : ∀ k : ℕ,
      reshuffleOp ((adjL n)^[k] Ptop) X =
        ((((l.1 * (l.1 + 1) : ℕ) : ℂ) ^ k) * (lam : ℂ)) • X := by
    intro k
    induction k with
    | zero => simpa [Ptop] using htop
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← adjCasimir_reshuffleOp, ih, hadj_smul, heig,
        smul_smul, pow_succ']
      congr 1; ring
  unfold evalAdjL Polynomial.sum
  rw [reshuffleOp_sum]
  have hterm : ∀ k ∈ p.support,
      reshuffleOp (((p.coeff k : ℚ) : ℂ) • ((adjL n)^[k] Ptop)) X =
        (((p.coeff k : ℚ) : ℂ) * (((l.1 * (l.1 + 1) : ℕ) : ℂ) ^ k) * (lam : ℂ)) • X := by
    intro k _
    rw [reshuffleOp_smul, hiter k, smul_smul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  push_cast
  rw [Finset.sum_mul]

/-- Trace of `kron X Xᴴ * evalAdjL n p Π_n` expanded in the `adjCasimir` eigenspaces `E_l`. -/
lemma trace_kron_evalAdjL_top (n : ℕ) (p : Polynomial ℚ) (lamTop : Fin (n + 1) → ℝ)
    (hlam : ∀ (l : Fin (n + 1)) (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n Z = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • Z →
      reshuffleOp (spinProj n ⟨n, Nat.lt_succ_self n⟩) Z = (lamTop l : ℂ) • Z)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix.trace (kron X Xᴴ * evalAdjL n p (spinProj n ⟨n, Nat.lt_succ_self n⟩)) =
      ∑ l : Fin (n + 1),
        (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) *
          hsInner (projE n l X) (projE n l X) := by
  let Ω := evalAdjL n p (spinProj n ⟨n, Nat.lt_succ_self n⟩)
  rw [← hsInner_reshuffleOp Ω X X]
  have hXsum : X = ∑ l : Fin (n + 1), projE n l X := (sum_projE n X).symm
  have hresh_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      reshuffleOp Ω (∑ l ∈ s, f l) = ∑ l ∈ s, reshuffleOp Ω (f l) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => ext u v; simp [reshuffleOp]
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, reshuffleOp_X_add, ih]
  have hY : reshuffleOp Ω X =
      ∑ l : Fin (n + 1), (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) • projE n l X := by
    conv_lhs => rw [hXsum]
    rw [hresh_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    exact reshuffleOp_evalAdjL_top_eig n p (projE_eig n l X) (hlam l (projE n l X) (projE_eig n l X))
  rw [hY]
  conv_lhs => arg 1; rw [hXsum]
  unfold hsInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single l]
  · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  · intro l' _ hne
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    change _ * hsInner (projE n l X) (projE n l' X) = 0
    rw [hsInner_projE_orth n (Ne.symm hne), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ l)).elim

private lemma re_sum_c' {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s

/-- **Core Spectral Enumerator Extraction for General `(n, K, d)` PI Codes**:
Produces `A, B, lamTop : Fin (n + 1) → ℝ` with all primal positivity/KL properties AND
the exact harmonic-dual identity for any `c : Fin (D + 1) → ℚ` (`D ≤ n`). -/
theorem harmonic_dual_identity {n K d D : ℕ} (hK : 1 ≤ K) (hDn : D ≤ n)
    (code : IsAdmissiblePICodeKD n K d) (c : Fin (D + 1) → ℚ) :
    ∃ (A B lamTop : Fin (n + 1) → ℝ),
      (∀ l, 0 < lamTop l) ∧
      (∀ l, 0 ≤ A l) ∧
      A ⟨0, Nat.zero_lt_succ n⟩ = ((K : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) ∧
      (∑ l : Fin (n + 1), A l) = (K : ℝ) ∧
      (∀ l, A l / (K : ℝ) ≤ B l) ∧
      (∀ l : Fin (n + 1), l.1 < d → B l = A l / (K : ℝ)) ∧
      (∑ l : Fin (n + 1),
          (∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
            lamTop l * (B l - A l / (K : ℝ))) =
        ∑ l : Fin (n + 1),
          (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
            (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
            lamTop l * A l := by
  choose v hv using fun a : Fin K => exists_dickeEmbed_of_isSymmetric (code.sym a)
  have hv_orth : ∀ a b : Fin K, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b; unfold vecInner; rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin K) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ a : Fin K, R a a
  have hP_herm : Pᴴ = P := by
    ext i j
    simp only [Matrix.conjTranspose_apply, P, R, Matrix.sum_apply, Matrix.of_apply, star_sum,
      star_mul', star_star]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hP_tr : Matrix.trace P = (K : ℂ) := by
    have htrR : ∀ a : Fin K, Matrix.trace (R a a) = 1 := by
      intro a
      have h := hv_orth a a
      simp only [↓reduceIte, vecInner] at h
      simp only [Matrix.trace, Matrix.diag, R, Matrix.of_apply]
      rw [← h]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [P, Matrix.trace_sum, htrR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hP_sq : P * P = P := by
    have hRR : ∀ a b : Fin K, R a a * R b b = if a = b then R a a else 0 := by
      intro a b
      ext i j
      simp only [Matrix.mul_apply, R, Matrix.of_apply]
      have hpull : (∑ k : Fin (n + 1), v a i * star (v a k) * (v b k * star (v b j))) =
          v a i * star (v b j) * vecInner (v a) (v b) := by
        unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hpull, hv_orth a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    dsimp only [P]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    simp_rw [hRR]
    simp
  obtain ⟨lamTop, hlam_pos, hlam_act⟩ := exists_pos_eigenval_reshuffleOp_top n
  let A (l : Fin (n + 1)) : ℝ := (hsInner (projE n l P) (projE n l P)).re
  let B (l : Fin (n + 1)) : ℝ :=
    ∑ a : Fin K, ∑ b : Fin K, (hsInner (projE n l (R a b)) (projE n l (R a b))).re
  have hA_nn : ∀ l, 0 ≤ A l := fun l => (hsInner_self_re_nonneg _).1
  have hA0 : A ⟨0, Nat.zero_lt_succ n⟩ = ((K : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
    have h0_basis : tBasis n ⟨0, Nat.zero_lt_succ n⟩ 0 = 1 := by simp [tBasis]
    have hhs11 : hsInner (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 1 = ((n + 1 : ℕ) : ℂ) := by
      unfold hsInner; simp
    have hhs1P : hsInner (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) P = (K : ℂ) := by
      unfold hsInner; simp [hP_tr]
    have hproj0 : projE n ⟨0, Nat.zero_lt_succ n⟩ P = ((K : ℂ) / ((n + 1 : ℕ) : ℂ)) • 1 := by
      unfold projE
      have hr : (∑ r : Fin (2 * 0 + 1),
          (hsInner (tBasis n ⟨0, Nat.zero_lt_succ n⟩ r.1) P /
            hsInner (tBasis n ⟨0, Nat.zero_lt_succ n⟩ r.1) (tBasis n ⟨0, Nat.zero_lt_succ n⟩ r.1)) •
            tBasis n ⟨0, Nat.zero_lt_succ n⟩ r.1) =
          (hsInner (tBasis n ⟨0, Nat.zero_lt_succ n⟩ 0) P /
            hsInner (tBasis n ⟨0, Nat.zero_lt_succ n⟩ 0) (tBasis n ⟨0, Nat.zero_lt_succ n⟩ 0)) •
            tBasis n ⟨0, Nat.zero_lt_succ n⟩ 0 := Fin.sum_univ_one _
      change (∑ r : Fin (2 * 0 + 1), _) = _
      rw [hr, h0_basis, hhs11, hhs1P]
    have hhs0 : hsInner (projE n ⟨0, Nat.zero_lt_succ n⟩ P) (projE n ⟨0, Nat.zero_lt_succ n⟩ P) =
        ((((K : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hproj0]
      unfold hsInner
      rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.conjTranspose_one, one_mul,
        Matrix.trace_one, Fintype.card_fin]
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hst : star ((K : ℂ) / ((n + 1 : ℕ) : ℂ)) = (K : ℂ) / ((n + 1 : ℕ) : ℂ) := by simp
      rw [hst]; push_cast; field_simp [hne]
    dsimp only [A]
    rw [hhs0, Complex.ofReal_re]
  have hAsum : (∑ l : Fin (n + 1), A l) = (K : ℝ) := by
    have hC : (∑ l : Fin (n + 1), hsInner (projE n l P) (projE n l P)) = (K : ℂ) := by
      have h1 : hsInner P P = ∑ l : Fin (n + 1), hsInner (projE n l P) (projE n l P) := by
        conv_lhs => rw [← sum_projE n P]
        unfold hsInner
        rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum, Matrix.trace_sum]
        exact Finset.sum_eq_single l
          (fun l' _ hne => hsInner_projE_orth n (Ne.symm hne) P P)
          (fun hm => (hm (Finset.mem_univ l)).elim)
      rw [← h1]
      unfold hsInner
      rw [hP_herm, hP_sq, hP_tr]
    have hre := congrArg Complex.re hC
    rw [re_sum_c'] at hre
    simpa [A] using hre
  have hB_ge : ∀ l, A l / (K : ℝ) ≤ B l := by
    intro l
    let U (a : Fin K) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := projE n l (R a a)
    have hP_proj : projE n l P = ∑ a : Fin K, U a := projE_finset_sum n l Finset.univ (fun a => R a a)
    have hpar : (∑ a : Fin K, ∑ b : Fin K, hsInner (U a - U b) (U a - U b)) =
        (2 * (K : ℂ)) * (∑ a : Fin K, hsInner (U a) (U a)) -
        (2 : ℂ) * hsInner (∑ a : Fin K, U a) (∑ a : Fin K, U a) := by
      have hexp : ∀ a b : Fin K,
          hsInner (U a - U b) (U a - U b) =
            hsInner (U a) (U a) - hsInner (U a) (U b) - hsInner (U b) (U a) + hsInner (U b) (U b) := by
        intro a b; unfold hsInner
        simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
        ring
      have hss : hsInner (∑ a : Fin K, U a) (∑ b : Fin K, U b) =
          ∑ a : Fin K, ∑ b : Fin K, hsInner (U a) (U b) := by
        unfold hsInner
        rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum, Matrix.trace_sum])
      have hcomm : (∑ a : Fin K, ∑ b : Fin K, hsInner (U b) (U a)) =
          ∑ a : Fin K, ∑ b : Fin K, hsInner (U a) (U b) := Finset.sum_comm
      have hconst1 : (∑ a : Fin K, ∑ _b : Fin K, hsInner (U a) (U a)) =
          (K : ℂ) * (∑ a : Fin K, hsInner (U a) (U a)) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hconst2 : (∑ _a : Fin K, ∑ b : Fin K, hsInner (U b) (U b)) =
          (K : ℂ) * (∑ b : Fin K, hsInner (U b) (U b)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∑ a : Fin K, ∑ b : Fin K, hsInner (U a - U b) (U a - U b))
          = (∑ a : Fin K, ∑ b : Fin K, hsInner (U a) (U a)) -
            (∑ a : Fin K, ∑ b : Fin K, hsInner (U a) (U b)) -
            (∑ a : Fin K, ∑ b : Fin K, hsInner (U b) (U a)) +
            (∑ a : Fin K, ∑ b : Fin K, hsInner (U b) (U b)) := by
              simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (2 * (K : ℂ)) * (∑ a : Fin K, hsInner (U a) (U a)) -
            (2 : ℂ) * hsInner (∑ a : Fin K, U a) (∑ a : Fin K, U a) := by
              rw [hconst1, hconst2, hcomm, ← hss]; ring
    have hnn_par : 0 ≤ (∑ a : Fin K, ∑ b : Fin K, hsInner (U a - U b) (U a - U b)).re := by
      rw [re_sum_c']
      exact Finset.sum_nonneg (fun a _ => by rw [re_sum_c']; exact Finset.sum_nonneg (fun b _ => (hsInner_self_re_nonneg (U a - U b)).1))
    have hre_par := congrArg Complex.re hpar
    rw [Complex.sub_re] at hre_par
    have hre1 : ((2 * (K : ℂ)) * (∑ a : Fin K, hsInner (U a) (U a))).re =
        (2 * (K : ℝ)) * (∑ a : Fin K, (hsInner (U a) (U a)).re) := by
      rw [show (2 * (K : ℂ)) = (((2 * (K : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.re_ofReal_mul, re_sum_c']
    have hre2 : ((2 : ℂ) * hsInner (∑ a : Fin K, U a) (∑ a : Fin K, U a)).re =
        2 * (hsInner (∑ a : Fin K, U a) (∑ a : Fin K, U a)).re := by
      rw [show (2 : ℂ) = (((2 : ℝ) : ℂ)) by norm_num, Complex.re_ofReal_mul]
    rw [hre1, hre2] at hre_par
    have hdiag_le : (∑ a : Fin K, (hsInner (U a) (U a)).re) ≤ B l := by
      dsimp only [B]
      refine Finset.sum_le_sum (fun a _ => ?_)
      exact Finset.single_le_sum (fun b _ => (hsInner_self_re_nonneg (projE n l (R a b))).1) (Finset.mem_univ a)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hAl : A l ≤ (K : ℝ) * B l := by
      dsimp only [A]; rw [hP_proj]
      nlinarith
    exact (div_le_iff₀ hKpos).mpr (by linarith)
  have hB_eq : ∀ l : Fin (n + 1), l.1 < d → B l = A l / (K : ℝ) := by
    intro l hl
    have hhs_R : ∀ (r : Fin (2 * l.1 + 1)) (a b : Fin K),
        hsInner (tBasis n l r.1) (R a b) = star (vecInner (v a) ((tBasis n l r.1).mulVec (v b))) := by
      intro r a b
      unfold hsInner R vecInner Matrix.mulVec dotProduct
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hkl_r : ∀ r : Fin (2 * l.1 + 1),
        ∃ lam : ℂ, ∀ a b : Fin K, vecInner (v a) ((tBasis n l r.1).mulVec (v b)) = if a = b then lam else 0 :=
      fun r => kl_of_adjCasimir_eig_K code v hv hl (adjCasimir_tBasis n l r.1)
    choose lams hlams using hkl_r
    let T0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      ∑ r : Fin (2 * l.1 + 1),
        (star (lams r) / hsInner (tBasis n l r.1) (tBasis n l r.1)) • tBasis n l r.1
    have hproj_R : ∀ a b : Fin K, projE n l (R a b) = if a = b then T0 else 0 := by
      intro a b
      unfold projE
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hhs_R r a a, hlams r a a, if_pos rfl]
      · rw [if_neg hab]
        exact Finset.sum_eq_zero (fun r _ => by rw [hhs_R r a b, hlams r a b, if_neg hab, star_zero, zero_div, zero_smul])
    have hproj_P : projE n l P = (K : ℂ) • T0 := by
      dsimp only [P]
      rw [projE_finset_sum]
      have hterm : ∀ a : Fin K, projE n l (R a a) = T0 := fun a => by rw [hproj_R a a, if_pos rfl]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    have hAl_eq : A l = ((K : ℝ) ^ 2) * (hsInner T0 T0).re := by
      dsimp only [A]; rw [hproj_P]
      have h1 : hsInner ((K : ℂ) • T0) ((K : ℂ) • T0) = (((K : ℝ) ^ 2 : ℝ) : ℂ) * hsInner T0 T0 := by
        unfold hsInner
        rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        simp [sq]; ring
      rw [h1, Complex.re_ofReal_mul]
    have hBl_eq : B l = (K : ℝ) * (hsInner T0 T0).re := by
      dsimp only [B]
      have hinner : ∀ a : Fin K,
          (∑ b : Fin K, (hsInner (projE n l (R a b)) (projE n l (R a b))).re) = (hsInner T0 T0).re := by
        intro a
        rw [Finset.sum_eq_single a]
        · rw [hproj_R a a, if_pos rfl]
        · intro b _ hne
          rw [hproj_R a b, if_neg (Ne.symm hne)]
          unfold hsInner; simp
        · intro hm; exact (hm (Finset.mem_univ a)).elim
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    rw [hAl_eq, hBl_eq]; field_simp [hKne]
  -- Now prove the exact harmonic dual identity!
  let pP : Polynomial ℚ := ∑ m : Fin (D + 1), Polynomial.C (c m) * recPoly n m.1
  let pQ : Polynomial ℚ :=
    ∑ m : Fin (D + 1), Polynomial.C (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m) * recPoly n m.1
  let Ptop := spinProj n ⟨n, Nat.lt_succ_self n⟩
  -- Operator identity: `(SWAP - (1/K) I) * evalAdjL n pP Π_n = evalAdjL n pQ Π_n`!
  have hop : swapMat (Fin (n + 1)) * evalAdjL n pP Ptop - ((1 : ℂ) / (K : ℂ)) • evalAdjL n pP Ptop =
      evalAdjL n pQ Ptop := by
    dsimp only [pP, pQ]
    rw [evalAdjL_finset_sum, evalAdjL_finset_sum, Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [evalAdjL_C_mul, evalAdjL_C_mul, mul_smul_comm, smul_smul,
      swapMat_mul_evalAdjL_recPoly n m.1 (by omega), smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  -- Trace evaluation of `kron P P * evalAdjL n p Π_n` and `kron P P * (SWAP * evalAdjL n p Π_n)`!
  have htr_A : ∀ p : Polynomial ℚ,
      (Matrix.trace (kron P P * evalAdjL n p Ptop)).re =
        ∑ l : Fin (n + 1), ((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l * A l := by
    intro p
    have hC := trace_kron_evalAdjL_top n p lamTop hlam_act P
    rw [hP_herm] at hC
    have hre := congrArg Complex.re hC
    rw [re_sum_c'] at hre
    rw [hre]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hcast : (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) =
        ((((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have htr_B : ∀ p : Polynomial ℚ,
      (Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * evalAdjL n p Ptop))).re =
        ∑ l : Fin (n + 1), ((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l * B l := by
    intro p
    have hswap_R : ∀ a b : Fin K, kron (R a b) (R a b)ᴴ = kron (R a a) (R b b) * swapMat (Fin (n + 1)) := by
      intro a b
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [kron, Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, R, Matrix.of_apply,
        Fintype.sum_prod_type, star_mul', star_star]
      have hin : ∀ k₁ : Fin (n + 1),
          (∑ k₂ : Fin (n + 1), (v a i₁ * star (v a k₁)) * (v b i₂ * star (v b k₂)) *
            (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
          if k₁ = j₂ then (v a i₁ * star (v a j₂)) * (v b i₂ * star (v b j₁)) else 0 := by
        intro k₁; by_cases hk : k₁ = j₂
        · subst hk; simp
        · simp [hk]
      simp_rw [hin]; simp; ring
    have hkron_sum : kron P P * swapMat (Fin (n + 1)) =
        ∑ a : Fin K, ∑ b : Fin K, kron (R a b) (R a b)ᴴ := by
      have hk1 : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
          kron (∑ a ∈ s, f a) Y = ∑ a ∈ s, kron (f a) Y := by
        intro s f Y; induction s using Finset.cons_induction with
        | empty => ext p q; simp [kron]
        | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, kron_add_left, ih]
      have hk2 : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
          kron X (∑ b ∈ s, f b) = ∑ b ∈ s, kron X (f b) := by
        intro s f X; induction s using Finset.cons_induction with
        | empty => ext p q; simp [kron]
        | cons b s _ ih => rw [Finset.sum_cons, Finset.sum_cons, kron_add_right, ih]
      dsimp only [P]
      rw [hk1, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hk2, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b _ => (hswap_R a b).symm)
    have hC : Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * evalAdjL n p Ptop)) =
        ∑ l : Fin (n + 1),
          (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) *
            (∑ a : Fin K, ∑ b : Fin K, hsInner (projE n l (R a b)) (projE n l (R a b))) := by
      rw [← Matrix.mul_assoc, hkron_sum, Finset.sum_mul, Matrix.trace_sum]
      have hterm : ∀ a : Fin K,
          Matrix.trace ((∑ b : Fin K, kron (R a b) (R a b)ᴴ) * evalAdjL n p Ptop) =
          ∑ b : Fin K, ∑ l : Fin (n + 1),
            (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) *
              hsInner (projE n l (R a b)) (projE n l (R a b)) := by
        intro a
        rw [Finset.sum_mul, Matrix.trace_sum]
        exact Finset.sum_congr rfl (fun b _ => trace_kron_evalAdjL_top n p lamTop hlam_act (R a b))
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap2 : (∑ a : Fin K, ∑ b : Fin K, ∑ l : Fin (n + 1),
            (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) *
              hsInner (projE n l (R a b)) (projE n l (R a b))) =
          ∑ l : Fin (n + 1), ∑ a : Fin K, ∑ b : Fin K,
            (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) *
              hsInner (projE n l (R a b)) (projE n l (R a b)) := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [← Finset.sum_comm, hswap2]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp_rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [re_sum_c'] at hre
    rw [hre]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hcast : (((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℂ) * (lamTop l : ℂ)) =
        ((((p.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, re_sum_c']
    congr 1
    exact Finset.sum_congr rfl (fun a _ => re_sum_c' _ _)
  have htr_eq :
      (Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * evalAdjL n pP Ptop))).re -
        (1 / (K : ℝ)) * (Matrix.trace (kron P P * evalAdjL n pP Ptop)).re =
      (Matrix.trace (kron P P * evalAdjL n pQ Ptop)).re := by
    have h1 := congrArg (fun M => (Matrix.trace (kron P P * M)).re) hop
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, mul_smul_comm, Matrix.trace_smul,
      smul_eq_mul] at h1
    have hcast : ((1 : ℂ) / (K : ℂ)) = (((1 / (K : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul] at h1
    exact h1
  rw [htr_B pP, htr_A pP, htr_A pQ, Finset.mul_sum, ← Finset.sum_sub_distrib] at htr_eq
  refine ⟨A, B, lamTop, hlam_pos, hA_nn, hA0, hAsum, hB_ge, hB_eq, ?_⟩
  have heval_P : ∀ l : Fin (n + 1),
      ((pP.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) =
        ∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) := by
    intro l
    have hq : pP.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) =
        ∑ m : Fin (D + 1), c m * (recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) := by
      dsimp only [pP]
      rw [show (∑ m : Fin (D + 1), Polynomial.C (c m) * recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) =
          Polynomial.evalRingHom ((l.1 * (l.1 + 1) : ℕ) : ℚ) (∑ m : Fin (D + 1), Polynomial.C (c m) * recPoly n m.1) from rfl]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun m _ => by simp)
    rw [hq, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun m _ => by simp)
  have heval_Q : ∀ l : Fin (n + 1),
      ((pQ.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) =
        ∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
          (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) := by
    intro l
    have hq : pQ.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) =
        ∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m) *
          (recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) := by
      dsimp only [pQ]
      rw [show (∑ m : Fin (D + 1), Polynomial.C (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m) * recPoly n m.1).eval
            ((l.1 * (l.1 + 1) : ℕ) : ℚ) =
          Polynomial.evalRingHom ((l.1 * (l.1 + 1) : ℕ) : ℚ)
            (∑ m : Fin (D + 1), Polynomial.C (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m) * recPoly n m.1) from rfl]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun m _ => by simp)
    rw [hq, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun m _ => by simp)
  calc (∑ l : Fin (n + 1),
          (∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
            lamTop l * (B l - A l / (K : ℝ)))
      = ∑ l : Fin (n + 1),
          (((pP.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l * B l -
            1 / (K : ℝ) * (((pP.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l * A l)) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [heval_P l]; ring
    _ = ∑ l : Fin (n + 1), ((pQ.eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ) * lamTop l * A l := htr_eq
    _ = _ := Finset.sum_congr rfl (fun l _ => by rw [heval_Q l])

/-- **Master Harmonic Oscillator Contradiction Theorem (Strict Negativity at `l = 0`)**:
If `P(l(l+1)) ≥ 0` for all `l ≥ d`, `Q(l(l+1)) ≤ 0` for all `l ≤ n`, and `Q(0) < 0`,
then no `(n, K, d)` PI code exists. -/
theorem no_pi_code_of_harmonic_dual {n K d D : ℕ} (hK : 1 ≤ K) (hDn : D ≤ n)
    (c : Fin (D + 1) → ℚ)
    (hP : ∀ l : Fin (n + 1), d ≤ l.1 →
      0 ≤ ∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ))
    (hQ : ∀ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) ≤ 0)
    (hQ0 : (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval (0 : ℚ) : ℚ) : ℝ)) < 0) :
    ¬ piCodeKDExists n K d := by
  rintro ⟨code⟩
  obtain ⟨A, B, lamTop, hlam_pos, hA_nn, hA0, _, hB_ge, hB_eq, hid⟩ :=
    harmonic_dual_identity hK hDn code c
  have hLHS_nn : 0 ≤ ∑ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
        lamTop l * (B l - A l / (K : ℝ)) := by
    refine Finset.sum_nonneg (fun l _ => ?_)
    by_cases hl : l.1 < d
    · rw [hB_eq l hl, sub_self, mul_zero]
    · have hdl : d ≤ l.1 := by omega
      exact mul_nonneg (mul_nonneg (hP l hdl) (le_of_lt (hlam_pos l))) (sub_nonneg.mpr (hB_ge l))
  have hRHS_neg : (∑ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
        lamTop l * A l) < 0 := by
    let l0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    have hA0_pos : 0 < A l0 := by
      rw [hA0]
      have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      positivity
    have hterm0 : (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l0.1 * (l0.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l0 * A l0 < 0 := by
      have h0 : ((l0.1 * (l0.1 + 1) : ℕ) : ℚ) = 0 := by simp [l0]
      rw [h0]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQ0 (hlam_pos l0)) hA0_pos
    have hrest_le : ∀ l ∈ Finset.univ.erase l0,
        (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
          (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l * A l ≤ 0 := by
      intro l _
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hQ l) (le_of_lt (hlam_pos l))) (hA_nn l)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l0)]
    have hsum_le : (∑ l ∈ Finset.univ.erase l0,
        (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
          (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l * A l) ≤ 0 :=
      Finset.sum_nonpos hrest_le
    linarith
  linarith

/-- **Companion Harmonic Dual Theorem (Strict Negativity for `l ≥ 1`, e.g. Degree 1 / Zhang–Chen)**:
If `K ≥ 2`, `d ≥ 2`, `P(l(l+1)) ≥ 0` for all `l ≥ d`, `Q(0) ≤ 0`, and `Q(l(l+1)) < 0` for all `l ≥ 1`,
then no `(n, K, d)` PI code exists. -/
theorem no_pi_code_of_harmonic_dual_pos {n K d D : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d) (hDn : D ≤ n)
    (c : Fin (D + 1) → ℚ)
    (hP : ∀ l : Fin (n + 1), d ≤ l.1 →
      0 ≤ ∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ))
    (hQ0 : (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval (0 : ℚ) : ℚ) : ℝ)) ≤ 0)
    (hQpos : ∀ l : Fin (n + 1), 1 ≤ l.1 →
      (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) < 0) :
    ¬ piCodeKDExists n K d := by
  intro hex
  have hKn : K ≤ n := dim_le_n_of_piCodeKD hK hd hex
  rcases hex with ⟨code⟩
  obtain ⟨A, B, lamTop, hlam_pos, hA_nn, hA0, hAsum, hB_ge, hB_eq, hid⟩ :=
    harmonic_dual_identity (by omega) hDn code c
  have hLHS_nn : 0 ≤ ∑ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (c m : ℝ) * (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
        lamTop l * (B l - A l / (K : ℝ)) := by
    refine Finset.sum_nonneg (fun l _ => ?_)
    by_cases hl : l.1 < d
    · rw [hB_eq l hl, sub_self, mul_zero]
    · exact mul_nonneg (mul_nonneg (hP l (by omega)) (le_of_lt (hlam_pos l))) (sub_nonneg.mpr (hB_ge l))
  let l0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hsum_pos : 0 < ∑ l ∈ Finset.univ.erase l0, A l := by
    have hsplit := Finset.add_sum_erase Finset.univ A (Finset.mem_univ l0)
    rw [hAsum, hA0] at hsplit
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hKnR : (K : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K < n + 1)
    have hlt : ((K : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) < (K : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hex_pos : ∃ l₁ ∈ Finset.univ.erase l0, 0 < A l₁ := by
    by_contra hall
    push_neg at hall
    have hle : (∑ l ∈ Finset.univ.erase l0, A l) ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨l₁, hl₁_mem, hAl₁_pos⟩ := hex_pos
  have hl₁_ge1 : 1 ≤ l₁.1 := by
    have hne : l₁ ≠ l0 := (Finset.mem_erase.mp hl₁_mem).1
    have : l₁.1 ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hQall : ∀ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l * A l ≤ 0 := by
    intro l
    by_cases h0 : l.1 = 0
    · have hq0 : ((l.1 * (l.1 + 1) : ℕ) : ℚ) = 0 := by simp [h0]
      rw [hq0]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hQ0 (le_of_lt (hlam_pos l))) (hA_nn l)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hQpos l (by omega))) (le_of_lt (hlam_pos l))) (hA_nn l)
  have hterm1 : (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
      (((recPoly n m.1).eval ((l₁.1 * (l₁.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l₁ * A l₁ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hQpos l₁ hl₁_ge1) (hlam_pos l₁)) hAl₁_pos
  have hRHS_neg : (∑ l : Fin (n + 1),
      (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
        (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) *
        lamTop l * A l) < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₁)]
    have hrest : (∑ l ∈ Finset.univ.erase l₁,
        (∑ m : Fin (D + 1), (((-1 : ℚ) ^ m.1 - 1 / (K : ℚ)) * c m : ℝ) *
          (((recPoly n m.1).eval ((l.1 * (l.1 + 1) : ℕ) : ℚ) : ℚ) : ℝ)) * lamTop l * A l) ≤ 0 :=
      Finset.sum_nonpos (fun l _ => hQall l)
    linarith
  linarith

end PIQEC.Lower.GeneralT

