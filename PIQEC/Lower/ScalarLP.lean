import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Exact-Rational Farkas LP Infeasibility Lemma

Proves that if a real non-negative vector `A : Fin (n + 1) → ℝ` satisfies the `K = 2`
`SU(2)` scalar weight enumerator system with MacWilliams matrix `M : Fin (n + 1) → Fin (n + 1) → ℚ`:
- `A a ≥ 0` for all `a`
- `A 0 = 4 / (n + 1)`
- `∑ a, A a = 2`
- `∑ a, M l a * A a = A l / 2` for `1 ≤ l ≤ 2 * t`
- `∑ a, M l a * A a ≥ A l / 2` for `2 * t < l`
- `∑ a, M l a * (-1)^a * A a ≥ 0` for all `l`

then no exact rational Farkas certificate `(y0, y1, y_det, lam_B, lam_sh)` with
`lam_B ≥ 0`, `lam_sh ≥ 0`, `y0 * (4 / (n + 1)) + y1 * 2 < 0`, and all dual coefficients `≥ 0`
can exist.
-/

namespace PIQEC.Lower

/-- Exact rational dual coefficient of `A a` in the scalar Farkas LP linear combination. -/
def farkasCoeff {n : ℕ} (t : ℕ) (M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (y0 y1 : ℚ) (y_det : Fin (n + 1) → ℚ) (lam_B : Fin (n + 1) → ℚ) (lam_sh : Fin (n + 1) → ℚ)
    (a : Fin (n + 1)) : ℚ :=
  (if a.1 = 0 then y0 else 0) + y1 +
    (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
        y_det l * (M l a - if l = a then (1 / 2 : ℚ) else 0) else 0) -
    (∑ l : Fin (n + 1), if 2 * t < l.1 then
        lam_B l * (M l a - if l = a then (1 / 2 : ℚ) else 0) else 0) -
    (∑ l : Fin (n + 1), lam_sh l * M l a * (if a.1 % 2 = 0 then 1 else -1))

private lemma rat_cast_sum {α : Type*} (s : Finset α) (f : α → ℚ) :
    ((∑ a ∈ s, f a : ℚ) : ℝ) = ∑ a ∈ s, (f a : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

/-- **Farkas Infeasibility Theorem for the `K = 2` Scalar `SU(2)` LP**. -/
theorem scalar_lp_infeasible {n t : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (A : Fin (n + 1) → ℝ)
    (hA_nn : ∀ a, 0 ≤ A a)
    (hA0 : A ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℝ))
    (hAsum : (∑ a : Fin (n + 1), A a) = 2)
    (hdet : ∀ l : Fin (n + 1), 1 ≤ l.1 → l.1 ≤ 2 * t →
      (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = A l / 2)
    (hB : ∀ l : Fin (n + 1), 2 * t < l.1 →
      A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a)
    (hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a)
    (y0 y1 : ℚ) (y_det lam_B lam_sh : Fin (n + 1) → ℚ)
    (hlamB : ∀ l, 0 ≤ lam_B l)
    (hlamsh : ∀ l, 0 ≤ lam_sh l)
    (hrhs : y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 < 0)
    (hcoeff : ∀ a, 0 ≤ farkasCoeff t M y0 y1 y_det lam_B lam_sh a) :
    False := by
  have hLHS_nn : 0 ≤ ∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (by exact_mod_cast hcoeff a) (hA_nn a))
  have hT0 : (∑ a : Fin (n + 1), ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a) =
      (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) := by
    have heq : ∀ a : Fin (n + 1),
        ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a =
          if a = ⟨0, Nat.zero_lt_succ n⟩ then (y0 : ℝ) * A a else 0 := by
      intro a
      by_cases h0 : a = ⟨0, Nat.zero_lt_succ n⟩
      · subst h0; simp
      · have hne : a.1 ≠ 0 := fun h => h0 (Fin.ext h)
        rw [if_neg hne, if_neg h0]
        simp
    simp_rw [heq]
    rw [Finset.sum_ite_eq' Finset.univ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)),
      if_pos (Finset.mem_univ _), hA0]
  have hT1 : (∑ a : Fin (n + 1), (y1 : ℝ) * A a) = (y1 : ℝ) * 2 := by
    rw [← Finset.mul_sum, hAsum]
  have hTdet :
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
          (y_det l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : 1 ≤ l.1 ∧ l.1 ≤ 2 * t
    · simp only [hl, and_self, ↓reduceIte]
      have hfactor :
          (∑ a : Fin (n + 1), (y_det l : ℝ) * ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a) =
          (y_det l : ℝ) * ((∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2) := by
        have hsub :
            (∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2 =
              ∑ a : Fin (n + 1), ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq Finset.univ l]
          simp [div_eq_mul_inv, mul_comm]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hfactor, hdet l hl.1 hl.2, sub_self, mul_zero]
    · simp [hl]
  have hTB_nn :
      0 ≤ ∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 2 * t < l.1 then
          (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun l _ => ?_)
    by_cases hl : 2 * t < l.1
    · simp only [hl, ↓reduceIte]
      have hfactor :
          (∑ a : Fin (n + 1), (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a) =
          (lam_B l : ℝ) * ((∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2) := by
        have hsub :
            (∑ a : Fin (n + 1), (M l a : ℝ) * A a) - A l / 2 =
              ∑ a : Fin (n + 1), ((M l a : ℝ) - if l = a then 1 / 2 else 0) * A a := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq Finset.univ l]
          simp [div_eq_mul_inv, mul_comm]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hfactor]
      exact mul_nonneg (by exact_mod_cast hlamB l) (sub_nonneg.mpr (hB l hl))
    · simp [hl]
  have hTsh_nn :
      0 ≤ ∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun l _ => ?_)
    have hfactor :
        (∑ a : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) =
        (lam_sh l : ℝ) *
          (∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [hfactor]
    exact mul_nonneg (by exact_mod_cast hlamsh l) (hsh l)
  have hexpand :
      (∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a) =
      (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) + (y1 : ℝ) * 2 -
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1), if 2 * t < l.1 then
          (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
      (∑ a : Fin (n + 1),
        (∑ l : Fin (n + 1),
          (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a) := by
    have hsplit :
        (∑ a : Fin (n + 1), (farkasCoeff t M y0 y1 y_det lam_B lam_sh a : ℝ) * A a) =
        (∑ a : Fin (n + 1), ((if a.1 = 0 then y0 else 0 : ℚ) : ℝ) * A a) +
        (∑ a : Fin (n + 1), (y1 : ℝ) * A a) +
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * t then
            (y_det l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1), if 2 * t < l.1 then
            (lam_B l : ℝ) * ((M l a : ℝ) - if l = a then (1 / 2 : ℝ) else 0) else 0) * A a) -
        (∑ a : Fin (n + 1),
          (∑ l : Fin (n + 1),
            (lam_sh l : ℝ) * (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1)) * A a) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      unfold farkasCoeff
      simp only [Rat.cast_add, Rat.cast_sub, rat_cast_sum, Rat.cast_mul]
      have hcast1 :
          ∑ x : Fin (n + 1),
            (((if 1 ≤ x.1 ∧ x.1 ≤ 2 * t then y_det x * (M x a - if x = a then 1 / 2 else 0) else 0 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            if 1 ≤ x.1 ∧ x.1 ≤ 2 * t then (y_det x : ℝ) * ((M x a : ℝ) - if x = a then 1 / 2 else 0) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      have hcast2 :
          ∑ x : Fin (n + 1),
            (((if 2 * t < x.1 then lam_B x * (M x a - if x = a then 1 / 2 else 0) else 0 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            if 2 * t < x.1 then (lam_B x : ℝ) * ((M x a : ℝ) - if x = a then 1 / 2 else 0) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      have hcast3 :
          ∑ x : Fin (n + 1),
            (lam_sh x : ℝ) * (M x a : ℝ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℝ)) =
          ∑ x : Fin (n + 1),
            (lam_sh x : ℝ) * (M x a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> push_cast <;> rfl
      rw [hcast1, hcast2, hcast3]
      ring
    rw [hsplit, hT0, hT1, hTdet, add_zero]
  have hrhsR : (y0 : ℝ) * (4 / ((n + 1 : ℕ) : ℝ)) + (y1 : ℝ) * 2 < 0 := by
    have h : ((y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 : ℚ) : ℝ) < 0 := by exact_mod_cast hrhs
    simpa using h
  linarith

end PIQEC.Lower
