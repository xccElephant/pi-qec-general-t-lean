import PIQEC.PauliDicke
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp

/-!
# 2-Copy `su(2)` Casimir Algebra on `Sym^n(ℂ^2)`

Part 1: Spin-`j` (`j = n/2`) angular momentum matrices `Jx, Jy, Jz` in the orthonormal Dicke basis.
Part 2: Isometric embedding `dickeEmbed : (Fin (n + 1) → ℂ) → ((Fin n → Bool) → ℂ)` onto
`Sym^n(ℂ^2)` and exact intertwining with collective qubit spin operators `(1/2) ∑_i σ_α^{(i)}`.
-/

namespace PIQEC.Lower

open Matrix

/-- Exact rational tridiagonal matrix `L_mat n b a` representing `ℒ(Π_a) = ∑_b L_mat n b a • Π_b`. -/
def tridiagL (n : ℕ) (b a : Fin (n + 1)) : ℚ :=
  if a.1 = b.1 then
    ((n * (n + 2) : ℚ) - (b.1 * (b.1 + 1) : ℚ)) / 2
  else if a.1 + 1 = b.1 then
    -((b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1))
  else if a.1 = b.1 + 1 then
    -(((b.1 + 1 : ℚ)) * (((n + 1 : ℚ) ^ 2) - ((b.1 + 1 : ℚ)) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1))
  else 0

/-- Spin-`j` (`j = n/2`) matrix `Jz` in the orthonormal Dicke basis `|D^n_0⟩, ..., |D^n_n⟩`:
`Jz |D^n_w⟩ = (n/2 - w) |D^n_w⟩` (matching `(1/2) ∑_i Z_i`). -/
noncomputable def dickeJz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v => if u = v then ((n : ℂ) / 2 - (u.1 : ℂ)) else 0

/-- Spin-`j` raising matrix `Jp` (`(1/2) ∑_i (X_i + i Y_i)`): maps `|D^n_{w+1}⟩` to
`√((w+1)(n-w)) |D^n_w⟩`. -/
noncomputable def dickeJp (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v =>
    if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0

/-- Spin-`j` lowering matrix `Jm` (`(1/2) ∑_i (X_i - i Y_i)`): maps `|D^n_w⟩` to
`√((n-w)(w+1)) |D^n_{w+1}⟩`. -/
noncomputable def dickeJm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v =>
    if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0

noncomputable def dickeJx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((1 : ℂ) / 2) • (dickeJp n + dickeJm n)

noncomputable def dickeJy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-Complex.I / 2) • (dickeJp n - dickeJm n)

lemma dickeJz_conjTranspose (n : ℕ) : (dickeJz n)ᴴ = dickeJz n := by
  ext u v
  simp only [Matrix.conjTranspose_apply, dickeJz, Matrix.of_apply]
  by_cases h : v = u
  · subst h; simp
  · have h' : u ≠ v := Ne.symm h
    simp [h, h']

lemma dickeJp_conjTranspose (n : ℕ) : (dickeJp n)ᴴ = dickeJm n := by
  ext u v
  simp only [Matrix.conjTranspose_apply, dickeJp, dickeJm, Matrix.of_apply]
  split_ifs <;> simp

lemma dickeJm_conjTranspose (n : ℕ) : (dickeJm n)ᴴ = dickeJp n := by
  rw [← dickeJp_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma dickeJx_conjTranspose (n : ℕ) : (dickeJx n)ᴴ = dickeJx n := by
  ext u v
  simp only [dickeJx, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, dickeJp_conjTranspose,
    dickeJm_conjTranspose, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_div₀, star_one,
    star_ofNat]
  ring

lemma dickeJy_conjTranspose (n : ℕ) : (dickeJy n)ᴴ = dickeJy n := by
  ext u v
  simp only [dickeJy, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, dickeJp_conjTranspose,
    dickeJm_conjTranspose, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_div₀, star_neg,
    Complex.star_def, Complex.conj_I, star_ofNat]
  ring

lemma dickeJp_mul_dickeJm (n : ℕ) :
    dickeJp n * dickeJm n =
      Matrix.of fun u v => if u = v then (((n - u.1) * (u.1 + 1) : ℕ) : ℂ) else 0 := by
  ext u v
  simp only [Matrix.mul_apply, dickeJp, dickeJm, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hu : u.1 < n
    · let k₀ : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
      have hterm : ∀ k : Fin (n + 1),
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) =
          if k = k₀ then (((n - u.1) * (u.1 + 1) : ℕ) : ℂ) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceIte, k₀]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        · have hk' : k.1 ≠ u.1 + 1 := fun h => hk (Fin.ext h)
          rw [if_neg hk', if_neg hk, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
    · have hun : u.1 = n := by omega
      have hz : ∀ k : Fin (n + 1), k.1 ≠ u.1 + 1 := by intro k; omega
      have hsum : (∑ k : Fin (n + 1),
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun k _ => by rw [if_neg (hz k), zero_mul])
      rw [hsum, hun]
      simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases h1 : k.1 = u.1 + 1
    · have h2 : k.1 ≠ v.1 + 1 := fun h => huv (Fin.ext (by omega))
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma dickeJm_mul_dickeJp (n : ℕ) :
    dickeJm n * dickeJp n =
      Matrix.of fun u v => if u = v then ((u.1 * (n + 1 - u.1) : ℕ) : ℂ) else 0 := by
  ext u v
  simp only [Matrix.mul_apply, dickeJp, dickeJm, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hu : 0 < u.1
    · let k₀ : Fin (n + 1) := ⟨u.1 - 1, by omega⟩
      have hterm : ∀ k : Fin (n + 1),
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) =
          if k = k₀ then ((u.1 * (n + 1 - u.1) : ℕ) : ℂ) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have heq : u.1 = k₀.1 + 1 := by dsimp [k₀]; omega
          have hmul : (n - k₀.1) * (k₀.1 + 1) = u.1 * (n + 1 - u.1) := by
            dsimp [k₀]
            have h1 : n - (u.1 - 1) = n + 1 - u.1 := by omega
            have h2 : u.1 - 1 + 1 = u.1 := by omega
            rw [h1, h2, mul_comm]
          rw [if_pos heq, if_pos rfl, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast, hmul]
        · have hk' : u.1 ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_neg hk', if_neg hk, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
    · have hu0 : u.1 = 0 := by omega
      have hz : ∀ k : Fin (n + 1), u.1 ≠ k.1 + 1 := by intro k; omega
      have hsum : (∑ k : Fin (n + 1),
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
          (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun k _ => by rw [if_neg (hz k), zero_mul])
      rw [hsum, hu0]
      simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases h1 : u.1 = k.1 + 1
    · have h2 : v.1 ≠ k.1 + 1 := fun h => huv (Fin.ext (by omega))
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma comm_dickeJz_dickeJp (n : ℕ) :
    dickeJz n * dickeJp n - dickeJp n * dickeJz n = dickeJp n := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.mul_apply, dickeJz, dickeJp, Matrix.of_apply]
  have h1 : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if v.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) =
      ((n : ℂ) / 2 - (u.1 : ℂ)) *
        (if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin (n + 1),
      (if k.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      (if v.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
        ((n : ℂ) / 2 - (v.1 : ℂ)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  by_cases h : v.1 = u.1 + 1
  · rw [if_pos h, h]; push_cast; ring
  · rw [if_neg h]; ring

lemma comm_dickeJz_dickeJm (n : ℕ) :
    dickeJz n * dickeJm n - dickeJm n * dickeJz n = -dickeJm n := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, dickeJz, dickeJm, Matrix.of_apply]
  have h1 : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if k.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) =
      ((n : ℂ) / 2 - (u.1 : ℂ)) *
        (if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin (n + 1),
      (if u.1 = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      (if u.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
        ((n : ℂ) / 2 - (v.1 : ℂ)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  by_cases h : u.1 = v.1 + 1
  · rw [if_pos h, h]; push_cast; ring
  · rw [if_neg h]; ring

lemma comm_dickeJp_dickeJm (n : ℕ) :
    dickeJp n * dickeJm n - dickeJm n * dickeJp n = (2 : ℂ) • dickeJz n := by
  rw [dickeJp_mul_dickeJm, dickeJm_mul_dickeJp]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dickeJz, Matrix.of_apply]
  by_cases h : u = v
  · subst h
    have hle : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hle1 : u.1 ≤ n + 1 := by omega
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

lemma dickeJ_casimir (n : ℕ) :
    dickeJx n * dickeJx n + dickeJy n * dickeJy n + dickeJz n * dickeJz n =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hxy : dickeJx n * dickeJx n + dickeJy n * dickeJy n =
      ((1 : ℂ) / 2) • (dickeJp n * dickeJm n + dickeJm n * dickeJp n) := by
    unfold dickeJx dickeJy
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) *
      ((dickeJp n * dickeJp n) u v - (dickeJm n * dickeJp n) u v -
       (dickeJp n * dickeJm n) u v + (dickeJm n * dickeJm n) u v)) * hI
  rw [hxy, dickeJp_mul_dickeJm, dickeJm_mul_dickeJp]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dickeJz,
    Matrix.of_apply, Matrix.one_apply]
  have hzz : (∑ k : Fin (n + 1),
      (if u = k then (n : ℂ) / 2 - (u.1 : ℂ) else 0) *
      (if k = v then (n : ℂ) / 2 - (k.1 : ℂ) else 0)) =
      if u = v then ((n : ℂ) / 2 - (u.1 : ℂ)) ^ 2 else 0 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : u = v
    · subst h; simp [sq]
    · simp [h]
  rw [hzz]
  by_cases h : u = v
  · subst h
    have hle : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hle1 : u.1 ≤ n + 1 := by omega
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
    simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h, if_neg h, if_neg h, if_neg h]; ring

lemma comm_dickeJx_dickeJy (n : ℕ) :
    dickeJx n * dickeJy n - dickeJy n * dickeJx n = Complex.I • dickeJz n := by
  unfold dickeJx dickeJy
  have hpm := comm_dickeJp_dickeJm n
  ext u v
  have hpm_uv := congrFun (congrFun hpm u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, sub_mul, mul_sub, Matrix.add_apply] at hpm_uv ⊢
  linear_combination (Complex.I / 2) * hpm_uv

lemma comm_dickeJy_dickeJz (n : ℕ) :
    dickeJy n * dickeJz n - dickeJz n * dickeJy n = Complex.I • dickeJx n := by
  unfold dickeJx dickeJy
  have hp := comm_dickeJz_dickeJp n
  have hm := comm_dickeJz_dickeJm n
  ext u v
  have hp_uv := congrFun (congrFun hp u) v
  have hm_uv := congrFun (congrFun hm u) v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub] at hp_uv hm_uv ⊢
  linear_combination (Complex.I / 2) * hp_uv - (Complex.I / 2) * hm_uv

lemma comm_dickeJz_dickeJx (n : ℕ) :
    dickeJz n * dickeJx n - dickeJx n * dickeJz n = Complex.I • dickeJy n := by
  unfold dickeJx dickeJy
  have hp := comm_dickeJz_dickeJp n
  have hm := comm_dickeJz_dickeJm n
  ext u v
  have hp_uv := congrFun (congrFun hp u) v
  have hm_uv := congrFun (congrFun hm u) v
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add] at hp_uv hm_uv ⊢
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * hp_uv + (1 / 2 : ℂ) * hm_uv +
    ((1 / 2 : ℂ) * (dickeJp n u v - dickeJm n u v)) * hI2

/-! ### Part 2: Embedding `Fin (n + 1) → ℂ` into `Sym^n(ℂ^2)` and intertwining Pauli sums -/

/-- Isometric embedding of Dicke amplitude vectors `Fin (n + 1) → ℂ` into `Sym^n(ℂ^2)`. -/
noncomputable def dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) : (Fin n → Bool) → ℂ :=
  fun x => v ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ /
    (Real.sqrt ((n.choose (hammingWeight x) : ℕ) : ℝ) : ℂ)

lemma dickeEmbed_isSymmetric {n : ℕ} (v : Fin (n + 1) → ℂ) : IsSymmetric (dickeEmbed v) := by
  intro σ x
  simp [dickeEmbed, hammingWeight_comp_perm]

lemma dickeEmbed_innerProd {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    innerProd (dickeEmbed u) (dickeEmbed v) = ∑ w : Fin (n + 1), star (u w) * v w := by
  let U : ℕ → ℂ := fun w => if h : w < n + 1 then u ⟨w, h⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) else 0
  let V : ℕ → ℂ := fun w => if h : w < n + 1 then v ⟨w, h⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) else 0
  have hu : dickeEmbed u = fun x => U (hammingWeight x) := by
    funext x
    have hx : hammingWeight x < n + 1 := Nat.lt_succ_of_le (hammingWeight_le x)
    dsimp only [dickeEmbed, U]
    rw [dif_pos hx]
  have hv : dickeEmbed v = fun x => V (hammingWeight x) := by
    funext x
    have hx : hammingWeight x < n + 1 := Nat.lt_succ_of_le (hammingWeight_le x)
    dsimp only [dickeEmbed, V]
    rw [dif_pos hx]
  rw [hu, hv, innerProd_hammingWeight]
  have hrhs : (∑ w : Fin (n + 1), star (u w) * v w) =
      ∑ w ∈ Finset.range (n + 1), if h : w < n + 1 then star (u ⟨w, h⟩) * v ⟨w, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun w => if h : w < n + 1 then star (u ⟨w, h⟩) * v ⟨w, h⟩ else 0)]
    refine Finset.sum_congr rfl (fun w _ => by rw [dif_pos w.2])
  rw [hrhs]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have hw' : w < n + 1 := Finset.mem_range.mp hw
  have hpos : (0 : ℝ) < ((n.choose w : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp hw')
  have hsq : (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) =
      ((n.choose w : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos), Complex.ofReal_natCast]
  have hne : (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [U, V]
  rw [dif_pos hw', dif_pos hw', dif_pos hw', star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [hne]
  rw [sq, hsq]
  ring

/-- Every symmetric vector `c : (Fin n → Bool) → ℂ` lies in the image of `dickeEmbed`. -/
lemma exists_dickeEmbed_of_isSymmetric {n : ℕ} {c : (Fin n → Bool) → ℂ} (hc : IsSymmetric c) :
    ∃ v : Fin (n + 1) → ℂ, dickeEmbed v = c := by
  have heq_hw : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → c x = c y := by
    intro x y hxy
    let Sx : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
    let Sy : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)
    have hcardT : Fintype.card {i : Fin n // i ∈ Sx} = Fintype.card {i : Fin n // i ∈ Sy} := by
      rw [Fintype.card_coe, Fintype.card_coe]; exact hxy
    have hcardF : Fintype.card {i : Fin n // i ∉ Sx} = Fintype.card {i : Fin n // i ∉ Sy} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      have : Sx.card = Sy.card := hxy
      omega
    let eT : {i : Fin n // i ∈ Sx} ≃ {i : Fin n // i ∈ Sy} := Fintype.equivOfCardEq hcardT
    let eF : {i : Fin n // i ∉ Sx} ≃ {i : Fin n // i ∉ Sy} := Fintype.equivOfCardEq hcardF
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1
        invFun := fun j => if h : j ∈ Sy then (eT.symm ⟨j, h⟩).1 else (eF.symm ⟨j, h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ Sx
          · simp only [h, ↓reduceDIte, (eT ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [h, ↓reduceDIte, (eF ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun j => by
          by_cases h : j ∈ Sy
          · simp only [h, ↓reduceDIte, (eT.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte, (eF.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hcomp : y ∘ σ = x := by
      funext i
      by_cases h : i ∈ Sx
      · have hy : y (σ i) = true := by
          have hm : σ i ∈ Sy := by
            change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∈ Sy
            rw [dif_pos h]; exact (eT ⟨i, h⟩).2
          exact (Finset.mem_filter.mp hm).2
        have hx : x i = true := (Finset.mem_filter.mp h).2
        simp [hy, hx]
      · have hy : y (σ i) = false := by
          have hm : σ i ∉ Sy := by
            change (if h : i ∈ Sx then (eT ⟨i, h⟩).1 else (eF ⟨i, h⟩).1) ∉ Sy
            rw [dif_neg h]; exact (eF ⟨i, h⟩).2
          cases hyb : y (σ i)
          · rfl
          · exfalso; exact hm (by simp [Sy, hyb])
        have hx : x i = false := by
          cases hxb : x i
          · rfl
          · exfalso; exact h (by simp [Sx, hxb])
        simp [hy, hx]
    rw [← hcomp, hc σ y]
  let stdVec : Fin (n + 1) → (Fin n → Bool) := fun w i => decide (i.1 < w.1)
  have hstd_hw : ∀ w : Fin (n + 1), hammingWeight (stdVec w) = w.1 := by
    intro w
    unfold hammingWeight stdVec
    have him : (Finset.univ.filter (fun i : Fin n => decide (i.1 < w.1) = true)).image Fin.val =
        Finset.range w.1 := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
  refine ⟨fun w => c (stdVec w) * (Real.sqrt ((n.choose w.1 : ℕ) : ℝ) : ℂ), ?_⟩
  funext x
  unfold dickeEmbed
  have hpos : (0 : ℝ) < ((n.choose (hammingWeight x) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (hammingWeight_le x)
  have hne : (Real.sqrt ((n.choose (hammingWeight x) : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [mul_div_cancel_right₀ _ hne]
  exact heq_hw (stdVec ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩) x
    (hstd_hw ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩)

/-- Single-qubit Pauli string acting as `p` on qubit `i` and `I` elsewhere. -/
def singlePauli {n : ℕ} (i : Fin n) (p : Pauli) : Fin n → Pauli :=
  fun j => if j = i then p else Pauli.I

/-- Collective spin operator `(1/2) ∑_i p_i` on `H_n`. -/
noncomputable def collectiveSpin {n : ℕ} (p : Pauli) (c : (Fin n → Bool) → ℂ) : (Fin n → Bool) → ℂ :=
  fun x => ((1 : ℂ) / 2) * ∑ i : Fin n, applyPauli (singlePauli i p) c x

lemma singlePauli_flip {n : ℕ} (i : Fin n) (p : Pauli) (x : Fin n → Bool) (j : Fin n) :
    applyPauliFlip (singlePauli i p) x j = if j = i then pauliFlip p (x i) else x j := by
  unfold applyPauliFlip singlePauli
  by_cases h : j = i
  · subst h; simp
  · simp [h, pauliFlip]

lemma singlePauli_phase {n : ℕ} (i : Fin n) (p : Pauli) (x : Fin n → Bool) :
    applyPauliPhase (singlePauli i p) x = pauliPhase p (x i) := by
  unfold applyPauliPhase singlePauli
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hne; simp [hne, pauliPhase]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma hammingWeight_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    hammingWeight (fun j => if j = i then true else x j) = hammingWeight x + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter (fun j : Fin n => (if j = i then true else x j) = true)) =
      insert i (Finset.univ.filter (fun j : Fin n => x j = true)) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hi]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

lemma hammingWeight_update_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    hammingWeight (fun j => if j = i then false else x j) + 1 = hammingWeight x := by
  unfold hammingWeight
  have hset : (Finset.univ.filter (fun j : Fin n => x j = true)) =
      insert i (Finset.univ.filter (fun j : Fin n => (if j = i then false else x j) = true)) := by
    ext j
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [h]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => (if j = i then false else x j) = true) := by simp
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma card_filter_not_hw {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin n => ¬ (x i = true))).card = n - hammingWeight x := by
  have htot : (Finset.univ.filter (fun i : Fin n => x i = true)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ (x i = true))).card = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin n => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  unfold hammingWeight; omega

private lemma sqrt_choose_ratio_up (n w : ℕ) (hwn : w < n) :
    (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) =
      (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (n.choose w : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos1 : (0 : ℝ) < (n.choose (w + 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hrat2 : ((n - w : ℕ) : ℝ) / Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) =
      Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) / Real.sqrt ((n.choose w : ℕ) : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos1).ne' (Real.sqrt_pos.mpr hpos).ne']
    have hident : n.choose (w + 1) * (w + 1) = n.choose w * (n - w) :=
      Nat.choose_succ_right_eq n w
    have hidentR : ((n.choose (w + 1) : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) =
        ((n.choose w : ℕ) : ℝ) * ((n - w : ℕ) : ℝ) := by exact_mod_cast hident
    have hsq : (((n - w : ℕ) : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ)) ^ 2 =
        (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) * Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (le_of_lt hpos1)]
      push_cast at hidentR ⊢; nlinarith
    have hnn1 : 0 ≤ ((n - w : ℕ) : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) * Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) := by positivity
    nlinarith
  exact_mod_cast hrat2

private lemma sqrt_choose_ratio_down (n w : ℕ) (hw0 : 0 < w) (hw_le : w ≤ n) :
    ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) =
      (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by
  have hpos0 : (0 : ℝ) < (n.choose (w - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos : (0 : ℝ) < (n.choose w : ℕ) := by exact_mod_cast Nat.choose_pos hw_le
  have hrat2 : (w : ℝ) / Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) =
      Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) / Real.sqrt ((n.choose w : ℕ) : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos0).ne' (Real.sqrt_pos.mpr hpos).ne']
    have hident : n.choose w * w = n.choose (w - 1) * (n - (w - 1)) := by
      have := Nat.choose_succ_right_eq n (w - 1)
      rwa [Nat.sub_add_cancel hw0] at this
    have hidentR : ((n.choose w : ℕ) : ℝ) * (w : ℝ) =
        ((n.choose (w - 1) : ℕ) : ℝ) * ((n - (w - 1) : ℕ) : ℝ) := by exact_mod_cast hident
    have hsq : ((w : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ)) ^ 2 =
        (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) * Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (le_of_lt hpos0)]
      push_cast; nlinarith
    have hnn1 : 0 ≤ (w : ℝ) * Real.sqrt ((n.choose w : ℕ) : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) * Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  exact_mod_cast hrat2

private lemma dickeJp_mulVec_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (w : ℕ) (hw : w ≤ n) :
    (dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw⟩ =
      if hwn : w < n then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, dickeJp, Matrix.of_apply]
  by_cases hwn : w < n
  · rw [dif_pos hwn]
    let k₀ : Fin (n + 1) := ⟨w + 1, by omega⟩
    have hcongr : ∀ k : Fin (n + 1),
        (if k.1 = w + 1 then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) else 0) * v k =
        if k = k₀ then (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v k else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; rw [if_pos rfl, if_pos rfl]
      · have hk' : k.1 ≠ w + 1 := fun h => hk (Fin.ext h)
        rw [if_neg hk', if_neg hk, zero_mul]
    simp_rw [hcongr]
    rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
  · rw [dif_neg hwn]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hne : k.1 ≠ w + 1 := by omega
    rw [if_neg hne, zero_mul]

private lemma dickeJm_mulVec_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (w : ℕ) (hw : w ≤ n) :
    (dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw⟩ =
      if hw0 : 0 < w then (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, dickeJm, Matrix.of_apply]
  by_cases hw0 : 0 < w
  · rw [dif_pos hw0]
    let k₀ : Fin (n + 1) := ⟨w - 1, by omega⟩
    have hcongr : ∀ k : Fin (n + 1),
        (if w = k.1 + 1 then (Real.sqrt (((n - k.1) * (k.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * v k =
        if k = k₀ then (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v k else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        have heq : w = k₀.1 + 1 := by dsimp [k₀]; omega
        rw [if_pos heq, if_pos rfl, Nat.sub_add_cancel hw0]
      · have hk' : w ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
        rw [if_neg hk', if_neg hk, zero_mul]
    simp_rw [hcongr]
    rw [Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
  · rw [dif_neg hw0]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hne : w ≠ k.1 + 1 := by omega
    rw [if_neg hne, zero_mul]

lemma collectiveSpin_Z_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.Z (dickeEmbed v) = dickeEmbed ((dickeJz n).mulVec v) := by
  funext x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.Z) (applyPauliFlip (singlePauli i Pauli.Z) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.Z) x) =
      (if x i = true then (-1 : ℂ) else 1) * dickeEmbed v x := by
    intro i
    have hfl : applyPauliFlip (singlePauli i Pauli.Z) x = x := by
      funext j; rw [singlePauli_flip]; by_cases hj : j = i
      · subst hj; simp [pauliFlip]
      · simp [hj]
    rw [hfl, singlePauli_phase]
    cases hxi : x i <;> simp [pauliPhase]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
      (n : ℂ) - 2 * (hammingWeight x : ℂ) := by
    have hsplit : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), (-1 : ℂ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)), (1 : ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
      congr 1
      · exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      · exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_not_hw x, Nat.cast_sub (hammingWeight_le x)]
    unfold hammingWeight; ring
  rw [hsum]
  unfold dickeEmbed
  simp only [Matrix.mulVec, dotProduct, dickeJz, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

lemma collectiveSpin_X_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.X (dickeEmbed v) = dickeEmbed ((dickeJx n).mulVec v) := by
  funext x
  let w := hammingWeight x
  have hw_le : w ≤ n := hammingWeight_le x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.X) (applyPauliFlip (singlePauli i Pauli.X) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.X) x) =
      if h : x i = true then
        if hw0 : 0 < w then
          v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)
        else 0
      else
        if hwn : w < n then
          v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)
        else 0 := by
    intro i
    rw [singlePauli_phase, pauliPhase, one_mul]
    by_cases hxi : x i = true
    · have hw0 : 0 < w := Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      have hfl : applyPauliFlip (singlePauli i Pauli.X) x = fun j => if j = i then false else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxi]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.X) x) = w - 1 := by
        rw [hfl]; have := hammingWeight_update_false x i hxi; dsimp only [w]; omega
      simp only [hxi, hw0, ↓reduceDIte, dickeEmbed, hhw]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      have hwn : w < n := by
        have hlt : (Finset.univ.filter (fun j : Fin n => x j = true)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨i, Finset.mem_univ i, by simp [hxf]⟩
        calc w < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hlt
          _ = n := by simp
      have hfl : applyPauliFlip (singlePauli i Pauli.X) x = fun j => if j = i then true else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxf]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.X) x) = w + 1 := by
        rw [hfl]; exact hammingWeight_update_true x i hxf
      rw [dif_neg hxi, dif_pos hwn]
      simp only [dickeEmbed, hhw]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have hS1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      if h : x i = true then
        if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0
      else
        if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) =
      (w : ℂ) * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [dif_pos (Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]; rfl
  have hS2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
      if h : x i = true then
        if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0
      else
        if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) =
      ((n - w : ℕ) : ℂ) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [dif_neg (Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul, card_filter_not_hw x]
  rw [hS1, hS2]
  have hrhs : dickeEmbed ((dickeJx n).mulVec v) x =
      ((1 : ℂ) / 2) *
        (((dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ +
          (dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩) /
          (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) := by
    unfold dickeEmbed dickeJx
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, w]
    ring
  rw [hrhs, dickeJp_mulVec_apply v w hw_le, dickeJm_mulVec_apply v w hw_le, add_div]
  congr 1
  rw [add_comm]
  congr 1
  · by_cases hwn : w < n
    · rw [dif_pos hwn, dif_pos hwn]
      calc ((n - w : ℕ) : ℂ) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
          = (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by rw [sqrt_choose_ratio_up n w hwn]
        _ = (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hwn, dif_neg hwn, mul_zero, zero_div]
  · by_cases hw0 : 0 < w
    · rw [dif_pos hw0, dif_pos hw0]
      calc (w : ℂ) * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
          = ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by rw [sqrt_choose_ratio_down n w hw0 hw_le]
        _ = (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hw0, dif_neg hw0, mul_zero, zero_div]

lemma collectiveSpin_Y_dickeEmbed {n : ℕ} (v : Fin (n + 1) → ℂ) :
    collectiveSpin Pauli.Y (dickeEmbed v) = dickeEmbed ((dickeJy n).mulVec v) := by
  funext x
  let w := hammingWeight x
  have hw_le : w ≤ n := hammingWeight_le x
  unfold collectiveSpin applyPauli
  have hterm : ∀ i : Fin n,
      applyPauliPhase (singlePauli i Pauli.Y) (applyPauliFlip (singlePauli i Pauli.Y) x) *
        dickeEmbed v (applyPauliFlip (singlePauli i Pauli.Y) x) =
      if h : x i = true then
        if hw0 : 0 < w then
          Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
        else 0
      else
        if hwn : w < n then
          (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
        else 0 := by
    intro i
    rw [singlePauli_phase]
    by_cases hxi : x i = true
    · have hw0 : 0 < w := Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      have hfl : applyPauliFlip (singlePauli i Pauli.Y) x = fun j => if j = i then false else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxi]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.Y) x) = w - 1 := by
        rw [hfl]; have := hammingWeight_update_false x i hxi; dsimp only [w]; omega
      have hph : pauliPhase Pauli.Y (applyPauliFlip (singlePauli i Pauli.Y) x i) = Complex.I := by
        rw [hfl]; simp [pauliPhase]
      rw [hph]
      simp only [hxi, hw0, ↓reduceDIte, dickeEmbed, hhw]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      have hwn : w < n := by
        have hlt : (Finset.univ.filter (fun j : Fin n => x j = true)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨i, Finset.mem_univ i, by simp [hxf]⟩
        calc w < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hlt
          _ = n := by simp
      have hfl : applyPauliFlip (singlePauli i Pauli.Y) x = fun j => if j = i then true else x j := by
        funext j; rw [singlePauli_flip]; split_ifs <;> simp [pauliFlip, hxf]
      have hhw : hammingWeight (applyPauliFlip (singlePauli i Pauli.Y) x) = w + 1 := by
        rw [hfl]; exact hammingWeight_update_true x i hxf
      have hph : pauliPhase Pauli.Y (applyPauliFlip (singlePauli i Pauli.Y) x i) = -Complex.I := by
        rw [hfl]; simp [pauliPhase]
      rw [hph, dif_neg hxi, dif_pos hwn]
      simp only [dickeEmbed, hhw]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have hS1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      if h : x i = true then
        if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
      else
        if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
      Complex.I * ((w : ℂ) * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
        (if h : x i = true then
          if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
        else
          if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
        Complex.I * (if hw0 : 0 < w then v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ) else 0) := by
      intro i hi; rw [dif_pos (Finset.mem_filter.mp hi).2]; by_cases hw0 : 0 < w <;> simp [hw0]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; change (w : ℂ) * _ = _; ring
  have hS2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
      if h : x i = true then
        if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
      else
        if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
      (-Complex.I) * (((n - w : ℕ) : ℂ) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = true)),
        (if h : x i = true then
          if hw0 : 0 < w then Complex.I * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) else 0
        else
          if hwn : w < n then (-Complex.I) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) else 0) =
        (-Complex.I) * (if hwn : w < n then v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ) else 0) := by
      intro i hi; rw [dif_neg (Finset.mem_filter.mp hi).2]; by_cases hwn : w < n <;> simp [hwn]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_not_hw x]; ring
  rw [hS1, hS2]
  have hrhs : dickeEmbed ((dickeJy n).mulVec v) x =
      ((1 : ℂ) / 2) *
        ((-Complex.I) * ((dickeJp n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) +
          Complex.I * ((dickeJm n).mulVec v ⟨w, Nat.lt_succ_of_le hw_le⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ))) := by
    unfold dickeEmbed dickeJy
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w]
    ring
  rw [hrhs, dickeJp_mulVec_apply v w hw_le, dickeJm_mulVec_apply v w hw_le]
  congr 1
  rw [add_comm]
  congr 1
  · congr 1
    by_cases hwn : w < n
    · rw [dif_pos hwn, dif_pos hwn]
      calc ((n - w : ℕ) : ℂ) * (v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ))
          = (((n - w : ℕ) : ℂ) / (Real.sqrt ((n.choose (w + 1) : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w + 1, by omega⟩ := by rw [sqrt_choose_ratio_up n w hwn]
        _ = (Real.sqrt (((n - w) * (w + 1) : ℕ) : ℝ) : ℂ) * v ⟨w + 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hwn, dif_neg hwn, mul_zero, zero_div]
  · congr 1
    by_cases hw0 : 0 < w
    · rw [dif_pos hw0, dif_pos hw0]
      calc (w : ℂ) * (v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ))
          = ((w : ℂ) / (Real.sqrt ((n.choose (w - 1) : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by ring
        _ = ((Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ)) * v ⟨w - 1, by omega⟩ := by rw [sqrt_choose_ratio_down n w hw0 hw_le]
        _ = (Real.sqrt (((n - (w - 1)) * w : ℕ) : ℝ) : ℂ) * v ⟨w - 1, by omega⟩ / (Real.sqrt ((n.choose w : ℕ) : ℝ) : ℂ) := by ring
    · rw [dif_neg hw0, dif_neg hw0, mul_zero, zero_div]

end PIQEC.Lower
