import PIQEC.Lower.SU2Enumerators

/-!
# Adjoint-Casimir Eigenspace Basis, Time-Reversal Parity, and Rank-2 `su(2)` Tensor Identity

Proves three foundational algebraic lemmas for Milestone 3 (3-copy `SU(2)` + PPT soundness):
1. `timeRev_eq_of_adjCasimir_eig`: Any `X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` in the
   `l(l + 1)`-eigenspace of `adjCasimir n` satisfies `Y_V * Xᵀ * Y_Vᴴ = (-1)^l • X`.
2. `kl_of_adjCasimir_eig`: Any `X` in the `l(l + 1)`-eigenspace of `adjCasimir n` with
   `l ≤ 2 * t` satisfies Knill–Laflamme scalar compression on any `IsAdmissiblePICode n t`:
   `∃ lam, ∀ a b : Fin 2, vecInner (v a) (X.mulVec (v b)) = if a = b then lam else 0`.
3. `spinProj_K_spinProj_succ_K_spinProj`: Exact 3-term tensor decomposition of
   `Π_a K_α Π_{a+1} K_β Π_a` on `V ⊗ V`, yielding the closed-form 3-copy off-diagonal
   coupling `β_{J, a}^2` with zero Clebsch–Gordan computation.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Part 1: Explicit Time-Reversal Unitary `Y_V` and `adjCasimir` Ladder Basis -/

/-- Spin-`j` time-reversal unitary matrix `(timeRevMat n)_{u, v} = (-1)^u δ_{u + v, n}`. -/
def timeRevMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v => if u.1 + v.1 = n then (-1 : ℂ) ^ u.1 else 0

/-- Time-reversal anti-automorphism `X ↦ Y_V * Xᵀ * Y_Vᴴ` on `Mat_{n+1}(ℂ)`. -/
def timeRevOp (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  timeRevMat n * Xᵀ * (timeRevMat n)ᴴ

lemma timeRevMat_mul_conjTranspose (n : ℕ) :
    timeRevMat n * (timeRevMat n)ᴴ = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, timeRevMat, Matrix.of_apply,
    Matrix.one_apply]
  let k₀ : Fin (n + 1) := ⟨n - u.1, by omega⟩
  have hcongr : ∀ k : Fin (n + 1),
      (if u.1 + k.1 = n then (-1 : ℂ) ^ u.1 else 0) *
      star (if v.1 + k.1 = n then (-1 : ℂ) ^ v.1 else 0) =
      if k = k₀ then (if u = v then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have hu : u.1 + k₀.1 = n := by dsimp [k₀]; omega
      rw [if_pos hu, if_pos rfl]
      by_cases huv : u = v
      · subst huv
        rw [if_pos hu, if_pos rfl, star_pow, star_neg, star_one, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · have hv : v.1 + k₀.1 ≠ n := by intro h; exact huv (Fin.ext (by dsimp [k₀] at h; omega))
        rw [if_neg hv, if_neg huv, star_zero, mul_zero]
    · have hu : u.1 + k.1 ≠ n := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
      rw [if_neg hu, if_neg hk, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hcongr k), Finset.sum_ite_eq', if_pos (Finset.mem_univ k₀)]

lemma timeRevMat_conjTranspose_mul (n : ℕ) :
    (timeRevMat n)ᴴ * timeRevMat n = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, timeRevMat, Matrix.of_apply,
    Matrix.one_apply]
  let k₀ : Fin (n + 1) := ⟨n - u.1, by omega⟩
  have hcongr : ∀ k : Fin (n + 1),
      star (if k.1 + u.1 = n then (-1 : ℂ) ^ k.1 else 0) *
      (if k.1 + v.1 = n then (-1 : ℂ) ^ k.1 else 0) =
      if k = k₀ then (if u = v then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have hu : k₀.1 + u.1 = n := by dsimp [k₀]; omega
      rw [if_pos hu, if_pos rfl]
      by_cases huv : u = v
      · subst huv
        rw [if_pos hu, if_pos rfl, star_pow, star_neg, star_one, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · have hv : k₀.1 + v.1 ≠ n := by intro h; exact huv (Fin.ext (by dsimp [k₀] at h; omega))
        rw [if_neg hv, if_neg huv, mul_zero]
    · have hu : k.1 + u.1 ≠ n := fun h => hk (Fin.ext (by dsimp [k₀]; omega))
      rw [if_neg hu, if_neg hk, star_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hcongr k), Finset.sum_ite_eq', if_pos (Finset.mem_univ k₀)]

lemma timeRevOp_entry (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u v : Fin (n + 1)) :
    timeRevOp n X u v =
      ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1) * X ⟨n - v.1, by omega⟩ ⟨n - u.1, by omega⟩ := by
  unfold timeRevOp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, timeRevMat,
    Matrix.of_apply]
  let r₀ : Fin (n + 1) := ⟨n - u.1, by omega⟩
  let s₀ : Fin (n + 1) := ⟨n - v.1, by omega⟩
  have hin : ∀ s : Fin (n + 1),
      (∑ r : Fin (n + 1), (if u.1 + r.1 = n then (-1 : ℂ) ^ u.1 else 0) * X s r) =
        (-1 : ℂ) ^ u.1 * X s r₀ := by
    intro s
    have hcongr : ∀ r : Fin (n + 1),
        (if u.1 + r.1 = n then (-1 : ℂ) ^ u.1 else 0) * X s r =
        if r = r₀ then (-1 : ℂ) ^ u.1 * X s r else 0 := by
      intro r; by_cases hr : r = r₀
      · subst hr; rw [if_pos (by dsimp [r₀]; omega), if_pos rfl]
      · rw [if_neg (fun h => hr (Fin.ext (by dsimp [r₀]; omega))), if_neg hr, zero_mul]
    rw [Finset.sum_congr rfl (fun r _ => hcongr r), Finset.sum_ite_eq', if_pos (Finset.mem_univ r₀)]
  simp_rw [hin]
  have hcongr2 : ∀ s : Fin (n + 1),
      (-1 : ℂ) ^ u.1 * X s r₀ * star (if v.1 + s.1 = n then (-1 : ℂ) ^ v.1 else 0) =
      if s = s₀ then ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1) * X s r₀ else 0 := by
    intro s; by_cases hs : s = s₀
    · subst hs; rw [if_pos (by dsimp [s₀]; omega), if_pos rfl, star_pow, star_neg, star_one]; ring
    · rw [if_neg (fun h => hs (Fin.ext (by dsimp [s₀]; omega))), if_neg hs, star_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun s _ => hcongr2 s), Finset.sum_ite_eq', if_pos (Finset.mem_univ s₀)]

lemma timeRevOp_mul (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    timeRevOp n (A * B) = timeRevOp n B * timeRevOp n A := by
  unfold timeRevOp
  rw [Matrix.transpose_mul]
  calc timeRevMat n * (Bᵀ * Aᵀ) * (timeRevMat n)ᴴ
      = timeRevMat n * Bᵀ * ((timeRevMat n)ᴴ * timeRevMat n) * Aᵀ * (timeRevMat n)ᴴ := by
          rw [timeRevMat_conjTranspose_mul, mul_one]; simp only [Matrix.mul_assoc]
    _ = (timeRevMat n * Bᵀ * (timeRevMat n)ᴴ) * (timeRevMat n * Aᵀ * (timeRevMat n)ᴴ) := by
          simp only [Matrix.mul_assoc]

lemma timeRevOp_one (n : ℕ) : timeRevOp n 1 = 1 := by
  unfold timeRevOp
  rw [Matrix.transpose_one, mul_one, timeRevMat_mul_conjTranspose]

lemma timeRevOp_add (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    timeRevOp n (A + B) = timeRevOp n A + timeRevOp n B := by
  unfold timeRevOp; rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

lemma timeRevOp_sub (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    timeRevOp n (A - B) = timeRevOp n A - timeRevOp n B := by
  unfold timeRevOp; rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma timeRevOp_smul (n : ℕ) (c : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    timeRevOp n (c • A) = c • timeRevOp n A := by
  unfold timeRevOp; rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]

lemma timeRevOp_dickeJp (n : ℕ) : timeRevOp n (dickeJp n) = -dickeJp n := by
  ext u v
  rw [timeRevOp_entry]
  simp only [Matrix.neg_apply, dickeJp, Matrix.of_apply]
  by_cases h : v.1 = u.1 + 1
  · have h' : n - u.1 = (n - v.1) + 1 := by omega
    rw [if_pos h', if_pos h]
    have hmul : (n - (n - v.1)) * (n - v.1 + 1) = (n - u.1) * (u.1 + 1) := by
      have h1 : n - (n - v.1) = u.1 + 1 := by omega
      have h2 : n - v.1 + 1 = n - u.1 := by omega
      rw [h1, h2, mul_comm]
    rw [hmul, h, pow_succ]
    have hsq : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * (-hsq)
  · have h' : n - u.1 ≠ (n - v.1) + 1 := by omega
    rw [if_neg h', if_neg h, mul_zero, neg_zero]

lemma timeRevOp_dickeJm (n : ℕ) : timeRevOp n (dickeJm n) = -dickeJm n := by
  ext u v
  rw [timeRevOp_entry]
  simp only [Matrix.neg_apply, dickeJm, Matrix.of_apply]
  by_cases h : u.1 = v.1 + 1
  · have h' : n - v.1 = (n - u.1) + 1 := by omega
    rw [if_pos h', if_pos h]
    have hmul : (n - (n - u.1)) * (n - u.1 + 1) = (n - v.1) * (v.1 + 1) := by
      have h1 : n - (n - u.1) = v.1 + 1 := by omega
      have h2 : n - u.1 + 1 = n - v.1 := by omega
      rw [h1, h2, mul_comm]
    rw [hmul, h, pow_succ]
    have hsq : (-1 : ℂ) ^ v.1 * (-1 : ℂ) ^ v.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * (-hsq)
  · have h' : n - v.1 ≠ (n - u.1) + 1 := by omega
    rw [if_neg h', if_neg h, mul_zero, neg_zero]

lemma timeRevOp_dickeJz (n : ℕ) : timeRevOp n (dickeJz n) = -dickeJz n := by
  ext u v
  rw [timeRevOp_entry]
  simp only [Matrix.neg_apply, dickeJz, Matrix.of_apply]
  by_cases h : u = v
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hsq : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq, one_mul, Nat.cast_sub (Nat.lt_succ_iff.mp u.2)]
    ring
  · have h' : (⟨n - v.1, by omega⟩ : Fin (n + 1)) ≠ ⟨n - u.1, by omega⟩ := by
      intro he; exact h (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega))
    rw [if_neg h', if_neg h, mul_zero, neg_zero]

/-! ### Adjoint Derivations `adZ, adP, adM` and Complete Orthogonal Basis `{tBasis n l r}` of `Mat_{n+1}(ℂ)` -/

noncomputable def adZ (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  dickeJz n * X - X * dickeJz n

noncomputable def adP (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  dickeJp n * X - X * dickeJp n

noncomputable def adM (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  dickeJm n * X - X * dickeJm n

lemma adZ_add (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adZ n (X + Y) = adZ n X + adZ n Y := by
  unfold adZ; simp only [Matrix.mul_add, Matrix.add_mul]; abel

lemma adP_add (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adP n (X + Y) = adP n X + adP n Y := by
  unfold adP; simp only [Matrix.mul_add, Matrix.add_mul]; abel

lemma adM_add (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adM n (X + Y) = adM n X + adM n Y := by
  unfold adM; simp only [Matrix.mul_add, Matrix.add_mul]; abel

lemma adZ_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adZ n (c • X) = c • adZ n X := by
  unfold adZ; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

lemma adP_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adP n (c • X) = c • adP n X := by
  unfold adP; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

lemma adM_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adM n (c • X) = c • adM n X := by
  unfold adM; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

lemma adZ_mul (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adZ n (X * Y) = adZ n X * Y + X * adZ n Y := by
  unfold adZ; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

lemma adP_mul (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adP n (X * Y) = adP n X * Y + X * adP n Y := by
  unfold adP; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

lemma adM_mul (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adM n (X * Y) = adM n X * Y + X * adM n Y := by
  unfold adM; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

private lemma comm_ad_general {n : ℕ} (A B C X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : A * B - B * A = C) :
    (A * (B * X - X * B) - (B * X - X * B) * A) -
    (B * (A * X - X * A) - (A * X - X * A) * B) = C * X - X * C := by
  have h1 : A * B * X - B * A * X = C * X := by rw [← Matrix.sub_mul, h]
  have h2 : X * (A * B) - X * (B * A) = X * C := by rw [← Matrix.mul_sub, h]
  calc (A * (B * X - X * B) - (B * X - X * B) * A) -
        (B * (A * X - X * A) - (A * X - X * A) * B)
      = (A * B * X - B * A * X) - (X * (A * B) - X * (B * A)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = C * X - X * C := by rw [h1, h2]

lemma comm_adZ_adM (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adZ n (adM n X) - adM n (adZ n X) = -adM n X := by
  unfold adZ adM
  rw [comm_ad_general (dickeJz n) (dickeJm n) (-dickeJm n) X (comm_dickeJz_dickeJm n),
    Matrix.neg_mul, Matrix.mul_neg]
  abel

lemma comm_adP_adM (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adP n (adM n X) - adM n (adP n X) = (2 : ℂ) • adZ n X := by
  unfold adP adM adZ
  rw [comm_ad_general (dickeJp n) (dickeJm n) ((2 : ℂ) • dickeJz n) X (comm_dickeJp_dickeJm n),
    smul_mul_assoc, mul_smul_comm, smul_sub]

lemma adjCasimir_eq_ad (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adjCasimir n X = adZ n (adZ n X) + adZ n X + adM n (adP n X) := by
  have hcas := dickeJ_casimir n
  have hxy : dickeJx n * X * dickeJx n + dickeJy n * X * dickeJy n =
      ((1 : ℂ) / 2) • (dickeJp n * X * dickeJm n + dickeJm n * X * dickeJp n) := by
    unfold dickeJx dickeJy
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, smul_smul]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) *
      ((dickeJp n * X * dickeJp n) u v - (dickeJm n * X * dickeJp n) u v -
       (dickeJp n * X * dickeJm n) u v + (dickeJm n * X * dickeJm n) u v)) * hI
  have hcas_pm : dickeJp n * dickeJm n + dickeJm n * dickeJp n + (2 : ℂ) • (dickeJz n * dickeJz n) =
      (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 := by
    have h1 := congrArg (fun M => (2 : ℂ) • M) hcas
    have hxy_1 : dickeJx n * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * dickeJx n +
        dickeJy n * 1 * dickeJy n =
        ((1 : ℂ) / 2) • (dickeJp n * 1 * dickeJm n + dickeJm n * 1 * dickeJp n) := by
      unfold dickeJx dickeJy
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, smul_smul, mul_one]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((1 / 4 : ℂ) *
        ((dickeJp n * dickeJp n) u v - (dickeJm n * dickeJp n) u v -
         (dickeJp n * dickeJm n) u v + (dickeJm n * dickeJm n) u v)) * hI
    simp only [mul_one] at hxy_1
    rw [hxy_1, smul_add, smul_smul] at h1
    have h2 : (2 : ℂ) * (1 / 2) = 1 := by norm_num
    have h3 : (2 : ℂ) * (((n * (n + 2) : ℕ) : ℂ) / 4) = (((n * (n + 2) : ℕ) : ℂ) / 2) := by ring
    rw [h2, one_smul, smul_smul, h3] at h1
    exact h1
  have hpm := comm_dickeJp_dickeJm n
  have hjmjp : dickeJm n * dickeJp n + dickeJz n * dickeJz n + dickeJz n =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    ext u v
    have h1 := congrFun (congrFun hcas_pm u) v
    have h2 := congrFun (congrFun hpm u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  have hjpjm : dickeJp n * dickeJm n + dickeJz n * dickeJz n - dickeJz n =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    ext u v
    have h1 := congrFun (congrFun hcas_pm u) v
    have h2 := congrFun (congrFun hpm u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  unfold adjCasimir adZ adP adM
  rw [hxy, smul_add, smul_smul]
  have h2half : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [h2half, one_smul]
  have hL : (dickeJm n * dickeJp n + dickeJz n * dickeJz n + dickeJz n) * X =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • X := by
    rw [hjmjp, smul_mul_assoc, one_mul]
  have hR : X * (dickeJp n * dickeJm n + dickeJz n * dickeJz n - dickeJz n) =
      (((n * (n + 2) : ℕ) : ℂ) / 4) • X := by
    rw [hjpjm, mul_smul_comm, mul_one]
  have hLR : (dickeJm n * dickeJp n + dickeJz n * dickeJz n + dickeJz n) * X +
      X * (dickeJp n * dickeJm n + dickeJz n * dickeJz n - dickeJz n) =
      (((n * (n + 2) : ℕ) : ℂ) / 2) • X := by
    rw [hL, hR, ← add_smul]; congr 1; ring
  rw [← hLR]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    two_smul]
  abel

lemma hsInner_adM_eq_adP (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (adM n Y) = hsInner (adP n X) Y := by
  unfold hsInner adM adP
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, dickeJp_conjTranspose, Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  · calc Matrix.trace (Xᴴ * (dickeJm n * Y))
        = Matrix.trace ((Xᴴ * dickeJm n) * Y) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Xᴴ * dickeJm n) * Y) := rfl
  · calc Matrix.trace (Xᴴ * (Y * dickeJm n))
        = Matrix.trace ((Xᴴ * Y) * dickeJm n) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (dickeJm n * (Xᴴ * Y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (dickeJm n * Xᴴ * Y) := by rw [Matrix.mul_assoc]

lemma hsInner_adZ_symm (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (adZ n Y) = hsInner (adZ n X) Y := by
  unfold hsInner adZ
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, dickeJz_conjTranspose, Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma timeRevOp_adM (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    timeRevOp n (adM n X) = adM n (timeRevOp n X) := by
  unfold adM
  rw [timeRevOp_sub, timeRevOp_mul, timeRevOp_mul, timeRevOp_dickeJm,
    Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Explicit orthogonal spherical-tensor ladder basis `tBasis n l r := adM^[r] ((dickeJp n)^l)`. -/
noncomputable def tBasis (n : ℕ) (l : Fin (n + 1)) (r : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (adM n)^[r] ((dickeJp n) ^ l.1)

lemma dickeJp_pow_ne_zero (n : ℕ) (l : Fin (n + 1)) : (dickeJp n) ^ l.1 ≠ 0 := by
  have hentry : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ c : ℝ, 0 < c ∧ ((dickeJp n) ^ k) ⟨0, Nat.zero_lt_succ n⟩ ⟨k, by omega⟩ = (c : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨1, by norm_num, ?_⟩
      simp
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
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceIte, j₀]
          rw [hck]
          simp only [dickeJp, Matrix.of_apply, ↓reduceIte]
        · have hj' : k + 1 ≠ j.1 + 1 := fun h => hj (Fin.ext (by dsimp [j₀]; omega))
          simp only [hj, ↓reduceIte, dickeJp, Matrix.of_apply, hj', mul_zero]
      rw [Finset.sum_congr rfl (fun j _ => hcongr j), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      push_cast; rfl
  obtain ⟨c, hcpos, hc⟩ := hentry l.1 (Nat.lt_succ_iff.mp l.2)
  intro h0
  have hzero := congrFun (congrFun h0 ⟨0, Nat.zero_lt_succ n⟩) ⟨l.1, l.2⟩
  rw [hc, Matrix.zero_apply] at hzero
  have : c = 0 := by exact_mod_cast hzero
  linarith

lemma adZ_dickeJp_pow (n k : ℕ) : adZ n ((dickeJp n) ^ k) = (k : ℂ) • (dickeJp n) ^ k := by
  induction k with
  | zero => unfold adZ; simp
  | succ k ih =>
    rw [pow_succ', adZ_mul, ih, mul_smul_comm]
    have h1 : adZ n (dickeJp n) = dickeJp n := comm_dickeJz_dickeJp n
    rw [h1, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm (dickeJp n * dickeJp n ^ k)]

lemma adP_dickeJp_pow (n k : ℕ) : adP n ((dickeJp n) ^ k) = 0 := by
  induction k with
  | zero => unfold adP; simp
  | succ k ih =>
    rw [pow_succ', adP_mul, ih, mul_zero, add_zero]
    unfold adP; rw [sub_self, zero_mul]

lemma adZ_tBasis (n : ℕ) (l : Fin (n + 1)) (r : ℕ) :
    adZ n (tBasis n l r) = ((l.1 : ℂ) - (r : ℂ)) • tBasis n l r := by
  induction r with
  | zero => simpa [tBasis] using adZ_dickeJp_pow n l.1
  | succ r ih =>
    unfold tBasis
    rw [Function.iterate_succ_apply']
    change adZ n (adM n (tBasis n l r)) = _
    have hc := comm_adZ_adM n (tBasis n l r)
    have hstep : adZ n (adM n (tBasis n l r)) = adM n (adZ n (tBasis n l r)) - adM n (tBasis n l r) := by
      calc adZ n (adM n (tBasis n l r))
          = adM n (adZ n (tBasis n l r)) + (adZ n (adM n (tBasis n l r)) - adM n (adZ n (tBasis n l r))) := by abel
        _ = adM n (adZ n (tBasis n l r)) - adM n (tBasis n l r) := by rw [hc]; abel
    rw [hstep, ih, adM_smul]
    have : (((l.1 : ℂ) - (r : ℂ)) • adM n (tBasis n l r)) - adM n (tBasis n l r) =
        ((l.1 : ℂ) - ((r + 1 : ℕ) : ℂ)) • adM n (tBasis n l r) := by
      rw [Nat.cast_add, Nat.cast_one, sub_smul, sub_smul, add_smul, one_smul]; abel
    exact this

lemma adP_tBasis_succ (n : ℕ) (l : Fin (n + 1)) (r : ℕ) :
    adP n (tBasis n l (r + 1)) = (((r + 1 : ℂ) * (2 * (l.1 : ℂ) - (r : ℂ))) • tBasis n l r) := by
  induction r with
  | zero =>
    unfold tBasis
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, zero_add,
      sub_zero, one_mul]
    have hc := comm_adP_adM n ((dickeJp n) ^ l.1)
    have hstep : adP n (adM n ((dickeJp n) ^ l.1)) =
        adM n (adP n ((dickeJp n) ^ l.1)) + (2 : ℂ) • adZ n ((dickeJp n) ^ l.1) := by
      calc adP n (adM n ((dickeJp n) ^ l.1))
          = adM n (adP n ((dickeJp n) ^ l.1)) + (adP n (adM n ((dickeJp n) ^ l.1)) - adM n (adP n ((dickeJp n) ^ l.1))) := by abel
        _ = adM n (adP n ((dickeJp n) ^ l.1)) + (2 : ℂ) • adZ n ((dickeJp n) ^ l.1) := by rw [hc]
    rw [hstep, adP_dickeJp_pow, show adM n 0 = 0 by unfold adM; simp, zero_add, adZ_dickeJp_pow, smul_smul]
  | succ r ih =>
    have hstep1 : tBasis n l (r + 2) = adM n (tBasis n l (r + 1)) := by
      unfold tBasis; rw [Function.iterate_succ_apply']
    have hstep0 : tBasis n l (r + 1) = adM n (tBasis n l r) := by
      unfold tBasis; rw [Function.iterate_succ_apply']
    have hc := comm_adP_adM n (tBasis n l (r + 1))
    have hstep : adP n (adM n (tBasis n l (r + 1))) =
        adM n (adP n (tBasis n l (r + 1))) + (2 : ℂ) • adZ n (tBasis n l (r + 1)) := by
      calc adP n (adM n (tBasis n l (r + 1)))
          = adM n (adP n (tBasis n l (r + 1))) + (adP n (adM n (tBasis n l (r + 1))) - adM n (adP n (tBasis n l (r + 1)))) := by abel
        _ = adM n (adP n (tBasis n l (r + 1))) + (2 : ℂ) • adZ n (tBasis n l (r + 1)) := by rw [hc]
    rw [hstep1, hstep, ih, adM_smul, ← hstep0, adZ_tBasis, smul_smul, ← add_smul]
    congr 1; push_cast; ring

lemma adjCasimir_tBasis (n : ℕ) (l : Fin (n + 1)) (r : ℕ) :
    adjCasimir n (tBasis n l r) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • tBasis n l r := by
  rw [adjCasimir_eq_ad]
  cases r with
  | zero =>
    unfold tBasis
    simp only [Function.iterate_zero, id_eq]
    rw [adZ_dickeJp_pow, adZ_smul, adZ_dickeJp_pow, adP_dickeJp_pow,
      show adM n 0 = 0 by unfold adM; simp, add_zero, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  | succ r =>
    rw [adZ_tBasis, adZ_smul, adZ_tBasis, adP_tBasis_succ, adM_smul]
    have hstep : adM n (tBasis n l r) = tBasis n l (r + 1) := by
      unfold tBasis; rw [Function.iterate_succ_apply']
    rw [hstep, smul_smul, ← add_smul, ← add_smul]
    congr 1; push_cast; ring

lemma hsInner_self_eq_zero {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : hsInner X X = 0) : X = 0 := by
  have hre : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Complex.normSq (X j i)) = 0 := by
    have h0 := congrArg Complex.reAddGroupHom h
    have hexp : hsInner X X = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((Complex.normSq (X j i) : ℝ) : ℂ) := by
      unfold hsInner
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hexp, map_sum] at h0
    have h1 : ∀ i : Fin (n + 1),
        Complex.reAddGroupHom (∑ j : Fin (n + 1), ((Complex.normSq (X j i) : ℝ) : ℂ)) =
        ∑ j : Fin (n + 1), Complex.normSq (X j i) := by
      intro i; rw [map_sum]; exact Finset.sum_congr rfl (fun j _ => Complex.ofReal_re _)
    simp_rw [h1] at h0
    simpa using h0
  ext j i
  have houter : (∑ j' : Fin (n + 1), Complex.normSq (X j' i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp
      hre i (Finset.mem_univ i)
  have hinner : Complex.normSq (X j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      houter j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hinner

lemma tBasis_ne_zero (n : ℕ) (l : Fin (n + 1)) (r : ℕ) (hr : r ≤ 2 * l.1) :
    tBasis n l r ≠ 0 := by
  induction r with
  | zero => simpa [tBasis] using dickeJp_pow_ne_zero n l
  | succ r ih =>
    intro h0
    have hinner : hsInner (tBasis n l (r + 1)) (tBasis n l (r + 1)) = 0 := by
      rw [h0]; unfold hsInner; simp
    have hstep : tBasis n l (r + 1) = adM n (tBasis n l r) := by
      unfold tBasis; rw [Function.iterate_succ_apply']
    conv_lhs at hinner => arg 2; rw [hstep]
    rw [hsInner_adM_eq_adP, adP_tBasis_succ] at hinner
    have hpull : hsInner (((r + 1 : ℂ) * (2 * (l.1 : ℂ) - (r : ℂ))) • tBasis n l r) (tBasis n l r) =
        star ((r + 1 : ℂ) * (2 * (l.1 : ℂ) - (r : ℂ))) * hsInner (tBasis n l r) (tBasis n l r) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [hpull] at hinner
    have hne : star ((r + 1 : ℂ) * (2 * (l.1 : ℂ) - (r : ℂ))) ≠ 0 := by
      intro hc
      have hc' : (r + 1 : ℂ) * (2 * (l.1 : ℂ) - (r : ℂ)) = 0 := by
        have := congrArg star hc; simpa using this
      rcases mul_eq_zero.mp hc' with h1 | h2
      · have h1' : ((r + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h1
        exact Nat.succ_ne_zero r (Nat.cast_eq_zero.mp h1')
      · have h2' : ((2 * l.1 : ℕ) : ℂ) = (r : ℂ) := by push_cast; linear_combination h2
        have : 2 * l.1 = r := Nat.cast_injective h2'
        omega
    exact ih (by omega) (hsInner_self_eq_zero ((mul_eq_zero.mp hinner).resolve_left hne))

lemma tBasis_orthogonal (n : ℕ) (p q : LadderIdx n) (hne : p ≠ q) :
    hsInner (tBasis n p.1 p.2.1) (tBasis n q.1 q.2.1) = 0 := by
  rcases p with ⟨pl, pr⟩; rcases q with ⟨ql, qr⟩; dsimp only
  by_cases hl : pl = ql
  · subst hl
    have hr : pr.1 ≠ qr.1 := fun h => hne (by congr; exact Fin.ext h)
    have h1 := hsInner_adZ_symm n (tBasis n pl pr.1) (tBasis n pl qr.1)
    rw [adZ_tBasis, adZ_tBasis] at h1
    have hL : hsInner (tBasis n pl pr.1) (((pl.1 : ℂ) - (qr.1 : ℂ)) • tBasis n pl qr.1) =
        ((pl.1 : ℂ) - (qr.1 : ℂ)) * hsInner (tBasis n pl pr.1) (tBasis n pl qr.1) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((pl.1 : ℂ) - (pr.1 : ℂ)) • tBasis n pl pr.1) (tBasis n pl qr.1) =
        ((pl.1 : ℂ) - (pr.1 : ℂ)) * hsInner (tBasis n pl pr.1) (tBasis n pl qr.1) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      simp [star_sub]
    rw [hL, hR] at h1
    have hdiff : ((pl.1 : ℂ) - (qr.1 : ℂ)) - ((pl.1 : ℂ) - (pr.1 : ℂ)) ≠ 0 := by
      intro hc; exact hr (Nat.cast_injective (by linear_combination hc : (pr.1 : ℂ) = (qr.1 : ℂ)))
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff
  · have h1 := hsInner_adjCasimir_symm (tBasis n pl pr.1) (tBasis n ql qr.1)
    rw [adjCasimir_tBasis, adjCasimir_tBasis] at h1
    have hL : hsInner (tBasis n pl pr.1) (((ql.1 * (ql.1 + 1) : ℕ) : ℂ) • tBasis n ql qr.1) =
        ((ql.1 * (ql.1 + 1) : ℕ) : ℂ) * hsInner (tBasis n pl pr.1) (tBasis n ql qr.1) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((pl.1 * (pl.1 + 1) : ℕ) : ℂ) • tBasis n pl pr.1) (tBasis n ql qr.1) =
        ((pl.1 * (pl.1 + 1) : ℕ) : ℂ) * hsInner (tBasis n pl pr.1) (tBasis n ql qr.1) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      simp
    rw [hL, hR] at h1
    have hdiff : ((ql.1 * (ql.1 + 1) : ℕ) : ℂ) - ((pl.1 * (pl.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : ql.1 * (ql.1 + 1) = pl.1 * (pl.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hl (Fin.ext (by nlinarith))
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff

lemma tBasis_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (fun idx : LadderIdx n => tBasis n idx.1 idx.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  have hinner : hsInner (tBasis n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • tBasis n j.1 j.2.1) = 0 := by
    rw [hg]; unfold hsInner; simp
  have hexp : hsInner (tBasis n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • tBasis n j.1 j.2.1) =
      ∑ j : LadderIdx n, g j * hsInner (tBasis n idx.1 idx.2.1) (tBasis n j.1 j.2.1) := by
    unfold hsInner
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul])
  rw [hexp] at hinner
  rw [Finset.sum_eq_single idx
      (fun j _ hne => by rw [tBasis_orthogonal n idx j (Ne.symm hne), mul_zero])
      (fun hm => (hm (Finset.mem_univ idx)).elim)] at hinner
  have hne : hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) ≠ 0 :=
    fun hz => tBasis_ne_zero n idx.1 idx.2.1 (by omega) (hsInner_self_eq_zero hz)
  exact (mul_eq_zero.mp hinner).resolve_right hne

/-- Every matrix `X` in the `l(l + 1)`-eigenspace of `adjCasimir n` is a `ℂ`-linear combination
of `{tBasis n l r : r : Fin (2 * l + 1)}`. -/
lemma mem_span_tBasis_of_adjCasimir_eig {n : ℕ} {l : Fin (n + 1)}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (heig : adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) :
    ∃ c : Fin (2 * l.1 + 1) → ℂ, X = ∑ r : Fin (2 * l.1 + 1), c r • tBasis n l r.1 := by
  have hcard : Fintype.card (LadderIdx n) = Module.finrank ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [card_ladderIdx, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  let b := basisOfLinearIndependentOfCardEqFinrank (tBasis_linearIndependent n) hcard
  have hrep : X = ∑ idx : LadderIdx n, b.repr X idx • tBasis n idx.1 idx.2.1 := by
    simpa [b] using (b.sum_repr X).symm
  have hzero_other : ∀ idx : LadderIdx n, idx.1 ≠ l → b.repr X idx = 0 := by
    intro idx hne
    have h1 := hsInner_adjCasimir_symm (tBasis n idx.1 idx.2.1) X
    rw [heig, adjCasimir_tBasis] at h1
    have hL : hsInner (tBasis n idx.1 idx.2.1) (((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) =
        ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (tBasis n idx.1 idx.2.1) X := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((idx.1.1 * (idx.1.1 + 1) : ℕ) : ℂ) • tBasis n idx.1 idx.2.1) X =
        ((idx.1.1 * (idx.1.1 + 1) : ℕ) : ℂ) * hsInner (tBasis n idx.1 idx.2.1) X := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; simp
    rw [hL, hR] at h1
    have hdiff : ((l.1 * (l.1 + 1) : ℕ) : ℂ) - ((idx.1.1 * (idx.1.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : l.1 * (l.1 + 1) = idx.1.1 * (idx.1.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hne (Fin.ext (by nlinarith))
    have horth : hsInner (tBasis n idx.1 idx.2.1) X = 0 :=
      (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff
    have hexp : hsInner (tBasis n idx.1 idx.2.1) X =
        b.repr X idx * hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) := by
      conv_lhs => rw [hrep]
      unfold hsInner
      rw [Finset.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single idx]
      · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      · intro j _ hnej
        rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        change b.repr X j * hsInner (tBasis n idx.1 idx.2.1) (tBasis n j.1 j.2.1) = 0
        rw [tBasis_orthogonal n idx j (Ne.symm hnej), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ idx)).elim
    rw [hexp] at horth
    have hne0 : hsInner (tBasis n idx.1 idx.2.1) (tBasis n idx.1 idx.2.1) ≠ 0 :=
      fun hz => tBasis_ne_zero n idx.1 idx.2.1 (by omega) (hsInner_self_eq_zero hz)
    exact (mul_eq_zero.mp horth).resolve_right hne0
  refine ⟨fun r => b.repr X ⟨l, r⟩, ?_⟩
  conv_lhs => rw [hrep, Fintype.sum_sigma]
  exact Finset.sum_eq_single l
    (fun l' _ hne => Finset.sum_eq_zero (fun r _ => by rw [hzero_other ⟨l', r⟩ hne, zero_smul]))
    (fun hm => (hm (Finset.mem_univ l)).elim)

/-- **Theorem 1 (`timeRev_eq_of_adjCasimir_eig`)**: Every matrix in the `l(l + 1)`-eigenspace
of `adjCasimir n` has exact time-reversal parity `(-1)^l`. -/
theorem timeRev_eq_of_adjCasimir_eig {n : ℕ} {l : Fin (n + 1)}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (heig : adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) :
    timeRevOp n X = ((-1 : ℂ) ^ l.1) • X := by
  have ht_basis : ∀ r : ℕ, timeRevOp n (tBasis n l r) = ((-1 : ℂ) ^ l.1) • tBasis n l r := by
    intro r
    induction r with
    | zero =>
      unfold tBasis
      simp only [Function.iterate_zero, id_eq]
      have hpow : ∀ k : ℕ, timeRevOp n ((dickeJp n) ^ k) = ((-1 : ℂ) ^ k) • (dickeJp n) ^ k := by
        intro k
        induction k with
        | zero => simp [timeRevOp_one]
        | succ k ih =>
          rw [pow_succ, timeRevOp_mul, timeRevOp_dickeJp, ih, mul_smul_comm, Matrix.neg_mul,
            smul_neg, ← neg_smul, pow_succ, mul_neg_one, ← pow_succ', pow_succ]
      exact hpow l.1
    | succ r ih =>
      have hstep : tBasis n l (r + 1) = adM n (tBasis n l r) := by
        unfold tBasis; rw [Function.iterate_succ_apply']
      rw [hstep, timeRevOp_adM, ih, adM_smul]
  obtain ⟨c, rfl⟩ := mem_span_tBasis_of_adjCasimir_eig heig
  have hsum : ∀ (s : Finset (Fin (2 * l.1 + 1))),
      timeRevOp n (∑ r ∈ s, c r • tBasis n l r.1) = ∑ r ∈ s, timeRevOp n (c r • tBasis n l r.1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => unfold timeRevOp; simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, timeRevOp_add, ih]
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [timeRevOp_smul, ht_basis r.1, smul_comm]

/-- Helper: `HasPauliWeightLe` is closed under addition, scalar multiplication, and weakening `w₁ ≤ w₂`. -/
lemma hasPauliWeightLe_mono {n w₁ w₂ : ℕ} (h : w₁ ≤ w₂)
    {T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (hT : HasPauliWeightLe w₁ T) : HasPauliWeightLe w₂ T := by
  rcases hT with ⟨l, hl, hTeq⟩
  exact ⟨l, fun p hp => le_trans (hl p hp) h, hTeq⟩

lemma hasPauliWeightLe_add {n w : ℕ}
    {T₁ T₂ : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (h₁ : HasPauliWeightLe w T₁) (h₂ : HasPauliWeightLe w T₂) :
    HasPauliWeightLe w (fun c x => T₁ c x + T₂ c x) := by
  rcases h₁ with ⟨l₁, hl₁, hT₁⟩
  rcases h₂ with ⟨l₂, hl₂, hT₂⟩
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hl₁ p h
    · exact hl₂ p h
  · intro c x
    simp [hT₁, hT₂, List.map_append, List.sum_append]

lemma hasPauliWeightLe_smul {n w : ℕ} (a : ℂ)
    {T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (hT : HasPauliWeightLe w T) :
    HasPauliWeightLe w (fun c x => a * T c x) := by
  rcases hT with ⟨l, hl, hTeq⟩
  refine ⟨l.map (fun p => (a * p.1, p.2)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hl q hq
  · intro c x
    dsimp only
    rw [hTeq, List.map_map]
    have hmul : ∀ ys : List (ℂ × (Fin n → Pauli)),
        a * (ys.map (fun p => p.1 * applyPauli p.2 c x)).sum =
        (ys.map (fun p => (a * p.1) * applyPauli p.2 c x)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, mul_assoc]
    exact hmul l

/-- Every matrix `tBasis n l r` is intertwined with a Pauli operator of weight `≤ l`. -/
lemma tBasis_hasPauliWeightLe (n : ℕ) (l : Fin (n + 1)) (r : ℕ) :
    ∃ T, HasPauliWeightLe l.1 T ∧ ∀ u : Fin (n + 1) → ℂ, T (dickeEmbed u) = dickeEmbed ((tBasis n l r).mulVec u) := by
  have hJp_eq : dickeJp n = dickeJx n + Complex.I • dickeJy n := by
    unfold dickeJx dickeJy
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 2 : ℂ) * (dickeJp n u v - dickeJm n u v)) * hI
  have hJm_eq : dickeJm n = dickeJx n - Complex.I • dickeJy n := by
    unfold dickeJx dickeJy
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 / 2 : ℂ) * (dickeJp n u v - dickeJm n u v)) * hI
  have hJ_inter : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (A = dickeJx n ∨ A = dickeJy n ∨ A = dickeJz n) →
      ∃ T, HasPauliWeightLe 1 T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed (A.mulVec u) := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨collectiveSpin Pauli.X, hasPauliWeightLe_single Pauli.X, collectiveSpin_X_dickeEmbed⟩
    · exact ⟨collectiveSpin Pauli.Y, hasPauliWeightLe_single Pauli.Y, collectiveSpin_Y_dickeEmbed⟩
    · exact ⟨collectiveSpin Pauli.Z, hasPauliWeightLe_single Pauli.Z, collectiveSpin_Z_dickeEmbed⟩
  have hJp_inter : ∃ T, HasPauliWeightLe 1 T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed ((dickeJp n).mulVec u) := by
    refine ⟨fun c x => collectiveSpin Pauli.X c x + Complex.I * collectiveSpin Pauli.Y c x,
      hasPauliWeightLe_add (hasPauliWeightLe_single Pauli.X)
        (hasPauliWeightLe_smul Complex.I (hasPauliWeightLe_single Pauli.Y)), fun u => ?_⟩
    funext x
    dsimp only
    rw [collectiveSpin_X_dickeEmbed, collectiveSpin_Y_dickeEmbed, hJp_eq]
    unfold dickeEmbed
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hJz_inter : ∃ T, HasPauliWeightLe 1 T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed ((dickeJz n).mulVec u) :=
    hJ_inter _ (Or.inr (Or.inr rfl))
  have hJm_inter : ∃ T, HasPauliWeightLe 1 T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed ((dickeJm n).mulVec u) := by
    refine ⟨fun c x => collectiveSpin Pauli.X c x + (-Complex.I) * collectiveSpin Pauli.Y c x,
      hasPauliWeightLe_add (hasPauliWeightLe_single Pauli.X)
        (hasPauliWeightLe_smul (-Complex.I) (hasPauliWeightLe_single Pauli.Y)), fun u => ?_⟩
    funext x
    dsimp only
    rw [collectiveSpin_X_dickeEmbed, collectiveSpin_Y_dickeEmbed, hJm_eq]
    unfold dickeEmbed
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let isDegLe (k : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
    ∃ (ls : List (ℂ × List (Fin 3))),
      (∀ p ∈ ls, p.2.length ≤ k) ∧
      M = (ls.map (fun p => p.1 • (p.2.map (fun i =>
        if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)).prod)).sum
  have hdeg_inter : ∀ k M, isDegLe k M →
      ∃ T, HasPauliWeightLe k T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed (M.mulVec u) := by
    rintro k M ⟨ls, hlen, rfl⟩
    induction ls with
    | nil =>
      refine ⟨fun _ _ => 0, ⟨[], by simp, fun _ _ => by simp⟩, fun u => ?_⟩
      funext x; simp [dickeEmbed]
    | cons p ls ih =>
      obtain ⟨T_rest, hTw_rest, hTint_rest⟩ := ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
      have hprod_inter : ∀ (xs : List (Fin 3)),
          ∃ T, HasPauliWeightLe xs.length T ∧
            ∀ u, T (dickeEmbed u) = dickeEmbed (((xs.map (fun i =>
              if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)).prod).mulVec u) := by
        intro xs
        induction xs with
        | nil => exact ⟨id, hasPauliWeightLe_id, fun u => by simp⟩
        | cons i xs ihx =>
          obtain ⟨T_xs, hTw_xs, hTint_xs⟩ := ihx
          have hi : ∃ Ti, HasPauliWeightLe 1 Ti ∧
              ∀ u, Ti (dickeEmbed u) = dickeEmbed ((if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n).mulVec u) := by
            fin_cases i
            · simpa using hJp_inter
            · simpa using hJm_inter
            · simpa using hJz_inter
          obtain ⟨Ti, hTi_w, hTi_int⟩ := hi
          refine ⟨Ti ∘ T_xs, ?_, fun u => ?_⟩
          · rw [List.length_cons, Nat.add_comm]
            exact hasPauliWeightLe_comp hTi_w hTw_xs
          · simp only [Function.comp_apply, hTint_xs, hTi_int, List.map_cons, List.prod_cons,
              Matrix.mulVec_mulVec]
      obtain ⟨Tp, hTp_w, hTp_int⟩ := hprod_inter p.2
      have hTp_wk : HasPauliWeightLe k Tp := hasPauliWeightLe_mono (hlen p List.mem_cons_self) hTp_w
      refine ⟨fun c x => p.1 * Tp c x + T_rest c x,
        hasPauliWeightLe_add (hasPauliWeightLe_smul p.1 hTp_wk) hTw_rest, fun u => ?_⟩
      funext x
      dsimp only
      rw [hTp_int, hTint_rest]
      unfold dickeEmbed
      simp only [List.map_cons, List.sum_cons, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hdeg_add : ∀ k M₁ M₂, isDegLe k M₁ → isDegLe k M₂ → isDegLe k (M₁ + M₂) := by
    rintro k M₁ M₂ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    exact ⟨l₁ ++ l₂, fun p hp => (List.mem_append.mp hp).elim (h₁ p) (h₂ p),
      by simp [List.map_append, List.sum_append]⟩
  have hdeg_smul : ∀ k (c : ℂ) M, isDegLe k M → isDegLe k (c • M) := by
    rintro k c M ⟨ls, hls, rfl⟩
    refine ⟨ls.map (fun p => (c * p.1, p.2)), fun p hp => ?_, ?_⟩
    · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hls q hq
    · clear hls
      induction ls with
      | nil => simp
      | cons p ls ih => simp only [List.map_cons, List.sum_cons, smul_add, smul_smul, ih]
  have hdeg_adM_single : ∀ i : Fin 3,
      isDegLe 1 (adM n (if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)) := by
    intro i
    fin_cases i
    · have h : adM n (dickeJp n) = (-2 : ℂ) • dickeJz n := by
        unfold adM
        have hpm := comm_dickeJp_dickeJm n
        calc dickeJm n * dickeJp n - dickeJp n * dickeJm n
            = -(dickeJp n * dickeJm n - dickeJm n * dickeJp n) := by abel
          _ = (-2 : ℂ) • dickeJz n := by rw [hpm, neg_smul]
      refine ⟨[(-2, [⟨2, by omega⟩])], by simp, ?_⟩
      simpa using h
    · have h : adM n (dickeJm n) = 0 := by unfold adM; exact sub_self _
      refine ⟨[], by simp, ?_⟩
      simpa using h
    · have h : adM n (dickeJz n) = dickeJm n := by
        unfold adM
        have hzm := comm_dickeJz_dickeJm n
        calc dickeJm n * dickeJz n - dickeJz n * dickeJm n
            = -(dickeJz n * dickeJm n - dickeJm n * dickeJz n) := by abel
          _ = dickeJm n := by rw [hzm, neg_neg]
      refine ⟨[(1, [⟨1, by omega⟩])], by simp, ?_⟩
      simpa using h
  have hdeg_mul : ∀ k₁ k₂ M₁ M₂, isDegLe k₁ M₁ → isDegLe k₂ M₂ → isDegLe (k₁ + k₂) (M₁ * M₂) := by
    rintro k₁ k₂ M₁ M₂ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁.flatMap (fun p₁ => l₂.map (fun p₂ => (p₁.1 * p₂.1, p₁.2 ++ p₂.2))), ?_, ?_⟩
    · intro p hp
      rcases List.mem_flatMap.mp hp with ⟨p₁, hp₁, hp'⟩
      rcases List.mem_map.mp hp' with ⟨p₂, hp₂, rfl⟩
      rw [List.length_append]
      exact Nat.add_le_add (h₁ p₁ hp₁) (h₂ p₂ hp₂)
    · clear h₁ h₂
      induction l₁ with
      | nil => simp
      | cons p₁ l₁ ih₁ =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_mul, List.flatMap_cons, List.map_append,
          List.sum_append]
        refine congrArg₂ (· + ·) ?_ ih₁
        clear ih₁
        induction l₂ with
        | nil => simp
        | cons p₂ l₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons, Matrix.mul_add, List.map_append,
            List.prod_append]
          refine congrArg₂ (· + ·) ?_ ih₂
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hdeg_adM : ∀ k M, isDegLe k M → isDegLe k (adM n M) := by
    rintro k M ⟨ls, hls, rfl⟩
    induction ls with
    | nil => refine ⟨[], by simp, by unfold adM; simp⟩
    | cons p ls ih =>
      simp only [List.map_cons, List.sum_cons, adM_add, adM_smul]
      refine hdeg_add k _ _ (hdeg_smul k p.1 _ ?_) (ih (fun q hq => hls q (List.mem_cons_of_mem _ hq)))
      have hp_len : p.2.length ≤ k := hls p List.mem_cons_self
      have hprod_adM : ∀ xs : List (Fin 3), isDegLe xs.length
          (adM n (xs.map (fun i => if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)).prod) := by
        intro xs
        induction xs with
        | nil => refine ⟨[], by simp, by unfold adM; simp⟩
        | cons i xs ihx =>
          simp only [List.map_cons, List.prod_cons, adM_mul, List.length_cons]
          have hxs_deg : isDegLe xs.length
              (xs.map (fun i => if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)).prod :=
            ⟨[(1, xs)], by simp, by simp⟩
          have hi_deg : isDegLe 1 (if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n) :=
            ⟨[(1, [i])], by simp, by simp⟩
          rw [Nat.add_comm]
          exact hdeg_add (1 + xs.length) _ _
            (hdeg_mul 1 xs.length _ _ (hdeg_adM_single i) hxs_deg)
            (hdeg_mul 1 xs.length _ _ hi_deg ihx)
      rcases hprod_adM p.2 with ⟨ls', hls', heq⟩
      exact ⟨ls', fun q hq => le_trans (hls' q hq) hp_len, heq⟩
  have hdeg_top : isDegLe l.1 ((dickeJp n) ^ l.1) := by
    refine ⟨[(1, List.replicate l.1 ⟨0, by omega⟩)], by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
    have hrep : ∀ k : ℕ, ((List.replicate k (⟨0, by omega⟩ : Fin 3)).map
        (fun i => if i = 0 then dickeJp n else if i = 1 then dickeJm n else dickeJz n)).prod =
        (dickeJp n) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ, pow_succ']
    rw [hrep]
  have hdeg_tBasis : isDegLe l.1 (tBasis n l r) := by
    induction r with
    | zero => simpa [tBasis] using hdeg_top
    | succ r ih =>
      have hstep : tBasis n l (r + 1) = adM n (tBasis n l r) := by
        unfold tBasis; rw [Function.iterate_succ_apply']
      rw [hstep]
      exact hdeg_adM l.1 _ ih
  exact hdeg_inter l.1 _ hdeg_tBasis

/-- **Theorem 2 (`kl_of_adjCasimir_eig`)**: Any `X` in the `l(l + 1)`-eigenspace of `adjCasimir n`
with `l ≤ 2 * t` satisfies Knill–Laflamme scalar compression on any `IsAdmissiblePICode n t`. -/
theorem kl_of_adjCasimir_eig {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    {l : Fin (n + 1)} (hl : l.1 ≤ 2 * t)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (heig : adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) :
    ∃ lam : ℂ, ∀ a b : Fin 2, vecInner (v a) (X.mulVec (v b)) = if a = b then lam else 0 := by
  obtain ⟨c, rfl⟩ := mem_span_tBasis_of_adjCasimir_eig heig
  have hterm : ∀ r : Fin (2 * l.1 + 1),
      ∃ lam : ℂ, ∀ a b : Fin 2,
        vecInner (v a) ((tBasis n l r.1).mulVec (v b)) = if a = b then lam else 0 := by
    intro r
    obtain ⟨T, hTw, hTint⟩ := tBasis_hasPauliWeightLe n l r.1
    obtain ⟨lam, hlam⟩ := kl_of_hasPauliWeightLe code hl hTw
    refine ⟨lam, fun a b => ?_⟩
    unfold vecInner
    rw [← dickeEmbed_innerProd, ← hTint, hv a, hv b, hlam a b]
  choose lams hlams using hterm
  refine ⟨∑ r : Fin (2 * l.1 + 1), c r * lams r, fun a b => ?_⟩
  have hmul : (∑ r : Fin (2 * l.1 + 1), c r • tBasis n l r.1).mulVec (v b) =
      ∑ r : Fin (2 * l.1 + 1), c r • (tBasis n l r.1).mulVec (v b) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hmul]
  unfold vecInner
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ r : Fin (2 * l.1 + 1),
      (∑ i : Fin (n + 1), star (v a i) * (c r * (tBasis n l r.1).mulVec (v b) i)) =
      c r * (if a = b then lams r else 0) := by
    intro r
    rw [← hlams r a b]
    unfold vecInner
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hstep]
  by_cases hab : a = b <;> simp [hab]

end PIQEC.Lower.ThreeCopy
