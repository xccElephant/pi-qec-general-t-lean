import PIQEC.Lower.SpinCasimir
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 2-Copy Casimir Spectral Projectors and Pauli-Power Compression

Constructs on `V ⊗ V` (`TwoCopyIdx n := Fin (n + 1) × Fin (n + 1)`):
1. Explicit Kronecker product `kron`, `swapMat`, total spin operators `Sx, Sy, Sz, Sp, Sm`,
   Heisenberg interaction `heisH`, and Casimir `casimirS2`.
2. Explicit highest-weight vectors `hwVec n a` and orthogonal ladder basis `ladderVec n a r`
   spanning `V ⊗ V`.
3. Spectral projectors `spinProj n a` (`Π_a`, `a = 0..n`) with exact orthogonality,
   completeness, Hermiticity, Casimir eigenvalue `a(a + 1)`, and `SWAP` parity `(-1)^{n - a}`.
4. Knill–Laflamme compression for powers `(casimirS2 n)^k` (`k ≤ 2 * t`):
   `Tr((P ⊗ P) (SWAP * (casimirS2 n)^k)) = (1 / 2) * Tr((P ⊗ P) (casimirS2 n)^k)`.
-/

namespace PIQEC.Lower

open Matrix

/-- Explicit Kronecker product on `ι × ι`. -/
def kron {ι : Type*} (A B : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k₂ _ => by ring)

lemma kron_one {ι : Type*} [DecidableEq ι] :
    kron (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

lemma kron_conjTranspose {ι : Type*} (A B : Matrix ι ι ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, kron, Matrix.of_apply, star_mul']

lemma kron_add_left {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron (A + B) C = kron A C + kron B C := by
  ext p q; simp [kron, add_mul]

lemma kron_add_right {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron A (B + C) = kron A B + kron A C := by
  ext p q; simp [kron, mul_add]

lemma kron_sub_left {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron (A - B) C = kron A C - kron B C := by
  ext p q; simp [kron, sub_mul]

lemma kron_sub_right {ι : Type*} (A B C : Matrix ι ι ℂ) :
    kron A (B - C) = kron A B - kron A C := by
  ext p q; simp [kron, mul_sub]

lemma kron_smul_left {ι : Type*} (c : ℂ) (A B : Matrix ι ι ℂ) :
    kron (c • A) B = c • kron A B := by
  ext p q; simp [kron, mul_assoc]

lemma kron_smul_right {ι : Type*} (c : ℂ) (A B : Matrix ι ι ℂ) :
    kron A (c • B) = c • kron A B := by
  ext p q; simp [kron]; ring

lemma kron_trace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (kron A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

/-- Swap operator `SWAP |u, v⟩ = |v, u⟩` on `ι × ι`. -/
def swapMat (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

lemma swapMat_conjTranspose (ι : Type*) [DecidableEq ι] :
    (swapMat ι)ᴴ = swapMat ι := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMat, Matrix.of_apply]
  by_cases h : j₁ = i₂ ∧ j₂ = i₁
  · have h' : i₁ = j₂ ∧ i₂ = j₁ := ⟨h.2.symm, h.1.symm⟩
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ (i₁ = j₂ ∧ i₂ = j₁) := fun hc => h ⟨hc.2.symm, hc.1.symm⟩
    rw [if_neg h, if_neg h', star_zero]

lemma swapMat_mul_kron {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    swapMat ι * kron A B * swapMat ι = kron B A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, swapMat, kron, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ k₁ k₂ : ι,
      (∑ x : ι, ∑ y : ι, (if i₁ = y ∧ i₂ = x then (1 : ℂ) else 0) * (A x k₁ * B y k₂)) =
        A i₂ k₁ * B i₁ k₂ := by
    intro k₁ k₂
    have hin : ∀ x : ι,
        (∑ y : ι, (if i₁ = y ∧ i₂ = x then (1 : ℂ) else 0) * (A x k₁ * B y k₂)) =
          if i₂ = x then A x k₁ * B i₁ k₂ else 0 := by
      intro x; by_cases hx : i₂ = x <;> simp [hx]
    simp_rw [hin]; simp
  simp_rw [h1]
  have h2 : ∀ k₁ : ι,
      (∑ k₂ : ι, A i₂ k₁ * B i₁ k₂ * (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
        if k₁ = j₂ then A i₂ k₁ * B i₁ j₁ else 0 := by
    intro k₁; by_cases hk : k₁ = j₂ <;> simp [hk]
  simp_rw [h2]; simp [mul_comm]

lemma swapMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    swapMat ι * swapMat ι = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq]
  have hin : ∀ k₁ : ι,
      (∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (if k₁ = j₂ ∧ k₂ = j₁ then 1 else 0)) =
        if i₂ = k₁ ∧ k₁ = j₂ ∧ i₁ = j₁ then 1 else 0 := by
    intro k₁
    by_cases h : i₂ = k₁ ∧ k₁ = j₂
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, and_true, true_and]
      have : ∀ k₂ : ι, (if i₁ = k₂ then (1 : ℂ) else 0) * (if k₂ = j₁ then 1 else 0) =
          if k₂ = i₁ then (if i₁ = j₁ then 1 else 0) else 0 := by
        intro k₂; by_cases hk : k₂ = i₁
        · subst hk; simp
        · have hk' : i₁ ≠ k₂ := Ne.symm hk; simp [hk, hk']
      simp_rw [this]; simp
    · rw [if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)]
      refine Finset.sum_eq_zero (fun k₂ _ => ?_)
      by_cases h1 : i₁ = k₂ ∧ i₂ = k₁
      · have h2 : ¬ (k₁ = j₂ ∧ k₂ = j₁) := fun hc => h ⟨h1.2, hc.1⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hin]
  by_cases h : i₁ = j₁ ∧ i₂ = j₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_true, ↓reduceIte]
    have hfilt : ∀ k₁ : ι, (if i₂ = k₁ ∧ k₁ = i₂ then (1 : ℂ) else 0) = if k₁ = i₂ then 1 else 0 := by
      intro k₁; by_cases hk : k₁ = i₂
      · subst hk; simp
      · have hk' : i₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']
    simp_rw [hfilt]; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun k₁ _ => ?_)
    have hne : ¬ (i₂ = k₁ ∧ k₁ = j₂ ∧ i₁ = j₁) := by
      rintro ⟨h1, h2, h3⟩; exact h ⟨h3, h1.trans h2⟩
    rw [if_neg hne]

lemma trace_swapMat_mul_kron {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (swapMat ι * kron A B) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapMat, kron, Matrix.of_apply,
    Fintype.sum_prod_type]
  have h1 : ∀ i₁ i₂ : ι,
      (∑ k₁ : ι, ∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (A k₁ i₁ * B k₂ i₂)) =
        A i₂ i₁ * B i₁ i₂ := by
    intro i₁ i₂
    have hin : ∀ k₁ : ι,
        (∑ k₂ : ι, (if i₁ = k₂ ∧ i₂ = k₁ then (1 : ℂ) else 0) * (A k₁ i₁ * B k₂ i₂)) =
          if k₁ = i₂ then A i₂ i₁ * B i₁ i₂ else 0 := by
      intro k₁; by_cases hk : k₁ = i₂
      · subst hk; simp
      · have hk' : i₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']
    simp_rw [hin]; simp
  simp_rw [h1]
  rw [Finset.sum_comm]

/-! ### 2-Copy Total Spin Operators -/

abbrev TwoCopyIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1)

noncomputable def J1x (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJx n) 1
noncomputable def J1y (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJy n) 1
noncomputable def J1z (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron (dickeJz n) 1

noncomputable def Kx (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJx n)
noncomputable def Ky (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJy n)
noncomputable def Kz (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := kron 1 (dickeJz n)

noncomputable def Sx (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1x n + Kx n
noncomputable def Sy (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1y n + Ky n
noncomputable def Sz (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ := J1z n + Kz n

noncomputable def Sp (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJp n) 1 + kron 1 (dickeJp n)

noncomputable def Sm (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJm n) 1 + kron 1 (dickeJm n)

noncomputable def heisH (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)

noncomputable def casimirS2 (n : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  Sx n * Sx n + Sy n * Sy n + Sz n * Sz n

noncomputable def adjL (n : ℕ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  (((n * (n + 2) : ℕ) : ℂ) / 2) • Ω -
    (2 : ℂ) • (Kx n * Ω * Kx n + Ky n * Ω * Ky n + Kz n * Ω * Kz n)

lemma Sx_eq_Sp_Sm (n : ℕ) : Sx n = ((1 : ℂ) / 2) • (Sp n + Sm n) := by
  unfold Sx J1x Kx Sp Sm dickeJx
  rw [kron_smul_left, kron_smul_right, kron_add_left, kron_add_right]
  ext p q; simp [Matrix.add_apply, Matrix.smul_apply]; ring

lemma Sy_eq_Sp_Sm (n : ℕ) : Sy n = (-Complex.I / 2) • (Sp n - Sm n) := by
  unfold Sy J1y Ky Sp Sm dickeJy
  rw [kron_smul_left, kron_smul_right]
  ext p q; simp [kron, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

lemma Sp_conjTranspose (n : ℕ) : (Sp n)ᴴ = Sm n := by
  unfold Sp Sm
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJp_conjTranspose, Matrix.conjTranspose_one]

lemma Sm_conjTranspose (n : ℕ) : (Sm n)ᴴ = Sp n := by
  rw [← Sp_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma Sx_conjTranspose (n : ℕ) : (Sx n)ᴴ = Sx n := by
  unfold Sx J1x Kx
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJx_conjTranspose, Matrix.conjTranspose_one]

lemma Sy_conjTranspose (n : ℕ) : (Sy n)ᴴ = Sy n := by
  unfold Sy J1y Ky
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJy_conjTranspose, Matrix.conjTranspose_one]

lemma Sz_conjTranspose (n : ℕ) : (Sz n)ᴴ = Sz n := by
  unfold Sz J1z Kz
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    dickeJz_conjTranspose, Matrix.conjTranspose_one]

lemma casimirS2_conjTranspose (n : ℕ) : (casimirS2 n)ᴴ = casimirS2 n := by
  unfold casimirS2
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Sx_conjTranspose, Sy_conjTranspose, Sz_conjTranspose]

lemma comm_J1_K {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    kron A 1 * kron 1 B = kron 1 B * kron A 1 := by
  rw [kron_mul, kron_mul, mul_one, one_mul, mul_one, one_mul]

lemma comm_Sz_Sp (n : ℕ) : Sz n * Sp n - Sp n * Sz n = Sp n := by
  unfold Sz J1z Kz Sp
  have h1 : kron (dickeJz n) 1 * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron (dickeJz n) 1 =
      kron (dickeJp n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJz_dickeJp]
  have h2 : kron 1 (dickeJz n) * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron 1 (dickeJz n) =
      kron 1 (dickeJp n) := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJz_dickeJp]
  have hc1 := comm_J1_K (dickeJz n) (dickeJp n)
  have hc2 := comm_J1_K (dickeJp n) (dickeJz n)
  calc (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJp n) 1 + kron 1 (dickeJp n)) -
        (kron (dickeJp n) 1 + kron 1 (dickeJp n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJz n) 1 * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron 1 (dickeJz n)) +
        (kron (dickeJz n) 1 * kron 1 (dickeJp n) - kron 1 (dickeJp n) * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron (dickeJp n) 1 - kron (dickeJp n) 1 * kron 1 (dickeJz n)) := by
          simp only [add_mul, mul_add]; abel
    _ = kron (dickeJp n) 1 + kron 1 (dickeJp n) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero]

lemma comm_Sz_Sm (n : ℕ) : Sz n * Sm n - Sm n * Sz n = -Sm n := by
  have h := congrArg Matrix.conjTranspose (comm_Sz_Sp n)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Sz_conjTranspose, Sp_conjTranspose] at h
  calc Sz n * Sm n - Sm n * Sz n = -(Sm n * Sz n - Sz n * Sm n) := by abel
    _ = -Sm n := by rw [h]

lemma comm_Sp_Sm (n : ℕ) : Sp n * Sm n - Sm n * Sp n = (2 : ℂ) • Sz n := by
  unfold Sp Sm Sz J1z Kz
  have h1 : kron (dickeJp n) 1 * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron (dickeJp n) 1 =
      (2 : ℂ) • kron (dickeJz n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJp_dickeJm, kron_smul_left]
  have h2 : kron 1 (dickeJp n) * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron 1 (dickeJp n) =
      (2 : ℂ) • kron 1 (dickeJz n) := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJp_dickeJm, kron_smul_right]
  have hc1 := comm_J1_K (dickeJp n) (dickeJm n)
  have hc2 := comm_J1_K (dickeJm n) (dickeJp n)
  calc (kron (dickeJp n) 1 + kron 1 (dickeJp n)) * (kron (dickeJm n) 1 + kron 1 (dickeJm n)) -
        (kron (dickeJm n) 1 + kron 1 (dickeJm n)) * (kron (dickeJp n) 1 + kron 1 (dickeJp n))
      = (kron (dickeJp n) 1 * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron (dickeJp n) 1) +
        (kron 1 (dickeJp n) * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron 1 (dickeJp n)) +
        (kron (dickeJp n) 1 * kron 1 (dickeJm n) - kron 1 (dickeJm n) * kron (dickeJp n) 1) +
        (kron 1 (dickeJp n) * kron (dickeJm n) 1 - kron (dickeJm n) 1 * kron 1 (dickeJp n)) := by
          simp only [add_mul, mul_add]; abel
    _ = (2 : ℂ) • (kron (dickeJz n) 1 + kron 1 (dickeJz n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

lemma casimirS2_eq_Sz_Sm_Sp (n : ℕ) :
    casimirS2 n = Sz n * Sz n + Sz n + Sm n * Sp n := by
  have hxy : Sx n * Sx n + Sy n * Sy n = ((1 : ℂ) / 2) • (Sp n * Sm n + Sm n * Sp n) := by
    rw [Sx_eq_Sp_Sm, Sy_eq_Sp_Sm]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) *
      ((Sp n * Sp n) u v - (Sm n * Sp n) u v - (Sp n * Sm n) u v + (Sm n * Sm n) u v)) * hI
  unfold casimirS2
  rw [hxy]
  have hpm := comm_Sp_Sm n
  ext u v
  have hpm_uv := congrFun (congrFun hpm u) v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hpm_uv ⊢
  linear_combination (1 / 2 : ℂ) * hpm_uv

lemma casimirS2_eq_heisH (n : ℕ) :
    casimirS2 n = (((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) +
      (2 : ℂ) • heisH n := by
  unfold casimirS2 Sx Sy Sz J1x J1y J1z Kx Ky Kz heisH
  have hJ1 : kron (dickeJx n) 1 * kron (dickeJx n) 1 + kron (dickeJy n) 1 * kron (dickeJy n) 1 +
      kron (dickeJz n) 1 * kron (dickeJz n) 1 = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_left, ← kron_add_left, dickeJ_casimir,
      kron_smul_left, kron_one]
  have hK : kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
      kron 1 (dickeJz n) * kron 1 (dickeJz n) = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
    rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_right, ← kron_add_right, dickeJ_casimir,
      kron_smul_right, kron_one]
  have hcross : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      kron A 1 * kron 1 A + kron 1 A * kron A 1 = (2 : ℂ) • kron A A := by
    intro A
    rw [kron_mul, kron_mul, mul_one, one_mul, ← two_smul ℂ]
  calc (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n)) +
        (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n)) +
        (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJx n) 1 * kron (dickeJx n) 1 + kron (dickeJy n) 1 * kron (dickeJy n) 1 +
          kron (dickeJz n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
          kron 1 (dickeJz n) * kron 1 (dickeJz n)) +
        (kron (dickeJx n) 1 * kron 1 (dickeJx n) + kron 1 (dickeJx n) * kron (dickeJx n) 1) +
        (kron (dickeJy n) 1 * kron 1 (dickeJy n) + kron 1 (dickeJy n) * kron (dickeJy n) 1) +
        (kron (dickeJz n) 1 * kron 1 (dickeJz n) + kron 1 (dickeJz n) * kron (dickeJz n) 1) := by
          simp only [add_mul, mul_add]; abel
    _ = (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 +
          (2 : ℂ) • (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) +
            kron (dickeJz n) (dickeJz n)) := by
          rw [hJ1, hK, hcross, hcross, hcross, ← add_smul, smul_add, smul_add]
          ext p q; simp [Matrix.add_apply, Matrix.smul_apply]; ring

lemma comm_casimirS2_Sm (n : ℕ) : casimirS2 n * Sm n = Sm n * casimirS2 n := by
  rw [casimirS2_eq_Sz_Sm_Sp]
  have hz := comm_Sz_Sm n
  have hpm := comm_Sp_Sm n
  have h1 : Sz n * Sm n = Sm n * Sz n - Sm n := by
    calc Sz n * Sm n = Sm n * Sz n + (Sz n * Sm n - Sm n * Sz n) := by abel
      _ = Sm n * Sz n - Sm n := by rw [hz]; abel
  have h2 : Sp n * Sm n = Sm n * Sp n + (2 : ℂ) • Sz n := by
    calc Sp n * Sm n = Sm n * Sp n + (Sp n * Sm n - Sm n * Sp n) := by abel
      _ = Sm n * Sp n + (2 : ℂ) • Sz n := by rw [hpm]
  calc (Sz n * Sz n + Sz n + Sm n * Sp n) * Sm n
      = Sz n * (Sz n * Sm n) + Sz n * Sm n + Sm n * (Sp n * Sm n) := by
          simp only [add_mul, Matrix.mul_assoc]
    _ = Sz n * (Sm n * Sz n - Sm n) + (Sm n * Sz n - Sm n) + Sm n * (Sm n * Sp n + (2 : ℂ) • Sz n) := by
          rw [h1, h2]
    _ = (Sz n * Sm n) * Sz n - Sz n * Sm n + Sm n * Sz n - Sm n +
          Sm n * (Sm n * Sp n) + (2 : ℂ) • (Sm n * Sz n) := by
          simp only [mul_sub, mul_add, Matrix.mul_assoc, mul_smul_comm]; abel
    _ = (Sm n * Sz n - Sm n) * Sz n - (Sm n * Sz n - Sm n) + Sm n * Sz n - Sm n +
          Sm n * (Sm n * Sp n) + (2 : ℂ) • (Sm n * Sz n) := by rw [h1]
    _ = Sm n * (Sz n * Sz n + Sz n + Sm n * Sp n) := by
          simp only [sub_mul, mul_add, Matrix.mul_assoc, two_smul]; abel

lemma comm_swapMat_Sm (n : ℕ) :
    swapMat (Fin (n + 1)) * Sm n = Sm n * swapMat (Fin (n + 1)) := by
  have h := swapMat_mul_kron (dickeJm n) 1
  have h2 := swapMat_mul_kron 1 (dickeJm n)
  calc swapMat (Fin (n + 1)) * Sm n
      = (swapMat (Fin (n + 1)) * Sm n * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, swapMat_mul_self, mul_one]
    _ = (swapMat (Fin (n + 1)) * kron (dickeJm n) 1 * swapMat (Fin (n + 1)) +
         swapMat (Fin (n + 1)) * kron 1 (dickeJm n) * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
          unfold Sm; simp only [mul_add, add_mul]
    _ = Sm n * swapMat (Fin (n + 1)) := by
          rw [h, h2, add_comm (kron 1 (dickeJm n))]; rfl

lemma comm_swapMat_S2 (n : ℕ) :
    swapMat (Fin (n + 1)) * casimirS2 n = casimirS2 n * swapMat (Fin (n + 1)) := by
  have hS : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      swapMat (Fin (n + 1)) * kron A A = kron A A * swapMat (Fin (n + 1)) := by
    intro A
    calc swapMat (Fin (n + 1)) * kron A A
        = (swapMat (Fin (n + 1)) * kron A A * swapMat (Fin (n + 1))) * swapMat (Fin (n + 1)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, swapMat_mul_self, mul_one]
      _ = kron A A * swapMat (Fin (n + 1)) := by rw [swapMat_mul_kron]
  rw [casimirS2_eq_heisH]
  unfold heisH
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hS]

/-! ### Explicit Highest-Weight Vectors `hwVec n a` and Orthogonal Ladder Basis -/

noncomputable def hwVec (n : ℕ) (a : Fin (n + 1)) : TwoCopyIdx n → ℂ :=
  fun p =>
    if p.1.1 + p.2.1 = n - a.1 then
      ((-1 : ℂ) ^ p.1.1) *
        (Real.sqrt (((Nat.factorial (a.1 + p.1.1) * Nat.factorial (n - p.1.1) : ℕ) : ℝ) /
          ((Nat.factorial p.1.1 * Nat.factorial (n - a.1 - p.1.1) : ℕ) : ℝ)) : ℂ)
    else 0

lemma hwVec_ne_zero (n : ℕ) (a : Fin (n + 1)) : hwVec n a ≠ 0 := by
  intro h
  have h0 := congrFun h (⟨0, Nat.zero_lt_succ n⟩, ⟨n - a.1, by omega⟩)
  unfold hwVec at h0
  simp only [zero_add, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply] at h0
  have hnum : (0 : ℝ) < ((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden : (0 : ℝ) < ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos : (0 : ℝ) < Real.sqrt (((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) /
      ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hnum hden)
  have h0R : Real.sqrt (((Nat.factorial (a.1 + 0) * Nat.factorial n : ℕ) : ℝ) /
      ((Nat.factorial 0 * Nat.factorial (n - a.1) : ℕ) : ℝ)) = 0 := by
    exact_mod_cast h0
  linarith

lemma Sz_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (Sz n).mulVec (hwVec n a) = (a.1 : ℂ) • hwVec n a := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Sz, J1z, Kz, Matrix.add_apply, kron, dickeJz,
    Matrix.of_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsum :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then (n : ℂ) / 2 - (u.1 : ℂ) else 0) * (if v = y then 1 else 0) +
         (if u = x then 1 else 0) * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) *
        hwVec n a (x, y)) =
      ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (u, v) := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if u = x then (n : ℂ) / 2 - (u.1 : ℂ) else 0) * (if v = y then 1 else 0) +
           (if u = x then 1 else 0) * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) *
          hwVec n a (x, y)) =
        if u = x then ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (x, v) else 0 := by
      intro x
      by_cases hx : u = x
      · subst hx
        have hstep : ∀ y : Fin (n + 1),
            (((n : ℂ) / 2 - (u.1 : ℂ)) * (if v = y then 1 else 0) +
             1 * (if v = y then (n : ℂ) / 2 - (v.1 : ℂ) else 0)) * hwVec n a (u, y) =
            if y = v then ((n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ)) * hwVec n a (u, y) else 0 := by
          intro y; by_cases hy : y = v
          · subst hy; simp only [↓reduceIte]; ring
          · have hy' : v ≠ y := Ne.symm hy; simp only [hy, hy', ↓reduceIte]; ring
        simp only [↓reduceIte]
        simp_rw [hstep]; simp
      · simp [hx]
    simp_rw [hin]; simp
  rw [hsum]
  unfold hwVec
  by_cases huv : u.1 + v.1 = n - a.1
  · rw [if_pos huv]
    have hEq : (n : ℂ) - (u.1 : ℂ) - (v.1 : ℂ) = (a.1 : ℂ) := by
      have hnat : u.1 + v.1 + a.1 = n := by omega
      have hC : ((u.1 + v.1 + a.1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hnat
      push_cast at hC; linear_combination -hC
    rw [hEq]
  · rw [if_neg huv, mul_zero, mul_zero]

lemma swapMat_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (swapMat (Fin (n + 1))).mulVec (hwVec n a) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • hwVec n a := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, swapMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have hsum : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
      (if u = y ∧ v = x then (1 : ℂ) else 0) * hwVec n a (x, y)) = hwVec n a (v, u) := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1), (if u = y ∧ v = x then (1 : ℂ) else 0) * hwVec n a (x, y)) =
          if x = v then hwVec n a (x, u) else 0 := by
      intro x; by_cases hx : x = v
      · subst hx; simp
      · have hx' : v ≠ x := Ne.symm hx; simp [hx, hx']
    simp_rw [hin]; simp
  rw [hsum]
  unfold hwVec
  dsimp only
  by_cases huv : u.1 + v.1 = n - a.1
  · have hvu : v.1 + u.1 = n - a.1 := by omega
    rw [if_pos hvu, if_pos huv]
    have h1 : a.1 + v.1 = n - u.1 := by omega
    have h2 : n - v.1 = a.1 + u.1 := by omega
    have h3 : n - a.1 - v.1 = u.1 := by omega
    have h4 : n - a.1 - u.1 = v.1 := by omega
    have hfac_num : Nat.factorial (a.1 + v.1) * Nat.factorial (n - v.1) =
        Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) := by rw [h1, h2, mul_comm]
    have hfac_den : Nat.factorial v.1 * Nat.factorial (n - a.1 - v.1) =
        Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) := by rw [h3, h4, mul_comm]
    rw [hfac_num, hfac_den]
    have hsign : (-1 : ℂ) ^ v.1 = (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) * (-1 : ℂ) ^ u.1 := by
      have hsum_pow : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1 = (-1 : ℂ) ^ (n - a.1) := by
        rw [← pow_add, huv]
      have hsq : (-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hparity : (-1 : ℂ) ^ (n - a.1) = if (n - a.1) % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd (n - a.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hev : (n - a.1) % 2 = 0 := by omega
          rw [if_pos hev, hk, ← two_mul, pow_mul]; norm_num
        · have hodd : (n - a.1) % 2 ≠ 0 := by omega
          rw [if_neg hodd, hk, pow_add, pow_mul]; norm_num
      rw [← hparity]
      calc (-1 : ℂ) ^ v.1 = ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ u.1) * (-1 : ℂ) ^ v.1 := by rw [hsq, one_mul]
        _ = ((-1 : ℂ) ^ u.1 * (-1 : ℂ) ^ v.1) * (-1 : ℂ) ^ u.1 := by ring
        _ = (-1 : ℂ) ^ (n - a.1) * (-1 : ℂ) ^ u.1 := by rw [hsum_pow]
    rw [hsign]; ring
  · have hvu : ¬ (v.1 + u.1 = n - a.1) := by omega
    rw [if_neg hvu, if_neg huv, mul_zero]

lemma Sp_mulVec_hwVec (n : ℕ) (a : Fin (n + 1)) :
    (Sp n).mulVec (hwVec n a) = 0 := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Sp, Matrix.add_apply, kron, dickeJp, Matrix.of_apply,
    Matrix.one_apply, Pi.zero_apply, Fintype.sum_prod_type]
  have hsum1 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
         (if v = y then 1 else 0)) * hwVec n a (x, y)) =
      if hu : u.1 < n then
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (⟨u.1 + 1, by omega⟩, v)
      else 0 := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) *
           (if v = y then 1 else 0)) * hwVec n a (x, y)) =
        if x.1 = u.1 + 1 then
          (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v)
        else 0 := by
      intro x
      by_cases hx : x.1 = u.1 + 1
      · simp only [hx, ↓reduceIte]
        have : ∀ y : Fin (n + 1),
            (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * (if v = y then 1 else 0) * hwVec n a (x, y) =
            if y = v then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, y) else 0 := by
          intro y; by_cases hy : y = v
          · subst hy; simp
          · have hy' : v ≠ y := Ne.symm hy; simp [hy, hy']
        simp_rw [this]; simp
      · simp [hx]
    simp_rw [hin]
    by_cases hu : u.1 < n
    · rw [dif_pos hu]
      let x₀ : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
      have hcongr : ∀ x : Fin (n + 1),
          (if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v) else 0) =
          if x = x₀ then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (x, v) else 0 := by
        intro x; by_cases hx : x = x₀
        · subst hx; simp [x₀]
        · have hx' : x.1 ≠ u.1 + 1 := fun h => hx (Fin.ext h)
          simp [hx, hx']
      simp_rw [hcongr]; simp [x₀]
    · rw [dif_neg hu]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hne : x.1 ≠ u.1 + 1 := by omega
      rw [if_neg hne]
  have hsum2 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then 1 else 0) *
         (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) =
      if hv : v.1 < n then
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, ⟨v.1 + 1, by omega⟩)
      else 0 := by
    have hin : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          ((if u = x then 1 else 0) *
           (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
          hwVec n a (x, y)) =
        if x = u then
          ∑ y : Fin (n + 1),
            if y.1 = v.1 + 1 then
              (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y)
            else 0
        else 0 := by
      intro x; by_cases hx : x = u
      · subst hx; simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
      · have hx' : u ≠ x := Ne.symm hx; simp [hx, hx']
    simp_rw [hin]
    rw [Finset.sum_ite_eq' Finset.univ u, if_pos (Finset.mem_univ u)]
    by_cases hv : v.1 < n
    · rw [dif_pos hv]
      let y₀ : Fin (n + 1) := ⟨v.1 + 1, by omega⟩
      have hcongr : ∀ y : Fin (n + 1),
          (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y) else 0) =
          if y = y₀ then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, y) else 0 := by
        intro y; by_cases hy : y = y₀
        · subst hy; simp [y₀]
        · have hy' : y.1 ≠ v.1 + 1 := fun h => hy (Fin.ext h)
          simp [hy, hy']
      simp_rw [hcongr]; simp [y₀]
    · rw [dif_neg hv]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hne : y.1 ≠ v.1 + 1 := by omega
      rw [if_neg hne]
  have hsplit :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * (if v = y then 1 else 0) +
         (if u = x then 1 else 0) * (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) =
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if x.1 = u.1 + 1 then (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) else 0) * (if v = y then 1 else 0)) *
        hwVec n a (x, y)) +
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((if u = x then 1 else 0) * (if y.1 = v.1 + 1 then (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) else 0)) *
        hwVec n a (x, y)) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hsum1, hsum2]
  by_cases huv : u.1 + v.1 + 1 = n - a.1
  · have hu : u.1 < n := by omega
    have hv : v.1 < n := by omega
    rw [dif_pos hu, dif_pos hv]
    unfold hwVec
    have h1 : (u.1 + 1) + v.1 = n - a.1 := by omega
    have h2 : u.1 + (v.1 + 1) = n - a.1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hfac1 : Nat.factorial (a.1 + (u.1 + 1)) = (a.1 + u.1 + 1) * Nat.factorial (a.1 + u.1) := by
      have : a.1 + (u.1 + 1) = (a.1 + u.1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfac2 : Nat.factorial (n - u.1) = (n - u.1) * Nat.factorial (n - (u.1 + 1)) := by
      have hsub : n - u.1 = (n - (u.1 + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hfac3 : Nat.factorial (u.1 + 1) = (u.1 + 1) * Nat.factorial u.1 := Nat.factorial_succ u.1
    have hfac4 : Nat.factorial (n - a.1 - u.1) = (n - a.1 - u.1) * Nat.factorial (n - a.1 - (u.1 + 1)) := by
      have hsub : n - a.1 - u.1 = (n - a.1 - (u.1 + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hrel1 : n - v.1 = a.1 + u.1 + 1 := by omega
    have hrel2 : v.1 + 1 = n - a.1 - u.1 := by omega
    have hsqrt_eq :
        Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) *
          Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
            ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) =
        Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) *
          Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
            ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      rw [hfac1, hfac2, hfac3, hfac4, hrel1, hrel2]
      have hne1 : ((Nat.factorial u.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hne2 : ((Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hne3 : (((u.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hne4 : (((n - a.1 - u.1 : ℕ) : ℝ)) ≠ 0 := by
        have : 0 < n - a.1 - u.1 := by omega
        exact_mod_cast this.ne'
      push_cast
      field_simp [hne1, hne2, hne3, hne4]
    have hsqrtC :
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
            ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ) =
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
            ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ) := by
      exact_mod_cast hsqrt_eq
    rw [pow_succ]
    calc (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ u.1 * -1) *
              (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
                ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ)) +
          (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ u.1 *
              (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
                ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ))
        = -((-1 : ℂ) ^ u.1) *
            ((Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (((Nat.factorial (a.1 + (u.1 + 1)) * Nat.factorial (n - (u.1 + 1)) : ℕ) : ℝ) /
                ((Nat.factorial (u.1 + 1) * Nat.factorial (n - a.1 - (u.1 + 1)) : ℕ) : ℝ)) : ℂ)) +
          ((-1 : ℂ) ^ u.1) *
            ((Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (((Nat.factorial (a.1 + u.1) * Nat.factorial (n - u.1) : ℕ) : ℝ) /
                ((Nat.factorial u.1 * Nat.factorial (n - a.1 - u.1) : ℕ) : ℝ)) : ℂ)) := by ring
      _ = 0 := by rw [hsqrtC]; ring
  · have hz1 : (if hu : u.1 < n then
        (Real.sqrt (((n - u.1) * (u.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (⟨u.1 + 1, by omega⟩, v)
        else 0) = 0 := by
      by_cases hu : u.1 < n
      · rw [dif_pos hu]; unfold hwVec; simp [show u.1 + 1 + v.1 ≠ n - a.1 by omega]
      · rw [dif_neg hu]
    have hz2 : (if hv : v.1 < n then
        (Real.sqrt (((n - v.1) * (v.1 + 1) : ℕ) : ℝ) : ℂ) * hwVec n a (u, ⟨v.1 + 1, by omega⟩)
        else 0) = 0 := by
      by_cases hv : v.1 < n
      · rw [dif_pos hv]; unfold hwVec; simp [show u.1 + (v.1 + 1) ≠ n - a.1 by omega]
      · rw [dif_neg hv]
    rw [hz1, hz2, add_zero]

/-! ### Ladder States and Orthogonal Basis -/

noncomputable def ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) : TwoCopyIdx n → ℂ :=
  ((Sm n) ^ r).mulVec (hwVec n a)

lemma Sz_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (Sz n).mulVec (ladderVec n a r) = ((a.1 : ℂ) - (r : ℂ)) • ladderVec n a r := by
  induction r with
  | zero => simpa [ladderVec] using Sz_mulVec_hwVec n a
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hcomm : Sz n * Sm n = Sm n * Sz n - Sm n := by
      calc Sz n * Sm n = Sm n * Sz n + (Sz n * Sm n - Sm n * Sz n) := by abel
        _ = Sm n * Sz n - Sm n := by rw [comm_Sz_Sm n]; abel
    rw [hstep, Matrix.mulVec_mulVec, hcomm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma Sp_mulVec_ladderVec_succ (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (Sp n).mulVec (ladderVec n a (r + 1)) =
      (((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) • ladderVec n a r) := by
  have hpm : Sp n * Sm n = Sm n * Sp n + (2 : ℂ) • Sz n := by
    calc Sp n * Sm n = Sm n * Sp n + (Sp n * Sm n - Sm n * Sp n) := by abel
      _ = Sm n * Sp n + (2 : ℂ) • Sz n := by rw [comm_Sp_Sm n]
  induction r with
  | zero =>
    unfold ladderVec
    simp only [pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_add, sub_zero, one_mul]
    rw [Matrix.mulVec_mulVec, hpm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Sp_mulVec_hwVec,
      Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Sz_mulVec_hwVec, smul_smul]
  | succ r ih =>
    have hstep1 : ladderVec n a (r + 2) = (Sm n).mulVec (ladderVec n a (r + 1)) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep0 : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep1, Matrix.mulVec_mulVec, hpm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ih, Matrix.mulVec_smul, ← hstep0, Matrix.smul_mulVec, Sz_mulVec_ladderVec, smul_smul]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma casimirS2_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (casimirS2 n).mulVec (ladderVec n a r) = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • ladderVec n a r := by
  induction r with
  | zero =>
    unfold ladderVec
    simp only [pow_zero, Matrix.one_mulVec]
    rw [casimirS2_eq_Sz_Sm_Sp, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Sp_mulVec_hwVec, Matrix.mulVec_zero,
      add_zero, Sz_mulVec_hwVec, Matrix.mulVec_smul, Sz_mulVec_hwVec, smul_smul]
    ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_casimirS2_Sm, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

lemma swapMat_mulVec_ladderVec (n : ℕ) (a : Fin (n + 1)) (r : ℕ) :
    (swapMat (Fin (n + 1))).mulVec (ladderVec n a r) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • ladderVec n a r := by
  induction r with
  | zero => simpa [ladderVec] using swapMat_mulVec_hwVec n a
  | succ r ih =>
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_swapMat_Sm, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

def vecInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

lemma vecInner_self_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℂ}
    (h : vecInner u u = 0) : u = 0 := by
  have hre : (∑ i : ι, Complex.normSq (u i)) = 0 := by
    have h0 := congrArg Complex.reAddGroupHom h
    unfold vecInner at h0
    rw [map_sum] at h0
    have hterm : ∀ i : ι, Complex.reAddGroupHom (star (u i) * u i) = Complex.normSq (u i) := by
      intro i
      change Complex.re (star (u i) * u i) = Complex.normSq (u i)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at h0
    simpa using h0
  funext i
  have hi : Complex.normSq (u i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hre i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

lemma vecInner_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    vecInner u (A.mulVec v) = vecInner (Aᴴ.mulVec u) v := by
  unfold vecInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma ladderVec_ne_zero (n : ℕ) (a : Fin (n + 1)) (r : ℕ) (hr : r ≤ 2 * a.1) :
    ladderVec n a r ≠ 0 := by
  induction r with
  | zero => simpa [ladderVec] using hwVec_ne_zero n a
  | succ r ih =>
    intro h0
    have hinner : vecInner (ladderVec n a (r + 1)) (ladderVec n a (r + 1)) = 0 := by
      simp [vecInner, h0]
    have hstep : ladderVec n a (r + 1) = (Sm n).mulVec (ladderVec n a r) := by
      unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
    conv_lhs at hinner => rw [hstep]
    rw [vecInner_mulVec, Sm_conjTranspose, ← hstep, Sp_mulVec_ladderVec_succ] at hinner
    have hpull : vecInner ((((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) • ladderVec n a r)) (ladderVec n a r) =
        star ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) * vecInner (ladderVec n a r) (ladderVec n a r) := by
      unfold vecInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring)
    rw [hpull] at hinner
    have hcoef_ne : star ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) ≠ 0 := by
      intro hc
      have hc' : ((r + 1 : ℂ) * (2 * (a.1 : ℂ) - (r : ℂ))) = 0 := by
        have := congrArg star hc; simpa using this
      rcases mul_eq_zero.mp hc' with h1 | h2
      · have h1' : ((r + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h1
        exact Nat.succ_ne_zero r (Nat.cast_eq_zero.mp h1')
      · have h2' : ((2 * a.1 : ℕ) : ℂ) = (r : ℂ) := by push_cast; linear_combination h2
        have : 2 * a.1 = r := Nat.cast_injective h2'
        omega
    have hprev0 : vecInner (ladderVec n a r) (ladderVec n a r) = 0 :=
      (mul_eq_zero.mp hinner).resolve_left hcoef_ne
    exact ih (by omega) (vecInner_self_eq_zero hprev0)

abbrev LadderIdx (n : ℕ) := Σ a : Fin (n + 1), Fin (2 * a.1 + 1)

instance (n : ℕ) : Nonempty (LadderIdx n) := ⟨⟨⟨0, Nat.zero_lt_succ n⟩, ⟨0, by omega⟩⟩⟩

lemma card_ladderIdx (n : ℕ) : Fintype.card (LadderIdx n) = (n + 1) * (n + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (2 * k + 1)) = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * k + 1) (n + 1), hsum]

lemma ladderVec_orthogonal (n : ℕ) (p q : LadderIdx n) (hne : p ≠ q) :
    vecInner (ladderVec n p.1 p.2.1) (ladderVec n q.1 q.2.1) = 0 := by
  rcases p with ⟨pa, pr⟩
  rcases q with ⟨qa, qr⟩
  dsimp only
  by_cases ha : pa = qa
  · subst ha
    have hr : pr.1 ≠ qr.1 := fun h => hne (by congr; exact Fin.ext h)
    have h1 := vecInner_mulVec (Sz n) (ladderVec n pa pr.1) (ladderVec n pa qr.1)
    rw [Sz_conjTranspose, Sz_mulVec_ladderVec, Sz_mulVec_ladderVec] at h1
    have hL : vecInner (ladderVec n pa pr.1) (((pa.1 : ℂ) - (qr.1 : ℂ)) • ladderVec n pa qr.1) =
        ((pa.1 : ℂ) - (qr.1 : ℂ)) * vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    have hR : vecInner (((pa.1 : ℂ) - (pr.1 : ℂ)) • ladderVec n pa pr.1) (ladderVec n pa qr.1) =
        ((pa.1 : ℂ) - (pr.1 : ℂ)) * vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by simp [star_sub]; ring)
    rw [hL, hR] at h1
    have hdiff : ((pa.1 : ℂ) - (qr.1 : ℂ)) - ((pa.1 : ℂ) - (pr.1 : ℂ)) ≠ 0 := by
      intro hc
      have : (pr.1 : ℂ) = (qr.1 : ℂ) := by linear_combination hc
      exact hr (Nat.cast_injective this)
    have h0 : (((pa.1 : ℂ) - (qr.1 : ℂ)) - ((pa.1 : ℂ) - (pr.1 : ℂ))) *
        vecInner (ladderVec n pa pr.1) (ladderVec n pa qr.1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff
  · have h1 := vecInner_mulVec (casimirS2 n) (ladderVec n pa pr.1) (ladderVec n qa qr.1)
    rw [casimirS2_conjTranspose, casimirS2_mulVec_ladderVec, casimirS2_mulVec_ladderVec] at h1
    have hL : vecInner (ladderVec n pa pr.1) (((qa.1 * (qa.1 + 1) : ℕ) : ℂ) • ladderVec n qa qr.1) =
        ((qa.1 * (qa.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    have hR : vecInner (((pa.1 * (pa.1 + 1) : ℕ) : ℂ) • ladderVec n pa pr.1) (ladderVec n qa qr.1) =
        ((pa.1 * (pa.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
    rw [hL, hR] at h1
    have hdiff : ((qa.1 * (qa.1 + 1) : ℕ) : ℂ) - ((pa.1 * (pa.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : qa.1 * (qa.1 + 1) = pa.1 * (pa.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact ha (Fin.ext (by nlinarith))
    have h0 : (((qa.1 * (qa.1 + 1) : ℕ) : ℂ) - ((pa.1 * (pa.1 + 1) : ℕ) : ℂ)) *
        vecInner (ladderVec n pa pr.1) (ladderVec n qa qr.1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff

lemma ladderVec_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (fun idx : LadderIdx n => ladderVec n idx.1 idx.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  have hinner : vecInner (ladderVec n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • ladderVec n j.1 j.2.1) = 0 := by
    rw [hg]; simp [vecInner]
  have hexp : vecInner (ladderVec n idx.1 idx.2.1) (∑ j : LadderIdx n, g j • ladderVec n j.1 j.2.1) =
      ∑ j : LadderIdx n, g j * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n j.1 j.2.1) := by
    unfold vecInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hexp] at hinner
  have hcollapse : (∑ j : LadderIdx n, g j * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n j.1 j.2.1)) =
      g idx * vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n idx.1 idx.2.1) := by
    rw [Finset.sum_eq_single idx]
    · intro j _ hne; rw [ladderVec_orthogonal n idx j (Ne.symm hne), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ idx)).elim
  rw [hcollapse] at hinner
  have hne0 : vecInner (ladderVec n idx.1 idx.2.1) (ladderVec n idx.1 idx.2.1) ≠ 0 :=
    fun hz => ladderVec_ne_zero n idx.1 idx.2.1 (by omega) (vecInner_self_eq_zero hz)
  exact (mul_eq_zero.mp hinner).resolve_right hne0

noncomputable def ladderBasis (n : ℕ) : Module.Basis (LadderIdx n) ℂ (TwoCopyIdx n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (ladderVec_linearIndependent n) (by
    rw [card_ladderIdx, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin])

lemma ladderBasis_apply (n : ℕ) (idx : LadderIdx n) :
    ladderBasis n idx = ladderVec n idx.1 idx.2.1 := by
  simp [ladderBasis]

lemma eq_of_mulVec_ladderVec {n : ℕ} (A B : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (h : ∀ (a : Fin (n + 1)) (r : Fin (2 * a.1 + 1)),
      A.mulVec (ladderVec n a r.1) = B.mulVec (ladderVec n a r.1)) :
    A = B := by
  have hlin : Matrix.mulVecLin A = Matrix.mulVecLin B := by
    refine (ladderBasis n).ext (fun idx => ?_)
    rw [ladderBasis_apply]
    exact h idx.1 idx.2
  ext i j
  have hsingle := congrFun (congrArg (fun f => f (Pi.single j (1 : ℂ))) hlin) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hsingle

/-! ### Spectral Projectors `spinProj n a` (`Π_a`) -/

private lemma commute_casimir_factor (n : ℕ) (c₁ c₂ d₁ d₂ : ℂ) :
    Commute (c₁ • (casimirS2 n - d₁ • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)))
      (c₂ • (casimirS2 n - d₂ • 1)) := by
  simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
    mul_one, smul_sub, smul_smul]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def spinProj (n : ℕ) (a : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
  (Finset.univ.erase a).noncommProd
    (fun b => (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ •
      (casimirS2 n - ((b.1 * (b.1 + 1) : ℕ) : ℂ) • 1))
    (fun b₁ _ b₂ _ _ => commute_casimir_factor n _ _ _ _)

lemma spinProj_mulVec_ladderVec (n : ℕ) (a c : Fin (n + 1)) (r : Fin (2 * c.1 + 1)) :
    (spinProj n a).mulVec (ladderVec n c r.1) =
      if c = a then ladderVec n c r.1 else 0 := by
  have hprod : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
      (hcomm : (s : Set (Fin (n + 1))).Pairwise fun x y => Commute (f x) (f y))
      (lam : Fin (n + 1) → ℂ) (v : TwoCopyIdx n → ℂ)
      (heig : ∀ b ∈ s, (f b).mulVec v = lam b • v),
      (s.noncommProd f hcomm).mulVec v = (∏ b ∈ s, lam b) • v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _ _ _ _; simp
    | cons x s hx ih =>
      intro f hcomm lam v heig
      rw [Finset.noncommProd_cons, Finset.prod_cons, ← Matrix.mulVec_mulVec,
        ih f (hcomm.mono (by intro y hy; exact Finset.mem_cons_of_mem hy)) lam v
          (fun b hb => heig b (Finset.mem_cons_of_mem hb)),
        Matrix.mulVec_smul, heig x (Finset.mem_cons_self x s), smul_smul, mul_comm]
  unfold spinProj
  rw [hprod (Finset.univ.erase a)
      (fun b => (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ •
        (casimirS2 n - ((b.1 * (b.1 + 1) : ℕ) : ℂ) • 1))
      (fun b₁ _ b₂ _ _ => commute_casimir_factor n _ _ _ _)
      (fun b =>
        (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ)))
      (ladderVec n c r.1) (fun b _ => by
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, casimirS2_mulVec_ladderVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul])]
  by_cases hca : c = a
  · subst hca
    rw [if_pos rfl]
    have h1 : (∏ b ∈ Finset.univ.erase c,
        (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))) = 1 := by
      refine Finset.prod_eq_one (fun b hb => ?_)
      have hne : b ≠ c := (Finset.mem_erase.mp hb).1
      have hdiff : ((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ) ≠ 0 := by
        intro hc
        have hnat : c.1 * (c.1 + 1) = b.1 * (b.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
        exact hne (Fin.ext (by nlinarith))
      exact inv_mul_cancel₀ hdiff
    rw [h1, one_smul]
  · rw [if_neg hca]
    have hmem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
    have h0 : (∏ b ∈ Finset.univ.erase a,
        (((a.1 * (a.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))⁻¹ *
          (((c.1 * (c.1 + 1) : ℕ) : ℂ) - ((b.1 * (b.1 + 1) : ℕ) : ℂ))) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [h0, zero_smul]

lemma spinProj_mul_spinProj (n : ℕ) (a b : Fin (n + 1)) :
    spinProj n a * spinProj n b = if a = b then spinProj n a else 0 := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, spinProj_mulVec_ladderVec]
  by_cases hcb : c = b
  · subst hcb
    rw [if_pos rfl, spinProj_mulVec_ladderVec]
    by_cases hab : a = c
    · subst hab; simp [spinProj_mulVec_ladderVec]
    · have hca : c ≠ a := Ne.symm hab; simp [hab, hca]
  · rw [if_neg hcb, Matrix.mulVec_zero]
    by_cases hab : a = b
    · subst hab; simp [spinProj_mulVec_ladderVec, hcb]
    · simp [hab]

lemma sum_spinProj (n : ℕ) : (∑ a : Fin (n + 1), spinProj n a) = 1 := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  have hsum : (∑ a : Fin (n + 1), spinProj n a).mulVec (ladderVec n c r.1) =
      ∑ a : Fin (n + 1), (spinProj n a).mulVec (ladderVec n c r.1) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum, Matrix.one_mulVec]
  simp_rw [spinProj_mulVec_ladderVec]
  simp

lemma spinProj_conjTranspose (n : ℕ) (a : Fin (n + 1)) : (spinProj n a)ᴴ = spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  have hinner : ∀ idx : LadderIdx n,
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1)) =
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a).mulVec (ladderVec n c r.1)) := by
    rintro ⟨ia, ir⟩
    rw [vecInner_mulVec, Matrix.conjTranspose_conjTranspose,
      spinProj_mulVec_ladderVec, spinProj_mulVec_ladderVec]
    by_cases h1 : ia = a <;> by_cases h2 : c = a
    · simp [h1, h2]
    · rw [if_pos h1, if_neg h2]
      have hne : (⟨ia, ir⟩ : LadderIdx n) ≠ ⟨c, r⟩ := by
        intro he; cases he; exact h2 h1
      rw [ladderVec_orthogonal n ⟨ia, ir⟩ ⟨c, r⟩ hne]; simp [vecInner]
    · rw [if_neg h1, if_pos h2]
      have hne : (⟨ia, ir⟩ : LadderIdx n) ≠ ⟨c, r⟩ := by
        intro he; cases he; exact h1 h2
      rw [ladderVec_orthogonal n ⟨ia, ir⟩ ⟨c, r⟩ hne]; simp [vecInner]
    · simp [h1, h2, vecInner]
  have hdiff0 : ∀ idx : LadderIdx n,
      vecInner (ladderVec n idx.1 idx.2.1)
        (((spinProj n a)ᴴ - spinProj n a).mulVec (ladderVec n c r.1)) = 0 := by
    intro idx
    rw [Matrix.sub_mulVec]
    have hsub : vecInner (ladderVec n idx.1 idx.2.1)
        ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1) - (spinProj n a).mulVec (ladderVec n c r.1)) =
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a)ᴴ.mulVec (ladderVec n c r.1)) -
      vecInner (ladderVec n idx.1 idx.2.1) ((spinProj n a).mulVec (ladderVec n c r.1)) := by
      unfold vecInner; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hinner idx, sub_self]
  let w := ((spinProj n a)ᴴ - spinProj n a).mulVec (ladderVec n c r.1)
  have hw_rep : w = ∑ idx : LadderIdx n, (ladderBasis n).repr w idx • ladderVec n idx.1 idx.2.1 := by
    simpa [ladderBasis_apply] using ((ladderBasis n).sum_repr w).symm
  have hww : vecInner w w = 0 := by
    conv_lhs => arg 1; rw [hw_rep]
    unfold vecInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun idx _ => ?_)
    have ho := hdiff0 idx
    unfold vecInner at ho
    calc ∑ x, star ((ladderBasis n).repr w idx) * star (ladderVec n idx.1 idx.2.1 x) * w x
        = star ((ladderBasis n).repr w idx) * ∑ x, star (ladderVec n idx.1 idx.2.1 x) * w x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [ho, mul_zero]
  have hv0 : w = 0 := vecInner_self_eq_zero hww
  dsimp only [w] at hv0
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
  exact hv0

lemma casimirS2_mul_spinProj (n : ℕ) (a : Fin (n + 1)) :
    casimirS2 n * spinProj n a = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp [casimirS2_mulVec_ladderVec]
  · simp [hca]

lemma spinProj_mul_casimirS2 (n : ℕ) (a : Fin (n + 1)) :
    spinProj n a * casimirS2 n = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • spinProj n a := by
  have h := congrArg Matrix.conjTranspose (casimirS2_mul_spinProj n a)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, casimirS2_conjTranspose,
    spinProj_conjTranspose] at h
  simpa using h

lemma swapMat_mul_spinProj (n : ℕ) (a : Fin (n + 1)) :
    swapMat (Fin (n + 1)) * spinProj n a =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp [swapMat_mulVec_ladderVec]
  · simp [hca]

lemma spinProj_mul_swapMat (n : ℕ) (a : Fin (n + 1)) :
    spinProj n a * swapMat (Fin (n + 1)) =
      (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) • spinProj n a := by
  refine eq_of_mulVec_ladderVec _ _ (fun c r => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, swapMat_mulVec_ladderVec,
    Matrix.mulVec_smul, spinProj_mulVec_ladderVec]
  by_cases hca : c = a
  · subst hca; simp
  · simp [hca]

lemma casimirS2_pow_eq_sum_spinProj (n k : ℕ) :
    (casimirS2 n) ^ k = ∑ a : Fin (n + 1), (((a.1 * (a.1 + 1) : ℕ) : ℂ) ^ k) • spinProj n a := by
  induction k with
  | zero => simp [sum_spinProj]
  | succ k ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_smul_comm, casimirS2_mul_spinProj, smul_smul, pow_succ']
    rw [mul_comm]

/-! ### Pauli-Power Compression Theorem for `IsAdmissiblePICode n t` -/

def pauliMulOp : Pauli → Pauli → Pauli
  | Pauli.I, q => q
  | p, Pauli.I => p
  | Pauli.X, Pauli.X => Pauli.I
  | Pauli.Y, Pauli.Y => Pauli.I
  | Pauli.Z, Pauli.Z => Pauli.I
  | Pauli.X, Pauli.Y => Pauli.Z
  | Pauli.Y, Pauli.X => Pauli.Z
  | Pauli.Y, Pauli.Z => Pauli.X
  | Pauli.Z, Pauli.Y => Pauli.X
  | Pauli.Z, Pauli.X => Pauli.Y
  | Pauli.X, Pauli.Z => Pauli.Y

def pauliMulPhase : Pauli → Pauli → ℂ
  | Pauli.I, _ => 1
  | _, Pauli.I => 1
  | Pauli.X, Pauli.X => 1
  | Pauli.Y, Pauli.Y => 1
  | Pauli.Z, Pauli.Z => 1
  | Pauli.X, Pauli.Y => Complex.I
  | Pauli.Y, Pauli.X => -Complex.I
  | Pauli.Y, Pauli.Z => Complex.I
  | Pauli.Z, Pauli.Y => -Complex.I
  | Pauli.Z, Pauli.X => Complex.I
  | Pauli.X, Pauli.Z => -Complex.I

lemma pauliMul_spec (p q : Pauli) (b : Bool) :
    pauliFlip p (pauliFlip q b) = pauliFlip (pauliMulOp p q) b ∧
    pauliPhase p (pauliFlip q b) * pauliPhase q b = pauliMulPhase p q * pauliPhase (pauliMulOp p q) b := by
  cases p <;> cases q <;> cases b <;>
    simp [pauliFlip, pauliPhase, pauliMulOp, pauliMulPhase] <;> ring

lemma applyPauli_comp {n : ℕ} (P Q : Fin n → Pauli) (c : (Fin n → Bool) → ℂ) :
    applyPauli P (applyPauli Q c) =
      fun x => (∏ i : Fin n, pauliMulPhase (P i) (Q i)) * applyPauli (fun i => pauliMulOp (P i) (Q i)) c x := by
  funext y
  unfold applyPauli applyPauliFlip applyPauliPhase
  have hflip : (fun i => pauliFlip (Q i) (pauliFlip (P i) (y i))) =
      fun i => pauliFlip (pauliMulOp (P i) (Q i)) (y i) := by
    funext i
    have h1 := (pauliMul_spec (P i) (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))).1
    have h2 : pauliFlip (P i) (pauliFlip (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))) = y i := by
      rw [h1, pauliFlip_involutive]
    calc pauliFlip (Q i) (pauliFlip (P i) (y i))
        = pauliFlip (Q i) (pauliFlip (P i) (pauliFlip (P i) (pauliFlip (Q i) (pauliFlip (pauliMulOp (P i) (Q i)) (y i))))) := by
            rw [h2]
      _ = pauliFlip (pauliMulOp (P i) (Q i)) (y i) := by
            rw [pauliFlip_involutive, pauliFlip_involutive]
  have hprod :
      (∏ i : Fin n, pauliPhase (P i) (pauliFlip (P i) (y i))) *
        (∏ i : Fin n, pauliPhase (Q i) (pauliFlip (Q i) (pauliFlip (P i) (y i)))) =
      (∏ i : Fin n, pauliMulPhase (P i) (Q i)) *
        ∏ i : Fin n, pauliPhase (pauliMulOp (P i) (Q i)) (pauliFlip (pauliMulOp (P i) (Q i)) (y i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    let x := pauliFlip (pauliMulOp (P i) (Q i)) (y i)
    have hspec := pauliMul_spec (P i) (Q i) x
    have hqx : pauliFlip (Q i) (pauliFlip (P i) (y i)) = x := congrFun hflip i
    have hpx : pauliFlip (P i) (y i) = pauliFlip (Q i) x := by
      rw [← hqx, pauliFlip_involutive]
    rw [hpx, pauliFlip_involutive]
    exact hspec.2
  rw [← mul_assoc]
  change ((∏ i : Fin n, pauliPhase (P i) (pauliFlip (P i) (y i))) *
      (∏ i : Fin n, pauliPhase (Q i) (pauliFlip (Q i) (pauliFlip (P i) (y i))))) *
      c (fun i => pauliFlip (Q i) (pauliFlip (P i) (y i))) = _
  rw [hprod, hflip, mul_assoc]

lemma pauliWeight_mul_le {n : ℕ} (P Q : Fin n → Pauli) :
    pauliWeight (fun i => pauliMulOp (P i) (Q i)) ≤ pauliWeight P + pauliWeight Q := by
  unfold pauliWeight
  calc (Finset.univ.filter (fun i : Fin n => pauliMulOp (P i) (Q i) ≠ Pauli.I)).card
      ≤ ((Finset.univ.filter (fun i : Fin n => P i ≠ Pauli.I)) ∪
          (Finset.univ.filter (fun i : Fin n => Q i ≠ Pauli.I))).card := by
        refine Finset.card_le_card (fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
        by_contra h
        have hP : P i = Pauli.I := by by_contra hp; exact h (Or.inl hp)
        have hQ : Q i = Pauli.I := by by_contra hq; exact h (Or.inr hq)
        rw [hP, hQ] at hi
        exact hi rfl
    _ ≤ _ := Finset.card_union_le _ _

def HasPauliWeightLe {n : ℕ} (w : ℕ) (T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) : Prop :=
  ∃ (l : List (ℂ × (Fin n → Pauli))),
    (∀ p ∈ l, pauliWeight p.2 ≤ w) ∧
    ∀ c x, T c x = (l.map (fun p => p.1 * applyPauli p.2 c x)).sum

lemma hasPauliWeightLe_single {n : ℕ} (p : Pauli) :
    HasPauliWeightLe 1 (collectiveSpin (n := n) p) := by
  refine ⟨(List.finRange n).map (fun i => (((1 : ℂ) / 2), singlePauli i p)), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    calc pauliWeight (singlePauli i p)
        ≤ ({i} : Finset (Fin n)).card := by
          refine Finset.card_le_card (fun j hj => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, singlePauli] at hj
          by_cases hji : j = i
          · simp [hji]
          · simp [hji] at hj
      _ = 1 := Finset.card_singleton i
  · intro c x
    unfold collectiveSpin
    rw [List.map_map]
    change ((1 : ℂ) / 2) * ∑ i : Fin n, applyPauli (singlePauli i p) c x =
      ((List.finRange n).map (fun i => ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x)).sum
    have hsum : ((List.finRange n).map (fun i => ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x)).sum =
        ∑ i : Fin n, ((1 : ℂ) / 2) * applyPauli (singlePauli i p) c x := by
      change ((List.finRange n : Multiset (Fin n)).map _).sum = _; rfl
    rw [hsum, ← Finset.mul_sum]

lemma hasPauliWeightLe_id {n : ℕ} :
    HasPauliWeightLe 0 (id : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) := by
  refine ⟨[(1, fun _ => Pauli.I)], ?_, ?_⟩
  · intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [pauliWeight]
  · intro c x
    have hfl : applyPauliFlip (fun _ : Fin n => Pauli.I) x = x := by funext i; rfl
    simp [applyPauli, applyPauliPhase, pauliPhase, hfl]

lemma hasPauliWeightLe_comp {n w₁ w₂ : ℕ}
    {T₁ T₂ : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (h₁ : HasPauliWeightLe w₁ T₁) (h₂ : HasPauliWeightLe w₂ T₂) :
    HasPauliWeightLe (w₁ + w₂) (T₁ ∘ T₂) := by
  rcases h₁ with ⟨l₁, hl₁, hT₁⟩
  rcases h₂ with ⟨l₂, hl₂, hT₂⟩
  refine ⟨l₁.flatMap (fun p₁ => l₂.map (fun p₂ =>
      (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i)),
        fun i => pauliMulOp (p₁.2 i) (p₂.2 i)))), ?_, ?_⟩
  · intro q hq
    rcases List.mem_flatMap.mp hq with ⟨p₁, hp₁, hq₂⟩
    rcases List.mem_map.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    exact le_trans (pauliWeight_mul_le p₁.2 p₂.2) (Nat.add_le_add (hl₁ p₁ hp₁) (hl₂ p₂ hp₂))
  · intro c x
    simp only [Function.comp_apply, hT₁]
    have hmap_flat : ∀ (xs : List (ℂ × (Fin n → Pauli))),
        (xs.map (fun p₁ => p₁.1 * applyPauli p₁.2 (T₂ c) x)).sum =
        ((xs.flatMap (fun p₁ => l₂.map (fun p₂ =>
            (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i)),
              fun i => pauliMulOp (p₁.2 i) (p₂.2 i))))).map (fun p => p.1 * applyPauli p.2 c x)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons p₁ xs ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
        congr 1
        have hlin : ∀ (ys : List (ℂ × (Fin n → Pauli))) (y : Fin n → Bool),
            applyPauli p₁.2 (fun z => (ys.map (fun p₂ => p₂.1 * applyPauli p₂.2 c z)).sum) y =
            (ys.map (fun p₂ => p₂.1 * applyPauli p₁.2 (applyPauli p₂.2 c) y)).sum := by
          intro ys y
          induction ys with
          | nil => simp [applyPauli]
          | cons p₂ ys ihy =>
            simp only [List.map_cons, List.sum_cons, applyPauli] at ihy ⊢
            rw [mul_add, ihy]; ring
        have hT₂_fun : T₂ c = fun z => (l₂.map (fun p₂ => p₂.1 * applyPauli p₂.2 c z)).sum :=
          funext (hT₂ c)
        rw [hT₂_fun, hlin l₂ x, List.map_map]
        have hmul_sum : ∀ (ys : List (ℂ × (Fin n → Pauli))),
            p₁.1 * (ys.map (fun p₂ => p₂.1 * applyPauli p₁.2 (applyPauli p₂.2 c) x)).sum =
            (ys.map (fun p₂ => (p₁.1 * p₂.1 * (∏ i : Fin n, pauliMulPhase (p₁.2 i) (p₂.2 i))) *
              applyPauli (fun i => pauliMulOp (p₁.2 i) (p₂.2 i)) c x)).sum := by
          intro ys
          induction ys with
          | nil => simp
          | cons p₂ ys ihy =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihy]
            congr 1
            rw [applyPauli_comp]; ring
        exact hmul_sum l₂
    exact hmap_flat l₁

lemma kl_of_hasPauliWeightLe {n t w : ℕ} (code : IsAdmissiblePICode n t)
    (hw : w ≤ 2 * t) {T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (hT : HasPauliWeightLe w T) :
    ∃ lam : ℂ, ∀ a b : Fin 2, innerProd (code.c a) (T (code.c b)) = if a = b then lam else 0 := by
  rcases hT with ⟨l, hl, hTeq⟩
  have hstep : ∀ (ys : List (ℂ × (Fin n → Pauli))),
      (∀ p ∈ ys, pauliWeight p.2 ≤ 2 * t) →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (code.c a) (fun x => (ys.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum) =
          if a = b then lam else 0 := by
    intro ys hys
    induction ys with
    | nil => refine ⟨0, fun a b => by simp [innerProd]⟩
    | cons p ys ih =>
      obtain ⟨lam₁, hlam₁⟩ := code.kl p.2 (hys p List.mem_cons_self)
      obtain ⟨lam₂, hlam₂⟩ := ih (fun q hq => hys q (List.mem_cons_of_mem _ hq))
      refine ⟨p.1 * lam₁ + lam₂, fun a b => ?_⟩
      have hsplit :
          innerProd (code.c a) (fun x => p.1 * applyPauli p.2 (code.c b) x +
              (ys.map (fun q => q.1 * applyPauli q.2 (code.c b) x)).sum) =
          p.1 * innerProd (code.c a) (applyPauli p.2 (code.c b)) +
            innerProd (code.c a) (fun x => (ys.map (fun q => q.1 * applyPauli q.2 (code.c b) x)).sum) := by
        unfold innerProd
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [List.map_cons, List.sum_cons]
      rw [hsplit, hlam₁ a b, hlam₂ a b]
      by_cases hab : a = b <;> simp [hab]
  obtain ⟨lam, hlam⟩ := hstep l (fun p hp => le_trans (hl p hp) hw)
  refine ⟨lam, fun a b => ?_⟩
  have hfun : T (code.c b) = fun x => (l.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum :=
    funext (hTeq (code.c b))
  rw [hfun, hlam a b]

private lemma trace_rank1_mul_rank1 {ι : Type*} [Fintype ι] (u w : ι → ℂ) (M : Matrix ι ι ℂ) :
    let Ru : Matrix ι ι ℂ := Matrix.of fun i j => u i * star (u j)
    let Rw : Matrix ι ι ℂ := Matrix.of fun i j => w i * star (w j)
    Matrix.trace (Ru * M * Rw * M) = vecInner u (M.mulVec w) * vecInner w (M.mulVec u) := by
  intro Ru Rw
  have hRuM : ∀ i k, (Ru * M) i k = u i * ∑ l, star (u l) * M l k := by
    intro i k
    simp only [Matrix.mul_apply, Ru, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  have hRwM : ∀ k i, (Rw * M) k i = w k * ∑ j, star (w j) * M j i := by
    intro k i
    simp only [Matrix.mul_apply, Rw, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have htr : Matrix.trace (Ru * M * Rw * M) = Matrix.trace ((Ru * M) * (Rw * M)) := by
    simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hRuM, hRwM]
  unfold vecInner Matrix.mulVec dotProduct
  calc ∑ i, ∑ k, (u i * ∑ l, star (u l) * M l k) * (w k * ∑ j, star (w j) * M j i)
      = (∑ k, w k * ∑ l, star (u l) * M l k) * (∑ i, u i * ∑ j, star (w j) * M j i) := by
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ l, star (u l) * ∑ k, M l k * w k) * (∑ j, star (w j) * ∑ i, M j i * u i) := by
          congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem trace_swap_mul_casimirS2_pow {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (k : ℕ) (hk : k ≤ 2 * t) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (casimirS2 n) ^ k)) =
      ((1 : ℂ) / 2) * Matrix.trace (kron P P * (casimirS2 n) ^ k) := by
  intro P
  have hH_pow : ∀ r : ℕ, r ≤ 2 * t →
      Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (heisH n) ^ r)) =
        ((1 : ℂ) / 2) * Matrix.trace (kron P P * (heisH n) ^ r) := by
    intro r hr
    let Jop : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun idx => if idx = 0 then dickeJx n else if idx = 1 then dickeJy n else dickeJz n
    let Pop : Fin 3 → Pauli :=
      fun idx => if idx = 0 then Pauli.X else if idx = 1 then Pauli.Y else Pauli.Z
    have hJ_inter : ∀ (idx : Fin 3) (u : Fin (n + 1) → ℂ),
        collectiveSpin (Pop idx) (dickeEmbed u) = dickeEmbed ((Jop idx).mulVec u) := by
      intro idx u
      fin_cases idx
      · simpa [Jop, Pop] using collectiveSpin_X_dickeEmbed u
      · simpa [Jop, Pop] using collectiveSpin_Y_dickeEmbed u
      · simpa [Jop, Pop] using collectiveSpin_Z_dickeEmbed u
    have hexp : ∀ m : ℕ,
        ∃ (ls : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
          (heisH n) ^ m = (ls.map (fun M => kron M M)).sum ∧
          ∀ M ∈ ls, ∃ T, HasPauliWeightLe m T ∧ ∀ u, T (dickeEmbed u) = dickeEmbed (M.mulVec u) := by
      intro m
      induction m with
      | zero =>
        refine ⟨[1], by simp [kron_one], ?_⟩
        intro M hM; simp only [List.mem_singleton] at hM; subst hM
        exact ⟨id, hasPauliWeightLe_id, fun u => by simp⟩
      | succ m ih =>
        rcases ih with ⟨ls, hls, hT⟩
        refine ⟨(List.finRange 3).flatMap (fun idx => ls.map (fun M => Jop idx * M)), ?_, ?_⟩
        · rw [pow_succ', hls]
          have hH_eq : heisH n = ((List.finRange 3).map (fun idx => kron (Jop idx) (Jop idx))).sum := by
            unfold heisH Jop
            simp [List.finRange, Fin.mk_zero, Fin.mk_one]
            abel
          rw [hH_eq]
          have hmul_sum : ∀ (xs : List (Fin 3)),
              (xs.map (fun idx => kron (Jop idx) (Jop idx))).sum * (ls.map (fun M => kron M M)).sum =
              ((xs.flatMap (fun idx => ls.map (fun M => Jop idx * M))).map (fun N => kron N N)).sum := by
            intro xs
            induction xs with
            | nil => simp
            | cons idx xs ihx =>
              simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
                List.sum_append, ihx]
              congr 1
              have hls_mul : ∀ (ys : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
                  kron (Jop idx) (Jop idx) * (ys.map (fun M => kron M M)).sum =
                  ((ys.map (fun M => Jop idx * M)).map (fun N => kron N N)).sum := by
                intro ys
                induction ys with
                | nil => simp
                | cons M ys ihy =>
                  simp only [List.map_cons, List.sum_cons, mul_add, ihy, kron_mul]
              exact hls_mul ls
          exact hmul_sum (List.finRange 3)
        · intro N hN
          rcases List.mem_flatMap.mp hN with ⟨idx, _, hN'⟩
          rcases List.mem_map.mp hN' with ⟨M, hM, rfl⟩
          obtain ⟨T, hTw, hTint⟩ := hT M hM
          refine ⟨collectiveSpin (Pop idx) ∘ T, ?_, ?_⟩
          · rw [Nat.add_comm]
            exact hasPauliWeightLe_comp (hasPauliWeightLe_single (Pop idx)) hTw
          · intro u
            simp only [Function.comp_apply, hTint, hJ_inter, Matrix.mulVec_mulVec]
    obtain ⟨ls, hls, hT⟩ := hexp r
    have hsingle : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        (∃ lam : ℂ, ∀ a b : Fin 2, vecInner (v a) (M.mulVec (v b)) = if a = b then lam else 0) →
        Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M)) =
          ((1 : ℂ) / 2) * Matrix.trace (kron P P * kron M M) := by
      rintro M ⟨lam, hlam⟩
      let R0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => v 0 i * star (v 0 j)
      let R1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => v 1 i * star (v 1 j)
      have hP_eq : P = R0 + R1 := by ext i j; rfl
      have hPM : Matrix.trace (P * M) = vecInner (v 0) (M.mulVec (v 0)) + vecInner (v 1) (M.mulVec (v 1)) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, vecInner,
          Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      have hPMPM : Matrix.trace (P * M * P * M) =
          vecInner (v 0) (M.mulVec (v 0)) * vecInner (v 0) (M.mulVec (v 0)) +
          vecInner (v 0) (M.mulVec (v 1)) * vecInner (v 1) (M.mulVec (v 0)) +
          vecInner (v 1) (M.mulVec (v 0)) * vecInner (v 0) (M.mulVec (v 1)) +
          vecInner (v 1) (M.mulVec (v 1)) * vecInner (v 1) (M.mulVec (v 1)) := by
        rw [hP_eq]
        simp only [add_mul, mul_add, Matrix.trace_add]
        dsimp only [R0, R1]
        simp only [trace_rank1_mul_rank1]
        ring
      have hLHS : Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M)) =
          Matrix.trace (P * M * P * M) := by
        calc Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * kron M M))
            = Matrix.trace ((kron M M * kron P P) * swapMat (Fin (n + 1))) := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = Matrix.trace (swapMat (Fin (n + 1)) * kron (M * P) (M * P)) := by
                rw [kron_mul, Matrix.trace_mul_comm]
          _ = Matrix.trace ((M * P) * (M * P)) := trace_swapMat_mul_kron (M * P) (M * P)
          _ = Matrix.trace (M * (P * M * P)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (P * M * P * M) := Matrix.trace_mul_comm M (P * M * P)
      have hRHS : Matrix.trace (kron P P * kron M M) = (Matrix.trace (P * M)) * (Matrix.trace (P * M)) := by
        rw [kron_mul, kron_trace]
      rw [hLHS, hRHS, hPMPM, hPM, hlam 0 0, hlam 0 1, hlam 1 0, hlam 1 1]
      simp only [↓reduceIte, Fin.reduceEq]
      ring
    rw [hls]
    have hsum_step : ∀ (ys : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
        (∀ M ∈ ys, ∃ lam : ℂ, ∀ a b : Fin 2, vecInner (v a) (M.mulVec (v b)) = if a = b then lam else 0) →
        Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * (ys.map (fun M => kron M M)).sum)) =
          ((1 : ℂ) / 2) * Matrix.trace (kron P P * (ys.map (fun M => kron M M)).sum) := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons M ys ihy =>
        simp only [List.map_cons, List.sum_cons, mul_add, Matrix.trace_add]
        rw [hsingle M (hys M List.mem_cons_self),
          ihy (fun N hN => hys N (List.mem_cons_of_mem _ hN))]
    refine hsum_step ls (fun M hM => ?_)
    obtain ⟨T, hTw, hTint⟩ := hT M hM
    obtain ⟨lam, hlam⟩ := kl_of_hasPauliWeightLe code hr hTw
    refine ⟨lam, fun a b => ?_⟩
    unfold vecInner
    rw [← dickeEmbed_innerProd, ← hTint, hv a, hv b, hlam a b]
  have hcomm : Commute ((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ))
      ((2 : ℂ) • heisH n) := by
    simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      mul_comm]
  rw [casimirS2_eq_heisH, hcomm.add_pow]
  have hterm : ∀ x ∈ Finset.range (k + 1),
      Matrix.trace (kron P P * (swapMat (Fin (n + 1)) *
        (((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)) ^ x *
          ((2 : ℂ) • heisH n) ^ (k - x) * ((k.choose x : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)))) =
      ((1 : ℂ) / 2) * Matrix.trace (kron P P *
        (((((n * (n + 2) : ℕ) : ℂ) / 2) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)) ^ x *
          ((2 : ℂ) • heisH n) ^ (k - x) * ((k.choose x : ℕ) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ))) := by
    intro x hx
    have hkx : k - x ≤ 2 * t := by omega
    have hnat : ∀ (A : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (m : ℕ),
        A * (m : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) = (m : ℂ) • A := by
      intro A m
      have hm : (m : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) = (m : ℂ) • (1 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) := by
        ext p q
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        change (Matrix.diagonal (fun _ => (m : ℂ))) p q = _
        simp [Matrix.diagonal]
      rw [hm, mul_smul_comm, mul_one]
    simp only [smul_pow, one_pow, mul_smul_comm, smul_mul_assoc, one_mul, hnat,
      Matrix.trace_smul, smul_eq_mul]
    rw [hH_pow (k - x) hkx]
    ring
  simp only [Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl hterm

end PIQEC.Lower
