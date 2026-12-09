import PIQEC.Lower.TwoCopyProjectors

/-!
# Exact Tridiagonal Action of the Adjoint-Casimir Superoperator `adjL` on `spinProj`

Proves `adjL_spinProj`:
`adjL n (spinProj n a) = ∑ b : Fin (n + 1), ((tridiagL n b a : ℚ) : ℂ) • spinProj n b`
via the commutator identities:
1. `sum_K_S2_K`: `∑_α K_α S² K_α = (j(j+1) - 1) S² + 2 j(j+1) I`
2. `double_comm_S2_K_aux`: `[S², [S², K_α]] = 2 (S² K_α + K_α S²) - 2 S² S_α`
3. `SWAP` symmetry on `Π_b`: `Π_b J1_α Π_b = Π_b K_α Π_b = (1/2) S_α Π_b`
-/

namespace PIQEC.Lower

open Matrix

private lemma comm_Kx_Ky (n : ℕ) : Kx n * Ky n - Ky n * Kx n = Complex.I • Kz n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJx_dickeJy, kron_smul_right]

private lemma comm_Ky_Kz (n : ℕ) : Ky n * Kz n - Kz n * Ky n = Complex.I • Kx n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJy_dickeJz, kron_smul_right]

private lemma comm_Kz_Kx (n : ℕ) : Kz n * Kx n - Kx n * Kz n = Complex.I • Ky n := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, mul_one, ← kron_sub_right, comm_dickeJz_dickeJx, kron_smul_right]

private lemma comm_Sx_Ky (n : ℕ) : Sx n * Ky n - Ky n * Sx n = Complex.I • Kz n := by
  unfold Sx J1x Ky
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJx n) (dickeJy n)]
  have h := comm_Kx_Ky n; unfold Kx Ky at h
  calc kron 1 (dickeJy n) * kron (dickeJx n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJy n) -
        (kron 1 (dickeJy n) * kron (dickeJx n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJx n))
      = kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n) := by abel
    _ = Complex.I • Kz n := h

private lemma comm_Sy_Kx (n : ℕ) : Sy n * Kx n - Kx n * Sy n = -Complex.I • Kz n := by
  unfold Sy J1y Kx
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJy n) (dickeJx n)]
  have h := comm_Kx_Ky n; unfold Kx Ky at h
  calc kron 1 (dickeJx n) * kron (dickeJy n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJx n) -
        (kron 1 (dickeJx n) * kron (dickeJy n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJy n))
      = -(kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n)) := by abel
    _ = -Complex.I • Kz n := by rw [h, neg_smul]

private lemma comm_Sy_Kz (n : ℕ) : Sy n * Kz n - Kz n * Sy n = Complex.I • Kx n := by
  unfold Sy J1y Kz
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJy n) (dickeJz n)]
  have h := comm_Ky_Kz n; unfold Ky Kz at h
  calc kron 1 (dickeJz n) * kron (dickeJy n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJz n) -
        (kron 1 (dickeJz n) * kron (dickeJy n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJy n))
      = kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n) := by abel
    _ = Complex.I • Kx n := h

private lemma comm_Sz_Ky (n : ℕ) : Sz n * Ky n - Ky n * Sz n = -Complex.I • Kx n := by
  unfold Sz J1z Ky
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJz n) (dickeJy n)]
  have h := comm_Ky_Kz n; unfold Ky Kz at h
  calc kron 1 (dickeJy n) * kron (dickeJz n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJy n) -
        (kron 1 (dickeJy n) * kron (dickeJz n) 1 + kron 1 (dickeJy n) * kron 1 (dickeJz n))
      = -(kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n)) := by abel
    _ = -Complex.I • Kx n := by rw [h, neg_smul]

private lemma comm_Sz_Kx (n : ℕ) : Sz n * Kx n - Kx n * Sz n = Complex.I • Ky n := by
  unfold Sz J1z Kx
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJz n) (dickeJx n)]
  have h := comm_Kz_Kx n; unfold Kz Kx at h
  calc kron 1 (dickeJx n) * kron (dickeJz n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJx n) -
        (kron 1 (dickeJx n) * kron (dickeJz n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJz n))
      = kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n) := by abel
    _ = Complex.I • Ky n := h

private lemma comm_Sx_Kz (n : ℕ) : Sx n * Kz n - Kz n * Sx n = -Complex.I • Ky n := by
  unfold Sx J1x Kz
  rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K (dickeJx n) (dickeJz n)]
  have h := comm_Kz_Kx n; unfold Kz Kx at h
  calc kron 1 (dickeJz n) * kron (dickeJx n) 1 + kron 1 (dickeJx n) * kron 1 (dickeJz n) -
        (kron 1 (dickeJz n) * kron (dickeJx n) 1 + kron 1 (dickeJz n) * kron 1 (dickeJx n))
      = -(kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n)) := by abel
    _ = -Complex.I • Ky n := by rw [h, neg_smul]

private lemma comm_Sx_Kx (n : ℕ) : Sx n * Kx n = Kx n * Sx n := by
  unfold Sx J1x Kx; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sy_Ky (n : ℕ) : Sy n * Ky n = Ky n * Sy n := by
  unfold Sy J1y Ky; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sz_Kz (n : ℕ) : Sz n * Kz n = Kz n * Sz n := by
  unfold Sz J1z Kz; rw [Matrix.add_mul, Matrix.mul_add, comm_J1_K]

private lemma comm_Sx_Sy (n : ℕ) : Sx n * Sy n - Sy n * Sx n = Complex.I • Sz n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJx n) 1 * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron (dickeJx n) 1 =
      Complex.I • kron (dickeJz n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJx_dickeJy, kron_smul_left]
  have h2 := comm_Kx_Ky n; unfold Kx Ky Kz at h2
  have hc1 := comm_J1_K (dickeJx n) (dickeJy n)
  have hc2 := comm_J1_K (dickeJy n) (dickeJx n)
  calc (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n)) -
        (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n))
      = (kron (dickeJx n) 1 * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron (dickeJx n) 1) +
        (kron 1 (dickeJx n) * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron 1 (dickeJx n)) +
        (kron (dickeJx n) 1 * kron 1 (dickeJy n) - kron 1 (dickeJy n) * kron (dickeJx n) 1) +
        (kron 1 (dickeJx n) * kron (dickeJy n) 1 - kron (dickeJy n) 1 * kron 1 (dickeJx n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJz n) 1 + kron 1 (dickeJz n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma comm_Sy_Sz (n : ℕ) : Sy n * Sz n - Sz n * Sy n = Complex.I • Sx n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJy n) 1 * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron (dickeJy n) 1 =
      Complex.I • kron (dickeJx n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJy_dickeJz, kron_smul_left]
  have h2 := comm_Ky_Kz n; unfold Ky Kz Kx at h2
  have hc1 := comm_J1_K (dickeJy n) (dickeJz n)
  have hc2 := comm_J1_K (dickeJz n) (dickeJy n)
  calc (kron (dickeJy n) 1 + kron 1 (dickeJy n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n)) -
        (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJy n) 1 + kron 1 (dickeJy n))
      = (kron (dickeJy n) 1 * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron (dickeJy n) 1) +
        (kron 1 (dickeJy n) * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron 1 (dickeJy n)) +
        (kron (dickeJy n) 1 * kron 1 (dickeJz n) - kron 1 (dickeJz n) * kron (dickeJy n) 1) +
        (kron 1 (dickeJy n) * kron (dickeJz n) 1 - kron (dickeJz n) 1 * kron 1 (dickeJy n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJx n) 1 + kron 1 (dickeJx n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma comm_Sz_Sx (n : ℕ) : Sz n * Sx n - Sx n * Sz n = Complex.I • Sy n := by
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz
  have h1 : kron (dickeJz n) 1 * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron (dickeJz n) 1 =
      Complex.I • kron (dickeJy n) 1 := by
    rw [kron_mul, kron_mul, mul_one, ← kron_sub_left, comm_dickeJz_dickeJx, kron_smul_left]
  have h2 := comm_Kz_Kx n; unfold Kz Kx Ky at h2
  have hc1 := comm_J1_K (dickeJz n) (dickeJx n)
  have hc2 := comm_J1_K (dickeJx n) (dickeJz n)
  calc (kron (dickeJz n) 1 + kron 1 (dickeJz n)) * (kron (dickeJx n) 1 + kron 1 (dickeJx n)) -
        (kron (dickeJx n) 1 + kron 1 (dickeJx n)) * (kron (dickeJz n) 1 + kron 1 (dickeJz n))
      = (kron (dickeJz n) 1 * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron 1 (dickeJz n)) +
        (kron (dickeJz n) 1 * kron 1 (dickeJx n) - kron 1 (dickeJx n) * kron (dickeJz n) 1) +
        (kron 1 (dickeJz n) * kron (dickeJx n) 1 - kron (dickeJx n) 1 * kron 1 (dickeJz n)) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = Complex.I • (kron (dickeJy n) 1 + kron 1 (dickeJy n)) := by
          rw [h1, h2, hc1, ← hc2, sub_self, sub_self, add_zero, add_zero, smul_add]

private lemma sum_K_sq (n : ℕ) :
    Kx n * Kx n + Ky n * Ky n + Kz n * Kz n = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
  unfold Kx Ky Kz
  rw [kron_mul, kron_mul, kron_mul, mul_one, ← kron_add_right, ← kron_add_right,
    dickeJ_casimir, kron_smul_right, kron_one]

private lemma S_dot_K (n : ℕ) :
    Sx n * Kx n + Sy n * Ky n + Sz n * Kz n = ((1 : ℂ) / 2) • casimirS2 n := by
  rw [casimirS2_eq_heisH]
  have hK := sum_K_sq n
  unfold Kx Ky Kz at hK
  unfold Sx Sy Sz J1x J1y J1z Kx Ky Kz heisH
  simp only [Matrix.add_mul, kron_mul, mul_one, one_mul]
  calc kron (dickeJx n) (dickeJx n) + kron 1 (dickeJx n * dickeJx n) +
        (kron (dickeJy n) (dickeJy n) + kron 1 (dickeJy n * dickeJy n)) +
        (kron (dickeJz n) (dickeJz n) + kron 1 (dickeJz n * dickeJz n))
      = (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)) +
        (kron 1 (dickeJx n) * kron 1 (dickeJx n) + kron 1 (dickeJy n) * kron 1 (dickeJy n) +
          kron 1 (dickeJz n) * kron 1 (dickeJz n)) := by
          simp only [kron_mul, mul_one]; abel
    _ = (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) + kron (dickeJz n) (dickeJz n)) +
        (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by rw [hK]
    _ = ((1 : ℂ) / 2) • ((((n * (n + 2) : ℕ) : ℂ) / 2) • 1 +
          (2 : ℂ) • (kron (dickeJx n) (dickeJx n) + kron (dickeJy n) (dickeJy n) +
            kron (dickeJz n) (dickeJz n))) := by
          rw [smul_add, smul_smul, smul_smul]
          have h1 : ((1 : ℂ) / 2) * (((n * (n + 2) : ℕ) : ℂ) / 2) = (((n * (n + 2) : ℕ) : ℂ) / 4) := by ring
          have h2 : ((1 : ℂ) / 2) * 2 = 1 := by norm_num
          rw [h1, h2, one_smul]; abel

private lemma sum_K_mul_K_mul_K {n : ℕ} (A B C : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hcas : A * A + B * B + C * C = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1)
    (hBC : B * C - C * B = Complex.I • A)
    (hCA : C * A - A * C = Complex.I • B)
    (hAB : A * B - B * A = Complex.I • C) :
    A * A * A + B * A * B + C * A * C = ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • A := by
  have hBA : B * A = A * B - Complex.I • C := by
    calc B * A = A * B - (A * B - B * A) := by abel
      _ = A * B - Complex.I • C := by rw [hAB]
  have hCA' : C * A = A * C + Complex.I • B := by
    calc C * A = A * C + (C * A - A * C) := by abel
      _ = A * C + Complex.I • B := by rw [hCA]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc A * A * A + B * A * B + C * A * C
      = A * A * A + (A * B - Complex.I • C) * B + (A * C + Complex.I • B) * C := by rw [hBA, hCA']
    _ = A * (A * A + B * B + C * C) + Complex.I • (B * C - C * B) := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
            Matrix.mul_assoc, smul_sub]; abel
    _ = A * ((((n * (n + 2) : ℕ) : ℂ) / 4) • 1) + Complex.I • (Complex.I • A) := by rw [hcas, hBC]
    _ = ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • A := by
          rw [mul_smul_comm, mul_one, smul_smul, hI2, sub_smul, neg_one_smul, one_smul]; abel

lemma sum_K_S2_K (n : ℕ) :
    Kx n * casimirS2 n * Kx n + Ky n * casimirS2 n * Ky n + Kz n * casimirS2 n * Kz n =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n +
        (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 := by
  have hcas := sum_K_sq n
  have hKx := sum_K_mul_K_mul_K (Kx n) (Ky n) (Kz n) hcas (comm_Ky_Kz n) (comm_Kz_Kx n) (comm_Kx_Ky n)
  have hKy := sum_K_mul_K_mul_K (Ky n) (Kz n) (Kx n) (by rw [← hcas]; abel)
    (comm_Kz_Kx n) (comm_Kx_Ky n) (comm_Ky_Kz n)
  have hKz := sum_K_mul_K_mul_K (Kz n) (Kx n) (Ky n) (by rw [← hcas]; abel)
    (comm_Kx_Ky n) (comm_Ky_Kz n) (comm_Kz_Kx n)
  have hH : heisH n = J1x n * Kx n + J1y n * Ky n + J1z n * Kz n := by
    unfold heisH J1x J1y J1z Kx Ky Kz
    simp only [kron_mul, mul_one, one_mul]
  have hKHK : Kx n * heisH n * Kx n + Ky n * heisH n * Ky n + Kz n * heisH n * Kz n =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • heisH n := by
    rw [hH]
    have hpull : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        Kx n * (kron A 1 * M) * Kx n + Ky n * (kron A 1 * M) * Ky n + Kz n * (kron A 1 * M) * Kz n =
        kron A 1 * (Kx n * M * Kx n + Ky n * M * Ky n + Kz n * M * Kz n) := by
      intro A M
      have c1 : Kx n * kron A 1 = kron A 1 * Kx n := (comm_J1_K A (dickeJx n)).symm
      have c2 : Ky n * kron A 1 = kron A 1 * Ky n := (comm_J1_K A (dickeJy n)).symm
      have c3 : Kz n * kron A 1 = kron A 1 * Kz n := (comm_J1_K A (dickeJz n)).symm
      calc Kx n * (kron A 1 * M) * Kx n + Ky n * (kron A 1 * M) * Ky n + Kz n * (kron A 1 * M) * Kz n
          = (Kx n * kron A 1) * M * Kx n + (Ky n * kron A 1) * M * Ky n + (Kz n * kron A 1) * M * Kz n := by
              simp only [Matrix.mul_assoc]
        _ = (kron A 1 * Kx n) * M * Kx n + (kron A 1 * Ky n) * M * Ky n + (kron A 1 * Kz n) * M * Kz n := by
              rw [c1, c2, c3]
        _ = kron A 1 * (Kx n * M * Kx n + Ky n * M * Ky n + Kz n * M * Kz n) := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul]
    have hrearr :
        Kx n * (J1x n * Kx n) * Kx n + Kx n * (J1y n * Ky n) * Kx n + Kx n * (J1z n * Kz n) * Kx n +
        (Ky n * (J1x n * Kx n) * Ky n + Ky n * (J1y n * Ky n) * Ky n + Ky n * (J1z n * Kz n) * Ky n) +
        (Kz n * (J1x n * Kx n) * Kz n + Kz n * (J1y n * Ky n) * Kz n + Kz n * (J1z n * Kz n) * Kz n) =
        (Kx n * (J1x n * Kx n) * Kx n + Ky n * (J1x n * Kx n) * Ky n + Kz n * (J1x n * Kx n) * Kz n) +
        (Kx n * (J1y n * Ky n) * Kx n + Ky n * (J1y n * Ky n) * Ky n + Kz n * (J1y n * Ky n) * Kz n) +
        (Kx n * (J1z n * Kz n) * Kx n + Ky n * (J1z n * Kz n) * Ky n + Kz n * (J1z n * Kz n) * Kz n) := by abel
    rw [hrearr]
    unfold J1x J1y J1z
    rw [hpull, hpull, hpull]
    have hKy' : Kx n * Ky n * Kx n + Ky n * Ky n * Ky n + Kz n * Ky n * Kz n =
        ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • Ky n := by rw [← hKy]; abel
    have hKz' : Kx n * Kz n * Kx n + Ky n * Kz n * Ky n + Kz n * Kz n * Kz n =
        ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • Kz n := by rw [← hKz]; abel
    rw [hKx, hKy', hKz', mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add]
  rw [casimirS2_eq_heisH]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have h1 :
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Kx n * Kx n) + (2 : ℂ) • (Kx n * heisH n * Kx n)) +
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Ky n * Ky n) + (2 : ℂ) • (Ky n * heisH n * Ky n)) +
      ((((n * (n + 2) : ℕ) : ℂ) / 2) • (Kz n * Kz n) + (2 : ℂ) • (Kz n * heisH n * Kz n)) =
      (((n * (n + 2) : ℕ) : ℂ) / 2) • (Kx n * Kx n + Ky n * Ky n + Kz n * Kz n) +
      (2 : ℂ) • (Kx n * heisH n * Kx n + Ky n * heisH n * Ky n + Kz n * heisH n * Kz n) := by
    simp only [smul_add]; abel
  rw [h1, hcas, hKHK]
  simp only [smul_add, smul_smul]
  have hc1 : (((n * (n + 2) : ℕ) : ℂ) / 2) * (((n * (n + 2) : ℕ) : ℂ) / 4) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * (((n * (n + 2) : ℕ) : ℂ) / 2) +
      (((n * (n + 2) : ℕ) : ℂ) / 2) := by ring
  have hc2 : (2 : ℂ) * ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * 2 := by ring
  rw [hc1, hc2, add_smul]
  abel

private lemma comm_S2_K_aux {n : ℕ}
    (S1 S2 S3 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hS1K1 : S1 * K1 = K1 * S1)
    (hS2K1 : S2 * K1 - K1 * S2 = -Complex.I • K3)
    (hS3K1 : S3 * K1 - K1 * S3 = Complex.I • K2)
    (hS2K3 : S2 * K3 - K3 * S2 = Complex.I • K1)
    (hS3K2 : S3 * K2 - K2 * S3 = -Complex.I • K1) :
    casimirS2 n * K1 - K1 * casimirS2 n =
      (2 * Complex.I) • (S3 * K2 - S2 * K3) - (2 : ℂ) • K1 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : S2 * S2 * K1 - K1 * (S2 * S2) = -Complex.I • (S2 * K3 + K3 * S2) := by
    calc S2 * S2 * K1 - K1 * (S2 * S2)
        = S2 * (S2 * K1 - K1 * S2) + (S2 * K1 - K1 * S2) * S2 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = S2 * (-Complex.I • K3) + (-Complex.I • K3) * S2 := by rw [hS2K1]
      _ = -Complex.I • (S2 * K3 + K3 * S2) := by simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h3 : S3 * S3 * K1 - K1 * (S3 * S3) = Complex.I • (S3 * K2 + K2 * S3) := by
    calc S3 * S3 * K1 - K1 * (S3 * S3)
        = S3 * (S3 * K1 - K1 * S3) + (S3 * K1 - K1 * S3) * S3 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = S3 * (Complex.I • K2) + (Complex.I • K2) * S3 := by rw [hS3K1]
      _ = Complex.I • (S3 * K2 + K2 * S3) := by simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h1 : S1 * S1 * K1 - K1 * (S1 * S1) = 0 := by
    rw [Matrix.mul_assoc, hS1K1, ← Matrix.mul_assoc, hS1K1, Matrix.mul_assoc, sub_self]
  have hK3S2 : K3 * S2 = S2 * K3 - Complex.I • K1 := by
    calc K3 * S2 = S2 * K3 - (S2 * K3 - K3 * S2) := by abel
      _ = S2 * K3 - Complex.I • K1 := by rw [hS2K3]
  have hK2S3 : K2 * S3 = S3 * K2 + Complex.I • K1 := by
    calc K2 * S3 = S3 * K2 - (S3 * K2 - K2 * S3) := by abel
      _ = S3 * K2 + Complex.I • K1 := by rw [hS3K2, neg_smul, sub_neg_eq_add]
  rw [hS2_def]
  calc (S1 * S1 + S2 * S2 + S3 * S3) * K1 - K1 * (S1 * S1 + S2 * S2 + S3 * S3)
      = (S1 * S1 * K1 - K1 * (S1 * S1)) + (S2 * S2 * K1 - K1 * (S2 * S2)) +
        (S3 * S3 * K1 - K1 * (S3 * S3)) := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = -(Complex.I • (S2 * K3 + (S2 * K3 - Complex.I • K1))) +
        Complex.I • (S3 * K2 + (S3 * K2 + Complex.I • K1)) := by
          rw [h1, zero_add, h2, h3, hK3S2, hK2S3, neg_smul]
    _ = -(Complex.I • (S2 * K3) + (Complex.I • (S2 * K3) - (Complex.I * Complex.I) • K1)) +
        (Complex.I • (S3 * K2) + (Complex.I • (S3 * K2) + (Complex.I * Complex.I) • K1)) := by
          simp only [smul_add, smul_sub, smul_smul]
    _ = (2 * Complex.I) • (S3 * K2 - S2 * K3) - (2 : ℂ) • K1 := by
          rw [hI2, neg_one_smul, smul_sub, two_mul, add_smul, add_smul, two_smul]
          abel

private lemma comm_S2_S_aux {n : ℕ}
    (S1 S2 S3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hS1S2 : S1 * S2 - S2 * S1 = Complex.I • S3)
    (hS3S1 : S3 * S1 - S1 * S3 = Complex.I • S2) :
    casimirS2 n * S1 = S1 * casimirS2 n := by
  have h2 : S2 * S2 * S1 - S1 * (S2 * S2) = -(Complex.I • (S2 * S3 + S3 * S2)) := by
    calc S2 * S2 * S1 - S1 * (S2 * S2)
        = -(S2 * (S1 * S2 - S2 * S1) + (S1 * S2 - S2 * S1) * S2) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = -(Complex.I • (S2 * S3 + S3 * S2)) := by
            rw [hS1S2]; simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  have h3 : S3 * S3 * S1 - S1 * (S3 * S3) = Complex.I • (S3 * S2 + S2 * S3) := by
    calc S3 * S3 * S1 - S1 * (S3 * S3)
        = S3 * (S3 * S1 - S1 * S3) + (S3 * S1 - S1 * S3) * S3 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = Complex.I • (S3 * S2 + S2 * S3) := by
            rw [hS3S1]; simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  rw [hS2_def]; apply sub_eq_zero.mp
  calc (S1 * S1 + S2 * S2 + S3 * S3) * S1 - S1 * (S1 * S1 + S2 * S2 + S3 * S3)
      = (S2 * S2 * S1 - S1 * (S2 * S2)) + (S3 * S3 * S1 - S1 * (S3 * S3)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 0 := by rw [h2, h3, add_comm (S3 * S2)]; abel

private lemma double_comm_S2_K_aux {n : ℕ}
    (S1 S2 S3 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_def : casimirS2 n = S1 * S1 + S2 * S2 + S3 * S3)
    (hSdotK : S1 * K1 + S2 * K2 + S3 * K3 = ((1 : ℂ) / 2) • casimirS2 n)
    (hS1K1 : S1 * K1 = K1 * S1) (hS2K2 : S2 * K2 = K2 * S2) (hS3K3 : S3 * K3 = K3 * S3)
    (hS1K2 : S1 * K2 - K2 * S1 = Complex.I • K3) (hS2K1 : S2 * K1 - K1 * S2 = -Complex.I • K3)
    (hS2K3 : S2 * K3 - K3 * S2 = Complex.I • K1) (hS3K2 : S3 * K2 - K2 * S3 = -Complex.I • K1)
    (hS3K1 : S3 * K1 - K1 * S3 = Complex.I • K2) (hS1K3 : S1 * K3 - K3 * S1 = -Complex.I • K2)
    (hS1S2 : S1 * S2 - S2 * S1 = Complex.I • S3)
    (hS2S3 : S2 * S3 - S3 * S2 = Complex.I • S1)
    (hS3S1 : S3 * S1 - S1 * S3 = Complex.I • S2) :
    casimirS2 n * (casimirS2 n * K1 - K1 * casimirS2 n) -
      (casimirS2 n * K1 - K1 * casimirS2 n) * casimirS2 n =
    (2 : ℂ) • (casimirS2 n * K1 + K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hS2_def2 : casimirS2 n = S2 * S2 + S3 * S3 + S1 * S1 := by rw [hS2_def]; abel
  have hS2_def3 : casimirS2 n = S3 * S3 + S1 * S1 + S2 * S2 := by rw [hS2_def]; abel
  have hc1 := comm_S2_K_aux S1 S2 S3 K1 K2 K3 hS2_def hS1K1 hS2K1 hS3K1 hS2K3 hS3K2
  have hc2 := comm_S2_K_aux S2 S3 S1 K2 K3 K1 hS2_def2 hS2K2 hS3K2 hS1K2 hS3K1 hS1K3
  have hc3 := comm_S2_K_aux S3 S1 S2 K3 K1 K2 hS2_def3 hS3K3 hS1K3 hS2K3 hS1K2 hS2K1
  have hS2S1_c := comm_S2_S_aux S1 S2 S3 hS2_def hS1S2 hS3S1
  have hS2S2_c := comm_S2_S_aux S2 S3 S1 hS2_def2 hS2S3 hS1S2
  have hS2S3_c := comm_S2_S_aux S3 S1 S2 hS2_def3 hS3S1 hS2S3
  have hstep1 :
      casimirS2 n * (S3 * K2 - S2 * K3) - (S3 * K2 - S2 * K3) * casimirS2 n =
        S3 * (casimirS2 n * K2 - K2 * casimirS2 n) - S2 * (casimirS2 n * K3 - K3 * casimirS2 n) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc (casimirS2 n) S3 K2, hS2S3_c, Matrix.mul_assoc,
        ← Matrix.mul_assoc (casimirS2 n) S2 K3, hS2S2_c, Matrix.mul_assoc,
        Matrix.mul_assoc S3 K2 (casimirS2 n), Matrix.mul_assoc S2 K3 (casimirS2 n)]
    abel
  have hS3S1' : S3 * S1 = S1 * S3 + Complex.I • S2 := by
    calc S3 * S1 = S1 * S3 + (S3 * S1 - S1 * S3) := by abel
      _ = S1 * S3 + Complex.I • S2 := by rw [hS3S1]
  have hS2S1' : S2 * S1 = S1 * S2 - Complex.I • S3 := by
    calc S2 * S1 = S1 * S2 - (S1 * S2 - S2 * S1) := by abel
      _ = S1 * S2 - Complex.I • S3 := by rw [hS1S2]
  have hS23K : S2 * K2 + S3 * K3 = ((1 : ℂ) / 2) • casimirS2 n - S1 * K1 := by
    calc S2 * K2 + S3 * K3 = (S1 * K1 + S2 * K2 + S3 * K3) - S1 * K1 := by abel
      _ = ((1 : ℂ) / 2) • casimirS2 n - S1 * K1 := by rw [hSdotK]
  have hcross : S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2) =
      ((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
    calc S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2)
        = (S3 * S1) * K3 + (S2 * S1) * K2 - (S2 * S2 + S3 * S3) * K1 := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = (S1 * S3 + Complex.I • S2) * K3 + (S1 * S2 - Complex.I • S3) * K2 - (S2 * S2 + S3 * S3) * K1 := by
            rw [hS3S1', hS2S1']
      _ = S1 * (S2 * K2 + S3 * K3) - (S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, smul_sub,
              Matrix.mul_assoc]; abel
      _ = S1 * (((1 : ℂ) / 2) • casimirS2 n - S1 * K1) - (S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [hS23K]
      _ = ((1 : ℂ) / 2) • (casimirS2 n * S1) - (S1 * S1 + S2 * S2 + S3 * S3) * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [Matrix.mul_sub, mul_smul_comm, ← hS2S1_c]
            simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = ((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • (S3 * K2 - S2 * K3) := by
            rw [← hS2_def]
  have h4I2 : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by linear_combination 4 * hI2
  have h4I : (-4 : ℂ) * Complex.I = -(4 * Complex.I) := by ring
  have h4half : (-4 : ℂ) * ((1 : ℂ) / 2) = -2 := by norm_num
  have h22 : (2 * Complex.I) * (2 : ℂ) = 4 * Complex.I := by ring
  have h4eq : (4 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (casimirS2 n * K1) = (2 : ℂ) • (casimirS2 n * K1) := by
    rw [← sub_smul]; norm_num
  let W := S3 * K2 - S2 * K3
  calc casimirS2 n * (casimirS2 n * K1 - K1 * casimirS2 n) -
        (casimirS2 n * K1 - K1 * casimirS2 n) * casimirS2 n
      = casimirS2 n * ((2 * Complex.I) • W - (2 : ℂ) • K1) -
        ((2 * Complex.I) • W - (2 : ℂ) • K1) * casimirS2 n := by rw [hc1]
    _ = (2 * Complex.I) • (casimirS2 n * W - W * casimirS2 n) -
        (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    _ = (2 * Complex.I) • (S3 * ((2 * Complex.I) • (S1 * K3 - S3 * K1) - (2 : ℂ) • K2) -
          S2 * ((2 * Complex.I) • (S2 * K1 - S1 * K2) - (2 : ℂ) • K3)) -
        (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by rw [hstep1, hc2, hc3]
    _ = ((2 * Complex.I) * (2 * Complex.I)) • (S3 * (S1 * K3 - S3 * K1) - S2 * (S2 * K1 - S1 * K2)) -
        ((2 * Complex.I) * 2) • W - (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          dsimp only [W]
          simp only [Matrix.mul_sub, mul_smul_comm, smul_sub, smul_smul]; abel
    _ = (-4 : ℂ) • (((1 : ℂ) / 2) • (casimirS2 n * S1) - casimirS2 n * K1 - Complex.I • W) -
        (4 * Complex.I) • W - (2 : ℂ) • (casimirS2 n * K1 - K1 * casimirS2 n) := by
          rw [h4I2, h22, hcross]
    _ = (-2 : ℂ) • (casimirS2 n * S1) - (-4 : ℂ) • (casimirS2 n * K1) - (-(4 * Complex.I)) • W -
        (4 * Complex.I) • W - ((2 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (K1 * casimirS2 n)) := by
          rw [smul_sub, smul_sub, smul_smul, h4half, smul_smul, h4I]
          congr 1
          rw [smul_sub]
    _ = ((4 : ℂ) • (casimirS2 n * K1) - (2 : ℂ) • (casimirS2 n * K1)) +
        (2 : ℂ) • (K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
          simp only [neg_smul]; abel
    _ = (2 : ℂ) • (casimirS2 n * K1 + K1 * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S1) := by
          rw [h4eq, smul_add]

private lemma comm_spinProj_of_comm_S2 {n : ℕ} (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hM : casimirS2 n * M = M * casimirS2 n) (a : Fin (n + 1)) :
    M * spinProj n a = spinProj n a * M := by
  unfold spinProj
  have hprod : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
      (hc : (s : Set (Fin (n + 1))).Pairwise fun x y => Commute (f x) (f y))
      (hf : ∀ x ∈ s, M * f x = f x * M),
      M * s.noncommProd f hc = s.noncommProd f hc * M := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _ _; simp
    | cons x s hx ih =>
      intro f hc hf
      rw [Finset.noncommProd_cons, ← Matrix.mul_assoc, hf x (Finset.mem_cons_self x s),
        Matrix.mul_assoc, ih f (hc.mono (by intro y hy; exact Finset.mem_cons_of_mem hy))
          (fun y hy => hf y (Finset.mem_cons_of_mem hy)), ← Matrix.mul_assoc]
  exact hprod _ _ _ (fun x _ => by
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, hM])

private lemma spinProj_mul_K_mul_spinProj_eq_zero {n : ℕ}
    (K_op S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hS2_S : casimirS2 n * S_op = S_op * casimirS2 n)
    (hdc : casimirS2 n * (casimirS2 n * K_op - K_op * casimirS2 n) -
        (casimirS2 n * K_op - K_op * casimirS2 n) * casimirS2 n =
      (2 : ℂ) • (casimirS2 n * K_op + K_op * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S_op))
    (b a : Fin (n + 1)) (hba : b ≠ a) (hfar : ¬ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) :
    spinProj n b * K_op * spinProj n a = 0 := by
  have hS_orth : spinProj n b * S_op * spinProj n a = 0 := by
    rw [Matrix.mul_assoc, comm_spinProj_of_comm_S2 S_op hS2_S a, ← Matrix.mul_assoc,
      spinProj_mul_spinProj, if_neg hba, zero_mul]
  let la : ℂ := ((a.1 * (a.1 + 1) : ℕ) : ℂ)
  let lb : ℂ := ((b.1 * (b.1 + 1) : ℕ) : ℂ)
  have hsand := congrArg (fun M => spinProj n b * M * spinProj n a) hdc
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, Matrix.mul_assoc] at hsand
  have hLb : spinProj n b * casimirS2 n = lb • spinProj n b := spinProj_mul_casimirS2 n b
  have hRa : casimirS2 n * spinProj n a = la • spinProj n a := casimirS2_mul_spinProj n a
  have hL :
      spinProj n b * (casimirS2 n * (casimirS2 n * (K_op * spinProj n a))) -
      spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) -
      (spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) -
       spinProj n b * (K_op * (casimirS2 n * (casimirS2 n * spinProj n a)))) =
      ((lb - la) ^ 2) • (spinProj n b * (K_op * spinProj n a)) := by
    have t1 : spinProj n b * (casimirS2 n * (casimirS2 n * (K_op * spinProj n a))) =
        (lb * lb) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [← Matrix.mul_assoc, hLb, smul_mul_assoc, ← Matrix.mul_assoc, hLb, smul_mul_assoc, smul_smul]
    have t2 : spinProj n b * (casimirS2 n * (K_op * (casimirS2 n * spinProj n a))) =
        (lb * la) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [hRa, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, hLb, smul_mul_assoc, smul_smul, mul_comm]
    have t3 : spinProj n b * (K_op * (casimirS2 n * (casimirS2 n * spinProj n a))) =
        (la * la) • (spinProj n b * (K_op * spinProj n a)) := by
      rw [hRa, mul_smul_comm, hRa, smul_smul, mul_smul_comm, mul_smul_comm]
    rw [t1, t2, t3]
    have hsq : (lb - la) ^ 2 = lb * lb - lb * la - (lb * la - la * la) := by ring
    rw [hsq, sub_smul, sub_smul, sub_smul]
  have hR :
      (2 : ℂ) • (spinProj n b * (casimirS2 n * (K_op * spinProj n a))) +
      (2 : ℂ) • (spinProj n b * (K_op * (casimirS2 n * spinProj n a))) -
      (2 : ℂ) • (spinProj n b * (casimirS2 n * (S_op * spinProj n a))) =
      (2 * (lb + la)) • (spinProj n b * (K_op * spinProj n a)) := by
    have hS0 : spinProj n b * (casimirS2 n * (S_op * spinProj n a)) = 0 := by
      rw [← Matrix.mul_assoc, hLb, smul_mul_assoc, ← Matrix.mul_assoc, hS_orth, smul_zero]
    rw [hS0, smul_zero, sub_zero, ← Matrix.mul_assoc, hLb, smul_mul_assoc,
      hRa, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  rw [hL, hR] at hsand
  have hfac : (((lb - la) ^ 2) - 2 * (lb + la)) • (spinProj n b * (K_op * spinProj n a)) = 0 := by
    rw [sub_smul, hsand, sub_self]
  have hcoef_ne : (lb - la) ^ 2 - 2 * (lb + la) ≠ 0 := by
    intro hc
    have hZ : (((b.1 : ℤ) - a.1) ^ 2 - 1) * (((b.1 : ℤ) + a.1 + 1) ^ 2 - 1) = 0 := by
      have hC : ((((b.1 : ℤ) - a.1) ^ 2 - 1) * (((b.1 : ℤ) + a.1 + 1) ^ 2 - 1) : ℂ) = 0 := by
        dsimp only [la, lb] at hc
        push_cast at hc ⊢
        linear_combination hc
      exact_mod_cast hC
    rcases mul_eq_zero.mp hZ with h1 | h2
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h1) with h | h <;> exact hfar (by omega)
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h2) with h | h
      · exact hba (Fin.ext (by omega))
      · omega
  rw [Matrix.mul_assoc]
  exact (smul_eq_zero.mp hfac).resolve_left hcoef_ne

private lemma comm_KPK_of_comm_S {n : ℕ}
    (P S1 K1 K2 K3 : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hP : S1 * P = P * S1)
    (h1 : S1 * K1 = K1 * S1)
    (h2 : S1 * K2 - K2 * S1 = Complex.I • K3)
    (h3 : S1 * K3 - K3 * S1 = -Complex.I • K2) :
    S1 * (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) =
      (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) * S1 := by
  have h2' : S1 * K2 = K2 * S1 + Complex.I • K3 := by
    calc S1 * K2 = K2 * S1 + (S1 * K2 - K2 * S1) := by abel
      _ = K2 * S1 + Complex.I • K3 := by rw [h2]
  have h2'' : K2 * S1 = S1 * K2 - Complex.I • K3 := by rw [h2']; abel
  have h3' : S1 * K3 = K3 * S1 - Complex.I • K2 := by
    calc S1 * K3 = K3 * S1 + (S1 * K3 - K3 * S1) := by abel
      _ = K3 * S1 - Complex.I • K2 := by rw [h3, neg_smul]; abel
  have h3'' : K3 * S1 = S1 * K3 + Complex.I • K2 := by rw [h3']; abel
  have hK2 : S1 * (K2 * P * K2) - (K2 * P * K2) * S1 =
      Complex.I • (K3 * P * K2 + K2 * P * K3) := by
    have hA : (S1 * K2) * P * K2 = (K2 * S1 + Complex.I • K3) * P * K2 := by rw [h2']
    have hB : K2 * P * (K2 * S1) = K2 * P * (S1 * K2 - Complex.I • K3) := by rw [h2'']
    calc S1 * (K2 * P * K2) - (K2 * P * K2) * S1
        = (S1 * K2) * P * K2 - K2 * P * (K2 * S1) := by simp only [Matrix.mul_assoc]
      _ = (K2 * S1 + Complex.I • K3) * P * K2 - K2 * P * (S1 * K2 - Complex.I • K3) := by rw [hA, hB]
      _ = K2 * (S1 * P - P * S1) * K2 + Complex.I • (K3 * P * K2 + K2 * P * K3) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc,
              mul_smul_comm, smul_add, Matrix.mul_assoc]; abel
      _ = Complex.I • (K3 * P * K2 + K2 * P * K3) := by
            rw [hP, sub_self, mul_zero, zero_mul, zero_add]
  have hK3 : S1 * (K3 * P * K3) - (K3 * P * K3) * S1 =
      -(Complex.I • (K2 * P * K3 + K3 * P * K2)) := by
    have hA : (S1 * K3) * P * K3 = (K3 * S1 - Complex.I • K2) * P * K3 := by rw [h3']
    have hB : K3 * P * (K3 * S1) = K3 * P * (S1 * K3 + Complex.I • K2) := by rw [h3'']
    calc S1 * (K3 * P * K3) - (K3 * P * K3) * S1
        = (S1 * K3) * P * K3 - K3 * P * (K3 * S1) := by simp only [Matrix.mul_assoc]
      _ = (K3 * S1 - Complex.I • K2) * P * K3 - K3 * P * (S1 * K3 + Complex.I • K2) := by rw [hA, hB]
      _ = K3 * (S1 * P - P * S1) * K3 - Complex.I • (K2 * P * K3 + K3 * P * K2) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, smul_mul_assoc,
              mul_smul_comm, smul_add, Matrix.mul_assoc]; abel
      _ = -(Complex.I • (K2 * P * K3 + K3 * P * K2)) := by
            rw [hP, sub_self, mul_zero, zero_mul, zero_sub]
  have hK1 : S1 * (K1 * P * K1) = (K1 * P * K1) * S1 := by
    calc S1 * (K1 * P * K1)
        = (S1 * K1) * P * K1 := by simp only [Matrix.mul_assoc]
      _ = K1 * (S1 * P) * K1 := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = K1 * P * (S1 * K1) := by rw [hP]; simp only [Matrix.mul_assoc]
      _ = (K1 * P * K1) * S1 := by rw [h1]; simp only [Matrix.mul_assoc]
  apply sub_eq_zero.mp
  calc S1 * (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) -
        (K1 * P * K1 + K2 * P * K2 + K3 * P * K3) * S1
      = (S1 * (K1 * P * K1) - (K1 * P * K1) * S1) +
        (S1 * (K2 * P * K2) - (K2 * P * K2) * S1) +
        (S1 * (K3 * P * K3) - (K3 * P * K3) * S1) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = 0 := by
          rw [hK1, sub_self, zero_add, hK2, hK3]
          rw [add_comm (K3 * P * K2) (K2 * P * K3), add_neg_cancel]

private lemma comm_casimirS2_of_comm_Sxyz {n : ℕ} (M : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (hx : Sx n * M = M * Sx n) (hy : Sy n * M = M * Sy n) (hz : Sz n * M = M * Sz n) :
    casimirS2 n * M = M * casimirS2 n := by
  have h1 : Sx n * Sx n * M = M * (Sx n * Sx n) := by
    rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
  have h2 : Sy n * Sy n * M = M * (Sy n * Sy n) := by
    rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hy, Matrix.mul_assoc]
  have h3 : Sz n * Sz n * M = M * (Sz n * Sz n) := by
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  unfold casimirS2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3]

private lemma sum_K_spinProj_K_comm_S2 (n : ℕ) (a : Fin (n + 1)) :
    casimirS2 n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * casimirS2 n := by
  have hS2_Sx := comm_S2_S_aux (Sx n) (Sy n) (Sz n) rfl (comm_Sx_Sy n) (comm_Sz_Sx n)
  have hS2_Sy := comm_S2_S_aux (Sy n) (Sz n) (Sx n) (by unfold casimirS2; abel) (comm_Sy_Sz n) (comm_Sx_Sy n)
  have hS2_Sz := comm_S2_S_aux (Sz n) (Sx n) (Sy n) (by unfold casimirS2; abel) (comm_Sz_Sx n) (comm_Sy_Sz n)
  have hSxX := comm_KPK_of_comm_S (spinProj n a) (Sx n) (Kx n) (Ky n) (Kz n)
    (comm_spinProj_of_comm_S2 _ hS2_Sx a) (comm_Sx_Kx n) (comm_Sx_Ky n) (comm_Sx_Kz n)
  have hSyX : Sy n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * Sy n := by
    have h := comm_KPK_of_comm_S (spinProj n a) (Sy n) (Ky n) (Kz n) (Kx n)
      (comm_spinProj_of_comm_S2 _ hS2_Sy a) (comm_Sy_Ky n) (comm_Sy_Kz n) (comm_Sy_Kx n)
    have hX : Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n + Kx n * spinProj n a * Kx n =
        Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n := by abel
    rwa [hX] at h
  have hSzX : Sz n * (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) =
      (Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n) * Sz n := by
    have h := comm_KPK_of_comm_S (spinProj n a) (Sz n) (Kz n) (Kx n) (Ky n)
      (comm_spinProj_of_comm_S2 _ hS2_Sz a) (comm_Sz_Kz n) (comm_Sz_Kx n) (comm_Sz_Ky n)
    have hX : Kz n * spinProj n a * Kz n + Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n =
        Kx n * spinProj n a * Kx n + Ky n * spinProj n a * Ky n + Kz n * spinProj n a * Kz n := by abel
    rwa [hX] at h
  exact comm_casimirS2_of_comm_Sxyz _ hSxX hSyX hSzX

/-- **Exact Tridiagonal Formula for `adjL` on the Spin Projectors `Π_a`**:
`adjL n (spinProj n a) = ∑ b, (tridiagL n b a : ℂ) • spinProj n b`. -/
theorem adjL_spinProj (n : ℕ) (a : Fin (n + 1)) :
    adjL n (spinProj n a) = ∑ b : Fin (n + 1), ((tridiagL n b a : ℚ) : ℂ) • spinProj n b := by
  let X (c : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    Kx n * spinProj n c * Kx n + Ky n * spinProj n c * Ky n + Kz n * spinProj n c * Kz n
  have hS2_Sx := comm_S2_S_aux (Sx n) (Sy n) (Sz n) rfl (comm_Sx_Sy n) (comm_Sz_Sx n)
  have hS2_Sy := comm_S2_S_aux (Sy n) (Sz n) (Sx n) (by unfold casimirS2; abel) (comm_Sy_Sz n) (comm_Sx_Sy n)
  have hS2_Sz := comm_S2_S_aux (Sz n) (Sx n) (Sy n) (by unfold casimirS2; abel) (comm_Sz_Sx n) (comm_Sy_Sz n)
  have hdc_x := double_comm_S2_K_aux (Sx n) (Sy n) (Sz n) (Kx n) (Ky n) (Kz n) rfl (S_dot_K n)
    (comm_Sx_Kx n) (comm_Sy_Ky n) (comm_Sz_Kz n) (comm_Sx_Ky n) (comm_Sy_Kx n)
    (comm_Sy_Kz n) (comm_Sz_Ky n) (comm_Sz_Kx n) (comm_Sx_Kz n)
    (comm_Sx_Sy n) (comm_Sy_Sz n) (comm_Sz_Sx n)
  have hdc_y := double_comm_S2_K_aux (Sy n) (Sz n) (Sx n) (Ky n) (Kz n) (Kx n)
    (by unfold casimirS2; abel) (by rw [← S_dot_K n]; abel)
    (comm_Sy_Ky n) (comm_Sz_Kz n) (comm_Sx_Kx n) (comm_Sy_Kz n) (comm_Sz_Ky n)
    (comm_Sz_Kx n) (comm_Sx_Kz n) (comm_Sx_Ky n) (comm_Sy_Kx n)
    (comm_Sy_Sz n) (comm_Sz_Sx n) (comm_Sx_Sy n)
  have hdc_z := double_comm_S2_K_aux (Sz n) (Sx n) (Sy n) (Kz n) (Kx n) (Ky n)
    (by unfold casimirS2; abel) (by rw [← S_dot_K n]; abel)
    (comm_Sz_Kz n) (comm_Sx_Kx n) (comm_Sy_Ky n) (comm_Sz_Kx n) (comm_Sx_Kz n)
    (comm_Sx_Ky n) (comm_Sy_Kx n) (comm_Sy_Kz n) (comm_Sz_Ky n)
    (comm_Sz_Sx n) (comm_Sx_Sy n) (comm_Sy_Sz n)
  -- Step 1: Diagonal block `Π_b X(b) Π_b = (b(b+1)/4) Π_b`
  have hdiag : ∀ b : Fin (n + 1),
      spinProj n b * X b * spinProj n b = (((b.1 * (b.1 + 1) : ℕ) : ℂ) / 4) • spinProj n b := by
    intro b
    have hK_half : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        spinProj n b * kron 1 A * spinProj n b =
          ((1 : ℂ) / 2) • (spinProj n b * (kron A 1 + kron 1 A) * spinProj n b) := by
      intro A
      have hswap : spinProj n b * kron A 1 * spinProj n b = spinProj n b * kron 1 A * spinProj n b := by
        have hs1 := spinProj_mul_swapMat n b
        have hs2 := swapMat_mul_spinProj n b
        let sgn : ℂ := if (n - b.1) % 2 = 0 then 1 else -1
        have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        calc spinProj n b * kron A 1 * spinProj n b
            = (sgn * sgn) • (spinProj n b * kron A 1 * spinProj n b) := by rw [hsgn2, one_smul]
          _ = (sgn • spinProj n b) * kron A 1 * (sgn • spinProj n b) := by
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = (spinProj n b * swapMat (Fin (n + 1))) * kron A 1 * (swapMat (Fin (n + 1)) * spinProj n b) := by
                conv_lhs => arg 1; arg 1; rw [← hs1]
                conv_lhs => arg 2; rw [← hs2]
          _ = spinProj n b * (swapMat (Fin (n + 1)) * kron A 1 * swapMat (Fin (n + 1))) * spinProj n b := by
                simp only [Matrix.mul_assoc]
          _ = spinProj n b * kron 1 A * spinProj n b := by rw [swapMat_mul_kron]
      rw [Matrix.mul_add, Matrix.add_mul, hswap, ← two_smul ℂ, smul_smul]
      norm_num
    have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
    have hterm : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        S_op = kron A 1 + kron 1 A → casimirS2 n * S_op = S_op * casimirS2 n →
        spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b =
          ((1 : ℂ) / 4) • (S_op * S_op * spinProj n b) := by
      intro A S_op hSdef hScomm
      have hc := comm_spinProj_of_comm_S2 S_op hScomm b
      have hkh := hK_half A
      rw [← hSdef] at hkh
      have hsq : (spinProj n b * kron 1 A * spinProj n b) * (spinProj n b * kron 1 A * spinProj n b) =
          spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b := by
        calc (spinProj n b * kron 1 A * spinProj n b) * (spinProj n b * kron 1 A * spinProj n b)
            = spinProj n b * kron 1 A * (spinProj n b * spinProj n b) * kron 1 A * spinProj n b := by
                simp only [Matrix.mul_assoc]
          _ = spinProj n b * (kron 1 A * spinProj n b * kron 1 A) * spinProj n b := by
                rw [hPi2]; simp only [Matrix.mul_assoc]
      rw [← hsq, hkh]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hcol : spinProj n b * S_op * spinProj n b * (spinProj n b * S_op * spinProj n b) =
          S_op * S_op * spinProj n b := by
        calc spinProj n b * S_op * spinProj n b * (spinProj n b * S_op * spinProj n b)
            = (spinProj n b * S_op) * (spinProj n b * spinProj n b) * (S_op * spinProj n b) := by
                simp only [Matrix.mul_assoc]
          _ = (S_op * spinProj n b) * spinProj n b * (S_op * spinProj n b) := by rw [← hc, hPi2]
          _ = S_op * (spinProj n b * spinProj n b) * S_op * spinProj n b := by simp only [Matrix.mul_assoc]
          _ = S_op * (spinProj n b * S_op) * spinProj n b := by rw [hPi2]; simp only [Matrix.mul_assoc]
          _ = S_op * (S_op * spinProj n b) * spinProj n b := by rw [← hc]
          _ = S_op * S_op * (spinProj n b * spinProj n b) := by simp only [Matrix.mul_assoc]
          _ = S_op * S_op * spinProj n b := by rw [hPi2]
      rw [hcol]
      norm_num
    dsimp only [X]
    unfold Kx Ky Kz
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hterm (dickeJx n) (Sx n) rfl hS2_Sx, hterm (dickeJy n) (Sy n) rfl hS2_Sy,
      hterm (dickeJz n) (Sz n) rfl hS2_Sz, ← smul_add, ← smul_add, ← Matrix.add_mul, ← Matrix.add_mul]
    change ((1 : ℂ) / 4) • (casimirS2 n * spinProj n b) = _
    rw [casimirS2_mul_spinProj, smul_smul]
    congr 1; ring
  -- Step 2: Off-tridiagonal blocks vanish
  have hfar0 : ∀ b c : Fin (n + 1), b ≠ c → ¬ (b.1 = c.1 + 1 ∨ c.1 = b.1 + 1) →
      spinProj n b * X c * spinProj n b = 0 := by
    intro b c hbc hfar
    have hkill : ∀ (K_op S_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
        casimirS2 n * S_op = S_op * casimirS2 n →
        (casimirS2 n * (casimirS2 n * K_op - K_op * casimirS2 n) -
          (casimirS2 n * K_op - K_op * casimirS2 n) * casimirS2 n =
          (2 : ℂ) • (casimirS2 n * K_op + K_op * casimirS2 n) - (2 : ℂ) • (casimirS2 n * S_op)) →
        spinProj n b * (K_op * spinProj n c * K_op) * spinProj n b = 0 := by
      intro K_op S_op hS hdc
      have h0 := spinProj_mul_K_mul_spinProj_eq_zero K_op S_op hS hdc b c hbc hfar
      calc spinProj n b * (K_op * spinProj n c * K_op) * spinProj n b
          = (spinProj n b * K_op * spinProj n c) * (K_op * spinProj n b) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    dsimp only [X]
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hkill _ _ hS2_Sx hdc_x, hkill _ _ hS2_Sy hdc_y, hkill _ _ hS2_Sz hdc_z, add_zero, add_zero]
  -- Step 3: Solve the 2×2 system for each b
  have hblock : ∀ b c : Fin (n + 1),
      spinProj n b * X c * spinProj n b =
        (if c.1 = b.1 then (((b.1 * (b.1 + 1) : ℕ) : ℂ) / 4)
         else if c.1 + 1 = b.1 then
           ((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) / (4 * (2 * (b.1 : ℂ) + 1))
         else if c.1 = b.1 + 1 then
           (((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) / (4 * (2 * (b.1 : ℂ) + 1))
         else 0) • spinProj n b := by
    intro b
    have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
    have hsum1 : (∑ c : Fin (n + 1), spinProj n b * X c * spinProj n b) =
        (((n * (n + 2) : ℕ) : ℂ) / 4) • spinProj n b := by
      have hXsum : (∑ c : Fin (n + 1), X c) = (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 := by
        dsimp only [X]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_spinProj, mul_one]
        exact sum_K_sq n
      rw [← Finset.sum_mul, ← Finset.mul_sum, hXsum, mul_smul_comm, mul_one, smul_mul_assoc, hPi2]
    have hsum2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b)) =
        ((((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * ((b.1 * (b.1 + 1) : ℕ) : ℂ) +
          (((n * (n + 2) : ℕ) : ℂ) / 2))) • spinProj n b := by
      have hS2sum : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • spinProj n c) = casimirS2 n := by
        simpa using (casimirS2_pow_eq_sum_spinProj n 1).symm
      have hXsum2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • X c) =
          ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n + (((n * (n + 2) : ℕ) : ℂ) / 2) • 1 := by
        dsimp only [X]
        have h1 : ∀ K_op : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ,
            (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (K_op * spinProj n c * K_op)) =
              K_op * casimirS2 n * K_op := by
          intro K_op
          rw [← hS2sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => by simp only [mul_smul_comm, smul_mul_assoc])
        simp only [smul_add, Finset.sum_add_distrib, h1]
        exact sum_K_S2_K n
      calc (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b))
          = spinProj n b * (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • X c) * spinProj n b := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun c _ => by simp only [mul_smul_comm, smul_mul_assoc])
        _ = spinProj n b * (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • casimirS2 n +
              (((n * (n + 2) : ℕ) : ℂ) / 2) • 1) * spinProj n b := by rw [hXsum2]
        _ = (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * ((b.1 * (b.1 + 1) : ℕ) : ℂ) +
              (((n * (n + 2) : ℕ) : ℂ) / 2)) • spinProj n b := by
              simp only [Matrix.mul_add, mul_smul_comm, smul_mul_assoc, mul_one,
                spinProj_mul_casimirS2, hPi2, smul_smul, ← add_smul]
    let prev : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
      if h : 0 < b.1 then spinProj n b * X ⟨b.1 - 1, by omega⟩ * spinProj n b else 0
    let next : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
      if h : b.1 < n then spinProj n b * X ⟨b.1 + 1, by omega⟩ * spinProj n b else 0
    have hcol1 : (∑ c : Fin (n + 1), spinProj n b * X c * spinProj n b) =
        prev + spinProj n b * X b * spinProj n b + next := by
      have hterm : ∀ c : Fin (n + 1),
          spinProj n b * X c * spinProj n b =
            (if c.1 + 1 = b.1 then spinProj n b * X c * spinProj n b else 0) +
            (if c = b then spinProj n b * X c * spinProj n b else 0) +
            (if c.1 = b.1 + 1 then spinProj n b * X c * spinProj n b else 0) := by
        intro c
        by_cases h1 : c.1 + 1 = b.1
        · have h2 : c ≠ b := fun h => by subst h; omega
          have h3 : c.1 ≠ b.1 + 1 := by omega
          rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero]
        · by_cases h2 : c = b
          · subst h2; have h3 : c.1 ≠ c.1 + 1 := by omega
            rw [if_neg h1, if_pos rfl, if_neg h3, zero_add, add_zero]
          · by_cases h3 : c.1 = b.1 + 1
            · rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
            · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
              exact hfar0 b c (Ne.symm h2) (by omega)
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · dsimp only [prev]
          by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let c₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ c : Fin (n + 1),
                (if c.1 + 1 = b.1 then spinProj n b * X c * spinProj n b else 0) =
                if c = c₀ then spinProj n b * X c * spinProj n b else 0 := by
              intro c; refine if_congr ⟨fun h => Fin.ext (by dsimp [c₀]; omega), fun h => by subst h; dsimp [c₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
          · rw [dif_neg hb0]
            refine Finset.sum_eq_zero (fun c _ => ?_)
            have hne : c.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
      · dsimp only [next]
        by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let c₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ c : Fin (n + 1),
              (if c.1 = b.1 + 1 then spinProj n b * X c * spinProj n b else 0) =
              if c = c₀ then spinProj n b * X c * spinProj n b else 0 := by
            intro c; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
        · rw [dif_neg hbn]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hne : c.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    have hcol2 : (∑ c : Fin (n + 1), ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b)) =
        (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • prev +
        ((b.1 * (b.1 + 1) : ℕ) : ℂ) • (spinProj n b * X b * spinProj n b) +
        (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • next := by
      have hterm : ∀ c : Fin (n + 1),
          ((c.1 * (c.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b) =
            (if c.1 + 1 = b.1 then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0) +
            (if c = b then ((b.1 * (b.1 + 1) : ℕ) : ℂ) • (spinProj n b * X c * spinProj n b) else 0) +
            (if c.1 = b.1 + 1 then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0) := by
        intro c
        by_cases h1 : c.1 + 1 = b.1
        · have h2 : c ≠ b := fun h => by subst h; omega
          have h3 : c.1 ≠ b.1 + 1 := by omega
          rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero]
          congr 1
          have hb_eq : (b.1 : ℂ) = (c.1 : ℂ) + 1 := by exact_mod_cast h1.symm
          rw [hb_eq]; push_cast; ring
        · by_cases h2 : c = b
          · subst h2; have h3 : c.1 ≠ c.1 + 1 := by omega
            rw [if_neg h1, if_pos rfl, if_neg h3, zero_add, add_zero]
          · by_cases h3 : c.1 = b.1 + 1
            · rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
              congr 1
              have hc_eq : (c.1 : ℂ) = (b.1 : ℂ) + 1 := by exact_mod_cast h3
              push_cast; rw [hc_eq]; ring
            · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
              rw [hfar0 b c (Ne.symm h2) (by omega), smul_zero]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · dsimp only [prev]
          by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let c₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ c : Fin (n + 1),
                (if c.1 + 1 = b.1 then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0) =
                if c = c₀ then (((b.1 : ℂ) - 1) * (b.1 : ℂ)) • (spinProj n b * X c * spinProj n b) else 0 := by
              intro c; refine if_congr ⟨fun h => Fin.ext (by dsimp [c₀]; omega), fun h => by subst h; dsimp [c₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
          · rw [dif_neg hb0, smul_zero]
            refine Finset.sum_eq_zero (fun c _ => ?_)
            have hne : c.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
      · dsimp only [next]
        by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let c₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ c : Fin (n + 1),
              (if c.1 = b.1 + 1 then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0) =
              if c = c₀ then (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2)) • (spinProj n b * X c * spinProj n b) else 0 := by
            intro c; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun c _ => hcongr c), Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
        · rw [dif_neg hbn, smul_zero]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hne : c.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    rw [hcol1, hdiag b] at hsum1
    rw [hcol2, hdiag b] at hsum2
    have hdenom_ne : (4 * (2 * (b.1 : ℂ) + 1)) ≠ 0 := by
      have : (2 * b.1 + 1 : ℕ) ≠ 0 := by omega
      have hC : ((2 * b.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr this
      push_cast at hC
      exact mul_ne_zero (by norm_num) hC
    have hprev : prev = (((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) /
        (4 * (2 * (b.1 : ℂ) + 1))) • spinProj n b := by
      ext p q
      have e1 := congrFun (congrFun hsum1 p) q
      have e2 := congrFun (congrFun hsum2 p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat] at e1 e2 ⊢
      have hlin : (4 * (2 * (b.1 : ℂ) + 1)) * prev p q =
          ((b.1 : ℂ) * (((n + 1 : ℂ) ^ 2) - (b.1 : ℂ) ^ 2)) * spinProj n b p q := by
        linear_combination 2 * (((b.1 : ℂ) + 1) * ((b.1 : ℂ) + 2) * e1 - e2)
      rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne]
      linear_combination hlin
    have hnext : next = ((((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) /
        (4 * (2 * (b.1 : ℂ) + 1))) • spinProj n b := by
      ext p q
      have e1 := congrFun (congrFun hsum1 p) q
      have e2 := congrFun (congrFun hsum2 p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat] at e1 e2 ⊢
      have hlin : (4 * (2 * (b.1 : ℂ) + 1)) * next p q =
          (((b.1 + 1 : ℂ)) * (((n + 1 : ℂ) ^ 2) - ((b.1 + 1 : ℂ)) ^ 2)) * spinProj n b p q := by
        linear_combination 2 * (e2 - ((b.1 : ℂ) - 1) * (b.1 : ℂ) * e1)
      rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne]
      linear_combination hlin
    intro c
    by_cases hcb : c.1 = b.1
    · rw [if_pos hcb, show c = b from Fin.ext hcb]; exact hdiag b
    · rw [if_neg hcb]
      by_cases h1 : c.1 + 1 = b.1
      · rw [if_pos h1]
        have hb0 : 0 < b.1 := by omega
        have hc_eq : c = ⟨b.1 - 1, by omega⟩ := Fin.ext (show c.1 = b.1 - 1 by omega)
        rw [hc_eq]
        simpa [prev, hb0] using hprev
      · rw [if_neg h1]
        by_cases h2 : c.1 = b.1 + 1
        · rw [if_pos h2]
          have hbn : b.1 < n := by have := c.2; omega
          have hc_eq : c = ⟨b.1 + 1, by omega⟩ := Fin.ext (show c.1 = b.1 + 1 by omega)
          rw [hc_eq]
          simpa [next, hbn] using hnext
        · rw [if_neg h2, zero_smul]
          exact hfar0 b c (fun h => hcb (congrArg Fin.val h).symm) (by omega)
  -- Step 4: Since X(a) commutes with S², X(a) = ∑_b Π_b X(a) Π_b!
  have hXa_decomp : X a = ∑ b : Fin (n + 1), spinProj n b * X a * spinProj n b := by
    have hcomm_pi : ∀ b : Fin (n + 1), X a * spinProj n b = spinProj n b * X a :=
      fun b => comm_spinProj_of_comm_S2 (X a) (sum_K_spinProj_K_comm_S2 n a) b
    calc X a = (∑ b : Fin (n + 1), spinProj n b) * X a := by rw [sum_spinProj, one_mul]
      _ = ∑ b : Fin (n + 1), spinProj n b * X a := Finset.sum_mul _ _ _
      _ = ∑ b : Fin (n + 1), spinProj n b * X a * spinProj n b := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have hPi2 : spinProj n b * spinProj n b = spinProj n b := by rw [spinProj_mul_spinProj, if_pos rfl]
            rw [Matrix.mul_assoc, hcomm_pi b, ← Matrix.mul_assoc, hPi2]
  -- Step 5: Combine into adjL n (spinProj n a) = ∑ b, tridiagL n b a • Π_b!
  unfold adjL
  have hPa_sum : (((n * (n + 2) : ℕ) : ℂ) / 2) • spinProj n a =
      ∑ b : Fin (n + 1), (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b := by
    have hcongr : ∀ b : Fin (n + 1),
        (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b =
        if b = a then (((n * (n + 2) : ℕ) : ℂ) / 2) • spinProj n b else 0 := by
      intro b; by_cases h : b = a
      · subst h; simp
      · have h' : a.1 ≠ b.1 := fun he => h (Fin.ext he.symm)
        simp [h, h']
    rw [Finset.sum_congr rfl (fun b _ => hcongr b), Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
  rw [hPa_sum]
  change (∑ b : Fin (n + 1), (if a.1 = b.1 then (((n * (n + 2) : ℕ) : ℂ) / 2) else 0) • spinProj n b) -
      (2 : ℂ) • X a = _
  rw [hXa_decomp, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [hblock b a, smul_smul, ← sub_smul]
  congr 1
  unfold tridiagL
  by_cases h0 : a.1 = b.1
  · simp only [h0, ↓reduceIte]; push_cast; ring
  · simp only [h0, ↓reduceIte]
    by_cases h1 : a.1 + 1 = b.1
    · simp only [h1, ↓reduceIte, Rat.cast_div, Rat.cast_inv, Rat.cast_neg, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv,
        mul_inv]
      ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a.1 = b.1 + 1
      · simp only [h2, ↓reduceIte, Rat.cast_div, Rat.cast_inv, Rat.cast_neg, Rat.cast_mul, Rat.cast_sub,
          Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv,
          mul_inv]
        ring
      · simp only [h2, ↓reduceIte]; push_cast; ring

end PIQEC.Lower
