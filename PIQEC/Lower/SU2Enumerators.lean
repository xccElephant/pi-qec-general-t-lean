import PIQEC.Lower.TwoCopyAdjoint
import PIQEC.Lower.ScalarLP

/-!
# Soundness Bridge from `IsAdmissiblePICode n t` to the `SU(2)` Scalar Enumerator LP

Proves `su2_scalar_lp_soundness`:
Given any `IsAdmissiblePICode n t` and any rational matrices `F, M : Fin (n + 1) → Fin (n + 1) → ℚ`
and degree-`≤ 2 * t` polynomial coefficients `polyC` satisfying 7 finite rational identities:
  1. `F 0 a = 1 / (n + 1)`
  2. `∑ l, F l a = (-1)^(n - a)`
  3. `∑ a, F l a * tridiagL n b a = l(l + 1) * F l b`
  4. `M l a = (-1)^l * F l a`
  5. `M * M = I`
  6. `(M * F) l a = F l a * (-1)^(n - a)`
  7. `F l a = ∑ k ≤ 2 * t, polyC l k * (a(a + 1))^k` for `l ≤ 2 * t`

there exists a real vector `A : Fin (n + 1) → ℝ` satisfying EVERY primal constraint of the
`K = 2` scalar `SU(2)` LP.
-/

namespace PIQEC.Lower

open Matrix

private lemma re_sum_c {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s

private lemma im_sum_c {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im :=
  map_sum Complex.imAddGroupHom f s

/-- Hilbert–Schmidt inner product `⟨X, Y⟩_HS = Tr(Xᴴ Y)` on `Mat_{n+1}(ℂ)`. -/
def hsInner {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  Matrix.trace (Xᴴ * Y)

lemma hsInner_self_re_nonneg {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ (hsInner X X).re ∧ (hsInner X X).im = 0 := by
  have h : hsInner X X = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((Complex.normSq (X j i) : ℝ) : ℂ) := by
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [h]
  constructor
  · rw [re_sum_c]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rw [re_sum_c]
    refine Finset.sum_nonneg (fun j _ => by simp [Complex.normSq_nonneg])
  · rw [im_sum_c]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [im_sum_c]
    exact Finset.sum_eq_zero (fun j _ => Complex.ofReal_im _)

/-- Reshuffling superoperator `T_op Ω : End(V) → End(V)` defined by
`(T_op Ω X)_{u, v} = ∑_{r, s} Ω_{(r, u), (s, v)} X_{s, r}`. -/
def reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun u v => ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), Ω (r, u) (s, v) * X s r

/-- Adjoint Casimir operator `C_ad(X) = (n(n+2)/2) X - 2 (Jx X Jx + Jy X Jy + Jz X Jz)` on `End(V)`. -/
noncomputable def adjCasimir (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (((n * (n + 2) : ℕ) : ℂ) / 2) • X -
    (2 : ℂ) • (dickeJx n * X * dickeJx n + dickeJy n * X * dickeJy n + dickeJz n * X * dickeJz n)

lemma reshuffleOp_swapMat {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (swapMat (Fin (n + 1))) X = X := by
  ext u v
  simp only [reshuffleOp, swapMat, Matrix.of_apply]
  have hin : ∀ r : Fin (n + 1),
      (∑ s : Fin (n + 1), (if r = v ∧ u = s then (1 : ℂ) else 0) * X s r) =
        if r = v then X u r else 0 := by
    intro r; by_cases hr : r = v
    · subst hr; simp
    · simp [hr]
  simp_rw [hin]; simp

lemma reshuffleOp_add {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (Ω₁ + Ω₂) X = reshuffleOp Ω₁ X + reshuffleOp Ω₂ X := by
  ext u v
  simp only [reshuffleOp, Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]

lemma reshuffleOp_sub {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (Ω₁ - Ω₂) X = reshuffleOp Ω₁ X - reshuffleOp Ω₂ X := by
  ext u v
  simp only [reshuffleOp, Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]

lemma reshuffleOp_smul {n : ℕ} (c : ℂ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (c • Ω) X = c • reshuffleOp Ω X := by
  ext u v
  simp only [reshuffleOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma reshuffleOp_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp (∑ i ∈ s, f i) X = ∑ i ∈ s, reshuffleOp (f i) X := by
  induction s using Finset.cons_induction with
  | empty => ext u v; simp [reshuffleOp]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, reshuffleOp_add, ih]

lemma reshuffleOp_X_add {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    reshuffleOp Ω (X + Y) = reshuffleOp Ω X + reshuffleOp Ω Y := by
  ext u v
  simp only [reshuffleOp, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]

lemma reshuffleOp_kron1_conj {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * reshuffleOp Ω X * A = reshuffleOp (kron 1 A * Ω * kron 1 A) X := by
  ext u v
  simp only [Matrix.mul_apply, reshuffleOp, kron, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hK : ∀ r s : Fin (n + 1),
      (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1),
        (∑ y₁ : Fin (n + 1), ∑ y₂ : Fin (n + 1),
          ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) *
        ((if x₁ = s then (1 : ℂ) else 0) * A x₂ v)) =
      ∑ k₁ : Fin (n + 1), ∑ k₂ : Fin (n + 1), A u k₁ * Ω (r, k₁) (s, k₂) * A k₂ v := by
    intro r s
    have hinner1 : ∀ x₁ x₂ : Fin (n + 1),
        (∑ y₁ : Fin (n + 1), ∑ y₂ : Fin (n + 1),
          ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) =
        ∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂) := by
      intro x₁ x₂
      have h0 : ∀ y₁ : Fin (n + 1),
          (∑ y₂ : Fin (n + 1), ((if r = y₁ then (1 : ℂ) else 0) * A u y₂) * Ω (y₁, y₂) (x₁, x₂)) =
          if r = y₁ then ∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂) else 0 := by
        intro y₁; by_cases hy : r = y₁
        · subst hy; simp
        · simp [hy]
      simp_rw [h0]; simp
    simp_rw [hinner1]
    have hinner2 : ∀ x₁ : Fin (n + 1),
        (∑ x₂ : Fin (n + 1), (∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (x₁, x₂)) *
          ((if x₁ = s then (1 : ℂ) else 0) * A x₂ v)) =
        if x₁ = s then ∑ x₂ : Fin (n + 1), (∑ y₂ : Fin (n + 1), A u y₂ * Ω (r, y₂) (s, x₂)) * A x₂ v else 0 := by
      intro x₁; by_cases hx : x₁ = s
      · subst hx; simp
      · simp [hx]
    simp_rw [hinner2]
    rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hK]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder ∑ k₂, ∑ k₁, ∑ r, ∑ s to ∑ r, ∑ s, ∑ k₁, ∑ k₂
  calc ∑ k₂, ∑ k₁, ∑ r, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v
      = ∑ k₂, ∑ r, ∑ k₁, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun k₂ _ => Finset.sum_comm)
    _ = ∑ r, ∑ k₂, ∑ k₁, ∑ s, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v := Finset.sum_comm
    _ = ∑ r, ∑ k₂, ∑ s, ∑ k₁, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k₂ _ => Finset.sum_comm))
    _ = ∑ r, ∑ s, ∑ k₂, ∑ k₁, A u k₁ * (Ω (r, k₁) (s, k₂) * X s r) * A k₂ v :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ r, ∑ s, ∑ k₁, ∑ k₂, A u k₁ * Ω (r, k₁) (s, k₂) * A k₂ v * X s r :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => by ring))))

lemma adjCasimir_reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    adjCasimir n (reshuffleOp Ω X) = reshuffleOp (adjL n Ω) X := by
  unfold adjCasimir adjL Kx Ky Kz
  rw [reshuffleOp_sub, reshuffleOp_smul, reshuffleOp_smul, reshuffleOp_add, reshuffleOp_add,
    ← reshuffleOp_kron1_conj, ← reshuffleOp_kron1_conj, ← reshuffleOp_kron1_conj]

private lemma hsInner_adjCasimir_symm_aux {n : ℕ}
    (J1 J2 J3 X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℝ)
    (h1 : J1ᴴ = J1) (h2 : J2ᴴ = J2) (h3 : J3ᴴ = J3) :
    let op := fun Z => (c : ℂ) • Z - (2 : ℂ) • (J1 * Z * J1 + J2 * Z * J2 + J3 * Z * J3)
    hsInner X (op Y) = hsInner (op X) Y := by
  have hterm : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Aᴴ = A →
      Matrix.trace (Xᴴ * (A * Y * A)) = Matrix.trace ((A * X * A)ᴴ * Y) := by
    intro A hA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA]
    have h1 : Xᴴ * (A * Y * A) = (Xᴴ * A * Y) * A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have h2 : A * (Xᴴ * A * Y) = A * (Xᴴ * A) * Y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  intro op
  dsimp only [op, hsInner]
  have hc : star ((c : ℂ)) = (c : ℂ) := by simp
  have h2s : star (2 : ℂ) = 2 := by simp
  rw [Matrix.mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    hterm J1 h1, hterm J2 h2, hterm J3 h3,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, hc, h2s,
    Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add]

lemma hsInner_adjCasimir_symm {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (adjCasimir n Y) = hsInner (adjCasimir n X) Y := by
  have h := hsInner_adjCasimir_symm_aux (dickeJx n) (dickeJy n) (dickeJz n) X Y
    (((n * (n + 2) : ℕ) : ℝ) / 2)
    (dickeJx_conjTranspose n) (dickeJy_conjTranspose n) (dickeJz_conjTranspose n)
  simpa [adjCasimir] using h

private lemma adjL_add {n : ℕ} (Ω₁ Ω₂ : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (Ω₁ + Ω₂) = adjL n Ω₁ + adjL n Ω₂ := by
  unfold adjL
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma adjL_smul {n : ℕ} (c : ℂ) (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (c • Ω) = c • adjL n Ω := by
  unfold adjL
  simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c]

private lemma adjL_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ) :
    adjL n (∑ i ∈ s, f i) = ∑ i ∈ s, adjL n (f i) := by
  induction s using Finset.cons_induction with
  | empty => unfold adjL; simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, adjL_add, ih]

lemma hsInner_reshuffleOp {n : ℕ} (Ω : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    hsInner X (reshuffleOp Ω Y) = Matrix.trace (kron Y Xᴴ * Ω) := by
  unfold hsInner reshuffleOp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, kron,
    Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  calc ∑ u, ∑ v, ∑ r, ∑ s, star (X v u) * (Ω (r, v) (s, u) * Y s r)
      = ∑ u, ∑ v, ∑ s, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => Finset.sum_comm))
    _ = ∑ u, ∑ s, ∑ v, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ s, ∑ u, ∑ v, ∑ r, star (X v u) * (Ω (r, v) (s, u) * Y s r) := Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ r, ∑ v, Y s r * star (X v u) * Ω (r, v) (s, u) :=
          Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun v _ => by ring))))

/-- **Main Soundness Theorem (`SU2Enumerators.lean`)**:
Given any `IsAdmissiblePICode n t` and rational matrices `F, M` and polynomial coefficients `polyC`
satisfying the 7 finite rational identities, produces `A : Fin (n + 1) → ℝ` satisfying every
constraint of `scalar_lp_infeasible`. -/
theorem su2_scalar_lp_soundness {n t : ℕ} (code : IsAdmissiblePICode n t)
    (F M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (polyC : Fin (n + 1) → Fin (2 * t + 1) → ℚ)
    (hF0 : ∀ a : Fin (n + 1), F ⟨0, Nat.zero_lt_succ n⟩ a = 1 / ((n + 1 : ℕ) : ℚ))
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b)
    (hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1))
    (hpoly : ∀ l : Fin (n + 1), l.1 ≤ 2 * t → ∀ a : Fin (n + 1),
      F l a = ∑ k : Fin (2 * t + 1), polyC l k * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1)) :
    ∃ A : Fin (n + 1) → ℝ,
      (∀ a, 0 ≤ A a) ∧
      A ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℝ) ∧
      (∑ a : Fin (n + 1), A a) = 2 ∧
      (∀ l : Fin (n + 1), 1 ≤ l.1 → l.1 ≤ 2 * t →
        (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = A l / 2) ∧
      (∀ l : Fin (n + 1), 2 * t < l.1 →
        A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a) ∧
      (∀ l : Fin (n + 1),
        0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
  obtain ⟨v₀, hv₀⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 0)
  obtain ⟨v₁, hv₁⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 1)
  let v : Fin 2 → Fin (n + 1) → ℂ := fun a => if a = 0 then v₀ else v₁
  have hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a := by
    intro a; fin_cases a <;> simpa [v] using ‹_›
  have hv_orth : ∀ a b : Fin 2, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    unfold vecInner
    rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := R 0 0 + R 1 1
  have hP_herm : Pᴴ = P := by
    ext i j
    simp only [Matrix.conjTranspose_apply, P, R, Matrix.add_apply, Matrix.of_apply, star_add,
      star_mul', star_star]
    ring
  have hP_tr : Matrix.trace P = 2 := by
    have htrR : ∀ a : Fin 2, Matrix.trace (R a a) = 1 := by
      intro a
      have h := hv_orth a a
      simp only [↓reduceIte, vecInner] at h
      simp only [Matrix.trace, Matrix.diag, R, Matrix.of_apply]
      rw [← h]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [P, Matrix.trace_add, htrR]; norm_num
  have hP_sq : P * P = P := by
    have hRR : ∀ a b : Fin 2, R a a * R b b = if a = b then R a a else 0 := by
      intro a b
      ext i j
      simp only [Matrix.mul_apply, R, Matrix.of_apply]
      have hpull : (∑ k : Fin (n + 1), v a i * star (v a k) * (v b k * star (v b j))) =
          v a i * star (v b j) * vecInner (v a) (v b) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull, hv_orth a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp only [P, Matrix.add_mul, Matrix.mul_add, hRR, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  let Ω (l : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a
  have hΩ_sum : (∑ l : Fin (n + 1), Ω l) = swapMat (Fin (n + 1)) := by
    dsimp only [Ω]
    rw [Finset.sum_comm]
    have hcol : ∀ a : Fin (n + 1),
        (∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a) =
        swapMat (Fin (n + 1)) * spinProj n a := by
      intro a
      rw [← Finset.sum_smul, swapMat_mul_spinProj]
      congr 1
      have hF : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) =
          ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℂ) := by rw [hFsum a]
      have hcast : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) = ∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) := by
        simp [map_sum]
      rw [← hcast, hF]
      split_ifs <;> simp
    simp_rw [hcol, ← Finset.mul_sum, sum_spinProj, mul_one]
  have hΩ_eig : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (reshuffleOp (Ω l) X) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X := by
    intro l X
    rw [adjCasimir_reshuffleOp, ← reshuffleOp_smul]
    congr 1
    dsimp only [Ω]
    rw [adjL_sum]
    simp_rw [adjL_smul, adjL_spinProj, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have hq : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ((((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b : ℚ) : ℂ) := by rw [hFeig l b]
    have hcast : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) * ((tridiagL n b a : ℚ) : ℂ) := by
      simp [map_sum]
    rw [← hcast, hq]
    simp
  have hT_sum : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∑ l : Fin (n + 1), reshuffleOp (Ω l) X) = X := by
    intro X
    rw [← reshuffleOp_sum, hΩ_sum, reshuffleOp_swapMat]
  have hT_orth : ∀ (l l' : Fin (n + 1)) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      l ≠ l' → hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by
    intro l l' X Y hne
    have h1 := hsInner_adjCasimir_symm (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y)
    rw [hΩ_eig l X, hΩ_eig l' Y] at h1
    have hL : hsInner (reshuffleOp (Ω l) X) (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l') Y) =
        ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) =
        ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      simp
    rw [hL, hR] at h1
    have hdiff : ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : l'.1 * (l'.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hne (Fin.ext (by nlinarith))
    have h0 : (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)) *
        hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h0).resolve_left hdiff
  have hT_proj_inner : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      hsInner X (reshuffleOp (Ω l) X) = hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l) X) := by
    intro l X
    have hsplit : hsInner X (reshuffleOp (Ω l) X) =
        ∑ l' : Fin (n + 1), hsInner (reshuffleOp (Ω l') X) (reshuffleOp (Ω l) X) := by
      have h1 : Xᴴ * reshuffleOp (Ω l) X =
          ∑ l' : Fin (n + 1), (reshuffleOp (Ω l') X)ᴴ * reshuffleOp (Ω l) X := by
        conv_lhs => arg 1; arg 1; rw [← hT_sum X]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      unfold hsInner
      rw [h1, Matrix.trace_sum]
    rw [hsplit]
    exact Finset.sum_eq_single l (fun l' _ hne => hT_orth l' l X X hne)
      (fun hm => (hm (Finset.mem_univ l)).elim)
  let A_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * Ω l)
  let B_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * Ω l))
  let A (l : Fin (n + 1)) : ℝ := (A_c l).re
  have hA_im : ∀ l : Fin (n + 1), (A_c l).im = 0 ∧ 0 ≤ A l := by
    intro l
    have heq : A_c l = hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P) := by
      dsimp only [A_c]
      rw [← hT_proj_inner l P, hsInner_reshuffleOp, hP_herm]
    dsimp only [A]
    rw [heq]
    exact ⟨(hsInner_self_re_nonneg _).2, (hsInner_self_re_nonneg _).1⟩
  have hA_eq : ∀ l : Fin (n + 1), A_c l = ((A l : ℝ) : ℂ) := by
    intro l
    apply Complex.ext
    · rfl
    · simp [(hA_im l).1]
  have hB_decomp : ∀ l : Fin (n + 1),
      B_c l =
        hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
        hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1)) +
        hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
        hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) := by
    intro l
    have hswap_R : ∀ a b : Fin 2, kron (R a b) (R a b)ᴴ = kron (R a a) (R b b) * swapMat (Fin (n + 1)) := by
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
        kron (R 0 0) (R 0 0)ᴴ + kron (R 1 1) (R 1 1)ᴴ + kron (R 0 1) (R 0 1)ᴴ + kron (R 1 0) (R 1 0)ᴴ := by
      rw [hswap_R 0 0, hswap_R 1 1, hswap_R 0 1, hswap_R 1 0]
      dsimp only [P]
      simp only [kron_add_left, kron_add_right, Matrix.add_mul]; abel
    dsimp only [B_c]
    rw [← Matrix.mul_assoc, hkron_sum]
    simp only [Matrix.add_mul, Matrix.trace_add, ← hsInner_reshuffleOp, hT_proj_inner]
  have hB_ge_halfA : ∀ l : Fin (n + 1), A l / 2 ≤ (B_c l).re ∧ (B_c l).im = 0 := by
    intro l
    have hA_par : A_c l = hsInner (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1))
        (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1)) := by
      dsimp only [A_c]
      rw [← hP_herm, ← hsInner_reshuffleOp, hP_herm, hT_proj_inner l P]
      dsimp only [P]; rw [reshuffleOp_X_add]
    have hpar_id : ∀ U W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        hsInner U U + hsInner W W - ((1 : ℂ) / 2) * hsInner (U + W) (U + W) =
          ((1 : ℂ) / 2) * hsInner (U - W) (U - W) := by
      intro U W
      unfold hsInner
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
      ring
    have hdiff : B_c l - ((1 : ℂ) / 2) * A_c l =
        ((1 : ℂ) / 2) * hsInner (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
            (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1)) +
        hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
        hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) := by
      rw [hB_decomp l, hA_par]
      have hp := hpar_id (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 1 1))
      linear_combination hp
    have h1 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
    have h2 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))
    have h3 := hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))
    have hre_diff : 0 ≤ (B_c l - ((1 : ℂ) / 2) * A_c l).re := by
      rw [hdiff]
      simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
      linarith [h1.1, h2.1, h3.1]
    have him_B : (B_c l).im = 0 := by
      rw [hB_decomp l]
      simp only [Complex.add_im, (hsInner_self_re_nonneg _).2, add_zero]
    constructor
    · simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero] at hre_diff
      dsimp only [A]; linarith
    · exact him_B
  have hMA : ∀ l : Fin (n + 1), (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = (B_c l).re := by
    intro l
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * A_c a) = B_c l := by
      dsimp only [A_c, B_c, Ω]
      have hL : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * Matrix.trace (kron P P * ∑ b : Fin (n + 1), ((F a b : ℚ) : ℂ) • spinProj n b)) =
          Matrix.trace (kron P P * ∑ b : Fin (n + 1), (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((F a b : ℚ) : ℂ)) • spinProj n b) := by
        simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
          smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))
      rw [hL]
      congr 1; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [mul_smul_comm, swapMat_mul_spinProj, smul_smul]
      congr 1
      have hq : (((∑ a : Fin (n + 1), M l a * F a b : ℚ) : ℂ)) =
          ((F l b * (if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) : ℚ) : ℂ) := by rw [hMF l b]
      have hcast : (((∑ a : Fin (n + 1), M l a * F a b : ℚ) : ℂ)) =
          ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((F a b : ℚ) : ℂ) := by simp [map_sum]
      rw [← hcast, hq]
      split_ifs <;> simp
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1), (((M l a : ℚ) : ℂ) * A_c a).re = (M l a : ℝ) * A a := by
      intro a
      rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm] at hre
    exact hre
  have hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
    intro l
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a) =
        Matrix.trace (kron P P * spinProj n l) := by
      dsimp only [A_c, Ω]
      have hL :
          (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            Matrix.trace (kron P P * ∑ b : Fin (n + 1), ((F a b : ℚ) : ℂ) • spinProj n b)) =
          Matrix.trace (kron P P * ∑ b : Fin (n + 1),
            (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b : ℚ) : ℂ)) • spinProj n b) := by
        simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
          smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp <;> ring))
      rw [hL]
      congr 1; congr 1
      have hcol : ∀ b : Fin (n + 1),
          (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b : ℚ) : ℂ)) =
            if l = b then 1 else 0 := by
        intro b
        have h1 : ∀ a : Fin (n + 1), ((if a.1 % 2 = 0 then (1 : ℚ) else -1) * F a b) = M a b :=
          fun a => (hMdef a b).symm
        simp_rw [h1]
        have hq : (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) =
            ((if l = b then (1 : ℚ) else 0 : ℚ) : ℂ) := by rw [hMsq l b]
        have hcast : (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) =
            ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * ((M a b : ℚ) : ℂ) := by simp [map_sum]
        rw [← hcast, hq]
        split_ifs <;> simp
      simp_rw [hcol, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
    have hPi_nn : 0 ≤ (Matrix.trace (kron P P * spinProj n l)).re := by
      have hPi_eq : Matrix.trace (kron P P * spinProj n l) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
        have hPi2 : spinProj n l * spinProj n l = spinProj n l := by rw [spinProj_mul_spinProj, if_pos rfl]
        have hsingle : ∀ a b : Fin 2,
            Matrix.trace (kron (R a a) (R b b) * spinProj n l) =
              vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
          intro a b
          have hgen : ∀ (Q : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ),
              Matrix.trace (kron (R a a) (R b b) * Q) =
                vecInner (fun p => v a p.1 * v b p.2) (Q.mulVec (fun p => v a p.1 * v b p.2)) := by
            intro Q
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, R, Matrix.of_apply,
              vecInner, Matrix.mulVec, dotProduct, star_mul']
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
          have hmv : vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) =
              vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
            calc vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                = vecInner ((spinProj n l)ᴴ.mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by rw [spinProj_conjTranspose]
              _ = vecInner (fun p => v a p.1 * v b p.2)
                    ((spinProj n l).mulVec ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))) :=
                    (vecInner_mulVec (spinProj n l) _ _).symm
              _ = vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
                    rw [Matrix.mulVec_mulVec, hPi2]
          rw [hmv]
          exact hgen (spinProj n l)
        have hP_kron : kron P P =
            kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
          dsimp only [P]; simp only [kron_add_left, kron_add_right]; abel
        rw [hP_kron]
        simp only [Matrix.add_mul, Matrix.trace_add, hsingle]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [hPi_eq, re_sum_c]
      refine Finset.sum_nonneg (fun a _ => ?_)
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun b _ => ?_)
      unfold vecInner
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun p _ => ?_)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1),
        (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a).re =
          (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
      intro a
      rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast]
      split_ifs <;> simp [← Complex.ofReal_mul]
    simp_rw [hterm] at hre
    linarith
  refine ⟨A, fun a => (hA_im a).2, ?_, ?_, ?_, ?_, hsh⟩
  · have hΩ0 : Ω ⟨0, Nat.zero_lt_succ n⟩ = (1 / ((n + 1 : ℕ) : ℂ)) • 1 := by
      dsimp only [Ω]
      have h1 : ∀ a : Fin (n + 1), ((F ⟨0, Nat.zero_lt_succ n⟩ a : ℚ) : ℂ) = 1 / ((n + 1 : ℕ) : ℂ) := by
        intro a; rw [hF0 a]; simp
      simp_rw [h1, ← Finset.smul_sum, sum_spinProj]
    have hA0_c : A_c ⟨0, Nat.zero_lt_succ n⟩ = 4 / ((n + 1 : ℕ) : ℂ) := by
      dsimp only [A_c]
      rw [hΩ0, mul_smul_comm, mul_one, Matrix.trace_smul, kron_trace, hP_tr, smul_eq_mul]
      ring
    have hre := congrArg Complex.re hA0_c
    dsimp only [A]
    rw [hre]
    have hcast : (4 / ((n + 1 : ℕ) : ℂ)) = ((4 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by simp
    rw [hcast, Complex.ofReal_re]
  · have hsum_c : (∑ l : Fin (n + 1), A_c l) = 2 := by
      dsimp only [A_c]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, hΩ_sum, Matrix.trace_mul_comm,
        trace_swapMat_mul_kron, hP_sq, hP_tr]
    have hre := congrArg Complex.re hsum_c
    rw [re_sum_c] at hre
    simpa [A] using hre
  · intro l _ hl
    rw [hMA l]
    have hΩ_poly : Ω l = ∑ k : Fin (2 * t + 1), ((polyC l k : ℚ) : ℂ) • (casimirS2 n) ^ k.1 := by
      dsimp only [Ω]
      simp_rw [casimirS2_pow_eq_sum_spinProj, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_smul]
      congr 1
      have hq := congrArg (Rat.cast (K := ℂ)) (hpoly l hl a)
      simpa [map_sum] using hq
    have hB_eq : B_c l = ((1 : ℂ) / 2) * A_c l := by
      dsimp only [B_c, A_c]
      rw [hΩ_poly]
      simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk_le : k.1 ≤ 2 * t := Nat.lt_succ_iff.mp k.2
      have hcomp := trace_swap_mul_casimirS2_pow code v hv k.1 hk_le
      have hP_def : P = Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j) := by
        ext i j; rfl
      rw [← hP_def] at hcomp
      rw [hcomp]; ring
    have hre := congrArg Complex.re hB_eq
    rw [hre, hA_eq l]
    have hcast : ((1 : ℂ) / 2) * ((A l : ℝ) : ℂ) = ((A l / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  · intro l _
    rw [hMA l]
    exact (hB_ge_halfA l).1

/-- Three-copy reusable form of `su2_scalar_lp_soundness`: for any admissible code `code` with
Dicke-basis code vectors `v` and projector `P = |v₀⟩⟨v₀| + |v₁⟩⟨v₁|`, and rational matrices
`F, M` satisfying the 5 finite rational identities (`hFsum, hFeig, hMdef, hMsq, hMF`), the
exact scalar enumerator vector `A l := ∑ a, (F l a : ℝ) * (Tr((P ⊗ P) Π_a)).re` satisfies
`A l ≥ 0`, `(M A)_l ≥ A l / 2`, and `(M S A)_l ≥ 0`. -/
theorem su2_scalar_ineqs_of_P {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (F M : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b)
    (hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1)) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    let A : Fin (n + 1) → ℝ := fun l =>
      ∑ a : Fin (n + 1), (F l a : ℝ) * (Matrix.trace (kron P P * spinProj n a)).re
    (∀ l, 0 ≤ A l) ∧
    (∀ l, A l / 2 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * A a) ∧
    (∀ l, 0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a) := by
  intro P A
  have hv_orth : ∀ a b : Fin 2, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    unfold vecInner
    rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  have hP_eq : P = R 0 0 + R 1 1 := by ext i j; rfl
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_add, star_mul',
      star_star]; ring
  let Ω (l : Fin (n + 1)) : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ :=
    ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a
  have hΩ_sum : (∑ l : Fin (n + 1), Ω l) = swapMat (Fin (n + 1)) := by
    dsimp only [Ω]; rw [Finset.sum_comm]
    have hcol : ∀ a : Fin (n + 1),
        (∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) • spinProj n a) =
        swapMat (Fin (n + 1)) * spinProj n a := by
      intro a
      rw [← Finset.sum_smul, swapMat_mul_spinProj]; congr 1
      have hF : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) =
          ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℂ) := by rw [hFsum a]
      have hcast : (((∑ l : Fin (n + 1), F l a : ℚ) : ℂ)) = ∑ l : Fin (n + 1), ((F l a : ℚ) : ℂ) := by
        simp
      rw [← hcast, hF]; split_ifs <;> simp
    simp_rw [hcol, ← Finset.mul_sum, sum_spinProj, mul_one]
  have hΩ_eig : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      adjCasimir n (reshuffleOp (Ω l) X) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X := by
    intro l X
    rw [adjCasimir_reshuffleOp, ← reshuffleOp_smul]; congr 1
    dsimp only [Ω]; rw [adjL_sum]
    simp_rw [adjL_smul, adjL_spinProj, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_smul]; congr 1
    have hq : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ((((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b : ℚ) : ℂ) := by rw [hFeig l b]
    have hcast : (((∑ a : Fin (n + 1), F l a * tridiagL n b a : ℚ) : ℂ)) =
        ∑ a : Fin (n + 1), ((F l a : ℚ) : ℂ) * ((tridiagL n b a : ℚ) : ℂ) := by simp
    rw [← hcast, hq]; simp
  have hT_sum : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∑ l : Fin (n + 1), reshuffleOp (Ω l) X) = X := by
    intro X; rw [← reshuffleOp_sum, hΩ_sum, reshuffleOp_swapMat]
  have hT_orth : ∀ (l l' : Fin (n + 1)) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      l ≠ l' → hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) = 0 := by
    intro l l' X Y hne
    have h1 := hsInner_adjCasimir_symm (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y)
    rw [hΩ_eig l X, hΩ_eig l' Y] at h1
    have hL : hsInner (reshuffleOp (Ω l) X) (((l'.1 * (l'.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l') Y) =
        ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((l.1 * (l.1 + 1) : ℕ) : ℂ) • reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) =
        ((l.1 * (l.1 + 1) : ℕ) : ℂ) * hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l') Y) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; simp
    rw [hL, hR] at h1
    have hdiff : ((l'.1 * (l'.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have heq : l'.1 * (l'.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp h0)
      exact hne (Fin.ext (by nlinarith))
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff
  have hT_quad : ∀ (l : Fin (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      hsInner X (reshuffleOp (Ω l) X) = hsInner (reshuffleOp (Ω l) X) (reshuffleOp (Ω l) X) := by
    intro l X
    have hsplit : hsInner X (reshuffleOp (Ω l) X) =
        ∑ l' : Fin (n + 1), hsInner (reshuffleOp (Ω l') X) (reshuffleOp (Ω l) X) := by
      have h1 : Xᴴ * reshuffleOp (Ω l) X =
          ∑ l' : Fin (n + 1), (reshuffleOp (Ω l') X)ᴴ * reshuffleOp (Ω l) X := by
        conv_lhs => arg 1; arg 1; rw [← hT_sum X]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      unfold hsInner; rw [h1, Matrix.trace_sum]
    rw [hsplit]
    exact Finset.sum_eq_single l (fun l' _ hne => hT_orth l' l X X hne)
      (fun hm => (hm (Finset.mem_univ l)).elim)
  let A_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * Ω l)
  let B_c (l : Fin (n + 1)) : ℂ := Matrix.trace (kron P P * (swapMat (Fin (n + 1)) * Ω l))
  have hA_eq_re : ∀ l : Fin (n + 1), A l = (A_c l).re := by
    intro l; dsimp only [A, A_c, Ω]
    rw [Matrix.mul_sum, Matrix.trace_sum, re_sum_c]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hcast : ((F l a : ℚ) : ℂ) = (((F l a : ℝ) : ℂ)) := by simp
    rw [hcast, Complex.re_ofReal_mul]
  have hA_quad : ∀ l : Fin (n + 1), A_c l = hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P) := by
    intro l; dsimp only [A_c]
    rw [← hT_quad l P, hsInner_reshuffleOp, hP_herm]
  have hA_im : ∀ l : Fin (n + 1), (A_c l).im = 0 ∧ 0 ≤ (A_c l).re := by
    intro l; rw [hA_quad l]
    exact ⟨(hsInner_self_re_nonneg _).2, (hsInner_self_re_nonneg _).1⟩
  have hB_quad : ∀ l : Fin (n + 1), B_c l =
      hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
      hsInner (reshuffleOp (Ω l) (R 0 1)) (reshuffleOp (Ω l) (R 0 1)) +
      hsInner (reshuffleOp (Ω l) (R 1 0)) (reshuffleOp (Ω l) (R 1 0)) +
      hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1)) := by
    intro l; dsimp only [B_c]
    have hkron : kron P P =
        kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
      rw [hP_eq]; simp only [kron_add_left, kron_add_right]; abel
    have hterm : ∀ a b : Fin 2,
        Matrix.trace (kron (R a a) (R b b) * (swapMat (Fin (n + 1)) * Ω l)) =
        hsInner (R a b) (reshuffleOp (Ω l) (R a b)) := by
      intro a b
      have h1 : (R a b)ᴴ = R b a := by
        ext i j; simp [R, Matrix.conjTranspose_apply, mul_comm]
      have h2 : kron (R a a) (R b b) * swapMat (Fin (n + 1)) = kron (R a b) (R b a) := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        rw [Matrix.mul_apply]
        let k₀ : TwoCopyIdx n := (j2, j1)
        rw [Finset.sum_eq_single k₀]
        · simp only [kron, swapMat, R, Matrix.of_apply, k₀, and_self, ↓reduceIte, mul_one]; ring
        · intro ⟨x, y⟩ _ hne
          have : ¬ (x = j2 ∧ y = j1) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp only [swapMat, Matrix.of_apply, this, ↓reduceIte, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [← Matrix.mul_assoc, h2, ← h1, hsInner_reshuffleOp]
    rw [hkron]
    simp only [Matrix.add_mul, Matrix.trace_add, hterm, hT_quad]
  have hB_ge_halfA : ∀ l : Fin (n + 1), A l / 2 ≤ (B_c l).re ∧ (B_c l).im = 0 := by
    intro l
    have hlin : reshuffleOp (Ω l) P = reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1) := by
      ext u v; simp only [reshuffleOp, Matrix.of_apply, hP_eq, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib]
    have hcs : (hsInner (reshuffleOp (Ω l) P) (reshuffleOp (Ω l) P)).re ≤
        2 * ((hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0))).re +
             (hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1))).re) := by
      have hdiff : hsInner (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))
          (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1)) +
          hsInner (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1))
          (reshuffleOp (Ω l) (R 0 0) + reshuffleOp (Ω l) (R 1 1)) =
          (2 : ℂ) * (hsInner (reshuffleOp (Ω l) (R 0 0)) (reshuffleOp (Ω l) (R 0 0)) +
                     hsInner (reshuffleOp (Ω l) (R 1 1)) (reshuffleOp (Ω l) (R 1 1))) := by
        unfold hsInner
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
        ring
      have hre := congrArg Complex.re hdiff
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
      have hnn := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0) - reshuffleOp (Ω l) (R 1 1))).1
      rw [hlin]; linarith
    have hnn01 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))).1
    have hnn10 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))).1
    have him00 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 0))).2
    have him01 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 0 1))).2
    have him10 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 0))).2
    have him11 := (hsInner_self_re_nonneg (reshuffleOp (Ω l) (R 1 1))).2
    rw [hB_quad l, hA_eq_re l, hA_quad l]
    constructor
    · simp only [Complex.add_re]; linarith
    · simp only [Complex.add_im, him00, him01, him10, him11, add_zero]
  have hA_eq : ∀ l : Fin (n + 1), A_c l = ((A l : ℝ) : ℂ) := fun l =>
    Complex.ext (hA_eq_re l).symm (hA_im l).1
  have hMA : ∀ l : Fin (n + 1), (∑ a : Fin (n + 1), (M l a : ℝ) * A a) = (B_c l).re := by
    intro l
    have hΩ_swap : swapMat (Fin (n + 1)) * Ω l = ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) • Ω a := by
      dsimp only [Ω]
      rw [Matrix.mul_sum]
      simp_rw [mul_smul_comm, swapMat_mul_spinProj, smul_smul, Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_smul]; congr 1
      have hq : (((∑ k : Fin (n + 1), M l k * F k b : ℚ) : ℂ)) =
          ((F l b * (if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) : ℚ) : ℂ) := by rw [hMF l b]
      have hcast : (((∑ k : Fin (n + 1), M l k * F k b : ℚ) : ℂ)) =
          ∑ k : Fin (n + 1), ((M l k : ℚ) : ℂ) * ((F k b : ℚ) : ℂ) := by simp
      rw [hcast] at hq
      rw [hq]; push_cast; split_ifs <;> simp [mul_comm]
    have hC : B_c l = ∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * A_c a := by
      dsimp only [B_c, A_c]
      rw [hΩ_swap, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    rw [hre]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hA_eq a]
    have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
    rw [hcast, Complex.re_ofReal_mul]; simp
  have hsh : ∀ l : Fin (n + 1),
      0 ≤ ∑ a : Fin (n + 1), (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
    intro l
    have hΩ_inv : (∑ a : Fin (n + 1), (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1)) • Ω a) =
        spinProj n l := by
      dsimp only [Ω]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l]
      · rw [← Finset.sum_smul]
        have h1 : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            ((F a l : ℚ) : ℂ)) = 1 := by
          have hterm : ∀ a : Fin (n + 1),
              ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * ((F a l : ℚ) : ℂ) =
              ((M l a * M a l : ℚ) : ℂ) := by
            intro a; rw [hMdef a l]; push_cast; split_ifs <;> ring
          simp_rw [hterm]
          have hsum : (∑ a : Fin (n + 1), ((M l a * M a l : ℚ) : ℂ)) =
              (((∑ a : Fin (n + 1), M l a * M a l : ℚ) : ℂ)) := by simp [map_sum]
          rw [hsum, hMsq l l]; simp
        rw [h1, one_smul]
      · intro b _ hne
        rw [← Finset.sum_smul]
        have h0 : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) *
            ((F a b : ℚ) : ℂ)) = 0 := by
          have hterm : ∀ a : Fin (n + 1),
              ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * ((F a b : ℚ) : ℂ) =
              ((M l a * M a b : ℚ) : ℂ) := by
            intro a; rw [hMdef a b]; push_cast; split_ifs <;> ring
          simp_rw [hterm]
          have hsum : (∑ a : Fin (n + 1), ((M l a * M a b : ℚ) : ℂ)) =
              (((∑ a : Fin (n + 1), M l a * M a b : ℚ) : ℂ)) := by simp [map_sum]
          rw [hsum, hMsq l b, if_neg hne.symm]; simp
        rw [h0, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hC : (∑ a : Fin (n + 1), ((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a) =
        Matrix.trace (kron P P * spinProj n l) := by
      dsimp only [A_c]
      rw [← hΩ_inv, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hPi_nn : 0 ≤ (Matrix.trace (kron P P * spinProj n l)).re := by
      have hPi_eq : Matrix.trace (kron P P * spinProj n l) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
        have hPi2 : spinProj n l * spinProj n l = spinProj n l := by rw [spinProj_mul_spinProj]; simp
        have hsingle : ∀ a b : Fin 2,
            Matrix.trace (kron (R a a) (R b b) * spinProj n l) =
              vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
          intro a b
          have hgen : ∀ Q : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ,
              Matrix.trace (kron (R a a) (R b b) * Q) =
                vecInner (fun p => v a p.1 * v b p.2) (Q.mulVec (fun p => v a p.1 * v b p.2)) := by
            intro Q
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, R, Matrix.of_apply,
              vecInner, Matrix.mulVec, dotProduct, star_mul']
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
          have hmv : vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
              ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) =
              vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
            calc vecInner ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))
                = vecInner ((spinProj n l)ᴴ.mulVec (fun p => v a p.1 * v b p.2))
                    ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by rw [spinProj_conjTranspose]
              _ = vecInner (fun p => v a p.1 * v b p.2)
                    ((spinProj n l).mulVec ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2))) :=
                    (vecInner_mulVec (spinProj n l) _ _).symm
              _ = vecInner (fun p => v a p.1 * v b p.2) ((spinProj n l).mulVec (fun p => v a p.1 * v b p.2)) := by
                    rw [Matrix.mulVec_mulVec, hPi2]
          rw [hmv]
          exact hgen (spinProj n l)
        have hP_kron : kron P P =
            kron (R 0 0) (R 0 0) + kron (R 0 0) (R 1 1) + kron (R 1 1) (R 0 0) + kron (R 1 1) (R 1 1) := by
          rw [hP_eq]; simp only [kron_add_left, kron_add_right]; abel
        rw [hP_kron]
        simp only [Matrix.add_mul, Matrix.trace_add, hsingle]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [hPi_eq, re_sum_c]
      refine Finset.sum_nonneg (fun a _ => ?_)
      rw [re_sum_c]
      refine Finset.sum_nonneg (fun b _ => ?_)
      unfold vecInner; rw [re_sum_c]
      refine Finset.sum_nonneg (fun p _ => ?_)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hre := congrArg Complex.re hC
    rw [re_sum_c] at hre
    have hterm : ∀ a : Fin (n + 1),
        (((M l a : ℚ) : ℂ) * (if a.1 % 2 = 0 then (1 : ℂ) else -1) * A_c a).re =
          (M l a : ℝ) * (if a.1 % 2 = 0 then (1 : ℝ) else -1) * A a := by
      intro a; rw [hA_eq a]
      have hcast : ((M l a : ℚ) : ℂ) = (((M l a : ℝ) : ℂ)) := by simp
      rw [hcast]; split_ifs <;> simp [← Complex.ofReal_mul]
    simp_rw [hterm] at hre
    linarith
  exact ⟨fun l => by rw [hA_eq_re l]; exact (hA_im l).2,
    fun l => by rw [hMA l]; exact (hB_ge_halfA l).1, hsh⟩

end PIQEC.Lower
