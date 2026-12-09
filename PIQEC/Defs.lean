import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Permutation-Invariant Quantum Error-Correcting Codes

Faithful formalization of the Left to Solve problem
`minimum-symmetric-qubit-code-three-errors` (OQP A41):

- Physical Hilbert space `H_n = (Fin n → Bool) → ℂ` indexed by binary strings.
- Single-qubit Pauli operators `I, X, Y, Z` acting on computational basis states by:
  - `I |b⟩ = |b⟩`
  - `X |b⟩ = |!b⟩`
  - `Y |b⟩ = i (-1)^b |!b⟩` (`Y |0⟩ = i |1⟩`, `Y |1⟩ = -i |0⟩`)
  - `Z |b⟩ = (-1)^b |b⟩` (`Z |0⟩ = |0⟩`, `Z |1⟩ = -|1⟩`)
- Permutation invariance: `c (x ∘ σ) = c x` for every `σ : Equiv.Perm (Fin n)`.
- Knill–Laflamme detection condition for all Pauli strings of weight `≤ 2 * t`.
-/

namespace PIQEC

/-- Single-qubit Pauli operators `{I, X, Y, Z}`. -/
inductive Pauli : Type
  | I : Pauli
  | X : Pauli
  | Y : Pauli
  | Z : Pauli
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z}
  complete p := by cases p <;> simp

/-- Computational-basis bit flip induced by a single-qubit Pauli operator. -/
def pauliFlip : Pauli → Bool → Bool
  | Pauli.I, b => b
  | Pauli.X, b => !b
  | Pauli.Y, b => !b
  | Pauli.Z, b => b

/-- Computational-basis phase induced by a single-qubit Pauli operator:
`P |b⟩ = pauliPhase P b • |pauliFlip P b⟩`. -/
def pauliPhase : Pauli → Bool → ℂ
  | Pauli.I, _ => 1
  | Pauli.X, _ => 1
  | Pauli.Y, false => Complex.I
  | Pauli.Y, true => -Complex.I
  | Pauli.Z, false => 1
  | Pauli.Z, true => -1

lemma pauliFlip_involutive (p : Pauli) (b : Bool) :
    pauliFlip p (pauliFlip p b) = b := by
  cases p <;> cases b <;> rfl

lemma star_pauliPhase_eq_pauliPhase_flip (p : Pauli) (b : Bool) :
    star (pauliPhase p b) = pauliPhase p (pauliFlip p b) := by
  cases p <;> cases b <;> simp [pauliPhase, pauliFlip]

lemma pauliPhase_mul_flip (p : Pauli) (b : Bool) :
    pauliPhase p b * pauliPhase p (pauliFlip p b) = 1 := by
  cases p <;> cases b <;> simp [pauliPhase, pauliFlip]

/-- Multi-qubit computational-basis bit flip for a Pauli string `P : Fin n → Pauli`. -/
def applyPauliFlip {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => pauliFlip (P i) (x i)

/-- Multi-qubit computational-basis phase for a Pauli string `P : Fin n → Pauli`. -/
def applyPauliPhase {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, pauliPhase (P i) (x i)

lemma applyPauliFlip_involutive {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) :
    applyPauliFlip P (applyPauliFlip P x) = x := by
  funext i
  exact pauliFlip_involutive (P i) (x i)

/-- Action of a Pauli string `P = P_1 ⊗ ⋯ ⊗ P_n` on a state vector `c : (Fin n → Bool) → ℂ`.
Since `P |x⟩ = applyPauliPhase P x • |applyPauliFlip P x⟩` and `applyPauliFlip P` is an
involution, the coefficient of `|y⟩` in `P |c⟩` is
`applyPauliPhase P (applyPauliFlip P y) * c (applyPauliFlip P y)`. -/
def applyPauli {n : ℕ} (P : Fin n → Pauli) (c : (Fin n → Bool) → ℂ) :
    (Fin n → Bool) → ℂ :=
  fun y => applyPauliPhase P (applyPauliFlip P y) * c (applyPauliFlip P y)

/-- Standard sesquilinear inner product `⟨u, v⟩ = ∑_x conj(u x) * v x` on `H_n`. -/
def innerProd {n : ℕ} (u v : (Fin n → Bool) → ℂ) : ℂ :=
  ∑ x : Fin n → Bool, star (u x) * v x

/-- Hamming weight of a binary string `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Pauli weight: number of non-identity tensor factors in `P : Fin n → Pauli`. -/
def pauliWeight {n : ℕ} (P : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P i ≠ Pauli.I)).card

/-- A vector `c ∈ H_n` is fully permutation-invariant (lies in `Sym^n(ℂ^2)`) if it is fixed
by every permutation of the `n` qubit indices. -/
def IsSymmetric {n : ℕ} (c : (Fin n → Bool) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), c (x ∘ σ) = c x

/-- An admissible `t`-error-correcting permutation-invariant quantum code on `n` qubits
encoding one logical qubit (`K = 2`): an orthonormal pair `c 0, c 1 ∈ Sym^n(ℂ^2)`
satisfying the Knill–Laflamme scalar compression condition for every Pauli string of
weight at most `2 * t`. -/
structure IsAdmissiblePICode (n t : ℕ) where
  c : Fin 2 → (Fin n → Bool) → ℂ
  sym : ∀ a : Fin 2, IsSymmetric (c a)
  orthonormal : ∀ a b : Fin 2, innerProd (c a) (c b) = if a = b then 1 else 0
  kl : ∀ P : Fin n → Pauli, pauliWeight P ≤ 2 * t →
    ∃ lam : ℂ, ∀ a b : Fin 2,
      innerProd (c a) (applyPauli P (c b)) = if a = b then lam else 0

/-- Existence predicate for an admissible `t`-error-correcting PI qubit code on `n` qubits. -/
def piCodeExists (n t : ℕ) : Prop :=
  Nonempty (IsAdmissiblePICode n t)

/-! ### Basic properties of `innerProd`, `applyPauli`, and `hammingWeight` -/

lemma innerProd_conj_symm {n : ℕ} (u v : (Fin n → Bool) → ℂ) :
    star (innerProd u v) = innerProd v u := by
  simp only [innerProd, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma innerProd_applyPauli_eq {n : ℕ} (P : Fin n → Pauli) (u v : (Fin n → Bool) → ℂ) :
    innerProd u (applyPauli P v) =
      ∑ x : Fin n → Bool,
        star (u (applyPauliFlip P x)) * applyPauliPhase P x * v x := by
  unfold innerProd applyPauli
  refine Fintype.sum_equiv
    { toFun := applyPauliFlip P
      invFun := applyPauliFlip P
      left_inv := applyPauliFlip_involutive P
      right_inv := applyPauliFlip_involutive P }
    _ _ (fun y => ?_)
  simp only [Equiv.coe_fn_mk, applyPauliFlip_involutive]
  ring

lemma innerProd_applyPauli_hermitian {n : ℕ} (P : Fin n → Pauli) (u v : (Fin n → Bool) → ℂ) :
    star (innerProd u (applyPauli P v)) = innerProd v (applyPauli P u) := by
  rw [innerProd_applyPauli_eq, innerProd_applyPauli_eq]
  simp only [star_sum, star_mul', star_star]
  refine Fintype.sum_equiv
    { toFun := applyPauliFlip P
      invFun := applyPauliFlip P
      left_inv := applyPauliFlip_involutive P
      right_inv := applyPauliFlip_involutive P }
    _ _ (fun x => ?_)
  simp only [Equiv.coe_fn_mk, applyPauliFlip_involutive]
  have hphase : star (applyPauliPhase P x) = applyPauliPhase P (applyPauliFlip P x) := by
    simp only [applyPauliPhase, applyPauliFlip, star_prod]
    exact Finset.prod_congr rfl (fun i _ => star_pauliPhase_eq_pauliPhase_flip (P i) (x i))
  rw [hphase]
  ring

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

lemma isSymmetric_of_hammingWeight {n : ℕ} (f : ℕ → ℂ) :
    IsSymmetric (fun x : Fin n → Bool => f (hammingWeight x)) := by
  intro σ x
  simp [hammingWeight_comp_perm]

/-- Equivalent 3-condition formulation of Knill–Laflamme for Hermitian Pauli operators. -/
lemma kl_of_diag_off {n : ℕ} {c₀ c₁ : (Fin n → Bool) → ℂ} {P : Fin n → Pauli}
    (hdiag : innerProd c₀ (applyPauli P c₀) = innerProd c₁ (applyPauli P c₁))
    (hoff : innerProd c₀ (applyPauli P c₁) = 0) :
    ∃ lam : ℂ, ∀ a b : Fin 2,
      innerProd (fun x => if a = 0 then c₀ x else c₁ x)
        (applyPauli P (fun x => if b = 0 then c₀ x else c₁ x)) = if a = b then lam else 0 := by
  refine ⟨innerProd c₀ (applyPauli P c₀), fun a b => ?_⟩
  fin_cases a <;> fin_cases b
  · simp
  · simp [hoff]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    rw [← innerProd_applyPauli_hermitian, hoff, star_zero]
  · simp [hdiag]

end PIQEC
