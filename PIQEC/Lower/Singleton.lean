import PIQEC.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Quantum Singleton Bound: `n ≤ 4 * t → ¬ piCodeExists n t`

Proves by a purely algebraic Frobenius-norm purity identity (zero spectral theorem,
zero entropy) that no rank-2 quantum code correcting `t` errors exists on `n ≤ 4 * t`
qubits. In particular, for `t = 3`, no admissible PI code exists for `n = 0, 1, ..., 12`.
-/

namespace PIQEC.Lower

/-- Single-qubit Pauli matrix element `⟨a | p | b⟩`. -/
def pauliMat (p : Pauli) (a b : Bool) : ℂ :=
  if pauliFlip p b = a then pauliPhase p b else 0

lemma single_qubit_pauli_completeness (a b a' b' : Bool) :
    (∑ p : Pauli, pauliMat p a b * pauliMat p b' a') =
      if a = a' ∧ b = b' then 2 else 0 := by
  have huniv : (Finset.univ : Finset Pauli) = {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Pauli.noConfusion, or_self, not_false_eq_true, reduceCtorEq]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [pauliMat, pauliFlip, pauliPhase] <;> ring

lemma multi_qubit_pauli_completeness {α : Type*} [Fintype α] [DecidableEq α]
    (x y x' y' : α → Bool) :
    (∑ P : α → Pauli,
      (∏ i : α, pauliMat (P i) (x i) (y i)) * (∏ i : α, pauliMat (P i) (y' i) (x' i))) =
      if x = x' ∧ y = y' then (2 : ℂ) ^ (Fintype.card α) else 0 := by
  have h1 :
      (∑ P : α → Pauli,
        (∏ i : α, pauliMat (P i) (x i) (y i)) * (∏ i : α, pauliMat (P i) (y' i) (x' i))) =
      ∑ P : α → Pauli, ∏ i : α, (pauliMat (P i) (x i) (y i) * pauliMat (P i) (y' i) (x' i)) := by
    refine Finset.sum_congr rfl (fun P _ => (Finset.prod_mul_distrib).symm)
  rw [h1]
  rw [← Fintype.prod_sum (fun (i : α) (p : Pauli) => pauliMat p (x i) (y i) * pauliMat p (y' i) (x' i))]
  simp_rw [single_qubit_pauli_completeness]
  by_cases h : x = x' ∧ y = y'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [if_neg h]
    have hex : ∃ i : α, ¬ (x i = x' i ∧ y i = y' i) := by
      by_contra hall
      push_neg at hall
      exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

/-- If a matrix `M` on `α → Bool` has zero trace against every Pauli string on `α`, then `M = 0`. -/
lemma eq_zero_of_pauli_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : (α → Bool) → (α → Bool) → ℂ)
    (hzero : ∀ P : α → Pauli,
      (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) = 0) :
    ∀ x y : α → Bool, M x y = 0 := by
  intro x' y'
  have hsum :
      (∑ P : α → Pauli,
        (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) *
          (∏ i : α, pauliMat (P i) (x' i) (y' i))) = 0 :=
    Finset.sum_eq_zero (fun P _ => by rw [hzero P, zero_mul])
  have hswap :
      (∑ P : α → Pauli,
        (∑ x : α → Bool, ∑ y : α → Bool, M x y * ∏ i : α, pauliMat (P i) (y i) (x i)) *
          (∏ i : α, pauliMat (P i) (x' i) (y' i))) =
      ∑ x : α → Bool, ∑ y : α → Bool, M x y *
        (∑ P : α → Pauli,
          (∏ i : α, pauliMat (P i) (y i) (x i)) * (∏ i : α, pauliMat (P i) (x' i) (y' i))) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum]
  rw [hswap] at hsum
  simp_rw [multi_qubit_pauli_completeness] at hsum
  have hcollapse :
      (∑ x : α → Bool, ∑ y : α → Bool,
        M x y * (if y = y' ∧ x = x' then (2 : ℂ) ^ Fintype.card α else 0)) =
      M x' y' * (2 : ℂ) ^ Fintype.card α := by
    have hinner : ∀ x : α → Bool,
        (∑ y : α → Bool, M x y * (if y = y' ∧ x = x' then (2 : ℂ) ^ Fintype.card α else 0)) =
          if x = x' then M x y' * (2 : ℂ) ^ Fintype.card α else 0 := by
      intro x
      by_cases hx : x = x'
      · subst hx
        simp only [and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [hinner]
    simp
  rw [hcollapse] at hsum
  have hpow : ((2 : ℂ) ^ Fintype.card α) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hsum).resolve_right hpow

/-- Partial-trace reduction lemma: if a subset `S ⊆ Fin n` has `S.card ≤ 2 * t`, then the
Knill–Laflamme conditions on `S` force `Tr_{Sᶜ}(|c₀⟩⟨c₀|) = Tr_{Sᶜ}(|c₁⟩⟨c₁|)` and
`Tr_{Sᶜ}(|c₀⟩⟨c₁|) = 0`. -/
lemma reduced_density_of_kl_subset {n t : ℕ} (code : IsAdmissiblePICode n t)
    (S : Finset (Fin n)) (hScard : S.card ≤ 2 * t) :
    let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun ⟨p₁, p₂⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
    let M : Fin 2 → Fin 2 → ({i : Fin n // i ∈ S} → Bool) → ({i : Fin n // i ∈ S} → Bool) → ℂ :=
      fun a b xA yA => ∑ xB : {i : Fin n // i ∉ S} → Bool,
        code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (yA, xB)))
    (∀ xA yA, M 0 0 xA yA = M 1 1 xA yA) ∧
    (∀ xA yA, M 0 1 xA yA = 0) ∧
    (∀ xA yA, M 1 0 xA yA = 0) := by
  intro e M
  have htrace : ∀ (a b : Fin 2) (PA : {i : Fin n // i ∈ S} → Pauli),
      (∑ xA, ∑ yA, M a b xA yA * ∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
        innerProd (code.c b) (applyPauli (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I) (code.c a)) := by
    intro a b PA
    let P : Fin n → Pauli := fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I
    rw [innerProd_applyPauli_eq]
    have hphase : ∀ x : Fin n → Bool,
        applyPauliPhase P x = ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (x i.1) := by
      intro x
      unfold applyPauliPhase
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => by simp [P, hi])
      · intro i _ hiS; simp [P, hiS, pauliPhase]
    have hflip : ∀ (xA : {i : Fin n // i ∈ S} → Bool) (xB : {i : Fin n // i ∉ S} → Bool),
        applyPauliFlip P (e.symm (xA, xB)) =
          e.symm (fun i => pauliFlip (PA i) (xA i), xB) := by
      intro xA xB
      funext i
      by_cases hi : i ∈ S
      · simp [applyPauliFlip, e, P, hi]
      · simp [applyPauliFlip, e, P, hi, pauliFlip]
    have hrhs :
        (∑ x : Fin n → Bool, star (code.c b (applyPauliFlip P x)) * applyPauliPhase P x * code.c a x) =
        ∑ xA : {i : Fin n // i ∈ S} → Bool, ∑ xB : {i : Fin n // i ∉ S} → Bool,
          star (code.c b (e.symm (fun i => pauliFlip (PA i) (xA i), xB))) *
            (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i)) *
            code.c a (e.symm (xA, xB)) := by
      have hprod_sum :
          (∑ xA : {i : Fin n // i ∈ S} → Bool, ∑ xB : {i : Fin n // i ∉ S} → Bool,
            star (code.c b (e.symm (fun i => pauliFlip (PA i) (xA i), xB))) *
              (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i)) *
              code.c a (e.symm (xA, xB))) =
          ∑ p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool),
            star (code.c b (e.symm (fun i => pauliFlip (PA i) (p.1 i), p.2))) *
              (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (p.1 i)) *
              code.c a (e.symm p) :=
        (Fintype.sum_prod_type (fun p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) =>
          star (code.c b (e.symm (fun i => pauliFlip (PA i) (p.1 i), p.2))) *
            (∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (p.1 i)) *
            code.c a (e.symm p))).symm
      rw [hprod_sum]
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      have hx : e.symm (e x) = x := e.symm_apply_apply x
      have hf := hflip (e x).1 (e x).2
      rw [hx] at hf
      rw [hf, hphase x, hx]
      rfl
    rw [hrhs]
    have hlhs : ∀ xA : {i : Fin n // i ∈ S} → Bool,
        (∑ yA : {i : Fin n // i ∈ S} → Bool,
          M a b xA yA * ∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
        M a b xA (fun i => pauliFlip (PA i) (xA i)) *
          ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i) := by
      intro xA
      let y₀ : {i : Fin n // i ∈ S} → Bool := fun i => pauliFlip (PA i) (xA i)
      have hprod : ∀ yA : {i : Fin n // i ∈ S} → Bool,
          (∏ i : {i : Fin n // i ∈ S}, pauliMat (PA i) (yA i) (xA i)) =
            if yA = y₀ then ∏ i : {i : Fin n // i ∈ S}, pauliPhase (PA i) (xA i) else 0 := by
        intro yA
        by_cases hy : yA = y₀
        · subst hy
          rw [if_pos rfl]
          refine Finset.prod_congr rfl (fun i _ => by simp [pauliMat, y₀])
        · rw [if_neg hy]
          have hex : ∃ i, pauliFlip (PA i) (xA i) ≠ yA i := by
            by_contra hall; push_neg at hall
            exact hy (funext (fun i => (hall i).symm))
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [pauliMat, hi₀])
      simp_rw [hprod, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ y₀, if_pos (Finset.mem_univ y₀)]
    simp_rw [hlhs]
    refine Finset.sum_congr rfl (fun xA _ => ?_)
    dsimp only [M]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun xB _ => by ring)
  have hwt : ∀ PA : {i : Fin n // i ∈ S} → Pauli,
      pauliWeight (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I) ≤ 2 * t := by
    intro PA
    calc pauliWeight (fun i => if hi : i ∈ S then PA ⟨i, hi⟩ else Pauli.I)
        ≤ S.card := by
          refine Finset.card_le_card (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hiS
          simp [hiS] at hi
      _ ≤ 2 * t := hScard
  refine ⟨?_, ?_, ?_⟩
  · have hz := eq_zero_of_pauli_trace_zero (fun xA yA => M 0 0 xA yA - M 1 1 xA yA) (fun PA => by
      simp_rw [sub_mul, Finset.sum_sub_distrib, htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      rw [hlam 0 0, hlam 1 1]; simp)
    intro xA yA
    exact sub_eq_zero.mp (hz xA yA)
  · exact eq_zero_of_pauli_trace_zero (M 0 1) (fun PA => by
      rw [htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      simpa using hlam 1 0)
  · exact eq_zero_of_pauli_trace_zero (M 1 0) (fun PA => by
      rw [htrace]
      obtain ⟨lam, hlam⟩ := code.kl _ (hwt PA)
      simpa using hlam 0 1)

/-- **Quantum Singleton Bound**: No rank-2 quantum code correcting `t` errors exists on `n ≤ 4 * t`
physical qubits. -/
theorem no_pi_code_le_four_t {n t : ℕ} (hn : n ≤ 4 * t) : ¬ piCodeExists n t := by
  rintro ⟨code⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < 2 * t)
  have hScard : S.card ≤ 2 * t := by
    have hsub : (S.image Fin.val) ⊆ Finset.range (2 * t) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range (2 * t)).card := Finset.card_le_card hsub
      _ = 2 * t := Finset.card_range (2 * t)
  have hScompl_card : Sᶜ.card ≤ 2 * t := by
    rw [Finset.card_compl, Fintype.card_fin]
    by_cases h2t : 2 * t ≤ n
    · have hSeq : S.card = 2 * t := by
        have him : S.image Fin.val = Finset.range (2 * t) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, S]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        rw [← Finset.card_image_of_injective S Fin.val_injective, him, Finset.card_range]
      omega
    · omega
  let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
  let M : Fin 2 → Fin 2 → ({i : Fin n // i ∈ S} → Bool) → ({i : Fin n // i ∈ S} → Bool) → ℂ :=
    fun a b xA yA => ∑ xB : {i : Fin n // i ∉ S} → Bool,
      code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (yA, xB)))
  let N : Fin 2 → Fin 2 → ({i : Fin n // i ∉ S} → Bool) → ({i : Fin n // i ∉ S} → Bool) → ℂ :=
    fun a b xB yB => ∑ xA : {i : Fin n // i ∈ S} → Bool,
      code.c a (e.symm (xA, xB)) * star (code.c b (e.symm (xA, yB)))
  obtain ⟨hM_diag', hM01', hM10'⟩ := reduced_density_of_kl_subset code S hScard
  have hM_diag : ∀ xA yA, M 0 0 xA yA = M 1 1 xA yA := hM_diag'
  have hM01 : ∀ xA yA, M 0 1 xA yA = 0 := hM01'
  have hM10 : ∀ xA yA, M 1 0 xA yA = 0 := hM10'
  -- Apply the same lemma to Sᶜ to get N 0 0 = N 1 1 and N 0 1 = N 1 0 = 0
  obtain ⟨hN_diag', hN01', hN10'⟩ := reduced_density_of_kl_subset code Sᶜ hScompl_card
  have hN_eq : ∀ a b xB yB,
      N a b xB yB =
        ∑ xA : {i : Fin n // i ∉ Sᶜ} → Bool,
          code.c a (fun i => if hi : i ∈ Sᶜ then xB ⟨i, Finset.mem_compl.mp hi⟩ else xA ⟨i, hi⟩) *
            star (code.c b (fun i => if hi : i ∈ Sᶜ then yB ⟨i, Finset.mem_compl.mp hi⟩ else xA ⟨i, hi⟩)) := by
    intro a b xB yB
    let fB : {i : Fin n // i ∈ S} ≃ {i : Fin n // i ∉ Sᶜ} :=
      { toFun := fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    refine Fintype.sum_equiv (Equiv.arrowCongr fB (Equiv.refl Bool)) _ _ (fun xA => ?_)
    have hfun : ∀ zB : {i : Fin n // i ∉ S} → Bool,
        e.symm (xA, zB) = (fun i => if hi : i ∈ Sᶜ then zB ⟨i, Finset.mem_compl.mp hi⟩
          else (Equiv.arrowCongr fB (Equiv.refl Bool) xA) ⟨i, hi⟩) := by
      intro zB
      funext i
      by_cases hi : i ∈ S
      · have hi' : i ∉ Sᶜ := by simpa using hi
        simp [e, hi, hi', fB]
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [e, hi, hi']
    rw [hfun xB, hfun yB]
  have hN_diag : ∀ xB yB, N 0 0 xB yB = N 1 1 xB yB := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN_diag' gB hB
  have hN01 : ∀ xB yB, N 0 1 xB yB = 0 := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN01' gB hB
  have hN10 : ∀ xB yB, N 1 0 xB yB = 0 := by
    intro xB yB
    let gB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => xB ⟨i, Finset.mem_compl.mp hi⟩
    let hB : {i : Fin n // i ∈ Sᶜ} → Bool := fun ⟨i, hi⟩ => yB ⟨i, Finset.mem_compl.mp hi⟩
    simpa [hN_eq, gB, hB] using hN10' gB hB
  -- Purity sum-swap identity 1: ∑_{a,b,xA,yA} M_{a,b}(xA,yA) * star(M_{a,b}(xA,yA)) = ∑_{xB,yB} (N00+N11)*star(N00+N11)
  have hswap1 :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) =
      ∑ xB, ∑ yB, (N 0 0 xB yB + N 1 1 xB yB) * star (N 0 0 xB yB + N 1 1 xB yB) := by
    have hL :
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) =
        ∑ xB, ∑ yB,
          (∑ a : Fin 2, ∑ xA, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (xA, yB)))) *
          (∑ b : Fin 2, ∑ yA, star (code.c b (e.symm (yA, xB))) * code.c b (e.symm (yA, yB))) := by
      simp only [M, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xA; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun xB _ => ?_)
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xA; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun yB _ => ?_)
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun xA _ =>
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun yA _ => by ring))))
    rw [hL]
    refine Finset.sum_congr rfl (fun xB _ => Finset.sum_congr rfl (fun yB _ => ?_))
    have h1 : (∑ a : Fin 2, ∑ xA, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (xA, yB)))) =
        N 0 0 xB yB + N 1 1 xB yB := Fin.sum_univ_two _
    have h2 : (∑ b : Fin 2, ∑ yA, star (code.c b (e.symm (yA, xB))) * code.c b (e.symm (yA, yB))) =
        star (N 0 0 xB yB + N 1 1 xB yB) := by
      rw [Fin.sum_univ_two]
      simp only [N, star_add, star_sum, star_mul', star_star]
    rw [h1, h2]
  -- Purity sum-swap identity 2 (swapping A and B)
  have hswap2 :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) =
      ∑ xA, ∑ yA, (M 0 0 xA yA + M 1 1 xA yA) * star (M 0 0 xA yA + M 1 1 xA yA) := by
    have hL :
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) =
        ∑ xA, ∑ yA,
          (∑ a : Fin 2, ∑ xB, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (yA, xB)))) *
          (∑ b : Fin 2, ∑ yB, star (code.c b (e.symm (xA, yB))) * code.c b (e.symm (yA, yB))) := by
      simp only [N, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xB; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun xA _ => ?_)
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext xB; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun xB _ =>
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun yB _ => by ring))))
    rw [hL]
    refine Finset.sum_congr rfl (fun xA _ => Finset.sum_congr rfl (fun yA _ => ?_))
    have h1 : (∑ a : Fin 2, ∑ xB, code.c a (e.symm (xA, xB)) * star (code.c a (e.symm (yA, xB)))) =
        M 0 0 xA yA + M 1 1 xA yA := Fin.sum_univ_two _
    have h2 : (∑ b : Fin 2, ∑ yB, star (code.c b (e.symm (xA, yB))) * code.c b (e.symm (yA, yB))) =
        star (M 0 0 xA yA + M 1 1 xA yA) := by
      rw [Fin.sum_univ_two]
      simp only [M, star_add, star_sum, star_mul', star_star]
    rw [h1, h2]
  let PM : ℂ := ∑ xA, ∑ yA, M 0 0 xA yA * star (M 0 0 xA yA)
  let PN : ℂ := ∑ xB, ∑ yB, N 0 0 xB yB * star (N 0 0 xB yB)
  have h1 : 2 * PM = 4 * PN := by
    have hL : (∑ a : Fin 2, ∑ b : Fin 2, ∑ xA, ∑ yA, M a b xA yA * star (M a b xA yA)) = 2 * PM := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [← hM_diag, hM01, hM10, star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      dsimp only [PM]; ring
    have hR : (∑ xB, ∑ yB, (N 0 0 xB yB + N 1 1 xB yB) * star (N 0 0 xB yB + N 1 1 xB yB)) = 4 * PN := by
      dsimp only [PN]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun xB _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun yB _ => ?_)
      rw [← hN_diag xB yB, star_add]; ring
    rw [← hL, ← hR]; exact hswap1
  have h2 : 2 * PN = 4 * PM := by
    have hL : (∑ a : Fin 2, ∑ b : Fin 2, ∑ xB, ∑ yB, N a b xB yB * star (N a b xB yB)) = 2 * PN := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [← hN_diag, hN01, hN10, star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      dsimp only [PN]; ring
    have hR : (∑ xA, ∑ yA, (M 0 0 xA yA + M 1 1 xA yA) * star (M 0 0 xA yA + M 1 1 xA yA)) = 4 * PM := by
      dsimp only [PM]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun xA _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      rw [← hM_diag xA yA, star_add]; ring
    rw [← hL, ← hR]; exact hswap2
  have hPM0 : PM = 0 := by
    have h3 : (6 : ℂ) * PM = 0 := by linear_combination -h1 - 2 * h2
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hPM_re : (∑ xA, ∑ yA, Complex.normSq (M 0 0 xA yA)) = 0 := by
    have h := congrArg Complex.reAddGroupHom hPM0
    dsimp only [PM] at h
    rw [map_sum] at h
    have hterm : ∀ xA, Complex.reAddGroupHom (∑ yA, M 0 0 xA yA * star (M 0 0 xA yA)) =
        ∑ yA, Complex.normSq (M 0 0 xA yA) := by
      intro xA
      rw [map_sum]
      refine Finset.sum_congr rfl (fun yA _ => ?_)
      change Complex.re (M 0 0 xA yA * star (M 0 0 xA yA)) = Complex.normSq (M 0 0 xA yA)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at h
    simpa using h
  have hM00_zero : ∀ xA yA, M 0 0 xA yA = 0 := by
    intro xA yA
    have houter : (∑ yA', Complex.normSq (M 0 0 xA yA')) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp
        hPM_re xA (Finset.mem_univ xA)
    have hinner : Complex.normSq (M 0 0 xA yA) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
        houter yA (Finset.mem_univ yA)
    exact Complex.normSq_eq_zero.mp hinner
  have hnorm0 : innerProd (code.c 0) (code.c 0) = 1 := by
    simpa using code.orthonormal 0 0
  have hnorm_sum : innerProd (code.c 0) (code.c 0) = ∑ xA, M 0 0 xA xA := by
    unfold innerProd
    have h := Fintype.sum_equiv e
      (fun x : Fin n → Bool => star (code.c 0 x) * code.c 0 x)
      (fun p => code.c 0 (e.symm p) * star (code.c 0 (e.symm p)))
      (fun x => by rw [e.symm_apply_apply]; ring)
    rw [h, Fintype.sum_prod_type]
  rw [hnorm_sum] at hnorm0
  simp_rw [hM00_zero, Finset.sum_const_zero] at hnorm0
  exact zero_ne_one hnorm0

end PIQEC.Lower
