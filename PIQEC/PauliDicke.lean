import PIQEC.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Pauli Matrix Elements on Symmetric (Dicke) Vectors

Proves the exact combinatorial reduction of `⟨u, P v⟩` for permutation-invariant vectors
`u x = U (hammingWeight x)`, `v x = V (hammingWeight x)`:

1. `innerProd_hammingWeight`:
   `innerProd u v = ∑ k ∈ range (n + 1), (n.choose k : ℂ) * star (U k) * V k`.
2. `innerProd_applyPauli_hammingWeight_eq`:
   For any `d ≤ n` and any Pauli string `P : Fin n → Pauli` with `pauliWeight P ≤ d`,
   there exists a subset `T : Finset (Fin n)` of cardinality `d` containing the support
   of `P`, such that `⟨u, P v⟩` is a linear combination of the elementary `(d + 1)²`
   reduced sums
   `reducedForm n d U V a b := ∑ j ∈ range (n - d + 1), ((n - d).choose j : ℂ) * star (U (j + a)) * V (j + b)`
   with `0 ≤ a ≤ d` and `0 ≤ b ≤ d`.
-/

namespace PIQEC

/-- Cardinality-weighted sum over Boolean functions on a finite type `α`. -/
lemma sum_bool_fun_card {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → ℂ) :
    (∑ x : α → Bool, f (Finset.univ.filter (fun i : α => x i = true)).card) =
      ∑ k ∈ Finset.range (Fintype.card α + 1), ((Fintype.card α).choose k : ℂ) * f k := by
  let e : (α → Bool) ≃ Finset α :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => by
        funext i
        by_cases h : x i = true <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  have h1 : (∑ x : α → Bool, f (Finset.univ.filter (fun i : α => x i = true)).card) =
      ∑ s : Finset α, f s.card :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [h1]
  have hpart : (Finset.univ : Finset (Finset α)) =
      (Finset.range (Fintype.card α + 1)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset α)) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s), rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.range (Fintype.card α + 1) : Set ℕ)
      (fun k => Finset.powersetCard k (Finset.univ : Finset α)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hconst : ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset α), f s.card =
      ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset α), f k := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- Inner product of two Hamming-weight functions on `Fin n → Bool`. -/
lemma innerProd_hammingWeight {n : ℕ} (U V : ℕ → ℂ) :
    innerProd (fun x : Fin n → Bool => U (hammingWeight x))
              (fun x : Fin n → Bool => V (hammingWeight x)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (star (U k) * V k) := by
  unfold innerProd hammingWeight
  simpa [Fintype.card_fin] using
    sum_bool_fun_card (α := Fin n) (fun k => star (U k) * V k)

/-- Elementary reduced quadratic form of depth `d` on `n` qubits. -/
def reducedForm (n d : ℕ) (U V : ℕ → ℂ) (a b : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n - d + 1),
    ((n - d).choose j : ℂ) * (star (U (j + a)) * V (j + b))

/-- Given any Pauli string `P : Fin n → Pauli` with `pauliWeight P ≤ d ≤ n`,
there exists a `d`-element subset `T ⊆ Fin n` containing the support of `P`. -/
lemma exists_superset_support_card {n d : ℕ} (P : Fin n → Pauli)
    (hw : pauliWeight P ≤ d) (hd : d ≤ n) :
    ∃ T : Finset (Fin n), T.card = d ∧ ∀ i : Fin n, i ∉ T → P i = Pauli.I := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => P i ≠ Pauli.I)
  have hScard : S.card ≤ d := hw
  have hcompl : d - S.card ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S ∪ R, ?_, ?_⟩
  · have hdisj : Disjoint S R :=
      Finset.disjoint_left.mpr (fun x hxS hxR => (Finset.mem_compl.mp (hRsub hxR)) hxS)
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  · intro i hi
    by_contra hne
    have hiS : i ∈ S := by simp [S, hne]
    exact hi (Finset.mem_union_left R hiS)

/-- Exact reduction of `⟨u, P v⟩` for Hamming-weight states `u, v` and any Pauli `P`
with support contained in a `d`-element subset `T ⊆ Fin n`. -/
lemma innerProd_applyPauli_hammingWeight_of_subset {n d : ℕ}
    (U V : ℕ → ℂ) (P : Fin n → Pauli) (T : Finset (Fin n))
    (hTcard : T.card = d) (hsupp : ∀ i : Fin n, i ∉ T → P i = Pauli.I) :
    innerProd (fun x : Fin n → Bool => U (hammingWeight x))
              (applyPauli P (fun x : Fin n → Bool => V (hammingWeight x))) =
      ∑ x₁ : {i : Fin n // i ∈ T} → Bool,
        (∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (x₁ i)) *
          reducedForm n d U V
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x₁ i = true)).card := by
  rw [innerProd_applyPauli_eq]
  let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ T <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext ⟨i, hi⟩ <;> simp [hi] }
  have hhw : ∀ x : Fin n → Bool,
      hammingWeight x =
        (Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => x i.1 = true)).card +
        (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x i.1 = true)).card := by
    intro x
    unfold hammingWeight
    have hsplit : (Finset.univ.filter (fun i : Fin n => x i = true)) =
        (Finset.univ.filter (fun i : Fin n => i ∉ T ∧ x i = true)) ∪
        (Finset.univ.filter (fun i : Fin n => i ∈ T ∧ x i = true)) := by
      ext i
      by_cases hi : i ∈ T <;> simp [hi]
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n => i ∉ T ∧ x i = true))
        (Finset.univ.filter (fun i : Fin n => i ∈ T ∧ x i = true)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨i, hiT⟩ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by simp [hiT, hi], rfl⟩
    · refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨i, hiT⟩ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by simp [hiT, hi], rfl⟩
  have hphase : ∀ x : Fin n → Bool,
      applyPauliPhase P x = ∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (x i.1) := by
    intro x
    unfold applyPauliPhase
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · exact (Finset.prod_coe_sort T (fun i => pauliPhase (P i) (x i))).symm
    · intro i _ hiT
      rw [hsupp i hiT]
      rfl
  have hflip_out : ∀ (x : Fin n → Bool) (i : {i : Fin n // i ∉ T}),
      applyPauliFlip P x i.1 = x i.1 := by
    intro x ⟨i, hi⟩
    simp [applyPauliFlip, hsupp i hi, pauliFlip]
  have hsum := Fintype.sum_equiv e
    (fun x : Fin n → Bool =>
      star (U (hammingWeight (applyPauliFlip P x))) * applyPauliPhase P x * V (hammingWeight x))
    (fun p : ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool) =>
      (∏ i : {i : Fin n // i ∈ T}, pauliPhase (P i.1) (p.1 i)) *
        (star (U ((Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => p.2 i = true)).card +
                  (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (p.1 i) = true)).card)) *
         V ((Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => p.2 i = true)).card +
            (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => p.1 i = true)).card)))
    (fun x => by
      rw [hhw (applyPauliFlip P x), hhw x, hphase x]
      have hfilt : (Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => applyPauliFlip P x i.1 = true)) =
          Finset.univ.filter (fun i : {i : Fin n // i ∉ T} => x i.1 = true) := by
        ext i
        simp [hflip_out x i]
      rw [hfilt]
      simp only [e, Equiv.coe_fn_mk, applyPauliFlip]
      rw [mul_comm (star _) _, mul_assoc]
      congr 2)
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have hcard_compl : Fintype.card {i : Fin n // i ∉ T} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hTcard]
  have hres := sum_bool_fun_card (α := {i : Fin n // i ∉ T}) (fun j =>
    star (U (j + (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card)) *
    V (j + (Finset.univ.filter (fun i : {i : Fin n // i ∈ T} => x₁ i = true)).card))
  rw [hcard_compl] at hres
  exact hres

end PIQEC
