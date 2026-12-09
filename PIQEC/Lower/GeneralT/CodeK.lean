import PIQEC.Lower.ThreeCopy.TensorId

/-!
# General-Dimension (`K ≥ 2`) and General-Distance (`d ≥ 2`) Permutation-Invariant Quantum Codes

Defines `IsAdmissiblePICodeKD n K d` (rank-`K` permutation-invariant qubit code on `n` qubits
detecting all Pauli strings of weight `< d`) and proves:
1. Exact bridge from `IsAdmissiblePICode n t` (`K = 2, d = 2 * t + 1`).
2. `kl_of_hasPauliWeightLe_K`: Knill–Laflamme compression for arbitrary weight-`< d` Pauli sums.
3. `kl_of_adjCasimir_eig_K`: Knill–Laflamme compression for any `X` in the `l(l+1)`-eigenspace
   of `adjCasimir n` with `l < d`.
4. `card_le_n_of_piCodeKD`: Any admissible `(n, K, d)` PI code with `K ≥ 2, d ≥ 2` satisfies `K ≤ n`.
-/

namespace PIQEC.Lower.GeneralT

open Matrix PIQEC PIQEC.Lower PIQEC.Lower.ThreeCopy

/-- An admissible permutation-invariant quantum code on `n` qubits of logical dimension `K`
and distance at least `d` (detecting all Pauli strings of weight `< d`). -/
structure IsAdmissiblePICodeKD (n K d : ℕ) where
  c : Fin K → (Fin n → Bool) → ℂ
  sym : ∀ a : Fin K, IsSymmetric (c a)
  orthonormal : ∀ a b : Fin K, innerProd (c a) (c b) = if a = b then 1 else 0
  kl : ∀ P : Fin n → Pauli, pauliWeight P < d →
    ∃ lam : ℂ, ∀ a b : Fin K,
      innerProd (c a) (applyPauli P (c b)) = if a = b then lam else 0

/-- Existence predicate for an admissible `(n, K, d)` permutation-invariant qubit code. -/
def piCodeKDExists (n K d : ℕ) : Prop :=
  Nonempty (IsAdmissiblePICodeKD n K d)

/-- Exact bridge from the `K = 2, d = 2 * t + 1` code definition `piCodeExists n t`. -/
lemma piCodeKDExists_of_piCodeExists {n t : ℕ} (h : piCodeExists n t) :
    piCodeKDExists n 2 (2 * t + 1) := by
  rcases h with ⟨code⟩
  exact ⟨{
    c := code.c
    sym := code.sym
    orthonormal := code.orthonormal
    kl := fun P hP => code.kl P (Nat.lt_succ_iff.mp hP)
  }⟩

/-- General-`K` Knill–Laflamme compression for any linear combination of Paulis of weight `≤ w < d`. -/
lemma kl_of_hasPauliWeightLe_K {n K d w : ℕ} (code : IsAdmissiblePICodeKD n K d)
    (hw : w < d) {T : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)}
    (hT : HasPauliWeightLe w T) :
    ∃ lam : ℂ, ∀ a b : Fin K, innerProd (code.c a) (T (code.c b)) = if a = b then lam else 0 := by
  rcases hT with ⟨l, hl, hTeq⟩
  have hstep : ∀ (ys : List (ℂ × (Fin n → Pauli))),
      (∀ p ∈ ys, pauliWeight p.2 < d) →
      ∃ lam : ℂ, ∀ a b : Fin K,
        innerProd (code.c a) (fun x => (ys.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum) =
          if a = b then lam else 0 := by
    intro ys hys
    induction ys with
    | nil => exact ⟨0, fun a b => by simp [innerProd]⟩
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
  obtain ⟨lam, hlam⟩ := hstep l (fun p hp => lt_of_le_of_lt (hl p hp) hw)
  refine ⟨lam, fun a b => ?_⟩
  have hfun : T (code.c b) = fun x => (l.map (fun p => p.1 * applyPauli p.2 (code.c b) x)).sum :=
    funext (hTeq (code.c b))
  rw [hfun, hlam a b]

/-- General-`K` Knill–Laflamme compression for any `X` in the `l(l + 1)`-eigenspace of `adjCasimir n`
with `l < d`. -/
theorem kl_of_adjCasimir_eig_K {n K d : ℕ} (code : IsAdmissiblePICodeKD n K d)
    (v : Fin K → Fin (n + 1) → ℂ) (hv : ∀ a : Fin K, dickeEmbed (v a) = code.c a)
    {l : Fin (n + 1)} (hl : l.1 < d)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (heig : adjCasimir n X = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) :
    ∃ lam : ℂ, ∀ a b : Fin K, vecInner (v a) (X.mulVec (v b)) = if a = b then lam else 0 := by
  obtain ⟨c, rfl⟩ := mem_span_tBasis_of_adjCasimir_eig heig
  have hterm : ∀ r : Fin (2 * l.1 + 1),
      ∃ lam : ℂ, ∀ a b : Fin K,
        vecInner (v a) ((tBasis n l r.1).mulVec (v b)) = if a = b then lam else 0 := by
    intro r
    obtain ⟨T, hTw, hTint⟩ := tBasis_hasPauliWeightLe n l r.1
    obtain ⟨lam, hlam⟩ := kl_of_hasPauliWeightLe_K code hl hTw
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

/-- Any admissible `(n, K, d)` PI code with `K ≥ 2, d ≥ 2` satisfies `K ≤ n`
(since `dim Sym^n(ℂ^2) = n + 1 ≥ K`, and `K = n + 1` forces `P = I`, which fails KL on `J_z`). -/
theorem dim_le_n_of_piCodeKD {n K d : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    (h : piCodeKDExists n K d) : K ≤ n := by
  rcases h with ⟨code⟩
  choose v hv using fun a : Fin K => exists_dickeEmbed_of_isSymmetric (code.sym a)
  have hv_orth : ∀ a b : Fin K, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    unfold vecInner
    rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h0 : vecInner (v a) (∑ b : Fin K, g b • v b) = 0 := by rw [hg]; simp [vecInner]
    have hexp : vecInner (v a) (∑ b : Fin K, g b • v b) = ∑ b : Fin K, g b * vecInner (v a) (v b) := by
      unfold vecInner
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [hexp] at h0
    simp_rw [hv_orth] at h0
    simpa using h0
  have hK_le : K ≤ n + 1 := by
    have hc := LinearIndependent.fintype_card_le_finrank hlin
    simpa [Module.finrank_pi, Fintype.card_fin] using hc
  by_contra hlt
  have hKeq : K = n + 1 := by omega
  have hn1 : 1 ≤ n := by omega
  -- Since `K = n + 1`, `v` is a basis of `Fin (n + 1) → ℂ`, so `J_z` being scalar on `v` forces `J_z = lam • I`.
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hlin (by
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin, hKeq])
  obtain ⟨lam, hlam⟩ := kl_of_hasPauliWeightLe_K code (by omega : 1 < d) (hasPauliWeightLe_single Pauli.Z)
  have hJz_v : ∀ a b_idx : Fin K, vecInner (v a) ((dickeJz n).mulVec (v b_idx)) = if a = b_idx then lam else 0 := by
    intro a b_idx
    unfold vecInner
    rw [← dickeEmbed_innerProd, ← collectiveSpin_Z_dickeEmbed, hv a, hv b_idx, hlam a b_idx]
  have hJz_eq : ∀ u : Fin (n + 1) → ℂ, (dickeJz n).mulVec u = lam • u := by
    intro u
    have hrep : u = ∑ a : Fin K, b.repr u a • v a := by simpa [b] using (b.sum_repr u).symm
    have hdiff_orth : ∀ a : Fin K, vecInner (v a) ((dickeJz n).mulVec u - lam • u) = 0 := by
      intro a
      have hsub : vecInner (v a) ((dickeJz n).mulVec u - lam • u) =
          vecInner (v a) ((dickeJz n).mulVec u) - lam * vecInner (v a) u := by
        unfold vecInner
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsub]
      conv_lhs => rw [hrep]
      have hmv : (dickeJz n).mulVec (∑ j : Fin K, b.repr u j • v j) =
          ∑ j : Fin K, b.repr u j • (dickeJz n).mulVec (v j) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [hmv]
      have hexp1 : vecInner (v a) (∑ j : Fin K, b.repr u j • (dickeJz n).mulVec (v j)) =
          ∑ j : Fin K, b.repr u j * vecInner (v a) ((dickeJz n).mulVec (v j)) := by
        unfold vecInner
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun _ _ => by ring))
      have hexp2 : vecInner (v a) (∑ j : Fin K, b.repr u j • v j) =
          ∑ j : Fin K, b.repr u j * vecInner (v a) (v j) := by
        unfold vecInner
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [hexp1, hexp2]
      simp_rw [hJz_v, hv_orth]
      simp [mul_comm]
    let w := (dickeJz n).mulVec u - lam • u
    have hw_rep : w = ∑ a : Fin K, b.repr w a • v a := by simpa [b] using (b.sum_repr w).symm
    have hww : vecInner w w = 0 := by
      conv_lhs => arg 1; rw [hw_rep]
      unfold vecInner
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      have ho := hdiff_orth a
      unfold vecInner at ho
      calc ∑ x, star (b.repr w a) * star (v a x) * w x
          = star (b.repr w a) * ∑ x, star (v a x) * w x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by rw [ho, mul_zero]
    exact sub_eq_zero.mp (vecInner_self_eq_zero hww)
  -- Compare `J_z e_0 = (n/2) e_0` and `J_z e_n = (-n/2) e_n`!
  have h0 := congrFun (hJz_eq (Pi.single ⟨0, Nat.zero_lt_succ n⟩ (1 : ℂ))) ⟨0, Nat.zero_lt_succ n⟩
  have hn := congrFun (hJz_eq (Pi.single ⟨n, Nat.lt_succ_self n⟩ (1 : ℂ))) ⟨n, Nat.lt_succ_self n⟩
  simp [Matrix.mulVec_single, dickeJz] at h0 hn
  have hne : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : (n : ℂ) = 0 := by linear_combination h0 - hn
  exact hne hzero

end PIQEC.Lower.GeneralT
