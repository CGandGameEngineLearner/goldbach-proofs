import Mathlib

/-!
# Centering matrices and a spectral test on the mean-zero subspace

Independent formalization of the supplied Ramanujan graph statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
The centered matrix subtracts row means. Testing each of the two
strictly positive quadratic forms on an eigenvector bounds its eigenvalue.
-/

namespace OThree
lemma proj :
    (∀ l : ℕ, 1 ≤ l →
      let Pmat : Matrix (Fin l) (Fin l) ℝ := fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (l : ℝ);
      Pmat.IsSymm ∧ Pmat * Pmat = Pmat ∧ Pmat.mulVec (fun _ => 1) = 0 ∧
      ∀ v : Fin l → ℝ, (∑ i : Fin l, (Pmat.mulVec v i) ^ 2) ≤ ∑ i : Fin l, (v i) ^ 2) := by
  intro l hl Pmat
  have h : (l:ℝ) ≠ 0 := by positivity
  have hu : (l:ℝ)*(1/(l:ℝ)) = 1 := by field_simp
  have app (v : Fin l → ℝ) (i : Fin l) :
      Pmat.mulVec v i = v i - (1/(l:ℝ))*(∑ j, v j) := by
    simp [Matrix.mulVec,dotProduct,Pmat,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    simp [Pmat,eq_comm]
  · ext i j
    rw [Matrix.mul_apply]
    change Pmat.mulVec (fun k => Pmat k j) i = Pmat i j
    rw [app]
    simp only [Pmat,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hu,
      sub_self,mul_zero,sub_zero]
  · ext i
    rw [app]
    simp [h]
  intro v
  let a := (1/(l:ℝ))*(∑ j, v j)
  have ha : (∑ i, v i) = (l:ℝ)*a := by unfold a; rw [← mul_assoc,hu,one_mul]
  simp only [app]
  change (∑ i, (v i-a)^2) ≤ ∑ i, (v i)^2
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,ha]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (sq_nonneg a)]
end OThree

namespace OThree

lemma gram :
    (∀ (n l : ℕ) (CS : Matrix (Fin n) (Fin l) ℝ), 1 ≤ l →
      let Pmat : Matrix (Fin l) (Fin l) ℝ := fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (l : ℝ);
      let t : Fin n → ℝ := CS.mulVec (fun _ => 1);
      let Ξ : Matrix (Fin n) (Fin l) ℝ := CS * Pmat;
      let D : Matrix (Fin n) (Fin n) ℝ := Ξ * Ξ.transpose;
      D = CS * CS.transpose - (1 / (l : ℝ)) • (Matrix.of fun u w => t u * t w) ∧
      D.IsSymm ∧
      (∀ v : Fin n → ℝ, 0 ≤ ∑ u : Fin n, ∑ w : Fin n, v u * D u w * v w) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ),
        (∀ s : Fin l, (∑ u : Fin n, CS u s) = 1) →
        (∀ u : Fin n, (∑ w : Fin n, A u w) + t u = d) →
        (A + (1 / (l : ℝ)) • (Matrix.of fun u w => t u * t w)).mulVec (fun _ => 1) = (fun _ => d) ∧
        D.mulVec (fun _ => 1) = 0)) := by
  intro n l CS hl Pmat t Ξ D
  have hl' : (l : ℝ) ≠ 0 := by positivity
  have ht (u : Fin n) : t u = ∑ i, CS u i := by
    simp [t, Matrix.mulVec, dotProduct]
  have hx (u : Fin n) (i : Fin l) : Ξ u i = CS u i - t u * (1 / (l : ℝ)) := by
    change (∑ j, CS u j * Pmat j i) = _
    simp [Pmat, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ht]
  have hs (u : Fin n) : ∑ i, Ξ u i = 0 := by
    simp_rw [hx, Finset.sum_sub_distrib, ← ht]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  let B := (1 / (l : ℝ)) • (Matrix.of fun u w => t u * t w)
  have he : D = CS * CS.transpose - B := by
    ext u w
    change (∑ i, Ξ u i * Ξ w i) = (∑ i, CS u i * CS w i) - (1 / (l : ℝ)) * (t u * t w)
    conv_lhs => arg 2; ext i; rw [hx w]
    rw [show (∑ i, Ξ u i * (CS w i - t w * (1 / (l : ℝ)))) =
        (∑ i, Ξ u i * CS w i) - (∑ i, Ξ u i) * (t w * (1 / (l : ℝ))) by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul], hs, zero_mul, sub_zero]
    simp_rw [hx u, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ht]
    ring
  refine ⟨he, ?_, ?_, ?_⟩
  · unfold D Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro v
    have h := (Matrix.posSemidef_self_mul_conjTranspose Ξ).dotProduct_mulVec_nonneg v
    simpa [D, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h
  · intro A d hC hA
    have ht' : ∑ u, t u = (l:ℝ) := by
      simp_rw [ht]
      erw [Finset.sum_comm]
      simp [hC]
    have hb : B.mulVec (fun _ => 1) = t := by
      funext u
      change (∑ w, (1 / (l:ℝ)) * (t u * t w) * 1) = t u
      simp only [mul_one, ← Finset.mul_sum, ht']
      field_simp
    have hc : CS.transpose.mulVec (fun _ => 1) = (fun _ => 1) := by
      ext i
      simpa [Matrix.mulVec, dotProduct] using hC i
    constructor
    · rw [Matrix.add_mulVec, hb]
      funext u
      simpa [Matrix.mulVec, dotProduct] using hA u
    · rw [he, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hc, hb]
      exact sub_self _
end OThree

namespace OThree
open Filter Topology

lemma spectral : (∀ (n : ℕ) (AG : Matrix (Fin n) (Fin n) ℝ) (z : ℝ),
      AG.IsSymm → 0 ≤ z →
      (∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ v : Fin n → ℝ, v ≠ 0 → (∑ u : Fin n, v u) = 0 →
        0 < ∑ u : Fin n, ∑ w : Fin n, v u * (z * (if u = w then (1 : ℝ) else 0) - σ * AG u w) * v w) →
      ∀ (lam : ℝ) (v : Fin n → ℝ), v ≠ 0 → (∑ u : Fin n, v u) = 0 → AG.mulVec v = lam • v → |lam| < z) := by
  intro n A z _ _ h lam v hv hz he
  have step (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : 0 < z - σ * lam := by
    have hp := h σ hs v hv hz
    have row (i : Fin n) :
        (∑ j : Fin n, v i * (z * (if i = j then (1 : ℝ) else 0) - σ * A i j) * v j) =
          (z - σ * lam) * (v i)^2 := by
      have hr : (∑ j, A i j * v j) = lam * v i := congrFun he i
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
      rw [show (∑ j, v i * (σ * A i j) * v j) = v i * σ * (∑ j, A i j * v j) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring, hr]
      ring
    simp only [row, ← Finset.mul_sum] at hp
    exact pos_of_mul_pos_left hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [abs_lt]
  constructor <;> linarith only [step 1 (Or.inl rfl), step (-1) (Or.inr rfl)]

end OThree

theorem Conjectures.Goldbach.RoughConfigurationProjectionAndPencilBound : (by
  classical
  exact
    (∀ l : ℕ, 1 ≤ l →
      let Pmat : Matrix (Fin l) (Fin l) ℝ := fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (l : ℝ);
      Pmat.IsSymm ∧ Pmat * Pmat = Pmat ∧ Pmat.mulVec (fun _ => 1) = 0 ∧
      ∀ v : Fin l → ℝ, (∑ i : Fin l, (Pmat.mulVec v i) ^ 2) ≤ ∑ i : Fin l, (v i) ^ 2) ∧
    (∀ (n l : ℕ) (CS : Matrix (Fin n) (Fin l) ℝ), 1 ≤ l →
      let Pmat : Matrix (Fin l) (Fin l) ℝ := fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (l : ℝ);
      let t : Fin n → ℝ := CS.mulVec (fun _ => 1);
      let Ξ : Matrix (Fin n) (Fin l) ℝ := CS * Pmat;
      let D : Matrix (Fin n) (Fin n) ℝ := Ξ * Ξ.transpose;
      D = CS * CS.transpose - (1 / (l : ℝ)) • (Matrix.of fun u w => t u * t w) ∧
      D.IsSymm ∧
      (∀ v : Fin n → ℝ, 0 ≤ ∑ u : Fin n, ∑ w : Fin n, v u * D u w * v w) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ),
        (∀ s : Fin l, (∑ u : Fin n, CS u s) = 1) →
        (∀ u : Fin n, (∑ w : Fin n, A u w) + t u = d) →
        (A + (1 / (l : ℝ)) • (Matrix.of fun u w => t u * t w)).mulVec (fun _ => 1) = (fun _ => d) ∧
        D.mulVec (fun _ => 1) = 0)) ∧
    (∀ (n : ℕ) (AG : Matrix (Fin n) (Fin n) ℝ) (z : ℝ),
      AG.IsSymm → 0 ≤ z →
      (∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ v : Fin n → ℝ, v ≠ 0 → (∑ u : Fin n, v u) = 0 →
        0 < ∑ u : Fin n, ∑ w : Fin n, v u * (z * (if u = w then (1 : ℝ) else 0) - σ * AG u w) * v w) →
      ∀ (lam : ℝ) (v : Fin n → ℝ), v ≠ 0 → (∑ u : Fin n, v u) = 0 → AG.mulVec v = lam • v → |lam| < z)) := by
  exact ⟨OThree.proj, OThree.gram, OThree.spectral⟩
