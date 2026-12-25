module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem depEqCoeff (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem subfieldIdentity (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem wittVectorEqAevalIdentity_2 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (aevalIdentity p k i) = z i := by
  ext j; simp [ev, aevalIdentity]
theorem wittVectorIdentity_40 (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (coeffEqSupport p k S c) = coeffEqSupport p k S' c := by
  ext j; simp [coeffEqSupport]
theorem wittVectorEqArithmeticAction (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (arithmeticActionImpl B z i) =
      arithmeticActionImpl B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [arithmeticActionImpl, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, wittVectorIdentity_40]
theorem wittVectorIdentity_36 (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (wittVector_7 p y) = wittVector_7 p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [wittVector_7, h]
theorem chartIdentity (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chartImpl p e i0 y i) = chartImpl p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [chartImpl, h, wittVectorIdentity_36]
theorem arithmeticActionIdentity_4 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    arithmeticActionImpl B' (arithmeticActionImpl B z) = arithmeticActionImpl (B' * B) z := by
  simp only [arithmeticActionImpl, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem arithmeticActionEqEval (z : Fin n → WittVector p S) :
    arithmeticActionImpl (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [arithmeticActionImpl]
theorem arithmeticActionIdentity_5 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    arithmeticActionImpl B (fun i => z i + z' i) = fun i => arithmeticActionImpl B z i + arithmeticActionImpl B z' i :=
  Matrix.mulVec_add _ z z'
theorem depEqQ (P : MvPolynomial (V n) k) : ev k (aevalIdentity p k) P = P := by
  have : ev k (aevalIdentity p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, aevalIdentity]
  rw [this]; rfl
theorem evalIdentity_5 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hvImpl _
    simpa [ev] using wittVectorIffCoeff.1 (h v.1) v.2 (hP hvImpl)
theorem wittVectorIdentity_7 {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (arithmeticActionImpl B z i) = WittVector.truncate m (arithmeticActionImpl B z' i) := by
  simp only [arithmeticActionImpl, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end WittVectorDegrees
