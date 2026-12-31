import Mathlib
import Conjectures.LanglandsBridges.DanusPolynomialUnitSquareRoot
import Conjectures.LanglandsBridges.DanusOrthogonalFormComparison
import Conjectures.LanglandsBridges.DanusSelfAdjointRoot

theorem SimultaneousOrthogonalRecognition : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] [Fintype I] [DecidableEq I]
      (B A : Matrix I I k) (r t : Γ →* Matrix I I k) (χ : Γ → kˣ),
      IsUnit B → B.transpose = B → IsUnit A →
      (∀ g, t g * A = A * r g) →
      (∀ g, (r g).transpose * B * r g = (χ g).val • B) →
      (∀ g, (t g).transpose * B * t g = (χ g).val • B) →
      ∃ U : Matrix I I k, IsUnit U ∧ U.transpose * B * U = B ∧ ∀ g, t g * U = U * r g) := by
  intro k Γ I _ _ _ _ _ _ B A r t χ hu hs ha h hr ht
  let D := B⁻¹ * (A.transpose * B * A)
  obtain ⟨hd,hdb,hdc,finish⟩ := Conjectures.LanglandsBridges.DanusOrthogonalFormComparison k Γ I B A r t χ hu hs ha h hr ht
  have h0 : D.charpoly.eval 0 ≠ 0 := by
    intro he
    have hdet : D.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det D |>.mp hd).ne_zero
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff]
    have hc : D.charpoly.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using he
    rw [hc,mul_zero]
  obtain ⟨p,hp,_⟩ := Conjectures.LanglandsBridges.DanusPolynomialUnitSquareRoot k D.charpoly h0
  obtain ⟨hc,hcb,hcc⟩ := Conjectures.LanglandsBridges.DanusSelfAdjointRoot k I B D p (by exact hdb) (D.minpoly_dvd_charpoly.trans hp)
  exact ⟨_,finish _ hc hcb (fun g => hcc _ (hdc g))⟩
#print axioms Conjectures.LanglandsBridges.DanusPolynomialUnitSquareRoot
#print axioms Conjectures.LanglandsBridges.DanusOrthogonalFormComparison
#print axioms Conjectures.LanglandsBridges.DanusSelfAdjointRoot
#print axioms SimultaneousOrthogonalRecognition

theorem GlobalOrientation : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] [Fintype I] [DecidableEq I]
      (B A J : Matrix I I k) (r t : Γ →* Matrix I I k) (χ : Γ → kˣ),
      IsUnit B → B.transpose = B → IsUnit A →
      (∀ g, t g * A = A * r g) →
      (∀ g, (r g).transpose * B * r g = (χ g).val • B) →
      (∀ g, (t g).transpose * B * t g = (χ g).val • B) →
      J * J = 1 → J.det = -1 → J.transpose * B * J = B →
      ∃ (e : Bool) (S : Matrix I I k),
        S.det = 1 ∧ S.transpose * B * S = B ∧
        ∀ g, (if e then J * t g * J else t g) * S = S * r g) := by
  intro k Γ I _ _ _ _ _ _ B A J r t χ hu hs ha h hr ht hj hd hb
  obtain ⟨U,_,hB,htU⟩ := SimultaneousOrthogonalRecognition k Γ I B A r t χ hu hs ha h hr ht
  have hdB := (Matrix.isUnit_iff_isUnit_det B |>.mp hu).ne_zero
  have eq := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at eq
  have hsq : (U.det - 1) * (U.det + 1) = 0 := by
    apply mul_left_cancel₀ hdB
    linear_combination eq
  rcases mul_eq_zero.mp hsq with h1|h2
  · exact ⟨false,U,sub_eq_zero.mp h1,hB,htU⟩
  · refine ⟨true,J*U,?_,?_,?_⟩
    · rw [Matrix.det_mul,hd,eq_neg_of_add_eq_zero_left h2]
      ring
    · rw [Matrix.transpose_mul]
      simp only [mul_assoc] at hb hB ⊢
      rw [← mul_assoc B J U, ← mul_assoc J.transpose (B*J) U, hb, hB]
    · intro g
      change J * t g * J * (J * U) = J * U * r g
      rw [← mul_assoc, mul_assoc (J * t g) J J, hj, mul_one, mul_assoc, htU, mul_assoc]
#print axioms GlobalOrientation
