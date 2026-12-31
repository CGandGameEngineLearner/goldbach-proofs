-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Automorphic.AdelicLift.LiftToEdges
import GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergOperators
import GaussianModel.MaassForms.Automorphic.LSeries.Fourier

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane MeasureTheory Finset Series
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N p : ℕ} {E : Type} [AddCommGroup E]

def heckeSum (p : ℕ) (f : ℍ → E) (z : ℍ) : E := f (pt (p * z.re) (p * z.im)) + ∑ b ∈ range p, f (pt ((z.re + b) / p) (z.im / p))

def Acts (A : H ℓ →L[ℝ] H ℓ) (T : (ℍ → ℝ) → ℍ → ℝ) : Prop :=
  ∀ ⦃v f⦄, IsLift v f → IsLift (A v) (T f) ∧ ∀ k, Test k → smear k (T f) = T (smear k f)

theorem Acts.add {A B : H ℓ →L[ℝ] H ℓ} {S T} (a : Acts A S) (b : Acts B T) : Acts (A + B) (S + T) := fun v f h =>
  ⟨(a h).1.add (b h).1, fun k t => by simp only [Pi.add_apply, t.smear_add (a h).1.continuous (b h).1.continuous, (a h).2 k t, (b h).2 k t]⟩

theorem Acts.sum {ι : Type} {A : ι → H ℓ →L[ℝ] H ℓ} {T : ι → _} (a : ∀ i, Acts (A i) (T i)) (s) : Acts (∑ i ∈ s, A i) fun f z => ∑ i ∈ s, T i f z := by
  induction s using cons_induction with
  | empty => exact fun v f _ => ⟨.zero, fun k _ => by ext; simp [smear]⟩
  | cons i s n h => simp only [sum_cons]; exact (a i).add h

theorem triangular {γ : RationalGLUnitDet ℓ} {a b d : ℚ} (e : γ.1.1 = !![a, b; 0, d]) (p : 0 < a) (q : 0 < d) (z : ℍ) : rat γ • pt ((d * z.re - b) / a) (d * z.im / a) = z := by
  have m : (atReal (rationalToAdelicGL γ).1).1 = !![(a : ℝ), b; 0, d] := by ext i j; change ((γ.1.1 i j : ℚ) : ℝ) = _; fin_cases i <;> fin_cases j <;> simp [e]
  ext
  rw [rat, MonoidHom.comp_apply, cls_smul, coe_smul_of_det_pos (by rw [Matrix.GeneralLinearGroup.val_det_apply, m]; simp; positivity), num, denom, m, coe_pt (by positivity)]
  have : (a : ℂ) ≠ 0 := mod_cast p.ne'
  have : (d : ℂ) ≠ 0 := mod_cast q.ne'
  simp [← z.re_add_im]; field_simp; ring

variable (ℓ) in
def shiftOp (q : ℕ) : H ℓ →L[ℝ] H ℓ := ∑ b ∈ range q, rep (fin (upper (algebraMap ℚ _ (-(b / q)))))

variable (ℓ) in
def mirror : RationalGLUnitDet ℓ := RationalGLUnitDet.mk !![-1, 0; 0, 1] (by simp)

end Maass.Automorphic.Lift
