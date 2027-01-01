import Entry127
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem det_inv_mul (a : (A m)ˣ) :
    LinearMap.det a.val * LinearMap.det (a⁻¹).val = 1 := by
  rw [← map_mul,Units.mul_inv,map_one]

def word (w : Γ) : ExcursionWord Γ G J where
  arity := n
  legs t := if t = i then w else 1
  test := ((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det
  invariant := by
    intro a _ b _ x _
    rw [det_eval,det_eval]
    simp only [Units.val_mul,mul_inv_rev]
    rw [← smul_mul_assoc,← mul_smul_comm,← sub_mul,← mul_sub]
    simp only [map_mul]
    generalize LinearMap.det (z • (x j).val - (x i).val) = t
    generalize LinearMap.det ((x j)⁻¹).val = u
    calc
      _ = (t * u) * (LinearMap.det a.val * LinearMap.det (a⁻¹).val) *
          (LinearMap.det b.val * LinearMap.det (b⁻¹).val) := by ac_rfl
      _ = _ := by rw [det_inv_mul,det_inv_mul,mul_one,mul_one]

#print axioms word
