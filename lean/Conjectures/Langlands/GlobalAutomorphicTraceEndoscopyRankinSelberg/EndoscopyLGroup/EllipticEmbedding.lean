
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.EllipticTorus

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace EllipticTorus
open Matrix ProjGenLinGroup

def reverse : MulAut ℂˣ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

def quadratic : ℤˣ →* MulAut ℂˣ where
  toFun ε := if ε = 1 then 1 else reverse
  map_one' := by simp
  map_mul' ε η := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    have e : reverse * reverse = 1 := by
      ext z
      change (↑((z⁻¹)⁻¹) : ℂ) = (z : ℂ)
      rw [inv_inv]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [h,e]

def sectionW : ℤˣ →* PGL₂ where
  toFun ε := if ε = 1 then 1 else w
  map_one' := by simp
  map_mul' ε η := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [h,w_sq]

theorem twist (ε : ℤˣ) (z : ℂˣ) : sectionW ε * embed z = embed (quadratic ε z) * sectionW ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · exact inversion z

def xi : LHom quadratic (1 : ℤˣ →* MulAut PGL₂) where
  hom :=
    { toFun := fun x => ⟨embed x.left * sectionW x.right,x.right⟩
      map_one' := by ext <;> simp
      map_mul' := by
        intro x y
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
            MonoidHom.one_apply, MulAut.one_apply]
          rw [mul_assoc, mul_assoc, ← mul_assoc _ (embed y.left), twist]
          simp only [mul_assoc]
        · rfl }
  over _ := rfl
  dual := embed
  fiber z := by ext <;> simp

theorem embedding : Function.Injective xi.hom := xi.injective faithful

theorem frob (t : ℂˣ) :
    xi.hom ⟨t,-1⟩ = ⟨embed t * w, -1⟩ := rfl

theorem fixed (z : ℂˣ) : quadratic (-1) z = z ↔ z*z = 1 := by
  change z⁻¹ = z ↔ _
  rw [inv_eq_iff_mul_eq_one]

/-- Diagonalize the Frobenius coset in the projective quotient.
This is the source of evaluation at the sign character. -/
theorem frobenius_conjugate (z : ℂˣ) : ∃ g : PGL₂, (embed z * w) * g = g * s := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (show 0 < 2 by decide)
  have hn : a ≠ 0 := fun h => z.ne_zero (by rw [← ha,h]; norm_num)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![-a,a;1,1]
  have hA : A.det ≠ 0 := by
    have he : A.det = -2*a := by simp [A,det_fin_two]; ring
    rw [he]
    exact mul_ne_zero (by norm_num) hn
  let g := GeneralLinearGroup.mkOfDetNeZero A hA
  refine ⟨mk g,?_⟩
  change mk (d z) * mk flip * mk g = mk g * mk (d (-1))
  rw [← map_mul, ← map_mul, ← map_mul, eq_comm, mk_eq_mk_iff]
  refine ⟨Units.mk0 a hn, Units.ext ?_⟩
  change A * (d (-1)).val * diagonal (fun _ => a) = (d z).val * flip.val * A
  rw [val_d,val_d,val_flip]
  conv_rhs => rw [mul_assoc]
  ext i j
  rw [mul_diagonal,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [A,← ha] <;> ring

theorem restrict_class (f : PGL₂ → ℂ) (h : ∀ x y, f (x*y) = f (y*x)) (z : ℂˣ) :
    f (xi.hom ⟨z,-1⟩).left = f s := by
  obtain ⟨g,e⟩ := frobenius_conjugate z
  change f (embed z * w) = _
  rw [← mul_inv_cancel_right (embed z * w) g,e,h,← mul_assoc,inv_mul_cancel,one_mul]

end EllipticTorus

end LanglandsGroups.EndoscopyLGroup
