import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.TwoPoints

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg
open MvPolynomial
variable (D : LCfg) (r : ℤ) (x : Fin D.n → ℤ)

def sharp (q q' : P3) : P3 := X 0 * q - C r * (X 1 * q')
def side (j : ℕ) : P3 := X 1 + C (25 * mh j ^ 2) * X 2
def altSide (j : ℕ) : P3 := C (52 * mh j) * X 2
def term (u : Fin D.gs.length) := D.lpoly x u * Hf D.J (D.opl u)
def form (f : ℕ → P3) : P3 := C D.Lc * ∑ u : Fin D.gs.length, f (D.opl u) * term D x u
def full : P3 := sharp r (C r * form D x side) (form D x altSide)

theorem formHom (f : ℕ → P3) (hf : ∀ j, (f j).IsHomogeneous 1) :
    (form D x f).IsHomogeneous (D.d + 1) := by
  unfold form
  rw [add_comm D.d, ← zero_add (1 + D.d)]
  refine (isHomogeneous_C _ _).mul (IsHomogeneous.sum _ _ _ (fun u _ => (hf _).mul ?_))
  have := (D.lpoly_homog x u).mul (Hf_homog D.J (D.opl u))
  rwa [Finset.card_erase_of_mem (D.opl_mem u), D.J_card,
      show 1 + (D.d - 1) = D.d by have := D.hd; omega] at this

theorem formDvd (f : ℕ → P3) (s : Fin 3 →₀ ℕ) : D.Lc ∣ (form D x f).coeff s := by
  rw [form,coeff_C_mul];exact dvd_mul_right _ _

theorem side0 : (form D x side).coeff (Finsupp.single 0 (D.d + 1)) = 0 := by
  rw [form,coeff_C_mul,coeff_sum]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [side,add_mul,mul_assoc]; rw [show ∀ (p q : P3) (s : Fin 3 →₀ ℕ), (p+q).coeff s = p.coeff s + q.coeff s from by intros; simp,coeff_C_mul,coeff_X_mul',coeff_X_mul'];simp

theorem alt0 : (form D x altSide).coeff (Finsupp.single 1 (D.d + 1)) = 0 := by
  rw [form,coeff_C_mul,coeff_sum]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [altSide,mul_assoc,coeff_C_mul,coeff_X_mul']
  simp

theorem sideHom (j : ℕ) : (side j).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
theorem altHom (j : ℕ) : (altSide j).IsHomogeneous 1 := isHomogeneous_C_mul_X _ _

lemma readForm (P : Fin 3 → ℤ) :
    eval P (full D r x) = D.Lc * ∑ u : Fin D.gs.length,
      r * (P 0 * eval P (side (D.opl u)) - P 1 * eval P (altSide (D.opl u))) *
        eval P (term D x u) := by
  simp only [full,sharp,form,map_sub,map_mul,eval_X,eval_C,map_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi; ring

lemma full_gate (w : ℕ) (u : Fin D.gs.length) :
    eval (ipt w (D.opl u)) (full D r x) = D.Lc * (r * mh (D.opl u) * gap w (D.opl u)) *
      (D.Kg x u * ((D.gd x u).Pm * mh w + (D.gd x u).Pn)) *
      ∏ h ∈ D.J.erase (D.opl u), (mh w - mh h) * (mh (D.opl u) - mh h) := by
  rw [readForm, Finset.sum_eq_single u]
  · rw [term,map_mul,Hf,eval_prod_Lf]
    simp [lpoly, side,altSide,ipt,gap]
    ring
  · intro v _ hv
    rw [term, map_mul, Hf, map_prod]
    rw [Finset.prod_eq_zero (i := D.opl u) (Finset.mem_erase.mpr
      ⟨fun e => hv (D.opl_inj e).symm, D.opl_mem u⟩) (Lf_ipt_right w (D.opl u)), mul_zero,mul_zero]
  · simp

lemma full_two (j : ℕ) (hj : j ∈ D.J) (t : ℤ) (ht : t = 1 ∨ t = 5) :
    eval ![(1+t^2)*mh j,(t*mh j)^2,1] (full D r x) = 0 := by
  rw [readForm]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : D.opl u = j
  · rw [h]
    rcases ht with rfl | rfl <;> simp [side,altSide] <;> (left;right;ring)
  · rw [term,map_mul,Hf,map_prod, Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩)
      (by simp [Lf]; ring),mul_zero,mul_zero]

end
end SFP
