import Conjectures.EdgePublic.FerroPressureDifferentiability.StableFold

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J]

lemma one_exp (t m : ℝ) (w : ℂ) (b : Bool) :
    Complex.exp ((t:ℂ) * spinValue b + w * (((spinValue b - m):ℝ):ℂ)) =
      Complex.exp (((t:ℂ) + w) / 2 - w*m) * tag (Complex.exp (-(t+w))) b := by
  cases b
  · simp only [spinValue, Bool.false_eq_true, ↓reduceIte, tag, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · simp only [spinValue, ↓reduceIte, tag, mul_one]
    push_cast
    congr 1
    ring

lemma two_exp (t m : ℝ) (w : ℂ) (u : Bool → Bool) :
    Complex.exp ((t:ℂ) * ((spinValue (u false) + spinValue (u true) : ℝ):ℂ)) *
      Complex.exp (w * (((spinValue (u false)-m + (spinValue (u true)-m)) : ℝ):ℂ)) =
      Complex.exp ((t:ℂ)+w-2*w*m) *
      (tag (Complex.exp (-(t+w))) (u false) * tag (Complex.exp (-(t+w))) (u true)) := by
  have ha := one_exp t m w (u false)
  have hb := one_exp t m w (u true)
  calc
    _ = Complex.exp ((t:ℂ) * spinValue (u false) + w * (((spinValue (u false)-m):ℝ):ℂ)) *
        Complex.exp ((t:ℂ) * spinValue (u true) + w * (((spinValue (u true)-m):ℝ):ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    _ = _ := by
      rw [ha,hb,mul_mul_mul_comm, ← Complex.exp_add]
      have hh : (t+w)/2 - w*m + ((t+w)/2 - w*m) = (t:ℂ)+w-2*w*m := by ring
      rw [hh]

lemma block_sum (e : Pairs l J) (u : Col l) :
    spinSum u = ∑ j, (spinValue (u (e (j,false))) + spinValue (u (e (j,true)))) := by
  rw [spinSum, ← e.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => by rw [Fintype.sum_bool,add_comm]

lemma tilted_eq (l : ℕ) (β t : ℝ) (u v : Col l) :
    Axis.tilted l β t u v = Real.exp (t * spinSum u) * exp (spinH l β) u v := by
  rw [Axis.tilted_factor, spin_exp_diag, diagonal_mul]

def fullGate (e : Pairs l J) (β t α m : ℝ) (ι : J → Option Bool)
    (z : ℂ) (w : J → ℂ) :=
  ∑ u : Col l, ∑ v : Col l, (Axis.tilted l β t u v : ℂ) *
    ∏ j, gate α m (ι j) z (pair e u j) (pair e v j) *
      Complex.exp (w j * (edgeSum e m u j:ℂ))

lemma spin_prod (e : Pairs l J) (t : ℝ) (u : Col l) :
    (Real.exp (t * spinSum u):ℂ) =
      ∏ j, Complex.exp ((t:ℂ) * ((spinValue (u (e (j,false))) +
        spinValue (u (e (j,true))) : ℝ):ℂ)) := by
  rw [Complex.ofReal_exp, block_sum e u, Finset.mul_sum, Complex.ofReal_sum,
    Complex.exp_sum]
  exact prod_congr rfl fun _ _ => Complex.ofReal_mul _ _ |> congrArg Complex.exp

lemma local_eq (α t m : ℝ) (i : Option Bool) (z w : ℂ) (u v : Bool → Bool) :
    Complex.exp ((t:ℂ) * ((spinValue (u false) + spinValue (u true) : ℝ):ℂ)) *
      (gate α m i z u v *
        Complex.exp (w * (((spinValue (u false)-m + (spinValue (u true)-m)) : ℝ):ℂ))) =
      Complex.exp ((t:ℂ) + w - 2*w*m) *
        normalized α m i z (Complex.exp (-(t+w))) u v := by
  rw [mul_left_comm, two_exp]
  unfold normalized
  ring

lemma fold_prod (a : ℂ) (f g p q : J → ℂ)
    (h : ∀ j, f j * g j = p j * q j) :
    (∏ j, f j) * a * (∏ j, g j) = (∏ j, p j) * (a * ∏ j, q j) := by
  rw [mul_comm _ a, mul_assoc, mul_left_comm _ a,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact congrArg (a * ·) (prod_congr rfl (fun x _ => h x))

lemma fullGate_eq (e : Pairs l J) (β t α m : ℝ) (ι : J → Option Bool)
    (z : ℂ) (w : J → ℂ) :
    fullGate e β t α m ι z w =
    (∏ j, Complex.exp ((t:ℂ) + w j - 2*w j*m)) *
      ∑ u : Col l, ∑ v : Col l, (exp (spinH l β) u v:ℂ) *
      ∏ j, normalized α m (ι j) z (Complex.exp (-(t+w j))) (pair e u j) (pair e v j) := by
  unfold fullGate
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [tilted_eq, Complex.ofReal_mul, spin_prod e t u]
  apply fold_prod
  intro j
  exact local_eq α t m (ι j) z (w j) (pair e u j) (pair e v j)

end FTOD.Press.Disc
