import Mathlib
import Conjectures.ArxivProblems.SplitFibers.Degree

/-!
# A polynomial adapted to finite-field points

Compute along the curve without choosing local coordinates. The critical
identity for the auxiliary polynomial is exact before reduction.
-/

/-! Implicit derivatives without division.
At index j the order is j+1 and the denominator is F_Y^(2j+1). -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

def num (F H : K[X][Y]) : ℕ → K[X][Y]
  | 0 => along F H
  | j+1 => derivative F * along F (num F H j) -
      (((2*j+1 : ℕ) : K[X][Y]) * along F (derivative F)) * num F H j

variable {a b : K} {F H G : K[X][Y]} {n j k : ℕ}

lemma num_sub (F G H : K[X][Y]) (j : ℕ) :
    num F (G-H) j = num F G j - num F H j := by
  induction j with
  | zero => simp [num]
  | succ j ih =>
    simp only [num,ih,along_sub]
    ring

lemma num_C (F : K[X][Y]) (g : K[X]) (j : ℕ) :
    num F (C g) j = derivative F ^ (2*j+1) * C (derivative^[j+1] g) := by
  induction j with
  | zero => simp [num]
  | succ j ih =>
    rw [num,ih,along_mul,along_pow,along_C]
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,
      show 2*j+1-1 = 2*j by omega,Function.iterate_succ_apply' _ (j+1)]
    ring

/-- A long zero at level j, plus one further zero established at level
j+k, gives the corresponding longer zero already at level j. -/
theorem descend (e : (derivative F).evalEval a b ≠ 0)
    (h : High F a b k (num F H j)) (g : High F a b n (num F H (j+k))) :
    High F a b (k+n) (num F H j) := by
  induction k generalizing j with
  | zero => simpa using g
  | succ k ih =>
    have hi : High F a b k (num F H (j+1)) := by
      rw [num]
      exact (h.diff.left _).sub (h.drop.left _)
    rw [Nat.succ_add]
    apply High.lift e h.start (((2*j+1 : ℕ) : K[X][Y]) * along F (derivative F))
    exact ih hi (by rw [show j+1+k=j+(k+1) by omega]; exact g)

theorem raise_order (e : (derivative F).evalEval a b ≠ 0)
    (h : High F a b (k+1) G) (g : High F a b n (num F G k)) :
    High F a b (k+n+1) G := by
  rw [High]
  exact ⟨h.start,descend (H := G) (j := 0) e h.diff (by simpa using g)⟩

/-- A graph agreeing through order r agrees through any requested
higher order once the (r+1)-st implicit derivative vanishes on F. -/
theorem propagate {g : K[X]} (e : (derivative F).evalEval a b ≠ 0)
    (z : F.evalEval a b = 0) (h : High F a b (k+1) (X-C g))
    (hg : g.natDegree ≤ k) (d : F ∣ num F X k) :
    High F a b n (X-C g) := by
  have u : High F a b n (num F (X-C g) k) := by
    rw [num_sub,num_C,iterate_derivative_eq_zero (show g.natDegree < k+1 by omega),
        map_zero,mul_zero,sub_zero]
    obtain ⟨Q,Qh⟩ := d
    rw [Qh]
    exact (High.curve z).right Q
  exact (raise_order e h u).weaken (by omega)

end SplitFibers

end

/-! A Taylor identity evaluated at Frobenius.
The last derivative survives after one differentiation. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

variable [Fintype K]

def stepT (K : Type*) [Field K] [Fintype K] : K[X][Y] :=
  C (X ^ Fintype.card K - X)

/-- The Taylor discrepancy at order j+1, with denominator and factorial cleared. -/
def contact (F : K[X][Y]) : ℕ → K[X][Y]
  | 0 => derivative F * (X - X ^ Fintype.card K) + stepT K * num F X 0
  | j+1 => ((j+2 : ℕ) : K[X][Y]) * (derivative F ^ 2 * contact F j) +
      stepT K ^ (j+2) * num F X (j+1)

variable (F : K[X][Y])

lemma step_zero (a b : K) : (stepT K).evalEval a b = 0 := by
  rw [stepT,evalEval_C,eval_sub,eval_pow,eval_X,FiniteField.pow_card,sub_self]

lemma step_diff : along F (stepT K) = -derivative F := by
  rw [stepT,along_C,map_sub,derivative_X_pow,derivative_X]
  simp
  ring

lemma contact_zero (a b : K) (j : ℕ) : (contact F j).evalEval a b = 0 := by
  induction j with
  | zero => simp [contact,step_zero,FiniteField.pow_card]
  | succ j ih => simp [contact,step_zero,ih]

lemma telescope (j : ℕ) :
    derivative F * along F (contact F j) -
      (((2*j+1 : ℕ) : K[X][Y]) * along F (derivative F)) * contact F j =
    stepT K ^ (j+1) * num F X (j+1) := by
  induction j with
  | zero =>
    have hc : (Fintype.card K : K[X][Y]) = 0 := by
      rw [← map_natCast (C : K[X] →+* K[X][Y]),← map_natCast (C : K →+* K[X]),
        FiniteField.cast_card_eq_zero,map_zero,map_zero]
    rw [contact,along_add,along_mul,along_mul,along_sub,along_pow,hc,step_diff]
    simp only [num,along_Y]
    ring
  | succ j ih =>
    have hm : num F X (j+1+1) = derivative F * along F (num F X (j+1)) -
        (((2*(j+1)+1 : ℕ) : K[X][Y]) * along F (derivative F)) * num F X (j+1) := rfl
    rw [contact,hm,along_add,along_mul,along_nat,
        along_mul,along_pow,along_mul,along_pow,step_diff]
    rw [show j+2-1 = j+1 by omega,show j+1+1=j+2 by omega]
    push_cast at ih ⊢
    linear_combination ((j:K[X][Y])+2) * derivative F ^ 2 * ih

theorem contact_high {a b : K} (e : (derivative F).evalEval a b ≠ 0)
    (j : ℕ) : High F a b (j+1+1) (contact F j) := by
  apply High.lift e (contact_zero F a b j)
    (((2*j+1 : ℕ) : K[X][Y]) * along F (derivative F))
  rw [telescope]
  exact (High.pow (step_zero a b)).right _

theorem next_dvd (m : F.Monic) {j : ℕ} (dc : F ∣ contact F j) :
    F ∣ num F X (j+1) := by
  have dd : F ∣ stepT K ^ (j+1) * num F X (j+1) := by
    rw [← telescope]
    apply dvd_sub _ (dvd_mul_of_dvd_right dc _)
    apply dvd_mul_of_dvd_right
    obtain ⟨h,e⟩ := dc
    rw [e,along_mul,along_self,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have nz : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro t
    have eq := congrArg natDegree (sub_eq_zero.mp t)
    simp only [natDegree_pow,natDegree_X,mul_one] at eq
    exact (Fintype.one_lt_card (α := K)).ne' eq
  rw [stepT,← map_pow,← modByMonic_eq_zero_iff_dvd m,← smul_eq_C_mul,smul_modByMonic,
    smul_eq_C_mul] at dd
  rw [← modByMonic_eq_zero_iff_dvd m]
  exact (mul_eq_zero.mp dd).resolve_left (C_ne_zero.mpr (pow_ne_zero _ nz))

end SplitFibers

end

/-! Weight accounting for implicit Taylor interpolation. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

variable {F : K[X][Y]} {r s j : ℕ}

theorem num_fits (f : Fits r (r+s) F) (l : j+1 ≤ r) :
    Fits r ((2*j+1)*s + (r-(j+1))) (num F X j) := by
  have z := f.vertical (b := s) (by omega)
  induction j with
  | zero =>
    rw [num]
    apply (f.tangent (v := r-1) (by simpa [Nat.sub_add_cancel l] using
      (Fits.var (K := K) (r := r))) (by omega)).mono
    simp
  | succ j ih =>
    let u := (2*j+1)*s + (r-(j+2))
    have a : Fits r (u+1) (num F X j) :=
      (ih (by omega)).mono (by unfold u; omega)
    have b := z.mul (f.tangent a (by omega))
    have c := f.tangent (v := s+u) ((z.mul a).mono (by omega)) (by omega)
    have d := c.sub b
    rw [along_mul, add_sub_cancel_right] at d
    rw [num,mul_assoc _ (along F (derivative F))]
    rw [show (2*(j+1)+1)*s + (r-(j+1+1)) = s+(s+u) by unfold u; ring]
    exact b.sub (d.mul_nat _)

variable [Fintype K]

theorem step_fits (r : ℕ) : Fits r (Fintype.card K) (stepT K) := by
  apply Fits.const
  refine (natDegree_sub_le ..).trans (max_le (by simp) ?_)
  rw [natDegree_X]
  exact Fintype.card_pos

theorem contact_fits (f : Fits r (r+s) F) (l : j+1 ≤ r) :
    Fits r (r*Fintype.card K + (2*j+1)*s) (contact F j) := by
  have z := f.vertical (b := s) (by omega)
  have last : ∀ i, i+1 ≤ r → Fits r (r*Fintype.card K + (2*i+1)*s)
      (stepT K ^ (i+1) * num F X i) := by
    intro i hi
    apply (((step_fits (K := K) r).pow _).mul (num_fits f hi)).mono
    have t := Nat.mul_le_mul_left (r-(i+1)) (Fintype.card_pos (α := K))
    rw [Nat.mul_one,Nat.sub_mul] at t
    rw [Nat.mul_comm _ (i+1)]
    have e := Nat.mul_le_mul_right (Fintype.card K) hi
    omega
  induction j with
  | zero =>
    rw [contact]
    apply Fits.add
    · have a : Fits r (r*Fintype.card K) (X - X ^ Fintype.card K : K[X][Y]) :=
        ((Fits.var (r := r)).mono (Nat.le_mul_of_pos_right _ Fintype.card_pos)).sub
          (Fits.var.pow _)
      exact (z.mul a).mono (by simp [add_comm])
    simpa using last 0 l
  | succ j ih =>
    rw [contact]
    refine Fits.add ?_ (last (j+1) l)
    exact (((z.pow 2).mul (ih (by omega))).mul_nat _).mono (le_of_eq (by ring))

end SplitFibers

end
