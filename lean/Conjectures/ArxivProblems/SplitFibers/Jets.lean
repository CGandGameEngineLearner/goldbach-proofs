import Mathlib

/-!
# Contact using a derivation

Measure contact by the values of successive derivatives. Product rules and
cancellation apply on every smooth fiber, also for a reducible curve.
-/

/-! The polynomial tangent derivation for a monic plane curve. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

/-- Partial derivative in the coefficient variable T. -/
def dt (H : K[X][Y]) : K[X][Y] := swap (derivative (swap H))

@[simp] lemma dt_add (G H : K[X][Y]) : dt (G + H) = dt G + dt H := by
  simp [dt]

lemma dt_mul (G H : K[X][Y]) : dt (G * H) = dt G * H + G * dt H := by
  have hs : ∀ Q : K[X][Y], swap (swap Q) = Q := swap.symm_apply_apply
  simp [dt, derivative_mul, hs]

@[simp] lemma dt_C (g : K[X]) : dt (C g) = C (derivative g) := by
  rw [dt, swap_C, derivative_map, ← swap_C]
  exact swap.symm_apply_apply _

@[simp] lemma dt_Y : dt (X : K[X][Y]) = 0 := by
  rw [dt, swap_Y, derivative_C, map_zero]

lemma dt_pow (H : K[X][Y]) (n : ℕ) :
    dt (H ^ n) = n * H ^ (n - 1) * dt H := by
  have hs : swap (swap H) = H := swap.symm_apply_apply _
  simp [dt, derivative_pow, hs]

lemma coeff_dt (H : K[X][Y]) (i : ℕ) :
    (dt H).coeff i = derivative (H.coeff i) := by
  induction H using Polynomial.induction_on' with
  | add G H ih jh => simp [ih,jh]
  | monomial j f =>
    rw [← C_mul_X_pow_eq_monomial,dt_mul,dt_C,dt_pow,dt_Y]
    simp [coeff_C_mul,coeff_X_pow]
    split <;> simp

/-- Tangent vector (F_Y, -F_T), acting on H. -/
def along (F H : K[X][Y]) := derivative F * dt H - dt F * derivative H

variable (F G H : K[X][Y])

@[simp] lemma along_zero : along F 0 = 0 := by simp [along, dt]

@[simp] lemma along_self : along F F = 0 := by simp [along, mul_comm]

@[simp] lemma along_sub : along F (G - H) = along F G - along F H := by
  simp only [along,dt,map_sub]
  ring

@[simp] lemma along_add : along F (G + H) = along F G + along F H := by
  simp only [along,dt_add,map_add]
  ring

lemma along_mul : along F (G * H) = along F G * H + G * along F H := by
  rw [along,dt_mul,derivative_mul]
  unfold along
  ring

@[simp] lemma along_C (g : K[X]) :
    along F (C g) = derivative F * C (derivative g) := by
  simp [along]

@[simp] lemma along_Y : along F X = -dt F := by simp [along]

@[simp] lemma along_nat (j : ℕ) : along F j = 0 := by
  rw [← map_natCast (C : K[X] →+* K[X][Y]), along_C]
  simp

lemma along_pow (n : ℕ) :
    along F (G ^ n) = n * G ^ (n - 1) * along F G := by
  rw [along,dt_pow,derivative_pow, map_natCast, along]
  ring

end SplitFibers

end

/-! Finite tangency orders with a fixed vector field.
No power series or passage to a curve's function field is needed. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

/-- All tangent derivatives of order strictly less than n vanish. -/
def High (F : K[X][Y]) (a b : K) : ℕ → K[X][Y] → Prop
  | 0, _ => True
  | n+1, H => H.evalEval a b = 0 ∧ High F a b n (along F H)

namespace High

variable {F G H : K[X][Y]} {n : ℕ} {a b : K}

theorem trivial (H : K[X][Y]) : High F a b 0 H := by rw [High]; trivial

theorem start (h : High F a b (n+1) H) : H.evalEval a b = 0 := by
  rw [High] at h
  exact h.1

theorem diff (h : High F a b (n+1) H) : High F a b n (along F H) := by
  rw [High] at h
  exact h.2

theorem drop (h : High F a b (n+1) H) : High F a b n H := by
  induction n generalizing H with
  | zero => exact trivial H
  | succ n ih => rw [High]; exact ⟨h.start, ih h.diff⟩

theorem weaken {m : ℕ} (h : High F a b m H) (l : n ≤ m) : High F a b n H := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih h.drop

theorem zero : High F a b n 0 := by
  induction n with
  | zero => exact trivial _
  | succ n ih => rw [High,evalEval_zero,along_zero]; exact ⟨rfl, ih⟩

theorem curve (h : F.evalEval a b = 0) : High F a b n F := by
  cases n with
  | zero => exact trivial _
  | succ n => rw [High,along_self]; exact ⟨h,zero⟩

theorem sub (h : High F a b n G) (k : High F a b n H) : High F a b n (G-H) := by
  induction n generalizing G H with
  | zero => exact trivial _
  | succ n ih =>
    rw [High,evalEval_sub,h.start,k.start,sub_zero,along_sub]
    exact ⟨rfl, ih h.diff k.diff⟩

theorem add (h : High F a b n G) (k : High F a b n H) : High F a b n (G+H) := by
  induction n generalizing G H with
  | zero => exact trivial _
  | succ n ih =>
    rw [High,evalEval_add,h.start,k.start,add_zero,along_add]
    exact ⟨rfl, ih h.diff k.diff⟩

theorem right (h : High F a b n H) (G : K[X][Y]) : High F a b n (H*G) := by
  induction n generalizing G H with
  | zero => exact trivial _
  | succ n ih =>
    rw [High,evalEval_mul,h.start,zero_mul,along_mul]
    exact ⟨rfl, (ih h.diff _).add (ih h.drop _)⟩

theorem left (h : High F a b n H) (G : K[X][Y]) : High F a b n (G*H) := by
  rw [mul_comm]
  exact h.right _

theorem cancel (h : High F a b n (G*H)) (e : G.evalEval a b ≠ 0) :
    High F a b n H := by
  induction n generalizing H with
  | zero => exact trivial _
  | succ n ih =>
    have t := h.start
    rw [evalEval_mul] at t
    rw [High]
    refine ⟨(mul_eq_zero.mp t).resolve_left e, ih ?_⟩
    have hh := h.diff
    rw [along_mul] at hh
    simpa using hh.sub ((ih h.drop).left (along F G))

theorem factor (h : High F a b n H) (e : G.evalEval a b = 0) :
    High F a b (n+1) (G*H) := by
  induction n generalizing H with
  | zero => rw [High,evalEval_mul,e,zero_mul]; exact ⟨rfl,trivial _⟩
  | succ n ih =>
    rw [High,evalEval_mul,e,zero_mul,along_mul]
    exact ⟨rfl,(h.left _).add (ih h.diff)⟩

theorem pow (e : G.evalEval a b = 0) : High F a b n (G ^ n) := by
  induction n with
  | zero => exact trivial _
  | succ n ih => rw [pow_succ']; exact ih.factor e

theorem lift (e : G.evalEval a b ≠ 0) (z : H.evalEval a b = 0) (J : K[X][Y])
    (h : High F a b n (G * along F H - J * H)) :
    High F a b (n+1) H := by
  induction n with
  | zero => rw [High]; exact ⟨z,trivial _⟩
  | succ n ih =>
    rw [High]
    exact ⟨z, cancel (G := G) (by simpa using h.add ((ih h.drop).left J)) e⟩

end High

end SplitFibers

end

/-! Local parameters and polynomial jets at a vertical simple root. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

namespace High

variable {F G H : K[X][Y]} {a b : K} {n : ℕ}

theorem adjust (h : High F a b n G) (k : High F a b n H)
    (l : ¬High F a b (n+1) H) :
    ∃ c : K, High F a b (n+1) (G - C (C c) * H) := by
  induction n generalizing G H with
  | zero =>
    have he : H.evalEval a b ≠ 0 := fun e => l (by rw [High]; exact ⟨e,trivial _⟩)
    refine ⟨G.evalEval a b / H.evalEval a b, ?_⟩
    rw [High,evalEval_sub,evalEval_mul,evalEval_C,eval_C,div_mul_cancel₀ _ he,sub_self]
    exact ⟨rfl,trivial _⟩
  | succ n ih =>
    have em : ¬High F a b (n+1) (along F H) :=
      fun t => l (by rw [High]; exact ⟨k.start,t⟩)
    obtain ⟨c,hc⟩ := ih h.diff k.diff em
    refine ⟨c, ?_⟩
    rw [High,evalEval_sub,h.start,evalEval_mul,k.start,mul_zero,sub_zero,along_sub,along_mul]
    exact ⟨rfl, by simpa using hc⟩

theorem extract (e : (along F G).evalEval a b ≠ 0) (z : G.evalEval a b = 0)
    (h : High F a b (n+1) (G ^ n * H)) (hn : n < ringChar K) :
    H.evalEval a b = 0 := by
  induction n generalizing H with
  | zero => simpa using h.start
  | succ n ih =>
    have hc : ((n+1 : ℕ) : K) ≠ 0 :=
      fun c => hn.not_ge (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K (ringChar K) _).mp c))
    have ha := h.diff.sub ((pow (F := F) (n := n+1) z).right (along F H))
    rw [along_mul,add_sub_cancel_right,along_pow,Nat.succ_sub_one] at ha
    have hel : High F a b (n+1)
        (G ^ n * (((n+1 : ℕ) : K[X][Y]) * along F G * H)) := by
      convert ha using 1
      ring
    have hv := ih hel (by omega)
    rw [evalEval_mul,evalEval_mul,evalEval_natCast] at hv
    exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hc e)

theorem parameter (e : (derivative F).evalEval a b ≠ 0)
    (h : High F a b (n+1) (C ((X-C a)^n) * H)) (hn : n < ringChar K) :
    H.evalEval a b = 0 := by
  rw [map_pow] at h
  exact extract (by simpa using e) (by rw [evalEval_C]; simp) h hn

theorem graph (e : (derivative F).evalEval a b ≠ 0) (hn : n < ringChar K) :
    ∃ g : K[X], g.natDegree ≤ n ∧ High F a b (n+1) (X-C g) := by
  induction n with
  | zero =>
    refine ⟨C b, by simp, ?_⟩
    rw [High]; exact ⟨by simp,trivial _⟩
  | succ n ih =>
    obtain ⟨g,gd,gh⟩ := ih (by omega)
    let P := (X - C a) ^ (n+1)
    have j : High F a b (n+1) (C P) := by
      unfold P
      rw [map_pow]
      exact pow (by rw [evalEval_C]; simp)
    have k : ¬ High F a b (n+1+1) (C P) := by
      intro v
      have t : High F a b (n+1+1) (C P * 1) := by simpa using v
      simpa using parameter e t hn
    obtain ⟨c,hc⟩ := adjust gh j k
    refine ⟨g + C c * P, (natDegree_add_le ..).trans (max_le (by omega) ?_), ?_⟩
    · exact (natDegree_C_mul_le ..).trans (by simp [P,natDegree_pow])
    rw [map_add,map_mul,← sub_sub]
    exact hc

end High

end SplitFibers

end
