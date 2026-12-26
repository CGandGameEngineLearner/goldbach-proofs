import Mathlib

/-! Finite-difference degree bounds for the permutation lemma. -/

namespace WAM.Perm

abbrev K := ZMod 3

variable {E : Type} [AddCommGroup E]

/-- Degree at most d, measured by iterated finite differences. -/
def Deg : ℕ → (E → K) → Prop
  | 0, P => ∀ x y, P x = P y
  | d + 1, P => ∀ u v, Deg d (fun x => P (x + u) - P (x + v))

variable {P Q : E → K} {d e : ℕ}

lemma Deg.diff (h : Deg (d + 1) P) (u v : E) :
    Deg d (fun x => P (x + u) - P (x + v)) := h u v

lemma Deg.const (d : ℕ) (c : K) : Deg d (fun _ : E => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ _ => ih _

lemma Deg.sub (h : Deg d P) (k : Deg d Q) : Deg d (fun x => P x - Q x) := by
  induction d generalizing P Q with
  | zero => exact fun x y => congrArg₂ (· - ·) (h x y) (k x y)
  | succ d ih =>
    intro u v
    convert ih (h u v) (k u v) using 1
    ext x
    ring

lemma Deg.plus (h : Deg d P) (k : Deg d Q) : Deg d (fun x => P x + Q x) := by
  induction d generalizing P Q with
  | zero => exact fun x y => congrArg₂ (· + ·) (h x y) (k x y)
  | succ d ih =>
    intro u v
    convert ih (h u v) (k u v) using 1
    ext x
    ring

lemma Deg.shift (h : Deg d P) (b : E) : Deg d (fun x => P (x + b)) := by
  induction d generalizing P with
  | zero => exact fun x y => h _ _
  | succ d ih =>
    intro u v
    convert ih (h u v) using 1
    ext x
    change P (x + u + b) - P (x + v + b) = P (x + b + u) - P (x + b + v)
    rw [show x + u + b = x + b + u by abel, show x + v + b = x + b + v by abel]

lemma Deg.const_mul (h : Deg d P) (c : K) : Deg d (fun x => c * P x) := by
  induction d generalizing P with
  | zero => exact fun x y => congrArg (c * ·) (h x y)
  | succ d ih =>
    intro u v
    convert ih (h u v) using 1
    ext x
    ring

lemma Deg.mul (h : Deg d P) (k : Deg e Q) : Deg (d+e) (fun x => P x * Q x) := by
  induction d generalizing e P Q with
  | zero =>
    have hh : P = fun _ => P 0 := funext fun x => h x 0
    rw [hh, zero_add]
    exact k.const_mul _
  | succ d ih =>
    induction e generalizing P Q with
    | zero =>
      have hh : (fun x => P x * Q x) = fun x => Q 0 * P x :=
        funext fun x => by simp only [k x 0, mul_comm]
      rw [hh]
      exact h.const_mul _
    | succ e jh =>
      intro u v
      have hleft := jh (h.shift u) (k.diff u v)
      have hright := ih (h.diff u v) (k.shift v)
      rw [show d + (e + 1) = d.succ + e by omega] at hright
      convert hleft.plus hright using 1
      ext x
      ring

lemma Deg.prod {ι : Type} (s : Finset ι) (f : ι → E → K)
    (hf : ∀ i ∈ s, Deg d (f i)) : Deg (d * s.card) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Deg.const _ _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, show d * (s.card + 1) = d + d*s.card by ring]
    simp only [Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (by simp [hj]))

lemma Deg.affine [Module K E] (L : E →ₗ[K] K) (c : K) : Deg 1 (fun x => c + L x) := by
  intro u v x y
  simp only [map_add]
  ring

end WAM.Perm
