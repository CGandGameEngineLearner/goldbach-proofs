
import Mathlib.GroupTheory.Coxeter.Inversion

/-! Parity of crossings of one fixed wall. We lift the Coxeter presentation
to walks with one extra bit. On a braid polygon the second half repeats
the wall labels of the first half, even for a non-faithful dihedral image. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Walls
open Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

def tally (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => tally f n ^^ f n

lemma tally_period {f : ℕ → Bool} {m : ℕ} (h : ∀ n, f (m + n) = f n) (n : ℕ) :
    tally f (m + n) = (tally f m ^^ tally f n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [← Nat.add_assoc, tally, ih, tally, h, Bool.xor_assoc]

def edge (t : W) (i : B) : Function.End (W × Bool) :=
  fun z => (z.1 * C.simple i, z.2 ^^ decide (z.1 * C.simple i = t * z.1))

lemma reflect_pow (a b : W) (ha : a⁻¹ = a) (hb : b⁻¹ = b) (k : ℕ) :
    (b * a) ^ k * b = b * ((b * a) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (b * a) * ((b * a) ^ k * b) := by rw [pow_succ', mul_assoc]
      _ = _ := by rw [ih, pow_succ, mul_inv_rev, mul_inv_rev, ha, hb]; simp only [mul_assoc]

lemma polygon (t x : W) (i j : B) (d : Bool) (k : ℕ) :
    ((edge C t i * edge C t j) ^ k) (x,d) =
      (x * (C.simple j * C.simple i) ^ k,
       d ^^ tally (fun n => decide
         (x * (C.simple j * C.simple i) ^ n * C.simple j = t * x)) (k+k)) := by
  let a := C.simple i
  let b := C.simple j
  let p := b * a
  let f := fun n : ℕ => decide (x * p ^ n * b = t * x)
  induction k with
  | zero => change (x,d) = (x * p ^ 0, d ^^ false); simp
  | succ k ih =>
    rw [pow_succ']
    change edge C t i (edge C t j (((edge C t i * edge C t j) ^ k) (x,d))) = _
    rw [ih]
    have hb : p ^ k * b * (p ^ k)⁻¹ = p ^ (k+k) * b := by
      rw [pow_add, mul_assoc (p ^ k) (p ^ k), mul_assoc, ← reflect_pow a b (C.inv_simple i) (C.inv_simple j)]
    have he : (x * p ^ k * b = t * (x * p ^ k)) ↔ x * p ^ (k+k) * b = t * x := by
      rw [← mul_left_inj (p ^ k)⁻¹]
      simp only [← mul_assoc]
      simp only [mul_assoc, mul_inv_cancel, mul_one, hb]
    have he' : (x * p ^ k * b * a = t * (x * p ^ k * b)) ↔
        x * p ^ (k+k+1) * b = t * x := by
      rw [← mul_left_inj (p ^ k * b)⁻¹, mul_assoc x (p ^ k) b, mul_assoc t, mul_assoc x (p ^ k * b) (p ^ k * b)⁻¹,
        mul_inv_cancel, mul_one, mul_inv_rev, show b⁻¹ = b from C.inv_simple j, pow_succ', pow_add]
      have e : b * (p ^ k)⁻¹ = p ^ k * b :=
        (reflect_pow a b (C.inv_simple i) (C.inv_simple j) k).symm
      simp only [mul_assoc, e]
      rw [← mul_assoc b a, ← mul_assoc (p ^ k) (b*a), ← pow_succ,
        pow_succ']
      simp only [mul_assoc]
    change (x * p ^ k * b * a, (d ^^ tally f (k+k)) ^^
      decide (x * p ^ k * b = t * (x * p ^ k)) ^^
      decide (x * p ^ k * b * a = t * (x * p ^ k * b))) =
      (x * p ^ (k+1), d ^^ tally f (k+1+(k+1)))
    rw [he, he', show k+1+(k+1) = k+k+1+1 by omega, tally, tally]
    simp only [f, Bool.xor_assoc, pow_succ, p, mul_assoc]

lemma liftable (t : W) : M.IsLiftable (edge C t) := by
  intro i j
  funext ⟨x,d⟩
  let p := C.simple j * C.simple i
  let f := fun n : ℕ => decide (x * p ^ n * C.simple j = t * x)
  have hp : p ^ M i j = 1 := C.simple_mul_simple_pow' i j
  have h : ∀ n, f (M i j + n) = f n := by intro n; simp [f, pow_add, hp]
  rw [polygon]
  change (x * p ^ M i j, d ^^ tally f (M i j + M i j)) = (x,d)
  simp [tally_period h, hp]

def side (t x : W) : Bool := (C.lift ⟨_, liftable C t⟩ x⁻¹ (1,false)).2

@[simp] lemma side_one (t : W) : side C t 1 = false := by
  rw [side, inv_one, map_one]; rfl

lemma walk (t x : W) (i : B) :
    side C t (x * C.simple i) = (side C t x ^^ decide (x * C.simple i = t * x)) := by
  have h : (C.lift ⟨_, liftable C t⟩ x⁻¹ (1,false)).1 = x := by
    induction x using C.simple_induction_right with
    | one => rw [inv_one, map_one]; rfl
    | mul_simple_right y j ih =>
      rw [mul_inv_rev, C.inv_simple, map_mul, C.lift_apply_simple]
      exact congrArg (· * C.simple j) ih
  unfold side
  rw [mul_inv_rev, C.inv_simple, map_mul, C.lift_apply_simple]
  change (_ ^^ decide (((C.lift ⟨_, liftable C t⟩ x⁻¹ (1,false)).1) * C.simple i =
    t * (C.lift ⟨_, liftable C t⟩ x⁻¹ (1,false)).1)) = _
  rw [h]

theorem shorter {t x : W} (h : side C t x = true) : C.length (t * x) < C.length x := by
  induction x using (measure C.length).wf.induction with
  | h x ih =>
    obtain ⟨i, hi⟩ := C.exists_rightDescent_of_ne_one (w := x) (by
      intro hx; simp [hx] at h)
    let y := x * C.simple i
    have hy : y * C.simple i = x := C.simple_mul_simple_cancel_right i
    have hl : C.length y < C.length x := hi
    by_cases e : y * C.simple i = t * y
    · have et : t * x = y := by
        calc
          _ = t * (y * C.simple i) := by rw [hy]
          _ = y := by rw [← mul_assoc, ← e, C.simple_mul_simple_cancel_right]
      rw [et]
      exact hl
    have hh := walk C t y i
    simp [e] at hh
    rw [hy, h] at hh
    have ha := ih y hl hh.symm
    have hb := C.length_mul_simple (t*y) i
    rw [mul_assoc, hy] at hb
    omega

lemma cocycle (t a x : W) :
    side C t (a * x) = (side C t a ^^ side C (a⁻¹ * t * a) x) := by
  induction x using C.simple_induction_right with
  | one => simp
  | mul_simple_right y i ih =>
    have e : (a * y * C.simple i = t * (a * y)) ↔
        y * C.simple i = a⁻¹ * t * a * y := by
      conv_rhs => rw [← mul_right_inj a]
      simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc, walk, ih, e, walk, Bool.xor_assoc]

lemma across {t : W} (ht : C.IsReflection t) (x : W) :
    side C t (t * x) = !side C t x := by
  have h : t⁻¹ * t * t = t := by simp
  have h₁ : side C t t = true := by
    obtain ⟨y,i,e⟩ := ht
    have hy : y * C.simple i = t * y := by rw [e, inv_mul_cancel_right]
    have h₂ := walk C t y i
    rw [hy, cocycle, h] at h₂
    simp only [decide_true] at h₂
    revert h₂; cases side C t y <;> cases side C t t <;> decide
  rw [cocycle, h, h₁, Bool.true_xor]

theorem criterion {t : W} (ht : C.IsReflection t) (x : W) :
    side C t x = true ↔ C.length (t*x) < C.length x := by
  refine ⟨shorter C, fun h => ?_⟩
  by_contra! hn
  have hc := shorter C (t := t) (x := t*x) (by simp [across C ht, hn])
  rw [← mul_assoc, ht.mul_self, one_mul] at hc
  omega

theorem exchange (i j : B) (x : W) (h : C.simple i * x ≠ x * C.simple j) :
    C.length (C.simple i * (x * C.simple j)) < C.length (x * C.simple j) ↔
      C.length (C.simple i * x) < C.length x := by
  simp only [← criterion C (C.isReflection_simple i), walk, h.symm, decide_false, Bool.xor_false]

theorem reverse_length {z : W} (hz : ∀ x, C.length x ≤ C.length z) (x : W) :
    C.length (x * z) + C.length x = C.length z := by
  induction x using C.simple_induction_left with
  | one => simp
  | mul_simple_left y i ih =>
    have ht := (C.isReflection_simple i).conj y⁻¹
    rw [inv_inv] at ht
    have h := (criterion C ht z).mpr (lt_of_le_of_ne (hz _) (ht.length_mul_right_ne z))
    have flip : C.length (C.simple i * (y*z)) < C.length (y*z) ↔
        ¬ C.length (C.simple i*y) < C.length y := by
      rw [← criterion C (C.isReflection_simple i), cocycle, h,
        ← criterion C (C.isReflection_simple i)]
      cases side C (C.simple i) y <;> decide
    rw [mul_assoc]
    have := C.length_simple_mul (y*z) i
    have := C.length_simple_mul y i
    omega

end Walls
end LFInfra.AubertZelevinsky
