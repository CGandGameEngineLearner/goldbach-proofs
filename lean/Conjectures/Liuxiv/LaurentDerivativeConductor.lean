/-!
# Laurent derivatives and residue conductors in characteristic two

Jihao Liu, liuxiv:2612.0205v1, p. 62, A common Whittaker datum.
A Laurent expansion is used only through its integer-indexed coefficients
and a lower bound. The twisting character is evaluated on a finite window
of the product, at exponent -1. No ramification assumption is imposed.
-/

namespace Liuxiv.LaurentDerivativeConductor

universe u v

variable {K : Type u} [Zero K]

def Lower (a : Int → K) (d : Int) : Prop := ∀ i, i < d → a i = 0

def OrderAt (a : Int → K) (d : Int) : Prop := Lower a d ∧ a d ≠ 0

theorem order_unique {a : Int → K} {d e : Int}
    (hd : OrderAt a d) (he : OrderAt a e) : d = e := by
  have h₁ : ¬ d < e := fun h => hd.2 (he.1 d h)
  have h₂ : ¬ e < d := fun h => he.2 (hd.1 e h)
  omega

theorem order_exists {a : Int → K} {lo : Int}
    (hl : Lower a lo) (hne : ∃ i, a i ≠ 0) : ∃ d, OrderAt a d := by
  have aux (n : Nat) : ∀ i : Int, i - lo ≤ (n : Int) → a i ≠ 0 → ∃ d, OrderAt a d := by
    induction n with
    | zero =>
      intro i hi ha
      exact ⟨i, fun j hj => hl j (by omega), ha⟩
    | succ n ih =>
      intro i hi ha
      by_cases h : ∃ j, j < i ∧ a j ≠ 0
      · obtain ⟨j, hj, hj'⟩ := h
        exact ih j (by omega) hj'
      · refine ⟨i, ?_, ha⟩
        intro j hj
        exact Classical.byContradiction fun hz => h ⟨j, hj, hz⟩
  obtain ⟨i, hi⟩ := hne
  exact aux (i - lo).toNat i (by omega) hi

section Differential

variable [Add K] [SMul Int K]

/-- The small fragment of the usual additive laws needed for integer
coefficients. In an additive group the last field says it has exponent two. -/
structure TwoLaws (K : Type u) [Zero K] [Add K] [SMul Int K] : Prop where
  zero_add : ∀ x : K, 0 + x = x
  one_smul : ∀ x : K, (1 : Int) • x = x
  scalar_sum : ∀ (i j : Int) (x : K), (i+j) • x = i • x + j • x
  double : ∀ x : K, x + x = 0

def deriv (a : Int → K) (i : Int) : K := (i+1) • a (i+1)

def primitive (b : Int → K) (i : Int) : K :=
  if i % 2 = 1 then b (i-1) else 0

omit [Add K] [SMul Int K] in
theorem primitive_lower {b : Int → K} {lo : Int} (hb : Lower b lo) :
    Lower (primitive b) (lo+1) := by
  intro i hi
  unfold primitive
  split
  · exact hb _ (by omega)
  · rfl

variable (h : TwoLaws K)
include h

theorem deriv_even (a : Int → K) (j : Int) : deriv a (2*j) = a (2*j+1) := by
  unfold deriv
  rw [h.scalar_sum, h.one_smul, show 2*j = j+j by omega, h.scalar_sum, h.double, h.zero_add]

theorem deriv_odd (a : Int → K) (j : Int) : deriv a (2*j+1) = 0 := by
  unfold deriv
  rw [show 2*j+1+1 = (j+1)+(j+1) by omega, h.scalar_sum, h.double]

theorem deriv_lower {a : Int → K} {lo : Int} (ha : Lower a lo) :
    Lower (deriv a) (lo-1) := by
  intro i hi
  by_cases hp : i % 2 = 0
  · have e : i = 2*(i/2) := by omega
    rw [e, deriv_even h]
    exact ha _ (by omega)
  · rw [show i = 2*(i/2)+1 by omega, deriv_odd h]

theorem deriv_zero_iff (a : Int → K) :
    (∀ i, deriv a i = 0) ↔ ∀ j, a (2*j+1) = 0 := by
  constructor
  · intro hz j
    rw [← deriv_even h a, hz]
  · intro hz i
    by_cases hp : i % 2 = 0
    · rw [show i = 2*(i/2) by omega, deriv_even h, hz]
    · rw [show i = 2*(i/2)+1 by omega, deriv_odd h]

theorem primitive_iff (b : Int → K) :
    deriv (primitive b) = b ↔ ∀ j, b (2*j+1) = 0 := by
  constructor
  · intro he j
    rw [← he, deriv_odd h]
  · intro hz
    funext i
    by_cases hp : i % 2 = 0
    · rw [show i = 2*(i/2) by omega, deriv_even h]
      unfold primitive
      rw [ite_eq_left (by omega), show 2*(i/2)+1-1 = 2*(i/2) by omega]
    · rw [show i = 2*(i/2)+1 by omega, deriv_odd h, hz]

theorem exact_iff {b : Int → K} {lo : Int} (hb : Lower b lo) :
    (∃ a, Lower a (lo+1) ∧ deriv a = b) ↔ ∀ j, b (2*j+1) = 0 := by
  constructor
  · rintro ⟨a, _, rfl⟩
    exact deriv_odd h a
  · exact fun hz => ⟨primitive b, primitive_lower hb, (primitive_iff h b).mpr hz⟩

theorem order_deriv_iff (a : Int → K) (j : Int) :
    OrderAt (deriv a) (2*j) ↔
      (∀ t, t < j → a (2*t+1) = 0) ∧ a (2*j+1) ≠ 0 := by
  unfold OrderAt
  rw [deriv_even h]
  constructor
  · rintro ⟨hl, hn⟩
    refine ⟨?_, hn⟩
    intro t ht
    rw [← deriv_even h a]
    exact hl _ (by omega)
  · rintro ⟨hz, hn⟩
    refine ⟨?_, hn⟩
    intro i hi
    by_cases hp : i % 2 = 0
    · rw [show i = 2*(i/2) by omega, deriv_even h]
      exact hz _ (by omega)
    · rw [show i = 2*(i/2)+1 by omega, deriv_odd h]

theorem even_order {a : Int → K} {lo : Int} (ha : Lower a lo)
    (hne : ∃ i, deriv a i ≠ 0) : ∃ j, OrderAt (deriv a) (2*j) := by
  obtain ⟨d, hd⟩ := order_exists (deriv_lower h ha) hne
  refine ⟨d/2, ?_⟩
  by_cases hp : d % 2 = 0
  · rwa [show 2*(d/2) = d by omega]
  · exact False.elim (hd.2 (by rw [show d = 2*(d/2)+1 by omega, deriv_odd h]))

end Differential

section Residues

variable {T : Type v} [OfNat T 1] [Mul T]

/-- For the residue-field character χ and coefficient multiplication, use
b x y = χ (x*y). Only separation in the first argument is needed. -/
structure Separates (b : K → K → T) : Prop where
  left_zero : ∀ y, b 0 y = 1
  right_zero : ∀ x, b x 0 = 1
  detects : ∀ x, x ≠ 0 → ∃ y, b x y ≠ 1
  one_mul : ∀ z : T, 1 * z = z
  mul_one : ∀ z : T, z * 1 = z

/-- Product of the characters of the terms of degree -1 over [m,m+l). -/
def residue (b : K → K → T) (w g : Int → K) (m : Int) : Nat → T
  | 0 => 1
  | l+1 => residue b w g m l * b (w (m+l)) (g (-1-(m+l)))

/-- Every test supported in degrees ≥ n gives the trivial character
on every window covering all possibly contributing terms. -/
def trivialFrom (b : K → K → T) (w : Int → K) (n : Int) : Prop :=
  ∀ g : Int → K, Lower g n → ∀ m : Int, Lower w m →
    ∀ l : Nat, -n ≤ m + l → residue b w g m l = 1

variable {b : K → K → T} (hb : Separates b)
include hb

theorem extend_window {w g : Int → K} {n : Int} (hg : Lower g n)
    (m : Int) (l : Nat) (ht : -n ≤ m+l) (r : Nat) :
    residue b w g m (l+r) = residue b w g m l := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, residue, ih, hg _ (by omega), hb.right_zero, hb.mul_one]

theorem prepend_zero {w : Int → K} (g : Int → K) (m : Int) (hz : w m = 0)
    (l : Nat) : residue b w g m (l+1) = residue b w g (m+1) l := by
  induction l with
  | zero => simp [residue, hz, hb.left_zero, hb.one_mul]
  | succ l ih =>
    rw [residue, ih, residue]
    rw [show m + ((l+1 : Nat) : Int) = m+1+l by omega]

theorem trim_left {w : Int → K} (g : Int → K) (m : Int) (l r : Nat)
    (hw : Lower w (m+r)) :
    residue b w g m (l+r) = residue b w g (m+r) l := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, prepend_zero hb g m (hw _ (by omega))]
    rw [show m + ((r+1 : Nat) : Int) = m+1+r by omega] at hw ⊢
    exact ih _ hw

/-- Two different valid coefficient cutoffs produce the same value. -/
theorem window_independent {w g : Int → K} {m m' n n' : Int} {l l' : Nat}
    (hw : Lower w m) (hw' : Lower w m') (hg : Lower g n) (hg' : Lower g n')
    (ht : -n ≤ m+l) (ht' : -n' ≤ m'+l') :
    residue b w g m l = residue b w g m' l' := by
  let a := min m m'
  let z := max (m+l) (m'+l')
  have eq (i j : Int) (k : Nat) (hi : Lower w i) (hj : Lower g j)
      (hle : a ≤ i) (hkj : -j ≤ i+k) (hk : i+k ≤ z) :
      residue b w g i k = residue b w g a (z-a).toNat := by
    let r := (z-(i+k)).toNat
    let t := (i-a).toNat
    have he : a+t = i := by unfold t; omega
    have hz : (z-a).toNat = k+r+t := by unfold r t; omega
    rw [hz, trim_left hb g a (k+r) t (by rw [he]; exact hi), he]
    exact (extend_window hb hj i k hkj r).symm
  exact (eq m n l hw hg (by unfold a; omega) ht (by unfold z; omega)).trans
    (eq m' n' l' hw' hg' (by unfold a; omega) ht' (by unfold z; omega)).symm

theorem residue_above {w g : Int → K} {d n : Int} (hw : Lower w d)
    (hg : Lower g n) (h : -d ≤ n) (m : Int) (l : Nat) :
    residue b w g m l = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [residue, ih, hb.one_mul]
    by_cases hlt : m + (l : Int) < d
    · rw [hw _ hlt, hb.left_zero]
    · rw [hg _ (by omega), hb.right_zero]

def spike (i : Int) (x : K) : Int → K := fun j => if j = i then x else 0

theorem residue_spike (w : Int → K) (d : Int) (y : K) (l : Nat) :
    residue b w (spike (-1-d) y) d (l+1) = b (w d) y := by
  induction l with
  | zero => simp [residue, spike, hb.one_mul]
  | succ l ih =>
    rw [residue, ih]
    have he : -1 - (d + ((l+1 : Nat) : Int)) ≠ -1-d := by omega
    rw [spike, ite_eq_right he, hb.right_zero, hb.mul_one]

theorem conductor_iff {w : Int → K} {d : Int} (hd : OrderAt w d) (n : Int) :
    trivialFrom b w n ↔ -d ≤ n := by
  constructor
  · intro ht
    apply Classical.byContradiction
    intro hn
    obtain ⟨y, hy⟩ := hb.detects _ hd.2
    have hl : Lower (spike (-1-d) y) n := by
      intro i hi
      exact ite_eq_right (by omega : i ≠ -1-d)
    have eq := ht _ hl d hd.1 ((-n-d).toNat+1) (by omega)
    rw [residue_spike hb] at eq
    exact hy eq
  · intro h g hg m _ l _
    exact residue_above hb hd.1 hg h m l

omit hb in
def shift (w : Int → K) (e : Int) (i : Int) : K := w (i-e)

omit hb in
theorem order_shift {w : Int → K} {d : Int} (hd : OrderAt w d) (e : Int) :
    OrderAt (shift w e) (d+e) := by
  constructor
  · intro i hi
    exact hd.1 _ (by omega : i-e < d)
  · simpa [shift] using hd.2

theorem normalized_iff {w : Int → K} {d : Int} (hd : OrderAt w d) (e : Int) :
    (trivialFrom b (shift w e) 0 ∧ ¬ trivialFrom b (shift w e) (-1)) ↔ e = -d := by
  rw [conductor_iff hb (order_shift hd e), conductor_iff hb (order_shift hd e)]
  omega

theorem derivative_conductor [Add K] [SMul Int K] (h : TwoLaws K)
    {a : Int → K} {lo : Int} (ha : Lower a lo) (hn : ∃ i, deriv a i ≠ 0) :
    ∃ j : Int, OrderAt (deriv a) (2*j) ∧
      (∀ n, trivialFrom b (deriv a) n ↔ -(2*j) ≤ n) ∧
      (∀ t : Int, (trivialFrom b (shift (deriv a) (2*t)) 0 ∧
        ¬ trivialFrom b (shift (deriv a) (2*t)) (-1)) ↔ t = -j) := by
  obtain ⟨j, hj⟩ := even_order h ha hn
  refine ⟨j, hj, conductor_iff hb hj, ?_⟩
  intro t
  rw [normalized_iff hb hj]
  omega

end Residues

end Liuxiv.LaurentDerivativeConductor
