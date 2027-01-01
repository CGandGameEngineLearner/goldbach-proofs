import Mathlib

/-! Local control of the odd track of Angelini's variant semi-Fibonacci
sequence. The bounds are propagated on initial segments, with no enumeration
of values. The jump relation keeps the strict comparison at a tie. -/
namespace Angelini

def Jump (u x v : ℕ) : Prop :=
  (u ≤ x ∧ v = u + x) ∨ (x < u ∧ v + x = u)

namespace Jump

variable {u x v : ℕ}

theorem cap (h : Jump u x v) : v ≤ max u (2*x) := by unfold Jump at h; omega
theorem span (h : Jump u x v) : u ≤ v + x := by unfold Jump at h; omega
theorem lift (h : Jump u x v) (e : u ≤ x) : v = u+x := by unfold Jump at h; omega
theorem drop (h : Jump u x v) (e : x < u) : v+x = u := by unfold Jump at h; omega
theorem back (h : Jump u x v) (hu : 0 < u) (e : v ≤ x) : u = v+x := by
  unfold Jump at h
  omega
theorem far (h : Jump u x v) (e : 2*x < v) : u = v+x := by unfold Jump at h; omega

end Jump

structure Folds (a : ℕ → ℕ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  dbl : ∀ i, a (2*i) = a i
  odd : ∀ i, 0 < i → Jump (a (2*i-1)) (a i) (a (2*i+1))

def cap (a : ℕ → ℕ) (n b : ℕ) : Prop :=
  ∀ i < n, a i ≤ b

def peak (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  max 1 ((Finset.range n).sup a)

variable {a : ℕ → ℕ} {n m b : ℕ}

theorem peak_pos : 0 < peak a n := by unfold peak; omega

theorem peak_bound (h : 0 < b) : peak a n ≤ b ↔ cap a n b := by
  simp [peak, max_le_iff, Finset.sup_le_iff, cap, show 1 ≤ b by omega]

theorem cap_peak (a : ℕ → ℕ) (n : ℕ) : cap a n (peak a n) :=
  (peak_bound peak_pos).mp le_rfl

theorem peak_mono (h : n ≤ m) : peak a n ≤ peak a m := by
  exact (peak_bound peak_pos).mpr (fun i hi => cap_peak a m i (by omega))

/-- At a step of size x either the new value is at most twice x,
or the old bound decreases by x. -/
def budget (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => max (2*a (i+1)) (budget a i - a (i+1))

namespace Folds

variable (f : Folds a)
include f

theorem positive (i : ℕ) (hi : 0 < i) : 0 < a i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [show i = 2*j by omega, f.dbl]
      exact ih j (by omega) (by omega)
    · by_cases e : j = 0
      · rw [show i = 1 by omega, f.one]; decide
      have hy := ih j (by omega) (by omega)
      have r := f.odd j (by omega)
      rw [hj]
      unfold Jump at r
      omega

theorem pulse {i j k : ℕ} (h : i+1 = 2*j) (g : k = i+2) :
    Jump (a i) (a j) (a k) := by
  rw [show i = 2*j-1 by omega, show k = 2*j+1 by omega]
  exact f.odd j (by omega)

omit f in
theorem budget_cap (hb : 0 < b) (c : cap a n b) (i : ℕ) (hi : i < n) :
    budget a i ≤ 2*b := by
  induction i with
  | zero => rw [budget]; omega
  | succ i ih =>
    have := c (i+1) hi
    specialize ih (by omega)
    rw [budget]
    omega

theorem track (i : ℕ) : a (2*i+1) ≤ budget a i := by
  induction i with
  | zero => rw [budget]; exact f.one.le
  | succ i ih =>
    have r := f.odd (i+1) (by omega)
    rw [show 2*(i+1)-1 = 2*i+1 by omega] at r
    rw [budget]
    unfold Jump at r
    omega

/-- Refining an initial segment inserts one new possible source of a large budget,
namely the very last value. -/
theorem refine_budget (i : ℕ) :
    budget a (2*i+1) ≤ max (2*a (2*i+1)) (budget a i) := by
  induction i with
  | zero => simp [budget, f.one]
  | succ i ih =>
    have step := (f.odd (i+1) (by omega)).span
    rw [show 2*(i+1)-1 = 2*i+1 by omega] at step
    have h : budget a (2*(i+1)) ≤
        max (2*a (i+1)) (max (2*a (2*i+1)) (budget a i) - a (i+1)) := by
      rw [show 2*(i+1) = 2*i+1+1 by omega, budget]
      rw [show a (2*i+1+1) = a (i+1) by rw [show 2*i+1+1 = 2*(i+1) by omega, f.dbl]]
      omega
    rw [budget]
    rw [budget]
    omega

theorem double_peak (n : ℕ) : peak a (2*n) ≤ 2*peak a n := by
  apply (peak_bound (by have : 0 < peak a n := peak_pos; omega)).mpr
  intro i hi
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [show i = 2*j by omega, f.dbl]
    have := cap_peak a n j (by omega)
    omega
  · rw [hj]
    exact (f.track j).trans (budget_cap peak_pos (cap_peak a n) j (by omega))

end Folds
end Angelini

/-! Excluding a large secondary crest. Here and below, earlier refers
to indices, with the current threshold on the finest of the three rows. -/
namespace Angelini
namespace Folds
variable {a : ℕ → ℕ} (f : Folds a) {n h m k : ℕ}
include f

/-- When the first odd descendant to the left of k exceeds h, there
is a sharper constraint on the next left descendant. -/
theorem left_bound (hh : 0 < h) (hm : m ≤ 2*h) (hc : cap a n h)
    (hc' : cap a (2*n) m) (hk : k < 2*n) (ho : Odd k)
    (past : cap a (4*k) (2*m+2*h)) (p : h < a (2*k-1)) :
    a (4*k-1) ≤ max (3*h) (2*a (2*k-1)) := by
  obtain ⟨l,rfl⟩ := ho
  by_cases hl : l = 0
  · subst l
    norm_num [f.one] at p
    omega
  rw [show 2*(2*l+1)-1 = 4*l+1 by omega] at p ⊢
  rw [show 4*(2*l+1)-1 = 8*l+3 by omega]
  by_contra! ex
  have hx := hc l (by omega)
  have hy := hc' (2*l-1) (by omega)
  have big : 3*h < 2*a (2*l-1) := by
    have b₁ := f.track (4*l+1)
    rw [show 2*(4*l+1)+1 = 8*l+3 by omega] at b₁
    have b₂ := f.refine_budget (2*l)
    rw [show 2*(2*l)+1 = 4*l+1 by omega] at b₂
    have b₃ := f.refine_budget (l-1)
    rw [show 2*(l-1)+1 = 2*l-1 by omega] at b₃
    have b₄ := budget_cap hh hc (l-1) (by omega)
    have e : budget a (2*l) = max (2*a l) (budget a (2*l-1) - a l) := by
      conv => lhs; arg 2; rw [show 2*l = 2*l-1+1 by omega]
      rw [budget, show 2*l-1+1 = 2*l by omega, f.dbl]
    omega
  have d : Jump (a (4*l-1)) (a l) (a (4*l+1)) := by
    rw [← f.dbl l]
    exact f.pulse (by omega) (by omega)
  have s : Jump (a (8*l+1)) (a (4*l+1)) (a (8*l+3)) :=
    f.pulse (by omega) (by omega)
  have r : Jump (a (8*l-1)) (a l) (a (8*l+1)) := by
    rw [← f.dbl l, ← f.dbl (2*l)]
    exact f.pulse (by omega) (by omega)
  have w : Jump (a (8*l-3)) (a (4*l-1)) (a (8*l-1)) :=
    f.pulse (by omega) (by omega)
  have y : Jump (a (8*l-5)) (a (2*l-1)) (a (8*l-3)) := by
    rw [← f.dbl (2*l-1)]
    exact f.pulse (by omega) (by omega)
  have s' := s.far (by omega)
  have r' := r.far (by omega)
  have t := d.span
  have w' := w.far (by omega)
  have t' : a (4*l+1) ≤ a (4*l-1)+a l := by unfold Jump at d; omega
  have y' := y.far (by omega)
  have := past (8*l-5) (by omega)
  omega

end Folds
end Angelini

/-! If a putative new maximum followed a subtraction, a still earlier
entry would violate the same bound. Propagate the constraints backwards
through a short stretch of the odd track. -/
namespace Angelini

/-- In the backwards direction a jump has at most two preimages. The
large and small alternatives below use the same six consecutive edges. -/
theorem backflow {h m d q l j i w y v u z b : ℕ}
    (hm : m ≤ 2*h) (hi : i ≤ h) (hj : j = l+i) (jl : j ≤ m)
    (hd : h < d) (dq : 2*h < d+q) (ql : q ≤ l)
    (ex : 2*m+2*h < 2*l+d+q)
    (w₀ : Jump w d (d+q)) (y₀ : Jump y l w)
    (v₀ : Jump v (l+d) y) (u₀ : Jump u i v)
    (z₀ : Jump z (j+d) u) (b₀ : Jump b j z)
    (yp : 0 < y) (vp : 0 < v) (zp : 0 < z) (bp : 0 < b)
    (vb : v ≤ 2*m+2*h) (bb : b ≤ max (3*h) (2*d))
    (qp : 0 < q) : False := by
  have hw : w = 2*d+q := by
    rcases w₀ with e|e
    · have wq : w = q := by omega
      have y' := y₀.back yp (by omega)
      have v' := v₀.back vp (by omega)
      omega
    · omega
  have hv : 2*h < v := by
    unfold Jump at y₀ v₀
    omega
  have hu := u₀.far (by omega)
  have hz : (z ≤ j ∧ 2*d+q ≤ z+l) ∨ (2*j < z ∧ 2*d+q ≤ z) := by
    unfold Jump at y₀ v₀ z₀
    omega
  have ht : b ≥ 2*d+q := by
    unfold Jump at b₀
    omega
  omega

end Angelini

namespace Angelini
namespace Folds
variable {a : ℕ → ℕ} (f : Folds a) {n h m k : ℕ}
include f

/-- The two high entries on the coarser rows cannot both be
carried forward by subtraction. -/
theorem no_carry
    (hh : 0 < h) (lo : h ≤ m) (hi : m ≤ 2*h)
    (hc : cap a n h) (mc : cap a (2*n) m)
    (hk : k < 2*n) (ho : Odd k) (small : 3 ≤ k)
    (past : cap a (4*k+3) (2*m+2*h))
    (ce : a (2*k-5) = a (k-2)+a (2*k-3))
    (ch : m+h < a (2*k-5))
    (de : a (4*k-5) = a (2*k-3)+a (4*k-1))
    (dh : h < a (2*k-3))
    (ds : 2*h < a (2*k-3)+a (4*k-1))
    (ql : a (4*k-1) ≤ a (k-2))
    (ex : 2*m+2*h < 2*a (k-2)+a (2*k-3)+a (4*k-1)) : False := by
  have h₅ : 5 ≤ k := by
    obtain ⟨l,hl⟩ := ho
    by_contra! he
    rw [show 2*k-5 = 1 by omega, f.one] at ch
    omega
  obtain ⟨l,hl⟩ := ho
  have i := hc (l-1) (by omega)
  have j := mc (k-4) (by omega)
  have e : a (2*k-7) = a (2*k-5)+a (l-1) := by
    have jump : Jump (a (2*k-7)) (a (l-1)) (a (2*k-5)) := by
      rw [← f.dbl (l-1)]
      exact f.pulse (by omega) (by omega)
    exact jump.far (by omega)
  have big : h < a (k-4) := by
    have t := f.track (k-4)
    have r := f.refine_budget (l-2)
    rw [show 2*(k-4)+1 = 2*k-7 by omega] at t
    rw [show 2*(l-2)+1 = k-4 by omega] at r
    have b := budget_cap hh hc (l-2) (by omega)
    omega
  have je : a (k-4) = a (k-2)+a (l-1) := by
    have pulse : Jump (a (k-4)) (a (l-1)) (a (k-2)) :=
      f.pulse (by omega) (by omega)
    exact (pulse.drop (by omega)).symm
  have e' : a (2*k-7) = a (k-4)+a (2*k-3) := by omega
  have pe : a (2*(k-4)-1) = a (2*k-3) := by
    have top := (f.track (k-5)).trans (budget_cap (by omega) mc (k-5) (by omega))
    rw [show 2*(k-5)+1 = 2*(k-4)-1 by omega] at top
    have r : Jump (a (2*(k-4)-1)) (a (k-4)) (a (2*k-7)) :=
      f.pulse (by omega) (by omega)
    unfold Jump at r
    omega
  have sec := f.left_bound hh hi hc mc (k := k-4) (by omega)
    ⟨l-2,by omega⟩ (fun u hu => past u (by omega)) (pe.symm ▸ dh)
  rw [pe, show 4*(k-4)-1 = 4*k-17 by omega] at sec
  apply backflow hi i je j dh ds ql ex (w := a (4*k-7))
    (y := a (4*k-9)) (v := a (4*k-11)) (u := a (4*k-13)) (z := a (4*k-15))
    (b := a (4*k-17)) _ _ _ _ _ _
    (f.positive _ (by omega)) (f.positive _ (by omega))
    (f.positive _ (by omega)) (f.positive _ (by omega))
    (past _ (by omega)) sec (f.positive _ (by omega))
  · rw [← de]
    exact f.pulse (by omega) (by omega)
  · rw [← f.dbl (k-2)]
    exact f.pulse (by omega) (by omega)
  · rw [← ce]
    exact f.pulse (by omega) (by omega)
  · rw [← f.dbl (l-1), ← f.dbl (2*(l-1))]
    exact f.pulse (by omega) (by omega)
  · rw [← e']
    exact f.pulse (by omega) (by omega)
  · rw [← f.dbl (k-4)]
    exact f.pulse (by omega) (by omega)

end Folds
end Angelini

namespace Angelini

/-- Four edges around a first exceedance. -/
theorem high {h m x p q s u v z : ℕ}
    (hi : m ≤ 2*h) (hx : x ≤ m) (_hp : p ≤ 2*m)
    (hq : q ≤ max (2*p) (2*m)) (hs : s ≤ 2*m+2*h)
    (sp : 0 < s) (sq : Jump s p q)
    (px : Jump p x u) (qx : Jump q x v) (vu : Jump v u z)
    (vz : v ≤ 2*m+2*h) (ex : 2*m+2*h < z) :
    p ≤ x ∧ q ≤ p ∧ m+h < x+p ∧ h < p ∧
      m+h < 2*x ∧ 2*h < p+q ∧ 2*m+2*h < 2*x+p+q := by
  have vz' : v ≤ u ∧ z = v+u := by unfold Jump at vu; omega
  have pp : p ≤ x := by
    by_contra! he
    have := px.drop he
    have eq : q ≤ p ∧ z ≤ p+q := by unfold Jump at qx; omega
    have := sq.back sp eq.1
    omega
  have := px.lift pp
  unfold Jump at qx
  omega

namespace Folds
variable {a : ℕ → ℕ} (f : Folds a) {n h m l k : ℕ}
include f

/-- The bound on a short sum when the lower row takes an addition. -/
theorem short_sum (hh : 0 < h) (lo : h ≤ m) (hi : m ≤ 2*h)
    (hc : cap a n h) (hl : 0 < l) (hn : l < n)
    (hm : 2*a (2*l-1) ≤ m) :
    a (2*l-1)+a (4*l-1) ≤ m+h := by
  have t : Jump (a (4*l-3)) (a (2*l-1)) (a (4*l-1)) :=
    f.pulse (by omega) (by omega)
  have c : a (4*l-3) ≤ m+h := by
    by_cases e : l = 1
    · rw [e]; norm_num [f.one]; omega
    have i := hc (l-1) (by omega)
    have j : Jump (a (2*l-3)) (a (l-1)) (a (2*l-1)) :=
      f.pulse (by omega) (by omega)
    have u := j.span
    have r : Jump (a (4*l-5)) (a (l-1)) (a (4*l-3)) := by
      rw [← f.dbl (l-1)]
      exact f.pulse (by omega) (by omega)
    have b := f.track (2*l-3)
    rw [show 2*(2*l-3)+1 = 4*l-5 by omega] at b
    have y := f.refine_budget (l-2)
    rw [show 2*(l-2)+1 = 2*l-3 by omega] at y
    have := budget_cap hh hc (l-2) (by omega)
    unfold Jump at r
    omega
  unfold Jump at t
  omega

theorem transfer (hh : 0 < h) (lo : h ≤ m) (hi : m ≤ 2*h)
    (hc : cap a n h) (mc : cap a (2*n) m)
    (hk : k < 2*n) (past : cap a (4*k+3) (2*m+2*h))
    (pz : a (2*k-1) ≤ a k) (qz : a (4*k-1) ≤ a (2*k-1))
    (ap : m+h < a k + a (2*k-1)) (hp : h < a (2*k-1))
    (ax : m+h < 2*a k) (ds : 2*h < a (2*k-1) + a (4*k-1))
    (ex : 2*m+2*h < 2*a k + a (2*k-1) + a (4*k-1)) : False := by
  have odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j,e⟩ | e
    · have := hc j (by omega)
      rw [show k = 2*j by omega, f.dbl] at ax
      omega
    exact e
  have nz : 3 ≤ k := by
    obtain ⟨l,hl⟩ := odd
    by_contra! he
    rw [show k = 1 by omega, f.one] at ax
    omega
  obtain ⟨l,hl⟩ := odd
  have g := hc l (by omega)
  have x := mc k hk
  have y := mc (k-2) (by omega)
  have j : Jump (a (k-2)) (a l) (a k) := f.pulse (by omega) (by omega)
  have d : Jump (a (2*k-3)) (a l) (a (2*k-1)) := by
    rw [← f.dbl l]
    exact f.pulse (by omega) (by omega)
  have q : Jump (a (4*k-3)) (a (2*k-1)) (a (4*k-1)) :=
    f.pulse (by omega) (by omega)
  have s := q.back (f.positive _ (by omega)) qz
  have r : Jump (a (4*k-5)) (a l) (a (4*k-3)) := by
    rw [← f.dbl l, ← f.dbl (2*l)]
    exact f.pulse (by omega) (by omega)
  rcases j with ⟨e,p⟩ | ⟨e,p⟩
  · rcases d with ⟨v,t⟩ | ⟨v,t⟩
    · have b := f.track (2*k-3)
      rw [show 2*(2*k-3)+1 = 4*k-5 by omega] at b
      have b₁ := f.refine_budget (k-2)
      rw [show 2*(k-2)+1 = 2*k-3 by omega] at b₁
      have b₂ := f.refine_budget (l-1)
      rw [show 2*(l-1)+1 = k-2 by omega] at b₂
      have b₃ := budget_cap hh hc (l-1) (by omega)
      have := r.cap
      omega
    · have eq : a (k-2) = a (2*l-1) := by congr 1; omega
      have b := f.short_sum hh lo hi hc (l := l) (by omega) (by omega) (by omega)
      rw [show 2*l-1 = k-2 by omega, show 4*l-1 = 2*k-3 by omega] at b
      omega
  · have t : a (2*k-1)+a l = a (2*k-3) := by unfold Jump at d; omega
    have c : Jump (a (2*k-5)) (a (k-2)) (a (2*k-3)) :=
      f.pulse (by omega) (by omega)
    have ce := c.back (f.positive _ (by omega)) (by omega)
    have re := r.far (by omega)
    exact f.no_carry hh lo hi hc mc hk ⟨l,hl⟩ nz past (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)

end Folds
end Angelini

/-! Three-scale bound for the running maximum. Use the half-open
interval of indices below n. No dyadic hypothesis on n is needed. -/
namespace Angelini
namespace Folds
variable {a : ℕ → ℕ} (f : Folds a) {n h m k : ℕ}
include f

theorem frontier (hh : 0 < h) (lo : h ≤ m) (hi : m ≤ 2*h)
    (hc : cap a n h) (mc : cap a (2*n) m)
    (hk : k < 2*n) (past : cap a (4*k+3) (2*m+2*h)) :
    a (4*k+3) ≤ 2*m+2*h := by
  by_cases e : k = 0
  · subst k
    have j := (f.odd 1 (by decide)).cap
    norm_num [f.one] at j ⊢
    omega
  have hx := mc k hk
  have hp := (f.track (k-1)).trans (budget_cap (by omega) mc (k-1) (by omega))
  rw [show 2*(k-1)+1 = 2*k-1 by omega] at hp
  have hq : a (4*k-1) ≤ max (2*a (2*k-1)) (2*m) := by
    have h₁ := f.track (2*k-1)
    rw [show 2*(2*k-1)+1 = 4*k-1 by omega] at h₁
    have h₂ := f.refine_budget (k-1)
    rw [show 2*(k-1)+1 = 2*k-1 by omega] at h₂
    have h₃ := budget_cap (by omega) mc (k-1) (by omega)
    omega
  have q : Jump (a (4*k-3)) (a (2*k-1)) (a (4*k-1)) :=
    f.pulse (by omega) (by omega)
  have u := f.odd k (by omega)
  have v : Jump (a (4*k-1)) (a k) (a (4*k+1)) := by
    rw [← f.dbl k]
    exact f.pulse (by omega) (by omega)
  have z : Jump (a (4*k+1)) (a (2*k+1)) (a (4*k+3)) :=
    f.pulse (by omega) (by omega)
  by_contra! ex
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇⟩ := high hi hx hp hq (past _ (by omega))
    (f.positive (4*k-3) (by omega)) q u v z (past _ (by omega)) ex
  exact f.transfer hh lo hi hc mc hk past p₁ p₂ p₃ p₄ p₅ p₆ p₇

theorem three_scales (n : ℕ) :
    peak a (8*n) ≤ 2*peak a (2*n)+2*peak a n := by
  have hh : 0 < peak a n := peak_pos
  have lo : peak a n ≤ peak a (2*n) := peak_mono (by omega)
  have hi := f.double_peak n
  apply (peak_bound (by omega)).mpr
  intro i h
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prev : cap a i (2*peak a (2*n)+2*peak a n) :=
      fun j hj => ih j hj (by omega)
    rcases Nat.even_or_odd i with ⟨j,e⟩ | ⟨j,e⟩
    · rw [show i = 2*j by omega, f.dbl]
      have c := (cap_peak a (2*(2*n)) j (by omega)).trans (f.double_peak (2*n))
      omega
    rcases Nat.even_or_odd j with ⟨k,t⟩ | ⟨k,t⟩
    · by_cases z : j = 0
      · rw [show i = 1 by omega, f.one]; omega
      have c := (f.odd j (by omega)).cap
      have d := prev (2*j-1) (by omega)
      have b := cap_peak a (2*n) k (by omega)
      rw [show a j = a k by rw [show j = 2*k by omega, f.dbl]] at c
      rw [e]
      omega
    · rw [show i = 4*k+3 by omega] at prev ⊢
      exact f.frontier hh lo hi (cap_peak a n) (cap_peak a (2*n)) (by omega) prev

end Folds
end Angelini
