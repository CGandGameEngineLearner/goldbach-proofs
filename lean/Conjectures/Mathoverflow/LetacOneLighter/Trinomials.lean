import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Comparison

/-! The two-unit case of Baravelli. Basic inequalities along the two columns. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem C_axis {j : ℕ} (h : j ≤ L.d) : G.C (j*G.t) = 1 := by
  cases j with
  | zero => simpa using G.unit G.lo
  | succ j =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact G.extra (G.active L h)

theorem J_t (ht : G.t < G.s) : G.J L G.t = 1-L.e 1 := by
  have h := G.extra (show 0 < G.b 0 by rw [G.start]; norm_num)
  rw [zero_add] at h
  rw [G.J_early L ht, G.X_head,h,sub_self,G.start,L.sig_one]

theorem two_roll (hr : G.r = G.m) (f : Row) (i : ℤ) :
    roll G.U f i = f i + f (i-G.m) := by
  have e : G.U = {0,G.m} := by
    ext u
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases eq_or_ne u 0 with h0|h0
      · exact .inl h0
      · exact .inr ((G.um h).antisymm (hr ▸ G.rmin h h0))
    · rintro (rfl|rfl)
      · exact G.lo
      · exact G.hi
  rw [roll,e,sum_pair G.m0.ne,sub_zero]

theorem two_cover (hr : G.r = G.m) (i : ℤ) :
    G.C (i-G.t) ≤ G.C i + G.C (i-G.m) := by
  rcases G.bit (i-G.t) with e|e
  · rw [e]; exact add_nonneg (G.bit _).ge (G.bit _).ge
  have p : 0 < G.b (i-G.t) + G.b (i-G.t-G.m) := by
    rw [C,G.two_roll hr] at e
    have u := (mul_le_mul_of_nonneg_left (G.le_one (i-G.t-G.t)) G.a0.le).trans_lt
      (by simpa using G.a1 : G.a * 1 < 1)
    linarith
  rw [e]
  rcases lt_or_eq_of_le (G.nn (i-G.t)) with h|h
  · have h' := G.extra h
    rw [sub_add_cancel] at h'
    linarith [(G.bit (i-G.m)).ge]
  · have h' := G.extra (show 0 < G.b (i-G.t-G.m) by linarith)
    rw [show i-G.t-G.m+G.t=i-G.m by omega] at h'
    linarith [(G.bit i).ge]

theorem D_pair (hr : G.r = G.m) (i : ℤ) :
    G.D L i = G.J L i - G.C i +
      L.e 1 * (G.J L (i-G.m)-G.J L (i-G.s)-G.C (i-G.m)+G.C (i-G.t)) := by
  rw [D, G.two_roll hr,Z,Z]
  ring

theorem J_descend (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k)
    (e : L.e 1 = 1) {i : ℤ} (h : i+G.s < k*G.t) :
    G.J L i ≤ G.J L (i+G.s) + G.J L (i-G.t) := by
  have d := G.D_before L ht hd h
  rw [G.D_pair L hr, e,add_sub_cancel_right,show i+G.s-G.m=i-G.t by
    have := G.sum_eq; omega] at d
  have c := G.two_cover hr (i+G.s)
  rw [show i+G.s-G.m=i-G.t by have := G.sum_eq; omega] at c
  linarith

theorem D_column (ht : G.t < G.s) (hr : G.r = G.m) {h : ℕ} (hl : 2 ≤ h)
    (hu : h ≤ L.d) :
    G.D L (h*G.t+G.s) ≤ L.e 1 * (G.J L (↑(h-1)*G.t)-G.J L (h*G.t)) := by
  have a : (h:ℤ)*G.t+G.s-G.m=↑(h-1)*G.t := by
    rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
    linarith [G.sum_eq]
  have b : (h:ℤ)*G.t+G.s=↑(h-1)*G.t+G.m := by omega
  have c : (h:ℤ)*G.t+G.s-G.t=↑(h-2)*G.t+G.m := by
    rw [Nat.cast_sub hl,Nat.cast_ofNat]
    linarith [G.sum_eq]
  have x := G.on_block (G.active L (by omega : h-1 < L.d)) G.hi
  rw [← b] at x
  rw [G.D_pair L hr,a,add_sub_cancel_right,x,c,G.C_axis L (by omega),
    G.on_block (G.active L (by omega : h-2 < L.d)) G.hi]
  linarith [(G.J_bit L (G.symmetry L ht) (h*G.t+G.s)).le]

theorem late_col_term (ht : G.t < G.s) (hr : G.r = G.m)
    {j h : ℕ} (hl : 1 ≤ h) (hj : h < j) : G.term L (h*G.t+G.s) j = 0 := by
  have b := mul_le_mul_of_nonneg_right (by omega : (h:ℤ)+1 ≤ j) G.s0.le
  have p : (h:ℤ)*G.t+G.s-j*G.s < 0 := by
    have c := mul_lt_mul_of_pos_left ht (by omega : (0:ℤ) < h)
    rw [add_mul,one_mul] at b
    omega
  have q : G.X L (L.idx j) (h*G.t+G.s-j*G.t) = 0 := by
    have u := G.sum_eq
    have w : (h:ℤ)*G.t+G.s-j*G.t=(h:ℤ)*G.t+G.r-↑(j+1:ℕ)*G.t := by
      rw [hr, Nat.cast_succ]; linarith
    rw [w]
    exact G.X_silent L _ (by omega)
  rw [term,G.X_floor L _ _ p,q,sub_self,mul_zero]

theorem col_before (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k)
    {h : ℕ} (hl : 1 ≤ h) (hu : h < k) : G.D L (h*G.t+G.s) = 0 := by
  rw [G.D_sum L hd.bit]
  apply sum_eq_zero
  intro j _
  rcases lt_or_ge j k with hj|hj
  · exact G.term_vanish L hd _ hj
  · exact G.late_col_term L ht hr hl (by omega)

end Game

end Lighter

/-! Exact comparison in the four entries of the last two columns of the two-unit case. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def v (k : ℕ) := k*G.t+G.s-k*G.s
def w (k : ℕ) := k*G.t+G.t-k*G.s

theorem v_lt (ht : G.t < G.s) {k : ℕ} (hk : 2 ≤ k) : G.v k < G.t := by
  have h := mul_lt_mul_of_pos_left ht (by omega : (0:ℤ) < (k:ℤ)-1)
  unfold v
  linarith

theorem w_lt (ht : G.t < G.s) {k : ℕ} (hk : 2 ≤ k) : G.w k < G.t := by
  have := G.v_lt ht hk
  unfold v at this
  unfold w
  omega

theorem X_s (hr : G.r = G.m) (j : ℕ) : G.X L j G.s = 0 := by
  rw [G.X_low L j (by have := G.sum_eq; have := G.t0; omega : G.s < G.r)]
  exact G.P_zero L 0 (G.mute G.hi)

theorem D_at_s (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k) :
    G.D L (k*G.t+G.s) = L.diff k * G.J L (G.v k) := by
  have h := G.v_lt ht hd.lo
  rw [G.D_single L hd]
  · rw [term,add_sub_cancel_left,G.X_s L hr,sub_zero]
    unfold v at h ⊢
    rw [G.low_J L (by have := G.tm; omega) (by omega)]
  · intro j hj _
    exact G.late_col_term L ht hr (by have := hd.lo; omega) hj

theorem D_at_t (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k) :
    G.D L (k*G.t+G.t) = L.diff k * (G.J L (G.w k) - (1-L.e 1)) - L.diff (k+1) := by
  have h := G.w_lt ht hd.lo
  have p := G.tm
  rw [G.D_double L hd]
  · have e : (k:ℤ)*G.t+G.t-↑(k+1:ℕ)*G.s < 0 := by
      push_cast
      have f := mul_lt_mul_of_pos_left ht (by omega : (0:ℤ) < (k:ℤ)+1)
      linarith
    unfold w at h ⊢
    rw [term,term,add_sub_cancel_left,
      G.low_J L (by omega : (k:ℤ)*G.t+G.t-k*G.s < G.r) (by omega),
      G.low_J L (by omega : G.t < G.r) ht,G.J_t L ht,G.X_floor L _ _ e,
      show (k:ℤ)*G.t+G.t-↑(k+1:ℕ)*G.t=0 by push_cast;ring, G.X_start]
    ring
  · intro j hj _
    apply G.term_after L ht
    rw [← add_one_mul]
    exact mul_lt_mul_of_pos_right (by omega) G.t0

theorem X_last (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    G.X L j (G.w k+G.s) = G.J L (G.w k+G.s) - L.e 1 * G.J L (G.w k) := by
  have p := G.w_lt ht hk
  have q := G.sum_eq
  have dt := G.tm
  have d := L.big
  have h := G.K_short L (p := 1) (by omega)
    (i := G.w k+G.s) (by norm_num; omega)
  norm_num [sum_range_succ] at h
  rw [G.J_tail,h,G.low_J L (by omega : G.w k < G.r) (by omega),
    G.X_low L j (by omega),G.X_low L 0 (by omega)]
  ring

theorem D_at_m (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k) :
    G.D L (k*G.t+G.m) =
      L.diff k * ((k:ℝ) - 1 - L.e 1 + G.J L (G.w k+G.s) - L.e 1*G.J L (G.w k)) +
        L.diff (k+1)*G.J L (G.w k) := by
  have h := G.w_lt ht hd.lo
  have h' := G.sum_eq
  have dt := G.tm
  have d := hd.hi
  have l := hd.lo
  rw [G.D_double L hd]
  · have p := G.X_r L (show L.idx k ≤ L.d by unfold Law.idx; split <;> omega)
    rw [hr,L.idx_val hd.bit (by omega)] at p
    rw [term,term,add_sub_cancel_left,p,
      show (k:ℤ)*G.t+G.m-k*G.s=G.w k+G.s by unfold w;omega,
      show (k:ℤ)*G.t+G.m-↑(k+1:ℕ)*G.s=G.w k by unfold w;push_cast;linarith,
      show (k:ℤ)*G.t+G.m-↑(k+1:ℕ)*G.t=G.s by push_cast;linarith,
      G.X_last L ht hr l, G.X_s L hr, G.low_J L (by omega : G.w k < G.r) (by omega)]
    ring
  · intro j hj _
    rw [show (k:ℤ)*G.t+G.m=↑(k+1:ℕ)*G.t+G.s by push_cast;linarith]
    exact G.late_col_term L ht hr (by omega) hj

end Game

end Lighter

/-! Sign of the first departure for a trinomial. The early zeros propagate back in steps of s. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem ray_zero (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k)
    (e : L.e 1 = 1) (h : ℕ) (hp : 1 ≤ h) (hk : h < k) (l : ℕ) :
    G.J L (h*G.t-l*G.s) = 0 := by
  have hs := G.symmetry L ht
  induction h, hp using Nat.le_induction generalizing l with
  | base =>
    cases l with
    | zero => simp [G.J_t L ht,e]
    | succ l =>
      have a := le_mul_of_one_le_left G.s0.le (by omega : (1:ℤ) ≤ ↑(l+1:ℕ))
      apply G.J_floor L
      rw [Nat.cast_one,one_mul]
      omega
  | succ h hp ih =>
    induction l with
    | zero =>
      rw [Nat.cast_zero,zero_mul,sub_zero]
      have z := G.col_before L ht hr hd (by omega) hk
      have t := G.D_column L ht hr (by omega : 2 ≤ h+1) (hk.trans hd.hi).le
      have ih0 := ih (by omega) 0
      rw [Nat.cast_zero,zero_mul,sub_zero] at ih0
      rw [z,e,Nat.add_sub_cancel,ih0] at t
      linarith [(G.J_bit L hs (↑(h+1:ℕ)*G.t)).ge]
    | succ l il =>
      have hl := mul_nonneg (Int.natCast_nonneg l) G.s0.le
      have hu := mul_lt_mul_of_pos_right (by omega : (↑(h+1:ℕ) : ℤ) < k) G.t0
      have eq : ↑(h+1:ℕ)*G.t-↑(l+1:ℕ)*G.s+G.s=↑(h+1:ℕ)*G.t-l*G.s := by
        push_cast;ring
      have p := G.J_descend L ht hr hd e (lt_of_eq_of_lt eq (by omega))
      rw [eq,il,show ↑(h+1:ℕ)*G.t-↑(l+1:ℕ)*G.s-G.t=h*G.t-↑(l+1:ℕ)*G.s by
        push_cast;ring, ih (by omega),add_zero] at p
      exact p.antisymm (G.J_bit L hs _).ge

theorem last_ray (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k)
    (e : L.e 1 = 1) :
    G.J L (k*G.t-G.m) = 0 ∧ G.J L (G.v k) ≤ G.J L (k*G.t-G.s) := by
  have p := hd.lo
  have z := G.ray_zero L ht hr hd e (k-1) (by omega) (by omega)
  constructor
  · convert z 1 using 2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith [G.sum_eq]
  · suffices ∀ l : ℕ, 1 ≤ l → G.J L (k*G.t-l*G.s) ≤ G.J L (k*G.t-G.s) by
      rw [show G.v k=k*G.t-↑(k-1:ℕ)*G.s by
        unfold v
        rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
        ring]
      exact this _ (by omega)
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have pos := mul_pos (by omega : (0:ℤ) < l) G.s0
      have eq : (k:ℤ)*G.t-↑(l+1:ℕ)*G.s+G.s=k*G.t-l*G.s := by push_cast;ring
      have t := G.J_descend L ht hr hd e (lt_of_eq_of_lt eq (by omega))
      rw [eq,show (k:ℤ)*G.t-↑(l+1:ℕ)*G.s-G.t=↑(k-1:ℕ)*G.t-↑(l+1:ℕ)*G.s by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one];ring,z,add_zero] at t
      exact t.trans ih

theorem two_sign (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k) :
    G.J L (k*G.t) = 0 ∧ 1 ≤ L.diff k ∧ 1+L.e 1 < k := by
  have lo := hd.lo
  have hi := hd.hi
  have hs := G.symmetry L ht
  have f := G.D_first L ht hd
  have b := G.J_bit L hs (k*G.t)
  have ne := hd.nonzero
  rcases hd.bit with e|e
  · rw [G.D_zero L e,G.C_axis L hi.le] at f
    have z : G.J L (k*G.t) = 0 := b.resolve_right (by intro h; apply ne;linarith)
    rw [e]
    have u : (2:ℝ) ≤ k := by exact_mod_cast lo
    exact ⟨z,by linarith,by linarith⟩
  · obtain ⟨q,r⟩ := G.last_ray L ht hr hd e
    have t := G.D_column L ht hr lo hi.le
    have z := G.ray_zero L ht hr hd e (k-1) (by omega) (by omega) 0
    rw [Nat.cast_zero,zero_mul,sub_zero] at z
    rw [G.D_at_s L ht hr hd, z, e] at t
    rw [G.D_pair L hr, e, q,G.C_axis L hi.le,
      show (k:ℤ)*G.t-G.t=↑(k-1:ℕ)*G.t by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one];ring,
      G.C_axis L (by omega)] at f
    have u := (G.bit (k*G.t-G.m)).ge
    have w : G.J L (G.v k) = 0 := by
      apply (G.J_bit L hs _).resolve_right
      intro he
      rw [he] at t r
      linarith
    rw [w] at t
    have y : G.J L (k*G.t) = 0 := le_antisymm (by linarith) b.ge
    have l : 1 ≤ L.diff k := (L.diff_int k).pos
      (lt_of_le_of_ne (by linarith) ne.symm)
    have k3 : 3 ≤ k := by
      by_contra! c
      have eq : k=2 := by omega
      have m : (k:ℤ)*G.t < G.m := by rw [eq];norm_num;have := G.sum_eq; omega
      rw [G.below _ (sub_neg.mpr m)] at f
      rw [show G.v k = k*G.t-G.s by rw [eq];unfold v;norm_num;ring] at w
      linarith
    rw [e]
    have kk : (3:ℝ) ≤ k := by exact_mod_cast k3
    exact ⟨y,l,by linarith⟩

end Game

end Lighter

/-! Eliminate the next coefficient. This completes the trinomial case. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem pair_upper (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k)
    (z : G.J L (k*G.t) = 0) :
    G.D L (k*G.t+G.m) + G.J L (G.w k) * G.D L (k*G.t+G.t) ≤ L.e 1 * G.J L (G.w k) := by
  have hs := G.symmetry L ht
  have d := hd.hi
  have lo := hd.lo
  have p := G.D_column L ht hr (by omega : 2 ≤ k+1) d
  rw [Nat.add_sub_cancel,z,Nat.cast_succ,add_mul,
    one_mul,add_assoc ((k:ℤ)*G.t) G.t G.s,G.sum_eq] at p
  have j := G.J_bit L hs (k*G.t+G.t)
  rcases G.J_bit L hs (G.w k) with b|b
  · rw [b,zero_mul,add_zero,mul_zero]
    exact p.trans (mul_nonpos_of_nonneg_of_nonpos hd.bit.ge (sub_nonpos.mpr j.ge))
  · have c := G.C_axis L (j := k+1) d
    rw [Nat.cast_succ,add_mul,one_mul] at c
    rw [b,one_mul,mul_one, G.D_pair L hr (k*G.t+G.t), c,add_sub_cancel_right,G.C_axis L d.le]
    have s := G.sum_eq
    rw [show (k:ℤ)*G.t+G.t-G.m=k*G.t-G.s by omega]
    rcases hd.bit with e|e
    · rw [e] at p ⊢
      linarith [j.le]
    · rw [e] at p ⊢
      linarith [(G.J_bit L hs (k*G.t-G.s)).le,(G.J_bit L hs (k*G.t+G.t-G.s)).ge,
        (G.bit (k*G.t-G.s)).ge]

theorem pair_bound (ht : G.t < G.s) (hr : G.r = G.m) {k : ℕ} (hd : L.Departure k) :
    L.e 1 * G.J L (G.w k) ≤ G.J L (G.w k+G.s) := by
  rcases hd.bit with e|e
  · rw [e,zero_mul]
    exact (G.J_bit L (G.symmetry L ht) _).ge
  · have l := hd.lo
    have u : G.w k+G.s < k*G.t := by
      have p := mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ k) G.s0.le
      unfold w
      linarith
    have h := G.J_descend L ht hr hd e u
    rw [G.J_floor L _ (sub_neg.mpr (G.w_lt ht l)),add_zero] at h
    rwa [e,one_mul]

include L in
theorem many (ht : G.t < G.s) : G.r < G.m := by
  by_contra! h
  have hr := G.rm.antisymm h
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  obtain ⟨z,p,q⟩ := G.two_sign L ht hr hd
  have hs := G.symmetry L ht
  have u := (G.pair_upper L ht hr hd z).trans (G.pair_bound L ht hr hd)
  have t := (G.J_bit L hs (G.w k+G.s)).ge
  have a : G.J L (G.w k+G.s) < L.diff k * (k-1-L.e 1 + G.J L (G.w k+G.s)) := by
    have y : G.J L (G.w k+G.s) < k-1-L.e 1+G.J L (G.w k+G.s) := by linarith
    exact y.trans_le (le_mul_of_one_le_left (t.trans y.le) p)
  rw [G.D_at_m L ht hr hd,G.D_at_t L ht hr hd] at u
  rcases G.J_bit L hs (G.w k) with w|w <;> rw [w] at u <;> linarith only [a,u]

end Game

end Lighter
