import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Translation

/-! Counting active boundary terms. If the first departure comes before the
reflected shift, only starts or ends in a short interval can contribute. -/

noncomputable section

namespace Lighter

open Finset

theorem packed {T : Finset ℤ} {a b d : ℤ} (p : T.Nonempty)
    (lo : ∀ v ∈ T, a ≤ v) (hi : ∀ v ∈ T, v ≤ b)
    (sep : ∀ v ∈ T, ∀ w ∈ T, v < w → v+d ≤ w) :
    a + ((T.card:ℤ)-1)*d ≤ b := by
  induction T using Finset.induction_on_max generalizing b with
  | empty => simp at p
  | insert x s h ih =>
    have hn : x ∉ s := fun hx => lt_irrefl x (h x hx)
    have hm := mem_insert_self x s
    rw [card_insert_of_notMem hn,Nat.cast_succ,add_sub_cancel_right]
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      rw [card_empty,Nat.cast_zero,zero_mul,add_zero]
      exact (lo x hm).trans (hi x hm)
    · have f := ih (b := x-d) ne (fun _ hv => lo _ (mem_insert_of_mem hv))
        (fun v hv => le_sub_iff_add_le.mpr (sep _ (mem_insert_of_mem hv) _ hm (h _ hv)))
        (fun v hv w hw => sep v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
      linarith only [f,hi x hm]

namespace Game

variable (G : Game) (L : Law G.a)

def activeSet (F : Finset ℤ) (i : ℤ) := F.filter (· ≤ i-G.t)

theorem active_bound (ht : G.t < G.s) (F : Finset ℤ) (i : ℤ) :
    -((G.activeSet F i).card:ℝ) ≤ roll F (G.Z L) i := by
  have h : roll (G.activeSet F i) (G.Z L) i = roll F (G.Z L) i := by
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    have l : ¬ u ≤ i-G.t := fun e => hn (mem_filter.mpr ⟨hu,e⟩)
    exact G.Z_early L ht (by omega)
  rw [← h]
  exact (G.roll_range L ht _ _).1

theorem count_set (F : Finset ℤ) (i : ℤ) (hF : F ⊆ G.U)
    (sep : ∀ v ∈ F, ∀ w ∈ F, v < w → v+G.A < w) {k : ℕ}
    (hk : 2 ≤ k) (h : (k:ℝ)-1 ≤ (G.activeSet F i).card) :
    ((k:ℤ)-2)*G.A < i-G.t ∨ k=2 := by
  by_cases eq : k=2
  · exact .inr eq
  have h' : (k:ℝ) ≤ (G.activeSet F i).card+1 := by linarith
  have t : k ≤ (G.activeSet F i).card+1 := by exact_mod_cast h'
  have p : (G.activeSet F i).Nonempty := Finset.card_pos.mp (by omega)
  have q : ((G.activeSet F i).card:ℤ)-1 ≥ (k:ℤ)-2 := by omega
  have o := packed (a := 0) (b := i-G.t) (d := G.A+1) p
    (fun _ hv => G.u0 (hF (mem_filter.mp hv).1))
    (fun _ hv => (mem_filter.mp hv).2)
    (fun v hv w hw h => by have := sep v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 h;omega)
  have u := mul_le_mul_of_nonneg_right q G.A_pos.le
  rw [add_comm G.A, mul_add, mul_one] at o
  exact .inl (by omega)

theorem early_ends (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k)
    (h : k*G.t < G.s) : L.diff k < 0 := by
  have hs := G.symmetry L ht
  have b := G.boundary_eq L ht hd
  rw [G.J_floor L _ (sub_neg.mpr h)] at b
  have n : roll G.V (G.Z L) (k*G.t+G.r) ≤ 0 := by
    apply sum_nonpos
    intro v hv
    by_cases z : v = 0
    · rw [z,sub_zero,Z,G.on_block (G.active L hd.hi) G.ru]
      exact sub_nonpos.mpr (G.J_bit L hs _).le
    have p := G.rmin (G.vu hv) z
    exact G.Z_sign L hs (by omega)
  have a := G.active_bound L ht G.E (k*G.t)
  have hk := (G.depart_bounds L ht hd).1
  have p := (G.J_bit L hs (k*G.t+G.r-k*G.s)).ge
  have u : (3:ℝ) ≤ k := by exact_mod_cast hk
  by_contra! pos
  have f := (L.diff_int k).pos (pos.lt_of_ne hd.nonzero.symm)
  have y := mul_le_mul_of_nonneg_left f
    (show (0:ℝ) ≤ k-1+G.J L (k*G.t+G.r-k*G.s) by linarith)
  have c : (k:ℝ)-1 ≤ (G.activeSet G.E (k*G.t)).card := by
    linarith [(G.J_bit L hs (k*G.t+G.r-G.s)).ge]
  have m := G.count_set G.E (k*G.t) (fun _ q => G.eu q)
    (fun _ x _ y => G.end_pack L ht x y) hd.lo c
  have l := mul_le_mul_of_nonneg_left (G.long_run L ht) (by omega : (0:ℤ) ≤ (k:ℤ)-2)
  have w := mul_le_mul_of_nonneg_right (by omega : (3:ℤ) ≤ k) G.t0.le
  linarith only [m.resolve_right (by omega),l,w,G.t0]

theorem early_starts (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k)
    (h : k*G.t < G.s) :
    4 ≤ k ∧ (k:ℝ)-1 ≤ (G.activeSet G.V (k*G.t+G.r)).card + G.J L (k*G.t+G.r-G.s) := by
  have hs := G.symmetry L ht
  have b := G.boundary_eq L ht hd
  rw [G.J_floor L _ (sub_neg.mpr h)] at b
  have a := G.active_bound L ht G.V (k*G.t+G.r)
  have n : roll G.E (G.Z L) (k*G.t) ≤ 0 :=
    sum_nonpos fun _ hu => G.Z_sign L hs (by have := G.u0 (G.eu hu);omega)
  have f := G.early_ends L ht hd h
  obtain ⟨hk,u⟩ := G.depart_bounds L ht hd
  have g : k ≠ 3 := by intro e;linarith [u e]
  have p := (G.J_bit L hs (k*G.t+G.r-k*G.s)).ge
  have y := mul_le_mul_of_nonneg_left ((L.diff_int k).neg f)
    (show (0:ℝ) ≤ k-1+G.J L (k*G.t+G.r-k*G.s) by
      have q : (3:ℝ) ≤ k := by exact_mod_cast hk
      linarith)
  exact ⟨by omega,by linarith⟩

theorem near (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) :
    G.s ≤ k*G.t+G.r := by
  by_contra! h
  have u := G.r0
  obtain ⟨q,a⟩ := G.early_starts L ht hd (by omega)
  rw [G.J_floor L _ (sub_neg.mpr h),add_zero] at a
  have m := G.count_set G.V (k*G.t+G.r) (fun _ p => G.vu p)
    (fun _ x _ y => G.pack L ht x y) hd.lo a
  have l := G.long_run L ht
  have p := G.A_ge
  have e := mul_le_mul_of_nonneg_left (show G.t ≤ G.A by have := G.t0;omega)
    (by omega : (0:ℤ) ≤ (k:ℤ)-4)
  linarith only [m.resolve_right (by omega),l,p,e,u]

end Game

end Lighter

/-! Crossing the first gap. The displacement between the first exit and the
second start transports every full weight, for as long as it stays before the exit. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

include L

theorem edge_small (ht : G.t < G.s) (h : G.t < G.r) : G.a+G.a < 1 := by
  have a := G.C_axis L L.big
  norm_num at a
  rw [C,show 2*G.t-G.t=G.t by omega,G.first] at a
  have y : roll G.U G.b (2*G.t) < 1 := by
    linarith [mul_pos G.a0 (sub_pos.mpr G.a1)]
  rw [roll_head G.lo] at a
  · have b := G.bound (2*G.t+G.r) G.ru
    rw [add_sub_cancel_right] at b
    have c := (G.bit (2*G.t+G.r)).le
    rw [C,show 2*G.t+G.r-G.t=G.t+G.r by omega,G.gap_weight (G.symmetry L ht)] at c
    apply lt_of_le_of_ne
    · apply le_of_mul_le_mul_left _ G.a0
      linarith
    · exact fun eq => L.not_twice ⟨1,by rw [eq];norm_num⟩
  · intro v hv hne
    have p := G.rmin hv hne
    exact (G.early _ (by omega)).empty ((G.bound _ hv).trans_lt y)

theorem crossing (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {z : ℤ} (hz : z < G.A) (b : G.b z = 1)
    {x : ℤ} (hx : x = z+w-G.A) (p : x < G.A) :
    Whole (G.a * (1-G.b x + G.b (x+G.r-G.A))) := by
  have hs := G.symmetry L ht
  have r := G.r0
  have h := G.A_ge
  have h0 := G.start_gt hs hw.mem hw.pos.ne'
  have m := G.tip_unit G.lo
  rw [G.first_tip] at m
  have mt := G.tip_end G.lo
  rw [G.first_tip] at mt
  have f := G.shifted_integer (x+G.r)
  have u : G.b (x+G.r) = 0 := by
    rw [show x+G.r=z+w-(G.A-G.r) by omega]
    exact G.sat b (G.vu hw.mem) m (by omega)
  have y : G.b (G.t+(x+G.r)) = G.a := by
    rw [show G.t+(x+G.r)=z+G.t+w-(G.A-G.r) by omega]
    exact G.coupled L ht hw hz b
  have v : Whole (∑ i ∈ G.V.erase 0, G.b (G.t+(x+G.r)-i)) := by
    refine Whole.sum fun i hi => ?_
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    rcases (hw.min _ hi ((G.u0 (G.vu hi)).lt_of_ne hn.symm)).eq_or_lt with e|e
    · have a := (G.translated L ht hz b).upper G.lo m (by omega)
      rw [show G.t+(x+G.r)-i=z+G.t+0-(G.A-G.r) by omega,a]
      exact ⟨0,by simp⟩
    have l := G.pack L ht hw.mem hi e
    exact (G.early _ (by omega)).whole
  have e : Whole (∑ i ∈ G.E.erase (G.A-G.r), G.b (G.t+(x+G.r)-G.r-i)) := by
    refine Whole.sum fun i hi => ?_
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    have g := G.end_min L ht hi
    have a := G.end_pack L ht mt hi (by omega)
    exact (G.early _ (by omega)).whole
  rw [roll,roll,← add_sum_erase _ _ G.v0,← add_sum_erase _ _ mt,sub_zero,
    u,add_sub_cancel_right,y,
    show G.t+(x+G.r)-G.r-(G.A-G.r)=G.t+(x+G.r-G.A) by omega] at f
  have g := G.before_exit L ht (by omega : x+G.r-G.A < G.A)
  rw [G.zero _ (by omega : x+G.r-G.A-G.r < 0),sub_zero] at g
  convert ((f.sub v).add e).add g using 1
  ring

theorem propagation (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {z : ℤ} (hz : z < G.A) (b : G.b z = 1)
    {x : ℤ} (hx : x = z+w-G.A) (p : x < G.A) : G.b x = 1 := by
  have f := G.crossing L ht hw hz b hx p
  by_contra e
  have a := (G.le_one x).lt_of_ne e
  have y := G.nn (x+G.r-G.A)
  have u := f.pos (mul_pos G.a0 (by linarith))
  rcases lt_or_ge G.t G.r with l|l
  · have v := G.edge_small L ht l
    have q := G.le_one (x+G.r-G.A)
    have h : 1-G.b x+G.b (x+G.r-G.A) ≤ 1+1 := by linarith [G.nn x]
    linarith [mul_le_mul_of_nonneg_left h G.a0.le]
  · rcases G.early (x+G.r-G.A) (by omega) with h|h
    · rw [h,add_zero] at u
      linarith [mul_nonneg G.a0.le (G.nn x),G.a1]
    · have z' := G.tip_unit G.lo
      rw [G.first_tip] at z'
      have r := G.r0
      have m := G.A_ge
      have t := G.sat h z' G.lo (by omega)
      rw [show x+G.r-G.A+(G.A-G.r)-0=x by omega] at t
      rw [t,h] at f
      apply L.not_twice
      convert f using 1
      ring

end Game

end Lighter

/-! A full weight cannot precede a unit by j exceptional shifts with
1 ≤ j ≤ d inside the initial interval. Transfer the stopping point to
the next run to obtain a lower bound on the gap between starts. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem X_clear (hs : Mirror G.U G.m = G.U) {x : ℤ} (h : x < G.A)
    (b : G.b x = 1) {j : ℕ} (hj : j < L.d) {u : ℤ} (hu : u ∈ G.U) (n : u ≠ 0) :
    G.X L (j+1) (x-u) = 0 := by
  induction j generalizing u with
  | zero =>
    rw [G.X_one]
    exact G.P_zero L 0 (by simpa using G.sat b G.lo hu n.symm)
  | succ j ih =>
    suffices ∀ N : ℕ, ∀ w ∈ G.U, w ≠ 0 → x-w < N → G.X L (j+1+1) (x-w) = 0 from
      this (x-u+1).toNat _ hu n (by omega)
    intro N
    induction N with
    | zero =>
      intro w _ _ hw
      exact G.X_floor L _ _ (by omega)
    | succ N prev =>
      intro w hw hne hN
      have q := ih (by omega) hw hne
      rw [G.X_step L hj,roll_head G.lo] at q
      · exact q
      · intro v hv nv
        have pv := G.u0 hv
        have pw := G.u0 hw
        rw [show x-w-v=x-(w+v) by omega]
        by_cases l : w+v < G.A
        · exact prev _ (G.sum_unit hs hw hv l) (by omega) (by omega)
        exact G.X_floor L _ _ (by omega)

theorem X_full (hs : Mirror G.U G.m = G.U) {x : ℤ} (h : x < G.A)
    (b : G.b x = 1) {j : ℕ} (hj : j < L.d) : G.X L (j+1) x = 1 := by
  induction j with
  | zero => rw [G.X_one,P,b,L.initial]
  | succ j ih =>
    have y := ih (by omega)
    rw [G.X_step L hj,roll_head G.lo] at y
    · exact y
    exact fun _ hu ne => G.X_clear L hs h b hj hu ne

include L

theorem gap_size (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {k : ℕ} (hd : L.Departure k) : G.A+3*G.t ≤ w := by
  obtain ⟨j,p,l,b⟩ := G.stop_index L ht
  have near := G.near L ht hd
  have m := G.sum_eq
  have u := G.span L ht
  have a := G.A_ge
  have q : j ≤ k := by
    by_contra! bad
    have y := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ j by omega) G.t0.le
    rw [add_mul,one_mul] at y
    omega
  have d := hd.hi
  have x := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ j by omega) G.t0.le
  by_contra! no
  have hx : w-j*G.t < G.A := by omega
  have hz : G.A-j*G.t < G.A := sub_lt_self _ (mul_pos (by omega) G.t0)
  have r := G.propagation L ht hw hz b (by omega : w-j*G.t=G.A-j*G.t+w-G.A) hx
  have y : j-1 < L.d := by omega
  have t := G.X_full L (G.symmetry L ht) hx r y
  have f := G.X_vanish L y (i := w-j*G.t) (by
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,
        show w-(j:ℤ)*G.t+((j:ℤ)-1)*G.t=w-G.t by ring]
    exact G.mute (G.vu hw.mem))
  exact one_ne_zero (t.symm.trans f)

end Game

end Lighter

/-! A second count with the enlarged first gap closes the comparison.
The early comparison requires more starts than can be packed into the
active interval. In the late comparison the whole pattern is too long. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

include L

theorem pack_from_second (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {T : Finset ℤ} (t : T ⊆ G.V) (c : 2 ≤ T.card) {b : ℤ} (h : ∀ u ∈ T, u ≤ b) :
    w + ((T.card:ℤ)-2)*G.A ≤ b := by
  have n : (T.erase 0).card+1 ≥ T.card := by
    by_cases z : 0 ∈ T
    · rw [card_erase_of_mem z];omega
    rw [erase_eq_of_notMem z];omega
  have p := Finset.card_pos.mp (show 0 < (T.erase 0).card by omega)
  have l : ∀ v ∈ T.erase 0, w ≤ v := by
    intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact hw.min v (t hv) ((G.u0 (G.vu (t hv))).lt_of_ne ne.symm)
  have a := packed p l (fun _ hv => h _ (mem_of_mem_erase hv)) (d := G.A)
    (fun _ hv _ hz g => (G.pack L ht (t (mem_of_mem_erase hv)) (t (mem_of_mem_erase hz)) g).le)
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by omega) G.A_pos.le) _) a

theorem late (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) : G.s ≤ k*G.t := by
  by_contra! p
  obtain ⟨w,hw⟩ := G.has_second L ht
  obtain ⟨l,z⟩ := G.early_starts L ht hd p
  let T := G.activeSet G.V (k*G.t+G.r)
  have m : (k:ℝ) ≤ T.card+2 := by
    unfold T
    linarith [(G.J_bit L (G.symmetry L ht) (k*G.t+G.r-G.s)).le]
  have b : k ≤ T.card+2 := by exact_mod_cast m
  have q := G.pack_from_second L ht hw (T := T) (filter_subset _ _) (by omega)
    (b := k*G.t+G.r-G.t) (fun _ hv => (mem_filter.mp hv).2)
  have gap := G.gap_size L ht hw hd
  have a := mul_le_mul_of_nonneg_right (show (k:ℤ)-4 ≤ (T.card:ℤ)-2 by omega) G.A_pos.le
  have u := mul_le_mul_of_nonneg_left
    (show G.t ≤ G.A by have := G.long_run L ht;have := G.t0;omega)
    (by omega : (0:ℤ) ≤ (k:ℤ)-4)
  linarith only [q,gap,a,u,G.A_ge,G.r0]

theorem impossible_forward (ht : G.t < G.s) : False := by
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  obtain ⟨w,hw⟩ := G.has_second L ht
  have c := G.c2 L ht
  have m := G.budget L ht hd
  have e := G.late L ht hd
  have p := G.pack_from_second L ht hw (T := G.V) (Finset.Subset.refl _) c
    (b := G.m+G.r-G.A) (fun _ h => by have := G.v_bound L ht h;omega)
  have l := G.long_run L ht
  have q := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ 2*G.V.card+2 by omega) G.t0.le
  have y := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ G.V.card by omega)
    (show 0 ≤ G.A-2*G.t by have := G.t0;omega)
  linarith only [q,p,y,G.A_ge,G.sum_eq,e,G.gap_size L ht hw hd,l,G.t0]

omit L in
include G in
theorem impossible : False := by
  obtain ⟨F,h⟩ := G.orient
  obtain ⟨R⟩ := F.law
  exact F.impossible_forward R h

end Game

end Lighter
