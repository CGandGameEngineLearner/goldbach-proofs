import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Positions

/-! Starts and ends of runs. Subtracting at distance r cancels all internal
entries, retaining only the two boundary terms of each run. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def V := G.U.filter (fun u => u-G.r ∉ G.U)
def E := G.U.filter (fun u => u+G.r ∉ G.U)

theorem start_iff {v : ℤ} : v ∈ G.V ↔ v ∈ G.U ∧ v-G.r ∉ G.U := mem_filter
theorem end_iff {v : ℤ} : v ∈ G.E ↔ v ∈ G.U ∧ v+G.r ∉ G.U := mem_filter
theorem vu {v : ℤ} (h : v ∈ G.V) : v ∈ G.U := (G.start_iff.mp h).1
theorem eu {v : ℤ} (h : v ∈ G.E) : v ∈ G.U := (G.end_iff.mp h).1

theorem v0 : 0 ∈ G.V := G.start_iff.mpr ⟨G.lo,fun h => by have := G.u0 h; have := G.r0;omega⟩
theorem em : G.m ∈ G.E := G.end_iff.mpr ⟨G.hi,fun h => by have := G.um h;have := G.r0;omega⟩
theorem card_pos : 1 ≤ G.V.card := Finset.card_pos.mpr ⟨_,G.v0⟩

theorem start_reflect (hs : Mirror G.U G.m = G.U) {v : ℤ} :
    G.m-v ∈ G.V ↔ v ∈ G.E := by
  rw [G.start_iff,G.end_iff,show G.m-v-G.r=G.m-(v+G.r) by omega]
  simp only [← mem_mirror,hs]

theorem VE (hs : Mirror G.U G.m = G.U) : Mirror G.V G.m = G.E := by
  ext i;rw [mem_mirror,G.start_reflect hs]

theorem same_card (hs : Mirror G.U G.m = G.U) : G.E.card = G.V.card := by
  rw [← G.VE hs,Mirror,card_image_of_injective]
  intro u v e
  dsimp at e
  omega

theorem boundary (f : Row) (n : ℤ) :
    roll G.U f (n+G.r) - roll G.U f n = roll G.V f (n+G.r) - roll G.E f n := by
  have a : (∑ u ∈ G.U.filter (fun u => u-G.r ∈ G.U), f (n+G.r-u)) =
      ∑ u ∈ G.U.filter (fun u => u+G.r ∈ G.U), f (n-u) := by
    refine sum_bij (fun u _ => u-G.r) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨p,q⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨q,by simpa using p⟩
    · intro u _ v _ h; omega
    · intro v hv
      obtain ⟨p,q⟩ := mem_filter.mp hv
      exact ⟨v+G.r,mem_filter.mpr ⟨q, by simpa using p⟩,by omega⟩
    · intro u _
      rw [show n+G.r-u=n-(u-G.r) by omega]
  unfold V E roll
  have b := sum_filter_add_sum_filter_not G.U (fun u => u-G.r ∈ G.U) (fun u => f (n+G.r-u))
  have c := sum_filter_add_sum_filter_not G.U (fun u => u+G.r ∈ G.U) (fun u => f (n-u))
  rw [← b,← c,a]
  ring

theorem Z_range (ht : G.t < G.s) (i : ℤ) : -1 ≤ G.Z L i ∧ G.Z L i ≤ 1 := by
  have b := G.J_bit L (G.symmetry L ht) i
  have c := G.bit i
  rw [Z]
  constructor <;> linarith [b.le,b.ge,c.le,c.ge]

theorem roll_range (ht : G.t < G.s) (F : Finset ℤ) (i : ℤ) :
    -(F.card:ℝ) ≤ roll F (G.Z L) i ∧ roll F (G.Z L) i ≤ F.card := by
  constructor
  · simpa [roll] using sum_le_sum (s := F) (f := fun _ => (-1:ℝ))
      (g := fun u => G.Z L (i-u)) (fun _ _ => (G.Z_range L ht _).1)
  · simpa [roll] using sum_le_sum (s := F) (f := fun u => G.Z L (i-u))
      (g := fun _ => (1:ℝ)) (fun _ _ => (G.Z_range L ht _).2)

theorem axis_pre {k : ℕ} (hd : L.Departure k) {u : ℤ} (hu : u ∈ G.U) :
    G.C (k*G.t+u-G.t) = 1 := by
  have e := hd.lo
  rw [show (k:ℤ)*G.t+u-G.t=↑(k-1:ℕ)*G.t+u by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one];ring]
  exact G.on_block (G.active L (by have := hd.hi;omega)) hu

theorem depart_bounds (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) :
    3 ≤ k ∧ (k = 3 → 1 ≤ L.diff k) := by
  have a := hd.lo
  have n := hd.ne
  have b : k ≠ 2 := by intro h;rw [h,G.e2 L ht,G.e1 L ht] at n;exact n rfl
  refine ⟨by omega,fun eq => (L.diff_int k).pos (lt_of_le_of_ne ?_ hd.nonzero.symm)⟩
  rw [hd.coeff,eq,G.e1 L ht]
  exact sub_nonneg.mpr (G.e3 L ht)

theorem boundary_eq (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) :
    ((k:ℝ)-1+G.J L (k*G.t+G.r-k*G.s)) * L.diff k =
      roll G.V (G.Z L) (k*G.t+G.r) - roll G.E (G.Z L) (k*G.t) +
        G.J L (k*G.t-G.s) - G.J L (k*G.t+G.r-G.s) := by
  have a := G.D_first L ht hd
  have b := G.D_r L ht (G.rs ht (G.symmetry L ht) (G.many L ht)) hd
  have c := G.axis_pre L hd G.lo
  rw [add_zero] at c
  rw [G.D_one L (G.e1 L ht),c] at a
  rw [G.D_one L (G.e1 L ht),G.axis_pre L hd G.ru,G.e1 L ht] at b
  linarith only [a,b,G.boundary (G.Z L) (k*G.t)]

theorem budget (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) :
    k ≤ 2*G.V.card+2 := by
  have hs := G.symmetry L ht
  have b := G.boundary_eq L ht hd
  have v := G.roll_range L ht G.V (k*G.t+G.r)
  have e := G.roll_range L ht G.E (k*G.t)
  rw [G.same_card hs] at e
  have p := G.J_bit L hs (k*G.t-G.s)
  have q := G.J_bit L hs (k*G.t+G.r-G.s)
  have u := (G.J_bit L hs (k*G.t+G.r-k*G.s)).ge
  have l : (2:ℝ) ≤ k := by exact_mod_cast hd.lo
  have y : (0:ℝ) ≤ k-1+G.J L (k*G.t+G.r-k*G.s) := by linarith
  suffices (k:ℝ) ≤ 2*G.V.card+2 by exact_mod_cast this
  rcases lt_or_gt_of_ne hd.nonzero with f|f
  · have z := mul_le_mul_of_nonneg_left ((L.diff_int k).neg f) y
    linarith [v.1,e.2,p.ge,q.le]
  · have z := mul_le_mul_of_nonneg_left ((L.diff_int k).pos f) y
    linarith [v.2,e.1,p.le,q.ge]

end Game

end Lighter

/-! Exclude a single run of units by cancellation at its two ends, following twinheterodox, Theorem 1. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem one_run (hs : Mirror G.U G.m = G.U) (h : G.V = {0}) (f : Row) (i : ℤ) :
    roll G.U f i - roll G.U f (i-G.r) = f i - f (i-G.r-G.m) := by
  have a := G.boundary f (i-G.r)
  rw [sub_add_cancel,← G.VE hs,h] at a
  simpa [roll,Mirror] using a

theorem p1_at (ht : G.t < G.s) (h : G.V = {0})
    (b : G.b (G.t-2*G.δ) = 1) : G.W2 L = 1 := by
  have p := G.delta_pos ht
  have q := G.r0
  have hm := G.sum_eq
  have e := G.one_run (G.symmetry L ht) h (G.P L 1) (2*G.t-2*G.δ)
  have c := G.sat b G.lo G.ru q.ne
  rw [add_zero] at c
  rw [G.P_succ L (j := 0) L.big,G.P_succ L (j := 0) L.big,
    show 2*G.t-2*G.δ-G.t=G.t-2*G.δ by omega,
    show 2*G.t-2*G.δ-G.r-G.t=G.t-2*G.δ-G.r by omega,
    G.low_P L (by omega), G.P_zero L 0 c,
    G.P_zero L 1 (G.zero _ (by omega : 2*G.t-2*G.δ-G.r-G.m < 0)),b,sub_zero,sub_zero] at e
  exact e.symm

theorem no_gain (ht : G.t < G.s) (h : G.V = {0}) :
    G.Z L (4*G.t-G.m) ≤ 0 := by
  by_contra! p
  have hs := G.symmetry L ht
  have hm := G.sum_eq
  have d : G.δ = G.s-G.t := rfl
  have j := G.J_bit L hs (4*G.t-G.m)
  have c := G.bit (4*G.t-G.m)
  rw [Z] at p
  have n := c.empty (by linarith [j.le])
  have b := j.full (by linarith [c.ge])
  rw [G.J_tail,G.X_head,n,G.missing_light n,map_zero,sub_zero,add_zero,
    G.K1 L ht (by omega), show 4*G.t-G.m-G.s=G.t-2*G.δ by omega,G.low_P L (by omega)] at b
  have f := G.W2_bound L ht
  rw [G.p1_at L ht h b] at f
  norm_num at f

theorem single_eq (ht : G.t < G.s) (h : G.V = {0}) {k : ℕ} (hd : L.Departure k) :
    ((k:ℝ)-1+G.J L (k*G.t+G.r-k*G.s)) * L.diff k =
      G.J L (k*G.t+G.r) - 1 - G.Z L (k*G.t-G.m) +
        G.J L (k*G.t-G.s) - G.J L (k*G.t+G.r-G.s) := by
  have e := G.boundary_eq L ht hd
  rw [← G.VE (G.symmetry L ht), h] at e
  simp only [Mirror,image_singleton,roll,sum_singleton,sub_zero] at e
  rwa [show G.Z L (k*G.t+G.r) = G.J L (k*G.t+G.r) - G.C (k*G.t+G.r) from rfl,G.on_block (G.active L hd.hi) G.ru] at e

include L in
theorem multiple (ht : G.t < G.s) : G.V ≠ {0} := by
  intro h
  have hs := G.symmetry L ht
  have hm := G.sum_eq
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  have t := G.budget L ht hd
  rw [h,card_singleton] at t
  obtain ⟨hk,fl⟩ := G.depart_bounds L ht hd
  have c : G.Z L (k*G.t-G.m) ≤ 0 := by
    rcases (show k=3 ∨ k=4 by omega) with h3|h4
    · exact (G.Z_early L ht (by rw [h3];norm_num;omega)).le
    · rw [h4];norm_num;exact G.no_gain L ht h
  have low : (3:ℝ) ≤ k := by exact_mod_cast hk
  have b := G.single_eq L ht h hd
  have j := G.J_bit L hs (k*G.t+G.r)
  have p := G.J_bit L hs (k*G.t-G.s)
  have q := G.J_bit L hs (k*G.t+G.r-G.s)
  have u := (G.J_bit L hs (k*G.t+G.r-k*G.s)).ge
  have y : (0:ℝ) ≤ k-1+G.J L (k*G.t+G.r-k*G.s) := by linarith
  rcases lt_or_gt_of_ne hd.nonzero with f|f
  · have x : k ≠ 3 := by intro h3; linarith [fl h3]
    have z := mul_le_mul_of_nonneg_left ((L.diff_int k).neg f) y
    have v : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    linarith [j.ge,p.ge,q.le]
  · have z := mul_le_mul_of_nonneg_left ((L.diff_int k).pos f) y
    rcases eq_or_ne k 3 with h3|h3
    · have x : G.Z L (k*G.t-G.m) = 0 := G.Z_early L ht (by rw [h3];norm_num;omega)
      linarith [j.le,p.le,q.ge]
    · have v : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
      linarith [j.le,p.le,q.ge,(G.Z_range L ht (k*G.t-G.m)).1]

include L in
theorem c2 (ht : G.t < G.s) : 2 ≤ G.V.card := by
  by_contra! h
  obtain ⟨v,hv⟩ := card_eq_one.mp (show G.V.card = 1 by have := G.card_pos; omega)
  have p := G.v0
  rw [hv,mem_singleton] at p
  exact G.multiple L ht (by rwa [p])

end Game

end Lighter

/-! Runs start immediately after missing predecessors. Their widths include the exit step. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

theorem stop_exists (v : ℤ) : ∃ n : ℕ, v+(n:ℤ)*G.r ∉ G.U := by
  refine ⟨(G.m-v+1).toNat,fun h => ?_⟩
  have p := G.um h
  have a := le_mul_of_one_le_right (Int.natCast_nonneg (G.m-v+1).toNat)
    (show 1 ≤ G.r by have := G.r0;omega)
  omega

def q (v : ℤ) : ℕ := Nat.find (G.stop_exists v)
def width (v : ℤ) : ℤ := G.q v * G.r
def tip (v : ℤ) : ℤ := v+G.width v-G.r
def A := G.width 0

theorem stop_run (v : ℤ) : v+G.width v ∉ G.U := Nat.find_spec (G.stop_exists v)
theorem in_run {v : ℤ} {j : ℕ} (h : j < G.q v) : v+j*G.r ∈ G.U :=
  not_not.mp (Nat.find_min (G.stop_exists v) h)

theorem q_pos {v : ℤ} (h : v ∈ G.U) : 1 ≤ G.q v := by
  have a := G.stop_run v
  by_contra! e
  exact a (by simpa [width,show G.q v=0 by omega] using h)

theorem width_ge {v : ℤ} (h : v ∈ G.U) : G.r ≤ G.width v :=
  le_mul_of_one_le_left G.r0.le (by have := G.q_pos h; omega)

theorem width_pos {v : ℤ} (h : v ∈ G.U) : 0 < G.width v :=
  G.r0.trans_le (G.width_ge h)

theorem A_ge : 2*G.r ≤ G.A := by
  have q := G.q_pos G.lo
  have e : 2 ≤ G.q 0 := by
    by_contra! h
    have b := G.stop_run 0
    exact b (by simpa [width,show G.q 0 = 1 by omega] using G.ru)
  exact mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ G.q 0) G.r0.le

theorem A_pos : 0 < G.A := G.width_pos G.lo

theorem tip_le {v : ℤ} (h : v ∈ G.U) : v ≤ G.tip v := by
  unfold tip;have := G.width_ge h;omega

theorem tip_end {v : ℤ} (h : v ∈ G.U) : G.tip v ∈ G.E := by
  have p := G.q_pos h
  apply G.end_iff.mpr
  rw [tip,sub_add_cancel]
  refine ⟨?_,G.stop_run _⟩
  have e := G.in_run (by omega : G.q v - 1 < G.q v)
  rw [Nat.cast_sub p,Nat.cast_one,sub_mul,one_mul,← add_sub_assoc] at e
  exact e

theorem tip_unit {v : ℤ} (h : v ∈ G.U) : G.tip v ∈ G.U := G.eu (G.tip_end h)

theorem apart (hs : Mirror G.U G.m = G.U) {v w : ℤ} (hv : v ∈ G.U)
    (hw : w ∈ G.V) (h : v < w) : v+G.width v < w := by
  have t (j : ℕ) (hj : j < G.q v) : v+j*G.r < w := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have a := G.steps hs (G.in_run (by omega : j < G.q v)) (G.vu hw) (ih (by omega))
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      refine a.lt_of_ne fun e => (G.start_iff.mp hw).2 ?_
      rw [← e,add_sub_cancel_right]
      exact G.in_run (by omega)
  have p := G.q_pos hv
  have l := t (G.q v-1) (by omega)
  rw [Nat.cast_sub p,Nat.cast_one,sub_mul,one_mul,← add_sub_assoc] at l
  have a := G.steps hs (G.tip_unit hv) (G.vu hw) l
  rw [tip, sub_add_cancel] at a
  exact a.lt_of_ne (fun e => G.stop_run v (e.symm ▸ G.vu hw))

theorem tip_lt (hs : Mirror G.U G.m = G.U) {v w : ℤ} (hv : v ∈ G.V)
    (hw : w ∈ G.V) (h : v < w) : G.tip v < w := by
  have := G.apart hs (G.vu hv) hw h
  unfold tip
  have := G.r0
  omega

theorem unroll (hs : Mirror G.U G.m = G.U) {v : ℤ} (hv : v ∈ G.V) :
    G.m-G.tip v ∈ G.V ∧ G.width (G.m-G.tip v) = G.width v := by
  let w := G.m-G.tip v
  refine ⟨(G.start_reflect hs).mpr (G.tip_end (G.vu hv)),?_⟩
  have p := G.q_pos (G.vu hv)
  have e : w+G.width v=G.m-(v-G.r) := by unfold w tip;omega
  have b : w+G.width v ∉ G.U := fun h => (G.start_iff.mp hv).2 (by
    rw [e] at h
    simpa using G.opposite hs h)
  have u : G.q w ≤ G.q v := le_of_not_gt fun h => b (G.in_run h)
  have a : G.q v ≤ G.q w := by
    by_contra! h
    have q := G.in_run (by omega : G.q v-1-G.q w < G.q v)
    apply G.stop_run w
    have r := G.opposite hs q
    rw [Nat.cast_sub (by omega : G.q w ≤ G.q v-1),Nat.cast_sub p,Nat.cast_one] at r
    have t : w+G.width w=G.m-(v+(↑(G.q v)-(1:ℤ)-↑(G.q w))*G.r) := by
      dsimp [w,tip,width]
      ring
    rwa [t]
  change G.width w = _
  rw [width,u.antisymm a]
  rfl

theorem back {v : ℤ} (hs : Mirror G.U G.m = G.U) (hv : v ∈ G.V) :
    G.tip (G.m-G.tip v) = G.m-v := by
  rw [tip,(G.unroll hs hv).2,tip];omega

theorem ends (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.E) :
    ∃ v ∈ G.V, G.tip v = u := by
  have p := (G.start_reflect hs).mpr hu
  exact ⟨_,(G.unroll hs p).1,by rw [G.back hs p];omega⟩

theorem first_tip : G.tip 0 = G.A-G.r := by simp [tip,A]

end Game

end Lighter

/-! Remove the diagonal of the unit matrix translated by r. The remaining
mass in an end row all lies in columns indexed by starts. This is the
first grouping in OpenAI Codex and Cinna Davis, Translated supports (2026). -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

def residual (u v : ℤ) := if v < u then G.b (G.t+G.r+u-v) else 0

theorem res_nonneg (u v : ℤ) : 0 ≤ G.residual u v := by
  unfold residual;split
  · exact G.nn _
  · exact le_rfl

theorem outer_zero (hs : Mirror G.U G.m = G.U) {u v : ℤ} (hu : u ∈ G.E)
    (hv : v ∈ G.U) (h : u < v) : G.b (G.t+G.r+u-v) = 0 := by
  have e : u+G.r < v := (G.steps hs (G.eu hu) hv h).lt_of_ne
    (fun p => (G.end_iff.mp hu).2 (p.symm ▸ hv))
  have c := (G.pair (G.t+G.r+u) (G.eu hu) hv h.ne).trans ((G.part _).trans (G.bit _).le)
  rw [add_sub_cancel_right,G.gap_weight hs] at c
  exact (G.early _ (by omega)).empty (by linarith [G.a0])

theorem res_support (hs : Mirror G.U G.m = G.U) {u v : ℤ} (hu : u ∈ G.E)
    (hv : v ∈ G.U) (h : v ∉ G.V) : G.residual u v = 0 := by
  unfold residual
  split
  · rename_i p
    have e : v-G.r ∈ G.U := not_not.mp fun z => h (G.start_iff.mpr ⟨hv,z⟩)
    rw [show G.t+G.r+u-v=G.t+u-(v-G.r) by omega]
    exact G.skip_weight hs e hv (G.eu hu) (by have := G.r0;omega) p
  · rfl

theorem res_row (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.E) :
    ∑ v ∈ G.V, G.residual u v = 1-G.a-G.a*G.b (u+G.r) := by
  have h := G.on_block (show 0 < G.b (G.t+G.r) by rw [G.gap_weight hs];exact G.a0) (G.eu hu)
  rw [C,roll,← add_sum_erase _ _ (G.eu hu),add_sub_cancel_right,G.gap_weight hs,
    show G.t+G.r+u-G.t=u+G.r by omega] at h
  have s : ∑ v ∈ G.V, G.residual u v = ∑ v ∈ G.U, G.residual u v :=
    sum_subset (fun _ hv => G.vu hv) (fun _ hv hn => G.res_support hs hu hv hn)
  have e : ∑ v ∈ G.U.erase u, G.residual u v =
      ∑ v ∈ G.U.erase u, G.b (G.t+G.r+u-v) := by
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    rcases lt_or_gt_of_ne ne with p|p
    · simp [residual,p]
    · simp [residual,p.not_gt,G.outer_zero hs hu hv p]
  rw [s,← add_sum_erase _ _ (G.eu hu),e,show G.residual u u=0 by simp [residual]]
  linarith

theorem res_column (hs : Mirror G.U G.m = G.U) {v : ℤ} (hv : v ∈ G.V) :
    ∑ u ∈ G.E, G.residual u v ≤ 1-G.a := by
  have e : G.m-v ∈ G.E := (G.start_reflect hs).mp (by simpa using hv)
  rw [← G.VE hs,mirror_sum G.V G.m (fun u => G.residual u v)]
  have h : ∑ w ∈ G.V, G.residual (G.m-w) v = ∑ w ∈ G.V, G.residual (G.m-v) w := by
    refine sum_congr rfl fun w _ => ?_
    simp only [residual,show G.t+G.r+(G.m-w)-v=G.t+G.r+(G.m-v)-w by omega,
      show v < G.m-w ↔ w < G.m-v by omega]
  rw [h,G.res_row hs e]
  exact sub_le_self _ (mul_nonneg G.a0.le (G.nn _))

theorem exit_mass (hs : Mirror G.U G.m = G.U) :
    ∑ u ∈ G.E, G.b (u+G.r) ≤ 1 := by
  apply le_trans (b := ∑ u ∈ G.U, G.b (u+G.r))
  · exact sum_le_sum_of_subset_of_nonneg (fun _ h => G.eu h) (fun _ _ _ => G.nn _)
  · have h := (G.part (G.m+G.r)).trans (G.bit _).le
    rw [G.reflect_roll hs] at h
    simpa only [add_comm G.r] using h

theorem exit_eq (hs : Mirror G.U G.m = G.U) :
    G.b (G.t+G.A) = 1-G.a-G.a*G.b G.A := by
  have h := G.res_row hs (G.tip_end G.lo)
  have r := G.r0
  have p := G.A_ge
  rw [sum_eq_single_of_mem 0 G.v0] at h
  · rw [G.first_tip,sub_add_cancel,residual,ite_eq_left (by omega),
        show G.t+G.r+(G.A-G.r)-0=G.t+G.A by omega] at h
    exact h
  · intro v hv hn
    have l := G.tip_lt hs G.v0 hv (by have := G.u0 (G.vu hv);omega)
    simp [residual,l.not_gt]

theorem short_empty (hs : Mirror G.U G.m = G.U) {v : ℤ} (_hv : v ∈ G.V)
    (h : G.width v < G.A) : G.residual (G.tip v) v = 0 := by
  unfold residual
  split
  · rename_i l
    have q : G.q v < G.q 0 :=
      lt_of_not_ge fun e => h.not_ge (mul_le_mul_of_nonneg_right (show (G.q 0:ℤ) ≤ G.q v by exact_mod_cast e) G.r0.le)
    have y : G.width v ∈ G.U := by simpa [width] using G.in_run q
    have p : G.r < G.width v := by unfold tip at l;omega
    rw [show G.t+G.r+G.tip v-v=G.t+G.width v by unfold tip;omega]
    exact G.upper_gap hs y p
  · rfl

theorem long_empty (hs : Mirror G.U G.m = G.U) {v : ℤ} (hv : v ∈ G.V)
    (h : G.A < G.width v) : G.b (G.t+G.A) = 0 := by
  have q : G.q 0 < G.q v :=
    lt_of_not_ge fun e => h.not_ge (mul_le_mul_of_nonneg_right (show (G.q v:ℤ) ≤ G.q 0 by exact_mod_cast e) G.r0.le)
  have n : v+G.A ∈ G.U := G.in_run q
  have w : v+G.r ∈ G.U := by
    simpa using G.in_run (show 1 < G.q v by have := G.q_pos G.lo;omega)
  rw [show G.t+G.A=G.t+(v+G.A)-v by omega]
  exact G.step_skip hs (G.vu hv) w n (by have := G.r0;have := G.A_ge;omega)

end Game

end Lighter

/-! A short run creates a deficit of one column among all runs through that one. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

theorem short_support (hs : Mirror G.U G.m = G.U) {w : ℤ} (hw : w ∈ G.V)
    (h : G.width w < G.A) {u v : ℤ} (hu : u ∈ G.E) (p : u ≤ G.tip w)
    (hv : v ∈ G.V) (q : w ≤ v) : G.residual u v = 0 := by
  rcases q.eq_or_lt with eq|lt
  · subst v
    rcases p.eq_or_lt with eq|lt
    · subst u;exact G.short_empty hs hw h
    obtain ⟨y,hy,rfl⟩ := G.ends hs hu
    rcases lt_trichotomy y w with e|e|e
    · simp [residual,(G.tip_lt hs hy hw e).not_gt]
    · subst y;omega
    · have := G.tip_lt hs hw hy e
      have := G.tip_le (G.vu hy)
      omega
  · have := G.tip_lt hs hw hv lt
    simp [residual,show ¬ v < u by omega]

theorem short_card (hs : Mirror G.U G.m = G.U) {w : ℤ} (hw : w ∈ G.V) :
    (G.E.filter (· ≤ G.tip w)).card = (G.V.filter (· < w)).card + 1 := by
  have e : G.V.filter (· ≤ w) = insert w (G.V.filter (· < w)) := by
    ext v
    simp only [mem_filter,mem_insert]
    by_cases p : v = w
    · simp [p,hw]
    · simp [p,le_iff_lt_or_eq]
  have t : (G.V.filter (· ≤ w)).card = (G.E.filter (· ≤ G.tip w)).card := by
    refine card_bij (fun v _ => G.tip v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv,h⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨G.tip_end (G.vu hv),?_⟩
      rcases h.eq_or_lt with rfl|p
      · exact le_rfl
      · exact (G.tip_lt hs hv hw p).le.trans (G.tip_le (G.vu hw))
    · intro a ha b hb hab
      have x := (mem_filter.mp ha).1
      have y := (mem_filter.mp hb).1
      rcases lt_trichotomy a b with p|p|p
      · have := G.tip_lt hs x y p;have := G.tip_le (G.vu y);omega
      · exact p
      · have := G.tip_lt hs y x p;have := G.tip_le (G.vu x);omega
    · intro u hu
      obtain ⟨hu,h⟩ := mem_filter.mp hu
      obtain ⟨v,hv,rfl⟩ := G.ends hs hu
      refine ⟨v,mem_filter.mpr ⟨hv,?_⟩,rfl⟩
      by_contra! bad
      have := G.tip_lt hs hw hv bad
      have := G.tip_le (G.vu hv)
      omega
  rw [← t, e,card_insert_of_notMem (by simp)]

theorem deficit (hs : Mirror G.U G.m = G.U) {w : ℤ} (hw : w ∈ G.V)
    (h : G.width w < G.A) : 1-G.a ≤ G.a := by
  let I := G.E.filter (· ≤ G.tip w)
  let J := G.V.filter (· < w)
  have iU : I ⊆ G.E := filter_subset _ _
  have jV : J ⊆ G.V := filter_subset _ _
  have ix : (I.card:ℝ) = J.card+1 := by exact_mod_cast G.short_card hs hw
  have x : ∑ u ∈ I, G.b (u+G.r) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg iU (fun _ _ _ => G.nn _)).trans (G.exit_mass hs)
  have y : ∑ u ∈ I, ∑ v ∈ J, G.residual u v ≤ ∑ _v ∈ J, (1-G.a) := by
    rw [sum_comm]
    exact sum_le_sum fun v hv =>
      (sum_le_sum_of_subset_of_nonneg iU (fun _ _ _ => G.res_nonneg _ v)).trans
        (G.res_column hs (jV hv))
  have t : ∑ u ∈ I, ∑ v ∈ J, G.residual u v = ∑ u ∈ I, (1-G.a-G.a*G.b (u+G.r)) := by
    refine sum_congr rfl fun u hu => ?_
    rw [← G.res_row hs (iU hu)]
    apply sum_subset jV
    exact fun v hv hn => G.short_support hs hw h (iU hu) (mem_filter.mp hu).2 hv
      (le_of_not_gt (fun g => hn (mem_filter.mpr ⟨hv,g⟩)))
  rw [t,sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ix] at y
  linarith only [y,mul_le_mul_of_nonneg_left x G.a0.le]

theorem diagonal_full (hs : Mirror G.U G.m = G.U) (hz : G.b G.A = 0)
    {v : ℤ} (eq : G.width v = G.A) : G.residual (G.tip v) v = 1-G.a := by
  have p := G.A_ge
  have r := G.r0
  rw [residual,tip,eq,ite_eq_left (by omega),show G.t+G.r+(v+G.A-G.r)-v=G.t+G.A by omega,
    G.exit_eq hs,hz]
  ring

theorem after_full (hs : Mirror G.U G.m = G.U) (hz : G.b G.A = 0)
    {v w : ℤ} (hv : v ∈ G.V) (hw : w ∈ G.V) (lt : v < w)
    (eq : G.width v = G.A) : G.residual (G.tip w) v = 0 := by
  have h := G.res_column hs hv
  have a := G.tip_end (G.vu hv)
  have b := G.tip_end (G.vu hw)
  have t := G.tip_lt hs hv hw lt
  have p := G.tip_le (G.vu hw)
  rw [← add_sum_erase _ _ a,G.diagonal_full hs hz eq] at h
  have c := single_le_sum (f := fun u => G.residual u v) (fun _ _ => G.res_nonneg _ _)
    (mem_erase.mpr ⟨show G.tip w ≠ G.tip v by omega,b⟩)
  exact le_antisymm (by linarith) (G.res_nonneg _ _)

end Game

end Lighter

/-! Conclude the first grouping in the orientation where the exceptional
position is later, then bring it back to the original orientation. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem middle (hs : Mirror G.U G.m = G.U) {v : ℤ} (hv : v ∈ G.V)
    (h : G.width v ≠ G.A) :
    2*G.A < G.m ∧ G.tip v+G.r < G.m := by
  obtain ⟨hz,l⟩ := G.unroll hs G.v0
  have l0 : G.width (G.m-G.tip 0) = G.A := l
  have n : v ≠ G.m-G.tip 0 := fun e => h (by rwa [e])
  have p : v ≠ 0 := fun e => h (by rw [e,A])
  have a := G.apart hs G.lo hv (by have := G.u0 (G.vu hv);omega : 0 < v)
  have b : v < G.m-G.tip 0 := by
    apply lt_of_not_ge
    intro bad
    have w := G.apart hs (G.vu hz) hv (bad.lt_of_ne n.symm)
    rw [l0,G.first_tip] at w
    have := G.um (G.vu hv)
    have := G.r0
    omega
  have c := G.apart hs (G.vu hv) hz b
  rw [G.first_tip] at c
  have q := G.width_ge (G.vu hv)
  change 0+G.A<v at a
  unfold tip
  have := G.A_ge
  have := G.r0
  omega

theorem late_width (hs : Mirror G.U G.m = G.U) (ht : G.m < 2*G.t)
    (e : L.e 1 = 1) (d : 2 < L.d) (v : ℤ) (hv : v ∈ G.V) : G.width v = G.A := by
  let bad := G.V.filter (fun u => G.width u ≠ G.A)
  by_contra hn
  have nb : bad.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩
  let w := bad.min' nb
  obtain ⟨hw,ne⟩ := mem_filter.mp (show w ∈ bad from min'_mem _ nb)
  obtain ⟨p,q⟩ := G.middle hs hw ne
  have a := G.degree_obstruction L e d (i := G.A) (by have := G.A_pos;omega)
  have b := G.exit_eq hs
  have y : 0 < G.b (G.t+G.A) := (G.nn _).lt_of_ne (fun u => a (by linarith))
  have l : G.width w < G.A := ne.lt_or_gt.resolve_right fun u => y.ne' (G.long_empty hs hw u)
  have g := G.deficit hs hw l
  have z : G.b G.A = 0 := (G.early G.A (by omega)).resolve_right (by
    intro h
    rw [h] at b
    linarith)
  have t := G.res_row hs (G.tip_end (G.vu hw))
  rw [sum_eq_zero] at t
  · exact G.degree_obstruction L e d (i := G.tip w+G.r) (by omega) (by linarith)
  · intro u hu
    rcases lt_or_ge u w with j|j
    · have f : G.width u = G.A := not_not.mp fun n =>
        j.not_ge (min'_le bad u (mem_filter.mpr ⟨hu,n⟩))
      exact G.after_full hs z hu hw j f
    exact G.short_support hs hw l (G.tip_end (G.vu hw)) le_rfl hu j

theorem same_r {F : Game} (h : F.U = G.U) : F.r = G.r := by
  exact le_antisymm (F.rmin (by rw [h]; exact G.ru) G.r0.ne')
    (G.rmin (by rw [← h]; exact F.ru) F.r0.ne')

theorem same_V {F : Game} (h : F.U = G.U) : F.V = G.V := by
  unfold V
  rw [G.same_r h,h]

theorem same_width {F : Game} (h : F.U = G.U) (v : ℤ) : F.width v = G.width v := by
  have q : F.q v = G.q v := by
    apply le_antisymm
    · apply le_of_not_gt
      intro e
      have a := F.in_run e
      rw [G.same_r h,h] at a
      exact G.stop_run v a
    · apply le_of_not_gt
      intro e
      have a := G.in_run e
      rw [← G.same_r h,← h] at a
      exact F.stop_run v a
  rw [width,width,q,G.same_r h]

include L in
theorem equal_runs (ht : G.t < G.s) {v : ℤ} (hv : v ∈ G.V) : G.width v = G.A := by
  have hs : G.flip.U = G.U := G.symmetry L ht
  have hf : Mirror G.flip.U G.flip.m = G.flip.U := by
    rw [hs];exact G.symmetry L ht
  have p : G.flip.m < 2*G.flip.t := by change G.m < 2*G.s; have := G.sum_eq;omega
  have e := G.flip.late_width L hf p (G.e1 L ht) (G.deg3 L ht) v (by rwa [G.same_V hs])
  unfold A at e
  rw [G.same_width hs,G.same_width hs] at e
  exact e

end Game

end Lighter
