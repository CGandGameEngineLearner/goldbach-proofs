import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Runs

/-! Geometry of equal runs. A is the first missing multiple of the first distance r. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

structure SecondStart (w : ℤ) : Prop where
  mem : w ∈ G.V
  pos : 0 < w
  min : ∀ v ∈ G.V, 0 < v → w ≤ v

include L in
theorem has_second (ht : G.t < G.s) : ∃ w, G.SecondStart w := by
  have n : (G.V.erase 0).Nonempty := by
    rw [← Finset.card_pos,card_erase_of_mem G.v0]
    have := G.c2 L ht
    omega
  let w := (G.V.erase 0).min' n
  obtain ⟨ne,h⟩ := mem_erase.mp (show w ∈ G.V.erase 0 from min'_mem _ n)
  exact ⟨w,h,(G.u0 (G.vu h)).lt_of_ne ne.symm,
    fun v hv hp => min'_le _ _ (mem_erase.mpr ⟨hp.ne',hv⟩)⟩

theorem unit_before (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U)
    (h : u < G.A) : ∃ j : ℕ, u = j*G.r := by
  suffices ∀ n : ℕ, ∀ v ∈ G.U, v < G.A → v < n → ∃ j : ℕ, v = j*G.r from
    this (u+1).toNat u hu h (by omega)
  intro n
  induction n with
  | zero =>
    intro v hv _ hi
    have := G.u0 hv
    omega
  | succ n ih =>
    intro v hv hl hi
    by_cases p : v = 0
    · exact ⟨0,by simp [p]⟩
    have r := G.r0
    have y : v-G.r ∈ G.U := by
      by_contra f
      have z := G.apart hs G.lo (G.start_iff.mpr ⟨hv,f⟩) ((G.u0 hv).lt_of_ne (Ne.symm p))
      change 0+G.A<v at z
      omega
    obtain ⟨j,e⟩ := ih _ y (by omega) (by omega)
    exact ⟨j+1,by rw [Nat.cast_succ,add_mul,one_mul];omega⟩

theorem in_A {u : ℤ} {j : ℕ} (e : u = j*G.r) (h : u < G.A) : u ∈ G.U := by
  have p : j < G.q 0 := by
    by_contra! n
    have a := mul_le_mul_of_nonneg_right (show (G.q 0:ℤ) ≤ j by exact_mod_cast n) G.r0.le
    exact h.not_ge (by rw [e];exact a)
  simpa [e] using G.in_run p

theorem sum_unit (hs : Mirror G.U G.m = G.U) {u v : ℤ} (hu : u ∈ G.U)
    (hv : v ∈ G.U) (l : u+v < G.A) : u+v ∈ G.U := by
  obtain ⟨j,jh⟩ := G.unit_before hs hu (by have := G.u0 hv;omega)
  obtain ⟨k,kh⟩ := G.unit_before hs hv (by have := G.u0 hu;omega)
  exact G.in_A (j := j+k) (by rw [Nat.cast_add,add_mul,jh,kh]) l

theorem diff_unit (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U)
    (hp : u ≠ 0) (h : u < G.A) : G.A-u ∈ G.U := by
  obtain ⟨j,jh⟩ := G.unit_before hs hu h
  have z : j ≤ G.q 0 := by
    by_contra! n
    have a := mul_lt_mul_of_pos_right (show (G.q 0:ℤ) < j by exact_mod_cast n) G.r0
    exact h.not_ge (by rw [jh];exact a.le)
  apply G.in_A (j := G.q 0-j)
  · rw [Nat.cast_sub z,sub_mul,A,width,jh]
  · have := G.u0 hu;omega

theorem start_gt (hs : Mirror G.U G.m = G.U) {v : ℤ} (hv : v ∈ G.V)
    (h : v ≠ 0) : G.A < v := by
  simpa [A] using G.apart hs G.lo hv ((G.u0 (G.vu hv)).lt_of_ne h.symm)

include L

theorem ends_shift (ht : G.t < G.s) {u : ℤ} : u ∈ G.E ↔ u+G.r-G.A ∈ G.V := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := G.ends (G.symmetry L ht) h
    rwa [tip,G.equal_runs L ht hv,sub_add_cancel,add_sub_cancel_right]
  · intro h
    have e := G.tip_end (G.vu h)
    rw [tip,G.equal_runs L ht h,sub_add_cancel,add_sub_cancel_right] at e
    exact e

theorem end_min (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.E) : G.A ≤ u+G.r := by
  have := G.u0 (G.vu ((G.ends_shift L ht).mp hu))
  omega

theorem pack (ht : G.t < G.s) {v w : ℤ} (hv : v ∈ G.V) (hw : w ∈ G.V)
    (h : v < w) : v+G.A < w := by
  rw [← G.equal_runs L ht hv]
  exact G.apart (G.symmetry L ht) (G.vu hv) hw h

theorem end_pack (ht : G.t < G.s) {v w : ℤ} (hv : v ∈ G.E) (hw : w ∈ G.E)
    (h : v < w) : v+G.A < w := by
  have := G.pack L ht ((G.ends_shift L ht).mp hv) ((G.ends_shift L ht).mp hw) (by omega)
  omega

theorem v_bound (ht : G.t < G.s) {v : ℤ} (hv : v ∈ G.V) : v+G.A-G.r ≤ G.m := by
  have h := G.um (G.tip_unit (G.vu hv))
  rwa [tip, G.equal_runs L ht hv] at h

theorem span (ht : G.t < G.s) : 2*G.A-G.r < G.m := by
  obtain ⟨_,h⟩ := G.has_second L ht
  have := G.v_bound L ht h.mem
  have := G.start_gt (G.symmetry L ht) h.mem h.pos.ne'
  omega

theorem triple (ht : G.t < G.s) : 3*G.r < G.m := by
  have := G.span L ht
  have := G.A_ge
  omega

theorem vnext (ht : G.t < G.s) {v : ℤ} (hv : v ∈ G.V) : v+G.r ∈ G.U := by
  have a : 1 < G.q v := by
    by_contra! h
    have e := G.equal_runs L ht hv
    rw [width, show G.q v = 1 by have := G.q_pos (G.vu hv); omega, Nat.cast_one,one_mul] at e
    have := G.A_ge
    have := G.r0
    omega
  simpa using G.in_run a

theorem gap_next (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w) :
    G.Next (G.A-G.r) w := by
  have hs := G.symmetry L ht
  have a := G.tip_unit G.lo
  rw [G.first_tip] at a
  have p := G.r0
  have b := G.start_gt hs hw.mem hw.pos.ne'
  obtain ⟨v,e,le⟩ := G.next_to a (G.vu hw.mem) (by omega)
  have h : v ∈ G.V := by
    refine G.start_iff.mpr ⟨e.right,fun h => ?_⟩
    have f := e.lt
    have g := G.min_edge hs e
    have y := G.stop_run 0
    rw [zero_add] at y
    have vne : G.A ≠ v := fun t => y (by change G.A ∈ G.U;rw [t]; exact e.right)
    exact e.gap _ h (by omega) (by omega)
  have r := hw.min _ h ((G.u0 a).trans_lt e.lt)
  rwa [← le.antisymm r]

end Game

end Lighter

/-! Moving the entire matrix. The cancellation at the two boundaries shows
integrality above the diagonal for every full partner entry before the first exit. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem shifted_integer (y : ℤ) : Whole
    (roll G.V G.b (G.t+y) - roll G.E G.b (G.t+y-G.r) + G.a*(G.b y-G.b (y-G.r))) := by
  have h := (G.bit (G.t+y)).whole.sub (G.bit (G.t+y-G.r)).whole
  rw [C,C,add_sub_cancel_left,show G.t+y-G.r-G.t=y-G.r by omega] at h
  have e := G.boundary G.b (G.t+y-G.r)
  rw [sub_add_cancel] at e
  rw [← e,mul_sub,sub_add_sub_comm]
  exact h

include L

theorem before_exit (ht : G.t < G.s) {y : ℤ} (hy : y < G.A) :
    Whole (G.b (G.t+y) + G.a*(G.b y-G.b (y-G.r))) := by
  have h := G.shifted_integer y
  have e : Whole (roll G.E G.b (G.t+y-G.r)) := by
    apply Whole.sum
    intro u hu
    exact (G.early _ (by have := G.end_min L ht hu;omega)).whole
  have v : Whole (∑ u ∈ G.V.erase 0, G.b (G.t+y-u)) := by
    apply Whole.sum
    intro u hu
    obtain ⟨ne,p⟩ := mem_erase.mp hu
    exact (G.early _ (by have := G.start_gt (G.symmetry L ht) p ne;omega)).whole
  rw [show roll G.V G.b (G.t+y) =
      G.b (G.t+y) + ∑ u ∈ G.V.erase 0, G.b (G.t+y-u) by
    rw [roll,← add_sum_erase _ _ G.v0,sub_zero]] at h
  convert (h.add e).sub v using 1
  ring

theorem double_zero (ht : G.t < G.s) {z : ℤ} (hz : z < G.A) (b : G.b z = 1)
    {u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (l : u < v) :
    G.b (z+u-v-G.r) = 0 := by
  have p := G.r0
  by_cases a : u-G.r ∈ G.U
  · rw [show z+u-v-G.r=z+(u-G.r)-v by omega]
    exact G.sat b a hv (by omega)
  by_cases c : v+G.r ∈ G.U
  · rw [show z+u-v-G.r=z+u-(v+G.r) by omega]
    exact G.sat b hu c (by omega)
  have f := G.start_iff.mpr ⟨hu,a⟩
  obtain ⟨w,hw,ew⟩ := G.ends (G.symmetry L ht) (G.end_iff.mpr ⟨hv,c⟩)
  have m : u ≤ w := by
    by_contra! e
    have := G.tip_lt (G.symmetry L ht) hw f e
    omega
  rw [tip,G.equal_runs L ht hw] at ew
  exact G.zero _ (by omega)

theorem upper_whole (ht : G.t < G.s) {z : ℤ} (hz : z < G.A) (b : G.b z = 1)
    {u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (l : u < v) :
    Whole (G.b (z+G.t+u-v)) := by
  have h := G.before_exit L ht (by omega : z+u-v < G.A)
  rw [G.sat b hu hv l.ne,G.double_zero L ht hz b hu hv l,sub_zero,mul_zero,add_zero,
    show G.t+(z+u-v)=z+G.t+u-v by omega] at h
  exact h

theorem translated (ht : G.t < G.s) {z : ℤ} (hz : z < G.A) (b : G.b z = 1) :
    G.Clean z := by
  have h := G.extra (show 0 < G.b z by rw [b];norm_num)
  rw [C,add_sub_cancel_right,b,mul_one] at h
  have diag : G.b (z+G.t) = 1-G.a := by
    have e : roll G.U G.b (z+G.t) < 1 := by linarith [G.a0]
    rw [roll_head G.lo] at h
    · linarith
    · intro v hv hv0
      have a := G.upper_whole L ht hz b G.lo hv ((G.u0 hv).lt_of_ne hv0.symm)
      rw [add_zero] at a
      exact (a.lt_one ((G.bound _ hv).trans_lt e)).antisymm (G.nn _)
  refine ⟨b,diag,?_⟩
  intro u v hu hv l
  have p := (G.pair (z+G.t+u) hu hv l.ne).trans ((G.part _).trans (G.bit _).le)
  rw [add_sub_cancel_right,diag] at p
  exact ((G.upper_whole L ht hz b hu hv l).lt_one (by linarith [G.a1])).antisymm (G.nn _)

theorem coupled (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {z : ℤ} (hz : z < G.A) (b : G.b z = 1) :
    G.b (z+G.t+w-(G.A-G.r)) = G.a :=
  G.clean_edge (G.symmetry L ht) (G.translated L ht hz b) (G.gap_next L ht hw)

end Game

end Lighter

/-! The decisive translate. The weight at the exit of the first run can be
neither zero nor one. The comparison uses every unit, even with many runs. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem K_sum (ht : G.t < G.s) {z : ℤ} (p : z+G.t-2*G.s < G.r)
    (q : z+G.t-2*G.s < G.t) :
    G.J L (z+G.t) ≤ ∑ u ∈ G.U, G.K L (z+u) := by
  have m := G.sum_eq
  rw [← G.reflect_roll (G.symmetry L ht),show G.m+z=z+G.t+G.s by omega,
    G.UK3 L ht (by omega),G.X_low L 2 p,G.low_P L q]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (G.e3 L ht)) (G.nn _))

theorem K_sat (ht : G.t < G.s) {z : ℤ} (b : G.b z = 1) {u : ℤ} (hu : u ∈ G.U) :
    G.K L (z+u) ≤ 0 := by
  rw [G.K_eq,G.on_block (show 0 < G.b z by rw [b];norm_num) hu,
    G.sat_light b hu,map_zero,add_zero]
  exact sub_nonpos.mpr (G.J_bit L (G.symmetry L ht) _).le

theorem J_exit (ht : G.t < G.s) (b : G.b G.A = 1) : G.J L (G.t+G.A) = 0 := by
  have m := G.sum_eq
  have p := G.span L ht
  have r := G.r0
  have a := G.A_ge
  rw [add_comm]
  refine le_antisymm ((G.K_sum L ht (by omega) (by omega)).trans ?_)
    (G.J_bit L (G.symmetry L ht) _).ge
  exact sum_nonpos fun _ hu => G.K_sat L ht b hu

include L in
theorem exit_upper (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.E) :
    G.b (u+G.r) ≤ G.b G.A := by
  have hs := G.symmetry L ht
  have hv := G.vu ((G.ends_shift L ht).mp hu)
  have a := G.pair (G.t+G.r+u) hv (G.eu hu) (by have := G.A_ge;have := G.r0;omega)
  have c := (G.bit (G.t+G.r+u)).le
  rw [C,show G.t+G.r+u-G.t=u+G.r by omega] at c
  rw [show G.t+G.r+u-(u+G.r-G.A)=G.t+G.A by omega,add_sub_cancel_right,
    G.gap_weight hs,G.exit_eq hs] at a
  exact le_of_mul_le_mul_left (by linarith) G.a0

theorem exit_shift (ht : G.t < G.s) (hb : Bit (G.b G.A)) {u : ℤ} (hu : u ∈ G.U) :
    G.K L (G.t+G.r+u) ≤ 0 := by
  have hs := G.symmetry L ht
  have x := G.on_block (show 0 < G.b (G.t+G.r) by rw [G.gap_weight hs];exact G.a0) hu
  rw [G.K_eq, x, show G.t+G.r+u-G.t=u+G.r by omega]
  have zero (p : G.b (u+G.r) = 0) :
      G.J L (G.t+G.r+u)-1 + L.sig (G.b (u+G.r)) ≤ 0 := by
    rw [p,map_zero,add_zero]
    exact sub_nonpos.mpr (G.J_bit L hs _).le
  rcases hb with b|b
  · apply zero
    by_cases p : u+G.r ∈ G.U
    · exact G.vacant p (by have := G.u0 hu;have := G.r0;omega)
    exact ((G.exit_upper L ht (G.end_iff.mpr ⟨hu,p⟩)).trans b.le).antisymm (G.nn _)
  · by_cases p : u = G.A-G.r
    · rw [p,show G.t+G.r+(G.A-G.r)=G.t+G.A by omega,sub_add_cancel,
        G.J_exit L ht b,b,L.sig_one,G.e1 L ht]
      norm_num
    · apply zero
      have q := G.tip_unit G.lo
      rw [G.first_tip] at q
      rw [show u+G.r=G.A+u-(G.A-G.r) by omega]
      exact G.sat b hu q p

include L in
theorem fractional (ht : G.t < G.s) : 0 < G.b G.A ∧ G.b G.A < 1 := by
  have n : ¬ Bit (G.b G.A) := by
    intro hb
    have p := G.triple L ht
    have positive := G.m0
    have m := G.sum_eq
    have q := G.K_sum L ht (z := G.t+G.r) (by omega) (by omega)
    rw [show G.t+G.r+G.t=2*G.t+G.r by omega, G.J_shift L ht p.le] at q
    have y := q.trans (sum_nonpos fun _ hu => G.exit_shift L ht hb hu)
    norm_num at y
  exact ⟨(G.nn _).lt_of_ne fun e => n (.inl e.symm),(G.le_one _).lt_of_ne fun e => n (.inr e)⟩

end Game

end Lighter

/-! Follow the light contribution backwards from the first exit until
a full partner weight occurs. Coupling across the next gap rules out both
of the first two possible stopping points. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem not_A : G.A ∉ G.U := by simpa [A] using G.stop_run 0

theorem off_A (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U) (n : u ≠ 0) :
    G.b (G.A-u) = 0 := by
  rcases lt_trichotomy u G.A with l|l|l
  · exact G.vacant (G.diff_unit hs hu n l) (by omega)
  · exact (G.not_A (l ▸ hu)).elim
  · exact G.zero _ (by omega)

theorem back_off (hs : Mirror G.U G.m = G.U) (j : ℕ) {u : ℤ} (hu : u ∈ G.U) (n : u ≠ 0) :
    G.b (G.A-↑(j+1:ℕ)*G.t-u) = 0 := by
  induction j generalizing u with
  | zero =>
    rw [show G.A-↑(0+1:ℕ)*G.t-u=G.A-u-G.t by norm_num;omega]
    rcases lt_trichotomy u G.A with l|l|l
    · exact G.mute (G.diff_unit hs hu n l)
    · exact (G.not_A (l ▸ hu)).elim
    · exact G.zero _ (by have := G.t0;omega)
  | succ j ih =>
    rw [show G.A-↑(j+1+1:ℕ)*G.t-u=G.A-↑(j+1:ℕ)*G.t-u-G.t by push_cast;ring]
    apply G.small
    apply sum_eq_zero
    intro v hv
    rw [show G.A-↑(j+1:ℕ)*G.t-u-v=G.A-↑(j+1:ℕ)*G.t-(u+v) by omega]
    by_cases e : u+v < G.A
    · exact ih (G.sum_unit hs hu hv e) (by have := G.u0 hu;have := G.u0 hv;omega)
    exact G.zero _ (by have := mul_pos (by omega : (0:ℤ) < ↑(j+1:ℕ)) G.t0;omega)

include L

theorem reaches_one (ht : G.t < G.s) : ∃ j : ℕ, G.b (G.A-j*G.t) = 1 := by
  have hs := G.symmetry L ht
  by_contra! hn
  have pos (j : ℕ) : 0 < G.b (G.A-j*G.t) := by
    induction j with
    | zero => simpa using (G.fractional L ht).1
    | succ j ih =>
      have e := G.self ih
      have l := (G.le_one _).lt_of_ne (hn j)
      rw [C,roll_head G.lo] at e
      · rw [show G.A-↑(j+1:ℕ)*G.t=G.A-j*G.t-G.t by push_cast;ring]
        exact pos_of_mul_pos_right (by linarith : 0 < G.a*G.b (G.A-j*G.t-G.t)) G.a0.le
      · intro u hu hne
        cases j with
        | zero => simpa using G.off_A hs hu hne
        | succ j => exact G.back_off hs j hu hne
  have e := pos (G.A+1).toNat
  have h := le_mul_of_one_le_right (Int.natCast_nonneg (G.A+1).toNat)
    (show 1 ≤ G.t by have := G.t0;omega)
  rw [G.zero _ (by omega : G.A-↑(G.A+1).toNat*G.t < 0)] at e
  exact lt_irrefl _ e

theorem far_back (ht : G.t < G.s) {w : ℤ} (hw : G.SecondStart w)
    {j : ℕ} (b : G.b (G.A-j*G.t) = 1) : 3 ≤ j := by
  have p : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,Nat.cast_zero,zero_mul,sub_zero] at b
    exact (G.fractional L ht).2.ne b
  have e := G.coupled L ht hw (sub_lt_self _ (mul_pos (by omega : (0:ℤ) < j) G.t0)) b
  have h := G.vnext L ht hw.mem
  by_contra! small
  rcases (show j=1 ∨ j=2 by omega) with eq|eq
  · rw [eq,show G.A-↑(1:ℕ)*G.t+G.t+w-(G.A-G.r)=w+G.r by push_cast;ring,
      G.vacant h (by have := G.r0;have := hw.pos;omega)] at e
    exact G.a0.ne e
  · rw [eq,show G.A-↑(2:ℕ)*G.t+G.t+w-(G.A-G.r)=w+G.r-G.t by push_cast;ring,
      G.mute h] at e
    exact G.a0.ne e

theorem stop_index (ht : G.t < G.s) : ∃ j : ℕ, 3 ≤ j ∧ (j:ℤ)*G.t ≤ G.A ∧
    G.b (G.A-j*G.t) = 1 := by
  obtain ⟨w,hw⟩ := G.has_second L ht
  obtain ⟨j,b⟩ := G.reaches_one L ht
  refine ⟨j,G.far_back L ht hw b,?_,b⟩
  by_contra! h
  rw [G.zero _ (sub_neg.mpr h)] at b
  exact zero_ne_one b

theorem long_run (ht : G.t < G.s) : 3*G.t ≤ G.A := by
  obtain ⟨j,h,l,_⟩ := G.stop_index L ht
  exact (mul_le_mul_of_nonneg_right (by omega : (3:ℤ) ≤ j) G.t0.le).trans l

end Game

end Lighter
