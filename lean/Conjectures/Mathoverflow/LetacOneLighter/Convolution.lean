import Mathlib

/-! Integer-indexed coefficient rows for the one-lighter-label problem.
A unit is a label of maximum weight. Normalize both maxima to one. -/

noncomputable section

namespace Lighter

open Finset

abbrev Row := ℤ → ℝ

def Bit (x : ℝ) : Prop := x = 0 ∨ x = 1
def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

theorem Bit.ge {x : ℝ} (h : Bit x) : 0 ≤ x := by rcases h with rfl | rfl <;> norm_num
theorem Bit.le {x : ℝ} (h : Bit x) : x ≤ 1 := by rcases h with rfl | rfl <;> norm_num
theorem Bit.full {x : ℝ} (h : Bit x) (p : 0 < x) : x = 1 :=
  h.resolve_left p.ne'
theorem Bit.empty {x : ℝ} (h : Bit x) (p : x < 1) : x = 0 :=
  h.resolve_right p.ne
theorem Bit.whole {x : ℝ} (h : Bit x) : Whole x := by
  rcases h with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

namespace Whole

variable {x y : ℝ}

theorem add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n, by simp⟩

theorem sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m-n, by simp⟩

theorem mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl hz⟩

theorem pos (h : Whole x) (hx : 0 < x) : 1 ≤ x := by
  obtain ⟨m,rfl⟩ := h
  have : 0 < m := by exact_mod_cast hx
  exact_mod_cast (show 1 ≤ m by omega)

theorem lt_one (h : Whole x) (hx : x < 1) : x ≤ 0 :=
  le_of_not_gt fun p => hx.not_ge (h.pos p)

theorem neg (h : Whole x) (hx : x < 0) : x ≤ -1 := by
  obtain ⟨m,rfl⟩ := h
  have : m < 0 := by exact_mod_cast hx
  exact_mod_cast (show m ≤ -1 by omega)

theorem bit (h : Whole x) (l : 0 ≤ x) (u : x ≤ 1) : Bit x := by
  rcases l.eq_or_lt with e | p
  · exact .inl e.symm
  · exact .inr (u.antisymm (h.pos p))

theorem gap (h : Whole x) : 0 ≤ x*x-x := by
  rcases le_or_gt x 0 with p|p
  · nlinarith
  · nlinarith [h.pos p]

end Whole

/-- Sum over one translate of the reflected unit pattern. -/
def roll (U : Finset ℤ) (f : Row) (i : ℤ) : ℝ := ∑ u ∈ U, f (i-u)

/-- Coefficients after convolution with the nth power of the unit pattern. -/
def layer (U : Finset ℤ) (n : ℕ) (f : Row) : Row := (roll U)^[n] f

theorem layer_zero (U : Finset ℤ) (f : Row) : layer U 0 f = f := rfl
theorem layer_succ (U : Finset ℤ) (n : ℕ) (f : Row) :
    layer U (n+1) f = roll U (layer U n f) :=
  Function.iterate_succ_apply' _ _ _

def Mirror (U : Finset ℤ) (m : ℤ) : Finset ℤ := U.image fun i => m-i

theorem mem_mirror {U : Finset ℤ} {i m : ℤ} :
    i ∈ Mirror U m ↔ m-i ∈ U := by
  simp only [Mirror, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using hj
  · exact fun h => ⟨_,h,by omega⟩

theorem mirror_mirror (U : Finset ℤ) (m : ℤ) : Mirror (Mirror U m) m = U := by
  ext
  simp [mem_mirror]

theorem mirror_sum (U : Finset ℤ) (m : ℤ) (f : Row) :
    ∑ u ∈ Mirror U m, f u = ∑ v ∈ U, f (m-v) :=
  Finset.sum_image (by intro i _ j _ h; dsimp at h; omega)

theorem roll_head {U : Finset ℤ} {f : Row} {i : ℤ} (hu : 0 ∈ U)
    (h : ∀ u ∈ U, u ≠ 0 → f (i-u) = 0) : roll U f i = f i := by
  rw [roll, Finset.sum_eq_single_of_mem 0 hu h, sub_zero]

theorem roll_int {f : Row} (h : ∀ i, Whole (f i)) (U : Finset ℤ) (i : ℤ) :
    Whole (roll U f i) := Whole.sum fun _ _ => h _

theorem layer_int {f : Row} (h : ∀ i, Whole (f i)) (U : Finset ℤ) (n : ℕ) (i : ℤ) :
    Whole (layer U n f i) := by
  induction n generalizing i with
  | zero => exact h _
  | succ n ih => rw [layer_succ]; exact roll_int ih _ _

theorem layer_floor {U : Finset ℤ} {f : Row}
    (hu : ∀ u ∈ U, 0 ≤ u) (hf : ∀ i < 0, f i = 0) (n : ℕ) :
    ∀ i < 0, layer U n f i = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro i hi
    rw [layer_succ, roll]
    exact Finset.sum_eq_zero fun u h => ih _ (by have := hu _ h; omega)

theorem layer_start {U : Finset ℤ} {f : Row}
    (h0 : 0 ∈ U) (hu : ∀ u ∈ U, 0 ≤ u) (hf : ∀ i < 0, f i = 0) (n : ℕ) :
    layer U n f 0 = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer_succ, roll_head h0, ih]
    exact fun u h hu' => layer_floor hu hf _ _ (by have := hu _ h; omega)

theorem roll_eq {U : Finset ℤ} {f g : Row} {i : ℤ}
    (h : ∀ u ∈ U, f (i-u) = g (i-u)) : roll U f i = roll U g i :=
  Finset.sum_congr rfl h

theorem roll_sum {ι : Type*} (U : Finset ℤ) (s : Finset ι)
    (f : ι → Row) (i : ℤ) :
    roll U (fun j => ∑ l ∈ s, f l j) i = ∑ l ∈ s, roll U (f l) i :=
  Finset.sum_comm

theorem roll_translate (U : Finset ℤ) (f : Row) (c : ℝ) (i t : ℤ) :
    roll U (fun j => c * f (j-t)) i = c * roll U f (i-t) := by
  rw [roll, roll, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [show i-u-t = i-t-u by omega]

theorem roll_difference {U : Finset ℤ} {f g : Row} {i : ℤ} (h0 : 0 ∈ U)
    (h : ∀ u ∈ U, u ≠ 0 → f (i-u) = g (i-u)) :
    roll U f i - roll U g i = f i - g i := by
  rw [roll, roll, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 h0, sub_zero]
  exact fun u a b => sub_eq_zero.mpr (h u a b)

end Lighter

/-! A finite normalized convolution with one exceptional coefficient.
Both endpoints are retained, so it is possible to use both orientations. -/

noncomputable section

namespace Lighter

open Finset Function

structure Game where
  U : Finset ℤ
  b : Row
  t : ℤ
  m : ℤ
  B : ℤ
  a : ℝ
  a0 : 0 < a
  a1 : a < 1
  t0 : 0 < t
  tm : t < m
  ut : t ∉ U
  lo : 0 ∈ U
  hi : m ∈ U
  bounds : ∀ u ∈ U, 0 ≤ u ∧ u ≤ m
  zero : ∀ i < 0, b i = 0
  past : ∀ i > B, b i = 0
  start : b 0 = 1
  finish : b B = 1
  nn : ∀ i, 0 ≤ b i
  binary : ∀ i, Bit (roll U b i + a * b (i-t))

namespace Game

variable (G : Game)

/-- Distance to the opposite endpoint. -/
def s := G.m-G.t
def C (i : ℤ) := roll G.U G.b i + G.a * G.b (i-G.t)

theorem m0 : 0 < G.m := G.t0.trans G.tm
theorem s0 : 0 < G.s := sub_pos.mpr G.tm
theorem sum_eq : G.t+G.s = G.m := by unfold s; omega
theorem blength : 0 ≤ G.B := by
  by_contra! f
  have := G.zero _ f
  rw [G.finish] at this
  norm_num at this

theorem u0 {u : ℤ} (h : u ∈ G.U) : 0 ≤ u := (G.bounds _ h).1
theorem um {u : ℤ} (h : u ∈ G.U) : u ≤ G.m := (G.bounds _ h).2
theorem bit (i : ℤ) : Bit (G.C i) := G.binary i
theorem bright (i : ℤ) : 0 ≤ roll G.U G.b i :=
  Finset.sum_nonneg fun _ _ => G.nn _
theorem light (i : ℤ) : 0 ≤ G.a * G.b (i-G.t) := mul_nonneg G.a0.le (G.nn _)
theorem door (i : ℤ) : G.a * G.b (i-G.t) ≤ G.C i :=
  le_add_of_nonneg_left (G.bright _)
theorem part (i : ℤ) : roll G.U G.b i ≤ G.C i :=
  le_add_of_nonneg_right (G.light _)

theorem bound (i : ℤ) {u : ℤ} (hu : u ∈ G.U) :
    G.b (i-u) ≤ roll G.U G.b i :=
  Finset.single_le_sum (f := fun v => G.b (i-v)) (fun _ _ => G.nn _) hu

theorem le_one (i : ℤ) : G.b i ≤ 1 := by
  simpa only [sub_zero] using
    (G.bound i G.lo).trans ((G.part i).trans (G.bit i).le)

theorem pair {u v : ℤ} (i : ℤ) (hu : u ∈ G.U) (hv : v ∈ G.U) (hne : u ≠ v) :
    G.b (i-u)+G.b (i-v) ≤ roll G.U G.b i := by
  have h : ({u,v} : Finset ℤ) ⊆ G.U := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  simpa [hne,roll] using Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun w => G.b (i-w)) h (fun _ _ _ => G.nn _)

theorem hit {i u : ℤ} (hu : u ∈ G.U) (hi : 0 < G.b (i-u)) : G.C i = 1 :=
  (G.bit _).full (hi.trans_le ((G.bound i hu).trans (G.part i)))

theorem on_block {z u : ℤ} (hz : 0 < G.b z) (hu : u ∈ G.U) : G.C (z+u) = 1 :=
  G.hit hu (by simpa using hz)

theorem self {z : ℤ} (hz : 0 < G.b z) : G.C z = 1 := by
  simpa using G.on_block hz G.lo

theorem extra {z : ℤ} (hz : 0 < G.b z) : G.C (z+G.t) = 1 :=
  (G.bit _).full ((mul_pos G.a0 (by simpa using hz : 0 < G.b (z+G.t-G.t))).trans_le (G.door _))

theorem unit {u : ℤ} (hu : u ∈ G.U) : G.C u = 1 := by
  simpa using G.on_block (show 0 < G.b 0 by rw [G.start]; norm_num) hu

theorem missing {i : ℤ} (h : G.C i = 0) {u : ℤ} (hu : u ∈ G.U) : G.b (i-u) = 0 := by
  have := (G.bound i hu).trans (G.part i)
  exact le_antisymm (by rwa [h] at this) (G.nn _)

theorem missing_light {i : ℤ} (h : G.C i = 0) : G.b (i-G.t) = 0 := by
  have h1 := G.door i
  rw [h] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 G.a0) (G.nn _)

theorem sat_light {z u : ℤ} (hz : G.b z = 1) (hu : u ∈ G.U) : G.b (z+u-G.t) = 0 := by
  have h := G.bound (z+u) hu
  rw [add_sub_cancel_right, hz] at h
  have h' := (G.bit (z+u)).le
  unfold C at h'
  apply le_antisymm _ (G.nn _)
  exact nonpos_of_mul_nonpos_right (by linarith) G.a0

theorem sat {z u v : ℤ} (hz : G.b z = 1) (hu : u ∈ G.U)
    (hv : v ∈ G.U) (hne : u ≠ v) : G.b (z+u-v) = 0 := by
  have h := (G.pair (z+u) hu hv hne).trans ((G.part _).trans (G.bit _).le)
  rw [add_sub_cancel_right, hz] at h
  exact le_antisymm (by linarith) (G.nn _)

theorem off {u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (hne : u ≠ v) :
    G.b (u-v) = 0 := by simpa using G.sat G.start hu hv hne

theorem mute {u : ℤ} (hu : u ∈ G.U) : G.b (u-G.t) = 0 := by
  simpa using G.sat_light G.start hu

theorem vacant {u : ℤ} (hu : u ∈ G.U) (h : u ≠ 0) : G.b u = 0 := by
  simpa using G.off hu G.lo h

/-- Before the exceptional shift, all partner coefficients are integers. -/
theorem early (i : ℤ) (hi : i < G.t) : Bit (G.b i) := by
  suffices h : Whole (G.b i) from h.bit (G.nn i) (G.le_one i)
  suffices ∀ n : ℕ, ∀ j : ℤ, j < n → j < G.t → Whole (G.b j) from
    this (i+1).toNat i (by omega) hi
  intro n
  induction n with
  | zero =>
    intro j hj _
    rw [G.zero _ (by omega : j < 0)]
    exact ⟨0, by simp⟩
  | succ n ih =>
    intro j hj ht
    have hc : Whole (G.C j) := (G.bit j).whole
    rw [C, G.zero _ (by omega : j-G.t < 0), mul_zero, add_zero,
      roll, ← Finset.add_sum_erase _ _ G.lo, sub_zero] at hc
    have hs : Whole (∑ u ∈ G.U.erase 0, G.b (j-u)) := by
      refine Whole.sum fun u hu => ih _ ?_ ?_ <;>
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu <;> have := G.u0 hm <;> omega
    simpa using hc.sub hs

theorem below (i : ℤ) (hi : i < 0) : G.C i = 0 := by
  have h := G.t0
  unfold C roll
  rw [G.zero _ (by omega : i-G.t < 0), mul_zero, add_zero]
  exact Finset.sum_eq_zero fun u hu => G.zero _ (by have := G.u0 hu; omega)

theorem first : G.b G.t = 1-G.a := by
  have h := G.extra (show 0 < G.b 0 by rw [G.start]; norm_num)
  rw [zero_add, C, sub_self, G.start, mul_one] at h
  have h0 : roll G.U G.b G.t < 1 := by linarith [G.a0]
  rw [roll_head G.lo] at h
  · linarith
  · intro u hu hne
    exact (G.early _ (by have := G.u0 hu; omega)).empty ((G.bound _ hu).trans_lt h0)

theorem unequal : G.s ≠ G.t := by
  intro h
  have hs : G.b G.s = 0 := G.mute G.hi
  rw [h, G.first] at hs
  linarith [G.a1]

theorem small (i : ℤ) (h : roll G.U G.b i = 0) : G.b (i-G.t) = 0 := by
  have hb := (G.bit i).empty (by
    unfold C
    rw [h, zero_add]
    exact (mul_le_of_le_one_right G.a0.le (G.le_one _)).trans_lt G.a1)
  exact G.missing_light hb

theorem finite : HasFiniteSupport G.b := by
  refine (Finset.finite_toSet (Icc 0 G.B)).subset ?_
  intro i hi
  have hi' : G.b i ≠ 0 := hi
  exact Finset.mem_Icc.mpr ⟨le_of_not_gt fun h => hi' (G.zero i h),
    le_of_not_gt fun h => hi' (G.past i h)⟩

end Game

end Lighter

/-! Reverse both supports, retaining the exceptional weight. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

def flip : Game where
  U := Mirror G.U G.m
  b := fun i => G.b (G.B-i)
  t := G.s
  m := G.m
  B := G.B
  a := G.a
  a0 := G.a0
  a1 := G.a1
  t0 := G.s0
  tm := by unfold s; have := G.t0; omega
  ut := fun h => G.ut (by simpa [mem_mirror,s] using h)
  lo := by simpa [mem_mirror] using G.hi
  hi := by simpa [mem_mirror] using G.lo
  bounds := fun i hi => by
    have := G.bounds _ (mem_mirror.mp hi)
    omega
  zero := fun i h => G.past _ (by omega)
  past := fun i h => G.zero _ (by omega)
  start := by simpa using G.finish
  finish := by simpa using G.start
  nn := fun i => G.nn _
  binary := by
    intro i
    have h := G.binary (G.m+G.B-i)
    unfold roll at h ⊢
    rw [mirror_sum G.U G.m (fun u => G.b (G.B-(i-u))),
        show G.B-(i-G.s)=G.m+G.B-i-G.t by unfold s; omega]
    have e : (∑ v ∈ G.U, G.b (G.B-(i-(G.m-v)))) = ∑ v ∈ G.U, G.b (G.m+G.B-i-v) := by
      exact sum_congr rfl fun v _ => by congr 1; omega
    rwa [e]

theorem flip_s : G.flip.s = G.t := by
  change G.m - G.s = G.t
  unfold s
  omega

include G in
theorem orient : ∃ F : Game, F.t < F.s := by
  rcases G.unequal.lt_or_gt with h|h
  · exact ⟨G.flip, by rw [G.flip_s]; exact h⟩
  · exact ⟨G,h⟩

end Game

end Lighter

/-! Convolution on integer indices for nonnegative polynomial factors. No assumption on the lowest exponents. -/

noncomputable section

namespace Lighter

open Finset Polynomial

namespace Weights

def row (P : ℝ[X]) (i : ℤ) := if i < 0 then 0 else P.coeff i.toNat

theorem nat (P : ℝ[X]) (n : ℕ) : row P n = P.coeff n := by simp [row]

theorem nn {P : ℝ[X]} (h : ∀ n, 0 ≤ P.coeff n) (i : ℤ) : 0 ≤ row P i := by
  unfold row
  split
  · exact le_rfl
  · exact h _

theorem floor_zero {P : ℝ[X]} {i : ℤ} (h : i < P.natTrailingDegree) : row P i = 0 := by
  unfold row
  split
  · rfl
  · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)

theorem ceiling_zero {P : ℝ[X]} {i : ℤ} (h : P.natDegree < i) : row P i = 0 := by
  unfold row
  split
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem binary {P : ℝ[X]} (h : ∀ i, Bit (P.coeff i)) (i : ℤ) : Bit (row P i) := by
  unfold row
  split
  · exact .inl rfl
  · exact h _

theorem convolution (P Q : ℝ[X]) (i : ℤ) :
    row (P*Q) i = ∑ n ∈ P.support, P.coeff n * row Q (i-n) := by
  by_cases neg : i < 0
  · rw [row,ite_eq_left neg]
    symm
    refine sum_eq_zero fun n _ => ?_
    simp [row,show i-n < 0 by omega]
  have e : P*Q = P.sum (fun n a => C a * (X^n*Q)) := by
    rw [Polynomial.sum_def]
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [row,ite_eq_right neg,e,Polynomial.coeff_sum,Polynomial.sum_def]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_C_mul,coeff_X_pow_mul',row]
  rcases le_or_gt (n:ℤ) i with l|l
  · rw [ite_eq_left (by omega : n ≤ i.toNat),ite_eq_right (by omega : ¬ i-n<0),
      show (i-n).toNat=i.toNat-n by omega]
  · rw [ite_eq_right (by omega : ¬ n ≤ i.toNat),ite_eq_left (by omega : i-n < 0)]

variable {P Q : ℝ[X]}

theorem cap (mq : Q.Monic) (p : ∀ i, 0 ≤ P.coeff i) (q : ∀ i, 0 ≤ Q.coeff i)
    (c : ∀ i, Bit ((P*Q).coeff i)) (i : ℕ) : P.coeff i ≤ 1 := by
  by_cases h : P.coeff i = 0
  · rw [h];norm_num
  have b := (binary c (i+Q.natDegree : ℤ)).le
  rw [convolution] at b
  have e := single_le_sum (s := P.support)
    (f := fun n => P.coeff n * row Q ((i:ℤ)+Q.natDegree-n))
    (fun n _ => mul_nonneg (p n) (nn q _)) (mem_support_iff.mpr h)
  rw [add_sub_cancel_left,nat,mq.coeff_natDegree,mul_one] at e
  exact e.trans b

theorem ends (mp : P.Monic) (mq : Q.Monic) (p : ∀ i, 0 ≤ P.coeff i) (q : ∀ i, 0 ≤ Q.coeff i)
    (c : ∀ i, Bit ((P*Q).coeff i)) :
    P.coeff P.natTrailingDegree = 1 ∧ Q.coeff Q.natTrailingDegree = 1 := by
  have hp := natTrailingDegree_mem_support_of_ne_zero mp.ne_zero
  have hq := natTrailingDegree_mem_support_of_ne_zero mq.ne_zero
  have b := binary c ((P.natTrailingDegree:ℤ)+Q.natTrailingDegree)
  have e (n : ℕ) (hn : n ∈ P.support) (ne : n ≠ P.natTrailingDegree) :
      P.coeff n * row Q ((P.natTrailingDegree:ℤ)+Q.natTrailingDegree-n) = 0 := by
    have a := natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hn)
    rw [floor_zero (by omega),mul_zero]
  rw [convolution,sum_eq_single_of_mem _ hp e,add_sub_cancel_left,nat] at b
  have s := b.full (mul_pos ((p _).lt_of_ne (mem_support_iff.mp hp).symm)
    ((q _).lt_of_ne (mem_support_iff.mp hq).symm))
  have l := cap mq p q c P.natTrailingDegree
  have r := cap mp q p (by rw [mul_comm];exact c) Q.natTrailingDegree
  constructor
  · exact l.antisymm (s.ge.trans (mul_le_of_le_one_right (p _) r))
  · exact r.antisymm (s.ge.trans (mul_le_of_le_one_left (q _) l))

end Weights

end Lighter
