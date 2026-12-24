import Mathlib

/- For any irrational rotation with reciprocal 2r + α, the endpoints
B(j) of its constant-sign runs encode another copy of the same walk.
This gives a first-passage renormalization with vertical increment 2r. -/
namespace EvenRotation
noncomputable section

structure Scale where
  a : ℝ
  r : ℕ
  pos : 0 < a
  lt : a < 1
  irr : Irrational a
  large : 0 < r
  eqn : (2 * r + a) * a = 1

namespace Scale
variable (s : Scale)
def f (i : ℕ) := ⌊(i : ℝ) * s.a⌋₊
def B (j : ℕ) := 2 * s.r * j + s.f j
def S (m : ℕ) := ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ s.f i

@[simp] lemma f_zero : s.f 0 = 0 := by simp [f]
@[simp] lemma B_zero : s.B 0 = 0 := by simp [B]
@[simp] lemma S_zero : s.S 0 = 0 := by simp [S]

lemma bounds (i : ℕ) : (s.f i : ℝ) ≤ i*s.a ∧ i*s.a < (s.f i : ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.pos.le),Nat.lt_floor_add_one _⟩

lemma mono : Monotone s.f := fun _ _ hij =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) s.pos.le)

lemma change_le (j : ℕ) : s.f (j+1) ≤ s.f j + 1 := by
  have h := (s.bounds (j+1)).1
  push_cast at h
  have : (s.f (j+1) : ℝ) < s.f j + 2 := by linarith [s.lt, (s.bounds j).2]
  have : s.f (j+1) < s.f j + 2 := by exact_mod_cast this
  omega

lemma jump (j : ℕ) :
    s.B (j+1) = s.B j + 2 * s.r + (s.f (j+1) - s.f j) := by
  have : s.f j ≤ s.f (j+1) := s.mono (by omega)
  unfold B
  rw [Nat.mul_succ]
  omega

lemma inc (j : ℕ) : s.B j < s.B (j+1) := by
  rw [s.jump]
  have := s.large
  omega

lemma cut (k : ℕ) {j : ℕ} (hj : 0 < j) : s.f k < j ↔ k ≤ s.B j := by
  have lo := (s.bounds j).1.lt_of_ne (by
    intro h
    exact (s.irr.natCast_mul hj.ne') ⟨s.f j, by simpa using h⟩)
  have low : (s.B j : ℝ) < j*(2*s.r+s.a) := by
    unfold B; push_cast; linarith
  have high : (j : ℝ)*(2*s.r+s.a) < s.B j + 1 := by
    unfold B; push_cast; linarith [(s.bounds j).2]
  unfold f
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) s.pos.le)]
  have e : (j : ℝ)*(2*s.r+s.a)*s.a = j := by rw [mul_assoc,s.eqn,mul_one]
  constructor
  · intro h
    have ht : (k : ℝ) < j*(2*s.r+s.a) :=
      (mul_lt_mul_iff_left₀ s.pos).mp (h.trans_eq e.symm)
    have h' : k < s.B j + 1 := by exact_mod_cast ht.trans high
    omega
  · intro h
    exact (mul_lt_mul_of_pos_right ((Nat.cast_le.mpr h).trans_lt low) s.pos).trans_eq e


lemma block (i j : ℕ) (hl : s.B j < i) (hr : i ≤ s.B (j+1)) : s.f i = j := by
  have h := (s.cut i (Nat.succ_pos j)).mpr hr
  by_cases hj : j = 0
  · omega
  have := mt (s.cut i (Nat.pos_of_ne_zero hj)).mp (not_le.mpr hl)
  omega

lemma interval (i : ℕ) (hi : 0 < i) :
    s.B (s.f i) < i ∧ i ≤ s.B (s.f i + 1) := by
  refine ⟨?_,(s.cut i (Nat.succ_pos _)).mp (Nat.lt_succ_self _)⟩
  by_cases h : s.f i = 0
  · simpa [h] using hi
  exact lt_of_not_ge fun hh => (lt_irrefl _) ((s.cut i (Nat.pos_of_ne_zero h)).mpr hh)

lemma at_end (j : ℕ) : s.f (s.B (j+1)) = j := s.block _ _ (s.inc j) le_rfl

lemma next (i : ℕ) : s.S (i+1) = s.S i + (-1:ℤ)^s.f (i+1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1) _

lemma run (j i : ℕ) (hl : s.B j ≤ i) (hr : i ≤ s.B (j+1)) :
    s.S i = s.S (s.B j) + ((i : ℤ) - s.B j)*(-1)^j := by
  induction i,hl using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [s.next, s.block _ j (by omega) hr, ih (by omega), Nat.cast_add,Nat.cast_one]
    ring

lemma excess (j : ℕ) :
    s.S (s.f (j+1)) = s.S (s.f j) +
      ((s.f (j+1) : ℤ) - s.f j)*(-1)^j := by
  have h : s.f j ≤ s.f (j+1) := s.mono (by omega)
  rcases h.eq_or_lt with h | h
  · simp [h]
  have hj : s.f (j+1) = s.f j + 1 := (s.change_le j).antisymm h
  have h₁ := (s.cut j h.bot_lt).mp h
  have h₂ := mt (s.cut (j+1) h.bot_lt).mpr (lt_irrefl _)
  have e : j = s.B (s.f (j+1)) := by omega
  have sign : (-1:ℤ)^j = (-1:ℤ)^s.f (s.f (j+1)) := by
    calc
      _ = (-1:ℤ)^s.B (s.f (j+1)) := congrArg ((-1:ℤ)^·) e
      _ = _ := by
        rw [B,pow_add,mul_assoc 2, pow_mul,show (-1:ℤ)^2 = 1 by norm_num,
          one_pow,one_mul]
  rw [sign,hj,s.next,Nat.cast_add,Nat.cast_one]
  ring

theorem endpoint (j : ℕ) : s.S (s.B j) = s.r * (1 - (-1:ℤ)^j) + s.S (s.f j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [s.run j _ (s.inc j).le le_rfl,ih,s.excess,pow_succ]
    rw [s.jump]
    have h : s.f j ≤ s.f (j+1) := s.mono (by omega)
    rw [Nat.cast_add,Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring


def First (n m : ℕ) : Prop :=
  0 < m ∧ s.S m = n ∧ ∀ i < m, s.S i < n

lemma First.sign {s : Scale} {n m : ℕ} (h : s.First n m) : (-1:ℤ)^s.f m = 1 := by
  cases m with
  | zero => exact (lt_irrefl _ h.1).elim
  | succ m =>
    obtain he | ho := Nat.even_or_odd (s.f (m+1))
    · exact he.neg_one_pow
    have e := h.2.1
    rw [s.next,ho.neg_one_pow] at e
    have := h.2.2 m (by omega)
    omega

def liftIndex (m : ℕ) := s.B (s.B m + 1)

lemma lift_floor (m : ℕ) : s.f (s.liftIndex m) = s.B m := s.at_end _

lemma lift_eq (m : ℕ) : s.liftIndex m = 2*s.r*(s.B m+1) + m := by
  have h := s.block (s.B m+1) m (by omega) (s.inc m)
  unfold liftIndex
  rw [B,h]

theorem first_lift {n m : ℕ} (h : s.First n m) :
    s.First (n+2*s.r) (s.liftIndex m) := by
  have hj := s.inc (s.B m)
  have hb : (-1:ℤ)^s.B m = 1 := by
    rw [B,pow_add,mul_assoc 2,pow_mul,h.sign]
    norm_num
  have endval : s.S (s.liftIndex m) = (n + 2*s.r : ℕ) := by
    unfold liftIndex
    rw [s.endpoint,pow_succ,hb,s.block (s.B m+1) m (by omega) (s.inc m),h.2.1]
    push_cast
    ring
  refine ⟨Nat.zero_lt_of_lt hj,endval,?_⟩
  intro i hi
  by_cases h0 : i = 0
  · rw [h0,s.S_zero]
    have := s.large
    omega
  obtain ⟨hl,hr⟩ := s.interval i (Nat.pos_of_ne_zero h0)
  let j := s.f i
  have le : j ≤ s.B m := by
    have := (s.cut i (Nat.succ_pos (s.B m))).mpr hi.le
    exact Nat.le_of_lt_succ this
  have small (k : ℕ) (hk : k ≤ s.B m) : s.S (s.B k) < (n+2*s.r : ℕ) := by
    have hn := h.2.2 _ ((s.cut k h.1).mpr hk)
    rw [s.endpoint]
    obtain he | ho := Nat.even_or_odd k
    · rw [he.neg_one_pow]; push_cast; linarith
    · rw [ho.neg_one_pow]; push_cast; linarith
  have e := s.run j i hl.le hr
  rcases le.eq_or_lt with heq | hlt
  · rw [heq,hb] at e
    unfold liftIndex at endval
    rw [s.run (s.B m) _ hj.le le_rfl,hb] at endval
    unfold liftIndex at hi
    omega
  · obtain he | ho := Nat.even_or_odd j
    · have a := small (j+1) hlt
      rw [s.run j _ (s.inc j).le le_rfl, he.neg_one_pow] at a
      rw [he.neg_one_pow] at e
      change i ≤ s.B (j+1) at hr
      omega
    · have a := small j hlt.le
      rw [ho.neg_one_pow] at e
      change s.B j < i at hl
      omega


end Scale

def silver : Scale where
  a := Real.sqrt 2 - 1
  r := 1
  pos := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  lt := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  irr := by simpa using irrational_sqrt_two.sub_intCast 1
  large := by norm_num
  eqn := by push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def step (p : ℤ × ℤ) : ℤ × ℤ :=
  let u := 4*p.2 - p.1
  (u,2*u - p.2)

lemma orbit (j : ℕ) :
    ∃ p q : ℕ, Nat.iterate step j (1,2) = ((p:ℤ),(q:ℤ)) ∧
      silver.First (2*j+1) p ∧ silver.First (2*j+2) q ∧
      2*q = 3*p + silver.f p + 1 ∧ q = p + 1 + silver.f q := by
  have hr : silver.r = 1 := rfl
  induction j with
  | zero =>
    have small (i : ℕ) (hi : i ≤ 2) : silver.f i = 0 := by
      have z : i ≤ silver.B 1 := by unfold Scale.B; rw [hr]; omega
      have := (silver.cut i (show 0 < 1 by decide)).mpr z
      omega
    have h1 : silver.S 1 = 1 := by rw [silver.next 0, small 1 (by decide)]; simp
    have h2 : silver.S 2 = 2 := by rw [silver.next 1, small 2 (by decide),h1]; norm_num
    refine ⟨1,2,by rfl,⟨by decide,by simpa,?_⟩,⟨by decide,by simpa,?_⟩,?_,?_⟩
    · intro i hi
      interval_cases i
      simp
    · intro i hi
      interval_cases i <;> simp [h1]
    · norm_num [small 1 (by decide)]
    · norm_num [small 2 (by decide)]
  | succ j ih =>
    obtain ⟨p,q,e,hp,hq,u,v⟩ := ih
    have hp' := silver.first_lift hp
    have hq' := silver.first_lift hq
    rw [hr, show 2*j+1+2*1 = 2*(j+1)+1 by omega] at hp'
    rw [hr, show 2*j+2+2*1 = 2*(j+1)+2 by omega] at hq'
    refine ⟨_,_,?_,hp',hq',?_,?_⟩
    · have es : Nat.iterate step (j+1) (1,2) = step (Nat.iterate step j (1,2)) :=
        Function.iterate_succ_apply' _ _ _
      rw [es,e, silver.lift_eq,silver.lift_eq]
      simp only [Scale.B,hr,step,Prod.mk.injEq]
      omega
    · rw [silver.lift_floor,silver.lift_eq,silver.lift_eq]
      simp only [Scale.B,hr]
      omega
    · rw [silver.lift_floor,silver.lift_eq,silver.lift_eq]
      simp only [Scale.B,hr]
      omega


end
end EvenRotation

open EvenRotation in
theorem Conjectures.Oeis.A084068 : (let step (p : ℤ × ℤ) : ℤ × ℤ := (let u := 4 * p.2 - p.1; (u, 2 * u - p.2));
let a (n : ℕ) : ℕ := (let p := Nat.iterate step ((n - 1) / 2) (1, 2); (if n % 2 = 1 then p.1 else p.2).toNat);
let S (m : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ Nat.floor ((k : ℝ) * (Real.sqrt 2 - 1));
∀ n : ℕ, 1 ≤ n → S (a n) = (n : ℤ) ∧ ∀ m : ℕ, m < a n → S m ≠ (n : ℤ)) := by
  intro op a S n hn
  let j := (n-1)/2
  obtain ⟨p,q,e,hp,hq,-,-⟩ := orbit j
  have h : silver.First n (a n) := by
    change silver.First n (if n % 2 = 1 then (Nat.iterate step j (1,2)).1
      else (Nat.iterate step j (1,2)).2).toNat
    rw [e]
    split
    · simp only [Int.toNat_natCast]
      rwa [show n = 2*j+1 by omega]
    · simp only [Int.toNat_natCast]
      rwa [show n = 2*j+2 by omega]
  exact ⟨h.2.1,fun m hm => (h.2.2 m hm).ne⟩
