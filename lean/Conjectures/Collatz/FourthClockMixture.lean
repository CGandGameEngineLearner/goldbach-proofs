import Mathlib

open scoped BigOperators

namespace FourthClockAux

variable {n m : ℕ} [NeZero n] [NeZero m]

private def row (p : ZMod n × ZMod m → ℝ) (a : ZMod n) : ℝ :=
  ∑ x : ZMod m, p (a, x)

private def q (p : ZMod n × ZMod m → ℝ) (z : ZMod n) (x : ZMod m) : ℝ :=
  ∑ a : ZMod n, p (a, x) * row p (z - a)

private def T (p : ZMod n × ZMod m → ℝ) (u w : ZMod m) : ℝ :=
  ∑ a : ZMod n, ∑ b : ZMod n, ∑ c : ZMod n,
    p (a, u) * row p b * p (c, w) * row p (a + b - c)

private def F4 (p : ZMod n × ZMod m → ℝ) (t : ZMod m) : ℝ :=
  ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m,
    ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
      if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0

private lemma q_pair (p : ZMod n × ZMod m → ℝ) (u w : ZMod m) :
    (∑ z : ZMod n, q p z u * q p z w) = T p u w := by
  classical
  unfold q T
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let e : ZMod n ≃ ZMod n := Equiv.subRight a
  rw [Fintype.sum_equiv e
      (fun z => ∑ c : ZMod n, p (a, u) * row p (z - a) * (p (c, w) * row p (z - c)))
      (fun b => ∑ c : ZMod n, p (a, u) * row p b * (p (c, w) * row p (a + b - c)))]
  · apply Finset.sum_congr rfl
    intro c _
    ring_nf
  · intro z
    simp only [e, Equiv.subRight_apply]
    apply Finset.sum_congr rfl
    intro c _
    congr 2
    abel

private lemma eq_sub_iff_eq_add {G : Type*} [AddCommGroup G] (u w t : G) :
    u - w = t ↔ u = w + t := by
  constructor
  · intro h
    calc u = (u - w) + w := by abel
      _ = w + t := by rw [h]; abel
  · intro h
    rw [h]
    abel

private lemma sum_comm_triple {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid R] (f : A → B → C → R) :
    (∑ a : A, ∑ b : B, ∑ c : C, f a b c) = ∑ b : B, ∑ c : C, ∑ a : A, f a b c := by
  calc (∑ a : A, ∑ b : B, ∑ c : C, f a b c)
      = ∑ b : B, ∑ a : A, ∑ c : C, f a b c := Finset.sum_comm
    _ = ∑ b : B, ∑ c : C, ∑ a : A, f a b c := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

private lemma sum_ite_const {A R : Type*} [Fintype A] [AddCommMonoid R]
    (P : Prop) [Decidable P] (f : A → R) :
    (∑ x : A, if P then f x else 0) = if P then ∑ x : A, f x else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp [h]

private lemma T_constraint (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    (∑ u : ZMod m, ∑ w : ZMod m, if u - w = t then T p u w else 0)
      = ∑ z : ZMod n, ∑ x : ZMod m, q p z (x + t) * q p z x := by
  classical
  simp_rw [← q_pair p]
  simp_rw [← sum_ite_const]
  rw [sum_comm_triple (fun (u : ZMod m) (w : ZMod m) (z : ZMod n) =>
    if u - w = t then q p z u * q p z w else 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  have hterm : ∀ u : ZMod m,
      (if u - w = t then q p z u * q p z w else 0)
      = (if u = w + t then q p z u * q p z w else 0) := by
    intro u
    have hiff := eq_sub_iff_eq_add u w t
    by_cases h : u = w + t
    · have h2 : u - w = t := hiff.mpr h
      rw [if_pos h2, if_pos h]
    · have h2 : ¬ u - w = t := fun hh => h (hiff.mp hh)
      rw [if_neg h2, if_neg h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma sum_ite_mul {H : Type*} [Fintype H] (P : Prop) [Decidable P]
    (A : ℝ) (f : H → ℝ) :
    (∑ y : H, if P then A * f y else 0) = if P then A * ∑ y : H, f y else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
    rw [Finset.mul_sum]
  · simp [h]

private lemma sum_ite_factor4 {H : Type*} [Fintype H] (P : Prop) [Decidable P]
    (A B C : ℝ) (f : H → ℝ) :
    (∑ y : H, if P then A * f y * B * C else 0)
      = if P then A * (∑ y : H, f y) * B * C else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
    calc (∑ y : H, A * f y * B * C)
        = ∑ y : H, (A * B * C) * f y := by
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = (A * B * C) * ∑ y : H, f y := by rw [Finset.mul_sum]
      _ = A * (∑ y : H, f y) * B * C := by ring
  · simp [h]

private lemma eq_sum_iff_eq_sub {G : Type*} [AddCommGroup G] (a b c d : G) :
    a + b = c + d ↔ d = a + b - c := by
  constructor
  · intro h
    calc d = c + d - c := by abel
      _ = a + b - c := by rw [← h]
  · intro h
    rw [h]
    abel

private lemma sum_d (p : ZMod n × ZMod m → ℝ) (a1 b1 c1 : ZMod n)
    (u w t : ZMod m) (C : ℝ) :
    (∑ d1 : ZMod n, ∑ d2 : ZMod m,
      if a1 + b1 = c1 + d1 ∧ u - w = t then C * p (d1, d2) else 0)
    = if u - w = t then C * row p (a1 + b1 - c1) else 0 := by
  by_cases hQ : u - w = t
  · simp only [hQ, and_true, ite_true]
    have hrew : ∀ d1 : ZMod n,
        (∑ d2 : ZMod m, if a1 + b1 = c1 + d1 then C * p (d1, d2) else 0)
        = if d1 = a1 + b1 - c1 then C * row p d1 else 0 := by
      intro d1
      rw [show row p d1 = ∑ d2 : ZMod m, p (d1, d2) from rfl]
      have hiff := eq_sum_iff_eq_sub a1 b1 c1 d1
      by_cases h : d1 = a1 + b1 - c1
      · have h2 : a1 + b1 = c1 + d1 := hiff.mpr h
        have hL : (∑ d2 : ZMod m, if a1 + b1 = c1 + d1 then C * p (d1, d2) else 0)
            = ∑ d2 : ZMod m, C * p (d1, d2) := by
          apply Finset.sum_congr rfl
          intro d2 _
          rw [if_pos h2]
        rw [hL, if_pos h, Finset.mul_sum]
      · have h2 : ¬ a1 + b1 = c1 + d1 := fun hh => h (hiff.mp hh)
        have hL : (∑ d2 : ZMod m, if a1 + b1 = c1 + d1 then C * p (d1, d2) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro d2 _
          rw [if_neg h2]
        rw [hL, if_neg h]
    simp_rw [hrew]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hQ]

private lemma F_eq_constrained1 (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    F4 p t = ∑ a1 : ZMod n, ∑ a2 : ZMod m, ∑ b1 : ZMod n, ∑ b2 : ZMod m,
      ∑ c1 : ZMod n, ∑ c2 : ZMod m,
        if a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
        else 0 := by
  classical
  unfold F4
  simp_rw [Fintype.sum_prod_type]
  simp_rw [show ∀ (a1 : ZMod n) (a2 : ZMod m) (b1 : ZMod n) (b2 : ZMod m)
      (c1 : ZMod n) (c2 : ZMod m),
      (∑ d1 : ZMod n, ∑ d2 : ZMod m,
        if a1 + b1 = c1 + d1 ∧ a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * p (d1, d2)
        else 0)
      = if a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
        else 0 from fun a1 a2 b1 b2 c1 c2 =>
      sum_d p a1 b1 c1 a2 c2 t (p (a1, a2) * p (b1, b2) * p (c1, c2))]

private lemma F_eq_constrained2 (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    F4 p t = ∑ a1 : ZMod n, ∑ a2 : ZMod m, ∑ b1 : ZMod n,
      ∑ c1 : ZMod n, ∑ c2 : ZMod m,
        if a2 - c2 = t then
          p (a1, a2) * row p b1 * p (c1, c2) * row p (a1 + b1 - c1)
        else 0 := by
  classical
  rw [F_eq_constrained1]
  have hreorder : ∀ (a1 : ZMod n) (a2 : ZMod m) (b1 : ZMod n),
      (∑ b2 : ZMod m, ∑ c1 : ZMod n, ∑ c2 : ZMod m,
        if a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
        else 0)
      = ∑ c1 : ZMod n, ∑ c2 : ZMod m, ∑ b2 : ZMod m,
        if a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
        else 0 := by
    intro a1 a2 b1
    exact sum_comm_triple (fun (b2 : ZMod m) (c1 : ZMod n) (c2 : ZMod m) =>
      if a2 - c2 = t then
        p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
      else 0)
  simp_rw [hreorder]
  have hb : ∀ (a1 : ZMod n) (a2 : ZMod m) (b1 : ZMod n)
      (c1 : ZMod n) (c2 : ZMod m),
      (∑ b2 : ZMod m,
        if a2 - c2 = t then
          p (a1, a2) * p (b1, b2) * p (c1, c2) * row p (a1 + b1 - c1)
        else 0)
      = if a2 - c2 = t then
          p (a1, a2) * row p b1 * p (c1, c2) * row p (a1 + b1 - c1)
        else 0 := by
    intro a1 a2 b1 c1 c2
    rw [sum_ite_factor4 (P := a2 - c2 = t) (A := p (a1, a2))
      (B := p (c1, c2)) (C := row p (a1 + b1 - c1))
      (f := fun y : ZMod m => p (b1, y))]
    by_cases h : a2 - c2 = t
    · rw [if_pos h, if_pos h]
      rw [show row p b1 = ∑ y : ZMod m, p (b1, y) from rfl]
    · rw [if_neg h, if_neg h]
  simp_rw [hb]

private lemma sum_five_reorder {A B C D E R : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [AddCommMonoid R]
    (f : A → B → C → D → E → R) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, f a b c d e)
      = ∑ b : B, ∑ e : E, ∑ a : A, ∑ c : C, ∑ d : D, f a b c d e := by
  calc (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, f a b c d e)
      = ∑ b : B, ∑ a : A, ∑ c : C, ∑ d : D, ∑ e : E, f a b c d e := Finset.sum_comm
    _ = ∑ b : B, ∑ a : A, ∑ c : C, ∑ e : E, ∑ d : D, f a b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ b : B, ∑ a : A, ∑ e : E, ∑ c : C, ∑ d : D, f a b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ b : B, ∑ e : E, ∑ a : A, ∑ c : C, ∑ d : D, f a b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

private lemma F_eq_constrained3 (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    F4 p t = ∑ u : ZMod m, ∑ w : ZMod m, if u - w = t then T p u w else 0 := by
  classical
  rw [F_eq_constrained2]
  simp_rw [sum_five_reorder (fun (a1 : ZMod n) (a2 : ZMod m) (b1 : ZMod n)
    (c1 : ZMod n) (c2 : ZMod m) =>
      if a2 - c2 = t then
        p (a1, a2) * row p b1 * p (c1, c2) * row p (a1 + b1 - c1)
      else 0)]
  have hpull : ∀ (u w : ZMod m),
      (∑ a : ZMod n, ∑ b : ZMod n, ∑ c : ZMod n,
        if u - w = t then p (a, u) * row p b * p (c, w) * row p (a + b - c) else 0)
      = if u - w = t then
        ∑ a : ZMod n, ∑ b : ZMod n, ∑ c : ZMod n,
          p (a, u) * row p b * p (c, w) * row p (a + b - c)
        else 0 := by
    intro u w
    by_cases h : u - w = t
    · simp only [h, ite_true]
    · simp [h]
  simp_rw [hpull]
  rfl

private lemma F_autocorr (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    F4 p t = ∑ z : ZMod n, ∑ x : ZMod m, q p z (x + t) * q p z x := by
  rw [F_eq_constrained3, T_constraint]

private def s (p : ZMod n × ZMod m → ℝ) (z : ZMod n) : ℝ :=
  ∑ x : ZMod m, q p z x

private lemma row_nonneg (p : ZMod n × ZMod m → ℝ) (hp : ∀ x, 0 ≤ p x) (a : ZMod n) :
    0 ≤ row p a := by
  unfold row
  exact Finset.sum_nonneg (fun x _ => hp (a, x))

private lemma q_nonneg (p : ZMod n × ZMod m → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : ZMod n) (x : ZMod m) : 0 ≤ q p z x := by
  unfold q
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp (a, x)) (row_nonneg p hp (z - a)))

private lemma s_nonneg (p : ZMod n × ZMod m → ℝ) (hp : ∀ x, 0 ≤ p x) (z : ZMod n) :
    0 ≤ s p z := by
  unfold s
  exact Finset.sum_nonneg (fun x _ => q_nonneg p hp z x)

private lemma sum_q (p : ZMod n × ZMod m → ℝ) (z : ZMod n) :
    s p z = ∑ a : ZMod n, row p a * row p (z - a) := by
  unfold s q
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  rfl

private lemma sum_autocorr {H : Type*} [AddCommGroup H] [Fintype H] (f : H → ℝ) :
    (∑ t : H, ∑ x : H, f (x + t) * f x) = (∑ x : H, f x) ^ 2 := by
  calc (∑ t : H, ∑ x : H, f (x + t) * f x)
      = ∑ x : H, ∑ t : H, f (x + t) * f x := Finset.sum_comm
    _ = ∑ x : H, (∑ y : H, f y) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul]
      have hsum : (∑ t : H, f (x + t)) = ∑ y : H, f y :=
        Fintype.sum_equiv (Equiv.addLeft x)
          (fun t : H => f (x + t))
          (fun y : H => f y)
          (fun t => rfl)
      rw [hsum]
    _ = ∑ x : H, ∑ y : H, f y * f x := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_mul (Finset.univ) (fun y : H => f y) (f x)
    _ = ∑ y : H, ∑ x : H, f y * f x := Finset.sum_comm
    _ = (∑ y : H, f y) * (∑ x : H, f x) := by
      rw [Finset.sum_mul_sum]
    _ = (∑ x : H, f x) ^ 2 := by ring

private lemma Z_eq (p : ZMod n × ZMod m → ℝ) :
    (∑ t : ZMod m, F4 p t) = ∑ z : ZMod n, (s p z) ^ 2 := by
  have h1 : ∀ t : ZMod m, F4 p t = ∑ z : ZMod n, ∑ x : ZMod m, q p z (x + t) * q p z x :=
    fun t => F_autocorr p t
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  exact sum_autocorr (fun x : ZMod m => q p z x)

private lemma Z_pos (p : ZMod n × ZMod m → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : (∑ x, p x) = 1) : 0 < ∑ t : ZMod m, F4 p t := by
  rw [Z_eq]
  have hex : ∃ x : ZMod n × ZMod m, 0 < p x := by
    by_contra h
    push_neg at h
    have hle : (∑ x, p x) ≤ ∑ _x : ZMod n × ZMod m, (0 : ℝ) :=
      Finset.sum_le_sum (fun x _ => h x)
    rw [hp1] at hle
    norm_num at hle
  obtain ⟨⟨a, b⟩, hpos⟩ := hex
  have hrow : 0 < row p a := by
    unfold row
    have hle : p (a, b) ≤ ∑ x : ZMod m, p (a, x) :=
      Finset.single_le_sum (fun x _ => hp0 (a, x)) (Finset.mem_univ b)
    linarith
  have hs : 0 < s p (a + a) := by
    rw [sum_q]
    have hterm : 0 < row p a * row p (a + a - a) := by
      have hsub : a + a - a = a := by abel
      rw [hsub]
      exact mul_pos hrow hrow
    have hle : row p a * row p (a + a - a) ≤
        ∑ c : ZMod n, row p c * row p (a + a - c) :=
      Finset.single_le_sum
        (fun c _ => mul_nonneg (row_nonneg p hp0 c) (row_nonneg p hp0 (a + a - c)))
        (Finset.mem_univ a)
    linarith
  have hsingle : 0 < (s p (a + a)) ^ 2 := pow_pos hs 2
  have hle : (s p (a + a)) ^ 2 ≤ ∑ z : ZMod n, (s p z) ^ 2 :=
    Finset.single_le_sum (fun z _ => sq_nonneg (s p z)) (Finset.mem_univ (a + a))
  linarith

private lemma q_eq_zero_of_s_eq_zero (p : ZMod n × ZMod m → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (z : ZMod n) (hs : s p z = 0) (x : ZMod m) :
    q p z x = 0 := by
  have hle : q p z x ≤ ∑ y : ZMod m, q p z y :=
    Finset.single_le_sum (fun y _ => q_nonneg p hp0 z y) (Finset.mem_univ x)
  have hsum : (∑ y : ZMod m, q p z y) = 0 := hs
  have hnn : 0 ≤ q p z x := q_nonneg p hp0 z x
  linarith

lemma decomposition (p : ZMod n × ZMod m → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : (∑ x, p x) = 1) :
    let F : ZMod m → ℝ := F4 p
    let Z := ∑ t : ZMod m, F t
    0 < Z ∧ ∃ (w : ZMod n → ℝ) (f : ZMod n → ZMod m → ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
      (∀ z, ∑ x, f z x = 1) ∧
      (∀ t, F t / Z = ∑ z, w z * ∑ x, f z (x + t) * f z x) := by
  classical
  let Z := ∑ t : ZMod m, F4 p t
  have hZpos : 0 < Z := Z_pos p hp0 hp1
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  let w : ZMod n → ℝ := fun z => (s p z) ^ 2 / Z
  let f : ZMod n → ZMod m → ℝ := fun z x =>
    if s p z = 0 then (if x = 0 then 1 else 0) else q p z x / s p z
  have hw_nonneg : ∀ z, 0 ≤ w z := by
    intro z
    exact div_nonneg (sq_nonneg (s p z)) (le_of_lt hZpos)
  have hw_sum : (∑ z : ZMod n, w z) = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, ← Z_eq]
    exact div_self hZne
  have hf_nonneg : ∀ z x, 0 ≤ f z x := by
    intro z x
    dsimp [f]
    by_cases h0 : s p z = 0
    · rw [if_pos h0]
      by_cases hx : x = 0 <;> simp [hx]
    · have hspos : 0 < s p z := lt_of_le_of_ne (s_nonneg p hp0 z) (Ne.symm h0)
      rw [if_neg h0]
      exact div_nonneg (q_nonneg p hp0 z x) (le_of_lt hspos)
  have hf_sum : ∀ z : ZMod n, (∑ x : ZMod m, f z x) = 1 := by
    intro z
    dsimp [f]
    by_cases h0 : s p z = 0
    · simp only [h0, ite_true]
      rw [Finset.sum_ite_eq']
      simp
    · have hspos : 0 < s p z := lt_of_le_of_ne (s_nonneg p hp0 z) (Ne.symm h0)
      simp only [h0, ite_false]
      rw [← Finset.sum_div]
      change s p z / s p z = 1
      exact div_self h0
  have hterm : ∀ (t : ZMod m) (z : ZMod n),
      w z * (∑ x : ZMod m, f z (x + t) * f z x)
        = (∑ x : ZMod m, q p z (x + t) * q p z x) / Z := by
    intro t z
    by_cases h0 : s p z = 0
    · have hq0 : ∀ x : ZMod m, q p z x = 0 :=
        fun x => q_eq_zero_of_s_eq_zero p hp0 z h0 x
      have hw0 : w z = 0 := by
        dsimp [w]
        rw [h0]
        simp
      rw [hw0]
      have hqsum : (∑ x : ZMod m, q p z (x + t) * q p z x) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [hq0 (x + t), hq0 x]
        ring
      rw [hqsum]
      simp
    · have hspos : 0 < s p z := lt_of_le_of_ne (s_nonneg p hp0 z) (Ne.symm h0)
      have hsne : (s p z) ^ 2 ≠ 0 := pow_ne_zero 2 h0
      have hauto : (∑ x : ZMod m, f z (x + t) * f z x)
          = (∑ x : ZMod m, q p z (x + t) * q p z x) / (s p z) ^ 2 := by
        have hfx : ∀ x : ZMod m, f z x = q p z x / s p z := by
          intro x
          dsimp [f]
          rw [if_neg h0]
        simp_rw [hfx]
        calc (∑ x : ZMod m, (q p z (x + t) / s p z) * (q p z x / s p z))
            = ∑ x : ZMod m, (q p z (x + t) * q p z x) / (s p z) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x _
              field_simp [h0]
          _ = (∑ x : ZMod m, q p z (x + t) * q p z x) / (s p z) ^ 2 := by
              rw [Finset.sum_div]
      rw [hauto]
      dsimp [w]
      field_simp [hZne, hsne]
  have hmain : ∀ t : ZMod m,
      F4 p t / Z = ∑ z : ZMod n, w z * ∑ x : ZMod m, f z (x + t) * f z x := by
    intro t
    rw [F_autocorr]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    exact (hterm t z).symm
  exact ⟨hZpos, w, f, hw_nonneg, hw_sum, hf_nonneg, hf_sum, hmain⟩

end FourthClockAux

open scoped BigOperators

namespace FourthClockNineAux

private lemma cos_pi_div_nine_lt : Real.cos (Real.pi / 9) < (99 : ℝ) / 101 := by
  set x : ℝ := Real.pi / 9 with hxdef
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_pos : 0 < x := by rw [hxdef]; positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hx3 : x > (1 : ℝ) / 3 := by rw [hxdef]; linarith
  have hx2 : x < (1 : ℝ) / 2 := by rw [hxdef]; linarith
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_pos hx_pos]
    linarith
  have hb := Real.cos_bound hxabs
  have h1 : Real.cos x - (1 - x^2 / 2) ≤ |x|^4 * (5 / 96) :=
    (le_abs_self _).trans hb
  have hx2ge : (1 : ℝ) / 9 < x^2 := by
    have hp : 0 < x + 1 / 3 := by linarith
    have hm := mul_pos (sub_pos.mpr hx3) hp
    nlinarith
  have hx4le : |x|^4 ≤ (1 : ℝ) / 16 := by
    rw [abs_of_pos hx_pos]
    have hp : 0 < x + 1 / 2 := by linarith
    have hm := mul_pos (sub_pos.mpr hx2) hp
    have hx2le : x^2 < 1 / 4 := by nlinarith
    have : x^4 = (x^2)^2 := by ring
    rw [this]
    nlinarith [sq_nonneg (x^2)]
  have hb2 : |x|^4 * (5 / 96) ≤ (1 : ℝ) / 16 * (5 / 96) := by
    nlinarith [abs_nonneg x]
  have hmain : Real.cos x ≤ 1 - x^2 / 2 + |x|^4 * (5 / 96) := by linarith
  have hx2half : (1 : ℝ) / 18 < x^2 / 2 := by linarith
  norm_num at hb2
  norm_num
  linarith

private lemma cos_two_pi_div_nine_pos : 0 < Real.cos (2 * Real.pi / 9) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma cos_four_pi_div_nine_pos : 0 < Real.cos (2 * Real.pi * 2 / 9) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma fourier_pos : ∀ k : Fin 9,
    0 < (99 : ℝ) / 200 + (101 : ℝ) / 200 *
       Real.cos (2 * Real.pi * (k.val : ℝ) / 9) := by
  intro k
  fin_cases k
  · norm_num
  · norm_num
    nlinarith [cos_two_pi_div_nine_pos]
  · norm_num
    nlinarith [cos_four_pi_div_nine_pos]
  · norm_num
    rw [show 2 * Real.pi * (3 : ℝ) / 9 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (4 : ℝ) / 9 = Real.pi - Real.pi / 9 by ring,
      Real.cos_pi_sub]
    nlinarith [cos_pi_div_nine_lt]
  · norm_num
    rw [show 2 * Real.pi * (5 : ℝ) / 9 = 2 * Real.pi - 2 * Real.pi * 4 / 9 by ring,
      Real.cos_two_pi_sub]
    rw [show 2 * Real.pi * 4 / 9 = Real.pi - Real.pi / 9 by ring,
      Real.cos_pi_sub]
    nlinarith [cos_pi_div_nine_lt]
  · norm_num
    rw [show 2 * Real.pi * (6 : ℝ) / 9 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.cos_two_pi_sub]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (7 : ℝ) / 9 = 2 * Real.pi - 2 * Real.pi * 2 / 9 by ring,
      Real.cos_two_pi_sub]
    nlinarith [cos_four_pi_div_nine_pos]
  · norm_num
    rw [show 2 * Real.pi * (8 : ℝ) / 9 = 2 * Real.pi - 2 * Real.pi / 9 by ring,
      Real.cos_two_pi_sub]
    nlinarith [cos_two_pi_div_nine_pos]

private lemma support_card_le_two
    (f : ZMod 9 → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hq : ∀ t : ZMod 9, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (∑ x : ZMod 9, f (x + t) * f x) = 0)
    (x0 : ZMod 9) (hx0 : 0 < f x0) :
    (Finset.univ.filter (fun x : ZMod 9 => 0 < f x)).card ≤ 2 := by
  classical
  let S : Finset (ZMod 9) := Finset.univ.filter (fun x : ZMod 9 => 0 < f x)
  have hdiff : ∀ y ∈ S, y = x0 ∨ y = x0 + 1 ∨ y = x0 - 1 := by
    intro y hy
    have hypos : 0 < f y := by
      simpa [S] using hy
    by_contra hnot
    let t : ZMod 9 := y - x0
    have ht0 : t ≠ 0 := by
      intro h
      apply hnot
      left
      calc y = (y - x0) + x0 := by abel
        _ = 0 + x0 := by rw [show y - x0 = 0 from h]
        _ = x0 := by abel
    have ht1 : t ≠ 1 := by
      intro h
      apply hnot
      right; left
      calc y = (y - x0) + x0 := by abel
        _ = 1 + x0 := by rw [show y - x0 = 1 from h]
        _ = x0 + 1 := by abel
    have htn : t ≠ -1 := by
      intro h
      apply hnot
      right; right
      calc y = (y - x0) + x0 := by abel
        _ = -1 + x0 := by rw [show y - x0 = -1 from h]
        _ = x0 - 1 := by abel
    have hq0 := hq t ht0 ht1 htn
    have hx0t : x0 + t = y := by
      dsimp [t]
      abel
    have hterm : 0 < f (x0 + t) * f x0 := by
      rw [hx0t]
      exact mul_pos hypos hx0
    have hle : f (x0 + t) * f x0 ≤ ∑ x : ZMod 9, f (x + t) * f x :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hf0 (x + t)) (hf0 x))
        (Finset.mem_univ x0)
    linarith
  have hq2 : (∑ x : ZMod 9, f (x + 2) * f x) = 0 := by
    apply hq (2 : ZMod 9)
    · decide
    · decide
    · decide
  by_cases hp : 0 < f (x0 + 1)
  · have hsub : S ⊆ ({x0, x0 + 1} : Finset (ZMod 9)) := by
      intro y hy
      have hypos : 0 < f y := by simpa [S] using hy
      rcases hdiff y hy with h | h | h
      · simp [h]
      · simp [h]
      · exfalso
        have hterm : 0 < f (y + 2) * f y := by
          have hy2 : y + 2 = x0 + 1 := by rw [h]; abel
          rw [hy2]
          exact mul_pos hp hypos
        have hle : f (y + 2) * f y ≤ ∑ x : ZMod 9, f (x + 2) * f x :=
          Finset.single_le_sum (fun x _ => mul_nonneg (hf0 (x + 2)) (hf0 x))
            (Finset.mem_univ y)
        linarith
    have hcard : S.card ≤ ({x0, x0 + 1} : Finset (ZMod 9)).card :=
      Finset.card_le_card hsub
    have hle2 : ({x0, x0 + 1} : Finset (ZMod 9)).card ≤ 2 := Finset.card_le_two
    exact hcard.trans hle2
  · have hplus0 : f (x0 + 1) = 0 := by
      have hnn := hf0 (x0 + 1)
      linarith
    have hsub : S ⊆ ({x0, x0 - 1} : Finset (ZMod 9)) := by
      intro y hy
      have hypos : 0 < f y := by simpa [S] using hy
      rcases hdiff y hy with h | h | h
      · simp [h]
      · exfalso
        rw [h] at hypos
        linarith
      · simp [h]
    have hcard : S.card ≤ ({x0, x0 - 1} : Finset (ZMod 9)).card :=
      Finset.card_le_card hsub
    have hle2 : ({x0, x0 - 1} : Finset (ZMod 9)).card ≤ 2 := Finset.card_le_two
    exact hcard.trans hle2

private lemma autocorr_sq_ge_half (f : ZMod 9 → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfsum : (∑ x : ZMod 9, f x) = 1)
    (hq : ∀ t : ZMod 9, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (∑ x : ZMod 9, f (x + t) * f x) = 0) :
    (1 : ℝ) / 2 ≤ ∑ x : ZMod 9, f x ^ 2 := by
  classical
  let S : Finset (ZMod 9) := Finset.univ.filter (fun x : ZMod 9 => 0 < f x)
  have hex : ∃ x : ZMod 9, 0 < f x := by
    by_contra h
    have hall : ∀ x : ZMod 9, f x = 0 := by
      intro x
      have hx : ¬ (0 < f x) := fun hx => h ⟨x, hx⟩
      have hnn := hf0 x
      linarith
    have hz : (∑ x : ZMod 9, f x) = 0 := by simp [hall]
    linarith
  obtain ⟨x0, hx0⟩ := hex
  have hcard : S.card ≤ 2 := support_card_le_two f hf0 hq x0 hx0
  have hsumS : (∑ x ∈ S, f x) = 1 := by
    rw [← hfsum]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    have hxnot : ¬ (0 < f x) := by
      intro hxpos
      apply hx
      simp [S, hxpos]
    have hnn := hf0 x
    linarith
  have hCauchy : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * (∑ x ∈ S, f x ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hsqnn : 0 ≤ ∑ x ∈ S, f x ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg (f x))
  have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) * (∑ x ∈ S, f x ^ 2) := by
    simpa [hsumS] using hCauchy
  have h2 : (S.card : ℝ) * (∑ x ∈ S, f x ^ 2) ≤ 2 * (∑ x ∈ S, f x ^ 2) :=
    mul_le_mul_of_nonneg_right hcardR hsqnn
  have h3 : (1 : ℝ) ≤ 2 * (∑ x ∈ S, f x ^ 2) := le_trans h1 h2
  have hsq_eq : (∑ x : ZMod 9, f x ^ 2) = ∑ x ∈ S, f x ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    have hxnot : ¬ (0 < f x) := by
      intro hxpos
      apply hx
      simp [S, hxpos]
    have hzero : f x = 0 := by
      have hnn := hf0 x
      linarith
    simp [hzero]
  linarith

private noncomputable def p9 : ZMod 9 → ℝ := fun t =>
  if t = 0 then 99 / 200 else if t = 1 ∨ t = -1 then 101 / 400 else 0

private lemma no_mixture :
    ¬ (∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod 9 → ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
      (∀ z, ∑ x, f z x = 1) ∧
      (∀ t, p9 t = ∑ z, w z * ∑ x, f z (x + t) * f z x)) := by
  classical
  rintro ⟨d, w, f, hw0, hwsum, hf0, hfsum, heq⟩
  have hcomp : ∀ z : Fin d, 0 < w z → ∀ t : ZMod 9,
      t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (∑ x : ZMod 9, f z (x + t) * f z x) = 0 := by
    intro z hwz t ht0 ht1 htn
    have htnor : ¬ (t = 1 ∨ t = -1) := by
      intro h
      rcases h with h | h
      · exact ht1 h
      · exact htn h
    have hpzero : p9 t = 0 := by
      dsimp [p9]
      rw [if_neg ht0, if_neg htnor]
    have hsumzero : (∑ z' : Fin d, w z' * (∑ x : ZMod 9, f z' (x + t) * f z' x)) = 0 := by
      rw [← heq t, hpzero]
    have hterm_nonneg : ∀ z' ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ w z' * (∑ x : ZMod 9, f z' (x + t) * f z' x) := by
      intro z' _
      apply mul_nonneg (hw0 z')
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf0 z' (x + t)) (hf0 z' x))
    have hle : w z * (∑ x : ZMod 9, f z (x + t) * f z x) ≤
        ∑ z' : Fin d, w z' * (∑ x : ZMod 9, f z' (x + t) * f z' x) :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_univ z)
    have hterm0 : w z * (∑ x : ZMod 9, f z (x + t) * f z x) = 0 := by
      apply le_antisymm
      · rw [hsumzero] at hle
        exact hle
      · exact hterm_nonneg z (Finset.mem_univ z)
    exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwz)
  have hpointwise : ∀ z : Fin d,
      w z * (1 / 2) ≤ w z * (∑ x : ZMod 9, f z x ^ 2) := by
    intro z
    by_cases hw : w z = 0
    · simp [hw]
    · have hwpos : 0 < w z := lt_of_le_of_ne (hw0 z) (Ne.symm hw)
      have hsq : (1 : ℝ) / 2 ≤ ∑ x : ZMod 9, f z x ^ 2 :=
        autocorr_sq_ge_half (f z) (hf0 z) (hfsum z) (hcomp z hwpos)
      exact mul_le_mul_of_nonneg_left hsq (hw0 z)
  have hge : (1 : ℝ) / 2 ≤ ∑ z : Fin d, w z * (∑ x : ZMod 9, f z x ^ 2) := by
    calc (1 : ℝ) / 2 = ∑ z : Fin d, w z * (1 / 2) := by
          rw [← Finset.sum_mul, hwsum]
          norm_num
      _ ≤ ∑ z : Fin d, w z * (∑ x : ZMod 9, f z x ^ 2) :=
          Finset.sum_le_sum (fun z _ => hpointwise z)
  have hp0 : p9 0 = (99 : ℝ) / 200 := by
    dsimp [p9]
  have heq0 : (99 : ℝ) / 200 = ∑ z : Fin d, w z * (∑ x : ZMod 9, f z x ^ 2) := by
    rw [← hp0]
    have h := heq 0
    rw [h]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  linarith

private lemma p9_nonneg (t : ZMod 9) : 0 ≤ p9 t := by
  dsimp [p9]
  split_ifs <;> norm_num

private lemma p9_sum : (∑ t : ZMod 9, p9 t) = 1 := by
  let S : Finset (ZMod 9) := {0, 1, -1}
  have hsub : (∑ t ∈ S, p9 t) = ∑ t : ZMod 9, p9 t := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    have hx0 : x ≠ 0 := by
      intro h
      apply hx
      simp [S, h]
    have hx1 : x ≠ 1 := by
      intro h
      apply hx
      simp [S, h]
    have hxn : x ≠ -1 := by
      intro h
      apply hx
      simp [S, h]
    dsimp [p9]
    simp [hx0, hx1, hxn]
  rw [← hsub]
  dsimp [S]
  have h0 : (0 : ZMod 9) ∉ ({1, -1} : Finset (ZMod 9)) := by decide
  have h1 : (1 : ZMod 9) ∉ ({( -1 : ZMod 9)} : Finset (ZMod 9)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1]
  dsimp [p9]
  have h10 : (1 : ZMod 9) ≠ 0 := by decide
  simp [h10]
  norm_num

lemma part9 :
    (let p : ZMod 9 → ℝ := fun t => if t = 0 then 99 / 200 else
       if t = 1 ∨ t = -1 then 101 / 400 else 0
     (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
     (∀ k : Fin 9, 0 < (99 : ℝ) / 200 + (101 : ℝ) / 200 *
       Real.cos (2 * Real.pi * (k.val : ℝ) / 9)) ∧
     ¬ (∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod 9 → ℝ),
       (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
       (∀ z, ∑ x, f z x = 1) ∧
       (∀ t, p t = ∑ z, w z * ∑ x, f z (x + t) * f z x))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact p9_nonneg
  · exact p9_sum
  · exact fourier_pos
  · exact no_mixture

end FourthClockNineAux


theorem Conjectures.Collatz.FourthClockMixture : (by
  classical
  exact ((∀ (n m : ℕ) [NeZero n] [NeZero m] (p : ZMod n × ZMod m → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
    let F : ZMod m → ℝ := fun t =>
      ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0
    let Z := ∑ t, F t
    0 < Z ∧ ∃ (w : ZMod n → ℝ) (f : ZMod n → ZMod m → ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
      (∀ z, ∑ x, f z x = 1) ∧
      (∀ t, F t / Z = ∑ z, w z * ∑ x, f z (x + t) * f z x)) ∧
    (let p : ZMod 9 → ℝ := fun t => if t = 0 then 99 / 200 else
       if t = 1 ∨ t = -1 then 101 / 400 else 0
     (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
     (∀ k : Fin 9, 0 < (99 : ℝ) / 200 + (101 : ℝ) / 200 *
       Real.cos (2 * Real.pi * (k.val : ℝ) / 9)) ∧
     ¬ (∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod 9 → ℝ),
       (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
       (∀ z, ∑ x, f z x = 1) ∧
       (∀ t, p t = ∑ z, w z * ∑ x, f z (x + t) * f z x))))) := by
  classical
  constructor
  · intro n m hn hm p hp0 hp1
    exact FourthClockAux.decomposition p hp0 hp1
  · exact FourthClockNineAux.part9
