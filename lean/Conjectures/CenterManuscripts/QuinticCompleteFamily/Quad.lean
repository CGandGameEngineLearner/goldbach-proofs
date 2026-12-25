import Mathlib

/-! Reading a quadratic polynomial off the base three coefficients of a square.
M = -2 + sum_i n_i X^(3^i). The coefficient of M^2 at the base three position of a monomial m of
degree at most two is a fixed nonzero multiple of n^m. -/

open Polynomial

namespace QCF
noncomputable section

def pos {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ i : Fin k, m i * 3 ^ (i : ℕ)

theorem pos_succ {k : ℕ} (m : Fin (k + 1) → ℕ) :
    pos m = m 0 + 3 * pos (fun i : Fin k => m i.succ) := by
  unfold pos
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.val_succ, pow_succ]; ring

theorem pos_inj : ∀ {k : ℕ} (f g : Fin k → ℕ), (∀ i, f i < 3) → (∀ i, g i < 3) →
    pos f = pos g → f = g
  | 0, f, g, _, _, _ => funext (fun i => i.elim0)
  | k + 1, f, g, hf, hg, h => by
    rw [pos_succ f, pos_succ g] at h
    have h0 : f 0 = g 0 := by have := hf 0; have := hg 0; omega
    have h1 : pos (fun i : Fin k => f i.succ) = pos (fun i : Fin k => g i.succ) := by omega
    have := pos_inj _ _ (fun i => hf _) (fun i => hg _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun this j) i

theorem pos_add {k : ℕ} (f g : Fin k → ℕ) : pos (f + g) = pos f + pos g := by
  unfold pos; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); simp only [Pi.add_apply]; ring

theorem pos_single {k : ℕ} (i : Fin k) : pos (⇑(Finsupp.single i 1)) = 3 ^ (i : ℕ) := by
  unfold pos
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

def mu {k : ℕ} : Option (Fin k) → (Fin k →₀ ℕ)
  | none => 0
  | some i => Finsupp.single i 1

def cf {k : ℕ} (n : Fin k → ℤ) : Option (Fin k) → ℚ
  | none => -2
  | some i => (n i : ℚ)

def nn {k : ℕ} : Option (Fin k) → ℕ
  | none => 1
  | some _ => 0

def dg {k : ℕ} (m : Fin k →₀ ℕ) : ℕ := ∑ i : Fin k, m i

def mono {k : ℕ} (n : Fin k → ℤ) (m : Fin k →₀ ℕ) : ℚ := ∏ i : Fin k, (n i : ℚ) ^ (m i)

theorem mono_add {k : ℕ} (n : Fin k → ℤ) (m m' : Fin k →₀ ℕ) :
    mono n (m + m') = mono n m * mono n m' := by
  unfold mono; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_); rw [Finsupp.add_apply, pow_add]

theorem dg_add {k : ℕ} (m m' : Fin k →₀ ℕ) : dg (m + m') = dg m + dg m' := by
  unfold dg; rw [← Finset.sum_add_distrib]; rfl

theorem cf_eq {k : ℕ} (n : Fin k → ℤ) (a : Option (Fin k)) :
    cf n a = (-2) ^ nn a * mono n (mu a) := by
  cases a with
  | none => simp [cf, nn, mu, mono]
  | some i =>
    simp only [cf, nn, mu, mono, pow_zero, one_mul]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

theorem nn_dg {k : ℕ} (a : Option (Fin k)) : nn a + dg (mu a) = 1 := by
  cases a with
  | none => simp [nn, mu, dg]
  | some i =>
    simp only [nn, mu, dg, zero_add]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

theorem mu_lt {k : ℕ} (a : Option (Fin k)) (i : Fin k) : mu a i ≤ 1 := by
  cases a with
  | none => simp [mu]
  | some j =>
    simp only [mu, Finsupp.single_apply]; split_ifs <;> omega

theorem pos_mu {k : ℕ} (a : Option (Fin k)) :
    pos (⇑(mu a)) = (match a with | none => 0 | some i => 3 ^ (i : ℕ)) := by
  cases a with
  | none => simp [mu, pos]
  | some i => exact pos_single i

/-- M = -2 + sum n_i X^(3^i) -/
def Mq {k : ℕ} (n : Fin k → ℤ) : ℚ[X] := C (-2) + ∑ i : Fin k, C (n i : ℚ) * X ^ (3 ^ (i : ℕ))

theorem Mq_eq {k : ℕ} (n : Fin k → ℤ) :
    Mq n = ∑ a : Option (Fin k), C (cf n a) * X ^ (pos (⇑(mu a))) := by
  rw [Fintype.sum_option, Mq]
  congr 1
  · simp [cf, mu, pos]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pos_mu]; rfl

theorem Mq_sq {k : ℕ} (n : Fin k → ℤ) :
    Mq n ^ 2 = ∑ ab : Option (Fin k) × Option (Fin k),
      C (cf n ab.1 * cf n ab.2) * X ^ (pos (⇑(mu ab.1 + mu ab.2))) := by
  rw [sq, Mq_eq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Finsupp.coe_add, pos_add, pow_add, C_mul]; ring

def cnt {k : ℕ} (m : Fin k →₀ ℕ) : ℕ :=
  (Finset.univ.filter (fun ab : Option (Fin k) × Option (Fin k) => mu ab.1 + mu ab.2 = m)).card

theorem lt3_of_dg {k : ℕ} (m : Fin k →₀ ℕ) (h : dg m ≤ 2) (i : Fin k) : m i < 3 := by
  have : m i ≤ dg m := Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

theorem Mq_sq_coeff {k : ℕ} (n : Fin k → ℤ) (m : Fin k →₀ ℕ) (h : dg m ≤ 2) :
    (Mq n ^ 2).coeff (pos (⇑m)) = (cnt m : ℚ) * ((-2) ^ (2 - dg m) * mono n m) := by
  rw [Mq_sq, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have key : ∀ ab : Option (Fin k) × Option (Fin k),
      (if pos (⇑m) = pos (⇑(mu ab.1 + mu ab.2)) then cf n ab.1 * cf n ab.2 else 0) =
      (if mu ab.1 + mu ab.2 = m then (-2) ^ (2 - dg m) * mono n m else 0) := by
    intro ab
    by_cases hab : mu ab.1 + mu ab.2 = m
    · rw [if_pos (by rw [hab]), if_pos hab, cf_eq, cf_eq, ← hab, mono_add, dg_add]
      have h1 := nn_dg ab.1
      have h2 := nn_dg ab.2
      rw [show 2 - (dg (mu ab.1) + dg (mu ab.2)) = nn ab.1 + nn ab.2 by omega, pow_add]
      ring
    · rw [if_neg hab, if_neg]
      intro hp
      apply hab
      have := pos_inj _ _ (lt3_of_dg m h) (fun i => by
        rw [Finsupp.coe_add, Pi.add_apply]; have := mu_lt ab.1 i; have := mu_lt ab.2 i; omega) hp
      exact (DFunLike.coe_injective this).symm
  rw [Finset.sum_congr rfl (fun ab _ => key ab), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rfl

theorem cnt_pos {k : ℕ} (m : Fin k →₀ ℕ) (h : dg m ≤ 2) : 0 < cnt m := by
  apply Finset.card_pos.mpr
  have hc : Multiset.card (Finsupp.toMultiset m) = dg m := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
  have hm : Multiset.toFinsupp (Finsupp.toMultiset m) = m := Multiset.toFinsupp_eq_iff.mpr rfl
  generalize Finsupp.toMultiset m = s at hc hm
  have hs : Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 := by omega
  rcases hs with hs | hs | hs
  · refine ⟨(none, none), ?_⟩
    rw [Multiset.card_eq_zero.mp hs, Multiset.toFinsupp_zero] at hm
    simp [mu, ← hm]
  · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp hs
    refine ⟨(some i, none), ?_⟩
    rw [Multiset.toFinsupp_singleton] at hm
    simp [mu, ← hm]
  · obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hs
    refine ⟨(some i, some j), ?_⟩
    rw [show ({i, j} : Multiset (Fin k)) = {i} + {j} by rfl, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at hm
    simp [mu, ← hm]

/-- the weight of a monomial -/
def wt {k : ℕ} (m : Fin k →₀ ℕ) : ℚ := 1 / ((cnt m : ℚ) * (-2) ^ (2 - dg m))

/-- the linear functional attached to a quadratic polynomial -/
def Phi {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (v : ℚ[X]) : ℚ :=
  ∑ m ∈ q.support, (q.coeff m : ℚ) * wt m * v.coeff (pos (⇑m))

theorem Phi_add {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (v w : ℚ[X]) :
    Phi q (v + w) = Phi q v + Phi q w := by
  unfold Phi; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_); rw [coeff_add]; ring

theorem Phi_smul {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (c : ℚ) (v : ℚ[X]) :
    Phi q (C c * v) = c * Phi q v := by
  unfold Phi; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_); rw [coeff_C_mul]; ring

theorem Phi_zero {k : ℕ} (q : MvPolynomial (Fin k) ℤ) : Phi q 0 = 0 := by
  simp [Phi]

theorem dg_le {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (hq : q.totalDegree ≤ 2) (m : Fin k →₀ ℕ)
    (hm : m ∈ q.support) : dg m ≤ 2 := by
  have := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact le_trans this hq

theorem Phi_Mq {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (hq : q.totalDegree ≤ 2) (n : Fin k → ℤ) :
    Phi q (Mq n ^ 2) = ((MvPolynomial.eval n q : ℤ) : ℚ) := by
  rw [MvPolynomial.eval_eq', Phi]
  push_cast
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hd := dg_le q hq m hm
  rw [Mq_sq_coeff n m hd, wt]
  have h1 : (cnt m : ℚ) ≠ 0 := by have := cnt_pos m hd; positivity
  have h2 : ((-2 : ℚ)) ^ (2 - dg m) ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold mono
  field_simp

theorem Mq_coeff0 {k : ℕ} (n : Fin k → ℤ) : (Mq n ^ 2).coeff 0 = 4 := by
  rw [sq, mul_coeff_zero, Mq, coeff_add, coeff_C_zero, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [if_neg (fun h => absurd h.symm (pow_pos (by norm_num : (0:ℕ) < 3) _).ne'), mul_zero])]
  norm_num

theorem Mq_coeff_one {k : ℕ} (n : Fin (k + 1) → ℤ) : (Mq n).coeff 1 = (n 0 : ℚ) := by
  rw [Mq, coeff_add, coeff_C, if_neg one_ne_zero, zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [if_neg, mul_zero]
    intro h
    apply hi
    have : (i : ℕ) = 0 := by
      by_contra hne
      have : 3 ≤ 3 ^ (i : ℕ) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (i : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Fin.ext this
  · simp

theorem Mq_coeff1 {k : ℕ} (n : Fin (k + 1) → ℤ) : (Mq n ^ 2).coeff 1 = -4 * (n 0 : ℚ) := by
  have h0 : (Mq n).coeff 0 = -2 := by
    rw [Mq, coeff_add, coeff_C_zero, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_zero (fun i _ => by
      rw [if_neg (fun h => absurd h.symm (pow_pos (by norm_num : (0:ℕ) < 3) _).ne'), mul_zero])]
    norm_num
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (Mq n).coeff i * (Mq n).coeff j) 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
  rw [h0, Mq_coeff_one]
  ring

theorem Mq_natDeg {k : ℕ} (n : Fin k → ℤ) : (Mq n ^ 2).natDegree < 3 ^ k + 1 := by
  have h3 : 3 * (3 ^ k / 3) ≤ 3 ^ k := Nat.mul_div_le _ _
  refine lt_of_le_of_lt (natDegree_pow_le) ?_
  have : (Mq n).natDegree ≤ 3 ^ k / 3 := by
    rw [Mq]
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_X_pow, Nat.le_div_iff_mul_le (by norm_num), ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) i.isLt
  omega

end
end QCF
