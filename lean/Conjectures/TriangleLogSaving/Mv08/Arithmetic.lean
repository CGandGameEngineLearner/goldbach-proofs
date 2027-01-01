import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/

/-! ## Defs -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def P (X b : ℕ) := (Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
def a (p : ℕ) := (1 : ℝ) / ((p : ℝ)-1)
def h (X b : ℕ) := ∑ p ∈ P X b, a p
def H (X : ℕ) := h X 17 * h X 20 * h X 23
def J (X d : ℕ) := (Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
def w (n : ℕ) := if Nat.Prime n then Real.log (n : ℝ) else 0
def total (X : ℕ) (g : ℕ → ℕ → ℕ → ℝ) := ∑ p ∈ P X 17, ∑ q ∈ P X 20, ∑ r ∈ P X 23, g p q r
def L (t : ℕ) := (-1:ℝ) ^ t.primeFactorsList.length
def B (X d : ℕ) := ∑ t ∈ J X d, L t * w (X-d*t)
def cut (n j : ℕ) := ((Icc 1 n).filter fun a => a^j ≤ n).card
def mu (k : ℕ) := (ArithmeticFunction.moebius k : ℝ)
def vm (e : ℕ) := ArithmeticFunction.vonMangoldt e
def V (c q : ℕ) := ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
def R (X d c : ℕ) := ∑ t ∈ J X d, L t * V c (X-d*t)
def S (c q : ℕ) := ∑ k ∈ q.divisors.filter (· ≤ c),
  mu k * (Real.log ((q/k : ℕ) : ℝ) - ∑ e ∈ (q/k).divisors.filter (· ≤ c), vm e)
def T (X d c : ℕ) := ∑ t ∈ J X d, L t * S c (X-d*t)
def E (X d : ℕ) := ∑ t ∈ J X d, L t * (vm (X-d*t) - w (X-d*t))
def AllD (X : ℕ) (f : ℕ → Prop) : Prop :=
  ∀ p ∈ P X 17, ∀ q ∈ P X 20, ∀ r ∈ P X 23, f (p*q*r)

def BBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    AllD (2^k) (fun d => (d : ℝ) * |B (2^k) d| ≤ C * ((2^k : ℕ) : ℝ))
def EBound : Prop := ∀ᶠ k : ℕ in atTop,
    AllD (2^k) (fun d => (d : ℝ) * |E (2^k) d| ≤ ((2^k : ℕ) : ℝ))
def TBound : Prop := ∀ᶠ k : ℕ in atTop,
    AllD (2^k) (fun d => (d : ℝ) * |T (2^k) d (cut (2^k/d) 5)| ≤ ((2^k : ℕ) : ℝ))
end MvPairEight
end
end

/-! ## Partition -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))

lemma mu_mul {a b : ℕ} (h : a.Coprime b) : mu (a*b) = mu a * mu b := by
  unfold mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul]

/-- The nonzero Möbius coefficients with k ≤ h can be partitioned according to
the part of k supported by the prime divisors of U. -/
lemma mu_partition (U h : ℕ) (hu : 0 < U) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 h, mu k * f k) =
    ∑ b ∈ (Icc 1 h).filter (U.Coprime ·), mu b *
      ∑ a ∈ U.divisors.filter (fun a => b*a ≤ h), mu a * f (b*a) := by
  let t := ((Icc 1 h).filter (U.Coprime ·)).sigma fun b =>
    U.divisors.filter (fun a => b*a ≤ h)
  let p (u : (Σ _b : ℕ, ℕ)) := u.1*u.2
  have recover (u : (Σ _b : ℕ, ℕ)) (hu : u ∈ t) : (p u).gcd U = u.2 := by
    obtain ⟨hb,ha⟩ := mem_sigma.mp hu
    obtain ⟨v,hv⟩ := Nat.dvd_of_mem_divisors (mem_filter.mp ha).1
    have hc := (mem_filter.mp hb).2
    have hvc := hc.of_dvd_left (show v ∣ U by rw [hv]; exact dvd_mul_left _ _)
    unfold p
    rw [hv, Nat.mul_comm v u.2 |>.symm, Nat.gcd_mul_right, hvc.symm.gcd_eq_one, one_mul]
  have inj : Set.InjOn p t := by
    rintro ⟨b,a⟩ ha ⟨d,c⟩ hc he
    have ee : a = c := (recover _ ha).symm.trans ((congrArg (fun x => Nat.gcd x U) he).trans (recover _ hc))
    subst c
    have hap := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp ha).2).1
    have he' : b = d := Nat.eq_of_mul_eq_mul_right hap he
    rw [he']
  have hsub : t.image p ⊆ Icc 1 h := by
    intro m hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hb,ha⟩ := mem_sigma.mp hu
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp (mem_filter.mp hb).1).1
      (Nat.pos_of_mem_divisors (mem_filter.mp ha).1), (mem_filter.mp ha).2⟩
  have hold (k : ℕ) (hk : k ∈ Icc 1 h) (ho : k ∉ t.image p) : mu k * f k = 0 := by
    have hn : ¬ Squarefree k := by
      intro hsq
      obtain ⟨hk0,hkh⟩ := mem_Icc.mp hk
      let a := k.gcd U
      have ha : 0 < a := Nat.gcd_pos_of_pos_left U hk0
      have hd : a ∣ k := Nat.gcd_dvd_left k U
      have hv : a ∣ U := Nat.gcd_dvd_right k U
      have hcop : (k/a).Coprime U := by
        have hc : (k/a).Coprime a := Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel hd])
        have hc' : (k/a).Coprime (U/a) := Nat.coprime_div_gcd_div_gcd ha
        have he := hc.mul_right hc'
        rwa [Nat.mul_div_cancel' hv] at he
      apply ho
      refine mem_image.mpr ⟨⟨k/a,a⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hk0 hd) ha,(Nat.div_le_self k a).trans hkh⟩,
        hcop.symm⟩,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hu.ne'⟩,?_⟩⟩,Nat.div_mul_cancel hd⟩
      exact (Nat.div_mul_cancel hd).le.trans hkh
    rw [mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn, Int.cast_zero, zero_mul]
  rw [← sum_subset hsub hold, sum_image inj]
  simp only [mul_sum]
  rw [sum_sigma']
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hb,ha⟩ := mem_sigma.mp hu
  have hcop := (mem_filter.mp hb).2.of_dvd_left (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1)
  dsimp only [p]
  rw [mu_mul hcop.symm, mul_assoc]
end MvPairEight
end
end
/- Auxiliary elementary identities from liusongtang98’s verified MvPairEight.Basic05.lean (Apache-2.0). -/
namespace MvPairEight.Basic05
open Finset Real
noncomputable section
def muR (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)

lemma divisors_filter_eq (q c : ℕ) (hq : 1 ≤ q) :
    q.divisors.filter (· ≤ c) = (Finset.Icc 1 c).filter (· ∣ q) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hle⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hle⟩, hd⟩
  · rintro ⟨⟨h1, hle⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hle⟩

lemma abs_muR_le_one (k : ℕ) : |muR k| ≤ 1 := by
  have h : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  simpa [muR] using h

lemma log_sub_telescope (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) = ∑ j ∈ Finset.Icc 1 (m - 1),
      (Real.log ((j + 1 : ℕ) : ℝ) - Real.log ((j : ℕ) : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have h3 : ((m + 1 - 1 : ℕ)) = m := Nat.add_sub_cancel m 1
      rw [h3]
      have h1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert h2]
      rw [← ih]
      push_cast
      ring

lemma dlog_nonneg (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log ((j : ℕ) : ℝ) := by
  have h1 : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hjpos : (0:ℝ) < (j:ℝ) := by linarith
  have hle : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by push_cast; linarith
  have := Real.log_le_log hjpos hle
  linarith

end
end MvPairEight.Basic05

/-! ## route09.Short -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def Short (X d U : ℕ) := ∑ t ∈ J X d,
  L t * ((∑ m ∈ (X-d*t).divisors.filter (· ≤ U), mu m) * Real.log ((X-d*t : ℕ) : ℝ))

theorem Short_sum {X d U : ℕ} (hX : 1 ≤ X) :
    Short X d U = ∑ m ∈ Icc 1 U, mu m *
      ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t),
        L t * Real.log ((X-d*t : ℕ) : ℝ) := by
  rw [Short]
  calc
    _ = ∑ t ∈ J X d, ∑ m ∈ Icc 1 U,
          if m ∣ X-d*t then mu m * (L t * Real.log ((X-d*t : ℕ) : ℝ)) else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have hu := (mem_filter.mp ht).2.2
      have hy : 1 ≤ X-d*t := by omega
      rw [MvPairEight.Basic05.divisors_filter_eq _ _ hy, sum_mul, mul_sum, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum, sum_filter]

end MvPairEight
end
end

/-! ## route09.Moving -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def MV05 : Prop :=
open scoped Classical in
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let S := fun (c q : ℕ) => ∑ k ∈ q.divisors.filter (· ≤ c),
  mu k * (Real.log ((q/k : ℕ) : ℝ) - ∑ e ∈ (q/k).divisors.filter (· ≤ c), vm e)
let li := fun t : ℕ => (-1:ℝ)^t.primeFactorsList.length
let J := fun (n d a b : ℕ) => (Finset.Icc 1 n).filter fun t =>
  a ≤ t ∧ t ≤ b ∧ n ≤ 4*(d*t) ∧ 4*(d*t) ≤ 3*n
∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
  ∀ d : ℕ, 1 ≤ d → d^5 ≤ 8^5*n^3 → Nat.Coprime d n →
  ∀ c : ℕ, 1 ≤ c → d*c^5 ≤ n → ∀ a b : ℕ,
  |∑ t ∈ J n d a b, li t * S c (n-d*t)| <
    ε * ((n:ℝ)/d) / (Real.log n)^A

theorem cut_bounds {n j : ℕ} (hn : 1 ≤ n) :
    1 ≤ cut n j ∧ (cut n j)^j ≤ n := by
  let s := (Icc 1 n).filter fun a => a^j ≤ n
  have hne : s.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa⟩⟩
  have hs : s ⊆ Icc 1 (s.max' hne) :=
    fun _ ha => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, le_max' s _ ha⟩
  have hle := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
  exact ⟨card_pos.mpr hne, (Nat.pow_le_pow_left hle j).trans
    (mem_filter.mp (max'_mem s hne)).2⟩

theorem band_coprime {p k b : ℕ} (hk : 100 ≤ k)
    (hb : 1 ≤ b) (hp : p ∈ P (2^k) b) : p.Coprime (2^k) := by
  obtain ⟨hp', hva, _⟩ := (mem_filter.mp hp).2
  apply Nat.Coprime.pow_right
  apply (Nat.coprime_primes hp' Nat.prime_two).mpr
  rintro rfl
  apply (not_le.mpr hva)
  exact (Nat.pow_le_pow_right (by decide) hk).trans
    ((pow_one (2^k : ℕ)).symm.le.trans (Nat.pow_le_pow_right (by positivity) hb))

theorem triple_fifth {X p q r : ℕ} (hp : p ∈ P X 17)
    (hq : q ∈ P X 20) (hr : r ∈ P X 23) : (p*q*r)^5 ≤ 8^5 * X^3 := by
  have ha := (mem_filter.mp hp).2.2.2
  have hb := (mem_filter.mp hq).2.2.2
  have hc := (mem_filter.mp hr).2.2.2
  apply le_of_pow_le_pow_left₀ (show (20 : ℕ) ≠ 0 by decide) (Nat.zero_le _)
  calc
    _ = p^100 * q^100 * r^100 := by rw [← pow_mul, mul_pow, mul_pow]
    _ ≤ (2^100 * X^17) * (2^100 * X^20) * (2^100 * X^23) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = (8^5 * X^3)^20 := by ring

private theorem fifth_le_self {X d : ℕ} (hX : 8^5 ≤ X) (hd : d^5 ≤ 8^5 * X^3) :
    d ≤ X := by
  apply le_of_pow_le_pow_left₀ (show (5 : ℕ) ≠ 0 by decide) (Nat.zero_le _)
  calc
    _ ≤ 8^5 * X^3 := hd
    _ ≤ X * X^3 := Nat.mul_le_mul_right _ hX
    _ = X^4 := by ring
    _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem middle_set {X d : ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d) :
    J X d = (Icc 1 X).filter fun t =>
      (3*X-1)/(8*d)+1 ≤ t ∧ t ≤ (5*X)/(8*d) ∧ X ≤ 4*(d*t) ∧ 4*(d*t) ≤ 3*X := by
  have h8 : 0 < 8*d := by omega
  ext t
  simp only [J, mem_filter, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul h8, Nat.le_div_iff_mul_le h8,
    Nat.mul_comm t (8*d), Nat.mul_assoc 8 d t]
  apply and_congr_right
  intro _
  omega

theorem T_bound (input : MV05) : TBound := by
  obtain ⟨n₀, _, h₀⟩ := input 0 1 zero_lt_one
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  filter_upwards [eventually_ge_atTop 100, ht.eventually (eventually_ge_atTop n₀),
    ht.eventually (eventually_ge_atTop (8^5))] with k hk hn hx
  intro p hp q hq r hr
  let X : ℕ := 2^k
  let d := p*q*r
  have hp' := (mem_filter.mp hp).2.1.pos
  have hq' := (mem_filter.mp hq).2.1.pos
  have hr' := (mem_filter.mp hr).2.1.pos
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hp' hq') hr'
  have hd' : d^5 ≤ 8^5 * X^3 := triple_fifth hp hq hr
  have hdX : d ≤ X := fifth_le_self hx hd'
  have hc := cut_bounds (j := 5) (Nat.div_pos hdX hd)
  have hcd : d * (cut (X/d) 5)^5 ≤ X := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hc.2
  have hcop : d.Coprime X :=
    ((band_coprime hk (by decide) hp).mul_left
      (band_coprime hk (by decide) hq)).mul_left (band_coprime hk (by decide) hr)
  have hmv := h₀ X hn d hd hd' hcop (cut (X/d) 5) hc.1 hcd
    ((3*X-1)/(8*d)+1) ((5*X)/(8*d))
  have hbound : |T X d (cut (X/d) 5)| < (X : ℝ)/d := by
    rw [T, middle_set (le_trans hd hdX) hd]
    rw [one_mul, pow_zero, div_one] at hmv
    exact hmv
  rw [mul_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mp hbound |>.le

end MvPairEight
end
end

/-! ## route09.Coeff -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

/-- The coefficient of a single modulus in the truncated double sum. -/
def F (c m : ℕ) := ∑ k ∈ m.divisors.filter (fun k => k ≤ c ∧ m/k ≤ c), mu k * vm (m/k)

theorem abs_F_le (c m : ℕ) : |F c m| ≤ Real.log m := by
  rw [F]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ m.divisors.filter (fun k => k ≤ c ∧ m/k ≤ c), vm (m/k) := by
      refine sum_le_sum fun k _ => ?_
      have hv : 0 ≤ vm (m/k) := ArithmeticFunction.vonMangoldt_nonneg
      have hm : |mu k| ≤ 1 := by
        unfold mu
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
      rw [abs_mul, abs_of_nonneg hv]
      exact mul_le_of_le_one_left hv hm
    _ ≤ ∑ k ∈ m.divisors, vm (m/k) := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log m := by
      rw [← Nat.sum_divisorsAntidiagonal (fun _ e => vm e),
        Nat.sum_divisorsAntidiagonal' (fun _ e => vm e)]
      exact ArithmeticFunction.vonMangoldt_sum

theorem F_zero {c m : ℕ} (h : c^2 < m) : F c m = 0 := by
  apply sum_eq_zero
  intro k hk
  obtain ⟨hkm, hkc, hec⟩ := mem_filter.mp hk
  have hh := Nat.mul_le_mul hkc hec
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hkm), ← sq] at hh
  exact (not_le.mpr h hh).elim

theorem F_low {c m : ℕ} (hm : 0 < m) (h : m ≤ c) : F c m = -(mu m * Real.log m) := by
  have hall : ∀ n > 0, ∑ i ∈ (n : ℕ).divisors, mu i * Real.log i = -vm n :=
    fun _ _ => ArithmeticFunction.sum_moebius_mul_log_eq
  have hc := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => mu i * Real.log i) (g := fun n => -vm n)).mp hall m hm
  change (∑ x ∈ m.divisorsAntidiagonal, mu x.1 * -vm x.2) = mu m * Real.log m at hc
  rw [Nat.sum_divisorsAntidiagonal (fun k e => mu k * -vm e)] at hc
  simp only [mul_neg, sum_neg_distrib] at hc
  rw [F, sum_filter_of_ne]
  · rw [← hc, neg_neg]
  · intro k hk _
    exact ⟨(Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hk)).trans h, (Nat.div_le_self _ _).trans h⟩

private theorem double_divisors (c y : ℕ) :
    (∑ k ∈ y.divisors.filter (· ≤ c), mu k *
      ∑ e ∈ (y/k).divisors.filter (· ≤ c), vm e) = ∑ m ∈ y.divisors, F c m := by
  simp_rw [mul_sum, F]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun a _ => ⟨a.1*a.2, a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k,e⟩ hh
    obtain ⟨hk, he⟩ := mem_sigma.mp hh
    obtain ⟨hky, hkc⟩ := mem_filter.mp hk
    obtain ⟨hey, hec⟩ := mem_filter.mp he
    have hkp := Nat.pos_of_mem_divisors hky
    have hep := Nat.pos_of_mem_divisors hey
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (Nat.mem_divisors.mp hky).2⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.dvd_mul_right k e, (Nat.mul_pos hkp hep).ne'⟩, hkc, ?_⟩⟩
    · exact (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hky)).mp
        (Nat.dvd_of_mem_divisors hey)
    · change k*e/k ≤ c
      rw [Nat.mul_div_cancel_left e hkp]
      exact hec
  · rintro ⟨k,e⟩ ha ⟨l,f⟩ _ hab
    have hk := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp ha).1).1
    have hm : k*e = l*f := congrArg Sigma.fst hab
    have hkl : k = l := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) hab
    subst l
    rw [Nat.eq_of_mul_eq_mul_left hk hm]
  · rintro ⟨m,k⟩ hh
    obtain ⟨hmy, hk⟩ := mem_sigma.mp hh
    obtain ⟨hkm, hkc, hec⟩ := mem_filter.mp hk
    have hk' := Nat.dvd_of_mem_divisors hkm
    have hm' := Nat.dvd_of_mem_divisors hmy
    have hk'' := hk'.trans hm'
    have hy := (Nat.mem_divisors.mp hmy).2
    refine ⟨⟨k,m/k⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk'', hy⟩, hkc⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, hec⟩⟩, ?_⟩
    · refine (Nat.dvd_div_iff_mul_dvd hk'').mpr ?_
      change k * (m/k) ∣ y
      rwa [Nat.mul_div_cancel' hk']
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hk'')
        (Nat.pos_of_mem_divisors hkm)).ne'
    · change (⟨k*(m/k),k⟩ : Σ _ : ℕ, ℕ) = ⟨m,k⟩
      rw [Nat.mul_div_cancel' hk']
  · rintro ⟨k,e⟩ ha
    have hk := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp ha).1).1
    change mu k * vm e = mu k * vm (k*e/k)
    rw [Nat.mul_div_cancel_left e hk]

theorem S_coeff (c y : ℕ) :
    S c y = (∑ m ∈ y.divisors.filter (· ≤ c), mu m) * Real.log y -
      ∑ m ∈ y.divisors.filter (fun m => c < m ∧ m ≤ c^2), F c m := by
  have hpart : (∑ m ∈ y.divisors, F c m) =
      (∑ m ∈ y.divisors.filter (· ≤ c), F c m) +
      (∑ m ∈ y.divisors.filter (fun m => c < m ∧ m ≤ c^2), F c m) := by
    have hsplit := sum_filter_add_sum_filter_not y.divisors (· ≤ c) (F c)
    simp only [not_le] at hsplit
    rw [← hsplit]
    congr 1
    symm
    apply sum_subset
    · intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
    · intro m hm hnm
      apply F_zero
      exact lt_of_not_ge fun he => hnm (mem_filter.mpr
        ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he⟩)
  simp only [S, mul_sub, sum_sub_distrib]
  rw [double_divisors, hpart, ← sub_sub, ← sum_sub_distrib, sum_mul]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hmy, hmc⟩ := mem_filter.mp hm
  have hmp := Nat.pos_of_mem_divisors hmy
  have hh := Nat.dvd_of_mem_divisors hmy
  have hyp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hmy).2
  have hdiv := Nat.div_pos (Nat.le_of_dvd hyp hh) hmp
  have hlog := Real.log_mul (show ((y/m : ℕ):ℝ) ≠ 0 by positivity) (show (m:ℝ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, Nat.div_mul_cancel hh] at hlog
  rw [F_low hmp hmc, hlog]
  ring

end MvPairEight
end
end

/-! ## route09.Tail -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def logBlock (X d a b : ℕ) :=
  ∑ m ∈ Ioc a b, mu m * ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t),
    L t * Real.log ((X-d*t : ℕ) : ℝ)

def divBlock (X d c a b : ℕ) :=
  ∑ m ∈ Ioc a b, F c m * ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t), L t

def Tail (X d c U : ℕ) :=
  logBlock X d U c - divBlock X d c c (c^2)

private theorem block_eq {X d c : ℕ} (hX : 1 ≤ X) :
    (∑ t ∈ J X d, L t * ∑ m ∈ (X-d*t).divisors.filter (fun m => c < m ∧ m ≤ c^2),
      F c m) = divBlock X d c c (c^2) := by
  calc
    _ = ∑ t ∈ J X d, ∑ m ∈ Ioc c (c^2), if m ∣ X-d*t then F c m * L t else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have hu := (mem_filter.mp ht).2.2
      have hy : X-d*t ≠ 0 := by omega
      have hset : (X-d*t).divisors.filter (fun m => c < m ∧ m ≤ c^2) =
          (Ioc c (c^2)).filter (· ∣ X-d*t) := by
        ext m
        simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hy⟩, h.1⟩⟩
      rw [hset, mul_comm, sum_mul, sum_filter]
    _ = _ := by
      rw [sum_comm, divBlock]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum, sum_filter]

private theorem log_split {X d c U : ℕ} (hX : 1 ≤ X) (hU : U ≤ c) :
    Short X d c = Short X d U + logBlock X d U c := by
  rw [Short_sum hX, Short_sum hX, logBlock]
  have hs := sum_filter_add_sum_filter_not (Icc 1 c) (· ≤ U)
    (fun m => mu m * ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t),
      L t * Real.log ((X-d*t : ℕ) : ℝ))
  have h1 : (Icc 1 c).filter (· ≤ U) = Icc 1 U := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  have h2 : (Icc 1 c).filter (fun m => ¬m ≤ U) = Ioc U c := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [h1, h2] at hs
  exact hs.symm

theorem T_split {X d c U : ℕ} (hX : 1 ≤ X) (hU : U ≤ c) :
    T X d c = Short X d U + Tail X d c U := by
  have h : T X d c = Short X d c - divBlock X d c c (c^2) := by
    unfold T Short
    simp only [S_coeff, mul_sub, sum_sub_distrib, block_eq hX]
  rw [h, log_split hX hU, Tail, add_sub_assoc]

theorem divBlock_split {X d c a b V : ℕ} (ha : a ≤ V) (hb : V ≤ b) :
    divBlock X d c a b = divBlock X d c a V + divBlock X d c V b := by
  unfold divBlock
  have hset : Ioc a b = Ioc a V ∪ Ioc V b := by
    ext m
    simp only [mem_Ioc, mem_union]
    omega
  have hdisj : Disjoint (Ioc a V) (Ioc V b) := by
    rw [disjoint_left]
    exact fun m hm hm' => (not_lt.mpr (mem_Ioc.mp hm).2) (mem_Ioc.mp hm').1
  rw [hset, sum_union hdisj]


end MvPairEight
end
end

/-! ## Stripes -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def inner (h Y e y : ℕ) :=
  ∑ a ∈ (Icc 1 h).filter (fun a => Y < a*e ∧ a*e ∣ y), mu a

theorem div_expand (X d h Y : ℕ) :
    divBlock X d h Y (h^2) =
    ∑ t ∈ J X d, L t * ∑ e ∈ Icc 1 h, vm e * inner h Y e (X-d*t) := by
  have step (y : ℕ) :
      (∑ m ∈ (Ioc Y (h^2)).filter (· ∣ y), F h m) =
      ∑ e ∈ Icc 1 h, vm e * inner h Y e y := by
    unfold F inner
    simp only [mul_sum]
    rw [sum_sigma',sum_sigma']
    apply sum_nbij' (fun x => ⟨x.1/x.2,x.2⟩) (fun x => ⟨x.2*x.1,x.2⟩)
    · intro x hx
      obtain ⟨hm,hk⟩ := mem_sigma.mp hx
      obtain ⟨hm,hmy⟩ := mem_filter.mp hm
      obtain ⟨hk,hkh,heh⟩ := mem_filter.mp hk
      have hk' := Nat.pos_of_mem_divisors hk
      have hd := Nat.dvd_of_mem_divisors hk
      have hm0 : 0 < x.1 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm0 hd) hk',heh⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hk',hkh⟩, ?_⟩⟩
      dsimp only
      rw [Nat.mul_div_cancel' hd]
      exact ⟨(mem_Ioc.mp hm).1,hmy⟩
    · intro x hx
      obtain ⟨he,hk⟩ := mem_sigma.mp hx
      obtain ⟨hk,hY,hy⟩ := mem_filter.mp hk
      obtain ⟨he,heh⟩ := mem_Icc.mp he
      obtain ⟨hk,hkh⟩ := mem_Icc.mp hk
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hY, ?_⟩,hy⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hk he).ne'⟩,hkh,?_⟩⟩
      · exact (Nat.mul_le_mul hkh heh).trans_eq (sq _).symm
      · exact (Nat.mul_div_cancel_left _ hk).le.trans heh
    · intro x hx
      simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1)]
    · intro x hx
      simp only [Nat.mul_div_cancel_left _ (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1]
    · intro x _
      exact mul_comm _ _
  simp_rw [← step]
  unfold divBlock
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun m _ => by rw [mul_comm (L t)]

def estrip (h Y : ℕ) := (Icc 1 h).filter (fun e => ¬Even e ∧ Y < e*h)

theorem split_parity (X d h Y : ℕ) :
    divBlock X d h Y (h^2) =
    (∑ t ∈ J X d, L t * ∑ e ∈ (Icc 1 h).filter Even, vm e * inner h Y e (X-d*t)) +
    ∑ t ∈ J X d, L t * ∑ e ∈ estrip h Y, vm e * inner h Y e (X-d*t) := by
  rw [div_expand, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_add]
  congr 1
  rw [← sum_filter_add_sum_filter_not (Icc 1 h) Even]
  congr 1
  symm
  apply sum_subset (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩)
  intro e he ho
  have hy : e*h ≤ Y := le_of_not_gt (fun hn => ho (mem_filter.mpr
    ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,hn⟩))
  have hem : (Icc 1 h).filter (fun a => Y < a*e ∧ a*e ∣ X-d*t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha,hY,_⟩ := mem_filter.mp ha
    exact (not_lt.mpr ((Nat.mul_le_mul_right e (mem_Icc.mp ha).2).trans
      (le_trans (mul_comm h e).le hy))) hY
  rw [inner, hem, sum_empty, mul_zero]

theorem double_split {U : ℕ} (hu : 0 < U) (hc : Nat.Coprime 2 U) (f : ℕ → ℝ) :
    ∑ a ∈ (2*U).divisors, f a = (∑ a ∈ U.divisors, f a) + ∑ a ∈ U.divisors, f (2*a) := by
  have he : (2*U).divisors = U.divisors ∪ U.divisors.image (2*·) := by
    ext m
    simp only [Nat.mem_divisors,mem_union,mem_image,hu.ne', (show 2*U≠0 by positivity),
      and_true, ne_eq, not_false_eq_true]
    constructor
    · intro hd
      by_cases hm : 2 ∣ m
      · obtain ⟨v,rfl⟩ := hm
        exact Or.inr ⟨v, (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd,rfl⟩
      · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hm).symm.dvd_of_dvd_mul_left hd)
    · rintro (h|⟨v,h,rfl⟩)
      · exact h.trans (dvd_mul_left _ _)
      · exact Nat.mul_dvd_mul_left _ h
  have hdis : Disjoint U.divisors (U.divisors.image (2*·)) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha'
    exact Nat.prime_two.coprime_iff_not_dvd.mp hc ((dvd_mul_right 2 b).trans (Nat.dvd_of_mem_divisors ha))
  rw [he,sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)]
end MvPairEight
end
end

/-! ## route09.Abel -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

/-- All summands at a fixed modulus and a common upper endpoint for d*t. -/
def prefixRow (X m V : ℕ) (β : ℕ → ℝ) :=
  total X fun p q r =>
    let d := p*q*r
    β d * ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ V), L t

def logRow (X m : ℕ) (β : ℕ → ℝ) :=
  total X fun p q r =>
    let d := p*q*r
    β d * ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t),
      L t * Real.log ((X-d*t : ℕ) : ℝ)

private def deltaLog (j : ℕ) := Real.log ((j+1 : ℕ):ℝ) - Real.log (j:ℝ)

private lemma point_weight {X u : ℕ} (hu : u < X) :
    Real.log ((X-u : ℕ):ℝ) =
      ∑ j ∈ Icc 1 (X-1), if u ≤ X-(j+1) then deltaLog j else 0 := by
  have hi : Icc 1 (X-u-1) =
      (Icc 1 (X-1)).filter (fun j => u ≤ X-(j+1)) := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  rw [MvPairEight.Basic05.log_sub_telescope _ (by omega), hi, sum_filter]
  rfl

private theorem one_d_abel {X d m : ℕ} (hX : 1 ≤ X) (β : ℕ → ℝ) :
    β d * (∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t),
      L t * Real.log ((X-d*t : ℕ) : ℝ)) =
    ∑ j ∈ Icc 1 (X-1), deltaLog j * (β d *
      ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ X-(j+1)), L t) := by
  let S := (J X d).filter (fun t => m ∣ X-d*t)
  calc
    _ = ∑ t ∈ S, ∑ j ∈ Icc 1 (X-1),
        if d*t ≤ X-(j+1) then deltaLog j * (β d * L t) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hb := (mem_filter.mp (mem_filter.mp ht).1).2.2
      rw [point_weight (show d*t < X by omega), mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hs : (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ X-(j+1)) =
          S.filter (fun t => d*t ≤ X-(j+1)) := by rw [show S = _ from rfl, filter_filter]
      rw [hs, mul_sum, mul_sum]
      conv_rhs => rw [sum_filter]

theorem logRow_abel {X m : ℕ} (hX : 1 ≤ X) (β : ℕ → ℝ) :
    logRow X m β =
      ∑ j ∈ Icc 1 (X-1), (Real.log ((j+1 : ℕ):ℝ) - Real.log (j:ℝ)) *
        prefixRow X m (X-(j+1)) β := by
  unfold logRow prefixRow total
  simp only [one_d_abel hX, mul_sum, deltaLog]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext p
    rw [sum_comm]
    arg 2
    ext q
    rw [sum_comm]

theorem logRows_le {X : ℕ} (hX : 1 ≤ X) (β : ℕ → ℝ) (S : Finset ℕ) {A : ℝ}
    (h : ∀ V : ℕ, V ≤ X → (∑ m ∈ S, |prefixRow X m V β|) ≤ A) :
    (∑ m ∈ S, |logRow X m β|) ≤ Real.log X * A := by
  calc
    _ ≤ ∑ m ∈ S, ∑ j ∈ Icc 1 (X-1), deltaLog j * |prefixRow X m (X-(j+1)) β| := by
      refine sum_le_sum fun m _ => ?_
      rw [logRow_abel hX]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_nonneg (MvPairEight.Basic05.dlog_nonneg j (mem_Icc.mp hj).1)]
      exact le_rfl
    _ ≤ ∑ j ∈ Icc 1 (X-1), deltaLog j * A := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _))
        (MvPairEight.Basic05.dlog_nonneg j (mem_Icc.mp hj).1)
    _ = _ := by rw [← sum_mul, MvPairEight.Basic05.log_sub_telescope X hX]; rfl

theorem logRow_le {X m : ℕ} (hX : 1 ≤ X) (β : ℕ → ℝ) {A : ℝ}
    (h : ∀ V : ℕ, V ≤ X → |prefixRow X m V β| ≤ A) :
    |logRow X m β| ≤ Real.log X * A := by
  simpa only [sum_singleton] using
    logRows_le hX β {m} (A := A) (fun V hV => by rw [sum_singleton]; exact h V hV)

end MvPairEight
end
end

/-! ## route09.Rows -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def bandD (X : ℕ) := (P X 17 ×ˢ P X 20 ×ˢ P X 23).image
  (fun z => z.1 * z.2.1 * z.2.2)

theorem bandD_mem {X d : ℕ} (hd : d ∈ bandD X) :
    ∃ p ∈ P X 17, ∃ q ∈ P X 20, ∃ r ∈ P X 23, p*q*r = d := by
  obtain ⟨⟨p,q,r⟩, hm, he⟩ := mem_image.mp hd
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  exact ⟨p, hp, q, (mem_product.mp hqr).1, r, (mem_product.mp hqr).2, he⟩

private theorem sep {X p q b a : ℕ} (hX : 2^100 ≤ X) (hab : a < b)
    (hp : p ∈ P X a) (hq : q ∈ P X b) : p ≠ q := by
  obtain ⟨_,_,hu⟩ := (mem_filter.mp hp).2
  have hl := (mem_filter.mp hq).2.2.1
  have hpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have heq : p^100 < q^100 := calc
    _ ≤ 2^100 * X^a := hu
    _ ≤ X * X^a := Nat.mul_le_mul_right _ hX
    _ = X^(a+1) := (pow_succ' _ _).symm
    _ ≤ X^b := Nat.pow_le_pow_right hpos hab
    _ < q^100 := hl
  exact fun h => (ne_of_lt heq) (congrArg (· ^ 100) h)

theorem sum_bandD {X : ℕ} (hX : 2^100 ≤ X) (f : ℕ → ℝ) :
    (∑ d ∈ bandD X, f d) = total X (fun p q r => f (p*q*r)) := by
  unfold bandD total
  rw [sum_image, sum_product]
  · exact sum_congr rfl fun _ _ => sum_product _ _ _
  · rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb hh
    simp only [mem_coe,mem_product] at ha hb
    obtain ⟨hp,hq,hr⟩ := ha
    obtain ⟨hp',hq',hr'⟩ := hb
    have hp0 := (mem_filter.mp hp).2.1
    have hq0 := (mem_filter.mp hq).2.1
    have hp1 := (mem_filter.mp hp').2.1
    have hq1 := (mem_filter.mp hq').2.1
    have hr1 := (mem_filter.mp hr').2.1
    change p*q*r = p'*q'*r' at hh
    have hpp : p = p' := by
      have hm : p ∣ p'*q'*r' := hh ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) r
      rw [hp0.dvd_mul, hp0.dvd_mul, Nat.prime_dvd_prime_iff_eq hp0 hp1,
        Nat.prime_dvd_prime_iff_eq hp0 hq1, Nat.prime_dvd_prime_iff_eq hp0 hr1] at hm
      exact (hm.resolve_right (sep hX (by decide) hp hr')).resolve_right
        (sep hX (by decide) hp hq')
    subst p'
    rw [Nat.mul_assoc, Nat.mul_assoc] at hh
    have hqr := Nat.eq_of_mul_eq_mul_left hp0.pos hh
    have hqq : q = q' := by
      have hm : q ∣ q'*r' := hqr ▸ dvd_mul_right q r
      rw [hq0.dvd_mul, Nat.prime_dvd_prime_iff_eq hq0 hq1,
        Nat.prime_dvd_prime_iff_eq hq0 hr1] at hm
      exact hm.resolve_right (sep hX (by decide) hq hr')
    subst q'
    rw [Nat.eq_of_mul_eq_mul_left hq0.pos hqr]

private theorem single_odd {X p b : ℕ} (hX : 2^100 ≤ X)
    (hb : 1 ≤ b) (hp : p ∈ P X b) : Odd p := by
  obtain ⟨hp', hl, _⟩ := (mem_filter.mp hp).2
  apply hp'.odd_of_ne_two
  intro hh
  subst p
  have hpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hu : X ≤ X^b := (pow_one X).symm.le.trans (Nat.pow_le_pow_right hpos hb)
  exact not_le.mpr hl (hX.trans hu)

theorem bandD_shape {X d : ℕ} (hX : 2^100 ≤ X) (hd : d ∈ bandD X) :
    Odd d ∧ X^3 < d^5 ∧ d^5 ≤ 8^5*X^3 := by
  obtain ⟨p,hp,q,hq,r,hr,rfl⟩ := bandD_mem hd
  refine ⟨((single_odd hX (by decide) hp).mul (single_odd hX (by decide) hq)).mul
    (single_odd hX (by decide) hr), ?_, triple_fifth hp hq hr⟩
  apply lt_of_pow_lt_pow_left₀ 20 (Nat.zero_le _)
  calc
    _ = X^17*X^20*X^23 := by ring
    _ < p^100*q^100*r^100 := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (mem_filter.mp hp).2.2.1 (mem_filter.mp hq).2.2.1)
      (mem_filter.mp hr).2.2.1
    _ = _ := by rw [← pow_mul, mul_pow, mul_pow]

def Mbox (k : ℕ) := 2^(3*k/5+4)
def Nbox (k : ℕ) := 2^(2*k/5+1)

private theorem box_rpow {a k : ℕ} (ha : a*4 ≤ k*3) :
    ((2^a:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^(3/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (3/4:ℝ)*(↑(4:ℕ)) = (↑(3:ℕ):ℝ)
    by norm_num, Real.rpow_natCast]
  have hle : ((2:ℕ)^a)^4 ≤ ((2:ℕ)^k)^3 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ha
  exact_mod_cast hle

theorem box_size {k : ℕ} (hk : 100 ≤ k) :
    Mbox k * Nbox k ≤ 64 * 2^k ∧
    (Mbox k : ℝ) ≤ ((2^k:ℕ):ℝ)^(3/4:ℝ) ∧ (Nbox k : ℝ) ≤ ((2^k:ℕ):ℝ)^(3/4:ℝ) := by
  unfold Mbox Nbox
  refine ⟨?_,box_rpow (by omega),box_rpow (by omega)⟩
  rw [← pow_add, show (64:ℕ) = 2^6 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bandD_box {k d V : ℕ} (hk : 100 ≤ k) (hd : d ∈ bandD (2^k)) (hv : V ≤ 2^k) :
    Odd d ∧ d < Mbox k ∧ V/d < Nbox k := by
  obtain ⟨hodd,hlo,hhi⟩ := bandD_shape (Nat.pow_le_pow_right (by decide) hk) hd
  refine ⟨hodd, ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _)
    apply hhi.trans_lt
    unfold Mbox
    rw [show (8:ℕ)=2^3 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · have hd0 : 0 < d := by by_contra! h; interval_cases d; simp at hlo
    apply (Nat.div_lt_iff_lt_mul hd0).mpr
    apply hv.trans_lt
    apply lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _)
    rw [mul_pow]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hlo (show 0 < Nbox k ^ 5 by
      unfold Nbox; positivity))
    unfold Nbox
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end MvPairEight
end
end

/-! ## Frozen -/
section
namespace MvPairEight
open scoped Classical

def EB01 : Prop :=
open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let W := (X : ℝ)/4
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let L := fun t : ℕ => (-1:ℝ) ^ t.primeFactorsList.length
let B := fun d : ℕ => ∑ t ∈ J d, L t * w (X-d*t)
0 < H ∧ total (fun p q r => |B (p*q*r)|) ≤ ε*(W*H)

def MV08 : Prop :=
open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let L := fun t : ℕ => (-1:ℝ) ^ t.primeFactorsList.length
let B := fun d : ℕ => ∑ t ∈ J d, L t * w (X-d*t)
let cut := fun (n j : ℕ) => ((Finset.Icc 1 n).filter fun a => a^j ≤ n).card
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let V := fun (c q : ℕ) => ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
let R := fun (d c : ℕ) => ∑ t ∈ J d, L t * V c (X-d*t)
0 < H ∧ total (fun p q r =>
  let d := p*q*r
  (d:ℝ) * B d * (R d (cut X 4))) ≤ ε * (X:ℝ)^2 * H

def MV09 : Prop :=
open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let L := fun t : ℕ => (-1:ℝ) ^ t.primeFactorsList.length
let B := fun d : ℕ => ∑ t ∈ J d, L t * w (X-d*t)
let cut := fun (n j : ℕ) => ((Finset.Icc 1 n).filter fun a => a^j ≤ n).card
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let V := fun (c q : ℕ) => ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
let R := fun (d c : ℕ) => ∑ t ∈ J d, L t * V c (X-d*t)
0 < H ∧ total (fun p q r =>
  let d := p*q*r
  (d:ℝ) * B d * (R d (cut (X/d) 5) - R d (cut X 4))) ≤ ε * (X:ℝ)^2 * H

end MvPairEight
end

/-! ## Powers -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Polynomial ArithmeticFunction
open scoped Classical

/-- Only proper prime powers contribute to the difference between the two weights. -/
private theorem proper_power {n : ℕ} (hn : vm n - w n ≠ 0) :
    ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ p^m = n := by
  have hnp : ¬n.Prime := by
    intro hp
    exact hn (by rw [vm, w, ite_eq_left hp, vonMangoldt_apply_prime hp, sub_self])
  rw [w, ite_eq_right hnp, sub_zero, vm] at hn
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  refine ⟨p, m, hp, ?_, rfl⟩
  by_contra! h
  rw [show m = 1 by omega, pow_one] at hnp
  exact hnp hp

private theorem E_support {k d r Y : ℕ} (hd : 0 < d) (hr : r.Prime)
    (hrd : r ∣ d) (hy : 2^k ≤ Y^100) :
    let X : ℕ := 2^k
    ((J X d).filter (fun t => vm (X-d*t) - w (X-d*t) ≠ 0)).card ≤
      (k+1) * ((Y^50/r+1) * (k+1)) := by
  intro X
  let _ : Fact (Nat.Prime r) := ⟨hr⟩
  let U (m : ℕ) := (range (Y^50/r+1)) ×ˢ nthRootsFinset m (X : ZMod r)
  let F (m : ℕ) (j : ℕ × ZMod r) := (X - (r * j.1 + j.2.val)^m) / d
  let S := (range (k+1)).biUnion fun m => (U m).image (F m)
  have hsub : ((J X d).filter (fun t => vm (X-d*t) - w (X-d*t) ≠ 0)) ⊆ S := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    have hdt : d*t ≤ X := by have := (mem_filter.mp ht).2.2; omega
    obtain ⟨p, m, hp, hm, heq⟩ := proper_power hn
    have hpm : p^m ≤ 2^k := heq.le.trans (Nat.sub_le _ _)
    have hmk := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.pow_le_pow_left hp.two_le m).trans hpm)
    have hpy : p ≤ Y^50 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hp.pos hm).trans (hpm.trans hy)
    refine mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), ?_⟩
    refine mem_image.mpr ⟨(p/r, (p : ZMod r)), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpy))
    · apply (mem_nthRootsFinset (by omega : 0 < m) _).mpr
      have he : (p : ZMod r)^m + (d : ZMod r)*t = X := by
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod r) (show p^m + d*t = X by rw [heq, Nat.sub_add_cancel hdt])
      obtain ⟨v, hv⟩ := hrd
      rw [hv, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul, add_zero] at he
      exact he
    · simp only [F, ZMod.val_natCast, Nat.div_add_mod, heq, Nat.sub_sub_self hdt,
        Nat.mul_div_cancel_left _ hd]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hsum : (∑ _i ∈ range (k+1), (Y^50/r+1) * (k+1)) =
      (k+1) * ((Y^50/r+1) * (k+1)) := by simp
  refine le_trans ?_ hsum.le
  refine sum_le_sum fun m hm => card_image_le.trans ?_
  dsimp only [U]
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  rw [nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans
    ((card_nthRoots m _).trans (mem_range.mp hm).le)

private theorem E_size {k d r Y : ℕ} (hd : 0 < d) (hr : r.Prime)
    (hrd : r ∣ d) (hy : 2^k ≤ Y^100) :
    d * |E (2^k) d| ≤ ((d * ((k+1) * ((Y^50/r+1) * (k+1))) * (k+1) : ℕ) : ℝ) := by
  let X : ℕ := 2^k
  let A := (J X d).filter (fun t => vm (X-d*t) - w (X-d*t) ≠ 0)
  have he : E X d = ∑ t ∈ A, L t * (vm (X-d*t) - w (X-d*t)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht ht'
    have hz : vm (X-d*t) - w (X-d*t) = 0 :=
      by_contra fun hn => ht' (mem_filter.mpr ⟨ht, hn⟩)
    rw [hz, mul_zero]
  have hf (t : ℕ) (ht : t ∈ A) : |L t * (vm (X-d*t) - w (X-d*t))| ≤ ((k+1 : ℕ) : ℝ) := by
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    obtain ⟨p, m, hp, hm, heq⟩ := proper_power hn
    have hn0 : 0 < X-d*t := heq ▸ pow_pos hp.pos m
    have hnp : ¬(X-d*t).Prime :=
      fun h => hn (by rw [vm, w, ite_eq_left h, vonMangoldt_apply_prime h, sub_self])
    rw [abs_mul, L, abs_pow, abs_neg, abs_one, one_pow, one_mul, w, ite_eq_right hnp,
        sub_zero, vm, abs_of_nonneg vonMangoldt_nonneg]
    refine vonMangoldt_le_log.trans ((Real.log_le_log
      (by exact_mod_cast hn0) (Nat.cast_le.mpr (Nat.sub_le X (d*t)))).trans ?_)
    dsimp only [X]
    rw [Nat.cast_pow, Real.log_pow]
    have hl : Real.log ((2:ℕ):ℝ) ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ k)).trans (by simp)
  change (d:ℝ) * |E X d| ≤ _
  rw [he, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (E_support hd hr hrd hy)) (by positivity)

private theorem P_upper {k b Y p : ℕ} (hp : p ∈ P (2^k) b)
    (hy : 2^k ≤ Y^100) : p ≤ 2 * Y^b := by
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm b, pow_mul]
  exact (mem_filter.mp hp).2.2.2.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy b))

private theorem scale_bound : ∀ᶠ k : ℕ in atTop,
    12 * (k+1)^3 * (2^(k/100+1))^87 ≤ 2^k := by
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (12 * 100^3) by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hl
  filter_upwards [eventually_ge_atTop (100*N+1000)] with k hk
  let m := k/100+1
  have h := hN m (by dsimp [m]; omega)
  change (m:ℝ)^3 / 2^m < 1 / (12 * 100^3) at h
  have hm : 12 * (100*m)^3 ≤ 2^m := by
    have h' : (12:ℝ) * (100 * m)^3 ≤ (2:ℝ)^m := by
      have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
      linarith
    exact_mod_cast h'
  calc
    _ ≤ 2^m * (2^m)^87 := Nat.mul_le_mul_right _ (le_trans
      (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (show k+1 ≤ 100*m by dsimp [m]; omega) 3)) hm)
    _ ≤ 2^k := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)

theorem uniform_E : EBound := by
  filter_upwards [scale_bound] with k hscale
  intro p hp q hq r hr
  let Y : ℕ := 2^(k/100+1)
  have hy : 2^k ≤ (Y:ℕ)^100 := by
    dsimp [Y]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpp := (mem_filter.mp hp).2.1
  have hqp := (mem_filter.mp hq).2.1
  have hrp := (mem_filter.mp hr).2.1
  have hd : 0 < p*q*r := Nat.mul_pos (Nat.mul_pos hpp.pos hqp.pos) hrp.pos
  have hpq : p*q ≤ 4*Y^37 := by
    refine (Nat.mul_le_mul (P_upper hp hy) (P_upper hq hy)).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add]; rfl
  have hyr : r ≤ 2*Y^50 := (P_upper hr hy).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0 < Y by dsimp [Y]; positivity) (by decide)))
  have hdiv : r * (Y^50/r+1) ≤ 3*Y^50 := by
    rw [mul_add, mul_one]
    have := Nat.mul_div_le (Y^50) r
    omega
  refine (E_size hd hrp (dvd_mul_left r (p*q)) hy).trans (Nat.cast_le.mpr ?_)
  calc
    _ = p*q * (r * (Y^50/r+1)) * (k+1)^3 := by ring
    _ ≤ 4*Y^37 * (3*Y^50) * (k+1)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpq hdiv)
    _ = 12 * (k+1)^3 * Y^87 := by ring
    _ ≤ _ := hscale
end MvPairEight
end
end

/-! ## route09.Split -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

private theorem moebius_total (q : ℕ) :
    ∑ k ∈ q.divisors, mu k = if q = 1 then 1 else 0 := by
  have hh := DFunLike.congr_fun
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) q
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hh
  simpa only [mu, ArithmeticFunction.intCoe_apply] using hh

private theorem split_divisor (q c : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ q.divisors.filter (c < ·), f k) =
    (∑ k ∈ q.divisors, f k) - (∑ k ∈ q.divisors.filter (· ≤ c), f k) := by
  rw [eq_sub_iff_add_eq, add_comm]
  simpa only [not_le] using sum_filter_add_sum_filter_not q.divisors (· ≤ c) f

private theorem divisors_inside {q e : ℕ} (he : e ∈ q.divisors) (p : ℕ → Prop)
    [DecidablePred p] :
    (q / e).divisors.filter p = (q.divisors.filter p).filter (fun k => e * k ∣ q) := by
  have hev := Nat.dvd_of_mem_divisors he
  have hq : q ≠ 0 := (Nat.mem_divisors.mp he).2
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hev)
    (Nat.pos_of_mem_divisors he)
  ext k
  simp only [mem_filter, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hev]
  exact ⟨fun h => ⟨⟨⟨dvd_trans (dvd_mul_left k e) h.1.1, hq⟩, h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, hpos.ne'⟩, h.1.2⟩⟩

private theorem swap_V_S (q c : ℕ) :
    (∑ e ∈ q.divisors.filter (c < ·),
      (∑ k ∈ (q/e).divisors.filter (· ≤ c), mu k) * vm e) = S c q := by
  calc
    _ = ∑ e ∈ q.divisors.filter (c < ·), ∑ k ∈ q.divisors.filter (· ≤ c),
        if e * k ∣ q then mu k * vm e else 0 := by
      refine sum_congr rfl fun e he => ?_
      rw [divisors_inside (mem_filter.mp he).1, sum_mul, sum_filter]
    _ = _ := by
      rw [sum_comm, S]
      refine sum_congr rfl fun k hk => ?_
      have hm : (∑ e ∈ (q/k).divisors, vm e) = Real.log ((q/k : ℕ) : ℝ) :=
        ArithmeticFunction.vonMangoldt_sum
      rw [← hm, ← split_divisor, divisors_inside (mem_filter.mp hk).1, mul_sum]
      conv_rhs => rw [sum_filter]
      exact sum_congr rfl fun e _ => by rw [Nat.mul_comm e k]

theorem V_add_S {q c : ℕ} (hc : c < q) : V c q + S c q = vm q := by
  have hq : q ≠ 0 := by omega
  have hmem : q ∈ q.divisors.filter (c < ·) := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl q, hq⟩, hc⟩
  rw [V, ← swap_V_S, ← sum_add_distrib]
  calc
    _ = ∑ e ∈ q.divisors.filter (c < ·), if q = e then vm e else 0 := by
      refine sum_congr rfl fun e he => ?_
      have hev := (mem_filter.mp he).1
      have h := Nat.div_eq_iff_eq_mul_right (c := 1)
        (Nat.pos_of_mem_divisors hev) (Nat.dvd_of_mem_divisors hev)
      rw [Nat.mul_one] at h
      rw [← add_mul, split_divisor, sub_add_cancel, moebius_total]
      simp only [h, ite_mul, one_mul, zero_mul]
    _ = vm q := by rw [sum_ite_eq, ite_eq_left hmem]

theorem R_eq {X d c : ℕ} (_hx : 8 ≤ X) (hc : 8*c < 3*X) :
    R X d c = B X d + E X d - T X d c := by
  rw [R, B, E, T, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' := (mem_filter.mp ht).2.2
  have hct : c < X - d*t := by omega
  rw [← V_add_S hct]
  ring

end MvPairEight
end
end

/-! ## route09.Cuts -/
section
namespace MvPairEight
open Finset
open scoped Classical

private theorem small_cut {X n j : ℕ} (hx : 8 ≤ X) (hn : n ≤ X) (hj : 2 ≤ j) :
    8*cut n j < 3*X := by
  have hsub : (Icc 1 n).filter (fun a => a^j ≤ n) ⊆ Icc 1 ((3*X-1)/8) := by
    intro a ha
    obtain ⟨ham, hau⟩ := mem_filter.mp ha
    obtain ⟨hap, _⟩ := mem_Icc.mp ham
    refine mem_Icc.mpr ⟨hap, ?_⟩
    by_cases h : 3 ≤ a
    · have hbig : 3*a ≤ X := calc
        _ ≤ a*a := Nat.mul_le_mul_right a h
        _ = a^2 := (sq _).symm
        _ ≤ a^j := Nat.pow_le_pow_right hap hj
        _ ≤ X := hau.trans hn
      omega
    · omega
  have hcard := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  change cut n j ≤ (3*X-1)/8 at hcard
  omega

theorem small_move (X d : ℕ) (hx : 8 ≤ X) : 8*cut (X/d) 5 < 3*X :=
  small_cut hx (Nat.div_le_self X d) (by decide)

theorem small_fixed (X : ℕ) (hx : 8 ≤ X) : 8*cut X 4 < 3*X :=
  small_cut hx le_rfl (by decide)

end MvPairEight
end
