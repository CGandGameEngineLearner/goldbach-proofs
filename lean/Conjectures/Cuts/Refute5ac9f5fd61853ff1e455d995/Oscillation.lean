import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.EtaRH
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.NegMoments.MertensLiouvilleRhClosure

noncomputable section
open scoped Classical
open Finset
namespace BH01

def muR (n : ℕ) : ℝ := ArithmeticFunction.moebius n

def eAlt (v : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (v : ℂ))

def ExpBound (f : ℕ → ℝ) (x : ℝ) (a b : ℕ) (M H : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ H →
    ‖∑ n ∈ Ioc a b, (f n : ℂ) * eAlt ((h:ℝ) * x / n)‖ ≤ M

def AltSaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (x D M : ℝ) (a b : ℕ), 1 ≤ x → 1 ≤ D →
    D ≤ a → (b:ℝ) ≤ 2*D → 0 ≤ M →
    ExpBound muR x a b (M*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ)) →
    ExpBound (fun _ => 1) x a b (M*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ)) →
    |∑ n ∈ Ioc a b, muR n * (Int.fract (x/n) - 1/2)| ≤ K * (M+1) * D * x^(-7/1000:ℝ)

theorem muR_abs_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem eAlt_norm (v : ℝ) : ‖eAlt v‖ = 1 := by
  simp [eAlt, Complex.norm_exp]

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

theorem alt_split (f : ℕ → ℝ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    (∑ n ∈ Ioc a b, f n) = (∑ n ∈ Ioc a m, f n) + ∑ n ∈ Ioc m b, f n := by
  rw [← Ioc_union_Ioc_eq_Ioc ham hmb, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Summation by parts assuming a bound on every initial segment. -/
theorem alt_abel (f w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {M : ℝ}
    (hw : 0 ≤ w b) (hmono : ∀ n, a ≤ n → n < b → w (n+1) ≤ w n)
    (h : ∀ n, a ≤ n → n ≤ b → |∑ j ∈ Ioc a n, f j| ≤ M) :
    |∑ j ∈ Ioc a b, f j * w j| ≤ M * w a := by
  let F (n : ℕ) := ∑ j ∈ Ioc a n, f j
  let G (n : ℕ) := ∑ j ∈ Ioc a n, f j * w j
  have aux (n : ℕ) (hn : a ≤ n) (hn' : n ≤ b) :
      |G n - F n * w n| ≤ M * (w a - w n) := by
    induction n, hn using Nat.le_induction with
    | base => simp [G,F]
    | succ n hn ih =>
      have hm := hmono n hn hn'
      have hF : F (n+1) = F n + f (n+1) := sum_Ioc_succ_top hn f
      have hG : G (n+1) = G n + f (n+1) * w (n+1) := sum_Ioc_succ_top hn (fun j => f j * w j)
      rw [hF,hG, show G n + f (n+1) * w (n+1) - (F n + f (n+1)) * w (n+1) =
        G n - F n * w n + F n * (w n - w (n+1)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm)]
      refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right
        (h n hn (by omega)) (sub_nonneg.mpr hm))).trans_eq ?_
      ring
  change |G b| ≤ _
  calc
    _ = |G b - F b * w b + F b * w b| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * (w a - w b) + M * w b := by
      refine add_le_add (aux b hab le_rfl) ?_
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (h b hab le_rfl) hw
    _ = _ := by ring

/-- Sum full doubling intervals by telescoping a fixed potential. -/
private theorem alt_telescope (f Φ : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (cap : ℝ)
    (full : ∀ m, a ≤ m → 2*m ≤ b → |∑ n ∈ Ioc m (2*m), f n| ≤ Φ (2*m) - Φ m)
    (last : ∀ m, a ≤ m → m ≤ b → b ≤ 2*m → |∑ n ∈ Ioc m b, f n| ≤ cap - Φ m) :
    |∑ n ∈ Ioc a b, f n| ≤ cap - Φ a := by
  suffices aux : ∀ k m : ℕ, a ≤ m → m ≤ b → b-m ≤ k →
      |∑ n ∈ Ioc m b, f n| ≤ cap - Φ m from aux b a le_rfl hab (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm hm' h
    exact last m hm hm' (by omega)
  | succ k ih =>
    intro m hm hm' h
    by_cases hd : b ≤ 2*m
    · exact last m hm hm' hd
    rw [alt_split f (by omega : m ≤ 2*m) (by omega : 2*m ≤ b)]
    refine (abs_add_le _ _).trans ((add_le_add (full m hm (by omega))
      (ih (2*m) (by omega) (by omega) (by omega))).trans_eq ?_)
    ring

def altFront (s : ℝ) : ℝ := 1 + 1 / ((2:ℝ)^s - 1)

theorem altFront_pos {s : ℝ} (hs : 0 < s) : 0 < altFront s := by
  have hd : 0 < (2:ℝ)^s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  unfold altFront
  positivity

theorem alt_front (f : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (h : ∀ m n : ℕ, a ≤ m → m ≤ n → n ≤ b → n ≤ 2*m →
      |∑ j ∈ Ioc m n, f j| ≤ K * (m:ℝ)^s) :
    |∑ j ∈ Ioc a b, f j| ≤ altFront s * K * (b:ℝ)^s := by
  have hd : 0 < (2:ℝ)^s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  let c := K / ((2:ℝ)^s - 1)
  have hc : 0 ≤ c := div_nonneg hK hd.le
  have he : c * ((2:ℝ)^s - 1) = K := div_mul_cancel₀ _ hd.ne'
  have he' : altFront s * K = K + c := by unfold altFront c; ring
  rw [he']
  refine (alt_telescope f (fun n => c * (n:ℝ)^s) ha hab
    ((K+c)*(b:ℝ)^s) ?_ ?_).trans (sub_le_self _ (by positivity))
  · intro m hm hmb
    refine (h m (2*m) hm (by omega) hmb le_rfl).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (Nat.cast_nonneg _)]
    linear_combination - (m:ℝ)^s * he
  · intro m hm hmb hd'
    have hm' := Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmb) hs.le
    refine (h m b hm hmb le_rfl hd').trans (le_sub_iff_add_le.mpr ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hm' (add_nonneg hK hc)

def altBack (s : ℝ) : ℝ := 1 / (1 - (2:ℝ)^s)

theorem altBack_pos {s : ℝ} (hs : s < 0) : 0 < altBack s := by
  exact one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs))

theorem alt_back (f : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {s K : ℝ} (hs : s < 0) (hK : 0 ≤ K)
    (h : ∀ m n : ℕ, a ≤ m → m ≤ n → n ≤ b → n ≤ 2*m →
      |∑ j ∈ Ioc m n, f j| ≤ K * (m:ℝ)^s) :
    |∑ j ∈ Ioc a b, f j| ≤ altBack s * K * (a:ℝ)^s := by
  have hd : 0 < 1 - (2:ℝ)^s :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs)
  let c := altBack s * K
  have hc : 0 ≤ c := mul_nonneg (altBack_pos hs).le hK
  have he : c * (1 - (2:ℝ)^s) = K := by
    unfold c altBack
    field_simp
  have hkc : K ≤ c := by nlinarith only [he, mul_nonneg hc (by positivity : 0 ≤ (2:ℝ)^s)]
  convert alt_telescope f (fun n => -(c*(n:ℝ)^s)) ha hab 0 ?_ ?_ using 1
  · simp [c]
  · intro m hm hmb
    refine (h m (2*m) hm (by omega) hmb le_rfl).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (Nat.cast_nonneg _)]
    linear_combination - (m:ℝ)^s * he
  · intro m hm hmb hd'
    rw [zero_sub, neg_neg]
    exact (h m b hm hmb le_rfl hd').trans (mul_le_mul_of_nonneg_right hkc (by positivity))

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

private lemma alt_prod_rpow (s : Finset ℕ) (f : ℕ → ℕ) (r : ℝ) :
    (∏ p ∈ s, ((f p:ℝ)^r)) = ((∏ p ∈ s, f p : ℕ):ℝ)^r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _)
      (Nat.cast_nonneg _), ih]

private theorem alt_local_div {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∃ P : ℕ, 1 ≤ C ∧
      ∀ p k : ℕ, 2 ≤ p → (k:ℝ) + 1 ≤ (if p < P then C else 1) * (((p^k:ℕ):ℝ)^r) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hr)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hlim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨P,hP⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2))
  refine ⟨(K:ℝ)+2,P,by linarith [Nat.cast_nonneg (α:=ℝ) K],?_⟩
  intro p k hp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (k:ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  by_cases hsm : p < P
  · rw [ite_eq_left hsm]
    have h1 : (1:ℝ) ≤ (p:ℝ)^r := Real.one_le_rpow (by linarith only [hp']) hr.le
    by_cases hk : K ≤ k ∧ 1 ≤ k
    · have h2 := hK k hk.1
      change (k:ℝ)^1 / ((2:ℝ)^r)^k < 1/2 at h2
      rw [pow_one, div_lt_iff₀ (by positivity)] at h2
      have h3 := pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hp' hr.le) k
      have h4 : (1:ℝ) ≤ k := by exact_mod_cast hk.2
      exact (show (k:ℝ)+1 ≤ ((p:ℝ)^r)^k by linarith only [h2,h3,h4]).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) K]))
    · have hl : k ≤ K := by omega
      exact (show (k:ℝ)+1 ≤ (K:ℝ)+2 by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hl]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  · rw [ite_eq_right hsm, one_mul]
    have hpk : (2:ℝ) ≤ (p:ℝ)^r := hP p (le_of_not_gt hsm)
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hpk k)
    exact_mod_cast (show k+1 ≤ (2:ℕ)^k from Nat.lt_pow_self (by decide))

theorem alt_divisor_bound {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ K * (n:ℝ)^r := by
  obtain ⟨C,P,hC,h⟩ := alt_local_div hr
  have hc := zero_lt_one.trans_le hC
  refine ⟨C^P,by positivity,?_⟩
  intro n hn
  have hn' : n ≠ 0 := by omega
  rw [Nat.card_divisors hn', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < P then C else 1) *
        (((p^(n.factorization p):ℕ):ℝ)^r)) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => ?_)
      rw [Nat.cast_add, Nat.cast_one]
      exact h p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = C^(n.primeFactors.filter (· < P)).card * (n:ℝ)^r := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, alt_prod_rpow (f := fun p => p^(n.factorization p)),
        ← Nat.prod_primeFactors_pow_factorization hn']
    _ ≤ _ := by
      have hs : n.primeFactors.filter (· < P) ⊆ range P :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC
        ((card_le_card hs).trans_eq (card_range P))) (by positivity)

theorem alt_divisor_eventual :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 2*x →
      (n.divisors.card : ℝ) ≤ x^(1/5000:ℝ) := by
  let r : ℝ := 1/10000
  have hr : 0 < r := by unfold r; norm_num
  obtain ⟨K,hK,h⟩ := alt_divisor_bound hr
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop (K*2^r))] with x hx hk
  intro n hn hnx
  change K*2^r ≤ x^r at hk
  refine (h n hn).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx hr.le) hK.le).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le, ← mul_assoc,
    show (1/5000:ℝ) = r+r by unfold r;norm_num, Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem alt_dyadic_eventual : ∀ᶠ x : ℝ in atTop, 2*x ≤ (2:ℝ)^⌊x^(1/5000:ℝ)⌋₊ := by
  let r : ℝ := 1/5000
  have hr : 0 < r := by unfold r; norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hr).eventually
    (eventually_ge_atTop 4), (isLittleO_log_rpow_atTop hr).bound
      (by positivity : 0 < Real.log 2 / 2)] with x hx hx' hb
  have hx0 := zero_lt_one.trans_le hx
  change 4 ≤ x^r at hx'
  rw [Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  change 2*x ≤ (2:ℝ)^⌊x^r⌋₊
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) hx0.ne',
    Real.log_pow]
  nlinarith only [hb, mul_le_mul_of_nonneg_right hx' hl.le,
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x^r)) hl]

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

def altMu : ArithmeticFunction ℝ := ArithmeticFunction.moebius
def altZ : ArithmeticFunction ℝ := ArithmeticFunction.zeta

def altShort (x : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n:ℝ) ≤ x^(1/10:ℝ) then muR n else 0, by simp [muR]⟩

def altLong (x : ℝ) : ArithmeticFunction ℝ := altMu - altShort x

theorem altShort_apply (x : ℝ) (n : ℕ) :
    altShort x n = if (n:ℝ) ≤ x^(1/10:ℝ) then muR n else 0 := rfl

theorem altLong_apply (x : ℝ) (n : ℕ) :
    altLong x n = if (n:ℝ) ≤ x^(1/10:ℝ) then 0 else muR n := by
  change muR n - altShort x n = _
  rw [altShort_apply]
  split <;> simp

theorem altZ_apply {n : ℕ} (hn : 0 < n) : altZ n = 1 := by
  rw [altZ, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn.ne',
    Nat.cast_one]

private theorem alt_vaughan_af (x : ℝ) :
    altMu = altShort x + altShort x + ((altLong x * altZ) * altLong x) -
      ((altShort x * altShort x) * altZ) := by
  have h : altMu * altZ = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  unfold altLong
  linear_combination (altShort x + altShort x - altMu) * h

theorem alt_vaughan (x : ℝ) (n : ℕ) (hn : x^(1/10:ℝ) < n) :
    muR n = ((altLong x * altZ) * altLong x) n - ((altShort x * altShort x) * altZ) n := by
  change altMu n = _
  rw [alt_vaughan_af x]
  change altShort x n + altShort x n + _ - _ = _
  rw [altShort_apply, ite_eq_right (not_le.mpr hn), zero_add, zero_add]

private theorem alt_conv_bound (f g : ArithmeticFunction ℝ) (hf : ∀ n, |f n| ≤ 1)
    (hg : ∀ n, |g n| ≤ 1) (n : ℕ) : |(f*g) n| ≤ (n.divisors.card : ℝ) := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, sum_map]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hf _) (hg _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem alt_short_weight (x : ℝ) (n : ℕ) :
    |(altShort x * altShort x) n| ≤ (n.divisors.card : ℝ) := by
  have h (j : ℕ) : |altShort x j| ≤ 1 := by
    rw [altShort_apply]
    split
    · exact muR_abs_le_one _
    · simp
  exact alt_conv_bound _ _ h h n

theorem alt_long_bound (x : ℝ) (n : ℕ) : |altLong x n| ≤ 1 := by
  rw [altLong_apply]
  split
  · simp
  · exact muR_abs_le_one _

theorem alt_long_weight (x : ℝ) (n : ℕ) :
    |(altLong x * altZ) n| ≤ (n.divisors.card : ℝ) := by
  refine alt_conv_bound _ _ (alt_long_bound x) ?_ n
  intro j
  by_cases h : j = 0
  · simp [h]
  rw [altZ_apply (Nat.pos_of_ne_zero h),abs_one]

theorem alt_short_out {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : ⌊x^(1/5:ℝ)⌋₊ < n) :
    (altShort x * altShort x) n = 0 := by
  have hlt : x^(1/5:ℝ) < n := (Nat.floor_lt (by positivity)).mp hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  rw [altShort_apply, altShort_apply]
  split_ifs with h₁ h₂
  · have hle := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
    rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1, ← Real.rpow_add hx,
      show (1/10:ℝ)+1/10 = 1/5 by norm_num] at hle
    exact (not_lt.mpr hle hlt).elim
  all_goals simp

theorem alt_long_out {x : ℝ} {n : ℕ} (hn : (n:ℝ) ≤ x^(1/10:ℝ)) :
    (altLong x * altZ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have hd := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).1
  have hn' := (Nat.mem_divisorsAntidiagonal.mp hp).2
  have hle := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hd)).trans hn
  rw [altLong_apply, ite_eq_left hle, zero_mul]

/-- Finite hyperbola summation, with any endpoint convention represented by the indicator. -/
theorem alt_hyperbola (f g : ArithmeticFunction ℝ) (φ : ℕ → ℂ)
    {a b U : ℕ} (hb : b ≤ U) :
    (∑ d ∈ Ioc a b, ((f*g) d:ℂ)*φ d) =
      ∑ m ∈ Ioc 0 U, ∑ n ∈ Ioc 0 U, if a < m*n ∧ m*n ≤ b then
        (f m:ℂ) * (g n:ℂ) * φ (m*n) else 0 := by
  let s := Ioc 0 U ×ˢ Ioc 0 U
  calc
    _ = ∑ d ∈ Ioc a b, ∑ y ∈ s, if y.1*y.2 = d then
          (f y.1:ℂ) * (g y.2:ℂ) * φ d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hp : 0 < d := Nat.zero_le a |>.trans_lt (mem_Ioc.mp hd).1
      rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_eq_prod_filter_of_le
        hp.ne' ((mem_Ioc.mp hd).2.trans hb), Complex.ofReal_sum, sum_mul, sum_filter]
      simp only [s, Complex.ofReal_mul]
    _ = _ := by
      rw [sum_comm]
      unfold s
      rw [sum_product]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      simp only [sum_ite_eq,mem_Ioc]

theorem alt_type_one (x : ℝ) (hx : 0 < x) (φ : ℕ → ℂ) {a b : ℕ}
    (hb : ⌊x^(1/5:ℝ)⌋₊ ≤ b) :
    (∑ d ∈ Ioc a b, (((altShort x * altShort x)*altZ) d:ℂ)*φ d) =
      ∑ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, ∑ l ∈ Ioc (a/q) (b/q),
        ((altShort x * altShort x) q:ℂ)*φ (q*l) := by
  rw [alt_hyperbola _ _ _ (le_refl b)]
  let Q := ⌊x^(1/5:ℝ)⌋₊
  have hsub : Icc 1 Q ⊆ Ioc 0 b := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨h1,h2.trans hb⟩
  symm
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun m hm => ?_
    have hm' : 0 < m := (mem_Icc.mp hm).1
    have he : Ioc (a/m) (b/m) = (Ioc 0 b).filter (fun l => a < m*l ∧ m*l ≤ b) := by
      ext l
      rw [mem_filter,mem_Ioc,mem_Ioc]
      have hmul : (a/m < l ∧ l ≤ b/m) ↔ (a < m*l ∧ m*l ≤ b) := by
        rw [Nat.div_lt_iff_lt_mul hm',Nat.le_div_iff_mul_le hm',mul_comm l]
      exact ⟨fun h => ⟨⟨lt_of_le_of_lt (Nat.zero_le _) h.1,h.2.trans (Nat.div_le_self _ _)⟩,
        hmul.mp h⟩,fun h => hmul.mpr h.2⟩
    rw [← sum_filter]
    refine sum_congr he fun l hl => ?_
    have hlpos := (mem_Ioc.mp (mem_filter.mp hl).1).1
    rw [altZ_apply hlpos,Complex.ofReal_one,mul_one]
  · intro m hm hm'
    have hq : Q < m := lt_of_not_ge (fun h => hm' (mem_Icc.mpr ⟨(mem_Ioc.mp hm).1,h⟩))
    simp [alt_short_out hx hq]

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

/-- Split nontrivial positive integers into adjacent doubling intervals. -/
private lemma alt_tiles (f : ℕ → ℂ) (hf : f 1 = 0) (L : ℕ) :
    (∑ n ∈ Ioc 0 (2^L), f n) =
      ∑ j ∈ range L, ∑ n ∈ Ioc (2^j) (2 * 2^j), f n := by
  induction L with
  | zero =>
    rw [pow_zero, show Ioc (0:ℕ) 1 = {1} by decide, sum_singleton, hf, sum_range_zero]
  | succ k ih =>
    rw [pow_succ', ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^k))
      (by omega : 2^k ≤ 2*2^k), sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      sum_range_succ, ih]

private lemma alt_tile_norm (f : ℕ → ℕ → ℂ) (L : ℕ) (A : ℝ)
    (hm : ∀ n : ℕ, f 1 n = 0) (hn : ∀ m : ℕ, f m 1 = 0)
    (h : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), f m n‖ ≤ A) :
    ‖∑ m ∈ Ioc 0 (2^L), ∑ n ∈ Ioc 0 (2^L), f m n‖ ≤ (L:ℝ)*L*A := by
  rw [alt_tiles _ (by simp [hm])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range L, ((L:ℝ)*A) := by
      refine sum_le_sum fun j _ => ?_
      simp_rw [fun m => alt_tiles (f m) (hn m) L]
      rw [sum_comm]
      refine (norm_sum_le _ _).trans ?_
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range L) fun k _ => h (2^j) (2^k) (one_le_pow₀ (by decide)) (one_le_pow₀ (by decide)))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul, mul_assoc]

def AltIIAt (x : ℝ) : Prop :=
  ∀ (D : ℝ) (a b h M N : ℕ) (u v : ℕ → ℝ),
    x^(49/100:ℝ) ≤ D → D ≤ x^(7/10:ℝ) → D ≤ a → (b:ℝ) ≤ 2*D →
    1 ≤ h → (h:ℝ) ≤ x^(1/50:ℝ) →
    1 ≤ N → N ≤ M → x^(1/10:ℝ) ≤ 2*N →
    D ≤ 4*(M:ℝ)*N → (M:ℝ)*N ≤ 2*D →
    (∀ j ∈ Ioc M (2*M), |u j| ≤ x^(1/5000:ℝ)) →
    (∀ j ∈ Ioc N (2*N), |v j| ≤ x^(1/5000:ℝ)) →
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      if a < m*n ∧ m*n ≤ b then
        (u m:ℂ) * (v n:ℂ) * eAlt ((h:ℝ)*x/((m*n:ℕ):ℝ)) else 0‖ ≤
      D*x^(-19/2000:ℝ)

private def altBil (x : ℝ) (a b h m n : ℕ) : ℂ :=
  if a < m*n ∧ m*n ≤ b then
    (((altLong x * altZ) m):ℂ) * ((altLong x n):ℂ) *
      eAlt ((h:ℝ)*x/((m*n:ℕ):ℝ)) else 0

private theorem altBil_support {x : ℝ} {a b h m n : ℕ} (hn : altBil x a b h m n ≠ 0) :
    a < m*n ∧ m*n ≤ b ∧ x^(1/10:ℝ) < m ∧ x^(1/10:ℝ) < n := by
  have hab : a < m*n ∧ m*n ≤ b := by
    by_contra hc
    exact hn (by rw [altBil,ite_eq_right hc])
  refine ⟨hab.1,hab.2,lt_of_not_ge fun hm => hn ?_, lt_of_not_ge fun hn => ?_⟩
  · simp [altBil,alt_long_out hm]
  · rename_i hne
    have hzero : altLong x n = 0 := by rw [altLong_apply,ite_eq_left hn]
    exact hne (by simp [altBil,hzero])

private lemma alt_bil_bound {x D : ℝ} {a b h : ℕ}
    (ht : AltIIAt x) (hx : 1 ≤ x) (hxx : 2*x^(7/10:ℝ) ≤ x)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 2*x → (n.divisors.card : ℝ) ≤ x^(1/5000:ℝ))
    (hD : x^(49/100:ℝ) ≤ D) (hD' : D ≤ x^(7/10:ℝ)) (ha : D ≤ a) (hb : (b:ℝ) ≤ 2*D)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ))
    (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), altBil x a b h m n‖ ≤ D*x^(-19/2000:ℝ) := by
  by_cases hex : ∃ m ∈ Ioc M (2*M), ∃ n ∈ Ioc N (2*N), altBil x a b h m n ≠ 0
  · obtain ⟨m,hm,n,hn,hne⟩ := hex
    obtain ⟨h₁,h₂,h₃,h₄⟩ := altBil_support hne
    obtain ⟨hm₀,hm₁⟩ := mem_Ioc.mp hm
    obtain ⟨hn₀,hn₁⟩ := mem_Ioc.mp hn
    have hlm : x^(1/10:ℝ) ≤ 2*M := h₃.le.trans (by exact_mod_cast hm₁)
    have hln : x^(1/10:ℝ) ≤ 2*N := h₄.le.trans (by exact_mod_cast hn₁)
    have hlo : D ≤ 4*(M:ℝ)*N := by
      have hk : a ≤ 4*M*N := h₁.le.trans <| (Nat.mul_le_mul hm₁ hn₁).trans_eq (by ring)
      exact ha.trans (by exact_mod_cast hk)
    have hhi : (M:ℝ)*N ≤ 2*D := by
      have hk := (Nat.mul_le_mul hm₀.le hn₀.le).trans h₂
      exact le_trans (by exact_mod_cast hk : (M:ℝ)*N ≤ b) hb
    have hdx : (M:ℝ) ≤ x := by
      have hNM : (M:ℝ) ≤ (M:ℝ)*N :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hN)
      linarith only [hNM,hhi,hD',hxx]
    have hU : ∀ j ∈ Ioc M (2*M), |(altLong x * altZ) j| ≤ x^(1/5000:ℝ) := by
      intro j hj
      have hle : (j:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ioc.mp hj).2
      exact (alt_long_weight x j).trans (hdiv _ (hM.trans (mem_Ioc.mp hj).1.le)
        (by linarith only [hle,hdx]))
    have hV : ∀ j ∈ Ioc N (2*N), |altLong x j| ≤ x^(1/5000:ℝ) :=
      fun j _ => (alt_long_bound x j).trans (Real.one_le_rpow hx (by norm_num))
    rcases le_total N M with hNM | hMN
    · exact ht D a b h M N (fun j => (altLong x * altZ) j) (altLong x)
        hD hD' ha hb hh hh' hN hNM hln hlo hhi hU hV
    · have htwo := ht D a b h N M (altLong x) (fun j => (altLong x * altZ) j)
        hD hD' ha hb hh hh' hM hMN hlm (by nlinarith only [hlo])
        (by rwa [mul_comm]) hV hU
      rw [sum_comm]
      convert htwo using 2
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      unfold altBil
      rw [Nat.mul_comm k j, mul_comm (↑((altLong x * altZ) k) : ℂ)]
  · push Not at hex
    have hsz : (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), altBil x a b h m n) = 0 :=
      sum_eq_zero fun m hm => sum_eq_zero fun n hn => hex m hm n hn
    rw [hsz, norm_zero]
    exact mul_nonneg ((Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 49/100)).trans hD
      |>.trans' zero_le_one) (Real.rpow_nonneg (zero_le_one.trans hx) _)

theorem alt_type_two {x D : ℝ} {a b h : ℕ}
    (ht : AltIIAt x) (hx : 1 ≤ x) (hxx : 2*x^(7/10:ℝ) ≤ x)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 2*x → (n.divisors.card : ℝ) ≤ x^(1/5000:ℝ))
    (hdy : 2*x ≤ (2:ℝ)^⌊x^(1/5000:ℝ)⌋₊)
    (hD : x^(49/100:ℝ) ≤ D) (hD' : D ≤ x^(7/10:ℝ)) (ha : D ≤ a) (hb : (b:ℝ) ≤ 2*D)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ)) :
    ‖∑ d ∈ Ioc a b, (((altLong x * altZ) * altLong x) d:ℂ)*eAlt ((h:ℝ)*x/d)‖ ≤
      D*x^(-9/1000:ℝ) := by
  let L := ⌊x^(1/5000:ℝ)⌋₊
  have hb' : b ≤ 2^L := by
    have hbx : (b:ℝ) ≤ (2:ℝ)^L := (show (b:ℝ) ≤ 2*x by linarith only [hb,hD',hxx,hx]).trans hdy
    exact_mod_cast hbx
  have h1 : ((1:ℕ):ℝ) ≤ x^(1/10:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by norm_num)
  have hzero : altLong x 1 = 0 := by rw [altLong_apply,ite_eq_left h1]
  have h2 := alt_tile_norm (altBil x a b h) L (D*x^(-19/2000:ℝ))
    (fun n => by simp [altBil,alt_long_out h1])
    (fun n => by simp [altBil,hzero])
    (alt_bil_bound ht hx hxx hdiv hD hD' ha hb hh hh')
  rw [alt_hyperbola _ _ (fun d => eAlt ((h:ℝ)*x/d)) hb']
  refine h2.trans ?_
  have hx0 := zero_lt_one.trans_le hx
  have hd0 : 0 < D := (Real.rpow_pos_of_pos hx0 _).trans_le hD
  have hfloor : (L:ℝ) ≤ x^(1/5000:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ x^(1/5000:ℝ)*x^(1/5000:ℝ)*(D*x^(-19/2000:ℝ)) := by gcongr
    _ = D * x^(1/5000+1/5000-19/2000:ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_add hx0, neg_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hd0.le

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

def AltMertens (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |∑ j ∈ Ioc 0 n, muR j| ≤ K * (n:ℝ)^(51/100:ℝ)

theorem alt_Ioc_eq (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext j
  simp only [mem_Icc, mem_Ioc]
  omega

private lemma alt_logbound (C x : ℝ) (hc : 0 < C)
    (hx : Real.exp (max (Real.exp 1) ((100*C)^2)) ≤ x) :
    Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤
      x^(51/100:ℝ) := by
  have hx' := (Real.exp_pos _).trans_le hx
  have hlog := (Real.le_log_iff_exp_le hx').mpr hx
  have hlog' := (le_max_left _ _).trans hlog
  have hpos := (Real.exp_pos _).trans_le hlog'
  have h1 := (Real.le_log_iff_exp_le hpos).mpr hlog'
  have h2 := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hlog)
  have h3 : C * Real.sqrt (Real.log x) / Real.log (Real.log x) ≤
      Real.log x * (1/100:ℝ) := by
    refine (div_le_self (by positivity) h1).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Real.log x)), Real.sq_sqrt hpos.le]
  rw [Real.sqrt_eq_rpow, show (51/100:ℝ) = 1/2 + 1/100 by norm_num,
    Real.rpow_add hx', Real.rpow_def_of_pos hx' (1/100:ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)

theorem alt_mertens (hr : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ AltMertens K := by
  obtain ⟨C,K,x₀,hC,hK,_,h⟩ := Conjectures.NegMoments.MertensLiouvilleRhClosure hr
  let X := max x₀ (Real.exp (max (Real.exp 1) ((100*C)^2)))
  refine ⟨max K X, lt_max_of_lt_left hK, ?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases ht : X ≤ (n:ℝ)
  · have hsum := (h (n:ℝ) ((le_max_left _ _).trans ht)).1
    rw [Nat.floor_natCast,mul_assoc] at hsum
    rw [alt_Ioc_eq]
    exact hsum.trans (mul_le_mul (le_max_left _ _)
      (alt_logbound C n hC ((le_max_right _ _).trans ht)) (by positivity)
        (lt_max_of_lt_left hK).le)
  · calc
      _ ≤ ∑ _j ∈ Ioc 0 n, (1:ℝ) := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ => muR_abs_le_one j)
      _ = n := by simp
      _ ≤ max K X := le_trans (le_of_not_ge ht) (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (lt_max_of_lt_left hK).le
        (Real.one_le_rpow hn' (by norm_num))

theorem alt_mertens_dyad {K : ℝ} (hK : 0 < K) (h : AltMertens K)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnm : n ≤ 2*m) :
    |∑ j ∈ Ioc m n, muR j| ≤ (K*((2:ℝ)^(51/100:ℝ)+1)) * (m:ℝ)^(51/100:ℝ) := by
  have hs := alt_split muR (Nat.zero_le m) hmn
  have hsub : ∑ j ∈ Ioc m n, muR j =
      (∑ j ∈ Ioc 0 n, muR j) - ∑ j ∈ Ioc 0 m, muR j := by rw [hs,add_sub_cancel_left]
  have hpow : (n:ℝ)^(51/100:ℝ) ≤ (2*(m:ℝ))^(51/100:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnm) (by norm_num)
  rw [hsub]
  refine (abs_sub _ _).trans ((add_le_add ((h n (hm.trans hmn)).trans
    (mul_le_mul_of_nonneg_left hpow hK.le)) (h m hm)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
  ring

def altTail (K r : ℝ) := altBack (51/100-r) * (K * ((2:ℝ)^(51/100:ℝ)+1))

theorem altTail_pos {K r : ℝ} (hK : 0 < K) (hr : 51/100 < r) : 0 < altTail K r :=
  mul_pos (altBack_pos (sub_neg.mpr hr)) (by positivity)

theorem alt_mertens_tail {K : ℝ} (hK : 0 < K) (h : AltMertens K)
    {r : ℝ} (hr : 51/100 < r) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |∑ j ∈ Ioc a b, muR j * (j:ℝ)^(-r)| ≤ altTail K r * (a:ℝ)^(51/100-r) := by
  unfold altTail
  refine alt_back _ ha hab (sub_neg.mpr hr) (by positivity) ?_
  intro m n hm hmn _ hnm
  have hm' : 0 < m := ha.trans hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm'
  rw [sub_eq_add_neg (51/100:ℝ) r, Real.rpow_add hp, ← mul_assoc]
  refine alt_abel _ _ hmn (by positivity) ?_ ?_
  · intro i hi _
    exact Real.rpow_le_rpow_of_nonpos
      (hp.trans_le (Nat.cast_le.mpr hi)) (Nat.cast_le.mpr (Nat.le_succ i)) (by linarith only [hr])
  · intro i hi hi'
    exact alt_mertens_dyad hK h hm' hi (hi'.trans hnm)

end BH01
end
