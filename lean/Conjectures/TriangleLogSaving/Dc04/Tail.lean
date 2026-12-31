import Conjectures.TriangleLogSaving.Dc04.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

private theorem prodH {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n) :
    ∏ p ∈ S, (1 + (p:ℝ)⁻¹) ≤ 1 + log n := by
  have hh (s : Finset ℕ) (hs : s ∈ S.powerset) := fun p hp =>
    hS p (mem_powerset.mp hs hp)
  have hf (s : Finset ℕ) (hs : s ∈ S.powerset) : (prodP s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (hh s hs p hp).1
  rw [prod_one_add]
  simp_rw [prod_inv_distrib]
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ d ∈ S.powerset.image prodP, (d:ℝ)⁻¹ := by
      rw [sum_image]
      · refine sum_congr rfl fun s _ => ?_
        simp [prodP]
      · intro s hs t ht e
        exact (hf s hs).symm.trans ((congrArg Nat.primeFactors e).trans (hf t ht))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro d hd
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (hh s hs p hp).1.pos,
        Nat.le_of_dvd hn (prod_primes_dvd n (fun p hp => (hh s hs p hp).1.prime)
          fun p hp => (hh s hs p hp).2)⟩

private theorem oddFull (n : ℕ) :
    full n = 2 * ∏ p ∈ (Icc 3 n).filter Nat.Prime, (1 + sig p n) := by
  unfold full
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have a : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  have b : (0:ℝ) < p-1 := by linarith
  have c : (0:ℝ) < p-2 := by linarith
  by_cases h : p ∣ n <;> simp [sig, rho, h] <;> field_simp <;> ring

theorem full_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    0 ≤ full n ∧ full n ≤ C*(1+Real.log n)^4 := by
  refine ⟨2, by norm_num, ?_⟩
  intro n hn
  let S := (Icc 3 n).filter Nat.Prime
  have aux (p : ℕ) (hp : p ∈ S) :
      0 ≤ 1 + sig p n ∧ 1 + sig p n ≤ (if p ∣ n then (1 + (p:ℝ)⁻¹)^2 else 1) := by
    have a : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have b : (0:ℝ) < p-1 := by linarith
    have c : (0:ℝ) < p := by linarith
    by_cases h : p ∣ n
    · simp only [sig, rho, ite_eq_left h, neg_neg]
      exact ⟨by positivity, by field_simp; nlinarith⟩
    · simp only [sig, rho, ite_eq_right h]
      constructor <;> field_simp <;> nlinarith
  rw [oddFull]
  refine ⟨mul_nonneg (by norm_num) (prod_nonneg fun p hp => (aux p hp).1), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.prod_le_prod₀ (fun p hp => (aux p hp).1) fun p hp => (aux p hp).2).trans ?_
  rw [← prod_filter, prod_pow]
  have l := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  refine le_trans (b := (1 + log n)^2) ?_ (pow_le_pow_right₀ (by linarith) (by decide))
  exact pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity)
    (prodH (by omega) _ fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2⟩) _

private theorem tailPoint {Y K n : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hK : K ≤ n) (hu : n ≤ Y) :
    |series K n - full n| * √(K:ℝ) ≤
    ∏ p ∈ primes Y, (1 + |sig p n| * √(p:ℝ)) := by
  have eq : full n = ∑ s ∈ (primes n).powerset, shift s n := by
    unfold shift
    rw [← prod_one_add (f := fun p => sig p n), oddFull]
    have h : primes n = insert 2 ((Icc 3 n).filter Nat.Prime) := by
      ext p
      simp only [primes, mem_filter, mem_Icc, mem_insert]

      by_cases h : p = 2
      · subst p; simp [hn, Nat.prime_two]
      · simp only [h, false_or, show 2 ≤ p ↔ 3 ≤ p by omega]
    rw [h, prod_insert (by simp)]
    have h2 := even_iff_two_dvd.mp he
    norm_num [sig, rho, h2]
  have sub : mods K ⊆ (primes n).powerset := by
    intro s hs
    apply mem_powerset.mpr
    intro p hp
    have a := mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a.1).1,
      (mem_Icc.mp a.1).2.trans hK⟩, a.2⟩
  rw [abs_sub_comm, eq, series, ← sum_sdiff_eq_sub sub, prod_one_add]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  apply le_trans (sum_le_sum (g := fun s => ∏ p ∈ s, |sig p n| * √(p:ℝ)) ?_)
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro s hs
    apply mem_powerset.mpr
    intro p hp
    have a := mem_filter.mp (mem_powerset.mp (mem_sdiff.mp hs).1 hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a.1).1,
      (mem_Icc.mp a.1).2.trans hu⟩, a.2⟩
  intro s hs
  obtain ⟨hs, hno⟩ := mem_sdiff.mp hs
  have hgt : K ≤ prodP s := by
    by_contra! h
    apply hno
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, h.le⟩
    intro p hp
    have a := mem_filter.mp (mem_powerset.mp hs hp)
    have hpos : 0 < prodP s := prod_pos fun q hq =>
      (mem_filter.mp (mem_powerset.mp hs hq)).2.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a.2.two_le,
      (Nat.le_of_dvd hpos (dvd_prod_of_mem id hp)).trans h.le⟩, a.2⟩
  rw [prod_mul_distrib, ← Real.sqrt_prod _ (by intros; positivity), shift, ← Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.sqrt_le_sqrt
  simpa [prodP] using (Nat.cast_le (α := ℝ)).mpr hgt

private def baseR (p : ℕ) : ℝ := 1 + 4 / ((p:ℝ) * √(p:ℝ))
private def bump (p : ℕ) : ℝ := 2 / √(p:ℝ)

private theorem major {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    1 + |sig p n| * √(p:ℝ) ≤ (if p ∣ n then bump p else 0) + baseR p := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast hp
  have b : (0:ℝ) < p-1 := by linarith
  have c : (0:ℝ) < p := by linarith
  have d := Real.sqrt_pos.mpr c
  by_cases h : p ∣ n
  · simp only [sig, rho, ite_eq_left h, neg_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / (p-1))]
    have e : 1 / ((p:ℝ)-1) * √(p:ℝ) ≤ bump p := by
      unfold bump
      field_simp
      nlinarith [Real.sq_sqrt c.le]
    unfold baseR
    linarith [show 0 ≤ 4 / ((p:ℝ) * √(p:ℝ)) by positivity]
  · simp only [sig, rho, ite_eq_right h, zero_add, baseR, abs_div, abs_neg,
      abs_of_pos b, abs_one, add_le_add_iff_left]
    field_simp
    rw [Real.sq_sqrt c.le]
    nlinarith

private theorem multCount {Y d : ℕ} (hd : 0 < d) :
    (((Icc 1 Y).filter (d ∣ ·)).card:ℝ) ≤ Y / (d:ℝ) := by
  have h : ((Icc 1 Y).filter (d ∣ ·)).card ≤ (Icc 1 (Y / d)).card := by
    apply card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      obtain ⟨hn, hdn⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hdn) hd,
        Nat.div_le_div_right (mem_Icc.mp hn).2⟩
    · intro n hn m hm he
      have e := congrArg (fun a => a*d) he
      simpa only [Nat.div_mul_cancel (mem_filter.mp hn).2,
        Nat.div_mul_cancel (mem_filter.mp hm).2] using e
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp h

private theorem averageR (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, ∏ p ∈ primes Y, (1 + |sig p n| * √(p:ℝ))) ≤
      Y * ∏ p ∈ primes Y, (bump p / p + baseR p) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, ∏ p ∈ primes Y, ((if p ∣ n then bump p else 0) + baseR p) := by
      apply sum_le_sum
      intro n _
      exact Finset.prod_le_prod₀ (by intros; positivity)
        fun p hp => major (mem_filter.mp hp).2.two_le n
    _ = ∑ s ∈ (primes Y).powerset, ∑ n ∈ Icc 1 Y,
        (∏ p ∈ s, if p ∣ n then bump p else 0) * ∏ p ∈ primes Y \ s, baseR p := by
      simp_rw [Finset.prod_add (fun p => if p ∣ _ then bump p else 0) baseR]
      exact sum_comm
    _ ≤ _ := by
      rw [Finset.prod_add (fun p => bump p / p) baseR, mul_sum]
      refine sum_le_sum fun s hs => ?_
      have h (p : ℕ) (hp : p ∈ s) := (mem_filter.mp (mem_powerset.mp hs hp)).2
      have hd : 0 < prodP s := prod_pos fun p hp => (h p hp).pos
      have eq (n : ℕ) : (∏ p ∈ s, if p ∣ n then bump p else 0) =
          if prodP s ∣ n then ∏ p ∈ s, bump p else 0 := by
        by_cases a : prodP s ∣ n
        · rw [ite_eq_left a]
          exact prod_congr rfl fun p hp => ite_eq_left ((dvd_prod_of_mem id hp).trans a)
        rw [ite_eq_right a]
        have b : ¬ ∀ p ∈ s, p ∣ n :=
          fun b => a (prod_primes_dvd n (fun p hp => (h p hp).prime) b)
        push Not at b
        obtain ⟨p, hp, hpn⟩ := b
        exact prod_eq_zero hp (ite_eq_right hpn)
      simp_rw [eq]
      rw [← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib]
      have h1 : 0 ≤ ∏ p ∈ s, bump p := prod_nonneg fun p _ => by unfold bump; positivity
      have h2 : 0 ≤ ∏ p ∈ primes Y \ s, baseR p :=
        prod_nonneg fun p _ => by unfold baseR; positivity
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (multCount (Y := Y) hd) h1) h2).trans ?_
      simp only [prodP, Nat.cast_prod]
      exact le_of_eq (by ring)

private def rateR (p : ℕ) : ℝ := 6 * (1 / (p:ℝ) ^ (3 / 2 : ℝ))

private theorem expR (Y : ℕ) :
    (∏ p ∈ primes Y, (bump p / p + baseR p)) ≤ exp (∑' p, rateR p) := by
  have h : Summable rateR :=
    (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left 6
  have h0 (p : ℕ) : 0 ≤ rateR p := by unfold rateR; positivity
  refine le_trans (b := ∏ p ∈ primes Y, (1 + rateR p)) ?_
    ((Real.prod_one_add_le_exp_sum _ h0).trans
      (Real.exp_le_exp.mpr (h.sum_le_tsum _ fun i _ => h0 i)))
  apply le_of_eq
  refine prod_congr rfl fun p hp => ?_
  have hp' : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  unfold bump baseR rateR
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp', Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

theorem tail_sum : ∃ C : ℝ, 0 < C ∧ ∀ Y K : ℕ, 2 ≤ Y → 1 ≤ K → K ≤ Y →
    (∑ n ∈ (Ico Y (2*Y)).filter Even, |series K n - full n|)*Real.sqrt K ≤ C*Y := by
  refine ⟨2 * exp (∑' p, rateR p), by positivity, ?_⟩
  intro Y K hY _ hK
  rw [sum_mul]
  refine le_trans (b := ∑ n ∈ Icc 1 (2*Y),
      ∏ p ∈ primes (2*Y), (1 + |sig p n| * √(p:ℝ))) ?_ ?_
  · refine le_trans (sum_le_sum (g := fun n =>
        ∏ p ∈ primes (2*Y), (1 + |sig p n| * √(p:ℝ))) ?_) ?_
    · intro n hn
      obtain ⟨h, e⟩ := mem_filter.mp hn
      obtain ⟨l, u⟩ := mem_Ico.mp h
      exact tailPoint (hY.trans l) e (hK.trans l) u.le
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro n hn
    obtain ⟨l, u⟩ := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega, u.le⟩
  refine (averageR _).trans ((mul_le_mul_of_nonneg_left (expR _) (Nat.cast_nonneg _)).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end DR
