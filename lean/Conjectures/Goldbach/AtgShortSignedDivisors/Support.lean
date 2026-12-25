import Conjectures.Goldbach.AtgShortSignedDivisors.Selberg
import Conjectures.Goldbach.AtgShortSignedDivisors.Sieve
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open AnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt
variable {n B d k : ℕ} {D : Finset ℕ} {x y : ℝ}

def Band (n B : ℕ) (D : Finset ℕ) := ∃ x : ℝ, 0 < x ∧
  ∀ d ∈ D, x < d ∧ (d:ℝ) ≤ x * (6 * L n^B)

theorem Band.part (hd : Band n B D) {E : Finset ℕ} (hE : E ⊆ D) : Band n B E := by
  obtain ⟨x,hx,h⟩ := hd
  exact ⟨x,hx,fun d hh => h d (hE hh)⟩

theorem band_sum (h : Ready B n) (hd : Band n B D) {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d)
    (hp : ∀ z : ℝ, 1 ≤ z → |(∑ d ∈ Icc 1 ⌊z⌋₊, f d) - Real.log z| ≤ 12) :
    ∑ d ∈ D, f d ≤ s n := by
  obtain ⟨x,hx,hh⟩ := hd
  rcases D.eq_empty_or_nonempty with h0|⟨d,hdd⟩
  · rw [h0,sum_empty]; exact (s_pos n).le
  let y := x * (6 * L n^B)
  have hxy : x ≤ y := (hh d hdd).1.le.trans (hh d hdd).2
  have hd1 : 0 < d := Nat.cast_pos.mp (hx.trans (hh d hdd).1)
  have hy : 1 ≤ y := (Nat.one_le_cast.mpr hd1).trans (hh d hdd).2
  have hu : D ⊆ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊ := by
    intro j hj
    obtain ⟨h1,h2⟩ := hh j hj
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.cast_pos.mp (hx.trans h1),Nat.le_floor h2⟩,
      fun hm => (Nat.floor_lt hx.le |>.mpr h1).not_ge (mem_Icc.mp hm).2⟩
  have hb : -12 ≤ (∑ d ∈ Icc 1 ⌊x⌋₊, f d) - Real.log x := by
    rcases le_total 1 x with h1|h1
    · exact (abs_le.mp (hp _ h1)).1
    · exact le_trans (by norm_num : (-12:ℝ) ≤ 0)
        (sub_nonneg.mpr ((Real.log_nonpos hx.le h1).trans (sum_nonneg fun _ _ => hf _)))
  refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => hf _)).trans ?_
  rw [sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (Nat.floor_mono hxy))]
  have hm := (abs_le.mp (hp _ hy)).2
  have hl := L_pos n
  rw [show y = x * (6 * L n^B) from rfl,Real.log_mul hx.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hm
  have ht := Real.log_nonneg (L_one n)
  linarith only [hb,hm,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),
    h.shrink,h.more,ht]

theorem band_mangoldt (h : Ready B n) (hd : Band n B D) :
    ∑ d ∈ D, Λ d / d ≤ s n := by
  apply band_sum h hd (fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  intro z hz
  exact (abs_sum_vonMangoldt_div_sub_log_le hz).trans
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])

theorem band_harm (h : Ready B n) (hd : Band n B D) : harm D ≤ s n := by
  apply band_sum h hd (f := fun d => 1/(d:ℝ)) (fun _ => by positivity)
  intro z hz
  change |harm (Icc 1 ⌊z⌋₊) - Real.log z| ≤ 12
  rw [harm_eq,abs_le]
  have hlow : 0 < (⌊z⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.one_le_floor_iff z |>.mpr hz)
  have hu := Real.log_le_log hlow (Nat.floor_le (by linarith))
  have hl := Real.log_le_log (by linarith : 0 < z) (Nat.lt_floor_add_one z).le
  have ht := log_add_one_le_harmonic ⌊z⌋₊
  rw [Nat.cast_add,Nat.cast_one] at ht
  constructor <;> linarith [harmonic_le_one_add_log ⌊z⌋₊]

theorem band_shift (hd : Band n B D) (hk : 1 ≤ k) (a : ℕ) :
    Band n B ((Icc 1 a).filter fun j => k*j ∈ D) := by
  obtain ⟨x,hx,hh⟩ := hd
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨x/k,by positivity,fun j hj => ?_⟩
  obtain ⟨h1,h2⟩ := hh _ (mem_filter.mp hj).2
  rw [Nat.cast_mul,mul_comm] at h1 h2
  rw [div_lt_iff₀ hk',div_mul_eq_mul_div,le_div_iff₀ hk']
  exact ⟨h1,h2⟩

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
theorem div_sum {M : Type} [AddCommMonoid M] (X : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ Icc 1 X, ∑ e ∈ x.divisors, f x e) =
      ∑ e ∈ Icc 1 X, ∑ j ∈ Icc 1 (X/e), f (e*j) e := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun p _ => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,e⟩ hp
    obtain ⟨hx,he⟩ := mem_sigma.mp hp
    have he1 := Nat.pos_of_mem_divisors he
    have hex := Nat.divisor_le he
    have hxX := (mem_Icc.mp hx).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨he1,hex.trans hxX⟩,mem_Icc.mpr
      ⟨(Nat.le_div_iff_mul_le he1).mpr (by simpa using hex),Nat.div_le_div_right hxX⟩⟩
  · rintro ⟨e,j⟩ hp
    obtain ⟨he,hj⟩ := mem_sigma.mp hp
    obtain ⟨he1,_⟩ := mem_Icc.mp he
    obtain ⟨hj1,hjX⟩ := mem_Icc.mp hj
    have hpos : 0 < e*j := Nat.mul_pos he1 hj1
    have hub : e*j ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he1).mp hjX
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hub⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hpos.ne'⟩⟩
  · rintro ⟨x,e⟩ hp
    have he := (mem_sigma.mp hp).2
    dsimp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]
  · rintro ⟨e,j⟩ hp
    have he := (mem_Icc.mp (mem_sigma.mp hp).1).1
    dsimp
    rw [Nat.mul_div_cancel_left _ he]
  · rintro ⟨x,e⟩ hp
    have he := (mem_sigma.mp hp).2
    dsimp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]

theorem div_flip {M : Type} [AddCommMonoid M] (x : ℕ) (f : ℕ → M) :
    (∑ k ∈ x.divisors, f k) = ∑ j ∈ x.divisors, f (x/j) := by
  have h (d : ℕ) (hd : d ∈ x.divisors) : x/d ∈ x.divisors := by
    obtain ⟨hd,hx⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨d,(Nat.div_mul_cancel hd).symm⟩,hx⟩
  have h' (d : ℕ) (hd : d ∈ x.divisors) : x/(x/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2
  exact sum_bij' (fun d _ => x/d) (fun d _ => x/d) h h h' h' (fun d hd => by rw [h' d hd])

theorem div_swap {M : Type} [AddCommMonoid M] (X : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ Icc 1 X, ∑ e ∈ x.divisors, f x e) =
      ∑ j ∈ Icc 1 X, ∑ e ∈ Icc 1 (X/j), f (j*e) e := by
  simp_rw [fun x => div_flip x (f x)]
  rw [div_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun e _ => ?_
  rw [Nat.mul_div_cancel_left _ (mem_Icc.mp hj).1]

variable {n d k : ℕ} {D : Finset ℕ}

theorem divisor_sum (hD : D ⊆ Icc 1 n) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ D, ∑ j ∈ d.divisors, f d j) =
      ∑ k ∈ Icc 1 n, ∑ j ∈ (Icc 1 (n/k)).filter (fun j => k*j ∈ D), f (k*j) j := by
  have he : (Icc 1 n).filter (· ∈ D) = D := by
    ext d
    exact mem_filter.trans ⟨fun hh => hh.2,fun hh => ⟨hD hh,hh⟩⟩
  calc
    _ = ∑ d ∈ (Icc 1 n).filter (· ∈ D), ∑ j ∈ d.divisors, f d j := by rw [he]
    _ = ∑ d ∈ Icc 1 n, ∑ j ∈ d.divisors, if d ∈ D then f d j else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : d ∈ D <;> simp [h]
    _ = _ := by rw [div_swap]; simp_rw [sum_filter]

theorem small_mono {j : ℕ} (hj : j ≠ 0) (hd : d ∣ j) : smallWeight j ≤ smallWeight d :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card (Nat.primeFactors_mono hd hj))

theorem log_insert (d : ℕ) :
    coeff (4/5) d * Real.log d = ∑ j ∈ d.divisors, coeff (4/5) d * Λ j := by
  rw [← mul_sum,ArithmeticFunction.vonMangoldt_sum]

theorem coeff_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    coeff (4/5) (k*j) * Λ j ≤ coeff (4/5) k * (Λ j / j) := by
  rw [coeff,coeff,Nat.cast_mul,div_mul_eq_mul_div,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (small_mono (Nat.mul_pos hk hj).ne' (dvd_mul_right k j))
      ArithmeticFunction.vonMangoldt_nonneg) (by positivity)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open Conjectures.Goldbach
open scoped ArithmeticFunction.vonMangoldt

structure Sparse (B n : ℕ) : Prop extends Ready B n where
  den : Denom n
  few : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ L n^4 → τ k ≤ s n^5
  small : ∑ d ∈ Icc 1 n, coeff (4/5) d ≤ s n^961
  quarter : ∑ d ∈ Icc 1 n, coeff (1/4) d ≤ s n^301

variable {n B k d : ℕ} {D : Finset ℕ}

theorem small_eventually (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (he : (1/1200:ℝ)*k = r) :
    ∀ᶠ n : ℕ in atTop, ∑ d ∈ Icc 1 n, coeff r d ≤ s n^(k+1) := by
  filter_upwards [s_top.eventually_ge_atTop (Real.exp (r*Eul)),
    eventually_ge_atTop 2] with n hh hn
  refine (harmonic_weight hr hn).trans ?_
  rw [pow_succ,mul_comm _ (s n)]
  rw [s,← Real.rpow_mul_natCast (L_pos n).le,he]
  exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (L_pos _).le _)

theorem sparse_ev (B : ℕ) : ∀ᶠ n : ℕ in atTop, Sparse B n := by
  obtain ⟨C,hc,ht⟩ := DivisorCountSubpower (1/1200) (by norm_num)
  filter_upwards [ready_ev B,denom_ev,s_top.eventually_ge_atTop C,
    small_eventually 960 (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num),
    small_eventually 300 (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)] with n h hd hC ha hb
  refine ⟨h,hd,fun k hk hk' => ?_,ha,hb⟩
  refine (ht k hk).trans ?_
  have hu := Real.rpow_le_rpow (Nat.cast_nonneg _) hk' (by norm_num : (0:ℝ) ≤ 1/1200)
  rw [← Real.rpow_natCast_mul (L_pos _).le,mul_comm (↑(4:ℕ):ℝ),
    Real.rpow_mul_natCast (L_pos _).le] at hu
  rw [pow_succ',s]
  exact mul_le_mul hC hu (by positivity) (Real.rpow_nonneg (L_pos _).le _)

set_option maxRecDepth 4096 in
theorem log_band_lower (h : Size n) (hd : X n^100 ≤ (d:ℝ)) :
    L n /20 ≤ Real.log d := by
  have h1 := Real.log_le_log (pow_pos h.xp 100) hd
  have h2 := congrArg Real.log (X_pow n)
  rw [Real.log_pow] at h1 h2
  push_cast at h1 h2
  have h3 := h.large
  unfold L at *
  linarith only [h1,h2,h3]

set_option maxRecDepth 4096 in
theorem weighted_band (h : Sparse B n) (hD : D ⊆ Icc 1 n) (hd : Band n B D)
    (hmin : ∀ d ∈ D, X n^100 ≤ (d:ℝ)) :
    (∑ d ∈ D, coeff (4/5) d) * s n^237 ≤ 1 := by
  have hs := s_pos n
  have hl := L_pos n
  have hc : (0:ℝ) ≤ 4/5 := by norm_num
  have hm : (∑ d ∈ D, coeff (4/5) d) * (L n/20) ≤ s n^962 := by
    calc
      _ ≤ ∑ d ∈ D, coeff (4/5) d * Real.log d := by
        rw [sum_mul]
        exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (log_band_lower h.toSize (hmin d hd)) (coeff_nn hc _)
      _ ≤ ∑ k ∈ Icc 1 n, coeff (4/5) k * s n := by
        simp_rw [log_insert]
        rw [divisor_sum hD]
        refine sum_le_sum fun k hk => ?_
        have hk1 := (mem_Icc.mp hk).1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (band_mangoldt h.toReady (band_shift hd hk1 (n/k))) (coeff_nn hc k))
        rw [mul_sum]
        exact sum_le_sum fun j hj => coeff_le hk1 (mem_Icc.mp (mem_filter.mp hj).1).1
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right h.small hs.le).trans_eq
          (pow_succ _ 961).symm
  have hz : (∑ d ∈ D, coeff (4/5) d) * L n ≤ s n^963 := by
    rw [show 963 = 962+1 by decide,pow_succ]
    linarith only [hm,mul_le_mul_of_nonneg_left (show 20 ≤ s n by linarith only [h.more])
      (pow_nonneg hs.le 962)]
  have aux {a b c u : ℝ} (hc : 0 < c) (he : b*c = u) (hz : a*u ≤ c) : a*b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hc
    rwa [mul_assoc,he,one_mul]
  have heq : s n^237 * s n^963 = L n := (pow_add (s n) 237 963).symm.trans (s_pow n)
  exact aux (pow_pos hs _) heq hz


end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

def share (A : Finset ℕ) : ℝ := (1/4:ℝ)^A.card
variable {A T : Finset ℕ} {n k d y : ℕ}

theorem share_nn (A : Finset ℕ) : 0 ≤ share A := by unfold share; positivity
theorem big_pos (k : ℕ) : 0 < bigWeight k := by unfold bigWeight; positivity
theorem light_nn (k : ℕ) : 0 ≤ light k := by unfold light; positivity
theorem small_nn (k : ℕ) : 0 ≤ smallWeight k := by unfold smallWeight; positivity

theorem sum_share (A : Finset ℕ) :
    (∑ T ∈ A.powerset, share T) = (5/4:ℝ)^A.card := by
  simpa only [prod_const,share,show (1:ℝ)+1/4=5/4 by norm_num] using
    (prod_one_add (f := fun _ => (1/4:ℝ)) A).symm

theorem big_inv (k : ℕ) : smallWeight k * bigWeight k = 1 := by
  rw [smallWeight,bigWeight,← mul_pow]; norm_num

theorem big_mul (hk : 1 ≤ k) (hd : 1 ≤ d) :
    bigWeight (d*k) * bigWeight (d.gcd k) = bigWeight d * bigWeight k := by
  simp only [bigWeight,ω,Nat.primeFactors_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt hk),
    Nat.primeFactors_gcd (Nat.ne_of_gt hd) (Nat.ne_of_gt hk),← pow_add,card_union_add_card_inter]

theorem value_rad (ha : A ⊆ y.primeFactors) : value A ∣ y :=
  dvd_trans (prod_dvd_prod_of_subset A y.primeFactors id ha) (Nat.prod_primeFactors_dvd y)

theorem prime_rad (ha : A ⊆ y.primeFactors) : ∀ p ∈ A, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primeFactors (ha hp)

theorem value_inj (ha : A ⊆ y.primeFactors) (ht : T ⊆ y.primeFactors)
    (he : value A = value T) : A = T := by
  rw [← value_fac (prime_rad ha),he,value_fac (prime_rad ht)]

theorem big_tau (hy : 1 ≤ y) : bigWeight y ≤ τ y := by
  have ht : y.primeFactors.powerset.card ≤ y.divisors.card := by
    refine card_le_card_of_injOn value ?_ ?_
    · exact fun A h => Nat.mem_divisors.mpr ⟨value_rad (mem_powerset.mp h),Nat.ne_of_gt hy⟩
    · exact fun _ ha _ hb => value_inj (mem_powerset.mp ha) (mem_powerset.mp hb)
  rw [card_powerset] at ht
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (5:ℝ)/4 ≤ 2) (ω y)).trans
    (by unfold τ ω; exact_mod_cast ht)

theorem share_log (ha : ∀ p ∈ A, p.Prime) :
    (∑ T ∈ A.powerset, share T * Real.log (value T)) =
      (5/4:ℝ)^A.card * Real.log (value A) / 5 := by
  induction A using Finset.induction_on with
  | empty => simp [value]
  | @insert p A hp ih =>
    have hA : ∀ q ∈ A, q.Prime := fun q h => ha q (mem_insert_of_mem h)
    have h1 := (ha p (mem_insert_self _ _)).pos
    have hs (T : Finset ℕ) (hT : T ⊆ A) :
        Real.log (value (insert p T)) = Real.log p + Real.log (value T) := by
      have h2 := value_pos (fun q h => hA q (hT h))
      rw [show value (insert p T) = p * value T from prod_insert (fun h => hp (hT h)),
        Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    rw [sum_powerset_insert hp,ih hA,hs A (Subset.refl _),card_insert_of_notMem hp]
    have he : (∑ T ∈ A.powerset, share (insert p T) * Real.log (value (insert p T))) =
        (∑ T ∈ A.powerset, share T) * Real.log p / 4 +
        (∑ T ∈ A.powerset, share T * Real.log (value T)) / 4 := by
      rw [sum_mul,sum_div,sum_div,← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have ht := mem_powerset.mp hT
      rw [hs T ht,share,card_insert_of_notMem (fun h => hp (ht h)),pow_succ,share]
      ring
    rw [he,ih hA,sum_share,pow_succ]
    ring

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n y d : ℕ} {A : Finset ℕ}

def cap (n : ℕ) := (Icc 1 n).filter (fun d : ℕ => (d:ℝ) ≤ X n^500)
def caps (n y : ℕ) := y.primeFactors.powerset.filter (fun T => (value T:ℝ) ≤ X n^500)

theorem cap_sum (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∑ T ∈ caps n y, share T ≤ divSum (cap n) light y := by
  rw [divSum,← sum_filter]
  refine sum_le_sum_of_injOn value ?_ ?_ ?_ (fun d _ _ => light_nn d)
  · exact fun _ ha _ hb => value_inj (mem_powerset.mp (mem_filter.mp ha).1)
      (mem_powerset.mp (mem_filter.mp hb).1)
  · intro d hd
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    have ha := mem_powerset.mp (mem_filter.mp ht).1
    have hh := value_rad ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨value_pos (prime_rad ha),
      (Nat.le_of_dvd hy hh).trans hyn⟩,(mem_filter.mp ht).2⟩,hh⟩
  · intro T ht
    have ha := mem_powerset.mp (mem_filter.mp ht).1
    rw [light,ω,value_fac (prime_rad ha)]; exact le_rfl

theorem Size.xpow_pos (h : Size n) (k : ℕ) : 0 < X n^k := pow_pos h.xp k

theorem twice_log {x : ℝ} {k : ℕ} (h : Size n) (hk : 2*k=1000) (ht : ¬x ≤ X n^k) :
    Real.log n ≤ 2 * Real.log x := by
  have hu := Real.log_le_log (pow_pos h.xp k) (le_of_not_ge ht)
  have he := congrArg Real.log (X_pow n)
  rw [Real.log_pow] at hu he
  rw [← hk,Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [hu,he]

theorem cap_markov (h : Size n) (y : ℕ) :
    bigWeight y * Real.log n ≤ (∑ T ∈ caps n y, share T) * Real.log n +
      2 * (bigWeight y * Real.log (value y.primeFactors) / 5) := by
  have he : bigWeight y = (∑ T ∈ y.primeFactors.powerset, share T) :=
    (sum_share _).symm
  have ha := share_log (A := y.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp)
  change _ = bigWeight y * _ / 5 at ha
  rw [← ha,he,caps,sum_filter,sum_mul,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  by_cases ht : (value T:ℝ) ≤ X n^500
  · rw [ite_eq_left ht]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two
      (mul_nonneg (share_nn T) (log_natCast_nonneg _)))
  · rw [ite_eq_right ht,zero_mul,zero_add]
    have hh := twice_log h (k := 500) (by decide) ht
    linarith only [mul_le_mul_of_nonneg_left hh (share_nn T)]

theorem cap_bound (h : Size n) (hy : 1 ≤ y) (hyn : y ≤ n) :
    bigWeight y ≤ 2 * divSum (cap n) light y := by
  have hh : 0 < Real.log n := Real.log_pos (by exact_mod_cast
    (show 1 < n from (by decide : 1 < 10000).trans_le h.big))
  have hv := Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)
  have hp := value_pos (A := y.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hl : Real.log (value y.primeFactors) ≤ Real.log n :=
    Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hv.trans hyn))
  apply le_of_mul_le_mul_right _ hh
  linarith only [cap_markov h y,mul_le_mul_of_nonneg_left hl (big_pos y).le,
    mul_le_mul_of_nonneg_right (cap_sum hy hyn) hh.le,mul_pos (big_pos y) hh]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n e m r k y : ℕ} {D : Finset ℕ}

theorem row_pos (hy : y ∈ row n e) : 1 ≤ y := by
  have ht := (row_info hy).2.1
  by_contra! hh
  rw [show y = 0 by omega,mul_zero,mul_zero] at ht
  omega

theorem row_n (hy : y ∈ row n e) : y ≤ n :=
  (row_info hy).1.trans (Nat.div_le_self _ _)

theorem row_Icc (n e : ℕ) : row n e ⊆ Icc 1 (n/e) :=
  fun _ hy => mem_Icc.mpr ⟨row_pos hy,(row_info hy).1⟩

theorem count_dvd (hD : D ⊆ Icc 1 n) (r : ℕ) :
    (D.filter (r ∣ ·)).card ≤ n/r := by
  rw [← Nat.card_multiples n r]
  refine card_le_card_of_injOn (fun i => i-1) ?_ ?_
  · intro y hy
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp (hD (mem_filter.mp hy).1)
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by
      rw [Nat.sub_add_cancel hy1]; exact (mem_filter.mp hy).2⟩
  · intro i hi j hj he
    have := (mem_Icc.mp (hD (mem_filter.mp hi).1)).1
    have := (mem_Icc.mp (hD (mem_filter.mp hj).1)).1
    dsimp at he
    omega

theorem multi_le (n e r : ℕ) : (multi n e r:ℝ) ≤ Y n e * (1/(r:ℝ)) := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (count_dvd (row_Icc n e) r)
  rw [Nat.div_div_eq_div_mul] at hh
  refine (hh.trans Nat.cast_div_le).trans_eq ?_
  rw [Nat.cast_mul,Y]; ring

theorem recip_tail (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ j ∈ Ioc m n, 1/(j:ℝ)^2 ≤ 1/(m:ℝ) := by
  let F := fun j : ℕ => -1/((j:ℝ)-1)
  have hu (j : ℕ) (hj : j ∈ Ico (m+1) (n+1)) : 1/(j:ℝ)^2 ≤ F (j+1)-F j := by
    have hj1 : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by have := (mem_Ico.mp hj).1; omega)
    unfold F
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have : 0 < (j:ℝ)-1 := by linarith
    field_simp
    linarith
  rw [show Ioc m n = Ico (m+1) (n+1) by ext; simp only [mem_Ioc,mem_Ico]; omega]
  refine (sum_le_sum hu).trans ?_
  rw [sum_Ico_sub F (by omega)]
  simp only [F,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_div]
  linarith only [show 0 ≤ 1/(n:ℝ) by positivity]

def repeats (n y : ℕ) : ℝ := ∑ j ∈ Ioc ⌊L n^4⌋₊ n, if j^2 ∣ y then 1 else 0

theorem repeats_nn (n y : ℕ) : 0 ≤ repeats n y :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem repeat_sum (n e m : ℕ) :
    (∑ y ∈ row n e, ∑ j ∈ Ioc m n, if j^2 ∣ y then (1:ℝ) else 0) ≤
      Y n e * ∑ j ∈ Ioc m n, 1/(j:ℝ)^2 := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_boole,← Nat.cast_pow]
  exact multi_le n e (j^2)

theorem floor_inv {x : ℝ} (hx : 1 ≤ x) : (1:ℝ)/(⌊x⌋₊:ℝ) ≤ 2/x := by
  have h1 := (Nat.one_le_floor_iff _).mpr hx
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr h1) (by linarith)]
  linarith only [Nat.lt_floor_add_one x,Nat.one_le_cast (α := ℝ) |>.mpr h1]

theorem repeat_tail (h : Size n) :
    ∑ j ∈ Ioc ⌊L n^4⌋₊ n, 1/(j:ℝ)^2 ≤ 2/L n^4 := by
  have h1 : 1 ≤ L n^4 := one_le_pow₀ (L_one n)
  have hx : X n ≤ (n:ℝ) := by simpa only [pow_one] using h.xpow (k:=1) (by decide)
  have hl : L n^4 ≤ n := (h.lpow (by decide)).trans hx
  have hm : ⌊L n^4⌋₊ ≤ n := Nat.cast_le.mp ((Nat.floor_le (zero_le_one.trans h1)).trans hl)
  exact (recip_tail ((Nat.one_le_floor_iff _).mpr h1) hm).trans (floor_inv h1)

theorem repeat_cost (h : Size n) (e : ℕ) :
    ∑ y ∈ row n e, repeats n y ≤ Y n e * (2/L n^4) :=
  (repeat_sum n e ⌊L n^4⌋₊).trans (mul_le_mul_of_nonneg_left (repeat_tail h)
    (by unfold Y; positivity))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k d e y : ℕ} {D : Finset ℕ}

def zone (B n : ℕ) := Ioc (V B n) (cut n)
def other (B n e : ℕ) := (Icc 1 n).filter fun k : ℕ =>
  Y n e / (3*cut n) < k ∧ (k:ℝ) ≤ Y n e / V B n

structure Narrow (n B : ℕ) (D : Finset ℕ) : Prop where
  sub : D ⊆ Icc 1 n
  band : Band n B D
  low : ∀ d ∈ D, X n^100 ≤ (d:ℝ)
  hi : ∀ d ∈ D, (d:ℝ) ≤ X n^600

theorem zone_sub (B n : ℕ) : zone B n ⊆ Icc 1 (cut n) := by
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
  exact mem_Icc.mpr ⟨by omega,h2⟩

theorem zone_pos (hd : d ∈ zone B n) : 1 ≤ d := (mem_Icc.mp (zone_sub _ _ hd)).1

theorem zone_narrow (h : Ready B n) : Narrow n B (zone B n) := by
  refine ⟨(zone_sub _ _).trans (Icc_subset_Icc le_rfl h.cut_n),?_,?_,?_⟩
  · refine ⟨V B n,Nat.cast_pos.mpr h.V_one,fun d hd => ?_⟩
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    have hl := L_pos n
    refine ⟨Nat.cast_lt.mpr h1, ((Nat.cast_le.mpr h2).trans h.ratio).trans ?_⟩
    linarith only [show 0 ≤ (V B n:ℝ)*L n^B by positivity]
  · intro d hd
    exact (pow_le_pow_right₀ h.x1 (by decide : 100 ≤ 247)).trans
      (h.V_low.trans (Nat.cast_le.mpr (mem_Ioc.mp hd).1.le))
  · intro d hd
    exact ((Nat.cast_le.mpr (mem_Ioc.mp hd).2).trans (cut_up n)).trans
      (pow_le_pow_right₀ h.x1 (by decide))

theorem Y_hi (h : Ready B n) (he : e ∈ zone B n) : Y n e ≤ X n^753 := by
  rw [Y,div_le_iff₀ (Nat.cast_pos.mpr (zone_pos he))]
  have hh := h.V_low.trans (Nat.cast_le.mpr (mem_Ioc.mp he).1.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_nonneg h.xp.le 753))
  rw [← pow_add]
  exact (X_pow n).symm.le

theorem other_narrow (h : Ready B n) (he : e ∈ zone B n) : Narrow n B (other B n e) := by
  have hy := h.Y_pos (zone_pos he)
  have hv : 0 < (V B n:ℝ) := Nat.cast_pos.mpr h.V_one
  have hc : 0 < (cut n:ℝ) := Nat.cast_pos.mpr h.cut_one
  have hl := L_pos n
  refine ⟨filter_subset _ _,?_,?_,?_⟩
  · refine ⟨Y n e/(3*cut n),by positivity,fun k hk => ?_⟩
    obtain ⟨h1,h2⟩ := (mem_filter.mp hk).2
    refine ⟨h1,h2.trans ?_⟩
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hv (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.ratio hy.le]
  · intro k hk
    refine le_trans ?_ (mem_filter.mp hk).2.1.le
    rw [le_div_iff₀ (by positivity)]
    have ht := h.xstep (show 3 ≤ X n by linarith only [h.xbig]) 250
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (cut_up n)
      (by norm_num : (0:ℝ) ≤ 3)).trans ht) (pow_nonneg h.xp.le 100)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ h.x1 (by decide)).trans (h.Y_low (zone_pos he) (mem_Ioc.mp he).2)
  · intro k hk
    refine (mem_filter.mp hk).2.2.trans ?_
    rw [div_le_iff₀ hv]
    refine (Y_hi h he).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.V_low (pow_nonneg h.xp.le 600))
    rw [← pow_add]
    exact pow_le_pow_right₀ h.x1 (by decide)

theorem factor_mem (h : Ready B n) (he : e ∈ zone B n) (hd : d ∈ zone B n)
    (hy : d*k ∈ row n e) : k ∈ other B n e := by
  obtain ⟨h1,h2,_⟩ := row_info hy
  have ke : 0 < k := Nat.pos_of_ne_zero fun hh => by simp [hh] at h2
  have hk : k ≤ n/e := (Nat.le_mul_of_pos_left k (zone_pos hd)).trans h1
  have hp : 0 < (e:ℝ) := Nat.cast_pos.mpr (zone_pos he)
  have hv : 0 < (V B n:ℝ) := Nat.cast_pos.mpr h.V_one
  have hc : 0 < (cut n:ℝ) := Nat.cast_pos.mpr h.cut_one
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ke,hk.trans (Nat.div_le_self _ _)⟩,?_⟩
  rw [Y,div_lt_iff₀ (by positivity),div_lt_iff₀ hp,le_div_iff₀ hv,le_div_iff₀ hp]
  constructor
  · exact_mod_cast (h2.trans_le (by
      rw [show k * (3 * cut n) * e = 3*(e*(cut n*k)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right k (mem_Ioc.mp hd).2))))
  · have hh := (Nat.le_div_iff_mul_le (zone_pos he)).mp h1
    exact_mod_cast (show k * V B n * e ≤ n by
      rw [mul_comm k]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (mem_Ioc.mp hd).1.le)).trans hh)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B d e k y : ℕ} {D : Finset ℕ} {a : ℕ → ℝ}

theorem divSum_nonneg (D : Finset ℕ) (ha : ∀ d, 0 ≤ a d) (y : ℕ) : 0 ≤ divSum D a y := by
  rw [divSum,← sum_filter]
  exact sum_nonneg fun _ _ => ha _

theorem divSum_ge (ha : ∀ d, 0 ≤ a d) (hd : d ∈ D) (hy : d ∣ y) :
    a d ≤ divSum D a y := by
  rw [divSum,← sum_filter]
  exact single_le_sum (f := a) (fun d _ => ha d) (mem_filter.mpr ⟨hd,hy⟩)

theorem sieve_weighted (h : Sparse B n) (he : e ∈ zone B n) (hD : D ⊆ Icc 1 n)
    (hhi : ∀ d ∈ D, (d:ℝ) ≤ X n^600) (ha : ∀ d, 0 ≤ a d) :
    ∑ y ∈ row n e, divSum D a y ≤ Y n e / L n * s n^2 * ∑ d ∈ D, a d/(d:ℝ) := by
  unfold divSum
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht := sieve_single h.toSize h.den (zone_pos he) (mem_Ioc.mp he).2
    (mem_Icc.mp (hD hd)).1 (hhi d hd)
  refine (mul_le_mul_of_nonneg_right ht (ha d)).trans_eq ?_
  ring

theorem sieve_small (h : Sparse B n) (he : e ∈ zone B n) (hD : Narrow n B D) :
    (s n^200 * ∑ y ∈ row n e, divSum D smallWeight y) * s n^35 ≤ Y n e / L n := by
  have hs := s_pos n
  have hl := L_pos n
  have hy := h.Y_pos (zone_pos he)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sieve_weighted h he hD.sub hD.hi small_nn)
    (pow_nonneg hs.le 200)) (pow_nonneg hs.le 35)).trans ?_
  have hh : (∑ d ∈ D, smallWeight d/(d:ℝ)) * s n^237 ≤ 1 :=
    weighted_band h hD.sub hD.band hD.low
  calc
    _ = Y n e / L n * ((∑ d ∈ D, smallWeight d/(d:ℝ)) * s n^237) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hh

theorem sieve_light (h : Sparse B n) (he : e ∈ zone B n) :
    (2*(∑ y ∈ row n e, divSum (cap n) light y) / s n^390) * s n^35 ≤
      Y n e / L n := by
  have hs := s_pos n
  have hl := L_pos n
  have hy := h.Y_pos (zone_pos he)
  have hu : ∀ d ∈ cap n, (d:ℝ) ≤ X n^600 := fun d hd =>
    (mem_filter.mp hd).2.trans (pow_le_pow_right₀ h.x1 (by decide))
  have hh : ∑ d ∈ cap n, light d / (d:ℝ) ≤ s n^301 :=
    (sum_le_sum_of_subset_of_nonneg (f := fun d => light d / (d:ℝ)) (filter_subset _ _)
      (fun d _ _ => div_nonneg (light_nn d) (by positivity))).trans h.quarter
  have ht := (sieve_weighted h he (D := cap n) (filter_subset _ _) hu light_nn).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two)
    (pow_nonneg hs.le 35)).trans ?_
  have h2 : 2 * s n^338 ≤ s n^390 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show 2 ≤ s n by linarith only [h.more])
      (pow_nonneg hs.le 338)).trans ((pow_succ (s n) 338).symm.le.trans
      (pow_le_pow_right₀ (s_one n) (by decide)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Y n e / L n))
  exact le_of_eq (by ring)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B d e k y : ℕ}

def budget (B n e y : ℕ) : ℝ :=
  s n^200 * divSum (zone B n) smallWeight y +
  s n^200 * divSum (other B n e) smallWeight y +
  2 * divSum (cap n) light y / s n^390 + repeats n y

theorem budget_nn (B n e y : ℕ) : 0 ≤ budget B n e y := by
  have hs := s_pos n
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) (divSum_nonneg _ small_nn _))
    (mul_nonneg (by positivity) (divSum_nonneg _ small_nn _)))
    (div_nonneg (mul_nonneg zero_le_two (divSum_nonneg _ light_nn _)) (by positivity)))
    (repeats_nn n y)

theorem big_or_small (n k : ℕ) : 1 ≤ s n^200 * smallWeight k ∨ s n^200 ≤ bigWeight k := by
  apply or_iff_not_imp_left.mpr
  intro hh
  have ht := mul_le_mul_of_nonneg_right (le_of_not_ge hh) (big_pos k).le
  rwa [one_mul,mul_assoc,big_inv,mul_one] at ht

theorem big_pair (h : Sparse B n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h1 : s n^200 ≤ bigWeight d) (h2 : s n^200 ≤ bigWeight k)
    (hg : (d.gcd k:ℝ) ≤ L n^4) : s n^390 ≤ bigWeight (d*k) := by
  have hv := Nat.gcd_pos_of_pos_left k hd
  have hs := (s_pos n).le
  have hh := (big_tau hv).trans (h.few _ hv hg)
  apply le_of_mul_le_mul_right _ (big_pos (d.gcd k))
  rw [big_mul hk hd]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hs _)).trans
    (le_trans ?_ (mul_le_mul h1 h2 (pow_nonneg hs _) (big_pos d).le))
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (s_one n) (by decide)

theorem repeated (hdk : d*k ∈ row n e) (hg : L n^4 < (d.gcd k:ℝ)) :
    1 ≤ repeats n (d*k) := by
  have hd : (d.gcd k)^2 ∣ d*k := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hl := L_pos n
  have hm : d.gcd k ∈ Ioc ⌊L n^4⌋₊ n := by
    have hu := (Nat.gcd_dvd_left d k).trans (dvd_mul_right d k)
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hg,
      (Nat.le_of_dvd (row_pos hdk) hu).trans (row_n hdk)⟩
  rw [repeats,← sum_filter]
  exact single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (mem_filter.mpr ⟨hm,hd⟩)

theorem active_cost (h : Sparse B n) (he : e ∈ zone B n) (hy : y ∈ row n e)
    (hd : d ∈ zone B n) (hdy : d ∣ y) : 1 ≤ budget B n e y := by
  obtain ⟨k,rfl⟩ := hdy
  have hk := factor_mem h.toReady he hd hy
  have hh := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hs := s_pos n
  have h1 := mul_le_mul_of_nonneg_left (divSum_ge small_nn hd (dvd_mul_right d k))
    (pow_nonneg hs.le 200)
  have h2 := mul_le_mul_of_nonneg_left (divSum_ge small_nn hk (dvd_mul_left k d))
    (pow_nonneg hs.le 200)
  have h3 := div_nonneg (mul_nonneg zero_le_two (divSum_nonneg (cap n) light_nn (d*k)))
    (pow_nonneg hs.le 390)
  have h4 := repeats_nn n (d*k)
  have h5 := mul_nonneg (pow_nonneg hs.le 200) (small_nn d)
  have h6 := mul_nonneg (pow_nonneg hs.le 200) (small_nn k)
  unfold budget
  rcases big_or_small n d with ha|ha
  · linarith only [h1,h2,h3,h4,h6,ha]
  rcases big_or_small n k with hb|hb
  · linarith only [h1,h2,h3,h4,h5,hb]
  rcases lt_or_ge (L n^4) (d.gcd k:ℝ) with hg|hg
  · linarith only [h1,h2,h3,h5,h6,repeated hy hg]
  have hu := (big_pair h (zone_pos hd) hh ha hb hg).trans
    (cap_bound h.toSize (row_pos hy) (row_n hy))
  have aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 1 ≤ b/a := (one_le_div ha).mpr hab
  have hz := aux (pow_pos hs _) hu
  linarith only [h1,h2,h4,h5,h6,hz]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B d e k y : ℕ}

theorem repeat_small (h : Size n) (he : 1 ≤ e) :
    (∑ y ∈ row n e, repeats n y) * s n^35 ≤ Y n e / L n := by
  have hs := s_pos n
  have hl := L_pos n
  have hy := h.Y_pos he
  have h1 : s n^35 ≤ L n := (pow_le_pow_right₀ (s_one n) (by decide : 35 ≤ 1200)).trans_eq (s_pow n)
  refine (mul_le_mul (repeat_cost h e) h1 (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [h.large]

theorem budget_small (h : Sparse B n) (he : e ∈ zone B n) :
    (∑ y ∈ row n e, budget B n e y) * s n^30 ≤ Y n e / L n := by
  have hs := s_pos n
  have hl := L_pos n
  have hy := h.Y_pos (zone_pos he)
  have h1 := sieve_small h he (zone_narrow h.toReady)
  have h2 := sieve_small h he (other_narrow h.toReady he)
  have h3 := sieve_light h he
  have h4 := repeat_small h.toSize (zone_pos he)
  apply le_of_mul_le_mul_right _ (pow_pos hs 5)
  rw [mul_assoc,← pow_add,show 30+5=35 by decide]
  have hm : 4 ≤ s n^5 := (show 4 ≤ s n by linarith only [h.more]).trans
    (le_self_pow₀ (s_one n) (by decide : 5 ≠ 0))
  simp only [budget,sum_add_distrib,← sum_div,← mul_sum]
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ Y n e / L n)]

theorem first_cauchy (h : Sparse B n) (he : e ∈ zone B n) (a : ℕ → ℝ) :
    (∑ y ∈ row n e, |divSum (zone B n) a y|)^2 * s n^30 ≤
      Y n e / L n * ∑ y ∈ row n e, divSum (zone B n) a y ^ 2 := by
  classical
  let g := divSum (zone B n) a
  let c := fun y => if g y = 0 then (0:ℝ) else 1
  have hc : ∀ y ∈ row n e, c y ^ 2 ≤ budget B n e y := by
    intro y hy
    by_cases hz : g y = 0
    · simpa [c,hz] using budget_nn B n e y
    have hw : ∃ d ∈ zone B n, d ∣ y := by
      by_contra! h0
      exact hz (sum_eq_zero (fun d hd => ite_eq_right (h0 d hd)))
    obtain ⟨d,hd,hdy⟩ := hw
    simpa [c,hz] using active_cost h he hy hd hdy
  have h1 := sum_mul_sq_le_sq_mul_sq (row n e) c (fun y => |g y|)
  have hh (y : ℕ) : c y * |g y| = |g y| := by
    by_cases hz : g y = 0 <;> simp [c,hz]
  simp_rw [hh,sq_abs] at h1
  refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (s_pos n).le _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (sum_le_sum hc)
    (pow_nonneg (s_pos n).le _)).trans (budget_small h he))
    (sum_nonneg fun _ _ => sq_nonneg _)

end ShortSigned
end
