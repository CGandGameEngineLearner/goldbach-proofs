import Conjectures.TriangleLogSaving.Pf09.SieveCore
import Conjectures.TriangleLogSaving.Gu03
import Conjectures.TriangleLogSaving.Gf05

/- This proof uses the public finite Selberg sieve of Pf09 and the progression
   and growth bounds in Gu03 and Gf05. We keep a separate factor for every
   coincidence among the three roots, and average over the full progression. -/
open Finset Filter Pf09
open scoped Classical
noncomputable section
namespace Trio
def pts (a b : ℕ) : Finset ℕ := {0,a,a+b}
def flag (p a : ℕ) := if p ∣ a then 1 else 0
def charge (p a : ℕ) := fac p ^ flag p a

lemma sizes {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    let r := Nat.card (roots (pts a b) p)
    0 < r ∧ r ≤ 3 ∧ 3 ≤ r + flag p a + flag p b + flag p (a+b) := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : univ.filter (fun x : ZMod p => (∏ i ∈ pts a b, (x - i)) = 0) =
      (pts a b).image (fun i : ℕ => (i : ZMod p)) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,prod_eq_zero_iff,sub_eq_zero,mem_image]
    simp [eq_comm]
  dsimp only
  rw [roots_card,he]
  let x := (a:ZMod p)
  let y := (b:ZMod p)
  have h1 : flag p a = if x = 0 then 1 else 0 := by
    simp only [flag,x,ZMod.natCast_eq_zero_iff]
  have h2 : flag p b = if y = 0 then 1 else 0 := by
    simp only [flag,y,ZMod.natCast_eq_zero_iff]
  have h3 : flag p (a+b) = if x+y = 0 then 1 else 0 := by
    simp only [flag,x,y,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  rw [h1,h2,h3]
  simp only [pts,image_insert,image_singleton,Nat.cast_zero,Nat.cast_add]
  change 0 < ({0,x,x+y} : Finset (ZMod p)).card ∧ _
  change 0 < ({0,x,x+y} : Finset (ZMod p)).card ∧
    ({0,x,x+y} : Finset (ZMod p)).card ≤ 3 ∧
      3 ≤ ({0,x,x+y} : Finset (ZMod p)).card + _ + _ + _
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [hx,hy]
    simp [hx,hy, Ne.symm hy]
  by_cases hy : y = 0
  · simp [hx,hy, Ne.symm hx]
  have hxy : x ≠ x+y := fun he => hy (add_left_cancel (show x+y = x+0 by simp [← he]))
  by_cases h : x+y = 0
  · simp [h, hx,hy, Ne.symm hx]
  simp [h,hx,hy,hxy,Ne.symm h, Ne.symm hx]

lemma small {p : ℕ} (hp : p.Prime) (hl : 3 < p) (a b : ℕ) :
    0 < dens (pts a b) p ∧ dens (pts a b) p < 1 ∧ dens (pts a b) p ≤ 5/(p:ℝ) := by
  obtain ⟨h1,h2,_⟩ := sizes hp a b
  rw [dens_val]
  have h : 0 < (p:ℝ) := by positivity
  exact ⟨by positivity, (div_lt_one h).mpr (by exact_mod_cast h2.trans_lt hl),
    div_le_div_of_nonneg_right (by exact_mod_cast (h2.trans (by decide : 3 ≤ 5))) h.le⟩

lemma primeCost {p : ℕ} (hp : p.Prime) (hl : 3 < p) (a b : ℕ) :
    fac p ^ 3 ≤ (1 - dens (pts a b) p)⁻¹ * charge p a * charge p b * charge p (a+b) := by
  obtain ⟨_,hr,hc⟩ := sizes hp a b
  let r := Nat.card (roots (pts a b) p)
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hv := (fac_bd hp).1
  have hpos : 0 < 1 - dens (pts a b) p := sub_pos.mpr (small hp hl a b).2.1
  have hh : 1 - dens (pts a b) p ≤ (1-(p:ℝ)⁻¹)^r := by
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by
      linarith [inv_lt_one_of_one_lt₀ h]) r
    rw [dens_val]
    simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_neg,r] using hb
  have h0 : fac p ^ r ≤ (1-dens (pts a b) p)⁻¹ := by
    rw [fac,inv_pow]
    exact (one_div_le_one_div_of_le hpos hh) |> fun he => by simpa only [one_div] using he
  refine (pow_le_pow_right₀ hv hc).trans ?_
  rw [pow_add,pow_add,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h0 (pow_nonneg (zero_le_one.trans hv) _))
    (pow_nonneg (zero_le_one.trans hv) _)) (pow_nonneg (zero_le_one.trans hv) _)

def goodp (y : ℕ) := y.primesLE.filter fun p => 3 < p

lemma prime_of_good {p y : ℕ} (h : p ∈ goodp y) : p.Prime ∧ 3 < p :=
  ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma six {p : ℕ} (hp : p.Prime) (hh : ¬3 < p) : p ∈ Nat.primeFactors 6 := by
  have := hp.two_le
  interval_cases p <;> rw [Nat.mem_primeFactors] <;> decide

lemma account (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ s, charge p n ≤ V n := by
  have h : ∏ p ∈ s, charge p n = ∏ p ∈ s.filter (· ∣ n), fac p := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases h : p ∣ n <;> simp [charge,flag,h]
  rw [h,V]
  refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_) ?_ ?_
  · obtain ⟨hs',he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hs',he,hn.ne'⟩
  · exact fun p hp => zero_le_one.trans (fac_bd (hs _ (mem_filter.mp hp).1)).1
  · exact fun p hp _ => (fac_bd (Nat.prime_of_mem_primeFactors hp)).1

lemma splitV (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, fac p ≤ (∏ p ∈ S.filter (fun p => 3 < p), fac p) * V 6 := by
  conv_lhs => rw [← prod_filter_mul_prod_filter_not S (fun p : ℕ => 3 < p) fac]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h =>
    zero_le_one.trans (fac_bd (hp p (mem_filter.mp h).1)).1)
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p h
    exact six (hp p (mem_filter.mp h).1) (mem_filter.mp h).2
  · exact fun p h => zero_le_one.trans (fac_bd (hp p (mem_filter.mp h).1)).1
  · exact fun p h _ => (fac_bd (Nat.prime_of_mem_primeFactors h)).1

lemma localMass (y a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Real.log ((y:ℝ)+1))^3 ≤
      (∏ p ∈ goodp y, (1-dens (pts a b) p)⁻¹) * V a * V b * V (a+b) * V 6 ^ 3 := by
  have h0 : Real.log ((y:ℝ)+1) ≤ (∏ p ∈ goodp y, fac p) * V 6 :=
    (harmonic_product y).trans (splitV _ fun _ h => Nat.prime_of_mem_primesLE h)
  have hp := fun p (h : p ∈ goodp y) => (prime_of_good h).1
  refine (pow_le_pow_left₀ (Real.log_nonneg (by simp)) h0 3).trans ?_
  rw [mul_pow, ← prod_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Vpos _).le _)
  have h1 := prod_le_prod₀ (s := goodp y)
    (fun p h => pow_nonneg (zero_le_one.trans (fac_bd (hp p h)).1) 3)
    (fun p h => primeCost (hp p h) (prime_of_good h).2 a b)
  simp only [prod_mul_distrib] at h1
  have hn : 0 ≤ ∏ p ∈ goodp y, (1-dens (pts a b) p)⁻¹ := by
    refine prod_nonneg fun p h => inv_nonneg.mpr (sub_nonneg.mpr ?_)
    exact (small (hp p h) (prime_of_good h).2 a b).2.1.le
  have plus (z : ℕ) : 0 ≤ ∏ p ∈ goodp y, charge p z :=
    prod_nonneg fun p h => pow_nonneg (zero_le_one.trans (fac_bd (hp p h)).1) _
  exact h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (account _ hp _ ha) hn)
    (account _ hp _ hb) (plus _) (mul_nonneg hn (Vpos _).le))
    (account _ hp _ (Nat.add_pos_left ha b)) (plus _)
    (mul_nonneg (mul_nonneg hn (Vpos _).le) (Vpos _).le))

lemma sieveBound {y a b U : ℕ} (hy : 2 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (T : Finset ℕ) (ht : ∀ q ∈ T, q < U ∧ ∀ p ∈ y.primesLE, ∀ z ∈ pts a b,
      ¬p ∣ ((q:ℤ)-z).natAbs) :
    (T.card:ℝ) * Real.log ((y:ℝ)+1)^3 ≤
    2*U*V a*V b*V (a+b)*V 6^3 + (y:ℝ)^120 * Real.log ((y:ℝ)+1)^3 := by
  let S := goodp y
  let P := ∏ p ∈ S, p
  let A := pts a b
  have hpr (p : ℕ) (h : p ∈ S) := (prime_of_good h).1
  have pf : P.primeFactors = S := Nat.primeFactors_prod hpr
  have sq : Squarefree P := by
    have he := Nat.squarefree_prod_primeFactors P
    rw [pf] at he
    exact he
  have sm (p : ℕ) (hp : p.Prime) (hd : p ∣ P) :=
    small hp (prime_of_good (show p ∈ S by
      rw [← pf]; exact Nat.mem_primeFactors.mpr ⟨hp,hd,sq.ne_zero⟩)).2 a b
  let s := imageSieve (range U) (poly A) P sq (dens A) (dens_mul A)
      (fun p h d => (sm p h d).1) (fun p h d => (sm p h d).2.1)
  have sv : s.prodPrimes.primeFactors = S := pf
  have smass : s.totalMass = U := by
    change ((range U).card:ℝ) = U
    rw [card_range]
  have st : (T.card:ℝ) ≤ s.siftedSum := by
    unfold s
    rw [imageSieve_siftedSum]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hu,h⟩ := ht q hq
    refine mem_filter.mpr ⟨mem_range.mpr hu,?_⟩
    by_contra hbad
    obtain ⟨p,hp,hpP,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hi : p ∈ S := pf ▸ Nat.mem_primeFactors.mpr ⟨hp,hpP,sq.ne_zero⟩
    rw [poly, Int.natAbs_prod] at hpq
    obtain ⟨z,hz,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpq
    exact h p (mem_filter.mp hi).1 z hz hd
  have hz : 1 ≤ y^20 := Nat.one_le_pow _ _ (by omega)
  have bound : s.siftedSum ≤ (U:ℝ)/normalizer s (y^20) + (y:ℝ)^120 := by
    have ex : (y:ℝ)^120 = ((y^20:ℕ):ℝ)^6 := by rw [Nat.cast_pow,← pow_mul]
    rw [← smass,ex]
    apply sieve_error s hz
    · intro j hj
      rw [BoundingSieve.rem,smass]
      unfold s
      rw [imageSieve_multSum]
      exact poly_rem A (Nat.pos_of_mem_divisors hj).ne' U
    intro j hj
    have he : 0 < dens A j := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hj)
    change (dens A j)⁻¹ ≤ _
    rw [dens_val,inv_div]
    have hx : 0 < Nat.card (roots A j) := by
      by_contra! ht'
      rw [dens_val,Nat.eq_zero_of_le_zero ht'] at he
      simp at he
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ _ from hx))
  have hmu : (∏ p ∈ S, (1-dens A p)⁻¹) ≤ 2*normalizer s (y^20) := by
    have he : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 5/(p:ℝ) := by
      rw [sv]
      exact fun p h => (small (hpr p h) (prime_of_good h).2 a b).2.2
    have hw := sieve_norm5 s hy (by rw [sv]; exact filter_subset _ _) he
    rw [sv] at hw
    exact hw
  have hn := normalizer_pos s hz
  have hv (x) := Vpos x
  have mass := localMass y a b ha hb
  have hj : Real.log ((y:ℝ)+1)^3 ≤ 2 * normalizer s (y^20) * V a * V b * V (a+b) * V 6^3 :=
    mass.trans (by
      have := hv a; have := hv b; have := hv (a+b); have := hv 6
      gcongr)
  apply (mul_le_mul_of_nonneg_right (st.trans bound)
    (pow_nonneg (Real.log_nonneg (by simp)) 3)).trans
  rw [add_mul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (U:ℝ)/normalizer s (y^20))).trans_eq ?_
  field_simp

def covers (T : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ T, p ∣ m

def inc (p : ℕ) := fac p ^ 2 - 1
def allN (N H : ℕ) := ∏ h ∈ Icc 1 H, (N+2*h)
def band (N H : ℕ) := (allN N H).primeFactors.filter (fun p => 3 < p)
def vol (S : Finset ℕ) := ∏ p ∈ S, inc p
lemma inc_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ inc p ∧ inc p ≤ extra50 p := by
  have h := (fac_bd hp).1
  exact ⟨sub_nonneg.mpr (one_le_pow₀ h),sub_le_sub (pow_le_pow_right₀ h (by decide : (2:ℕ) ≤ 50)) le_rfl⟩

lemma band_pos (N H : ℕ) : 0 < allN N H :=
  prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega

lemma primeBand {N H p : ℕ} (h : p ∈ band N H) : Nat.Prime p ∧ 3 < p :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma massMean (N H : ℕ) : ∏ p ∈ band N H, (1 + inc p / (p:ℝ)) ≤ M50 := by
  have hs : band N H ⊆ (allN N H).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (band_pos _ _)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1),(primeBand hp).1⟩
  refine le_trans ?_ (prime_M50 (allN N H))
  have h0 (p) (h : p ∈ band N H) : 0 ≤ 1 + inc p / (p:ℝ) := by
    have := (inc_bounds (primeBand h).1).1
    positivity
  refine (prod_le_prod₀ h0 (fun p hp => add_le_add_right (div_le_div_of_nonneg_right (inc_bounds (primeBand hp).1).2
      (Nat.cast_nonneg p)) 1)).trans ?_
  apply prod_le_prod_of_subset_of_one_le₀ hs
  · intro p hp
    have := extra50_ge (primeBand hp).1
    positivity
  intro p hp _
  have := extra50_ge (Nat.prime_of_mem_primesLE hp)
  exact le_add_of_nonneg_right (by positivity)

lemma errorProd (N H : ℕ) : ∏ p ∈ band N H, (1 + inc p) ≤ V (allN N H)^2 := by
  have hh : ∀ p, 1 + inc p = fac p ^ 2 := fun p => by unfold inc; ring
  simp_rw [hh]
  rw [prod_pow,V]
  apply pow_le_pow_left₀ (prod_nonneg fun p h => zero_le_one.trans (fac_bd (primeBand h).1).1)
  apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
  · exact fun p hp => zero_le_one.trans (fac_bd (primeBand hp).1).1
  exact fun p hp _ => (fac_bd (Nat.prime_of_mem_primeFactors hp)).1

lemma incidence (N H : ℕ) (T : Finset ℕ) (ht : T ∈ (band N H).powerset) :
    (∑ j ∈ Icc 1 H, if (covers T (N+2*j)) then vol T else 0) ≤
      (H:ℝ) * (∏ p ∈ T, inc p / p) + vol T := by
  let F := (Icc 1 H).filter fun j => covers T (N+2*j)
  have hp : ∀ p ∈ T, Nat.Prime p ∧ 3 < p :=
    fun p h => primeBand (mem_powerset.mp ht h)
  have ha (j : ℕ) (hj : j ∈ F) (p : ℕ) (hh : p ∈ T) :
      (p:ℤ) ∣ N + 1*(j:ℤ)*(2*(1:ℤ)) := by
    rw [show (N:ℤ)+1*(j:ℤ)*(2*(1:ℤ)) = ((N+2*j:ℕ):ℤ) by push_cast; ring]
    exact_mod_cast (mem_filter.mp hj).2 p hh
  have hv : 0 ≤ vol T := prod_nonneg fun p h => (inc_bounds (hp p h).1).1
  have hi := SiftU3.ap_card 1 H ⟨0,rfl⟩ 1 N (.inl rfl) T hp F
    (fun _ hj => (mem_Icc.mp (mem_filter.mp hj).1).2) ha
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_div_distrib,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right hi hv).trans_eq (by unfold vol; ring)

lemma coverMean (N H : ℕ) (j : ℕ) (hj : j ∈ Icc 1 H) :
    V (N+2*j)^2 ≤ (∑ T ∈ (band N H).powerset, if covers T (N+2*j) then vol T else 0) * V 6^2 := by
  let t := N+2*j
  let S := t.primeFactors.filter (fun p => 3 < p)
  have h0 : 0 < t := by have := (mem_Icc.mp hj).1;unfold t;omega
  have ht : t ∣ allN N H := dvd_prod_of_mem (fun j => N+2*j) hj
  have hs : S ⊆ band N H :=
    filter_subset_filter _ (Nat.primeFactors_mono ht (band_pos _ _).ne')
  have h := splitV t.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hq : (∏ p ∈ S, fac p)^2 = ∑ T ∈ S.powerset, vol T := by
    rw [← prod_pow]
    have hx : ∀ p, fac p ^ 2 = 1 + inc p := fun p => by unfold inc; ring
    simp_rw [hx]
    rw [prod_one_add]
    rfl
  change V t ^ 2 ≤ _
  refine (pow_le_pow_left₀ (Vpos t).le h 2).trans ?_
  rw [mul_pow,hq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hv (T) (hT : T ∈ (band N H).powerset) : 0 ≤ vol T :=
    prod_nonneg fun p hh => (inc_bounds (primeBand (mem_powerset.mp hT hh)).1).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
    (fun T hT _ => ite_nonneg (hv T hT) le_rfl))
  exact le_of_eq (sum_congr rfl fun T hT => (ite_eq_left (show covers T (N+2*j) from
    fun p hh => Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp hT hh)).1)).symm)

lemma average2 (N H : ℕ) :
    ∑ j ∈ Icc 1 H, V (N+2*j)^2 ≤ ((H:ℝ)*M50 + V (allN N H)^2) * V 6^2 := by
  refine (sum_le_sum (coverMean N H)).trans ?_
  rw [← sum_mul,sum_comm]
  refine mul_le_mul_of_nonneg_right ((sum_le_sum (incidence N H)).trans ?_) (sq_nonneg _)
  rw [sum_add_distrib, ← mul_sum]
  have hm := massMean N H
  have he := errorProd N H
  rw [prod_one_add] at hm he
  exact add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) he

lemma logSq (T : ℝ) (ht : 1 ≤ T) : (Real.log T)^2 ≤ 4*T := by
  have h : 0 < T := by linarith
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h)
  rw [Real.log_sqrt h.le] at hh
  have he : Real.log T ≤ 2 * Real.sqrt T := by linarith
  have := pow_le_pow_left₀ (Real.log_nonneg ht) he 2
  rwa [mul_pow,Real.sq_sqrt h.le,show (2:ℝ)^2 = 4 by norm_num] at this

def volume (n H : ℕ) : ℝ := H + (Real.log (Real.log n))^2

lemma uniform : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n H : ℕ, n₀ ≤ n → 1024 ≤ n →
    1 ≤ Real.log n → 1 ≤ H → 8*H ≤ n → ∀ u : ℕ, u ≤ n →
    ∑ j ∈ Icc 1 H, V (u+2*j)^2 ≤ C * volume n H := by
  obtain ⟨C,hC,N,hs⟩ := SiftGU.costBound
  have h6 := Vpos 6
  have hM := M50_pos
  refine ⟨(M50+16*C^2)*V 6^2,by positivity,N,?_⟩
  intro n H hn h1 hl hH hu u hx
  let X := n^(2*H)
  have hX : n ≤ X := Nat.le_self_pow (by omega) _
  have hi : allN u H ≤ X := by
    calc
      _ ≤ ∏ _j ∈ Icc 1 H, n^2 := by
        apply Finset.prod_le_prod
        intro j hj
        have hh := (mem_Icc.mp hj).2
        nlinarith
      _ = _ := by rw [prod_const,Nat.card_Icc,Nat.add_sub_cancel,← pow_mul]
  have hlog : 1 ≤ Real.log X :=
    hl.trans (Real.log_le_log (by positivity) (by exact_mod_cast hX))
  have hd : 0 < (allN u H:ℝ) := by exact_mod_cast band_pos u H
  have hk : V (allN u H) ≤ C * Real.log (Real.log X) :=
    hs X (hn.trans hX) _ (band_pos _ _) ((Real.log_le_log hd
      (by exact_mod_cast hi : (allN u H:ℝ) ≤ X)).trans
      (by simpa using pow_le_pow_right₀ hlog (show 1 ≤ 3 by decide)))
  have he : Real.log (Real.log X) = Real.log (2*(H:ℝ)) + Real.log (Real.log n) := by
    unfold X
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by linarith)]
  have hh : Real.log (Real.log X)^2 ≤ 16 * volume n H := by
    rw [he]
    have huH : 1 ≤ (H:ℝ) := by exact_mod_cast hH
    have hut := logSq (2*(H:ℝ)) (by linarith)
    unfold volume
    nlinarith [sq_nonneg (Real.log (2*H) - Real.log (Real.log n)),
      sq_nonneg (Real.log (Real.log n))]
  have hb := (pow_le_pow_left₀ (Vpos _).le hk 2)
  rw [mul_pow] at hb
  have he' := hb.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg C))
  refine (average2 u H).trans ?_
  rw [mul_right_comm _ (V 6^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht : (H:ℝ) ≤ volume n H := le_add_of_nonneg_right (sq_nonneg _)
  linarith only [he',mul_le_mul_of_nonneg_left ht hM.le]

lemma together : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n H : ℕ, n₀ ≤ n → 1024 ≤ n →
    1 ≤ Real.log n → 1 ≤ H → 8*H ≤ n →
    ∑ j ∈ Icc 1 H, V (2*j) * V (2*j+n) ≤ C * volume n H := by
  obtain ⟨C,hC,N,h⟩ := uniform
  refine ⟨C+C,by positivity,N,?_⟩
  intro n H hn h1 h2 h3 h4
  have hi := h n H hn h1 h2 h3 h4
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hi 0 (Nat.zero_le _)) (hi n le_rfl))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [zero_add,Nat.add_comm n]
  nlinarith [sq_nonneg (V (2*j)-V (2*j+n))]

lemma chooseSize : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ ∃ y : ℕ, 2 ≤ y ∧ y^3 ≤ n ∧
    Real.log n ≤ 240 * Real.log ((y:ℝ)+1) ∧
    (y:ℝ)^120 * Real.log ((y:ℝ)+1)^3 ≤ n := by
  filter_upwards [log_grows.eventually_ge_atTop 1, eventually_gt_atTop 1,
    log_grows.eventually_ge_atTop (240 * Real.log 2),
    ((Real.tendsto_exp_div_pow_atTop 6).comp log_grows).eventually_ge_atTop 1]
    with n hl hn hu h6
  let z := Real.log n / 240
  let y := ⌊Real.exp z⌋₊
  have hy : 2 ≤ y := Nat.le_floor (by
    push_cast
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    unfold z
    linarith only [hu])
  have hy' : (y:ℝ)^240 ≤ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos z).le) _).trans ?_
    rw [← Real.exp_nat_mul,show (240:ℕ) * z = Real.log n by unfold z; norm_num; ring,
      Real.exp_log (by positivity)]
  have hy3 : y^3 ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 240)).trans (by exact_mod_cast hy')
  have hl0 : 0 < Real.log n := by linarith
  change 1 ≤ Real.exp (Real.log n) / Real.log n ^ 6 at h6
  rw [Real.exp_log (by positivity),le_div_iff₀ (by positivity),one_mul] at h6
  refine ⟨hl,y,hy,hy3,?_,?_⟩
  · have he : z ≤ Real.log ((y:ℝ)+1) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    unfold z at he
    linarith only [he]
  have hy1 : y+1 ≤ n := by
    have h := Nat.pow_le_pow_right (show 0 < y by omega) (by decide : 2 ≤ 3)
    exact le_trans (show y+1 ≤ y^2 by nlinarith only [hy]) (h.trans hy3)
  have hd := Real.log_le_log (by positivity : 0 < (y:ℝ)+1)
    (show (y:ℝ)+1 ≤ n by exact_mod_cast hy1)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by simp)) hd 3)
    (by positivity : 0 ≤ (y:ℝ)^120)).trans ?_
  have he : ((y:ℝ)^120 * Real.log n ^ 3)^2 ≤ (n:ℝ)^2 := by
    rw [mul_pow,← pow_mul,← pow_mul,sq]
    exact mul_le_mul hy' h6 (by positivity) (by positivity)
  exact le_of_sq_le_sq he (by positivity)

def sigma (n : ℕ) := ∏ p ∈ (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n),
  ((p:ℝ)-1)/((p:ℝ)-2)

lemma compare (n : ℕ) (hn : 0 < n) : V n ≤ 2 * sigma n := by
  let S := (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n)
  have big (p) (h : p ∈ S) : 3 ≤ p := (mem_Icc.mp (mem_filter.mp h).1).1
  have h2 : 2 ∉ S := fun h => by have := big _ h; omega
  have he : V n ≤ ∏ p ∈ insert 2 S, fac p := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
      by_cases h' : p = 2
      · exact mem_insert.mpr (Or.inl h')
      have := h.two_le
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_of_dvd hn d⟩,h,d⟩)
    · exact fun p h => zero_le_one.trans (fac_bd (Nat.prime_of_mem_primeFactors h)).1
    intro p h _
    refine (fac_bd ?_).1
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_two
    exact (mem_filter.mp h).2.1
  rw [prod_insert h2,show fac 2 = 2 by norm_num [fac]] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold sigma
  apply prod_le_prod₀ (s := S) (fun p h => zero_le_one.trans (fac_bd (mem_filter.mp h).2.1).1)
  intro p hp
  have hh : 3 ≤ (p:ℝ) := by exact_mod_cast big p hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2' : 0 < (p:ℝ)-2 := by linarith
  unfold fac
  rw [← one_div (p:ℝ),one_sub_div h0.ne',inv_div]
  field_simp
  nlinarith

def cost := 240^3 * (2 * V 6^3 + 1)

lemma perStep {n h y : ℕ} (hn : 1024 ≤ n) (hh : 1 ≤ h) (h8 : 8*h ≤ n)
    (hl : 1 ≤ Real.log n) (hy : 2 ≤ y) (hy3 : y^3 ≤ n)
    (hw : Real.log n ≤ 240 * Real.log ((y:ℝ)+1))
    (he : (y:ℝ)^120 * Real.log ((y:ℝ)+1)^3 ≤ n) (S : Finset ℕ)
    (hs : ∀ x ∈ S, 2*x < n ∧ (n-x).Prime ∧ n < x.minFac^3 ∧ n < (x+2*h).minFac^3) :
    (S.card:ℝ) * Real.log n ^ 3 ≤ cost * V n * n * (V (2*h) * V (2*h+n)) := by
  let T := S.image (fun x => x+2*h)
  have hv : T.card = S.card :=
    card_image_of_injective (f := fun x : ℕ => x+2*h) S (fun x z heq => by dsimp at heq; omega)
  have hu := sieveBound (U := n) (a := 2*h) (b := n) hy (by omega) (by omega) T (by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨hi,hp,hf,hsf⟩ := hs x hx
    refine ⟨by omega,?_⟩
    intro p hpy z hz hd
    obtain ⟨hlp,pp⟩ := Nat.mem_primesLE.mp hpy
    have h3 := (Nat.pow_le_pow_left hlp 3).trans hy3
    have hsmall (a : ℕ) (ha : n < a.minFac^3) (hd' : p ∣ a) : False :=
      ha.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pp.two_le hd') 3).trans h3)
    simp only [pts,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · apply hsmall _ hsf
      rwa [show ((↑(x+2*h:ℕ):ℤ) - ↑(0:ℕ)).natAbs = x+2*h by omega] at hd
    · apply hsmall _ hf
      rwa [show ((↑(x+2*h:ℕ):ℤ) - ↑(2*h:ℕ)).natAbs = x by omega] at hd
    rw [show ((↑(x+2*h:ℕ):ℤ) - ↑(2*h+n:ℕ)).natAbs = n-x by omega] at hd
    have hj := (Nat.prime_dvd_prime_iff_eq pp hp).mp hd
    have h2 := (Nat.pow_le_pow_right pp.pos (by decide : 2 ≤ 3)).trans h3
    have hp4 : 4 ≤ p := by omega
    have : 2*p ≤ p^2 := by nlinarith only [hp4]
    omega)
  rw [hv] at hu
  have hp : 1 ≤ V n * (V (2*h) * V (2*h+n)) :=
    one_le_mul_of_one_le_of_one_le (Vge _) (one_le_mul_of_one_le_of_one_le (Vge _) (Vge _))
  have hb := he.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hp)
  have h1 : 0 ≤ Real.log n := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hw 3) (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl hb))
    (by positivity : (0:ℝ) ≤ 240^3)).trans_eq ?_
  unfold cost
  ring

end Trio
end
open Trio
set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Da10 : (open scoped Classical in
let R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
 N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3
let d := fun N H x : ℕ => ((Finset.Icc 1 H).filter fun h =>
 let M := N+2*h
 let y := x+2*h
 M ≤ 4*y ∧ 2*y < M ∧ ¬y.Prime ∧ M < y.minFac^3 ∧ y.minFac^5 ≤ M^2).card
∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → 1024 ≤ N → Even N →
let σ := ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∀ H : ℕ, 1 ≤ H → 8*H ≤ N →
 (∑ x ∈ R N, (d N H x:ℝ)) ≤ C*σ*N*((H:ℝ)+(Real.log (Real.log N))^2)/(Real.log N)^3) := by
  intro R d
  obtain ⟨C,hC,k,hk⟩ := together
  have hk' : 0 < cost := by
    have := Vpos 6
    unfold cost
    positivity
  refine ⟨2*cost*C,by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop k, chooseSize] with n hn hsize
  obtain ⟨hl,y,hy,h3,hw,he⟩ := hsize
  intro h1 _ σ H hH h8
  have h0 : 0 < Real.log n := by linarith
  have hv := Vpos n
  have hb := hk n H hn h1 hl hH h8
  apply (le_div_iff₀ (by positivity)).mpr
  have hs : V n ≤ 2*σ := Trio.compare n (by omega)
  simp only [d,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm,sum_mul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ cost * V n * n)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [sum_boole]
    obtain ⟨hj1,hjH⟩ := mem_Icc.mp hj
    apply perStep h1 hj1 (by omega) hl hy h3 hw he
    intro x hx
    obtain ⟨hx,hxj⟩ := mem_filter.mp hx
    obtain ⟨_,_,hi,hp,hf⟩ := mem_filter.mp hx
    exact ⟨hi,hp,hf,(Nat.le_add_right n _).trans_lt hxj.2.2.2.1⟩
  have ht : 0 ≤ volume n H := by unfold volume; positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hk'.le) (Nat.cast_nonneg _))
    (mul_nonneg hC.le ht)).trans_eq ?_
  unfold volume
  ring
