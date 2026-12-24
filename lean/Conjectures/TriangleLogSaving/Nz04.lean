import Mathlib
import Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve

/-!
A moving prime-factor band, via a sieve on affine progressions.

We use the Selberg normalizer, finite discrepancy and cutoff estimates from
Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve. They build on
Conjectures.Goldbach.CentralSieveUpper and OpenAI's Problem337 development.
The key change of variables here is local at every sieve modulus. The affine
progression need not be an interval in the original variable.
-/

noncomputable section
namespace MovingFactor
open Finset Filter Real
open FixedEvenIntervalSieve.OAI.Problem337
open FixedEvenIntervalSieve.CentralSelberg

def pair (n r p k : ℕ) := (r + p * k) * (n - (r + p * k))

/-- Translating and dilating the root predicate preserves its complete count. -/
theorem affine_roots (n r p d : ℕ) [NeZero d] (hp : p.Coprime d) :
    (univ.filter fun x : ZMod d =>
      ((r : ZMod d) + p * x) * ((n : ZMod d) - (r + p * x)) = 0).card =
    goldbachSieveRootCount n d := by
  let e := (ZMod.unitOfCoprime p hp).mulLeft.trans (Equiv.addLeft (r : ZMod d))
  have he (x : ZMod d) : e x = r + p * x := by
    change (r : ZMod d) + ↑(ZMod.unitOfCoprime p hp) * x = _
    rw [ZMod.coe_unitOfCoprime]
  rw [goldbachSieveRootCount_eq_filter_card, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun x => by rw [he])

/-- On an interval the error is at most the number of roots, uniformly in
offset and step. The condition on the step is only local to the modulus. -/
theorem discrepancy (n r p a H d : ℕ) [NeZero d] (hp : p.Coprime d)
    (fit : ∀ k ∈ Ico a (a+H), r + p*k ≤ n) :
    |(((Ico a (a+H)).filter fun k => d ∣ pair n r p k).card : ℝ) -
      goldbachSieveDensity n d * H| ≤ goldbachSieveRootCount n d := by
  let Q := fun x : ZMod d => ((r : ZMod d) + p*x) * (n - (r + p*x)) = 0
  have equ : (Ico a (a+H)).filter (fun k => d ∣ pair n r p k) =
      (Ico a (a+H)).filter (fun k : ℕ => Q k) := by
    refine filter_congr fun k hk => ?_
    simpa only [Nat.cast_add, Nat.cast_mul, Q, pair] using
      goldbach_polynomial_dvd_iff_zmod n d (r + p*k) (fit k hk)
  have h := zmod_predicate_Ico_discrepancy d Q a H
  have root : (univ.filter Q).card = goldbachSieveRootCount n d := affine_roots n r p d hp
  rw [root] at h
  rw [equ, goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_comm _ (H : ℝ)]
  exact h

def sift (n r p a H P : ℕ) :=
  (Ico a (a + H)).filter fun k => P.Coprime (pair n r p k)

theorem finite_sieve (n r p a H P z : ℕ) (hn : 2 ∣ n) (hp : p.Coprime P)
    (hP : Squarefree P) (hz : 1 ≤ z)
    (fit : ∀ k ∈ Ico a (a+H), r + p*k ≤ n) :
    ((sift n r p a H P).card : ℝ) ≤ H / GoldbachSelberg.denominator n P z +
      (z : ℝ)^2 * (1 + log z)^4 := by
  let S := PrimePairSieve.imageSieve (Ico a (a+H)) (pair n r p) P hP
    (goldbachSieveDensity n) (goldbachSieveDensity_isMultiplicative n)
    (fun q hq _ => goldbachSieveDensity_prime_pos n q hq)
    (fun q hq _ => goldbachSieveDensity_prime_lt_one n q hq (fun _ => hn))
  have rem {d : ℕ} (hd : d ∣ P) : |S.rem d| ≤ goldbachSieveRootCount n d := by
    let : NeZero d := ⟨(hP.squarefree_of_dvd hd).ne_zero⟩
    dsimp only [S]
    rw [PrimePairSieve.imageSieve_rem, Nat.card_Ico, Nat.add_sub_cancel_left]
    exact discrepancy n r p a H d (hp.of_dvd_right hd) fit
  have bound {b c : ℕ} (hb : b ∣ P) (hc : c ∣ P) :
      |S.rem (b.lcm c)| ≤ (2:ℝ)^b.primeFactors.card * (2:ℝ)^c.primeFactors.card := by
    have h := Nat.lcm_dvd hb hc
    let : NeZero b := ⟨(hP.squarefree_of_dvd hb).ne_zero⟩
    let : NeZero c := ⟨(hP.squarefree_of_dvd hc).ne_zero⟩
    let : NeZero (b.lcm c) := ⟨(hP.squarefree_of_dvd h).ne_zero⟩
    apply (rem h).trans
    exact_mod_cast (goldbachSieveRootCount_lcm_le n b c).trans
      (Nat.mul_le_mul (goldbachSieveRootCount_le_two_pow n b (hP.squarefree_of_dvd hb))
        (goldbachSieveRootCount_le_two_pow n c (hP.squarefree_of_dvd hc)))
  have hs := SelbergOptimal.siftedSum_le_log_error S hz fun _ hb _ hc =>
    bound (Nat.dvd_of_mem_divisors hb) (Nat.dvd_of_mem_divisors hc)
  have card : S.siftedSum = ((sift n r p a H P).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have massS : S.totalMass = (H : ℝ) := by
    change ((Ico a (a+H)).card : ℝ) = _
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have normS : SelbergOptimal.normalizer S z = GoldbachSelberg.denominator n P z :=
    GoldbachSelberg.normalizer_eq_denominator n P z hn hP
  rwa [card, massS, normS] at hs

theorem small_scale (H y : ℕ) (hy : 2 ≤ y) (hl : 1 ≤ log H)
    (he : (((y^8:ℕ):ℝ)^2 * (1 + log (y^8:ℕ))^4 + 2*y) * (log H)^2 ≤ 18*H) :
    y^3 ≤ H := by
  have hz : 1 ≤ ((y^8:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow 8 y (by omega)
  have hl₁ : 1 ≤ 1 + log (y^8:ℕ) := le_add_of_nonneg_right (log_nonneg hz)
  have hu : (((y^8:ℕ):ℝ)^2) ≤ 18*H := by
    refine le_trans ?_ he
    exact le_trans (le_trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hl₁))
      (le_add_of_nonneg_right (by positivity))) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hx : (18:ℝ) * (y:ℝ)^3 ≤ 18 * H := by
    push_cast at hu
    rw [← pow_mul] at hu
    have hi : (18:ℝ) ≤ (y:ℝ)^13 := le_trans (b := (2:ℝ)^13) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy) _)
    exact le_trans (mul_le_mul_of_nonneg_right hi (by positivity)) (by rw [← pow_add]; exact hu)
  exact_mod_cast le_of_mul_le_mul_left hx (by norm_num : (0:ℝ)<18)

/-- At each large interval length a single sieve level works uniformly
for every even target and every affine progression with step coprime to it. -/
theorem uniform :
    ∀ᶠ H : ℕ in atTop, ∃ y : ℕ, 2 ≤ y ∧ y^3 ≤ H ∧
    ∀ n r p a : ℕ, 0 < n → 2 ∣ n → p.Coprime (primorial y) →
      (∀ k ∈ Ico a (a+H), r + p*k ≤ n) →
      ((sift n r p a H (primorial y)).card : ℝ) * (log H)^2 ≤
        2066 * ((n:ℝ)/n.totient) * H := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [scales,hl] with H hH hL
  change 1 ≤ log H at hL
  obtain ⟨y,hy,hlog,herr⟩ := hH
  refine ⟨y,hy,small_scale H y hy hL herr, fun n r p a hn hn2 hp hfit => ?_⟩
  have hz : 1 ≤ y^8 := Nat.one_le_pow 8 y (by omega)
  have hs := finite_sieve n r p a H _ _ hn2 hp (squarefree_primorial y) hz hfit
  let D := GoldbachSelberg.denominator n (primorial y) (y^8)
  let R := (n:ℝ)/n.totient
  have hr : 1 ≤ R := one_le_totientRatio n hn
  have hd : 0 < D := GoldbachSelberg.denominator_pos n _ hn2 (squarefree_primorial y) hz
  have hkey : (log H)^2 ≤ 2048 * R * D := by
    have hmass := (euler_mass_totient n y hn2 hn).trans
      (mul_le_mul_of_nonneg_left (retained n y hn2 hy) (zero_le_one.trans hr))
    calc
      _ ≤ (32 * log ((y:ℝ)+1))^2 := pow_le_pow_left₀ (by linarith) hlog 2
      _ = 1024 * log ((y:ℝ)+1)^2 := by ring
      _ ≤ 1024 * (R * (2 * D)) := mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ = _ := by ring
  have hmain : ((H:ℝ) / D) * (log H)^2 ≤ 2048 * R * H :=
    calc
      _ ≤ H / D * (2048 * R * D) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by field_simp
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg (log H))).trans ?_
  rw [add_mul]
  change (H:ℝ) / D * _ + _ ≤ 2066 * R * H
  linarith only [hmain, herr, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) H),
    show 0 ≤ 2 * (y:ℝ) * (log H)^2 by positivity]

open scoped Classical

def singularFactor (n : ℕ) :=
  ∏ p ∈ (Icc 3 n).filter (fun p => Nat.Prime p ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)

theorem totient_le (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) :
    (n:ℝ) / n.totient ≤ 2 * singularFactor n := by
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hn.ne'⟩
  have eq : n.primeFactors.erase 2 = (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n) := by
    ext p
    rw [mem_erase, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hne,hp⟩
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have := prime.two_le
      exact ⟨⟨by omega, Nat.le_of_mem_primeFactors hp⟩,prime,dvd⟩
    · rintro ⟨⟨h3,_⟩,prime,dvd⟩
      exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨prime,dvd,hn.ne'⟩⟩
  rw [totientRatio_eq_prod n hn, ← prod_erase_mul _ localFactor ht, eq,
    show localFactor 2 = 2 by norm_num [localFactor], mul_comm]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by norm_num)
  · intro p hp
    exact zero_le_one.trans (one_le_localFactor p (mem_filter.mp hp).2.1)
  intro p hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  have pos : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  have h2 : 0 < (p:ℝ) - 2 := by linarith
  have leq : localFactor p = (p:ℝ)/(p-1) := by
    unfold localFactor
    rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp, inv_div]
  rw [leq]
  exact (div_le_div_iff₀ h1 h2).mpr (by nlinarith)

def main (n : ℕ) := (n:ℝ)/(log n)^2 * singularFactor n

def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x

def candidates (n : ℕ) :=
  (((range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n).filter Nat.Prime).filter
    fun q => rough n (n-q)

def fiber (n p : ℕ) := (candidates n).filter fun q => p ∣ n-q

lemma fiber_le (n p y : ℕ) (hy : 2 ≤ y) (hyn : y^3 ≤ n) :
    (fiber n p).card ≤ (sift n 0 p 1 (n/p) (primorial y)).card := by
  let k := fun q : ℕ => (n-q)/p
  have data (q : ℕ) (hq : q ∈ fiber n p) :
      q < n ∧ n < 2*q ∧ q.Prime ∧ rough n (n-q) ∧ p*k q = n-q := by
    obtain ⟨hq,hp⟩ := mem_filter.mp hq
    obtain ⟨hq,hr⟩ := mem_filter.mp hq
    obtain ⟨hq,prime⟩ := mem_filter.mp hq
    exact ⟨mem_range.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2.1,
      prime,hr,Nat.mul_div_cancel' hp⟩
  refine card_le_card_of_injOn k ?_ ?_
  · intro q hq
    obtain ⟨hlt,hwin,prime,hr,hk⟩ := data q hq
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩
    · by_contra! h
      rw [show k q = 0 by omega,mul_zero] at hk
      omega
    · have : k q ≤ n/p := Nat.div_le_div_right (Nat.sub_le _ _)
      omega
    have h2 : 2*y ≤ y^3 := by nlinarith [Nat.mul_le_mul_right y (show 2 ≤ y^2 by nlinarith)]
    have hc : (primorial y).Coprime q :=
      (prime.coprime_iff_not_dvd.mpr (by rw [prime.dvd_primorial_iff]; omega)).symm
    have hnq : (primorial y).Coprime (n-q) := by
      unfold primorial
      refine Nat.coprime_prod_left_iff.mpr ?_
      intro r h
      obtain ⟨hr',hp⟩ := Nat.mem_primesLE.mp h
      exact hp.coprime_iff_not_dvd.mpr (hr r (mem_Icc.mpr ⟨hp.two_le, by omega⟩)
        hp ((Nat.pow_le_pow_left hr' 3).trans hyn))
    rw [pair, zero_add, hk, Nat.sub_sub_self hlt.le]
    exact hnq.mul_right hc
  intro x hx y hy h
  have hx' := data x hx
  have hy' := data y hy
  have := congrArg (p * ·) h
  omega

lemma log_quotient (n p : ℕ) (hp : p.Prime) (h : p^2 ≤ n) :
    log n ≤ 3 * log (n/p : ℕ) := by
  let M := n / p
  have hpM : p ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [sq] using h)
  have h2 : 2 ≤ M := hp.two_le.trans hpM
  have bound : n ≤ M^3 :=
    calc
      n ≤ p * (M+1) := (Nat.lt_mul_div_succ n hp.pos).le
      _ ≤ M * M^2 := Nat.mul_le_mul hpM (by nlinarith)
      _ = _ := by ring
  have hn : 0 < n := lt_of_lt_of_le (pow_pos hp.pos 2) h
  have key := log_le_log (by exact_mod_cast hn : (0:ℝ)<n)
    (show (n:ℝ) ≤ (M:ℝ)^3 by exact_mod_cast bound)
  rw [log_pow] at key
  norm_num at key
  exact key

theorem fiber_bound :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ p : ℕ, p.Prime → n < p^3 → p^2 ≤ n →
      ((fiber n p).card : ℝ) ≤ 37188 * main n * (1 / (p:ℝ)) := by
  obtain ⟨H₀,hH⟩ := eventually_atTop.1 uniform
  filter_upwards [eventually_ge_atTop (H₀^3)] with n hn he p hp hp3 hp2
  let M := n/p
  have h0 : H₀ ≤ p := le_of_not_gt fun h => hp3.not_ge ((Nat.pow_le_pow_left h.le 3).trans hn)
  have hpM : p ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [sq] using hp2)
  have hmn : M ≤ n := Nat.div_le_self _ _
  have hn1 : 1 < n := hp.one_lt.trans_le (hpM.trans hmn)
  have hn0 : 0 < n := by omega
  have even : 2 ∣ n := even_iff_two_dvd.mp he
  have hl : 0 < log n := log_pos (by exact_mod_cast hn1)
  have hr := one_le_totientRatio n hn0
  have ratio := totient_le n hn0 even
  have hs : 0 ≤ singularFactor n := by linarith
  obtain ⟨y,hy,hyM,hsift⟩ := hH M (h0.trans hpM)
  have hyn := hyM.trans hmn
  have cop : p.Coprime (primorial y) :=
    hp.coprime_iff_not_dvd.mpr (by
      rw [hp.dvd_primorial_iff]
      exact fun h => hp3.not_ge ((Nat.pow_le_pow_left h 3).trans hyn))
  have fit (k : ℕ) (hk : k ∈ Ico 1 (1+M)) : 0 + p*k ≤ n := by
    have hm := (mem_Ico.mp hk).2
    rw [zero_add, mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp (show k ≤ M by omega)
  have size : ((fiber n p).card : ℝ) * (log M)^2 ≤ 2066 * ((n:ℝ)/n.totient) * M :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber_le n p y hy hyn)) (sq_nonneg _)).trans
      (hsift n 0 p 1 hn0 even cop fit)
  have logSq : (log n)^2 ≤ 9 * (log M)^2 := by
    convert pow_le_pow_left₀ hl.le (log_quotient n p hp hp2) 2 using 1
    unfold M
    ring
  have hM : (M:ℝ) ≤ (n:ℝ)/p := Nat.cast_div_le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  calc
    _ ≤ ((fiber n p).card : ℝ) * (9 * (log M)^2) := by gcongr
    _ = 9 * (((fiber n p).card : ℝ) * (log M)^2) := by ring
    _ ≤ 9 * (2066 * ((n:ℝ)/n.totient) * M) := by gcongr
    _ ≤ 9 * (2066 * (2 * singularFactor n) * ((n:ℝ)/p)) := by gcongr
    _ = 37188 * main n * (1 / (p:ℝ)) * (log n)^2 := by
      unfold main
      have : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp
      ring

def cheb : ℝ := 3 * log 4 * exp 1
theorem cheb_pos : 0 < cheb := by
  unfold cheb
  positivity

theorem prime_strip (P : Finset ℕ) {L : ℝ} (hL : 0 < L) (u : ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ L ≤ 3 * log p ∧ u ≤ log p ∧ log p ≤ u + 1) :
    ∑ p ∈ P, 1 / (p:ℝ) ≤ cheb / L := by
  have sub : P ⊆ Nat.primesLE ⌊exp (u+1)⌋₊ := by
    intro p hp
    obtain ⟨prime,_,_,hu⟩ := hP p hp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_le_iff_le_exp hp').mp hu),prime⟩
  have total : (∑ p ∈ P, log p) ≤ log 4 * exp (u+1) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (exp_pos _).le)
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
      log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
  apply (le_div_iff₀ hL).mpr
  apply le_of_mul_le_mul_right _ (exp_pos u)
  rw [sum_mul, sum_mul]
  calc
    _ ≤ ∑ p ∈ P, 3 * log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨prime,hl,hu,_⟩ := hP p hp
      have hp' : 0 < (p:ℝ) := by exact_mod_cast prime.pos
      calc
        _ ≤ 1 / (p:ℝ) * L * p :=
          mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hp').mp hu) (by positivity)
        _ = L := by field_simp
        _ ≤ _ := hl
    _ = 3 * ∑ p ∈ P, log p := (mul_sum ..).symm
    _ ≤ 3 * (log 4 * exp (u+1)) := by gcongr
    _ = _ := by rw [exp_add]; unfold cheb; ring

/-- Only the elementary upper Chebyshev estimate is needed, even at the
shortest widths. -/
theorem prime_band (P : Finset ℕ) {L a b : ℝ} (hL : 0 < L)
    (ha : 1/3 ≤ a) (hab : a ≤ b)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a*L < log p ∧ log p ≤ b*L) :
    ∑ p ∈ P, 1 / (p:ℝ) ≤ cheb * (b-a + 1/L) := by
  let N := ⌊(b-a)*L⌋₊
  let g := fun p : ℕ => ⌊log p - a*L⌋₊
  have map (p) (hp : p ∈ P) : g p ∈ range (N+1) := by
    have h := (hP p hp).2.2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith)))
  rw [← sum_fiberwise_of_maps_to map]
  calc
    _ ≤ ∑ _j ∈ range (N+1), cheb / L := by
      refine sum_le_sum fun j _ => prime_strip _ hL (a*L+j) ?_
      intro p hp
      obtain ⟨hs,rfl⟩ := mem_filter.mp hp
      obtain ⟨prime,low,_⟩ := hP p hs
      refine ⟨prime,by nlinarith,?_,?_⟩
      · unfold g
        linarith [Nat.floor_le (sub_pos.mpr low).le]
      unfold g
      linarith [Nat.lt_floor_add_one (log p - a*L)]
    _ = ((N:ℝ)+1) * (cheb/L) := by simp
    _ ≤ ((b-a)*L+1) * (cheb/L) := by
      have bd : (N : ℝ) ≤ (b-a)*L := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hL.le)
      exact mul_le_mul_of_nonneg_right (by gcongr) (div_nonneg cheb_pos.le hL.le)
    _ = _ := by field_simp

def hits (n : ℕ) (s : ℝ) :=
  (candidates n).filter fun q => ∃ p ∈ Icc 2 n,
    Nat.Prime p ∧ n < p^3 ∧ log p ≤ s * log n ∧ p ∣ n-q

def band (n : ℕ) (a b : ℝ) :=
  (Icc 2 n).filter fun p => Nat.Prime p ∧ n < p^3 ∧ a * log n < log p ∧ log p ≤ b * log n

lemma diff_le (n : ℕ) (a b : ℝ) :
    ((hits n b).card : ℝ) - (hits n a).card ≤
      ∑ p ∈ band n a b, ((fiber n p).card : ℝ) := by
  have sub : hits n b \ hits n a ⊆ (band n a b).biUnion (fiber n) := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    obtain ⟨hc,p,hp,prime,large,upper,dvd⟩ := mem_filter.mp h
    have lower : a * log n < log p :=
      lt_of_not_ge fun e => h' (mem_filter.mpr ⟨hc,p,hp,prime,large,e,dvd⟩)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,prime,large,lower,upper⟩,mem_filter.mpr ⟨hc,dvd⟩⟩
  have count := (card_le_card sub).trans card_biUnion_le
  have hle : (hits n b).card ≤ (∑ p ∈ band n a b, (fiber n p).card) + (hits n a).card := by
    rw [← card_sdiff_add_card_inter (hits n b) (hits n a)]
    exact Nat.add_le_add count (card_le_card inter_subset_right)
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hle)

theorem estimate :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b : ℝ, 1/3 ≤ a → a ≤ b → b ≤ 1/2 →
      ((hits n b).card : ℝ) - (hits n a).card ≤
        (37188 * cheb) * main n * (b-a + 1/log n) := by
  filter_upwards [fiber_bound,eventually_gt_atTop 1] with n hf hn he a b ha hab hb
  have hn0 : 0 < n := by omega
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have hmp : 0 ≤ main n := by
    have h := one_le_totientRatio n hn0
    have k := totient_le n hn0 (even_iff_two_dvd.mp he)
    have : 0 ≤ singularFactor n := by linarith
    unfold main
    positivity
  have weight := prime_band (band n a b) hl ha hab (fun p hp => by
    obtain ⟨_,h,_,lo,up⟩ := mem_filter.mp hp
    exact ⟨h,lo,up⟩)
  refine (diff_le n a b).trans ?_
  calc
    _ ≤ ∑ p ∈ band n a b, 37188 * main n * (1 / (p:ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,prime,hp3,_,hlog⟩ := mem_filter.mp hp
      refine hf he p prime hp3 ?_
      have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
      have hlog₂ : log ((p:ℝ)^2) ≤ log n := by
        rw [log_pow]
        norm_num
        nlinarith
      exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hlog₂
    _ = 37188 * main n * ∑ p ∈ band n a b, 1/(p:ℝ) := (mul_sum ..).symm
    _ ≤ 37188 * main n * (cheb * (b-a + 1/log n)) := by gcongr
    _ = _ := by ring

end MovingFactor
end

theorem Conjectures.TriangleLogSaving.Nz04 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let primes := fun n => (win n).filter Nat.Prime
let main := fun n : ℕ => scale n *
 (∏ p ∈ (Finset.Icc 3 n).filter (fun p => Nat.Prime p ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2))
let hits := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
   Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card:ℝ)
∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ a b : ℝ,
  1/3 ≤ a → a ≤ b → b ≤ 1/2 →
  hits n (primes n) b - hits n (primes n) a ≤ C * main n * (b-a + 1/Real.log n)) := by
  classical
  intro win rough scale keep primes main hits
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1 MovingFactor.estimate
  refine ⟨37188 * MovingFactor.cheb, mul_pos (by norm_num) MovingFactor.cheb_pos,
    N, fun n hn he a b ha hab hb => ?_⟩
  have hit_eq (s : ℝ) : hits n (primes n) s = ((MovingFactor.hits n s).card : ℝ) := by
    unfold hits MovingFactor.hits
    congr 2
    ext q
    simp only [keep, primes, win, MovingFactor.candidates, Finset.mem_filter]
    rfl
  rw [hit_eq, hit_eq]
  exact h n hn he a b ha hab hb
