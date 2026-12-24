import Mathlib
import Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY.Sieves
import Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY.Sparse

/-
Shifted sieve estimates adapted from CGandGameEngineLearner/goldbach-proofs,
lean/Conjectures/Goldbach/Iwaniec1972PrimesSumTwoSquaresPlusOne.
The Selberg estimates there credit OpenAI, openai/math,
revision 3344da59991ed94f9ba711217b29c1d760badfa6.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The shifts, congruences and estimates have been changed for this problem.
-/

section
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Pairs.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/

open Finset Filter Real
namespace SmallY.Shift
open IwaniecShift.Selberg.CentralSelberg
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SplitCofactors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/

theorem singular_mul {m n : ℕ} (h : m.Coprime n) :
    singular (m*n) = singular m * singular n := by
  rw [singular,singular,singular,h.primeFactors_mul,filter_union,prod_union]
  apply Finset.disjoint_filter_filter
  exact h.disjoint_primeFactors
noncomputable def pairCountSum (b N z : ℕ) : ℝ :=
  ∑ kq ∈ (Icc 1 (N/2)).product (Icc z N), ((affinePairs b N z kq.1 kq.2).card : ℝ)


variable (cutoff : ℝ → ℕ → ℕ)
private lemma singular_slope {k q : ℕ} (hk : 0 < k)
    (hgood : ∀ p ∈ k.primeFactors, p % 4 = 1) (hp : q.Prime) (hq : q % 4 = 3) :
    singular (2*(k*q)) ≤ 2 * singular k := by
  have hk2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have h := hgood 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hk.ne'⟩); omega
  have hq2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hkq : q.Coprime k := hp.coprime_iff_not_dvd.mpr fun hd => by
    have h := hgood q (Nat.mem_primeFactors.mpr ⟨hp,hd,hk.ne'⟩); omega
  have h3 : 2<q := by omega
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast h3
  rw [singular_mul (hk2.mul_right hq2),singular_mul hkq.symm]
  have htwo : singular 2 = 1 := by
    rw [singular,Nat.prime_two.primeFactors,show ({2}:Finset ℕ).filter (fun p => 2<p) = ∅ by decide,prod_empty]
  have hprime : singular q ≤ 2 := by
    rw [singular,hp.primeFactors,filter_eq_self.mpr (fun x hx => (mem_singleton.mp hx) ▸ h3),prod_singleton]
    have h1 : 1/((q:ℝ)-2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  rw [htwo,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hprime (zero_le_one.trans (singular_one_le _))

private lemma pair_indices (hcut : ∀ ε N, cutoff ε N = ⌈(N : ℝ)^(1/2-ε)⌉₊) {b : ℕ} {ε : ℝ} {N k q : ℕ} (hN : 1 < (N:ℝ)) (hk : 0 < k)
    (hzq : cutoff ε N ≤ q) {r : ℕ} (hr : r ∈ affinePairs b N (cutoff ε N) k q) :
    k ≤ ⌊(N:ℝ)^(2*ε)⌋₊ ∧ (∀ p ∈ k.primeFactors, p % 4 = 1) ∧
      q ∈ (Icc (cutoff ε N) ⌊Real.sqrt N⌋₊).filter (fun p => p.Prime ∧ p % 4 = 3) := by
  obtain ⟨hI,hkz,hgood,hp,h3,_⟩ := mem_filter.mp hr
  obtain ⟨hqr,hrY⟩ := mem_Icc.mp hI
  have hn : (0:ℝ)<N := by linarith
  let x := (N:ℝ)^(1/2-ε)
  have hx : 0<x := Real.rpow_pos_of_pos hn _
  have hprod : x^2 * (N:ℝ)^(2*ε) = N := by
    rw [show x^2 = (N:ℝ)^((1/2-ε)*2) from (Real.rpow_mul_natCast hn.le _ _).symm,
      ← Real.rpow_add hn,show (1/2-ε)*2+2*ε=1 by ring,Real.rpow_one]
  have hkN : (k:ℝ)*x^2 ≤ N := calc
    _ ≤ (k:ℝ)*(cutoff ε N:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (by rw [hcut]; exact Nat.le_ceil _) _) (by positivity)
    _ ≤ _ := by exact_mod_cast hkz.trans (Nat.div_le_self N 2)
  have hkX : k ≤ ⌊(N:ℝ)^(2*ε)⌋₊ := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hn.le _)).mpr
    apply le_of_mul_le_mul_right (a := x^2) _ (by positivity)
    rw [mul_comm ((N:ℝ)^(2*ε)),hprod]; exact hkN
  have hbound := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) hk) hp.pos)).mp hrY
  have hqq : q^2 ≤ N := calc
    _ ≤ r*q := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ r*(2*k*q) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ N := hbound
  exact ⟨hkX,hgood,mem_filter.mpr ⟨mem_Icc.mpr ⟨hzq,(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
    ((Real.le_sqrt (by positivity) hn.le).mpr (by exact_mod_cast hqq))⟩,hp,h3⟩⟩

/-- Uniform exceptional-pair estimate at the half-dimensional cutoff. -/
theorem pair_bound
    (hcut : ∀ ε N, cutoff ε N = ⌈(N : ℝ)^(1/2-ε)⌉₊)
    (split_cofactor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ k ∈ (Icc 1 X).filter (fun k => ∀ p ∈ k.primeFactors, p % 4 = 1), singular k / k)
        ≤ C * Real.sqrt (Real.log X))
    (inert_prime_window : ∀ {ε : ℝ}, 0 < ε → ε < 1/6 →
      ∀ᶠ N : ℕ in atTop, ∑ q ∈ (Icc (cutoff ε N) ⌊Real.sqrt N⌋₊).filter
        (fun q => q.Prime ∧ q % 4 = 3), (1:ℝ)/q ≤ 3*ε)
    {B : ℝ} (hB : 0<B) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      ∀ b : ℕ, 0<b → singular b ≤ B → pairCountSum b N (cutoff ε N) ≤ U * ε * Real.sqrt ε * N /
        ((Real.log N)^((3:ℝ)/2)) := by
  obtain ⟨C,hC,hcof⟩ := split_cofactor_bound
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp affine_prime_bound
  refine ⟨74052 * B * 3 * C * Real.sqrt 2, by positivity, ?_⟩
  intro ε he he'
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 1/2-ε)).comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by linarith : 0 < 2*ε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (Y₀:ℝ),ht'.eventually_ge_atTop 2,
      inert_prime_window he he',eventually_ge_atTop (3:ℕ)] with N hlarge hX2 hqsum hN
  intro b hb hsb
  let z := cutoff ε N
  let X := ⌊(N:ℝ)^(2*ε)⌋₊
  let T := (Icc 1 X).filter fun k => ∀ p ∈ k.primeFactors, p % 4 = 1
  let Q := (Icc z ⌊Real.sqrt N⌋₊).filter fun p => p.Prime ∧ p % 4 = 3
  let H := 74052 * B * (N:ℝ) / (Real.log N)^2
  let M (v : ℕ × ℕ) := ((affinePairs b N z v.1 v.2).card:ℝ)
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hn
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hz : (N:ℝ)^(1/2-ε) ≤ z := by unfold z; rw [hcut];exact Nat.le_ceil _
  have hYz : Y₀ ≤ z := by exact_mod_cast hlarge.trans hz
  have hzpos : (0:ℝ)<z := (Real.rpow_pos_of_pos (by linarith) _).trans_le hz
  have hzlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hz
  rw [Real.log_rpow (by linarith)] at hzlog
  have hthird : Real.log N / 3 ≤ Real.log z := by
    nlinarith only [hzlog,mul_nonneg (sub_nonneg.mpr he'.le) hlog.le]
  have hrestrict : pairCountSum b N z ≤ ∑ v ∈ T ×ˢ Q, M v := by
    change (∑ v ∈ (Icc 1 (N/2)) ×ˢ (Icc z N), M v) ≤ _
    classical
    rw [← sum_filter_ne_zero (s := (Icc 1 (N/2)) ×ˢ (Icc z N)) (f := M)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => Nat.cast_nonneg _)
    intro v hv'
    obtain ⟨hv,hv0⟩ := mem_filter.mp hv'
    obtain ⟨hk,hq⟩ := mem_product.mp hv
    obtain ⟨r,hr⟩ := card_pos.mp (show 0<(affinePairs b N z v.1 v.2).card by
      by_contra! h; exact hv0 (by simp [M, Nat.eq_zero_of_le_zero h]))
    obtain ⟨hkX,hg,hQ⟩ := pair_indices cutoff hcut hn (mem_Icc.mp hk).1 (mem_Icc.mp hq).1 hr
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,hkX⟩,hg⟩,hQ⟩
  have hpoint (k : ℕ) (hk : k ∈ T) (q : ℕ) (hq : q ∈ Q) :
      M (k,q) ≤ H * (singular k / k) * (1/(q:ℝ)) := by
    obtain ⟨hkI,hg⟩ := mem_filter.mp hk
    have hk1 := (mem_Icc.mp hkI).1
    obtain ⟨hqI,hp,h3⟩ := mem_filter.mp hq
    let Y := N/(2*k*q)
    by_cases hne : (affinePairs b N z k q).Nonempty
    · obtain ⟨r,hr⟩ := hne
      obtain ⟨hqr,hrY⟩ := mem_Icc.mp (mem_filter.mp hr).1
      have hzy : z ≤ Y := (mem_Icc.mp hqI).1.trans (by omega)
      have hyl : Real.log N / 3 ≤ Real.log Y := hthird.trans (Real.log_le_log hzpos (by exact_mod_cast hzy))
      have hco : Nat.Coprime (2*(k*q)) b := by
        have hpr : (2*(k*q)*r+b).Prime := by
          rw [← mul_assoc 2 k q]
          exact (mem_filter.mp hr).2.2.2.2.2.2.2
        have hd := Nat.gcd_dvd_left (2*(k*q)) b
        have hd' := Nat.gcd_dvd_right (2*(k*q)) b
        have hh := (Nat.dvd_prime hpr).mp (dvd_add (dvd_mul_of_dvd_left hd r) hd')
        rcases hh with h|h
        · exact h
        · have hle := Nat.le_of_dvd hb hd'
          have hr0 : 0<r := by omega
          have : 0<2*(k*q)*r := by exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hk1 hp.pos)) hr0
          omega
      have hs := hY₀ Y (hYz.trans hzy) b (k*q) (Nat.mul_pos hk1 hp.pos) hb hco
      rw [singular_mul hco] at hs
      have hsub : affinePairs b N z k q ⊆ affinePrimeSet b Y (k*q) := by
        intro s hh
        obtain ⟨hI,_,_,_,_,hsp,_,hpair⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by have := (mem_Icc.mp hI).1; omega),(mem_Icc.mp hI).2⟩,
          hsp,by simpa [mul_assoc] using hpair⟩
      have hcm : M (k,q) ≤ (affinePrimeSet b Y (k*q)).card := by
        dsimp only [M]; exact_mod_cast card_le_card hsub
      have hnon : 0 ≤ M (k,q) := Nat.cast_nonneg _
      have hxlog : (Real.log N)^2 ≤ 9*(Real.log Y)^2 := by
        have hf : Real.log N ≤ 3*Real.log Y := by linarith
        nlinarith only [pow_le_pow_left₀ hlog.le hf 2]
      have hyN : (Y:ℝ)*(k:ℝ)*q ≤ N := by
        have hh := Nat.div_mul_le_self N (2*k*q)
        have hkq : k*q ≤ 2*k*q := Nat.mul_le_mul_right q (by omega)
        exact_mod_cast (show Y*k*q ≤ N by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ hkq).trans hh)
      have hsing := singular_slope hk1 hg hp h3
      have hsg := mul_le_mul hsing hsb (zero_le_one.trans (singular_one_le b))
        (by linarith [singular_one_le k])
      have hsize : M (k,q) * (Real.log N)^2 ≤ 74052 * B * singular k * Y := by
        nlinarith only [mul_le_mul_of_nonneg_left hxlog hnon,
          mul_le_mul_of_nonneg_right hcm (sq_nonneg (Real.log Y)),hs,
          mul_le_mul_of_nonneg_right hsg (Nat.cast_nonneg (α := ℝ) Y)]
      dsimp only [H]
      have hkpos : (0:ℝ)<k := by exact_mod_cast hk1
      have hqpos : (0:ℝ)<q := by exact_mod_cast hp.pos
      field_simp
      have h1 := mul_le_mul_of_nonneg_right hsize (mul_nonneg hkpos.le hqpos.le)
      have h2 := mul_le_mul_of_nonneg_left hyN (mul_nonneg hB.le (zero_le_one.trans (singular_one_le k)))
      nlinarith only [h1,h2]
    · rw [show M (k,q) = 0 by simp [M,not_nonempty_iff_eq_empty.mp hne]]
      exact mul_nonneg (mul_nonneg hH (div_nonneg (zero_le_one.trans (singular_one_le k))
        (Nat.cast_nonneg _))) (by positivity)
  have hx2 : 2 ≤ X := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mpr (by exact_mod_cast hX2)
  have hxlog := Real.log_le_log (show 0<(X:ℝ) by exact_mod_cast (show 0<X by omega))
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  rw [Real.log_rpow (by linarith)] at hxlog
  have hT := (hcof X hx2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxlog) hC.le)
  change (∑ k ∈ T, singular k / k) ≤ _ at hT
  change (∑ q ∈ Q, (1:ℝ)/q) ≤ _ at hqsum
  have hfac : (∑ v ∈ T ×ˢ Q, M v) ≤ H * (∑ k ∈ T, singular k/k) * ∑ q ∈ Q, (1:ℝ)/q := by
    calc _ ≤ ∑ v ∈ T ×ˢ Q, H * (singular v.1 / v.1) * (1/(v.2:ℝ)) :=
          sum_le_sum fun v hv => hpoint v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2
         _ = _ := by simp [sum_product,← mul_sum,← sum_mul]
  have hscale : (Real.log N)^((3:ℝ)/2) * Real.sqrt (Real.log N) = (Real.log N)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hlog]; norm_num
  refine (hrestrict.trans hfac).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hT hH) hqsum (sum_nonneg fun _ _ => by positivity)
      (by positivity)).trans ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*ε),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
  dsimp [H]
  calc _ = (74052 * B * (3*C*Real.sqrt 2) * ε * Real.sqrt ε * N) *
          (((Real.log N)^((3:ℝ)/2)*Real.sqrt (Real.log N))/(Real.log N)^2) := by ring
       _ ≤ _ := by rw [hscale,div_self (by positivity)]; ring_nf; rfl

end SmallY.Shift
end

section
open Finset Filter Real
namespace SmallY.Shift
open IwaniecShift.Selberg.CentralSelberg

noncomputable section
open scoped Classical
def actual (N b : ℕ) := (Icc 7 N).filter (fun p => p.Prime ∧ p % 8 = 7 ∧
  ∃ z w : ℕ, b + z^2 + w^2 = p)


def lowerGoal (B : ℝ) := ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, clean b → singular b ≤ B →
  c*(N:ℝ)/((Real.log N)^((3:ℝ)/2)) ≤ ((targetSet b N).card:ℝ)
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Counting.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
theorem of_sieve_estimates (B : ℝ) (cut : ℝ → ℕ → ℕ) (lower upper : ℝ)
    (hlower : 0 < lower) (hupper : 0 < upper)
    (hS : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, clean b → singular b ≤ B →
      lower * Real.sqrt ε * N / Real.sqrt (Real.log N) ≤ weighted (survivors b N (cut ε N)))
    (hE : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, clean b → singular b ≤ B →
      weighted (exceptions b N (cut ε N)) ≤
        upper * ε * Real.sqrt ε * N / Real.sqrt (Real.log N)) :
    lowerGoal B := by
  classical
  let ε := min (1/12 : ℝ) (lower / (2*upper))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : ε < 1/6 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have hpay := (le_div_iff₀ (by positivity : 0 < 2*upper)).mp
    (show ε ≤ lower / (2*upper) from min_le_right ..)
  have hhalf : upper * ε ≤ lower / 2 := by linarith
  refine ⟨lower / 2 * Real.sqrt ε, by positivity, ?_⟩
  filter_upwards [hS ε he he',hE ε he he',eventually_ge_atTop (4:ℕ)] with N hS hE hn
  intro b hb hsb
  have hL := hS b hb hsb
  have hU := hE b hb hsb
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let count : ℝ := (targetSet b N).card
  have hc : weighted (survivors b N (cut ε N)) ≤ count * Real.log N + weighted (exceptions b N (cut ε N)) :=
    survivor_weight_le b N (cut ε N) hn
  have hhalf' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg ε)) (Nat.cast_nonneg N))
    (Real.sqrt_nonneg (Real.log N))
  have hmain : lower / 2 * Real.sqrt ε * N / Real.sqrt (Real.log N) ≤ count * Real.log N := by
    have hid : lower * Real.sqrt ε * N / Real.sqrt (Real.log N) =
        2 * (lower / 2 * Real.sqrt ε * N / Real.sqrt (Real.log N)) := by ring
    rw [hid] at hL
    linarith only [hL.trans hc, hU.trans hhalf']
  have hpow : (Real.log N) ^ ((3:ℝ)/2) = Real.log N * Real.sqrt (Real.log N) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hlog, Real.rpow_one, Real.sqrt_eq_rpow]
  have hresult : lower / 2 * Real.sqrt ε * N / (Real.log N) ^ ((3:ℝ)/2) ≤ count := by
    rw [hpow, div_le_iff₀ (mul_pos hlog (Real.sqrt_pos.2 hlog))]
    simpa only [mul_assoc] using (div_le_iff₀ (Real.sqrt_pos.2 hlog)).mp hmain
  exact hresult

/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Reduction.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
noncomputable def level (ε : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/2-ε/4)⌋₊
noncomputable def cutoff (ε : ℝ) (N : ℕ) : ℕ := ⌈(N : ℝ)^(1/2-ε)⌉₊

theorem cutoff_geometry {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop, 1 < level ε N ∧ cutoff ε N ≤ level ε N ∧
      (level ε N : ℝ) ≤ (N:ℝ)^(1/2-ε/4) ∧ N / 2 < (cutoff ε N)^4 := by
  let a := 1/2-ε
  let b := 1/2-ε/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < b-a := by dsimp [a,b]; linarith
  have grow (r : ℝ) (hr : 0 < r) := (tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(grow a ha).eventually_ge_atTop 2,
    (grow (b-a) hd).eventually_ge_atTop 2, eventually_ge_atTop (4:ℕ)] with N hA hB hN
  change 2 ≤ (N:ℝ)^a at hA
  change 2 ≤ (N:ℝ)^(b-a) at hB
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one hn1
  have hgap : (N:ℝ)^a + 1 ≤ (N:ℝ)^b := by
    have H := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hn.le a)
    rw [← Real.rpow_add hn, add_sub_cancel] at H
    linarith
  have hzD : cutoff ε N ≤ level ε N := by
    unfold cutoff level
    exact (Nat.le_floor_iff (Real.rpow_nonneg hn.le b)).mpr
      ((Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le a)).le.trans hgap)
  have hz2 : 2 ≤ cutoff ε N := by
    exact_mod_cast (hA.trans (Nat.le_ceil ((N:ℝ)^a)))
  refine ⟨by omega,hzD,Nat.floor_le (Real.rpow_nonneg hn.le b),?_⟩
  have h4a : 1 ≤ a * (4 : ℝ) := by dsimp [a]; linarith
  have hpow : (N:ℝ) ≤ ((cutoff ε N : ℝ))^4 := calc
    _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (N:ℝ)^(a*4) := Real.rpow_le_rpow_of_exponent_le hn1 h4a
    _ = ((N:ℝ)^a)^4 := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 4
  have h' : N ≤ (cutoff ε N)^4 := by exact_mod_cast hpow
  omega

theorem of_main_and_pairs (grh : GRHInput) (B : ℝ) (L U : ℝ) (hL : 0 < L) (hU : 0 < U)
    (main : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      L * Real.sqrt ε / Real.sqrt (Real.log N) ≤ lowerMain (level ε N) (cutoff ε N))
    (pairs : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      ∀ b : ℕ, 0<b → singular b ≤ B → pairCountSum b N (cutoff ε N) ≤ U * ε * Real.sqrt ε * N /
        ((Real.log N)^((3:ℝ)/2))) :
lowerGoal B := by
  apply of_sieve_estimates B cutoff (L/8) U (by positivity) hU
  · intro ε he he'
    let η := L * Real.sqrt ε / 8
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [cutoff_geometry he he',main ε he he',
      lowerMain_transfer grh (δ := ε/4) (by positivity) hη] with N hg hm ht
    intro b hb _
    have h := ht b _ _ hb hg.1 hg.2.1 hg.2.2.1
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
    refine le_trans ?_ ((sub_le_sub_right hh _).trans h)
    dsimp only [η]
    ring_nf
    exact le_rfl
  · intro ε he he'
    filter_upwards [cutoff_geometry he he',pairs ε he he',eventually_ge_atTop (4:ℕ)] with N hg hp hN
    intro b hb hsb
    have hp := hp b (by have e := hb.1;omega) hsb
    have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    refine (exceptional_weight_le_pairs b hb.1 N (cutoff ε N) hN hg.2.2.2).trans
      ((mul_le_mul_of_nonneg_right hp hlog.le).trans_eq ?_)
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp

/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Diagonal.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
theorem of_diagonal_lower (grh : GRHInput) {B : ℝ} (hB : 0<B)
    (split_cofactor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ k ∈ (Icc 1 X).filter (fun k => ∀ p ∈ k.primeFactors, p % 4 = 1), singular k / k)
        ≤ C * Real.sqrt (Real.log X))
    (inert_prime_window : ∀ {ε : ℝ}, 0 < ε → ε < 1/6 →
      ∀ᶠ N : ℕ in atTop, ∑ q ∈ (Icc (cutoff ε N) ⌊Real.sqrt N⌋₊).filter
        (fun q => q.Prime ∧ q % 4 = 3), (1:ℝ)/q ≤ 3*ε)
    (lower_gain_over_endpoint : ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε → ε<1/6 → ∀ᶠ N : ℕ in atTop,
      lowerMain (level ε N) (level ε N) + C * Real.sqrt ε / Real.sqrt (Real.log N) ≤
        lowerMain (level ε N) (cutoff ε N))
    (diagonal : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      -(η / Real.sqrt (Real.log D)) ≤ lowerMain D D) :
lowerGoal B := by
  obtain ⟨C,hC,hgain⟩ := lower_gain_over_endpoint
  obtain ⟨U,hU,hpairs⟩ := pair_bound cutoff (fun _ _ => rfl) split_cofactor_bound inert_prime_window hB
  apply of_main_and_pairs grh B (C/2) U (by positivity) hU _ hpairs
  intro ε he he'
  let η := C * Real.sqrt ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : Tendsto (level ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < 1/2-ε/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hD.eventually (diagonal η hη),hgain ε he he',cutoff_geometry he he',eventually_ge_atTop (2:ℕ)]
    with N hdiag hstep hg hN
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hn
  have hDlog := Real.log_pos (by exact_mod_cast hg.1 : (1:ℝ) < level ε N)
  have hpow : (N:ℝ)^(1/2-ε) ≤ level ε N := (Nat.le_ceil _).trans (by exact_mod_cast hg.2.1)
  have hscale := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpow
  rw [Real.log_rpow (by linarith)] at hscale
  have h4 : Real.log N ≤ 4*Real.log (level ε N) := by
    nlinarith only [hscale,mul_nonneg (by linarith : 0 ≤ 1/4-ε) hlog.le]
  have hroot : Real.sqrt (Real.log N) ≤ 2*Real.sqrt (Real.log (level ε N)) := by
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ)=2 by norm_num] at this
  have hratio : η / Real.sqrt (Real.log (level ε N)) ≤ 2*η / Real.sqrt (Real.log N) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hDlog) (Real.sqrt_pos.mpr hlog)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroot hη.le]
  change -(η / Real.sqrt (Real.log (level ε N))) ≤ lowerMain (level ε N) (level ε N) at hdiag
  have hconst : (C/2)*Real.sqrt ε/Real.sqrt (Real.log N) =
      C*Real.sqrt ε/Real.sqrt (Real.log N) - 2*η/Real.sqrt (Real.log N) := by dsimp [η]; ring
  rw [hconst]
  linarith only [hratio,hdiag,hstep]


end
end SmallY.Shift
end

section
namespace SmallY.L
open Finset Filter Real SmallY.Shift SmallY.Upper
open IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def valid (N b : ℕ) := (targetSet b N).filter fun p => N<p^2

lemma growth (c : ℝ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^3 ≤ Real.sqrt N ∧
      Real.sqrt N * Real.log N * Real.sqrt (Real.log N) ≤ c*N := by
  have h (d k : ℝ) (hk : 0<k) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop d (by norm_num : (0:ℝ)<1/2)).bound hk)
  filter_upwards [h 3 1 one_pos,h (3/2) c hc,eventually_ge_atTop (2:ℕ)] with N h1 h2 hn
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  change ‖Real.log N^(3:ℝ)‖ ≤ (1:ℝ)*‖(N:ℝ)^((1:ℝ)/2)‖ at h1
  change ‖Real.log N^((3:ℝ)/2)‖ ≤ c*‖(N:ℝ)^((1:ℝ)/2)‖ at h2
  rw [show (3:ℝ)=↑(3:ℕ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),one_mul,←Real.sqrt_eq_rpow] at h1
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hl,Real.rpow_one,←Real.sqrt_eq_rpow,
    ←Real.sqrt_eq_rpow] at h2
  refine ⟨h1,?_⟩
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq
  rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]

lemma cutoff_count (N b : ℕ) :
    ((targetSet b N).card:ℝ) ≤ (valid N b).card + Real.sqrt N := by
  have hsub : targetSet b N ⊆ valid N b ∪ Icc 1 (Nat.sqrt N) := by
    intro p hp
    by_cases h : N<p^2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    have h1 := (mem_Icc.mp (mem_filter.mp hp).1).1
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by rw [←sq];omega)⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have hs : (Nat.sqrt N:ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hh : Nat.sqrt N ^ 2 ≤ N := by rw [sq];exact Nat.le_sqrt.mp le_rfl
    exact_mod_cast hh
  exact le_trans (by exact_mod_cast h : ((targetSet b N).card:ℝ) ≤
    (valid N b).card + (Nat.sqrt N:ℝ)) (by gcongr)

lemma big_valid {N p b : ℕ} (hq : (b:ℝ)≤Real.sqrt N) (hp : p ∈ valid N b) :
    p ∈ Icc 7 N ∧ p.Prime ∧ p % 8=7 ∧ binary b p := by
  obtain ⟨hm,hg⟩ := mem_filter.mp hp
  obtain ⟨hl,hpr,he,hrep⟩ := mem_filter.mp hm
  have hs := (Real.le_sqrt (by positivity) (by positivity)).mp hq
  have hsq : b^2 ≤ N := by exact_mod_cast hs
  have hbp : b<p := lt_of_not_ge fun hn => hg.not_ge ((Nat.pow_le_pow_left hn 2).trans hsq)
  obtain ⟨z,w,h⟩ := Or.resolve_left hrep hbp.not_ge
  exact ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp hl).2⟩,hpr,he,z,w,by omega⟩

lemma valid_pair {N b r : ℕ} (hb : (b:ℝ)≤Real.sqrt N) (hr : (r:ℝ)≤Real.sqrt N) :
    valid N b ∩ valid N r ⊆ pairs b r N := by
  intro p hp
  obtain ⟨hx,hy⟩ := mem_inter.mp hp
  obtain ⟨hl,hpr,_,h1⟩ := big_valid hb hx
  have h7 := (mem_Icc.mp hl).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp hl).2⟩,hpr⟩,
    h1,(big_valid hr hy).2.2.2⟩

lemma valid_lower {K : ℝ} (h : lowerGoal K) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, (Real.log N)^3 ≤ Real.sqrt N ∧
      ∀ b : ℕ, clean b → singular b ≤ K →
      c*N ≤ ((valid N b).card:ℝ)*Real.log N*Real.sqrt (Real.log N) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [growth (c/2) (by positivity),h,eventually_ge_atTop (2:ℕ)] with N hg hn h2
  refine ⟨hg.1,?_⟩
  intro b hb hk
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have hu := (hn b hb hk).trans (cutoff_count N b)
  rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hl,Real.rpow_one,←Real.sqrt_eq_rpow,
    div_le_iff₀ (by positivity)] at hu
  linarith only [hu,hg.2]
end
end SmallY.L
end

section
namespace SmallY.L
open Finset SmallY.Poly IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def u (i : ℕ) := 6*i+1
def B := 1+16*M
def rows (T : ℕ) := (Icc 1 T).filter fun i => singular (u i) ≤ B

lemma B1 : 1≤ B := by unfold B;linarith [M_pos]

lemma dense (n : ℕ) : n ≤ 2*(rows n).card := by
  by_cases hn : n=0
  · simp [hn]
  let S := Icc 1 n
  let F := S.filter fun i => ¬singular (u i) ≤ B
  have h1 : 0<8*n := by positivity
  have h2 (i : ℕ) (hi : i ∈ F) : u i < 8*n := by
    have := mem_Icc.mp (mem_filter.mp hi).1
    unfold u
    omega
  have h3 : Set.InjOn u ↑F := by intro i _ j _ h;unfold u at h;omega
  have hm := mean_linear h1 h2 h3
  have hd : (F.card:ℝ)*B ≤ M*(8*n:ℝ) := by
    rw [←nsmul_eq_mul,←sum_const]
    push_cast at hm
    apply le_trans _ hm
    apply sum_le_sum
    intro i hi
    have h4 := lt_of_not_ge (mem_filter.mp hi).2
    nlinarith [singular_one_le (u i)]
  have h5 : (2:ℝ)*(F.card:ℝ) ≤ n := by
    have h6 : 0<B := by linarith [B1]
    apply le_of_mul_le_mul_right _ h6
    unfold B at *
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h7 : 2*F.card≤n := by exact_mod_cast h5
  have he : (rows n).card+F.card=n := by
    unfold rows F S
    rw [card_filter_add_card_filter_not]
    simp
  omega

lemma harmonic_dense (n : ℕ) :
    Real.log n ≤ 2 * ∑ i ∈ rows n, (i:ℝ)⁻¹ := by
  have h (m : ℕ) :
      (∑ i ∈ Icc 1 m, (i:ℝ)⁻¹) + (2*((rows m).card:ℝ)-m)/((m:ℝ)+1) ≤
        2 * ∑ i ∈ rows m, (i:ℝ)⁻¹ := by
    induction m with
    | zero => simp [rows]
    | succ m ih =>
      have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
        ext x;simp only [mem_Icc,mem_insert];omega
      have hf : m+1 ∉ rows m := fun hh => by have := mem_Icc.mp (mem_filter.mp hh).1;omega
      have hg : m+1 ∉ Icc 1 m := by simp
      have h0 : 0 ≤ 2*((rows (m+1)).card:ℝ)-↑(m+1:ℕ) := by
        exact sub_nonneg.mpr (by exact_mod_cast dense (m+1))
      have hs := div_le_div_of_nonneg_left h0 (by positivity : 0<(m:ℝ)+1)
        (by push_cast;linarith : (m:ℝ)+1≤↑(m+1:ℕ)+1)
      apply le_trans (add_le_add le_rfl hs)
      rw [he,sum_insert hg]
      have e : rows (m+1) = if singular (u (m+1)) ≤ B then insert (m+1) (rows m) else rows m := by
        simp only [rows,he,filter_insert]
      rw [e]
      split
      · rw [card_insert_of_notMem hf,sum_insert hf]
        push_cast
        rw [show (2*((rows m).card+1:ℝ)-(m+1))/(m+1) =
          (2*((rows m).card:ℝ)-m)/(m+1)+((m:ℝ)+1)⁻¹ by ring]
        linarith
      · push_cast
        rw [show (2*((rows m).card:ℝ)-(m+1))/(m+1) =
          (2*((rows m).card:ℝ)-m)/(m+1)-((m:ℝ)+1)⁻¹ by ring]
        linarith
  have h0 : 0 ≤ 2*((rows n).card:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast dense n)
  have hu : Real.log n ≤ ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ := by
    by_cases hn : n=0
    · simp [hn]
    have he := log_add_one_le_harmonic n
    rw [harmonic_eq_sum_Icc] at he
    push_cast at he
    exact (Real.log_le_log (by positivity) (by linarith : (n:ℝ)≤n+1)).trans he
  exact hu.trans ((le_add_of_nonneg_right (div_nonneg h0 (by positivity))).trans (h n))
end
end SmallY.L
end

section
namespace SmallY.L
open Finset SmallY.Poly Shift Upper
open scoped Classical
noncomputable section

def k (i j : ℕ) := 4*j+2*u i
def a (i j : ℕ) := 24*j+11*u i
def y (i j : ℕ) := u i*k i j
def b (i j : ℕ) := (a i j)^4+(y i j)^2

lemma form_b (i j : ℕ) : form (2*u i) (a i j) (b i j) :=
  ⟨y i j,by unfold a y k;ring,rfl⟩

lemma square_b (i j : ℕ) : IsSquare (a i j ^ 2 + 24*y i j) := by
  exact ⟨a i j + 2*u i,by unfold a y k;ring⟩

lemma cop_au {i j : ℕ} (hc : (u i).Coprime j) : (a i j).Coprime (u i) := by
  have ht : (u i).Coprime 2 := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ u i by unfold u;omega) |>.symm
  have hs : (u i).Coprime 3 := Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ u i by unfold u;omega) |>.symm
  have h24 : (u i).Coprime 24 := (ht.pow_right 3).mul_right hs
  have he : a i j ≡ 24*j [MOD u i] := by simp [a,Nat.ModEq]
  change Nat.gcd _ _=1
  rw [he.gcd_eq]
  exact (h24.mul_right hc).symm

lemma clean_b {i j : ℕ} (hc : (u i).Coprime j) : clean (b i j) := by
  have ha := cop_au hc
  have he : a i j + u i = 6*k i j := by unfold a k;ring
  have hk : (a i j).Coprime (k i j) := by
    by_contra h
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h3 : p ∣ u i := (Nat.dvd_add_right h1).mp (he.symm ▸ dvd_mul_of_dvd_right h2 6)
    exact hp.not_dvd_one (show p ∣ 1 by simpa [ha.gcd_eq_one] using Nat.dvd_gcd h1 h3)
  refine ⟨?_,?_⟩
  · have h1 : a i j % 2 = 1 := by unfold a u; omega
    have h2 : y i j % 4 = 2 := by
      unfold y k u
      ring_nf
      omega
    have h3 : a i j ^4 % 8=1 := by
      rw [Nat.pow_mod]
      have hh : a i j % 8=1 ∨ a i j % 8=3 ∨ a i j % 8=5 ∨ a i j % 8=7 := by omega
      rcases hh with e|e|e|e <;> rw [e]
    have h4 : y i j ^2 % 8=4 := by
      rw [Nat.pow_mod]
      rcases show y i j % 8=2 ∨ y i j % 8=6 by omega with e|e <;> rw [e]
    rw [b,Nat.add_mod,h3,h4]
  · intro p hp h3 hd
    have hco : (a i j).Coprime (y i j) := ha.mul_right hk
    have h : Fact p.Prime := ⟨hp⟩
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold b at e
    push_cast at e
    have hh : ((a i j:ZMod p)^2)^2 = -(y i j:ZMod p)^2 := by
      rw [←pow_mul]
      exact eq_neg_of_add_eq_zero_left e
    have hv : (a i j:ZMod p)^2=0 := by
      by_contra hn
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn hh h3
    have hw : (y i j:ZMod p)^2=0 := by rw [hv] at hh;simpa using hh.symm
    have hd1 := (ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero hv)
    have hd2 := (ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero hw)
    exact hp.not_dvd_one (show p ∣ 1 by simpa [hco.gcd_eq_one] using Nat.dvd_gcd hd1 hd2)

end
end SmallY.L
end

section
namespace SmallY.L
open Finset SmallY.Poly Shift Upper IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def V (T i : ℕ) := T^4/i
def J (T i : ℕ) := Ico (V T i) (2*V T i)
def P (T i : ℕ) := 1500*V T i
def Q (T : ℕ) := T^24

lemma volume {i T : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T) :
    T^3 ≤ V T i ∧ V T i*i ≤ T^4 ∧ T^4 ≤ 2*V T i*i ∧ u i≤V T i := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hh : T^3 ≤ V T i := by
    rw [V,Nat.le_div_iff_mul_le h1,pow_succ T 3]
    gcongr
  have hx := Nat.div_mul_le_self (T^4) i
  have hy := Nat.lt_div_mul_add (a:=T^4) h1
  change T^4 < V T i*i+i at hy
  have hu : 7*T ≤ T^3 := by
    rw [show T^3=T^2*T by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hv : 1 ≤ V T i := by omega
  exact ⟨hh,hx,by nlinarith,by unfold u;omega⟩

lemma points {i j T : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T) (hj : j ∈ J T i) :
    T^3≤a i j ∧ 24*a i j<P T i ∧ y i j ≤ 70*T^4 ∧
    b i j < (a i j+1)^4 ∧ b i j ≤ Q T := by
  obtain ⟨h1,h2,_,hu⟩ := volume ht hi
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  have h3 : T^3≤a i j := by unfold a;omega
  have h4 : 24*a i j<P T i := by unfold a P;omega
  have h5 : y i j ≤ 70*T^4 := by
    have ha : u i≤7*i := by have := mem_Icc.mp hi; unfold u;omega
    have hb : k i j≤10*V T i := by unfold k;omega
    exact (Nat.mul_le_mul ha hb).trans (by nlinarith)
  have h6 : b i j < (a i j+1)^4 := by
    have hx : (y i j)^2 ≤ (a i j)^3 := by
      apply le_trans (Nat.pow_le_pow_left h5 2)
      calc
        _ = 4900*T^8 := by ring
        _ ≤ T*T^8 := Nat.mul_le_mul_right _ (by omega)
        _ = (T^3)^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_left h3 3
    unfold b
    nlinarith [Nat.zero_le ((a i j)^3)]
  refine ⟨h3,h4,h5,h6,h6.le.trans ?_⟩
  have hv : V T i≤T^4 := Nat.div_le_self _ _
  have hl : a i j+1 ≤ T^6 := by
    have h : 1500* T^4 ≤ T^6 := by
      rw [show T^6=T^2*T^4 by ring]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    unfold P at h4
    omega
  exact (Nat.pow_le_pow_left hl 4).trans_eq (by unfold Q;ring)

lemma range_dom {T i : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T) :
    0<P T i ∧ Q T≤(P T i)^10 := by
  have hv := (volume ht hi).1
  have hp : T^3≤P T i := by unfold P;omega
  have ht0 : 0<T := by omega
  exact ⟨lt_of_lt_of_le (by positivity) hp,
    (Nat.pow_le_pow_right ht0 (by decide : 24≤3*10)).trans
      (by rw [pow_mul];exact Nat.pow_le_pow_left hp _)⟩

lemma apart {T i j r s : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T) (hj : j ∈ J T i)
    (hr : r ∈ Icc 1 T) (hs : s ∈ J T r) (h : b i j = b r s) : i=r ∧ j=s := by
  have h1 := (points ht hi hj).2.2.2.1
  have h2 := (points ht hr hs).2.2.2.1
  have he : a i j = a r s := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have hh := Nat.pow_le_pow_left (show a i j+1≤a r s by omega) 4
      unfold b at *
      omega
    · have hh := Nat.pow_le_pow_left (show a r s+1≤a i j by omega) 4
      unfold b at *
      omega
  unfold b at h
  rw [he] at h
  have hy := (Nat.pow_left_inj (by decide : 2≠0)).mp (Nat.add_left_cancel h)
  have hk : a i j + 2*u i = a r s + 2*u r := by
    apply (Nat.pow_left_inj (by decide : 2≠0)).mp
    have H (v w : ℕ) : (a v w+2*u v)^2=(a v w)^2+24*y v w := by unfold a y k;ring
    rw [H,H,he,hy]
  unfold a u at *
  omega
end
end SmallY.L
end

section
namespace SmallY.L
open Finset IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

lemma phi_lower {n : ℕ} (_hn : 0<n) (ho : ¬2 ∣ n) :
    (n:ℝ) ≤ (n.totient:ℝ) * singular n := by
  have he := Nat.totient_eq_mul_prod_factors n
  have he' : (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hi := congrArg (fun x : ℚ => (x:ℝ)) he
    simpa using hi
  have h2 (p : ℕ) (hp : p ∈ n.primeFactors) : 2<p := by
    have ht := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p≠2 := fun h => ho (h ▸ Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [he',singular,filter_eq_self.mpr h2,mul_assoc,←prod_mul_distrib]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro p hp
  have hh : (2:ℝ)<p := by exact_mod_cast h2 p hp
  have hh' : 0<(p:ℝ)-2 := by linarith
  have hp0 : (0:ℝ)<p := by linarith
  field_simp
  nlinarith

lemma cop_blocks (n a k : ℕ) :
    ((Ico a (a+k*n)).filter (fun j => n.Coprime j)).card = k*n.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←add_assoc,←Ico_union_Ico_eq_Ico (by omega : a≤a+k*n)
      (by omega : a+k*n≤a+k*n+n),filter_union,card_union_of_disjoint]
    · rw [ih,Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
    · apply disjoint_filter_filter
      apply disjoint_left.mpr
      intro j hj hj'
      have := mem_Ico.mp hj
      have := mem_Ico.mp hj'
      omega

lemma cop_lower {n V : ℕ} (hn : 0<n) (ho : ¬2 ∣ n) (hv : n≤V) :
    (V:ℝ) ≤ 2 * singular n * (((Ico V (2*V)).filter fun j => n.Coprime j).card:ℝ) := by
  let k := V/n
  have hk : k*n≤V := Nat.div_mul_le_self V n
  have hk' : V≤2*(k*n) := by
    have h1 : 1≤k := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
    have h2 := Nat.lt_div_mul_add (a:=V) hn
    change V<k*n+n at h2
    nlinarith
  have hsub : k*n.totient ≤ ((Ico V (2*V)).filter fun j => n.Coprime j).card := by
    rw [←cop_blocks n V k]
    exact card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))
  have hsg := singular_one_le n
  calc
    _ ≤ 2*((k:ℝ)*n) := by exact_mod_cast hk'
    _ ≤ 2*((k:ℝ)*(n.totient*singular n)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (phi_lower hn ho) (by positivity)
    _ = 2*singular n*((k*n.totient:ℕ):ℝ) := by push_cast;ring
    _ ≤ _ := by gcongr
end
end SmallY.L
end

section
namespace SmallY.L
open Finset SmallY.Poly Shift IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def K : ℝ := 1+6000*B*M
def shelf (T i : ℕ) := (J T i).filter fun j => (u i).Coprime j ∧ singular (b i j) ≤ K
def R (T i : ℕ) := (shelf T i).image (b i)
def H (T : ℕ) := (rows T).biUnion (R T)

lemma Kpos : 0<K := by
  have h : 0<B := by linarith [B1]
  have hm := M_pos
  unfold K
  positivity

lemma row_mean {T i : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T) :
    ∑ j ∈ J T i, (singular (b i j))^2 ≤ M*(P T i) := by
  obtain ⟨hp,hu⟩ := range_dom ht hi
  exact mean_form hp (fun j hj => (points ht hi hj).2.1)
    (fun j _ k _ h => by unfold a at h;omega)
    (fun j hj => (points ht hi hj).2.2.2.2.trans hu) (fun j _ => form_b i j)

lemma row_diff {T i : ℕ} (ht : 5000≤T) (hi : i ∈ Icc 1 T)
    (r : ℕ) (hr : r≤Q T) :
    ∑ j ∈ J T i, (singular (Nat.dist (b i j) r))^2 ≤ M*(P T i) := by
  obtain ⟨hp,hu⟩ := range_dom ht hi
  exact mean_diff hp (fun j hj => (points ht hi hj).2.1)
    (fun j _ k _ h => by unfold a at h;omega)
    (fun j hj => (points ht hi hj).2.2.2.2.trans hu) (fun j _ => form_b i j) r (hr.trans hu)

lemma shelf_lower {T i : ℕ} (ht : 5000≤T) (hi : i ∈ rows T) :
    (V T i:ℝ) ≤ 4*B*(shelf T i).card := by
  obtain ⟨hi,hB⟩ := mem_filter.mp hi
  let C := (J T i).filter fun j => (u i).Coprime j
  let F := C.filter fun j => ¬singular (b i j)≤K
  have hpos : 0<B := by linarith [B1]
  have hv := cop_lower (by unfold u;omega : 0<u i) (by unfold u;omega) (volume ht hi).2.2.2
  have hv' : (V T i:ℝ) ≤ 2*B*C.card := hv.trans (by unfold C J; gcongr)
  have hc : (shelf T i).card+F.card=C.card := by
    unfold shelf F C
    rw [←filter_filter]
    exact card_filter_add_card_filter_not (fun j => singular (b i j)≤K)
  have hm : (F.card:ℝ)*K ≤ M*(P T i) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (row_mean ht hi)
    have hs : F ⊆ J T i := (filter_subset _ _).trans (filter_subset _ _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun j => (singular (b i j))^2)
      (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro j hj
    have hl := lt_of_not_ge (mem_filter.mp hj).2
    nlinarith [singular_one_le (b i j)]
  have e : ((shelf T i).card:ℝ)+F.card=C.card := by exact_mod_cast hc
  have hf : 4*B*(F.card:ℝ) ≤ V T i := by
    apply le_of_mul_le_mul_left _ M_pos
    unfold K P at hm
    push_cast at hm
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) F.card]
  rw [←e] at hv'
  linarith

lemma inject {T i : ℕ} (ht : 5000≤T) (hi : i ∈ rows T) : Set.InjOn (b i) ↑(shelf T i) := by
  intro j hj k hk e
  exact (apart ht (mem_filter.mp hi).1 (mem_filter.mp hj).1
    (mem_filter.mp hi).1 (mem_filter.mp hk).1 e).2

lemma disj {T : ℕ} (ht : 5000≤T) : Set.PairwiseDisjoint (↑(rows T)) (R T) := by
  intro i hi r hr hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,he⟩ := mem_image.mp hy
  exact hne (apart ht (mem_filter.mp hi).1 (mem_filter.mp hj).1
    (mem_filter.mp hr).1 (mem_filter.mp hs).1 he.symm).1
end
end SmallY.L
end

section
namespace SmallY.L
open Finset SmallY.Poly Shift IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

lemma card_H {T : ℕ} (ht : 5000≤T) :
    ((H T).card:ℝ)=∑ i ∈ rows T, ((shelf T i).card:ℝ) := by
  rw [H,card_biUnion (disj ht),Nat.cast_sum]
  exact sum_congr rfl (fun i hi => by rw [R,card_image_of_injOn (inject ht hi)])

lemma H_lower {T N : ℕ} (ht : 5000≤T) (hs : goodScale N T) :
    Real.sqrt (Real.log N) ≤ 512*B*(H T).card := by
  have hh (i : ℕ) (hi : i ∈ rows T) :
      (T:ℝ)^4*(i:ℝ)⁻¹ ≤ 8*B*(shelf T i).card := by
    have h1 := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hv : (T:ℝ)^4≤2*(V T i:ℝ)*i := by exact_mod_cast (volume ht (mem_filter.mp hi).1).2.2.1
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_right (shelf_lower ht hi) (Nat.cast_nonneg (α:=ℝ) i)]
  have hu := sum_le_sum hh
  rw [←mul_sum,←mul_sum,←card_H ht] at hu
  linarith only [hs.2.2.2,hu,mul_le_mul_of_nonneg_left (harmonic_dense T) (by positivity : 0≤(T:ℝ)^4)]

lemma H_upper {T : ℕ} (ht : 5000≤T) {r : ℕ} (hr : r≤Q T) :
    ∑ x ∈ H T, (singular (Nat.dist x r))^2 ≤ 6000*B*M*(H T).card := by
  rw [card_H ht,H,sum_biUnion (disj ht),mul_sum]
  apply sum_le_sum
  intro i hi
  rw [R,sum_image (inject ht hi)]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (show shelf T i ⊆ J T i from filter_subset _ _)
    (f:=fun j => (singular (Nat.dist (b i j) r))^2) (fun _ _ _ => sq_nonneg _))
  apply (row_diff ht (mem_filter.mp hi).1 r hr).trans
  unfold P
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (shelf_lower ht hi) M_pos.le]

lemma H_spec {T x : ℕ} (ht : 5000≤T) (hx : x ∈ H T) :
    x ≤ Q T ∧ clean x ∧ singular x ≤ K ∧
    ∃ v w : ℕ, x=v^4+w^2 ∧ IsSquare (v^2+24*w) ∧ w≤70*T^4 := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hj,hc,hk⟩ := mem_filter.mp hj
  have hv := points ht (mem_filter.mp hi).1 hj
  exact ⟨hv.2.2.2.2,clean_b hc,hk,a i j,y i j,rfl,square_b i j,hv.2.2.1⟩

lemma Q_le {N T : ℕ} (hs : goodScale N T) (h : (Real.log N)^3 ≤ Real.sqrt N) :
    (Q T:ℝ) ≤ Real.sqrt N := by
  have hl := hs.2.1
  have he : (T:ℝ)^4 ≤ Real.sqrt (Real.log N) :=
    (le_mul_of_one_le_right (by positivity) hl).trans hs.2.2.1
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [Real.sq_sqrt (Real.log_natCast_nonneg _)] at he'
  apply le_trans _ h
  unfold Q
  rw [Nat.cast_pow]
  convert pow_le_pow_left₀ (by positivity) he' 3 using 1
  ring

end
end SmallY.L
end

section
namespace SmallY.L
open Finset Filter SmallY.Shift SmallY.Upper SmallY.Poly
open IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def bound (A : ℝ) := A*(6000*B*M+K^2*512*B)

lemma bound_pos {A : ℝ} (ha : 0<A) : 0<bound A := by
  have hb : 0<B := by linarith [B1]
  have hm := M_pos
  unfold bound
  positivity

lemma intersect {A : ℝ} (ha : 0<A) {N T r : ℕ}
    (hu : ∀ b c t : ℕ, avoids b c t →
      ((pairs b c N).card:ℝ)*Real.log N*(Real.sqrt (Real.log N))^deg b c ≤ A*(singular t)^2*N)
    (ht : 5000≤T) (hs : goodScale N T) (hq : (Q T:ℝ)≤Real.sqrt N) (hr : r ∈ H T) :
    (∑ b ∈ H T, ((valid N b ∩ valid N r).card:ℝ)) * (Real.log N)^2 ≤
      bound A*N*(H T).card := by
  let L := Real.log N
  let S := Real.sqrt L
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hS : S^2=L := Real.sq_sqrt hL
  obtain ⟨hrq,hrc,hrk,_⟩ := H_spec ht hr
  have hrow (b : ℕ) (hb : b ∈ H T) :
      ((valid N b ∩ valid N r).card:ℝ)*L^2 ≤
        A*N*((singular (Nat.dist b r))^2+if b=r then K^2*S else 0) := by
    obtain ⟨hbq,hbc,hbk,_⟩ := H_spec ht hb
    have hh := valid_pair ((Nat.cast_le.mpr hbq).trans hq) ((Nat.cast_le.mpr hrq).trans hq)
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hh)) (sq_nonneg L)).trans
    by_cases h : b=r
    · subst b
      have he := hu r r r (for_one (by have := hrc.1;omega))
      rw [deg,ite_eq_left rfl,pow_one] at he
      have hk := pow_le_pow_left₀ (zero_le_one.trans (singular_one_le r)) hrk 2
      have he' : ((pairs r r N).card:ℝ)*L*S ≤ A*K^2*N := he.trans (by gcongr)
      rw [ite_eq_left rfl]
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
      calc
        _ = ((pairs r r N).card:ℝ)*L*S*S := by rw [mul_assoc _ S S,←sq,hS];ring
        _ ≤ A*K^2*N*S := mul_le_mul_of_nonneg_right he' (Real.sqrt_nonneg _)
        _ = _ := by ring
    · have he := hu b r _ (for_two hbc hrc h)
      rw [deg,ite_eq_right h,Real.sq_sqrt hL] at he
      rw [ite_eq_right h,add_zero]
      unfold L
      linarith only [he]
  rw [sum_mul]
  apply (sum_le_sum hrow).trans
  rw [←mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hr]
  have hk := mul_le_mul_of_nonneg_left (H_lower ht hs) (sq_nonneg K)
  apply (mul_le_mul_of_nonneg_left (add_le_add (H_upper ht hrq) hk) (by positivity : 0≤A*N)).trans_eq
  unfold bound
  ring
end
end SmallY.L
end

section
namespace SmallY.L
open Finset
open scoped Classical
noncomputable section

lemma double_count (s : Finset ℕ) (V : ℕ → Finset ℕ) :
    (∑ b ∈ s, ((V b).card:ℝ))^2 ≤ ((s.biUnion V).card:ℝ) *
      ∑ r ∈ s, ∑ b ∈ s, ((V b ∩ V r).card:ℝ) := by
  let U := s.biUnion V
  let e (b p : ℕ) : ℝ := if p ∈ V b then 1 else 0
  let f (p : ℕ) := ∑ b ∈ s, e b p
  have he (b : ℕ) (hb : b ∈ s) : (U.filter fun p => p ∈ V b) = V b := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,hb,h⟩,h⟩⟩
  have hsum : (∑ p ∈ U, f p) = ∑ b ∈ s, ((V b).card:ℝ) := by
    unfold f e
    rw [sum_comm]
    exact sum_congr rfl fun b hb => by rw [←sum_filter,he b hb];simp
  have hpair : (∑ p ∈ U, f p ^2)=∑ r ∈ s, ∑ b ∈ s, ((V b ∩ V r).card:ℝ) := by
    simp only [sq,f,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    unfold e
    simp only [ite_mul,one_mul,zero_mul]
    rw [←sum_filter,he b hb,←sum_filter]
    have h : ((V b).filter fun p => p ∈ V r)=V b ∩ V r := by ext;simp
    rw [h]
    simp
  have hv := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hsum,hpair] at hv
  exact hv

lemma density {N D L S c A U F G : ℝ} (hn : 0<N) (hd : 0<D) (hl : 0<L)
    (_hs : 0<S) (he : S^2=L) (hc : 0<c) (ha : 0<A) (hu : 0≤U)
    (h1 : c*N*D ≤ F*L*S) (h2 : G*L^2 ≤ A*N*D^2) (h3 : F^2 ≤ U*G) :
    c^2/A * (N/L) ≤ U := by
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,he] at hsq
  have h4 : c^2*N^2*D^2 ≤ U*(A*N*D^2)*L := calc
    _ ≤ F^2*L^2*L := hsq
    _ ≤ U*G*L^2*L := by gcongr
    _ = U*(G*L^2)*L := by ring
    _ ≤ _ := by gcongr
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0<N*D^2)
  linarith only [h4]
end
end SmallY.L
end

section
namespace SmallY.L
open Finset Filter SmallY.Shift SmallY.Upper SmallY.Poly
open IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

lemma lower_final (hu : upperGoal) (hl : lowerGoal K) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (((Finset.Icc 7 X).filter (fun p => p.Prime ∧ p % 8 = 7 ∧
          ∃ x y z w : ℕ, p = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
            IsSquare x ∧ IsSquare (x + 24 * y) ∧
            (y : ℝ) * Real.log (Real.log (p : ℝ)) ≤ C * Real.sqrt (Real.log (p : ℝ)))).card : ℝ)) := by
  obtain ⟨A,ha,hu⟩ := hu
  obtain ⟨c,hc,hl⟩ := valid_lower hl
  have hb := bound_pos ha
  obtain ⟨X0,hX⟩ := eventually_atTop.mp ((hu.and hl).and (find_scale 5000))
  refine ⟨2800,c^2/bound A,by norm_num,by positivity,max X0 16,le_max_right _ _,?_⟩
  intro N hn
  obtain ⟨⟨hu,hg,hv⟩,T,ht,hs⟩ := hX N ((le_max_left _ _).trans hn)
  have hq := Q_le hs hg
  have hn' : 0<N := by omega
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hS := Real.sqrt_pos.mpr hL
  have hd : 0<((H T).card:ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg (H T).card)
    have hh := H_lower ht hs
    rw [h0,mul_zero] at hh
    exact hS.not_ge hh
  have h1 : c*N*(H T).card ≤
      (∑ b ∈ H T, ((valid N b).card:ℝ))*Real.log N*Real.sqrt (Real.log N) := by
    rw [sum_mul,sum_mul,mul_comm (c*N),←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun b h => ?_
    obtain ⟨_,hbc,hbk,_⟩ := H_spec ht h
    exact hv b hbc hbk
  have h2 : (∑ r ∈ H T, ∑ b ∈ H T, ((valid N b ∩ valid N r).card:ℝ))*(Real.log N)^2 ≤
      bound A*N*((H T).card:ℝ)^2 := by
    rw [sum_mul]
    apply (sum_le_sum (fun r hr => intersect ha hu ht hs hq hr)).trans_eq
    rw [sum_const,nsmul_eq_mul]
    ring
  apply (density (by positivity : 0<(N:ℝ)) hd hL hS (Real.sq_sqrt hL.le)
    hc hb (by positivity) h1 h2 (double_count (H T) (valid N))).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hbq,_,_,v,y,he,hsq,hy⟩ := H_spec ht hb
  obtain ⟨hi,hpr,h7,z,w,hzw⟩ := big_valid ((Nat.cast_le.mpr hbq).trans hq) hp
  refine mem_filter.mpr ⟨hi,hpr,h7,v^2,y,min z w,max z w,?_,min_le_max,
    ⟨v,by ring⟩,hsq,?_⟩
  · rw [←hzw,he]
    rcases le_total z w with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  · obtain ⟨_,hlo,hso,_⟩ := log_range hs (mem_Icc.mp hi).2 (mem_filter.mp hp).2
    have hy' : (y:ℝ) ≤ 70*(T:ℝ)^4 := by exact_mod_cast hy
    have htlog := Real.log_natCast_nonneg T
    have hz := mul_le_mul_of_nonneg_right hy' (by positivity : 0≤20*Real.log T)
    apply (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) y)).trans
    linarith only [hz,hso,hs.2.2.1]
end
end SmallY.L
end
