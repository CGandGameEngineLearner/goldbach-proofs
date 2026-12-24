import Mathlib
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Selberg
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Survivors
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Rosser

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
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.AffineSelberg.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
namespace SmallY.Shift
open IwaniecShift.Selberg
variable (T : ℕ)
open Finset OAI.Problem337 Filter
noncomputable section

private theorem affineRoots {a d : ℕ} (hco : Nat.Coprime (2*a) T) (hd : Squarefree d) :
    cofRootCount T (2*a) d = goldbachSieveRootCount (2*a*T) d := by
  rw [cofRootCount_squarefree _ _ _ hd,goldbachSieveRootCount_squarefree _ _ hd]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  let : NeZero p := ⟨hpp.ne_zero⟩
  by_cases h : p ∣ 2*a
  · have hT : ¬p ∣ T := fun e => hpp.not_dvd_one (hco ▸ Nat.dvd_gcd h e : p ∣ (1:ℕ))
    rw [ite_eq_left (dvd_mul_of_dvd_left h T)]
    exact cofRootCount_prime_of_dvd _ _ _ hpp h hT
  · rw [cofRootCount_eq_goldbach _ _ _ (hpp.coprime_iff_not_dvd.mpr h).symm,
        goldbachSieveRootCount_prime _ _ hpp]
    have e : p ∣ 2*a*T ↔ p ∣ T := hpp.dvd_mul.trans (or_iff_right h)
    simp only [e]

private theorem affineDiscrepancy (a Y d : ℕ) (hco : Nat.Coprime (2*a) T) [NeZero d] (hd : Squarefree d) :
    |(((Icc 1 Y).filter (fun s => d ∣ s*(2*a*s+T))).card : ℝ) -
        goldbachSieveDensity (2*a*T) d * (Y:ℝ)| ≤ goldbachSieveRootCount (2*a*T) d := by
  classical
  let P (x : ZMod d) := x*((2*a:ℕ)*x+T)=0
  have hset : (Icc 1 Y).filter (fun s => d ∣ s*(2*a*s+T)) =
      (Ico 1 (1+Y)).filter (fun s : ℕ => P s) := by
    ext s
    simp only [mem_filter,mem_Icc,mem_Ico]
    apply and_congr
    · omega
    · rw [← ZMod.natCast_eq_zero_iff]; simp [P]
  have hcard : (univ.filter P).card = cofRootCount T (2*a) d := by
    rw [cofRootCount_eq_filter_card]
    apply Finset.card_bij' (fun x _ => -x) (fun x _ => -x)
    · intros; simp
    · intros; simp
    · intro x hx
      have hp := (mem_filter.mp hx).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change x * (((2*a:ℕ):ZMod d)*x+T)=0 at hp
      push_cast at hp ⊢
      linear_combination hp
    · intro x hx
      have hp := (mem_filter.mp hx).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change -(x:ZMod d)*(((2*a:ℕ):ZMod d)*(-x)+T)=0
      push_cast at hp ⊢
      linear_combination hp
  have hh := zmod_predicate_Ico_discrepancy d P 1 Y
  rw [hcard,affineRoots T hco hd] at hh
  rw [hset]
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc,mul_comm] using hh

def affineSieve (Y r P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := (Finset.Icc 1 Y).image (fun s => s * (2*r*s + T))
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := PrimePairSieve.fiberWeight (Finset.Icc 1 Y) (fun s => s * (2*r*s + T))
  weights_nonneg := fun n => PrimePairSieve.fiberWeight_nonneg _ _ n
  totalMass := (Y : ℝ)
  nu := goldbachSieveDensity (2*r*T)
  nu_mult := goldbachSieveDensity_isMultiplicative (2*r*T)
  nu_pos_of_prime := fun p hp _ => goldbachSieveDensity_prime_pos (2*r*T) p hp
  nu_lt_one_of_prime := fun p hp _ =>
    goldbachSieveDensity_prime_lt_one (2*r*T) p hp (fun _ => ⟨r*T, mul_assoc _ _ _⟩)

theorem affineSieve_totalMass (Y r P : ℕ) (hP : Squarefree P) :
    (affineSieve T Y r P hP).totalMass = (Y : ℝ) := rfl

theorem affineSieve_multSum (Y r P : ℕ) (hP : Squarefree P) (d : ℕ) :
    (affineSieve T Y r P hP).multSum d =
      ((((Finset.Icc 1 Y).filter (fun s => d ∣ s * (2*r*s + T))).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => d ∣ y)

theorem affineSieve_siftedSum (Y r P : ℕ) (hP : Squarefree P) :
    (affineSieve T Y r P hP).siftedSum =
      ((((Finset.Icc 1 Y).filter
        (fun s => P.Coprime (s * (2*r*s + T)))).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => P.Coprime y)

theorem affineSieve_rem (Y r P : ℕ) (hP : Squarefree P) (d : ℕ) :
    (affineSieve T Y r P hP).rem d =
      ((((Finset.Icc 1 Y).filter (fun s => d ∣ s * (2*r*s + T))).card : ℕ) : ℝ) -
        goldbachSieveDensity (2*r*T) d * (Y : ℝ) := by
  rw [BoundingSieve.rem, affineSieve_multSum]
  rfl

theorem cof_normalizer (Y r P z : ℕ) (hP : Squarefree P) :
    SelbergOptimal.normalizer (affineSieve T Y r P hP) z =
      GoldbachSelberg.denominator (2*r*T) P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem cof_denominator_pos (Y r P : ℕ) (hP : Squarefree P) {z : ℕ} (hz : 1 ≤ z) :
    0 < GoldbachSelberg.denominator (2*r*T) P z := by
  rw [← cof_normalizer T Y r P z hP]
  exact SelbergOptimal.normalizer_pos _ hz

theorem cof_rem_bound (Y r P d : ℕ) (hco : Nat.Coprime (2*r) T) 
    (hP : Squarefree P) (hd : Squarefree d) [NeZero d] :
    |(affineSieve T Y r P hP).rem d| ≤ goldbachSieveRootCount (2*r*T) d := by
  rw [affineSieve_rem]
  exact affineDiscrepancy T r Y d hco hd

theorem cof_rem_lcm_bound (Y r P : ℕ) (hco : Nat.Coprime (2*r) T) 
    (hP : Squarefree P) (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(affineSieve T Y r P hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have hsq : Squarefree (Nat.lcm a b) :=
    hP.squarefree_of_dvd (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
  have ha2 := goldbachSieveRootCount_le_two_pow (2*r*T) a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow (2*r*T) b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (goldbachSieveRootCount (2*r*T) (Nat.lcm a b) : ℝ) :=
      cof_rem_bound T Y r P _ hco hP hsq
    _ ≤ (goldbachSieveRootCount (2*r*T) a : ℝ) * goldbachSieveRootCount (2*r*T) b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le (2*r*T) a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

theorem cof_card_le_sifted (Y r P : ℕ) (hco : Nat.Coprime (2*r) T) 
    (hP : Squarefree P) {z : ℕ} (hz : 1 ≤ z) :
    ((((Finset.Icc 1 Y).filter
        (fun s => P.Coprime (s * (2*r*s + T)))).card : ℕ) : ℝ) ≤
      (Y:ℝ) / GoldbachSelberg.denominator (2*r*T) P z +
        (z:ℝ)^2 * (1 + Real.log z)^4 := by
  have he := SelbergOptimal.siftedSum_le_log_error (affineSieve T Y r P hP) hz
    (fun a ha b hb => cof_rem_lcm_bound T Y r P hco hP a ha b hb)
  rw [affineSieve_siftedSum, affineSieve_totalMass, cof_normalizer T Y r P z hP] at he
  exact he

def affinePrimeSet (Y a : ℕ) := (Icc 1 Y).filter (fun r => r.Prime ∧ (2*a*r+T).Prime)

/-- A two-dimensional upper sieve, uniform in the slope of the second form. -/
theorem affine_prime_bound : ∀ᶠ Y : ℕ in atTop, ∀ T a : ℕ, 0 < a → 0 < T → Nat.Coprime (2*a) T →
    (affinePrimeSet T Y a).card * (Real.log Y)^2 ≤
      4114 * CentralSelberg.singular (2*a*T) * Y := by
  filter_upwards [CentralSelberg.scales2,eventually_ge_atTop (3:ℕ)] with Y hY h3
  intro T a ha hT hco
  obtain ⟨y,hy2,_,hlog,herror⟩ := hY
  let P := primorial y
  let D := GoldbachSelberg.denominator (2*a*T) P (y^8)
  let A := affinePrimeSet T Y a
  let S := (Icc 1 Y).filter fun s => P.Coprime (s*(2*a*s+T))
  have hsub : A ⊆ Icc 1 y ∪ S := by
    intro s hs
    obtain ⟨hsI,hsp,hsp'⟩ := mem_filter.mp hs
    by_cases hsy : s ≤ y
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hsI).1,hsy⟩)
    · have big (p : ℕ) (hp : p.Prime) (hy : y<p) : P.Coprime p := by
        apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,primorial_ne_zero y⟩
        change p ∈ (primorial y).primeFactors at hm
        rw [primeFactors_primorial] at hm
        exact hy.not_ge (Nat.mem_primesLE.mp hm).1
      have hle : s ≤ (2*a)*s := Nat.le_mul_of_pos_left _ (by omega)
      exact mem_union_right _ (mem_filter.mpr ⟨hsI,(big s hsp (by omega)).mul_right
        (big _ hsp' (by omega))⟩)
  have hcar : (A.card:ℝ) ≤ y + (S.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp))
  have hz : 1≤y^8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := cof_denominator_pos T Y a P (squarefree_primorial y) hz
  have hsing := CentralSelberg.singular_one_le (2*a*T)
  have hlogpos : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hs := pow_le_pow_left₀ hlogpos hlog 2
  have he := CentralSelberg.euler_mass (2*a*T) y ⟨a*T,mul_assoc _ _ _⟩ (by positivity)
  have hc := CentralSelberg.retained (2*a*T) y ⟨a*T,mul_assoc _ _ _⟩ hy2
  change _ ≤ 2*CentralSelberg.singular (2*a*T)*CentralSelberg.mass (2*a*T) y at he
  change CentralSelberg.mass (2*a*T) y ≤ 2*D at hc
  have hden : (Real.log Y)^2 ≤ 4096*CentralSelberg.singular (2*a*T)*D := by
    nlinarith only [hs,he,mul_le_mul_of_nonneg_left hc (a := CentralSelberg.singular (2*a*T)) (by linarith)]
  have hfirst : ((Y:ℝ)/D)*(Real.log Y)^2 ≤ 4096*CentralSelberg.singular (2*a*T)*Y := by
    calc _ ≤ (Y/D)*(4096*CentralSelberg.singular (2*a*T)*D) := by gcongr
         _ = _ := by field_simp
  have hcount := cof_card_le_sifted T Y a P hco (squarefree_primorial y) hz
  change (S.card:ℝ) ≤ (Y:ℝ)/D + _ at hcount
  change (A.card:ℝ) * _ ≤ _
  have hmass := mul_le_mul_of_nonneg_right (hcar.trans (add_le_add_right hcount (y:ℝ))) (sq_nonneg (Real.log Y))
  have hsave := mul_le_mul_of_nonneg_right hsing (Nat.cast_nonneg (α := ℝ) Y)
  nlinarith only [hmass,hfirst,herror,hsave,mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log Y))]

end
end SmallY.Shift
end

section
open Finset ArithmeticFunction

/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Progressions.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
namespace SmallY.Shift
def GRHInput := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
variable (grh : GRHInput)

noncomputable def primeMass (T N d : ℕ) : ℝ :=
  ∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % 8 = 7 ∧ d ∣ Nat.dist p T),
    Real.log p

private theorem crt_filter {T d : ℕ} (hc : Nat.Coprime 8 d) (ht : Nat.Coprime T d) :
    ∃ a : ℕ, Nat.Coprime a (8 * d) ∧ ∀ p : ℕ,
      (p % 8 = 7 ∧ d ∣ Nat.dist p T) ↔ p % (8 * d) = a % (8 * d) := by
  let a := Nat.chineseRemainder hc 7 T
  have h8 : Nat.Coprime a.val 8 := by
    change Nat.gcd a.val 8 = 1
    rw [a.property.1.gcd_eq]
    decide
  have hd : Nat.Coprime a.val d := by
    change Nat.gcd a.val d = 1
    rw [a.property.2.gcd_eq]
    exact ht
  refine ⟨a.val, Nat.Coprime.mul_right h8 hd, ?_⟩
  intro p
  change _ ↔ p ≡ a.val [MOD 8 * d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  have e : p ≡ a.val [MOD 8] ↔ p % 8 = 7 :=
    ⟨fun h => h.trans a.property.1, fun h => (show p ≡ 7 [MOD 8] from h).trans a.property.1.symm⟩
  have f : p ≡ a.val [MOD d] ↔ p ≡ T [MOD d] :=
    ⟨fun h => h.trans a.property.2, fun h => h.trans a.property.2.symm⟩
  rw [e,f]
  apply and_congr_right
  intro _
  rcases le_total p T with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

theorem primeCorrection {N q a : ℕ} (hN : 1 ≤ N) :
    |(∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p) -
      ∑ k ∈ (range (N+1)).filter (fun k => k % q = a % q), vonMangoldt k| ≤
      2 * Real.sqrt N * Real.log N := by
  classical
  let S := (Ioc 0 N).filter (fun k => k % q = a % q)
  have he : range (N+1) = insert 0 (Ioc 0 N) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hp : (∑ k ∈ (range (N+1)).filter (fun k => k % q = a % q), vonMangoldt k) =
      ∑ k ∈ S, vonMangoldt k := by
    simp only [S, sum_filter, he, sum_insert (by simp : 0 ∉ Ioc 0 N),
      ArithmeticFunction.map_zero, ite_self, zero_add]
  have hset : (Icc 2 N).filter (fun p => p.Prime ∧ p % q = a % q) = S.filter Nat.Prime := by
    ext p
    simp only [S, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h2,hn⟩, hpr, hm⟩
      exact ⟨⟨⟨by omega,hn⟩,hm⟩,hpr⟩
    · rintro ⟨⟨⟨_,hn⟩,hm⟩,hpr⟩
      exact ⟨⟨hpr.two_le,hn⟩,hpr,hm⟩
  have ht : (∑ p ∈ S.filter Nat.Prime, Real.log p) =
      ∑ p ∈ S.filter Nat.Prime, vonMangoldt p :=
    sum_congr rfl fun p hp' => (vonMangoldt_apply_prime (mem_filter.mp hp').2).symm
  rw [hp, hset, ht, abs_sub_comm, ← sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hN : 1 ≤ (N : ℝ)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

include grh
theorem primeMass_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T N d : ℕ, 3 ≤ N → Nat.Coprime 8 d → Nat.Coprime T d →
      |primeMass T N d - (N : ℝ) / (4 * d.totient)| ≤
        C * Real.sqrt N * (Real.log (16 * (d : ℝ) * N)) ^ 2 := by
  obtain ⟨C,hC,HG⟩ := Conjectures.Goldbach.GrhProgressionError grh
  refine ⟨2+C, by positivity, ?_⟩
  intro T N d hN hc ht
  obtain ⟨a,ha,hcrt⟩ := crt_filter hc ht
  have hd : 0 < d := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst d
    norm_num at hc
  have hident : primeMass T N d =
      ∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % (8 * d) = a % (8 * d)), Real.log p := by
    unfold primeMass
    simp_rw [hcrt]
  have hg := HG (8*d) a N (by omega) ha (by omega)
  rw [Nat.totient_mul hc, show Nat.totient 8 = 4 by decide, Nat.cast_mul, Nat.cast_ofNat] at hg
  push_cast at hg
  rw [show 2 * (8 * (d:ℝ)) * N = 16 * (d:ℝ) * N by ring] at hg
  have hnr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnlog : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (N : ℝ) by linarith [Real.exp_one_lt_d9])
  have hlog : Real.log N ≤ Real.log (16 * (d : ℝ) * N) :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith))
  have hs : Real.log N ≤ (Real.log (16 * (d : ℝ) * N)) ^ 2 :=
    hlog.trans (by
      rw [sq]
      exact le_mul_of_one_le_right (by linarith) (hnlog.trans hlog))
  rw [hident]
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((primeCorrection (q := 8*d) (a := a) (by omega : 1 ≤ N)).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))) hg).trans_eq (by ring))

/-- Total error on any set of odd sieve moduli up to the selected level. -/
theorem total_primeMass_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T N D : ℕ, 3 ≤ N → ∀ S : Finset ℕ,
      S ⊆ Icc 1 D → (∀ d ∈ S, Nat.Coprime 8 d ∧ Nat.Coprime T d) →
      ∑ d ∈ S, |primeMass T N d - (N : ℝ) / (4 * d.totient)| ≤
        (D : ℝ) * (C * Real.sqrt N * (Real.log (16 * (D : ℝ) * N)) ^ 2) := by
  obtain ⟨C,hC,h⟩ := primeMass_error grh
  refine ⟨C,hC,?_⟩
  intro T N D hN S hS hc
  let B := C * Real.sqrt N * (Real.log (16 * (D : ℝ) * N)) ^ 2
  have HB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ _d ∈ S, B := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,hD⟩ := mem_Icc.mp (hS hd)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h1
      have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hpos : 1 ≤ 16 * (d : ℝ) * N :=
        one_le_mul_of_one_le_of_one_le (by linarith) hn1
      have hmono : 16 * (d : ℝ) * N ≤ 16 * (D : ℝ) * N := by
        gcongr
      exact (h T N d hN (hc d hd).1 (hc d hd).2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hpos) (Real.log_le_log (by linarith) hmono) 2)
        (by positivity))
    _ = (S.card : ℝ) * B := by simp
    _ ≤ (D : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ HB
      exact_mod_cast (show S.card ≤ D by simpa using card_le_card hS)

open Filter

/-- At every fixed exponent strictly below one half, the total error is
arbitrarily small on the weighted half-dimensional scale. -/
theorem remainder_at_level {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ T D : ℕ, (D : ℝ) ≤ (N : ℝ) ^ (1/2 - δ) →
      ∀ S : Finset ℕ, S ⊆ Icc 1 D → (∀ d ∈ S, Nat.Coprime 8 d ∧ Nat.Coprime T d) →
      ∑ d ∈ S, |primeMass T N d - (N : ℝ) / (4 * d.totient)| ≤
        η * N / Real.sqrt (Real.log N) := by
  obtain ⟨C,hC,h⟩ := total_primeMass_error grh
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (5/2 : ℝ) hδ).bound
      (show 0 < η/(16*C) by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℕ)] with N hN h4
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast h4
  have hn : (0 : ℝ) < N := by linarith
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (N : ℝ) ^ (5/2 : ℝ)‖ ≤ η / (16*C) * ‖(N : ℝ) ^ δ‖ at hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hN
  intro T D hD S hS hc
  by_cases hzero : D = 0
  · subst D
    have hnil : S = ∅ := by simpa using hS
    simp [hnil, show 0 ≤ η * (N:ℝ) / Real.sqrt (Real.log N) by positivity]
  have hdR : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
  have hdN : (D : ℝ) ≤ N := hD.trans ((Real.rpow_le_rpow_of_exponent_le hn1
    (show 1/2 - δ ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have harg : 16 * (D : ℝ) * N ≤ (N : ℝ)^4 := by
    calc 16 * (D : ℝ) * N ≤ (N : ℝ)^2 * N * N := by
          gcongr
          nlinarith
         _ = _ := by ring
  have hlog := Real.log_le_log (show 0 < 16 * (D : ℝ) * N by positivity) harg
  rw [Real.log_pow] at hlog
  have hnon : 0 ≤ Real.log (16 * (D : ℝ) * N) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith) hn1)
  have hh := h T N D (by omega) S hS hc
  have hB : (D:ℝ) * (C * Real.sqrt N * Real.log (16*(D:ℝ)*N)^2) ≤
      (N:ℝ)^(1/2-δ) * (C * Real.sqrt N * (4*Real.log N)^2) := by
    exact mul_le_mul hD (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hlog 2) (by positivity))
      (by positivity) (by positivity)
  have hprod : (N:ℝ)^(1/2-δ) * Real.sqrt N * (N:ℝ)^δ = N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, ← Real.rpow_add hn]
    convert Real.rpow_one (N:ℝ) using 2; ring
  have hscale : (Real.log N)^2 * Real.sqrt (Real.log N) = (Real.log N)^(5/2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add hl]
    norm_num
  apply hh.trans (hB.trans ?_)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
  calc
    _ = (16*C) * ((N:ℝ)^(1/2-δ) * Real.sqrt N) * ((Real.log N)^2 * Real.sqrt (Real.log N)) := by ring
    _ ≤ (16*C) * ((N:ℝ)^(1/2-δ) * Real.sqrt N) * (η / (16*C) * (N:ℝ)^δ) := by
      rw [hscale]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    _ = η * ((N:ℝ)^(1/2-δ) * Real.sqrt N * (N:ℝ)^δ) := by field_simp
    _ = _ := by rw [hprod]

end SmallY.Shift
end

section
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Counting.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
namespace SmallY.Shift
variable (T : ℕ)

open Finset Filter

noncomputable section

def represented (p : ℕ) : Prop := p ≤ T ∨ ∃ a b : ℕ, a ^ 2 + b ^ 2 + T = p

def targetSet (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 N).filter (fun p => p.Prime ∧ p % 8 = 7 ∧ represented T p)

def survivors (N z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 N).filter fun p => p.Prime ∧ p % 8 = 7 ∧
    ∀ q ∈ (Nat.dist p T).primeFactors, q % 4 = 3 → z ≤ q

def weighted (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p

def exceptions (N z : ℕ) : Finset ℕ := by
  classical
  exact (survivors T N z).filter fun p => ¬ represented T p

theorem survivor_weight_le (N z : ℕ) (hN : 4 ≤ N) :
    weighted (survivors T N z) ≤
      ((targetSet T N).card : ℝ) * Real.log N +
        weighted (exceptions T N z) := by
  classical
  let S := survivors T N z
  let G := S.filter (represented T)
  let W := targetSet T N
  have hsub : G ⊆ W := by
    intro p hp
    rcases mem_filter.mp hp with ⟨h,pRep⟩
    change p ∈ survivors T N z at h
    simp only [survivors, mem_filter] at h
    obtain ⟨hI,hp'⟩ := h
    simpa only [W, targetSet, mem_filter] using And.intro hI (And.intro hp'.1 (And.intro hp'.2.1 pRep))
  have hW : weighted G ≤ (G.card : ℝ) * Real.log N := by
    calc weighted G ≤ ∑ _p ∈ G, Real.log N := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h2,hn⟩ := mem_Icc.mp (mem_filter.mp (hsub hp)).1
          exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hn)
         _ = _ := by simp
  have hcount : (G.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hsub
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have he : weighted G + weighted (exceptions T N z) = weighted S :=
    sum_filter_add_sum_filter_not S (represented T) (fun p => Real.log (p : ℝ))
  rw [← he]
  exact add_le_add (hW.trans (mul_le_mul_of_nonneg_right hcount hlog)) le_rfl

/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Survivors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
theorem sifted_cases (hT : T % 8 = 5) {N z p : ℕ} (hpN : p ≤ N) (hp8 : p % 8 = 7)
    (hz : ∀ q ∈ (Nat.dist p T).primeFactors, q % 4 = 3 → z ≤ q)
    (hbound : N / 2 < z ^ 4) :
    represented T p ∨
    ∃ k q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 3 ∧ r % 4 = 3 ∧
      z ≤ q ∧ q < r ∧ (∀ t ∈ k.primeFactors, t % 4 = 1) ∧
      p = 2 * k * q * r + T ∧ k * z ^ 2 ≤ N / 2 := by
  by_cases hpt : p ≤ T
  · exact Or.inl (Or.inl hpt)
  let m := (p - T) / 2
  have hz' : ∀ q ∈ m.primeFactors, q % 4 = 3 → z ≤ q := by
    intro q hq
    apply hz
    have e : Nat.dist p T = 2*m := by unfold Nat.dist m;omega
    rw [e]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _,by unfold m;omega⟩
  have hm : m % 4 = 1 := by dsimp [m]; omega
  have hp : p = 2*m+T := by dsimp [m]; omega
  have hle : m ≤ N/2 := by omega
  rcases IwaniecShift.two_squares_or_bad_semiprime hm hz' (hle.trans_lt hbound) with hgood | hbad
  · obtain ⟨x,y,hxy⟩ := hgood
    obtain ⟨a,b,h⟩ := Nat.sq_add_sq_mul (show 2 = (1 : ℕ)^2 + 1^2 by decide) hxy
    exact Or.inl (Or.inr ⟨a,b,by omega⟩)
  · obtain ⟨r,q,k,hr,hq,hr3,hq3,hzq,hqr,hk,hprod⟩ := hbad
    refine Or.inr ⟨k,q,r,hq,hr,hq3,hr3,hzq,hqr,hk,?_,?_⟩
    · rw [hp,hprod]; ring
    · calc
        k*z^2 ≤ k*(q*r) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul hzq (hzq.trans hqr.le))
        _ = m := by rw [hprod]; ring
        _ ≤ N / 2 := hle


/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Transfer.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
def affinePairs (N z k q : ℕ) : Finset ℕ := by
  classical
  exact (Icc (q+1) (N / (2*k*q))).filter fun r =>
    k*z^2 ≤ N/2 ∧ (∀ t ∈ k.primeFactors, t % 4 = 1) ∧
    q.Prime ∧ q % 4 = 3 ∧ r.Prime ∧ r % 4 = 3 ∧ (2*k*q*r+T).Prime

/-- The cofactor and the smaller prime index the affine prime pairs covering
every exceptional prime. -/
theorem exceptional_cover (hT : T % 8 = 5) (N z : ℕ) (hbound : N/2 < z^4) :
    exceptions T N z ⊆
      ((Icc 1 (N/2)).product (Icc z N)).biUnion (fun kq =>
        (affinePairs T N z kq.1 kq.2).image fun r => 2*kq.1*kq.2*r+T) := by
  classical
  intro p hp
  simp only [exceptions, survivors, mem_filter, mem_Icc] at hp
  obtain ⟨⟨⟨_,hpN⟩,hpp,h8,hz⟩,hnrep⟩ := hp
  rcases sifted_cases T hT hpN h8 hz hbound with h | ⟨k,q,r,hq,hr,hq3,hr3,hzq,hqr,hk,hp,hkz⟩
  · exact False.elim (hnrep h)
  have hk0 : 0 < k := by
    by_contra! he
    have := Nat.eq_zero_of_le_zero he
    subst k
    simp at hp
    omega
  have hqr1 : 1 ≤ q*r := Nat.succ_le_of_lt (Nat.mul_pos hq.pos hr.pos)
  have hkN : k ≤ N/2 := by
    have hh : k ≤ k*(q*r) := Nat.le_mul_of_pos_right _ hqr1
    have hprod : 2*(k*(q*r)) + T = p := by rw [hp]; ring
    omega
  have hd : 0 < 2*k*q := Nat.mul_pos (Nat.mul_pos (by decide) hk0) hq.pos
  have hrN : r ≤ N / (2*k*q) := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  have hqN : q ≤ N := hqr.le.trans (hrN.trans (Nat.div_le_self ..))
  apply mem_biUnion.mpr
  refine ⟨(k,q), mem_product.mpr ⟨mem_Icc.mpr ⟨hk0,hkN⟩,mem_Icc.mpr ⟨hzq,hqN⟩⟩, ?_⟩
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hqr,hrN⟩,hkz,hk,hq,hq3,hr,hr3,hp ▸ hpp⟩,hp.symm⟩

theorem exceptional_weight_le_pairs (hT : T % 8 = 5) (N z : ℕ) (hN : 4 ≤ N) (hbound : N/2 < z^4) :
    weighted (exceptions T N z) ≤
      (∑ kq ∈ (Icc 1 (N/2)).product (Icc z N), ((affinePairs T N z kq.1 kq.2).card : ℝ)) *
        Real.log N := by
  classical
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hcard := (card_le_card (exceptional_cover T hT N z hbound)).trans (card_biUnion_le)
  have hle := hcard.trans (sum_le_sum fun kq _ => card_image_le)
  calc
    _ ≤ ∑ _p ∈ exceptions T N z, Real.log N := by
      apply sum_le_sum
      intro p hp
      simp only [exceptions, survivors, mem_filter, mem_Icc] at hp
      apply Real.log_le_log
      · exact_mod_cast (show 0 < p from lt_of_lt_of_le (by decide : 0 < 2) hp.1.1.1)
      · exact_mod_cast hp.1.1.2
    _ = ((exceptions T N z).card : ℝ) * Real.log N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hl

end
end SmallY.Shift
end

section
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Transfer.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/

namespace SmallY.Shift
open Finset Filter IwaniecShift
variable (T : ℕ)
private def base (N : ℕ) : Finset ℕ :=
  (Icc 2 N).filter fun p => p.Prime ∧ p % 8 = 7

private lemma primeMass_eq (N d : ℕ) : primeMass T N d =
    ∑ p ∈ base N, if d ∣ Nat.dist p T then Real.log p else 0 := by
  classical
  rw [← sum_filter]
  unfold primeMass base
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter]
  tauto

/-- A signed lower-sieve weight loses at most the absolute progression errors
when its divisor masses are replaced by their GRH main terms. -/
theorem weighted_lower_transfer (N z : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ S, |w d| ≤ 1)
    (hminor : ∀ p : ℕ, p.Prime → 2 ≤ p → p ≤ N → p % 8 = 7 →
      (∑ d ∈ S, if d ∣ Nat.dist p T then w d else 0) ≤
        (if p ∈ survivors T N z then (1:ℝ) else 0)) :
    (N:ℝ)/4 * (∑ d ∈ S, w d / d.totient) -
      ∑ d ∈ S, |primeMass T N d - (N:ℝ)/(4*d.totient)| ≤ weighted (survivors T N z) := by
  classical
  have hsub : survivors T N z ⊆ base N := by
    intro p hp
    simp only [survivors, mem_filter] at hp
    exact mem_filter.mpr ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hterm (d : ℕ) (hd : d ∈ S) :
      (N:ℝ)/4 * (w d / d.totient) -
        |primeMass T N d - (N:ℝ)/(4*d.totient)| ≤ w d * primeMass T N d := by
    let err := primeMass T N d - (N:ℝ)/(4*d.totient)
    have hb : -(w d * err) ≤ |err| := calc
      _ ≤ |w d * err| := neg_le_abs _
      _ = |w d| * |err| := abs_mul .. 
      _ ≤ |err| := mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
    dsimp only [err] at hb
    rw [div_mul_eq_div_div] at hb ⊢
    ring_nf at hb ⊢
    linarith only [hb]
  have hex : (∑ d ∈ S, w d * primeMass T N d) =
      ∑ p ∈ base N, (∑ d ∈ S, if d ∣ Nat.dist p T then w d else 0) * Real.log p := by
    simp_rw [primeMass_eq, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d hd
    split_ifs <;> simp
  rw [mul_sum, ← sum_sub_distrib]
  refine (sum_le_sum hterm).trans ?_
  rw [hex]
  calc
    _ ≤ ∑ p ∈ base N, ((if p ∈ survivors T N z then (1 : ℝ) else 0) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,hp',h8⟩ := mem_filter.mp hp
      obtain ⟨h2,hn⟩ := mem_Icc.mp hI
      exact mul_le_mul_of_nonneg_right (hminor p hp' h2 hn h8)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
    _ = weighted (survivors T N z) := by simp [ite_mul, inter_eq_right.mpr hsub, weighted]

/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Semilinear.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/
def inertPrimes (z : ℕ) := (range z).filter fun q => q.Prime ∧ q % 4 = 3

def modulus (z : ℕ) : ℕ := ∏ q ∈ inertPrimes z, q

theorem modulus_ne_zero (z : ℕ) : modulus z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _q hq => (mem_filter.mp hq).2.1.ne_zero

theorem prime_dvd_modulus {z q : ℕ} (hq : q.Prime) :
    q ∣ modulus z ↔ q < z ∧ q % 4 = 3 := by
  unfold modulus
  rw [hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r,hr,hqr⟩
    obtain ⟨hrz,hrp,hr3⟩ := mem_filter.mp hr
    have he := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    exact he ▸ And.intro (mem_range.mp hrz) hr3
  · rintro ⟨hz,h3⟩
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr hz,hq,h3⟩,dvd_rfl⟩

private def moduli (D z : ℕ) := (modulus z).divisors.filter (· ≤ D)

noncomputable def lowerMain (D z : ℕ) : ℝ :=
  ∑ d ∈ moduli D z, Rosser.betaSieveLower 1 D d / (d.totient : ℝ)

private theorem minorant (ht : T % 8 = 5) {D z p N : ℕ} (hD : 1 < D) (hz : z ≤ D)
    (hpp : p.Prime) (hpN : p ≤ N) (hp8 : p % 8 = 7) :
    (∑ d ∈ moduli D z, if d ∣ Nat.dist p T then Rosser.betaSieveLower 1 D d else 0) ≤
      (if p ∈ survivors T N z then (1:ℝ) else 0) := by
  classical
  let m := Nat.dist p T
  let g := Nat.gcd m (modulus z)
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero z) (Nat.gcd_dvd_right ..)
  have hm : m ≠ 0 := by dsimp [m,Nat.dist];omega
  have hset : (moduli D z).filter (fun d => d ∣ m) = g.divisors.filter (· ≤ D) := by
    ext d
    simp only [moduli,mem_filter,Nat.mem_divisors,modulus_ne_zero, hg,ne_eq,not_false_eq_true,
      and_true,g,Nat.dvd_gcd_iff]
    tauto
  have hsupp : ∑ d ∈ g.divisors.filter (· ≤ D), Rosser.betaSieveLower 1 D d =
      ∑ d ∈ g.divisors, Rosser.betaSieveLower 1 D d := by
    apply sum_subset (filter_subset ..)
    intro d hd hdnot
    have hgt : D < d := by simpa [hd] using hdnot
    apply Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD)
    · intro q hq
      have hdiv : q ∣ modulus z := (Nat.dvd_of_mem_primeFactors hq).trans
        ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right ..))
      exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdiv).1.trans_le hz
    · exact_mod_cast hgt.le
  have hsurv : g = 1 ↔ p ∈ survivors T N z := by
    simp only [survivors,mem_filter,mem_Icc]
    constructor
    · intro h
      refine ⟨⟨hpp.two_le,hpN⟩,hpp,hp8,?_⟩
      intro q hq h3
      by_contra! hz'
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hgq : q ∣ g := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq)
        ((prime_dvd_modulus hqp).mpr ⟨hz',h3⟩)
      exact hqp.not_dvd_one (h ▸ hgq)
    · intro h
      by_contra hg1
      obtain ⟨q,hq,hqm,hqP⟩ := Nat.Prime.not_coprime_iff_dvd.mp
        (show ¬ Nat.Coprime m (modulus z) from hg1)
      obtain ⟨hlt,h3⟩ := (prime_dvd_modulus hq).mp hqP
      exact hlt.not_ge (h.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hqm,hm⟩) h3)
  change (∑ d ∈ moduli D z, if d ∣ m then _ else _) ≤ _
  rw [← sum_filter, hset, hsupp]
  simpa only [← hsurv] using Rosser.betaSieveLower_isLowerSieveWeights 1 D g

/-- The explicit semilinear lower main term controls the actual shifted primes,
uniformly over all cutoffs up to every fixed level below one half. -/
def clean (u : ℕ) := u % 8 = 5 ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬p ∣ u

theorem lowerMain_transfer (grh : GRHInput) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ T D z : ℕ, clean T → 1 < D → z ≤ D → (D : ℝ) ≤ (N : ℝ) ^ (1/2-δ) →
      (N:ℝ)/4 * lowerMain D z - η*N / Real.sqrt (Real.log N) ≤ weighted (survivors T N z) := by
  filter_upwards [remainder_at_level grh hδ hη] with N hN
  intro T D z hT hD hz hlevel
  have hS : moduli D z ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨hd,hD'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
      (Nat.pos_of_ne_zero (modulus_ne_zero _)),hD'⟩
  have hc : ∀ d ∈ moduli D z, Nat.Coprime 8 d := by
    intro d hd
    by_contra hc
    obtain ⟨q,hq,hq8,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqP := hqd.trans (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h3 := ((prime_dvd_modulus hq).mp hqP).2
    have hq2 : q = 2 := by
      have hpow : q ∣ 2^3 := hq8
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow)
    omega
  have hb := weighted_lower_transfer T N z (moduli D z) (Rosser.betaSieveLower 1 D)
    (fun d _ => Rosser.abs_rosserWeightsMinus_le_one _ d)
    (fun _ hp _ hpN h8 => minorant T hT.1 hD hz hp hpN h8)
  have hc' : ∀ d ∈ moduli D z, Nat.Coprime 8 d ∧ Nat.Coprime T d := by
    intro d hd
    refine ⟨hc d hd,?_⟩
    by_contra h
    obtain ⟨p,hp,hpT,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hT.2 p hp ((prime_dvd_modulus hp).mp
      (hpd.trans (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)).2 hpT
  exact (sub_le_sub_left (hN T D hlevel _ hS hc') _).trans hb

end SmallY.Shift
end

section
/- Adapted for arbitrary shifts from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Selberg.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The upstream Selberg module credits OpenAI, openai/math, Apache License 2.0. -/

namespace SmallY.Upper
open Finset IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337 IwaniecShift.Selberg.CentralSelberg
noncomputable section

def full (n P : ℕ) : ℝ := ∏ p ∈ P.primeFactors, (1+wgt n p)

theorem restricted_sum (n P z : ℕ) (hP : Squarefree P) :
    GoldbachSelberg.denominator n P z =
      ∑ t ∈ P.primeFactors.powerset, if index t ≤ z then weight n t else 0 := by
  classical
  have prime (t : Finset ℕ) (ht : t∈P.primeFactors.powerset) : ∀ p∈t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)
  have hfac (t : Finset ℕ) (ht : t∈P.primeFactors.powerset) :
      (index t).primeFactors=t := Nat.primeFactors_prod (prime t ht)
  have hmap : P.divisors = P.primeFactors.powerset.image index := by
    ext d
    constructor
    · intro hd
      have hsq := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · rintro hd
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd P),hP.ne_zero⟩
  unfold GoldbachSelberg.denominator
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh => (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, index, (goldbachSieveDensity_isMultiplicative n).map_prod_of_prime t (prime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

theorem retained_restricted (n y P : ℕ) (hP : Squarefree P) (hp : P.primeFactors ⊆ y.primesLE) (hn : 2∣n) (hy : 2≤y) :
    full n P ≤ 2 * GoldbachSelberg.denominator n P (y^8) := by
  let T := P.primeFactors.powerset
  let W := weight n
  let D := GoldbachSelberg.denominator n P (y^8)
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp))).le
  have total : (∑ t ∈ T, W t) = full n P := (Finset.prod_one_add _).symm
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y^8 < index t then W t else 0)*(8*Real.log y) ≤ W t*Real.log (index t) := by
    have hip : 0 < index t := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log (show (0:ℝ) < ((y^8:ℕ):ℝ) by positivity) (show ((y^8:ℕ):ℝ) ≤ index t by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := powerset_moment P.primeFactors (wgt n) (fun p => Real.log (p:ℝ))
    (fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primeFactors hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t∈T) :
      Real.log (index t) = ∑ p ∈ t, Real.log (p:ℝ) := by
    unfold index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)).ne_zero
  have bound : (∑ p ∈ P.primeFactors, wgt n p/(1+wgt n p)*Real.log p) ≤ 4*Real.log y := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors, 2*(Real.log p/p) := by
        refine sum_le_sum fun p hp => ?_
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpP.one_le)
        rw [wgt_ratio n hn p hpP]
        unfold rho
        rw [goldbachSieveDensity_prime n p hpP]
        split <;> ring_nf <;> first | rfl | nlinarith [mul_nonneg hlog (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ _))]
      _ ≤ ∑ p ∈ y.primesLE, 2*(Real.log p/p) := by
        apply sum_le_sum_of_subset_of_nonneg hp
        intro p _ _
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      _ ≤ _ := by rw [←Finset.mul_sum]; linarith [weighted_harmonic y (by omega)]
  have hmass : 0 ≤ full n P := Finset.prod_nonneg (fun p hp => by
    linarith [wgt_pos n hn p (Nat.prime_of_mem_primeFactors hp)])
  have moment : (∑ t ∈ T, W t*Real.log (index t)) ≤ full n P * (4*Real.log y) := by
    calc
      _ = ∑ t ∈ P.primeFactors.powerset, (∏ p ∈ t, wgt n p)*(∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t ht => by rw [hsumlog t ht]; rfl)
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ t ∈ T, if y^8 < index t then W t else 0) = full n P - D := by
    rw [← total, show D = _ from restricted_sum n P (y^8) hP, ← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro t _; by_cases h : index t ≤ y^8 <;> simp [h,not_lt.mpr,lt_of_not_ge,W]
  have hh := (sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  change full n P ≤ 2*D
  apply (le_of_mul_le_mul_right (a := Real.log y) ?_ hl)
  linarith only [hh]


end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset
open scoped Classical
noncomputable section

def hit (u q x : ℕ) := x ≡ u [MOD q] ∧ ¬x ≡ u [MOD q^2]
def foul (b c q x : ℕ) := hit b q x ∨ hit c q x
def valid (b c q : ℕ) := q.Prime ∧ q % 4 = 3 ∧ ¬q ∣ b ∧ ¬q ∣ c ∧
  (b=c ∨ ¬b ≡ c [MOD q])
def good (b c d : ℕ) := ∀ q ∈ d.primeFactors, valid b c q
def pattern (b c d x : ℕ) := ∀ q ∈ d.primeFactors, foul b c q x
def roots (b c d : ℕ) := (range (d^2)).filter fun x => pattern b c d x
def model (b c : ℕ) : ℕ := if b=c then 0 else 2

lemma hit_congr {u q x y : ℕ} (h : x ≡ y [MOD q^2]) : hit u q x ↔ hit u q y := by
  have h' := h.of_dvd (dvd_pow_self q (by decide : 2≠0))
  exact and_congr ⟨h'.symm.trans, h'.trans⟩ (not_congr ⟨h.symm.trans,h.trans⟩)

lemma pattern_congr {b c d x y : ℕ} (h : x ≡ y [MOD d^2]) :
    pattern b c d x ↔ pattern b c d y := by
  unfold pattern
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  have h' := h.of_dvd (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq) 2)
  exact or_congr (hit_congr h') (hit_congr h')

lemma pattern_mul {b c d e x : ℕ} (hd : 0<d) (he : 0<e) :
    pattern b c (d*e) x ↔ pattern b c d x ∧ pattern b c e x := by
  simp only [pattern,Nat.primeFactors_mul hd.ne' he.ne',mem_union]
  grind

lemma roots_mul (b c : ℕ) {d e : ℕ} (hd : 0<d) (he : 0<e) (h : d.Coprime e) :
    (roots b c (d*e)).card = (roots b c d).card * (roots b c e).card := by
  have hd2 : 0<d^2 := by positivity
  have he2 : 0<e^2 := by positivity
  have hco := (h.pow_left 2).pow_right 2
  rw [← card_product]
  apply card_bij' (fun x _ => (x % (d^2),x % (e^2)))
    (fun v _ => (Nat.chineseRemainder hco v.1 v.2).val)
  · intro x hx
    obtain ⟨hx1,hx2⟩ := (pattern_mul hd he).mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd2),
      (pattern_congr (Nat.mod_modEq _ _)).mpr hx1⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he2),
      (pattern_congr (Nat.mod_modEq _ _)).mpr hx2⟩⟩
  · intro x hx
    let y := Nat.chineseRemainder hco (x % d^2) (x % e^2)
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨y.property.1.trans (Nat.mod_modEq _ _),y.property.2.trans (Nat.mod_modEq _ _)⟩
    have hx' := mem_range.mp (mem_filter.mp hx).1
    rw [mul_pow] at hx'
    exact hh.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul hco _ _ hd2.ne' he2.ne') hx'
  · intro v hv
    let x := Nat.chineseRemainder hco v.1 v.2
    obtain ⟨ha,hb⟩ := mem_product.mp hv
    exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)))
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp hv
    let x := Nat.chineseRemainder hco v.1 v.2
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by rw [mul_pow];exact Nat.chineseRemainder_lt_mul hco _ _ hd2.ne' he2.ne'),
      (pattern_mul hd he).mpr ⟨(pattern_congr x.property.1).mpr (mem_filter.mp ha).2,
        (pattern_congr x.property.2).mpr (mem_filter.mp hb).2⟩⟩

end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset IwaniecShift.Selberg.OAI.Problem337
open scoped Classical
noncomputable section

lemma hit_count {q : ℕ} (u : ℕ) (hq : 0<q) :
    ((range (q^2)).filter fun x => hit u q x).card = q-1 := by
  let F := (range (q^2)).filter fun x => x ≡ u [MOD q]
  have hf : F.card = q := by
    have he : F = (range q).image (fun i => u % q+q*i) := by
      ext x
      simp only [F,mem_image,mem_filter,mem_range]
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨x/q,(Nat.div_lt_iff_lt_mul hq).mpr (by simpa [sq] using hx),
          by rw [← (show x % q=u % q from h), Nat.mod_add_div]⟩
      · rintro ⟨i,hi,rfl⟩
        refine ⟨?_,by simp [Nat.ModEq]⟩
        have hl := Nat.mul_le_mul_left q (show i+1≤q by omega)
        nlinarith [Nat.mod_lt u hq]
    rw [he,card_image_of_injective _ (by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)),card_range]
  have hx : u % (q^2) ∈ F := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    (Nat.mod_modEq _ _).of_dvd (dvd_pow_self _ (by decide : 2≠0))⟩
  have hs : ((range (q^2)).filter fun x => hit u q x) = F.erase (u % (q^2)) := by
    ext x
    rw [mem_filter,mem_erase]
    simp only [mem_range,F,mem_filter,hit]
    by_cases h : x < q^2
    · simp [h,Nat.ModEq,Nat.mod_eq_of_lt h,and_comm]
    · simp [h]
  rw [hs,card_erase_of_mem hx,hf]

lemma roots_prime {b c q : ℕ} (hv : valid b c q) :
    (roots b c q).card = goldbachSieveRootCount (model b c) q * (q-1) := by
  obtain ⟨hp,h3,_,_,hn⟩ := hv
  have h2 : ¬ q ∣ 2 := by intro h;have := Nat.le_of_dvd (by decide : 0<2) h;omega
  have : NeZero q := ⟨hp.ne_zero⟩
  rw [goldbachSieveRootCount_prime _ _ hp]
  simp only [roots,pattern,hp.primeFactors,mem_singleton,forall_eq,foul]
  by_cases h : b=c
  · subst b
    simp [model,hit_count c hp.pos]
  have hh := hn.resolve_left h
  rw [filter_or,card_union_of_disjoint]
  · simp only [hit_count b hp.pos,hit_count c hp.pos,model,ite_eq_right h,ite_eq_right h2,two_mul]
  · refine disjoint_left.mpr ?_
    intro x hx hy
    exact hh ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1)

lemma coprime_root {b c d x : ℕ} (hg : good b c d) (h : pattern b c d x)
    (hd : 0<d) : x.Coprime (d^2) := by
  apply Nat.Coprime.pow_right
  by_contra hn
  obtain ⟨q,hq,hx,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hm := Nat.mem_primeFactors.mpr ⟨hq,hqd,hd.ne'⟩
  obtain ⟨_,_,hb,hc,_⟩ := hg q hm
  rcases h q hm with e|e
  · exact hb (Nat.dvd_of_mod_eq_zero (Eq.trans e.1.symm (Nat.mod_eq_zero_of_dvd hx)))
  · exact hc (Nat.dvd_of_mod_eq_zero (Eq.trans e.1.symm (Nat.mod_eq_zero_of_dvd hx)))
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337
open scoped Classical
noncomputable section

def inert (y : ℕ) := (Ioc 2 y).filter fun p => p.Prime ∧ p % 4 = 3
def pool (b c y : ℕ) := (inert y).filter (valid b c)
def modP (b c y : ℕ) := ∏ q ∈ pool b c y, q

lemma pool_inc (b c y : ℕ) : pool b c y ⊆ y.primesLE := by
  intro q hq
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp h1).1).2,h2.1⟩

lemma modP_sq (b c y : ℕ) : Squarefree (modP b c y) := by
  apply (squarefree_primorial y).squarefree_of_dvd
  exact prod_dvd_prod_of_subset _ _ _ (pool_inc b c y)

lemma modP_factors (b c y : ℕ) : (modP b c y).primeFactors = pool b c y :=
  Nat.primeFactors_prod fun _q hq => (mem_filter.mp hq).2.1

def mark (b c y x : ℕ) := ∏ q ∈ (pool b c y).filter (fun q => foul b c q x), q

lemma mark_factors (b c y x : ℕ) :
    (mark b c y x).primeFactors = (pool b c y).filter (fun q => foul b c q x) :=
  Nat.primeFactors_prod fun _q hq => (mem_filter.mp (mem_filter.mp hq).1).2.1

lemma mark_dvd (b c y x : ℕ) : mark b c y x ∣ modP b c y :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma mark_spec {b c y d : ℕ} (h : d ∣ modP b c y) (x : ℕ) :
    d ∣ mark b c y x ↔ pattern b c d x := by
  have hP := modP_sq b c y
  have hs := hP.squarefree_of_dvd h
  have hn := (hP.squarefree_of_dvd (mark_dvd b c y x)).ne_zero
  constructor
  · intro hd q hq
    have he := Nat.primeFactors_mono hd hn hq
    rw [mark_factors] at he
    exact (mem_filter.mp he).2
  · intro hx
    have hi := Nat.primeFactors_mono h hP.ne_zero
    rw [modP_factors] at hi
    have hm : d.primeFactors ⊆ (pool b c y).filter (fun q => foul b c q x) :=
      fun q hq => mem_filter.mpr ⟨hi hq,hx q hq⟩
    exact (Nat.prod_primeFactors_of_squarefree hs) ▸
      (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hm)

def primes (N : ℕ) := (Icc 2 N).filter Nat.Prime
def wt (b c y N r : ℕ) := ∑ p ∈ primes N, if mark b c y p=r then Real.log p else 0
lemma model_even (b c : ℕ) : 2 ∣ model b c := by unfold model;split <;> simp

def sieve (b c y N : ℕ) : BoundingSieve where
  support := (primes N).image (mark b c y)
  prodPrimes := modP b c y
  prodPrimes_squarefree := modP_sq b c y
  weights := wt b c y N
  weights_nonneg := by
    intro r
    apply sum_nonneg
    intro p _
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  totalMass := N
  nu := goldbachSieveDensity (model b c)
  nu_mult := goldbachSieveDensity_isMultiplicative _
  nu_pos_of_prime := fun p hp _ => goldbachSieveDensity_prime_pos _ p hp
  nu_lt_one_of_prime := fun p hp _ => goldbachSieveDensity_prime_lt_one _ p hp
    (fun _ => model_even _ _)

lemma weight_sum (b c y N : ℕ) (R : ℕ → Prop) [DecidablePred R] :
    (∑ r ∈ (sieve b c y N).support, if R r then (sieve b c y N).weights r else 0) =
      ∑ p ∈ primes N, if R (mark b c y p) then Real.log p else 0 := by
  change (∑ r ∈ (primes N).image (mark b c y), if R r then wt b c y N r else 0) = _
  have e (r : ℕ) : (if R r then wt b c y N r else 0) =
      ∑ p ∈ primes N, if R r then (if mark b c y p=r then Real.log p else 0) else 0 := by
    by_cases h : R r <;> simp [h,wt]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_eq_single_of_mem (mark b c y p) (mem_image_of_mem _ hp)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]

lemma mult_sum {b c y d : ℕ} (hd : d ∣ modP b c y) (N : ℕ) :
    (sieve b c y N).multSum d =
      ∑ p ∈ primes N, if pattern b c d p then Real.log p else 0 := by
  rw [BoundingSieve.multSum,weight_sum b c y N (fun r => d ∣ r)]
  simp only [mark_spec hd]
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset Real IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337 IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def deg (b c : ℕ) := if b=c then 1 else 2
def avoids (b c t : ℕ) := 0<t ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬valid b c p → p ∣ t

lemma deg_pos (b c : ℕ) : 1 ≤ deg b c := by unfold deg;split <;> omega
lemma deg_le (b c : ℕ) : deg b c ≤ 2 := by unfold deg;split <;> omega

lemma local_exp {x : ℝ} (hx : x<1) : Real.exp x ≤ 1 + x*(1-x)⁻¹ := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have he : Real.exp x*(1-x) ≤ 1 := by
    apply le_trans _ (mul_inv_cancel₀ (Real.exp_pos x).ne').le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [←div_eq_mul_inv]
  field_simp
  nlinarith

lemma local_mass {b c p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    Real.exp (1/(p:ℝ)) ^ deg b c ≤ 1+wgt (model b c) p := by
  have h2 : ¬p ∣ 2 := by intro e;have := Nat.le_of_dvd (by decide : 0<2) e;omega
  have he : (deg b c:ℝ)*(1/p) = rho (model b c) p := by
    rw [rho,goldbachSieveDensity_prime _ _ hp]
    by_cases e : b=c <;> simp [model,deg,e,h2]
    ring
  rw [← Real.exp_nat_mul,he]
  exact local_exp (rho_bounds _ (model_even b c) _ hp).2

lemma inactive {p : ℕ} (hp : 2<p) :
    Real.exp (1/(p:ℝ)) ≤ 1+1/((p:ℝ)-2) := by
  have h : (2:ℝ)<p := by exact_mod_cast hp
  have h1 : (0:ℝ)<p-1 := by linarith
  have h2 : (0:ℝ)<p-2 := by linarith
  have h0 : (0:ℝ)<p := by linarith
  have hv : 1/(p:ℝ)<1 := (div_lt_one h0).mpr (by linarith)
  apply (local_exp hv).trans
  have e : 1/(p:ℝ)*(1-1/(p:ℝ))⁻¹ = 1/((p:ℝ)-1) := by
    rw [←div_eq_mul_inv]
    apply (div_eq_iff (by linarith : 1-1/(p:ℝ)≠0)).mpr
    field_simp
  rw [e]
  gcongr
  linarith

lemma full_lower {b c t : ℕ} (ha : avoids b c t) (y : ℕ) :
    (Real.exp (∑ p ∈ inert y, 1/(p:ℝ))) ^ deg b c ≤
      full (model b c) (modP b c y) * (singular t)^2 := by
  let S := pool b c y
  let A := inert y \ S
  have hs : S ⊆ inert y := filter_subset _ _
  have hA : A ⊆ t.primeFactors.filter (fun p => 2<p) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨h3,h4,h5⟩ := mem_filter.mp h1
    have hd := ha.2 p h4 h5 (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h4,hd,ha.1.ne'⟩,(mem_Ioc.mp h3).1⟩
  have hbad : (∏ p ∈ A, Real.exp (1/(p:ℝ))) ≤ singular t := by
    apply le_trans (prod_le_prod₀ (s:=A) (fun p _ => (Real.exp_pos (1/(p:ℝ))).le)
      (fun p hp => inactive (mem_filter.mp (hA hp)).2))
    unfold singular
    rw [←prod_sdiff hA]
    apply le_mul_of_one_le_left
    · apply prod_nonneg
      intro p hp
      have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (hA hp)).2
      positivity
    · apply one_le_prod₀
      intro p hp
      have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2
      linarith [show 0≤1/((p:ℝ)-2) by positivity]
  have hgood : (∏ p ∈ S, Real.exp (1/(p:ℝ))) ^ deg b c ≤ full (model b c) (modP b c y) := by
    rw [full,modP_factors,←prod_pow]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    exact local_mass (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1
  rw [Real.exp_sum,←prod_sdiff hs,mul_comm,mul_pow]
  exact mul_le_mul hgood ((pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hbad _).trans
    (pow_le_pow_right₀ (singular_one_le t) (deg_le b c))) (by positivity) (by
      exact le_trans (by positivity) hgood)

end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset IwaniecShift.Selberg.OAI.Problem337
open scoped Classical
noncomputable section

lemma root_density {b c d : ℕ} (hd : Squarefree d) (hg : good b c d) :
    (roots b c d).card * d = goldbachSieveRootCount (model b c) d * (d^2).totient := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hd.ne_zero rfl).elim
  | one => simp [roots,pattern]
  | prime_pow p n hp hn =>
    have e : n=1 := by
      by_contra! hh
      have h : p*p ∣ p^n := by rw [←sq];exact pow_dvd_pow p (by omega)
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p h))
    rw [e,pow_one] at hg ⊢
    rw [roots_prime (hg p (by simp [hp.primeFactors])),Nat.totient_prime_pow hp (by decide : 0<2)]
    norm_num
    ring
  | coprime x y hx hy h ih jh =>
    have ha : Squarefree x := hd.squarefree_of_dvd (dvd_mul_right _ _)
    have hb : Squarefree y := hd.squarefree_of_dvd (dvd_mul_left _ _)
    have hh : good b c x ∧ good b c y := by
      simp only [good,Nat.primeFactors_mul ha.ne_zero hb.ne_zero,mem_union] at hg ⊢
      grind
    rw [roots_mul _ _ (by omega) (by omega) h, goldbachSieveRootCount_mul _ _ _ h,
      mul_pow,Nat.totient_mul ((h.pow_left 2).pow_right 2),mul_mul_mul_comm,
      ih ha hh.1,jh hb hh.2]
    ring

lemma inert_dvd {q v w : ℕ} (hp : q.Prime) (h3 : q % 4 = 3)
    (h : q ∣ v^2+w^2) : q^2 ∣ v^2+w^2 := by
  have : Fact q.Prime := ⟨hp⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at e
  have hv : q ∣ v := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    by_contra hh
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hh (eq_neg_of_add_eq_zero_left e) h3
  have hw : q ∣ w := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    by_contra hh
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hh (eq_neg_of_add_eq_zero_right e) h3
  exact dvd_add (pow_dvd_pow_of_dvd hv _) (pow_dvd_pow_of_dvd hw _)

lemma no_hit {q b x : ℕ} (hp : q.Prime) (h3 : q % 4 = 3)
    (hr : ∃ z w : ℕ, b+z^2+w^2=x) : ¬ hit b q x := by
  obtain ⟨z,w,rfl⟩ := hr
  rw [add_assoc]
  rintro ⟨h,hn⟩
  have hl : b≤b+(z^2+w^2) := by omega
  have he := (Nat.modEq_iff_dvd' hl).mp h.symm
  apply hn
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' hl,Nat.add_sub_cancel_left]
  exact inert_dvd hp h3 (by simpa using he)
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset IwaniecShift.Selberg.OAI.Problem337 SmallY.Shift
open scoped Classical
noncomputable section

def residueMass (q r N : ℕ) :=
  ∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % q = r % q), Real.log p

lemma mass_partition {b c y d : ℕ} (hd : d ∣ modP b c y) (N : ℕ) :
    (sieve b c y N).multSum d =
      ∑ r ∈ roots b c d, residueMass (d^2) r N := by
  have h0 := ((modP_sq b c y).squarefree_of_dvd hd).ne_zero
  rw [mult_sum hd]
  have e (r : ℕ) : residueMass (d^2) r N =
      ∑ p ∈ primes N, if p % (d^2) = r % (d^2) then Real.log p else 0 := by
    rw [←sum_filter]
    simp [residueMass,primes,filter_filter]
  simp_rw [e]
  rw [sum_comm (s:=roots b c d)]
  apply sum_congr rfl
  intro p _
  have e' (r : ℕ) (hr : r ∈ roots b c d) :
      (if p % (d^2) = r % (d^2) then Real.log p else 0) =
      (if p % (d^2) = r then Real.log p else 0) := by
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
  rw [sum_congr rfl e',sum_ite_eq]
  simp only [roots,mem_filter,mem_range,Nat.mod_lt p (show 0<d^2 by positivity),true_and]
  simp only [pattern_congr (b:=b) (c:=c) (d:=d) (Nat.mod_modEq p _)]

lemma grh_uniform (grh : GRHInput) :
    ∃ C : ℝ, 0<C ∧ ∀ N d r : ℕ, 3≤N → 0<d → d≤N → r.Coprime (d^2) →
      |residueMass (d^2) r N - (N:ℝ)/(d^2).totient| ≤ C * Real.sqrt N * (Real.log N)^2 := by
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.GrhProgressionError grh
  refine ⟨2+16*C,by positivity,?_⟩
  intro N d r hN hd hdN hr
  have h := H (d^2) r N (by positivity) hr (by omega)
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (N:ℝ) by linarith [Real.exp_one_lt_d9])
  have hu : 2*((d^2:ℕ):ℝ)*N ≤ (N:ℝ)^4 := by
    push_cast
    have hdn : (d:ℝ)≤N := by exact_mod_cast hdN
    calc
      _ ≤ (N:ℝ)*N^2*N := by gcongr;linarith
      _ = _ := by ring
  have hw := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hw
  have hh : 0 ≤ Real.log (2*((d^2:ℕ):ℝ)*N) := by
    apply Real.log_nonneg
    push_cast
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  apply (abs_sub_le _ _ _).trans ((add_le_add (primeCorrection (a:=r) (q:=d^2) (by omega : 1≤N)) h).trans ?_)
  have ht := pow_le_pow_left₀ hh hw 2
  norm_num at ht ⊢
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0≤C*Real.sqrt N),
    mul_le_mul_of_nonneg_left (show Real.log N≤(Real.log N)^2 by nlinarith) (Real.sqrt_nonneg (N:ℝ))]

end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337 SmallY.Shift
open scoped Classical
noncomputable section

lemma rem_uniform (grh : GRHInput) :
    ∃ C : ℝ, 0<C ∧ ∀ N b c y d : ℕ, 3≤N → d ∣ modP b c y → d≤N →
      |(sieve b c y N).rem d| ≤ (d:ℝ)^2 * (C * Real.sqrt N * (Real.log N)^2) := by
  obtain ⟨C,hC,H⟩ := grh_uniform grh
  refine ⟨C,hC,?_⟩
  intro N b c y d hN hd hdn
  have hs := (modP_sq b c y).squarefree_of_dvd hd
  have hd' : 0<d := Nat.pos_of_ne_zero hs.ne_zero
  have hg : good b c d := by
    have h := Nat.primeFactors_mono hd (modP_sq b c y).ne_zero
    rw [modP_factors] at h
    exact fun q hq => (mem_filter.mp (h hq)).2
  have hc := root_density hs hg
  have hphi := Nat.totient_pos.mpr (show 0<d^2 by positivity)
  have he : (sieve b c y N).nu d * (sieve b c y N).totalMass =
      ∑ _r ∈ roots b c d, (N:ℝ)/(d^2).totient := by
    change goldbachSieveDensity (model b c) d * (N:ℝ) = _
    rw [goldbachSieveDensity_apply,sum_const,nsmul_eq_mul]
    have hcr : ((roots b c d).card:ℝ)*d =
        (goldbachSieveRootCount (model b c) d:ℝ)*(d^2).totient := by exact_mod_cast hc
    field_simp
    nlinarith only [hcr]
  rw [BoundingSieve.rem,mass_partition hd,he,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun r hr => H N d r hN hd' hdn
    (coprime_root hg (mem_filter.mp hr).2 hd'))).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (roots b c d).card ≤ d^2 from (card_filter_le _ _).trans (card_range _).le)

lemma coarse_sieve (s : BoundingSieve) (z : ℕ) (hz : 1≤z) {E : ℝ} (he : 0≤E)
    (hr : ∀ d : ℕ, d ∣ s.prodPrimes → d≤z^2 → |s.rem d| ≤ (d:ℝ)^2 * E) :
    s.siftedSum ≤ s.totalMass / SelbergOptimal.normalizer s z + (z:ℝ)^6 * E := by
  let f := SelbergOptimal.optimalWeight s z
  apply (SelbergOptimal.siftedSum_le s hz).trans
  apply add_le_add le_rfl
  apply (SelbergError.errSum_lambdaSquared_le s f).trans
  let S := s.prodPrimes.divisors.filter (·≤z)
  have hw (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) : |f d| ≤ 1 := by
    unfold f
    rw [SelbergOptimal.optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
    convert SelbergOptimal.abs_normalized_complement_le_one s hz (Nat.dvd_of_mem_divisors hd) using 1
    unfold SelbergOptimal.complementNormalizer
    congr 1
    ring
  have hS : S.card ≤ z := by
    have hsub : S ⊆ Icc 1 z := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
    simpa using card_le_card hsub
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, if a≤z then
          (∑ b ∈ s.prodPrimes.divisors, if b≤z then (z:ℝ)^4*E else 0) else 0 := by
      refine sum_le_sum fun a ha => ?_
      by_cases h : a≤z
      · rw [ite_eq_left h]
        refine sum_le_sum fun b hb => ?_
        by_cases h' : b≤z
        · rw [ite_eq_left h']
          have h1 := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
          have h2 := (Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)).trans (show a*b ≤ z^2 by rw [sq];gcongr)
          apply (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hw a ha)).trans (hw b hb))).trans
          apply (hr _ h1 h2).trans
          apply mul_le_mul_of_nonneg_right _ he
          exact_mod_cast (Nat.pow_le_pow_left h2 2).trans_eq (by ring)
        · simp [f,SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge h'),h']
      · simp [f,SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge h),h]
    _ = (S.card:ℝ)^2*((z:ℝ)^4*E) := by
      simp only [←sum_filter,sum_const,nsmul_eq_mul,S];ring
    _ ≤ _ := by
      rw [show (z:ℝ)^6*E=(z:ℝ)^2*((z:ℝ)^4*E) by ring]
      gcongr
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset Real IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337 IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def Mertens := ∃ C : ℝ, 0<C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
  |(∑ p ∈ (Ioc m n).filter (fun p => p.Prime ∧ p % 4 = 3), (1:ℝ)/p)
     - (Real.log (Real.log n) - Real.log (Real.log m))/2| ≤ C / Real.log m

lemma mertens_lower (h : Mertens) :
    ∃ K : ℝ, 1≤K ∧ ∀ y : ℕ, 2≤y →
      Real.sqrt (Real.log y) ≤ K * Real.exp (∑ p ∈ inert y, 1/(p:ℝ)) := by
  obtain ⟨C,hC,h⟩ := h
  let B := C/Real.log 2 + Real.log (Real.log 2)/2
  refine ⟨max 1 (Real.exp B),le_max_left _ _,?_⟩
  intro y hy
  have hh := (abs_le.mp (h 2 y (by decide) hy)).1
  have hl : Real.log (Real.log y)/2 ≤ B + (∑ p ∈ inert y,1/(p:ℝ)) := by
    dsimp [B,inert]
    push_cast at hh
    linarith
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_half,Real.exp_log (Real.log_pos (by exact_mod_cast (show 1<y by omega))),
    Real.exp_add] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma lower_normal (hm : Mertens) :
    ∃ A : ℝ, 0<A ∧ ∀ b c t y N : ℕ, avoids b c t → 2≤y → Real.log N ≤ 384*Real.log y →
      Real.sqrt (Real.log N)^deg b c ≤
        A * (singular t)^2 * SelbergOptimal.normalizer (sieve b c y N) (y^8) := by
  obtain ⟨K,hK,H⟩ := mertens_lower hm
  have hk : 0<K := by linarith
  refine ⟨2*(20*K)^2,by positivity,?_⟩
  intro b c t y N ha hy hn
  have hl : 0≤Real.log y := Real.log_natCast_nonneg _
  have hs : Real.sqrt (Real.log N) ≤ 20*Real.sqrt (Real.log y) := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt hl]
    exact ⟨by positivity,by linarith⟩
  have hh := hs.trans (mul_le_mul_of_nonneg_left (H y hy) (by norm_num : (0:ℝ)≤20))
  rw [←mul_assoc] at hh
  apply le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh (deg b c))
  rw [mul_pow]
  have hfull := full_lower ha y
  have hD := retained_restricted (model b c) y (modP b c y) (modP_sq b c y)
    (by rw [modP_factors];exact pool_inc _ _ _) (model_even b c) hy
  have e : SelbergOptimal.normalizer (sieve b c y N) (y^8) =
      GoldbachSelberg.denominator (model b c) (modP b c y) (y^8) := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d hd
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [e]
  have hu := hfull.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  apply le_trans (mul_le_mul (pow_le_pow_right₀ (show 1≤20*K by linarith) (deg_le b c))
    hu (by positivity) (by positivity))
  exact le_of_eq (by ring)

end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Filter Real
open scoped Classical
noncomputable section

lemma pick {n : ℕ} (hn : 2^192 ≤ n) :
    ∃ y : ℕ, 2≤y ∧ y^192≤n ∧ Real.log n ≤ 384 * Real.log y := by
  have hex : ∃ x : ℕ, n<x^192 := ⟨n+1,lt_of_lt_of_le (by omega : n<n+1)
    (Nat.le_self_pow (by decide) _)⟩
  let x := Nat.find hex
  have hx : n<x^192 := Nat.find_spec hex
  have hx2 : 2<x := (Nat.pow_lt_pow_iff_left (by decide : 192≠0)).mp (hn.trans_lt hx)
  let y := x-1
  have hy : 2≤y := by dsimp [y];omega
  have hprev : y^192 ≤ n := le_of_not_gt (Nat.find_min hex (show y<x by dsimp [y];omega))
  have hxy : x≤y^2 := by have e : x=y+1 := by dsimp [y];omega
                         nlinarith
  have hu : n≤y^384 := hx.le.trans ((Nat.pow_le_pow_left hxy 192).trans_eq (by rw [←pow_mul]))
  have hn' : 0<n := by omega
  have h := Real.log_le_log (by positivity : (0:ℝ)<n) (by exact_mod_cast hu : (n:ℝ)≤(y:ℝ)^384)
  rw [Real.log_pow] at h
  exact ⟨y,hy,hprev,by simpa using h⟩

lemma scales : ∀ᶠ n : ℕ in atTop, 3≤n ∧ 1≤Real.log n ∧
    Real.sqrt n * (Real.log n)^2 ≤ n ∧
    ∃ y : ℕ, 2≤y ∧ (y^8)^2≤n ∧ Real.log n ≤ 384 * Real.log y ∧
      ((y^8:ℕ):ℝ)^6 * Real.sqrt n * (Real.log n)^3 ≤ n := by
  have hs := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/4)).bound
    (by norm_num : (0:ℝ)<1)
  have hs' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hs',hl,eventually_ge_atTop (2^192:ℕ)] with n hn hlog hn2
  change 1 ≤ Real.log (n:ℝ) at hlog
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hl3 : (Real.log n)^3 ≤ (n:ℝ)^((1:ℝ)/4) := by
    change ‖Real.log n^(3:ℝ)‖ ≤ (1:ℝ)*‖(n:ℝ)^((1:ℝ)/4)‖ at hn
    rw [show (3:ℝ)=↑(3:ℕ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),one_mul] at hn
    exact hn
  obtain ⟨y,hy,hy',hyn⟩ := pick hn2
  have h2 : (y^8)^2≤n := by
    rw [←pow_mul]; exact (Nat.pow_le_pow_right (by omega : 0<y) (by decide : 8*2≤192)).trans hy'
  have hy48 : ((y^8:ℕ):ℝ)^6 ≤ (n:ℝ)^((1:ℝ)/4) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy' : (y:ℝ)^192 ≤ n)
      (by norm_num : (0:ℝ)≤1/4))
    rw [←Real.rpow_natCast_mul (by positivity)]
    rw [show (↑(192:ℕ):ℝ)*(1/4)=↑(48:ℕ) by norm_num,Real.rpow_natCast,Nat.cast_pow,←pow_mul]
  have hw : ((y^8:ℕ):ℝ)^6 * Real.sqrt n * (Real.log n)^3 ≤ n := by
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hy48 (Real.sqrt_nonneg _))
      hl3 (by positivity) (by positivity))
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hn0,←Real.rpow_add hn0,
      show (1:ℝ)/4+1/2+1/4=1 by norm_num,Real.rpow_one]
  refine ⟨by omega,hlog,?_,y,hy,h2,hyn,hw⟩
  apply le_trans _ hw
  apply mul_le_mul _ (pow_le_pow_right₀ hlog (by decide : 2≤3)) (by positivity) (by positivity)
  apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
  exact one_le_pow₀ (by exact_mod_cast (Nat.one_le_pow 8 y (by omega)))
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset
open scoped Classical
noncomputable section

def binary (b x : ℕ) := ∃ z w : ℕ, b + z^2 + w^2 = x
def pairs (b c N : ℕ) := (primes N).filter fun x => binary b x ∧ binary c x

lemma marked_one {b c N p : ℕ} (hp : p ∈ pairs b c N) (y : ℕ) :
    mark b c y p = 1 := by
  have hnil : ((pool b c y).filter (fun q => foul b c q p)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro q hq
    obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hq
    obtain ⟨_,hb,hc⟩ := mem_filter.mp hp
    exact not_or.mpr ⟨no_hit h1 h2 hb,no_hit h1 h2 hc⟩
  rw [mark,hnil,prod_empty]

lemma weighted_le (b c y N : ℕ) :
    ∑ p ∈ pairs b c N, Real.log p ≤ (sieve b c y N).siftedSum := by
  rw [BoundingSieve.siftedSum,weight_sum b c y N (fun r => (sieve b c y N).prodPrimes.Coprime r)]
  unfold pairs
  rw [sum_filter]
  refine sum_le_sum fun p hp => ?_
  by_cases h : binary b p ∧ binary c p
  · have he := marked_one (b:=b) (c:=c) (N:=N) (p:=p) (mem_filter.mpr ⟨hp,h⟩) y
    simp [h,he]
  · rw [ite_eq_right h]
    split
    · exact Real.log_natCast_nonneg p
    · exact le_rfl

lemma count_le (b c y N : ℕ) :
    ((pairs b c N).card:ℝ)*Real.log N ≤
      Real.sqrt N*Real.log N + 2*(sieve b c y N).siftedSum := by
  let S := pairs b c N
  have h (p : ℕ) (hp : p ∈ S) :
      Real.log N ≤ (if p^2≤N then Real.log N else 0) + 2*Real.log p := by
    have ht := Real.log_natCast_nonneg p
    split
    · linarith
    · rename_i hh
      have hn := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1)
      have hn0 : 0<N := by omega
      have hu := Real.log_le_log (by positivity : (0:ℝ)<N)
        (by exact_mod_cast (show N≤p^2 by omega) : (N:ℝ)≤(p:ℝ)^2)
      rw [Real.log_pow] at hu
      norm_num at hu
      linarith
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,←mul_sum] at hs
  apply hs.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (weighted_le b c y N) (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hsub : S.filter (fun p => p^2≤N) ⊆ Icc 1 (Nat.sqrt N) := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    have hn := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by simpa [sq] using hp')⟩
  have hh : (S.filter (fun p => p^2≤N)).card ≤ Nat.sqrt N := by simpa using card_le_card hsub
  exact (Nat.cast_le.mpr hh).trans ((Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.sqrt_le' N))
end
end SmallY.Upper
end

section
namespace SmallY.Upper
open Finset Real Filter IwaniecShift.Selberg IwaniecShift.Selberg.OAI.Problem337
  IwaniecShift.Selberg.CentralSelberg SmallY.Shift
open scoped Classical
noncomputable section

def upperGoal := ∃ A : ℝ, 0<A ∧ ∀ᶠ N : ℕ in atTop, ∀ b c t : ℕ, avoids b c t →
  ((pairs b c N).card:ℝ) * Real.log N * (Real.sqrt (Real.log N)) ^ deg b c ≤ A*(singular t)^2*N

lemma upper_bound (grh : GRHInput) (hm : Mertens) : upperGoal := by
  obtain ⟨A,hA,H⟩ := lower_normal hm
  obtain ⟨C,hC,G⟩ := rem_uniform grh
  refine ⟨1+2*(A+C),by positivity,?_⟩
  filter_upwards [scales] with N hN
  obtain ⟨h3,hlog,hsmall,y,hy,hz,hlog',herr⟩ := hN
  intro b c t ha
  let z := y^8
  let s := sieve b c y N
  let D := SelbergOptimal.normalizer s z
  let E := C * Real.sqrt N * (Real.log N)^2
  let R := Real.sqrt (Real.log N) ^ deg b c
  have hz1 : 1≤z := Nat.one_le_pow _ _ (by omega)
  have hD : 0<D := SelbergOptimal.normalizer_pos s hz1
  have hR : 0≤R := by unfold R; positivity
  have hu : R ≤ Real.log N := by
    apply le_trans (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hlog) (deg_le b c))
    exact (Real.sq_sqrt (by linarith)).le
  have hE : 0 ≤ E := by unfold E;positivity
  have hs := coarse_sieve s z hz1 hE (fun d hd hd' => G N b c y d h3 hd (hd'.trans hz))
  have hmain : (N:ℝ)/D*R ≤ A*(singular t)^2*N := by
    have h := mul_le_mul_of_nonneg_left (H b c t y N ha hy hlog') (Nat.cast_nonneg (α:=ℝ) N)
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    exact h.trans_eq (by unfold D s z; ring)
  have he : (z:ℝ)^6 * E * R ≤ C*N := by
    apply (mul_le_mul_of_nonneg_left hu (show 0≤(z:ℝ)^6 * E by positivity)).trans
    unfold z E
    linarith only [mul_le_mul_of_nonneg_left herr hC.le]
  have hweak : Real.sqrt N*Real.log N*R ≤ N := by
    apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
    linarith only [hsmall]
  have hm' := (count_le b c y N).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ)≤2)))
  apply (mul_le_mul_of_nonneg_right hm' hR).trans
  change (Real.sqrt N*Real.log N + 2*((N:ℝ)/D+(z:ℝ)^6*E))*R ≤ _
  have hsing := one_le_pow₀ (singular_one_le t) (n:=2)
  have hex := mul_le_mul_of_nonneg_right hsing (by positivity : 0≤(1+2*C)*N)
  linarith only [hweak,he,hmain,hex]

lemma for_one {b : ℕ} (hb : 0<b) : avoids b b b := by
  refine ⟨hb,?_⟩
  intro p hp hq h
  by_contra hd
  exact h ⟨hp,hq,hd,hd,Or.inl rfl⟩

lemma for_two {b c : ℕ} (hb : clean b) (hc : clean c) (h : b≠c) : avoids b c (Nat.dist b c) := by
  refine ⟨by unfold Nat.dist;omega,?_⟩
  intro p hp hq hd
  have he : b ≡ c [MOD p] := by
    by_contra hh
    exact hd ⟨hp,hq,hb.2 p hp hq,hc.2 p hp hq,Or.inr hh⟩
  rcases le_total b c with hl|hl
  · rw [Nat.dist_eq_sub_of_le hl]
    exact (Nat.modEq_iff_dvd' hl).mp he
  · rw [Nat.dist_eq_sub_of_le_right hl]
    exact (Nat.modEq_iff_dvd' hl).mp he.symm
end
end SmallY.Upper
end
