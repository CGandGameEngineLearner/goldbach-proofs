import Conjectures.Goldbach.CentralSieveUpper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-
Positive density for the two trace inequalities in GN11.
Research note by pacholigoooo, with assistance from OpenAI Codex.

The analytic input is explicit in AngleLaw. See the accompanying note for the
exact upstream declaration, the intended application and the quantifiers.
The shifted upper sieve adapts Conjectures.Goldbach.CentralSieveUpper.
-/

section
/- Shifted differences, adapted from Conjectures.Goldbach.CentralSieveUpper.
The finite sieve originates in OpenAI openai/math (Apache License 2.0),
revision 3344da59991ed94f9ba711217b29c1d760badfa6. -/
open Finset Filter OAI.Problem337 OAI.Problem337.GoldbachSelberg CentralSelberg
noncomputable section
namespace ShiftedPrimeBand
variable (L X : ℕ)

theorem discrepancy (u d : ℕ) [NeZero d] :
    |(((Ioc L (L+X)).filter (fun n => d ∣ n * (n+u))).card : ℝ) -
      goldbachSieveDensity u d * (X : ℝ)| ≤ goldbachSieveRootCount u d := by
  classical
  let Q := fun x : ZMod d => x * ((u : ZMod d) - x) = 0
  have hI : Ioc L (L+X) = Ico (L+1) (L+1+X) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hf : (Ioc L (L+X)).filter (fun n => d ∣ n * (n+u)) =
      (Ico (L+1) (L+1+X)).filter (fun n : ℕ => Q (-(n : ZMod d))) := by
    rw [hI]
    apply filter_congr
    intro n _
    unfold Q
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add,
      sub_neg_eq_add, neg_mul, neg_eq_zero, add_comm (u : ZMod d)]
  have hcard : (univ.filter (fun x => Q (-x))).card = goldbachSieveRootCount u d := by
    rw [goldbachSieveRootCount_eq_filter_card]
    apply card_bij (fun x _ => -x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact neg_injective h
    · intro y hy
      refine ⟨-y, mem_filter.mpr ⟨mem_univ _, ?_⟩, neg_neg _⟩
      rw [neg_neg]
      exact (mem_filter.mp hy).2
  have hh := zmod_predicate_Ico_discrepancy d (fun x => Q (-x)) (L+1) X
  rw [hcard] at hh
  rw [hf]
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using hh

def pairs (N : ℕ) := (Ioc L (L+X)).filter (fun p => p.Prime ∧ (p+N).Prime)
def sifted (N P : ℕ) := (Ioc L (L+X)).filter (fun p => P.Coprime (p*(p+N)))

theorem pair_card (N P : ℕ) (hP : P ≠ 0) :
    (pairs L X N).card ≤ (sifted L X N P).card + 2 * P.primeFactors.card := by
  have h : pairs L X N ⊆ sifted L X N P ∪ (P.primeFactors ∪
      P.primeFactors.image (fun p => p - N)) := by
    intro x hx
    obtain ⟨hxI, hxprime, hother⟩ := Finset.mem_filter.mp hx
    by_cases hxdvd : x ∣ P
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hxprime, hxdvd, hP⟩))
    by_cases hydvd : x + N ∣ P
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨x+N, Nat.mem_primeFactors.mpr ⟨hother, hydvd, hP⟩, Nat.add_sub_cancel x N⟩
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨hxI, ((hxprime.coprime_iff_not_dvd.mpr hxdvd).symm).mul_right
      ((hother.coprime_iff_not_dvd.mpr hydvd).symm)⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (by
    have h1 := card_union_le P.primeFactors (P.primeFactors.image (fun p => p - N))
    have h2 := card_image_le (s := P.primeFactors) (f := fun p => p - N)
    omega))

def shiftSieve (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Ioc L (L+X)) (fun x => x * (x+N)) P hP
    (goldbachSieveDensity N) (goldbachSieveDensity_isMultiplicative N)
    (fun p hp _ => goldbachSieveDensity_prime_pos N p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one N p hp (fun _ => hN))

theorem norm_eq (N P z : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) :
    SelbergOptimal.normalizer (shiftSieve L X N P hN hP) z = denominator N P z := by
  unfold SelbergOptimal.normalizer denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem rem_bound (N P d : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) [NeZero d] :
    |(shiftSieve L X N P hN hP).rem d| ≤ goldbachSieveRootCount N d := by
  unfold shiftSieve
  rw [PrimePairSieve.imageSieve_rem]
  simpa using discrepancy L X N d

/-- The polynomial root count yields the dimension-two factorizable remainder
bound required by the optimized logarithmic error estimate. -/
theorem rem_lcm_bound (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(shiftSieve L X N P hN hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha2 := goldbachSieveRootCount_le_two_pow N a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow N b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (goldbachSieveRootCount N (Nat.lcm a b) : ℝ) := rem_bound L X N P _ hN hP
    _ ≤ (goldbachSieveRootCount N a : ℝ) * goldbachSieveRootCount N b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le N a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

theorem primePairs_le (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) :
    ((pairs L X N).card : ℝ) ≤
      (X : ℝ) / denominator N P z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * P.primeFactors.card := by
  let s := shiftSieve L X N P hN hP
  have he := SelbergOptimal.siftedSum_le_log_error s hz
    (fun a ha b hb => rem_lcm_bound L X N P hN hP a ha b hb)
  have hsum : s.siftedSum = ((sifted L X N P).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = (X : ℝ) := by
    simp [s, shiftSieve, PrimePairSieve.imageSieve]
  have hnorm : SelbergOptimal.normalizer s z = denominator N P z :=
    norm_eq L X N P z hN hP
  rw [hsum, hmass, hnorm] at he
  have hpairs : ((pairs L X N).card : ℝ) ≤
      (sifted L X N P).card + 2 * P.primeFactors.card := by
    exact_mod_cast pair_card L X N P hP.ne_zero
  linarith


theorem upper : ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ L ≥ X, ∀ d : ℕ,
    0 < d → d ≤ 2*X → Even d →
    ((((Finset.Ioc L (L+X)).filter (fun p => p.Prime ∧ (p+d).Prime)).card : ℝ) *
      (Real.log X)^2) ≤ K * (X : ℝ) * ∏ r ∈ d.primeFactors.filter (2 < ·),
        (1 + 1 / ((r : ℝ)-2)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp scales
  refine ⟨4114,by norm_num,max X 2,?_⟩
  intro n hn L _ d hd _ he
  have hn2 : 2 ≤ n := (le_max_right ..).trans hn
  change ((pairs L n d).card:ℝ) * (Real.log n)^2 ≤ 4114 * (n:ℝ) * singular d
  obtain ⟨y,hy,hlog,herr⟩ := hX n ((le_max_left ..).trans hn)
  have he' : 2∣d := even_iff_two_dvd.mp he
  have zpos : 1≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator d (primorial y) (y^8)
  have hD : 0<D := GoldbachSelberg.denominator_pos d _ he' (squarefree_primorial _) zpos
  have hsing := singular_one_le d
  have hDen : (Real.log n)^2 ≤ 4096 * singular d * D := by
    have hp : 0≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := euler_mass d y he' hd
    have hcut := retained d y he' hy
    change _ ≤ 2*singular d * mass d y at hEu
    change mass d y ≤ 2*D at hcut
    nlinarith only [hsq,hEu,mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith)]
  have first : ((n:ℝ)/D)*(Real.log n)^2 ≤ 4096*(n:ℝ)*singular d := by
    calc
      _ ≤ ((n:ℝ)/D)*(4096*singular d*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp
  have hcard : ((Nat.primesLE y).card:ℝ) ≤ y := by
    exact_mod_cast Finset.card_le_card (s := y.primesLE) (t := Icc 1 y) (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,(Nat.mem_primesLE.mp hp).1⟩) |>.trans_eq (by simp)
  have hs := ShiftedPrimeBand.primePairs_le L n d (primorial y) he' (squarefree_primorial _) zpos
  rw [primeFactors_primorial] at hs
  change _ ≤ (n:ℝ)/D + _ + _ at hs
  have heP := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log n))
  have hbc := mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log n))
  have hsn := mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith only [heP, hbc, herr, first, hsn]

end ShiftedPrimeBand
end
end

section
open Filter Topology Real Finset
noncomputable section
namespace OppositeTraces

/-- The exact finite count in GN11. Only affine points are included. -/
def points (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range q).product (range q)).filter
    (fun z => z.2^2 % q = (z.1^3 + z.1 + 1) % q)

def trace (q : ℕ) : ℤ := (q : ℤ) - (points q).card

def good (s : ℤ) (q : ℕ) : Prop :=
  q.Prime ∧ (Nat.sqrt q : ℤ) < s * trace q

/-- The divisor certificate from the task. -/
def certificate (n : ℕ) : ℕ :=
  Nat.gcd (∏ t ∈ (Ioo (n/2) n).filter Nat.Prime, t)
    (∏ p ∈ (Icc 3 (n/2)).filter Nat.Prime, (n-p))

theorem divisor_of_pair {p q : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hq : q.Prime) (hlt : p < q) :
    q ∣ certificate (p+q) := by
  unfold certificate
  apply Nat.dvd_gcd
  · exact dvd_prod_of_mem (fun x : ℕ => x) (by simp [hq]; omega)
  · have hmem : p ∈ (Icc 3 ((p+q)/2)).filter Nat.Prime := by simp [hp]; omega
    simpa only [Nat.add_sub_cancel_left] using
      dvd_prod_of_mem (fun t : ℕ => p + q - t) hmem


private theorem prime_hits_factor {q : ℕ} (hq : q.Prime) (I : Finset ℕ) (f : ℕ → ℕ)
    (h : q ∣ ∏ i ∈ I, f i) : ∃ i ∈ I, q ∣ f i := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact (hq.not_dvd_one h).elim
  | @insert i I hi ih =>
    rw [prod_insert hi] at h
    rcases hq.dvd_mul.mp h with h1|h2
    · exact ⟨i, mem_insert_self _ _, h1⟩
    obtain ⟨j,hj,hj'⟩ := ih h2
    exact ⟨j,mem_insert_of_mem hj,hj'⟩

/-- The prime divisors counted by the task are exactly the larger members
of prime pairs whose smaller member is at least three. -/
theorem divisor_iff {n q : ℕ} (hq : q.Prime) :
    q ∣ certificate n ↔ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p < q ∧ p+q=n := by
  constructor
  · intro h
    unfold certificate at h
    obtain ⟨r,hr,hd⟩ := prime_hits_factor hq _ _ (h.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨hrr,hrp⟩ := mem_filter.mp hr
    have he : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hd
    obtain ⟨hr1,hr2⟩ := mem_Ioo.mp hrr
    obtain ⟨p,hp,hpq⟩ := prime_hits_factor hq _ _ (h.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨hp',hpp⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := mem_Icc.mp hp'
    change q ∣ n-p at hpq
    obtain ⟨k,hk⟩ := hpq
    have hk' : k = 1 := by
      by_contra hf
      rcases Nat.eq_zero_or_pos k with h0|hpos
      · rw [h0,mul_zero] at hk
        omega
      have hbig := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
      omega
    rw [hk',mul_one] at hk
    exact ⟨p,hpp,hp1,by omega,by omega⟩
  · rintro ⟨p,hp,h3,hlt,rfl⟩
    exact divisor_of_pair hp h3 hq hlt

private theorem onCurve (q x y : ℕ) :
    y ^ 2 % q = (x ^ 3 + x + 1) % q ↔
      (y : ZMod q) ^ 2 = (x : ZMod q) ^ 3 + x + 1 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rfl

/-- Identify the count with the one in the Sato–Tate example for y² = x³ + x + 1. -/
theorem count_eq (q : ℕ) [NeZero q] :
    (points q).card = Nat.card {P : ZMod q × ZMod q // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} := by
  rw [← Set.ncard_coe_finset (points q), ← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine
    { toFun := fun z => ⟨(z.val.1, z.val.2), (onCurve q _ _).mp (mem_filter.mp z.property).2⟩
      invFun := fun z => ⟨(z.val.1.val, z.val.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _), mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩
    rw [onCurve, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact z.property
  · intro z
    apply Subtype.ext
    have h := mem_product.mp (mem_filter.mp z.property).1
    exact Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp h.1))
      (ZMod.val_natCast_of_lt (mem_range.mp h.2))
  · intro z
    exact Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))

private theorem sqrt_strict {q : ℕ} (hq : q.Prime) :
    (Nat.sqrt q : ℝ) < √(q : ℝ) := by
  apply lt_of_le_of_ne Real.nat_sqrt_le_real_sqrt
  intro he
  have hs : q.sqrt ^ 2 = q := by
    have hr : (q.sqrt : ℝ) ^ 2 = q := by
      rw [he, Real.sq_sqrt (by positivity)]
    exact_mod_cast hr
  have hd : q ∣ q.sqrt ^ 2 := by rw [hs]
  exact (Nat.sqrt_lt_self hq.one_lt).not_ge
    (Nat.le_of_dvd (Nat.sqrt_pos.mpr hq.pos) (hq.dvd_of_dvd_pow hd))

private theorem trace_gap {q : ℕ} (hq : q.Prime) (z : ℤ) :
    (q.sqrt : ℤ) < z ↔ √(q : ℝ) ≤ (z : ℝ) := by
  constructor
  · intro hz
    have hu := Real.real_sqrt_lt_nat_sqrt_succ (a := q)
    apply le_trans hu.le
    have hi : (q.sqrt : ℤ) + 1 ≤ z := by omega
    exact_mod_cast hi
  · intro h
    exact_mod_cast (sqrt_strict hq).trans_le h

/-- This is precisely the angle field of the GLN first elliptic example. -/
def AngleLaw : Prop :=
  ∃ α : ℕ → ℝ, (∀ p : ℕ, p.Prime → α p ∈ Set.Icc 0 π ∧
      Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} = p - 2 * √p * cos (α p)) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ π → Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ))
      atTop (𝓝 (2 / π * ∫ θ in a..b, sin θ ^ 2))

private theorem trace_formula {q : ℕ} (hq : q.Prime) {t : ℝ}
    (h : (Nat.card {P : ZMod q × ZMod q // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} : ℝ) =
      q - 2 * √(q : ℝ) * cos t) :
    (trace q : ℝ) = 2 * √(q : ℝ) * cos t := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  unfold trace
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, count_eq, h]
  ring

theorem positive_arc {q : ℕ} (hq : q.Prime) {t : ℝ} (ht : t ∈ Set.Icc 0 π)
    (he : (trace q : ℝ) = 2 * √(q : ℝ) * cos t) :
    (q.sqrt : ℤ) < 1 * trace q ↔ t ∈ Set.Icc 0 (π / 3) := by
  have hpi : π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hs : 0 < 2 * √(q : ℝ) := by positivity
  rw [one_mul, trace_gap hq, he, Set.mem_Icc, and_iff_right ht.1,
    ← Real.strictAntiOn_cos.le_iff_ge hpi ht, Real.cos_pi_div_three]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hs]
  constructor <;> intro h <;> nlinarith

theorem negative_arc {q : ℕ} (hq : q.Prime) {t : ℝ} (ht : t ∈ Set.Icc 0 π)
    (he : (trace q : ℝ) = 2 * √(q : ℝ) * cos t) :
    (q.sqrt : ℤ) < -1 * trace q ↔ t ∈ Set.Icc (π - π / 3) π := by
  have hpi : π - π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hs : 0 < 2 * √(q : ℝ) := by positivity
  rw [neg_one_mul, trace_gap hq, Int.cast_neg, he, Set.mem_Icc, and_iff_left ht.2,
    ← Real.strictAntiOn_cos.le_iff_ge ht hpi, Real.cos_pi_sub, Real.cos_pi_div_three]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hs]
  constructor <;> intro h <;> nlinarith

open scoped Classical

def marked (s : ℤ) (x : ℕ) := (Icc 2 x).filter (good s)
def primes (x : ℕ) := (Icc 2 x).filter Nat.Prime

def mass : ℝ := 1 / 3 - √3 / (4 * π)

theorem mass_gt : (1 : ℝ) / 6 < mass := by
  have h : √3 < 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hs : √3 / (4 * π) < 1 / 6 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_three]
  unfold mass
  linarith

private theorem marked_limit_aux {s : ℤ} (a b : ℝ)
    (α : ℕ → ℝ)
    (ha : ∀ q : ℕ, q.Prime → ((q.sqrt : ℤ) < s * trace q ↔ α q ∈ Set.Icc a b))
    (hl : Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b}.ncard /
        {p | p ≤ x ∧ p.Prime}.ncard : ℝ)) atTop (𝓝 mass)) :
    Tendsto (fun x : ℕ => ((marked s x).card : ℝ) / (primes x).card) atTop (𝓝 mass) := by
  apply hl.congr
  intro x
  have hnum : {p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b} = (marked s x : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_coe, marked, mem_filter, mem_Icc, good]
    exact ⟨fun ⟨hle,hp,harc⟩ => ⟨⟨hp.two_le, hle⟩,hp,(ha p hp).mpr harc⟩,
      fun ⟨⟨_,hle⟩,hp,hg⟩ => ⟨hle,hp,(ha p hp).mp hg⟩⟩
  have hden : {p | p ≤ x ∧ p.Prime} = (primes x : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_coe, primes, mem_filter, mem_Icc]
    exact ⟨fun ⟨hle,hp⟩ => ⟨⟨hp.two_le, hle⟩,hp⟩, fun ⟨⟨_,hle⟩,hp⟩ => ⟨hle,hp⟩⟩
  rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- The exact relative density of either strict integer trace tail among the primes. -/
theorem tails (st : AngleLaw) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun x : ℕ => ((marked s x).card : ℝ) / (primes x).card) atTop (𝓝 mass) := by
  obtain ⟨α, ht, ha⟩ := st
  rcases hs with rfl | rfl
  · apply marked_limit_aux 0 (π / 3) α
    · intro q hq
      exact positive_arc hq (ht q hq).1 (trace_formula hq (ht q hq).2)
    have h := ha 0 (π / 3) le_rfl (by linarith [pi_pos]) (by linarith [pi_pos])
    have hv : 2 / π * (∫ θ in (0 : ℝ)..π / 3, sin θ ^ 2) = mass := by
      rw [integral_sin_sq, sin_zero, sin_pi_div_three, cos_pi_div_three]
      unfold mass
      field_simp
      ring
    rwa [hv] at h
  · apply marked_limit_aux (π - π / 3) π α
    · intro q hq
      exact negative_arc hq (ht q hq).1 (trace_formula hq (ht q hq).2)
    have h := ha (π - π / 3) π (by linarith [pi_pos]) (by linarith [pi_pos]) le_rfl
    have hv : 2 / π * (∫ θ in (π - π / 3)..π, sin θ ^ 2) = mass := by
      rw [integral_sin_sq, sin_pi, sin_pi_sub, cos_pi_sub, sin_pi_div_three, cos_pi_div_three]
      unfold mass
      field_simp
      ring
    rwa [hv] at h

end OppositeTraces
end
end

section
open scoped Classical
open Filter Topology Real Finset
noncomputable section
namespace OppositeTraces

/-- A normalization of the prime number theorem for our integer windows. -/
theorem prime_law :
    Tendsto (fun x : ℕ => ((primes x).card : ℝ) * log x / x) atTop (𝓝 1) := by
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by simp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Nat.totient_one,Nat.cast_one,inv_one] at ht
  apply ht.congr
  intro N
  have h : (Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) =
      (Finset.Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,Nat.modEq_one,and_true]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩
      exact ⟨⟨h.two_le,hp⟩,h⟩
    · rintro ⟨⟨hl,hp⟩,h⟩
      exact ⟨⟨by omega,hp⟩,h⟩
  simp only [Function.comp_apply,Nat.floor_natCast,h,primes]

theorem marked_law (st : AngleLaw) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun x : ℕ => ((marked s x).card : ℝ) * log x / x) atTop (𝓝 mass) := by
  have ht := (tails st s hs).mul prime_law
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have h : 0 < (primes x).card := card_pos.mpr
    ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hx⟩,Nat.prime_two⟩⟩
  have hn : ((primes x).card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

private theorem rescale {F : ℕ → Finset ℕ} {M : ℝ}
    (h : Tendsto (fun x : ℕ => ((F x).card : ℝ) * log x / x) atTop (𝓝 M))
    {c : ℕ} (hc : 0 < c) :
    Tendsto (fun x : ℕ => ((F (c*x)).card : ℝ) * log x / x) atTop (𝓝 (c*M)) := by
  have hcx : Tendsto (fun n : ℕ => c*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id
  have ht := (tendsto_const_nhds (x := log (c : ℝ)) (f := (atTop : Filter ℕ))).div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun n : ℕ => log n / log (↑(c*n) : ℝ)) atTop (𝓝 1) := by
    have hlt := (ht.add_const 1).inv₀ (by norm_num)
    rw [zero_add,inv_one] at hlt
    apply hlt.congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    change (log c / log x + 1)⁻¹ = log x / log (↑(c*x) : ℝ)
    have hp : 0 < log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), show log c / log x + 1 = (log c + log x) / log x by rw [add_div,div_self hp.ne'], inv_div]
  have he := ((h.comp hcx).const_mul (c : ℝ)).mul hl
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : 0 < log (↑(c*x) : ℝ) := log_pos (by exact_mod_cast (hx.trans_le (Nat.le_mul_of_pos_left x hc)))
  dsimp
  rw [Nat.cast_mul] at hlog ⊢
  field_simp

theorem window_law (F : ℕ → Finset ℕ) {M : ℝ} (hm : Monotone F)
    (h : Tendsto (fun x : ℕ => ((F x).card : ℝ) * log x / x) atTop (𝓝 M))
    {c : ℕ} (hc : 0 < c) :
    Tendsto (fun x : ℕ => (((F ((c+1)*x) \ F (c*x)).card : ℝ) * log x / x))
      atTop (𝓝 M) := by
  have he := (rescale h (show 0 < c + 1 by omega)).sub (rescale h hc)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left] at he
  apply he.congr
  intro x
  have hsub : F (c*x) ⊆ F ((c+1)*x) := hm (Nat.mul_le_mul_right x (by omega))
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),sub_mul,sub_div]

/-- Primes of one sign in a band of fixed relative location. -/
def band (s : ℤ) (c x : ℕ) := marked s ((c+1)*x) \ marked s (c*x)

lemma mem_band {s : ℤ} {c x q : ℕ} (hq : q ∈ band s c x) :
    c*x < q ∧ q ≤ (c+1)*x ∧ good s q := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hq
  obtain ⟨h,hg⟩ := mem_filter.mp hu
  obtain ⟨h₂,hq'⟩ := mem_Icc.mp h
  exact ⟨lt_of_not_ge (fun h => hl (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,h⟩,hg⟩)),hq',hg⟩

theorem band_large (st : AngleLaw) (s : ℤ) (hs : s = 1 ∨ s = -1) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) ≤ 6 * (band s c x).card * log x := by
  have h2 : Monotone (marked s) := by
    intro m n h
    exact filter_subset_filter _ (Icc_subset_Icc_right h)
  have ht := window_law (marked s) h2 (marked_law st s hs) hc
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds mass_gt)] with x hx hq
  have hxp : 0 < (x : ℝ) := by exact_mod_cast hx
  change (1:ℝ)/6 < (band s c x).card * log x / x at hq
  linarith only [(lt_div_iff₀ hxp).mp hq]

end OppositeTraces
end
end

section
open Finset Real
noncomputable section
namespace OppositeTraces

/-- The odd-prime factor in the central Goldbach upper sieve. -/
def bias (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors.filter (2 < ·), (1 + 1 / ((p : ℝ) - 2))

def meanBound : ℝ := exp (∑' j : ℕ, 45 * (1 / ((j : ℝ) ^ 2)))

theorem meanBound_pos : 0 < meanBound := Real.exp_pos _

private theorem local_sq_bound {p : ℕ} (hp : 2 < p) :
    (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p : ℝ) := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith)
    (show 0 ≤ 7 * (p : ℝ) - 12 by linarith)]

theorem bias_ge_one (m : ℕ) : 1 ≤ bias m := by
  refine Finset.one_le_prod₀ fun p h => ?_
  have hh : 2 < (p : ℝ) := by exact_mod_cast (mem_filter.mp h).2
  have ht := sub_pos.mpr hh
  exact le_add_of_nonneg_right (by positivity)

private theorem local_bound {p : ℕ} (hp : 2 < p) :
    (1 + 1 / ((p : ℝ) - 2)) ^ 4 ≤ 1 + 45 / (p : ℝ) := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (local_sq_bound hp) 2).trans ?_
  field_simp
  nlinarith

private def weight (d : Finset ℕ) : ℝ := ∏ p ∈ d, (45 / (p : ℝ))

private lemma weight_nonneg (d : Finset ℕ) : 0 ≤ weight d :=
  prod_nonneg fun _ _ => by positivity

private def mult (d : Finset ℕ) := ∏ p ∈ d, p

private def testSet (N : ℕ) := Icc 3 N


private theorem expand_le {m N : ℕ} (hm : 0 < m) (hle : m ≤ N) :
    bias m ^ 4 ≤ ∑ d ∈ (testSet N).powerset,
      if m ≠ 0 ∧ mult d ∣ m then weight d else 0 := by
  let t := m.primeFactors.filter (2 < ·)
  have sub : t ⊆ testSet N := by
    intro p hp
    obtain ⟨hmem, hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp, (Nat.le_of_mem_primeFactors hmem).trans hle⟩
  calc
    bias m ^ 4 = ∏ p ∈ t, (1 + 1 / ((p : ℝ) - 2)) ^ 4 := by
      rw [prod_pow]
      rfl
    _ ≤ ∏ p ∈ t, (1 + 45 / (p : ℝ)) :=
      prod_le_prod₀ (fun p _ => by positivity) (fun p hp => local_bound (mem_filter.mp hp).2)
    _ = ∑ d ∈ t.powerset, weight d := prod_one_add _
    _ = ∑ d ∈ t.powerset, if m ≠ 0 ∧ mult d ∣ m then weight d else 0 := by
      refine sum_congr rfl ?_
      intro d hd
      have hs : d ⊆ m.primeFactors := fun p hp =>
        (mem_filter.mp (mem_powerset.mp hd hp)).1
      have hdiv : mult d ∣ m :=
        (prod_dvd_prod_of_subset d m.primeFactors id hs).trans (Nat.prod_primeFactors_dvd m)
      exact (ite_eq_left ⟨hm.ne', hdiv⟩).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ hd => mem_powerset.mpr ((mem_powerset.mp hd).trans sub)
      · intro d _ _
        split
        · exact weight_nonneg d
        · exact le_rfl

private theorem sum_mult {d : Finset ℕ} {N : ℕ} :
    (∑ m ∈ range (N+1), if m ≠ 0 ∧ mult d ∣ m then weight d else 0) ≤
      (N : ℝ) * ∏ p ∈ d, (45 * (1 / ((p : ℝ)^2))) := by
  rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]
  calc
    _ ≤ ((N : ℝ) / mult d) * weight d := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_div_le) (weight_nonneg d)
    _ = _ := by
      rw [div_mul_eq_mul_div, mul_div_assoc, mult, Nat.cast_prod, weight, ← prod_div_distrib]
      congr 1
      apply prod_congr rfl
      intro p _
      simp only [div_eq_mul_inv, ← inv_pow]
      ring

private theorem total_weight (N : ℕ) :
    (∑ d ∈ (testSet N).powerset, ∏ p ∈ d, (45 * (1 / ((p : ℝ)^2)))) ≤ meanBound := by
  let f (j : ℕ) := (45 : ℝ) * (1 / ((j : ℝ)^2))
  have hs : Summable f :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 45
  rw [← prod_one_add]
  calc
    _ ≤ ∏ p ∈ testSet N, Real.exp (f p) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ meanBound := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun i _ => by unfold f; positivity))

/-- A fourth moment with an absolute constant suffices for counting distinct targets.
The expansion over subsets uses only that each squarefree product divides the target. -/
theorem mean_fourth (N : ℕ) :
    (∑ m ∈ Icc 1 N, bias m ^ 4) ≤ (N : ℝ) * meanBound := by
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ∑ d ∈ (testSet N).powerset,
        if m ≠ 0 ∧ mult d ∣ m then weight d else 0 :=
      sum_le_sum fun m hm => expand_le (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
    _ ≤ ∑ m ∈ range (N+1), ∑ d ∈ (testSet N).powerset,
        if m ≠ 0 ∧ mult d ∣ m then weight d else 0 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
      · intro m _ _
        apply sum_nonneg
        intro d _
        split
        · exact weight_nonneg d
        · exact le_rfl
    _ ≤ (N : ℝ) * ∑ d ∈ (testSet N).powerset, ∏ p ∈ d, (45 * (1 / ((p : ℝ)^2))) := by
      rw [sum_comm, Finset.mul_sum]
      exact sum_le_sum fun _ _ => sum_mult
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_weight N) (Nat.cast_nonneg _)


theorem mean_square (N : ℕ) :
    (∑ m ∈ Icc 1 N, bias m ^ 2) ≤ (N : ℝ) * meanBound :=
  (sum_le_sum (s := Icc 1 N) (fun m _ => pow_le_pow_right₀ (bias_ge_one m)
    (by decide : (2:ℕ) ≤ 4))).trans (mean_fourth N)

theorem mean_first (N : ℕ) :
    (∑ m ∈ Icc 1 N, bias m) ≤ (N : ℝ) * meanBound := by
  refine le_trans (sum_le_sum fun m _ => ?_) (mean_square N)
  nlinarith [bias_ge_one m]

end OppositeTraces
end
end

section
open Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace OppositeTraces

/-- A uniform upper bound for two primes of a fixed even difference.
Only translates of a single interval are needed. -/
def GapLaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ L ≥ X, ∀ d : ℕ, 0 < d → d ≤ 2*X → Even d →
    ((((Finset.Ioc L (L+X)).filter (fun p => p.Prime ∧ (p+d).Prime)).card : ℝ) * (log X)^2) ≤
      K * (X : ℝ) * bias d

def start (k i : ℕ) := 6*(k*k+k) + 2*i
def packet (k i x : ℕ) := band (-1) (start k i) x ×ˢ band 1 (start k i + 1) x
def bucket (k i x d : ℕ) := (packet k i x).filter fun a => a.2 - a.1 = d
def weightAt (k i x d : ℕ) : ℝ := ((bucket k i x d).card : ℝ) * (log x)^2

theorem packet_bounds {k i x : ℕ} {a : ℕ × ℕ} (ha : a ∈ packet k i x) :
    start k i * x < a.1 ∧ a.1 ≤ start k i * x + x ∧
      start k i * x + x < a.2 ∧ a.2 ≤ start k i * x + 2*x ∧
      good (-1) a.1 ∧ good 1 a.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp ha
  obtain ⟨h3,h4,h5⟩ := mem_band h1
  obtain ⟨h6,h7,h8⟩ := mem_band h2
  simp only [add_mul,one_mul] at h4 h6 h7
  exact ⟨h3,h4,h6,by omega,h5,h8⟩

theorem bucket_bounds {k i x d : ℕ} {a : ℕ × ℕ} (ha : a ∈ bucket k i x d) :
    start k i * x < a.1 ∧ a.1 ≤ start k i * x + x ∧
      start k i * x + x < a.2 ∧ a.2 ≤ start k i * x + 2*x ∧
      good (-1) a.1 ∧ good 1 a.2 ∧ a.1 + d = a.2 := by
  obtain ⟨h,h'⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := packet_bounds h
  exact ⟨h1,h2,h3,h4,h5,h6,by omega⟩

theorem rows_large (st : AngleLaw) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ i ∈ range k, (x : ℝ)^2 / 36 ≤
      ∑ d ∈ Icc 1 (2*x), weightAt k i x d := by
  apply (eventually_all_finset (range k)).mpr
  intro i _
  have hc : 0 < start k i := by unfold start; omega
  filter_upwards [band_large st (-1) (.inr rfl) hc,
    band_large st 1 (.inl rfl) (Nat.succ_pos (start k i))] with x h1 h2
  have ht : ∀ a ∈ packet k i x, a.2 - a.1 ∈ Icc 1 (2*x) := by
    intro a ha
    obtain ⟨h3,h4,h5,h6,_⟩ := packet_bounds ha
    exact mem_Icc.mpr (by omega)
  have he := sum_fiberwise_of_maps_to (g := fun a : ℕ × ℕ => a.2 - a.1)
    ht (fun _ => (log x)^2)
  have hz : (∑ d ∈ Icc 1 (2*x), weightAt k i x d) =
      ((band (-1) (start k i) x).card : ℝ) * (band 1 (start k i + 1) x).card *
        (log x)^2 := by
    simpa only [weightAt,bucket,sum_const,nsmul_eq_mul,packet,card_product,Nat.cast_mul] using he
  rw [hz]
  linarith only [mul_le_mul h1 h2 (Nat.cast_nonneg x) ((Nat.cast_nonneg x).trans h1)]

theorem weight_nonneg' (k i x d : ℕ) : 0 ≤ weightAt k i x d :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem rows_upper (sieve : GapLaw) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ, 0 < k → ∀ i d : ℕ,
      weightAt k i x d ≤ K * (x : ℝ) * bias d := by
  obtain ⟨K,hK,N,hN⟩ := sieve
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with x hN' hx k hk i d
  have hlo : x ≤ start k i * x := Nat.le_mul_of_pos_left x (by unfold start; omega)
  have hhi : 2 < start k i * x := by
    have h : 2 < start k i := by unfold start; omega
    exact h.trans_le (Nat.le_mul_of_pos_right _ hx)
  by_cases h : (bucket k i x d).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨h1,h2,h3,h4,h5,h6,he⟩ := bucket_bounds ha
    have hd : Even d := by
      obtain ⟨u,hu⟩ := h5.1.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := h6.1.odd_of_ne_two (by omega)
      exact ⟨v-u,by omega⟩
    refine le_trans ?_ (hN x hN' _ hlo d (by omega) (by omega) hd)
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (sq_nonneg _)
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨h₁,h₂,_,_,h₅,h₆,h₇⟩ := bucket_bounds hz
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,h₅.1,h₇.symm ▸ h₆.1⟩
    · intro u hu v hv e
      have he₁ := (bucket_bounds hu).2.2.2.2.2.2
      have he₂ := (bucket_bounds hv).2.2.2.2.2.2
      exact Prod.ext e (by omega)
  · rw [weightAt,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (bias_ge_one d))

end OppositeTraces
end
end

section
open Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace OppositeTraces

/-- Larger prime witnesses in the central portion of the convolution. -/
def choices (s : ℤ) (x n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun q => good s q ∧ (n-q).Prime ∧ 3 ≤ n-q ∧ x ≤ n-q ∧
    n-q < q ∧ n ≤ 3*(n-q) ∧ (2*q-n)^2 ≤ n*x

lemma enter {s : ℤ} {p q x n : ℕ} (he : p + q = n) (hg : good s q) (hp : p.Prime)
    (h3 : 3 ≤ p) (hx : x ≤ p) (hlt : p < q) (hcen : n ≤ 3*p) (ht : (2*q-n)^2 ≤ n*x) :
    q ∈ choices s x n := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hg, ?_⟩
  rw [show n-q=p by omega]
  exact ⟨hp,h3,hx,hlt,hcen,ht⟩

/-- The projection to the larger prime preserves the exact statement's certificate. -/
theorem certified {s : ℤ} {q x n : ℕ} (hq : q ∈ choices s x n) :
    q.Prime ∧ q ∣ certificate n ∧ (Nat.sqrt q : ℤ) < s * trace q := by
  obtain ⟨h,hg,hp,h3,_,hlt,_⟩ := mem_filter.mp hq
  have hq' := mem_range.mp h
  have hd := divisor_of_pair hp h3 hg.1 hlt
  rw [Nat.sub_add_cancel (by omega)] at hd
  exact ⟨hg.1, hd, hg.2⟩

theorem choice_even {s : ℤ} {x n : ℕ} (h : (choices s x n).Nonempty) :
    Even n := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨h,hg,hp,h3,_,hlt,_⟩ := mem_filter.mp hq
  have hq' := mem_range.mp h
  have he := (hp.odd_of_ne_two (by omega)).add_odd (hg.1.odd_of_ne_two (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at he

def score (s : ℤ) (x n : ℕ) : ℝ := ((choices s x n).card : ℝ) * (log x)^2

def primeWeight (p : ℕ) : ℝ := if p.Prime then log p else 0

def central (n : ℕ) : ℝ := ∑ p ∈ (range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n),
    primeWeight p * primeWeight (n-p)

/-- The central upper sieve, in the normalization of the community theorem. -/
def SieveLaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ X : ℕ, ∀ n ≥ X, Even n → central n ≤ K * n * bias n

theorem bias_nonneg (m : ℕ) : 0 ≤ bias m := by
  refine prod_nonneg fun p h => ?_
  have hp : 2 < (p : ℝ) := by exact_mod_cast (mem_filter.mp h).2
  have h0 : 0 < (p : ℝ) - 2 := sub_pos.mpr hp
  positivity

theorem score_nonneg (s : ℤ) (x n : ℕ) : 0 ≤ score s x n :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem posWeight (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split
  · next h => exact log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem score_le (s : ℤ) {x : ℕ} (hx : 0 < x) (n : ℕ) :
    score s x n ≤ central n := by
  have hu : Set.InjOn (fun q : ℕ => n-q) (choices s x n : Set ℕ) := by
    intro p hp q hq he
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := mem_range.mp (mem_filter.mp hq).1
    dsimp at he
    omega
  unfold score central
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum_of_injOn _ hu ?_ ?_ ?_
  · intro p hp
    obtain ⟨q,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,_,_,_,h7,h8,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h8,by omega⟩
  · intro q hq
    obtain ⟨h,hg,hp,_,h4,h5,_⟩ := mem_filter.mp hq
    have hq' := mem_range.mp h
    change log x ^ 2 ≤ primeWeight (n-q) * primeWeight (n-(n-q))
    rw [Nat.sub_sub_self (by omega : q ≤ n), primeWeight,primeWeight,ite_eq_left hp,ite_eq_left hg.1, pow_two]
    have hl : 0 ≤ log x := log_nonneg (by exact_mod_cast hx)
    have hp' : log x ≤ log (↑(n-q) : ℝ) := log_le_log (by positivity) (by exact_mod_cast h4)
    have hq'' : log x ≤ log q := log_le_log (by positivity) (by exact_mod_cast (h4.trans h5.le))
    exact mul_le_mul hp' hq'' hl (hl.trans hp')
  · exact fun a _ _ => mul_nonneg (posWeight a) (posWeight (n-a))

theorem upper_bound (su : SieveLaw) (M : ℕ) (hM : 0 < M) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ x : ℕ in atTop, ∀ (s : ℤ) (n : ℕ), n ≤ M*x → score s x n ≤ K * x * bias n := by
  obtain ⟨K,hK,N,hN⟩ := su
  refine ⟨K*M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with x hN' hx s n hmx
  by_cases h : (choices s x n).Nonempty
  · have he := choice_even h
    obtain ⟨q,hq⟩ := h
    obtain ⟨_,_,_,_,h4,_⟩ := mem_filter.mp hq
    refine (score_le s hx n).trans ((hN n (by omega) he).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ ((zero_le_one).trans (bias_ge_one n))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmx) hK.le
  · rw [score,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (bias_ge_one _))

end OppositeTraces
end
end

section
open Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace OppositeTraces

/-- The normalized mass of quadruples of matching differences. -/
def matchMass (k x i j : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (2*x), weightAt k i x d * weightAt k j x d

theorem match_swap (k x i j : ℕ) : matchMass k x i j = matchMass k x j i := by
  unfold matchMass
  exact sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 420000 in
theorem all_matches {k x : ℕ} (hx : 0 < x)
    (hf : ∀ i ∈ range k, (x : ℝ)^2 / 36 ≤ ∑ d ∈ Icc 1 (2*x), weightAt k i x d) :
    (k : ℝ)^2 * (x : ℝ)^3 / 2592 ≤ ∑ i ∈ range k, ∑ j ∈ range k, matchMass k x i j := by
  let F (d : ℕ) := ∑ i ∈ range k, weightAt k i x d
  have hsum : (k : ℝ) * ((x : ℝ)^2 / 36) ≤ ∑ d ∈ Icc 1 (2*x), F d := by
    unfold F
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hf
  have hsq : (∑ i ∈ range k, ∑ j ∈ range k, matchMass k x i j) =
      ∑ d ∈ Icc 1 (2*x), (F d)^2 := by
    have hh (d : ℕ) : F d ^ 2 = ∑ i ∈ range k, ∑ j ∈ range k,
        weightAt k i x d * weightAt k j x d := by
      unfold F
      rw [pow_two,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    simp_rw [hh]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    rfl
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (2*x)) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at hc
  rw [hsq]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(x:ℝ) by positivity)
  calc
    _ = ((k:ℝ) * ((x:ℝ)^2 / 36))^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hsum 2).trans hc

theorem diagonal_bound {k x : ℕ} {K : ℝ} (i : ℕ)
    (hu : ∀ d, weightAt k i x d ≤ K * x * bias d) :
    matchMass k x i i ≤ 2 * K^2 * meanBound * (x : ℝ)^3 := by
  calc
    _ ≤ ∑ d ∈ Icc 1 (2*x), (K * x)^2 * bias d ^ 2 := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_pow,← pow_two]
      exact pow_le_pow_left₀ (weight_nonneg' _ _ _ _) (hu d) _
    _ ≤ (K * x)^2 * ((↑(2*x) : ℝ) * meanBound) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mean_square _) (sq_nonneg _)
    _ = _ := by push_cast; ring

private theorem cross_arithmetic {k x A : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hA : 5184*A < k) :
    k * (k * (x^3 / 5184) + A * x^3) < k^2 * x^3 / 2592 := by
  have h := mul_lt_mul_of_pos_right hA (show 0 < k*x^3 by positivity)
  linarith only [h]

theorem cross_mass (st : AngleLaw) (sieve : GapLaw) (r : ℕ) :
    ∃ k : ℕ, r < k ∧ ∀ᶠ x : ℕ in atTop, ∃ i j : ℕ, i < j ∧ j < k ∧
      (x : ℝ)^3 / 5184 ≤ matchMass k x i j := by
  obtain ⟨K,hK,hu⟩ := rows_upper sieve
  let A := 2*K^2*meanBound
  have hA : 0 < A := by have := meanBound_pos; unfold A; positivity
  obtain ⟨k,hks⟩ := exists_nat_gt (max (5184*A) (r:ℝ))
  have hk : 5184*A < k := (le_max_left _ _).trans_lt hks
  have hr : r < k := by exact_mod_cast (le_max_right _ _).trans_lt hks
  have hk' : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : (0:ℝ) < k)
  refine ⟨k,hr,?_⟩
  filter_upwards [eventually_gt_atTop 0,hu,rows_large st k hk'] with x hx h hrows
  have hlow := all_matches hx hrows
  by_contra! hfail
  have hup (i j : ℕ) (hi : i ∈ range k) (hj : j ∈ range k) :
      matchMass k x i j ≤ (x:ℝ)^3 / 5184 + if i = j then A * (x:ℝ)^3 else 0 := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact (diagonal_bound i (h k hk' i)).trans (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right he,add_zero]
    rcases lt_or_gt_of_ne he with hij|hji
    · exact (hfail i j hij (mem_range.mp hj)).le
    · rw [match_swap]
      exact (hfail j i hji (mem_range.mp hi)).le
  have hb (i : ℕ) (hi : i ∈ range k) :
      (∑ j ∈ range k, matchMass k x i j) ≤ k * ((x:ℝ)^3 / 5184) + A * (x:ℝ)^3 := by
    have hsum := sum_le_sum (s := range k) (fun j hj => hup i j hi hj)
    simpa [sum_add_distrib,hi] using hsum
  have ht := sum_le_sum (s := range k) hb
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  exact (cross_arithmetic (by positivity) (by positivity) hk).not_ge (hlow.trans ht)

end OppositeTraces
end
end

section
open Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace OppositeTraces

def base (k : ℕ) := 12*(k*k+k)
def roof (k : ℕ) := base k + 4*k

/-- The row of index i is lower than row j. At fixed difference the crossed
sums agree, and the member from row j is strictly larger in both pairs. -/
theorem splice {k i j x d : ℕ} (_hx : 0 < x) (hij : i < j) (hjk : j < k)
    {a b : ℕ × ℕ} (ha : a ∈ bucket k i x d) (hb : b ∈ bucket k j x d) :
    let n := a.1 + b.2
    n = a.2 + b.1 ∧ n ∈ Icc (base k*x) (roof k*x) ∧
    b.2 ∈ choices 1 x n ∧ b.1 ∈ choices (-1) x n := by
  intro n
  obtain ⟨ha1,ha2,ha3,ha4,ga1,ga2,ea⟩ := bucket_bounds ha
  obtain ⟨hb1,hb2,hb3,hb4,gb1,gb2,eb⟩ := bucket_bounds hb
  have l : 6*(k*k+k)*x ≤ start k i * x :=
    Nat.mul_le_mul_right x (by unfold start; omega)
  have m : start k i * x + 2*x ≤ start k j * x := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right x (by unfold start; omega)
  have r : start k j * x + 2*x ≤ (6*(k*k+k)+2*k)*x := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right x (by unfold start; omega)
  have hK : x ≤ k*x := Nat.le_mul_of_pos_left x (by omega)
  have hK' : k*x ≤ (k*k+k)*x := Nat.mul_le_mul_right x (by omega)
  rw [mul_assoc] at l
  rw [add_mul (6*(k*k+k)),mul_assoc 6,mul_assoc 2 k] at r
  have he : n = a.2 + b.1 := by unfold n; omega
  have he' : n = a.1 + b.2 := rfl
  have hlow : base k*x ≤ n := by unfold base; rw [mul_assoc]; omega
  have near (q : ℕ) (hq : 2*q - n ≤ 2*k*x) : (2*q-n)^2 ≤ n*x := by
    calc
      _ ≤ (2*k*x)^2 := Nat.pow_le_pow_left hq _
      _ = (4*(k*k)*x)*x := by ring
      _ ≤ _ := Nat.mul_le_mul_right x ((Nat.mul_le_mul_right x
        (show 4*(k*k) ≤ base k by unfold base; omega)).trans hlow)
  refine ⟨he,mem_Icc.mpr ⟨hlow,?_⟩,enter he'.symm gb2 ga1.1 ?_ ?_ ?_ ?_ (near _ ?_),
    enter he.symm gb1 ga2.1 ?_ ?_ ?_ ?_ (near _ ?_)⟩
  · unfold roof base
    rw [add_mul,mul_assoc 12,mul_assoc 4]
    omega
  all_goals try rw [mul_assoc 2 k]
  all_goals omega

abbrev Four := Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)
abbrev Joint := Σ _ : ℕ, ℕ × ℕ
def joined (k x i j : ℕ) : Finset Four := (Icc 1 (2*x)).sigma fun d =>
  bucket k i x d ×ˢ bucket k j x d
def matched (k x : ℕ) : Finset Joint := (Icc (base k*x) (roof k*x)).sigma fun n =>
  choices 1 x n ×ˢ choices (-1) x n
def joinMap (t : Four) : Joint := ⟨t.2.1.1 + t.2.2.2,t.2.2.2,t.2.2.1⟩

theorem inject_join {k i j x : ℕ} : Set.InjOn joinMap (joined k x i j : Set Four) := by
  rintro ⟨d,a,b⟩ h ⟨e,c,f⟩ h' he
  obtain ⟨_,h₁⟩ := mem_sigma.mp h
  obtain ⟨_,h₂⟩ := mem_sigma.mp h'
  obtain ⟨ha,hb⟩ := mem_product.mp h₁
  obtain ⟨hc,hf⟩ := mem_product.mp h₂
  have e1 : a.1 + d = a.2 := (bucket_bounds ha).2.2.2.2.2.2
  have e2 : b.1 + d = b.2 := (bucket_bounds hb).2.2.2.2.2.2
  have e3 : c.1 + e = c.2 := (bucket_bounds hc).2.2.2.2.2.2
  have e4 : f.1 + e = f.2 := (bucket_bounds hf).2.2.2.2.2.2
  have e5 : a.1 + b.2 = c.1 + f.2 := congrArg Sigma.fst he
  have e6 : b.2 = f.2 := congrArg (fun y : Joint => y.2.1) he
  have e7 : b.1 = f.1 := congrArg (fun y : Joint => y.2.2) he
  have eg : d = e := by omega
  have eg' : a = c := Prod.ext (by omega) (by omega)
  have eg'' : b = f := Prod.ext e7 e6
  subst e c f
  rfl

theorem join_le {k i j x : ℕ} (hx : 0 < x) (hij : i < j) (hjk : j < k) :
    (joined k x i j).card ≤ (matched k x).card := by
  refine card_le_card_of_injOn joinMap ?_ inject_join
  rintro ⟨d,a,b⟩ ht
  obtain ⟨_,hab⟩ := mem_sigma.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨_,hn,hp,hq⟩ := splice hx hij hjk ha hb
  exact mem_sigma.mpr ⟨hn,mem_product.mpr ⟨hp,hq⟩⟩

theorem product_lower {k i j x : ℕ} (hx : 0 < x) (hij : i < j) (hjk : j < k) :
    matchMass k x i j ≤
      ∑ n ∈ Icc (base k*x) (roof k*x), score 1 x n * score (-1) x n := by
  calc
    matchMass k x i j = (↑(joined k x i j).card : ℝ) * (log x)^4 := by
      unfold joined matchMass weightAt
      rw [card_sigma, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [card_product, Nat.cast_mul]
      ring
    _ ≤ (↑(matched k x).card : ℝ) * (log x)^4 := by
      gcongr
      exact join_le hx hij hjk
    _ = _ := by
      unfold matched score
      rw [card_sigma, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [card_product, Nat.cast_mul]
      ring

end OppositeTraces
end
end

section
open Filter Topology Finset Real
open scoped Classical
noncomputable section
namespace OppositeTraces

def rich (I : Finset ℕ) (δ : ℝ) (x : ℕ) : Finset ℕ :=
  I.filter fun n => δ * x ≤ score 1 x n ∧ δ * x ≤ score (-1) x n

def pairScore (x n : ℕ) := score 1 x n * score (-1) x n

theorem thin_part {I : Finset ℕ} {M x : ℕ} {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 < K)
    (hI : I ⊆ Icc 1 (M*x))
    (hu : ∀ (s : ℤ) (n : ℕ), n ≤ M*x → score s x n ≤ K * x * bias n) :
    (∑ n ∈ I \ rich I δ x, pairScore x n) ≤ δ * x * (K * x) * (↑(M*x) * meanBound) := by
  have h : I \ rich I δ x ⊆ Icc 1 (M*x) := fun _ hn => hI (mem_sdiff.mp hn).1
  calc
    _ ≤ ∑ n ∈ I \ rich I δ x, δ * x * (K * x) * bias n := by
      apply sum_le_sum
      intro n hn
      have hm := (mem_Icc.mp (h hn)).2
      have hp := (mem_sdiff.mp hn).1
      have hw := (mem_sdiff.mp hn).2
      unfold pairScore
      rw [mul_assoc (δ*x)]
      by_cases ha : δ * x ≤ score 1 x n
      · have hb : score (-1) x n < δ * x := lt_of_not_ge fun h' =>
          hw (mem_filter.mpr ⟨hp,ha,h'⟩)
        rw [mul_comm (score 1 x n)]
        exact mul_le_mul hb.le (hu _ _ hm) (score_nonneg _ _ _) (by positivity)
      · exact mul_le_mul (le_of_not_ge ha) (hu _ _ hm) (score_nonneg _ _ _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg h fun n _ _ => bias_nonneg n).trans
          (mean_first _)) (by positivity)

theorem strong_part {S : Finset ℕ} {M x : ℕ} {K : ℝ}
    (hK : 0 < K) (hS : S ⊆ Icc 1 (M*x))
    (hu : ∀ (s : ℤ) (n : ℕ), n ≤ M*x → score s x n ≤ K * x * bias n) :
    (∑ n ∈ S, (pairScore x n)^2) ≤ (K * x)^4 * (↑(M*x) * meanBound) := by
  calc
    _ ≤ ∑ n ∈ S, (K * x)^4 * (bias n)^4 := by
      apply sum_le_sum
      intro n hn
      have hm := (mem_Icc.mp (hS hn)).2
      have hv := bias_nonneg n
      rw [← mul_pow, show (4:ℕ) = 2*2 by rfl, pow_mul, pow_two (K * x * bias n)]
      exact pow_le_pow_left₀ (mul_nonneg (score_nonneg _ _ _) (score_nonneg _ _ _))
        (mul_le_mul (hu _ _ hm) (hu _ _ hm) (score_nonneg _ _ _) (by positivity)) _
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity).trans
          (mean_fourth _)) (by positivity)

def cutoff (K : ℝ) (M : ℕ) := 1 / (10368 * K * M * meanBound)
def proportion (K : ℝ) (M : ℕ) := 1 / (10368^2 * K^4 * M * meanBound)

theorem cutoff_pos {K : ℝ} {M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    0 < cutoff K M := by
  have := meanBound_pos
  unfold cutoff
  positivity

theorem proportion_pos {K : ℝ} {M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    0 < proportion K M := by
  have := meanBound_pos
  unfold proportion
  positivity

set_option maxHeartbeats 500000 in
theorem leave_rich {I : Finset ℕ} {M x : ℕ} {K : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hI : I ⊆ Icc 1 (M*x))
    (hu : ∀ (s : ℤ) (n : ℕ), n ≤ M*x → score s x n ≤ K * x * bias n)
    (h : (x : ℝ)^3 / 5184 ≤ ∑ n ∈ I, pairScore x n) :
    (x : ℝ)^3 / 10368 ≤ ∑ n ∈ rich I (cutoff K M) x, pairScore x n := by
  have hsmall := thin_part (cutoff_pos hK hM) hK hI hu
  have hf : rich I (cutoff K M) x ⊆ I := filter_subset _ _
  have hm := meanBound_pos
  have hcast : (0:ℝ) < M := by exact_mod_cast hM
  have hf' : cutoff K M * x * (K * x) * (↑(M*x) * meanBound) = (x:ℝ)^3 / 10368 := by
    unfold cutoff
    rw [Nat.cast_mul]
    field_simp
  rw [hf'] at hsmall
  rw [← sum_sdiff hf] at h
  linarith

set_option maxHeartbeats 550000 in
theorem many_rich {I : Finset ℕ} {M x : ℕ} {K : ℝ} (hx : 0 < x)
    (hK : 0 < K) (hM : 0 < M) (hI : I ⊆ Icc 1 (M*x))
    (hu : ∀ (s : ℤ) (n : ℕ), n ≤ M*x → score s x n ≤ K * x * bias n)
    (h : (x : ℝ)^3 / 5184 ≤ ∑ n ∈ I, pairScore x n) :
    proportion K M * x ≤ ((rich I (cutoff K M) x).card : ℝ) := by
  let S := rich I (cutoff K M) x
  have hmass := leave_rich hK hM hI hu h
  have hS : S ⊆ Icc 1 (M*x) := (filter_subset _ _).trans hI
  have hhigh := strong_part hK hS hu
  have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (pairScore x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hm := meanBound_pos
  have hcast : (0:ℝ) < M := by exact_mod_cast hM
  apply le_of_mul_le_mul_right _ (show 0 < (K * (x:ℝ))^4 * (↑(M*x) * meanBound) by positivity)
  calc
    _ = ((x:ℝ)^3 / 10368)^2 := by
      unfold proportion
      rw [Nat.cast_mul]
      field_simp
    _ ≤ _ := ((pow_le_pow_left₀ (by positivity) hmass 2).trans hh).trans
      (mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg _))

end OppositeTraces
end
end

section
open Filter Topology Finset Real
open scoped Classical
noncomputable section
namespace OppositeTraces

/-- Exact GN11 divisors with multiplicity measured in distinct primes.
The two signs are required at the very same n. -/
def abundant (r : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  16384 ≤ n ∧ Even n ∧ ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∃ Q : Finset ℕ, δ * n ≤ (Q.card : ℝ) * (log n)^2 ∧
      ∀ q ∈ Q, n < 2*q ∧ r*(2*q-n) ≤ n ∧ (n-q).Prime ∧ q.Prime ∧ q ∣ certificate n ∧ (Nat.sqrt q : ℤ) < s * trace q

theorem actual_gap : GapLaw := ShiftedPrimeBand.upper
theorem actual_sieve : SieveLaw := Conjectures.Goldbach.CentralSieveUpper

theorem enlarge_score {x n M : ℕ} {s : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hM : 0 < M) (hx : 0 < x) (hxn : x ≤ n) (hn : n ≤ M*x)
    (hv : δ*x ≤ score s x n) :
    (δ / M) * n ≤ ((choices s x n).card : ℝ) * (log n)^2 := by
  have hlog : 0 ≤ log x := log_nonneg (by exact_mod_cast hx)
  have hlog' : log x ≤ log n := log_le_log (by positivity) (by exact_mod_cast hxn)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  calc
    _ ≤ (δ / M) * (↑(M*x) : ℝ) := by gcongr
    _ = δ*x := by rw [Nat.cast_mul]; field_simp
    _ ≤ _ := hv.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog hlog' 2) (Nat.cast_nonneg _))


theorem close_to_half {r q x n : ℕ} {s : ℤ} (hn : r*r*x ≤ n)
    (h : q ∈ choices s x n) :
    n < 2*q ∧ r*(2*q-n) ≤ n := by
  obtain ⟨_,_,_,_,_,h1,_,h2⟩ := mem_filter.mp h
  refine ⟨by omega,?_⟩
  have hs : (r*(2*q-n))^2 ≤ n^2 := by
    calc
      _ = (r*r)*(2*q-n)^2 := by rw [mul_pow, pow_two r]
      _ ≤ (r*r)*(n*x) := Nat.mul_le_mul_left _ h2
      _ = n*(r*r*x) := by ring
      _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left n hn
  by_contra! hf
  exact hs.not_gt (Nat.pow_lt_pow_left hf (by decide))

theorem certify_rich {r : ℕ} {I : Finset ℕ} {x n M : ℕ} (hr : r*r*x ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hx : 0 < x) (hl : 16384 ≤ n)
    (hxn : x ≤ n) (hn : n ≤ M*x)
    (hmem : n ∈ rich I δ x) : abundant r (δ / M) n := by
  obtain ⟨_,hp,hq⟩ := mem_filter.mp hmem
  have he : (choices 1 x n).Nonempty := by
    by_contra hn'
    rw [score, not_nonempty_iff_eq_empty.mp hn',card_empty,Nat.cast_zero,zero_mul] at hp
    exact (show 0 < δ*(x:ℝ) by positivity).not_ge hp
  refine ⟨hl,choice_even he,fun s hs => ⟨choices s x n,?_,fun _ h => ⟨(close_to_half hr h).1,(close_to_half hr h).2,(mem_filter.mp h).2.2.1,certified h⟩⟩⟩
  exact enlarge_score hδ hM hx hxn hn (by rcases hs with rfl|rfl; exact hp; exact hq)

theorem abundant_windows (st : AngleLaw) (r : ℕ) :
    ∃ k : ℕ, r < k ∧ ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ᶠ x : ℕ in atTop, c * x ≤
        (((Icc (base k*x) (roof k*x)).filter (abundant r δ)).card : ℝ) := by
  obtain ⟨k,hr,h⟩ := cross_mass st actual_gap r
  have hk : 0 < k := by omega
  have hl : 0 < base k := by unfold base; positivity
  have hM : 0 < roof k := by unfold roof; positivity
  obtain ⟨K,hK,hu⟩ := upper_bound actual_sieve _ hM
  have hδ := cutoff_pos hK hM
  refine ⟨k,hr,cutoff K (roof k) / ↑(roof k),proportion K (roof k),
    by positivity,proportion_pos hK hM,?_⟩
  filter_upwards [h,hu,eventually_ge_atTop 16384] with x hpair hup hx
  have hx' : 0 < x := by omega
  obtain ⟨i,j,hij,hjk,hm⟩ := hpair
  have hsub : Icc (base k*x) (roof k*x) ⊆ Icc 1 (roof k*x) :=
    Icc_subset_Icc (show 0 < base k*x by positivity) le_rfl
  refine (many_rich hx' hK hM hsub hup (hm.trans (product_lower hx' hij hjk))).trans ?_
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  have hn' := (mem_filter.mp hn).1
  have hnx := (Nat.le_mul_of_pos_left x (show 0 < base k by positivity)).trans (mem_Icc.mp hn').1
  have hrr : r*r ≤ k*k := Nat.mul_le_mul hr.le hr.le
  have hsmall : r*r*x ≤ n :=
    (Nat.mul_le_mul_right x (show r*r ≤ base k by unfold base; omega)).trans (mem_Icc.mp hn').1
  exact mem_filter.mpr ⟨hn',certify_rich hsmall hδ hM hx' (hx.trans hnx) hnx (mem_Icc.mp hn').2 hn⟩

/-- A positive proportion in every fixed relative interval. As r increases the
interval contracts towards Y and both witnessed primes are forced towards n/2. -/
theorem positive_proportion (st : AngleLaw) (r : ℕ) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      c * Y ≤ (((Ioc (r*Y / (r+1)) Y).filter (abundant r δ)).card : ℝ) := by
  obtain ⟨k,hr,δ,c,hδ,hc,ha⟩ := abundant_windows st r
  obtain ⟨X,hX⟩ := eventually_atTop.mp ha
  have hk : 0 < k := by omega
  have hL : 0 < base k := by unfold base; positivity
  have hM : 0 < roof k := by unfold roof; positivity
  have hs : r * roof k + 1 ≤ (r+1) * base k := by
    have h := Nat.mul_le_mul_right k hr.le
    unfold roof base
    rw [mul_add,add_mul,one_mul,mul_left_comm r 4]
    omega
  refine ⟨δ,c / ↑(2 * roof k),hδ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((max (r * roof k + 1) X) * roof k)] with Y hY
  let x : ℕ := Y / roof k
  have hx : max (r * roof k + 1) X ≤ x := (Nat.le_div_iff_mul_le hM).mpr hY
  have hy : roof k * x ≤ Y := Nat.mul_div_le Y (roof k)
  have hy' : Y < roof k*(x+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  have hlo : r*Y / (r+1) < base k*x := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr
    calc
      _ ≤ r * (roof k * (x+1)) := Nat.mul_le_mul_left _ hy'.le
      _ = r * roof k * x + r * roof k := by ring
      _ < (r * roof k + 1)*x := by rw [add_mul,one_mul]; omega
      _ ≤ (r+1)*base k*x := Nat.mul_le_mul_right _ hs
      _ = _ := by rw [mul_assoc (r+1),mul_comm (r+1)]
  have hhi : Y ≤ 2 * roof k * x := by
    have hh := Nat.mul_le_mul_left (roof k) (show 1 ≤ x by omega)
    rw [mul_one] at hh
    rw [mul_add,mul_one] at hy'
    rw [mul_assoc]
    omega
  have hM' : 0 < (↑(2*roof k) : ℝ) := by positivity
  calc
    _ ≤ c / ↑(2*roof k) * (↑(2*roof k*x) : ℝ) := by gcongr
    _ = c * x := by rw [Nat.cast_mul (2*roof k) x]; field_simp
    _ ≤ _ := (hX x (by omega)).trans (Nat.cast_le.mpr (card_le_card (by
      intro n hn
      obtain ⟨h,h'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo.trans_le (mem_Icc.mp h).1,
        (mem_Icc.mp h).2.trans hy⟩,h'⟩)))

/-- A direct specialization with precisely the witness demanded in the task. -/
def has_both (n : ℕ) : Prop :=
  16384 ≤ n ∧ Even n ∧
    ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ q : ℕ, q.Prime ∧ q ∣ certificate n ∧ (Nat.sqrt q : ℤ) < s * trace q

theorem abundant_both {δ : ℝ} {r n : ℕ} (hδ : 0 < δ) (h : abundant r δ n) :
    has_both n := by
  obtain ⟨hn,he,h⟩ := h
  refine ⟨hn,he,fun s hs => ?_⟩
  obtain ⟨Q,hQ,hQ'⟩ := h s hs
  have hne : Q.Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn',card_empty,Nat.cast_zero,zero_mul] at hQ
    have : 0 < n := by omega
    exact (show 0 < δ*(n:ℝ) by positivity).not_ge hQ
  obtain ⟨q,hq⟩ := hne
  exact ⟨q,(hQ' q hq).2.2.2⟩

theorem dyadic_GN11 (st : AngleLaw) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
    c * Y ≤ (((Ioc (Y / 2) Y).filter has_both).card : ℝ) := by
  obtain ⟨δ,c,hδ,hc,hm⟩ := positive_proportion st 1
  refine ⟨c,hc,?_⟩
  filter_upwards [hm] with Y hY
  rw [one_mul] at hY
  refine hY.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  obtain ⟨h,h'⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,abundant_both hδ h'⟩


/- A small bridge to the separate exceptional-set argument.
The normalization here is trace divided by √q, in [-2,2]. -/
namespace Quartic

def minor (u : ℝ) : ℝ := (u-1)*(u+2)*(3*u+2)^2 / 256

/-- The nonconstant summands are characters of symmetric powers 1 through 4. -/
theorem sym_expansion (u : ℝ) :
    256 * minor u =
      8 + 22*u + 25*(u^2-1) + 21*(u^3-2*u) + 9*(u^4-3*u^2+1) := by
  unfold minor
  ring

theorem lower_test {u : ℝ} (hu : -2 ≤ u) (hu' : u ≤ 2) :
    minor u ≤ if 1 ≤ u then (1 : ℝ) else 0 := by
  unfold minor
  split
  · rename_i hlo
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 256)).mpr
    have h1 : 0 ≤ u-1 := by linarith
    have h2 : 0 ≤ u+2 := by linarith
    have h3 : 0 ≤ 3*u+2 := by linarith
    calc
      _ ≤ 1 * 4 * (8 : ℝ)^2 := by gcongr <;> linarith
      _ = _ := by norm_num
  · rename_i hlo
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      (by norm_num)

def signal (s : ℤ) (q : ℕ) : ℝ := ((s * trace q : ℤ) : ℝ) / √(q:ℝ)

theorem pointwise {q : ℕ} (hq : q.Prime) (s : ℤ)
    (hz : |signal s q| ≤ 2) :
    minor (signal s q) ≤ if (q.sqrt:ℤ) < s * trace q then (1:ℝ) else 0 := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hs : 0 < √(q : ℝ) := by positivity
  simp only [trace_gap hq, ← one_le_div hs]
  exact lower_test (abs_le.mp hz).1 (abs_le.mp hz).2

theorem bounded (st : AngleLaw) {q : ℕ} (hq : q.Prime)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    |signal s q| ≤ 2 := by
  obtain ⟨α, ht, _⟩ := st
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hroot : √(q : ℝ) ≠ 0 := (by positivity : 0 < √(q : ℝ)).ne'
  have h : signal s q = (s : ℝ) * 2 * cos (α q) := by
    unfold signal
    rw [Int.cast_mul, trace_formula hq (ht q hq).2]
    field_simp
  rw [h, abs_mul]
  have hs' : |(s : ℝ) * 2| = 2 := by rcases hs with rfl | rfl <;> norm_num
  rw [hs']
  linarith [abs_cos_le_one (α q)]

/-- For a finite collection of Goldbach pairs, turn the analytic lower bound
into a lower bound on the number of distinct signed witnesses. -/
theorem count_bound (st : AngleLaw) {n : ℕ} (S : Finset ℕ)
    (hall : ∀ q ∈ S, q.Prime ∧ (n-q).Prime ∧ n < 2*q)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∑ q ∈ S, minor (signal s q) * log q * log (n-q : ℕ) ≤
      ((S.filter fun q => (q.sqrt:ℤ) < s * trace q).card : ℝ) * (log n)^2 := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,hp',_⟩ := hall q hq
  have h₁ : 1 ≤ q := hp.pos
  have h₂ : 1 ≤ n-q := hp'.pos
  have l₁ := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast h₁)
  have l₂ := log_nonneg (show (1:ℝ) ≤ (↑(n-q) : ℝ) by exact_mod_cast h₂)
  have l₃ : log q ≤ log n := log_le_log (by positivity)
    (by exact_mod_cast (show q ≤ n by omega))
  have l₄ : log (n-q : ℕ) ≤ log n := log_le_log (by positivity)
    (by exact_mod_cast (Nat.sub_le n q))
  calc
    _ ≤ (if (q.sqrt:ℤ) < s * trace q then (1:ℝ) else 0) * log q * log (n-q : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pointwise hp s (bounded st hp hs)) l₁) l₂
    _ ≤ _ := by
      split
      · rw [one_mul,sq]
        exact mul_le_mul l₃ l₄ l₂ (l₁.trans l₃)
      · simp

end Quartic

end OppositeTraces
end
end
