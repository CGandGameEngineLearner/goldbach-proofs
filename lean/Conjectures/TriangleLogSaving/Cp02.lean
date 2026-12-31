import Mathlib
import Conjectures.TriangleLogSaving.Cp01.KAsymptotics

/-!
# CP02. Averaging the reflected prime condition

We use sariabell's CP01 asymptotics, the two strict bounds on their
constants, and its estimates for counting primes and summing reciprocals.
The short product bound below adapts the argument in the private lemma
cpCost_le_nine of CP01.Combinatorics.

Fix the first summand x. For each of the three counts the allowed n form
one interval, and the weight is constant on it. All contributing x are
odd for X ≥ 1024, so every prime in the translated interval gives an even n.
The prime number theorem gives an additive error uniform in both endpoints.
There are O(X / log X) possible rough first summands by an induction on
the available number of prime factors. This saves the logarithm needed to
compare the total error with the two positive margins from CP01.
-/

open Filter Topology Finset
open scoped Classical
open Conjectures.TriangleLogSaving.Cp01
noncomputable section
namespace QP2

def rough (X : ℕ) := (range X).filter fun x => 2 ≤ x ∧ X < x.minFac ^ 5

namespace RoughCount

def part (X y : ℕ) : Finset ℕ := (rough X).filter (· ≤ y)
def primes (X : ℕ) : Finset ℕ := primesIn ((X : ℝ) ^ (1 / 5 : ℝ)) X

lemma mem_primes {X p : ℕ} : p ∈ primes X ↔ p.Prime ∧ X < p ^ 5 ∧ p ≤ X := by
  rw [primes, mem_primesIn (by positivity) (by positivity), one_div,
    Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_cast

lemma empty {X y : ℕ} (hy : y ^ 5 ≤ X) : part X y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  simp only [part, rough, mem_filter, mem_range] at hx
  obtain ⟨⟨_,hx2,hx5⟩,hxy⟩ := hx
  have hp := (Nat.minFac_le (by omega : 0 < x)).trans hxy
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hp 5).trans hy)) hx5

lemma split_card (X y : ℕ) :
    (part X y).card ≤ Nat.primeCounting y + ∑ p ∈ primes X, (part X (y / p)).card := by
  let B := (range (y + 1)).filter Nat.Prime
  let A (p : ℕ) := (part X (y / p)).image (fun q => p * q)
  have hsub : part X y ⊆ B ∪ (primes X).biUnion A := by
    intro x hx
    simp only [part, rough, mem_filter, mem_range] at hx
    obtain ⟨⟨hxX,hx2,hx5⟩,hxy⟩ := hx
    apply mem_union.mpr
    by_cases hp' : x.Prime
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩)
    right
    have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : x.minFac ∈ primes X :=
      mem_primes.mpr ⟨hp,hx5,(Nat.minFac_le (by omega)).trans hxX.le⟩
    obtain ⟨q,hq⟩ := Nat.minFac_dvd x
    have hpq : x.minFac ≤ q := by
      apply Nat.le_of_mul_le_mul_right _ hp.pos
      rw [mul_comm q, ← hq, ← sq]
      exact Nat.minFac_sq_le_self (by omega) hp'
    have hq2 := hp.two_le.trans hpq
    have hqd : q ∣ x := ⟨x.minFac, by rw [mul_comm q]; exact hq⟩
    have hqX := (Nat.le_of_dvd (by omega) hqd).trans_lt hxX
    have hm : x.minFac ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (dvd_trans (Nat.minFac_dvd q) hqd)
    have hqy : q ≤ y / x.minFac := by
      rw [Nat.le_div_iff_mul_le hp.pos, mul_comm q, ← hq]
      exact hxy
    refine mem_biUnion.mpr ⟨x.minFac,hpm,mem_image.mpr ⟨q,?_,hq.symm⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqX,hq2,
      hx5.trans_le (Nat.pow_le_pow_left hm 5)⟩,hqy⟩
  have hB : B.card = Nat.primeCounting y := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc
    _ ≤ B.card + ((primes X).biUnion A).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [hB]
      exact Nat.add_le_add_left (card_biUnion_le.trans
        (sum_le_sum fun p _ => (card_image_le : (A p).card ≤ (part X (y / p)).card))) _

lemma reciprocal : ∀ᶠ X : ℕ in atTop, (∑ p ∈ primes X, (1 : ℝ) / p) ≤ 5 := by
  have h := prime_recip_sum_tendsto (α := (1 / 5 : ℝ)) (β := 1)
    (by norm_num) (by norm_num)
  have hlog : Real.log (1 / (1 / 5)) < 5 := by
    apply (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt
    norm_num
  filter_upwards [h.eventually_lt_const hlog] with X hX
  simpa only [primes,Real.rpow_one] using hX.le

lemma prime_bound : ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, X < y ^ 5 →
    (Nat.primeCounting y : ℝ) * Real.log X ≤ 10 * y := by
  obtain ⟨M,hM,hπ⟩ := eventually_primeCounting_bounds (η := 1) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M^5)),
    eventually_ge_atTop (1 : ℕ)] with X hX hX1
  intro y hy
  have hxy : (X : ℝ) < (y : ℝ)^5 := by exact_mod_cast hy
  have hMy : M ≤ y := by
    by_contra! h
    exact hxy.not_ge ((pow_le_pow_left₀ (by positivity) h.le 5).trans hX)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog : Real.log X ≤ 5 * Real.log y := by
    have h := Real.log_le_log (by exact_mod_cast hX1 : (0 : ℝ) < X) hxy.le
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hpy := (hπ y hMy).2
  rw [Nat.floor_natCast] at hpy
  calc
    _ ≤ (Nat.primeCounting y : ℝ) * (5 * Real.log y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ ((1 + 1) * ((y : ℝ) / Real.log y)) * (5 * Real.log y) :=
      mul_le_mul_of_nonneg_right hpy (by positivity)
    _ = _ := by field_simp; ring

lemma reduce_pow {X y k p : ℕ} (hX : 0 < X) (hy : y ^ 5 ≤ X ^ (k + 1))
    (hp : p ∈ primes X) : (y / p) ^ 5 ≤ X ^ k := by
  have hp5 := (mem_primes.mp hp).2.1
  apply Nat.le_of_mul_le_mul_right _ hX
  calc
    _ ≤ (y / p) ^ 5 * p ^ 5 := Nat.mul_le_mul_left _ hp5.le
    _ = (y / p * p) ^ 5 := (mul_pow _ _ _).symm
    _ ≤ y ^ 5 := Nat.pow_le_pow_left (Nat.div_mul_le_self y p) 5
    _ ≤ X ^ k * X := by rw [← pow_succ]; exact hy

lemma bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, y ^ 5 ≤ X ^ k →
    ((part X y).card : ℝ) * Real.log X ≤ C * y := by
  induction k with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    intro y hy
    rw [pow_zero] at hy
    rw [empty (hy.trans hX),card_empty,Nat.cast_zero,zero_mul]
    positivity
  | succ k ih =>
    obtain ⟨C,hC,hprev⟩ := ih
    refine ⟨10 + C * 5, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hprev, prime_bound, reciprocal]
      with X hX hprevX hπ hsum
    intro y hy
    by_cases hyX : y ^ 5 ≤ X
    · rw [empty hyX,card_empty,Nat.cast_zero,zero_mul]
      positivity
    have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
    have hs : ((part X y).card : ℝ) ≤
        (Nat.primeCounting y : ℝ) + ∑ p ∈ primes X, ((part X (y / p)).card : ℝ) := by
      exact_mod_cast split_card X y
    apply (mul_le_mul_of_nonneg_right hs hlog).trans
    rw [add_mul, sum_mul]
    calc
      _ ≤ 10 * (y : ℝ) + ∑ p ∈ primes X, C * y * ((1 : ℝ) / p) := by
        refine add_le_add (hπ y (lt_of_not_ge hyX)) (sum_le_sum fun p hp => ?_)
        calc
          _ ≤ C * (↑(y / p) : ℝ) := hprevX _ (reduce_pow hX hy hp)
          _ ≤ C * ((y : ℝ) / p) := mul_le_mul_of_nonneg_left Nat.cast_div_le hC.le
          _ = _ := by ring
      _ = 10 * (y : ℝ) + C * y * (∑ p ∈ primes X, (1 : ℝ) / p) := by rw [mul_sum]
      _ ≤ 10 * (y : ℝ) + C * y * 5 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by ring

end RoughCount

theorem rough_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ((rough X).card : ℝ) * Real.log X ≤ C * X := by
  obtain ⟨C,hC,h⟩ := RoughCount.bound 5
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  have he : RoughCount.part X X = rough X := by
    apply filter_true_of_mem
    intro x hx
    exact (mem_range.mp (mem_filter.mp hx).1).le
  rw [← he]
  exact hX X le_rfl

theorem pnt_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, X ≤ 3*a → a ≤ b → b ≤ 2*X →
      |(((Ico a b).filter Nat.Prime).card : ℝ) * Real.log X - ((b : ℝ) - a)| ≤ ε * X := by
  let η : ℝ := min 1 (ε/12)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε/12 := min_le_right _ _
  obtain ⟨X₀, h₀, hpnt⟩ := eventually_primeCounting_bounds hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*X₀)),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4 * Real.exp (Real.log 4 / η)))] with X hX hE
  intro a b ha hab hb
  have hXpos : 0 < (X : ℝ) := by linarith only [hX, h₀]
  have ha' : (X : ℝ) ≤ 3*(a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hb
  have endpoint (x : ℝ) (hlo : (X : ℝ) ≤ 4*x) (hhi : x ≤ 2*(X : ℝ)) :
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log X - x| ≤ ε/2 * X := by
    have hx₀ : X₀ ≤ x := by linarith only [hX, hlo]
    have hx : 1 < x := by linarith only [hx₀, h₀]
    have hxpos := zero_lt_one.trans hx
    have hlog := Real.log_pos hx
    have hsmall : Real.log 4 ≤ Real.log x * η := by
      rw [← div_le_iff₀ hη, ← Real.exp_le_exp, Real.exp_log hxpos]
      linarith only [hE, hlo]
    have h₁ := Real.log_le_log hXpos hlo
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h₁
    have h₂ := Real.log_le_log hxpos (show x ≤ 4*(X:ℝ) by linarith only [hhi, hXpos])
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h₂
    obtain ⟨pl, pu⟩ := hpnt x hx₀
    have p₁ := mul_le_mul_of_nonneg_right pl hlog.le
    have p₂ := mul_le_mul_of_nonneg_right pu hlog.le
    rw [mul_assoc, div_mul_cancel₀ x hlog.ne'] at p₁ p₂
    have p₀ : 0 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    have p₃ : (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ≤ 2 * x :=
      p₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hη₁]) hxpos.le)
    have p₄ := mul_le_mul_of_nonneg_right p₃ hη.le
    have p₅ := mul_le_mul_of_nonneg_left hsmall p₀
    have p₆ := mul_le_mul_of_nonneg_left h₁ p₀
    have p₇ := mul_le_mul_of_nonneg_left h₂ p₀
    have p₈ := mul_le_mul_of_nonneg_left hhi hη.le
    have p₉ := mul_le_mul_of_nonneg_right hηε hXpos.le
    rw [abs_le]
    constructor <;> linarith only [p₁, p₂, p₄, p₅, p₆, p₇, p₈, p₉]
  have hA := abs_le.mp (endpoint ((a:ℝ)-1)
    (by linarith only [ha', hX, h₀]) (by linarith only [hab', hb']))
  have hB := abs_le.mp (endpoint ((b:ℝ)-1)
    (by linarith only [ha', hab', hX, h₀]) (by linarith only [hb']))
  have hA₀ : 0 ≤ (a:ℝ)-1 := by linarith only [ha', hX, h₀]
  have hAB : (a:ℝ)-1 ≤ (b:ℝ)-1 := by linarith only [hab']
  have heq : (Ico a b).filter Nat.Prime = primesIn ((a:ℝ)-1) ((b:ℝ)-1) := by
    ext p
    have h₁ : (a:ℝ)-1 < p ↔ a ≤ p := by
      rw [sub_lt_iff_lt_add]
      exact_mod_cast (show a < p+1 ↔ a ≤ p by omega)
    have h₂ : (p:ℝ) ≤ (b:ℝ)-1 ↔ p < b := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show p+1 ≤ b ↔ p < b by omega)
    rw [mem_filter, mem_Ico, mem_primesIn hA₀ (hA₀.trans hAB), h₁, h₂]
    tauto
  rw [heq, primesIn_card_eq hA₀ hAB,
    Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono hAB)), abs_le]
  constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]


/-- Transfer a positive lower bound at scale n / (4 log n) to the whole dyadic
interval. The factor eight accounts for the normalisation and log n ≤ 2 log X. -/
private theorem margin_dyadic {X n : ℕ} (hX : 2 ≤ X) (hn : n ∈ Ico X (2*X))
    {c a : ℝ} (hc : 0 < c) (ha : c < a / ((n : ℝ) / (4 * Real.log n))) :
    c / 8 * (X : ℝ) ≤ a * Real.log X := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnp : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog := Real.log_pos hn1
  have hap : 0 < a :=
    (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < n / (4 * Real.log n))).mp
      (hc.trans ha)
  have hbound : Real.log n ≤ 2 * Real.log X := by
    have nsq : n ≤ X ^ 2 := hhi.le.trans (by rw [sq]; exact Nat.mul_le_mul_right X hX)
    have h := Real.log_le_log hnp (show (n : ℝ) ≤ (X : ℝ)^2 by exact_mod_cast nsq)
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  rw [div_div_eq_mul_div, lt_div_iff₀ hnp] at ha
  have h1 := mul_le_mul_of_nonneg_left hbound hap.le
  have h2 := mul_le_mul_of_nonneg_left (show (X : ℝ) ≤ n by exact_mod_cast hlo) hc.le
  linarith only [ha,h1,h2]

/-- Both gaps of CP01 have positive limits. Adding them gives the K bound. -/
theorem main_margin : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2*X),
    δ * (X : ℝ) ≤ (cpK n : ℝ) * Real.log X ∧
    δ * (X : ℝ) ≤ (21000 * (cpT n : ℝ) - 2008 * (cpK n : ℝ) - 9000 * (cpU n : ℝ)) * Real.log X ∧
    δ * (X : ℝ) ≤ (2009 * (cpK n : ℝ) + 9000 * (cpU n : ℝ) - 21000 * (cpT n : ℝ)) * Real.log X := by
  have hL := ((cpT_tendsto.const_mul 21000).sub (cpK_tendsto.const_mul 2008)).sub
    (cpU_tendsto.const_mul 9000)
  have hR := ((cpK_tendsto.const_mul 2009).add (cpU_tendsto.const_mul 9000)).sub
    (cpT_tendsto.const_mul 21000)
  have hLpos : 0 < 21000 * Real.log (4/3) - 2008 * K_const - 9000 * Real.log (3/2) := by
    linarith only [cp01_lower_gap]
  obtain ⟨c,hc,hsmall⟩ := exists_between (lt_min hLpos (sub_pos.mpr cp01_upper_gap))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hL.eventually (lt_mem_nhds (lt_min_iff.mp hsmall).1)).and
      (hR.eventually (lt_mem_nhds (lt_min_iff.mp hsmall).2)))
  refine ⟨c / 8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with X hXN hX
  intro n hn
  obtain ⟨h1,h2⟩ := hN n (hXN.trans (mem_Ico.mp hn).1)
  simp only [← mul_div_assoc, ← sub_div, ← add_div] at h1 h2
  have h3 := margin_dyadic hX hn hc h1
  have h4 := margin_dyadic hX hn hc h2
  refine ⟨?_, h3, h4⟩
  have h5 : 0 ≤ c / 8 * (X : ℝ) := by positivity
  linarith only [h3,h4,h5]


/-- A vertical section over a fixed first summand. -/
def strip (P : ℕ → ℕ → Prop) (X x : ℕ) :=
  (Ico X (2*X)).filter fun n => x ∈ cpI n ∧ P n x

def counted (n x : ℕ) := Even n ∧ (n-x).Prime

def intervalBound (X : ℕ) (ε : ℝ) : Prop :=
  ∀ a b : ℕ, X ≤ 3*a → a ≤ b → b ≤ 2*X →
    |(((Ico a b).filter Nat.Prime).card : ℝ) * Real.log X - ((b : ℝ) - a)| ≤ ε * X

structure Data (P : ℕ → ℕ → Prop) (w : ℕ → ℕ) : Prop where
  onRough : ∀ n x, P n x → n < x.minFac ^ 5
  convex : ∀ a b c x, a ≤ b → b ≤ c → P a x → P c x → P b x
  bounded : ∀ n x, x ∈ cpI n → P n x → w x ≤ 9

lemma line_est {X x : ℕ} {P : ℕ → ℕ → Prop} {w : ℕ → ℕ} {ε : ℝ}
    (hd : Data P w) (hx : x ∈ rough X) (hX : 1024 ≤ X)
    (he : 0 < ε) (hp : intervalBound X ε) :
    |(((strip P X x).filter fun n => counted n x).card : ℝ) * w x * Real.log X -
       ((strip P X x).card : ℝ) * w x| ≤ ε * X * 9 := by
  by_cases ht : (strip P X x).Nonempty
  · let a := (strip P X x).min' ht
    let b := (strip P X x).max' ht
    have ha : a ∈ strip P X x := min'_mem _ ht
    have hb : b ∈ strip P X x := max'_mem _ ht
    obtain ⟨haX, hia, hpa⟩ := mem_filter.mp ha
    obtain ⟨hbX, hib, hpb⟩ := mem_filter.mp hb
    have hw : (w x : ℝ) ≤ 9 := by exact_mod_cast hd.bounded a x hia hpa
    have hab : a ≤ b := le_max' _ a ha
    simp only [mem_Ico] at haX hbX
    simp only [cpI, mem_filter, mem_range] at hia hib
    have hf : strip P X x = Ico a (b+1) := by
      ext n
      rw [mem_Ico]
      constructor
      · intro hn
        exact ⟨min'_le _ n hn, Nat.lt_succ_of_le (le_max' _ n hn)⟩
      · rintro ⟨hl, hu⟩
        refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_, hd.convex a n b x hl
          (by omega) hpa hpb⟩
        simp only [cpI, mem_filter, mem_range]
        omega
    have hxo : x % 2 = 1 := by
      have hm := (mem_filter.mp hx).2.2
      have h2 : ¬ 2 ∣ x := fun h => by rw [(Nat.minFac_eq_two_iff x).mpr h] at hm; omega
      omega
    have hcnt :
        ((Ico a (b+1)).filter fun n => counted n x).card =
        ((Ico (a-x) (b+1-x)).filter Nat.Prime).card := by
      apply card_bij (fun n _ => n-x)
      · intro n hn
        obtain ⟨hi,hp1⟩ := mem_filter.mp hn
        rw [mem_Ico] at hi
        exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), hp1.2⟩
      · intro n hn m hm heq
        simp only [mem_filter, mem_Ico] at hn hm
        omega
      · intro p h
        obtain ⟨hpi, hpr⟩ := mem_filter.mp h
        rw [mem_Ico] at hpi
        have hpo := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
        refine ⟨p+x, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩, by omega⟩
        exact ⟨Nat.even_iff.mpr (by omega), by simpa using hpr⟩
    rw [hf, hcnt, Nat.card_Ico]
    have h := hp (a-x) (b+1-x) (by omega) (by omega) (by omega)
    have H : ((b+1-a : ℕ) : ℝ) = ((b+1-x : ℕ) : ℝ) - ((a-x : ℕ) : ℝ) := by
      rw [← Nat.cast_sub (by omega : a-x ≤ b+1-x), show b+1-x-(a-x) = b+1-a by omega]
    rw [H, mul_right_comm _ (w x : ℝ), ← sub_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul h hw (by positivity) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp only [filter_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity


def whole (X : ℕ) (P G : ℕ → ℕ → Prop) (w : ℕ → ℕ) : ℝ :=
  ∑ n ∈ Ico X (2*X), ∑ x ∈ (cpI n).filter (G n), if P n x then (w x : ℝ) else 0

lemma transpose {P : ℕ → ℕ → Prop} {w : ℕ → ℕ} (hd : Data P w)
    (G : ℕ → ℕ → Prop) {X : ℕ} (hX : 1024 ≤ X) :
    whole X P G w =
      ∑ x ∈ rough X, (((strip P X x).filter fun n => G n x).card : ℝ) * w x := by
  unfold whole
  calc
    _ = ∑ n ∈ Ico X (2*X), ∑ x ∈ rough X,
          if n ∈ (strip P X x).filter (fun m => G m x) then (w x : ℝ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [mem_filter, strip]
      constructor
      · rintro ⟨⟨hi, hg⟩, hp⟩
        refine ⟨?_, ⟨hn, hi, hp⟩, hg⟩
        have h := hd.onRough n x hp
        simp only [cpI, mem_range, mem_filter] at hi
        rw [mem_Ico] at hn
        simp only [rough, mem_filter, mem_range]
        omega
      · rintro ⟨_, ⟨_, hi, hp⟩, hg⟩
        exact ⟨⟨hi, hg⟩, hp⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]
      have he : ((Ico X (2*X)).filter fun n => n ∈ (strip P X x).filter (fun m => G m x)) =
          (strip P X x).filter (fun n => G n x) := by
        ext n
        simp only [strip, mem_filter]
        tauto
      rw [he, sum_const, nsmul_eq_mul]

def allRows (_ _ : ℕ) : Prop := True

lemma transfer_at {P : ℕ → ℕ → Prop} {w : ℕ → ℕ} {X : ℕ} {ε : ℝ}
    (hd : Data P w) (hX : 1024 ≤ X) (he : 0 < ε) (hp : intervalBound X ε) :
    |whole X P counted w * Real.log X - whole X P allRows w| ≤
      (rough X).card * (ε * X * 9) := by
  rw [transpose hd counted hX, transpose hd allRows hX, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ rough X, ε * X * 9 := by
      refine sum_le_sum fun x hx => ?_
      have hh : ((strip P X x).filter fun n => allRows n x) = strip P X x :=
        filter_true_of_mem fun _ _ => trivial
      rw [hh]
      exact line_est hd hx hX he hp
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma transfer {P : ℕ → ℕ → Prop} {w : ℕ → ℕ} (hd : Data P w)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
    |(whole X P counted w * Real.log X - whole X P allRows w) * Real.log X| ≤ η * X^2 := by
  obtain ⟨C, hC, hrough⟩ := rough_bound
  let ε := η / (9*C)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_ge_atTop 1024, pnt_window he, hrough] with X hX hp hr
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  rw [abs_mul, abs_of_nonneg hL]
  refine (mul_le_mul_of_nonneg_right (transfer_at hd hX he hp) hL).trans ?_
  calc
    _ = ((rough X).card * Real.log X) * (ε * X * 9) := by ring
    _ ≤ (C*X) * (ε * X * 9) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by unfold ε; field_simp



def Tpred (n x : ℕ) : Prop :=
  ¬ x.Prime ∧ n < x.minFac^3 ∧ x.minFac^5 ≤ n^2
def Upred (n x : ℕ) : Prop :=
  ¬ x.Prime ∧ n < x.minFac^3 ∧ n^2 < x.minFac^5
def Kpred (n x : ℕ) : Prop :=
  ¬ x.Prime ∧ n < x.minFac^5

def unitCost (_x : ℕ) := 1
def baseCost (x : ℕ) := cpCost 0 x

lemma Tdata : Data Tpred unitCost := by
  refine ⟨fun _ x h => h.2.1.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos x)
    (by decide : 3 ≤ 5)), ?_, fun _ _ _ _ => (by decide : 1 ≤ 9)⟩
  intro a b c x hab hbc ha hc
  exact ⟨ha.1, hbc.trans_lt hc.2.1, ha.2.2.trans (Nat.pow_le_pow_left hab 2)⟩

lemma Udata : Data Upred unitCost := by
  refine ⟨fun _ x h => h.2.1.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos x)
    (by decide : 3 ≤ 5)), ?_, fun _ _ _ _ => (by decide : 1 ≤ 9)⟩
  intro a b c x _ hbc _ hc
  exact ⟨hc.1, hbc.trans_lt hc.2.1, (Nat.pow_le_pow_left hbc 2).trans_lt hc.2.2⟩

lemma cost_identity (n x : ℕ) :
    (if Kpred n x then (baseCost x : ℝ) else 0) = (cpCost n x : ℝ) := by
  by_cases hp : Kpred n x
  · have h0 : ¬ x.Prime ∧ 0 < x.minFac^5 := ⟨hp.1, (Nat.zero_le n).trans_lt hp.2⟩
    rw [ite_eq_left hp]
    unfold baseCost cpCost
    rw [ite_eq_left h0, ite_eq_left (show ¬ x.Prime ∧ n < x.minFac^5 from hp)]
  · rw [ite_eq_right hp]
    unfold cpCost
    rw [ite_eq_right (show ¬ (¬ x.Prime ∧ n < x.minFac^5) from hp), Nat.cast_zero]

-- The product argument in CP01's private cpCost_le_nine, with a fixed weight.
lemma Kdata : Data Kpred baseCost := by
  refine ⟨fun _ _ h => h.2, fun _ _ _ _ _ hbc _ hc => ⟨hc.1,hbc.trans_lt hc.2⟩, ?_⟩
  intro n x hx hp
  have hm := hp.2
  simp only [cpI, mem_filter, mem_range] at hx
  have hlim : (cpP x).card ≤ 4 := by
    have hd : (∏ p ∈ cpP x, p) ∣ x :=
      prod_primes_dvd x
        (fun p hp' => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp').1).prime)
        (fun p hp' => Nat.dvd_of_mem_primeFactors (mem_filter.mp hp').1)
    have hle : ∏ p ∈ cpP x, p ≤ x := Nat.le_of_dvd (by omega) hd
    have hb : x.minFac ^ (cpP x).card ≤ ∏ p ∈ cpP x, p := by
      rw [← prod_const]
      exact Finset.prod_le_prod fun p h => Nat.minFac_le_of_dvd
        (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    by_contra hf
    have hpow := Nat.pow_le_pow_right (Nat.minFac_pos x) (by omega : 5 ≤ (cpP x).card)
    omega
  have h0 : ¬ x.Prime ∧ 0 < x.minFac^5 := ⟨hp.1, (Nat.zero_le n).trans_lt hm⟩
  unfold baseCost cpCost
  rw [ite_eq_left h0]
  dsimp only
  omega

def row (P : ℕ → ℕ → Prop) (w : ℕ → ℕ) (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ x ∈ s, if P n x then (w x : ℝ) else 0

def reflected (n : ℕ) := (cpI n).filter fun x => (n-x).Prime
def T (n : ℕ) := ((reflected n).filter fun x => ¬ x.Prime ∧ n < x.minFac^3 ∧ x.minFac^5 ≤ n^2).card
def U (n : ℕ) := ((reflected n).filter fun x => ¬ x.Prime ∧ n < x.minFac^3 ∧ n^2 < x.minFac^5).card
def K (n : ℕ) := ∑ x ∈ reflected n, cpCost n x

lemma Trow (n : ℕ) (s : Finset ℕ) :
    row Tpred unitCost n s = (((s.filter fun x =>
    ¬ x.Prime ∧ n < x.minFac^3 ∧ x.minFac^5 ≤ n^2).card) : ℝ) := by
  simp only [row, unitCost, Nat.cast_one, sum_boole]
  congr 2
  ext x
  rw [mem_filter, mem_filter]
  rfl

lemma Urow (n : ℕ) (s : Finset ℕ) :
    row Upred unitCost n s = (((s.filter fun x =>
    ¬ x.Prime ∧ n < x.minFac^3 ∧ n^2 < x.minFac^5).card) : ℝ) := by
  simp only [row, unitCost, Nat.cast_one, sum_boole]
  congr 2
  ext x
  rw [mem_filter, mem_filter]
  rfl

lemma Krow (n : ℕ) (s : Finset ℕ) :
    row Kpred baseCost n s = ((∑ x ∈ s, cpCost n x : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun x _ => cost_identity n x



def plain (f : ℕ → ℕ) (X : ℕ) : ℝ := ∑ n ∈ Ico X (2*X), (f n : ℝ)
def result (f : ℕ → ℕ) (X : ℕ) : ℕ := ∑ n ∈ (Ico X (2*X)).filter Even, f n

lemma transfer_row {P : ℕ → ℕ → Prop} {w f g : ℕ → ℕ} (hd : Data P w)
    (hf : ∀ n, row P w n (cpI n) = f n)
    (hg : ∀ n, row P w n (reflected n) = g n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      |((result g X : ℝ) * Real.log X - plain f X) * Real.log X| ≤ η * X^2 := by
  filter_upwards [transfer hd hη] with X hx
  have h0 : whole X P allRows w = plain f X := by
    refine sum_congr rfl fun n _ => ?_
    have h : (cpI n).filter (allRows n) = cpI n := filter_true_of_mem fun _ _ => trivial
    rw [h]
    exact hf n
  have h1 : whole X P counted w = (result g X : ℝ) := by
    unfold result
    rw [Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : Even n
    · have h : (cpI n).filter (counted n) = reflected n := by
        ext x
        simp only [reflected, mem_filter, counted, hn, true_and]
      rw [ite_eq_left hn, h]
      exact hg n
    · have h : (cpI n).filter (counted n) = ∅ := by
        ext x
        simp [counted, hn]
      rw [ite_eq_right hn, h, sum_empty]
  rwa [h0, h1] at hx

lemma margin_sum {X : ℕ} {F : ℕ → ℝ} {δ : ℝ}
    (h : ∀ n ∈ Ico X (2*X), δ * X ≤ F n * Real.log X) :
    δ * (X : ℝ)^2 ≤ (∑ n ∈ Ico X (2*X), F n) * Real.log X := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*X-X = X by omega]
  exact le_of_eq (by ring)

lemma margins : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
    δ * (X : ℝ)^2 ≤ plain cpK X * Real.log X ∧
    δ * (X : ℝ)^2 ≤ (21000 * plain cpT X - 2008 * plain cpK X - 9000 * plain cpU X) * Real.log X ∧
    δ * (X : ℝ)^2 ≤ (2009 * plain cpK X + 9000 * plain cpU X - 21000 * plain cpT X) * Real.log X := by
  obtain ⟨δ, hδ, hm⟩ := main_margin
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm] with X hm
  refine ⟨margin_sum (F := fun n => cpK n) (fun n hn => (hm n hn).1), ?_, ?_⟩
  · unfold plain
    simp only [mul_sum, ← sum_sub_distrib]
    apply margin_sum
    exact fun n hn => (hm n hn).2.1
  · unfold plain
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply margin_sum
    exact fun n hn => (hm n hn).2.2



lemma value :
    ∃ a : ℕ, 1024 ≤ a ∧ ∀ X : ℕ, a ≤ X →
    0 < result K X ∧
    2008 * result K X + 9000 * result U X < 21000 * result T X ∧
    21000 * result T X < 2009 * result K X + 9000 * result U X := by
  obtain ⟨δ, hδ, hm⟩ := margins
  have he : 0 < δ / 40000 := by positivity
  have hT := transfer_row (f := cpT) (g := T) Tdata (fun n => Trow n (cpI n))
    (fun n => Trow n (reflected n)) he
  have hU := transfer_row (f := cpU) (g := U) Udata (fun n => Urow n (cpI n))
    (fun n => Urow n (reflected n)) he
  have hK := transfer_row (f := cpK) (g := K) Kdata (fun n => Krow n (cpI n))
    (fun n => Krow n (reflected n)) he
  obtain ⟨a,ha⟩ := eventually_atTop.1 (((hm.and hT).and hU).and hK)
  refine ⟨max 1024 a, le_max_left _ _, fun X hx => ?_⟩
  obtain ⟨⟨⟨⟨hmK, hm1, hm2⟩, ht⟩, hu⟩, hk⟩ := ha X ((le_max_right _ _).trans hx)
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hX : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hh : 0 < δ * (X : ℝ)^2 := by positivity
  have hl : 0 < (Real.log X)^2 := by positivity
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  obtain ⟨hk1,hk2⟩ := abs_le.mp hk
  have hk' : 0 < (result K X : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hk1, hmK, hh]
  have ht' : 2008 * (result K X : ℝ) + 9000 * (result U X : ℝ) < 21000 * (result T X : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hm1, ht1, hk2, hu2, hh]
  have hu' : 21000 * (result T X : ℝ) < 2009 * (result K X : ℝ) + 9000 * (result U X : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hm2, ht2, hk1, hu1, hh]
  exact ⟨by exact_mod_cast hk', by exact_mod_cast ht', by exact_mod_cast hu'⟩


end QP2
end


theorem Conjectures.TriangleLogSaving.Cp02 : (open scoped Classical in
let I := fun n : ℕ => (Finset.range n).filter fun x => n ≤ 4*x ∧ 2*x < n
let P := fun x : ℕ => x.primeFactors.filter fun p => p^2 ≤ x
let cost := fun (n x : ℕ) =>
  if ¬ x.Prime ∧ n < x.minFac^5 then
    let k := ∑ p ∈ P x, ∑ q ∈ P x,
      if p < q ∧ (p*q)^2 ≤ x then (1 : ℕ)
      else if p ≤ q ∧ p*q ∣ x ∧ x < (p*q)^2 ∧ (p*q)^3 < x^2 then 2 else 0
    3*(P x).card - (3+k)
  else (0 : ℕ)
let R := fun n : ℕ => (I n).filter fun x => (n-x).Prime
let T := fun n : ℕ => ((R n).filter fun x =>
  ¬ x.Prime ∧ n < x.minFac^3 ∧ x.minFac^5 ≤ n^2).card
let U := fun n : ℕ => ((R n).filter fun x =>
  ¬ x.Prime ∧ n < x.minFac^3 ∧ n^2 < x.minFac^5).card
let K := fun n : ℕ => ∑ x ∈ R n, cost n x
∃ a : ℕ, 1024 ≤ a ∧ ∀ X : ℕ, a ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let t := ∑ n ∈ E, T n
let u := ∑ n ∈ E, U n
let k := ∑ n ∈ E, K n
0 < k ∧ 2008*k + 9000*u < 21000*t ∧ 21000*t < 2009*k + 9000*u) := by
  exact QP2.value
