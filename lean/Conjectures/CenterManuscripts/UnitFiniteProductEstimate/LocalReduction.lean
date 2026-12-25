import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Local
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Absorb

-- Residue

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Ideal
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

theorem ramification_le :
    v.maximalIdeal.asIdeal.ramificationIdx ℤ ≤ Module.finrank ℚ K := by
  let I := v.maximalIdeal.asIdeal
  let q := normQ v
  have hq : 1 < q := normQ_gt v
  have hm : (q : ℤ) ∈ I.under ℤ := by
    rw [mem_under, map_natCast]
    exact absNorm_mem _
  have hn : I.under ℤ ≠ ⊥ := fun h ↦ by
    rw [h, mem_bot] at hm
    exact (show (q:ℤ) ≠ 0 by positivity) hm
  have h : span {(q : 𝓞 K)} ≤ I ^ (I.ramificationIdx ℤ) := by
    rw [← ramificationIdx'_eq_ramificationIdx (I.under ℤ) I hn]
    refine le_trans ?_ (le_pow_ramificationIdx' (p := I.under ℤ))
    rw [span_singleton_le_iff_mem]
    simpa only [map_natCast] using mem_map_of_mem (algebraMap ℤ (𝓞 K)) hm
  have hv := absNorm_dvd_absNorm_of_le h
  rw [absNorm_span_natCast, RingOfIntegers.rank, map_pow] at hv
  exact (Nat.pow_le_pow_iff_right hq).mp (Nat.le_of_dvd (by positivity) hv)

theorem integer_lt (x : 𝓞 K) :
    v (algebraMap (𝓞 K) K x) < 1 ↔ x ∈ v.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_lt_one_iff_mem]

theorem integer_eq (x : 𝓞 K) :
    v (algebraMap (𝓞 K) K x) = 1 ↔ x ∉ v.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_eq_one_iff_notMem]

theorem residue_prime :
    ∃ p : ℕ, p.Prime ∧ v (p:K) < 1 ∧ (∃ f : ℕ, 0 < f ∧ normQ v = p ^ f) := by
  obtain ⟨p,f,hf,hm,hp,he⟩ := exists_prime_and_absNorm_eq_pow v.maximalIdeal.asIdeal
  exact ⟨p,hp,by simpa only [map_natCast] using (integer_lt v _).mpr hm,f,hf,he⟩

theorem pow_residue {x : K} (hx : v x = 1) :
    v (1 - x ^ (normQ v - 1)) < 1 := by
  classical
  let I := v.maximalIdeal.asIdeal
  let φ := algebraMap (𝓞 K) K
  have hl : v.maximalIdeal.valuation K x ≤ 1 := by
    apply (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding'] at hx
    exact_mod_cast hx.le
  obtain ⟨a,b,hab⟩ := v.maximalIdeal.exists_primeCompl_mul_eq_of_integer x hl
  have hb : v (φ b) = 1 := (integer_eq v _).mpr b.property
  have ha : v (φ a) = 1 := by rw [show φ a = x * φ b from hab.symm, map_mul, hx, hb, one_mul]
  let n := normQ v - 1
  have hm : (b:𝓞 K) ^ n - a ^ n ∈ I := by
    have : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (ne_of_gt
      (lt_trans Nat.zero_lt_one (normQ_gt v)))
    let := Fintype.ofFinite (𝓞 K ⧸ I)
    let := Ideal.Quotient.field I
    have he : n = Fintype.card (𝓞 K ⧸ I) - 1 := by
      rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]; rfl
    have hu (c : 𝓞 K) (hc : v (φ c) = 1) : Ideal.Quotient.mk I c ^ n = 1 := by
      rw [he]
      exact FiniteField.pow_card_sub_one_eq_one _ fun h ↦
        (integer_eq v c).mp hc (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow, hu _ hb, hu _ ha, sub_self]
  have h := (integer_lt v _).mpr hm
  change v (φ _) < 1 at h
  rwa [map_sub, map_pow, map_pow, show φ a = x * φ b from hab.symm, mul_pow,
    ← one_sub_mul, map_mul, map_pow, hb, one_pow, mul_one] at h

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Lifting

/-! Lifting powers, with the exact strict inequality for the linear term to dominate. -/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Finset
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

lemma nat_le_one (n : ℕ) : v (n:K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (map_one v) (FinitePlace.add_le v)

lemma swap_sub (x y : K) : v (x-y) = v (y-x) := by
  rw [← neg_sub y x]
  exact v.val.map_neg _

lemma v_neg (x : K) : v (-x) = v x := v.val.map_neg x

lemma unit_of_close {x : K} (h : v (1-x) < 1) : v x = 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have h' : v (x-1) < v 1 := by rwa [swap_sub, map_one]
  simpa using hv.add_eq_right_of_lt (v_neg v) h'

lemma binomial_dvd {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) :
    p ∣ p.choose i := by
  have he := Nat.choose_mul_succ_eq (p-1) i
  rw [Nat.sub_add_cancel hp.pos] at he
  have hd : p ∣ p.choose i * (p-i) := he ▸ (dvd_mul_left p _)
  exact (hp.dvd_mul.mp hd).resolve_right fun h ↦
    (Nat.le_of_dvd (by omega : 0 < p-i) h).not_gt (by omega)

omit [NumberField K] in
lemma binomial_expand (x : K) {p : ℕ} (hp : 2 ≤ p) :
    x ^ p - 1 = ((x-1)*p +
      ∑ i ∈ range (p-2), (x-1)^(i+2) * (p.choose (i+2) : K)) + (x-1)^p := by
  have h := add_pow (x-1) 1 p
  rw [sub_add_cancel, sum_range_succ] at h
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h
  have hes (f : ℕ → K) : ∑ i ∈ range p, f i =
      (∑ i ∈ range (p-2), f (i+2)) + f 1 + f 0 := by
    conv_lhs => rw [show p = (p-2)+1+1 by omega, sum_range_succ', sum_range_succ']
  rw [hes, Nat.choose_one_right, Nat.choose_zero_right, pow_zero, pow_one, Nat.cast_one] at h
  rw [h]
  ring

lemma middle_bound {p : ℕ} (hp : p.Prime) (x : K) (hx : v (x-1) < 1) :
    v (∑ i ∈ range (p-2), (x-1)^(i+2) * (p.choose (i+2) : K)) ≤
      v (x-1)^2 * v (p:K) := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  rcases (range (p-2)).eq_empty_or_nonempty with he | he
  · rw [he, sum_empty, map_zero]
    exact mul_nonneg (sq_nonneg _) (apply_nonneg _ _)
  refine (hv.apply_sum_le_sup he).trans (sup'_le _ _ ?_)
  intro i hi
  rw [mem_range] at hi
  obtain ⟨a, ha⟩ := binomial_dvd hp (by omega : 0 < i+2) (by omega)
  rw [map_mul, map_pow, ha, Nat.cast_mul, map_mul]
  exact mul_le_mul (pow_le_pow_of_le_one (apply_nonneg v _) hx.le (by omega))
    (mul_le_of_le_one_right (apply_nonneg _ _) (nat_le_one v a))
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (sq_nonneg _)

/-- The two possible leading terms in the prime power expansion. -/
lemma prime_step {p : ℕ} (hp : p.Prime) {x : K} (hx : v (1-x) < 1) :
    (v (1-x) ^ (p-1) < v (p:K) → v (1-x^p) = v (1-x) * v (p:K)) ∧
    (v (p:K) ≤ v (1-x) ^ (p-1) → v (1-x^p) ≤ v (1-x)^p) := by
  by_cases he : 1-x = 0
  · rw [← sub_eq_zero.mp he]; simp
  have h0 := (FinitePlace.pos_iff (w := v)).mpr he
  rw [swap_sub] at hx h0
  rw [swap_sub v 1 x, swap_sub v 1 (x^p), binomial_expand x hp.two_le]
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have hP : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have ht := middle_bound v hp x hx
  have hs : v (x-1)^2 * v (p:K) < v ((x-1)*p) := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right h0 hx) hP
  have hsum := hv.add_eq_left_of_lt (v_neg v) (ht.trans_lt hs)
  have heq : v (x-1)^p = v (x-1) * v (x-1)^(p-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  constructor
  · intro h
    refine (hv.add_eq_left_of_lt (v_neg v) ?_).trans (hsum.trans (map_mul v _ _))

    rw [map_pow, hsum, map_mul, heq]; exact mul_lt_mul_of_pos_left h h0
  · intro h
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ (map_pow v _ _).le)
    rw [hsum, map_mul, heq]
    exact mul_le_mul_of_nonneg_left h h0.le

lemma conjugate_prime_unit {p r : ℕ} (hp : p.Prime) (hv : v (p:K) < 1)
    (hr : r.Prime) (hne : p ≠ r) : v (r:K) = 1 := by
  have hc : IsCoprime (p:𝓞 K) (r:𝓞 K) := by
    simpa using ((Nat.coprime_primes hp hr).mpr hne).isCoprime.map (algebraMap ℤ (𝓞 K))
  obtain ⟨a,b,hab⟩ := hc
  have hm : (p:𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    (integer_lt v _).mp (by simpa only [map_natCast] using hv)
  rw [← map_natCast (algebraMap (𝓞 K) K) r, integer_eq]
  intro h
  have h1 := v.maximalIdeal.asIdeal.add_mem (Ideal.mul_mem_left _ a hm)
    (Ideal.mul_mem_left _ b h)
  rw [hab] at h1
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem lifting {p : ℕ} (hp : p.Prime) (hv : v (p:K) < 1) (n : ℕ)
    {x : K} (hx : v (1-x) < 1) (h : v (1-x)^(p-1) < v (p:K)) :
    v (1-x^n) = v (1-x)*v (n:K) := by
  induction n using Nat.recOnMul generalizing x with
  | zero => simp
  | one => simp
  | prime r hr =>
    refine (prime_step v hr hx).1 ?_
    by_cases he : p = r
    · subst r; exact h
    rw [conjugate_prime_unit v hp hv hr he]
    exact pow_lt_one₀ (apply_nonneg v _) hx (by have := hr.two_le; omega)
  | mul a b ha hb =>
    have he := ha hx h
    have hl : v (1-x^a) ≤ v (1-x) := he.trans_le
      (mul_le_of_le_one_right (apply_nonneg _ _) (nat_le_one v _))
    rw [pow_mul, hb (hl.trans_lt hx) ((pow_le_pow_left₀ (apply_nonneg _ _) hl _).trans_lt h),
      he, Nat.cast_mul, map_mul, mul_assoc]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Depth

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

/-
Adapted from Matveev/HeightArith.lean in lean-matveev-theorem v0.2.0.
Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem (Apache-2.0).
-/
open Height.AdmissibleAbsValues in
lemma nat_height (n : ℕ) : logHeight₁ (n : K) ≤ Module.finrank ℚ K * log n := by
  rw [Height.logHeight₁_eq, ← NumberField.totalWeight_eq_finrank]
  have hnonarch : ∑ᶠ w : nonarchAbsVal (K := K), log⁺ (w.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun w ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (w.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one (by simp) w.val.map_one
        (isNonarchimedean _ w.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun w ↦ log⁺ (w (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun w _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [w.nonneg (n : K)]) (w.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl

lemma nat_local {n : ℕ} (hn : n ≠ 0) :
    -log (v (n:K)) ≤ Module.finrank ℚ K * log n :=
  (liouville v (Nat.cast_ne_zero.mpr hn)).trans (nat_height _)

lemma discrete {x : K} (hx : x ≠ 0) (hl : v x < 1) : log (normQ v) ≤ -log (v x) := by
  have h := Real.log_neg (FinitePlace.pos_iff.mpr hx) hl
  have h' : 0 < (ord v x : ℝ) * log (normQ v) := by
    rw [← neg_log_eq v hx]; exact neg_pos.mpr h
  have ho : 0 < (ord v x : ℝ) := pos_of_mul_pos_left h' (logQ_pos v).le
  have ho' : (1:ℤ) ≤ ord v x := Int.add_one_le_of_lt (by exact_mod_cast ho)
  rw [neg_log_eq v hx]
  exact le_mul_of_one_le_left (logQ_pos v).le (by exact_mod_cast ho')

/-- As long as we have not reached the strict lifting range, taking a p-th power
multiplies the order by at least p, and the accumulated exponent is at most 2d. -/
theorem small_deep_power {p : ℕ} (hp : p.Prime) (hpq : p ≤ normQ v)
    {x : K} (hx : v (1-x) < 1) (hn : ∀ m : ℕ, 0 < m → x^m ≠ 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 * Module.finrank ℚ K ∧ v (1-x^m) < 1 ∧
      v (1-x^m)^(p-1) < v (p:K) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hq := logQ_pos v
  have hp' := hp.pos
  have h2 := hp.two_le
  have hpos (m : ℕ) (hm : 0 < m) : 0 < v (1-x^m) :=
    FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hn m hm).symm)
  by_contra! h
  have step (m : ℕ) (hm : 0 < m) (hmd : m ≤ 2*d) (hl : v (1-x^m) < 1)
      (hlg : m * log (normQ v) ≤ -log (v (1-x^m))) :
      m * p ≤ 2*d ∧ v (1-x^(m*p)) < 1 ∧
      (↑(m*p:ℕ):ℝ) * log (normQ v) ≤ -log (v (1-x^(m*p))) := by
    have hb := h m hm hmd hl
    have ht := (prime_step v hp hl).2 hb
    have hle : m * (p-1) ≤ d := by
      have h1 := log_le_log (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hb
      rw [log_pow] at h1
      have h2' := nat_local v hp.ne_zero
      have h3 := mul_le_mul_of_nonneg_left
        (log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hpq)) (Nat.cast_nonneg d (α := ℝ))
      have h4 := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg (p-1) (α := ℝ))
      have hr : (↑(m * (p-1) : ℕ) : ℝ) * log (normQ v) ≤ d * log (normQ v) := by
        rw [Nat.cast_mul]
        dsimp [d] at *
        linarith only [h1,h2',h3,h4]
      exact_mod_cast (le_of_mul_le_mul_right hr hq)
    rw [← pow_mul] at ht
    refine ⟨(Nat.mul_le_mul_left m (show p ≤ 2*(p-1) by omega)).trans ?_,
      ht.trans_lt (pow_lt_one₀ (apply_nonneg _ _) hl hp.ne_zero), ?_⟩
    · nlinarith only [hle]
    · have hh := log_le_log (hpos _ (Nat.mul_pos hm hp.pos)) ht
      rw [log_pow] at hh
      rw [Nat.cast_mul]
      linarith only [hh, mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg p (α := ℝ))]
  have hi (k : ℕ) : p^k ≤ 2*d ∧ v (1-x^(p^k)) < 1 ∧
      (↑(p^k:ℕ):ℝ) * log (normQ v) ≤ -log (v (1-x^(p^k))) := by
    induction k with
    | zero =>
      simp only [pow_zero, pow_one, Nat.cast_one, one_mul]
      exact ⟨by omega, hx, discrete v (sub_ne_zero.mpr (by simpa using (hn 1 one_pos).symm)) hx⟩
    | succ k ih =>
      rw [pow_succ]
      exact step _ (by positivity) ih.1 ih.2.1 ih.2.2
  exact (Nat.lt_pow_self hp.one_lt).not_ge (hi (2*d)).1

theorem deep_power {p : ℕ} (hp : p.Prime) (hpq : p ≤ normQ v)
    {x : K} (hx : v x = 1) (hn : ∀ m : ℕ, 0 < m → x^m ≠ 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 * Module.finrank ℚ K * normQ v ∧ v (1-x^m) < 1 ∧
      v (1-x^m)^(p-1) < v (p:K) := by
  have hq : 0 < normQ v - 1 := Nat.sub_pos_of_lt (normQ_gt v)
  obtain ⟨n,hn',hnd,hx',hh⟩ := small_deep_power v hp hpq (pow_residue v hx)
    (fun m hm ↦ by rw [← pow_mul]; exact hn _ (Nat.mul_pos hq hm))
  refine ⟨(normQ v-1)*n, Nat.mul_pos hq hn', ?_, by rwa [pow_mul], by rwa [pow_mul]⟩
  rw [mul_comm]
  exact Nat.mul_le_mul hnd (Nat.sub_le _ _)

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PowerBound

/-! An unconditional logarithmic bound in one exponent. -/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

lemma root_unit {z : K} {k : ℕ} (hk : 0 < k) (hz : z^k = 1) : v z = 1 :=
  (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp (by rw [← map_pow,hz,map_one])

/-- Apply lifting to both sides of the power identity. The factor from
the order of the root of unity cancels even at primes dividing that order. -/
lemma cancel_torsion {p : ℕ} (hp : p.Prime) (hvp : v (p:K) < 1)
    {x z : K} {k n m : ℕ} (hk : 0 < k) (hz : z^k = 1)
    (hy : v (1-z*x^n) < 1) (hyl : v (1-z*x^n)^(p-1) < v (p:K))
    (hx : v (1-x^m) < 1) (hxl : v (1-x^m)^(p-1) < v (p:K)) :
    v (1-x^m) * v (n:K) ≤ v (1-z*x^n) := by
  have he : (z*x^n)^(k*m) = (x^m)^(n*k) := by
    rw [mul_pow, pow_mul z, hz, one_pow, one_mul, ← pow_mul, ← pow_mul]
    ring_nf
  have hl := lifting v hp hvp (k*m) hy hyl
  rw [he, lifting v hp hvp (n*k) hx hxl, Nat.cast_mul, Nat.cast_mul,
    map_mul, map_mul] at hl
  have hk' : 0 < v (k:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hk.ne')
  apply le_of_mul_le_mul_right _ hk'
  rw [mul_assoc, hl, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (nat_le_one v m)

lemma power_bound_nat {x z : K} (hx : ∀ m : ℕ, 0 < m → x^m ≠ 1)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) {n : ℕ} (hn : 0 < n)
    (hy : 1-z*x^n ≠ 0) :
    -log (v (1-z*x^n)) ≤
      2 * Module.finrank ℚ K * normQ v * (1 + logHeight₁ x) + Module.finrank ℚ K * log n := by
  have hnn := log_natCast_nonneg n
  have ht := zero_le_logHeight₁ x
  have hq := normQ_gt v
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc : (Module.finrank ℚ K:ℝ) * normQ v ≤
      2 * Module.finrank ℚ K * normQ v * (1 + logHeight₁ x) + Module.finrank ℚ K * log n := by
    have hw : 0 ≤ (Module.finrank ℚ K : ℝ) * normQ v := by positivity
    linarith only [hw, mul_nonneg hw ht,
      mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ)) hnn]
  by_cases hnear : v (1-z*x^n) < 1
  swap
  · exact (neg_nonpos.mpr (log_nonneg (not_lt.mp hnear))).trans (le_trans (by positivity) hc)
  obtain ⟨k,hk,hzk⟩ := hz
  have hu := unit_of_close v hnear
  rw [map_mul, root_unit v hk hzk, one_mul, map_pow] at hu
  have hxv := (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hn.ne').mp hu
  obtain ⟨p,hp,hvp,f,hf,hqf⟩ := residue_prime v
  have hpq : p ≤ normQ v := by rw [hqf]; exact Nat.le_self_pow hf.ne' _
  rcases lt_or_ge (v (1-z*x^n)^(p-1)) (v (p:K)) with hl | hl
  · obtain ⟨m,hm,hmd,hmx,hml⟩ := deep_power v hp hpq hxv hx
    have hmx' : 1-x^m ≠ 0 := sub_ne_zero.mpr (hx m hm).symm
    have ha : 0 < v (1-x^m) := FinitePlace.pos_iff.mpr hmx'
    have hb : 0 < v (n:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
    have hh := log_le_log (mul_pos ha hb) (cancel_torsion v hp hvp hk hzk hnear hl hmx hml)
    rw [log_mul ha.ne' hb.ne'] at hh
    have hL := (liouville v hmx').trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank, logHeight₁_one, add_zero, logHeight₁_pow] at hL
    have hmd' : (m:ℝ) ≤ 2 * Module.finrank ℚ K * normQ v := by exact_mod_cast hmd
    have hlog : log 2 ≤ (2:ℝ) * normQ v := by
      have hq' : (1:ℝ) < normQ v := by exact_mod_cast hq
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh, hL, nat_local v hn.ne', mul_le_mul_of_nonneg_right hmd' ht,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))]
  · have hle : v (p:K) ≤ v (1-z*x^n) :=
      hl.trans ((pow_le_pow_of_le_one (apply_nonneg _ _) hnear.le
        (show 1 ≤ p-1 by have := hp.two_le; omega)).trans_eq (pow_one _))
    have hpos : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp' : (p:ℝ) ≤ normQ v := Nat.cast_le.mpr hpq
    refine (neg_le_neg (log_le_log hpos hle)).trans ((nat_local v hp.ne_zero).trans
      (le_trans ?_ hc))
    exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by exact_mod_cast hp.pos :
      0 < (p:ℝ))).trans (by linarith)) (by positivity)

theorem power_bound {x z : K} (hx : ∀ m : ℕ, 0 < m → x^m ≠ 1)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) {b : ℤ} {B : ℝ} (hB : 1 ≤ B)
    (hb : |(b:ℝ)| ≤ B) (hy : 1-z*x^b ≠ 0) :
    -log (v (1-z*x^b)) ≤
      2 * Module.finrank ℚ K * normQ v * (1 + logHeight₁ x) + Module.finrank ℚ K * log B := by
  by_cases h : b = 0
  · subst b
    simp only [zpow_zero, mul_one] at hy ⊢
    have hh := (liouville v hy).trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank, logHeight₁_one, torsion_height hz, add_zero, add_zero] at hh
    have hq : (1:ℝ) < normQ v := by exact_mod_cast normQ_gt v
    have hd := Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ)
    have hl : log 2 ≤ 2 * normQ v := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh, mul_le_mul_of_nonneg_left hl hd, mul_nonneg hd (log_nonneg hB),
      mul_nonneg (mul_nonneg hd (Nat.cast_nonneg (normQ v) (α := ℝ))) (zero_le_logHeight₁ x)]
  have hn := Int.natAbs_pos.mpr h
  have hb' : (b.natAbs:ℝ) ≤ B := by simpa using hb
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) hb') (Nat.cast_nonneg _)))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · simp only [zpow_natCast, Int.natAbs_natCast] at hy hn ⊢
    exact power_bound_nat v hx hz hn hy
  · simp only [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast] at hy hn ⊢
    have hi : ∀ m : ℕ, 0 < m → x⁻¹ ^ m ≠ 1 := fun m hm ↦ by
      rw [inv_pow, Ne, inv_eq_one]
      exact hx m hm
    simpa only [logHeight₁_inv] using power_bound_nat v hi hz hn hy

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SmallDirection

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
variable {K : Type} [Field K] [NumberField K] {s : ℕ} {δ B : ℝ}
    (v : FinitePlace K) {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K}

omit [NumberField K] in
lemma monomial_not_root {ι : Type} [Fintype ι] {a : ι → K} (hi : Independent a)
    {t : ι → ℤ} (ht : t ≠ 0) (n : ℕ) (hn : 0 < n) : (∏ i, a i ^ t i)^n ≠ 1 := by
  intro he
  rw [← prod_pow] at he
  have h : ∏ i, a i ^ (t i * (n:ℤ)) = 1 := by
    simp only [zpow_mul, zpow_natCast]
    exact he
  have h' := hi _ h
  apply ht
  funext i
  exact (mul_eq_zero.mp (congrFun h' i)).resolve_right (by positivity)

omit [NumberField K] in
lemma prod_factor {ι : Type} [Fintype ι] (a : ι → K) {c t : ι → ℤ} {g : ℤ}
    (he : ∀ i, c i = t i * g) :
    ∏ i, a i ^ c i = (∏ i, a i ^ t i) ^ g := by
  rw [← Finset.prod_zpow]
  exact prod_congr rfl fun i _ ↦ by rw [he, zpow_mul]

lemma monomial_height {ι : Type} [Fintype ι] (a : ι → K) (t : ι → ℤ)
    {R : ℝ} (ht : ∀ i, |(t i : ℝ)| ≤ R) :
    logHeight₁ (∏ i, a i ^ t i) ≤ R * ∑ i, logHeight₁ (a i) := by
  refine (logHeight₁_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [logHeight₁_zpow]
  exact mul_le_mul_of_nonneg_right (by simpa using ht i) (zero_le_logHeight₁ _)

theorem estimate_small_direction (hs : 2 ≤ s) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B)
    (hy : 1-z*∏ i, u i ^ b i ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (t : Fin (s-1) → ℤ) (g : ℤ) (he : ∀ i, b i = t i * g)
    (ht : ∀ i, |(t i:ℝ)| ≤ window s (Module.finrank ℚ K)) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  let d := Module.finrank ℚ K
  let W := N s d * P s d (∏ i, logHeight₁ (u i))
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨hw,_,hsum⟩ := prod_control hu hi
  have hw' : 1 ≤ W := hw
  have hwin := window_ge s hd
  have hlo : 1 ≤ window s d * W := one_le_mul_of_one_le_of_one_le hwin hw'
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hw0 : 0 < window s d := zero_lt_one.trans_le hwin
  refine le_trans ?_ (absorb_power hs hd (normQ_gt v) hB hδ hδ' hw)
  rw [prod_factor u he] at hy ⊢
  by_cases ht0 : t = 0
  · subst t
    simp only [Pi.zero_apply, zpow_zero, prod_const_one, one_zpow, mul_one] at hy ⊢
    have hh := (liouville v hy).trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank, logHeight₁_one, add_zero, torsion_height hz, add_zero] at hh
    have hw2 : 1 ≤ window s d * s * W :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hwin hs') hw'
    have hq : 1 ≤ (normQ v:ℝ) := by exact_mod_cast (normQ_gt v).le
    have h2 := one_le_mul_of_one_le_of_one_le hq hw2
    have h3 : log 2 ≤ 2*((normQ v:ℝ)*(window s d * s * W)) := by
      linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    refine hh.trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hB)))
    change (d:ℝ) * log 2 ≤ 2*d*(normQ v:ℝ)*(window s d * s * W)
    linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d (α := ℝ))]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ht0
  have hj' : 1 ≤ |(t j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hg : |(g:ℝ)| ≤ B := by
    have hjb := hb j
    rw [he, Int.cast_mul, abs_mul] at hjb
    exact (le_mul_of_one_le_left (abs_nonneg _) hj').trans hjb
  refine (power_bound v (monomial_not_root hi ht0) hz hB hg hy).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  have hm := (monomial_height u t ht).trans (mul_le_mul_of_nonneg_left hsum hw0.le)
  change 1 + logHeight₁ _ ≤ window s d * s * W
  change logHeight₁ _ ≤ window s d * (((s-1:ℕ):ℝ) * W) at hm
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hm
  linarith only [hm,hlo]

theorem estimate_rank_one (hs : s = 2) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B)
    (hy : 1-z*∏ i, u i ^ b i ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  subst s
  refine estimate_small_direction v le_rfl hu hi hz hB hb hy hδ hδ' (fun _ ↦ 1) (b 0) ?_ ?_
  · intro i
    rw [show i = 0 by omega, one_mul]
  · intro i
    simpa using window_ge 2 (Module.finrank_pos (R := ℚ) (M := K))

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Primitive

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Finset
variable {ι : Type} [Fintype ι]

def Primitive (b : ι → ℤ) := univ.gcd (fun i ↦ (b i).natAbs) = 1

lemma Primitive.ne {t : ι → ℤ} (h : Primitive t) : t ≠ 0 := by
  intro e
  have hg : univ.gcd (fun i ↦ (t i).natAbs) = 0 := gcd_eq_zero_iff.mpr (by simp [e])
  exact zero_ne_one (hg.symm.trans h)

lemma Primitive.prime_unit {t : ι → ℤ} (h : Primitive t) {p : ℕ} (hp : p.Prime) :
    ∃ i, ¬ (p:ℤ) ∣ t i := by
  by_contra! he
  have : p ∣ univ.gcd (fun i ↦ (t i).natAbs) :=
    dvd_gcd fun i _ ↦ Int.ofNat_dvd_left.mp (he i)
  rw [show univ.gcd (fun i ↦ (t i).natAbs) = 1 from h] at this
  exact hp.not_dvd_one this

theorem primitive_factor {B : ℝ} {b : ι → ℤ} (hb : ∀ i, |(b i : ℝ)| ≤ B) (hne : b ≠ 0) :
    ∃ (g : ℕ) (t : ι → ℤ), 0 < g ∧ (g:ℝ) ≤ B ∧ Primitive t ∧
      (∀ i, |(t i:ℝ)| ≤ B) ∧ ∀ i, b i = t i * (g:ℤ) := by
  let g := univ.gcd fun i ↦ (b i).natAbs
  have hg : g ≠ 0 := by
    intro he
    exact hne (funext fun i ↦ Int.natAbs_eq_zero.mp (gcd_eq_zero_iff.mp he i (mem_univ i)))
  have hu (i : ι) : ∃ a : ℤ, b i = a * (g:ℤ) := by
    obtain ⟨a,ha⟩ := Int.ofNat_dvd_left.mpr (show g ∣ (b i).natAbs from gcd_dvd (mem_univ i))
    exact ⟨a,by rw [ha,mul_comm]⟩
  choose t ht using hu
  have hn : Primitive t := by
    have he : g = (univ.gcd fun i ↦ (t i).natAbs) * g := by
      calc g = univ.gcd (fun i ↦ (t i).natAbs * g) := by
                 unfold g at *
                 exact congrArg (fun f : ι → ℕ ↦ univ.gcd f)
                   (funext fun i ↦ by rw [ht i,Int.natAbs_mul,Int.natAbs_natCast])
        _ = _ := by rw [Finset.gcd_mul_right]; simp
    exact mul_right_cancel₀ hg (he.symm.trans (one_mul g).symm)
  have h1 : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_ne_zero hg
  have ha (i) : |(t i:ℝ)| * g ≤ B := by
    have h := hb i
    rwa [ht i, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast] at h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn.ne
  have hj' : 1 ≤ |(t j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact ⟨g,t,Nat.pos_of_ne_zero hg,(le_mul_of_one_le_left (by positivity) hj').trans (ha j),hn,
    fun i ↦ (le_mul_of_one_le_right (abs_nonneg _) h1).trans (ha i),ht⟩

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Pair

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Finset Real
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

lemma ord_le_height {a : K} (ha : a ≠ 0) :
    |(ord v a : ℝ)| ≤ 2 * logHeight₁ a := by
  have hq : (2:ℝ) ≤ normQ v := by exact_mod_cast normQ_gt v
  have hl := half_log_two.trans (log_le_log (by norm_num) hq)
  have he := neg_log_eq v ha
  have h : |(ord v a:ℝ)| * log (normQ v) ≤ logHeight₁ a := by
    rw [← abs_of_pos (logQ_pos v), ← abs_mul, ← he, abs_neg]
    exact abs_le.mpr ⟨neg_le.mp (liouville v ha), log_le_height v ha⟩
  linarith only [h, mul_le_mul_of_nonneg_left hl (abs_nonneg (ord v a:ℝ))]

lemma ord_relation {ι : Type} [Fintype ι] {u : ι → K} (hu : ∀ i, u i ≠ 0) {t : ι → ℤ}
    (ht : v (∏ i, u i ^ t i) = 1) :
    ∑ i, t i * ord v (u i) = 0 := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (logQ_pos v).ne'
  rw [map_prod] at ht
  have h := congrArg Real.log ht
  rw [log_prod (fun i _ ↦ (FinitePlace.pos_iff.mpr (zpow_ne_zero _ (hu i))).ne'), log_one] at h
  rw [Int.cast_zero, zero_mul, Int.cast_sum, sum_mul, ← neg_zero, ← h, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_zpow₀, log_zpow, Int.cast_mul, mul_assoc, ← neg_log_eq v (hu i), mul_neg]

private lemma relation_bound {a b c e : ℤ} (hc : a.natAbs.Coprime b.natAbs)
    (h : a*c + b*e = 0) (hne : c ≠ 0 ∨ e ≠ 0) :
    |(a:ℝ)| ≤ |(e:ℝ)| := by
  by_cases he : e = 0
  · have ha : a = 0 := (mul_eq_zero.mp (by simpa [he] using h : a*c = 0)).resolve_right
      (hne.resolve_right (not_not.mpr he))
    simp [ha]
  have hd : a.natAbs ∣ b.natAbs * e.natAbs := by
    rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
    exact ⟨-c, by linarith⟩
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr he) (hc.dvd_of_dvd_mul_left hd)
  simpa using (Nat.cast_le (α := ℝ)).mpr hl

lemma pair_bound {u : Fin 2 → K} {t : Fin 2 → ℤ}
    (hu : ∀ i, u i ≠ 0) (ht : Primitive t) (hv : v (∏ i, u i ^ t i) = 1)
    (hn : ¬ ∀ i, v (u i) = 1) :
    logHeight₁ (∏ i, u i ^ t i) ≤ 4 * ∏ i, logHeight₁ (u i) := by
  have hc : (t 0).natAbs.Coprime (t 1).natAbs := by
    unfold Primitive at ht
    rw [show (univ : Finset (Fin 2)) = {0,1} by decide, gcd_insert, gcd_singleton] at ht
    simp at ht
    rw [Nat.coprime_iff_gcd_eq_one]
    exact ht
  have hr := ord_relation v hu hv
  rw [Fin.sum_univ_two] at hr
  have ho : ord v (u 0) ≠ 0 ∨ ord v (u 1) ≠ 0 := by
    by_contra! h
    apply hn
    intro i
    have h0 : ord v (u i) = 0 := by
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact h.1
      · exact h.2
    rw [place_zpow v (hu i), h0, neg_zero, zpow_zero]
  have h0 := (relation_bound hc hr ho).trans (ord_le_height v (hu 1))
  have h1 := (relation_bound hc.symm ((add_comm _ _).trans hr) ho.symm).trans
    (ord_le_height v (hu 0))
  refine (logHeight₁_prod_le _ _).trans ?_
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [logHeight₁_zpow]
  have hb0 : ((t 0).natAbs:ℝ) ≤ 2 * logHeight₁ (u 1) := by simpa using h0
  have hb1 : ((t 1).natAbs:ℝ) ≤ 2 * logHeight₁ (u 0) := by simpa using h1
  linarith only [mul_le_mul_of_nonneg_right hb0 (zero_le_logHeight₁ (u 0)),
    mul_le_mul_of_nonneg_right hb1 (zero_le_logHeight₁ (u 1))]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Principal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) {p : ℕ}

/-- A common exponent for all local units. -/
theorem choose_depth {d : ℕ} (hd : 0 < d) (hp : p.Prime) :
    ∃ r : ℕ, d < p^r * (p-1) ∧ p^r ≤ 2*d := by
  have h2 := hp.two_le
  have h : ∃ r : ℕ, d < p^r * (p-1) :=
    ⟨d, (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ (by omega))⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  generalize he : Nat.find h = r
  cases r with
  | zero => simp; omega
  | succ r =>
    have hle := le_of_not_gt (Nat.find_min h (m := r) (by omega))
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ (show p ≤ (p-1)*2 by omega)).trans (by
      rw [← mul_assoc, mul_comm 2]; gcongr)

lemma power_progress (hp : p.Prime) (hvp : v (p:K) < 1) {x : K} (hx : v (1-x) < 1)
    (r : ℕ) :
    v (1-x^(p^r)) < 1 ∧
      (v (1-x^(p^r))^(p-1) < v (p:K) ∨ v (1-x^(p^r)) ≤ v (1-x)^(p^r)) := by
  induction r with
  | zero => simp [hx]
  | succ r ih =>
    rw [pow_succ, pow_mul x, pow_mul (v _)]
    by_cases h : v (1-x^(p^r))^(p-1) < v (p:K)
    · have he := lifting v hp hvp p ih.1 h
      have hle := he.trans_le (mul_le_of_le_one_right (apply_nonneg v _) hvp.le)
      exact ⟨hle.trans_lt ih.1, Or.inl ((pow_le_pow_left₀ (apply_nonneg v _) hle _).trans_lt h)⟩
    · have hle := (prime_step v hp ih.1).2 (not_lt.mp h)
      exact ⟨hle.trans_lt (pow_lt_one₀ (apply_nonneg v _) ih.1 hp.ne_zero),
        .inr (hle.trans (pow_le_pow_left₀ (apply_nonneg v _) (ih.2.resolve_left h) _))⟩

theorem all_units_deep (hp : p.Prime) (hvp : v (p:K) < 1) (hpq : p ≤ normQ v)
    {r : ℕ} (hr : Module.finrank ℚ K < p^r * (p-1)) {x : K} (hx : v x = 1) :
    let m := (normQ v-1) * p^r
    v (1-x^m) < 1 ∧ v (1-x^m)^(p-1) < v (p:K) := by
  dsimp only
  rw [pow_mul]
  have h := power_progress v hp hvp (pow_residue v hx) r
  refine ⟨h.1, h.2.elim id fun hle ↦ ?_⟩
  have hp' : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine (pow_le_pow_left₀ (apply_nonneg _ _) hle _).trans_lt ?_
  rw [← pow_mul]
  by_cases hz : 1-x^(normQ v-1) = 0
  · rw [hz, map_zero, zero_pow (by omega : p^r * (p-1) ≠ 0)]
    exact hp'
  have hl := discrete v hz (pow_residue v hx)
  have ha : 0 < v (1-x^(normQ v-1)) := FinitePlace.pos_iff.mpr hz
  rw [← Real.log_lt_log_iff (by positivity) hp', log_pow]
  have hq := logQ_pos v
  have h2 := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hr) hq
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (Nat.cast_le.mpr hpq))
    (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
  linarith only [h2,h3,nat_local v hp.ne_zero, mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (p^r * (p-1)) (α := ℝ))]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Normalize

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real
variable {s d q : ℕ} {V B B₀ δ : ℝ}

noncomputable def T (s d q : ℕ) (V B : ℝ) :=
  C s d q * P s d V * (1 + log B + 2 * log q) / 8

lemma CP_lower (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hw : 1 ≤ N s d * P s d V) :
    8 * (d:ℝ) ≤ C s d q * P s d V := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (N_pos s hd).le
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have ht := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (window_ge s hd) hs') hw
  have ha : 8 * (d:ℝ) ≤ A s d * (d:ℝ)^s * P s d V := by
    refine (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 8 * d) ht).trans ?_
    unfold window
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right (A_lower hs hd)
      (show 0 ≤ (d:ℝ)^s * P s d V by positivity)]
  unfold C
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  have hlq : log q ≤ q := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q (α := ℝ)),
    mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg d (α := ℝ))]

lemma normalize_cost (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (h0 : 1 ≤ B₀) (hb : B₀ ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hw : 1 ≤ N s d * P s d V) :
    T s d q V B₀ + d * log B ≤ U s d q V B δ ∧ d * log q ≤ U s d q V B δ := by
  have hB := h0.trans hb
  have h := CP_lower hs hd hq hw
  have hc := (show 0 < (8:ℝ) * d by positivity).trans_le h
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log (by linarith) hb) hc.le
  have h₂ := mul_le_mul_of_nonneg_right h (log_nonneg hB)
  have h₃ := mul_le_mul_of_nonneg_right h (log_natCast_nonneg q)
  have h₄ := delta_free hs hd hq hB hδ hδ' hw
  unfold T
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hc,
    mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (log_nonneg hB),
    mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (log_natCast_nonneg q)]

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) {x z : K}

/-- Either the distance is already controlled by the residue characteristic,
or the unit x has a principal power which preserves proximity up to the cost of g. -/
lemma reduce_to_power (hx : ∀ n : ℕ, 0 < n → x ^ n ≠ 1)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) {g : ℕ} (hg : 0 < g) (hgB : (g:ℝ) ≤ B)
    (hy : v (1-z*x^g) < 1) {p r : ℕ} (hp : p.Prime) (hvp : v (p:K) < 1)
    (hpq : p ≤ normQ v) (hr : Module.finrank ℚ K < p^r*(p-1)) :
    let m := (normQ v-1) * p^r;
    -log (v (1-z*x^g)) ≤ Module.finrank ℚ K * log (normQ v) ∨
    -log (v (1-z*x^g)) ≤ -log (v (1-x^m)) + Module.finrank ℚ K * log B := by
  intro m
  rcases lt_or_ge (v (1-z*x^g)^(p-1)) (v (p:K)) with h | h
  · right
    obtain ⟨k,hk,hz⟩ := hz
    have hu := unit_of_close v hy
    rw [map_mul, root_unit v hk hz, one_mul, map_pow] at hu
    have hxv := (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hg.ne').mp hu
    have hd := all_units_deep v hp hvp hpq hr hxv
    have hm : 0 < m := Nat.mul_pos (Nat.sub_pos_of_lt (normQ_gt v)) (pow_pos hp.pos _)
    have ha : 0 < v (1-x^m) := FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx m hm).symm)
    have hb : 0 < v (g:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne')
    have hh := log_le_log (mul_pos ha hb) (cancel_torsion v hp hvp hk hz hy h hd.1 hd.2)
    rw [log_mul ha.ne' hb.ne'] at hh
    linarith only [hh,nat_local v hg.ne',mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) hgB) (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))]
  · left
    have hl : v (p:K) ≤ v (1-z*x^g) := h.trans
      ((pow_le_pow_of_le_one (apply_nonneg _ _) hy.le
        (show 1 ≤ p-1 by have := hp.two_le; omega)).trans_eq (pow_one _))
    have hpos : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (neg_le_neg (log_le_log hpos hl)).trans ((nat_local v hp.ne_zero).trans
      (mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr hpq))
        (Nat.cast_nonneg _)))

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Reduction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
variable {K : Type} [Field K] [NumberField K] {s : ℕ} {δ B : ℝ}

noncomputable def scale (s d : ℕ) (V : ℝ) := window s d * s * (N s d * P s d V)

structure LocalForm (v : FinitePlace K) (u : Fin (s-1) → K) (t : Fin (s-1) → ℤ)
    (B : ℝ) (p r : ℕ) : Prop where
  size : 3 ≤ s
  nonzero : ∀ i, u i ≠ 0
  indep : Independent u
  primitive : Primitive t
  coeff : ∀ i, |(t i:ℝ)| ≤ B
  attained : ∃ i, |(t i:ℝ)| = B
  large : window s (Module.finrank ℚ K) < B
  height : scale s (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) <
    1 + logHeight₁ (∏ i, u i ^ t i)
  unit : v (∏ i, u i ^ t i) = 1
  pair : s = 3 → ∀ i, v (u i) = 1
  prime : p.Prime
  prime_lt : v (p:K) < 1
  norm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f
  depth : Module.finrank ℚ K < p^r * (p-1)
  margin : 2 * Module.finrank ℚ K < p^r * (p-1)
  depth_le : p^r ≤ 4 * Module.finrank ℚ K

def PrincipalBound : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} (w : FinitePlace F)
    (a : Fin (n-1) → F) (c : Fin (n-1) → ℤ) (L : ℝ) (l k : ℕ),
    LocalForm (s := n) w a c L l k →
    -log (w (1 - (∏ i, a i ^ c i) ^ ((normQ w - 1) * l^k))) ≤
      T n (Module.finrank ℚ F) (normQ w) (∏ i, logHeight₁ (a i)) L

variable (v : FinitePlace K) {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K}

lemma pair_scale {u : Fin 2 → K} {t : Fin 2 → ℤ} (hu : ∀ i, u i ≠ 0)
    (hi : Independent u) (ht : Primitive t) (hv : v (∏ i, u i ^ t i) = 1)
    (hn : ¬ ∀ i, v (u i) = 1) :
    1 + logHeight₁ (∏ i, u i ^ t i) ≤ scale 3 (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) := by
  let V := ∏ i, logHeight₁ (u i)
  let d := Module.finrank ℚ K
  let W := N 3 d * P 3 d V
  have hd : 0 < d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hw : 1 ≤ W := (prod_control (s := 3) hu hi).1
  have hh : 4 * V ≤ W := by
    have hV : 0 ≤ V := prod_nonneg fun _ _ ↦ zero_le_logHeight₁ _
    change 4 * V ≤ (64 * (d:ℝ)^2)^2 * (V / (d:ℝ)^2)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hd' (n := 2)) hV]
  have hw2 : 1 + logHeight₁ (∏ i, u i ^ t i) ≤ 3 * W := by
    have h3 : logHeight₁ (∏ i, u i ^ t i) ≤ 4 * V := pair_bound v hu ht hv hn
    linarith
  refine hw2.trans ?_
  change 3 * W ≤ window 3 d * (↑(3:ℕ):ℝ) * W
  push_cast
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by norm_num) (window_ge 3 hd))
    (zero_le_one.trans hw)

theorem from_local
    (H : ∀ (t : Fin (s-1) → ℤ) (L : ℝ) (p r g : ℕ), 0 < g → (g:ℝ) ≤ B →
      (∀ i, b i = t i * (g:ℤ)) → L ≤ B → LocalForm (s := s) v u t L p r →
      -log (v (1 - (∏ i, u i ^ t i) ^ ((normQ v - 1) * p^r))) ≤
        T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) L)
    (hs : 2 ≤ s)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_cases h2 : s = 2
  · exact estimate_rank_one v h2 hu hi hz hB hb hy hδ hδ'
  have h3 : 3 ≤ s := by omega
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hw := (prod_control hu hi).1
  have hq := normQ_gt v
  by_cases hzero : b = 0
  · refine estimate_small_direction v hs hu hi hz hB hb hy hδ hδ' 0 1 ?_ ?_
    · intro i; simp [hzero]
    · intro i; simpa using (zero_le_one.trans (window_ge s hd))
  obtain ⟨g,t,hg,hgB,ht,htB,he⟩ := primitive_factor hb hzero
  have hne : (univ : Finset (Fin (s-1))).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ |(t i:ℝ)|) hne
  let L := |(t j:ℝ)|
  have hm (i) : |(t i:ℝ)| ≤ L := hj i (mem_univ i)
  by_cases hsmall : L ≤ window s (Module.finrank ℚ K)
  · exact estimate_small_direction v hs hu hi hz hB hb hy hδ hδ' t g he fun i ↦ (hm i).trans hsmall
  have hlarge := lt_of_not_ge hsmall
  obtain ⟨hcost,hprime⟩ := normalize_cost hs hd hq ((window_ge s hd).trans hlarge.le)
    (htB j) hδ hδ' hw
  rw [prod_factor u he,zpow_natCast] at hy ⊢
  let x := ∏ i, u i ^ t i
  have hx := monomial_not_root hi ht.ne
  by_cases hnear : v (1-z*x^g) < 1
  swap
  · exact (neg_nonpos.mpr (log_nonneg (not_lt.mp hnear))).trans
      ((mul_nonneg (Nat.cast_nonneg _) (logQ_pos v).le).trans hprime)
  have hunit : v x = 1 := by
    obtain ⟨k,hk,hzk⟩ := hz
    have h := unit_of_close v hnear
    rw [map_mul,root_unit v hk hzk,one_mul,map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hg.ne').mp h
  by_cases hh : 1 + logHeight₁ x ≤ scale s (Module.finrank ℚ K) (∏ i, logHeight₁ (u i))
  · refine (power_bound_nat v hx hz hg hy).trans (le_trans ?_ (absorb_power hs hd hq hB hδ hδ' hw))
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
      (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hgB) (Nat.cast_nonneg _))
  have hpair : s = 3 → ∀ i, v (u i) = 1 := by
    rintro rfl
    by_contra hbad
    exact hh (pair_scale v hu hi ht hunit hbad)
  obtain ⟨p,hp,hvp,f,hf,hqf⟩ := residue_prime v
  obtain ⟨r,hr2,hr'⟩ := choose_depth (show 0 < 2 * Module.finrank ℚ K by omega) hp
  have hr : Module.finrank ℚ K < p^r * (p-1) := by omega
  have hpq : p ≤ normQ v := by rw [hqf]; exact Nat.le_self_pow hf.ne' _
  rcases reduce_to_power v hx hz hg hgB hnear hp hvp hpq hr with hb' | hb'
  · exact hb'.trans hprime
  have data : LocalForm (s := s) v u t L p r :=
    ⟨h3,hu,hi,ht,hm,⟨j,rfl⟩,hlarge,lt_of_not_ge hh,hunit,hpair,hp,hvp,⟨f,hf,hqf⟩,hr,hr2,by omega⟩
  exact hb'.trans ((add_le_add (H t L p r g hg hgB he (htB j) data) le_rfl).trans hcost)

theorem from_principal (H : PrincipalBound) (hs : 2 ≤ s)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  exact from_local (s := s) (u := u) (b := b) (z := z) v
    (fun t L p r _ _ _ _ _ ↦ H v u t L p r) hs hu hi hz hB hb hy hδ hδ'

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
