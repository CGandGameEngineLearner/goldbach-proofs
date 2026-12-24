import Mathlib

namespace PurePower
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]


open scoped nonZeroDivisors
open FractionalIdeal
/- For a finite generating set containing one, test membership in the
   fractional ideal by multiplication against its inverse. -/
lemma byMultipliers {S : Set K} (fin : S.Finite) (e : (1:K) ∈ S) (x : K)
    (h : ∀ y : K, (∀ t ∈ S, IsIntegral ℤ (y*t)) → IsIntegral ℤ (y*x)) :
    x ∈ Submodule.span (RingOfIntegers K) S := by
  let I : FractionalIdeal (RingOfIntegers K)⁰ K :=
    ⟨_,isFractional_of_fg (Submodule.fg_span fin)⟩
  have inc (t) (ht : t ∈ S) : t ∈ I := Submodule.subset_span ht
  have nz : I ≠ 0 := by
    intro z
    have q := inc 1 e
    rw [z,mem_zero_iff] at q
    exact one_ne_zero q
  change x ∈ I
  rw [← inv_inv I,mem_inv_iff (inv_ne_zero nz)]
  intro y hy
  have a := h y (fun t ht => by
    obtain ⟨w,eq⟩ := (mem_one_iff _).mp ((mem_inv_iff nz).mp hy _ (inc t ht))
    rw [← eq]
    exact w.property)
  rw [mul_comm,mem_one_iff]
  exact ⟨⟨_,a⟩,rfl⟩

lemma denominator (v : HeightOneSpectrum (RingOfIntegers K)) {d n : ℕ} (pos : 0 < d)
    (h : d ^ Module.finrank ℚ K ≤ 2^n) :
    WithZero.exp (-(n:ℤ)) ≤ v.valuation K (d:K) := by
  have non : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have nt : v.asIdeal.absNorm ≠ 1 :=
    mt Ideal.absNorm_eq_one_iff.mp (Ideal.IsPrime.ne_top v.isPrime)
  have bound : ¬ v.valuation K (d:K) ≤ WithZero.exp (-((n+1:ℕ):ℤ)) := by
    intro le
    rw [← map_natCast (algebraMap (RingOfIntegers K) K),v.valuation_of_algebraMap] at le
    have p := map_dvd Ideal.absNorm ((v.intValuation_le_pow_iff_dvd _ _).mp le)
    rw [map_pow,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at p
    have big := Nat.pow_le_pow_left (by omega : 2 ≤ v.asIdeal.absNorm) (n+1)
    have lt : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt.not_ge (big.trans ((Nat.le_of_dvd (by positivity) p).trans h))
  have nz : v.valuation K (d:K) ≠ 0 := by simp [pos.ne']
  rw [← WithZero.exp_log nz,WithZero.exp_le_exp] at bound ⊢
  omega

lemma compare (v : HeightOneSpectrum (RingOfIntegers K)) {d n : ℕ} (pos : 0 < d)
    (b : d ^ Module.finrank ℚ K ≤ 2^n) {x t : K}
    (dx : v.valuation K (d*x) ≤ 1) (large : 1 < v.valuation K t) :
    v.valuation K x ≤ v.valuation K (t^n) := by
  have p : 0 < v.valuation K (d:K) := by
    exact lt_of_le_of_ne zero_le (Ne.symm (by simp [pos.ne']))
  have q : v.valuation K t ≠ 0 := (zero_lt_one.trans large).ne'
  apply (mul_le_mul_iff_right₀ p).mp
  rw [map_mul] at dx
  refine dx.trans ?_
  have lb : WithZero.exp (1:ℤ) ≤ v.valuation K t := by
    rw [← WithZero.exp_log q,← WithZero.exp_zero,WithZero.exp_lt_exp] at large
    rw [← WithZero.exp_log q,WithZero.exp_le_exp]
    omega
  rw [map_pow]
  refine le_trans ?_ (mul_le_mul' (denominator v pos b) (pow_le_pow_left' lb n))
  rw [← WithZero.exp_nsmul,← WithZero.exp_add]
  simp



lemma integer {z : K} (v : HeightOneSpectrum (RingOfIntegers K)) (h : IsIntegral ℤ z) :
    v.valuation K z ≤ 1 := v.valuation_le_one (⟨z,h⟩ : RingOfIntegers K)

def closureRing (s : Set K) := Algebra.adjoin ℤ (s ∪ {z : K | IsIntegral ℤ z})

lemma bounded {s : Set K} (v : HeightOneSpectrum (RingOfIntegers K))
    (h : ∀ t ∈ s, v.valuation K t ≤ 1) {x : K} (hx : x ∈ closureRing s) :
    v.valuation K x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht =>
    rcases ht with ht|ht
    · exact h t ht
    exact integer v ht
  | algebraMap r => exact integer v (isIntegral_algebraMap)
  | add a b _ _ p q => exact (ValuationClass.map_add_le_max (v.valuation K) a b).trans (max_le p q)
  | mul a b _ _ p q =>
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul' p q

def test (s : Finset K) (n : ℕ) := insert (1:K) ((fun t : K => t^n) '' (s : Set K))

/-- Only one pure power of each generator is needed. The exponent
    may be any n with 2^n at least the norm of the denominator. -/
theorem pure {s : Finset K} {x : K} {d n : ℕ} (pos : 0 < d)
    (b : d ^ Module.finrank ℚ K ≤ 2^n) (dx : IsIntegral ℤ (d*x))
    (hx : x ∈ closureRing ↑s) : x ∈ Submodule.span (RingOfIntegers K) (test s n) := by
  have fin : (test s n).Finite := (s.finite_toSet.image _).insert _
  apply byMultipliers fin (Set.mem_insert ..) x
  intro y hy
  have y0 : IsIntegral ℤ y := by simpa using hy 1 (Set.mem_insert ..)
  suffices h : ∀ v : HeightOneSpectrum (RingOfIntegers K), v.valuation K (y*x) ≤ 1 by
    obtain ⟨w,e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ h
    rw [← e]
    exact w.property
  intro v
  rw [map_mul]
  by_cases all : ∀ t ∈ (s : Set K), v.valuation K t ≤ 1
  · simpa only [one_mul] using mul_le_mul' (integer v y0) (bounded v all hx)
  push Not at all
  obtain ⟨t,ht,big⟩ := all
  have small := integer v (hy (t^n) (.inr ⟨t,ht,rfl⟩))
  rw [map_mul] at small
  exact (mul_le_mul' (le_refl (v.valuation K y)) (compare v pos b (integer v dx) big)).trans small

omit [NumberField K] in
lemma closure {s T : Set K} (inc : T ⊆ closureRing s) {x : K}
    (h : x ∈ Submodule.span (RingOfIntegers K) T) : x ∈ closureRing s := by
  induction h using Submodule.span_induction with
  | mem t ht => exact inc ht
  | zero => exact (closureRing s).zero_mem
  | add _ _ _ _ p q => exact (closureRing s).add_mem p q
  | smul a _ _ p =>
    rw [Algebra.smul_def]
    exact (closureRing s).mul_mem (Algebra.subset_adjoin (.inr a.property)) p

end PurePower

theorem Conjectures.CenterManuscripts.SubringDenominatorDepth : (by
  classical
  exact let L := fun {K : Type} [Field K] [NumberField K] (s : Set K) => Submodule.span (NumberField.RingOfIntegers K) s; let W := fun {K : Type} [Field K] [NumberField K] (s : Set K) (n : ℕ) => {z : K | ∃ w : List K, w.length ≤ n ∧ (∀ t ∈ w, t ∈ s) ∧ w.prod = z}; ∀ (K : Type) [Field K] [NumberField K], ∀ (s : Finset K) (x : K) (d : ℕ), 0 < d → IsIntegral ℤ ((d : K)*x) → (x ∈ Algebra.adjoin ℤ ((↑s : Set K) ∪ {z : K | IsIntegral ℤ z}) ↔ x ∈ L (W (↑s : Set K) (d * Module.finrank ℚ K)))) := by
  intro L W K _ _ s x d pos dx
  let n := d * Module.finrank ℚ K
  have norm : d ^ Module.finrank ℚ K ≤ 2^n := by
    unfold n
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  constructor
  · intro hx
    have sub : PurePower.test s n ⊆ W (↑s : Set K) n := by
      rintro z (rfl|⟨t,ht,rfl⟩)
      · exact ⟨[],by simp,by simp,rfl⟩
      refine ⟨List.replicate n t,by simp,?_,List.prod_replicate ..⟩
      exact fun z hz => (List.mem_replicate.mp hz).2.symm ▸ ht
    exact Submodule.span_mono sub (PurePower.pure pos norm dx hx)
  intro hx
  apply PurePower.closure (T := W (↑s : Set K) n) _ hx
  rintro z ⟨w,_,hw,rfl⟩
  exact (PurePower.closureRing (s : Set K)).list_prod_mem fun t ht => Algebra.subset_adjoin (.inl (hw t ht))
