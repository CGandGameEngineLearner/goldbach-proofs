import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Statement

/-!
# Fibre: integer points on every integer specialization (densefibres24, first half)

Abstract form of the argument of the manuscript (proof of Thm densefibres24).

* `f i` are the test irreducibles, `b i` their exponents (`H = prod f_i ^ b_i`),
  `δ i` is `1` at pins and `0` elsewhere.
* `E n` is the integral polynomial `E_n = D_0 (w_n - W_1 - ...)` attached to the word `h ^ n`.
  The pin and test comparisons give `f_i ^ b_i ∣ E (δ i)`.
* Periodicity (`hper`): at a fixed integer `t`, for each prime `p` the value `E_n(t)`
  modulo the `p`-part of `f_i(t) ^ b_i` only depends on `n` modulo some `p ^ μ`
  (the manuscript takes `μ = m λ`).
* Integral Bezout identities `A f_i + B f_j = r_ij` (resultants) control the other tests.

Conclusion (`fibre_core`): for every integer `t` there is `n` with
`H(t) ∣ Rres * E_n(t)`, where `Rres` is the product of the Bezout constants.
`fibre_of` / `fibre_of_F` turn this into the shape of the field `Good.fibre`.

Only elementary number theory: Chinese remainders over the primes of `H(t)` and
`p`-adic valuations via `Nat.factorization`.
-/

namespace SurfaceCore

open Polynomial

section Arith

/-- Chinese remainders over a finite set of primes, prime power moduli. -/
theorem crt_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (μ δ : ℕ → ℕ) :
    ∃ n : ℕ, ∀ p ∈ s, n ≡ δ p [MOD p ^ μ p] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p s hp ih =>
    obtain ⟨n0, hn0⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime (∏ q ∈ s, q ^ μ q) (p ^ μ p) := by
      apply Nat.Coprime.prod_left
      intro q hq
      apply Nat.Coprime.pow
      refine (Nat.coprime_primes (hs q (Finset.mem_insert_of_mem hq))
        (hs p (Finset.mem_insert_self p s))).mpr ?_
      rintro rfl
      exact hp hq
    obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hcop n0 (δ p)
    refine ⟨n, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · subst h; exact hn2
    · exact (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ h) hn1).trans (hn0 q h)

/-- An integer is divisible by `N ≠ 0` if it is divisible by every prime power part of `N`. -/
theorem int_dvd_of_primes (N m : ℤ) (hN : N ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ^ (N.natAbs.factorization p) ∣ m) : N ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  rw [← Int.natAbs_dvd_natAbs]
  rw [← Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.mpr hN) (Int.natAbs_ne_zero.mpr hm)]
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hm)]
  have := h p hp
  rw [← Int.natCast_pow] at this
  exact Int.ofNat_dvd_left.mp this

/-- The `p`-part of an integer divides it. -/
theorem ppart_dvd (a : ℤ) (p : ℕ) : (p : ℤ) ^ (a.natAbs.factorization p) ∣ a := by
  have := Nat.ordProj_dvd a.natAbs p
  rw [← Int.natCast_pow]
  exact Int.ofNat_dvd_left.mpr this

/-- `p`-valuations are monotone under divisibility (nonzero target). -/
theorem fac_le_of_dvd {a b : ℤ} (hab : a ∣ b) (hb : b ≠ 0) (p : ℕ) :
    a.natAbs.factorization p ≤ b.natAbs.factorization p := by
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have ha' : a.natAbs ≠ 0 := by
    intro h0
    apply hb
    rw [Int.natAbs_eq_zero] at h0
    subst h0
    exact zero_dvd_iff.mp hab
  exact (Nat.factorization_le_iff_dvd ha' hb').mpr (Int.natAbs_dvd_natAbs.mpr hab) p

end Arith

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of the Bezout constants, with the multiplicities needed at each test. -/
def Rres (r : ι → ι → ℤ) (b : ι → ℕ) : ℤ := ∏ i, ∏ j ∈ Finset.univ.erase i, r i j ^ b j

/-- Valuation of the product `H(t)`. -/
theorem fac_prod (a : ι → ℤ) (b : ι → ℕ) (ha : ∀ i, a i ≠ 0) (p : ℕ) :
    (∏ i, a i ^ b i).natAbs.factorization p = ∑ i, b i * (a i).natAbs.factorization p := by
  have e : (∏ i, a i ^ b i).natAbs = ∏ i, (a i).natAbs ^ b i := by
    rw [Int.natAbs_prod]
    simp [Int.natAbs_pow]
  rw [e, Nat.factorization_prod (fun i _ => pow_ne_zero _ (Int.natAbs_ne_zero.mpr (ha i)))]
  simp [Nat.factorization_pow]

/-- Core of densefibres24 (first half), at one integer `t`. -/
theorem fibre_core (f : ι → ℤ[X]) (b δ : ι → ℕ) (r : ι → ι → ℤ)
    (hbez : ∀ i j, i ≠ j → ∃ A B : ℤ[X], A * f i + B * f j = C (r i j))
    (E : ℕ → ℤ[X]) (hdiv : ∀ i, f i ^ b i ∣ E (δ i))
    (t : ℤ) (hft : ∀ i, (f i).eval t ≠ 0)
    (hper : ∀ p : ℕ, p.Prime → ∀ i, ∃ μ : ℕ, ∀ n : ℕ, n ≡ δ i [MOD p ^ μ] →
      (p : ℤ) ^ (b i * ((f i).eval t).natAbs.factorization p) ∣ (E n).eval t - (E (δ i)).eval t) :
    ∃ n : ℕ, (∏ i, (f i).eval t ^ b i) ∣ Rres r b * (E n).eval t := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp⟩
  set a : ι → ℤ := fun i => (f i).eval t with ha_def
  have hmax : ∀ p : ℕ, ∃ i : ι, ∀ j, (a j).natAbs.factorization p ≤ (a i).natAbs.factorization p := by
    intro p
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => (a j).natAbs.factorization p) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose I hI using hmax
  have hper' : ∀ p : ℕ, ∃ μ : ℕ, p.Prime → ∀ n : ℕ, n ≡ δ (I p) [MOD p ^ μ] →
      (p : ℤ) ^ (b (I p) * (a (I p)).natAbs.factorization p) ∣
        (E n).eval t - (E (δ (I p))).eval t := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨μ, hμ⟩ := hper p hp (I p)
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose μ hμ using hper'
  have hN : (∏ i, a i ^ b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hft i))
  obtain ⟨n, hn⟩ := crt_primes (∏ i, a i ^ b i).natAbs.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) μ (fun p => δ (I p))
  refine ⟨n, int_dvd_of_primes _ _ hN ?_⟩
  intro p hp
  by_cases hpN : p ∈ (∏ i, a i ^ b i).natAbs.primeFactors
  swap
  · have hnd : ¬ p ∣ (∏ i, a i ^ b i).natAbs := by
      intro hd
      exact hpN (Nat.mem_primeFactors.mpr ⟨hp, hd, Int.natAbs_ne_zero.mpr hN⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    exact one_dvd _
  set i := I p with hi_def
  have hpv : ∀ k, (p : ℤ) ^ ((a k).natAbs.factorization p) ∣ a k := fun k => ppart_dvd (a k) p
  have hE : (p : ℤ) ^ (b i * (a i).natAbs.factorization p) ∣ (E n).eval t := by
    have h1 := hμ p hp n (hn p hpN)
    have h2 : (p : ℤ) ^ (b i * (a i).natAbs.factorization p) ∣ (E (δ i)).eval t := by
      obtain ⟨g, hg⟩ := hdiv i
      rw [hg, eval_mul, eval_pow]
      apply Dvd.dvd.mul_right
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd (hpv i) _
    have := dvd_add h1 h2
    rwa [sub_add_cancel] at this
  have hR : ∀ j ∈ Finset.univ.erase i,
      (p : ℤ) ^ (b j * (a j).natAbs.factorization p) ∣ r i j ^ b j := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    obtain ⟨A, B, hAB⟩ := hbez i j (Ne.symm hji)
    have hev := congrArg (eval t) hAB
    simp only [eval_add, eval_mul, eval_C] at hev
    have hvj : (p : ℤ) ^ ((a j).natAbs.factorization p) ∣ r i j := by
      rw [← hev]
      apply dvd_add
      · apply Dvd.dvd.mul_left
        exact dvd_trans (pow_dvd_pow _ (hI p j)) (hpv i)
      · exact Dvd.dvd.mul_left (hpv j) _
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hvj _
  rw [fac_prod a b hft p, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (Rres r b)]
  apply mul_dvd_mul hE
  exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ hR)
    (Finset.dvd_prod_of_mem (fun i' => ∏ j ∈ Finset.univ.erase i', r i' j ^ b j)
      (Finset.mem_univ i))

end Core

section Glue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Good.fibre` from the abstract data.  `wd e n` is the word of `h ^ n` for input `e`,
`E e n` the polynomial `E_n`, and `hbridge` the integrality criterion of the inverse
affine map (`H(t) ∣ cst * E_n(t)` gives an integer preimage). -/
theorem fibre_of (D : Data) (f : ι → ℤ[X]) (b δ : ι → ℕ) (r : ι → ι → ℤ)
    (hbez : ∀ i j, i ≠ j → ∃ A B : ℤ[X], A * f i + B * f j = C (r i j))
    (hft : ∀ (t : ℤ) i, (f i).eval t ≠ 0)
    (wd : ℕ → ℕ → List (Fin 3)) (E : ℕ → ℕ → ℤ[X]) (cst : ℤ) (hcst : Rres r b ∣ cst)
    (hdiv : ∀ e i, f i ^ b i ∣ E e (δ i))
    (hper : ∀ (e : ℕ) (t : ℤ) (p : ℕ), p.Prime → ∀ i, ∃ μ : ℕ, ∀ n : ℕ, n ≡ δ i [MOD p ^ μ] →
      (p : ℤ) ^ (b i * ((f i).eval t).natAbs.factorization p) ∣
        (E e n).eval t - (E e (δ i)).eval t)
    (hbridge : ∀ (e : ℕ) (t : ℤ) (n : ℕ), (∏ i, (f i).eval t ^ b i) ∣ cst * (E e n).eval t →
      ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb (wd e n))) :
    ∀ (e : ℕ) (t : ℤ), ∃ w : List (Fin 3), ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w) := by
  intro e t
  obtain ⟨n, hn⟩ := fibre_core f b δ r hbez (E e) (hdiv e) t (hft t) (hper e t)
  obtain ⟨u, hu⟩ := hcst
  have h2 : (∏ i, (f i).eval t ^ b i) ∣ cst * (E e n).eval t := by
    rw [hu, mul_comm (Rres r b) u, mul_assoc]
    exact Dvd.dvd.mul_left hn u
  exact ⟨wd e n, hbridge e t n h2⟩

/-- Variant in the manuscript's normalisation: each `f i` divides `F`, `F` has no integer
root, `b i ≤ m`, and periodicity is stated with the uniform exponent `m * v_p(F(t))`
(the manuscript's `m λ`). -/
theorem fibre_of_F (D : Data) (F : ℤ[X]) (m : ℕ) (f : ι → ℤ[X]) (b δ : ι → ℕ)
    (r : ι → ι → ℤ)
    (hbez : ∀ i j, i ≠ j → ∃ A B : ℤ[X], A * f i + B * f j = C (r i j))
    (hfF : ∀ i, f i ∣ F) (hF : ∀ t : ℤ, F.eval t ≠ 0) (hbm : ∀ i, b i ≤ m)
    (wd : ℕ → ℕ → List (Fin 3)) (E : ℕ → ℕ → ℤ[X]) (cst : ℤ) (hcst : Rres r b ∣ cst)
    (hdiv : ∀ e i, f i ^ b i ∣ E e (δ i))
    (hper : ∀ (e : ℕ) (t : ℤ) (p : ℕ), p.Prime → ∃ μ : ℕ, ∀ i, ∀ n : ℕ, n ≡ δ i [MOD p ^ μ] →
      (p : ℤ) ^ (m * (F.eval t).natAbs.factorization p) ∣ (E e n).eval t - (E e (δ i)).eval t)
    (hbridge : ∀ (e : ℕ) (t : ℤ) (n : ℕ), (∏ i, (f i).eval t ^ b i) ∣ cst * (E e n).eval t →
      ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb (wd e n))) :
    ∀ (e : ℕ) (t : ℤ), ∃ w : List (Fin 3), ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w) := by
  have hdvdt : ∀ (t : ℤ) i, (f i).eval t ∣ F.eval t := by
    intro t i
    obtain ⟨g, hg⟩ := hfF i
    rw [hg, eval_mul]
    exact Dvd.intro _ rfl
  have hft : ∀ (t : ℤ) i, (f i).eval t ≠ 0 := by
    intro t i h0
    apply hF t
    have := hdvdt t i
    rw [h0] at this
    exact zero_dvd_iff.mp this
  refine fibre_of D f b δ r hbez hft wd E cst hcst hdiv ?_ hbridge
  intro e t p hp i
  obtain ⟨μ, hμ⟩ := hper e t p hp
  refine ⟨μ, fun n hn => ?_⟩
  refine dvd_trans (pow_dvd_pow _ ?_) (hμ i n hn)
  exact Nat.mul_le_mul (hbm i) (fac_le_of_dvd (hdvdt t i) (hF t) p)

end Glue

end SurfaceCore
