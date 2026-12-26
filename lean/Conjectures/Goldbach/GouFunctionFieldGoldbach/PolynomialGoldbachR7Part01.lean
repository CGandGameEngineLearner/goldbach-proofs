import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Finset.Functor
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part01
section
section
namespace PolynomialGoldbach



set_option maxRecDepth 4096 in
def Target : Prop := by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^200 < q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ M d,
      |(∑ f ∈ M (d-1), L f * L (N-f)) - (q:ℝ)^(d-1) * S N| ≤ C * (q:ℝ)^((23:ℝ)*d/24)




set_option maxRecDepth 4096 in
theorem absorb_prefactors {q : ℕ} (hq : 10^200 < q) (d : ℕ) :
    (d : ℝ)^4 * (10 : ℝ)^(6*d) * (q : ℝ)^((11 : ℝ)*d/12) ≤
      (q : ℝ)^((23 : ℝ)*d/24) := by
  have hqR : (10 : ℝ)^200 < q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hqR
  have hdNat : d ≤ 2^d := by
    induction d with
    | zero => decide
    | succ n ih =>
      have hpos : 0 < (2 : ℕ)^n := by positivity
      rw [pow_succ]
      omega
  have hd : (d : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hdNat
  have hb : (16 * 10^6 : ℝ) ≤ (q : ℝ)^(1/24 : ℝ) := by
    have hsmall : (16 * 10^6 : ℝ)^24 ≤ q := by
      exact le_trans (by norm_num : (16 * 10^6 : ℝ)^24 ≤ 10^200) hqR.le
    have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (16 * 10^6 : ℝ)^24)
      hsmall (by norm_num : 0 ≤ (1/24 : ℝ))
    rw [← Real.rpow_natCast (16 * 10^6 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at hroot
    norm_num at hroot ⊢
    exact hroot
  have h4 : ((2 : ℝ)^d)^4 = ((2 : ℝ)^4)^d := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcoeff : (d : ℝ)^4 * (10 : ℝ)^(6*d) ≤ ((q : ℝ)^(1/24 : ℝ))^d := by
    calc
      _ ≤ ((2 : ℝ)^d)^4 * (10 : ℝ)^(6*d) := by gcongr
      _ = (16 * 10^6 : ℝ)^d := by
        rw [h4, pow_mul, mul_pow]
        norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ ((q : ℝ)^(1/24 : ℝ))^d * (q : ℝ)^((11 : ℝ)*d/12) := by gcongr
    _ = (q : ℝ)^((23 : ℝ)*d/24) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      congr 1
      ring


open Polynomial




set_option maxRecDepth 4096 in
theorem mem_monic_family_iff {F : Type} [Field F] [Fintype F] (n : ℕ)
    (f : Polynomial F) :
    (by
      classical
      exact f ∈ (Finset.univ : Finset (Fin n → F)).image (fun a =>
        X ^ n + ∑ i : Fin n, monomial i.val (a i))) ↔ f.Monic ∧ f.natDegree = n := by
  classical
  have coeff_formula (a : Fin n → F) (j : ℕ) :
      (X ^ n + ∑ i : Fin n, monomial i.val (a i)).coeff j =
      (if j = n then 1 else 0) + (if hj : j < n then a ⟨j, hj⟩ else 0) := by
    rw [coeff_add, finsetSum_coeff, coeff_X_pow]
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases hj : j < n
    · simp only [dite_eq_left hj]
      simp only [ite_eq_right hj.ne, zero_add]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
      · simp
      · intro b _ hb
        simp [show b.val ≠ j from fun e => hb (Fin.ext e)]
      · simp
    · have hne (b : Fin n) : b.val ≠ j := fun e => hj (e ▸ b.isLt)
      simp [hj, hne, eq_comm]
  constructor
  · intro hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
    have hdeg : (X ^ n + ∑ i : Fin n, monomial i.val (a i)).natDegree = n := by
      apply le_antisymm
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [coeff_formula]
        simp [Nat.ne_of_gt hj, Nat.not_lt_of_ge hj.le]
      · apply le_natDegree_of_ne_zero
        rw [coeff_formula]
        simp
    refine ⟨?_, hdeg⟩
    change (X ^ n + ∑ i : Fin n, monomial i.val (a i)).coeff
      (X ^ n + ∑ i : Fin n, monomial i.val (a i)).natDegree = 1
    rw [hdeg, coeff_formula]
    simp
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [coeff_formula]
    rcases lt_trichotomy j n with hj | rfl | hj
    · simp [hj, hj.ne]
    · simpa [← hd] using hm.leadingCoeff.symm
    · simp [hj.ne', Nat.not_lt_of_ge hj.le, coeff_eq_zero_of_natDegree_lt (hd ▸ hj)]




set_option maxRecDepth 4096 in
theorem chosen_prime_power_weight {F : Type} [Field F] (p : Polynomial F)
    (hp : p.Monic) (hi : Irreducible p) {k : ℕ} (hk : 0 < k) :
    (by
      classical
      exact if h : ∃ (r : Polynomial F) (j : ℕ),
          r.Monic ∧ Irreducible r ∧ 0 < j ∧ p^k = r^j then
        ((Classical.choose h).natDegree : ℝ) else 0) = (p.natDegree : ℝ) := by
  classical
  have h : ∃ (r : Polynomial F) (j : ℕ),
      r.Monic ∧ Irreducible r ∧ 0 < j ∧ p^k = r^j := ⟨p, k, hp, hi, hk, rfl⟩
  rw [dite_eq_left h]
  obtain ⟨j, hm, hir, hj, he⟩ := Classical.choose_spec h
  have hdvd : Classical.choose h ∣ p^k := (dvd_pow_self _ hj.ne').trans he.symm.dvd
  have hdvd' : Classical.choose h ∣ p := hir.prime.dvd_of_dvd_pow hdvd
  have hAssoc := hir.associated_of_dvd hi hdvd'
  have heq := eq_of_monic_of_associated hm hp hAssoc
  rw [heq]


open Polynomial




set_option maxRecDepth 4096 in
theorem noncoprime_consecutive_powers {F : Type} [Field F]
    {p r : Polynomial F} {k j n : ℕ} (hp : p.Monic) (hr : r.Monic)
    (hip : Irreducible p) (hir : Irreducible r)
    (hk : (p^k).natDegree = n) (hj : (r^j).natDegree = n+1)
    (hnc : ¬ IsCoprime (p^k) (r^j)) :
    p = r ∧ p.natDegree = 1 ∧ k = n ∧ j = n+1 := by
  have hbase : ¬ IsCoprime p r := fun h => hnc h.pow_left.pow_right
  have hdvd : p ∣ r := hip.dvd_iff_not_isCoprime.mpr hbase
  have hassoc : Associated p r := hip.associated_of_dvd hir hdvd
  have heq : p = r := eq_of_monic_of_associated hp hr hassoc
  subst r
  rw [natDegree_pow] at hk hj
  have h₁ : p.natDegree ∣ n := by rw [← hk]; exact dvd_mul_left _ _
  have h₂ : p.natDegree ∣ n+1 := by rw [← hj]; exact dvd_mul_left _ _
  have hdeg : p.natDegree = 1 := by
    have : p.natDegree ∣ 1 := (Nat.dvd_add_right h₁).mp h₂
    exact Nat.eq_one_of_dvd_one this
  simp_all








set_option maxRecDepth 4096 in
theorem unique_repeated_linear_divisor {F : Type} [Field F] {p r N : Polynomial F}
    {n : ℕ} (hn : 2 ≤ n) (hN : N.natDegree = n+1)
    (hp : p.Monic) (hr : r.Monic) (hip : Irreducible p) (hir : Irreducible r)
    (hpd : p.natDegree = 1) (hrd : r.natDegree = 1)
    (hpN : p^n ∣ N) (hrN : r^n ∣ N) : p = r := by
  by_contra hne
  have hnmid : ¬ p ∣ r := by
    intro hdvd
    exact hne (eq_of_monic_of_associated hp hr (hip.associated_of_dvd hir hdvd))
  have hcop : IsCoprime p r := hip.coprime_iff_not_dvd.mpr hnmid
  have hdvd : p^n * r^n ∣ N := hcop.pow_left.pow_right.mul_dvd hpN hrN
  have hNZ : N ≠ 0 := by
    intro h
    simp [h] at hN
  have hdeg := natDegree_le_of_dvd hdvd hNZ
  rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    natDegree_pow, natDegree_pow, hpd, hrd, hN] at hdeg
  simp only [Nat.mul_one] at hdeg
  omega







set_option maxRecDepth 4096 in
noncomputable def weight {F : Type} [Field F] (f : Polynomial F) : ℝ := by
  classical
  exact if h : ∃ (p : Polynomial F) (k : ℕ),
      p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
    ((Classical.choose h).natDegree : ℝ) else 0


set_option maxRecDepth 4096 in
private theorem power_of_weight_ne_zero {F : Type} [Field F] {f : Polynomial F}
    (hf : weight f ≠ 0) :
    ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k := by
  classical
  by_contra hh
  exact hf (by unfold weight; exact dite_eq_right hh)


set_option maxRecDepth 4096 in
private theorem classify_term {F : Type} [Field F] {N f : Polynomial F} {n : ℕ}
    (hN : N.natDegree = n+1) (hf : f.natDegree = n)
    (hc : ¬ IsCoprime f (N-f)) (hw : weight f * weight (N-f) ≠ 0) :
    ∃ p : Polynomial F, p.Monic ∧ Irreducible p ∧ p.natDegree = 1 ∧ f = p^n ∧
      p^n ∣ N ∧ weight f * weight (N-f) = 1 := by
  have hdeg : (N-f).natDegree = n+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega : f.natDegree < N.natDegree), hN]
  obtain ⟨p, k, hp, hip, hk, he⟩ := power_of_weight_ne_zero (left_ne_zero_of_mul hw)
  obtain ⟨r, j, hr, hir, hj, he'⟩ := power_of_weight_ne_zero (right_ne_zero_of_mul hw)
  obtain ⟨hpr, hpd, hkn, hjn⟩ := noncoprime_consecutive_powers hp hr hip hir
    (he ▸ hf) (he' ▸ hdeg) (by rwa [← he, ← he'])
  subst r k j
  refine ⟨p, hp, hip, hpd, he, ?_, ?_⟩
  · have hsum : N = p^n + p^(n+1) := by rw [← he, ← he']; ring
    rw [hsum]
    exact dvd_add dvd_rfl (by rw [pow_succ]; exact dvd_mul_right _ _)
  · rw [he', he]
    rw [show weight (p^n) = (p.natDegree : ℝ) from chosen_prime_power_weight p hp hip hk,
      show weight (p^(n+1)) = (p.natDegree : ℝ) from chosen_prime_power_weight p hp hip hj, hpd]
    norm_num




set_option maxRecDepth 4096 in
theorem noncoprime_contribution_le_one {F : Type} [Field F] {N : Polynomial F}
    {n : ℕ} (hn : 2 ≤ n) (hN : N.natDegree = n+1) (A : Finset (Polynomial F))
    (hA : ∀ f ∈ A, f.natDegree = n) :
    (by
      classical
      exact ∑ f ∈ A.filter (fun f => ¬ IsCoprime f (N-f)), weight f * weight (N-f)) ≤ (1 : ℝ) := by
  classical
  let B := A.filter (fun f => ¬ IsCoprime f (N-f))
  change (∑ f ∈ B, weight f * weight (N-f)) ≤ 1
  by_cases hs : ∃ f ∈ B, weight f * weight (N-f) ≠ 0
  · obtain ⟨f, hf, hw⟩ := hs
    obtain ⟨hfA, hfC⟩ := Finset.mem_filter.mp hf
    obtain ⟨p, hp, hip, hpd, he, hpN, hv⟩ := classify_term hN (hA f hfA) hfC hw
    rw [Finset.sum_eq_single f, hv]
    · intro b hb hbf
      by_contra hwb
      obtain ⟨hbA, hbC⟩ := Finset.mem_filter.mp hb
      obtain ⟨r, hr, hir, hrd, he', hrN, _⟩ := classify_term hN (hA b hbA) hbC hwb
      have hpr := unique_repeated_linear_divisor hn hN hp hr hip hir hpd hrd hpN hrN
      exact hbf (by rw [he, he', hpr])
    · exact fun hh => (hh hf).elim
  · rw [Finset.sum_eq_zero (fun f hf => not_ne_iff.mp (fun hw => hs ⟨f, hf, hw⟩))]
    norm_num


end PolynomialGoldbach




namespace PolynomialGoldbach
open Polynomial
noncomputable section
open scoped BigOperators
variable {F : Type} [Field F] [Fintype F]



set_option maxRecDepth 4096 in
def monics (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset (Polynomial F) := by
  classical
  exact (Finset.univ : Finset (Fin n → F)).image
    (fun a => X^n + ∑ i : Fin n, monomial i.val (a i))


set_option maxRecDepth 4096 in
theorem mem_monics (f : Polynomial F) (n : ℕ) :
    f ∈ monics F n ↔ f.Monic ∧ f.natDegree = n := mem_monic_family_iff n f


set_option maxRecDepth 4096 in
theorem card_monics_le (n : ℕ) : (monics F n).card ≤ Fintype.card F ^ n := by
  classical
  unfold monics
  exact Finset.card_image_le.trans (by simp)



set_option maxRecDepth 4096 in
private def powerCover (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset (Polynomial F) := by
  classical
  exact (Finset.Icc 2 n).biUnion (fun k => (monics F (n/k)).image (·^k))


set_option maxRecDepth 4096 in
private theorem card_powerCover (n : ℕ) :
    (powerCover F n).card ≤ (n+1) * (Fintype.card F)^(n/2) := by
  classical
  unfold powerCover
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 n, ((monics F (n/k)).image (·^k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Icc 2 n, (Fintype.card F)^(n/2) := by
      apply Finset.sum_le_sum
      intro k hk
      have h2 := (Finset.mem_Icc.mp hk).1
      exact Finset.card_image_le.trans ((card_monics_le _).trans
        (Nat.pow_le_pow_right Fintype.card_pos (Nat.div_le_div_left h2 (by decide))))
    _ ≤ _ := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      gcongr
      omega


omit [Fintype F] in
set_option maxRecDepth 4096 in
private theorem weight_nonneg_le (f : Polynomial F) :
    0 ≤ weight f ∧ weight f ≤ f.natDegree := by
  classical
  unfold weight
  split
  · rename_i h
    obtain ⟨k, _, _, hk, he⟩ := Classical.choose_spec h
    refine ⟨by positivity, ?_⟩
    have hdeg := congrArg natDegree he
    rw [natDegree_pow] at hdeg
    exact_mod_cast (show (Classical.choose h).natDegree ≤ f.natDegree by
      calc
        _ = 1 * (Classical.choose h).natDegree := by simp
        _ ≤ k * (Classical.choose h).natDegree := Nat.mul_le_mul_right _ hk
        _ = _ := hdeg.symm)
  · simp


set_option maxRecDepth 4096 in
private theorem mem_powerCover_of_weight (f : Polynomial F) {n : ℕ}
    (hf : f.natDegree = n) (hn : 0 < n) (hw : weight f ≠ 0) (hi : ¬Irreducible f) :
    f ∈ powerCover F n := by
  classical
  unfold weight at hw
  split at hw
  · rename_i h
    obtain ⟨p, k, hp, hir, hk, he⟩ := h
    have hdeg : n = k * p.natDegree := by rw [← hf, he, natDegree_pow]
    have hpos : 0 < p.natDegree := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hdeg; omega
    have hk2 : 2 ≤ k := by
      by_contra! h'
      have : k = 1 := by omega
      exact hi (by simpa [he, this] using hir)
    have hkn : k ≤ n := by
      calc
        k = k * 1 := by simp
        _ ≤ k * p.natDegree := Nat.mul_le_mul_left _ hpos
        _ = n := hdeg.symm
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkn⟩, Finset.mem_image.mpr ⟨p, ?_, he.symm⟩⟩
    apply (mem_monics _ _).mpr
    exact ⟨hp, by rw [hdeg, Nat.mul_div_cancel_left _ hk]⟩
  · exact (hw rfl).elim




set_option maxRecDepth 4096 in
def primePairCount (N : Polynomial F) (n : ℕ) : ℕ := by
  classical
  exact ((monics F n).filter (fun f => Irreducible f ∧ Irreducible (N-f))).card




set_option maxRecDepth 4096 in
theorem prime_pair_trim {d : ℕ} (hd : 3 ≤ d) {N : Polynomial F} (hN : N ∈ monics F d) :
    |(∑ f ∈ monics F (d-1), weight f * weight (N-f)) -
      (d-1 : ℕ) * (d : ℝ) * primePairCount N (d-1)| ≤
      2 * (d+1 : ℕ) * (d : ℝ)^2 * (Fintype.card F : ℝ)^(d/2) := by
  classical
  let A := monics F (d-1)
  let B := powerCover F (d-1) ∪ (powerCover F d).image (fun g => N-g)
  let G := fun f : Polynomial F => Irreducible f ∧ Irreducible (N-f)
  let w := fun f : Polynomial F => weight f * weight (N-f)
  let v := ((d-1 : ℕ) : ℝ) * (d : ℝ)
  have hB : B.card ≤ 2*(d+1)*Fintype.card F^(d/2) := by
    have hh : (powerCover F (d-1)).card ≤ (d+1)*Fintype.card F^(d/2) := by
      refine (card_powerCover _).trans (Nat.mul_le_mul (by omega) ?_)
      apply Nat.pow_le_pow_right Fintype.card_pos
      omega
    calc
      _ ≤ (powerCover F (d-1)).card + ((powerCover F d).image (fun g => N-g)).card :=
        Finset.card_union_le _ _
      _ ≤ (d+1)*Fintype.card F^(d/2) + (d+1)*Fintype.card F^(d/2) :=
        Nat.add_le_add hh (Finset.card_image_le.trans (card_powerCover _))
      _ = _ := by ring
  have hterm (f : Polynomial F) (hf : f ∈ A) :
      0 ≤ w f - (if G f then v else 0) ∧
        w f - (if G f then v else 0) ≤ (if f ∈ B then (d : ℝ)^2 else 0) := by
    obtain ⟨hm, hdeg⟩ := (mem_monics _ _).mp hf
    obtain ⟨hNm, hNd⟩ := (mem_monics _ _).mp hN
    have hlt : f.natDegree < N.natDegree := by omega
    have hdg : (N-f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
    have hmg := hNm.sub_of_left (degree_lt_degree hlt)
    by_cases hG : G f
    · have onprime (p : Polynomial F) (hmon : p.Monic) (hi : Irreducible p) :
          weight p = p.natDegree := by
        simpa only [pow_one] using
          (show weight (p^1) = (p.natDegree : ℝ) from chosen_prime_power_weight p hmon hi (by decide : 0 < 1))
      have he : w f = v := by
        dsimp [w, v]
        rw [onprime f hm hG.1, onprime (N-f) hmg hG.2, hdeg, hdg]
      simp only [ite_eq_left hG, he, sub_self, le_refl, true_and]
      split <;> positivity
    · rw [ite_eq_right hG, sub_zero]
      obtain ⟨hf0, hfu⟩ := weight_nonneg_le f
      obtain ⟨hg0, hgu⟩ := weight_nonneg_le (N-f)
      refine ⟨mul_nonneg hf0 hg0, ?_⟩
      by_cases hw : w f = 0
      · rw [hw]; split <;> positivity
      have hb : f ∈ B := by
        apply Finset.mem_union.mpr
        by_cases hi : Irreducible f
        · right
          have hi' : ¬ Irreducible (N-f) := fun h => hG ⟨hi, h⟩
          have hpow := mem_powerCover_of_weight (N-f) hdg (by omega)
            (right_ne_zero_of_mul hw) hi'
          exact Finset.mem_image.mpr ⟨N-f, hpow, by abel⟩
        · exact Or.inl (mem_powerCover_of_weight f hdeg (by omega) (left_ne_zero_of_mul hw) hi)
      rw [ite_eq_left hb, sq]
      rw [hdeg] at hfu
      rw [hdg] at hgu
      apply mul_le_mul (hfu.trans ?_) hgu hg0 (by positivity)
      exact_mod_cast Nat.sub_le d 1
  have hcount : (∑ f ∈ A, if G f then v else 0) = v * primePairCount N (d-1) := by
    rw [← Finset.sum_filter]
    simp [primePairCount, A, G, mul_comm]
  have hsum : (∑ f ∈ A, w f) - v * primePairCount N (d-1) =
      ∑ f ∈ A, (w f - if G f then v else 0) := by rw [← hcount, Finset.sum_sub_distrib]
  change |(∑ f ∈ A, w f) - v * primePairCount N (d-1)| ≤ _
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg (fun f hf => (hterm f hf).1))]
  calc
    _ ≤ ∑ f ∈ A, (if f ∈ B then (d : ℝ)^2 else 0) := Finset.sum_le_sum (fun f hf => (hterm f hf).2)
    _ = ((A.filter (· ∈ B)).card : ℝ) * (d : ℝ)^2 := by rw [← Finset.sum_filter]; simp
    _ ≤ (B.card : ℝ) * (d : ℝ)^2 := by
      gcongr
      exact fun a ha => (Finset.mem_filter.mp ha).2
    _ ≤ ((2*(d+1)*Fintype.card F^(d/2) : ℕ) : ℝ) * (d : ℝ)^2 := by
      gcongr
    _ = _ := by push_cast; ring



set_option maxRecDepth 4096 in
def localFactor (D p : Polynomial F) : ℝ := by
  classical
  let q := (Fintype.card F : ℝ)
  exact if p.Monic ∧ Irreducible p then
    if p ∣ D then (1 - 1 / q ^ p.natDegree)⁻¹
    else 1 - 1 / (q ^ p.natDegree - 1)^2 else 1


set_option maxRecDepth 4096 in
private theorem trim_absorb {q d : ℕ} (hq : 10^200 < q) (hd : 3 ≤ d) :
    2 * ((d+1 : ℕ) : ℝ) * (d : ℝ)^2 * (q : ℝ)^(d/2 : ℕ) ≤
      4 * (q : ℝ)^((23 : ℝ)*d/24) := by
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hc : 2 * ((d+1 : ℕ) : ℝ) * (d : ℝ)^2 ≤ 4 * (d : ℝ)^4 := by
    push_cast
    calc
      _ ≤ 2 * (d+d : ℝ) * (d : ℝ)^2 := by gcongr
      _ = 4 * (d : ℝ)^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have ht : (q : ℝ)^(d/2 : ℕ) ≤ (q : ℝ)^((11 : ℝ)*d/12) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hhalf : ((d/2 : ℕ) : ℝ) * 2 ≤ d := by exact_mod_cast (show d/2*2 ≤ d by omega)
    linarith
  have hten : 1 ≤ (10 : ℝ)^(6*d) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (4 * (d : ℝ)^4) * (q : ℝ)^((11 : ℝ)*d/12) :=
      mul_le_mul hc ht (by positivity) (by positivity)
    _ ≤ 4 * ((d : ℝ)^4 * (10 : ℝ)^(6*d) * (q : ℝ)^((11 : ℝ)*d/12)) := by
      calc
        _ = 4 * ((d : ℝ)^4 * 1 * (q : ℝ)^((11 : ℝ)*d/12)) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by gcongr; exact absorb_prefactors hq d




set_option maxRecDepth 4096 in
def PrimePairTarget : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ monics F d,
  |((d-1 : ℕ) : ℝ) * d * primePairCount N (d-1) -
    (q : ℝ)^(d-1) * ∏' p, localFactor N p| ≤ C * (q : ℝ)^((23 : ℝ)*d/24)


set_option maxRecDepth 4096 in
private theorem transfer_error {x y z c t : ℝ} (hxy : |x-y| ≤ 4*t)
    (hyz : |y-z| ≤ c*t) : |x-z| ≤ (c+4)*t := by
  calc
    _ ≤ |x-y| + |y-z| := abs_sub_le _ _ _
    _ ≤ _ := by linarith


set_option maxRecDepth 4096 in
theorem target_iff_prime_pairs : Target ↔ PrimePairTarget := by
  constructor <;> intro h F instF instFin q hodd hq <;> obtain ⟨C, hC, h⟩ := h F hodd hq
  all_goals refine ⟨C+4, by positivity, ?_⟩; intro d hd N hN
  · apply transfer_error _ (h d hd N hN)
    rw [abs_sub_comm]
    exact (prime_pair_trim hd hN).trans (trim_absorb hq hd)
  · exact transfer_error ((prime_pair_trim hd hN).trans (trim_absorb hq hd)) (h d hd N hN)




end
end PolynomialGoldbach




namespace PolynomialGoldbach
open Polynomial
noncomputable section
variable {F : Type} [Field F] [Fintype F]



set_option maxRecDepth 4096 in
def baseFactor (p : Polynomial F) : ℝ := by
  classical
  exact if p.Monic ∧ Irreducible p then
    1 - 1 / ((Fintype.card F : ℝ)^p.natDegree - 1)^2 else 1


set_option maxRecDepth 4096 in
private theorem norm_size_three {p : Polynomial F} (hq : 3 ≤ Fintype.card F)
    (hp : Irreducible p) : 3 ≤ (Fintype.card F : ℝ)^p.natDegree := by
  have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hq' : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  calc
    _ ≤ (Fintype.card F : ℝ)^1 := by simpa
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hd


set_option maxRecDepth 4096 in
private theorem real_base_bounds {x : ℝ} (hx : 3 ≤ x) :
    0 < 1 - 1/(x-1)^2 ∧ |Real.log (1 - 1/(x-1)^2)| ≤ 8 / x^2 := by
  let a := 1 - 1/(x-1)^2
  have hxs : 4 ≤ (x-1)^2 := by nlinarith [sq_nonneg (x-3)]
  have hsq : 0 < (x-1)^2 := by linarith
  have hh : 1/(x-1)^2 ≤ 1/4 := (div_le_div_iff₀ hsq (by norm_num)).mpr (by linarith)
  have ht : 1/2 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [one_div_pos.mpr hsq]
  refine ⟨ha, ?_⟩
  change |Real.log a| ≤ _
  rw [abs_of_nonpos (Real.log_nonpos ha.le ha1), ← Real.log_inv]
  calc
    _ ≤ a⁻¹-1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
    _ = (1-a)/a := by field_simp
    _ ≤ 2*(1-a) := (div_le_iff₀ ha).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ht)])
    _ = 2/(x-1)^2 := by dsimp [a]; ring
    _ ≤ _ := (div_le_div_iff₀ hsq (sq_pos_of_pos (by linarith))).mpr (by nlinarith [sq_nonneg (x-3)])


set_option maxRecDepth 4096 in
theorem baseFactor_pos (hq : 3 ≤ Fintype.card F) (p : Polynomial F) : 0 < baseFactor p := by
  classical
  unfold baseFactor
  split
  · rename_i h
    exact (real_base_bounds (norm_size_three hq h.2)).1
  · norm_num




set_option maxRecDepth 4096 in
theorem baseFactor_log_tail (hq : 3 ≤ Fintype.card F) (K : ℕ) (s : Finset (Polynomial F))
    (hs : ∀ p ∈ s, K < p.natDegree) :
    ∑ p ∈ s, |Real.log (baseFactor p)| ≤
      8 * ((Fintype.card F : ℝ)⁻¹)^(K+1) / (1-(Fintype.card F : ℝ)⁻¹) := by
  classical
  let q := (Fintype.card F : ℝ)
  have hq3 : 3 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  have hqi : q⁻¹ < 1 := (inv_lt_one₀ hq0).mpr (by linarith)
  let u := s.filter (fun p => p.Monic ∧ Irreducible p)
  have hu {p : Polynomial F} (hp : p ∈ u) : p.Monic ∧ Irreducible p := (Finset.mem_filter.mp hp).2
  let degs := u.image natDegree
  have hmem (p : Polynomial F) (hp : p ∈ u) : natDegree p ∈ degs := Finset.mem_image_of_mem _ hp
  have hdeg (n : ℕ) (hn : n ∈ degs) : K+1 ≤ n := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact hs p (Finset.mem_filter.mp hp).1
  have hbound (n : ℕ) : ∑ p ∈ u.filter (fun p => p.natDegree = n), |Real.log (baseFactor p)| ≤ 8*q⁻¹^n := by
    let v := u.filter (fun p => p.natDegree = n)
    have hcard : v.card ≤ Fintype.card F^n :=
      (Finset.card_le_card (show v ⊆ monics F n from fun p hp =>
        (mem_monics _ _).mpr ⟨(hu (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩)).trans
        (card_monics_le _)
    calc
      _ ≤ ∑ _p ∈ v, 8/(q^n)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
        simpa only [baseFactor, ite_eq_left (hu hp'), ← hd, q] using
          (real_base_bounds (norm_size_three hq (hu hp').2)).2
      _ = (v.card : ℝ) * (8/(q^n)^2) := by simp
      _ ≤ q^n * (8/(q^n)^2) := by gcongr; dsimp [q]; exact_mod_cast hcard
      _ = _ := by rw [inv_pow]; field_simp
  have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le) hqi
  let offsets := degs.image (fun n => n-(K+1))
  calc
    _ = ∑ p ∈ u, |Real.log (baseFactor p)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpu
      have hh : ¬(p.Monic ∧ Irreducible p) := fun h => hpu (Finset.mem_filter.mpr ⟨hp,h⟩)
      simp [baseFactor, hh]
    _ = ∑ n ∈ degs, ∑ p ∈ u.filter (fun p => p.natDegree=n), |Real.log (baseFactor p)| :=
      (Finset.sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ n ∈ degs, 8*q⁻¹^n := Finset.sum_le_sum (fun n _ => hbound n)
    _ = ∑ j ∈ offsets, (8*q⁻¹^(K+1))*q⁻¹^j := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hdeg n hn)]
      · intro i hi j hj he
        have hi' := hdeg i hi
        have hj' := hdeg j hj
        change i-(K+1) = j-(K+1) at he
        omega
    _ = (8*q⁻¹^(K+1)) * ∑ j ∈ offsets, q⁻¹^j := by rw [Finset.mul_sum]
    _ ≤ (8*q⁻¹^(K+1)) * ∑' j : ℕ, q⁻¹^j :=
      mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum offsets (by intros; positivity)) (by positivity)
    _ = _ := by
      rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hq0.le) hqi]
      rfl
set_option maxRecDepth 4096 in
private theorem baseLog_summable (hq : 3 ≤ Fintype.card F) :
    Summable (fun p : Polynomial F => |Real.log (baseFactor p)|) := by
  classical
  apply summable_of_sum_le (fun _ => abs_nonneg _) (c :=
    8 * ((Fintype.card F : ℝ)⁻¹)^1 / (1-(Fintype.card F : ℝ)⁻¹))
  intro s
  let t := s.filter (fun p => 0 < p.natDegree)
  calc
    _ = ∑ p ∈ t, |Real.log (baseFactor p)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpt
      have h : ¬ (p.Monic ∧ Irreducible p) := fun hh =>
        hpt (Finset.mem_filter.mpr ⟨hp, natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hh.2)⟩)
      simp [baseFactor, h]
    _ ≤ _ := baseFactor_log_tail hq 0 t (fun _ hp => (Finset.mem_filter.mp hp).2)


set_option maxRecDepth 4096 in
theorem baseFactor_hasProd (hq : 3 ≤ Fintype.card F) :
    HasProd (baseFactor (F := F)) (Real.exp (∑' p : Polynomial F, Real.log (baseFactor p))) := by
  have hs : Summable (fun p : Polynomial F => Real.log (baseFactor p)) :=
    (baseLog_summable hq).of_norm_bounded (fun _ => le_rfl)
  simpa only [Function.comp_def, Real.exp_log (baseFactor_pos hq _)] using hs.hasSum.rexp



set_option maxRecDepth 4096 in
def primeDivisors (D : Polynomial F) : Finset (Polynomial F) := by
  classical
  exact ((Finset.range (D.natDegree+1)).biUnion (monics F)).filter
    (fun p => Irreducible p ∧ p ∣ D)


set_option maxRecDepth 4096 in
theorem mem_primeDivisors {D p : Polynomial F} (hD : D ≠ 0) :
    p ∈ primeDivisors D ↔ p.Monic ∧ Irreducible p ∧ p ∣ D := by
  classical
  unfold primeDivisors
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h, hir, hd⟩
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp h
    exact ⟨((mem_monics _ _).mp hn).1, hir, hd⟩
  · rintro ⟨hm, hi, hd⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨p.natDegree, ?_, (mem_monics _ _).mpr ⟨hm,rfl⟩⟩, hi, hd⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hd hD))


set_option maxRecDepth 4096 in
def divisorBoost (p : Polynomial F) : ℝ :=
  ((Fintype.card F : ℝ)^p.natDegree-1) / ((Fintype.card F : ℝ)^p.natDegree-2)



set_option maxRecDepth 4096 in
theorem singular_hasProd {D : Polynomial F} (hD : D ≠ 0) (hq : 3 ≤ Fintype.card F) :
    HasProd (localFactor D) ((∏' p : Polynomial F, baseFactor p) *
      ∏ p ∈ primeDivisors D, divisorBoost p) := by
  classical
  let g := fun p : Polynomial F => if p ∈ primeDivisors D then divisorBoost p else 1
  have hg : HasProd g (∏ p ∈ primeDivisors D, divisorBoost p) := by
    have h := hasProd_prod_of_ne_finset_one (f := g) (L := SummationFilter.unconditional _)
      (s := primeDivisors D) (fun p hp => ite_eq_right hp)
    simpa [g] using h
  have hlocal (p : Polynomial F) : localFactor D p = baseFactor p * g p := by
    by_cases hp : p.Monic ∧ Irreducible p
    · by_cases hd : p ∣ D
      · have hmem := (mem_primeDivisors hD).mpr ⟨hp.1,hp.2,hd⟩
        simp only [localFactor, baseFactor, g, divisorBoost, ite_eq_left hp, ite_eq_left hd, ite_eq_left hmem]
        have hx := norm_size_three hq hp.2
        generalize (Fintype.card F : ℝ)^p.natDegree = x at *
        have h0 : x ≠ 0 := by linarith
        have h1 : x-1 ≠ 0 := by linarith
        have h2 : x-2 ≠ 0 := by linarith
        field_simp
        ring
      · have hn : p ∉ primeDivisors D := fun h => hd ((mem_primeDivisors hD).mp h).2.2
        simp [localFactor, baseFactor, hp, hd, g, hn]
    · have hn : p ∉ primeDivisors D := fun h => hp ⟨((mem_primeDivisors hD).mp h).1, ((mem_primeDivisors hD).mp h).2.1⟩
      simp [localFactor, baseFactor, hp, g, hn]
  simpa only [← hlocal] using (baseFactor_hasProd hq).multipliable.hasProd.mul hg


set_option maxRecDepth 4096 in
theorem singular_positive {D : Polynomial F} (hD : D ≠ 0) (hq : 3 ≤ Fintype.card F) :
    0 < ∏' p : Polynomial F, localFactor D p := by
  rw [(singular_hasProd hD hq).tprod_eq, (baseFactor_hasProd hq).tprod_eq]
  apply mul_pos (Real.exp_pos _) (Finset.prod_pos _)
  intro p hp
  have hx := norm_size_three hq ((mem_primeDivisors hD).mp hp).2.1
  exact div_pos (by linarith) (by linarith)




end
end PolynomialGoldbach




namespace PolynomialGoldbach
open Polynomial Filter
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg
noncomputable section
variable {F : Type} [Field F] [Fintype F]




set_option maxRecDepth 4096 in
def finiteSeries (D : Polynomial F) (K : ℕ) : ℝ := by
  classical
  exact (∏ p ∈ (Finset.range (K+1)).biUnion (monics F), baseFactor p) *
    ∏ p ∈ primeDivisors D, divisorBoost p


set_option maxRecDepth 4096 in
private theorem base_le_one (p : Polynomial F) : baseFactor p ≤ 1 := by
  unfold baseFactor
  split
  · exact sub_le_self _ (by positivity)
  · rfl


set_option maxRecDepth 4096 in
private theorem finite_product_error (s : Finset (Polynomial F)) (hq : 3 ≤ Fintype.card F) :
    1 - ∏ p ∈ s, baseFactor p ≤ ∑ p ∈ s, |Real.log (baseFactor p)| := by
  have h := Real.add_one_le_exp (∑ p ∈ s, Real.log (baseFactor p))
  rw [Real.exp_sum] at h
  simp only [Real.exp_log (baseFactor_pos hq _)] at h
  have hn : (∑ p ∈ s, -Real.log (baseFactor p)) ≤ ∑ p ∈ s, |Real.log (baseFactor p)| :=
    Finset.sum_le_sum (fun _ _ => neg_le_abs _)
  rw [Finset.sum_neg_distrib] at hn
  linarith


set_option maxRecDepth 4096 in
private theorem cutoff_error (K : ℕ) (hq : 3 ≤ Fintype.card F) :
    |(∏' p : Polynomial F, baseFactor p) -
      ∏ p ∈ (Finset.range (K+1)).biUnion (monics F), baseFactor p| ≤
    8 * ((Fintype.card F : ℝ)⁻¹)^(K+1) / (1-(Fintype.card F : ℝ)⁻¹) := by
  classical
  let b := (Finset.range (K+1)).biUnion (monics F)
  let P := fun s : Finset (Polynomial F) => ∏ p ∈ s, baseFactor p
  have hlim : Tendsto P atTop (nhds (∏' p : Polynomial F, baseFactor p)) :=
    (baseFactor_hasProd hq).multipliable.hasProd
  apply le_of_tendsto (hlim.sub tendsto_const_nhds).abs
  filter_upwards [Ici_mem_atTop b] with s hbs
  change |P s - P b| ≤ _
  have hbsub : b ⊆ s := hbs
  let t := (s \ b).filter (fun p => p.Monic ∧ Irreducible p)
  have hprod : P t = P (s \ b) := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hpt
    have hn : ¬ (p.Monic ∧ Irreducible p) := fun h => hpt (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [baseFactor, hn]
  have hsplit : P s = P t * P b := by
    rw [hprod]; exact (Finset.prod_sdiff hbsub).symm
  have hsmall (u : Finset (Polynomial F)) : P u ≤ 1 := by
    change ∏ p ∈ u, baseFactor p ≤ 1
    induction u using Finset.induction_on with
    | empty => simp
    | @insert p u hp ih =>
      rw [Finset.prod_insert hp]
      exact (mul_le_mul_of_nonneg_left ih (baseFactor_pos hq p).le).trans (by simpa using base_le_one p)
  have hb0 : 0 ≤ P b := Finset.prod_nonneg (fun p _ => (baseFactor_pos hq p).le)
  calc
    _ = |(P t-1) * P b| := by rw [hsplit, sub_mul, one_mul]
    _ = (1-P t) * P b := by rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hsmall t)), abs_of_nonneg hb0]; ring
    _ ≤ (1-P t) * 1 := mul_le_mul_of_nonneg_left (hsmall b) (sub_nonneg.mpr (hsmall t))
    _ ≤ ∑ p ∈ t, |Real.log (baseFactor p)| := by rw [mul_one]; exact finite_product_error t hq
    _ ≤ _ := by
      apply baseFactor_log_tail hq
      intro p hp
      obtain ⟨hpb, hmon, _⟩ := Finset.mem_filter.mp hp
      by_contra! hle
      exact (Finset.mem_sdiff.mp hpb).2
        (Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_range.mpr (by omega),
          (mem_monics _ _).mpr ⟨hmon, rfl⟩⟩)


set_option maxRecDepth 4096 in
theorem card_primeDivisors_le {D : Polynomial F} (hD : D ≠ 0) :
    (primeDivisors D).card ≤ D.natDegree := by
  classical
  let s := primeDivisors D
  have hm {p : Polynomial F} (hp : p ∈ s) := (mem_primeDivisors hD).mp hp
  have hdvd : (∏ p ∈ s, p) ∣ D := by
    apply Finset.prod_dvd_of_coprime _ (fun p hp => (hm hp).2.2)
    intro p hp r hr hne
    apply (hm hp).2.1.coprime_iff_not_dvd.mpr
    intro h
    exact hne (eq_of_monic_of_associated (hm hp).1 (hm hr).1 ((hm hp).2.1.associated_of_dvd (hm hr).2.1 h))
  calc
    _ = ∑ _p ∈ s, 1 := by simp [s]
    _ ≤ ∑ p ∈ s, p.natDegree := Finset.sum_le_sum fun p hp =>
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hm hp).2.1)
    _ = (∏ p ∈ s, p).natDegree := (natDegree_prod_of_monic s _ (fun _ hp => (hm hp).1)).symm
    _ ≤ _ := natDegree_le_of_dvd hdvd hD


set_option maxRecDepth 4096 in
private theorem divisorBoost_bounds {D : Polynomial F} (hD : D ≠ 0) (hq : 3 ≤ Fintype.card F) :
    0 ≤ ∏ p ∈ primeDivisors D, divisorBoost p ∧
    ∏ p ∈ primeDivisors D, divisorBoost p ≤ (2 : ℝ)^D.natDegree := by
  have hx {p : Polynomial F} (hp : p ∈ primeDivisors D) : 3 ≤ (Fintype.card F : ℝ)^p.natDegree := by
    have hdeg := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ((mem_primeDivisors hD).mp hp).2.1)
    have hq' : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
    calc
      _ ≤ (Fintype.card F : ℝ)^1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hdeg
  have h (p : Polynomial F) (hp : p ∈ primeDivisors D) : 0 ≤ divisorBoost p ∧ divisorBoost p ≤ 2 := by
    have := hx hp
    unfold divisorBoost
    constructor
    · apply div_nonneg <;> linarith
    · apply (div_le_iff₀ (by linarith)).mpr; linarith
  refine ⟨Finset.prod_nonneg (fun p hp => (h p hp).1), ?_⟩
  have bound (s : Finset (Polynomial F)) (hs : s ⊆ primeDivisors D) :
      ∏ p ∈ s, divisorBoost p ≤ (2 : ℝ)^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (h a (hs (Finset.mem_insert_self _ _))).2
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
        (Finset.prod_nonneg (fun p hp => (h p (hs (Finset.mem_insert_of_mem hp))).1)) (by norm_num)
  exact (bound _ (by rfl)).trans (pow_le_pow_right₀ (by norm_num) (card_primeDivisors_le hD))


set_option maxRecDepth 4096 in
theorem finiteSeries_error {D : Polynomial F} (hD : D ≠ 0) (hq : 3 ≤ Fintype.card F) (K : ℕ) :
    |(∏' p, localFactor D p) - finiteSeries D K| ≤
      (8 * ((Fintype.card F : ℝ)⁻¹)^(K+1) / (1-(Fintype.card F : ℝ)⁻¹)) * 2^D.natDegree := by
  classical
  rw [(singular_hasProd hD hq).tprod_eq, finiteSeries, ← sub_mul, abs_mul, abs_of_nonneg (divisorBoost_bounds hD hq).1]
  exact mul_le_mul (cutoff_error K hq) (divisorBoost_bounds hD hq).2 (divisorBoost_bounds hD hq).1
    ((abs_nonneg _).trans (cutoff_error K hq))


end
end PolynomialGoldbach


namespace PolynomialGoldbach
open Polynomial

noncomputable section




set_option maxRecDepth 4096 in
theorem scaled_cutoff_error {F : Type} [Field F] [Fintype F] {d : ℕ}
    (hq : 10^200 < Fintype.card F) (hd : 3 ≤ d) {N : Polynomial F} (hN : N ∈ monics F d) :
    |(Fintype.card F : ℝ)^(d-1) * (∏' p, localFactor N p) -
     (Fintype.card F : ℝ)^(d-1) * finiteSeries N (d/12)| ≤
    16 * (Fintype.card F : ℝ)^((23 : ℝ)*d/24) := by
  let q := (Fintype.card F : ℝ)
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hqR : 3 ≤ q := by dsimp [q]; exact_mod_cast hq3
  have hqpos : 0 < q := by linarith
  have hqone : 1 ≤ q := by linarith
  have hqinv : q⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact (div_le_div_iff₀ hqpos (by norm_num)).mpr (by linarith)
  have hden : 0 < 1-q⁻¹ := by linarith
  have hc : 8/(1-q⁻¹) ≤ 16 := (div_le_iff₀ hden).mpr (by linarith)
  have hd0 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨hm,hn⟩ := (mem_monics _ _).mp hN
  let k := d/12+1
  let e := d-1-k
  have hek : e+k = d-1 := by dsimp [e,k]; omega
  have hpow : q^(d-1) * q⁻¹^k = q^e := by
    rw [← hek, pow_add, inv_pow]
    field_simp
  have he : (e : ℝ) ≤ 11*d/12 := by
    have hl : 12*e ≤ 11*d := by dsimp [e,k]; omega
    have hl' : 12*(e : ℝ) ≤ 11*d := by exact_mod_cast hl
    linarith
  have hqpow : q^e ≤ q^((11 : ℝ)*d/12) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hqone he
  have htwo : (2 : ℝ)^d ≤ (d : ℝ)^4 * 10^(6*d) := by
    calc
      _ ≤ ((10 : ℝ)^6)^d := by gcongr; norm_num
      _ = (10 : ℝ)^(6*d) := (pow_mul _ _ _).symm
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd0)
  have hraw := finiteSeries_error hm.ne_zero hq3 (d/12)
  rw [hn] at hraw
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F : ℝ)^(d-1))]
  calc
    _ ≤ q^(d-1) * ((8*q⁻¹^k/(1-q⁻¹))*2^d) := mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = (8/(1-q⁻¹)) * (2^d * (q^(d-1)*q⁻¹^k)) := by ring
    _ ≤ 16 * (((d : ℝ)^4 * 10^(6*d)) * q^((11 : ℝ)*d/12)) := by
      rw [hpow]
      exact mul_le_mul hc (mul_le_mul htwo hqpow (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_prefactors hq d) (by norm_num)



set_option maxRecDepth 4096 in
def FinitePairTarget : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ monics F d,
  |((d-1 : ℕ) : ℝ) * d * primePairCount N (d-1) -
    (q : ℝ)^(d-1) * finiteSeries N (d/12)| ≤ C * (q : ℝ)^((23 : ℝ)*d/24)


set_option maxRecDepth 4096 in
private theorem move_main_term {x a b C t : ℝ} (h : |x-a| ≤ C*t)
    (hab : |a-b| ≤ 16*t) : |x-b| ≤ (C+16)*t :=
  (abs_sub_le x a b).trans (by linarith)


set_option maxRecDepth 4096 in
theorem target_iff_finite_pairs : Target ↔ FinitePairTarget := by
  rw [target_iff_prime_pairs]
  constructor <;> intro h F instF instFin q hodd hq <;> obtain ⟨C,hC,h⟩ := h F hodd hq
  all_goals refine ⟨C+16, by positivity, ?_⟩; intro d hd N hN
  · exact move_main_term (h d hd N hN) (scaled_cutoff_error hq hd hN)
  · apply move_main_term (h d hd N hN)
    rw [abs_sub_comm]
    exact scaled_cutoff_error hq hd hN
end
end PolynomialGoldbach




namespace PolynomialGoldbach
open Polynomial
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg
variable {F : Type} [Field F] [Fintype F]


set_option maxRecDepth 4096 in
theorem card_monics (n : ℕ) : (monics F n).card = Fintype.card F^n := by
  classical
  unfold monics
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b he
    have hsum := add_left_cancel he
    funext i
    have hc := congrArg (fun p : Polynomial F => p.coeff i.val) hsum
    have hcoe (j : Fin n) : j.val = i.val ↔ j = i := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hcoe] using hc




set_option maxRecDepth 4096 in
theorem card_monic_residue (H c : Polynomial F) (n : ℕ) (hH : H.Monic)
    (hn : H.natDegree ≤ n) :
    ((monics F n).filter (fun f => H ∣ f-c)).card = Fintype.card F^(n-H.natDegree) := by
  classical
  let r := c %ₘ H
  have hr : r.degree < (n : WithBot ℕ) := (degree_modByMonic_lt c hH).trans_le (by
    rw [degree_eq_natDegree hH.ne_zero]; exact_mod_cast hn)
  have hrc : H ∣ r-c := dvd_modByMonic_sub c H
  have shift (f : Polynomial F) : H ∣ f-c ↔ H ∣ f-r := by
    constructor
    · intro h
      simpa using dvd_sub h hrc
    · intro h
      convert dvd_add h hrc using 1 <;> ring
  let phi := fun a : Polynomial F => H*a+r
  have hbij : (monics F n).filter (fun f => H ∣ f-c) =
      (monics F (n-H.natDegree)).image phi := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfA,hcong⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfmon,hfdeg⟩ := (mem_monics _ _).mp hfA
      obtain ⟨a,ha⟩ := (shift f).mp hcong
      have hfd : f.degree = (n : WithBot ℕ) := by rw [degree_eq_natDegree hfmon.ne_zero,hfdeg]
      have hlt : r.degree < f.degree := hfd ▸ hr
      have hmon : a.Monic := hH.of_mul_monic_left (ha ▸ hfmon.sub_of_left hlt)
      have hnat := natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)
      rw [ha,natDegree_mul hH.ne_zero hmon.ne_zero,hfdeg] at hnat
      exact Finset.mem_image.mpr ⟨a, (mem_monics _ _).mpr ⟨hmon,by omega⟩, by dsimp [phi]; rw [← ha]; abel⟩
    · intro hf
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨ham,had⟩ := (mem_monics _ _).mp ha
      have hm := hH.mul ham
      have hdegree : (H*a).natDegree = n := by rw [natDegree_mul hH.ne_zero ham.ne_zero,had]; omega
      have hlt : r.degree < (H*a).degree := by rwa [degree_eq_natDegree hm.ne_zero,hdegree]
      refine Finset.mem_filter.mpr ⟨(mem_monics _ _).mpr ⟨hm.add_of_left hlt, ?_⟩, (shift _).mpr ?_⟩
      · exact (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt)).trans hdegree
      · dsimp [phi]; simp
  rw [hbij, Finset.card_image_of_injective, card_monics]
  exact fun a b h => mul_right_injective₀ hH.ne_zero (add_right_cancel h)




set_option maxRecDepth 4096 in
theorem card_coprime_divisor_pair (A B N : Polynomial F) (n : ℕ)
    (hA : A.Monic) (hB : B.Monic) (hc : IsCoprime A B) (hn : A.natDegree+B.natDegree ≤ n) :
    ((monics F n).filter (fun f => A ∣ f ∧ B ∣ N-f)).card =
      Fintype.card F^(n-(A.natDegree+B.natDegree)) := by
  classical
  obtain ⟨u,v,huv⟩ := hc
  let c := A*u*N
  have hAc : A ∣ c := by dsimp [c]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hBc : B ∣ N-c := by
    refine ⟨v*N, ?_⟩
    dsimp [c]
    linear_combination -N * huv
  have hcrit (f : Polynomial F) : (A ∣ f ∧ B ∣ N-f) ↔ A*B ∣ f-c := by
    constructor
    · rintro ⟨h1,h2⟩
      apply (show IsCoprime A B from ⟨u,v,huv⟩).mul_dvd (dvd_sub h1 hAc)
      convert dvd_sub hBc h2 using 1 <;> ring
    · intro h
      have ha : A ∣ f-c := (dvd_mul_right _ _).trans h
      have hb : B ∣ f-c := (dvd_mul_left _ _).trans h
      constructor
      · simpa using dvd_add ha hAc
      · convert dvd_sub hBc hb using 1 <;> ring
  have hsets : (monics F n).filter (fun f => A ∣ f ∧ B ∣ N-f) =
      (monics F n).filter (fun f => A*B ∣ f-c) := by
    ext f; simp only [Finset.mem_filter,hcrit]
  have hab := natDegree_mul hA.ne_zero hB.ne_zero
  rw [hsets, card_monic_residue _ _ _ (hA.mul hB) (hab ▸ hn), hab]


end
end PolynomialGoldbach












namespace PolynomialGoldbach
open Polynomial
open scoped BigOperators
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


variable {F : Type} [Field F] [Fintype F]





omit [Fintype F] in
set_option maxRecDepth 4096 in
private theorem isCoprime_of_dvd {a b d1 d2 : Polynomial F} (hc : IsCoprime a b)
    (h1 : d1 ∣ a) (h2 : d2 ∣ b) : IsCoprime d1 d2 := by
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨u * k1, v * k2, by linear_combination huv⟩



set_option maxRecDepth 4096 in
def monicDivisors (g : Polynomial F) : Finset (Polynomial F) :=
  ((Finset.range (g.natDegree + 1)).biUnion (monics F)).filter (· ∣ g)


set_option maxRecDepth 4096 in
theorem mem_monicDivisors {g d : Polynomial F} (hg : g ≠ 0) :
    d ∈ monicDivisors g ↔ d.Monic ∧ d ∣ g := by
  unfold monicDivisors
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp h
    exact ⟨((mem_monics _ _).mp hn).1, hd⟩
  · rintro ⟨hm, hd⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨d.natDegree, ?_, (mem_monics _ _).mpr ⟨hm, rfl⟩⟩, hd⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hd hg))


set_option maxRecDepth 4096 in
theorem one_mem_monicDivisors {g : Polynomial F} (hg : g ≠ 0) :
    (1 : Polynomial F) ∈ monicDivisors g :=
  (mem_monicDivisors hg).mpr ⟨monic_one, one_dvd g⟩


set_option maxRecDepth 4096 in
theorem self_mem_monicDivisors {g : Polynomial F} (hg : g.Monic) :
    g ∈ monicDivisors g :=
  (mem_monicDivisors hg.ne_zero).mpr ⟨hg, dvd_rfl⟩


set_option maxRecDepth 4096 in
theorem monicDivisors_one : monicDivisors (1 : Polynomial F) = {1} := by
  ext d
  rw [mem_monicDivisors one_ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have h0 : d.natDegree ≤ 0 := by simpa using natDegree_le_of_dvd hd one_ne_zero
    exact eq_one_of_monic_natDegree_zero hm (Nat.eq_zero_of_le_zero h0)
  · rintro rfl
    exact ⟨monic_one, dvd_rfl⟩


omit [Fintype F] in

set_option maxRecDepth 4096 in
theorem monic_divByMonic_of_dvd {g d : Polynomial F} (hg : g.Monic) (hd : d.Monic) (h : d ∣ g) :
    (g /ₘ d).Monic ∧ d * (g /ₘ d) = g ∧ (g /ₘ d).natDegree + d.natDegree = g.natDegree := by
  have hmul : d * (g /ₘ d) = g := by
    have hmod : g %ₘ d = 0 := (modByMonic_eq_zero_iff_dvd hd).mpr h
    have hdiv := modByMonic_add_div g d
    rw [hmod, zero_add] at hdiv
    exact hdiv
  have hq : (g /ₘ d).Monic := hd.of_mul_monic_left (hmul.symm ▸ hg)
  have hdeg : (g /ₘ d).natDegree + d.natDegree = g.natDegree := by
    have := congrArg natDegree hmul
    rw [natDegree_mul hd.ne_zero hq.ne_zero] at this
    omega
  exact ⟨hq, hmul, hdeg⟩



set_option maxRecDepth 4096 in
def polyMu (g : Polynomial F) : ℝ :=
  if g.Monic ∧ Squarefree g then (-1 : ℝ) ^ (primeDivisors g).card else 0


set_option maxRecDepth 4096 in
theorem polyMu_one : polyMu (1 : Polynomial F) = 1 := by
  have hpd : primeDivisors (1 : Polynomial F) = ∅ := by
    ext p
    simp only [mem_primeDivisors one_ne_zero, Finset.notMem_empty, iff_false, not_and]
    intro _ hi hd
    exact hi.not_isUnit (isUnit_of_dvd_one hd)
  simp [polyMu, monic_one, hpd]


set_option maxRecDepth 4096 in
theorem abs_polyMu_le_one (g : Polynomial F) : |polyMu g| ≤ 1 := by
  unfold polyMu
  split_ifs
  · simp
  · simp


set_option maxRecDepth 4096 in
theorem polyMu_eq_zero_of_not_squarefree {g : Polynomial F} (h : ¬Squarefree g) :
    polyMu g = 0 := by
  unfold polyMu
  simp [h]


set_option maxRecDepth 4096 in
theorem primeDivisors_mul_of_coprime {a b : Polynomial F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : IsCoprime a b) :
    primeDivisors (a * b) = primeDivisors a ∪ primeDivisors b ∧
      Disjoint (primeDivisors a) (primeDivisors b) := by
  constructor
  · ext p
    simp only [mem_primeDivisors (mul_ne_zero ha hb), Finset.mem_union,
      mem_primeDivisors ha, mem_primeDivisors hb]
    constructor
    · rintro ⟨hm, hi, hd⟩
      rcases hi.prime.dvd_or_dvd hd with h1 | h2
      · exact Or.inl ⟨hm, hi, h1⟩
      · exact Or.inr ⟨hm, hi, h2⟩
    · rintro (⟨hm, hi, hd⟩ | ⟨hm, hi, hd⟩)
      · exact ⟨hm, hi, dvd_mul_of_dvd_left hd b⟩
      · exact ⟨hm, hi, dvd_mul_of_dvd_right hd a⟩
  · rw [Finset.disjoint_left]
    intro p hpa hpb
    have h1 := (mem_primeDivisors ha).mp hpa
    have h2 := (mem_primeDivisors hb).mp hpb
    exact h1.2.1.not_isUnit (hc.isUnit_of_dvd' h1.2.2 h2.2.2)


set_option maxRecDepth 4096 in
theorem polyMu_mul_of_isCoprime {a b : Polynomial F} (ha : a.Monic) (hb : b.Monic)
    (hc : IsCoprime a b) :
    polyMu (a * b) = polyMu a * polyMu b := by
  unfold polyMu
  have hsq : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b :=
    squarefree_mul_iff.trans (and_iff_right hc.isRelPrime)
  have hmon : (a * b).Monic := ha.mul hb
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · have hsab : Squarefree (a * b) := hsq.mpr ⟨hsa, hsb⟩
      obtain ⟨hu, hd⟩ := primeDivisors_mul_of_coprime ha.ne_zero hb.ne_zero hc
      simp only [hmon, ha, hb, hsa, hsb, hsab, and_self, ↓reduceIte, hu,
        Finset.card_union_of_disjoint hd, pow_add]
    · have hsab : ¬Squarefree (a * b) := fun h => hsb (hsq.mp h).2
      simp [hsb, hsab]
  · have hsab : ¬Squarefree (a * b) := fun h => hsa (hsq.mp h).1
    simp [hsa, hsab]


omit [Fintype F] in

set_option maxRecDepth 4096 in
theorem mem_of_dvd_prod_irreducible {s : Finset (Polynomial F)}
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p) {q : Polynomial F}
    (hqm : q.Monic) (hqi : Irreducible q) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact (hqi.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hqi.prime.dvd_or_dvd hd with hqa | hqs
    · have ha' := hs a (Finset.mem_insert_self a s)
      have heq : q = a := eq_of_monic_of_associated hqm ha'.1 (hqi.associated_of_dvd ha'.2 hqa)
      exact heq ▸ Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)) hqs)


set_option maxRecDepth 4096 in
theorem primeDivisors_prod_irreducible {s : Finset (Polynomial F)}
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p) :
    primeDivisors (∏ p ∈ s, p) = s := by
  have hmon : (∏ p ∈ s, p).Monic := monic_prod_of_monic s _ (fun p hp => (hs p hp).1)
  ext q
  rw [mem_primeDivisors hmon.ne_zero]
  constructor
  · rintro ⟨hqm, hqi, hd⟩
    exact mem_of_dvd_prod_irreducible hs hqm hqi hd
  · intro hq
    exact ⟨(hs q hq).1, (hs q hq).2, Finset.dvd_prod_of_mem _ hq⟩


omit [Fintype F] in
set_option maxRecDepth 4096 in
theorem squarefree_prod_irreducible {s : Finset (Polynomial F)}
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Monic ∧ Irreducible p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : IsCoprime a (∏ p ∈ s, p) := by
      apply ha'.2.coprime_iff_not_dvd.mpr
      intro hd
      exact ha (mem_of_dvd_prod_irreducible hs' ha'.1 ha'.2 hd)
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, ha'.2.squarefree, ih hs'⟩



set_option maxRecDepth 4096 in
theorem eq_prod_primeDivisors_of_squarefree {g : Polynomial F} (hg : g.Monic)
    (hsq : Squarefree g) : g = ∏ p ∈ primeDivisors g, p := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases h0 : g.natDegree = 0
    · have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg h0
      subst hg1
      have hpd : primeDivisors (1 : Polynomial F) = ∅ := by
        ext p
        simp only [mem_primeDivisors one_ne_zero, Finset.notMem_empty, iff_false, not_and]
        intro _ hi hd
        exact hi.not_isUnit (isUnit_of_dvd_one hd)
      simp [hpd]
    · have hnotu : ¬IsUnit g := by
        intro hu
        exact h0 (natDegree_eq_zero_of_isUnit hu)
      obtain ⟨p0, hp0i, hp0d⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hg.ne_zero
      let p := normalize p0
      have hpm : p.Monic := monic_normalize hp0i.ne_zero
      have hpi : Irreducible p := (associated_normalize p0).irreducible hp0i
      have hpd : p ∣ g := (associated_normalize p0).dvd_iff_dvd_left.mp hp0d
      obtain ⟨h, hh⟩ := hpd
      have hhm : h.Monic := hpm.of_mul_monic_left (hh ▸ hg)
      have hcop : IsCoprime p h := by
        apply hpi.coprime_iff_not_dvd.mpr
        intro hph
        obtain ⟨r, hr⟩ := hph
        have hsq' : p * p ∣ g := ⟨r, by rw [hh, hr]; ring⟩
        exact hpi.not_isUnit (hsq p hsq')
      have hhsq : Squarefree h := (squarefree_mul_iff.mp (hh ▸ hsq)).2.2
      have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hdeg : h.natDegree < n := by
        have := congrArg natDegree hh
        rw [natDegree_mul hpm.ne_zero hhm.ne_zero, hn] at this
        omega
      have hheq : h = ∏ r ∈ primeDivisors h, r := ih h.natDegree hdeg hhm hhsq rfl
      have hpnot : p ∉ primeDivisors h := by
        intro hmem
        exact hpi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl ((mem_primeDivisors hhm.ne_zero).mp hmem).2.2)
      have hpunion : primeDivisors g = insert p (primeDivisors h) := by
        rw [hh]
        obtain ⟨hu, _⟩ := primeDivisors_mul_of_coprime hpm.ne_zero hhm.ne_zero hcop
        rw [hu]
        have hpp : primeDivisors p = {p} := by
          ext r
          rw [mem_primeDivisors hpm.ne_zero, Finset.mem_singleton]
          constructor
          · rintro ⟨hrm, hri, hrd⟩
            exact eq_of_monic_of_associated hrm hpm (hri.associated_of_dvd hpi hrd)
          · rintro rfl
            exact ⟨hpm, hpi, dvd_rfl⟩
        rw [hpp, Finset.singleton_union]
      rw [hpunion, Finset.prod_insert hpnot, ← hheq, ← hh]



set_option maxRecDepth 4096 in
theorem sum_monicDivisors_polyMu {g : Polynomial F} (hg : g.Monic) :
    ∑ C ∈ monicDivisors g, polyMu C = if g = 1 then 1 else 0 := by
  let S := (primeDivisors g).powerset
  have hbij : (monicDivisors g).filter Squarefree = S.image (fun s => ∏ p ∈ s, p) := by
    ext C
    simp only [Finset.mem_filter, mem_monicDivisors hg.ne_zero, Finset.mem_image, S,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hCm, hCd⟩, hCsq⟩
      refine ⟨primeDivisors C, ?_, (eq_prod_primeDivisors_of_squarefree hCm hCsq).symm⟩
      intro p hp
      have hp' := (mem_primeDivisors hCm.ne_zero).mp hp
      exact (mem_primeDivisors hg.ne_zero).mpr ⟨hp'.1, hp'.2.1, hp'.2.2.trans hCd⟩
    · rintro ⟨s, hs, rfl⟩
      have hsp : ∀ p ∈ s, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (mem_primeDivisors hg.ne_zero).mp (hs hp); ⟨h.1, h.2.1⟩
      have hmon : (∏ p ∈ s, p).Monic := monic_prod_of_monic s _ (fun p hp => (hsp p hp).1)
      have hdvd : (∏ p ∈ s, p) ∣ g := by
        apply Finset.prod_dvd_of_coprime
        · intro p hp r hr hne
          apply (hsp p hp).2.coprime_iff_not_dvd.mpr
          intro hpr
          exact hne (eq_of_monic_of_associated (hsp p hp).1 (hsp r hr).1
            ((hsp p hp).2.associated_of_dvd (hsp r hr).2 hpr))
        · intro p hp
          exact ((mem_primeDivisors hg.ne_zero).mp (hs hp)).2.2
      exact ⟨⟨hmon, hdvd⟩, squarefree_prod_irreducible hsp⟩
  have hsum1 : ∑ C ∈ monicDivisors g, polyMu C =
      ∑ C ∈ (monicDivisors g).filter Squarefree, polyMu C := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hCnot
    have hnsq : ¬Squarefree C := fun h => hCnot (Finset.mem_filter.mpr ⟨hC, h⟩)
    exact polyMu_eq_zero_of_not_squarefree hnsq
  rw [hsum1, hbij, Finset.sum_image]
  · have hterm : ∀ s ∈ S, polyMu (∏ p ∈ s, p) = (-1 : ℝ) ^ s.card := by
      intro s hs
      have hsp : ∀ p ∈ s, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (mem_primeDivisors hg.ne_zero).mp (Finset.mem_powerset.mp hs hp); ⟨h.1, h.2.1⟩
      have hmon : (∏ p ∈ s, p).Monic := monic_prod_of_monic s _ (fun p hp => (hsp p hp).1)
      have hsq : Squarefree (∏ p ∈ s, p) := squarefree_prod_irreducible hsp
      simp only [polyMu, hmon, hsq, and_self, ↓reduceIte, primeDivisors_prod_irreducible hsp]
    rw [Finset.sum_congr rfl hterm]
    by_cases hg1 : g = 1
    · subst hg1
      have hpd : primeDivisors (1 : Polynomial F) = ∅ := by
        ext p
        simp only [mem_primeDivisors one_ne_zero, Finset.notMem_empty, iff_false, not_and]
        intro _ hi hd
        exact hi.not_isUnit (isUnit_of_dvd_one hd)
      simp [S, hpd]
    · have hne : (primeDivisors g).Nonempty := by
        have hnotu : ¬IsUnit g := by
          intro hu
          exact hg1 (eq_one_of_monic_natDegree_zero hg (natDegree_eq_zero_of_isUnit hu))
        obtain ⟨p0, hp0i, hp0d⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hg.ne_zero
        refine ⟨normalize p0, (mem_primeDivisors hg.ne_zero).mpr
          ⟨monic_normalize hp0i.ne_zero, (associated_normalize p0).irreducible hp0i,
            (associated_normalize p0).dvd_iff_dvd_left.mp hp0d⟩⟩
      rw [ite_eq_right hg1]
      have hzero : ∑ s ∈ S, (-1 : ℝ) ^ s.card = ((-1 : ℝ) + 1) ^ (primeDivisors g).card := by
        dsimp [S]
        rw [add_pow]
        simp only [one_pow, mul_one]
        rw [Finset.sum_powerset_apply_card (fun k => (-1 : ℝ) ^ k)]
        simp [mul_comm]
      rw [hzero]
      have hpos : (primeDivisors g).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
      simp [hpos]
  · intro s1 hs1 s2 hs2 heq
    dsimp only at heq
    have h1 : ∀ p ∈ s1, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (mem_primeDivisors hg.ne_zero).mp (Finset.mem_powerset.mp hs1 hp); ⟨h.1, h.2.1⟩
    have h2 : ∀ p ∈ s2, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (mem_primeDivisors hg.ne_zero).mp (Finset.mem_powerset.mp hs2 hp); ⟨h.1, h.2.1⟩
    rw [← primeDivisors_prod_irreducible h1, heq, primeDivisors_prod_irreducible h2]


omit [Fintype F] in

set_option maxRecDepth 4096 in
private theorem split_prime_power {g p : Polynomial F} (hg : g.Monic) (hp : p.Monic)
    (hpi : Irreducible p) (hpd : p ∣ g) :
    ∃ (k : ℕ) (h : Polynomial F), 0 < k ∧ h.Monic ∧ ¬ p ∣ h ∧ g = p ^ k * h := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    obtain ⟨g1, hg1⟩ := hpd
    have hg1m : g1.Monic := hp.of_mul_monic_left (hg1 ▸ hg)
    by_cases h1 : p ∣ g1
    · have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hdeg : g1.natDegree < n := by
        have := congrArg natDegree hg1
        rw [natDegree_mul hp.ne_zero hg1m.ne_zero, hn] at this
        omega
      obtain ⟨k, h, hk, hhm, hnd, hheq⟩ := ih g1.natDegree hdeg hg1m h1 rfl
      exact ⟨k + 1, h, Nat.succ_pos k, hhm, hnd, by rw [hg1, hheq, pow_succ']; ring⟩
    · exact ⟨1, g1, Nat.one_pos, hg1m, h1, by simpa [pow_one] using hg1⟩




set_option maxRecDepth 4096 in
theorem sum_monicDivisors_mul_of_coprime {a b : Polynomial F} (ha : a.Monic) (hb : b.Monic)
    (hc : IsCoprime a b) (f : Polynomial F → ℝ) :
    ∑ d ∈ monicDivisors (a * b), f d =
      ∑ d1 ∈ monicDivisors a, ∑ d2 ∈ monicDivisors b, f (d1 * d2) := by
  rw [← Finset.sum_product']
  let S := monicDivisors a ×ˢ monicDivisors b
  have hbij : monicDivisors (a * b) = S.image (fun x => x.1 * x.2) := by
    ext d
    simp only [mem_monicDivisors (mul_ne_zero ha.ne_zero hb.ne_zero), Finset.mem_image,
      Finset.mem_product, S, mem_monicDivisors ha.ne_zero, mem_monicDivisors hb.ne_zero]
    constructor
    · rintro ⟨hdm, hdd⟩
      obtain ⟨d1', d2', hd1'a, hd2'b, hd_eq⟩ := exists_dvd_and_dvd_of_dvd_mul hdd
      have hd1'ne : d1' ≠ 0 := fun h0 => ha.ne_zero (zero_dvd_iff.mp (h0 ▸ hd1'a))
      have hd2'ne : d2' ≠ 0 := fun h0 => hb.ne_zero (zero_dvd_iff.mp (h0 ▸ hd2'b))
      let d1 := C (d1'.leadingCoeff)⁻¹ * d1'
      let d2 := C (d2'.leadingCoeff)⁻¹ * d2'
      have hd1m : d1.Monic := by
        dsimp [d1]; rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd1'ne)]
      have hd2m : d2.Monic := by
        dsimp [d2]; rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd2'ne)]
      have hd1a : d1 ∣ a := by
        obtain ⟨k, hk⟩ := hd1'a
        exact ⟨C d1'.leadingCoeff * k, by
          dsimp [d1]
          rw [← mul_assoc, mul_comm (C (d1'.leadingCoeff)⁻¹ * d1'), ← mul_assoc,
            mul_comm (C d1'.leadingCoeff), mul_assoc, ← C_mul,
            inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd1'ne), C_1, one_mul, hk]⟩
      have hd2b : d2 ∣ b := by
        obtain ⟨k, hk⟩ := hd2'b
        exact ⟨C d2'.leadingCoeff * k, by
          dsimp [d2]
          rw [← mul_assoc, mul_comm (C (d2'.leadingCoeff)⁻¹ * d2'), ← mul_assoc,
            mul_comm (C d2'.leadingCoeff), mul_assoc, ← C_mul,
            inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd2'ne), C_1, one_mul, hk]⟩
      have hlc : d1'.leadingCoeff * d2'.leadingCoeff = 1 := by
        have := congrArg leadingCoeff hd_eq
        rw [hdm.leadingCoeff, leadingCoeff_mul] at this
        exact this.symm
      have heq : d1 * d2 = d := by
        dsimp [d1, d2]
        calc C d1'.leadingCoeff⁻¹ * d1' * (C d2'.leadingCoeff⁻¹ * d2')
            = C (d1'.leadingCoeff⁻¹ * d2'.leadingCoeff⁻¹) * (d1' * d2') := by rw [C_mul]; ring
          _ = C (d1'.leadingCoeff * d2'.leadingCoeff)⁻¹ * d := by rw [← hd_eq, mul_inv]
          _ = d := by rw [hlc, inv_one, C_1, one_mul]
      exact ⟨(d1, d2), ⟨⟨hd1m, hd1a⟩, ⟨hd2m, hd2b⟩⟩, heq⟩
    · rintro ⟨⟨d1, d2⟩, ⟨⟨hd1m, hd1a⟩, ⟨hd2m, hd2b⟩⟩, rfl⟩
      exact ⟨hd1m.mul hd2m, mul_dvd_mul hd1a hd2b⟩
  rw [hbij, Finset.sum_image]
  rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
  dsimp only at heq
  simp only [S, Finset.mem_coe, Finset.mem_product, mem_monicDivisors ha.ne_zero, mem_monicDivisors hb.ne_zero] at h1 h2
  have ha12 : a1 ∣ a2 := (isCoprime_of_dvd hc h1.1.2 h2.2.2).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 b1)
  have ha21 : a2 ∣ a1 := (isCoprime_of_dvd hc h2.1.2 h1.2.2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a2 b2)
  have haeq : a1 = a2 := eq_of_monic_of_associated h1.1.1 h2.1.1 (associated_of_dvd_dvd ha12 ha21)
  have hbeq : b1 = b2 := mul_left_cancel₀ h1.1.1.ne_zero (haeq ▸ heq)
  exact Prod.ext haeq hbeq


omit [Fintype F] in
set_option maxRecDepth 4096 in
theorem weight_one : weight (1 : Polynomial F) = 0 := by
  unfold weight
  have h : ¬∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ (1 : Polynomial F) = p ^ k := by
    rintro ⟨p, k, _, hi, hk, he⟩
    have hd : p ∣ 1 := (dvd_pow_self p hk.ne').trans he.symm.dvd
    exact hi.not_isUnit (isUnit_of_dvd_one hd)
  exact dite_eq_right h


omit [Fintype F] in
set_option maxRecDepth 4096 in
theorem weight_mul_eq_zero_of_coprime {a b : Polynomial F} (ha : a.Monic) (hb : b.Monic)
    (hc : IsCoprime a b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : weight (a * b) = 0 := by
  unfold weight
  have h : ¬∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ a * b = p ^ k := by
    rintro ⟨p, k, _, hi, _, he⟩
    have hnotua : ¬IsUnit a := fun hu => ha1 (eq_one_of_monic_natDegree_zero ha (natDegree_eq_zero_of_isUnit hu))
    have hnotub : ¬IsUnit b := fun hu => hb1 (eq_one_of_monic_natDegree_zero hb (natDegree_eq_zero_of_isUnit hu))
    obtain ⟨pa, hpai, hpad⟩ := WfDvdMonoid.exists_irreducible_factor hnotua ha.ne_zero
    obtain ⟨pb, hpbi, hpbd⟩ := WfDvdMonoid.exists_irreducible_factor hnotub hb.ne_zero
    have hpa_p : pa ∣ p := hpai.prime.dvd_of_dvd_pow (hpad.trans (he ▸ dvd_mul_right a b))
    have hpb_p : pb ∣ p := hpbi.prime.dvd_of_dvd_pow (hpbd.trans (he ▸ dvd_mul_left b a))
    have hp_a : p ∣ a := (hpai.associated_of_dvd hi hpa_p).symm.dvd.trans hpad
    have hp_b : p ∣ b := (hpbi.associated_of_dvd hi hpb_p).symm.dvd.trans hpbd
    exact hi.not_isUnit (hc.isUnit_of_dvd' hp_a hp_b)
  exact dite_eq_right h



set_option maxRecDepth 4096 in
theorem monicDivisors_prime_pow {p : Polynomial F} (hp : p.Monic) (hpi : Irreducible p) (k : ℕ) :
    monicDivisors (p ^ k) = (Finset.range (k + 1)).image (fun j => p ^ j) := by
  ext d
  rw [mem_monicDivisors (pow_ne_zero k hp.ne_zero), Finset.mem_image]
  constructor
  · rintro ⟨hdm, hdvd⟩
    obtain ⟨j, hjle, hassoc⟩ := (dvd_prime_pow hpi.prime k).mp hdvd
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
    exact eq_of_monic_of_associated (hp.pow j) hdm hassoc.symm
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hp.pow j, pow_dvd_pow p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩



set_option maxRecDepth 4096 in
theorem sum_monicDivisors_weight {g : Polynomial F} (hg : g.Monic) :
    ∑ D ∈ monicDivisors g, weight D = (g.natDegree : ℝ) := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases h0 : g.natDegree = 0
    · have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg h0
      subst hg1
      simp [← hn, monicDivisors_one, weight_one]
    · have hnotu : ¬IsUnit g := fun hu => h0 (natDegree_eq_zero_of_isUnit hu)
      obtain ⟨p0, hp0i, hp0d⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hg.ne_zero
      let p := normalize p0
      have hpm : p.Monic := monic_normalize hp0i.ne_zero
      have hpi : Irreducible p := (associated_normalize p0).irreducible hp0i
      have hpd : p ∣ g := (associated_normalize p0).dvd_iff_dvd_left.mp hp0d
      obtain ⟨k, h, hk, hhm, hnd, hheq⟩ := split_prime_power hg hpm hpi hpd
      have hcop : IsCoprime (p ^ k) h := (hpi.coprime_iff_not_dvd.mpr hnd).pow_left
      have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hdeg_split : g.natDegree = k * p.natDegree + h.natDegree := by
        rw [hheq, natDegree_mul (pow_ne_zero k hpm.ne_zero) hhm.ne_zero, natDegree_pow]
      have hkp : 0 < k * p.natDegree := Nat.mul_pos hk hpos
      have hdeg_lt : h.natDegree < n := by omega
      rw [hheq, sum_monicDivisors_mul_of_coprime (hpm.pow k) hhm hcop]
      have hinner (d1 : Polynomial F) (hd1 : d1 ∈ monicDivisors (p ^ k)) :
          ∑ d2 ∈ monicDivisors h, weight (d1 * d2) =
            if d1 = 1 then ∑ d2 ∈ monicDivisors h, weight d2 else weight d1 := by
        split_ifs with h1
        · subst h1; simp
        · rw [Finset.sum_eq_single (1 : Polynomial F)]
          · simp
          · intro d2 hd2 hd21
            have hd1' := (mem_monicDivisors (pow_ne_zero k hpm.ne_zero)).mp hd1
            have hd2' := (mem_monicDivisors hhm.ne_zero).mp hd2
            exact weight_mul_eq_zero_of_coprime hd1'.1 hd2'.1
              (isCoprime_of_dvd hcop hd1'.2 hd2'.2) h1 hd21
          · intro hnot; exact (hnot (one_mem_monicDivisors hhm.ne_zero)).elim
      rw [Finset.sum_congr rfl hinner]
      have h1mem : (1 : Polynomial F) ∈ monicDivisors (p ^ k) :=
        one_mem_monicDivisors (pow_ne_zero k hpm.ne_zero)
      rw [← Finset.add_sum_erase _ _ h1mem, ite_eq_left rfl]
      have hrest : ∑ d1 ∈ (monicDivisors (p ^ k)).erase 1,
          (if d1 = 1 then ∑ d2 ∈ monicDivisors h, weight d2 else weight d1) =
          ∑ d1 ∈ (monicDivisors (p ^ k)).erase 1, weight d1 := by
        apply Finset.sum_congr rfl
        intro d1 hd1
        rw [ite_eq_right (Finset.ne_of_mem_erase hd1)]
      rw [hrest, ih h.natDegree hdeg_lt hhm rfl]
      have hpk_sum : ∑ d1 ∈ (monicDivisors (p ^ k)).erase 1, weight d1 = (k : ℝ) * (p.natDegree : ℝ) := by
        have hadd := Finset.add_sum_erase (monicDivisors (p ^ k)) weight h1mem
        rw [weight_one, zero_add] at hadd
        rw [hadd, monicDivisors_prime_pow hpm hpi k, Finset.sum_image]
        · rw [Finset.sum_range_succ']
          simp only [pow_zero, weight_one, add_zero]
          have hterm : ∀ j ∈ Finset.range k, weight (p ^ (j + 1)) = (p.natDegree : ℝ) := by
            intro j _
            exact chosen_prime_power_weight p hpm hpi (Nat.succ_pos j)
          rw [Finset.sum_congr rfl hterm]
          simp
        · intro i _ j _ heq
          have := congrArg natDegree heq
          rw [natDegree_pow, natDegree_pow] at this
          exact Nat.eq_of_mul_eq_mul_right hpos this
      rw [hpk_sum, ← hn, hdeg_split]
      push_cast
      ring




set_option maxRecDepth 4096 in
theorem weight_eq_neg_sum_polyMu_mul_natDegree {g : Polynomial F} (hg : g.Monic)
    (hdeg : 0 < g.natDegree) :
    weight g = - ∑ C ∈ monicDivisors g, polyMu C * (C.natDegree : ℝ) := by
  have hg1 : g ≠ 1 := by
    rintro rfl; simp at hdeg
  have h1 : ∑ C ∈ monicDivisors g, polyMu C * ((g /ₘ C).natDegree : ℝ) = weight g := by
    have hstep1 : ∀ C ∈ monicDivisors g,
        polyMu C * ((g /ₘ C).natDegree : ℝ) =
          ∑ D ∈ monicDivisors (g /ₘ C), polyMu C * weight D := by
      intro C hC
      have hCm := ((mem_monicDivisors hg.ne_zero).mp hC).1
      have hCd := ((mem_monicDivisors hg.ne_zero).mp hC).2
      have hqm := (monic_divByMonic_of_dvd hg hCm hCd).1
      rw [← Finset.mul_sum, sum_monicDivisors_weight hqm]
    rw [Finset.sum_congr rfl hstep1]
    have hswap : (∑ C ∈ monicDivisors g, ∑ D ∈ monicDivisors (g /ₘ C), polyMu C * weight D) =
        ∑ D ∈ monicDivisors g, weight D * ∑ C ∈ monicDivisors (g /ₘ D), polyMu C := by
      have hpair1 : (∑ C ∈ monicDivisors g, ∑ D ∈ monicDivisors (g /ₘ C), polyMu C * weight D) =
          ∑ x ∈ (monicDivisors g ×ˢ monicDivisors g).filter (fun x => x.1 * x.2 ∣ g),
            polyMu x.1 * weight x.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro C hC
        have hC' := (mem_monicDivisors hg.ne_zero).mp hC
        have hqm := (monic_divByMonic_of_dvd hg hC'.1 hC'.2).1
        have hmul := (monic_divByMonic_of_dvd hg hC'.1 hC'.2).2.1
        have hq_dvd : g /ₘ C ∣ g := ⟨C, by rw [mul_comm, hmul]⟩
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext D
        simp only [mem_monicDivisors hqm.ne_zero, Finset.mem_filter, mem_monicDivisors hg.ne_zero]
        constructor
        · rintro ⟨hDm, hDd⟩
          exact ⟨⟨hDm, hDd.trans hq_dvd⟩, hmul ▸ mul_dvd_mul_left C hDd⟩
        · rintro ⟨⟨hDm, _⟩, hCD⟩
          refine ⟨hDm, ?_⟩
          obtain ⟨w, hw⟩ := hCD
          refine ⟨w, mul_left_cancel₀ hC'.1.ne_zero ?_⟩
          rw [hmul, hw, mul_assoc]
      have hpair2 : (∑ D ∈ monicDivisors g, weight D * ∑ C ∈ monicDivisors (g /ₘ D), polyMu C) =
          ∑ x ∈ (monicDivisors g ×ˢ monicDivisors g).filter (fun x => x.1 * x.2 ∣ g),
            polyMu x.1 * weight x.2 := by
        have hinner : ∀ D ∈ monicDivisors g,
            weight D * ∑ C ∈ monicDivisors (g /ₘ D), polyMu C =
              ∑ C ∈ monicDivisors (g /ₘ D), polyMu C * weight D := by
          intro D _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro C _; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro D hD
        have hD' := (mem_monicDivisors hg.ne_zero).mp hD
        have hqm := (monic_divByMonic_of_dvd hg hD'.1 hD'.2).1
        have hmul := (monic_divByMonic_of_dvd hg hD'.1 hD'.2).2.1
        have hq_dvd : g /ₘ D ∣ g := ⟨D, by rw [mul_comm, hmul]⟩
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext C
        simp only [mem_monicDivisors hqm.ne_zero, Finset.mem_filter, mem_monicDivisors hg.ne_zero]
        constructor
        · rintro ⟨hCm, hCd⟩
          exact ⟨⟨hCm, hCd.trans hq_dvd⟩, by rw [mul_comm]; exact hmul ▸ mul_dvd_mul_left D hCd⟩
        · rintro ⟨⟨hCm, _⟩, hCD⟩
          refine ⟨hCm, ?_⟩
          obtain ⟨w, hw⟩ := hCD
          refine ⟨w, mul_left_cancel₀ hD'.1.ne_zero ?_⟩
          rw [hmul, hw]; ring
      rw [hpair1, hpair2]
    rw [hswap]
    rw [Finset.sum_eq_single g]
    · have hgdiv : g /ₘ g = 1 := by
        have h := (monic_divByMonic_of_dvd hg hg dvd_rfl).2.1
        exact mul_left_cancel₀ hg.ne_zero (by rw [h, mul_one])
      rw [hgdiv, sum_monicDivisors_polyMu monic_one, ite_eq_left rfl, mul_one]
    · intro D hD hDg
      have hD' := (mem_monicDivisors hg.ne_zero).mp hD
      have hqm := (monic_divByMonic_of_dvd hg hD'.1 hD'.2).1
      have hmul := (monic_divByMonic_of_dvd hg hD'.1 hD'.2).2.1
      have hqne1 : g /ₘ D ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hmul
        exact hDg hmul
      rw [sum_monicDivisors_polyMu hqm, ite_eq_right hqne1, mul_zero]
    · intro hnot
      exact (hnot (self_mem_monicDivisors hg)).elim
  have h2 : ∑ C ∈ monicDivisors g, polyMu C * ((g /ₘ C).natDegree : ℝ) =
      (g.natDegree : ℝ) * ∑ C ∈ monicDivisors g, polyMu C -
        ∑ C ∈ monicDivisors g, polyMu C * (C.natDegree : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have hC' := (mem_monicDivisors hg.ne_zero).mp hC
    have hdegC := (monic_divByMonic_of_dvd hg hC'.1 hC'.2).2.2
    have hcast : ((g /ₘ C).natDegree : ℝ) = (g.natDegree : ℝ) - (C.natDegree : ℝ) := by
      have : ((g /ₘ C).natDegree : ℝ) + (C.natDegree : ℝ) = (g.natDegree : ℝ) := by exact_mod_cast hdegC
      linarith
    rw [hcast]
    ring
  rw [← h1, h2, sum_monicDivisors_polyMu hg, ite_eq_right hg1]
  ring




set_option maxRecDepth 4096 in
theorem weight_divisor_switch {g : Polynomial F} {n : ℕ} (hg : g.Monic) (hn : g.natDegree = n)
    (hpos : 0 < n) :
    weight g =
      - (∑ Q ∈ (monicDivisors g).filter (fun Q => Q.natDegree ≤ n / 2),
          polyMu Q * (Q.natDegree : ℝ))
      - (∑ Q ∈ (monicDivisors g).filter (fun Q => Q.natDegree ≤ (n - 1) / 2),
          polyMu (g /ₘ Q) * ((n - Q.natDegree : ℕ) : ℝ)) := by
  rw [weight_eq_neg_sum_polyMu_mul_natDegree hg (hn ▸ hpos)]
  rw [← Finset.sum_filter_add_sum_filter_not (monicDivisors g) (fun Q => Q.natDegree ≤ n / 2)]
  have hbij : ∑ C ∈ (monicDivisors g).filter (fun Q => ¬ Q.natDegree ≤ n / 2),
      polyMu C * (C.natDegree : ℝ) =
      ∑ Q ∈ (monicDivisors g).filter (fun Q => Q.natDegree ≤ (n - 1) / 2),
        polyMu (g /ₘ Q) * ((n - Q.natDegree : ℕ) : ℝ) := by
    apply Finset.sum_bij (fun C _ => g /ₘ C)
    · intro C hC
      obtain ⟨hCm, hCgt⟩ := Finset.mem_filter.mp hC
      have hC' := (mem_monicDivisors hg.ne_zero).mp hCm
      have hinfo := monic_divByMonic_of_dvd hg hC'.1 hC'.2
      have hqdvd : g /ₘ C ∣ g := ⟨C, by rw [mul_comm, hinfo.2.1]⟩
      refine Finset.mem_filter.mpr ⟨(mem_monicDivisors hg.ne_zero).mpr ⟨hinfo.1, hqdvd⟩, ?_⟩
      omega
    · intro C1 hC1 C2 hC2 heq
      have h1 := (mem_monicDivisors hg.ne_zero).mp (Finset.mem_filter.mp hC1).1
      have h2 := (mem_monicDivisors hg.ne_zero).mp (Finset.mem_filter.mp hC2).1
      have hm1 := (monic_divByMonic_of_dvd hg h1.1 h1.2).2.1
      have hm2 := (monic_divByMonic_of_dvd hg h2.1 h2.2).2.1
      have hq1ne := (monic_divByMonic_of_dvd hg h1.1 h1.2).1.ne_zero
      rw [heq] at hm1
      exact mul_right_cancel₀ (heq ▸ hq1ne) (hm1.trans hm2.symm)
    · intro Q hQ
      obtain ⟨hQm, hQle⟩ := Finset.mem_filter.mp hQ
      have hQ' := (mem_monicDivisors hg.ne_zero).mp hQm
      have hinfo := monic_divByMonic_of_dvd hg hQ'.1 hQ'.2
      have hqdvd : g /ₘ Q ∣ g := ⟨Q, by rw [mul_comm, hinfo.2.1]⟩
      refine ⟨g /ₘ Q, Finset.mem_filter.mpr ⟨(mem_monicDivisors hg.ne_zero).mpr
        ⟨hinfo.1, hqdvd⟩, ?_⟩, ?_⟩
      · omega
      · have hinfo2 := monic_divByMonic_of_dvd hg hinfo.1 hqdvd
        have hm1 : (g /ₘ Q) * Q = g := by rw [mul_comm, hinfo.2.1]
        exact mul_left_cancel₀ hinfo.1.ne_zero (hinfo2.2.1.trans hm1.symm)
    · intro C hC
      have hC' := (mem_monicDivisors hg.ne_zero).mp (Finset.mem_filter.mp hC).1
      have hinfo := monic_divByMonic_of_dvd hg hC'.1 hC'.2
      have hqdvd : g /ₘ C ∣ g := ⟨C, by rw [mul_comm, hinfo.2.1]⟩
      have hinv : g /ₘ (g /ₘ C) = C := by
        have hinfo2 := monic_divByMonic_of_dvd hg hinfo.1 hqdvd
        have hm1 : (g /ₘ C) * C = g := by rw [mul_comm, hinfo.2.1]
        exact mul_left_cancel₀ hinfo.1.ne_zero (hinfo2.2.1.trans hm1.symm)
      have hdeg : C.natDegree = n - (g /ₘ C).natDegree := by omega
      rw [hinv, hdeg]
  rw [hbij]
  ring




set_option maxRecDepth 4096 in
def polyPhi (C : Polynomial F) : ℝ :=
  (Fintype.card F : ℝ) ^ C.natDegree *
    ∏ p ∈ primeDivisors C, (1 - 1 / (Fintype.card F : ℝ) ^ p.natDegree)


set_option maxRecDepth 4096 in
theorem polyPhi_one : polyPhi (1 : Polynomial F) = 1 := by
  have hpd : primeDivisors (1 : Polynomial F) = ∅ := by
    ext p
    simp only [mem_primeDivisors one_ne_zero, Finset.notMem_empty, iff_false, not_and]
    intro _ hi hd
    exact hi.not_isUnit (isUnit_of_dvd_one hd)
  simp [polyPhi, hpd]


set_option maxRecDepth 4096 in
theorem polyPhi_pos (hq : 2 ≤ Fintype.card F) {C : Polynomial F} (hC : C ≠ 0) :
    0 < polyPhi C := by
  unfold polyPhi
  have hqR : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro p hp
  have hpi := ((mem_primeDivisors hC).mp hp).2.1
  have hdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
  have hqp : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
    calc (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hdeg
  have : 1 / (Fintype.card F : ℝ) ^ p.natDegree ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hqp
  linarith


set_option maxRecDepth 4096 in
theorem polyPhi_sqfree_eq_prod {C : Polynomial F} (hCm : C.Monic) (hCsq : Squarefree C) :
    polyPhi C = ∏ p ∈ primeDivisors C, ((Fintype.card F : ℝ) ^ p.natDegree - 1) := by
  unfold polyPhi
  have heq : C = ∏ p ∈ primeDivisors C, p := eq_prod_primeDivisors_of_squarefree hCm hCsq
  have hdeg : C.natDegree = ∑ p ∈ primeDivisors C, p.natDegree := by
    conv_lhs => rw [heq]
    exact natDegree_prod_of_monic _ _ (fun p hp => ((mem_primeDivisors hCm.ne_zero).mp hp).1)
  rw [hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hq0 : (Fintype.card F : ℝ) ^ p.natDegree ≠ 0 := by positivity
  field_simp


set_option maxRecDepth 4096 in
theorem polyPhi_mul_of_isCoprime {a b : Polynomial F} (ha : a.Monic) (hb : b.Monic)
    (hc : IsCoprime a b) :
    polyPhi (a * b) = polyPhi a * polyPhi b := by
  unfold polyPhi
  obtain ⟨hu, hd⟩ := primeDivisors_mul_of_coprime ha.ne_zero hb.ne_zero hc
  rw [natDegree_mul ha.ne_zero hb.ne_zero, pow_add, hu, Finset.prod_union hd]
  ring


end
end PolynomialGoldbach

end
end
