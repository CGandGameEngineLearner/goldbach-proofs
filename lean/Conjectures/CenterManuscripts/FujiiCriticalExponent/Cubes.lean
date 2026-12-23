import Conjectures.CenterManuscripts.FujiiCriticalExponent.Arithmetic
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Bins
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.EulerProduct.Basic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: CubeBounds
-/

noncomputable section
namespace Fujii.CubeBounds
open Finset Set Real MeasureTheory Filter
open Fujii.LargeScaleArithmetic

def primesThreeLE (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p => p.Prime ∧ p % 4 = 3)

@[simp] theorem mem_primesThreeLE {n p : ℕ} :
    p ∈ primesThreeLE n ↔ p ≤ n ∧ p.Prime ∧ p % 4 = 3 := by
  simp [primesThreeLE]

def piThree (t : ℝ) : ℝ := ((primesThreeLE ⌊t⌋₊).card : ℝ)

private theorem mem_cubeResidues {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) (h3 : p ≠ 3) :
    p % 60 ∈ cubeResidues := by
  apply (cube_residue_classes ⟨p % 60, Nat.mod_lt _ (by decide)⟩).mp
  change p % 60 % 4 = 3 ∧ p % 60 % 3 ≠ 0 ∧ p % 60 % 5 ≠ 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60)]
  refine ⟨hmod, ?_, ?_⟩
  · intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  · intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega

theorem primesThree_card_bound (n : ℕ) : 15 * (primesThreeLE n).card ≤ 2 * n + 29 := by
  let q := n / 60
  let r := n % 60
  let tail := cubeResidues.filter (· ≤ r)
  let full := ((range q) ×ˢ cubeResidues).image (fun b : ℕ × ℕ => 60*b.1 + b.2)
  let lastBlock := tail.image (fun j => 60*q + j)
  have cover : primesThreeLE n ⊆ insert 3 (full ∪ lastBlock) := by
    intro p hp
    obtain ⟨hpn, hprime, hmod⟩ := mem_primesThreeLE.mp hp
    by_cases h3 : p = 3
    · simp [h3]
    have hr := mem_cubeResidues hprime hmod h3
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases hq : p / 60 < q
    · left
      exact Finset.mem_image.mpr ⟨(p / 60, p % 60), mem_product.mpr ⟨mem_range.mpr hq, hr⟩, by dsimp; omega⟩
    · right
      have heq : p / 60 = q := by dsimp [q] at *; omega
      have htail : p % 60 ≤ r := by dsimp [q, r] at *; omega
      exact Finset.mem_image.mpr ⟨p % 60, mem_filter.mpr ⟨hr, htail⟩, by rw [← heq]; omega⟩
  have eight : cubeResidues.card = 8 := by decide +kernel
  have hfull : full.card ≤ q*8 := (card_image_le).trans_eq (by rw [card_product, card_range, eight])
  have hlast : lastBlock.card ≤ tail.card := card_image_le
  have hcard := (Finset.card_le_card cover).trans (card_insert_le 3 _)
  have hunion := card_union_le full lastBlock
  have hround : 15 * (1 + tail.card) ≤ 2*r+29 :=
    cube_period_rounding ⟨r, Nat.mod_lt _ (by decide)⟩
  have hn : n = 60*q + r := by dsimp [q, r]; omega
  omega

theorem piThree_le {t : ℝ} (ht : 0 ≤ t) : piThree t ≤ 2*t/15 + 2 := by
  have h : 15 * piThree t ≤ 2*(⌊t⌋₊ : ℝ) + 29 := by
    unfold piThree
    exact_mod_cast primesThree_card_bound ⌊t⌋₊
  linarith only [h, Nat.floor_le ht]

def tenPositive : Finset ℕ := {5, 13, 17, 29, 37, 41, 53, 61, 73, 89}

private theorem ten_facts : ∀ p ∈ tenPositive, p.Prime ∧ 2 < p ∧ p % 4 = 1 ∧ p ≤ 89 := by
  decide +kernel

theorem ten_primeCoeff {p : ℕ} (hp : p ∈ tenPositive) : primeCoeff p = 1 := by
  obtain ⟨h, h2, hm, _⟩ := ten_facts p hp
  simp [primeCoeff, h, h2, ZMod.χ₄_nat_one_mod_four hm]

theorem ten_cube_weight_ge {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    {p : ℕ} (hp : p ∈ tenPositive) : 1 - (89/100:ℝ)^30 ≤ expWeight a X (p^3) := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hp89 : (p : ℝ) ≤ 89 := by exact_mod_cast (ten_facts p hp).2.2.2
  have hratio : (p:ℝ)^3 / X ≤ (89/100:ℝ)^3 := by
    apply (div_le_iff₀ hXp).mpr
    calc
      (p:ℝ)^3 ≤ (89:ℝ)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp89 _
      _ = (89/100:ℝ)^3 * 10^6 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by norm_num)
  have hexponent : ((p:ℝ)^3 / X)^a ≤ (89/100:ℝ)^30 := calc
    _ ≤ ((89/100:ℝ)^3)^a := Real.rpow_le_rpow (by positivity) hratio (by linarith)
    _ ≤ ((89/100:ℝ)^3)^(10:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha
    _ = _ := by rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
  simp only [expWeight, expKernel, Nat.cast_pow]
  linarith only [hexponent, Real.add_one_le_exp (-(((p:ℝ)^3 / X)^a))]

theorem ten_signed_cube_gt {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    9.69 < ∑ p ∈ tenPositive, primeCoeff p * expWeight a X (p^3) := by
  have hcard : tenPositive.card = 10 := by decide +kernel
  calc
    (9.69:ℝ) = ∑ _p ∈ tenPositive, (0.969:ℝ) := by simp [hcard]; norm_num
    _ < _ := by
      apply sum_lt_sum_of_nonempty ⟨5, by decide⟩
      intro p hp
      rw [ten_primeCoeff hp, one_mul]
      exact cube_weight_rounding.trans_le (ten_cube_weight_ge ha hX hp)

def cubeClassTerm (r : ℕ) (a X : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = r then expWeight a X (p^3) else 0

private theorem cubeClassTerm_nonneg (r : ℕ) (a X : ℝ) (p : ℕ) : 0 ≤ cubeClassTerm r a X p := by
  unfold cubeClassTerm
  split_ifs <;> first | exact (expWeight_pos ..).le | exact le_rfl

private def cubeCut (a X : ℝ) (p : ℕ) := ((p:ℝ)^3 / X)^a

private theorem cubeCut_nonneg {X : ℝ} (hX : 0 < X) (a : ℝ) (p : ℕ) : 0 ≤ cubeCut a X p :=
  Real.rpow_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hX.le) _

private theorem recover_cube_base {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (p : ℕ) :
    X^(1/3:ℝ) * (cubeCut a X p)^(1/(3*a)) = p := by
  have e : a * (1/(3*a)) = (1/3:ℝ) := by field_simp
  rw [cubeCut, ← Real.rpow_mul (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hX.le), e,
    Real.div_rpow (pow_nonneg (Nat.cast_nonneg _) _) hX.le,
    ← Real.rpow_natCast (p:ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num [mul_div_cancel₀, (Real.rpow_pos_of_pos hX (1/3:ℝ)).ne']

theorem exponential_moment_le_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ u : ℝ in Ioi 0, exp (-u) * u^s) ≤ 1 := by
  have hGamma := Real.Gamma_eq_integral (show 0 < s+1 by linarith)
  rw [add_sub_cancel_right] at hGamma
  rw [← hGamma]
  have chord := Real.convexOn_Gamma.2 (x := 1) (y := 2) (by norm_num) (by norm_num)
    (sub_nonneg.mpr hs1) hs (sub_add_cancel 1 s)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one, sub_add_cancel] at chord
  convert chord using 1; ring_nf

private theorem negative_finset_le {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    ∑ p ∈ P, expWeight a X (p^3) ≤ 2*X^(1/3:ℝ)/15 + 2 := by
  classical
  let scale := X^(1/3:ℝ)
  let s := 1/(3*a)
  let layer := fun p : ℕ => (Ioi (cubeCut a X p)).indicator (fun u : ℝ => exp (-u))
  have ha0 : 0 < a := by linarith
  have hscale : 0 < scale := Real.rpow_pos_of_pos hX _
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have layerInt (p : ℕ) : IntegrableOn (layer p) (Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).indicator measurableSet_Ioi
  have layerWeight (p : ℕ) : ∫ u : ℝ in Ioi 0, layer p u = expWeight a X (p^3) := by
    rw [show layer p = (Ioi (cubeCut a X p)).indicator (fun u : ℝ => exp (-u)) from rfl,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (cubeCut_nonneg hX a p),
      integral_exp_neg_Ioi]
    simp [cubeCut, expWeight, expKernel]
  have momentInt : IntegrableOn (fun u : ℝ => exp (-u) * u^s) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent (show 0 < s+1 by linarith)
  have layerBound (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) :
      ∑ p ∈ P, layer p u ≤ (2*scale/15) * (exp (-u) * u^s) + 2*exp (-u) := by
    let t := scale * u^s
    have ht : 0 ≤ t := mul_nonneg hscale.le (Real.rpow_nonneg hu.le _)
    have hsub : (P.filter (fun p => cubeCut a X p < u)) ⊆ primesThreeLE ⌊t⌋₊ := by
      intro p hp
      obtain ⟨hpP, hcut⟩ := mem_filter.mp hp
      apply mem_primesThreeLE.mpr
      refine ⟨(Nat.le_floor_iff ht).mpr ?_, hP p hpP⟩
      calc
        (p:ℝ) = scale * (cubeCut a X p)^s := (recover_cube_base ha0 hX p).symm
        _ ≤ t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cubeCut_nonneg hX a p) hcut.le hs.le) hscale.le
    have hc : ((P.filter (fun p => cubeCut a X p < u)).card : ℝ) ≤ piThree t := by
      unfold piThree
      exact_mod_cast Finset.card_le_card hsub
    calc
      ∑ p ∈ P, layer p u = ((P.filter (fun p => cubeCut a X p < u)).card : ℝ) * exp (-u) := by
        rw [← Finset.sum_boole, Finset.sum_mul]
        apply sum_congr rfl
        intro p _
        by_cases h : cubeCut a X p < u <;> simp [layer, h]
      _ ≤ (2*t/15+2)*exp (-u) := mul_le_mul_of_nonneg_right (hc.trans (piThree_le ht)) (exp_pos _).le
      _ = _ := by dsimp [t]; ring
  calc
    ∑ p ∈ P, expWeight a X (p^3) = ∫ u : ℝ in Ioi 0, ∑ p ∈ P, layer p u := by
      rw [integral_finsetSum P (fun p _ => layerInt p)]
      exact sum_congr rfl fun p _ => (layerWeight p).symm
    _ ≤ ∫ u : ℝ in Ioi 0, (2*scale/15) * (exp (-u) * u^s) + 2*exp (-u) :=
      setIntegral_mono_on (integrable_finsetSum P (fun p _ => layerInt p))
        ((momentInt.const_mul _).add ((integrableOn_exp_neg_Ioi 0).const_mul 2)) measurableSet_Ioi layerBound
    _ = (2*scale/15) * (∫ u : ℝ in Ioi 0, exp (-u) * u^s) + 2 := by
      rw [integral_add (momentInt.const_mul _) ((integrableOn_exp_neg_Ioi 0).const_mul 2),
        integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (exponential_moment_le_one hs.le hs1) (show 0 ≤ 2*scale/15 by positivity)
      simpa only [mul_one] using add_le_add h (le_refl (2:ℝ))

private theorem cubeClassThree_finset_le {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) (P : Finset ℕ) :
    ∑ p ∈ P, cubeClassTerm 3 a X p ≤ 2*X^(1/3:ℝ)/15 + 2 := by
  simpa only [cubeClassTerm, sum_filter] using
    negative_finset_le ha hX (P.filter (fun p => p.Prime ∧ p % 4 = 3))
      (fun _ hp => (mem_filter.mp hp).2)

theorem negative_cube_tsum_le {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    (∑' p : ℕ, cubeClassTerm 3 a X p) ≤ 2*X^(1/3:ℝ)/15 + 2 :=
  (summable_of_sum_le (cubeClassTerm_nonneg 3 a X) (cubeClassThree_finset_le ha hX)).tsum_le_of_sum_le
    (cubeClassThree_finset_le ha hX)

private theorem expWeight_le_div {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) {n : ℕ} (hn : 0 < n) :
    expWeight a X n ≤ X / n := by
  let z := (n:ℝ) / X
  have hz : 0 < z := div_pos (Nat.cast_pos.mpr hn) hX
  have h : z ≤ exp (z^a) := by
    by_cases h1 : z ≤ 1
    · exact h1.trans (Real.one_le_exp (Real.rpow_nonneg hz.le _))
    · have hza : z ≤ z^a := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) ha
      linarith only [hza, Real.add_one_le_exp (z^a)]
  rw [expWeight, expKernel, Real.exp_neg]
  simpa only [z, one_div, inv_div] using one_div_le_one_div_of_le hz h

theorem cubeClass_summable (r : ℕ) {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    Summable (cubeClassTerm r a X) := by
  apply Summable.of_nonneg_of_le (cubeClassTerm_nonneg r a X) (f := fun p : ℕ => X * ((p:ℝ)^3)⁻¹)
  · intro p
    unfold cubeClassTerm
    split_ifs with hp
    · simpa only [Nat.cast_pow, div_eq_mul_inv] using expWeight_le_div ha hX (pow_pos hp.1.pos 3)
    · positivity
  · exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).mul_left X

private theorem signed_cube_term (p : ℕ) (a X : ℝ) :
    primeCoeff p * expWeight a X (p^3) = cubeClassTerm 1 a X p - cubeClassTerm 3 a X p := by
  by_cases hp : p.Prime
  · rcases hp.eq_two_or_odd with rfl | ho
    · norm_num [primeCoeff, cubeClassTerm]
    · have h2 : 2 < p := by have := hp.two_le; omega
      have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hm with h | h
      · simp [primeCoeff, cubeClassTerm, hp, h2, h, ZMod.χ₄_nat_one_mod_four h]
      · simp [primeCoeff, cubeClassTerm, hp, h2, h, ZMod.χ₄_nat_three_mod_four h]
  · simp [primeCoeff, cubeClassTerm, hp]

theorem signed_cube_summable {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    Summable (fun p : ℕ => primeCoeff p * expWeight a X (p^3)) :=
  ((cubeClass_summable 1 ha hX).sub (cubeClass_summable 3 ha hX)).congr fun p => (signed_cube_term p a X).symm

theorem positive_cube_tsum_gt {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    9.69 < ∑' p : ℕ, cubeClassTerm 1 a X p := by
  have hsum := cubeClass_summable 1 (by linarith : 1 ≤ a) (lt_of_lt_of_le (by norm_num) hX)
  calc
    (9.69:ℝ) < ∑ p ∈ tenPositive, primeCoeff p * expWeight a X (p^3) := ten_signed_cube_gt ha hX
    _ = ∑ p ∈ tenPositive, cubeClassTerm 1 a X p := by
      apply sum_congr rfl
      intro p hp
      simp [cubeClassTerm, ten_primeCoeff hp, (ten_facts p hp).1, (ten_facts p hp).2.2.1]
    _ ≤ _ := hsum.sum_le_tsum _ fun p _ => cubeClassTerm_nonneg ..

theorem subtracted_signed_cubes_lt {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    -(1/3:ℝ) * (∑' p : ℕ, primeCoeff p * expWeight a X (p^3)) <
      2*X^(1/3:ℝ)/45 + (2-9.69)/3 := by
  have ha1 : 1 ≤ a := by linarith
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  rw [tsum_congr (fun p : ℕ => signed_cube_term p a X),
    (cubeClass_summable 1 ha1 hXp).tsum_sub (cubeClass_summable 3 ha1 hXp)]
  linarith only [negative_cube_tsum_le ha1 hXp, positive_cube_tsum_gt ha hX]

def primePowerTerm (a X : ℝ) (k p : ℕ) : ℝ :=
  (primeCoeff p)^k * expWeight a X (p^k) / (k:ℝ)

private theorem primeCoeff_cube (p : ℕ) : (primeCoeff p)^3 = primeCoeff p := by
  unfold primeCoeff
  split_ifs
  · rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  · norm_num

private theorem cube_tsum_eq (a X : ℝ) :
    (∑' p : ℕ, primePowerTerm a X 3 p) = (1/3:ℝ) * ∑' p : ℕ, primeCoeff p * expWeight a X (p^3) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [primePowerTerm, primeCoeff_cube]
  norm_num
  ring

private theorem weight_succ_le {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    expWeight a X (p^(k+1)) ≤ expWeight a X (p^k) := by
  have hpow : p^k ≤ p^(k+1) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [zero_pow hk.ne']
    · exact Nat.pow_le_pow_right hp (by omega)
  apply Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (by positivity) _ ha))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hpow) hX.le

theorem higher_pair_nonneg {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (j p : ℕ) :
    0 ≤ primePowerTerm a X (2*j+4) p + primePowerTerm a X (2*j+5) p := by
  let k := 2*j+4
  have hk : 0 < k := by dsimp [k]; omega
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have heven : 0 ≤ (primeCoeff p)^k := by
    rw [show k = 2*(j+2) by dsimp [k]; omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hdiv : expWeight a X (p^(k+1)) / (↑(k+1:ℕ):ℝ) ≤ expWeight a X (p^k) / (k:ℝ) := calc
    _ ≤ expWeight a X (p^k) / (↑(k+1:ℕ):ℝ) :=
      div_le_div_of_nonneg_right (weight_succ_le ha hX hk p) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (expWeight_pos ..).le hkR (Nat.cast_le.mpr (by omega))
  have hneg := mul_le_mul_of_nonneg_right (abs_le.mp (abs_primeCoeff_le p)).1
    (div_nonneg (expWeight_pos a X (p^(k+1))).le (by positivity : 0 ≤ (↑(k+1:ℕ):ℝ)))
  have hinner : 0 ≤ expWeight a X (p^k)/(k:ℝ) + primeCoeff p*(expWeight a X (p^(k+1))/(↑(k+1:ℕ):ℝ)) :=
    by linarith only [hdiv, hneg]
  change 0 ≤ primePowerTerm a X k p + primePowerTerm a X (k+1) p
  simp only [primePowerTerm, pow_succ (primeCoeff p)]
  convert mul_nonneg heven hinner using 1; ring

private theorem norm_term_le_weight {k : ℕ} (hk : 0 < k) (a X : ℝ) (p : ℕ) :
    ‖primePowerTerm a X k p‖ ≤ expWeight a X (p^k) := by
  have hk1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [primePowerTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hkR, abs_of_pos (expWeight_pos ..)]
  apply (div_le_iff₀ hkR).mpr
  exact mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (abs_primeCoeff_le _)) (expWeight_pos ..).le |>.trans
    (by simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hk1 (expWeight_pos a X (p^k)).le)

theorem higher_powers_summable {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    Summable (fun z : ℕ × ℕ => primePowerTerm a X (z.1+4) z.2) := by
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hbase := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left X
  apply (hgeom.mul_of_nonneg hbase (fun j => by positivity) (fun p => by positivity)).of_norm_bounded
  rintro ⟨j, p⟩
  change ‖primePowerTerm a X (j+4) p‖ ≤ (1/2:ℝ)^j * (X * ((p:ℝ)^2)⁻¹)
  by_cases hp : p.Prime ∧ 2 < p
  · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.1.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hden : (2:ℝ)^j * (p:ℝ)^2 ≤ (p:ℝ)^(j+4) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hp2 _)
        (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)) (by positivity) (by positivity)
    calc
      _ ≤ expWeight a X (p^(j+4)) := norm_term_le_weight (by omega) a X p
      _ ≤ X / (p:ℝ)^(j+4) := by simpa only [Nat.cast_pow] using expWeight_le_div ha hX (pow_pos hp.1.pos (j+4))
      _ ≤ X / ((2:ℝ)^j * (p:ℝ)^2) := div_le_div_of_nonneg_left hX.le (by positivity) hden
      _ = _ := by rw [one_div_pow]; ring
  · have hc : primeCoeff p = 0 := by simp [primeCoeff, hp]
    simp only [primePowerTerm, hc, zero_pow (by omega : j+4 ≠ 0), zero_mul, zero_div, norm_zero]
    positivity

theorem higher_powers_tsum_nonneg {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    0 ≤ ∑' j : ℕ, ∑' p : ℕ, primePowerTerm a X (j+4) p := by
  let f := fun j : ℕ => ∑' p : ℕ, primePowerTerm a X (j+4) p
  have hjoint := higher_powers_summable ha hX
  have hf : Summable f := hjoint.prod
  have he : Summable (fun j : ℕ => f (2*j)) := hf.comp_injective (show Function.Injective (fun j : ℕ => 2*j) by intro i j h; dsimp at h; omega)
  have ho : Summable (fun j : ℕ => f (2*j+1)) := hf.comp_injective (show Function.Injective (fun j : ℕ => 2*j+1) by intro i j h; dsimp at h; omega)
  change 0 ≤ ∑' j, f j
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  apply tsum_nonneg
  intro j
  change 0 ≤ (∑' p : ℕ, primePowerTerm a X (2*j+4) p) + ∑' p : ℕ, primePowerTerm a X (2*j+1+4) p
  rw [← (hjoint.prod_factor (2*j)).tsum_add (hjoint.prod_factor (2*j+1))]
  exact tsum_nonneg fun p => higher_pair_nonneg (by linarith) hX j p

theorem subtracted_powers_from_three_lt {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    -(∑' j : ℕ, ∑' p : ℕ, primePowerTerm a X (j+3) p) < 2*X^(1/3:ℝ)/45 + (2-9.69)/3 := by
  have ha1 : 1 ≤ a := by linarith
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let f := fun j : ℕ => ∑' p : ℕ, primePowerTerm a X (j+3) p
  have hs : Summable f := (summable_nat_add_iff 1).mp (higher_powers_summable ha1 hXp).prod
  change -(∑' j, f j) < _
  rw [← hs.sum_add_tsum_nat_add 1, sum_range_one]
  change -((∑' p : ℕ, primePowerTerm a X 3 p) + ∑' j : ℕ, ∑' p : ℕ, primePowerTerm a X (j+4) p) < _
  rw [cube_tsum_eq]
  linarith only [subtracted_signed_cubes_lt ha hX, higher_powers_tsum_nonneg ha1 hXp]

theorem signed_cubes_gt {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    9.69 - (2*X^(1/3:ℝ)/15 + 2) < ∑' p : ℕ, primeCoeff p * expWeight a X (p^3) := by
  linarith only [subtracted_signed_cubes_lt ha hX]

def mangoldtTerm (a X : ℝ) (n : ℕ) : ℝ :=
  (chi4 (n : ZMod 4)).re * ArithmeticFunction.vonMangoldt n / Real.log n * expWeight a X n

private theorem chi4_re (n : ℕ) : (chi4 (n : ZMod 4)).re = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := by
  simp [chi4]

private theorem abs_chi4_re_le (n : ℕ) : |(chi4 (n : ZMod 4)).re| ≤ 1 := by
  rw [chi4_re, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

private theorem expWeight_summable {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) : Summable (expWeight a X) := by
  obtain ⟨N, hN⟩ := exists_nat_ge X
  apply (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hX))).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with n hn
  have hz : 1 ≤ (n:ℝ)/X := (le_div_iff₀ hX).mpr (by simpa using hN.trans (Nat.cast_le.mpr hn))
  have hpow : (n:ℝ)/X ≤ ((n:ℝ)/X)^a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz ha
  rw [Real.norm_eq_abs, abs_of_pos (expWeight_pos ..)]
  apply Real.exp_le_exp.mpr
  calc
    -(((n:ℝ)/X)^a) ≤ -((n:ℝ)/X) := neg_le_neg hpow
    _ = _ := by ring

theorem mangoldtTerm_summable {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    Summable (mangoldtTerm a X) := by
  apply (expWeight_summable ha hX).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hn : (1:ℝ) < n)
  have hcoef : |(chi4 (n : ZMod 4)).re * ArithmeticFunction.vonMangoldt n / Real.log n| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hl]
    apply (div_le_one₀ hl).mpr
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (abs_chi4_re_le n)).trans
      ArithmeticFunction.vonMangoldt_le_log
  rw [Real.norm_eq_abs, mangoldtTerm, abs_mul, abs_of_pos (expWeight_pos ..)]
  exact mul_le_of_le_one_left (expWeight_pos ..).le hcoef

private theorem primeCoeff_on_prime {p : ℕ} (hp : p.Prime) :
    primeCoeff p = ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) := by
  by_cases h : 2 < p
  · simp [primeCoeff, hp, h]
  · have heq : p = 2 := le_antisymm (Nat.le_of_not_gt h) hp.two_le
    subst p
    norm_num [primeCoeff, ZMod.χ₄_nat_eq_if_mod_four]

theorem mangoldtTerm_prime_pow (a X : ℝ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    mangoldtTerm a X (p^k) = primePowerTerm a X k p := by
  rw [mangoldtTerm, primePowerTerm, chi4_re, primeCoeff_on_prime hp,
    ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [Nat.cast_pow, map_pow, Int.cast_pow, Real.log_pow]
  field_simp [hp.log_ne_zero]

private theorem primePowerTerm_tsum_primes (a X : ℝ) (j : ℕ) :
    (∑' p : Nat.Primes, primePowerTerm a X (j+1) p.val) = ∑' p : ℕ, primePowerTerm a X (j+1) p := by
  apply tsum_subtype_eq_of_support_subset (f := primePowerTerm a X (j+1)) (s := {p : ℕ | p.Prime})
  intro p hm
  change p.Prime
  by_contra hp
  exact hm (by simp [primePowerTerm, primeCoeff, hp])

theorem mangoldt_tsum_eq_prime_powers {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    (∑' n : ℕ, mangoldtTerm a X n) = ∑' j : ℕ, ∑' p : ℕ, primePowerTerm a X (j+1) p := by
  let f := mangoldtTerm a X
  have hf : Summable f := mangoldtTerm_summable ha hX
  have hsupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    change IsPrimePow n
    by_contra h
    exact hn (by simp [f, mangoldtTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  let g := fun (p : Nat.Primes) (j : ℕ) => f (p.val ^ (j+1))
  have hjoint : Summable (Function.uncurry g) := by
    change Summable (f ∘ Subtype.val ∘ Nat.Primes.prodNatEquiv)
    exact hf.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  calc
    _ = ∑' (p : Nat.Primes) (j : ℕ), g p j :=
      tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsupport
    _ = ∑' (j : ℕ) (p : Nat.Primes), g p j := (Summable.tsum_comm (f := g) hjoint).symm
    _ = _ := by
      apply tsum_congr
      intro j
      calc
        _ = ∑' p : Nat.Primes, primePowerTerm a X (j+1) p.val :=
          tsum_congr fun p => mangoldtTerm_prime_pow a X p.prop (Nat.succ_pos j)
        _ = _ := primePowerTerm_tsum_primes a X j

def oddPrimeSquares (a X : ℝ) := ∑' p : ℕ, if p.Prime ∧ 2 < p then expWeight a X (p^2) else 0

private theorem square_tsum_eq (a X : ℝ) :
    (∑' p : ℕ, primePowerTerm a X 2 p) = oddPrimeSquares a X / 2 := by
  rw [oddPrimeSquares, div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro p
  by_cases h : p.Prime ∧ 2 < p
  · have hc : (primeCoeff p)^2 = 1 := by
      rcases h.1.eq_two_or_odd with h2 | hodd
      · omega
      · have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hm with hm | hm
        · simp [primeCoeff, h, ZMod.χ₄_nat_one_mod_four hm]
        · simp [primeCoeff, h, ZMod.χ₄_nat_three_mod_four hm]
    simp [primePowerTerm, h, hc, div_eq_mul_inv]
  · simp [primePowerTerm, primeCoeff, h]

theorem mangoldt_decomposition {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) :
    (∑' n : ℕ, mangoldtTerm a X n) = expRace a X + oddPrimeSquares a X / 2 +
      ∑' j : ℕ, ∑' p : ℕ, primePowerTerm a X (j+3) p := by
  rw [mangoldt_tsum_eq_prime_powers ha hX]
  let f := fun j : ℕ => ∑' p : ℕ, primePowerTerm a X (j+1) p
  have hs : Summable f := (summable_nat_add_iff 3).mp (higher_powers_summable ha hX).prod
  have first : (∑' p : ℕ, primePowerTerm a X 1 p) = expRace a X := by
    simp [primePowerTerm, expRace, race, expWeight]
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change (∑' p : ℕ, primePowerTerm a X 1 p) + (∑' p : ℕ, primePowerTerm a X 2 p) + _ = _
  rw [first, square_tsum_eq]

theorem expRace_lt_mangoldt_sub_squares {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    expRace a X < (∑' n : ℕ, mangoldtTerm a X n) - oddPrimeSquares a X / 2 +
      2*X^(1/3:ℝ)/45 + (2-9.69)/3 := by
  have ha1 : 1 ≤ a := by linarith
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  linarith only [mangoldt_decomposition ha1 hXp, subtracted_powers_from_three_lt ha hX]

end Fujii.CubeBounds

end
