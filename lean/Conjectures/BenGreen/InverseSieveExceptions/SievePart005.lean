import Conjectures.BenGreen.InverseSieveExceptions.SievePart004

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- PairInverse
/-!
The Fourier transform of the inverse-residue measure splits into two products. The local arguments contain the inverse square of the other prime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

variable {p d : ℕ} [Fact p.Prime] [Fact d.Prime]

lemma inv_factor {a b c z : ZMod p} (h : a*b = 1) (hc : c ≠ 0) :
    c⁻¹ * (b*z) = (c⁻¹*a)⁻¹ * (z/(c^2)) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [show b = a⁻¹ by exact (inv_eq_of_mul_eq_one_right h).symm]
  field_simp

lemma pairPhase (h : p.Coprime d) (t z : ZMod (p*d)) (ht : IsUnit t) :
    ZMod.stdAddChar (t⁻¹*z) =
      ZMod.stdAddChar ((pairIndex h t).1⁻¹ * (((ZMod.chineseRemainder h) z).1/(d:ZMod p)^2)) *
      ZMod.stdAddChar ((pairIndex h t).2⁻¹ * (((ZMod.chineseRemainder h) z).2/(p:ZMod d)^2)) := by
  have hmul := congrArg (ZMod.chineseRemainder h) (ZMod.mul_inv_of_unit t ht)
  rw [map_mul,map_one] at hmul
  rw [crt_stdAddChar h,map_mul (ZMod.chineseRemainder h),pairIndex_def]
  exact congrArg₂ (· * ·)
    (congrArg ZMod.stdAddChar (inv_factor (congrArg Prod.fst hmul) (nz_left h)))
    (congrArg ZMod.stdAddChar (inv_factor (congrArg Prod.snd hmul) (nz_left h.symm)))

variable {A : MasksFamily} {S : Finset ℕ}

lemma raw_nonunit (h : Masks S A) (w : Giant) {t : ZMod w.size} (ht : ¬IsUnit t) :
    raw A w t = 0 := by
  have hc : ¬t.val.Coprime w.size := fun hc =>
    ht (by simpa using (ZMod.isUnit_iff_coprime t.val w.size).mpr hc)
  simpa [raw] using pairCoeff_zero w.cop (masks_card h w.pprime) (masks_card h w.dprime)
    t.val hc

lemma kept_nonunit (h : Masks S A) (w : Giant) (δ : ℝ) {t : ZMod w.size} (ht : ¬IsUnit t) :
    kept A w δ t = 0 := by simp [kept,raw_nonunit h w ht]

lemma kept_split (A : MasksFamily) (w : Giant) (δ : ℝ) (t : ZMod w.size) :
    ‖kept A w δ t‖^2 =
      light (A w.p) δ (pairIndex w.cop t).1 * massAt (A w.d) (pairIndex w.cop t).2 +
      dark (A w.p) δ (pairIndex w.cop t).1 * light (A w.d) δ (pairIndex w.cop t).2 := by
  by_cases hp : δ < massAt (A w.p) (pairIndex w.cop t).1
  · by_cases hd : δ < massAt (A w.d) (pairIndex w.cop t).2
    · simp [kept,heavy,hp,hd,light,dark,not_le.mpr hp,not_le.mpr hd]
    · simp only [kept,heavy,hp,hd,and_false,ite_false,light,dark,not_le.mpr hp,
        le_of_not_gt hd,ite_true,zero_mul,zero_add]
      simp only [raw,pairCoeff,norm_mul,mul_pow,massAt]
  · simp only [kept,heavy,hp,false_and,ite_false,light,dark,le_of_not_gt hp,ite_true,
      zero_mul,add_zero]
    simp only [raw,pairCoeff,norm_mul,mul_pow,massAt]

def inverseMass (A : MasksFamily) (w : Giant) (δ : ℝ) (z : ZMod w.size) : ℂ :=
  ∑ t, (‖kept A w δ t‖^2:ℝ) * ZMod.stdAddChar (t⁻¹*z)

def specFactor (ν : ZMod p → ℝ) (z x : ZMod p) : ℂ :=
  (ν x:ℂ) * ZMod.stdAddChar (x⁻¹*z)

def leftArg (w : Giant) (z : ZMod w.size) :=
  ((ZMod.chineseRemainder w.cop) z).1/(w.d:ZMod w.p)^2
def rightArg (w : Giant) (z : ZMod w.size) :=
  ((ZMod.chineseRemainder w.cop) z).2/(w.p:ZMod w.d)^2

lemma inverseMass_term (h : Masks S A) (w : Giant) (δ : ℝ) (z t : ZMod w.size) :
    (‖kept A w δ t‖^2:ℝ) * ZMod.stdAddChar (t⁻¹*z) =
      specFactor (light (A w.p) δ) (leftArg w z) (pairIndex w.cop t).1 *
      specFactor (massAt (A w.d)) (rightArg w z) (pairIndex w.cop t).2 +
      specFactor (dark (A w.p) δ) (leftArg w z) (pairIndex w.cop t).1 *
      specFactor (light (A w.d) δ) (rightArg w z) (pairIndex w.cop t).2 := by
  let a := ZMod.stdAddChar ((pairIndex w.cop t).1⁻¹ * leftArg w z)
  let b := ZMod.stdAddChar ((pairIndex w.cop t).2⁻¹ * rightArg w z)
  calc
    _ = (‖kept A w δ t‖^2:ℝ) * (a*b) := by
      by_cases ht : IsUnit t
      · exact congrArg (_ * ·) (pairPhase w.cop t z ht)
      · simp [kept_nonunit h w δ ht]
    _ = _ := by
      rw [kept_split,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
      dsimp only [a,b,specFactor]
      ring

theorem inverseMass_factor (h : Masks S A) (w : Giant) (δ : ℝ) (z : ZMod w.size) :
    inverseMass A w δ z =
      invSum (light (A w.p) δ) (leftArg w z) * invSum (massAt (A w.d)) (rightArg w z) +
      invSum (dark (A w.p) δ) (leftArg w z) * invSum (light (A w.d) δ) (rightArg w z) := by
  rw [inverseMass]
  simp_rw [inverseMass_term h]
  rw [sum_add_distrib,pair_sum_product,pair_sum_product]
  rfl

end
end Inverse47

-- ProfileAverage
/-!
Averaging the light factor over the other prime costs only the two-to-one multiplicity of squaring. The outer sum can be enlarged to any bounded number of complete periods.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

lemma periods {p : ℕ} [NeZero p] (K : ℕ) (f : ZMod p → ℝ) :
    ∑ n ∈ range (K*p), f n = (K:ℝ) * ∑ u, f u := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,zmod_range]

variable {p : ℕ} [Fact p.Prime]
lemma inverse_fiber_bound (z t : ZMod p) (hz : z ≠ 0) :
    (univ.filter fun x : ZMod p => z / x^2 = t).card ≤ 2 := by
  let R := univ.filter fun x : ZMod p => z / x^2 = t
  by_cases h : R.Nonempty
  · obtain ⟨y,hy⟩ := h
    have sub : R ⊆ {y,-y} := by
      intro x hx
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [div_eq_mul_inv,div_eq_mul_inv] at he
      have hxy := inv_injective (mul_left_cancel₀ hz he)
      simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hxy
    exact (card_le_card sub).trans (by
      have := card_insert_le y ({-y}:Finset (ZMod p))
      simpa using this)
  · exact le_trans (le_of_eq (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))) (by decide)

lemma sum_inverse_square (z : ZMod p) (hz : z ≠ 0) (f : ZMod p → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ x : ZMod p, f (z / x^2)) ≤ 2 * ∑ u, f u := by
  rw [←sum_fiberwise univ (fun x : ZMod p => z/x^2),mul_sum]
  refine sum_le_sum fun t _ => ?_
  have he := inverse_fiber_bound z t hz
  apply le_trans (sum_le_card_nsmul _ _ (f t) (fun x hx => le_of_eq
    (congrArg f (mem_filter.mp hx).2)))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (hf t)

lemma mean_light {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : ZMod p) (hz : z ≠ 0) :
    ∑ x : ZMod p, ‖invSum (light A δ) (z/x^2)‖ ≤ p * (2 * Real.sqrt δ) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : ZMod p =>
    ‖invSum (light A δ) (z/x^2)‖)
  rw [card_univ,ZMod.card] at h
  have ht := sum_inverse_square z hz (fun u => ‖invSum (light A δ) u‖^2) (fun _ => sq_nonneg _)
  have hb := light_bessel hp ha hδ
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine h.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity)) ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hδ]
  exact le_of_eq (by ring)

lemma sum_light_range {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : ZMod p) (hz : z ≠ 0)
    (K : ℕ) {R : Finset ℕ} (hr : ∀ d ∈ R, d < K*p) :
    ∑ d ∈ R, ‖invSum (light A δ) (z / (d:ZMod p)^2)‖ ≤
      (K:ℝ) * (p * (2 * Real.sqrt δ)) := by
  have hs : R ⊆ range (K*p) := fun d hd => mem_range.mpr (hr d hd)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _) ?_
  rw [periods K (fun u : ZMod p => ‖invSum (light A δ) (z/u^2)‖)]
  exact mul_le_mul_of_nonneg_left (mean_light hp ha hδ z hz) (by positivity)

end
end Inverse47

-- Spread
/-!
Push forward the retained Fourier mass by t ↦ b/t. Only units contribute, even when the modulus is composite.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

lemma unit_inv {n : ℕ} {t : ZMod n} (ht : IsUnit t) : IsUnit t⁻¹ :=
  IsUnit.mul_iff.mp (show IsUnit (t*t⁻¹) by rw [ZMod.mul_inv_of_unit t ht];exact isUnit_one) |>.2

lemma inv_equation {n : ℕ} {t x b : ZMod n} (ht : IsUnit t) (hx : IsUnit x) :
    t⁻¹*b = x ↔ t = b*x⁻¹ := by
  constructor
  · intro he
    apply hx.mul_right_cancel
    rw [mul_assoc b,ZMod.inv_mul_of_unit _ hx,mul_one,←he,←mul_assoc,ZMod.mul_inv_of_unit _ ht,one_mul]
  · intro he
    apply ht.mul_left_cancel
    rw [←mul_assoc,ZMod.mul_inv_of_unit _ ht,one_mul]
    conv_rhs => lhs;rw [he]
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hx,mul_one]

def spread (A : MasksFamily) (w : Giant) (δ : ℝ) (b x : ZMod w.size) : ℝ :=
  ∑ t : ZMod w.size with t⁻¹*b = x, ‖kept A w δ t‖^2

def retainedMass (A : MasksFamily) (w : Giant) (δ : ℝ) :=
  ∑ t, ‖kept A w δ t‖^2

variable {S : Finset ℕ} {A : MasksFamily}
lemma spread_apply (h : Masks S A) (w : Giant) (δ : ℝ) {b : ZMod w.size}
    (hb : IsUnit b) (x : ZMod w.size) :
    spread A w δ b x = if IsUnit x then ‖kept A w δ (b*x⁻¹)‖^2 else 0 := by
  by_cases hx : IsUnit x
  · simp only [hx,ite_true,spread]
    have ht := hb.mul (unit_inv hx)
    have hm : (b*x⁻¹)⁻¹*b = x := (inv_equation ht hx).mpr rfl
    refine sum_eq_single_of_mem _ (mem_filter.mpr ⟨mem_univ _,hm⟩) ?_
    intro t hmem ht'
    have hh : ¬IsUnit t := fun hu => ht' ((inv_equation hu hx).mp (mem_filter.mp hmem).2)
    simp [kept_nonunit h w δ hh]
  · simp only [hx,ite_false,spread]
    refine sum_eq_zero fun t ht => ?_
    have hh : ¬IsUnit t := by
      intro htu
      have := (unit_inv htu).mul hb
      rw [(mem_filter.mp ht).2] at this
      exact hx this
    simp [kept_nonunit h w δ hh]

lemma spread_mass (A : MasksFamily) (w : Giant) (δ : ℝ) (b : ZMod w.size) :
    ∑ x, spread A w δ b x = retainedMass A w δ :=
  sum_fiberwise univ (fun t : ZMod w.size => t⁻¹*b) (fun t => ‖kept A w δ t‖^2)

lemma spread_wave (A : MasksFamily) (w : Giant) (δ : ℝ) (b k : ZMod w.size) :
    wave (spread A w δ b) k = inverseMass A w δ (-(b*k)) := by
  rw [wave,inverseMass]
  conv_rhs => rw [←sum_fiberwise univ (fun t : ZMod w.size => t⁻¹*b)]
  refine sum_congr rfl fun x _ => ?_
  rw [spread,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [←(mem_filter.mp ht).2,mul_neg,←mul_assoc]

def waveCost (A : MasksFamily) (w : Giant) (δ : ℝ) (b : ZMod w.size) :=
  ∑ k ∈ Ico 1 w.size, ‖inverseMass A w δ (-(b*(k:ZMod w.size)))‖ / k

lemma spread_discrepancy (A : MasksFamily) (w : Giant) (δ : ℝ) (b a : ZMod w.size) (N : ℕ) :
    |(∑ n ∈ range N, spread A w δ b (a+(n:ZMod w.size))) -
      (N:ℝ)/w.size * retainedMass A w δ| ≤ 2 * waveCost A w δ b := by
  simpa only [spread_mass,spread_wave,waveCost] using interval_bound (spread A w δ b) a N

end
end Inverse47

-- HarmonicProfile
/-!
A harmonic average of the light profile, including the multiples of the conductor. The bound is uniform up to any common frequency ceiling.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

lemma integer_reciprocals (R : ℕ) :
    ∑ k ∈ Icc 1 R, (k:ℝ)⁻¹ ≤ 1 + Real.log R := by
  have h := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h

lemma multiples_reciprocals (R p : ℕ) (hp : 0 < p) :
    (∑ k ∈ Icc 1 R, if p ∣ k then (k:ℝ)⁻¹ else 0) ≤ (p:ℝ)⁻¹*(1 + Real.log R) := by
  let U := (Icc 1 R).image (fun n => p*n)
  have hs : (Icc 1 R).filter (p ∣ ·) ⊆ U := by
    intro n hn
    obtain ⟨hn,t,rfl⟩ := mem_filter.mp hn
    obtain ⟨ht,ht'⟩ := mem_Icc.mp hn
    have h : t ≤ p*t := Nat.le_mul_of_pos_left t hp
    exact mem_image.mpr ⟨t,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left ht,h.trans ht'⟩,rfl⟩
  rw [←sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [show U = (Icc 1 R).image (fun n => p*n) from rfl,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.cast_mul,mul_inv,←mul_sum]
  exact mul_le_mul_of_nonneg_left (integer_reciprocals R) (by positivity)

variable {p : ℕ} [Fact p.Prime]

def lightProfile (A : Finset (ZMod p)) (δ : ℝ) (z : ZMod p) (R d : ℕ) :=
  ∑ k ∈ Icc 1 R, ‖invSum (light A δ) (-(z*k)/(d:ZMod p)^2)‖ / k

lemma profile_nn (A : Finset (ZMod p)) (δ : ℝ) (z : ZMod p) (R d : ℕ) :
    0 ≤ lightProfile A δ z R d := by
  unfold lightProfile
  exact sum_nonneg fun _ _ => by positivity

lemma fixed_multiple {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    {δ : ℝ} (hδ : 0 ≤ δ) {z : ZMod p} (hz : z ≠ 0) (K k : ℕ) :
    ∑ d ∈ range (K*p), ‖invSum (light A δ) (-(z*k)/(d:ZMod p)^2)‖ ≤
      K * (p * (2 * Real.sqrt δ)) + (if p ∣ k then K * (p * (2:ℝ)) else 0) := by
  split
  next _ =>
    have h := sum_le_card_nsmul (range (K*p)) (fun d => ‖invSum (light A δ)
      (-(z*k)/(d:ZMod p)^2)‖) 2 (fun _ _ =>
        invSum_bound (light_nn A δ) (light_total hp ha δ) _)
    rw [card_range,nsmul_eq_mul,Nat.cast_mul,mul_assoc] at h
    exact le_add_of_nonneg_of_le (by positivity) h
  next hk =>
    rw [add_zero]
    exact sum_light_range hp ha hδ _ (neg_ne_zero.mpr (mul_ne_zero hz
      (mt (ZMod.natCast_eq_zero_iff k p).mp hk))) K (fun _ hd => mem_range.mp hd)

lemma profile_mean {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    {δ : ℝ} (hδ : 0 ≤ δ) {z : ZMod p} (hz : z ≠ 0) (K R : ℕ) :
    (∑ d ∈ range (K*p), lightProfile A δ z R d) ≤
      2*K*((p:ℝ)*Real.sqrt δ+1)*(1+Real.log R) := by
  have hp₀ : 0 < p := by omega
  have hi := mul_le_mul_of_nonneg_left (integer_reciprocals R)
    (by positivity : (0:ℝ) ≤ K * (p * (2 * Real.sqrt δ)))
  have hj := mul_le_mul_of_nonneg_left (multiples_reciprocals R p hp₀)
    (by positivity : (0:ℝ) ≤ K * (p * 2))
  unfold lightProfile
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ Icc 1 R, ((K * (p * (2 * Real.sqrt δ))) * (k:ℝ)⁻¹ +
        (K * (p * 2)) * (if p ∣ k then (k:ℝ)⁻¹ else 0)) := by
      refine sum_le_sum fun k _ => ?_
      rw [←sum_div,div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_right (fixed_multiple hp ha hδ hz K k)
        (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans_eq ?_
      split <;> ring
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      refine (add_le_add hi hj).trans_eq ?_
      have hp' : (p:ℝ) ≠ 0 := by positivity
      field_simp

end
end Inverse47

-- WaveParts
/-!
Bound the full interval error by the sum of two harmonic estimates on the prime constituents.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

abbrev ResidueSystem := ∀ p : ℕ, ZMod p

def couple (z : ResidueSystem) (w : Giant) :=
  (ZMod.chineseRemainder w.cop).symm (z w.p,z w.d)

lemma argument_left (z : ResidueSystem) (w : Giant) (k : ℕ) :
    leftArg w (-(couple z w*(k:ZMod w.size))) =
      -(z w.p*k)/(w.d:ZMod w.p)^2 := by
  rw [leftArg,couple,map_neg,map_mul,map_natCast,RingEquiv.apply_symm_apply]
  rfl

lemma argument_right (z : ResidueSystem) (w : Giant) (k : ℕ) :
    rightArg w (-(couple z w*(k:ZMod w.size))) =
      -(z w.d*k)/(w.p:ZMod w.d)^2 := by
  rw [rightArg,couple,map_neg,map_mul,map_natCast,RingEquiv.apply_symm_apply]
  rfl

variable {S : Finset ℕ} {A : MasksFamily}

lemma wave_parts (h : Masks S A) (w : Giant) (δ : ℝ) (z : ResidueSystem) (k : ℕ) :
    ‖inverseMass A w δ (-(couple z w*(k:ZMod w.size)))‖ ≤
      2*‖invSum (light (A w.p) δ) (-(z w.p*k)/(w.d:ZMod w.p)^2)‖ +
      2*‖invSum (light (A w.d) δ) (-(z w.d*k)/(w.p:ZMod w.d)^2)‖ := by
  rw [inverseMass_factor h,argument_left,argument_right]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (invSum_bound (massAt_nonneg _)
      (mass_small w.dlo (h _ w.dprime).2) _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (invSum_bound (dark_nn _ δ)
      (dark_total w.plo (h _ w.pprime).2 δ) _) (norm_nonneg _)

lemma wave_cost_le (h : Masks S A) (w : Giant) (δ : ℝ) (z : ResidueSystem) {R : ℕ}
    (hr : w.size ≤ R) :
    waveCost A w δ (couple z w) ≤
      2*lightProfile (A w.p) δ (z w.p) R w.d + 2*lightProfile (A w.d) δ (z w.d) R w.p := by
  have hs : Ico 1 w.size ⊆ Icc 1 R := by
    intro k hk
    obtain ⟨ha,hb⟩ := mem_Ico.mp hk
    exact mem_Icc.mpr ⟨ha,hb.le.trans hr⟩
  unfold waveCost lightProfile
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (wave_parts h w δ z k) (by positivity)

lemma wave_nonneg (A : MasksFamily) (w : Giant) (δ : ℝ) (b : ZMod w.size) :
    0 ≤ waveCost A w δ b := by
  unfold waveCost
  exact sum_nonneg fun _ _ => by positivity

end
end Inverse47

-- WaveAverage
/-!
General averaging over pairs of comparable primes. No independence of the two prime labels is needed.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

lemma sum_pairs {ι : Type*} {E : Finset ι} {x y : ι → ℕ} {B K : ℕ} {C : ℝ}
    (F : ℕ → ℕ → ℝ) (hc : 0 ≤ C)
    (hinj : ∀ a b, x a = x b → y a = y b → a = b)
    (hx : ∀ a ∈ E, 1 ≤ x a ∧ x a ≤ B) (hy : ∀ a ∈ E, y a < K*x a)
    (hF : ∀ a ∈ E, ∀ d, 0 ≤ F (x a) d)
    (hbound : ∀ a ∈ E, ∑ d ∈ range (K*x a), F (x a) d ≤ C) :
    ∑ a ∈ E, F (x a) (y a) ≤ B*C := by
  have hm : ∀ a ∈ E, x a ∈ Icc 1 B := fun a ha => mem_Icc.mpr (hx a ha)
  rw [←sum_fiberwise_of_maps_to hm]
  apply le_trans (sum_le_card_nsmul _ _ C ?_) (by simp)
  intro p _
  let V := E.filter fun a => x a = p
  by_cases hn : V.Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have hi : Set.InjOn y V := by
      intro u hu v hv hy'
      exact hinj _ _ ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) hy'
    have hv : V.image y ⊆ range (K*x a) := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      obtain ⟨hu,hxu⟩ := mem_filter.mp hu
      rw [he,←hxu]
      exact mem_range.mpr (hy u hu)
    refine le_trans ?_ (hbound a ha)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv (fun d _ _ => hF a ha d))
    rw [sum_image hi]
    exact sum_le_sum fun u hu => le_of_eq (by rw [(mem_filter.mp hu).2,he])
  · change ∑ a ∈ V, F (x a) (y a) ≤ C
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact hc

lemma giant_ext (a b : Giant) (hp : a.p = b.p) (hd : a.d = b.d) : a = b := by
  cases a;cases b; simp only at hp hd; subst_vars;rfl

def halfWave (A : MasksFamily) (δ : ℝ) (z : ResidueSystem) (R p d : ℕ) :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    lightProfile (A p) δ (z p) R d
  else 0

lemma halfWave_eq (A : MasksFamily) (δ : ℝ) (z : ResidueSystem) (R p d : ℕ)
    [Fact p.Prime] :
    halfWave A δ z R p d = lightProfile (A p) δ (z p) R d := by
  unfold halfWave
  simp only [(Fact.out : p.Prime), dite_true]

variable {S : Finset ℕ} {A : MasksFamily} {z : ResidueSystem}
    {δ : ℝ} {B K R : ℕ}

lemma halfWave_nn (A : MasksFamily) (δ : ℝ) (z : ResidueSystem) (R p d : ℕ) :
    0 ≤ halfWave A δ z R p d := by
  by_cases h : p.Prime
  · let _ : Fact p.Prime := ⟨h⟩
    rw [halfWave_eq]
    exact profile_nn ..
  · simp [halfWave,h]

lemma halfWave_bound (h : Masks S A) (hδ : 0 ≤ δ) (hR : 1 ≤ R)
    {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ B)
    (hz : z p ≠ 0) (K : ℕ) :
    ∑ d ∈ range (K*p), halfWave A δ z R p d ≤
      2*K*((B:ℝ)*Real.sqrt δ+1)*(1+Real.log R) := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp_rw [halfWave_eq]
  have hh := Real.log_nonneg (by exact_mod_cast hR : 1 ≤ (R:ℝ))
  exact (profile_mean hl (h p hp).2 hδ hz K R).trans (by gcongr)

structure Balanced (E : Finset Giant) (B K : ℕ) : Prop where
  prime_upper : ∀ w ∈ E, w.p ≤ B ∧ w.d ≤ B
  comparable : ∀ w ∈ E, w.p < K*w.d ∧ w.d < K*w.p

lemma waveAverage (h : Masks S A) (hδ : 0 ≤ δ)
    {E : Finset Giant} (hE : Balanced E B K)
    (hB : 1 ≤ B) (hz : ∀ w ∈ E, z w.p ≠ 0 ∧ z w.d ≠ 0) :
    ∑ w ∈ E, waveCost A w δ (couple z w) ≤
      8*K*B*((B:ℝ)*Real.sqrt δ+1)*(1+Real.log (B^2:ℕ)) := by
  let F := halfWave A δ z (B^2)
  let C := 2*K*((B:ℝ)*Real.sqrt δ+1)*(1+Real.log (B^2:ℕ))
  have hR : 1 ≤ B^2 := one_le_pow₀ hB
  have hc : 0 ≤ C := by
    have := Real.log_nonneg (by exact_mod_cast hR : 1 ≤ ((B^2:ℕ):ℝ))
    unfold C; positivity
  have hl := sum_pairs (E:=E) (x:=Giant.p) (y:=Giant.d) (K:=K) (B:=B) F hc giant_ext
    (fun a ha => ⟨a.pprime.pos,(hE.prime_upper a ha).1⟩)
    (fun a ha => (hE.comparable a ha).2) (fun _ _ _ => halfWave_nn ..)
    (fun a ha => halfWave_bound h hδ hR a.pprime a.plo (hE.prime_upper a ha).1 (hz a ha).1 K)
  have hr := sum_pairs (E:=E) (x:=Giant.d) (y:=Giant.p) (K:=K) (B:=B) F hc
    (fun a b ha hb => giant_ext a b hb ha)
    (fun a ha => ⟨a.dprime.pos,(hE.prime_upper a ha).2⟩)
    (fun a ha => (hE.comparable a ha).1) (fun _ _ _ => halfWave_nn ..)
    (fun a ha => halfWave_bound h hδ hR a.dprime a.dlo (hE.prime_upper a ha).2 (hz a ha).2 K)
  calc
    _ ≤ ∑ a ∈ E, (2*F a.p a.d + 2*F a.d a.p) := by
      refine sum_le_sum fun a ha => ?_
      have hs : a.size ≤ B^2 := by
        rw [sq]
        exact Nat.mul_le_mul (hE.prime_upper a ha).1 (hE.prime_upper a ha).2
      rw [show F = halfWave A δ z (B^2) from rfl,halfWave_eq,halfWave_eq]
      exact wave_cost_le h a δ z hs
    _ ≤ 2*(B*C) + 2*(B*C) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      gcongr
    _ = _ := by unfold C;ring

end
end Inverse47

-- RationalWave
/-!
Uniformity in signed rational parameters and the step of an arithmetic progression.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def quotientRes (j : ℤ) (l : ℕ) : ResidueSystem := fun p => (j:ZMod p)*(l:ZMod p)⁻¹

lemma quotient_ne {j : ℤ} {l p : ℕ} [Fact p.Prime] (hj : j ≠ 0) (hl : l ≠ 0)
    (hjp : j.natAbs < p) (hlp : l < p) : quotientRes j l p ≠ 0 := by
  have hn : (j:ZMod p) ≠ 0 := by
    intro hh
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
    rw [Int.natAbs_natCast] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) hjp hd
  have hd := nz_left (Nat.coprime_of_lt_prime hl hlp Fact.out)
  exact mul_ne_zero hn (inv_ne_zero hd)

lemma giant_unit (w : Giant) {l : ℕ} (hl : 0 < l) (hp : l < w.p) (hd : l < w.d) :
    IsUnit (l:ZMod w.size) := by
  rw [ZMod.isUnit_iff_coprime, Giant.size, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_of_lt_prime hl.ne' hp w.pprime).symm,
    (Nat.coprime_of_lt_prime hl.ne' hd w.dprime).symm⟩

lemma couple_quotient (w : Giant) (j : ℤ) {l : ℕ} (hl : 0 < l) (hp : l < w.p) (hd : l < w.d) :
    couple (quotientRes j l) w = (j:ZMod w.size)*(l:ZMod w.size)⁻¹ := by
  apply (giant_unit w hl hp hd).mul_right_cancel
  rw [mul_assoc,ZMod.inv_mul_of_unit _ (giant_unit w hl hp hd),mul_one]
  apply (ZMod.chineseRemainder w.cop).injective
  rw [couple,map_mul,map_natCast,map_intCast,RingEquiv.apply_symm_apply]
  ext <;> simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,
    Prod.fst_intCast,Prod.snd_intCast,quotientRes,mul_assoc]
  · rw [inv_mul_cancel₀ (nz_left (Nat.coprime_of_lt_prime hl.ne' hp w.pprime)),mul_one]
  · rw [inv_mul_cancel₀ (nz_left (Nat.coprime_of_lt_prime hl.ne' hd w.dprime)),mul_one]

lemma couple_unit (w : Giant) {j : ℤ} {l : ℕ} (hj : j ≠ 0) (hl : 0 < l)
    (hjp : j.natAbs < w.p) (hjd : j.natAbs < w.d) (hp : l < w.p) (hd : l < w.d) :
    IsUnit (couple (quotientRes j l) w) :=
  by
  apply IsUnit.map (ZMod.chineseRemainder w.cop).symm
  exact Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr (quotient_ne hj hl.ne' hjp hp),
    isUnit_iff_ne_zero.mpr (quotient_ne hj hl.ne' hjd hd)⟩

lemma spread_scale (A : MasksFamily) (w : Giant) (δ : ℝ)
    (b a m n : ZMod w.size) (hm : IsUnit m) :
    spread A w δ b (a+m*n) = spread A w δ (b*m⁻¹) (a*m⁻¹+n) := by
  unfold spread
  refine sum_congr (filter_congr fun t _ => ?_) fun _ _ => rfl
  rw [←mul_assoc]
  conv_rhs => rw [←hm.mul_left_inj,add_mul,mul_assoc,ZMod.inv_mul_of_unit _ hm,mul_one,
    mul_assoc,ZMod.inv_mul_of_unit _ hm,mul_one,mul_comm n m]

lemma step_mul {n : ℕ} (j : ZMod n) {l m : ℕ}
    (hl : IsUnit (l:ZMod n)) (hm : IsUnit (m:ZMod n)) :
    j*(l:ZMod n)⁻¹*(m:ZMod n)⁻¹ = j*((l*m:ℕ):ZMod n)⁻¹ := by
  rw [Nat.cast_mul]
  apply (hl.mul hm).mul_right_cancel
  rw [mul_assoc j _ ((l:ZMod n)*m), ZMod.inv_mul_of_unit _ (hl.mul hm),mul_one]
  calc
    _ = j*((l:ZMod n)⁻¹*l)*((m:ZMod n)⁻¹*m) := by ring
    _ = _ := by rw [ZMod.inv_mul_of_unit _ hl,ZMod.inv_mul_of_unit _ hm,mul_one,mul_one]

end
end Inverse47

-- MixCost
/-!
A single bound controls the entire family of progression errors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def heightBox (H : ℕ) := ((Icc (-(H:ℤ)) (H:ℤ)).erase 0) ×ˢ Icc 1 (H^2)

lemma height_mem {H l : ℕ} {j : ℤ} : (j,l) ∈ heightBox H ↔
    j ≠ 0 ∧ j.natAbs ≤ H ∧ 0 < l ∧ l ≤ H^2 := by
  simp only [heightBox,mem_product,mem_erase,mem_Icc]
  omega

lemma height_card (H : ℕ) : #(heightBox H) = 2*H^3 := by
  unfold heightBox
  rw [card_product,card_erase_of_mem (show 0 ∈ Icc (-(H:ℤ)) (H:ℤ) by simp),
    Int.card_Icc,Nat.card_Icc,show ((H:ℤ)+1 - -↑H).toNat - 1 = 2*H by omega,
    show H^2+1-1 = H^2 by omega]
  ring

def mixCost (A : MasksFamily) (w : Giant) (δ : ℝ) (H : ℕ) :=
  2*∑ r ∈ heightBox H, waveCost A w δ (couple (quotientRes r.1 r.2) w)

lemma mixCost_nn (A : MasksFamily) (w : Giant) (δ : ℝ) (H : ℕ) :
    0 ≤ mixCost A w δ H :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => wave_nonneg ..)

structure High (w : Giant) (H : ℕ) : Prop where
  left : H^2 < w.p
  right : H^2 < w.d

lemma height_prime {w : Giant} {H : ℕ} (hh : High w H) :
    H < w.p ∧ H < w.d :=
  have he : H ≤ H^2 := by nlinarith
  ⟨he.trans_lt hh.left,he.trans_lt hh.right⟩

lemma cost_mean {S : Finset ℕ} {A : MasksFamily} {δ : ℝ} {B K H : ℕ}
    (h : Masks S A) (hδ : 0 ≤ δ) {E : Finset Giant} (hE : Balanced E B K)
    (hB : 1 ≤ B) (hh : ∀ w ∈ E, High w H) :
    ∑ w ∈ E, mixCost A w δ H ≤
      32*K*H^3*(B:ℝ)*(B*Real.sqrt δ+1)*(1+Real.log (B^2:ℕ)) := by
  let C := 8*(K:ℝ)*B*(B*Real.sqrt δ+1)*(1+Real.log (B^2:ℕ))
  simp only [mixCost,←mul_sum]
  rw [sum_comm]
  calc
    _ ≤ 2*∑ _ ∈ heightBox H, C := by
      gcongr with r hr
      apply waveAverage h hδ hE hB
      intro w hw
      obtain ⟨hj,hj',hl,hl'⟩ := height_mem.mp hr
      have hp := height_prime (hh w hw)
      exact ⟨quotient_ne hj hl.ne' (hj'.trans_lt hp.1) (hl'.trans_lt (hh w hw).left),
        quotient_ne hj hl.ne' (hj'.trans_lt hp.2) (hl'.trans_lt (hh w hw).right)⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul,height_card];unfold C; push_cast;ring

lemma progression_cost (A : MasksFamily) {w : Giant} (δ : ℝ) {H l m : ℕ} {j : ℤ}
    (hh : High w H) (hj : j ≠ 0) (hj' : j.natAbs ≤ H)
    (hl : 0 < l) (hl' : l ≤ H) (hm : 0 < m) (hm' : m ≤ H)
    (a : ZMod w.size) (N : ℕ) :
    |(∑ n ∈ range N, spread A w δ ((j:ZMod w.size)*(l:ZMod w.size)⁻¹)
      (a+(m:ZMod w.size)*n)) - (N:ℝ)/w.size * retainedMass A w δ| ≤ mixCost A w δ H := by
  have ht := height_prime hh
  have hmu := giant_unit w hm (hm'.trans_lt ht.1) (hm'.trans_lt ht.2)
  have hlu := giant_unit w hl (hl'.trans_lt ht.1) (hl'.trans_lt ht.2)
  have hlm : l*m ≤ H^2 := by rw [sq];gcongr
  simp_rw [spread_scale _ _ _ _ _ _ _ hmu,step_mul _ hlu hmu,
    ←couple_quotient w j (Nat.mul_pos hl hm) (hlm.trans_lt hh.left) (hlm.trans_lt hh.right)]
  have h1 := spread_discrepancy A w δ (couple (quotientRes j (l*m)) w) (a*(m:ZMod w.size)⁻¹) N
  have h2 := single_le_sum (f:=fun r : ℤ × ℕ => waveCost A w δ (couple (quotientRes r.1 r.2) w))
    (fun _ _ => wave_nonneg ..) (height_mem.mpr ⟨hj,hj',Nat.mul_pos hl hm,hlm⟩)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

end
end Inverse47

-- MixPower
/-!
Explicit power saving for the full sum of progression errors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

lemma num_mix {K H B L : ℝ} (hl : 1 ≤ L)
    (hlog : 128*L ≤ Real.exp (1/1000000 * L))
    (hh : 0 ≤ H) (hb : 1 ≤ B)
    (hK : K ≤ Real.exp (1/1000000*L))
    (hH : H ≤ Real.exp (1/1000000*L))
    (hB : B ≤ Real.exp (1000001/4000000*L)) :
    32*K*H^3*B*(B*Real.sqrt (Real.exp (-(1/25000)*L))+1)*(1+Real.log (B^2)) ≤
      Real.exp (499986/1000000*L) := by
  have hp : 0 < B := by linarith
  let V := Real.exp (1/1000000*L)
  let P := Real.exp (1000001/4000000*L)
  let R := Real.exp (999921/4000000*L)
  have hv : 0 ≤ V := (Real.exp_pos _).le
  have hq : 0 ≤ P := (Real.exp_pos _).le
  have hr : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith)
  have ht : B*Real.sqrt (Real.exp (-(1/25000)*L))+1 ≤ 2*R := by
    have he : Real.sqrt (Real.exp (-(1/25000)*L)) = Real.exp (-(1/50000)*L) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        sq,←Real.exp_add]
      congr 1;ring
    rw [he]
    have hi : P * Real.exp (-(1/50000)*L) = R := by
      unfold P R;rw [←Real.exp_add];congr 1;ring
    have hg := mul_le_mul_of_nonneg_right hB (Real.exp_pos (-(1/50000)*L)).le
    change _ ≤ P * _ at hg
    rw [hi] at hg
    linarith only [hg,hr]
  have hg : 1+Real.log (B^2) ≤ 2*L := by
    have hi := Real.log_le_log hp hB
    rw [Real.log_exp] at hi
    rw [Real.log_pow]
    push_cast
    linarith
  calc
    _ ≤ 32*V*V^3*P*(2*R)*(2*L) := by
      have := Real.log_nonneg (one_le_pow₀ (n:=2) hb)
      gcongr
    _ = 128*L*(V*V^3*P*R) := by ring
    _ ≤ V*(V*V^3*P*R) := by gcongr
    _ ≤ _ := by
      unfold V P R
      rw [←Real.exp_nat_mul]
      simp only [←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

lemma total_mix :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Masks S A →
    ∀ {B K H : ℕ} {E : Finset Giant}, Balanced E B K →
      1 ≤ B → (∀ w ∈ E, High w H) →
      (K:ℝ) ≤ Real.exp (1/1000000*Real.log X) →
      (H:ℝ) ≤ Real.exp (1/1000000*Real.log X) →
      (B:ℝ) ≤ Real.exp (1000001/4000000*Real.log X) →
      ∑ w ∈ E, mixCost A w (lightCut X) H ≤ Real.exp (499986/1000000*Real.log X) := by
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventual_log 1,
    hTop.eventually (eventual_exp_wins 1 128 (1/1000000) (by norm_num))] with
      X hl hh S A h B K H E hE hb hhigh hK hH hB
  have hd : 0 ≤ lightCut X := (Real.exp_pos _).le
  refine (cost_mean h hd hE hb hhigh).trans ?_
  rw [Nat.cast_pow]
  apply num_mix hl _ (by positivity) (by exact_mod_cast hb) hK hH hB
  simpa using hh

end
end Inverse47

-- MeanCost
/-!
Use ordered prime pairs to pass from estimates over the simple moduli to any sufficiently diffuse prior on the pairs.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

def meanCost (S : Finset ℕ) (A : MasksFamily) (X : ℕ) (w : Giant) :=
  ‖(S.card:ℂ) - ∑ n ∈ S, signal A w (lightCut X) n‖

lemma giant_inj {E : Finset Giant} (hE : ∀ w ∈ E, w.p < w.d) :
    Set.InjOn Giant.size (E : Set Giant) := by
  intro u hu w hw he
  change u.p*u.d = w.p*w.d at he
  have hd : u.p ∣ w.p*w.d := he ▸ dvd_mul_right u.p u.d
  rw [u.pprime.dvd_mul,Nat.dvd_prime w.pprime,Nat.dvd_prime w.dprime] at hd
  have hp := u.plo
  have hw' := hE w hw
  have hu' := hE u hu
  rcases hd with (h|h)|(h|h)
  · omega
  · apply giant_ext u w h
    rw [h] at he
    exact Nat.eq_of_mul_eq_mul_left w.pprime.pos he
  · omega
  · rw [h,mul_comm w.p w.d] at he
    have := Nat.eq_of_mul_eq_mul_left w.dprime.pos he
    omega

lemma total_mean :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
      ∀ A : MasksFamily, Masks S A → ∀ {B K : ℕ} {E : Finset Giant},
        Balanced E B K → 1 ≤ B → (∀ w ∈ E, w.p < w.d) →
        (B:ℝ) ≤ Real.exp (1000001/4000000*Real.log X) →
        ∑ w ∈ E, meanCost S A X w ≤ Real.exp (49995/100000*Real.log X)*S.card := by
  filter_upwards [giantMean,eventual_log 1] with X hm hl S hs hp ht A h B K E hb hB he hB'
  let _ : Nonempty Giant := ⟨⟨3,5,by decide,by decide,by decide,by decide,by decide⟩⟩
  let r := Function.invFunOn Giant.size (E:Set Giant)
  have hi := giant_inj he
  have hr : ∀ w ∈ E, r w.size = w := fun _ hw => hi.leftInvOn_invFunOn hw
  have hu : ((B^2:ℕ):ℝ) ≤ Real.exp (50001/100000 * Real.log X) := by
    rw [Nat.cast_pow,sq]
    refine (mul_self_le_mul_self (by positivity) hB').trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith
  have hf : E.image Giant.size ⊆ Icc 1 (B^2) := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    rw [mem_Icc,sq]
    exact ⟨Nat.mul_pos w.pprime.pos w.dprime.pos,
      Nat.mul_le_mul (hb.prime_upper w hw).1 (hb.prime_upper w hw).2⟩
  have hg : ∀ q ∈ E.image Giant.size, (r q).size = q := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    rw [hr w hw]
  have hc := hm S hs hp ht A h _ (one_le_pow₀ hB) hu _ r hf hg
  rw [sum_image hi] at hc
  refine le_trans (le_of_eq ?_) hc
  refine sum_congr rfl fun w hw => ?_
  rw [hr w hw];rfl

lemma prior_cost {ι : Type*} (E : Finset ι) (ν f : ι → ℝ) {a c : ℝ}
    (ha : 0 ≤ a) (hν : ∀ w ∈ E, ν w ≤ a) (hf : ∀ w ∈ E, 0 ≤ f w)
    (hc : ∑ w ∈ E, f w ≤ c) :
    ∑ w ∈ E, ν w * f w ≤ a*c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc ha)
  rw [mul_sum]
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (hν w hw) (hf w hw)

end
end Inverse47

-- Mixing
/-!
Everglaise §2 in probability normalization. The expected supremum form controls exceptional moduli directly. Neither independence nor smoothness of the prior is necessary.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

structure Diffuse (X B K H : ℕ) (E : Finset Giant) (ν : Giant → ℝ) : Prop extends
    Balanced E B K where
  pos : 1 ≤ B
  ordered : ∀ w ∈ E, w.p < w.d
  high : ∀ w ∈ E, High w H
  nonneg : ∀ w ∈ E, 0 ≤ ν w
  cap : ∀ w ∈ E, ν w ≤ Real.exp (-(499999/1000000)*Real.log X)
  bmax : (B:ℝ) ≤ Real.exp (1000001/4000000*Real.log X)
  kmax : (K:ℝ) ≤ Real.exp (1/1000000*Real.log X)
  hmax : (H:ℝ) ≤ Real.exp (1/1000000*Real.log X)

def progError (A : MasksFamily) (w : Giant) (δ : ℝ)
    (j : ℤ) (l m : ℕ) (a : ZMod w.size) (N : ℕ) :=
  |(∑ n ∈ range N, spread A w δ ((j:ZMod w.size)*(l:ZMod w.size)⁻¹)
      (a+(m:ZMod w.size)*n)) - (N:ℝ)/w.size * retainedMass A w δ|

def Mixed (S : Finset ℕ) (A : MasksFamily) (X H : ℕ) (E : Finset Giant)
    (ν : Giant → ℝ) : Prop :=
  (∑ w ∈ E, ν w * meanCost S A X w) ≤ Real.exp (-(49/1000000)*Real.log X)*S.card ∧
  ∃ D : Giant → ℝ, (∀ w, 0 ≤ D w) ∧
    (∑ w ∈ E, ν w * D w) ≤ Real.exp (-(13/1000000)*Real.log X) ∧
    ∀ w ∈ E, ∀ (j : ℤ) (l m : ℕ), j ≠ 0 → j.natAbs ≤ H → 0 < l → l ≤ H →
      0 < m → m ≤ H → ∀ (a : ZMod w.size) (N : ℕ),
      progError A w (lightCut X) j l m a N ≤ D w

theorem mixing :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
      ∀ A : MasksFamily, Masks S A → ∀ {B K H : ℕ} {E : Finset Giant} {ν : Giant → ℝ},
        Diffuse X B K H E ν → Mixed S A X H E ν := by
  filter_upwards [total_mean,total_mix] with X hm hx S hs hp ht A h B K H E ν he
  constructor
  · have hc := hm S hs hp ht A h he.toBalanced he.pos he.ordered he.bmax
    refine (prior_cost E ν _ (Real.exp_pos _).le he.cap (fun _ _ => norm_nonneg _) hc).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add]
    congr 2;ring
  · refine ⟨fun w => mixCost A w (lightCut X) H,fun _ => mixCost_nn ..,?_,?_⟩
    · have hc := hx h he.toBalanced he.pos he.high he.kmax he.hmax he.bmax
      refine (prior_cost E ν _ (Real.exp_pos _).le he.cap (fun _ _ => mixCost_nn ..) hc).trans_eq ?_
      rw [←Real.exp_add]
      congr 1;ring
    · intro w hw j l m hj hj' hl hl' hm hm'
      exact progression_cost A _ (he.high w hw) hj hj' hl hl' hm hm'

end
end Inverse47

-- TransferGoal
/-!
The remaining implication is a finite contradiction on lists of primes with logarithmic reciprocal mass, assuming the verified L² mixing estimates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

def MixAt (X : ℕ) (S : Finset ℕ) (A : MasksFamily) :=
  ∀ {B K H : ℕ} {E : Finset Giant} {ν : Giant → ℝ}, Diffuse X B K H E ν → Mixed S A X H E ν

def TransferGoal : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Sieved X S A →
      MixAt X S A → ∀ P : Fin k → Finset ℕ, Supply k (Real.log X) A ε P → False

lemma bias_of_transfer (h : TransferGoal) : LocalBias := by
  obtain ⟨k,hk,ε,hε,h⟩ := h
  have h₀ : 0 < ε/4 := by positivity
  refine ⟨ε/4,1/8,h₀,by norm_num,?_⟩
  filter_upwards [supply k hk _ h₀,h,mixing,exp_threshold] with X hp he hm ht S hs hr hd
  have hn : 0 < (S.card:ℝ) := (Real.exp_pos _).trans_le (ht.trans hd)
  obtain ⟨A,ha⟩ := sieved_of_size hs hr (Nat.cast_pos.mp hn) hd
  by_contra! hb
  have hh : LeanBand S (ε/4) (Real.log X) := by
    intro T hT
    linarith only [hb T hT.1 hT.2]
  have hP := hp ha hh
  rw [show 4*(ε/4) = ε by ring] at hP
  have hu : MixAt X S A := hm S (fun x hx => (hs x hx).2) hr hd A ha.masks
  exact he ha hu _ hP

theorem via_transfer (h : TransferGoal) : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  via_bias (bias_of_transfer h)

end
end Inverse47

-- FreqCharge
/-!
Use the registered Ostmann least common multiple estimate to sum over both signed frequency trees. The common modulus may change with the two trees.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

structure FreqBudget (S : Finset ℤ) (N : ℕ) (D : ℝ) : Prop where
  size : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N
  nn : 0 ≤ D
  tau : ∀ q : ℕ, q ≠ 0 → q ≤ N^2 → (q.divisors.card:ℝ) ≤ D

variable {S : Finset ℤ} {N Q n : ℕ} {D : ℝ}

def freqCharge (S : Finset ℤ) (D : ℝ) (V n : ℕ) (s t : FrequencyTree S n) :=
  frequencyTreeWeight (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n
    (pairFrequencyTrees S n s t)

lemma charge_total (B : FreqBudget S N D) (V n : ℕ) :
    (∑ s, ∑ t, freqCharge S D V n s t) ≤
      (8*D^4*(1+Real.log N)^3)^(2^n-1)*(2*(V:ℝ))^(2*2^n) := by
  let f := frequencyTreeWeight (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n
  have h := Equiv.sum_comp (pairedFrequencyEquiv S n) f
  rw [Fintype.sum_prod_type] at h
  exact h.trans_le (arithmetic_frequency_tree_sum_le S N V D B.nn B.size
    (gcd_frequency_divisor_bound S N D B.size B.tau) n)

lemma charge_nonneg (S : Finset ℤ) (D : ℝ) (V n : ℕ) (s t : FrequencyTree S n) :
    0 ≤ freqCharge S D V n s t := by
  exact frequencyTreeWeight_nonneg _ _
    (fun _ _ _ => by unfold pairedFrequencyKernel;positivity)
    (fun _ => by unfold pairedFrequencyLeaf; split <;> norm_num) _ _

lemma paired_root (S : Finset ℤ) (n : ℕ) (x y : FrequencyTree S n) :
    frequencyRoot n (pairFrequencyTrees S n x y) = (frequencyRoot n x,frequencyRoot n y) := by
  cases n <;> rfl

def nextCharge (S : Finset ℤ) (D : ℝ) (n : ℕ) (s t : FrequencyTree S (n+1)) :=
  pairedFrequencyKernel S D (s.1,t.1)
    (frequencyRoot n s.2.1,frequencyRoot n t.2.1)
    (frequencyRoot n s.2.2,frequencyRoot n t.2.2)

lemma charge_succ (V : ℕ) (s t : FrequencyTree S (n+1)) :
    freqCharge S D V (n+1) s t =
      nextCharge S D n s t * freqCharge S D V n s.2.1 t.2.1 *
        freqCharge S D V n s.2.2 t.2.2 := by
  unfold freqCharge nextCharge
  rw [pairFrequencyTrees,frequencyTreeWeight,paired_root,paired_root]

def rootTriple (S : Finset ℤ) (n : ℕ) (s : FrequencyTree S (n+1)) : NodeFrequencies where
  root := s.1
  left := (frequencyRoot n s.2.1).val
  right := (frequencyRoot n s.2.2).val

lemma charge_mem (B : FreqBudget S N D) (s : FrequencyTree S (n+1)) :
    (rootTriple S n s).reducedModulus ∈ Icc 1 N := by
  have hs := B.size s.1 s.1.property
  exact reducedFrequency_mem (mem_Icc.mpr ⟨Int.natAbs_pos.mpr hs.1,hs.2⟩)

lemma charge_lcm (B : FreqBudget S N D) (s t : FrequencyTree S (n+1)) :
    ((((rootTriple S n s).reducedModulus.lcm
        (rootTriple S n t).reducedModulus).divisors.card):ℝ) ≤ D := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp (charge_mem B s)
  obtain ⟨hc,hd⟩ := mem_Icc.mp (charge_mem B t)
  apply B.tau
  · exact (Nat.lcm_pos ha hc).ne'
  · rw [sq]
    exact (Nat.lcm_le_mul ha hc).trans (Nat.mul_le_mul hb hd)

end
end Inverse47

-- AdmissibleSplit
/-!
An abstract frequency history. Given a product at a node, the split must obey one square congruence. Its two child conditions can depend on the exposed split.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag;split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag;split <;> norm_num
lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P*flag Q := by
  by_cases h : P <;> simp [flag,h]
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hh : P
  · simp [flag,hh,h hh]
  · rw [flag,ite_eq_right hh];exact flag_nn Q

variable {S : Finset ℤ} {Q N n V : ℕ} {D : ℝ}

abbrev UnitBlock (Q n : ℕ) := TreeLeafTuple (ZMod Q)ˣ n

def admits (Q : ℕ) (S : Finset ℤ) (V : ℕ) : (n : ℕ) → FrequencyTree S n →
    (ZMod Q)ˣ → (UnitBlock Q n → Prop) → Prop
  | 0, s, P, f => ∀ x : TreeLeafFiber (ZMod Q)ˣ 0 P, f x.1 → s.val.natAbs ≤ V
  | n+1, s, P, f =>
      (∀ x : TreeLeafFiber (ZMod Q)ˣ (n+1) P, ¬ f x.1) ∨
      ∃ d : ArithmeticSplitData Q, d.hasFrequencies (rootTriple S n s) ∧
        ∀ m : (ZMod Q)ˣ, ∃ a b : UnitBlock Q n → Prop,
          admits Q S V n s.2.1 m a ∧ admits Q S V n s.2.2 (P/m) b ∧
          ∀ x : TreeLeafFiber (ZMod Q)ˣ n m, ∀ y : TreeLeafFiber (ZMod Q)ˣ n (P/m),
            f (x.1,y.1) → d.test m ∧ a x.1 ∧ b y.1

lemma two_split [NeZero Q] (B : FreqBudget S N D) {s t : FrequencyTree S (n+1)}
    {d e : ArithmeticSplitData Q} (hd : d.hasFrequencies (rootTriple S n s))
    (he : e.hasFrequencies (rootTriple S n t)) :
    ∑ m, flag (d.test m ∧ e.test m) ≤ (Fintype.card (ZMod Q)ˣ:ℝ)*nextCharge S D n s t := by
  have h := d.pair_probability_le e
  rw [d.reducedModulus_eq _ hd,e.reducedModulus_eq _ he,
    inv_mul_le_iff₀ (by positivity)] at h
  have hb := charge_lcm B s t
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · refine sum_congr rfl fun m _ => ?_
    by_cases hm : d.test m ∧ e.test m <;> simp [flag,hm]
  have hh : 2*(((rootTriple S n s).reducedModulus.lcm (rootTriple S n t).reducedModulus).divisors.card:ℝ)^2 ≤
      2*D^2 := by gcongr
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma flag_split {P₁ P₂ L₁ L₂ R₁ R₂ D₁ D₂ : Prop}
    (h₁ : P₁ → D₁ ∧ L₁ ∧ R₁) (h₂ : P₂ → D₂ ∧ L₂ ∧ R₂) :
    flag (P₁ ∧ P₂) ≤ flag (D₁ ∧ D₂)*flag (L₁ ∧ L₂)*flag (R₁ ∧ R₂) := by
  rw [←flag_and,←flag_and]
  exact flag_mono (fun ⟨a,b⟩ => ⟨⟨⟨(h₁ a).1,(h₂ b).1⟩,(h₁ a).2.1,(h₂ b).2.1⟩,
    (h₁ a).2.2,(h₂ b).2.2⟩)

end
end Inverse47

-- SplitWeight
/-!
Condition on the leaf product and expose one split at a time. A bound for two compatible histories holds on every fixed product fiber.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

lemma rectangle_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (f g : ι → κ → Prop) (p q : Prop) (a c : ι → Prop) (b d : κ → Prop)
    {X Y : ℝ} (hx : ∑ i, flag (a i ∧ c i) ≤ X) (hy : ∑ j, flag (b j ∧ d j) ≤ Y)
    (hf : ∀ i j, f i j → p ∧ a i ∧ b j) (hg : ∀ i j, g i j → q ∧ c i ∧ d j) :
    ∑ i, ∑ j, flag (f i j ∧ g i j) ≤ flag (p ∧ q) * (X*Y) := by
  have ha : 0 ≤ ∑ i, flag (a i ∧ c i) := sum_nonneg fun _ _ => flag_nn _
  have hb : 0 ≤ ∑ j, flag (b j ∧ d j) := sum_nonneg fun _ _ => flag_nn _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hx hy hb (ha.trans hx)) (flag_nn _))
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [←mul_assoc,mul_sum]
    exact sum_le_sum fun j _ => flag_split (hf i j) (hg i j)

variable {Q N V n : ℕ} [NeZero Q] {S : Finset ℤ} {D : ℝ}

def fiberSize (Q : ℕ) [NeZero Q] (n : ℕ) := (Fintype.card (ZMod Q)ˣ:ℝ)^(2^n-1)

lemma fiberSize_nn (Q : ℕ) [NeZero Q] (n : ℕ) : 0 ≤ fiberSize Q n := by
  unfold fiberSize; positivity

lemma fiberSize_succ (Q : ℕ) [NeZero Q] (n : ℕ) :
    fiberSize Q (n+1) = (Fintype.card (ZMod Q)ˣ:ℝ) * fiberSize Q n * fiberSize Q n := by
  unfold fiberSize
  rw [←pow_succ',←pow_add]
  congr 1
  have := Nat.one_le_pow n 2 (by decide)
  rw [pow_succ]
  omega

def jointCount {Q : ℕ} [NeZero Q] (n : ℕ) (P : (ZMod Q)ˣ) (f g : UnitBlock Q n → Prop) :=
  ∑ x : TreeLeafFiber (ZMod Q)ˣ n P, flag (f x.1 ∧ g x.1)

def fiberGoal (S : Finset ℤ) (D : ℝ) (V n : ℕ) (s t : FrequencyTree S n)
    (P : (ZMod Q)ˣ) (f g : UnitBlock Q n → Prop) : Prop :=
  jointCount n P f g ≤ fiberSize Q n * freqCharge S D V n s t

lemma fiber_vanish (s t : FrequencyTree S n) {P : (ZMod Q)ˣ} {f g : UnitBlock Q n → Prop}
    (h : ∀ x : TreeLeafFiber (ZMod Q)ˣ n P, ¬ (f x.1 ∧ g x.1)) :
    fiberGoal S D V n s t P f g := by
  have hh : jointCount n P f g = 0 := sum_eq_zero (fun x _ => ite_eq_right (h x))
  unfold fiberGoal
  rw [hh]
  exact mul_nonneg (fiberSize_nn ..) (charge_nonneg ..)

lemma fiber_base {s t : FrequencyTree S 0} {P : (ZMod Q)ˣ} {f g : UnitBlock Q 0 → Prop}
    (hf : admits Q S V 0 s P f) (hg : admits Q S V 0 t P g) :
    fiberGoal S D V 0 s t P f g := by
  change ∀ x : TreeLeafFiber (ZMod Q)ˣ 0 P, f x.1 → s.val.natAbs ≤ V at hf
  change ∀ x : TreeLeafFiber (ZMod Q)ˣ 0 P, g x.1 → t.val.natAbs ≤ V at hg
  change jointCount 0 P f g ≤ fiberSize Q 0 * pairedFrequencyLeaf S V (s,t)
  calc
    _ ≤ ∑ _x : TreeLeafFiber (ZMod Q)ˣ 0 P, pairedFrequencyLeaf S V (s,t) := by
      refine sum_le_sum fun x _ => ?_
      unfold pairedFrequencyLeaf
      split
      · exact flag_le _
      · next hn =>
        rw [flag,ite_eq_right (fun hh => hn ⟨hf x hh.1,hg x hh.2⟩)]
    _ = _ := by rw [sum_const,card_univ,card_treeLeafFiber,nsmul_eq_mul,Nat.cast_pow];rfl

end
end Inverse47

-- FreqInduct
/-!
The joint probability bound by induction over the split tree. Unlike a fixed sequential reconstruction, the condition on each subtree is allowed to be an arbitrary upper cover.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {Q N V n : ℕ} [NeZero Q] {S : Finset ℤ} {D : ℝ}

def goodFreq (Q : ℕ) [NeZero Q] (S : Finset ℤ) (D : ℝ) (V n : ℕ) :=
  ∀ {s t : FrequencyTree S n} {P : (ZMod Q)ˣ} {f g : UnitBlock Q n → Prop},
    admits Q S V n s P f → admits Q S V n t P g → fiberGoal S D V n s t P f g

lemma fiber_next_bound (B : FreqBudget S N D) (s t : FrequencyTree S (n+1))
    (P : (ZMod Q)ˣ) (f g : UnitBlock Q (n+1) → Prop) (d e : ArithmeticSplitData Q)
    (hd : d.hasFrequencies (rootTriple S n s)) (he : e.hasFrequencies (rootTriple S n t))
    (hb : ∀ m : (ZMod Q)ˣ, (∑ x : TreeLeafFiber (ZMod Q)ˣ n m,
      ∑ y : TreeLeafFiber (ZMod Q)ˣ n (P/m), flag (f (x.1,y.1) ∧ g (x.1,y.1))) ≤
      flag (d.test m ∧ e.test m) *
        ((fiberSize Q n * freqCharge S D V n s.2.1 t.2.1) *
        (fiberSize Q n * freqCharge S D V n s.2.2 t.2.2))) :
    fiberGoal S D V (n+1) s t P f g := by
  unfold fiberGoal jointCount
  rw [sum_treeLeafFiber_succ (n:=n) P (fun x => flag (f x ∧ g x))]
  refine (sum_le_sum fun m _ => hb m).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (two_split B hd he) (mul_nonneg
    (mul_nonneg (fiberSize_nn ..) (charge_nonneg ..))
    (mul_nonneg (fiberSize_nn ..) (charge_nonneg ..)))).trans_eq ?_
  rw [fiberSize_succ,charge_succ]; ring

lemma goodFreq_succ (B : FreqBudget S N D) (ih : goodFreq Q S D V n) : goodFreq Q S D V (n+1) := by
  intro s t P f g hf hg
  rw [admits] at hf hg
  rcases hf with hz|⟨d,hd,hd'⟩
  · exact fiber_vanish s t (fun x hh => hz x hh.1)
  rcases hg with hz|⟨e,he,he'⟩
  · exact fiber_vanish s t (fun x hh => hz x hh.2)
  refine fiber_next_bound B s t P f g d e hd he ?_
  intro m
  obtain ⟨a,b,ha,hb,hf'⟩ := hd' m
  obtain ⟨c,l,hc,hl,hg'⟩ := he' m
  let L := TreeLeafFiber (ZMod Q)ˣ n m
  let R := TreeLeafFiber (ZMod Q)ˣ n (P/m)
  exact rectangle_bound (ι:=L) (κ:=R) (fun x y => f (x.1,y.1)) (fun x y => g (x.1,y.1))
    (d.test m) (e.test m) (fun x => a x.1) (fun x => c x.1) (fun y => b y.1) (fun y => l y.1)
    (ih ha hc) (ih hb hl) hf' hg'

lemma goodFreq_all (B : FreqBudget S N D) (n : ℕ) : goodFreq Q S D V n := by
  induction n with
  | zero => intro s t P f g hf hg;exact fiber_base hf hg
  | succ n ih => exact goodFreq_succ B ih

theorem joint_bound (B : FreqBudget S N D) (s t : FrequencyTree S n)
    (f g : UnitBlock Q n → Prop) (hf : ∀ P, admits Q S V n s P f)
    (hg : ∀ P, admits Q S V n t P g) :
    ∑ x, flag (f x ∧ g x) ≤ (Fintype.card (UnitBlock Q n):ℝ) * freqCharge S D V n s t := by
  rw [sum_treeLeafTuple_by_product n (fun x => flag (f x ∧ g x))]
  have bound (P : (ZMod Q)ˣ) : jointCount n P f g ≤ fiberSize Q n * freqCharge S D V n s t :=
    goodFreq_all B n (hf P) (hg P)
  refine (sum_le_sum fun i _ => bound i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
  unfold UnitBlock fiberSize
  rw [card_treeLeafTuple,Nat.cast_pow,←pow_succ',Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))]

end
end Inverse47

-- FreqStep
/-!
The inverse split equation on the frequency modulus. Use the canonical integer representatives of the two product residues and a residue of the quotient. Precision lost by division will be budgeted separately.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

abbrev Forks (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => A × Forks A n × Forks A n

structure Factors where
  left : ℕ
  right : ℕ
  pivot : ℕ

def numerator (s : NodeFrequencies) (c : Factors) (x y l r : ℤ) :=
  s.left * (y*c.right) * r - s.right * (x*c.left) * l

def prodLift {Q : ℕ} (u : (ZMod Q)ˣ) : ℤ := (u.val.val : ℤ)

lemma prodLift_eq {Q : ℕ} [NeZero Q] (u : (ZMod Q)ˣ) :
    (prodLift u : ZMod Q) = u := by
  rw [prodLift,Int.cast_natCast,ZMod.natCast_zmod_val]

def nextValue (Q : ℕ) (s : NodeFrequencies) (c : Factors) (x y l r : ℤ) :=
  numerator s c x y l r / s.root * (((c.pivot:ZMod Q)⁻¹).val:ℤ)

def StepOK (Q : ℕ) (s : NodeFrequencies) (c : Factors) (x y l r : ℤ) :=
  s.root ≠ 0 ∧ s.root.natAbs ∣ Q ∧
  IsCoprime (y*c.right : ℤ) s.root ∧ IsCoprime (x*c.left : ℤ) s.root ∧
  s.root ∣ numerator s c x y l r

variable {S : Finset ℤ} {Q n V : ℕ}

def testTree (Q : ℕ) (S : Finset ℤ) (V : ℕ) :
    (n : ℕ) → FrequencyTree S n → Forks Factors n → ℤ → ℤ → UnitBlock Q n → Prop
  | 0, s, _, x, y, _ =>
      s.val.natAbs ≤ V ∧ IsCoprime x s.val ∧ IsCoprime y s.val
  | n+1, s, c, x, y, z =>
      let l := prodLift (treeLeafProduct n z.1)
      let r := prodLift (treeLeafProduct n z.2)
      let d := nextValue Q (rootTriple S n s) c.1 x y l r
      StepOK Q (rootTriple S n s) c.1 x y l r ∧
        testTree Q S V n s.2.1 c.2.1 d x z.1 ∧ testTree Q S V n s.2.2 c.2.2 d y z.2

def splitRead {Q : ℕ} (s : NodeFrequencies) (c : Factors) (x y : ℤ)
    (P : (ZMod Q)ˣ) (hs : s.root ≠ 0) (hQ : s.root.natAbs ∣ Q) : ArithmeticResidueSplit Q :=
  ⟨s,hs,hQ,(↑(y*c.right : ℤ)),(↑(x*c.left : ℤ)),P⟩

lemma read_test [NeZero Q] (s : NodeFrequencies) (c : Factors) (x y : ℤ)
    (P m : (ZMod Q)ˣ) (h : StepOK Q s c x y (prodLift m) (prodLift (P/m))) :
    ∃ d, (splitRead s c x y P h.1 h.2.1).toData = some d ∧ d.test m := by
  rw [ArithmeticResidueSplit.toData_test]
  have h₁ : ((m:ZMod Q)) = prodLift m := (prodLift_eq _).symm
  have h₂ : ((P/m:(ZMod Q)ˣ):ZMod Q) = prodLift (P/m) := (prodLift_eq _).symm
  obtain ⟨b,hb⟩ := h.2.2.2.2
  have hu := integerResidueSplit_support s h.1 h.2.1 (y*c.right) (x*c.left)
    (prodLift m) (prodLift (P/m)) b m (P/m) h₁ h₂ h.2.2.1 h.2.2.2.1 hb
  unfold integerResidueSplit at hu
  rw [mul_div_cancel] at hu
  exact hu

lemma read_fiber [NeZero Q] (s : NodeFrequencies) (c : Factors) (x y : ℤ)
    (P m₀ : (ZMod Q)ˣ) (h : StepOK Q s c x y (prodLift m₀) (prodLift (P/m₀))) :
    ∃ d : ArithmeticSplitData Q, d.hasFrequencies s ∧
      ∀ m : (ZMod Q)ˣ, StepOK Q s c x y (prodLift m) (prodLift (P/m)) → d.test m := by
  obtain ⟨d,hd,_⟩ := read_test s c x y P m₀ h
  refine ⟨d,ArithmeticResidueSplit.toData_frequencies _ _ hd,?_⟩
  intro m hm
  obtain ⟨e,he,ht⟩ := read_test s c x y P m hm
  have hde := Option.some.inj (hd.symm.trans he)
  rwa [hde]

end
end Inverse47

-- FreqTest
/-!
Deterministic residue tests give admissible split conditions, irrespective of the nonbulk factors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {Q N n V : ℕ} [NeZero Q] {S : Finset ℤ} {D : ℝ}

omit [NeZero Q] in
lemma right_prod (P : (ZMod Q)ˣ) (z : TreeLeafFiber (ZMod Q)ˣ (n+1) P) :
    treeLeafProduct n z.val.2 = P / treeLeafProduct n z.val.1 := by
  have he := z.property
  rw [treeLeafProduct] at he
  exact (mul_div_cancel_left (treeLeafProduct n z.val.1) (treeLeafProduct n z.val.2)).symm.trans
    (congrArg (·/treeLeafProduct n z.val.1) he)

lemma testTree_admits (s : FrequencyTree S n) (c : Forks Factors n)
    (x y : ℤ) (P : (ZMod Q)ˣ) :
    admits Q S V n s P (testTree Q S V n s c x y) := by
  induction n generalizing x y P with
  | zero =>
    rw [admits]
    intro z hz
    rw [testTree] at hz
    exact hz.1
  | succ n ih =>
    rw [admits]
    by_cases ht : ∀ z : TreeLeafFiber (ZMod Q)ˣ (n+1) P, ¬ testTree Q S V (n+1) s c x y z.val
    · exact Or.inl ht
    push Not at ht
    obtain ⟨z,hz⟩ := ht
    rw [testTree] at hz
    have hstep := hz.1
    rw [right_prod P z] at hstep
    obtain ⟨d,hd,hf⟩ := read_fiber _ _ _ _ P _ hstep
    refine Or.inr ⟨d,hd,?_⟩
    intro m
    let t := nextValue Q (rootTriple S n s) c.1 x y (prodLift m) (prodLift (P/m))
    refine ⟨_,_,ih s.2.1 c.2.1 t x m,ih s.2.2 c.2.2 t y (P/m),?_⟩
    intro a b h
    rw [testTree] at h
    dsimp only at h
    rw [a.property,b.property] at h
    exact ⟨hf m h.1,h.2⟩

theorem test_joint (B : FreqBudget S N D) (s t : FrequencyTree S n)
    (a b : Forks Factors n) (x y : ℤ) :
    ∑ z : UnitBlock Q n, flag (testTree Q S V n s a x y z ∧ testTree Q S V n t b x y z) ≤
      (Fintype.card (UnitBlock Q n):ℝ)*freqCharge S D V n s t :=
  joint_bound B s t _ _ (testTree_admits s a x y) (testTree_admits t b x y)

end
end Inverse47

-- StepPrecision
/-!
Integer representatives for the two outside variables and the child products. A split consumes one factor of the common frequency modulus.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

lemma numerator_congr (s : NodeFrequencies) (c : Factors) {x y l r x' y' l' r' M : ℤ}
    (hx : x ≡ x' [ZMOD M]) (hy : y ≡ y' [ZMOD M]) (hl : l ≡ l' [ZMOD M])
    (hr : r ≡ r' [ZMOD M]) :
    numerator s c x y l r ≡ numerator s c x' y' l' r' [ZMOD M] :=
  (((hy.mul_right _).mul_left _).mul hr).sub (((hx.mul_right _).mul_left _).mul hl)

lemma step_units {s : NodeFrequencies} (c : Factors) {Q : ℕ} {x y l r x' y' l' r' M : ℤ}
    (hs : s.root ≠ 0) (hq : s.root.natAbs ∣ Q) (hd : s.root ∣ M)
    (hx : x ≡ x' [ZMOD M]) (hy : y ≡ y' [ZMOD M])
    (hl : l ≡ l' [ZMOD M]) (hr : r ≡ r' [ZMOD M]) :
    StepOK Q s c x' y' l' r' ↔
      IsCoprime (y*c.right:ℤ) s.root ∧ IsCoprime (x*c.left:ℤ) s.root ∧
        s.root ∣ numerator s c x y l r := by
  unfold StepOK
  rw [and_iff_right hs,and_iff_right hq]
  exact (and_congr (int_modEq_isCoprime_iff ((hy.mul_right _).of_dvd hd))
    (and_congr (int_modEq_isCoprime_iff ((hx.mul_right _).of_dvd hd))
      ((numerator_congr s c hx hy hl hr).of_dvd hd).dvd_iff)).symm

lemma pivot_inv {Q u : ℕ} [NeZero Q] (hu : u.Coprime Q) :
    (u:ℤ)*(((u:ZMod Q)⁻¹).val:ℤ) ≡ 1 [ZMOD (Q:ℤ)] := by
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,Int.cast_one]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime u Q).mpr hu)

lemma next_congr (Q : ℕ) {s : NodeFrequencies} (c : Factors) {x y l r x' y' l' r' M : ℤ}
    (hs : s.root ≠ 0) (hx : x ≡ x' [ZMOD s.root*M]) (hy : y ≡ y' [ZMOD s.root*M])
    (hl : l ≡ l' [ZMOD s.root*M]) (hr : r ≡ r' [ZMOD s.root*M]) :
    nextValue Q s c x y l r ≡ nextValue Q s c x' y' l' r' [ZMOD M] :=
  (int_modEq_ediv _ _ _ _ hs (numerator_congr s c hx hy hl hr)).mul_right _

lemma next_correct {Q : ℕ} [NeZero Q] {s : NodeFrequencies} {c : Factors}
    {x y l r d : ℤ} (hs : s.root ≠ 0) (hu : c.pivot.Coprime Q)
    (h : numerator s c x y l r = s.root*(c.pivot*d)) :
    nextValue Q s c x y l r ≡ d [ZMOD (Q:ℤ)] := by
  rw [nextValue,h,Int.mul_ediv_cancel_left _ hs,mul_comm (c.pivot:ℤ),mul_assoc]
  simpa only [mul_one] using (pivot_inv hu).mul_left d

lemma prodLift_congr {Q : ℕ} [NeZero Q] {u : (ZMod Q)ˣ} {m : ℤ}
    (h : (m:ZMod Q) = u) : m ≡ prodLift u [ZMOD (Q:ℤ)] :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mp (h.trans (prodLift_eq u).symm)

lemma natAbs_int_dvd {s : ℤ} {R : ℕ} (hs : s.natAbs ∣ R) : s ∣ (R:ℤ) :=
  Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact hs)

end
end Inverse47

-- Precision
/-!
A reusable modulus for paired frequency trees. Precision is expressed at the input, so both children of a node receive the same guaranteed precision.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def pairBase (S : Finset ℤ) (n : ℕ) (s t : FrequencyTree S n) :=
  historyFrequencyProduct S n s * historyFrequencyProduct S n t

def treeModulus (S : Finset ℤ) (n : ℕ) (s t : FrequencyTree S n) :=
  pairBase S n s t ^ (n+1)

variable {Q R n N : ℕ} {S : Finset ℤ} {D : ℝ}

lemma pairBase_pos (B : FreqBudget S N D) (s t : FrequencyTree S n) : 0 < pairBase S n s t :=
  Nat.mul_pos (historyFrequencyProduct_pos _ (fun x hx => (B.size x hx).1) _ _)
    (historyFrequencyProduct_pos _ (fun x hx => (B.size x hx).1) _ _)

lemma treeModulus_le (B : FreqBudget S N D) (s t : FrequencyTree S n) :
    treeModulus S n s t ≤ N^((2^(n+1)-1)*2*(n+1)) := by
  rw [treeModulus,pairBase,pow_mul,pow_mul,sq]
  refine Nat.pow_le_pow_left ?_ _
  exact Nat.mul_le_mul (historyFrequencyProduct_le _ N (fun x hx => (B.size x hx).2) _ s)
    (historyFrequencyProduct_le _ N (fun x hx => (B.size x hx).2) _ t)

structure Precise (Q R n : ℕ) (x x' : ℤ) : Prop where
  have_pow : R^(n+1) ∣ Q
  congr : x ≡ x' [ZMOD (R:ℤ)^(n+1)]

variable {x y l r x' y' l' r' : ℤ}

lemma Precise.start (hd : R^(n+1) ∣ Q) (h : x ≡ x' [ZMOD (Q:ℤ)]) :
    Precise Q R n x x' :=
  ⟨hd,h.of_dvd (by rw [←Int.natCast_pow];exact Int.natCast_dvd_natCast.mpr hd)⟩

lemma Precise.drop (h : Precise Q R (n+1) x x') : Precise Q R n x x' :=
  ⟨dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h.have_pow,h.congr.of_dvd
    (pow_dvd_pow _ (Nat.le_succ _))⟩

lemma Precise.base (h : Precise Q R n x x') : R ∣ Q :=
  dvd_trans (dvd_pow_self _ (by omega)) h.have_pow

lemma Precise.units (h : Precise Q R n x x') {s : ℤ} (hs : s.natAbs ∣ R) :
    IsCoprime x s ↔ IsCoprime x' s :=
  int_modEq_isCoprime_iff (h.congr.of_dvd ((natAbs_int_dvd hs).trans (dvd_pow_self _ (by omega))))

lemma Precise.step (hx : Precise Q R n x x') (hy : Precise Q R n y y')
    (hl : Precise Q R n l l') (hr : Precise Q R n r r')
    {s : NodeFrequencies} (hs : s.root ≠ 0) (hd : s.root.natAbs ∣ R) (c : Factors) :
    StepOK Q s c x' y' l' r' ↔
      IsCoprime (y*c.right:ℤ) s.root ∧ IsCoprime (x*c.left:ℤ) s.root ∧
        s.root ∣ numerator s c x y l r :=
  step_units c hs (hd.trans hx.base) ((natAbs_int_dvd hd).trans
    (dvd_pow_self _ (by omega))) hx.congr hy.congr hl.congr hr.congr

lemma Precise.advance [NeZero Q] (hx : Precise Q R (n+1) x x') (hy : Precise Q R (n+1) y y')
    (hl : Precise Q R (n+1) l l') (hr : Precise Q R (n+1) r r')
    {s : NodeFrequencies} (hs : s.root ≠ 0) (hd : s.root.natAbs ∣ R)
    {c : Factors} (hu : c.pivot.Coprime Q) {d : ℤ}
    (he : numerator s c x y l r = s.root*(c.pivot*d)) :
    Precise Q R n d (nextValue Q s c x' y' l' r') := by
  have hm : s.root*(R:ℤ)^(n+1) ∣ (R:ℤ)^(n+1+1) := by
    rw [pow_succ' (R:ℤ) (n+1)]
    exact mul_dvd_mul (natAbs_int_dvd hd) (dvd_refl _)
  have h₀ := Precise.start hx.drop.have_pow (next_correct hs hu he).symm
  exact ⟨hx.drop.have_pow,h₀.congr.trans (next_congr Q c hs
    (hx.congr.of_dvd hm) (hy.congr.of_dvd hm) (hl.congr.of_dvd hm) (hr.congr.of_dvd hm))⟩

end
end Inverse47

-- TestCongruence
/-!
The entire frequency condition depends only on the declared power of the modulus, including the unit tests in every subtree.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {Q R n N V : ℕ} {S : Finset ℤ} {D : ℝ}
    {x y x' y' : ℤ}

lemma child_frequencies {s : FrequencyTree S (n+1)}
    (hd : historyFrequencyProduct S (n+1) s ∣ R) :
    historyFrequencyProduct S n s.2.1 ∣ R ∧ historyFrequencyProduct S n s.2.2 ∣ R := by
  rw [historyFrequencyProduct] at hd
  exact ⟨(dvd_mul_left ..).trans ((dvd_mul_right ..).trans hd),(dvd_mul_left ..).trans hd⟩

lemma Precise.next (hx : Precise Q R (n+1) x x') (hy : Precise Q R (n+1) y y')
    {s : NodeFrequencies} (hs : s.root ≠ 0) (hd : s.root.natAbs ∣ R)
    (c : Factors) (l r : ℤ) :
    Precise Q R n (nextValue Q s c x y l r) (nextValue Q s c x' y' l r) := by
  have hm : s.root*(R:ℤ)^(n+1) ∣ (R:ℤ)^(n+1+1) := by
    rw [pow_succ' (R:ℤ) (n+1)]
    exact mul_dvd_mul (natAbs_int_dvd hd) (dvd_refl _)
  exact ⟨hx.drop.have_pow,next_congr Q c hs (hx.congr.of_dvd hm)
    (hy.congr.of_dvd hm) (Int.ModEq.refl l) (Int.ModEq.refl r)⟩

lemma test_congr (B : FreqBudget S N D) {s : FrequencyTree S n}
    (hd : historyFrequencyProduct S n s ∣ R) (c : Forks Factors n)
    (hx : Precise Q R n x x') (hy : Precise Q R n y y') (z : UnitBlock Q n) :
    testTree Q S V n s c x y z ↔ testTree Q S V n s c x' y' z := by
  induction n generalizing x y x' y' with
  | zero =>
    rw [historyFrequencyProduct] at hd
    rw [testTree,testTree,hx.units hd,hy.units hd]
  | succ n ih =>
    have hsr : (rootTriple S n s).root.natAbs ∣ R :=
      (history_root_dvd_frequencyProduct S _ s).trans hd
    have hs : (rootTriple S n s).root ≠ 0 := (B.size _ s.1.property).1
    have hch := child_frequencies hd
    let l := prodLift (treeLeafProduct n z.1)
    let r := prodLift (treeLeafProduct n z.2)
    have hl : Precise Q R (n+1) l l := ⟨hx.have_pow,Int.ModEq.refl l⟩
    have hr : Precise Q R (n+1) r r := ⟨hx.have_pow,Int.ModEq.refl r⟩
    have hnew := hx.next hy hs hsr c.1 l r
    have he := (Precise.step (x:=x) (x':=x) (y:=y) (y':=y)
      ⟨hx.have_pow,Int.ModEq.refl x⟩ ⟨hx.have_pow,Int.ModEq.refl y⟩ hl hr hs hsr c.1).trans
      (hx.step hy hl hr hs hsr c.1).symm
    rw [testTree,testTree]
    exact and_congr he (and_congr (ih hch.1 c.2.1 hnew hx.drop z.1)
      (ih hch.2 c.2.2 hnew hy.drop z.2))

end
end Inverse47

-- TestReversal
/-!
Once the quotient is integral, the residue test is exactly the pair of child tests with the actual quotient and the two unit conditions at the root.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {Q R n N V : ℕ} [NeZero Q] {S : Finset ℤ} {D : ℝ}
    {x y l r d : ℤ} {s : FrequencyTree S (n+1)}
    {c : Forks Factors (n+1)} {z : UnitBlock Q (n+1)}

lemma primeGate (B : FreqBudget S N D) (hd : historyFrequencyProduct S (n+1) s ∣ R)
    (hp : R^(n+2) ∣ Q) (c : Forks Factors (n+1)) (x y : ℤ) (z : UnitBlock Q (n+1))
    (hl : (l:ZMod Q) = treeLeafProduct n z.1) (hr : (r:ZMod Q) = treeLeafProduct n z.2) :
    StepOK Q (rootTriple S n s) c.1 x y (prodLift (treeLeafProduct n z.1))
      (prodLift (treeLeafProduct n z.2)) ↔
      IsCoprime (y*c.1.right:ℤ) s.1.val ∧ IsCoprime (x*c.1.left:ℤ) s.1.val ∧
        s.1.val ∣ numerator (rootTriple S n s) c.1 x y l r := by
  have hs : (rootTriple S n s).root ≠ 0 := (B.size _ s.1.property).1
  have hsr : (rootTriple S n s).root.natAbs ∣ R :=
    (history_root_dvd_frequencyProduct S _ s).trans hd
  have hx : Precise Q R (n+1) x x := ⟨hp,Int.ModEq.refl x⟩
  have hy : Precise Q R (n+1) y y := ⟨hp,Int.ModEq.refl y⟩
  exact hx.step hy (Precise.start hp (prodLift_congr hl)) (Precise.start hp (prodLift_congr hr))
    hs hsr c.1

lemma frequency_root_dvd (B : FreqBudget S N D) (hd : historyFrequencyProduct S (n+1) s ∣ R)
    (hp : R^(n+2) ∣ Q) (hl : (l:ZMod Q) = treeLeafProduct n z.1)
    (hr : (r:ZMod Q) = treeLeafProduct n z.2) (ht : testTree Q S V (n+1) s c x y z) :
    s.1.val ∣ numerator (rootTriple S n s) c.1 x y l r := by
  rw [testTree] at ht
  exact ((primeGate B hd hp c x y z hl hr).mp ht.1).2.2

lemma test_reversal (B : FreqBudget S N D) (hd : historyFrequencyProduct S (n+1) s ∣ R)
    (hp : R^(n+2) ∣ Q) (hl : (l:ZMod Q) = treeLeafProduct n z.1)
    (hr : (r:ZMod Q) = treeLeafProduct n z.2)
    (hu : c.1.pivot.Coprime Q)
    (he : numerator (rootTriple S n s) c.1 x y l r = s.1.val*(c.1.pivot*d)) :
    testTree Q S V (n+1) s c x y z ↔
      (IsCoprime (y*c.1.right:ℤ) s.1.val ∧ IsCoprime (x*c.1.left:ℤ) s.1.val) ∧
      testTree Q S V n s.2.1 c.2.1 d x z.1 ∧ testTree Q S V n s.2.2 c.2.2 d y z.2 := by
  have hs : (rootTriple S n s).root ≠ 0 := (B.size _ s.1.property).1
  have hsr : (rootTriple S n s).root.natAbs ∣ R :=
    (history_root_dvd_frequencyProduct S _ s).trans hd
  have hx : Precise Q R (n+1) x x := ⟨hp,Int.ModEq.refl x⟩
  have hy : Precise Q R (n+1) y y := ⟨hp,Int.ModEq.refl y⟩
  have hnew := hx.advance hy (Precise.start hp (prodLift_congr hl))
    (Precise.start hp (prodLift_congr hr)) hs hsr hu he
  obtain ⟨h₁,h₂⟩ := child_frequencies hd
  have ha := test_congr (V:=V) B h₁ c.2.1 hnew hx.drop z.1
  have hb := test_congr (V:=V) B h₂ c.2.2 hnew hy.drop z.2
  have hi := primeGate B hd hp c x y z hl hr
  rw [he,and_iff_left (dvd_mul_right ..)] at hi
  rw [testTree]
  exact and_congr hi (and_congr ha.symm hb.symm)

end
end Inverse47

-- BulkProducts
/-!
Expose products of whole leaves under independent unit residues in each labelled position.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

abbrev Slots (n m : ℕ) := TreeLeafIndex n × Fin m

def blocks {G : Type*} [CommMonoid G] (n m : ℕ) (z : Slots n m → G) :=
  (treeLeafTupleEquiv G n).symm (bulkBlockProduct z)

variable {Q N n m V p : ℕ} {S : Finset ℤ} {D : ℝ}

lemma blocks_average (G : Type) [CommGroup G] [Fintype G] (n : ℕ) (hm : 0 < m)
    (f : TreeLeafTuple G n → ℝ) :
    (Fintype.card (Slots n m → G):ℝ)⁻¹ * ∑ z, f (blocks n m z) =
      (Fintype.card (TreeLeafTuple G n):ℝ)⁻¹ * ∑ z, f z := by
  let e := treeLeafTupleEquiv G n
  have h := bulkBlockProduct_average (L:=TreeLeafIndex n) (G:=G) hm (fun y => f (e.symm y))
  have he := e.symm.sum_comp f
  have hc := Fintype.card_congr e
  simp only [finite_univ_canonical,Fintype.card_eq_nat_card] at h he hc ⊢
  rw [←hc,he] at h
  exact h

lemma block_joint [NeZero Q] (B : FreqBudget S N D) (hm : 0 < m) (s t : FrequencyTree S n)
    (a b : Forks Factors n) (x y : ℤ) :
    (Fintype.card (Slots n m → (ZMod Q)ˣ):ℝ)⁻¹ *
      ∑ z, flag (testTree Q S V n s a x y (blocks n m z) ∧
        testTree Q S V n t b x y (blocks n m z)) ≤ freqCharge S D V n s t := by
  rw [blocks_average (ZMod Q)ˣ n hm (fun z =>
    flag (testTree Q S V n s a x y z ∧ testTree Q S V n t b x y z))]
  have hn : 0 < Fintype.card (UnitBlock Q n) := by
    unfold UnitBlock;rw [card_treeLeafTuple]; positivity
  rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
  exact test_joint B s t a b x y

lemma history_coprime (B : FreqBudget S N D) (hp : p.Prime) (hu : N < p)
    (s : FrequencyTree S n) : p.Coprime (historyFrequencyProduct S n s) := by
  have hs (i : S) : p.Coprime i.val.natAbs :=
    Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.mpr (B.size i i.property).1)
      ((B.size i i.property).2.trans_lt hu) hp
  induction n with
  | zero => exact hs s
  | succ n ih =>
    rw [historyFrequencyProduct]
    exact ((hs s.1).mul_right (ih s.2.1)).mul_right (ih s.2.2)

lemma tree_coprime (B : FreqBudget S N D) (hp : p.Prime) (hu : N < p)
    (s t : FrequencyTree S n) : p.Coprime (treeModulus S n s t) :=
  ((history_coprime B hp hu s).mul_right (history_coprime B hp hu t)).pow_right _

end
end Inverse47

-- SlotChange
/-!
Multiply one labelled coordinate and track the operation on leaf products. Opposite changes within one leaf preserve every leaf product.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {G I : Type*} [CommGroup G] {m : ℕ}

def stretchOne (i : I) (u : G) : Equiv.Perm (I → G) :=
  Equiv.mulLeft fun j => if j = i then u else 1

def twistTwo (a b : I) (u : G) : Equiv.Perm (I → G) :=
  (stretchOne a u⁻¹).trans (stretchOne b u)

lemma stretchOne_apply (i : I) (u : G) (x : I → G) (j : I) :
    stretchOne i u x j = (if j = i then u else 1)*x j := rfl

lemma stretchOne_prod [Fintype I] (i : I) (u : G) (x : I → G) :
    ∏ j, stretchOne i u x j = u * ∏ j, x j := by
  simp only [stretchOne_apply,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

lemma twistTwo_prod [Fintype I] (a b : I) (u : G) (x : I → G) :
    ∏ j, twistTwo a b u x j = ∏ j, x j := by
  rw [twistTwo,Equiv.trans_apply,stretchOne_prod,stretchOne_prod,mul_inv_cancel_left]

lemma twistTwo_cancel (a : I) (u : G) (x : I → G) : twistTwo a a u x = x := by
  ext i
  simp only [twistTwo,Equiv.trans_apply,stretchOne_apply]
  split <;> simp

lemma stretchOne_perm (π : Equiv.Perm I) (a : I) (u : G) (x : I → G) :
    stretchOne (π a) u x ∘ π = stretchOne a u (x ∘ π) := by
  ext i
  simp [Function.comp_def,stretchOne_apply]

lemma twistTwo_perm (π : Equiv.Perm I) (a b : I) (u : G) (x : I → G) :
    twistTwo (π a) (π b) u x ∘ π = twistTwo a b u (x ∘ π) := by
  simp only [twistTwo,Equiv.trans_apply,stretchOne_perm]

lemma stretchOne_leaf (a : I × Fin m) (u : G) (x : I × Fin m → G) :
    bulkBlockProduct (stretchOne a u x) = stretchOne a.1 u (bulkBlockProduct x) := by
  rcases a with ⟨i,j⟩
  funext k
  by_cases he : k = i
  · subst k
    simp only [bulkBlockProduct,stretchOne_apply,Prod.mk.injEq, true_and,prod_mul_distrib,ite_true]
    rw [prod_ite_eq',ite_eq_left (mem_univ _)]
  · simp [bulkBlockProduct,stretchOne_apply,he]

lemma twistTwo_leaf (a b : I × Fin m) (u : G) (x : I × Fin m → G) :
    bulkBlockProduct (twistTwo a b u x) = twistTwo a.1 b.1 u (bulkBlockProduct x) := by
  simp only [twistTwo,Equiv.trans_apply,stretchOne_leaf]

lemma block_fixed (π : Equiv.Perm (I × Fin m)) {a b : I × Fin m} (h : a.1 = b.1)
    (u : G) (x : I × Fin m → G) :
    bulkBlockProduct (twistTwo (π a) (π b) u x ∘ π) = bulkBlockProduct (x ∘ π) := by
  rw [twistTwo_perm,twistTwo_leaf,h,twistTwo_cancel]

end
end Inverse47

-- OppositeLeaves
/-!
How a rotation of two leaves acts on the two branches of a binary tree.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {L R G : Type*} [CommGroup G]

lemma twistTwo_apply (a b i : L) (u : G) (x : L → G) :
    twistTwo a b u x i = (if i=b then u else 1) * ((if i=a then u⁻¹ else 1)*x i) := rfl

lemma twist_ll (a b : L) (u : G) (x : L ⊕ R → G) :
    twistTwo (.inl a) (.inl b) u x ∘ Sum.inl = twistTwo a b u (x ∘ Sum.inl) ∧
      twistTwo (.inl a) (.inl b) u x ∘ Sum.inr = x ∘ Sum.inr := by
  constructor <;> funext j <;> simp [Function.comp_def,twistTwo_apply]

lemma twist_rr (a b : R) (u : G) (x : L ⊕ R → G) :
    twistTwo (.inr a) (.inr b) u x ∘ Sum.inl = x ∘ Sum.inl ∧
      twistTwo (.inr a) (.inr b) u x ∘ Sum.inr = twistTwo a b u (x ∘ Sum.inr) := by
  constructor <;> funext j <;> simp [Function.comp_def,twistTwo_apply]

lemma twist_lr (a : L) (b : R) (u : G) (x : L ⊕ R → G) :
    twistTwo (.inl a) (.inr b) u x ∘ Sum.inl = stretchOne a u⁻¹ (x ∘ Sum.inl) ∧
      twistTwo (.inl a) (.inr b) u x ∘ Sum.inr = stretchOne b u (x ∘ Sum.inr) := by
  constructor <;> funext j <;> simp [Function.comp_def,twistTwo_apply,stretchOne_apply]

abbrev Lens (I : Type) (G : Type) := G → G → (I → G) → G

def sees {I G : Type} [CommGroup G] (f : Lens I G) (i j : I) :=
  ∀ x y z u, f x y (twistTwo i j u z) = f x y z * u^2

variable {I H : Type} [Fintype I] [CommGroup H]

def rootRatio (w : H) : Lens (I ⊕ I) H :=
  fun x y z => w * (y * (∏ i, (z ∘ Sum.inr) i)) / (x * ∏ i, (z ∘ Sum.inl) i)

def leftBelow (v : H) (f : Lens I H) : Lens (I ⊕ I) H :=
  fun x y z => f (v*y*∏ i, (z ∘ Sum.inr) i) x (z ∘ Sum.inl)

def rightBelow (v : H) (f : Lens I H) : Lens (I ⊕ I) H :=
  fun x y z => f (v*x*∏ i, (z ∘ Sum.inl) i) y (z ∘ Sum.inr)

lemma sees_root (w : H) (a b : I) : sees (rootRatio w) (.inl a) (.inr b) := by
  intro x y z u
  unfold rootRatio
  rw [(twist_lr a b u z).1,(twist_lr a b u z).2,stretchOne_prod,stretchOne_prod]
  simp [div_eq_mul_inv,sq,mul_left_comm,mul_comm,mul_assoc]

lemma sees_left (v : H) {f : Lens I H} {a b : I} (h : sees f a b) :
    sees (leftBelow v f) (.inl a) (.inl b) := by
  intro x y z u; unfold leftBelow
  rw [(twist_ll a b u z).1,(twist_ll a b u z).2,h]

lemma sees_right (v : H) {f : Lens I H} {a b : I} (h : sees f a b) :
    sees (rightBelow v f) (.inr a) (.inr b) := by
  intro x y z u; unfold rightBelow
  rw [(twist_rr a b u z).1,(twist_rr a b u z).2,h]

end
end Inverse47

-- SlotOrbit
/-!
A rotating ratio on leaf products produces the full finite orbit on the labelled bulk sample space.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

structure LocalView (I : Type) (p : ℕ) where
  scale : (ZMod p)ˣ
  flip : Bool
  ratio : (I → (ZMod p)ˣ) → (ZMod p)ˣ

variable {I : Type} {p m : ℕ}

def LocalView.splits (v : LocalView I p) (i j : I) :=
  ∀ x z, v.ratio (twistTwo i j z x) = v.ratio x * z^2

def LocalView.active (v : LocalView I p) := ∃ i j, v.splits i j

variable [Fintype I] [Fact p.Prime]

def LocalView.value (v : LocalView I p) (A : Finset (ZMod p)) (x : I → (ZMod p)ˣ) :=
  oriented v.flip (locPair (spectrum A) ↑(v.scale / ∏ i, x i) ↑(v.ratio x))

def LocalView.sample (v : LocalView I p) (A : Finset (ZMod p)) (m : ℕ)
    (x : I × Fin m → (ZMod p)ˣ) := v.value A (bulkBlockProduct x)

def LocalView.orbit (v : LocalView I p) (A : Finset (ZMod p))
    (a b : I × Fin m) (h : v.splits a.1 b.1) :
    PairOrbit A (v.sample A m) where
  diff x := v.scale / ∏ i, bulkBlockProduct x i
  scale z := stretchOne a z⁻¹
  uniform x z := by
    rw [stretchOne_leaf,stretchOne_prod]
    simp [div_eq_mul_inv,mul_left_comm,mul_comm]
  turn := twistTwo a b
  ratio x := v.ratio (bulkBlockProduct x)
  flip _ := v.flip
  pair x z := by
    unfold sample value
    rw [twistTwo_leaf,h,twistTwo_prod]

def samplePerm {G : Type} (π : Equiv.Perm (I × Fin m)) : Equiv.Perm (I × Fin m → G) :=
  Equiv.arrowCongr π.symm (Equiv.refl G)

omit [Fintype I] in
lemma samplePerm_apply {G : Type} (π : Equiv.Perm (I × Fin m)) (x : I × Fin m → G) :
    samplePerm π x = x ∘ π := rfl

def PairOrbit.relabel {Ω : Type} [Fintype Ω] {A : Finset (ZMod p)} {h : Ω → ℂ}
    (o : PairOrbit A h) (π : Equiv.Perm Ω) : PairOrbit A (fun x => h (π x)) where
  diff x := o.diff (π x)
  scale z := (π.trans (o.scale z)).trans π.symm
  uniform x z := by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,o.uniform]
  turn z := (π.trans (o.turn z)).trans π.symm
  ratio x := o.ratio (π x)
  flip x := o.flip (π x)
  pair x z := by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,o.pair]

lemma orbit_exists {v : LocalView I p} (hv : v.active) (A : Finset (ZMod p))
    (hm : 0 < m) (π : Equiv.Perm (I × Fin m)) :
    Nonempty (PairOrbit A (fun x => v.sample A m (x ∘ π))) := by
  obtain ⟨i,j,hij⟩ := hv
  exact ⟨(v.orbit A (i,⟨0,hm⟩) (j,⟨0,hm⟩) hij).relabel (samplePerm π)⟩

lemma relabeled_energy {v : LocalView I p} (hv : v.active) {A : Finset (ZMod p)}
    (hp : 3 ≤ p) (hc : A.card = (p+1)/2) (hm : 0 < m) (π : Equiv.Perm (I × Fin m)) :
    ∑ x, ‖v.sample A m (x ∘ π)‖^2 ≤ 32*(Fintype.card (I × Fin m → (ZMod p)ˣ):ℝ) := by
  obtain ⟨o⟩ := orbit_exists hv A hm π
  exact orbit_energy o hp hc

lemma slot_decay {v w : LocalView I p} (hw : w.active)
    (π : Equiv.Perm (I × Fin m)) {a b : I × Fin m}
    (hv : v.splits (π a).1 (π b).1) (ha : a.1 = b.1)
    {A : Finset (ZMod p)} {c : ℝ} (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    (hq : Quiet A c) (hs : 8/(p:ℝ) ≤ c) :
    ‖∑ x, v.sample A m x * conj (w.sample A m (x ∘ π))‖ ≤
      40*c*(Fintype.card (I × Fin m → (ZMod p)ˣ):ℝ) := by
  obtain ⟨o⟩ := orbit_exists hw A (Nat.zero_lt_of_lt a.2.isLt) π
  refine orbit_gain (v.orbit A (π a) (π b) hv) o hp hc hq hs ?_
  intro x z
  change w.value A (bulkBlockProduct (twistTwo (π a) (π b) z x ∘ π)) =
    w.value A (bulkBlockProduct (x ∘ π))
  rw [block_fixed π ha]

end
end Inverse47

