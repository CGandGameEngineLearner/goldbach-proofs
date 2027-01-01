import Conjectures.TriangleLogSaving.Mv04.Base
import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.BVD

/- SPDX-License-Identifier: Apache-2.0
   High conductor estimates adapted from Conjectures.TriangleLogSaving.Mv08.Middle
   in CGandGameEngineLearner/goldbach-proofs, isolated for prime products.
-/
/-! ## High -/
section
/-! Large conductor estimate for the moving divisibility sum.
The triangular large sieve, harmonic estimates and logarithm budgets are
those of OAI.LargePrimeGaps, as ported in the two BVC and BVD modules of
Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex, Apache 2.0. -/

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

/-- Primitive part at conductor q, before division by the totient. -/
def prim (q : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
    ‖triangularCharacterSum a b t χ‖

lemma prim_nonneg (q : ℕ) : 0 ≤ prim a b t q := by
  exact sum_nonneg (fun _ _ => norm_nonneg _)

/-- A high conductor interval is dominated by the triangular primitive mean. -/
private lemma interval (Q R k : ℕ) (hk : N ≤ 2 ^ k) :
    (R : ℝ) * (∑ d ∈ Ioc R Q, prim a b t d / (d.totient : ℝ)) ≤
      ((k : ℝ) + 1) * sieveBilinearConstant Q M N * sequenceSize a * sequenceSize b := by
  have hset : Ioc R Q = (Icc 1 Q).filter (fun i => R < i) := by
    ext i
    simp only [mem_Ioc, mem_filter, mem_Icc]
    omega
  rw [hset, sum_filter, sum_Icc_one_eq_sum_fin, mul_sum]
  refine le_trans ?_ (triangular_primitive_mean_le Q M N k hk a b t)
  refine sum_le_sum ?_
  intro q _
  change _ ≤ ((q.val+1:ℕ) : ℝ) / ((q.val+1).totient : ℝ) * prim a b t (q.val+1)
  have hp := prim_nonneg a b t (q.val+1)
  split_ifs with h
  · rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) hp) (Nat.cast_nonneg _)
  · rw [mul_zero]
    positivity

/-- The dimensions include room for the three factors of two in the prime pools. -/
structure Size (M N X : ℕ) : Prop where
  mn : M * N ≤ 64 * X
  hm : (M : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ)
  hn : (N : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ)

private lemma size_param (hX : 1 ≤ X) (hM : (M : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ))
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ)) :
    (M : ℝ) * ((T+1:ℕ) : ℝ) ≤ 4 * (16 * (X : ℝ)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := zero_lt_one.trans_le hx
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/16)
  calc
    _ ≤ (X : ℝ) ^ (3/4 : ℝ) * (2 * (X : ℝ) ^ (1/16 : ℝ)) := by
      refine mul_le_mul hM ?_ (Nat.cast_nonneg _) (by positivity)
      push_cast
      linarith
    _ = 2 * (X : ℝ) ^ (3/4 + 1/16 : ℝ) := by rw [Real.rpow_add hx']; ring
    _ ≤ 2 * (X : ℝ) ^ (1 : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_one]; linarith

private lemma sieve_bound (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ)) (D : ℕ) :
    sieveBilinearConstant D M N * Real.sqrt M * Real.sqrt N ≤
      16 * vaughanBilinearBound D X T := by
  let Z := (D : ℝ) ^ 2 * (harmonic (D^2) : ℝ)
  have hZ : 0 ≤ Z := mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _)
  have hm : (M : ℝ) * N ≤ 4 * (16 * (X : ℝ)) := by
    rw [← mul_assoc, show (4 : ℝ) * 16 = 64 by norm_num]
    exact_mod_cast hs.mn
  have he : Real.sqrt (16 * (X : ℝ)) = 4 * Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by norm_num]
  refine le_trans (sqrt_bilinear_hyperbolic_bound (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (by positivity) (by positivity) hZ hm (size_param hX hs.hm hT) (size_param hX hs.hn hT)) ?_
  rw [he]
  change 4 * (16 * (X:ℝ)) + Real.sqrt Z * (8 * (16 * (X:ℝ)) / Real.sqrt (T+1:ℕ)) +
    Z * (2 * (4 * Real.sqrt X)) ≤ 16 * (4 * (X : ℝ) + Real.sqrt Z * (8 * (X : ℝ) / Real.sqrt (T+1:ℕ)) +
      Z * (2 * Real.sqrt X))
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg hZ (Real.sqrt_nonneg X)]

private lemma dyadic_bound {D : ℕ} (hD : 1 ≤ D) (hQ : 2*D ≤ Q)
    (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ d ∈ Ioc D (2*D), prim a b t d / (d.totient : ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hL := log_nat_nonneg (X+1)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hh := sieve_bound hX hs hT (2 * D)
  have hz := vaughanBilinearBound_doubling Q X T D hD hQ
  have hbb := (vaughanBilinearBound_nonneg (2*D) X T)
  have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.log (X+1:ℕ) := by positivity
  have hz' := mul_le_mul_of_nonneg_left hz h1
  have h2 := mul_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ)) (vaughanShortBound_nonneg Q X T)
  apply (mul_le_mul_iff_right₀ hD').mp
  calc
    _ ≤ _ := interval a b t (2*D) D k hk
    _ ≤ ((k : ℝ) + 1) * sieveBilinearConstant (2*D) M N *
        (Real.sqrt M * (Real.log (X+1:ℕ) / 16)) * (Real.sqrt N * 1) := by
      have hS := sieveBilinearConstant_nonneg (2*D) M N
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (sequenceSize_le_of_norm_le a (by positivity) ha) (by positivity))
        (sequenceSize_le_of_norm_le b zero_le_one hb) (sequenceSize_nonneg _) (by positivity)
    _ = ((k : ℝ) + 1) * Real.log (X+1:ℕ) / 16 *
        (sieveBilinearConstant (2*D) M N * Real.sqrt M * Real.sqrt N) := by ring
    _ ≤ ((k : ℝ) + 1) * Real.log (X+1:ℕ) / 16 *
        (16 * vaughanBilinearBound (2*D) X T) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((k : ℝ) + 1) * Real.log (X+1:ℕ) * vaughanBilinearBound (2*D) X T := by ring
    _ ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.log (X+1:ℕ) * vaughanBilinearBound (2*D) X T := by
      rw [mul_assoc (k : ℝ), mul_assoc (k : ℝ)]
      exact le_mul_of_one_le_left (by positivity) hk'
    _ ≤ _ := hz'
    _ ≤ _ := by
      unfold highConductorBlockBound
      linarith only [mul_nonneg hD'.le h2]

lemma prim_high {r n : ℕ} (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ d ∈ Ioc (2^r) (2^(r+n)), prim a b t d / (d.totient : ℝ)) ≤
      (n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _ ∈ range n, highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      refine sum_le_sum ?_
      intro j hj
      have hjn := mem_range.mp hj
      have hD : 1 ≤ (2 : ℕ)^(r+j) := one_le_pow₀ (by decide)
      have hpow : (2 : ℕ)^(r+j+1) = 2*2^(r+j) := by rw [pow_succ]; omega
      have htop : (2 : ℕ)*2^(r+j) ≤ 2^(r+n) := by
        rw [← hpow]
        exact pow_le_pow_right₀ (by decide) (by omega)
      rw [hpow]
      exact (dyadic_bound a b t hD htop hX hs hT hk hk1 ha hb).trans
        (highConductorBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by decide))
          (pow_le_pow_right₀ (by decide) (by omega)))
    _ = _ := by simp

end MVFour.Inn
end
end

/-! ## Lift -/
section
/-! Grouping all characters by conductor and complementary modulus.
The conductor injection and reciprocal-totient rearrangement adapt
OAI.LargePrimeGaps.induced_primitive_sum_le and
OAI.LargePrimeGaps.reciprocal_totient_divisor_sum_le (BVC, Apache 2.0).
Unlike the prime-weight case, the exact coprimality mask is retained. -/

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

def crop (u : ℕ) (c : Fin M → ℂ) := sequenceMask (fun m => m.val.Coprime u) c

lemma norm_crop (u : ℕ) (m : Fin M) : ‖crop u a m‖ ≤ ‖a m‖ := by
  unfold crop sequenceMask
  split <;> simp

private lemma crop_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (m : Fin M) :
    a m * χ (m.val : ZMod q) =
      crop (q / χ.conductor) a m * χ.primitiveCharacter (m.val : ZMod χ.conductor) := by
  have hprod := Nat.mul_div_cancel' χ.conductor_dvd_level
  unfold crop sequenceMask
  by_cases hc : m.val.Coprime q
  · have hu := hc.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    have hp : χ.primitiveCharacter (m.val : ZMod χ.conductor) = χ (m.val : ZMod q) := by
      simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    rw [ite_eq_left hu, hp]
  · have hzero := χ.map_nonunit (fun h => hc ((ZMod.isUnit_iff_coprime m.val q).mp h))
    rw [hzero, mul_zero]
    split_ifs with hu
    · have hno : ¬ m.val.Coprime χ.conductor := by
        intro hf
        exact hc (hprod ▸ hf.mul_right hu)
      rw [χ.primitiveCharacter.map_nonunit
        (fun h => hno ((ZMod.isUnit_iff_coprime m.val χ.conductor).mp h)), mul_zero]
    · rw [zero_mul]

theorem crop_lift {q : ℕ} (χ : DirichletCharacter ℂ q) :
    triangularCharacterSum a b t χ =
      triangularCharacterSum (crop (q/χ.conductor) a) (crop (q/χ.conductor) b) t χ.primitiveCharacter := by
  unfold triangularCharacterSum
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  split_ifs
  · calc
      _ = (a m * χ (m.val : ZMod q)) * (b n * χ (n.val : ZMod q)) := by ring
      _ = _ := by rw [crop_eq a χ m, crop_eq b χ n]; ring
  · rfl

/-- Contribution of the specified conductor set to the absolute character mean. -/
def mass (P : ℕ → Prop) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q,
    if P χ.conductor then ‖triangularCharacterSum a b t χ‖ else 0) / (q.totient : ℝ)

lemma mass_nonneg (P : ℕ → Prop) (q : ℕ) : 0 ≤ mass a b t P q :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (Nat.cast_nonneg _)

private lemma induced (P : ℕ → Prop) {q : ℕ} (hq : 0 < q) :
    mass a b t P q ≤
      (∑ d ∈ q.divisors, if P d then prim (crop (q/d) a) (crop (q/d) b) t d else 0) /
        (q.totient : ℝ) := by
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift,i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : univ.image i ⊆ S := by
    rintro p hp
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  let f := fun p : Sigma (DirichletCharacter ℂ) =>
    if P p.1 then ‖triangularCharacterSum (crop (q / p.1) a) (crop (q / p.1) b) t p.2‖ else 0
  unfold mass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ p ∈ univ.image i, f p := by
      rw [sum_image hi.injOn]
      refine sum_congr rfl fun χ _ => ?_
      rw [crop_lift a b t χ]
    _ ≤ ∑ p ∈ S, f p := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => by unfold f; split <;> positivity)
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : P d <;> simp [f,h,prim]

/-- The cofactor is the second index of the conductor decomposition.
For each fixed cofactor the masks are independent of the conductor. -/
theorem mass_le (P : ℕ → Prop) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, mass a b t P q) ≤
      ∑ u ∈ Icc 1 Q, (∑ d ∈ (Icc 1 Q).filter P,
        prim (crop u a) (crop u b) t d / (d.totient : ℝ)) / (u.totient : ℝ) := by
  let s := (Icc 1 Q).sigma fun q => q.divisors
  let S := (Icc 1 Q) ×ˢ (Icc 1 Q)
  let e : (q : ℕ) × ℕ → ℕ × ℕ := fun x => (x.1 / x.2, x.2)
  let f := fun u d => if P d then prim (crop u a) (crop u b) t d else 0
  have hf (u d : ℕ) : 0 ≤ f u d := by
    unfold f; split
    · exact prim_nonneg _ _ _ _
    · exact le_rfl
  have hmem : ∀ x ∈ s, e x ∈ S := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    have hdq := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdq hq1
    have hle := Nat.le_of_dvd hq1 hdq
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hle hd0,
      (Nat.div_le_self q d).trans hqQ⟩, mem_Icc.mpr ⟨hd0, hle.trans hqQ⟩⟩
  have hinj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    have hdq : d ∣ q := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp (mem_sigma.mp hy).2).1
    have hed : d = d' := congrArg Prod.snd he
    have heq : q/d = q'/d' := congrArg Prod.fst he
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  let g := fun x : ℕ × ℕ => f x.1 x.2 / x.2.totient / x.1.totient
  calc
    _ ≤ ∑ x ∈ s, g (e x) := by
      rw [sum_sigma]
      refine sum_le_sum ?_
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      refine (induced a b t P hq0).trans ?_
      rw [sum_div]
      refine sum_le_sum ?_
      intro d hd
      have hdq := (Nat.mem_divisors.mp hd).1
      have hd0 := Nat.pos_of_dvd_of_pos hdq hq0
      have hu0 := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
      have ht : (d.totient:ℝ) * (q/d).totient ≤ q.totient := by
        have h := Nat.totient_super_multiplicative d (q/d)
        rw [Nat.mul_div_cancel' hdq] at h
        exact_mod_cast h
      dsimp only [e,g]
      rw [div_div]
      exact div_le_div_of_nonneg_left (hf _ _) (mul_pos
        (by exact_mod_cast Nat.totient_pos.mpr hd0)
        (by exact_mod_cast Nat.totient_pos.mpr hu0)) ht
    _ = ∑ x ∈ s.image e, g x := by rw [sum_image hinj]
    _ ≤ ∑ x ∈ S, g x := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
      (fun x _ _ => div_nonneg (div_nonneg (hf _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun u _ => ?_
      simp only [sum_filter, sum_div, g, f, ite_div, zero_div]

end MVFour.Inn
end
end

/-! ## Bound -/
section
/-! Uniform power of logarithm saving on the high conductor part.
The parameter and constant bookkeeping follows the high frequency terms
of OAI.LargePrimeGaps.endpoint_errors_nat_log_bound (BVD, Apache 2.0). -/

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

lemma mass_mono {P P' : ℕ → Prop} (h : ∀ d, P d → P' d) (q : ℕ) :
    mass a b t P q ≤ mass a b t P' q := by
  unfold mass
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro χ _
  by_cases hχ : P χ.conductor
  · rw [ite_eq_left hχ, ite_eq_left (h _ hχ)]
  · rw [ite_eq_right hχ]
    split <;> positivity

private lemma high_dyadic {r n : ℕ} (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ q ∈ Icc 1 (2^(r+n)), mass a b t (fun d => 2^r < d) q) ≤
      ((n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k) *
        (harmonic (2^(r+n)) : ℝ)^2 := by
  let S := (n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (highConductorBlockBound_nonneg _ _ _ _ _)
  let pred : ℕ → Prop := fun d => 2^r < d
  refine (mass_le a b t pred (2^(r+n))).trans ?_
  calc
    _ ≤ ∑ u ∈ Icc 1 (2^(r+n)), S / (u.totient : ℝ) := by
      refine sum_le_sum fun u _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine le_trans ?_ (prim_high (r:=r) (n:=n) (crop u a) (crop u b) t hX hs hT hk hk1
        (fun i => (norm_crop a u i).trans (ha i)) (fun i => (norm_crop b u i).trans (hb i)))
      refine le_of_eq (sum_congr ?_ (fun _ _ => rfl))
      ext d
      simp only [mem_filter, mem_Icc, mem_Ioc, pred]
      have hpos : 0 ≤ (2:ℕ)^r := Nat.zero_le _
      omega
    _ = S * ∑ u ∈ Icc 1 (2^(r+n)), (1:ℝ) / (u.totient : ℝ) := by
      simp only [mul_sum, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le _) hS

/-- The conductor threshold and modulus ceiling are independent of the window, M and N. -/
theorem high_bound {A : ℝ} (hA : 0 < A) (hX : 16 ≤ X) (hL : 2 ≤ Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10))
    (hs : Size M N X) (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16)
    (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ q ∈ Icc 1 Q, mass a b t (fun d => 2 * (Real.log (X : ℝ)) ^ (A+10) < (d:ℝ)) q) ≤
      192000 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let L := Real.log (X : ℝ)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hNP : N ≤ 2^k := by
    have hNX : (N : ℝ) ≤ (X : ℝ) := by
      refine hs.hn.trans ?_
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/4:ℝ) ≤ 1)
    have hnx := Nat.cast_le (α:=ℝ) |>.mp hNX
    omega
  have hk1 : 1 ≤ k := by
    by_contra! hj
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    omega
  have hQP : Q ≤ P := by change Q ≤ 2^(r+n); exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, mass a b t (fun d => R < d) q := by
      refine sum_le_sum fun q _ => ?_
      refine mass_mono a b t (fun d hd => ?_) q
      exact Nat.cast_lt (α:=ℝ) |>.mp (hRhi.trans_lt hd)
    _ ≤ ∑ q ∈ Icc 1 P, mass a b t (fun d => R < d) q :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQP)
        (fun _ _ _ => mass_nonneg _ _ _ _ _)
    _ ≤ ((n : ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 :=
      high_dyadic a b t (by omega : 1 ≤ X) hs hT hNP hk1 ha hb
    _ ≤ ((6*L)*(8000*(X:ℝ)*L^(-A-3)))*(4*L^2) :=
      mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
        hH2 (sq_nonneg _) (by positivity)
    _ = _ := by
      change _ = 192000 * (X : ℝ) * L ^ (-A)
      conv_rhs =>
        rw [show -A=(-A-3)+1+2 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
          Real.rpow_one, Real.rpow_two]
      ring

end MVFour.Inn
end
end
