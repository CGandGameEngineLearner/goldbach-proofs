import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SelbergIdentity
-- SPDX-License-Identifier: Apache-2.0

/-! Pass from the finite identity to the weighted geometric sums.
The two signs are retained until the oscillatory estimates. -/

/-! ## Physical Selberg -/

section
/-!
Selberg's identity with the precise normalization and sign of the
spectral formula. The factor r from Selberg cancels the dilation of the
modulus in the denominator. The Bessel argument is preserved exactly.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set DiAdditiveResearch.Arithmetic DiAdditiveResearch.Signed
open UniformDivisor.FiniteKloosterman
open scoped ComplexConjugate

theorem density_kl (m n q : ℕ) [NeZero q] :
    klDensity (-(m:ℤ)) n q =
      kloostermanSum q (n:ZMod q) (-(m:ZMod q)) / (q:ℂ) := by
  have h : klDensity (-(m:ℤ)) n q = signedKl q (-(m:ℤ)) n / (q:ℂ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  rw [h,← signed_sum_blue,Int.cast_neg,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem finite_quotient_term {q : ℕ} [NeZero q] (m n : ℕ) {r : ℕ} (hrq : r ∣ q) (hr : 0 < r) :
    scsSelbergTerm q n m (-1) r / (q:ℂ) =
      klDensity (-((1:ℕ):ℤ)) ((m/r)*(n/r):ℕ) (q/r) := by
  let _ : NeZero (q/r) := ⟨(pos_quotient (NeZero.pos _) hrq).ne'⟩
  rw [density_kl,scsSelbergTerm_of_dvd hrq hr]
  rw [← Int.natCast_ediv,← Int.natCast_ediv]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_one,Units.val_neg,
    Units.val_one,map_neg,map_one]
  rw [mul_comm ((n/r:ℕ):ZMod (q/r))]
  have hq : (q:ℂ) = (r:ℂ)*((q/r:ℕ):ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hrq).symm
  rw [hq]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hr.ne' : (r:ℂ) ≠ 0)

theorem density_selberg {q : ℕ} [NeZero q] (m n : ℕ) (hm : 0 < m) :
    klDensity (-(m:ℤ)) n q =
      ∑ r ∈ (m.gcd n).divisors, if r ∣ q then
        klDensity (-((1:ℕ):ℤ)) ((m/r)*(n/r):ℕ) (q/r) else 0 := by
  have s := kloostermanSum_selberg q (n:ℤ) (m:ℤ) (-1)
  simp only [Int.cast_natCast,Units.val_neg,Units.val_one,mul_neg,mul_one,
    Int.natAbs_natCast,Nat.gcd_comm n m] at s
  have eq : ((m.gcd n).gcd q).divisors = (m.gcd n).divisors.filter (fun r => r ∣ q) := by
    ext r
    have hp := Nat.gcd_pos_of_pos_left n hm
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hp.ne',(Nat.gcd_pos_of_pos_left _ hp).ne']
  rw [density_kl,s,eq,Finset.sum_div,←Finset.sum_filter]
  exact Finset.sum_congr rfl fun r hr => finite_quotient_term m n (Finset.mem_filter.mp hr).2
    (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1)

theorem slot_selberg {q : ℕ} (hq : 0 < q) {m n : ℕ} (hm : 0 < m) (Φ : ℝ → ℂ) :
    slot Φ m n q =
      ∑ r ∈ (m.gcd n).divisors, if r ∣ q then slot Φ 1 ((m/r)*(n/r)) (q/r) else 0 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold slot
  rw [density_selberg _ _ hm,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hp := Nat.pos_of_mem_divisors hr
  obtain ⟨hrm,hrn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
  by_cases hd : r ∣ q
  · have h := argument_quotient hp hrm hrn (q/r)
    rw [Nat.mul_div_cancel' hd] at h
    rw [ite_eq_left hd,ite_eq_left hd,h]
  · rw [ite_eq_right hd,ite_eq_right hd,map_zero,zero_mul]

theorem pair_selberg {a : ℝ} (ha : 0 < a) (Φ : ℝ → ℂ) : SelbergRule (pair a Φ) := by
  intro m n hm _
  unfold pair
  rw [Finset.sum_congr rfl (fun q hq => slot_selberg ((active_mem ha m n q).mp hq).1
    (n:=n) hm Φ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hrm,hrn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
  exact multiples_sum ha (Nat.pos_of_mem_divisors hr) hrm hrn _

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Pair -/

section
/-!
The arithmetic form used for low frequencies. We keep both relative signs,
and use the ordinary cusp of the level-one formula. In this normalization
the modulus sums are real before the test function is applied.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set DiAdditiveResearch.Arithmetic DiAdditiveResearch.Signed
open UniformDivisor.FiniteKloosterman BlueMod.FI
open scoped ComplexConjugate

def ordSlot (s : ℤ) (Φ : ℝ → ℂ) (m n q : ℕ) :=
  klDensity (s*m) n q * Φ (argument m n q)

def ordPair (s : ℤ) (a : ℝ) (Φ : ℝ → ℂ) (m n : ℕ) :=
  ∑ q ∈ active a m n, ordSlot s Φ m n q

lemma density_real (q : ℕ) (m n : ℤ) : conj (klDensity m n q) = klDensity m n q := by
  cases q with
  | zero => simp [klDensity]
  | succ q =>
    change conj (signedKl (q+1) m n / ((q+1:ℕ):ℂ)) = _
    rw [map_div₀,conjugate_signedKl,signedKl_neg_pair,map_natCast]
    rfl

theorem ord_density (s : ℤ) (m n q : ℕ) [NeZero q] :
    klDensity (s*m) n q =
      kloostermanSum q (n:ZMod q) ((m:ZMod q)*s) / (q:ℂ) := by
  have h : klDensity (s*m) n q = signedKl q (s*m) n / (q:ℂ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  rw [h,← signed_sum_blue,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_comm (s:ZMod q)]
  rfl

def unitSign (s : ℤ) (q : ℕ) : (ZMod q)ˣ := if s = 1 then 1 else -1

lemma unitSign_val {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℕ) :
    (unitSign s q : ZMod q) = s := by
  rcases hs with rfl | rfl <;> simp [unitSign]

theorem ord_quotient_term {s : ℤ} (hs : s = 1 ∨ s = -1)
    {q : ℕ} [NeZero q] (m n : ℕ) {r : ℕ} (hrq : r ∣ q) (hr : 0 < r) :
    scsSelbergTerm q n m (unitSign s q) r / (q:ℂ) =
      klDensity (s*(1:ℕ)) ((m/r)*(n/r):ℕ) (q/r) := by
  let _ : NeZero (q/r) := ⟨(pos_quotient (NeZero.pos _) hrq).ne'⟩
  rw [ord_density,scsSelbergTerm_of_dvd hrq hr,unitSign_val hs]
  rw [← Int.natCast_ediv,← Int.natCast_ediv]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_one,one_mul,map_intCast]
  rw [mul_comm ((n/r:ℕ):ZMod (q/r))]
  have hq : (q:ℂ) = (r:ℂ)*((q/r:ℕ):ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hrq).symm
  rw [hq]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hr.ne' : (r:ℂ) ≠ 0)

theorem ord_density_selberg {s : ℤ} (hs : s = 1 ∨ s = -1)
    {q : ℕ} [NeZero q] (m n : ℕ) (hm : 0 < m) :
    klDensity (s*m) n q =
      ∑ r ∈ (m.gcd n).divisors, if r ∣ q then
        klDensity (s*(1:ℕ)) ((m/r)*(n/r):ℕ) (q/r) else 0 := by
  have t := kloostermanSum_selberg q (n:ℤ) (m:ℤ) (unitSign s q)
  simp only [Int.cast_natCast,unitSign_val hs,Int.natAbs_natCast,Nat.gcd_comm n m] at t
  have eq : ((m.gcd n).gcd q).divisors = (m.gcd n).divisors.filter (fun r => r ∣ q) := by
    ext r
    have hp := Nat.gcd_pos_of_pos_left n hm
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hp.ne',(Nat.gcd_pos_of_pos_left _ hp).ne']
  rw [ord_density,t,eq,Finset.sum_div,←Finset.sum_filter]
  exact Finset.sum_congr rfl fun r hr => ord_quotient_term hs m n (Finset.mem_filter.mp hr).2
    (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1)

theorem ordSlot_selberg {s : ℤ} (hs : s = 1 ∨ s = -1)
    {q : ℕ} (hq : 0 < q) {m n : ℕ} (hm : 0 < m) (Φ : ℝ → ℂ) :
    ordSlot s Φ m n q =
      ∑ r ∈ (m.gcd n).divisors, if r ∣ q then ordSlot s Φ 1 ((m/r)*(n/r)) (q/r) else 0 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold ordSlot
  rw [ord_density_selberg hs _ _ hm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hp := Nat.pos_of_mem_divisors hr
  obtain ⟨hrm,hrn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
  by_cases hd : r ∣ q
  · have h := argument_quotient hp hrm hrn (q/r)
    rw [Nat.mul_div_cancel' hd] at h
    rw [ite_eq_left hd,ite_eq_left hd,h]
  · rw [ite_eq_right hd,ite_eq_right hd,zero_mul]

theorem ordPair_selberg {s : ℤ} (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : 0 < a) (Φ : ℝ → ℂ) :
    SelbergRule (ordPair s a Φ) := by
  intro m n hm _
  unfold ordPair
  rw [Finset.sum_congr rfl (fun q hq => ordSlot_selberg hs ((active_mem ha m n q).mp hq).1
    (n:=n) hm Φ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hrm,hrn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
  exact multiples_sum ha (Nat.pos_of_mem_divisors hr) hrm hrn _

theorem ord_klR {s : ℤ} (hs : s = 1 ∨ s = -1) (m n q : ℕ) [NeZero q] :
    klR 1 m (s*n) q * ((1/((q:ℝ)*√(1:ℝ)):ℝ):ℂ) = klDensity (s*m) n q := by
  rw [ord_density,klR,dite_eq_right (NeZero.ne q)]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_one,ZMod.inv_one,mul_one,Real.sqrt_one,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  change kloostermanSum q _ _ * _ = _
  rw [← unitSign_val hs q, kloostermanSum_transfer_unit q (m:ZMod q) (n:ZMod q) (unitSign s q),
    mul_comm (unitSign s q : ZMod q),kloostermanSum_swap,mul_one_div]

theorem ordPair_geo {s : ℤ} (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : 0 < a)
    {Φ : ℝ → ℂ} (hΦ : ∀ t < a, Φ t = 0) (m n : ℕ) :
    ordPair s a Φ m n = geoJ s 1 m n Φ := by
  unfold geoJ
  symm
  rw [tsum_eq_sum (s:=active a m n)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have p : 0 < q := ((active_mem ha m n q).mp hq).1
    let _ : NeZero q := ⟨p.ne'⟩
    rw [ite_eq_left ⟨p.ne',Nat.coprime_one_right _⟩,Nat.cast_one,ord_klR hs,ordSlot]
    simp [xarg,argument]
  · intro q hq
    split_ifs with hp
    · have hh := lt_of_not_ge (fun h => hq ((active_mem ha m n q).mpr
        ⟨Nat.pos_of_ne_zero hp.1,h⟩))
      rw [show xarg 1 m n q = argument m n q by simp [xarg,argument],hΦ _ hh,mul_zero]
    · rfl

end UniformDivisor.Spectral
end
end

/-! ## Low Parts -/

section
/-!
Recover the original undifferentiated weight on each low mode.
This exact identity removes a loss when the longitudinal frequency is small.
The boundary calculation adapts Part034 of the Goldbach-Proofs contributors'
DeshouillersIwaniec1982AdditiveDivisor2over3 (Apache-2.0).
-/

noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Stationary DiAdditiveResearch.Signed DiAdditiveResearch.Arithmetic
open scoped ContDiff Topology ComplexConjugate

structure BoxWeight (M : ℝ) (W : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ W
  supp : ∀ x ∉ Icc (M/2) (4*M), W x = 0
  left : W (M/2) = 0
  right : W (4*M) = 0

def boxMeasure (M R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (R/2) (4*R))).prod (volume.restrict (Ioc (M/2) (4*M)))

def rawSlice (W : ℝ → ℂ) (h g a : ℕ) (k l : ℤ) (R : ℝ) (p : ℝ × ℝ) : ℂ :=
  radialTest (p.1/R)*continuousRadialCore W h g a p.1 p.2 / (((g:ℝ)*a*p.1:ℝ):ℂ) *
    eC ((-(k:ℝ)*p.2/((g:ℝ)*a))/p.1+(l:ℝ)*p.1/(a:ℝ))

def rawMode (W : ℝ → ℂ) (h g i N : ℕ) (k l : ℤ) (R : ℝ) (p : ℝ × ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*klDensity (k*((h/g:ℕ):ℤ)) l a *
    rawSlice W h g a k l R p

variable {M R : ℝ} {W : ℝ → ℂ}

set_option maxHeartbeats 650000 in
theorem raw_integrable (hW : BoxWeight M W) (h g a : ℕ) (hg : 0 < g) (ha : 0 < a)
    (hM : 0 < M) (hR : 0 < R) (k l : ℤ) :
    Integrable (rawSlice W h g a k l R) (boxMeasure M R) := by
  have hc : ContinuousOn (rawSlice W h g a k l R) (Icc (R/2) (4*R) ×ˢ Icc (M/2) (4*M)) := by
    intro p hp
    have hr : 0 < p.1 := by linarith [hp.1.1]
    have hx : 0 < p.2 := by linarith [hp.2.1]
    have hW' := hW.smooth.continuous
    have hw := w0_contDiff.continuous
    have ht := radialTest_smooth.continuous
    apply ContinuousAt.continuousWithinAt
    unfold rawSlice continuousRadialCore longitudinal eC
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => Real.log (((g:ℝ)*a)^2/(p.2+h))) p := by fun_prop (disch := positivity)
    have h₂ : ContinuousAt (fun p : ℝ × ℝ => Real.log (((g:ℝ)*p.1)^2/p.2)) p := by fun_prop (disch := positivity)
    have hc₁ := Complex.continuous_ofReal.continuousAt.comp (hw.continuousAt.comp h₁)
    have hc₂ := Complex.continuous_ofReal.continuousAt.comp (hw.continuousAt.comp h₂)
    have hc₃ : ContinuousAt (fun p : ℝ × ℝ => (-(k:ℝ)*p.2/((g:ℝ)*a))/p.1+(l:ℝ)*p.1/(a:ℝ)) p := by
      fun_prop (disch := positivity)
    have hc₄ := Complex.continuous_ofReal.continuousAt.comp hc₃
    have hp₁ : ContinuousAt (fun p : ℝ × ℝ => radialTest (p.1/R)) p :=
      ht.continuousAt.comp (continuousAt_fst.div_const _)
    have hp₂ : ContinuousAt (fun p : ℝ × ℝ => (((g:ℝ)*a*p.1:ℝ):ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_fst)
    exact ((hp₁.mul (((hW'.continuousAt.comp continuousAt_snd).mul hc₁).mul hc₂)).div hp₂
      (Complex.ofReal_ne_zero.mpr (by positivity))).mul
      ((continuousAt_const.mul hc₄).mul continuousAt_const).cexp
  have hi : IntegrableOn (rawSlice W h g a k l R) (Ioc (R/2) (4*R) ×ˢ Ioc (M/2) (4*M)) volume :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [boxMeasure,IntegrableOn,Measure.volume_eq_prod,Measure.prod_restrict] using hi

theorem rawMode_integrable (hW : BoxWeight M W) (h g i N : ℕ) (hg : 0 < g)
    (hM : 0 < M) (hR : 0 < R) (k l : ℤ) :
    Integrable (rawMode W h g i N k l R) (boxMeasure M R) :=
  integrable_finsetSum _ fun a ha =>
    (raw_integrable hW h g a hg (Finset.mem_Icc.mp ha).1 hM hR k l).const_mul _

set_option maxHeartbeats 800000 in
theorem recover_weight (hW : BoxWeight M W) (h g a : ℕ) (hg : 0 < g) (ha : 0 < a)
    (hM : 0 < M) (hR : 0 < R) (k l : ℤ) (r : ℝ) (hr : 0 < r) :
    (∫ x in M/2..4*M, radialBoundary W h g a R x r *
      eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))) =
    (2*(Real.pi:ℂ)*I*k) * ∫ x in M/2..4*M,rawSlice W h g a k l R (r,x) := by
  let q : ℝ := (g:ℝ)*a*r
  let U := continuousRadialCore W h g a r
  let D := radialTest (r/R)*eC ((l:ℝ)*r/(a:ℝ))
  have hq : 0 < q := by dsimp [q];positivity
  have hu := continuousCore_smooth hM hr h g a hg ha W hW.smooth hW.supp
  have hb := weighted_linear_boundary hq k U (hu.of_le (by decide))
    (show U (M/2)=0 by simp [U,continuousRadialCore,longitudinal,hW.left])
    (show U (4*M)=0 by simp [U,continuousRadialCore,longitudinal,hW.right])
  have eq (x : ℝ) : (-(k:ℝ)*x/((g:ℝ)*a))/r = -((k:ℝ)*x/q) := by dsimp [q];ring
  have hrw : (∫ x in M/2..4*M,rawSlice W h g a k l R (r,x)) =
      D/q * (∫ x in M/2..4*M,U x*eC (-((k:ℝ)*x/q))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    dsimp only [rawSlice]
    rw [eq, eC_add]; dsimp [U,D,q];ring
  rw [hrw,show (2*(Real.pi:ℂ)*I*k)*(D/q*(∫ x in M/2..4*M,U x*eC (-((k:ℝ)*x/q)))) =
    D * ((2*(Real.pi:ℂ)*I*k/q)*(∫ x in M/2..4*M,U x*eC (-((k:ℝ)*x/q)))) by ring,
    hb,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  dsimp only
  rw [boundary_as_core_deriv W (hW.smooth.of_le (by decide)) h g a hg ha hr hR
    (show 0 < x by linarith [hx.1]),eq,eC_add]
  dsimp [U,D];ring

set_option maxHeartbeats 800000 in
theorem recover_mode (hW : BoxWeight M W) (h g a : ℕ) (hg : 0 < g) (ha : 0 < a)
    (hM : 0 < M) (hR : 0 < R) (k l : ℤ) (hk : k ≠ 0) :
    (2*(Real.pi:ℂ)*I*k)⁻¹ * (∫ x in M/2..4*M,modeAt W h g a k l R x) =
    klDensity (k*((h/g:ℕ):ℤ)) l a * ∫ p, rawSlice W h g a k l R p ∂boxMeasure M R := by
  let _ : NeZero a := ⟨ha.ne'⟩
  have hm : M/2 ≤ 4*M := by linarith
  have hr : R/2 ≤ 4*R := by linarith
  have hp := integral_prod _ (raw_integrable hW h g a hg ha hM hR k l)
  change (∫ p, rawSlice W h g a k l R p ∂boxMeasure M R) =
    ∫ r in Ioc (R/2) (4*R), ∫ x in Ioc (M/2) (4*M), rawSlice W h g a k l R (r,x) at hp
  simp only [←intervalIntegral.integral_of_le hm,←intervalIntegral.integral_of_le hr] at hp
  simp only [modeAt,dite_eq_right ha.ne',dualMode,←positive_density_formula,density_real]
  rw [intervalIntegral.integral_const_mul,actual_boundary_swap W (hW.smooth.of_le (by decide)) h g a hg hM hR k l,hp]
  let b := 2*(Real.pi:ℂ)*I*k
  have hb : b ≠ 0 := by
    dsimp [b];exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hk)
  have he : (∫ r in R/2..4*R,∫ x in M/2..4*M,radialBoundary W h g a R x r *
      eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))) =
      b * (∫ r in R/2..4*R, ∫ x in M/2..4*M,rawSlice W h g a k l R (r,x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro r h
    rw [uIcc_of_le hr] at h
    exact recover_weight hW _ g a hg ha hM hR k l r (by linarith [h.1])
  rw [he]
  change b⁻¹ * (_ * (b * _)) = _
  rw [mul_left_comm _ b,inv_mul_cancel_left₀ hb]

theorem recover_block (hW : BoxWeight M W) (h g i N : ℕ) (hg : 0 < g)
    (hM : 0 < M) (hR : 0 < R) (k l : ℤ) (hk : k ≠ 0) :
    (2*(Real.pi:ℂ)*I*k)⁻¹ * frequencyBlock W h g i N M R k l =
      ∫ p, rawMode W h g i N k l R p ∂boxMeasure M R := by
  unfold frequencyBlock rawMode
  rw [intervalIntegral.integral_finsetSum (s:=Finset.Icc 1 N) (f:=fun (a : ℕ) x => (radialWeight i a:ℂ)*modeAt W h g a k l R x) (fun a ha =>
    (modeAt_integrable W (hW.smooth.of_le (by decide)) h g a hg (Finset.mem_Icc.mp ha).1
      hM hR k l).const_mul _), Finset.mul_sum,integral_finsetSum (Finset.Icc 1 N) (f:=fun a p => (radialWeight i a:ℂ)*klDensity (k*((h/g:ℕ):ℤ)) l a * rawSlice W h g a k l R p) (fun a ha =>
    (raw_integrable hW h g a hg (Finset.mem_Icc.mp ha).1 hM hR k l).const_mul _)]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [intervalIntegral.integral_const_mul,mul_left_comm,recover_mode hW h g a hg
    (Finset.mem_Icc.mp ha).1 hM hR k l hk,integral_const_mul,mul_assoc]

end UniformDivisor.Spectral
end
end

/-! ## Singleton -/

section
/-!
A single index and one arbitrary coefficient vector in the opposite-sign
Kuznetsov formula. We use the fixed-index mass of BlueKloostermanModulationV2
on the singleton side. The spectral pairing follows part 037 of
DeshouillersIwaniec1982AdditiveDivisor2over3 by the Goldbach-Proofs
contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Filter Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight DiAdditiveResearch.Signed
open scoped Topology ComplexConjugate

def RowEstimate (K : ℕ → ℕ → ℂ) (d : ℕ) (P L : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ d → ∀ (J : Finset ℕ) (c : ℕ → ℂ),
    (∀ n ∈ J, 0 < n ∧ (n:ℝ) ≤ P) →
    ‖∑ n ∈ J, c n * K m n‖ ≤ L * Real.sqrt (∑ n ∈ J, ‖c n‖^2)

theorem singleton_mass {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y U : ℝ) (hm : m ≠ 0), 1 ≤ y →
      (∫ r, rho y r ∂scalarMeasure (bandLaplacian (N:=1) one_pos U)
        (bandLaplacian_isSelfAdjoint (N:=1) one_pos U)
        (bandCoefficientVector (N:=1) one_pos U {m} BlueMod.FI.one (by simpa using hm)))
      ≤ C*(y^2+Real.sqrt m.natAbs)*((m.natAbs:ℝ)*y)^ε := by
  obtain ⟨C,hC,h⟩ := fiMass_fixed' ε he
  refine ⟨32*C,by positivity,?_⟩
  intro m y U hm hy
  let _ := specModel.finite 1 {m} BlueMod.FI.one U
  have m1 : 1 ≤ (m.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have ht := dyadic_maass (specModel.μ 1 {m} BlueMod.FI.one U) hy
    (Real.sqrt_nonneg (m.natAbs:ℝ)) hC.le he.le he' m1 (fun T hT => by
      simpa only [Nat.gcd_one_left,Nat.cast_one,div_one,one_mul] using h 1 m T U one_pos hm hT)
  have hneg : ∀ n ∈ ({m} : Finset ℤ), n ≠ 0 := by simpa using hm
  rw [KuzOpp.integral_band_scalar (N:=1) one_pos U _
    (bandCoefficientVector_projection one_pos U _ _ hneg) (measurable_rho y),
    ← KuzOpp.specModel_mu (R:=1) rfl one_pos _ _ hneg U]
  exact ht

open private DiAdditiveResearch.Signed.simple_cs from
  Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part037

set_option maxHeartbeats 700000 in
theorem opposite_singleton {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {a b : ℝ} (_ha : 0 < a) (g : WinTest a b)
      (v P y B : ℝ) (m : ℤ) (J : Finset ℤ) (c : ℤ → ℂ),
      m < 0 → 0 < P → 1 ≤ y → 0 ≤ B →
      (∀ n ∈ J, 0 < n ∧ (n.natAbs:ℝ) ≤ 2*P) →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      ‖∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs‖ ≤
        B*Real.sqrt (A*(y^2+Real.sqrt m.natAbs)*((m.natAbs:ℝ)*y)^ε) *
          Real.sqrt (C*(y^2+P)*((P+1)*y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨A,hA,H⟩ := singleton_mass he he'
  obtain ⟨C,hC,h⟩ := signed_soft_sieve he he'
  refine ⟨A,C,hA,hC,?_⟩
  intro a b ha g v P y B m J c hm hP hy hB hj hkernel
  let M := ({m} : Finset ℤ)
  have hM : ∀ i ∈ M, i < 0 := by simpa only [M,Finset.mem_singleton,forall_eq] using hm
  have hJ : ∀ n ∈ J, 0 < n := fun n hn => (hj n hn).1
  have hn (n : ℤ) (h : n ∈ J) : n ≠ 0 := (hJ n h).ne'
  have hneg (n : ℤ) (h : n ∈ M) : n ≠ 0 := (hM n h).ne
  have hy0 : 0 ≤ y := by linarith
  let ψ := (modulateWindow g v).physical
  have hψ : Continuous ψ := ((modulateWindow g v).physical_contDiff ha).continuous
  have Hψ : ψ = fun t : ℝ => Complex.exp (I*v*t)*g.physical t := funext (modulate_physical g v)
  have eq : (∑ i ∈ M.attach, conj (BlueMod.FI.one i) * ∑ n ∈ J.attach, c n *
      modulatedSignedSum ha g v n i (hJ n n.2).ne' (hM i i.2).ne) =
      ∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs := by
    let F (i : ℤ) := ∑ n ∈ J, c n * pair a (phaseWeight g v) i.natAbs n.natAbs
    calc
      _ = ∑ i ∈ M.attach, F i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [BlueMod.FI.one,map_one,one_mul]
        unfold F
        rw [← Finset.sum_attach J]
        exact Finset.sum_congr rfl fun (n : ↥J) _ => congrArg (fun t => c n*t)
          (pair_eq_int ha g v (hM i i.2) (hJ n n.2)).symm
      _ = _ := by rw [Finset.sum_attach];simp [M,F]
  rw [←eq]
  apply le_of_tendsto' (paired_modulated_trace ha g v J M c BlueMod.FI.one hJ hM).norm
  intro j
  have hh := DiAdditiveResearch.Signed.simple_cs (bandLaplacian (N:=1) one_pos (j:ℝ)) (bandLaplacian_isSelfAdjoint (N:=1) one_pos (j:ℝ))
    ψ hψ ha (modulateWindow g v).physical_cut hy0 hB hkernel
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) M BlueMod.FI.one hneg)
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) J c hn)
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) M BlueMod.FI.one hneg).mono (fun _ hr => hr.1))
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) J c hn).mono (fun _ hr => hr.1))
  rw [Hψ] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (H m y j hm.ne hy)) hB)
    (Real.sqrt_le_sqrt (h P y j J c hn hP hy (fun n hn => (hj n hn).2)))
    (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))


theorem combine_energies {B A C Y d m P Z U ε : ℝ} (hB : 0 ≤ B)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y) (hp : 0 < P) (hm : 0 ≤ m)
    (hd : m ≤ d) (hZ : d ≤ Z) (hz : P+1 ≤ Z) (hu : 0 ≤ U) (he : 0 ≤ ε) :
    B*Real.sqrt (A*(Y^2+Real.sqrt m)*(m*Y)^ε) *
      Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε*U) ≤
    (Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2+Real.sqrt d) * Real.sqrt (Y^2+P) *
      (Z*Y)^ε)*Real.sqrt U := by
  have h1 : 0 ≤ d := hm.trans hd
  have h2 := h1.trans hZ
  calc
    _ ≤ B*Real.sqrt (A*(Y^2+Real.sqrt d)*(Z*Y)^ε) *
        Real.sqrt (C*(Y^2+P)*(Z*Y)^ε*U) := by
      have h := hd.trans hZ
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ A*(Y^2+Real.sqrt d)),
        Real.sqrt_mul (by positivity : 0 ≤ A),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)*(Z*Y)^ε),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)),
        Real.sqrt_mul (by positivity : 0 ≤ C)]
      have h := Real.sq_sqrt (show 0 ≤ (Z*Y)^ε by positivity)
      linear_combination Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2+Real.sqrt d) *
        Real.sqrt (Y^2+P) * Real.sqrt U * h

theorem singleton_row {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (_ha : 0 < a) (g : WinTest a b) (v P y B Z : ℝ) (d : ℕ),
      0 < P → 1 ≤ y → 0 ≤ B → (d:ℝ) ≤ Z → P+1 ≤ Z →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      RowEstimate (pair a (phaseWeight g v)) d P
        (C * B * Real.sqrt (y^2+Real.sqrt d) * Real.sqrt (y^2+P) * (Z*y)^ε) := by
  obtain ⟨A,C,hA,hC,H⟩ := opposite_singleton he he'
  refine ⟨Real.sqrt A*Real.sqrt C,by positivity,?_⟩
  intro a b ha g v P y B Z d hp hy hb hd hz hψ m hm hmd J c hj
  let J' := J.image (fun n : ℕ => (n:ℤ))
  let c' := fun n : ℤ => c n.natAbs
  have hj' (n : ℤ) (hn : n ∈ J') : 0 < n ∧ (n.natAbs:ℝ) ≤ 2*P := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨p,q⟩ := hj k hk
    exact ⟨by exact_mod_cast p,(by simpa only [Int.natAbs_natCast] using (q.trans (show P ≤ 2*P by linarith)))⟩
  have h := H ha g v P y B (-(m:ℤ)) J' c' (by omega) hp hy hb hj' hψ
  have inj : Set.InjOn (fun n : ℕ => (n:ℤ)) J := fun _ _ _ _ h => Int.ofNat_inj.mp h
  unfold J' c' at h
  rw [Finset.sum_image inj,Finset.sum_image inj] at h
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at h
  exact h.trans (combine_energies hb hA hC (one_pos.trans_le hy) hp (Nat.cast_nonneg _)
    (by exact_mod_cast hmd) hd hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) he.le)

end UniformDivisor.Spectral
end
end

/-! ## Column Energy -/

section
/-!
Bound the energy of a product coefficient after Selberg's identity.
The fiber above a fixed output is contained in the factorizations of
one positive integer. The loss in squared norm is one divisor function.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Finset

def DivisorCost (Z T : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Z → (n.divisors.card:ℝ) ≤ T

def energy {ι : Type*} (S : Finset ι) (c : ι → ℂ) := ∑ i ∈ S, ‖c i‖^2

theorem energy_nonneg {ι : Type*} (S : Finset ι) (c : ι → ℂ) : 0 ≤ energy S c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_energy {ι : Type*} (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, c i‖^2 ≤ S.card * energy S c := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2)
  simpa [energy] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖c i‖)

theorem group_row {ι : Type*} {K : ℕ → ℕ → ℂ} {d : ℕ} {P L T : ℝ}
    (h : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T)
    {m : ℕ} (hm : 0 < m) (hmd : m ≤ d) (S : Finset ι) (c : ι → ℂ) (f : ι → ℕ)
    (hr : ∀ i ∈ S, 0 < f i ∧ (f i:ℝ) ≤ P)
    (hc : ∀ j ∈ S.image f, ((S.filter fun i => f i = j).card:ℝ) ≤ T) :
    ‖∑ i ∈ S, c i * K m (f i)‖ ≤ L * √T * √(energy S c) := by
  let J := S.image f
  let w (j : ℕ) := ∑ i ∈ S with f i = j, c i
  have hj : ∀ i ∈ S, f i ∈ J := fun i hi => Finset.mem_image_of_mem f hi
  have hj' (j : ℕ) (h : j ∈ J) : 0 < j ∧ (j:ℝ) ≤ P := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact hr i hi
  have eq : ∑ i ∈ S, c i * K m (f i) = ∑ j ∈ J, w j * K m j := by
    rw [←Finset.sum_fiberwise_of_maps_to hj (fun i => c i * K m (f i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have e : (∑ j ∈ J, ‖w j‖^2) ≤ T * energy S c := by
    unfold energy
    rw [←Finset.sum_fiberwise_of_maps_to hj (fun i => ‖c i‖^2),Finset.mul_sum]
    refine Finset.sum_le_sum fun j ht => ?_
    exact (sum_energy _ c).trans (mul_le_mul_of_nonneg_right (hc j ht) (energy_nonneg _ c))
  rw [eq,mul_assoc,← Real.sqrt_mul hT]
  exact (h m hm hmd J w hj').trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e) hL)

theorem pair_energy {S : Finset (ℕ × ℕ)} {M N : Finset ℕ} (hs : S ⊆ M ×ˢ N)
    (b c : ℕ → ℂ) : energy S (fun p => b p.1 * c p.2) ≤ energy M b * energy N c := by
  unfold energy
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_product,Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by simp only [Finset.mul_sum,norm_mul,mul_pow]

theorem product_fiber {S : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {D : ℕ} {T Z : ℝ}
    (hc : DivisorCost Z T)
    (hs : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ (p.1:ℝ)*p.2 ≤ Z ∧ p.1*p.2 = D*f p) :
    ∀ j ∈ S.image f, ((S.filter fun p => f p = j).card:ℝ) ≤ T := by
  intro j hj
  obtain ⟨⟨m,n⟩,h,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hm,hn,hz,he⟩ := hs (m,n) h
  have e (p : ℕ × ℕ) (hp : p ∈ S.filter fun p => f p = f (m,n)) :
      0 < p.1 ∧ p.1*p.2 = m*n := by
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,_,_,h⟩ := hs _ ht
    exact ⟨hu,h.trans (by rw [hp];exact he.symm)⟩
  have pos : 0 < m*n := Nat.mul_pos hm hn
  have nle : (S.filter fun p => f p = f (m,n)).card ≤ (m*n).divisors.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(e p hp).2.symm⟩,pos.ne'⟩
    · intro p hp q hq e1
      have t := (e p hp).2.trans (e q hq).2.symm
      change p.1=q.1 at e1
      rw [←e1] at t
      exact Prod.ext e1 (Nat.eq_of_mul_eq_mul_left (e p hp).1 t)
  exact (Nat.cast_le.mpr nle).trans (hc _ pos (by rw [Nat.cast_mul];exact hz))

def selected (d r u : ℕ) (M N : Finset ℕ) :=
  (M ×ˢ N).filter fun p => u ∣ colIndex d r p.1 p.2

theorem grouped_column {K : ℕ → ℕ → ℂ} {d r u : ℕ} {P L T Z : ℝ}
    (hh : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T) (hc : DivisorCost Z T)
    (hd : 0 < d) (hu : u ∣ rowIndex d r)
    (M N : Finset ℕ) (b c : ℕ → ℂ)
    (hm : ∀ m ∈ M, 0 < m ∧ d ∣ m ∧ r ∣ m) (hn : ∀ n ∈ N, 0 < n ∧ r ∣ n)
    (hp : ∀ m ∈ M, ∀ n ∈ N, (m:ℝ)*n ≤ Z ∧ (m:ℝ)*n ≤ d*P) :
    ‖∑ m ∈ M, ∑ n ∈ N, (b m*c n) *
      (if u ∣ colIndex d r m n then K (rowIndex d r/u) (colIndex d r m n/u) else 0)‖ ≤
    L * √T * √(energy M b) * √(energy N c) := by
  let S := selected d r u M N
  let f (p : ℕ × ℕ) := colIndex d r p.1 p.2/u
  let w (p : ℕ × ℕ) := b p.1*c p.2
  let a := rowIndex d r/u
  have ha : 0 < a := pos_quotient (rowIndex_pos hd r) hu
  have hle : a ≤ d := Nat.le_of_dvd hd (dvd_trans (Nat.div_dvd_of_dvd hu) (rowIndex_dvd d r))
  have eq : (∑ m ∈ M, ∑ n ∈ N, (b m*c n) *
      (if u ∣ colIndex d r m n then K (rowIndex d r/u) (colIndex d r m n/u) else 0)) =
      ∑ p ∈ S, w p * K a (f p) := by
    unfold S selected w a f
    rw [Finset.sum_filter,Finset.sum_product]
    simp only [mul_ite,mul_zero]
  have hsub : S ⊆ M ×ˢ N := Finset.filter_subset .. 
  have range (p : ℕ × ℕ) (h : p ∈ S) : 0 < f p ∧ (f p:ℝ) ≤ P := by
    obtain ⟨i,j⟩ := Finset.mem_product.mp (hsub h)
    obtain ⟨m0,md,mr⟩ := hm _ i
    obtain ⟨n0,nr⟩ := hn _ j
    refine ⟨pos_quotient (colIndex_pos m0 n0 hd md mr nr) (Finset.mem_filter.mp h).2,?_⟩
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : 0 < (d:ℝ))
    exact (show (d:ℝ)*f p ≤ (p.1:ℝ)*p.2 by
      exact_mod_cast (Nat.mul_le_mul_left d (Nat.div_le_self ..)).trans
        (colIndex_le (n:=p.2) m0 hd md mr)).trans (hp _ i _ j).2
  have product (p : ℕ × ℕ) (h : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ (p.1:ℝ)*p.2 ≤ Z ∧ p.1*p.2 = (r*r*rowIndex d r*u)*f p := by
    obtain ⟨i,j⟩ := Finset.mem_product.mp (hsub h)
    obtain ⟨m0,md,mr⟩ := hm _ i
    obtain ⟨n0,nr⟩ := hn _ j
    refine ⟨m0,n0,(hp _ i _ j).1,?_⟩
    unfold f
    rw [mul_assoc _ u,Nat.mul_div_cancel' (Finset.mem_filter.mp h).2,mul_assoc _ (rowIndex d r),
      colIndex_product hd md mr,mul_mul_mul_comm r r,Nat.mul_div_cancel' mr,Nat.mul_div_cancel' nr]
  rw [eq,mul_assoc (L*_ ),←Real.sqrt_mul (energy_nonneg M b)]
  exact (group_row hh hL hT ha hle S w f range (product_fiber hc product)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pair_energy hsub b c)) (by positivity))

end UniformDivisor.Spectral
end
end

/-! ## Sparse Sieve -/

section
/-!
Apply a fixed-index spectral estimate to a rectangle supported on
multiples of d on one axis. The common-divisor sum is controlled by
Cauchy–Schwarz over its restrictions of the two coefficient vectors.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Finset ArithmeticFunction

def multiples (M : Finset ℕ) (r : ℕ) := M.filter fun m => r ∣ m

theorem sum_multiples (M R : Finset ℕ) (b : ℕ → ℂ) {Z T : ℝ} (hc : DivisorCost Z T)
    (hm : ∀ m ∈ M, 0 < m ∧ (m:ℝ) ≤ Z) :
    ∑ r ∈ R, energy (multiples M r) b ≤ T * energy M b := by
  unfold energy multiples
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun m h => ?_
  obtain ⟨p,q⟩ := hm m h
  have sub : R.filter (fun r => r ∣ m) ⊆ m.divisors :=
    fun _ hr => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr).2,p.ne'⟩
  have cap := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (hc _ p q)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right cap (sq_nonneg _)

theorem common_energy (M N R : Finset ℕ) (b c : ℕ → ℂ) {Z T : ℝ} (hc : DivisorCost Z T)
    (ht : 0 ≤ T)
    (hm : ∀ m ∈ M, 0 < m ∧ (m:ℝ) ≤ Z) (hn : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ Z) :
    (∑ r ∈ R, √(energy (multiples M r) b) * √(energy (multiples N r) c)) ≤
    T * (√(energy M b)*√(energy N c)) := by
  apply (Real.sum_sqrt_mul_sqrt_le R (fun r => energy_nonneg (multiples M r) b)
    (fun r => energy_nonneg (multiples N r) c)).trans
  refine (mul_le_mul (Real.sqrt_le_sqrt (sum_multiples M R b hc hm))
    (Real.sqrt_le_sqrt (sum_multiples N R c hc hn)) (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul ht,Real.sqrt_mul ht,mul_mul_mul_comm,Real.mul_self_sqrt ht]

theorem separate_divisors (M N : Finset ℕ) (hm : ∀ m ∈ M, 0 < m)
    (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ m ∈ M, ∑ n ∈ N, ∑ r ∈ (m.gcd n).divisors, f r m n) =
    ∑ r ∈ M.biUnion Nat.divisors, ∑ m ∈ multiples M r, ∑ n ∈ multiples N r, f r m n := by
  let R := M.biUnion Nat.divisors
  have cut (m : ℕ) (h : m ∈ M) (n : ℕ) :
      (m.gcd n).divisors = R.filter fun r => r ∣ m ∧ r ∣ n := by
    ext r
    have hp := hm m h
    have g := Nat.gcd_pos_of_pos_left n hp
    rw [Nat.mem_divisors,Finset.mem_filter,Nat.dvd_gcd_iff]
    exact ⟨fun z => ⟨Finset.mem_biUnion.mpr ⟨m,h,Nat.mem_divisors.mpr ⟨z.1.1,hp.ne'⟩⟩,z.1⟩,
      fun z => ⟨z.2,g.ne'⟩⟩
  calc
    _ = ∑ p ∈ M ×ˢ N, ∑ r ∈ R, if r ∣ p.1 ∧ r ∣ p.2 then f r p.1 p.2 else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m h => Finset.sum_congr rfl fun n _ => ?_
      rw [cut m h n,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have eq : (M ×ˢ N).filter (fun p => r ∣ p.1 ∧ r ∣ p.2) = multiples M r ×ˢ multiples N r := by
        ext p
        simp only [multiples,Finset.mem_filter,Finset.mem_product]
        tauto
      rw [← Finset.sum_filter,eq,Finset.sum_product]

theorem common_block {K : ℕ → ℕ → ℂ} {d r : ℕ} {P L T Z : ℝ}
    (hs : SelbergRule K) (hh : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : DivisorCost Z T) (hd : 0 < d) (hdz : (d:ℝ) ≤ Z)
    (M N : Finset ℕ) (b c : ℕ → ℂ)
    (hm : ∀ m ∈ M, 0 < m ∧ d ∣ m ∧ r ∣ m) (hn : ∀ n ∈ N, 0 < n ∧ r ∣ n)
    (hp : ∀ m ∈ M, ∀ n ∈ N, (m:ℝ)*n ≤ Z ∧ (m:ℝ)*n ≤ d*P) :
    ‖∑ m ∈ M, ∑ n ∈ N, (b m*c n) * K 1 ((m/r)*(n/r))‖ ≤
    (T*(L*√T))*(√(energy M b)*√(energy N c)) := by
  let U := (rowIndex d r).divisors
  let G (u m n : ℕ) :=
    if u ∣ colIndex d r m n then K (rowIndex d r/u) (colIndex d r m n/u) else 0
  let F (u : ℕ) := ∑ m ∈ M, ∑ n ∈ N, (b m*c n)*G u m n
  have eq : (∑ m ∈ M, ∑ n ∈ N, (b m*c n) * K 1 ((m/r)*(n/r))) =
      ∑ u ∈ U, (moebius u:ℂ)*F u := by
    unfold F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s:=U)]
    refine Finset.sum_congr rfl fun m h => ?_
    rw [Finset.sum_comm (s:=U)]
    refine Finset.sum_congr rfl fun n k => ?_
    obtain ⟨m0,md,mr⟩ := hm _ h
    obtain ⟨n0,nr⟩ := hn _ k
    rw [move_factor hs m0 n0 hd md mr nr,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ (G u m n)
  have cap : (U.card:ℝ) ≤ T :=
    hc _ (rowIndex_pos hd r) ((Nat.cast_le.mpr (Nat.le_of_dvd hd (rowIndex_dvd d r))).trans hdz)
  let E := L*√T*√(energy M b)*√(energy N c)
  have he : 0 ≤ E := by unfold E;positivity
  have row (u : ℕ) (hu : u ∈ U) : ‖(moebius u:ℂ)*F u‖ ≤ E := by
    have hμ : ‖(moebius u:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (abs_moebius_le_one (n:=u))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
      (grouped_column hh hL hT hc hd (Nat.dvd_of_mem_divisors hu) M N b c hm hn hp)
  rw [eq]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum row).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right cap he).trans_eq (by unfold E;ring)

theorem sparse_sieve {K : ℕ → ℕ → ℂ} {d : ℕ} {P L T Z : ℝ}
    (hs : SelbergRule K) (hh : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : DivisorCost Z T) (hd : 0 < d) (hdz : (d:ℝ) ≤ Z)
    (M N : Finset ℕ) (b c : ℕ → ℂ)
    (hm : ∀ m ∈ M, 0 < m ∧ (m:ℝ) ≤ Z ∧ d ∣ m)
    (hn : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ Z)
    (hp : ∀ m ∈ M, ∀ n ∈ N, (m:ℝ)*n ≤ Z ∧ (m:ℝ)*n ≤ d*P) :
    ‖∑ m ∈ M, b m * ∑ n ∈ N, c n * K m n‖ ≤
    T^2*√T*L * √(energy M b) * √(energy N c) := by
  let R := M.biUnion Nat.divisors
  have hm' (m : ℕ) (h : m ∈ M) := (hm m h).1
  have eq : (∑ m ∈ M, b m * ∑ n ∈ N, c n * K m n) =
      ∑ r ∈ R, ∑ m ∈ multiples M r, ∑ n ∈ multiples N r, (b m*c n)*K 1 ((m/r)*(n/r)) := by
    rw [← separate_divisors M N hm' (fun r m n => (b m*c n)*K 1 ((m/r)*(n/r)))]
    refine Finset.sum_congr rfl fun m h => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n k => ?_
    rw [hs _ _ (hm' m h) (hn _ k).1,←mul_assoc,Finset.mul_sum]
  let A := T*(L*√T)
  have hA : 0 ≤ A := by unfold A;positivity
  have row (r : ℕ) (_ : r ∈ R) :
      ‖∑ m ∈ multiples M r, ∑ n ∈ multiples N r, (b m*c n)*K 1 ((m/r)*(n/r))‖ ≤
      A * (√(energy (multiples M r) b)*√(energy (multiples N r) c)) := by
    refine common_block hs hh hL hT hc hd hdz _ _ b c ?_ ?_ ?_
    · intro m h
      obtain ⟨p,v⟩ := Finset.mem_filter.mp h
      exact ⟨hm' _ p,(hm _ p).2.2,v⟩
    · intro n h
      obtain ⟨p,v⟩ := Finset.mem_filter.mp h
      exact ⟨(hn _ p).1,v⟩
    · exact fun m i n j => hp m (Finset.mem_filter.mp i).1 n (Finset.mem_filter.mp j).1
  rw [eq]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum row).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (common_energy M N R b c hc hT
    (fun m h => ⟨hm' _ h,(hm _ h).2.1⟩) hn) hA).trans_eq (by unfold A;ring)

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Post -/

section
/-!
Both signs in the fixed-index Kuznetsov inequality. The physical
support here is slightly wider, and the coefficient set need not
be an interval. Adapted from BlueKloostermanModulationV2 packs 11
and 63, Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set BlueMod.FI
open scoped ContDiff

def long_OppPost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 1 ≤ y0 → TestClass y0 128 N φ →
    (∀ U : ℝ, massM Mo R {-(m : ℤ)} one U y0 ≤ ΛM) →
    (∀ U : ℝ, massM Mo R (jSet I) (jCoef b) U y0 ≤ ΛV) →
    ‖geo (-1) R m I b φ‖ ≤ K * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV

def long_SamePost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 1 ≤ y0 → TestClass y0 128 N φ →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R {(m : ℤ)} one U y0 + massH Mo R {(m : ℤ)} one Kh y0 ≤ ΛM) →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R (jSet I) (jCoef b) U y0 + massH Mo R (jSet I) (jCoef b) Kh y0 ≤ ΛV) →
    ‖geo 1 R m I b φ‖ ≤ K * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV

lemma long_testClass_dil {y0 N lam : ℝ} {φ : ℝ → ℂ} (hlam : 0 < lam) (hφ : TestClass y0 128 N φ) :
    TestClass (lam * y0) 128 (N / lam) (dil lam φ) := by
  obtain ⟨hs, hsupp, hb⟩ := hφ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_const.mul (hs.comp (contDiff_id.div_const lam))
  · intro x hx
    have hx' : φ (x / lam) ≠ 0 := by
      intro h; apply hx; simp [dil, h]
    obtain ⟨h1, h2⟩ := hsupp hx'
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc lam * y0 / 128 = lam * (y0 / 128) := by ring
        _ ≤ x := this
    · have := mul_le_mul_of_nonneg_left h2 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc x ≤ lam * (128 * y0) := this
        _ = 128 * (lam * y0) := by ring
  · intro a ha x
    rw [euler_dil, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / lam * ‖euler a φ (x / lam)‖ ≤ 1 / lam * N :=
          mul_le_mul_of_nonneg_left (hb a ha _) (by positivity)
      _ = N / lam := by ring

lemma long_dil_mult_bound {F : (ℝ → ℂ) → ℝ → ℂ} {KB y0 N : ℝ} {φ : ℝ → ℂ} (hKB : 0 < KB) (hy0 : 1 ≤ y0)
    (hφ : TestClass y0 128 N φ)
    (hB : ∀ (y0' N' : ℝ) (ψ : ℝ → ℂ), 1 ≤ y0' → TestClass y0' 128 N' ψ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖F ψ r‖ ≤ KB * N' / y0' * rho y0' r) :
    ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r →
      ‖F (dil lam φ) r‖ ≤ KB * N / y0 * lam ^ 6 * rho y0 r := by
  intro lam hlam r hr
  have hl0 : 0 < lam := by linarith
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have hT := long_testClass_dil hl0 hφ
  have h1 := hB (lam * y0) (N / lam) (dil lam φ) (by nlinarith) hT r hr
  have h2 := rho_dil hy00 hlam r
  have hr0 := rho_nonneg hy00.le r
  have hc : 0 ≤ KB * (N / lam) / (lam * y0) := by positivity
  have e : KB * (N / lam) / (lam * y0) * (lam ^ 3 * rho y0 r) = KB * N / y0 * lam * rho y0 r := by
    field_simp
  have hlam6 : lam ≤ lam ^ 6 := by
    calc lam = lam ^ 1 := (pow_one lam).symm
      _ ≤ lam ^ 6 := pow_le_pow_right₀ hlam (by norm_num)
  have hK0 : 0 ≤ KB * N / y0 * rho y0 r := by positivity
  calc ‖F (dil lam φ) r‖ ≤ KB * (N / lam) / (lam * y0) * rho (lam * y0) r := h1
    _ ≤ KB * (N / lam) / (lam * y0) * (lam ^ 3 * rho y0 r) := mul_le_mul_of_nonneg_left h2 hc
    _ = KB * N / y0 * lam * rho y0 r := e
    _ ≤ KB * N / y0 * lam ^ 6 * rho y0 r := by nlinarith

theorem long_oppPost_of (Mo : SpecModel) (hK : KuzOppCS Mo) : long_OppPost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KB, hKB0, hB⟩ := fiBessel_opp 128 (by norm_num)
  refine ⟨K * KB, by positivity, ?_⟩
  intro R m I b φ y0 N ΛM ΛV hR hm hI hy0 hφ hM hV
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have key := hKz R m I b φ (rho y0) (KB * N / y0) ΛM ΛV hR hm hI hφ.1
    ⟨y0 / 128, 128 * y0, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (by positivity) (long_dil_mult_bound hKB0 hy0 hφ hB) hM hV
  calc ‖geo (-1) R m I b φ‖ ≤ K * (KB * N / y0) * Real.sqrt ΛM * Real.sqrt ΛV := key
    _ = K * KB * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

theorem long_samePost_of_cs (Mo : SpecModel) (hK : KuzSameCS Mo) : long_SamePost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KS, hKS0, hS⟩ := fiBessel_same 128 (by norm_num)
  obtain ⟨KH, hKH0, hH⟩ := fiBessel_hol 128 (by norm_num)
  refine ⟨K * (KS + KH), by positivity, ?_⟩
  intro R m I b φ y0 N ΛM ΛV hR hm hI hy0 hφ hM hV
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have hM1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ one 0 hy00.le)) (hM U 0)
  have hV1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ _ 0 hy00.le)) (hV U 0)
  have hM2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R {(m : ℤ)} one k ≤ ΛM := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ one 0 hy00.le)) (hM 0 Kh)
  have hV2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R (jSet I) (jCoef b) k ≤ ΛV := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ _ 0 hy00.le)) (hV 0 Kh)
  have key := hKz R m I b φ (rho y0) (fun k : ℕ => wdec y0 k) (KS * N / y0) (KH * N / y0) ΛM ΛV ΛM ΛV hR hm hI hφ.1
    ⟨y0 / 128, 128 * y0, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (fun k => wdec_nonneg hy00.le _ (Nat.cast_nonneg k))
    (fun k => wdec_le_one hy00.le _ (Nat.cast_nonneg k)) (by positivity) (by positivity)
    (long_dil_mult_bound hKS0 hy0 hφ hS)
    (fun k hk => hH y0 N φ hy0 hφ k hk) hM1 hV1 hM2 hV2
  calc ‖geo 1 R m I b φ‖
      ≤ K * (KS * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV + KH * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV) := key
    _ = K * (KS + KH) * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

end UniformDivisor.Spectral
end
end

/-! ## Signed Row -/

section
/-!
A sparse-row Kuznetsov inequality for opposite signs.
The negative indices have a common divisor d. Their usual length Q
is replaced by √d, while the positive length P becomes 4PQ/d.
-/
noncomputable section
namespace UniformDivisor.Spectral
open DiAdditiveResearch.Signed Real Complex Set BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate

theorem sparse_int {K : ℕ → ℕ → ℂ} {d : ℕ} {P L T Z : ℝ}
    (hs : SelbergRule K) (hh : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : DivisorCost Z T) (hd : 0 < d) (hdz : (d:ℝ) ≤ Z)
    (M N : Finset ℤ) (b c : ℤ → ℂ)
    (hm : ∀ m ∈ M, m < 0 ∧ (m.natAbs:ℝ) ≤ Z ∧ d ∣ m.natAbs)
    (hn : ∀ n ∈ N, 0 < n ∧ (n.natAbs:ℝ) ≤ Z)
    (hp : ∀ m ∈ M, ∀ n ∈ N, (m.natAbs:ℝ)*n.natAbs ≤ Z ∧ (m.natAbs:ℝ)*n.natAbs ≤ d*P) :
    ‖∑ m ∈ M, conj (b m) * ∑ n ∈ N, c n * K m.natAbs n.natAbs‖ ≤
    T^2*√T*L * √(energy M b) * √(energy N c) := by
  let U := M.image Int.natAbs
  let V := N.image Int.natAbs
  let b' (m : ℕ) := conj (b (-(m:ℤ)))
  let c' (n : ℕ) := c (n:ℤ)
  have em (m : ℤ) (h : m ∈ M) : -(m.natAbs:ℤ) = m := by have := (hm m h).1;omega
  have en (n : ℤ) (h : n ∈ N) : (n.natAbs:ℤ) = n := Int.natAbs_of_nonneg (hn _ h).1.le
  have im : InjOn Int.natAbs (M:Set ℤ) := fun m h i k e => by
    rw [← em m h,← em i k,e]
  have jn : InjOn Int.natAbs (N:Set ℤ) := fun n h i k e => by
    rw [← en n h,← en i k,e]
  have hu (m : ℕ) (h : m ∈ U) : 0 < m ∧ (m:ℝ) ≤ Z ∧ d ∣ m := by
    obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Int.natAbs_pos.mpr (hm _ k).1.ne,(hm _ k).2⟩
  have hv (n : ℕ) (h : n ∈ V) : 0 < n ∧ (n:ℝ) ≤ Z := by
    obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Int.natAbs_pos.mpr (hn _ k).1.ne',(hn _ k).2⟩
  have t := sparse_sieve hs hh hL hT hc hd hdz U V b' c' hu hv (by
    intro m i n k
    obtain ⟨m,l,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨n,j,rfl⟩ := Finset.mem_image.mp k
    exact hp _ l _ j)
  have eu : energy U b' = energy M b := by
    unfold energy U b'
    rw [Finset.sum_image im]
    exact Finset.sum_congr rfl fun m h => by rw [em m h,RCLike.norm_conj]
  have ev : energy V c' = energy N c := by
    unfold energy V c'
    rw [Finset.sum_image jn]
    exact Finset.sum_congr rfl fun n h => by rw [en n h]
  rw [eu,ev] at t
  apply le_trans _ t
  apply le_of_eq
  apply congrArg norm
  unfold U V b' c'
  rw [Finset.sum_image im]
  refine Finset.sum_congr rfl fun m h => ?_
  rw [em m h,Finset.sum_image jn]
  congr 1
  exact Finset.sum_congr rfl fun n k => by rw [en n k]

theorem sparse_power {P Q y ε : ℝ} (hp : 0 < P) (hq : 0 < Q) (hy : 1 ≤ y)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ((4*(Q+1)*(P+1)*y)^(ε/8))^4 ≤
      4 * √(((Q+1)*y)^ε) * √(((P+1)*y)^ε) := by
  have y0 := one_pos.trans_le hy
  have p1 : 1 ≤ 4*(Q+1)*(P+1)*y := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith)) (by linarith)) hy
  rw [←Real.rpow_mul_natCast (by positivity),show (ε/8)*(4:ℕ) = ε/2 by push_cast;ring]
  have h4 : (4:ℝ)^(ε/2) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by linarith : ε/2 ≤ 1)).trans_eq (Real.rpow_one _)
  have hi : 4*(Q+1)*(P+1)*y ≤ 4*((Q+1)*y)*((P+1)*y) := by
    refine (le_mul_of_one_le_right (by positivity) hy).trans_eq ?_
    ring
  have hs (a : ℝ) (ha : 0 ≤ a) : a^(ε/2) = √(a^ε) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha];congr 1;ring
  apply (Real.rpow_le_rpow (zero_le_one.trans p1) hi (by positivity : 0 ≤ ε/2)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    hs ((Q+1)*y) (by positivity),hs ((P+1)*y) (by positivity)]
  gcongr

theorem spectral_product {C A F G Q P U V B y ε : ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hp : 0 < P) (hq : 0 < Q) (hy : 1 ≤ y) (hb : 0 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1/2)
    (t : ℝ) (ht : t = (4*(Q+1)*(P+1)*y)^(ε/8)) (ht1 : 1 ≤ A*t) :
    (A*t)^2 * √(A*t) * (C*B*√F*√G*t) * √U * √V ≤
    B*√((4*A^3*C)*F*((Q+1)*y)^ε*U) * √((4*A^3*C)*G*((P+1)*y)^ε*V) := by
  have t0 : 0 ≤ t := by rw [ht];positivity
  have hroot : √(A*t) ≤ A*t := Real.sqrt_le_iff.mpr
    ⟨by positivity,le_self_pow₀ ht1 (by decide)⟩
  calc
    _ ≤ (A*t)^2 * (A*t) * (C*B*√F*√G*t) * √U * √V := by gcongr
    _ = (A^3*C*B*√F*√G*√U*√V)*t^4 := by ring
    _ ≤ (A^3*C*B*√F*√G*√U*√V)*(4 * √(((Q+1)*y)^ε) * √(((P+1)*y)^ε)) :=
      mul_le_mul_of_nonneg_left (ht ▸ sparse_power hp hq hy he he') (by positivity)
    _ = _ := by
      have y0 := one_pos.trans_le hy
      let D := 4*A^3*C
      have hD : 0 ≤ D := by unfold D;positivity
      change _ = B*√(D*F*((Q+1)*y)^ε*U) * √(D*G*((P+1)*y)^ε*V)
      rw [Real.sqrt_mul (by positivity : 0 ≤ D*F*((Q+1)*y)^ε),
        Real.sqrt_mul (by positivity : 0 ≤ D*F),Real.sqrt_mul hD,
        Real.sqrt_mul (by positivity : 0 ≤ D*G*((P+1)*y)^ε),
        Real.sqrt_mul (by positivity : 0 ≤ D*G),Real.sqrt_mul hD]
      have h : √D ^2 = 4*A^3*C := Real.sq_sqrt hD
      linear_combination -B*√F*√G*√U*√V*√(((Q+1)*y)^ε)*√(((P+1)*y)^ε)*h


theorem sparse_ranges {P Q : ℝ} {D : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D)
    (hd : (D:ℝ) ≤ 2*Q) :
    let Z := 4*(Q+1)*(P+1)
    1 ≤ Z ∧ 2*P ≤ Z ∧ 2*Q ≤ Z ∧ 4*P*Q ≤ Z ∧
      4*P*Q/D + 1 ≤ Z ∧ (D:ℝ) ≤ Z ∧ (D:ℝ)*(4*P*Q/D) = 4*P*Q := by
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hdp := one_pos.trans_le hd1
  have hu : 4*P*Q/D ≤ 4*P*Q := div_le_self (by positivity) hd1
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,mul_div_cancel₀ _ hdp.ne'⟩ <;> nlinarith

set_option maxHeartbeats 900000 in
theorem sparse_geometric_bound {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v P Q y B : ℝ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0) (D : ℕ),
      0 < D → (D:ℝ) ≤ 2*Q → (∀ m ∈ M, D ∣ m.natAbs) →
      0 < P → 0 < Q → 1 ≤ y → 0 ≤ B →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
        B*√(C*(y^2+√D)*((Q+1)*y)^ε * ∑ m ∈ M, ‖d m‖^2) *
          √(C*(y^2+4*P*Q/D)*((P+1)*y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  have he0 : 0 < ε/8 := by positivity
  obtain ⟨C,hC,H⟩ := singleton_row he0 (by linarith)
  obtain ⟨G,hG,τ⟩ := tau_bound he0
  let A := 1+G
  have hA : 1 ≤ A := le_add_of_nonneg_right hG.le
  have hA' := one_pos.trans_le hA
  refine ⟨4*A^3*C,by positivity,?_⟩
  intro a b ha g v P Q y B J M c d hJ hM D hD hd hdiv hP hQ hy hB hj hm hψ
  let Z := 4*(Q+1)*(P+1)
  let t := (Z*y)^(ε/8)
  obtain ⟨z1,zp,zq,zr,zx,zd,ze⟩ := sparse_ranges hP hQ hD hd
  have z0 : 0 < Z := one_pos.trans_le z1
  have y0 := one_pos.trans_le hy
  have t1 : 1 ≤ t := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le z1 hy) he0.le
  have t0 := one_pos.trans_le t1
  have ct : DivisorCost Z (A*t) := by
    intro n hn hu
    apply (τ n hn).trans
    exact mul_le_mul (le_add_of_nonneg_left one_pos.le)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu.trans (le_mul_of_one_le_right z0.le hy)) he0.le)
      (by positivity) hA'.le
  have pos : 0 < 4*P*Q/D := by positivity
  have Hrow := H ha g v _ y B Z D pos hy hB zd zx hψ
  have s := sparse_int (pair_selberg ha _) Hrow (by positivity) (by positivity) ct hD zd M J d c
    (fun m h => ⟨hM _ h,(hm _ h).trans zq,hdiv _ h⟩) (fun n h => ⟨hJ _ h,(hj _ h).trans zp⟩)
    (fun m i n j => by
      have l : (m.natAbs:ℝ)*n.natAbs ≤ 4*P*Q :=
        (mul_le_mul (hm m i) (hj n j) (by positivity) (by positivity)).trans_eq (by ring)
      exact ⟨l.trans zr,l.trans_eq ze.symm⟩)
  have eq : (∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
      modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne) =
      ∑ m ∈ M, conj (d m) * ∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs := by
    rw [←Finset.sum_attach M]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [←Finset.sum_attach J]
    exact congrArg (fun z => conj (d m)*z) (Finset.sum_congr rfl fun (n : ↥J) _ =>
      congrArg (fun z => c n*z) (pair_eq_int ha g v (hM m m.2) (hJ n n.2)).symm)
  rw [eq]
  exact s.trans (spectral_product hC.le hA'.le (by positivity) (by positivity)
    hP hQ hy hB he he' t rfl (one_le_mul_of_one_le_of_one_le hA t1))

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Row -/

section
/-!
An ordinary-cusp bilinear estimate for either sign. The column index
arises as a product after applying the Selberg identity.
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set BlueMod.FI Real

set_option maxHeartbeats 1000000 in
theorem ordinary_row {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (Φ : ℝ → ℂ) (P y B Z : ℝ) (d : ℕ),
      0 < P → 1 ≤ y → (d:ℝ) ≤ Z → P+1 ≤ Z →
      (∀ t < a, Φ t = 0) → TestClass y 128 B Φ →
      RowEstimate (ordPair s a Φ) d P
        (C * (B/y) * √(y^2+√d) * √(y^2+P) * (Z*y)^ε) := by
  obtain ⟨O,hO,o⟩ := long_oppPost_of _ kuzOpp_cs
  obtain ⟨S,hS,same⟩ := long_samePost_of_cs _ fiInverse_cs
  obtain ⟨A,hA,a⟩ := mside_maass he he'
  obtain ⟨C,hC,c⟩ := mside_hol he he'
  obtain ⟨D,hD,d⟩ := jside_maass he he'
  obtain ⟨E,hE,e⟩ := jside_hol he he'
  refine ⟨√(A+C)*√(D+E)*(O+S),by positivity,?_⟩
  intro l hl s hs Φ P y B Z t hp hy ht hz hΦ hT m hm hmt J b hj
  have y0 := one_pos.trans_le hy
  have hB := testClass_N_nonneg hT
  have hi (n : ℕ) (hn : n ∈ J) : 0 < n ∧ (n:ℝ) ≤ 2*P :=
    ⟨(hj n hn).1,(hj n hn).2.trans (by linarith)⟩
  have hj0 (n : ℕ) (hn : n ∈ J) := (hj n hn).1
  let M := (A+C)*(y^2+√(m:ℝ))*((m:ℝ)*y)^ε
  let V := (D+E)*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2
  have aa (n : ℤ) (hn : n.natAbs = m) (U : ℝ) :
      massM specModel 1 {n} BlueMod.FI.one U y ≤ A*(y^2+√(m:ℝ))*((m:ℝ)*y)^ε := by
    have ne : n ≠ 0 := by omega
    simpa only [hn,Nat.gcd_one_left,Nat.cast_one,one_mul,div_one] using a 1 n U y one_pos ne hy
  have cc (k : ℕ) : massH specModel 1 {(m:ℤ)} BlueMod.FI.one k y ≤ C*(y^2+√(m:ℝ))*((m:ℝ)*y)^ε := by
    simpa only [Nat.gcd_one_left,Nat.cast_one,one_mul,div_one] using c 1 m k y one_pos hm hy
  have dd (U : ℝ) : massM specModel 1 (jSet J) (jCoef b) U y ≤
      D*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2 := by
    simpa only [Nat.cast_one,one_mul,div_one] using d 1 P U y J b one_pos hp hy hi
  have ee (k : ℕ) : massH specModel 1 (jSet J) (jCoef b) k y ≤
      E*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2 := by
    simpa only [Nat.cast_one,one_mul,div_one] using e 1 P y k J b one_pos hp hy hi
  have raw : ‖geo s 1 m J b Φ‖ ≤ (O+S)*B/y * √M * √V := by
    rcases hs with rfl|rfl
    · have hm' (u : ℝ) (k : ℕ) : massM specModel 1 {(m:ℤ)} BlueMod.FI.one u y +
          massH specModel 1 {(m:ℤ)} BlueMod.FI.one k y ≤ M :=
        (add_le_add (aa _ (Int.natAbs_natCast m) u) (cc k)).trans_eq (by unfold M;ring)
      have hv' (u : ℝ) (k : ℕ) : massM specModel 1 (jSet J) (jCoef b) u y +
          massH specModel 1 (jSet J) (jCoef b) k y ≤ V :=
        (add_le_add (dd u) (ee k)).trans_eq (by unfold V;ring)
      apply (same 1 m J b Φ y B M V one_pos hm hj0 hy hT hm' hv').trans
      gcongr; linarith
    · have hm' (u : ℝ) : massM specModel 1 {-(m:ℤ)} BlueMod.FI.one u y ≤ M := by
        apply (aa _ (by simp) u).trans
        unfold M
        gcongr;linarith
      have hv' (u : ℝ) : massM specModel 1 (jSet J) (jCoef b) u y ≤ V := by
        apply (dd u).trans
        unfold V
        gcongr;linarith
      apply (o 1 m J b Φ y B M V one_pos hm hj0 hy hT hm' hv').trans
      gcongr;linarith
  simp_rw [ordPair_geo hs hl hΦ]
  exact (raw.trans (combine_energies (by positivity : 0 ≤ (O+S)*B/y)
    (add_pos hA hC) (add_pos hD hE) y0 hp (Nat.cast_nonneg m)
    (by exact_mod_cast hmt : (m:ℝ) ≤ t) ht hz (by positivity) he.le)).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Grid -/

section
/-!
A bilinear estimate in two positive integer variables with the
first frequency multiplied by a common divisor.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set BlueMod.FI Real

theorem sparse_multiples {K : ℕ → ℕ → ℂ} {d : ℕ} {P L T Z : ℝ}
    (hs : SelbergRule K) (hh : RowEstimate K d P L) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : DivisorCost Z T) (hd : 0 < d) (hdz : (d:ℝ) ≤ Z)
    (M N : Finset ℕ) (b c : ℕ → ℂ)
    (hm : ∀ m ∈ M, 0 < m ∧ (d:ℝ)*m ≤ Z)
    (hn : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ Z)
    (hp : ∀ m ∈ M, ∀ n ∈ N, (d:ℝ)*m*n ≤ Z ∧ (d:ℝ)*m*n ≤ d*P) :
    ‖∑ m ∈ M, b m * ∑ n ∈ N, c n * K (d*m) n‖ ≤
    T^2*√T*L * √(energy M b) * √(energy N c) := by
  let U := M.image (d*·)
  have hU (i : ℕ) (hi : i ∈ U) : 0 < i ∧ (i:ℝ) ≤ Z ∧ d ∣ i := by
    obtain ⟨m,h,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Nat.mul_pos hd (hm m h).1,by rw [Nat.cast_mul];exact (hm m h).2,dvd_mul_right ..⟩
  have hv (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ N) : (i:ℝ)*j ≤ Z ∧ (i:ℝ)*j ≤ d*P := by
    obtain ⟨m,h,rfl⟩ := Finset.mem_image.mp hi
    simp only [Nat.cast_mul]
    exact hp m h j hj
  have h := sparse_sieve hs hh hL hT hc hd hdz U N (fun i => b (i/d)) c hU hn hv
  have inj : InjOn (d*·) (M : Set ℕ) := fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  unfold energy U at h
  rw [Finset.sum_image inj,Finset.sum_image inj] at h
  simpa only [energy,Nat.mul_div_cancel_left _ hd] using h

set_option maxHeartbeats 800000 in
theorem ordinary_grid {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ (Φ : ℝ → ℂ) (H K y B : ℝ) (d : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ),
      0 < d → 1/2 ≤ H → 0 < K → 1 ≤ y →
      (∀ m ∈ U, 0 < m ∧ (m:ℝ) ≤ 2*H) → (∀ n ∈ V, 0 < n ∧ (n:ℝ) ≤ 2*K) →
      (∀ t < a, Φ t = 0) → TestClass y 128 B Φ →
      let Q := (d:ℝ)*H
      ‖∑ m ∈ U, b m * ∑ n ∈ V, c n * ordPair s a Φ (d*m) n‖ ≤
        B/y * √(C*(y^2+√d)*((Q+1)*y)^ε * energy U b) *
          √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c) := by
  have he0 : 0 < ε/8 := by positivity
  obtain ⟨C,hC,cr⟩ := ordinary_row he0 (by linarith)
  obtain ⟨G,hG,τ⟩ := tau_bound he0
  let A := 1+G
  have hA : 1 ≤ A := le_add_of_nonneg_right hG.le
  have hA' := one_pos.trans_le hA
  refine ⟨4*A^3*C,by positivity,?_⟩
  intro a ha s hs Φ H K y B d U V b c hd hh hk hy hu hv hΦ hT Q
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp : 0 < H := by linarith
  have hq : 0 < Q := mul_pos dp hp
  have hq' : (d:ℝ) ≤ 2*Q := by unfold Q;nlinarith
  have hB := testClass_N_nonneg hT
  let Z := 4*(Q+1)*(K+1)
  let t := (Z*y)^(ε/8)
  obtain ⟨z1,zp,zq,zr,zx,zd,ze⟩ := sparse_ranges hk hq hd hq'
  have z0 : 0 < Z := one_pos.trans_le z1
  have y0 := one_pos.trans_le hy
  have t1 : 1 ≤ t := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le z1 hy) he0.le
  have t0 := one_pos.trans_le t1
  have ct : DivisorCost Z (A*t) := by
    intro n hn hu
    apply (τ n hn).trans
    exact mul_le_mul (le_add_of_nonneg_left one_pos.le)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu.trans (le_mul_of_one_le_right z0.le hy)) he0.le)
      (by positivity) hA'.le
  have hpd : 4*K*H+1 ≤ Z := (by rw [show 4*K*H=4*K*Q/d by unfold Q;field_simp];exact zx)
  have Hrow := cr ha s hs Φ _ y B Z d (by positivity) hy zd hpd hΦ hT
  have mu (m : ℕ) (hm : m ∈ U) : (d:ℝ)*m ≤ 2*Q :=
    (mul_le_mul_of_nonneg_left (hu m hm).2 dp.le).trans_eq (by unfold Q;ring)
  have w := sparse_multiples (ordPair_selberg hs ha _) Hrow (by positivity)
    (by positivity) ct hd zd U V b c (fun m i => ⟨(hu _ i).1,(mu m i).trans zq⟩)
    (fun n j => ⟨(hv n j).1,(hv n j).2.trans zp⟩)
    (fun m i n j => by
      have l : (d:ℝ)*m*n ≤ 4*K*Q :=
        (mul_le_mul (mu m i) (hv n j).2 (by positivity) (by positivity)).trans_eq (by ring)
      exact ⟨l.trans zr,l.trans_eq (by unfold Q;ring)⟩)
  exact w.trans (spectral_product hC.le hA'.le (by positivity) (by positivity)
    hk hq hy (by positivity) he he' t rfl (one_le_mul_of_one_le_of_one_le hA t1))

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Cells -/

section
/-!
Double summation by parts for natural frequency rectangles. We require
mixed bounds on the logarithmic derivatives of the test. The difference
argument is based on DeshouillersIwaniec1982AdditiveDivisor2over3 parts
048 and 054 (Goldbach-Proofs contributors, Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex BlueMod.FI BlueMod.FI.Bessel DiAdditiveResearch.Signed
open scoped Topology ContDiff

def sampled (F : ℝ → ℝ → ℝ → ℂ) (H K τ : ℝ) (m n : ℕ) (t : ℝ) :=
  F ((m:ℝ)/H) ((n:ℝ)/K) (t/τ)

theorem log_test {τ D : ℝ} (ht : 1/128 ≤ τ)
    {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) (hs : ∀ t ∉ Icc (1:ℝ) 8, F t = 0) (hd : 0 ≤ D)
    (hj : ∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8),
      ‖iteratedDeriv l (fun s => F (Real.exp s)) u‖ ≤ D) :
    TestClass (max 1 τ) 128 D (fun t => F (t/τ)) := by
  let φ (t : ℝ) := F (t/τ)
  have hp : 0 < τ := by linarith
  have hφ : ContDiff ℝ ∞ φ := hf.comp (contDiff_id.div_const τ)
  have hs' : Function.support φ ⊆ Icc τ (8*τ) := by
    intro x hx
    have h1 : x/τ ∈ Icc (1:ℝ) 8 := by by_contra h; exact hx (hs _ h)
    exact ⟨by linarith [(le_div_iff₀ hp).mp h1.1],(div_le_iff₀ hp).mp h1.2⟩
  refine ⟨hφ,hs'.trans (Icc_subset_Icc ?_ ?_),?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128)]
    exact max_le (by linarith) (by linarith)
  · linarith [le_max_right (1:ℝ) τ]
  intro j hj' x
  change ‖euler j φ x‖ ≤ D
  by_cases hx : x ∈ Icc τ (8*τ)
  · have hxp := hp.trans_le hx.1
    have hh : Real.log x - Real.log τ ∈ Icc (0:ℝ) (Real.log 8) := by
      have hu := Real.log_le_log hxp hx.2
      rw [Real.log_mul (by norm_num) hp.ne'] at hu
      exact ⟨sub_nonneg.mpr (Real.log_le_log hp hx.1),by linarith⟩
    have eq : gj φ 0 = fun s => F (Real.exp (s-Real.log τ)) := by
      funext s
      rw [Real.exp_sub,Real.exp_log hp]
      rfl
    have ej := congrFun (iteratedDeriv_gj hφ j) (Real.log x)
    rw [eq,gj,Real.exp_log hxp] at ej
    rw [←ej]
    change ‖iteratedDeriv j (fun s => (fun t => F (Real.exp t)) (s-Real.log τ)) _‖ ≤ _
    rw [iteratedDeriv_comp_sub_const (f:=fun t => F (Real.exp t))]
    exact hj j hj' _ hh
  · rw [euler_eq_zero hs' j x hx,norm_zero]
    exact hd

theorem ordinary_cell {F : ℝ → ℝ → ℝ → ℂ} {H K τ D : ℝ}
    (ht : 1/128 ≤ τ) (hh : 0 < H) (hk : 0 < K) (hd : 0 ≤ D)
    (hf : ∀ x y, ContDiff ℝ ∞ (F x y))
    (hs : ∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0)
    (hb : ∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) D)
    (i j : ℕ) (hi : (i:ℝ)+1 ≤ 2*H) (hj : (j:ℝ)+1 ≤ 2*K) :
    (∀ t < τ, mixedStep (sampled F H K τ) i j t = 0) ∧
    TestClass (max 1 τ) 128 (D/(H*K)) (mixedStep (sampled F H K τ) i j) := by
  let G := cellDifference F ((i:ℝ)/H) ((i+1:ℝ)/H) ((j:ℝ)/K) ((j+1:ℝ)/K)
  have g0 := cell_support hs ((i:ℝ)/H) ((i+1:ℝ)/H) ((j:ℝ)/K) ((j+1:ℝ)/K)
  have eq : mixedStep (sampled F H K τ) i j = fun t => G (t/τ) := by
    funext t
    simp only [mixedStep,sampled,G,cellDifference,Nat.cast_add,Nat.cast_one]
  rw [eq]
  have hp : 0 < τ := by linarith
  refine ⟨fun t h => g0 _ (fun e => (not_le.mpr h) (by linarith [(le_div_iff₀ hp).mp e.1])),
    log_test ht (cell_smooth hf _ _ _ _) g0 (by positivity) ?_⟩
  intro l hl u hu
  let B (x y s : ℝ) := F x y (Real.exp s)
  have hB (x y : ℝ) : ContDiff ℝ ∞ (B x y) := (hf x y).comp Real.contDiff_exp
  change ‖iteratedDeriv l (cellDifference B _ _ _ _) u‖ ≤ _
  rw [cell_iteratedDeriv hB]
  exact mixedBound_cell hh hk i j hi hj (F:=fun x y => iteratedDeriv l (B x y)) (hb l hl u hu)

def above (a : ℕ) (b : ℕ → ℂ) (n : ℕ) := if a < n then b n else 0

theorem above_le (i : ℕ) (S : Finset ℕ) (b : ℕ → ℂ) : energy S (above i b) ≤ energy S b := by
  refine Finset.sum_le_sum fun m _ => ?_
  unfold above
  split
  · exact le_rfl
  · simp

theorem ordPair_sum {ι : Type*} (s : ℤ) (τ : ℝ) (I : Finset ι) (f : ι → ℝ → ℂ) (m n : ℕ) :
    ordPair s τ (fun t => ∑ i ∈ I, f i t) m n = ∑ i ∈ I, ordPair s τ (f i) m n := by
  unfold ordPair ordSlot
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

def gridSum (s : ℤ) (τ : ℝ) (d : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ) (F : ℕ → ℕ → ℝ → ℂ) :=
  ∑ m ∈ U, b m * ∑ n ∈ V, c n * ordPair s τ (F m n) (d*m) n

theorem grid_decompose (s : ℤ) (τ : ℝ) (d A B : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ)
    (F : ℕ → ℕ → ℝ → ℂ) (h1 : ∀ m t, F 0 m t = 0) (h2 : ∀ n t, F n 0 t = 0)
    (hu : ∀ m ∈ U, m ≤ A) (hv : ∀ n ∈ V, n ≤ B) :
    gridSum s τ d U V b c F = ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B,
      ∑ m ∈ U, above i b m * ∑ n ∈ V, above j c n * ordPair s τ (mixedStep F i j) (d*m) n := by
  have eq (m : ℕ) (hm : m ∈ U) (n : ℕ) (hn : n ∈ V) :
      b m * (c n * ordPair s τ (F m n) (d*m) n) =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B,
        above i b m * (above j c n * ordPair s τ (mixedStep F i j) (d*m) n) := by
    let G (i j : ℕ) (t : ℝ) := if i < m ∧ j < n then mixedStep F i j t else 0
    have h : F m n = fun t => ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, G i j t :=
      funext (reconstruct_mixed_grid F h1 h2 (hu m hm) (hv n hn))
    rw [h,ordPair_sum _ _ _ (fun i t => ∑ j ∈ Finset.range B, G i j t)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ordPair_sum _ _ _ (G i)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold above ordPair ordSlot G
    by_cases hi : i < m <;> by_cases hj : j < n <;> simp [hi,hj]
  unfold gridSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => eq m hm n hn))]
  simp_rw [Finset.sum_comm (s:=V) (t:=Finset.range A),
    Finset.sum_comm (s:=U) (t:=Finset.range A),
    Finset.sum_comm (s:=V) (t:=Finset.range B),
    Finset.sum_comm (s:=U) (t:=Finset.range B)]

end UniformDivisor.Spectral
end
end

/-! ## Ordinary Hessian -/

section
/-! The geometric estimate with a coupled frequency and modulus weight. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set BlueMod.FI DiAdditiveResearch.Signed
open scoped Topology ContDiff

set_option maxHeartbeats 1200000 in
theorem ordinary_hessian {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 1/128 ≤ τ → ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ (F : ℝ → ℝ → ℝ → ℂ) (H K D : ℝ) (d : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ),
      0 < d → 1/2 ≤ H → 0 < K → 0 ≤ D →
      (∀ m ∈ U, 0 < m ∧ (m:ℝ) ≤ 2*H) → (∀ n ∈ V, 0 < n ∧ (n:ℝ) ≤ 2*K) →
      (∀ x y, ContDiff ℝ ∞ (F x y)) →
      (∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) →
      (∀ y t, F 0 y t = 0) → (∀ x t, F x 0 t = 0) →
      (∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) D) →
      let Q := (d:ℝ)*H
      let y := max 1 τ
      ‖gridSum s τ d U V b c (sampled F H K τ)‖ ≤
        4*D/y * √(C*(y^2+√d)*((Q+1)*y)^ε * energy U b) *
          √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c) := by
  obtain ⟨C,hC,g⟩ := ordinary_grid he he'
  refine ⟨C,hC,?_⟩
  intro τ ht s hs F H K D d U V b c hd hh hk hD hu hv hf hsup h1 h2 hj Q y
  let A := ⌊2*H⌋₊
  let B := ⌊2*K⌋₊
  let L := √(C*(y^2+√d)*((Q+1)*y)^ε * energy U b)
  let R := √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c)
  have hy : 1 ≤ y := le_max_left ..
  have yp := one_pos.trans_le hy
  have hp : 0 < H := by linarith
  have tp : 0 < τ := by linarith
  have qp : 0 < Q := mul_pos (Nat.cast_pos.mpr hd) hp
  have hA : (A:ℝ) ≤ 2*H := Nat.floor_le (by positivity)
  have hB : (B:ℝ) ≤ 2*K := Nat.floor_le (by positivity)
  have hA' (m : ℕ) (hm : m ∈ U) : m ≤ A := Nat.le_floor (hu m hm).2
  have hB' (n : ℕ) (hn : n ∈ V) : n ≤ B := Nat.le_floor (hv n hn).2
  rw [grid_decompose s τ d A B U V b c _ (by intro m t;simpa [sampled] using h1 (m/K) (t/τ))
    (by intro n t;simpa [sampled] using h2 (n/H) (t/τ)) hA' hB']
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _i ∈ Finset.range A, ∑ _j ∈ Finset.range B, D/(H*K)/y * L * R)
  · refine Finset.sum_le_sum fun i hi => (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj' => ?_)
    have i1 : (i:ℝ)+1 ≤ 2*H := (by exact_mod_cast Finset.mem_range.mp hi : (i:ℝ)+1 ≤ A).trans hA
    have j1 : (j:ℝ)+1 ≤ 2*K := (by exact_mod_cast Finset.mem_range.mp hj' : (j:ℝ)+1 ≤ B).trans hB
    obtain ⟨z,t⟩ := ordinary_cell ht hp hk hD hf hsup hj i j i1 j1
    apply (g tp s hs _ H K y _ d U V (above i b) (above j c) hd hh hk hy hu hv z t).trans
    dsimp only [L,R,Q]
    gcongr
    · exact above_le .. 
    · exact above_le ..
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hprod : (A:ℝ)*B ≤ 4*(H*K) :=
      (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    calc
      _ = (A:ℝ)*B*(D/(H*K)/y*L*R) := by ring
      _ ≤ 4*(H*K)*(D/(H*K)/y*L*R) := by gcongr
      _ = 4*D/y*L*R := by field_simp

end UniformDivisor.Spectral
end
end

/-! ## Phase Operators -/

section
/-!
Differentiation of an amplitude times a phase of bounded normalized
frequency. Each derivative costs one power of T; the normalized
operators are smooth even at T⁻¹ = 0.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Signed
open scoped Topology ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def twistedStep (A : E → ℂ) (P R : E → ℝ) (v x : E) :=
  (R x:ℂ) * fderiv ℝ A x v + A x * (2*(π:ℂ)*(fderiv ℝ P x v:ℂ)*Complex.I)

def twistedJet (A : E → ℂ) (P R : E → ℝ) (v : E) : ℕ → E → ℂ
  | 0 => A
  | n+1 => twistedStep (twistedJet A P R v n) P R v

def phaseValue (A : E → ℂ) (P : E → ℝ) (T : ℝ) (j : ℕ) (x : E) :=
  (T:ℂ)^j * A x * eC (T*P x)

theorem twistedStep_smooth {A : E → ℂ} {P R : E → ℝ}
    (ha : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ P) (hr : ContDiff ℝ ∞ R) (v : E) :
    ContDiff ℝ ∞ (twistedStep A P R v) := by
  have da : ContDiff ℝ ∞ (fun x => fderiv ℝ A x v) :=
    ha.fderiv_right (by simp) |>.clm_apply contDiff_const
  have dp : ContDiff ℝ ∞ (fun x => fderiv ℝ P x v) :=
    hp.fderiv_right (by simp) |>.clm_apply contDiff_const
  exact ((Complex.ofRealCLM.contDiff.comp hr).mul da).add
    (ha.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp dp)).mul contDiff_const))

theorem twistedJet_smooth {A : E → ℂ} {P R : E → ℝ}
    (ha : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ P) (hr : ContDiff ℝ ∞ R) (v : E) (j : ℕ) :
    ContDiff ℝ ∞ (twistedJet A P R v j) := by
  induction j with
  | zero => exact ha
  | succ j ih => exact twistedStep_smooth ih hp hr _

theorem phaseValue_deriv {A : E → ℂ} {P R : E → ℝ} {T : ℝ}
    (ha : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ P) (n : ℕ) {p : ℝ → E} {v : E} {u : ℝ}
    (hd : HasDerivAt p v u) (hr : T*R (p u) = 1) :
    HasDerivAt (fun t => phaseValue A P T n (p t))
      (phaseValue (twistedStep A P R v) P T (n+1) (p u)) u := by
  have da := ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hd)
  have dp := ((hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hd)
  have dv := ((dp.const_mul T).ofReal_comp.const_mul (2*(π:ℂ))).mul_const Complex.I
  have d := (da.const_mul ((T:ℂ)^n)).mul dv.cexp
  convert! d using 1
  simp only [phaseValue,twistedStep,eC,Function.comp_apply]
  have eh : (T:ℂ)*(R (p u):ℂ) = 1 := by exact_mod_cast hr
  rw [Complex.ofReal_mul T (fderiv ℝ P (p u) v)]
  linear_combination ((T:ℂ)^n * (fderiv ℝ A (p u) v) *
    Complex.exp (2*(π:ℂ)*((T*P (p u):ℝ):ℂ)*I)) * eh

theorem phaseValue_iterated {A : E → ℂ} {P R : E → ℝ} {T : ℝ}
    (ha : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ P) (hr : ContDiff ℝ ∞ R)
    {p : ℝ → E} (v : E) (hd : ∀ u, HasDerivAt p v u)
    (hT : ∀ u, T*R (p u) = 1) (j : ℕ) :
    iteratedDeriv j (fun u => A (p u)*eC (T*P (p u))) =
      fun u => phaseValue (twistedJet A P R v j) P T j (p u) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero,phaseValue,twistedJet,pow_zero,one_mul]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun u => (phaseValue_deriv (twistedJet_smooth ha hp hr v j) hp j (hd u) (hT u)).deriv

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma phaseValue_norm (A : E → ℂ) (P : E → ℝ) {T : ℝ} (ht : 0 ≤ T) (j : ℕ) (x : E) :
    ‖phaseValue A P T j x‖ = T^j * ‖A x‖ := by
  rw [phaseValue,norm_mul,norm_eC,mul_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

end

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 800000 in
theorem phase_mixed_jets {A : P × ℝ × ℝ × ℝ → ℂ} {Φ : P × ℝ × ℝ × ℝ → ℝ}
    {R : P → ℝ} (ha : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ Φ) (hr : ContDiff ℝ ∞ R)
    {K : Set P} (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ u ∈ J, ∀ T : ℝ, 1 ≤ T → T*R p = 1 →
    MixedBound (fun x y => iteratedDeriv j (fun t => A (p,x,y,t)*eC (T*Φ (p,x,y,t))) u)
      (C*T^(j+2)) := by
  let dt : P × ℝ × ℝ × ℝ := (0,0,0,1)
  let dx : P × ℝ × ℝ × ℝ := (0,1,0,0)
  let dy : P × ℝ × ℝ × ℝ := (0,0,1,0)
  let R' := fun q : P × ℝ × ℝ × ℝ => R q.1
  have hr' : ContDiff ℝ ∞ R' := hr.comp contDiff_fst
  let B := twistedJet A Φ R' dt j
  let X := twistedStep B Φ R' dx
  let Y := twistedStep X Φ R' dy
  have hB : ContDiff ℝ ∞ B := twistedJet_smooth ha hp hr' dt j
  have hX : ContDiff ℝ ∞ X := twistedStep_smooth hB hp hr' dx
  have hY : ContDiff ℝ ∞ Y := twistedStep_smooth hX hp hr' dy
  let L := K ×ˢ (Icc (0:ℝ) 2 ×ˢ (Icc (0:ℝ) 2 ×ˢ J))
  have hL : IsCompact L := hK.prod (isCompact_Icc.prod (isCompact_Icc.prod hJ))
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hY.continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro p hp' u hu T ht hT
  have eq (a b : ℝ) := phaseValue_iterated ha hp hr' (p:=fun t : ℝ => (p,a,b,t)) dt
    (fun t => (hasDerivAt_const t p).prodMk ((hasDerivAt_const t a).prodMk
      ((hasDerivAt_const t b).prodMk (hasDerivAt_id t)))) (T:=T) (fun _ => hT) j
  simp_rw [eq]
  refine ⟨fun x y => phaseValue X Φ T (j+1) (p,x,y,u),
    fun x y => phaseValue Y Φ T (j+2) (p,x,y,u),?_,?_,?_⟩
  · intro x _ y _
    exact phaseValue_deriv hB hp j (R:=R') (p:=fun t : ℝ => (p,t,y,u))
      ((hasDerivAt_const x p).prodMk ((hasDerivAt_id x).prodMk
        ((hasDerivAt_const x y).prodMk (hasDerivAt_const x u)))) hT
  · intro x _ y _
    exact phaseValue_deriv hX hp (j+1) (R:=R') (p:=fun t : ℝ => (p,x,t,u))
      ((hasDerivAt_const y p).prodMk ((hasDerivAt_const y x).prodMk
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y u)))) hT
  · intro x hx y hy
    have h0 := zero_le_one.trans ht
    rw [phaseValue_norm _ _ h0,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (p,x,y,u) ⟨hp',hx,hy,hu⟩).trans
      (le_abs_self _)) (by positivity)

end
end UniformDivisor.Spectral
end
end
