import Conjectures.Goldbach.Ogp06LocalLaw.Major.Split
import Conjectures.Goldbach.Ogp06LocalLaw.Major.Sieve

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include Anon03Single.AsHybrid, Ogp03IntervalOne.Full and Ogp03IntervalOne.MajorMinus.
Here the short column is an arbitrary bounded sequence.
-/

open Filter Finset
noncomputable section
namespace OGP.Gain

abbrev Family := ℕ → ℕ → ℕ → Column → Prop

def Saves (A : Family) : Prop :=
  ∀ {B D : ℝ}, 1 ≤ B → 1 ≤ D → ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ h Q M : ℕ, ∀ Z : Column, 1 ≤ h → h ≤ H → (h:ℝ) ≤ L^B →
    1 ≤ Q → (Q:ℝ) ≤ L^B → A H h M Z →
    ∀ χ : DirichletCharacter ℂ Q, ∀ t : ℝ, |t| ≤ (H:ℝ)^2 →
    ‖shortPoly M h Z 0 Q χ t‖ ≤ L^(-D)

end OGP.Gain
end

variable {A : OGP.Gain.Family}

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts.CuHybridKernel and CuHybrid.
For arbitrary prime subsets the exceptional frequencies depend on
the character. Use their total measure and the small shift bound.
-/

open Finset Filter GoldbachQuasiRh MeasureTheory
open CU.MA (on bad_pay q30_bound)
open CU.MA.Hybrid (mean trivial_pay saving_pay log_le)
open scoped Classical
noncomputable section
namespace OGP.Gain.Hybrid

theorem kernel (hcol : Saves A)
    {ε A0 C_beta D A1 E : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) (hE : 1 ≤ E)
    (U : ℝ) (hU : 0 < U) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q → (h:ℝ) ≤ L^U →
    1 ≤ M → 1 ≤ N → A H h M Z → M*N ≤ 2*H →
    ∀ (β : ℕ → ℂ) (R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    ∀ A : DirichletCharacter ℂ (s*h) → ℝ → ℝ, (∀ χ, Continuous (A χ)) →
    (∀ χ t, A χ t ≤ 16) →
    (∀ χ, (volume {t : ℝ | |t| ≤ (H:ℝ)^2 ∧ L^(-(D+A1+2*C_beta+20)) < A χ t}).toReal ≤ L^E) →
    let B := fun (χ : DirichletCharacter ℂ (s*h)) (t : ℝ) =>
      ‖shortPoly M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2
    let F := fun t => ((s*h).totient:ℝ)⁻¹ * ∑ χ, A χ t * B χ t
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  let A2 := A0+U
  have hA2 : 1 ≤ A2 := by unfold A2; linarith
  let D2 := D+A2+E+2*C_beta+20
  have hD2 : 1 ≤ D2 := by unfold D2; linarith
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcol hA2 hD2, bad_pay hA2 hCb hD hE, log_le A1,
    ht.eventually_ge_atTop 16, eventually_ge_atTop 1]
    with H hsupp hpay hpow hL hH L h q s M N Z hd hh hq hqL hs hhL hM hN hM' hMN
      β R hβ hR hRH hsize A hc h16 hgood B F
  have hl : 16 ≤ L := hL
  have hlp : 0 < L := by linarith
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hhH := Nat.le_of_dvd hH hd
  have hQ : 0 < s*h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh
  have : NeZero (s*h) := ⟨hQ.ne'⟩
  have hφ : 0 < ((s*h).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQL : ((s*h:ℕ):ℝ) ≤ L^A2 := by
    rw [Nat.cast_mul,show A2 = A0+U from rfl,Real.rpow_add hlp]
    exact mul_le_mul ((Nat.cast_le.mpr (Nat.le_of_dvd hq hs)).trans hqL)
      hhL (by positivity) (by positivity)
  have hQLH : ((s*h:ℕ):ℝ) ≤ L^A2 * H :=
    hQL.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hH))
  have hhL' : (h:ℝ) ≤ L^A2 := hhL.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold A2; linarith))
  have hB (χ) : Continuous (B χ) := hls_continuous M h Z N β (s*h) χ
  have hB₀ (χ t) : 0 ≤ B χ t := sq_nonneg _
  have hls' (T : ℝ) (hT : R ≤ T) :
      (∑ χ, ∫ t in Set.Icc (-T) T, B χ t) ≤
        ((s*h).totient:ℝ) * L^(2*C_beta+9)*T/((M:ℝ)*N) := by
    exact hls (Z := Z) (H := H) (h := h) (s := s) (β := β) (C_beta := C_beta)
      (show 10 ≤ L by linarith) hM hN hMN hβ (hR.trans hT)
      (hsize.trans (by gcongr))
  constructor
  · intro T hT
    have h0 := mean A B ∅ (q := 0) le_rfl hφ (show (0:ℝ) ≤ 16 by norm_num)
      (V := 0) le_rfl (W := 0) le_rfl hc hB hB₀ (fun i t _ _ => h16 i t)
      (fun _ hi => False.elim (notMem_empty _ hi)) (hls' T hT)
    simp only [Nat.cast_zero,mul_zero,add_zero] at h0
    exact h0.trans (trivial_pay hl (hr.trans hT) (by positivity))
  · let T := R * L^A1
    have hT : R ≤ T := le_mul_of_one_le_right hr
      (Real.one_le_rpow (by linarith) (zero_le_one.trans hA1))
    have hTH : T ≤ (H:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hRH hpow (by positivity) (by positivity)
    have hsmall := hsupp h (s*h) M Z hh hhH hhL' hQ hQL hM'
    have hbad : ∀ χ t, |t| ≤ T →
        A χ t * B χ t ≤ 16 * (L^(-D2) * L^C_beta)^2 := by
      intro χ t htt
      refine mul_le_mul (h16 χ t) ?_ (hB₀ χ t) (by norm_num)
      unfold B
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hsmall χ t (htt.trans hTH)) (q30_bound hN (by positivity) hβ χ t)
          (norm_nonneg _) (by positivity)) 2
    have h0 := ASingle.MA.Hybrid.sparse_mean A B (CU.MA.Spot.nchar (s*h)) hTH hφ
      (δ := L^(-(D+A1+2*C_beta+20))) (by positivity) (V := L^E) (by positivity)
      (W := 16 * (L^(-D2) * L^C_beta)^2) (by positivity)
      hc hB hB₀ hgood hbad (hls' T hT)
    refine h0.trans ?_
    exact (add_le_add (saving_pay hl hr (by positivity))
      (hpay (s*h) (s*h) M N hM hN hQL hQLH R hR hsize)).trans_eq (add_halves _)

end OGP.Gain.Hybrid

open ChowlaMajor ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators
namespace OGP.Gain
open CU.MA (hls_A_continuous)

theorem hybrid (hcol : Saves A)
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → A H h M Z → M*N ≤ 2*H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    let F := fun t => BChar P h (s*h) M N Z j q a ω t β
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  obtain ⟨E,hE,hspot⟩ := ASingle.MA.spot hε hε'
    (show 1 ≤ D+A1+2*C_beta+20 by linarith) hk
  filter_upwards [hspot, Hybrid.kernel hcol hε hε' hA hCb hD hA1 hE B hB]
    with H hpt hker L h q s M N Z hd hh hq hqL hs hM hN hM' hMN
      P hV hV₀ hhL hcop β j a ω R hβ _hω hR hRH hsize F
  let A := fun χ t => ‖Anorm P (∏ i : Fin k, P.V i) j q a ω (s*h) χ t‖^2
  refine hker h q s M N Z hd hh hq hqL hs hhL hM hN hM' hMN
    β R hβ hR hRH hsize A (hls_A_continuous P j q a ω (s*h)) ?_ ?_
  · intro χ t
    exact (pow_le_pow_left₀ (norm_nonneg _) (Anorm_le_four P hV j q a ω (s*h) χ t) 2).trans_eq
      (by norm_num)
  · exact hpt P hV hV₀ (fun i p hp => (hcop i p hp).2) q (s*h) j a ω

end OGP.Gain
end

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsFull.
Use the larger smoothness parameter made possible by the refined Rankin estimate.
-/

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts/CuFull.lean, itself adapted from
ChowlaTypicalLiouvilleCancellation. The gcd decomposition is unchanged.
For small shifts the hybrid estimate applies to arbitrary prime subpools.
-/
open Finset ArithmeticFunction ChowlaMajor Filter CU.MA
open scoped ArithmeticFunction.Moebius BigOperators Classical
open private CU.MA.fit from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
noncomputable section
namespace OGP.Gain

theorem full (hcol : Saves A)
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → A H h M Z → M*N ≤ H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^(2*C_beta+A0+20)*T) ∧
    on F (R * L^A1) ≤ K * L^(-D)*R := by
  have hhy := OGP.Gain.hybrid hcol hε hε' hA hCb
    (by linarith : 1 ≤ D + A0 + 10) hA1 hk B hB
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhy, ht.eventually_ge_atTop 8] with H hb hL
  intro L h q M N Z hhH hh hq hql hNq hM _ hMe hMN P hV hv hhB hpc hcop_b hcop_m
    β j a ω R hβ hβ_cop hω hR he
  have hl : 8 ≤ L := hL
  have hw (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ L^C_beta) :
      let f := fun t => BChar P h (s*h) M n Z j q a ω t b
      (∀ T : ℝ, R ≤ T → on f T ≤ L^(2*C_beta+10)*T/((M:ℝ)*n)) ∧
      on f (R * L^A1) ≤ L^(-(D + A0 + 10))*R/((M:ℝ)*n) := by
    obtain ⟨hmn, hRH, hsq⟩ := CU.MA.fit hh hq hMN hs hnN hR he
    exact hb h q s M n Z hhH hh hq hql hs hM hn hMe hmn
      P hV hv hhB hpc b j a ω R hbn hω hR hRH hsq
  constructor
  · intro T hT
    have ht' : 0 ≤ T := by linarith
    rw [show 2*C_beta+A0+20 = (2*C_beta+10)+A0+10 by ring]
    exact OGP.Gain.full_at_new P hV hh hq hM hNq hl hql ht' (by positivity) hcop_b hcop_m
      β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).1 T hT)
  · rw [show -D = (-(D + A0 + 10))+A0+10 by ring]
    exact OGP.Gain.full_at_new P hV hh hq hM hNq hl hql (zero_le_one.trans hR) (by positivity)
      hcop_b hcop_m β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).2)

end OGP.Gain
end

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain
open CU.MA

private theorem weighted_reduction :
    ∃ C : ℝ, ∀ L R K B D : ℝ, 1 ≤ L → C ≤ L → 1 ≤ R → 0 ≤ K → 0 ≤ B → 1 ≤ D →
    ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) → (∃ b : ℝ, ∀ t, F t ≤ b) →
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^B*T) →
    on F (R * L^(B+D+1)) ≤ K * L^(-(D+1))*R →
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  obtain ⟨c,hc,hk⟩ := kernel
  obtain ⟨d,_,ht⟩ := tails
  refine ⟨c*(1+d),?_⟩
  intro L R K B D hL hC hR hK hB hD F hFc hFn hFb hcoarse hstrong
  have hp := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hU : R ≤ R * L^(B+D+1) :=
    le_mul_of_one_le_right hr.le (Real.one_le_rpow hL (by linarith))
  have hu := ht F hFc hFn hFb R (R * L^(B+D+1)) (K * L^B) (K * L^(-(D+1))*R)
    hR hU (by positivity) (by positivity) hcoarse hstrong
  have hs : d*(K * L^B)*R^2/(R * L^(B+D+1)) = d*(K * L^(-(D+1))*R) := by
    rw [add_assoc B D 1, Real.rpow_add hp B (D+1), Real.rpow_neg hp.le]
    field_simp
  rw [hs] at hu
  calc
    _ ≤ c * ∫ t : ℝ, w R t * F t := hk R hR F hFc hFn hFb
    _ ≤ c * (K * L^(-(D+1))*R + d*(K * L^(-(D+1))*R)) :=
      mul_le_mul_of_nonneg_left hu hc.le
    _ = c*(1+d) * (K * L^(-(D+1))*R) := by ring
    _ ≤ L * (K * L^(-(D+1))*R) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = K * L^(-D)*R := by
      rw [show -(D+1) = -D-1 by ring,Real.rpow_sub hp,Real.rpow_one]
      field_simp

theorem weighted (hcol : Saves A)
    {ε A0 C_beta D : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → A H h M Z → M*N ≤ H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  let U := 2*C_beta+A0+20
  have hU : 0 ≤ U := by unfold U; linarith
  obtain ⟨C,hred⟩ := weighted_reduction
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf := OGP.Gain.full hcol (D := D+1) (A1 := U+D+1) hε hε' hA hCb
    (by linarith) (by linarith) hk B hB
  filter_upwards [hf,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop C] with H hf hL hC
  intro L h q M N Z hh hp hq hqL hqN hM hN hm hMN P hV h₀ hhB hpr hprod hunit
    β j a ω R hβ hβ' hω hR hreq F K
  have hb := hf h q M N Z hh hp hq hqL hqN hM hN hm hMN P hV h₀ hhB hpr
    hprod hunit β j a ω R hβ hβ' hω hR hreq
  exact hred L R K U D hL hC hR (by unfold K; positivity) hU hD F
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (pwr_nonneg P h (q*h) M N Z j q a ω β)
    (pwr_bounded P h (q*h) M N Z j q a ω β)
    hb.1 hb.2


end OGP.Gain
end
