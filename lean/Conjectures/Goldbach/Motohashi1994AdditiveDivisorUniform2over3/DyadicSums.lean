import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.StationaryRange
-- SPDX-License-Identifier: Apache-2.0

/-! Sum over the remaining dyadic intervals and prepare the estimates
for the tails of the Poincaré series. -/

/-! ## Sparse Grid -/

section
/-!
Application to a nonseparable weight and to arithmetic rectangles.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 049, 054 and 057
(Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed DiAdditiveResearch.Arithmetic BlueMod.FI BlueMod.CRK
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 1300000 in
theorem sparse_joint_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q : ℝ) (N A B : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℕ → ℕ → ℝ → ℂ) (g : ℕ → ℕ → WinTest τ (8*τ)) (W U : ℕ → ℕ → ℝ),
      (∀ m t, F 0 m t = 0) → (∀ n t, F n 0 t = 0) →
      (∀ a < A, ∀ b < B, (g a b).physical = mixedStep F a b) →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) → 6 ≤ N →
      (∀ a < A, ∀ b < B, physicalJetBound (g a b) N (W a b) ∧ logJetBound (g a b) (U a b)) →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*max |v*τ| (τ/2)
      ‖jointModulatedSum hτ v J M c d hJ hM F‖ ≤
      (∑ a ∈ Finset.range A,∑ b ∈ Finset.range B,windowConstant (W a b) (U a b))*
        ((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+√(s:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,hs⟩ := sparse_window_sieve he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q N A B J M c d hJ hM F g W U h₁ h₂ hg hA hB s hpos hcap hdiv hN hjets hP hQ hz hab hj hm
  let Y := 8*max |v*τ| (τ/2)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hlog := le_max_left 0 (Real.log (2/τ))
  let T := ((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+√(s:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2))
  rw [jointModulatedSum_decompose hτ v J M c d hJ hM F h₁ h₂ A B hA hB g hg]
  apply le_trans (norm_sum_le _ _)
  calc _ ≤ ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,windowConstant (W a b) (U a b)*T := by
            apply Finset.sum_le_sum
            intro a ha
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro b hb
            obtain ⟨hw,hu⟩ := hjets a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
            have hW0 := (norm_nonneg _).trans (hw 0 (Nat.zero_le N) 1 (by norm_num))
            have hU0 := (norm_nonneg _).trans (hu (Real.log τ)
              (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
            have hD := windowConstant_nonneg hW0 hU0
            have hB0 : 0 ≤ windowConstant (W a b) (U a b)*(2+max 0 (Real.log (2/τ)))/Y := by positivity
            have h := hs hτ (g a b) v P Q (W a b) (U a b) N J M (aboveIndex a c) (aboveIndex b d)
              hJ hM s hpos hcap hdiv hN hw hu hP hQ hz hab hj hm
            dsimp only at h
            refine h.trans ?_
            dsimp only [T]
            calc _ ≤ (windowConstant (W a b) (U a b)*(2+max 0 (Real.log (2/τ)))/Y) *
                        Real.sqrt (C*(Y^2+√(s:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
                        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
                      have eqv (p b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (S : Finset ℤ) (k : ℕ) (f : ℤ → ℂ) :
                          Real.sqrt (C*(Y^2+b)*((p+1)*Y)^ε * ∑ n ∈ S, ‖aboveIndex k f n‖^2) ≤
                          Real.sqrt (C*(Y^2+b)*((p+1)*Y)^ε * ∑ n ∈ S, ‖f n‖^2) :=
                        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mask_energy_le k f S) (by positivity))
                      exact mul_le_mul (mul_le_mul_of_nonneg_left (eqv Q (√(s:ℝ)) hQ (by positivity) M b d) hB0) (eqv P (4*P*Q/(s:ℝ)) hP (by positivity) J a c)
                        (Real.sqrt_nonneg _) (mul_nonneg hB0 (Real.sqrt_nonneg _))
                 _ = _ := by ring
       _ = _ := by simp only [Finset.sum_mul,T,Y]

set_option maxHeartbeats 1300000 in
theorem sparse_hessian_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q D U : ℝ) (N A B : ℕ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℝ → ℝ → ℝ → ℂ),
      (∀ x y, ContDiff ℝ ∞ (F x y)) → (∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) →
      (∀ y t, F 0 y t = 0) → (∀ x t, F x 0 t = 0) →
      0 < P → 0 < Q → (A:ℝ) ≤ 2*P → (B:ℝ) ≤ 2*Q →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) → 6 ≤ N → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      0 ≤ D → 0 ≤ U →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun x y => inJets F l x y t) D) →
      (∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) U) →
      let Y := 8*max |v*τ| (τ/2)
      ‖jointModulatedSum hτ v J M c d hJ hM (fun n m t => F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ))‖ ≤
        4*windowConstant D U*((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+√(s:ℝ))*((Q+1)*Y)^ε*∑ m ∈ M, ‖d m‖^2)*
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε*∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,H⟩ := sparse_joint_sieve he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q D U N A B J M c d hJ hM F hF hs h₁ h₂ hP hQ hA hB hJ' hM' s hpos hcap hdiv hN hz hab hD hU hphys hlog
  let S (n m : ℕ) (t : ℝ) := F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ)
  let g (i j : ℕ) := windowOfNormalized hτ
    (cellDifference F (i/P) (((i:ℝ)+1)/P) (j/Q) (((j:ℝ)+1)/Q)) (cell_smooth hF _ _ _ _) (cell_support hs _ _ _ _)
  have hg (i j : ℕ) : (g i j).physical = mixedStep S i j := by
    funext t
    change (windowOfNormalized _ _ _ _).physical _ = _
    rw [windowOfNormalized_physical]
    simp only [cellDifference,mixedStep,S,Nat.cast_add,Nat.cast_one]
  have hbound := H hτ v P Q N A B J M c d hJ hM S g (fun _ _ => D/(P*Q)) (fun _ _ => U/(P*Q))
    (by intro n t; simpa [S] using h₁ ((n:ℝ)/Q) (t/τ))
    (by intro n t; simpa [S] using h₂ ((n:ℝ)/P) (t/τ))
    (fun i _ j _ => hg i j) hJ' hM' s hpos hcap hdiv hN
    (fun i hi j hj => sampled_window_jets hτ hP hQ F hF hs N i j
      (le_trans (by exact_mod_cast hi : (i:ℝ)+1 ≤ A) hA)
      (le_trans (by exact_mod_cast hj : (j:ℝ)+1 ≤ B) hB) hphys hlog)
    hP hQ hz hab
    (fun n hn => (by exact_mod_cast hJ' n hn : (n.natAbs:ℝ) ≤ A).trans hA)
    (fun m hm => (by exact_mod_cast hM' m hm : (m.natAbs:ℝ) ≤ B).trans hB)
  dsimp only at hbound ⊢
  have hfactor : 0 ≤ (2+max 0 (Real.log (2/τ)))/(8*max |v*τ| (τ/2)) := by
    positivity
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hfactor (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hwin := windowConstant_nonneg hD hU
  have hw : windowConstant (D/(P*Q)) (U/(P*Q)) = windowConstant D U/(P*Q) := by unfold windowConstant; ring
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hw]
  have hprod : (A:ℝ)*(B:ℝ) ≤ 4*(P*Q) := (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right hprod (div_nonneg hwin (mul_pos hP hQ).le)
  calc _ = ((A:ℝ)*(B:ℝ))*(windowConstant D U/(P*Q)) := by ring
       _ ≤ _ := hh
       _ = _ := by field_simp [hP.ne',hQ.ne']

set_option maxHeartbeats 1300000 in
theorem sparse_arithmetic_rectangle {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i : ℕ) (M R x H K : ℝ),
    0 < M → x ∈ Icc (M/2) (4*M) → 0 < R → 0 < H → 0 < K → 0 < g → 0 < h/g →
    ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let d := h/g
    let Q := (d:ℝ)*H
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
    let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
    let p := Real.sqrt (H*x/((g:ℝ)*K))/R
    let F := smoothBoxWindow W h g i R x p (v*τ/2)
    let Y := 8*max |v*τ| (τ/2)
    ∀ (N : ℕ) (D E : ℝ), 6 ≤ N → 0 ≤ D → 0 ≤ E → 1/2 ≤ H →
      1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun a b => inJets F l a b t) D) →
      (∀ l ≤ 6, ∀ t ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun a b => logJets F l a b t) E) →
      ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
        4*windowConstant D E*((2+max 0 (Real.log (2/τ)))/Y*
          Real.sqrt (C*(Y^2+√(d:ℝ))*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
          Real.sqrt (C*(Y^2+4*K*Q/(d:ℝ))*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨C,hC,S⟩ := sparse_hessian_sieve hε hε'
  refine ⟨C,hC,?_⟩
  intro W hW h g i M R x H K hM hx hR hH hK hg hd U B flip hu hb hU hB
  dsimp only
  intro N D E hN hD hE hhalf hz hab phys logs
  let d := h/g
  let Q := (d:ℝ)*H
  let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let F := smoothBoxWindow W h g i R x p (v*τ/2)
  have hτ : 0 < τ := by dsimp only [τ,d];positivity
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr hd) hH
  have w₁ : ∀ n ∈ transverseIndices B,n.natAbs ≤ ⌊2*K⌋₊ := by
    intro n hn;obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hn
    simp only [Int.natAbs_natCast];apply Nat.le_floor
    linarith [(div_le_iff₀ hK).mp (hB b hb').2]
  have w₂ : ∀ m ∈ spectralIndices d U,m.natAbs ≤ ⌊2*Q⌋₊ := by
    intro m hm;obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hm
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast];apply Nat.le_floor;push_cast
    have hd' : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    have hu' := (div_le_iff₀ hH).mp (hU u hu').2
    dsimp only [Q]; nlinarith only [mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ 2*H by linarith) hd']
  have eq := arithmetic_rectangle_smooth_spectral W hW h g i hM hx hR hH hK hg hd U B hu hb flip hU hB
  rw [eq]
  have hcap : (d:ℝ) ≤ 2*Q := by
    dsimp only [Q]
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have hdiv (m : ℤ) (hm : m ∈ spectralIndices d U) : d ∣ m.natAbs := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact dvd_mul_left d u
  have estimate := S hτ v K Q D E N ⌊2*K⌋₊ ⌊2*Q⌋₊ (transverseIndices B) (spectralIndices d U)
    (fun _ => 1) (fun m => conj (frequencyCoeff flip (m.natAbs/d))) (transverseIndices_pos hb) (spectralIndices_neg hd hu) F
    (smoothBoxWindow_frequency_smooth W h g i R x p (v*τ/2)) (fun _ _ _ ht => smoothBoxWindow_support _ _ _ _ _ _ _ _ _ _ ht)
    (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).1) (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).2)
    hK hQ (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) w₁ w₂ d hd hcap hdiv hN hz hab hD hE phys logs
  have inj {u v : ℕ} (he : -(u:ℤ)*(d:ℤ) = -(v:ℤ)*(d:ℤ)) : u=v := by
    have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast neg_injective ((mul_left_inj' hd').mp he)
  dsimp only at estimate
  unfold spectralIndices transverseIndices at estimate
  simp only [Complex.norm_conj,norm_one,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at estimate
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)] at estimate
  have dd : 0 < d := hd
  have ecard : (B.image (fun b : ℕ => (b:ℤ))).card = B.card := Finset.card_image_of_injective B (fun a b eq => Int.natCast_inj.mp eq)
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.mul_div_cancel _ dd,ecard] at estimate
  simpa only [Q,τ,d,v,p,F,transverseIndices,spectralIndices] using estimate

end UniformDivisor.Spectral
end
end

/-! ## Domain -/

section
/-!
The spectral scale retains both the argument and the modulation up to h ≤ M².

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem uniform_stationary_sieve_domain {ν : ℝ} (hν : 0 < ν) (_hν' : ν < 1/6) :
    ∃ N : ℕ, 6 ≤ N ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
      g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      budget M h * M^(2*ν) ≤ Δ → M/2 ≤ x → 1/2 ≤ H → 1/2 ≤ K →
      H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
      retainedMode M Δ (M^ν) g (i,j) k l →
      let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
      let v := Real.sqrt (x/(h:ℝ))
      0 < τ ∧ 1 ≤ |v*τ| ∧ Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := by
  obtain ⟨N,hN,Habs⟩ := DiAdditiveResearch.Signed.uniform_absorption_order (show 0 < ν/2 by linarith)
  refine ⟨max N 6,le_max_right ..,?_⟩
  filter_upwards [eventually_ge_atTop (42:ℝ),
    (tendsto_rpow_atTop (show 0 < ν/2 by linarith)).eventually_ge_atTop 4] with M hbase hpow
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' hret
  have hm42 := hbase
  have hm1 : 1 ≤ M := by linarith
  have hm := zero_lt_one.trans_le hm1
  have hhm : (h:ℝ) ≤ M^2 := shift
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hgd : g*(h/g)=h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hd0 : 0 < h/g := Nat.div_pos (Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)) hg0
  have hgd' : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast hgd
  let A := (2:ℝ)^i
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/A
  let v := Real.sqrt (x/(h:ℝ))
  have hA : 0 < A := by dsimp [A];positivity
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  have dpos := (Real.rpow_pos_of_pos hm _).trans_le (budget_width hm1 hν hΔ)
  have hp := retained_spectral_parameters hm.le (Real.rpow_nonneg hm.le _) dpos
    (Nat.cast_pos.mpr hd0) hg0 hx H0 K0 hk hk' hl hl' hret
  dsimp only at hp;rw [hgd'] at hp
  change 0 < τ ∧ τ*Δ ≤ 128*Real.pi*Real.sqrt ((h:ℝ)*M)*M^ν ∧ M^ν ≤ 4*|v*τ| at hp
  have zlarge : M^(ν/2) ≤ |v*τ| := by
    have id : M^ν = M^(ν/2)*M^(ν/2) := by rw [←Real.rpow_add hm];congr 1;ring
    have he := mul_le_mul_of_nonneg_right hpow (show 0 ≤ M^(ν/2) by positivity)
    linarith [show 4*M^(ν/2) ≤ M^ν by rw [id];exact he,hp.2.2]
  have hs' := (box_scale_size (Finset.mem_product.mp hs).1).2
  let L := weilDivisorLimit M h g
  have hL : (L:ℝ) ≤ 6*M := wide_limit hm1 hhm hg0
  push_cast at hs'
  have hA' : A ≤ 42*M := by change A ≤ 2*((L:ℝ)+1) at hs';linarith
  have h1 : (1:ℝ) ≤ ((h/g:ℕ):ℝ) := by exact_mod_cast hd0
  have hhk : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ)≤1/2) H0.le]
  have hr : 1/2 ≤ Real.sqrt (((h/g:ℕ):ℝ)*H*K) := Real.le_sqrt_of_sq_le (by
    nlinarith only [hhk,mul_le_mul_of_nonneg_right h1 (show 0 ≤ H*K by positivity)])
  have hu : 2 ≤ 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K) := by
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have big : 2 ≤ τ*M^2 := by
    dsimp only [τ];rw [div_mul_eq_mul_div,le_div_iff₀ hA]
    nlinarith only [hA',mul_le_mul_of_nonneg_right hm42 hm.le,mul_le_mul_of_nonneg_right hu (sq_nonneg M)]
  obtain ⟨hz,hab⟩ := Habs hm1 hp.1 big zlarge
  exact ⟨hp.1,hz,hab.trans (pow_le_pow_right₀ hz (Nat.sub_le_sub_right (le_max_left ..) _))⟩

set_option maxHeartbeats 1300000 in
theorem uniform_retained_arithmetic_rectangle {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → budget M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool),
    (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let R := (2:ℝ)^j
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    let Y := 8*max z (τ/2)
    ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
      D*(R*windowBudget W x/Real.sqrt (z/2))*((2+max 0 (Real.log (2/τ)))/Y*
      Real.sqrt (C*(Y^2+√((h/g:ℕ):ℝ))*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
      Real.sqrt (C*(Y^2+4*K*Q/((h/g:ℕ):ℝ))*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨N,hN,HD⟩ := uniform_stationary_sieve_domain hν hν'
  obtain ⟨C,hC,S⟩ := sparse_arithmetic_rectangle hε hε'
  obtain ⟨A,hA,HA⟩ := uniform_mixed_jets true N
  obtain ⟨E,hE,HE⟩ := uniform_mixed_jets false 6
  refine ⟨C,4*windowConstant A E,hC,mul_nonneg (by norm_num) (windowConstant_nonneg hA hE),?_⟩
  filter_upwards [HD,eventually_ge_atTop (1:ℝ)] with M dom hm
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  have hg' := Nat.pos_of_mem_divisors hg
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hd := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg'
  have eq : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hM := zero_lt_one.trans_le hm
  have hx0 : 0 < x := by linarith [hx.1]
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  let R := (2:ℝ)^j
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let V := v*τ/2
  have hR : 0 < R := by dsimp [R];positivity
  have dom' := dom h shift g i j k l Δ H K x hg hs hΔ hx.1 hH hK uk ku bl lb hret
  change 0 < τ ∧ 1 ≤ |z| ∧ Real.sqrt (2/τ) ≤ |z|^(N-1) at dom'
  have hz0 : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) dom'.1
  rw [abs_of_pos hz0] at dom'
  have ev : |v*τ|=z := by
    dsimp only [v];rw [eq,mul_assoc];change |orientation flip*z|=z
    cases flip <;> simp only [orientation,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,abs_neg,abs_of_pos hz0]
  have eV : |V|=z/2 := by dsimp only [V];rw [abs_div,ev,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have V0 : V ≠ 0 := abs_pos.mp (by rw [eV];positivity)
  have rho := stationary_band_radius hM hx hg' H0 K0 uk ku bl lb hret
  have hpR := rho 1 1
  have coord : boundedCoordinate 1=1 := (boundedCoordinate_eq (by norm_num : (1:ℝ) ∈ Icc 1 (3/2))).2
  change p*Real.sqrt (boundedCoordinate 1/boundedCoordinate 1) ∈ Icc (1/32:ℝ) 32 at hpR
  simp [coord] at hpR
  have hp : p ∈ Icc (0:ℝ) 64 := ⟨by linarith [hpR.1],by linarith [hpR.2]⟩
  have hr (a b : ℝ) : p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64 :=
    ⟨by linarith [(rho a b).1],by linarith [(rho a b).2]⟩
  have B0 : 0 ≤ windowBudget W x := by dsimp [windowBudget];positivity
  let T := R*windowBudget W x/Real.sqrt |V|
  have hT : 0 ≤ T := by dsimp [T];positivity
  have H₁ := HA W h g i R x p V hx0 hR.le V0 hp hr
  have H₂ := HE W h g i R x p V hx0 hR.le V0 hp hr
  have hab : Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := ev ▸ dom'.2.2
  have out := S W hW h g i M R x H K hM hx hR H0 K0 hg' hd U B flip hu hb hU hB N (T*A) (T*E) hN
    (mul_nonneg hT hA) (mul_nonneg hT hE) hH (ev ▸ dom'.2.1) hab
    (fun j hj t ht => by
      rw [show T*A = R*windowBudget W x*A/Real.sqrt |V| by dsimp only [T];ring]
      exact H₁ j hj t ht)
    (fun j hj t ht => by
      rw [show T*E = R*windowBudget W x*E/Real.sqrt |V| by dsimp only [T];ring]
      exact H₂ j hj t ht)
  dsimp only at out ⊢
  rw [windowConstant_factor,show |orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))*τ|=z from ev] at out
  dsimp only [T] at out;rw [eV] at out
  apply out.trans_eq
  dsimp only [R,z,τ];ring

def sparseRectangleCost (C D R wt z τ Q K d ε : ℝ) :=
  let Y := 8*max z (τ/2)
  D*(R*wt/Real.sqrt (z/2))*((2+max 0 (Real.log (2/τ)))/Y*
    Real.sqrt (C*(Y^2+√d)*((Q+1)*Y)^ε)*Real.sqrt (C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε))

set_option maxHeartbeats 1300000 in
theorem uniform_masked_arithmetic_bound {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → budget M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      2*((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ)+1:ℝ)*sparseRectangleCost C D (2^j) (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε *
      Real.sqrt (∑ u ∈ U,‖frequencyCoeff flip u‖^2)*Real.sqrt (B.card:ℝ) := by
  classical
  obtain ⟨C,D,hC,hD,HC⟩ := uniform_retained_arithmetic_rectangle hν hν' hε hε'
  obtain ⟨N,hN,HD⟩ := uniform_stationary_sieve_domain hν hν'
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [HC,HD,eventually_ge_atTop (1:ℝ)] with M main dom hM
  intro h shift g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  let Q := ((h/g:ℕ):ℝ)*H
  let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let R := (2:ℝ)^j
  let cost := sparseRectangleCost C D R (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε
  let F (u b : ℕ) := frequencyCoeff flip u*∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) R x
  let P (u b : ℕ) := retainedMode M Δ (M^ν) g (i,j) (orientedK flip u) (orientedL flip b)
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hx0 : 0 < x := by linarith [hx.1]
  have hK0 : 0 < K := by linarith
  have hH0 : 0 < H := by linarith
  have dH := dom h shift g i j k l Δ H K x hg hgrid hΔ hx.1 hH hK uk ku bl lb hret
  have hτ : 0 < τ := dH.1
  have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) hτ
  have hQ : 0 ≤ Q := by dsimp only [Q];positivity
  have hcost : 0 ≤ cost := by dsimp only [cost,sparseRectangleCost,windowBudget,R];positivity
  have rect (A : Finset ℕ) (hA : A ⊆ U) (B' : Finset ℕ) (hB' : B' ⊆ B) :
      ‖rectangleForm F A B'‖ ≤ cost*Real.sqrt (∑ u ∈ A,‖frequencyCoeff flip u‖^2)*Real.sqrt (∑ _b ∈ B',(1:ℝ)) := by
    have out := main h shift g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW A B' flip
      (fun u h => hu _ (hA h)) (fun b h => hb _ (hB' h)) (fun u h => hU _ (hA h)) (fun b h => hB _ (hB' h))
    have eq : rectangleForm F A B'=arithmeticRectangle W h g i M R x flip A B' := by simp only [rectangleForm,arithmeticRectangle,F,Finset.mul_sum]
    rw [eq];apply out.trans_eq
    let Y := 8*max z (τ/2)
    have pQ : 0 ≤ C*(Y^2+√((h/g:ℕ):ℝ))*((Q+1)*Y)^ε := by dsimp only [Y];positivity
    have pK : 0 ≤ C*(Y^2+4*K*Q/((h/g:ℕ):ℝ))*((K+1)*Y)^ε := by dsimp only [Y];positivity
    change _ = sparseRectangleCost C D R (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε*_*_
    dsimp only [sparseRectangleCost]
    rw [Real.sqrt_mul pQ,Real.sqrt_mul pK];simp only [Finset.sum_const,nsmul_eq_mul,mul_one];ring
  have rank (b : ℕ) (h : b ∈ B) : 0 ≤ b ∧ b < 0+2^(Nat.log 2 ⌊2*K⌋₊+1) := by
    have upper : b ≤ ⌊2*K⌋₊ := Nat.le_floor (by linarith [(div_le_iff₀ hK0).mp (hB b h).2])
    exact ⟨Nat.zero_le _,by simpa only [zero_add] using upper.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) _)⟩
  have conv (u : ℕ) (hu' : u∈U) (a : ℕ) (_ : a∈B) (b : ℕ) (hb' : b∈B) (c : ℕ) (_ : c∈B)
      (pa : P u a) (pc : P u c) (e₁ : a ≤ b) (e₂ : b ≤ c) : P u b := by
    apply retained_fiber_convex (k:=orientedK flip u) (a:=orientedL flip a) (c:=orientedL flip c) _ pa pc
    · cases flip <;> simpa [orientedL] using e₁
    · cases flip <;> simpa [orientedL] using e₂
    · have up := hu u hu';have bp := hb b hb';cases flip <;> simp [orientedL,orientedK] <;> positivity
  have bound := interval_sieve F id P (fun u => ‖frequencyCoeff flip u‖^2) (fun _ => (1:ℝ))
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) hcost (Nat.log 2 ⌊2*K⌋₊+1) 0 U B rank conv rect
  simpa only [maskedArithmeticRectangle,F,P,R,Finset.sum_const,nsmul_eq_mul,mul_one] using bound

end UniformDivisor.Spectral
end
end

/-! ## Wide Cost -/

section
/-! The cost of one stationary rectangle, with unrestricted ratio of shift to scale. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set DiAdditiveResearch.Arithmetic

set_option maxHeartbeats 700000 in
theorem effective_cost_sq {Y Z M R g d H K : ℝ} (hy : 0 < Y) (hz : 0 < Z) (hm : 0 < M)
    (hg : 1 ≤ g) (hd : 0 < d) (hh : 0 < H) (hk : 0 < K)
    (hb : H*K ≤ 400*g*Y^2) (bal : K*g*R^2 ≤ 128*H*M) :
    (loss Y (√d) (4*K*(d*H)/d) * (R*Y/√Z*√(K/H)))^2 ≤
      1601*128*M*((Y^2+√(g*d))/Z) := by
  have gp := one_pos.trans_le hg
  have a : Y^2+4*K*(d*H)/d ≤ 1601*g*Y^2 := by
    rw [show 4*K*(d*H)/d=4*(H*K) by field_simp]
    nlinarith only [hb,mul_le_mul_of_nonneg_right hg (sq_nonneg Y)]
  have b := Real.sqrt_le_sqrt (le_mul_of_one_le_left hd.le hg)
  unfold loss
  simp only [mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ Y^2+√d),
    Real.sq_sqrt (by positivity : 0 ≤ Y^2+4*K*(d*H)/d),Real.sq_sqrt (by positivity : 0 ≤ K/H),
    Real.sq_sqrt hz.le]
  calc
    _ ≤ (Y^2+√(g*d))*(1601*g*Y^2)/(Y^2)^2 * (R^2*Y^2/Z*(K/H)) := by gcongr
    _ = 1601*(K*g*R^2)*((Y^2+√(g*d))/Z)/H := by field_simp
    _ ≤ 1601*(128*H*M)*((Y^2+√(g*d))/Z)/H := by gcongr
    _ = _ := by field_simp

def wideConstant := √(1601*128*(8192*Real.pi+1))
lemma wideConstant_nonneg : 0 ≤ wideConstant := Real.sqrt_nonneg _

theorem effective_budget {M f T : ℝ} (hm : 0 < M) (hf : 0 ≤ f) (ht : 0 ≤ T) :
    1601*128*M*((4096*Real.pi*(M^(1/3:ℝ)+√f)+√f)*T) ≤
      wideConstant^2*(budget M f)^2*T := by
  obtain ⟨a,b⟩ := budget_square hm hf
  unfold wideConstant
  rw [Real.sq_sqrt (by positivity),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  nlinarith only [mul_le_mul_of_nonneg_left a Real.pi_pos.le,
    mul_le_mul_of_nonneg_left b Real.pi_pos.le,b]

set_option maxHeartbeats 700000 in
theorem effective_cost {Y Z M A R g d H K Δ x ν f : ℝ}
    (hy : 0 < Y) (hz : 1 ≤ Z) (hm : 1 ≤ M) (hA : 0 < A) (hR : 0 < R)
    (hg : 1 ≤ g) (hd : 0 < d) (hH : 0 < H) (hK : 0 < K)
    (hΔ : budget M f ≤ Δ) (hn : 0 < ν) (hgd : g*d = f) (hf : f ≤ M^2)
    (hx : x ∈ Icc (M/2) (4*M)) (ha : A^2 ≤ 200*max M f)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*max x (f/4)*H*K)
    (eq' : Z^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M) (cut : Δ*H ≤ 8*g*A*R*M^ν) :
    loss Y (√d) (4*K*(d*H)/d) * (R*Y/√Z*√(K/H)) ≤
      wideConstant*budget M f*M^(ν/2) := by
  have hp := one_pos.trans_le hm
  have gp := one_pos.trans_le hg
  have zp := one_pos.trans_le hz
  have fp := (mul_pos gp hd).trans_eq hgd
  have bp := one_pos.trans_le (budget_ge (f:=f) hm)
  have dp := bp.trans_le hΔ
  have T := Real.one_le_rpow hm hn.le
  have hb := wide_parameters hp hg hH hK hx.1 ha eq
  have a := spectral_height hp hA hR gp hH hK dp hx.2 eq' bal cut
  have b := effective_ratio hp fp gp hA zp hx.1 eq eq'
  have e := wide_ratio_bound hm fp hf T hz hΔ b a
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg wideConstant_nonneg bp.le) (by positivity))
  apply (effective_cost_sq hy zp hp hg hd hH hK hb bal).trans
  rw [hgd,mul_pow,mul_pow,show (M^(ν/2))^2=M^ν by rw [sq,←Real.rpow_add hp,add_halves]]
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (effective_budget hp fp.le (by positivity))

end UniformDivisor.Spectral
end
end

/-! ## Retained Cell -/

section
/-!
Uniform stationary phase bound for a pair of frequency intervals.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem separate_masked_cost {C D R w z τ Q K d ε H E S J : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hw : 0 ≤ w) (hz : 0 < z)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hd : 0 < d) (_hH : 0 < H) (_hlog : 0 ≤ 2+max 0 (Real.log (2/τ)))
    (e : E*S ≤ 2*√(K/H)) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (qj : ((Q+1)*(8*max z (τ/2)))^ε ≤ J) (kj : ((K+1)*(8*max z (τ/2)))^ε ≤ J) :
    sparseRectangleCost C D R w z τ Q K d ε * E*S ≤
      8*C*D*loss (8*max z (τ/2)) (√d) (4*K*Q/d)*J*(2+max 0 (Real.log (2/τ)))*w*(R*(8*max z (τ/2))/√(8*z)*√(K/H)) := by
  let Y := 8*max z (τ/2)
  let F := loss Y (√d) (4*K*Q/d)
  have hY : 0 < Y := by dsimp only [Y];positivity
  have hJ : 0 ≤ J := (Real.rpow_nonneg (by positivity) _).trans qj
  have hF : 0 ≤ F := loss_nonneg ..
  have big : 0 ≤ C*(F*Y^2)*J := by positivity
  have fac (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : ((a+1)*Y)^ε ≤ J) :
      √(C*(Y^2+b)*((a+1)*Y)^ε) ≤ √(C*(Y^2+b)*J) := by gcongr
  have sf : √(C*(Y^2+√d)*((Q+1)*Y)^ε)*√(C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε) ≤ C*(F*Y^2)*J := by
    apply (mul_le_mul (fac Q (√d) hQ (by positivity) qj) (fac K (4*K*Q/d) hK (by positivity) kj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    have eq : F*Y^2 = √(Y^2+√d)*√(Y^2+4*K*Q/d) := div_mul_cancel₀ _ (by positivity)
    rw [eq,← Real.sqrt_mul (by positivity),
      show C*(Y^2+√d)*J*(C*(Y^2+4*K*Q/d)*J) = (C*J)^2*((Y^2+√d)*(Y^2+4*K*Q/d)) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity)]
    ring
  have pre : 0 ≤ D*(R*w/√(z/2))*((2+max 0 (Real.log (2/τ)))/Y) := by positivity
  have e' := mul_le_mul sf e (mul_nonneg hE hS) big
  have b := mul_le_mul_of_nonneg_left e' pre
  have sy : √(8*z) = 4*√(z/2) := by
    have id : 8*z = 16*(z/2) := by ring
    rw [id,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)];norm_num
  change _ ≤ 8*C*D*F*J*(2+max 0 (Real.log (2/τ)))*w*(R*Y/√(8*z)*√(K/H))
  calc
    _ = (D*(R*w/√(z/2))*((2+max 0 (Real.log (2/τ)))/Y))*
          ((√(C*(Y^2+√d)*((Q+1)*Y)^ε)*√(C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε))*(E*S)) := by
            unfold sparseRectangleCost;dsimp only [Y];ring
    _ ≤ _ := b
    _ = _ := by
      rw [sy]
      field_simp [hY.ne',(Real.sqrt_pos.mpr (by positivity : 0 < z/2)).ne'];ring

set_option maxHeartbeats 1300000 in
theorem uniform_retained_cell_power {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → budget M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      P*budget M h*M^(5*ν/2+14*ε)*windowBudget W x := by
  obtain ⟨C,D,hC,hD,Hrect⟩ := uniform_masked_arithmetic_bound hν hν' hε hε'
  let L := 2+8/(ν*Real.log 2)
  let G := 2+3/ν
  have hc := wideConstant_nonneg
  have Lpos : 0 ≤ L := by dsimp only [L];have := Real.log_pos (by norm_num : (1:ℝ)<2);positivity
  have Gpos : 0 ≤ G := by dsimp only [G];positivity
  refine ⟨2*L*(8*C*D)*G*wideConstant,by positivity,?_⟩
  obtain ⟨N,_,domain⟩ := uniform_stationary_sieve_domain hν hν'
  filter_upwards [domain,Hrect,eventually_ge_atTop (1600:ℝ),eventually_ge_atTop (4*(16*Real.pi)^2)] with M dom Hrect hm hmπ
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let d : ℝ := (h/g:ℕ)
  let Q := d*H
  let τ := 2*Real.pi*√(Q*K)/A
  let z := √(x/(h:ℝ))*τ
  let Y := 8*max z (τ/2)
  let J := M^(14*ε)
  let w := windowBudget W x
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hhM : (h:ℝ) ≤ M^2 := shift
  have hx0 : 0 < x := by linarith [hx.1]
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hg' := Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)
  have hd0 := Nat.div_pos hg' hg0
  have hgd : (g:ℝ)*d = h := by dsimp only [d];exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
  have d1 : 1 ≤ d := by dsimp only [d];exact_mod_cast hd0
  have dM : d ≤ M^2 := (by dsimp only [d];exact_mod_cast Nat.div_le_self h g : d ≤ (h:ℝ)).trans hhM
  have A1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have R1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have Hp : 0 < H := by linarith
  have Kp : 0 < K := by linarith
  have Ap := zero_lt_one.trans_le A1
  have Rp := zero_lt_one.trans_le R1
  have dpos := zero_lt_one.trans_le d1
  have qpos : 0 ≤ Q := mul_nonneg dpos.le Hp.le
  have τpos : 0 < τ := by dsimp [τ,Q];positivity
  have zp : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh0))) τpos
  have yp : 0 < Y := by dsimp only [Y];positivity
  have hΔ' : M^(2/3:ℝ) ≤ Δ := budget_width hm1 hν hΔ
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans hΔ'
  have hT := Real.rpow_pos_of_pos hm0 ν
  have hTM : M^ν ≤ M := (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : ν ≤ 1)).trans_eq (Real.rpow_one _)
  have hm2 : M ≤ M^2 := le_self_pow₀ hm1 (by decide)
  have ha : A^2 ≤ 200*max M (h:ℝ) := (wide_axes hm1 (le_max_left ..) (le_max_right ..) hg hs).1
  have ar : (g:ℝ)*A*R ≤ 200*M^2 := (wide_axes hm1 hm2 hhM hg hs).2.2
  have yid : Y^2*g*A^2=(16*Real.pi)^2*max x ((h:ℝ)/4)*H*K :=
    effective_height (Nat.cast_pos.mpr hg0) dpos hx0 Hp Kp Ap hgd
  have zid : (8*z)^2*g*A^2=(16*Real.pi)^2*x*H*K := physical_Y_square (Nat.cast_pos.mpr hg0) dpos hx0 Hp Kp Ap hgd
  have xle : max x ((h:ℝ)/4) ≤ 4*M^2 := max_le (by linarith [hx.2]) (by linarith)
  obtain ⟨bal,cut⟩ := genuine_block_scales hm0 ((by norm_num : (0:ℝ) ≤ 1).trans Δ1) hk hk' hl ret
  obtain ⟨_,k6,q14,k14⟩ := wide_polynomial_ranges hm hmπ g1 dM A1 R1 Hp.le Kp.le yp.le hT.le hTM Δ1 xle ar yid bal cut
  have Jq := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (d*H+1)*Y) q14 hε.le
  have Jk := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (K+1)*Y) k14 hε.le
  have hτbound : 2/τ ≤ M^3 := by
    have hk2 : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ) ≤ 1/2) Hp.le]
    have root : 1/2 ≤ √(Q*K) := Real.le_sqrt_of_sq_le (by dsimp only [Q];nlinarith only [hk2,mul_le_mul_of_nonneg_right d1 (mul_nonneg Hp.le Kp.le)])
    have num : 2 ≤ 2*Real.pi*√(Q*K) := by nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left root Real.pi_pos.le]
    have hA : A ≤ 200*M^2 := by
      apply le_trans _ ar
      nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le g1 R1) Ap.le]
    have aτ : 2 ≤ A*τ := by dsimp only [τ];field_simp;linarith only [num]
    apply (div_le_iff₀ τpos).mpr
    apply aτ.trans (mul_le_mul_of_nonneg_right (hA.trans _) τpos.le)
    nlinarith only [mul_le_mul_of_nonneg_right (show 200 ≤ M by linarith) (sq_nonneg M)]
  have logs := mask_log_cost hν (by linarith : 3 ≤ M) Kp.le k6 τpos hτbound
  have en := band_energy_product Hp Kp U B flip hu hb hu' hb'
  have wpos : 0 ≤ w := by dsimp only [w,windowBudget];positivity
  have hz : 1 ≤ 8*z := by
    have e : 1 ≤ |z| := (dom h shift g i j k l Δ H K x hg hs hΔ hx.1 hH hK hk hk' hl hl' ret).2.1
    rw [abs_of_pos zp] at e
    linarith
  have logpos := le_max_left 0 (Real.log (2/τ))
  have lc : 0 ≤ 2+max 0 (Real.log (2/τ)) := by linarith
  have cost := separate_masked_cost hC.le hD Rp.le wpos zp qpos Kp.le dpos Hp lc en
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) Jq Jk
  let F := loss Y (√d) (4*K*Q/d)
  have Fpos : 0 ≤ F := loss_nonneg ..
  have sc' : F*(R*Y/√(8*z)*√(K/H)) ≤ wideConstant*budget M h*M^(ν/2) := by
    have bΔ : budget M h ≤ Δ := (le_mul_of_one_le_right
      (zero_le_one.trans (budget_ge hm1)) (Real.one_le_rpow hm1 (by positivity))).trans hΔ
    exact effective_cost yp hz hm1 Ap Rp g1 dpos Hp Kp bΔ hν hgd hhM hx ha yid zid bal cut
  have bound := Hrect h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let depth : ℝ := ((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ):ℝ)+1
  have dep : 0 ≤ depth := by dsimp only [depth];positivity
  have ml : depth ≤ L*M^ν := logs.1
  have gl : 2+max 0 (Real.log (2/τ)) ≤ G*M^ν := by
    rcases le_total 0 (Real.log (2/τ)) with e|e
    · rw [max_eq_right e]; exact logs.2
    · rw [max_eq_left e,add_zero]
      have a : 2 ≤ G := le_add_of_nonneg_right (by positivity)
      exact a.trans (le_mul_of_one_le_right Gpos (Real.one_le_rpow hm1 hν.le))
  have mulb := mul_le_mul_of_nonneg_left cost (show 0 ≤ 2*depth by positivity)
  have fin := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (show 2*depth ≤ 2*(L*M^ν) by linarith only [ml])
    (le_refl (8*C*D*J)) (by dsimp only [J];positivity) (by positivity)) gl lc (by dsimp only [J];positivity)) (le_refl w) wpos (by dsimp only [J];positivity)) sc' (by positivity) (by dsimp only [J];positivity)
  calc
    _ ≤ 2*depth*(sparseRectangleCost C D R w z τ Q K d ε * _ * _) := bound.trans_eq (by dsimp only [depth,R,w,z,τ,Q,d,A];ring)
    _ ≤ _ := mulb
    _ = 2*depth*(8*C*D*J)*(2+max 0 (Real.log (2/τ)))*w*(F*(R*Y/√(8*z)*√(K/H))) := by dsimp only [F,Y]; ring
    _ ≤ _ := fin
    _ = _ := by
      have id : M^(5*ν/2+14*ε) = M^ν*M^(14*ε)*M^ν*M^(ν/2) := by
        rw [←Real.rpow_add hm0,←Real.rpow_add hm0,←Real.rpow_add hm0];congr 1;ring
      rw [id];dsimp only [J];ring

end UniformDivisor.Spectral
end
end

/-! ## Retained -/

section
/-!
Summing the frequency intervals, the radial grids, and the divisors of h.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem uniform_integrated_cell_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (Δ H K : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → budget M h * M^(2*ν) ≤ Δ → 1/2 ≤ H → 1/2 ≤ K →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤
      C*budget M h*M^(5*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := uniform_retained_cell_power hn hn' he he'
  refine ⟨C,hC,?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ)] with M bound hm
  intro h shift g i j Δ H K hg hs hΔ hH hK W hW f U B hu hb hv hz
  have mpos := zero_lt_one.trans_le hm
  have ab : M/2 ≤ 4*M := by linarith
  have vi : IntervalIntegrable (windowBudget W) volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0<x)))).intervalIntegrable_of_Icc ab
  obtain ⟨bi,eq⟩ := integrated_retained_cell W hW h g i j (Nat.pos_of_mem_divisors hg) mpos Δ (M^ν) f U B
  rw [←eq]
  change _ ≤ _ * ∫ x in (M/2)..(4*M),windowBudget W x
  rw [←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm ab).trans
  apply intervalIntegral.integral_mono_on ab bi.norm (vi.const_mul _)
  intro x hx
  by_cases ex : ∃ u∈U,∃ b∈B,retainedMode M Δ (M^ν) g (i,j) (orientedK f u) (orientedL f b)
  · obtain ⟨u,uu,b,bb,ret⟩ := ex
    have Hp : 0 < H := by linarith
    have Kp : 0 < K := by linarith
    have uk : |((orientedK f u:ℤ):ℝ)| = (u:ℝ) := by cases f <;> simp [orientedK]
    have bl : |((orientedL f b:ℤ):ℝ)| = (b:ℝ) := by cases f <;> simp [orientedL]
    apply bound h shift g i j (orientedK f u) (orientedL f b) Δ H K x hg hs hΔ hx hH hK _ _ _ _ ret W
      (hW.of_le (by norm_num)) U B f hu hb hv hz
    · rw [uk];linarith [(le_div_iff₀ Hp).mp (hv u uu).1]
    · rw [uk];linarith [(div_le_iff₀ Hp).mp (hv u uu).2]
    · rw [bl];linarith [(le_div_iff₀ Kp).mp (hz b bb).1]
    · rw [bl];linarith [(div_le_iff₀ Kp).mp (hz b bb).2]
  · have zero : maskedArithmeticRectangle W h g i j M Δ (M^ν) x f U B = 0 :=
      Finset.sum_eq_zero fun u uu => Finset.sum_eq_zero fun b bb => ite_eq_right (fun hp => ex ⟨u,uu,b,bb,hp⟩)
    have xpos : 0 < x := by linarith [hx.1]
    have hbudget : 0 < budget M h := one_pos.trans_le (budget_ge (by linarith))
    rw [zero,norm_zero];dsimp only [windowBudget];positivity

set_option maxHeartbeats 1300000 in
theorem uniform_signed_box_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (Δ : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → budget M h * M^(2*ν) ≤ Δ →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ),
    U ⊆ Finset.Icc 1 ⌊M^6⌋₊ → B ⊆ Finset.Icc 1 ⌊M^6⌋₊ →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤ D*budget M h*M^(9*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := uniform_integrated_cell_power hn hn' he he'
  obtain ⟨L,hL,lb⟩ := band_labels_bound hn
  refine ⟨L^2*C,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (3:ℝ)] with M bound hm
  intro h shift g i j Δ hg hs hΔ W hW f U B hu hb
  let N := ⌊M^6⌋₊
  let S := bandLabels N
  let q := 5*ν/2+14*ε
  let E := C*budget M h*M^q*cutoffVariation W M
  have hm0 : 0 < M := by linarith
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hbudget : 0 < budget M h := one_pos.trans_le (budget_ge (by linarith))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hp {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :=
    (Finset.mem_Icc.mp (sub (Finset.mem_filter.mp uu).1)).1
  have b1 (a : ℕ × Bool) : 1/2 ≤ bandScale a := by
    have v : (1:ℝ) ≤ 2^a.1 := one_le_pow₀ (by norm_num)
    unfold bandScale;split <;> linarith
  have rat {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :
      (u:ℝ)/bandScale a ∈ Icc (1:ℝ) (3/2) := by
    rw [←(Finset.mem_filter.mp uu).2];exact (subBand_ratio (hp sub a u uu)).2
  have cell (a c : ℕ × Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (bandFiber U a) (bandFiber B c)‖ ≤ E :=
    bound h shift g i j Δ (bandScale a) (bandScale c) hg hs hΔ (b1 a) (b1 c) W hW f _ _ (hp hu a) (hp hb c) (rat hu a) (rat hb c)
  rw [weighted_band_partition W h g i j M Δ (M^ν) f U B N (fun u uu => (Finset.mem_Icc.mp (hu uu)).2) (fun b bb => (Finset.mem_Icc.mp (hb bb)).2)]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => cell a c))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc := lb M hm
  have pow := mul_le_mul hc hc (Nat.cast_nonneg _) (mul_nonneg hL (Real.rpow_nonneg hm0.le _))
  calc _ = ((bandLabels N).card:ℝ)*(bandLabels N).card*E := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right pow hE
       _ = _ := by
         have id : M^(9*ν/2+14*ε) = M^ν*M^ν*M^q := by
           rw [←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
         rw [id];dsimp only [E];ring

set_option maxHeartbeats 1300000 in
theorem uniform_global_retained_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (Δ η : ℝ), budget M h * M^(2*ν) ≤ Δ → η ≤ 1 →
      ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W →
      ‖modePortion W h M Δ η (retainedMode M Δ (M^ν))‖ ≤ C*(h.divisors.card:ℝ)*budget M h*M^(13*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨D,hD,main⟩ := uniform_signed_box_power hn hn' he he'
  obtain ⟨K,hK,grid⟩ := radial_grid_log_budget hn
  refine ⟨8*K*D,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (1600:ℝ)] with M Hbox hm
  intro h shift Δ η hΔ hη W hW
  let N := ⌊M^6⌋₊
  let q := 9*ν/2+14*ε
  let E := D*budget M h*M^q*cutoffVariation W M
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hh : (h:ℝ) ≤ M^2 := shift
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans (budget_width hm1 hn hΔ)
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hbudget : 0 < budget M h := one_pos.trans_le (budget_ge (by linarith))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  let Z (g : ℕ) (s : ℕ × ℕ) := ∑ k∈boxFrequencies (gridCutoff M Δ η g s),(2*(Real.pi:ℂ)*I*k)⁻¹*
    ∑ l∈(Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋) ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter
      (retainedMode M Δ (M^ν) g s k),frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have gs (g : ℕ) (hg : g∈h.divisors) (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) : ‖Z g s‖ ≤ 2*E := by
    obtain ⟨i,j⟩ := s
    let S := boxFrequencies (gridCutoff M Δ η g (i,j))
    have eq : Z g (i,j) = _ := wide_signed_rows W h g i j (T:=M^ν) hm hh hg hs Δ1 hη
    have bp (f : Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (signedRows S N f) (Finset.Icc 1 N)‖ ≤ E :=
      Hbox h shift g i j Δ hg hs hΔ W hW f _ _ (Finset.filter_subset ..) (Finset.Subset.rfl)
    rw [eq];exact (norm_add_le ..).trans ((add_le_add (bp false) (bp true)).trans_eq (by ring))
  have gsum (g : ℕ) (hg : g∈h.divisors) : ‖∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ K*(M^ν)^2*(2*E) := by
    let n := weilDivisorLimit M h g
    have nM : (n:ℝ) ≤ 20*M := (wide_limit hm1 hh (Nat.pos_of_mem_divisors hg)).trans (by linarith)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (gs g hg)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (grid n M hm1 nM) (by positivity)
  change ‖(4:ℂ)*∑ g∈h.divisors,∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum gsum)) (by norm_num : (0:ℝ)≤4)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have id : M^(13*ν/2+14*ε) = (M^ν)^2*M^q := by
    rw [sq,←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
  rw [id];dsimp only [E];exact le_of_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Oscillation -/

section
/-!
A frequency bound independent of the common divisor g. The common divisor
shortens both axes of the grid. We use this before counting weak modes.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem grid_axis {h g i : ℕ} {M : ℝ} (hm : 1 ≤ M) (hh : (h:ℝ) ≤ M) (hg : 0 < g)
    (hn : 1 ≤ weilDivisorLimit M h g) (hi : i ∈ radialScales (weilDivisorLimit M h g)) :
    ((g:ℝ)*(2:ℝ)^i)^2 ≤ 400*M := by
  let N := weilDivisorLimit M h g
  have hm0 := one_pos.trans_le hm
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ 4*M+h := by positivity
  have a : (N:ℝ)*g ≤ 2*√(4*M+h) := (le_div_iff₀ hg0).mp
    (Nat.floor_le (show 0 ≤ 2*√(4*M+h)/(g:ℝ) by positivity))
  have b : (2:ℝ)^i ≤ 4*N := by
    have e := (box_scale_size hi).2
    push_cast at e
    change (2:ℝ)^i ≤ 2*((N:ℝ)+1) at e
    linarith
  have c : (g:ℝ)*(2:ℝ)^i ≤ 8*√(4*M+h) := by
    nlinarith only [a,mul_le_mul_of_nonneg_left b hg0.le]
  refine (pow_le_pow_left₀ (by positivity) c 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hp]
  linarith

theorem grid_area {h g i j : ℕ} {M : ℝ} (hm : 1 ≤ M) (hh : (h:ℝ) ≤ M) (hg : 0 < g)
    (hn : 1 ≤ weilDivisorLimit M h g)
    (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g)) :
    (g:ℝ)*((2:ℝ)^i)^2 ≤ 400*M ∧ (g:ℝ)*(2:ℝ)^i*(2:ℝ)^j ≤ 400*M := by
  have a := grid_axis hm hh hg hn (Finset.mem_product.mp hs).1
  have b := grid_axis hm hh hg hn (Finset.mem_product.mp hs).2
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have c : (g:ℝ) ≤ (g:ℝ)^2 := le_self_pow₀ g1 (by decide)
  constructor
  · nlinarith only [a,mul_le_mul_of_nonneg_right c (sq_nonneg ((2:ℝ)^i))]
  · nlinarith only [a,b,sq_nonneg ((g:ℝ)*(2:ℝ)^i-(g:ℝ)*(2:ℝ)^j),
      mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (2:ℝ)^i*(2:ℝ)^j)]

theorem frequency_bounds {M A R T : ℝ} {g : ℕ} {k l : ℤ}
    (hm : 0 < M) (ha : 0 < A) (hr : 0 < R) (hg : 0 < g) (ht : 0 ≤ T) (hk : k ≠ 0)
    (hA : (g:ℝ)*A^2 ≤ 400*M) (harea : (g:ℝ)*A*R ≤ 400*M)
    (hsmall : boxOscillation M A R g k l ≤ T) :
    |(k:ℝ)| ≤ 200*2*T ∧ |(l:ℝ)| ≤ 200*2*T^2 := by
  obtain ⟨u,v⟩ := max_le_iff.mp hsmall
  have hu := (div_le_iff₀ (by positivity : 0 < (g:ℝ)*A*R)).mp u
  have hv := (div_le_iff₀ ha).mp v
  have hk' : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (by have hp := abs_pos.mpr hk; omega : (1:ℤ) ≤ |k|)
  constructor
  · apply le_of_mul_le_mul_right _ hm
    nlinarith only [hu,mul_le_mul_of_nonneg_left harea ht]
  · have hmul := mul_le_mul_of_nonneg_left (show M ≤ T*((g:ℝ)*A*R) by
      nlinarith only [hu,mul_le_mul_of_nonneg_right hk' hm.le]) (abs_nonneg (l:ℝ))
    have hsum := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ T*(g:ℝ)*A)
    have hb := mul_le_mul_of_nonneg_left hA (sq_nonneg T)
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [hmul,hsum,hb]

theorem weak_exponent {M ν R X T : ℝ} (hm : 1 ≤ M) (hn : 0 < ν) (hn' : ν ≤ 1/300)
    (hR : 0 ≤ R) (hX : 0 ≤ X) (hR2 : R^2 ≤ 200*M) (hX2 : X^2 ≤ 200*M)
    (hT : T = M^ν) :
    R * X^(ν) * T^16 ≤ 225 * M^(1/2+17*ν) := by
  have hm0 := zero_lt_one.trans_le hm
  have root (y : ℝ) (hy : 0 ≤ y) (he : y^2 ≤ 200*M) : y ≤ 15*M^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sq_sqrt hm0.le
    apply (sq_le_sq₀ hy (by positivity : 0 ≤ 15*Real.sqrt M)).mp
    nlinarith only [he,h,mul_nonneg (show (0:ℝ) ≤ 25 by norm_num) hm0.le]
  have hx := Real.rpow_le_rpow hX (root X hX hX2) (by linarith : 0 ≤ (ν:ℝ))
  have hC : (15:ℝ)^(ν) ≤ 15 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤15)
    (by linarith : (ν:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  rw [hT]
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hm0.le] at hx
  have hA := mul_le_mul (root R hR hR2) (hx.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
    (Real.rpow_nonneg hX _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (M^ν)^16)).trans ?_
  rw [← Real.rpow_mul_natCast hm0.le]
  calc _ = 225*M^(1/2+(1/2)*(ν)+ν*16:ℝ) := by
            rw [Real.rpow_add hm0,Real.rpow_add hm0]; push_cast; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (by norm_num)

end UniformDivisor.Spectral
end
end

/-! ## Weil Average -/

section
/-! Summable majorants for individual Kloosterman rows. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Filter DiAdditiveResearch.Signed DISoft.SR
open scoped Topology

def weight (m q : ℕ) : ℝ := (q.divisors.card:ℝ)*(q.gcd m:ℝ)

theorem weight_nonneg (m q : ℕ) : 0 ≤ weight m q := by unfold weight; positivity

theorem weil_signed_weight (q : ℕ) [NeZero q] {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    ‖signedKl q m n‖ ≤ weight m q * (q:ℝ)^(1/2:ℝ) := by
  rw [signedKl_eq_complete]
  refine (HeathBrown1979.norm_complete_reciprocal_le q (m : ℤ) (n : ZMod q)).trans ?_
  unfold HeathBrown1979.weilEnvelope weight
  simp only [Int.natAbs_natCast]
  rw [Real.sqrt_mul (by positivity), ←Real.sqrt_eq_rpow, mul_assoc]
  have hg : (1:ℝ) ≤ q.gcd m := by exact_mod_cast Nat.gcd_pos_of_pos_right q hm
  gcongr
  exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hg (by decide)⟩

theorem weil_klT_weight (q : ℕ) [NeZero q] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ‖klT n m q‖ ≤ weight m q * (q:ℝ)^(1/2:ℝ) := by
  change ‖DISoft.kl n m q‖ ≤ _
  rw [positive_kl_eq_signed]
  exact weil_signed_weight _ hm _

theorem gcd_sum_le (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (q.gcd m:ℝ) ≤ ∑ d ∈ m.divisors, if d ∣ q then (d:ℝ) else 0 := by
  have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q m,by omega⟩
  have h := Finset.single_le_sum (f := fun d : ℕ => if d ∣ q then (d:ℝ) else 0)
    (fun d (_ : d ∈ m.divisors) => by split <;> positivity) hmem
  simpa only [Nat.gcd_dvd_left,↓reduceIte] using h

theorem weight_sum {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ S : Finset ℕ,
      ∑ j ∈ S, weight m (j+1) * ((j+1:ℕ):ℝ)^(-1-2*η) ≤ C*(m:ℝ)^η := by
  obtain ⟨B,hB,tau⟩ := tau_bound he
  let Z := ∑' n : ℕ, (n:ℝ)^(-1-η)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨B*B*(1+Z),by positivity,?_⟩
  intro m hm S
  let U := S.image (fun j => j+1)
  have row (q : ℕ) (hq : q ∈ U) :
      weight m q * (q:ℝ)^(-1-2*η) ≤
      B * ∑ d ∈ m.divisors, (if d ∣ q then (d:ℝ) else 0) * (q:ℝ)^(-1-η) := by
    have hp : 1 ≤ q := by obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hq; omega
    have hp' : 0 < (q:ℝ) := by positivity
    rw [← Finset.sum_mul]
    unfold weight
    calc
      _ ≤ B*(q:ℝ)^η * (∑ d ∈ m.divisors, if d ∣ q then (d:ℝ) else 0) * (q:ℝ)^(-1-2*η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (tau q hp) (gcd_sum_le q hm)
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = _ := by
        have eq : (q:ℝ)^η*(q:ℝ)^(-1-2*η) = (q:ℝ)^(-1-η) := by
          rw [← Real.rpow_add hp']
          congr 1
          ring
        rw [← eq]
        ring
  rw [show ∑ j ∈ S, weight m (j+1) * ((j+1:ℕ):ℝ)^(-1-2*η) =
    ∑ q ∈ U, weight m q * (q:ℝ)^(-1-2*η) from
    (Finset.sum_image (f := fun q : ℕ => weight m q * (q:ℝ)^(-1-2*η))
      (show Set.InjOn (fun j : ℕ => j+1) (S : Set ℕ) from fun _ _ _ _ h => Nat.add_right_cancel h)).symm]
  apply (Finset.sum_le_sum row).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (divisor_majorant (by linarith : -1-η < -1) hm U) hB.le).trans
  calc
    B*(m.divisors.card*Z) ≤ B*(B*(m:ℝ)^η*(1+Z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (tau m hm) (by linarith) hZ (by positivity)) hB.le
    _ = _ := by ring

theorem weight_tsum {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {Z : ℝ}, 1 ≤ m → 0 ≤ Z → ∀ a : ℕ → ℂ,
      (∀ j : ℕ, ‖a j‖ ≤ Z * (weight m (j+1) * ((j+1:ℕ):ℝ)^(-1-2*η))) →
      ‖∑' j, a j‖ ≤ Z * (C*(m:ℝ)^η) := by
  obtain ⟨C,hC,H⟩ := weight_sum he
  refine ⟨C,hC,?_⟩
  intro m Z hm hz a ha
  by_cases hs : Summable a
  · have t : Tendsto (fun S : Finset ℕ => ∑ j ∈ S, a j) atTop (𝓝 (∑' j, a j)) := hs.hasSum
    apply le_of_tendsto t.norm
    filter_upwards with S
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j (_ : j ∈ S) => ha j)).trans _)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H hm S) hz
  · rw [tsum_eq_zero_of_not_summable hs,norm_zero]
    positivity

end UniformDivisor.Spectral
end
end

/-! ## Fourier Decay -/

section
/-! Decay of the unfolded Poincaré series on the diagonal. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real MeasureTheory DISoft.SR
open scoped FourierTransform

theorem exp_decay {a y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3) (hy : 0 < y) :
    Real.exp (-2*Real.pi*y) ≤ 6*y^(-a) := by
  have hb : y^a ≤ 6*Real.exp y := by
    rcases le_total y 1 with h|h
    · have h1 := Real.rpow_le_one hy.le h ha
      linarith only [h1,Real.one_le_exp hy.le]
    · have h1 := Real.rpow_le_rpow_of_exponent_le h ha'
      have h2 := Real.pow_div_factorial_le_exp y hy.le 3
      norm_num [Nat.factorial] at h1 h2
      linarith only [h1,h2]
  have h1 : y ≤ 2*Real.pi*y := by nlinarith only [Real.pi_gt_three,hy]
  have h2 := Real.exp_le_exp.mpr h1
  rw [neg_mul,neg_mul,Real.exp_neg,Real.rpow_neg hy.le,←div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hb,h2]

def profMass : ℝ := 6 * ∫ t : ℝ, (1+t^2)^(-(3/4:ℝ))

theorem profMass_nonneg : 0 ≤ profMass := mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)

theorem profile_decay {s : ℂ} {a μ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hs : a ≤ s.re-3/4) (hm : 0 < μ) (t : ℝ) :
    ‖fkProf s μ t‖ ≤ 6*μ^(-a) * (1+t^2)^(-(3/4:ℝ)) := by
  have ht : 0 < 1+t^2 := by positivity
  have hre := DISoft.phase_re μ 1 t one_ne_zero
  simp only [Complex.ofReal_one, one_mul] at hre
  unfold fkProf
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, Complex.norm_exp, hre,
    show -2*Real.pi*μ/(1+t^2) = -2*Real.pi*(μ/(1+t^2)) by ring]
  apply (mul_le_mul_of_nonneg_left (exp_decay ha ha' (div_pos hm ht)) (by positivity)).trans
  have h : (1+t^2)^(-s.re+a) ≤ (1+t^2)^(-(3/4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Real.div_rpow hm.le ht.le,Real.rpow_add ht,Real.rpow_neg ht.le a,div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem fourier_decay {s : ℂ} {a μ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hs : a ≤ s.re-3/4) (hm : 0 < μ) (w : ℝ) :
    ‖𝓕 (fkProf s μ) w‖ ≤ profMass * μ^(-a) := by
  have v := DISoft.integrable_one_add_sq_rpow (by norm_num : (1/2:ℝ) < 3/4)
  refine (Real.norm_fourier_le_integral_norm _ w).trans ?_
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
    (v.const_mul (6*μ^(-a))) (Filter.Eventually.of_forall (profile_decay ha ha' hs hm))).trans_eq
  rw [integral_const_mul]
  unfold profMass
  ring

def envelope (z : ℝ) := (z^(-(1/2:ℝ)) + z^(5:ℝ)) * Real.exp (-2*Real.pi*z)

theorem envelope_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ envelope z := by unfold envelope; positivity

theorem envelope_int : IntegrableOn envelope (Ioi 0) := by
  have each (b : ℝ) (hb : -1 < b) :
      IntegrableOn (fun z : ℝ => z^b * Real.exp (-2*Real.pi*z)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=b) (b:=2*Real.pi)
      hb one_pos (by positivity)
    refine h.congr_fun (fun z _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    congr 2
    ring
  unfold envelope
  simp only [add_mul]
  exact (each _ (by norm_num : (-1:ℝ) < -(1/2))).add (each _ (by norm_num : (-1:ℝ) < 5))

theorem envelope_dom {z t : ℝ} (hz : 0 < z) (ht : -(1/2) ≤ t) (ht' : t ≤ 5) :
    z^t * Real.exp (-2*Real.pi*z) ≤ envelope z := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total z 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge hz h ht).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h ht').trans (le_add_of_nonneg_left (by positivity))

theorem scale_envelope {m C : ℝ} (hm : 0 < m) {F : ℝ → ℂ}
    (h : ∀ y : ℝ, 0 < y → ‖F y‖ ≤ C*m*envelope (m*y)) :
    ‖∫ y in Ioi 0, F y‖ ≤ C*(∫ z in Ioi 0, envelope z) := by
  have h1 : IntegrableOn (fun y => envelope (m*y)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff envelope 0 hm).mpr (by rw [mul_zero];exact envelope_int)
  apply (norm_integral_le_of_norm_le (h1.const_mul (C*m))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => h y hy))).trans_eq
  rw [integral_const_mul, integral_comp_mul_left_Ioi envelope _ hm, mul_zero, smul_eq_mul]
  field_simp

end UniformDivisor.Spectral
end
end

/-! ## Poincare Row -/

section
/-! A pointwise estimate for the diagonal Fourier coefficient of a Poincaré series. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set MeasureTheory DISoft.SR
open scoped FourierTransform UpperHalfPlane ComplexConjugate InnerProductSpace
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

theorem profile_powers {σ η m y q : ℝ}
    (hm : 0 < m) (hy : 0 < y) (hq : 0 < q) (P W : ℝ) :
    W*q^(1/2:ℝ) * q^(-2*σ) * y^(1-σ) *
        (P*(m/(q^2*y))^(-(σ-3/4-η))) =
      P * (m/y)^(-(σ-3/4-η)) * y^(1-σ) * (W*q^(-1-2*η)) := by
  let a := σ-3/4-η
  have eq : (m/(q^2*y))^(-a) = (m/y)^(-a)*q^(2*a) := by
    rw [show m/(q^2*y) = m/y/q^2 by ring,Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : 0 ≤ q^2) a,div_inv_eq_mul,←Real.rpow_natCast_mul hq.le]
    norm_num
  have id : q^(1/2:ℝ)*q^(-2*σ)*q^(2*a) = q^(-1-2*η) := by
    rw [←Real.rpow_add hq,←Real.rpow_add hq]
    congr 1
    unfold a
    ring
  rw [eq,←id]
  ring

set_option maxHeartbeats 800000 in
theorem diagonal_profile {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m : ℕ} {s : ℂ} {y : ℝ}, 1 ≤ m → 3/2 ≤ s.re → s.re ≤ 7/2 →
    0 < y →
    ‖fcoef m (poinc m s) y‖ ≤ y^s.re +
      D*(m:ℝ)^η*((m:ℝ)/y)^(-(s.re-3/4-η))*y^(1-s.re) := by
  obtain ⟨C,hC,H⟩ := weight_tsum he
  have hp := profMass_nonneg
  refine ⟨C*profMass,by positivity,?_⟩
  intro m s y hm hs hs' hy
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let a := s.re-3/4-η
  have ha : 0 ≤ a := by unfold a;linarith
  have ha' : a ≤ 3 := by unfold a;linarith
  let Z := profMass * ((m:ℝ)/y)^(-a)*y^(1-s.re)
  have hz : 0 ≤ Z := by unfold Z; positivity
  rw [fcoef_poinc hm hm (by linarith) hy,ite_eq_left rfl]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff,neg_mul,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  apply le_trans _ (le_of_eq (by unfold Z a; ring :
    Z*(C*(m:ℝ)^η) = _))
  apply H hm hz
  intro j
  let q := j+1
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hμ : 0 < (m:ℝ)/((q:ℝ)^2*y) := by positivity
  have hF := fourier_decay (s:=s) ha ha' (by unfold a; linarith) hμ (m*y)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos j),
    Complex.norm_cpow_eq_rpow_re_of_pos hy,show (-2*s).re = -2*s.re by simp,
    show (1-s).re = 1-s.re by simp]
  have hw := weight_nonneg m q
  have hw' : 0 ≤ weight m q * (q:ℝ)^(1/2:ℝ) := by positivity
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weil_klT_weight (j+1) hm m) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hy.le _))
    hF (norm_nonneg _) (mul_nonneg (mul_nonneg hw' (Real.rpow_nonneg hq.le _)) (Real.rpow_nonneg hy.le _))).trans_eq
    (profile_powers hm0 hy hq _ _)

end UniformDivisor.Spectral
end
end
