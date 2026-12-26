import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
import Mathlib

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FullUpper
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenSieve
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open A2Sieve
/- Adapted from A2Sieve.upperRosserDensity_at_natCeil_of_allDepth.
   The proof also works above four. -/
theorem extended_upper
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FullMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenSieve
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open A2Sieve
open GoldbachRoughFifth

/- Unit sieve and threshold arguments adapted from ChenSquareSample.ChenSieve. -/
private theorem unitSieve_mean (P : ℕ) (hP : Squarefree P) (ho) (w : ℕ → ℝ) :
    (unitSieve P hP ho).mainSum w=divisorMean P w := by
  simp only [BoundingSieve.mainSum,divisorMean,unitSieve,progressionDensity,
    ArithmeticFunction.coe_mk,div_eq_mul_inv]

private theorem unitSieve_product (P : ℕ) (hP : Squarefree P) (ho) {z : ℕ}
    (hz : ∀ p ∈ P.primeFactors,p<z) :
    suzukiVProduct (unitSieve P hP ho) (z:ℝ)=localProduct P := by
  change (∏ p ∈ P.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-progressionDensity p))=_
  rw [filter_eq_self.mpr (fun p hp => by exact_mod_cast hz p hp)]
  exact prod_congr rfl (fun p hp => by rw [progressionDensity_prime (Nat.prime_of_mem_primeFactors hp)])

private theorem uniform_local_product :
    ∃ K : ℝ, 2≤K ∧ ∀ P (hP : Squarefree P) (ho),
      HasDimensionOneLocalProductBound (unitSieve P hP ho) K := by
  obtain ⟨J,hJ,hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _,?_⟩
  intro P hP ho a b ha hab
  let A := P.primeFactors.filter (fun p : ℕ => a≤(p:ℝ) ∧ (p:ℝ)<b)
  have hprim (p : ℕ) (hp : p∈A) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  change (∏ p ∈ A, (1-progressionDensity p)⁻¹)≤_
  calc
    _ = ∏ p ∈ A, (1-1/((p:ℝ)-1))⁻¹ := prod_congr rfl (fun p hp => by rw [progressionDensity_prime (hprim p hp)])
    _ ≤ Real.log b/Real.log a*(1+J/Real.log a) := hbound A
      (fun p hp => ⟨hprim p hp,ho p (mem_filter.mp hp).1⟩) a b ha hab (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ _ := by
      have ha' := Real.log_pos (by linarith only [ha] : 1<a)
      have hb' := Real.log_pos (by linarith only [ha,hab] : 1<b)
      gcongr
      exact le_max_right _ _

theorem full_lower {ε s : ℝ} (hε : 0<ε) (hs₂ : 2 ≤ s) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : ℕ), Squarefree P → (∀ p ∈ P.primeFactors,2<p) →
      let z := ⌈(D:ℝ)^(1/s)⌉₊
      2≤z → (∀ p ∈ P.primeFactors,p<z) →
      (suzukiContinuousLowerFactor s-ε)*localProduct P ≤
        divisorMean P (lowerRosserWeight P D) := by
  obtain ⟨K,hK,hlocal⟩ := uniform_local_product
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by constructor <;> norm_num
  obtain ⟨C₁,_,h⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,h⟩ := h C₁ le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) s (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.mp (eventually_all_depth_suzuki_error_half
    (H:=jr1965Section13HatLayers) (C:=C) (K:=K) (s:=s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by linarith) ε hε)
  filter_upwards [eventually_ge_atTop (max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊):ℕ)] with D hD P hP ho z hz hpri
  let S := unitSieve P hP ho
  let depth := 2*((suzukiSupportedBelow S z).card+1)
  have hmain := h S K hK (hlocal P hP ho) D (by omega) s hs₂
    (hσ (D:ℝ) (Nat.ceil_le.mp (by omega))) hz
  have herr := (hE (D:ℝ) (Nat.ceil_le.mp (by omega)) depth).2
  change suzukiVProduct S (z:ℝ)*(suzukiContinuousLowerFactor s-_) ≤ _ at hmain
  have hlow := (mul_le_mul_of_nonneg_left (sub_le_sub_left herr.le (suzukiContinuousLowerFactor s))
    (suzukiVProduct_pos S (z:ℝ)).le).trans hmain
  rw [←mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hpri] at hlow
  have hprod : (unitSieve P hP ho).prodPrimes=P := rfl
  simpa only [S,unitSieve_mean,unitSieve_product P hP ho hpri,hprod,mul_comm (localProduct P)] using hlow

theorem full_upper {ε s : ℝ} (hε : 0<ε) (hs₂ : 3/2 ≤ s) :
    ∀ᶠ D : ℕ in atTop, ∀ (P : ℕ), Squarefree P → (∀ p ∈ P.primeFactors,2<p) →
      let z := ⌈(D:ℝ)^(1/s)⌉₊
      2≤z → (∀ p ∈ P.primeFactors,p<z) →
      divisorMean P (upperRosserWeight P D) ≤ (suzukiContinuousUpperFactor s+ε)*localProduct P := by
  obtain ⟨K,hK,hlocal⟩ := uniform_local_product
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by constructor <;> norm_num
  obtain ⟨C₁,_,h⟩ := exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,h⟩ := h C₁ le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) s (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.mp (eventually_all_depth_suzuki_error_half
    (H:=jr1965Section13HatLayers) (C:=C) (K:=K) (s:=s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by linarith) ε hε)
  filter_upwards [eventually_ge_atTop (max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊):ℕ)] with D hD P hP ho z hz hpri
  let S := unitSieve P hP ho
  have hmain := extended_upper jr1965Section13HatLayers jr1965Section13HatSourceContract
    S (h S K hK (hlocal P hP ho)) D s (by omega) hs₂
    (hσ (D:ℝ) (Nat.ceil_le.mp (by omega))) hz hpri
  have herr := (hE (D:ℝ) (Nat.ceil_le.mp (by omega)) (2 * P.primeFactors.card + 1)).2
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z:=(z:ℝ)) (fun p hp => by exact_mod_cast hpri p hp)
  rw [← hprod] at hmain
  have hprod' : (unitSieve P hP ho).prodPrimes=P := rfl
  have hhigh := hmain.trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) herr.le) (suzukiVProduct_pos S (z:ℝ)).le)
  simpa only [S,unitSieve_mean,unitSieve_product P hP ho hpri,hprod',mul_comm (localProduct P)] using hhigh


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PowerRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real

structure Scale (ι : Type*) where
  l : Filter ι
  X : ι → ℝ
  big : Tendsto X l atTop

variable {ι : Type*} {s : Scale ι} {f g : ι → ℝ} {a b : ℝ}

theorem Scale.logs (s : Scale ι) : Tendsto (fun i => log (s.X i)) s.l atTop :=
  Real.tendsto_log_atTop.comp s.big

theorem Scale.high (s : Scale ι) : ∀ᶠ i in s.l,1< s.X i :=
  s.big.eventually (eventually_gt_atTop _)

structure Rate (s : Scale ι) (f : ι → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in s.l,0<f i
  lim : Tendsto (fun i => log (f i) / log (s.X i)) s.l (𝓝 a)

theorem Scale.rate (s : Scale ι) : Rate s s.X 1 := by
  refine ⟨s.big.eventually (eventually_gt_atTop _),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [s.high] with i hi
  exact (div_self (log_pos hi).ne').symm

theorem Scale.fixed (s : Scale ι) {c : ℝ} (hc : 0<c) : Rate s (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc,s.logs.const_div_atTop _⟩

theorem Rate.congr (hf : Rate s f a) (he : f =ᶠ[s.l] g) : Rate s g a := by
  refine ⟨?_,hf.lim.congr' ?_⟩
  · filter_upwards [hf.pos,he] with i hp hi
    rwa [←hi]
  · filter_upwards [he] with i hi
    simp only [hi]

theorem Rate.mul (hf : Rate s f a) (hg : Rate s g b) : Rate s (fun i => f i*g i) (a+b) := by
  refine ⟨?_,(hf.lim.add hg.lim).congr' ?_⟩
  · filter_upwards [hf.pos,hg.pos] with i hi hj
    exact mul_pos hi hj
  · filter_upwards [hf.pos,hg.pos] with i hi hj
    rw [log_mul hi.ne' hj.ne',add_div]

theorem Rate.div (hf : Rate s f a) (hg : Rate s g b) : Rate s (fun i => f i/g i) (a-b) := by
  refine ⟨?_,(hf.lim.sub hg.lim).congr' ?_⟩
  · filter_upwards [hf.pos,hg.pos] with i hi hj
    exact div_pos hi hj
  · filter_upwards [hf.pos,hg.pos] with i hi hj
    rw [log_div hi.ne' hj.ne',sub_div]

theorem Rate.pow (hf : Rate s f a) (n : ℕ) : Rate s (fun i => f i^n) (n*a) := by
  refine ⟨?_,(hf.lim.const_mul (n:ℝ)).congr' ?_⟩
  · filter_upwards [hf.pos] with i hi
    exact pow_pos hi _
  · exact Eventually.of_forall fun i => by dsimp only; rw [log_pow,mul_div_assoc]

theorem Rate.real (hf : Rate s f a) (x : ℝ) : Rate s (fun i => f i^x) (x*a) := by
  refine ⟨?_,(hf.lim.const_mul x).congr' ?_⟩
  · filter_upwards [hf.pos] with i hi
    exact Real.rpow_pos_of_pos hi _
  · filter_upwards [hf.pos] with i hi
    rw [log_rpow hi,mul_div_assoc]

theorem Scale.rpower (s : Scale ι) (a : ℝ) : Rate s (fun i => s.X i ^ a) a := by
  simpa using s.rate.real a

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RateOrder
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {f g w : ι → ℝ} {a b : ℝ}

theorem Rate.lt (hf : Rate s f a) (hg : Rate s g b) (hab : a<b) :
    ∀ᶠ i in s.l, f i<g i := by
  obtain ⟨t,ha,hb⟩ := exists_between hab
  filter_upwards [hf.pos,hg.pos,s.high,hf.lim.eventually (gt_mem_nhds ha),
    hg.lim.eventually (lt_mem_nhds hb)] with i hu hv hi hx hy
  exact (log_lt_log_iff hu hv).mp ((div_lt_div_iff_of_pos_right (log_pos hi)).mp
    (lt_trans hx hy))

theorem Rate.grow (hf : Rate s f a) (ha : 0<a) : Tendsto f s.l atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(s.fixed (c:=max n 1) (by positivity)).lt hf ha] with i he
  exact (le_max_left n 1).trans he.le

theorem Rate.maximum (hf : Rate s f a) (hg : Rate s g b) :
    Rate s (fun i => max (f i) (g i)) (max a b) := by
  refine ⟨?_,(hf.lim.max hg.lim).congr' ?_⟩
  · filter_upwards [hf.pos] with i hi
    exact hi.trans_le (le_max_left ..)
  filter_upwards [hf.pos,hg.pos,s.high] with i hu hv hi
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right h,max_eq_right
      (div_le_div_of_nonneg_right (log_le_log hu h) (log_pos hi).le)]
  · rw [max_eq_left h,max_eq_left
      (div_le_div_of_nonneg_right (log_le_log hv h) (log_pos hi).le)]

theorem Rate.squeeze (hf : Rate s f a) (hg : Rate s g a)
    (hx : ∀ᶠ i in s.l,f i≤w i) (hy : ∀ᶠ i in s.l,w i≤g i) : Rate s w a := by
  have hw : ∀ᶠ i in s.l,0<w i := by
    filter_upwards [hf.pos,hx] with i hi hj
    exact hi.trans_le hj
  refine ⟨hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim ?_ ?_⟩
  · filter_upwards [hf.pos,hx,s.high] with i hi hj hu
    exact div_le_div_of_nonneg_right (log_le_log hi hj) (log_pos hu).le
  · filter_upwards [hw,hy,s.high] with i hi hj hu
    exact div_le_div_of_nonneg_right (log_le_log hi hj) (log_pos hu).le

theorem Rate.smul (hf : Rate s f a) {c : ℝ} (hc : 0<c) :
    Rate s (fun i => c*f i) a := by
  simpa only [zero_add] using (s.fixed hc).mul hf

theorem Rate.add (hf : Rate s f a) (hg : Rate s g b) : Rate s (fun i => f i+g i) (max a b) := by
  have hm := hf.maximum hg
  refine hm.squeeze (hm.smul (by norm_num : (0:ℝ)<2)) ?_ ?_
  · filter_upwards [hf.pos,hg.pos] with i hi hj
    exact max_le (by linarith) (by linarith)
  · exact Eventually.of_forall fun i => by
      linarith only [le_max_left (f i) (g i),le_max_right (f i) (g i)]

theorem Scale.lograte (s : Scale ι) : Rate s (fun i => log (s.X i)) 0 :=
  ⟨s.high.mono fun _ hi => log_pos hi,
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp s.logs⟩

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.NatRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {m n : ι → ℕ} {f : ι → ℝ} {a b : ℝ}

def Count (s : Scale ι) (n : ι → ℕ) (a : ℝ) := Rate s (fun i => (n i:ℝ)) a

theorem Rate.cast (hn : Rate s (fun i => (n i:ℝ)) a) : Count s n a := hn

theorem Count.rate (hn : Count s n a) : Rate s (fun i => (n i:ℝ)) a := hn

theorem Count.pos (hn : Count s n a) : ∀ᶠ i in s.l,0<n i := by
  filter_upwards [hn.rate.pos] with i h using Nat.cast_pos.mp h

theorem Count.lt (hm : Count s m a) (hn : Count s n b) (hab : a<b) : ∀ᶠ i in s.l,m i<n i := by
  filter_upwards [hm.rate.lt hn.rate hab] with i h using Nat.cast_lt.mp h

theorem Count.equiv (hm : Count s m a) (e : m =ᶠ[s.l] n) : Count s n a := by
  apply hm.rate.congr
  filter_upwards [e] with i hi
  simp [hi]

theorem Scale.c (s : Scale ι) (n : ℕ) (hn : 0<n := by decide) :
    Count s (fun _ => n) 0 := s.fixed (Nat.cast_pos.mpr hn)

theorem Count.mul (hm : Count s m a) (hn : Count s n b) :
    Count s (fun i => m i*n i) (a+b) := by
  apply (hm.rate.mul hn.rate).congr
  exact Eventually.of_forall fun i => (Nat.cast_mul ..).symm

theorem Count.add (hm : Count s m a) (hn : Count s n b) :
    Count s (fun i => m i+n i) (max a b) := by
  apply (hm.rate.add hn.rate).congr
  exact Eventually.of_forall fun i => (Nat.cast_add ..).symm

theorem Count.pow (hm : Count s m a) (k : ℕ) :
    Count s (fun i => m i^k) (k*a) := by
  apply (hm.rate.pow k).congr
  exact Eventually.of_forall fun i => (Nat.cast_pow ..).symm

theorem Count.maximum (hm : Count s m a) (hn : Count s n b) :
    Count s (fun i => max (m i) (n i)) (max a b) := by
  apply (hm.rate.maximum hn.rate).congr
  exact Eventually.of_forall fun i => (Nat.cast_max ..).symm

theorem Count.adjust (hm : Count s m a) (e : a=b) : Count s m b := e ▸ hm
theorem Rate.adjust (hf : Rate s f a) (e : a=b) : Rate s f b := e ▸ hf

theorem Rate.floor (hf : Rate s f a) (he : ∀ᶠ i in s.l,1≤f i) :
    Count s (fun i => ⌊f i⌋₊) a := by
  apply (hf.smul (show (0:ℝ)<1/2 by norm_num)).squeeze hf
  · filter_upwards [he] with i h
    have h' : (1:ℝ)≤⌊f i⌋₊ := by exact_mod_cast (show 1≤⌊f i⌋₊ from Nat.floor_pos.mpr h)
    linarith only [h',Nat.lt_floor_add_one (f i)]
  · filter_upwards [hf.pos] with i h using Nat.floor_le h.le

theorem Rate.ceil (hf : Rate s f a) (he : ∀ᶠ i in s.l,1≤f i) :
    Count s (fun i => ⌈f i⌉₊) a := by
  apply hf.squeeze (hf.smul (show (0:ℝ)<2 by norm_num))
  · exact Eventually.of_forall fun _ => Nat.le_ceil _
  · filter_upwards [he] with i h
    linarith only [h,Nat.ceil_lt_add_one (show 0≤f i by linarith)]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.UltraRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real

variable {ι : Type*} {s t : Scale ι} {f g v : ι → ℝ} {a b c : ℝ}

def Scale.Ultra (s : Scale ι) := ∃ u : Ultrafilter ι, s.l=↑u

structure Scale.Finer (t s : Scale ι) : Prop where
  base : t.X=s.X
  le : t.l≤ s.l

theorem Rate.restrict (h : Rate s f a) (ht : t.Finer s) : Rate t f a := by
  refine ⟨h.pos.filter_mono ht.le,?_⟩
  rw [ht.base]
  exact h.lim.mono_left ht.le

theorem Count.restrict {n : ι → ℕ} (h : Count s n a) (ht : t.Finer s) : Count t n a :=
  h.rate.restrict ht

theorem Scale.Ultra.ne (h : s.Ultra) : s.l.NeBot := by
  obtain ⟨u,hu⟩ := id h
  rw [hu]
  infer_instance

theorem Scale.Ultra.or (h : s.Ultra) {p q : ι → Prop}
    (hp : ∀ᶠ i in s.l,p i ∨ q i) :
    (∀ᶠ i in s.l,p i) ∨ ∀ᶠ i in s.l,q i := by
  obtain ⟨u,hu⟩ := id h
  rw [hu] at hp ⊢
  exact Ultrafilter.eventually_or.mp hp

theorem Scale.Ultra.either (h : s.Ultra) (p : ι → Prop) :
    (∀ᶠ i in s.l,p i) ∨ ∀ᶠ i in s.l,¬p i :=
  h.or (Eventually.of_forall fun _ => Classical.em _)

theorem Scale.Ultra.order (h : s.Ultra) (hf : Rate s f a) (hg : Rate s g b)
    (hle : ∀ᶠ i in s.l,f i≤g i) : a≤b := by
  have := h.ne
  by_contra! hc
  obtain ⟨i,hi,hj⟩ := ((hg.lt hf hc).and hle).exists
  exact hi.not_ge hj

theorem Scale.Ultra.between (h : s.Ultra) (hf : Rate s f a) (hg : Rate s g b)
    (hle : ∀ᶠ i in s.l,f i≤v i) (hge : ∀ᶠ i in s.l,v i≤g i) :
    ∃ c : ℝ,a≤c ∧ c≤b ∧ Rate s v c := by
  let z := fun i => log (v i)/log (s.X i)
  have hp := (hf.pos.and hle).mono (fun _ h => lt_of_lt_of_le h.1 h.2)
  have hz : ∀ᶠ i in s.l,z i ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [hp,hf.pos,hle,hge,s.high,
      hf.lim.eventually (lt_mem_nhds (show a-1<a by linarith)),
      hg.lim.eventually (gt_mem_nhds (show b<b+1 by linarith))]
      with i hi hj hl hu hy h₁ h₂
    exact ⟨le_trans (le_of_lt h₁) (div_le_div_of_nonneg_right (log_le_log hj hl)
      (log_pos hy).le),le_trans (div_le_div_of_nonneg_right (log_le_log hi hu) (log_pos hy).le)
      (le_of_lt h₂)⟩
  obtain ⟨u,hu⟩ := id h
  have hs : (↑(Ultrafilter.map z u):Filter ℝ) ≤ 𝓟 (Set.Icc (a-1) (b+1)) := by
    rw [Ultrafilter.coe_map,←hu,le_principal_iff]
    exact hz
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hs
  rw [Ultrafilter.coe_map,←hu] at hc
  have hv : Rate s v c := ⟨hp,hc⟩
  exact ⟨c,h.order hf hv hle,h.order hv hg hge,hv⟩


end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundLimit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}

def Below (s : Scale ι) (f : ι → ℝ) (a : ℝ) :=
  ∀ b : ℝ,a<b → ∀ᶠ i in s.l,f i<b

theorem limit (h : Tendsto f s.l (𝓝 a)) : Below s f a :=
  fun _ hb => h.eventually (gt_mem_nhds hb)

theorem Below.tight (h : Below s f a) (hg : Tendsto g s.l (𝓝 b)) (hl : a<b) :
    ∀ᶠ i in s.l,f i<g i := by
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  exact (h x hx).and (hg.eventually (lt_mem_nhds hx')) |>.mono (fun _ hi => lt_trans hi.1 hi.2)

theorem Below.le (h : Below s f a) (h' : ∀ᶠ i in s.l,g i≤f i) : Below s g a := by
  intro b hb
  filter_upwards [h b hb,h'] with i hi hj using hj.trans_lt hi

theorem Below.relax (h : Below s f a) (hab : a≤b) : Below s f b :=
  fun _ hc => h _ (hab.trans_lt hc)

theorem Below.add (h : Below s f a) (hg : Below s g b) :
    Below s (fun i => f i + g i) (a+b) := by
  intro x hx
  filter_upwards [h (a+(x-a-b)/2) (by linarith),hg (b+(x-a-b)/2) (by linarith)]
    with i hi hj
  linarith only [hi,hj]

theorem Below.smul (h : Below s f a) (hc : 0<c) : Below s (fun i => c*f i) (c*a) := by
  intro b hb
  filter_upwards [h (b/c) ((lt_div_iff₀' hc).mpr hb)] with i hi using (lt_div_iff₀' hc).mp hi

theorem approach {h : ℝ → ℝ} (hh : ContinuousAt h 0)
    (ht : ∀ r : ℝ,0<r → Below s f (h r)) : Below s f (h 0) := by
  intro b hb
  obtain ⟨r,hr,h'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and
    (hh.continuousWithinAt.tendsto.eventually (gt_mem_nhds hb) :
      ∀ᶠ r in 𝓝[>] (0:ℝ),h r<b)).exists
  exact ht r hr b h'

theorem diverge (h : Count s n a) (ha : 0<a) : Tendsto n s.l atTop :=
  tendsto_natCast_atTop_iff.mp (h.rate.grow ha)

def endpoint (s : Scale ι) (a : ℝ) (i : ι) := ⌈s.X i ^ a⌉₊

theorem size (s : Scale ι) (ha : 0≤a) : Count s (endpoint s a) a := by
  have hi := (s.rate.real a).adjust (mul_one _)
  refine hi.ceil ?_
  filter_upwards [s.high] with i h using Real.one_le_rpow h.le ha

theorem cap (hm : Count s m a) (hn : Count s n b) (hab : a≤b) :
    Count s (fun i => min (m i) (n i)) a := by
  refine ⟨?_,?_⟩
  · filter_upwards [hm.pos,hn.pos] with i h k using Nat.cast_pos.mpr (lt_min h k)
  have h := hm.rate.lim.min hn.rate.lim
  rw [min_eq_left hab] at h
  apply h.congr'
  filter_upwards [hm.rate.pos,hn.rate.pos,s.high] with i hp hq hi
  rw [Nat.cast_min]
  rcases le_total (m i:ℝ) (n i) with he|he
  · rw [min_eq_left he,min_eq_left (div_le_div_of_nonneg_right (log_le_log hp he) (log_pos hi).le)]
  · rw [min_eq_right he,min_eq_right (div_le_div_of_nonneg_right (log_le_log hq he) (log_pos hi).le)]


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APIdentity
section
/- Orthogonal projection of a short von Mangoldt sum onto a unit class. -/
noncomputable section
open Finset ArithmeticFunction
open scoped Classical
namespace ChenMoving.AP

def interval (y H : ℕ) := Ioc y (y+H)
def total (S : Finset ℕ) := ∑ n ∈ S, vonMangoldt n
def excess {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ) :=
  (∑ n ∈ interval y H, χ (n:ZMod q) * (vonMangoldt n:ℂ)) - if χ=1 then (H:ℂ) else 0

def discrepancy (q y H : ℕ) :=
  if h : q=0 then (0:ℝ) else
    letI : NeZero q := ⟨h⟩
    (∑ χ : DirichletCharacter ℂ q, ‖excess χ y H‖) / q.totient

theorem discrepancy_eq {q : ℕ} [NeZero q] (y H : ℕ) :
    discrepancy q y H = (∑ χ : DirichletCharacter ℂ q, ‖excess χ y H‖) / q.totient := by
  rw [discrepancy,dite_eq_right (NeZero.ne q)]

theorem discrepancy_nonneg (q y H : ℕ) : 0 ≤ discrepancy q y H := by
  unfold discrepancy
  split
  · exact le_rfl
  · positivity

theorem character_count {q : ℕ} [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q)=q.totient := by
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem projection {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y H : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * excess χ y H) =
      (q.totient:ℂ) * total ((interval y H).filter (fun n => (n:ZMod q)=a)) - H := by
  have hai : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit _ ha).symm⟩
  simp only [excess,mul_sub,sum_sub_distrib]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [total,sum_filter,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro n _
    simp_rw [←mul_assoc,←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    by_cases h : (n:ZMod q)=a
    · simp [h]
    · simp [h,Ne.symm h]
  · simp [mul_ite, MulChar.one_apply hai]

theorem unit_class {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y H : ℕ) :
    |total ((interval y H).filter (fun n => (n:ZMod q)=a)) - H/(q.totient:ℝ)| ≤
      discrepancy q y H := by
  have hq : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [discrepancy_eq,le_div_iff₀ hq,←abs_of_pos hq,←abs_mul]
  rw [abs_of_pos hq,mul_comm, mul_sub, mul_div_cancel₀ _ hq.ne',
    ←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast,←projection ha]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)))

end ChenMoving.AP
end
end
