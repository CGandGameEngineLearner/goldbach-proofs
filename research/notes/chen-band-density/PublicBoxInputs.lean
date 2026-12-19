import Conjectures.Goldbach.ChenOppositeShifts
import BlockInputs
import BoxMass

namespace GoldbachResearch.ChenPublicInputs

open Finset Filter ChenMainSieve ChenMainSieve.DensityEstimates
open GoldbachResearch.ChenBlockInputs GoldbachResearch.ChenBoxMass
open scoped BigOperators Classical Topology

/-- Quantitative version of the two tests in the public weak-box proof.
We retain the linear lower bound before the public proof weakens it to N^(49/50). -/
theorem linear_box_lower :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ N : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 16*(N:ℝ)^(1-δ) ∧
        ∀ m ∈ boxTargets N, m%6=4 → m ∉ E →
          c*N ≤ boxConv N (normalizedChen N) (normalizedChen N) m := by
  classical
  let σ := singularConstant
  let η := σ/(256000000*(σ+1))
  have hσ : 0 < σ := singularConstant_pos
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨k,ha,ha',hε,hεη,htransfer⟩ := equation_eight_one hη
  let a := 1/(k:ℝ)^2
  let ε := (1/2:ℝ)^k
  let δ := 7*a^4/32000
  have ha4 : a^4 ≤ 1 := pow_le_one₀ ha.le (by linarith : a ≤ 1)
  refine ⟨σ/64000000,δ, by positivity, by dsimp [δ]; positivity,
    by dsimp [δ]; linarith only [ha4], ?_⟩
  filter_upwards [htransfer,model_lower_on_box ha ha'] with N hcomp hmodel
  let F := normalizedChen N
  let G := pairModel N a
  have hF : frozenPairTest N a F := fun n _ =>
    ⟨mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n),le_max_left ..⟩
  have hG : frozenPairTest N a G := fun n _ =>
    ⟨mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1,le_max_right ..⟩
  obtain ⟨S,hS,hs⟩ := hcomp F hF
  obtain ⟨T,hT,ht⟩ := hcomp G hG
  refine ⟨S∪T, ?_, ?_⟩
  · have hh : ((S∪T).card:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T
    dsimp only [δ,a]; linarith only [hh,hS,hT]
  intro m hm h6 ho
  have h₁ := hs m hm h6 (fun h => ho (mem_union_left _ h))
  have h₂ := ht m hm h6 (fun h => ho (mem_union_right _ h))
  change (1/1000)*boxConv N G F m-ε*m*(paperSeries m+1) ≤ boxConv N F F m at h₁
  change (1/1000)*boxConv N G G m-ε*m*(paperSeries m+1) ≤ boxConv N F G m at h₂
  rw [boxConv_comm N m G F] at h₁
  have hfloor : (m:ℝ)*paperSeries m/32 ≤ boxConv N G G m := hmodel m hm h6
  have hs : σ ≤ paperSeries m := paperSeries_floor h6
  have he : ε*(paperSeries m+1) ≤ paperSeries m/256000000 := by
    apply (mul_le_mul_of_nonneg_right hεη (by linarith only [hσ,hs] : 0≤paperSeries m+1)).trans
    dsimp only [η]
    field_simp [show 0 < σ+1 by positivity]
    linarith only [hs]
  have hN : N ≤ m := by
    have hm' := (mem_Icc.mp hm).1
    change (5*N+3)/4 ≤ m at hm'
    omega
  have hNm := mul_le_mul (Nat.cast_le.mpr hN : (N:ℝ) ≤ m) hs hσ.le (Nat.cast_nonneg _)
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith only [h₁,h₂,hfloor,hNm,he',mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (hσ.le.trans hs)]

theorem core_normalized_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*N ≤ ∑ p ∈ core N, normalizedChen N p := by
  obtain ⟨c,δ,hc,hδ,_,hlow⟩ := linear_box_lower
  refine ⟨Real.sqrt (c/800), Real.sqrt_pos.mpr (by positivity), ?_⟩
  filter_upwards [hlow,small_power_eventually 12800 (1-δ) 1 (by linarith),
    eventually_ge_atTop (2400:ℕ)] with N hlow hsmall hN
  obtain ⟨E,hE,hgood⟩ := hlow
  rw [Real.rpow_one] at hsmall
  apply mass_of_good_targets hN E (core N) (by linarith only [hE,hsmall]) (overlap N)
    (normalizedChen N) (fun p => mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N p)) c hc
  · intro m hm p hp
    obtain ⟨hml,hmu,_⟩ := mem_targets_bounds (by omega) hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hp
    change max (N/2+1) (m-N) ≤ p at hl
    change p ≤ min N (m-(N/2+1)) at hu
    simp only [core, mem_Ioc]
    omega
  · intro m hm he
    obtain ⟨hml,hmu,h6⟩ := mem_targets_bounds (by omega) hm
    rw [← boxConv_on_overlap]
    apply hgood m _ h6 he
    change m ∈ Icc ((5*N+3)/4) (7*N/4)
    exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem strongChen_of_cutoff {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N)
    (hl : (p+2).primeFactorsList.length ≤ 2) (hcut : paperCutoff N ≤ (p+2).minFac) :
    strongChen p := by
  refine ⟨hp,hl,?_⟩
  intro l hprime hdiv
  rcases hprime.dvd_mul.mp hdiv with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hprime hp).mp h
    subst l
    simpa using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 10)
  · have hle := hcut.trans (Nat.minFac_le_of_dvd hprime.two_le h)
    have hlr := (Nat.ceil_le.mp hle : (N:ℝ)^(1/10:ℝ) ≤ l)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hlr 10
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)] at hpow
    norm_num at hpow
    exact hpN.trans (by exact_mod_cast hpow)

private theorem core_weight_upper {N : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (hb : sieveNormalizer N ≤ K*Real.log N) :
    (∑ p ∈ core N, normalizedChen N p) ≤
      ((((core N).filter strongChen).card : ℝ) + (properPowers N).card) *
        (K*(Real.log N)^2) := by
  classical
  let I := core N
  let S := I.filter strongChen
  let P := properPowers N
  let w := K*(Real.log N)^2
  have hw : 0 ≤ w := mul_nonneg hK (sq_nonneg _)
  have hdom (p : ℕ) (hp : p ∈ I) :
      normalizedChen N p ≤ (if p ∈ S then w else 0) + (if p ∈ P then w else 0) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    have hpos : 0<p := by omega
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n:=p) |>.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hu : (p:ℝ) ≤ N))
    have hbound := mul_le_mul hb hΛ ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg hK (Real.log_natCast_nonneg _))
    change sieveNormalizer N * boxWeight N p ≤ _
    unfold boxWeight
    split <;> rename_i hcut
    · have hb' : sieveNormalizer N * ArithmeticFunction.vonMangoldt p ≤ w := by
        dsimp only [w]; linarith only [hbound]
      by_cases hprime : p.Prime
      · have hs : p ∈ S := mem_filter.mpr ⟨hp,strongChen_of_cutoff hprime hu hcut.2.2.1 hcut.2.2.2⟩
        rw [ite_eq_left hs]; split <;> linarith only [hb',hw]
      · by_cases hpp : IsPrimePow p
        · have hP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hpp,hprime⟩
          rw [ite_eq_left hP]; split <;> linarith only [hb',hw]
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp,mul_zero]
          split <;> split <;> linarith only [hw]
    · rw [mul_zero]; split <;> split <;> linarith only [hw]
  have hsum := sum_le_sum hdom
  rw [sum_add_distrib,←sum_filter,←sum_filter] at hsum
  have hs : I.filter (· ∈ S) = S := by ext p; simp [S]
  rw [hs] at hsum
  have hsub : I.filter (· ∈ P) ⊆ P := fun x hx => (mem_filter.mp hx).2
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hpow := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub) : _ ≤ (P.card:ℝ)) hw
  change _ ≤ ((S.card:ℝ)+P.card)*w
  nlinarith only [hsum,hpow]

/-- The cost of nonprime prime powers is absorbed using the public proper-power
bound and the logarithmic size of the public sieve normalizer. -/
theorem public_core_count : CoreCountLower := by
  obtain ⟨c,hc,hcore⟩ := core_normalized_mass
  let k := (Real.exp (-Real.eulerMascheroniConstant))⁻¹
  let K := k+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hnorm := (poly_cutoff_norm_limit (by norm_num : (0:ℝ)<1/10)).eventually_lt_const
    (show k*(1/10)<K by dsimp [K]; linarith)
  refine ⟨c/(2*K),by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [hcore,hnorm,proper_power_mass,
    log_power_eventually (2*K/c) 1 (by positivity) (show (3/4:ℝ)<1 by norm_num),
    eventually_ge_atTop (2:ℕ)] with N hmass hn hpp hsmall hN
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  change sieveNormalizer N/Real.log N < K at hn
  have hub := core_weight_upper K hK.le ((div_lt_iff₀ hL).mp hn).le
  rw [pow_one,Real.rpow_one] at hsmall
  have hpow := mul_le_mul_of_nonneg_right hpp (mul_nonneg hK.le hL.le)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hc.le
  field_simp [hc.ne'] at hsmall'
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 2*K by positivity)]
  nlinarith only [hmass,hub,hpow,hsmall']

theorem public_block_counts :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X Y : ℕ, T ≤ Y → Y ≤ X →
      c*Y ≤ ((shortBlock Y).card : ℝ) * (Real.log Y)^2 ∧
      c*X ≤ (((Ioc (4*X/3) (15*X/8)).filter (siftedChen Y)).card : ℝ) *
        (Real.log X)^2 := blocks_of_coreCount public_core_count

#print axioms linear_box_lower
#print axioms public_block_counts

end GoldbachResearch.ChenPublicInputs
