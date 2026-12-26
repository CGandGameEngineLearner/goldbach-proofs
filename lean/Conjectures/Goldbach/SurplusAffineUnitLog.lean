import Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving

-- This proof specializes the convolution argument of the verified module
-- AlpogeAquilaHingeMobiusTotientPowerSaving (AquilaHinge). At allowed
-- primes the new correction vanishes at positive prime powers. At excluded
-- primes it agrees with the old correction, so its majorant is unchanged.
open Finset Filter AquilaHinge ArithmeticFunction
open scoped Topology
noncomputable section
namespace AffineUnit

private def localFactor (N p : ℕ) : ℝ := if p ∣ N then (p:ℝ)⁻¹ else 0

private def restricted (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime N then (moebius n : ℝ)/(n : ℝ) else 0
  map_zero' := by simp

private def smoothSeq (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => (localFactor N p)^k)
  map_zero' := by simp

private theorem smoothSeq_apply_prime_pow (N p k : ℕ) (hp : p.Prime) :
    smoothSeq N (p^k) = (localFactor N p)^k := by
  change (if p^k = 0 then 0 else (p^k).factorization.prod _) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

private theorem smoothSeq_mult (N : ℕ) : (smoothSeq N).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [smoothSeq], ?_⟩
  intro m n hm hn hcop
  change (if m*n = 0 then 0 else (m*n).factorization.prod _) =
    (if m = 0 then 0 else m.factorization.prod _) * (if n = 0 then 0 else n.factorization.prod _)
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.factorization_mul_of_coprime hcop,
    Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

private theorem restricted_mult (N : ℕ) : (restricted N).IsMultiplicative := by
  refine ⟨by simp [restricted], ?_⟩
  intro m n hcop
  change (if (m*n).Coprime N then (moebius (m*n) : ℝ)/((m*n : ℕ) : ℝ) else 0) =
    (if m.Coprime N then (moebius m : ℝ)/(m : ℝ) else 0) *
    (if n.Coprime N then (moebius n : ℝ)/(n : ℝ) else 0)
  by_cases hm : m.Coprime N
  · by_cases hn : n.Coprime N
    · have hmn : (m*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
      simp only [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn]
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    · have hmn : ¬ (m*n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
      simp only [ite_eq_right hmn, ite_eq_right hn, mul_zero]
  · have hmn : ¬ (m*n).Coprime N := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right hmn, ite_eq_right hm, zero_mul]

private theorem mobiusKernel_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    mobiusKernel (p^k) = kernel p k := by
  rcases k with _ | _ | k
  · simp [mobiusKernel, kernel]
  · simp [mobiusKernel, kernel, moebius_apply_prime hp, neg_div, one_div]
  · simp [mobiusKernel, kernel, moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
      show k+2 ≠ 1 by omega]

private theorem smoothConvolution (N : ℕ) : mobiusKernel * smoothSeq N = restricted N := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (mobiusKernel_mult.mul (smoothSeq_mult N)) _ (restricted_mult N)).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero]
    exact (mobiusKernel_mult.mul (smoothSeq_mult N)).map_one.trans
      (restricted_mult N).map_one.symm
  | succ j =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d e => mobiusKernel d * smoothSeq N e), Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_range_succ']
    have hsingle : (∑ r ∈ Finset.range (j+1),
        mobiusKernel (p^(r+1)) * smoothSeq N (p^(j+1)/p^(r+1))) =
        mobiusKernel p * smoothSeq N (p^j) := by
      rw [Finset.sum_eq_single 0]
      · simp only [zero_add, pow_one]
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      · intro r _ hr
        rw [mobiusKernel_apply_prime_pow hp, show r+1 = (r-1)+2 by omega]
        simp [kernel]
      · simp
    have hb : mobiusKernel p = kernel p 1 := by
      simpa only [pow_one] using (mobiusKernel_apply_prime_pow (k := 1) hp)
    rw [hsingle, pow_zero, Nat.div_one, mobiusKernel_mult.map_one, one_mul, hb,
      smoothSeq_apply_prime_pow _ _ _ hp, smoothSeq_apply_prime_pow _ _ _ hp]

    have hcop : (p^(j+1)).Coprime N ↔ ¬ p ∣ N :=
      (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ N
    · simp [restricted, hcop, hd, localFactor,kernel]
      ring
    · cases j with
      | zero =>
        simp [restricted, hd, hp.coprime_iff_not_dvd,localFactor,kernel,
          moebius_apply_prime hp, neg_div, one_div]
      | succ j =>
        simp [restricted, hd, hcop, localFactor,kernel,moebius_apply_prime_pow hp (by omega : j+1+1 ≠ 0)]

private lemma smoothLe (N n : ℕ) :
    |smoothSeq N n| ≤ |correctionSequence N n| := by
  change |if n = 0 then (0:ℝ) else n.factorization.prod _| ≤
    |if n = 0 then (0:ℝ) else n.factorization.prod _|
  split_ifs with h
  · exact le_rfl
  simp only [Finsupp.prod, Finset.abs_prod]
  refine prod_le_prod₀ (fun p _ => abs_nonneg _) ?_
  intro p hp
  generalize n.factorization p = k
  rcases k with _|k
  · simp [correction]
  by_cases hd : p ∣ N
  · simp [localFactor,correction,hd,pow_succ']
  · simp [localFactor,hd]

private lemma mass (N : ℕ) (hN : 0 < N)
    (habs : Summable (fun n : ℕ => ‖smoothSeq N n‖)) :
    (∑' n : ℕ, smoothSeq N n) = (N:ℝ)/(N.totient:ℝ) := by
  classical
  let P := N.primeFactors
  let e : P ↪ Nat.Primes := ⟨fun p => ⟨p, Nat.prime_of_mem_primeFactors p.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.1) h)⟩
  let T := P.attach.map e
  let C (p : Nat.Primes) : ℝ := if p.1 ∣ N then (p.1:ℝ)/((p.1:ℝ)-1) else 1
  have hCfin (p : Nat.Primes) (hp : p ∉ T) : C p = 1 := by
    apply ite_eq_right
    intro h
    have hm : p.1 ∈ P := Nat.mem_primeFactors.mpr ⟨p.2,h,hN.ne'⟩
    exact hp (Finset.mem_map.mpr ⟨⟨p.1,hm⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩)
  have hvalue (p : Nat.Primes) : (∑' k : ℕ, smoothSeq N (p.1^k)) = C p := by
    simp only [smoothSeq_apply_prime_pow N p.1 _ p.2]
    have hr : (1:ℝ) < p.1 := by exact_mod_cast p.2.one_lt
    have h0 : 0 < (p.1:ℝ) := by linarith
    have ha : ‖localFactor N p.1‖ < 1 := by
      unfold localFactor
      split_ifs
      · rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0)]
        exact inv_lt_one_of_one_lt₀ hr
      · norm_num
    rw [(hasSum_geometric_of_norm_lt_one ha).tsum_eq]
    unfold C localFactor
    split_ifs
    · have h1 : (p.1:ℝ)-1 ≠ 0 := by linarith
      field_simp
    · norm_num
  have hEuler := (EulerProduct.eulerProduct_hasProd (smoothSeq_mult N).map_one
    (smoothSeq_mult N).map_mul_of_coprime habs (ArithmeticFunction.map_zero (f := smoothSeq N))).tprod_eq
  rw [← hEuler,tprod_congr hvalue,tprod_eq_prod hCfin]
  have hprod : (∏ p ∈ T, C p) = ∏ p ∈ P, (p:ℝ)/((p:ℝ)-1) := by
    rw [Finset.prod_map, ← Finset.prod_attach P]
    apply Finset.prod_congr rfl
    intro p _
    have hd := (Nat.mem_primeFactors.mp p.property).2.1
    change (if (p:ℕ) ∣ N then _ else 1) = _
    rw [ite_eq_left hd]
    rfl
  rw [hprod,prod_div_distrib]
  have hden : (∏ p ∈ P, ((p:ℝ)-1)) = ((∏ p ∈ P, (p-1:ℕ)):ℕ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp => (Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le).symm
  have hdp : 0 < (∏ p ∈ P, ((p:ℝ)-1)) := by
    apply prod_pos
    intro p hp
    exact sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  rw [div_eq_div_iff hdp.ne' (Nat.cast_pos.mpr (Nat.totient_pos.mpr hN)).ne',
    hden,mul_comm _ (N.totient:ℝ)]
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.totient_mul_prod_primeFactors N

private lemma weightLe (N n : ℕ) (β : ℝ) :
    |smoothSeq N n| * (n:ℝ)^β ≤ weightedCorrection N β n :=
  mul_le_mul_of_nonneg_right (smoothLe N n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma weightSum (N : ℕ) (β : ℝ) (hs : Summable (weightedCorrection N β)) :
    Summable (fun n => |smoothSeq N n| * (n:ℝ)^β) :=
  hs.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => weightLe N n β)

private lemma upper (K D : ℝ) (hK : 1 ≤ K) (hD : 0 < D)
    (hbase : ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-(1/4:ℝ)))
    (N M : ℕ) (hN : 1 ≤ N) (hM : 0 < M) (hMN : M ≤ N^2)
    (Z : ℝ) (hZ : (N:ℝ)^(1/2:ℝ) ≤ Z)
    (hw : Summable (weightedCorrection M (1/4)))
    (hbound : (∑' n, weightedCorrection M (1/4) n) ≤ D * (M:ℝ)^(1/32:ℝ)) :
    |(∑ d ∈ (Icc 1 ⌊Z⌋₊).filter (fun d => d.Coprime M),
      (moebius d : ℝ)/(d:ℝ) * (Real.log Z - Real.log d)) - (M:ℝ)/M.totient| ≤
      K*D*(N:ℝ)^(-(1/16:ℝ)) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN1
  have h1 : 1 ≤ Z := (Real.one_le_rpow hN1 (by norm_num : (0:ℝ)≤1/2)).trans hZ
  have hZ0 := zero_lt_one.trans_le h1
  have hm := weightSum M _ hw
  have ha : Summable (fun n : ℕ => ‖smoothSeq M n‖) := by
    obtain ⟨_,_,hg⟩ := weightedCorrectionBound 0 1 (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs,Real.rpow_zero,mul_one] using weightSum M 0 (hg M hM).1
  have hconv : ∀ d, restricted M d =
      ∑ p ∈ d.divisorsAntidiagonal, smoothSeq M p.1 * mobiusKernel p.2 := by
    intro d
    rw [← smoothConvolution,mul_comm,ArithmeticFunction.mul_apply]
  have he :
      (∑ d ∈ (Icc 1 ⌊Z⌋₊).filter (fun d => d.Coprime M),
        (moebius d : ℝ)/(d:ℝ) * (Real.log Z - Real.log d)) =
      ∑ d ∈ Icc 1 ⌊Z⌋₊, restricted M d * (Real.log Z - Real.log d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.Coprime M <;> simp [restricted, hd]
  rw [he,← mass M hM ha]
  simp_rw [hconv]
  rw [hingeConvolution (smoothSeq M) mobiusKernel Z h1]
  have hs : (∑' n, |smoothSeq M n| * (n:ℝ)^(1/4:ℝ)) ≤ D * (M:ℝ)^(1/32:ℝ) :=
    (hm.tsum_le_tsum (fun n => weightLe M n _) hw).trans hbound
  have hK0 := zero_lt_one.trans_le hK
  have hpow : Z ^ (-(1/4:ℝ)) ≤ (N:ℝ)^(-(1/8:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hZ
      (by norm_num : -(1/4:ℝ) ≤ 0)
    rw [← Real.rpow_mul hN0.le] at h
    norm_num at h ⊢
    exact h
  have hpow' : (M:ℝ)^(1/32:ℝ) ≤ (N:ℝ)^(1/16:ℝ) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg M)
      (by exact_mod_cast hMN : (M:ℝ) ≤ (N:ℝ)^2) (by norm_num : (0:ℝ) ≤ 1/32)
    rw [← Real.rpow_natCast_mul hN0.le] at h
    norm_num at h ⊢
    exact h
  refine le_trans (transfer Z (1/4) K h1 (by norm_num) hK (smoothSeq M) baseHinge
    ArithmeticFunction.map_zero ha.of_norm hm hbase) ?_
  calc
    _ ≤ K * Z^(-(1/4:ℝ)) * (D * (M:ℝ)^(1/32:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ K * (N:ℝ)^(-(1/8:ℝ)) * (D * (N:ℝ)^(1/16:ℝ)) := by gcongr
    _ = _ := by
      rw [show -(1/16:ℝ) = -(1/8)+1/16 by norm_num,Real.rpow_add hN0]
      ring
private theorem finish
    (hbase : ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β)) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ A₀ : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    ∀ e ∈ F Z,
      |(∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) -
        ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ)| ≤ 1/L^A₀) := by
  intro ε hε hε' A₀
  obtain ⟨K,hK,hb⟩ := hbase (1/4) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hd⟩ := weightedCorrectionBound (1/4) (1/32) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun N : ℕ => K*D*((Real.log N)^A₀ / (N:ℝ)^(1/16:ℝ)))
      atTop (𝓝 0) := by
    have hf := (isLittleO_log_rpow_rpow_atTop (A₀:ℝ) (by norm_num : (0:ℝ) < 1/16)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,Real.rpow_natCast,mul_zero] using
      (hf.comp tendsto_natCast_atTop_atTop).const_mul (K*D)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max 2 B,?_⟩
  intro N hN _ L Z μ U F q e he
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h0 := zero_lt_one.trans h1
  have hL : 0 < L := Real.log_pos h1
  have hZ : (N:ℝ)^(1/2:ℝ) ≤ Z := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  have hZN : Z ≤ (N:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1.le
      (show (1:ℝ)/2+ε ≤ 1 by linarith)
  have hZ0 : 0 < Z := (Real.rpow_pos_of_pos h0 _).trans_le hZ
  obtain ⟨he1,heN⟩ := mem_Icc.mp (mem_filter.mp he).1
  have hM : 0 < e*N := Nat.mul_pos he1 (by omega)
  have hMN : e*N ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right N heN
  have hF : (Icc 1 ⌊Z⌋₊).filter (fun d => d.Coprime (e*N)) =
      (F Z).filter (fun d => d.Coprime e) := by
    ext d
    simp only [F,mem_filter,mem_Icc,Nat.le_floor_iff hZ0.le,Nat.coprime_mul_iff_right]
    have hi : (d:ℝ) ≤ Z → d ≤ N := fun hh => by exact_mod_cast hh.trans hZN
    tauto
  have hy := upper K D hK hD hb N (e*N) (by omega) hM hMN Z hZ (hd _ hM).1 (hd _ hM).2
  rw [hF] at hy
  have heq : (∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) =
      ∑ d ∈ (F Z).filter (fun d => d.Coprime e), (ArithmeticFunction.moebius d : ℝ)/(d:ℝ) *
      (Real.log Z - Real.log d) := by
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < (d:ℝ) :=
      Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    dsimp only [q,U,μ]
    rw [Real.log_div hZ0.ne' hd0.ne']
    ring
  rw [heq]
  apply hy.trans
  rw [le_div_iff₀ (pow_pos hL _), Real.rpow_neg h0.le]
  exact le_trans (le_of_eq (by unfold L; ring :
    K*D*((N:ℝ)^(1/16:ℝ))⁻¹ * L^A₀ = K*D*((Real.log N)^A₀/(N:ℝ)^(1/16:ℝ))))
    (hB N (by omega)).le

end AffineUnit
end

-- As in Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving, the following
-- cutoff and base specialization use the verified Mertens and Axer theorems.
/- Cutoff witness adapted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt under Apache-2.0. -/
private noncomputable abbrev surplusMajorCutoff : GoldbachMajorCutoff := by
  let P (X : ℕ) := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  have bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
      let x : ℝ := (4 * X : ℕ)
      x ^ (203 / 1000 : ℝ) ≤ 2 * (P X : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ P X ∧
        (P X : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    intro x
    have hx : (2 : ℝ) ^ 200 ≤ x := by
      change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
      exact_mod_cast hX
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans hx
    have h2 : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 200) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h
      exact h
    have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdouble : 2 * x ^ (1 / 5 : ℝ) ≤ x ^ (41 / 200 : ℝ) := calc
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < x)]; norm_num
    have hf : x ^ (41 / 200 : ℝ) < (P X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (203 / 1000 : ℝ) ≤ 41 / 200)
    exact ⟨by linarith, by linarith, Nat.floor_le (Real.rpow_nonneg (by positivity) _)⟩
  exact ⟨P, fun X h => (bounds X h).1, fun X h => (bounds X h).2.1,
    fun X h => (bounds X h).2.2⟩

theorem Conjectures.Goldbach.SurplusAffineUnitLog : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ A₀ : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    ∀ e ∈ F Z,
      |(∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) -
        ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ)| ≤ 1/L^A₀) := by
  letI : GoldbachMajorCutoff := surplusMajorCutoff
  apply AffineUnit.finish
  apply AquilaHinge.baseFromMertens
  · intro ε hε
    obtain ⟨C, hC, hM⟩ :=
      AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
        (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
          riemannHypothesis) ε hε
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx
  · exact GoldbachGrahamMoebius.hc_moebius_aux_axer GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO
  · exact GoldbachMoebiusLog.tendsto_logMoebiusSum_one
