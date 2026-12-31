import Conjectures.TriangleLogSaving.Gu03

-- Adapted from kamyururi's Gu03 progression and penalty estimates.
open SiftU3 Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace LiftM
noncomputable section
open Filter

private def costBoost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

private lemma costBoost_one (p : ℕ) (hp : p.Prime) : 1 ≤ costBoost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold costBoost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costFactor (p : ℕ) (hp : p.Prime) :
    costBoost p = (1+(p:ℝ)⁻¹) * costCorr p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ)^2-1 := by nlinarith
  unfold costBoost costCorr
  field_simp
  ring

/- Truncate the squarefree sum at y^4.  The logarithmic moment is at
   most twice log y times the total, so at least half the mass remains. -/
private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma costSmallPart (y d : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ d.primeFactors.filter (fun p => p ≤ y), costBoost p) ≤
      4 * (1+4*Real.log y) := by
  have sub : d.primeFactors.filter (fun p => p ≤ y) ⊆ y.primesLE := by
    intro p hp
    obtain ⟨m,h⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors m⟩
  calc
    _ ≤ ∏ p ∈ y.primesLE, costBoost p :=
      prod_le_prod_of_subset_of_one_le₀ sub
        (fun p hp => zero_le_one.trans (costBoost_one p (Nat.prime_of_mem_primesLE (sub hp))))
        (fun p hp _ => costBoost_one p (Nat.prime_of_mem_primesLE hp))
    _ = ∏ p ∈ y.primesLE, ((1+(p:ℝ)⁻¹) * costCorr p) :=
      prod_congr rfl (fun p hp => costFactor p (Nat.prime_of_mem_primesLE hp))
    _ ≤ (2*(1+4*Real.log y))*2 := by
      rw [prod_mul_distrib]
      have ly := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast (show 1 ≤ y by omega))
      exact mul_le_mul (costSquarefree y hy) (costCorr_le y hy)
        (prod_nonneg fun p hp => zero_le_one.trans
          (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (by positivity)
    _ = _ := by ring

private lemma localProd_one (y : ℕ) (b : ℤ) : 1 ≤ localProd y b := by
  apply one_le_prod₀
  intro p _
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

private lemma pbBern (x z : ℝ) (hx : 0 < x) (hz : 1 + 1/x ≤ z) :
    1 + 32/x ≤ z^32 := by
  have hn : -2 ≤ 1/x := by linarith [show 0 ≤ 1/x by positivity]
  calc
    _ = 1 + ((32:ℕ):ℝ) * (1/x) := by norm_num; ring
    _ ≤ (1 + 1/x)^32 := one_add_mul_le_pow hn 32
    _ ≤ z^32 := pow_le_pow_left₀ (by positivity) hz _

private lemma pbFirst (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE.filter (fun p => 3 < p), (1 + 32/(p:ℝ)^2)) ≤ (2:ℝ)^32 := by
  let S := y.primesLE.filter (fun p => 3 < p)
  have hs : S ⊆ y.primesLE := filter_subset _ _
  have hp (p : ℕ) (h : p ∈ S) : 2 ≤ p := (Nat.prime_of_mem_primesLE (hs h)).two_le
  have hnn (p : ℕ) (h : p ∈ S) : 0 ≤ costCorr p :=
    zero_le_one.trans (costCorr_one p (hp _ h))
  calc
    _ ≤ ∏ p ∈ S, (costCorr p)^32 := by
      refine prod_le_prod₀ (fun p _ => by positivity) ?_
      intro p h
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp p h
      have hx : 0 < (p:ℝ)^2 := by nlinarith
      have hxx : 0 < (p:ℝ)^2 - 1 := by nlinarith
      refine pbBern _ _ hx ?_
      unfold costCorr
      field_simp
      nlinarith
    _ = (∏ p ∈ S, costCorr p)^32 := prod_pow _ _ _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (prod_nonneg hnn)
      exact (prod_le_prod_of_subset_of_one_le₀ hs hnn
        (fun p h _ => costCorr_one p (Nat.prime_of_mem_primesLE h).two_le)).trans (costCorr_le y hy)

private lemma pbSecond (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE.filter (fun p => 3 < p), (1 + 32/(p:ℝ))) ≤
      (4 * (1+4*Real.log y))^32 := by
  let S := y.primesLE.filter (fun p => 3 < p)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have hsmall := costSmallPart y (∏ p ∈ S, p) hy
  have hf : S.filter (fun p => p ≤ y) = S :=
    filter_true_of_mem fun p h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
  rw [Nat.primeFactors_prod hp, hf] at hsmall
  calc
    _ ≤ ∏ p ∈ S, (costBoost p)^32 := by
      refine prod_le_prod₀ (fun p _ => by positivity) ?_
      intro p h
      have hx : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
      refine pbBern _ _ hx ?_
      rw [costFactor p (hp p h),one_div]
      exact le_mul_of_one_le_right (by positivity) (costCorr_one p (hp p h).two_le)
    _ = (∏ p ∈ S, costBoost p)^32 := prod_pow _ _ _
    _ ≤ _ := pow_le_pow_left₀ (prod_nonneg fun p h =>
      zero_le_one.trans (costBoost_one p (hp p h))) hsmall _

private lemma uniformProg : ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 0 < α → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let L := Real.log n
    let H := ⌈α * Real.sqrt L⌉₊
    let y := ⌊L^2⌋₊
    ∀ m : ℕ, (∃ j : ℕ, m = 2^j) →
    ∀ σ b : ℤ, σ = 1 ∨ σ = -1 →
    (∑ j ∈ Icc 1 H, localProd y (b + σ * (j:ℤ) * (2*(m:ℤ)))) ≤ K * α * Real.sqrt L := by
  refine ⟨2*2^32 + 1, by positivity, ?_⟩
  intro α hα
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp lim
  have err := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/64)).pow
    (by norm_num : 0 < (32:ℕ))
  apply eventually_atTop.mp
  filter_upwards [lim.eventually_ge_atTop 2,lim'.eventually_ge_atTop 1,
    lim.eventually (err.def (by positivity : 0 < α / 36^32))] with n hL hll he
  intro L H y m hm σ b hσ
  change 2 ≤ L at hL
  change 1 ≤ Real.log L at hll
  have hL0 : 0 < L := by linarith
  have hpow : (L^((1:ℝ)/64))^32 = Real.sqrt L := by
    rw [← Real.rpow_mul_natCast hL0.le, Real.sqrt_eq_rpow]
    norm_num
  change ‖Real.log L ^ 32‖ ≤ α / 36^32 * ‖(L^((1:ℝ)/64))^32‖ at he
  rw [hpow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at he
  have hs : 1 ≤ α * Real.sqrt L := by
    apply le_trans _ he
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hll) (by norm_num)
  have hH : (H:ℝ) ≤ 2 * α * Real.sqrt L := by
    have hc : (H:ℝ) < α * Real.sqrt L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hc, hs]
  have hy : 2 ≤ y := (Nat.le_floor_iff (by positivity : 0 ≤ L^2)).mpr (by norm_num; nlinarith)
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hy1 : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have hly : Real.log y ≤ 2 * Real.log L := by
    have h := Real.log_le_log hy0 (Nat.floor_le (by positivity : 0 ≤ L^2))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog : 4 * (1 + 4 * Real.log y) ≤ Real.log L * 36 := by
    linarith only [hly,hll]
  apply (progression m H y hm σ b hσ).trans
  rw [add_mul, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul hH (pbFirst y hy) (prod_nonneg fun _ _ => by positivity)
      (by positivity)).trans_eq
    ring
  · apply (pbSecond y hy).trans
    have hly0 := Real.log_nonneg hy1
    apply (pow_le_pow_left₀ (by positivity) hlog 32).trans
    rw [mul_pow]
    exact he

theorem mean : ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 0 < α → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
    let L := Real.log n
    let H := ⌈α * Real.sqrt L⌉₊
    ∀ m : ℕ, 0 < m → (∃ j : ℕ, m = 2^j) →
    ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    let δ := fun j : ℕ => σ * (j:ℤ) * (2*(m:ℤ))
    (∑ j ∈ (Icc 1 H).filter (fun j => (δ j).natAbs < n),
        penalty (disc n (δ j)) ^ 3) ≤ K * α * Real.sqrt L := by
  obtain ⟨K,hK,h⟩ := uniformProg
  refine ⟨Real.exp 2 ^ 3 * (K+K),by positivity,?_⟩
  intro α hα
  obtain ⟨N,hN⟩ := h α hα
  apply Filter.eventually_atTop.mp
  have lim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp lim
  filter_upwards [Filter.eventually_ge_atTop N,lim.eventually_ge_atTop 4,
    lim'.eventually_ge_atTop 1] with n hn hL hLL
  intro _ L H m hm hp σ hs δ
  let y := ⌊L^2⌋₊
  let S := (Icc 1 H).filter (fun j : ℕ => (δ j).natAbs < n)
  have h1 : (∑ j ∈ Icc 1 H, localProd y (δ j)) ≤ K * α * Real.sqrt L := by
    simpa only [zero_add] using hN n hn m hp σ 0 hs
  have h2 : (∑ j ∈ Icc 1 H, localProd y ((n:ℤ) - δ j)) ≤ K * α * Real.sqrt L := by
    have hs' : -σ = 1 ∨ -σ = -1 := by omega
    simpa only [neg_mul, sub_eq_add_neg] using hN n hn m hp (-σ) n hs'
  calc
    _ ≤ ∑ j ∈ S, Real.exp 2 ^ 3 * (localProd y (δ j) + localProd y ((n:ℤ)-δ j)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hmem,habs⟩ := mem_filter.mp hj
      have ne : δ j ≠ 0 := by
        have : 0 < j := (mem_Icc.mp hmem).1
        have s0 : σ ≠ 0 := by omega
        unfold δ
        exact mul_ne_zero (mul_ne_zero s0 (by positivity)) (by positivity)
      exact discLocal n (δ j) ne habs hL hLL
    _ ≤ ∑ j ∈ Icc 1 H, Real.exp 2 ^ 3 * (localProd y (δ j) + localProd y ((n:ℤ)-δ j)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j _ _
      exact mul_nonneg (by positivity)
        (add_nonneg (zero_le_one.trans (localProd_one _ _)) (zero_le_one.trans (localProd_one _ _)))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,mul_assoc (Real.exp 2 ^ 3),mul_assoc (Real.exp 2 ^ 3),add_mul,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

end
end LiftM
