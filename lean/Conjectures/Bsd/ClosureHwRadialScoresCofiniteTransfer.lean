import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Reference: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), OAI/NumberTheory/RankCircuits/Window/Kernel.lean:113--116.
We express the kernel difference as a finite sum of translated tent functions,
bound it uniformly, and bound the difference of its Laplace integrals by a
constant independent of the positive Laplace parameter.
-/

open Conjectures.Bsd.SeedTests.Window
open MeasureTheory Filter Set Real
open scoped Topology BigOperators
noncomputable section

private theorem finiteDifference (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (hst : T ⊆ S) (hf : (S \ T).Finite) :
    ∃ g : ℝ → ℝ, ∃ M B : ℝ, 0 ≤ M ∧ 0 < B ∧ Continuous g ∧
      (∀ z, K S θ z = K T θ z + g z) ∧ (∀ z, |g z| ≤ M) ∧
      (∀ z, B < z → g z = 0) := by
  classical
  let Q : Finset PPIdx := hf.toFinset ×ˢ (Finset.univ : Finset Bool)
  let f (q : PPIdx) (z : ℝ) : ℝ := weight q * tent (z - shift q) * (2*cos (ppAngle θ q))
  let g (z : ℝ) : ℝ := ∑ q∈Q, f q z
  let M := ∑ q∈Q, weight q * width * |2*cos (ppAngle θ q)|
  let B := 1 + ∑ q∈Q, |shift q|
  have hM : 0 ≤ M := Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (weight_pos q).le width_pos.le) (abs_nonneg _)
  have hB : 0 < B := by
    have h : 0 ≤ ∑ q∈Q, |shift q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; linarith
  have hzero (q : PPIdx) (z : ℝ) (hz : 1 < |z-shift q|) : f q z = 0 := by
    have hw : width - |z-shift q| ≤ 0 := by linarith [width_lt_half]
    simp [f, tent, max_eq_right hw]
  refine ⟨g,M,B,hM,hB,?_,?_,?_,?_⟩
  · apply continuous_finsetSum
    intro q _
    unfold f tent
    fun_prop
  · intro z
    have hsub : patch T z ⊆ patch S z := by
      intro q hq
      simp only [patch, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq ⊢
      exact ⟨hst hq.1,hq.2⟩
    have he : patch S z \ patch T z = Q.filter (fun q => |z-shift q|≤1) := by
      ext q
      simp only [Finset.mem_sdiff, patch, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Set.mem_sdiff]
      tauto
    change (∑ q∈patch S z,f q z) = (∑ q∈patch T z,f q z)+g z
    have h := Finset.sum_sdiff hsub (f := fun q => f q z)
    rw [he, Finset.sum_filter] at h
    have hg : (∑ q∈Q, if |z-shift q|≤1 then f q z else 0) = g z := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : |z-shift q|≤1
      · rw [ite_eq_left hq]
      · rw [ite_eq_right hq, hzero q z (lt_of_not_ge hq)]
    rw [hg] at h
    linarith
  · intro z
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    have ht0 : 0 ≤ tent (z-shift q) := le_max_right _ _
    have ht1 : tent (z-shift q) ≤ width := max_le (by linarith [abs_nonneg (z-shift q)]) width_pos.le
    dsimp [f]
    rw [abs_mul, abs_mul, abs_of_nonneg (weight_pos q).le, abs_of_nonneg ht0]
    gcongr <;> exact (weight_pos q).le
  · intro z hz
    apply Finset.sum_eq_zero
    intro q hq
    have hb : |shift q| ≤ ∑ q'∈Q, |shift q'| :=
      Finset.single_le_sum (f:=fun q' : PPIdx => |shift q'|) (fun q' _ => abs_nonneg _) hq
    have hh : 1 < z-shift q := by dsimp [B] at hz; linarith [le_abs_self (shift q)]
    exact hzero q z (hh.trans_le (le_abs_self _))

private theorem lapDifference (F G g : ℝ→ℝ) (M B : ℝ)
    (hM : 0≤M) (hB : 0<B) (hcont : Continuous g)
    (heq : ∀ z, F z = G z+g z) (hbound : ∀ z, |g z|≤M)
    (hzero : ∀ z, B<z → g z=0) (σ : ℝ) (hσ : 0<σ) :
    |lap F σ-lap G σ| ≤ M*B := by
  let f (x : ℝ) := exp (-σ*x)*F x
  let k (x : ℝ) := exp (-σ*x)*G x
  let h (x : ℝ) := exp (-σ*x)*g x
  have hsum : f = fun x => k x + h x := by
    funext x
    dsimp [f,k,h]
    rw [heq]
    ring
  have hsub : k = fun x => f x-h x := by
    funext x; rw [hsum]; simp
  have hfsub : (fun x=>f x-k x)=h := by
    funext x; rw [hsum]; simp
  have hzero' (x : ℝ) (hx : B<x) : h x=0 := by simp [h,hzero x hx]
  have hrest : Ioc (0:ℝ) B ⊆ Ioi 0 := fun _ hx=>hx.1
  have hvanish : ∀ x∈Ioi (0:ℝ) \ Ioc 0 B, h x=0 := by
    intro x hx
    exact hzero' x (lt_of_not_ge fun hh => hx.2 ⟨hx.1,hh⟩)
  have hhi : IntegrableOn h (Ioi (0:ℝ)) := by
    have hc : Continuous h := by dsimp [h]; fun_prop
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).of_forall_sdiff_eq_zero measurableSet_Ioi hvanish
  have hI : |∫ x in Ioi (0:ℝ), h x| ≤ M*B := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hrest hvanish,
      ← Real.norm_eq_abs]
    have hh : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) B)), ‖h x‖≤M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have he : exp (-σ*x)≤1 := exp_le_one_iff.mpr (by nlinarith [hx.1,hσ])
      rw [Real.norm_eq_abs]
      dsimp [h]
      rw [abs_mul,abs_of_nonneg (exp_pos _).le]
      calc
        _ ≤ 1*M := mul_le_mul he (hbound x) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hh' := norm_setIntegral_le_of_norm_le_const_ae measure_Ioc_lt_top hh
    simpa [Real.volume_real_Ioc, max_eq_left hB.le] using hh'
  change |(∫ x in Ioi (0:ℝ), f x)-(∫ x in Ioi (0:ℝ),k x)| ≤ M*B
  by_cases hf : IntegrableOn f (Ioi (0:ℝ))
  · have hk : IntegrableOn k (Ioi (0:ℝ)) := by rw [hsub]; exact hf.sub hhi
    rw [← integral_sub hf hk, hfsub]
    exact hI
  · have hk : ¬ IntegrableOn k (Ioi (0:ℝ)) := by
      intro hk
      apply hf
      rw [hsum]
      exact hk.add hhi
    rw [integral_undef hf, integral_undef hk]
    simp [mul_nonneg hM hB.le]

theorem Conjectures.Bsd.ClosureHwRadialScoresCofiniteTransfer : (∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ), T ⊆ S → (S \ T).Finite → Conjectures.Bsd.SeedTests.Window.RadialScores S θ r → Conjectures.Bsd.SeedTests.Window.RadialScores T θ r) := by
  intro S T θ r hst hfinite hS
  obtain ⟨g,M,B,hM,hB,hcont,heq,hbound,hzero⟩ := finiteDifference S T θ hst hfinite
  constructor
  · obtain ⟨C,n,hC,hpoly⟩ := hS.poly_K
    refine ⟨C+M+1,n,by positivity,?_⟩
    intro x hx
    have hpow : 1 ≤ (1+x)^n := one_le_pow₀ (by linarith)
    have ht : K T θ x=K S θ x-g x := by linarith [heq x]
    rw [ht]
    calc
      _ ≤ |K S θ x|+|g x| := abs_sub _ _
      _ ≤ C*(1+x)^n+M := by linarith [hpoly x hx,hbound x]
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hpow)]
  · intro c hc
    let c' := (c+(r:ℝ))/2
    have hc' : c'<r := by dsimp [c']; linarith
    have hcc : c<c' := by dsimp [c']; linarith
    let δ := width^2*(c'-c)
    have hd : 0<δ := mul_pos (sq_pos_of_pos width_pos) (sub_pos.mpr hcc)
    have hden : 0<M*B+1 := by positivity
    have ht : ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < δ/(M*B+1) :=
      (eventually_lt_nhds (by positivity : (0:ℝ)<δ/(M*B+1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hS.lap_K c' hc', ht, self_mem_nhdsWithin] with σ hs hδ hσ
    have hσ0 : 0<σ := hσ
    have hdiff := lapDifference (K S θ) (K T θ) g M B hM hB hcont heq hbound hzero σ hσ0
    have hk : lap (K T θ) σ ≤ lap (K S θ) σ + M*B := by linarith [(abs_le.mp hdiff).1]
    have hm : σ*(M*B)≤δ := by linarith [(lt_div_iff₀ hden).mp hδ]
    have hk' := mul_le_mul_of_nonneg_left hk hσ0.le
    dsimp [δ] at hm
    nlinarith
