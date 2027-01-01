import Conjectures.TriangleLogSaving.Mv04.OuterMob

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from TriangleLogSaving.Mv08.Moments with the untwisted estimate.
open Finset Filter MvPairEight
open scoped Classical
noncomputable section
namespace MVFour.Outer
private theorem restricted_family {D : ℝ}
    (h : ∀ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (L : ℕ), overlap s i j L →
       ∑ a ∈ s, |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ D * L)
    {ι : Type} (s : Finset ι) (i j : ι → ℕ) (U W L : ℕ)
    (hj : ∀ a ∈ s, j a ≤ W) (hov : ∀ r ∈ rough U W,
      overlap s (fun a => i a / r) (fun a => j a / r) L) :
    ∑ a ∈ s, |restricted U (i a) (j a)| ≤ mass U W * (D * L) := by
  calc
    _ ≤ ∑ a ∈ s, ∑ r ∈ rough U W, (1:ℝ) / r *
        |∑ k ∈ Ioc (i a / r) (j a / r), mu k / k| := by
      refine sum_le_sum fun a ha => ?_
      rw [open_restricted (hj a ha)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun r _ => by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ) / r)]
    _ ≤ _ := by
      rw [sum_comm, mass, sum_mul]
      refine sum_le_sum fun r hr => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h ι s _ _ L (hov r hr)) (by positivity)

private lemma model_le {U W i j : ℕ} (hU : Squarefree U) (hj : j ≤ W) :
    model U i j ≤ ∑ g ∈ (Icc 1 W).filter (· ∣ U), (g.totient:ℝ) / (g:ℝ)^2 *
      (restricted (U/g) (i/g) (j/g))^2 := by
  have hs : (Ioc i j).filter (· ∣ U) ⊆ Icc 1 W := by
    intro m hm
    have := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [model, selberg_diag _ _ hs, sum_filter]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∣ U
  · rw [ite_eq_left hg, selberg_inner hU hg, mul_pow, div_pow]
    have hu : mu g ^ 2 = 1 := by
      unfold mu
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hU.squarefree_of_dvd hg)
    rw [hu]; exact le_of_eq (by ring)
  · have he : ((Ioc i j).filter (· ∣ U)).filter (g ∣ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      exact hg (hd.trans (mem_filter.mp hn).2)
    simp [he,hg]

/-- Joint second moment over windows whose dilates have bounded overlap. -/
theorem model_family :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} (s : Finset ι) (i j : ι → ℕ) (U W L : ℕ),
      Squarefree U → (∀ a ∈ s, j a ≤ W) →
      (∀ v, 0 < v → overlap s (fun a => i a / v) (fun a => j a / v) L) →
      (∑ a ∈ s, model U (i a) (j a)) ≤ energy U W * (D * L)^2 := by
  obtain ⟨D,hD,h⟩ := mob_family
  refine ⟨D,hD,?_⟩
  intro ι s i j U W L hU hj hov
  refine (sum_le_sum fun a ha => model_le (i := i a) hU (hj a ha)).trans ?_
  rw [sum_comm, energy, sum_mul]
  refine sum_le_sum fun g hg => ?_
  have hgp := (mem_Icc.mp (mem_filter.mp hg).1).1
  have h1 := restricted_family (D := D) (fun α t i' j' L' ht => h α t i' j' L' ht.1 ht.2)
    s (fun a => i a / g) (fun a => j a / g) (U/g) W L
    (fun a ha => (Nat.div_le_self _ _).trans (hj a ha)) (by
      intro r hr
      have hrp := (mem_Icc.mp (mem_filter.mp hr).1).1
      simp only [Nat.div_div_eq_div_mul]
      exact hov _ (Nat.mul_pos hgp hrp))
  rw [← mul_sum, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [← sq_abs (restricted _ _ _)]
  exact (sum_sq_le_sq_sum_of_nonneg (fun a _ => abs_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg (fun a _ => abs_nonneg _)) h1 2)
open MvPairEight.Distribution ErdosStraus.PrimeEstimates.Mertens
theorem support_and_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
        {P : Finset ℕ} {B : Finset κ} {i j : κ → ℕ} {z L W : ℕ},
      Law P s S w → 2 ≤ z → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      (∀ a ∈ B, j a ≤ W) →
      (∀ v : ℕ, 0 < v → overlap B (fun a => i a / v) (fun a => j a / v) L) →
      (∑ a ∈ B, avg s S w (i a) (j a))^2 ≤
        Real.sqrt (B.card * (L:ℝ)) * ((Real.log z) ^ (3/7:ℝ)) *
        (C * (Real.log z) * ((1 + Real.log ((z*W:ℕ):ℝ)) / Real.log z)^2 * (L:ℝ)^2) := by
  obtain ⟨D,hD,hmod⟩ := model_family
  obtain ⟨F,hF,he⟩ := euler_budget
  obtain ⟨G,hG,hg⟩ := prime_budget
  refine ⟨Real.exp (3/7*G)*F*4*D^2,by positivity,?_⟩
  intro ι κ s S w P B i j z L W law hz hp hall hj hov
  have hlog : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hU := base_sqfree law.primes
  have hu : 0 < base P := Nat.pos_of_ne_zero hU.ne_zero
  have hr := he z (base P) hz hu (by
    rwa [show (base P).primeFactors = P from Nat.primeFactors_prod law.primes])
  have hprob := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg z hz _ hp)
    (by norm_num : 0 ≤ (3/7:ℝ)))
  rw [mul_add, Real.exp_add, mul_comm (3/7:ℝ) (Real.log _),
    ← Real.rpow_def_of_pos hlog] at hprob
  have hmass := mass_bound (W:=W) hz hall
  have he' := (energy_bound (W:=W) hU).trans (mul_le_mul hr
    (pow_le_pow_left₀ (mass_nonneg _ _) hmass 2) (sq_nonneg _) (by positivity))
  have hm := (hmod B i j _ W L hU hj hov).trans
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
  have hu' := (support_bound law hov).trans (mul_le_mul_of_nonneg_left hprob (Real.sqrt_nonneg _))
  have hn : 0 ≤ ∑ a ∈ B, model (base P) (i a) (j a) := by
    simp_rw [← moment law]
    exact sum_nonneg fun _ _ => sum_nonneg fun x hx => mul_nonneg (law.nonneg x hx) (sq_nonneg _)
  refine (model_cs law).trans ((mul_le_mul hu' hm hn (by positivity)).trans_eq ?_)
  ring

variable {ι : Type} {P : Finset ℕ} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
    {z W J e h Y l : ℕ}

private def label (b : ℕ) := Nat.log 2 (b-1)

private lemma mem_label (b : ℕ) (hb : 1 < b) : b ∈ block (label b) := by
  have hlo := Nat.pow_log_le_self 2 (show b-1 ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b-1)
  rw [block,mem_Ioc,label]
  omega

private lemma by_label {T : Finset ℕ} (hz : 2 ≤ z)
    (ht : ∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) :
    ∀ v ∈ T.image label, (∑ b ∈ T with label b = v, (1:ℝ)/b) ≤ 3 / Real.log (z:ℝ) := by
  intro v hv
  have hz50 : 1 ≤ z^50 := one_le_pow₀ (by omega)
  have hsub : (T.filter fun b => label b = v) ⊆
      (Ioc (2^v) (2*2^v)).filter (fun b => (primorial z).Coprime b) := by
    intro b hb
    obtain ⟨hb,hv⟩ := mem_filter.mp hb
    obtain ⟨hlarge,hco⟩ := ht b hb
    have hm := mem_label b (hz50.trans_lt hlarge)
    rw [hv,block,pow_succ'] at hm
    exact mem_filter.mpr ⟨hm,hco⟩
  obtain ⟨b,hb,hv⟩ := mem_image.mp hv
  have hupper := (mem_Ioc.mp (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,hv⟩))).1).2
  have hB : z^49 ≤ 2^v := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ ≤ z * z^49 := Nat.mul_le_mul_right _ hz
      _ = z^50 := (pow_succ' z 49).symm
      _ ≤ _ := (ht b hb).1.le.trans hupper
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (rough_dyadic _ z hz hB)

theorem bin_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J e h Y l : ℕ},
      Law P s S w → 2 ≤ z → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → 0 < e → h*e ≤ Y*2^l →
      ∀ T : Finset ℕ, (∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ b ∈ T, (1:ℝ)/b * avg s S w (Y/(J*e*b)) (min W (h/(J*b)))) ≤ binCost C z W l := by
  obtain ⟨C,hC,hmodel⟩ := support_and_moment
  refine ⟨C,hC,?_⟩
  intro ι s S w P z W J e h Y l law hz hp hall hJ he hsize T ht
  let i := fun b => Y / (J*e*b)
  let j := fun b => min W (h / (J*b))
  let f := fun b => avg s S w (i b) (j b)
  let U := T.filter fun b => (Ioc (i b) (j b)).Nonempty
  have hu : ∀ b ∈ U, z^50 < b ∧ (primorial z).Coprime b :=
    fun b hb => ht b (mem_filter.mp hb).1
  have hsum : (∑ b ∈ U, (1:ℝ)/b * f b) = ∑ b ∈ T, (1:ℝ)/b * f b := by
    refine sum_subset (filter_subset _ _) fun b hb hn => ?_
    have h0 : Ioc (i b) (j b) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hn (mem_filter.mpr ⟨hb,h⟩))
    simp [f,avg,window,h0]
  have hf (b : ℕ) : 0 ≤ f b :=
    sum_nonneg fun x hx => mul_nonneg (law.nonneg x hx) (abs_nonneg _)
  obtain ⟨g,hg,hbound⟩ := sum_over_bins (M:=3 / Real.log (z:ℝ)) U label f (fun b => (1:ℝ)/b)
    (fun _ _ => by positivity) (fun b _ => hf b) (by convert by_label hz hu using 1; congr!)
  let B := @Finset.image ℕ ℕ (fun x y => Classical.propDecidable (x=y)) label U
  have hb (v : ℕ) (hv : v ∈ B) : g v ∈ block v := by
    obtain ⟨b,hb,hv',heq⟩ := hg v hv
    rw [heq,← hv']
    exact mem_label b ((one_le_pow₀ (by omega : 1 ≤ z)).trans_lt (hu b hb).1)
  have hn (v : ℕ) (hv : v ∈ B) : (Ioc (i (g v)) (j (g v))).Nonempty := by
    obtain ⟨b,hb,_,heq⟩ := hg v hv
    rw [heq]
    exact (mem_filter.mp hb).2
  have hd := bin_support hJ he hsize hb hn
  have h0 : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hm := hmodel (B:=B) (i:=fun v => i (g v)) (j:=fun v => j (g v))
    (W:=W) (L:=l+5) law hz hp hall (fun _ _ => min_le_left _ _)
    (bin_overlap hJ he hsize hb)
  change (∑ b ∈ T, (1:ℝ)/b * f b) ≤ _
  rw [← hsum]
  refine hbound.trans ?_
  unfold binCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine hm.trans ?_
  gcongr
private lemma log_of_scale (n z : ℕ) (hn : 8 ≤ n) (hz : z = 2^(n^560)) :
    2 ≤ z ∧ 1 ≤ Real.log (z:ℝ) ∧ (n:ℝ)^560 ≤ 2 * Real.log (z:ℝ) ∧
    Real.log (z:ℝ) ≤ (n:ℝ)^560 := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 2 ≤ z := by
    rw [hz]
    exact le_self_pow₀ (by decide) (pow_ne_zero _ (by omega))
  have hlog : Real.log (z:ℝ) = (n:ℝ)^560 * Real.log 2 := by
    rw [hz,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  have hneg : 0 ≤ (n:ℝ)^560 := by positivity
  have high : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have low : 1 ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlo : (n:ℝ)^560 ≤ 2 * Real.log (z:ℝ) := by
    rw [hlog,mul_left_comm]
    exact le_mul_of_one_le_right hneg low
  have hn' : (n:ℝ) ≤ (n:ℝ)^560 := le_self_pow₀ hn1 (by decide)
  exact ⟨h2,by linarith only [hn',hnp,hlo],hlo, hlog.le.trans
    (mul_le_of_le_one_right hneg high)⟩

theorem bin_model :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J e h Y : ℕ},
      Law P s S w → z = 2^(n^560) → W = z^n → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → 0 < e → h*e ≤ Y*2^n →
      ∀ T : Finset ℕ, (∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ b ∈ T, (1:ℝ)/b * avg s S w (Y/(J*e*b)) (min W (h/(J*b)))) ≤
        1 / (n:ℝ)^13 := by
  obtain ⟨C,hC,hmodel⟩ := bin_cost
  filter_upwards [eventually_ge_atTop (8:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop C]
    with n hn hnC
  intro ι s S w P z W J e h Y law hz hW hp hall hJ he hsize T ht
  exact (hmodel law (log_of_scale n z hn hz).1 hp hall hJ he hsize T ht).trans
    (bin_cost_le hC.le hn hnC hz hW)

theorem prime_model :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J h Y : ℕ},
      Law P s S w → z = 2^(n^560) → W = z^n → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → h^2 ≤ Y*2^n →
      ∀ E : Finset ℕ, (∀ e ∈ E, Y < e*h ∧ e ≤ h) →
      ∀ T : ℕ → Finset ℕ, (∀ e ∈ E, ∀ b ∈ T e, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ e ∈ E, vm e / (e:ℝ) * (∑ b ∈ T e, (1:ℝ)/b *
        avg s S w (Y/(J*e*b)) (min W (h/(J*b))))) ≤ 1 / (n:ℝ)^11 := by
  filter_upwards [bin_model, eventually_ge_atTop (14:ℕ)] with n hb hn
  intro ι s S w P z W J h Y law hz hW hp hall hJ hsize E he T ht
  calc
    _ ≤ ∑ e ∈ E, vm e / (e:ℝ) * (1 / (n:ℝ)^13) := by
      refine sum_le_sum fun e hem => mul_le_mul_of_nonneg_left ?_
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      obtain ⟨hlo,hhi⟩ := he e hem
      have he0 : 0 < e := Nat.pos_of_ne_zero (fun h => by simp [h] at hlo)
      have hs : h*e ≤ Y*2^n := (Nat.mul_le_mul_left h hhi).trans (by rwa [← sq])
      exact hb law hz hW hp hall hJ he0 hs (T e) (ht e hem)
    _ ≤ 14 * (n:ℝ) * (1 / (n:ℝ)^13) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (vm_near hsize E he) (by positivity)
    _ ≤ (n:ℝ) * n * (1 / (n:ℝ)^13) := by
      have hr : (14:ℝ) ≤ n := by exact_mod_cast hn
      gcongr
    _ = _ := by
      have hr : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      field_simp
end MVFour.Outer
