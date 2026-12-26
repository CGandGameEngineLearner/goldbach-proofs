import Conjectures.Erdos.P388.Part008
import Conjectures.Erdos.P388.Part010
import Conjectures.Erdos.P388.Part011
import Conjectures.Erdos.P388.Part012
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RatioBelyi
section FileRatioBelyi
section
namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real UniqueFactorizationMonoid

private theorem abs_gap (d : ℤ) (hd : d ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ u : ℤ, d.natAbs < u.natAbs →
      log u.natAbs ≤ K + (1+δ) * log ↑(radical (u.natAbs * (u-d).natAbs) : ℕ) := by
  obtain ⟨K,hK⟩ := abc_gap d.natAbs (Int.natAbs_pos.mpr hd) δ hδ
  refine ⟨K, fun u hu => ?_⟩
  have h : u.natAbs + d.natAbs = (u-d).natAbs ∨ (u-d).natAbs + d.natAbs = u.natAbs := by
    omega
  rcases h with h | h
  · have h₁ := hK u.natAbs (by omega)
    rw [h] at h₁
    exact (log_mono_nat (by omega : u.natAbs ≤ (u-d).natAbs)).trans h₁
  · have h₁ := hK (u-d).natAbs (by omega)
    rwa [h, mul_comm (u-d).natAbs u.natAbs] at h₁

private theorem log_radical_of_power {u v d e : ℕ} (hv : 0 < v) (hd : 0 < d)
    (h : u ∣ d * v ^ e) : log ↑(radical u : ℕ) ≤ log d + log ↑(radical v : ℕ) := by
  have h₁ : radical u ∣ d * radical v :=
    (radical_dvd_radical h (by positivity)).trans
      (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_pow_dvd))
  rw [← log_nat_mul hd (Nat.radical_pos _)]
  exact log_mono_nat (Nat.le_of_dvd (Nat.mul_pos hd (Nat.radical_pos _)) h₁)

private theorem belyi_dvd {R E : ℚ[X]} {e : ℕ} (hd : R*(R-1) ∣ E^e)
    {d : ℤ} (hd₀ : d ≠ 0) (he : (clear R).map (algebraMap ℤ ℚ) = C (d : ℚ)*R) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : ℕ,
      value (clear R) z * ((clear R).eval (z : ℤ)-d).natAbs ∣ c * value (clear E) z ^ e := by
  have h₁ : ((clear R)*((clear R)-C d)).map (algebraMap ℤ ℚ) =
      (R*(R-1)) * C (d : ℚ)^2 := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, he]
    change _ * (C (d : ℚ)*R - C (d : ℚ)) = _
    ring
  have hu : IsUnit (C (d : ℚ)^2 : ℚ[X]) :=
    ((isUnit_iff_ne_zero.mpr (by exact_mod_cast hd₀ : (d : ℚ) ≠ 0)).map C).pow _
  have h₂ : ((clear R)*((clear R)-C d)).map (algebraMap ℤ ℚ) ∣
      (((clear E)^e).map (algebraMap ℤ ℚ)).comp X := by
    rw [h₁, comp_X, Polynomial.map_pow]
    exact ((associated_mul_unit_left _ _ hu).dvd.trans hd).trans
      (pow_dvd_pow_of_dvd (clear_associated E).symm.dvd e)
  obtain ⟨c,hc,hc'⟩ := values_dvd_of_comp h₂
  refine ⟨c,hc,fun z => ?_⟩
  have h₃ := hc' z z (by simp)
  simpa only [value_mul, value_pow, value, eval_sub, eval_C, eval_mul, eval_pow, Int.natAbs_mul,
    Int.natAbs_pow] using h₃

private theorem belyi_log_bound {R E : ℚ[X]} {e : ℕ} (hR : 0 < R.natDegree)
    (hE : E.natDegree = R.natDegree + 1) (hd : R*(R-1) ∣ E^e) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
      log (value (clear R) z) ≤ K + (1+δ) * log ↑(radical (value (clear E) z) : ℕ) := by
  obtain ⟨d,hd₀,he⟩ := clear_spec R
  obtain ⟨c,hc,hc'⟩ := belyi_dvd hd hd₀ he
  obtain ⟨K,hK⟩ := abs_gap d hd₀ δ hδ
  have hr : 0 < (clear R).natDegree := by rw [clear_degree]; exact hR
  have ht : 0 < (clear E).natDegree := by rw [clear_degree,hE]; omega
  refine ⟨K + (1+δ)*log c, ?_⟩
  filter_upwards [(value_tendsto hr).eventually (eventually_gt_atTop (d.natAbs : ℝ)),
    (value_tendsto ht).eventually (eventually_gt_atTop 0)] with z hz hz'
  have h₁ := hK ((clear R).eval (z : ℤ)) (Nat.cast_lt.mp hz)
  have h₂ := log_radical_of_power (Nat.cast_pos.mp hz') hc (hc' z)
  unfold value at *
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by positivity)]

theorem belyi_defect {R E : ℚ[X]} {e : ℕ} (hR : 0 < R.natDegree)
    (hE : E.natDegree = R.natDegree + 1) (hd : R*(R-1) ∣ E^e) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ z : ℕ in atTop, defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  have hE' : 0 < E.natDegree := by omega
  let δ := ε / (E.natDegree : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ*(E.natDegree : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K,hK⟩ := belyi_log_bound hR hE hd δ hδ
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hR))
  obtain ⟨M,hM⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hE'))
  refine ⟨K + L + (1+δ)*M, ?_⟩
  filter_upwards [hK,hL,hM] with z hz hz' hz''
  have h₁ := hz'.2.1
  have h₂ := hz''.2.2
  rw [clear_degree] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left ((log_radical_le _).trans h₂) hδ.le
  have h₄ : (E.natDegree : ℝ) = R.natDegree + (1:ℝ) := by exact_mod_cast hE
  unfold defect
  linarith only [h₁,h₂,h₃,hz,congrArg (fun r => r*log z) hδε,congrArg (fun r => r*log z) h₄]

theorem exists_cover (S : Finset (AlgebraicClosure ℚ)) :
    ∃ E : ℚ[X], E ≠ 0 ∧ (∀ u ∈ S, aeval u E = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
        defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨R,E,hR,hE,_,hd,hs⟩ := OAI.NumberTheory.Vojta.Unbounded.exists_belyi S
  exact ⟨E, ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega), hs, belyi_defect hR hE hd⟩

end Consecutive.Ratio.Transfer
end
end FileRatioBelyi

-- Runs.RatioRamification
section FileRatioRamification
section
namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real

variable {A B E T f g : ℚ[X]}

private theorem marked_cover (ha : A.Separable) (hb : B.Separable)
    (had : A ∣ f.derivative) (hbd : B ∣ g.derivative) :
    ∃ E : ℚ[X], E ≠ 0 ∧ A^2 ∣ E.comp f ∧ B^2 ∣ E.comp g ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
        defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  classical
  let K := AlgebraicClosure ℚ
  have h₁ := (A.rootSet_finite K).image (fun u : K => aeval u f)
  have h₂ := (B.rootSet_finite K).image (fun u : K => aeval u g)
  obtain ⟨E,hE,hS,hdef⟩ := exists_cover (h₁.union h₂).toFinset
  refine ⟨E,hE,sq_dvd_comp ha had ?_,sq_dvd_comp hb hbd ?_,hdef⟩
  · apply dvd_of_separable_roots (K := K) ha (IsAlgClosed.splits _)
    intro u hu
    rw [aeval_comp]
    exact hS _ ((h₁.union h₂).mem_toFinset.mpr (Or.inl ⟨u,hu,rfl⟩))
  · apply dvd_of_separable_roots (K := K) hb (IsAlgClosed.splits _)
    intro u hu
    rw [aeval_comp]
    exact hS _ ((h₁.union h₂).mem_toFinset.mpr (Or.inr ⟨u,hu,rfl⟩))

private theorem clear_comp_associated (T f : ℚ[X]) :
    Associated (((clear T).map (algebraMap ℤ ℚ)).comp f) (T.comp f) := by
  obtain ⟨c,hc,h⟩ := clear_spec T
  rw [h,mul_comp,C_comp,mul_comm]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hc : (c : ℚ) ≠ 0)).map C)

private theorem square_values (h : A^2 ∣ E.comp f) :
    ∃ c : ℕ, 0 < c ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z →
      value (clear A) x ^ 2 ∣ c * value (clear E) z := by
  have h' : ((clear A)^2).map (algebraMap ℤ ℚ) ∣
      ((clear E).map (algebraMap ℤ ℚ)).comp f := by
    rw [Polynomial.map_pow]
    exact ((pow_dvd_pow_of_dvd (clear_associated A).dvd 2).trans h).trans
      (clear_comp_associated E f).symm.dvd
  simpa only [value_pow] using values_dvd_of_comp h'

private theorem gcd_values (hc : IsCoprime A (T.comp f)) (hd : B ∣ T.comp g) :
    ∃ D : ℕ, 0 < D ∧ ∀ x y z : ℕ, f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      Nat.gcd (value (clear A) x) (value (clear B) y) ≤ D := by
  apply values_gcd_bound (T := clear T)
  · obtain ⟨P,hP⟩ := (clear_associated A).dvd
    obtain ⟨Q,hQ⟩ := (clear_comp_associated T f).dvd
    rw [hP,hQ] at hc
    exact hc.of_mul_left_left.of_mul_right_left
  · exact ((clear_associated B).dvd.trans hd).trans (clear_comp_associated T g).symm.dvd

theorem joint_height (ha : A.Separable) (hb : B.Separable) (had : A ∣ f.derivative)
    (hbd : B ∣ g.derivative) (hc : IsCoprime A (T.comp f)) (hd : B ∣ T.comp g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      A.natDegree * log x + B.natDegree * log y ≤ (1+ε)*log z + K := by
  obtain ⟨E,hE,hA,hB,hdef⟩ := marked_cover ha hb had hbd
  obtain ⟨c,hc',hc₁⟩ := square_values hA
  obtain ⟨d,hd',hd₁⟩ := square_values hB
  obtain ⟨D,_,hD⟩ := gcd_values hc hd
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero ha.ne_zero)
  obtain ⟨M,hM⟩ := log_value_bounds (clear_ne_zero hb.ne_zero)
  obtain ⟨_,hpos⟩ := log_value_bounds (clear_ne_zero hE)
  obtain ⟨K,hK⟩ := hdef ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and (hM.and (hpos.and hK)))
  refine ⟨K + log c + log d + log D + L + M, N, fun x y z hx hy hz hfx hgy => ?_⟩
  obtain ⟨hx',hl,_⟩ := (hN x hx).1
  obtain ⟨hy',hm,_⟩ := (hN y hy).2.1
  obtain ⟨hz',hdef'⟩ := (hN z hz).2.2
  rw [clear_degree] at hl hm
  have h := square_defect_lower hx' hy' hz'.1 hc' hd' (hc₁ x z hfx) (hd₁ y z hgy)
    (hD x y z hfx hgy)
  linarith only [h,hl,hm,hdef']

end Consecutive.Ratio.Transfer
end
end FileRatioRamification

-- Runs.RatioSlope
section FileRatioSlope
section
namespace Consecutive.Ratio.Transfer

open Filter Real Polynomial Consecutive.Extrema

variable {f g B : ℚ[X]}

private theorem value_ge_output (f : ℚ[X]) {x z : ℕ} (he : f.eval (x : ℚ) = z) :
    z ≤ value (clear f) x := by
  obtain ⟨d,hd,hmap⟩ := clear_spec f
  have h := rational_eval (clear f) x
  rw [hmap, eval_mul, eval_C, he] at h
  have hz : d * (z : ℤ) = (clear f).eval (x : ℤ) := by exact_mod_cast h
  rw [value, ← hz, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)

private theorem height_fraction (A : ℚ[X]) (hf : 0 < f.natDegree) :
    ∃ K : ℝ, ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, f.eval (x : ℚ) = z →
      ((A.natDegree : ℝ)/f.natDegree)*log z ≤ A.natDegree * log x + K := by
  have hf' : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr hf
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hf))
  refine ⟨((A.natDegree : ℝ)/f.natDegree)*L, ?_⟩
  filter_upwards [hL] with x hx
  intro z hz
  have h := (log_mono_nat (value_ge_output f hz)).trans hx.2.2
  rw [clear_degree] at h
  have h' := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ (A.natDegree : ℝ)/f.natDegree by positivity)
  rwa [mul_add, ← mul_assoc, div_mul_cancel₀ _ hf'.ne'] at h'

theorem no_large_solution (hs : Slope f g B) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    ∃ N : ℕ, ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      f.eval (x : ℚ) = z → g.eval (y : ℚ) = z → False := by
  obtain ⟨A,T,hA,hd,hc,hd',hslope⟩ := separated_factors hs
  let u := (A.natDegree : ℝ)/f.natDegree
  let v := (B.natDegree : ℝ)/g.natDegree
  have hsum : 1 < u + v := by
    have hf' : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr hf
    have hg' : (0 : ℝ) < g.natDegree := Nat.cast_pos.mpr hg
    unfold u v
    rw [div_add_div _ _ hf'.ne' hg'.ne', lt_div_iff₀ (mul_pos hf' hg'), one_mul,
      mul_comm (A.natDegree : ℝ)]
    exact_mod_cast hslope
  let ε := (u+v-1)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨K,N₀,hK⟩ := joint_height hA hs.sep hd hs.dvd hc hd' ε hε
  obtain ⟨L,hL⟩ := height_fraction A hf
  obtain ⟨M,hM⟩ := height_fraction B hg
  have hlog := log_k_tendsto.eventually (eventually_gt_atTop ((K+L+M)/ε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop N₀).and (hL.and (hM.and hlog)))
  refine ⟨N, fun x y z hx hy hz hfx hgy => ?_⟩
  have h₁ := hK x y z (hN x hx).1 (hN y hy).1 (hN z hz).1 hfx hgy
  have h₂ := (hN x hx).2.1 z hfx
  have h₃ := (hN y hy).2.2.1 z hgy
  have h₄ := (div_lt_iff₀ hε).mp (hN z hz).2.2.2
  change u * log z ≤ _ at h₂
  change v * log z ≤ _ at h₃
  unfold ε at h₁ h₄
  linarith only [h₁,h₂,h₃,h₄]

end Consecutive.Ratio.Transfer
end
end FileRatioSlope

-- Runs.RatioFixed
section FileRatioFixed
section
namespace Consecutive.Ratio

open Polynomial Consecutive.Extrema

variable {a b k l : ℕ}

private theorem eval_poly_nat (a k x : ℕ) :
    (poly a k).eval (x : ℚ) = (↑(a * P x k) : ℚ) := aeval_poly_nat a k x

private theorem finite_of_threshold (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (N : ℕ) (hN : ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      (poly a k).eval (x : ℚ) = z → (poly b l).eval (y : ℚ) = z → False) :
    {(x,y) : ℕ × ℕ | a * P x k = b * P y l}.Finite := by
  let Z := N + a*(N+k)^k + b*(N+l)^l
  refine (Set.finite_Iic (Z,Z)).subset ?_
  rintro ⟨x,y⟩ (he : a * P x k = b * P y l)
  let z := a * P x k
  have hx : x + 1 ≤ z :=
    (Nat.le_self_pow hk.ne' _).trans ((pow_le_P x k).trans (Nat.le_mul_of_pos_left _ ha))
  have hy : y + 1 ≤ z :=
    (Nat.le_self_pow hl.ne' _).trans ((pow_le_P y l).trans
      ((Nat.le_mul_of_pos_left _ hb).trans_eq he.symm))
  have hz : z ≤ Z := by
    by_contra! h
    have hx' : N ≤ x := by
      by_contra! h'
      have : z ≤ a*(N+k)^k := Nat.mul_le_mul_left _ ((P_le_pow x k).trans
        (Nat.pow_le_pow_left (by omega) _))
      unfold Z at h
      omega
    have hy' : N ≤ y := by
      by_contra! h'
      have : z ≤ b*(N+l)^l := he.trans_le (Nat.mul_le_mul_left _ ((P_le_pow y l).trans
        (Nat.pow_le_pow_left (by omega) _)))
      unfold Z at h
      omega
    exact hN x y z hx' hy' (by unfold Z at h; omega)
      (eval_poly_nat _ _ _) ((eval_poly_nat _ _ _).trans (by rw [← he]))
  exact ⟨show x ≤ Z by omega, show y ≤ Z by omega⟩

theorem finite_distinct_polynomials (ha : 0 < a) (hb : 0 < b) (hk : 2 < k) (hl : 2 < l)
    (hd : k ≠ l ∨ a ≠ b) :
    {(x,y) : ℕ × ℕ | a * P x k = b * P y l}.Finite := by
  have h₁ : 0 < (poly a k).natDegree := by rw [poly_natDegree ha]; omega
  have h₂ : 0 < (poly b l).natDegree := by rw [poly_natDegree hb]; omega
  rcases slope_or_rev ha hb hk hl hd with ⟨B,hB⟩ | ⟨B,hB⟩
  · obtain ⟨N,hN⟩ := Transfer.no_large_solution hB h₁ h₂
    exact finite_of_threshold ha hb (by omega) (by omega) N hN
  · obtain ⟨N,hN⟩ := Transfer.no_large_solution hB h₂ h₁
    exact finite_of_threshold ha hb (by omega) (by omega) N fun x y z hx hy hz hfx hgy =>
      hN y x z hy hx hz hgy hfx

theorem finite_fixed_lengths (ha : 0 < a) (hb : 0 < b) (hk : 2 < k) (hl : 2 < l) :
    {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite := by
  by_cases hd : k ≠ l ∨ a ≠ b
  · exact (finite_distinct_polynomials ha hb hk hl hd).subset fun _ h => h.2
  · push Not at hd
    refine Set.finite_empty.subset ?_
    rintro ⟨x,y⟩ ⟨hxy,he⟩
    have := length_lt_of_multiplier_le hd.2.le hb (by omega) hxy he
    omega

theorem fixed_pair (ha : 0 < a) (hb : 0 < b) (k l : ℕ) (hl : 2 < l) (hlk : l ≤ k) :
    {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite :=
  finite_fixed_lengths ha hb (hl.trans_le hlk) hl

end Consecutive.Ratio
end
end FileRatioFixed
