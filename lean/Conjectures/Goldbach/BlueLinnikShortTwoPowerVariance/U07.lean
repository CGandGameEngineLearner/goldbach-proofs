import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U06
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger007 for the common LinnikFiveUnconditional environment.

/- PearlRemove -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Restricted form of the phase-removal argument in EnergyRange.
private def boxsum (a : ℤ) (c d U H : ℕ) (α : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Icc 1 H, ∑ l ∈ Recip.units c (U/2) U, α k l * wave a c d k l

private theorem boxsum_decomp (a : ℤ) (c d U H : ℕ) (α : ℕ → ℕ → ℂ) (B t : ℝ) :
    boxsum a c d U H α =
      Dwork.Tau.Mean.Geom.shifted a c d U H (turn a B α) (t/B) +
      (1/4:ℂ) * boxsum a c d U H (residue a H U B α t) := by
  unfold boxsum Dwork.Tau.Mean.Geom.shifted
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [turn, residue, ite_eq_left ⟨(mem_Icc.mp hk).2, (Recip.mem_units.mp hl).1.1⟩]
  have he : expo ((a:ℝ)*k*((1-t)/B)/l) =
      expo ((a:ℝ)*k*(1/B)/l) * expo (-(a:ℝ)*k*(t/B)/l) := by
    rw [← expo_add]
    congr 1
    ring
  rw [he]
  ring

private theorem boxsum_cost (x y : ℂ) :
    ‖x + (1/4:ℂ)*y‖^2 ≤ 2*‖x‖^2 + (1/8:ℝ)*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  nlinarith only [sq_nonneg (‖x‖-‖y‖/4)]

private def avgShift (a : ℤ) (Q V H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c 0 V,
    ‖Dwork.Tau.Mean.Geom.shifted a c d U H α (t/B)‖^2

private theorem avgShift_bound {a : ℤ} {Q V H U : ℕ} {B : ℝ} (hB : 0 < B)
    (ha : 2*(a.natAbs:ℝ)*H ≤ B*U) {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hm : Gentle H U 1 α)
    (hmax : ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) → Gentle H U 1 β →
      energy a Q V H U β ≤ energy a Q V H U α)
    {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) (101/100)) :
    energy a Q V H U α ≤ 4 * avgShift a Q V H U B (turn a B α) t := by
  obtain ⟨hb₁,hb₂⟩ := residual hB ha hα hm ht
  have hb := hmax _ hb₁ hb₂
  have hl : energy a Q V H U α ≤
      2 * avgShift a Q V H U B (turn a B α) t +
      (1/8:ℝ) * energy a Q V H U (residue a H U B α t) := by
    simp only [energy, avgShift, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
    rw [← boxsum, boxsum_decomp a c d U H α B t]
    exact boxsum_cost _ _
  have h₀ : 0 ≤ energy a Q V H U α := by unfold energy; positivity
  linarith only [hl, hb, h₀]

private theorem avgShift_integral (a : ℤ) (Q V H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) :
    (∫ t in (1:ℝ)..2, avgShift a Q V H U B α t) = blockIntegral a Q V H U B α := by
  have hf (c d : ℕ) : Continuous (fun t : ℝ => ‖Dwork.Tau.Mean.Geom.shifted a c d U H α (t/B)‖^2) := by
    unfold Dwork.Tau.Mean.Geom.shifted expo
    fun_prop
  unfold avgShift blockIntegral
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun d _ => (hf c d).intervalIntegrable _ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  · intro c _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem absorb {E : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h₀ : ∀ t, 0 ≤ f t)
    (h : ∀ t ∈ Set.Icc (1:ℝ) (101/100), E ≤ 4*f t) :
    E ≤ 400 * (∫ t in (1:ℝ)..2, f t) := by
  have hl := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 101/100)
    (μ := volume) (f := fun _ => E) (g := fun t => 4 * f t)
    intervalIntegrable_const ((continuous_const.mul hf).intervalIntegrable _ _) h
  have hu := intervalIntegral.integral_mono_interval (μ := volume) (le_refl (1:ℝ))
    (by norm_num : (1:ℝ) ≤ 101/100) (by norm_num : (101:ℝ)/100 ≤ 2)
    (Filter.Eventually.of_forall h₀) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hl
  linarith only [hl,hu]

theorem remove_phase {a : ℤ} {Q V H U : ℕ} {B : ℝ} (hB : 0 < B)
    (ha : 2*(a.natAbs:ℝ)*H ≤ B*U) {Z : ℝ}
    (hb : ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) → Gentle H U 9 β → blockIntegral a Q V H U B β ≤ Z)
    (α : ℕ → ℕ → ℂ) (hα : ∀ k l, ‖α k l‖ ≤ 1) (hm : Gentle H U 1 α) :
    energy a Q V H U α ≤ 400 * Z := by
  obtain ⟨β,hβ,hβ',hmax⟩ := exists_maximal a Q V H U
  have ht : ∀ k l, ‖turn a B β k l‖ ≤ 1 := by
    intro k l
    rw [turn, norm_mul, norm_expo, mul_one]
    exact hβ _ _
  refine (hmax α hα hm).trans ?_
  let f := avgShift a Q V H U B (turn a B β)
  have hf : Continuous f := by unfold f avgShift Dwork.Tau.Mean.Geom.shifted expo; fun_prop
  have h₀ : ∀ t, 0 ≤ f t := by intro t; unfold f avgShift; positivity
  refine (absorb hf h₀ (fun _ h => avgShift_bound hB ha hβ hβ' hmax h)).trans ?_
  unfold f
  rw [avgShift_integral]
  exact mul_le_mul_of_nonneg_left (hb _ ht (turn_gentle hB ha hβ hβ')) (by norm_num)


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlRange -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem smooth_range {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.6248:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hs : A*(Q*V*G) ≤ 4*X^(0.9998:ℝ))
    (hv : U*V^2*G ≤ 8*X^(0.9998:ℝ))
    (hA : A ≤ X^(0.00005:ℝ))
    (hc : Q^3*U^3*V*G^3 ≤ 128*X^(2.9989:ℝ))
    (hd : Q*U^4*V*G^2 ≤ 64*X^(1.9994:ℝ)) :
    let z := X^(-(0.00005:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ 256 ≤ U ∧ H ≤ U ∧ 2*A ≤ U ∧
      z ≤ 1 ∧ H^2 ≤ z^2*Q ∧ A^8*H^2*U^2 ≤ z^2*Q*V ∧
      A^8*H^2 * reach Q U V H ≤ z^2*Q*V ∧ H ≤ z*U := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have p := log_nonneg ha
  have uv := log_le_log hU huv
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have n : log 4 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 256)).trans hx
  have i : log 8 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 256)).trans hx
  have j : log 128 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 128) (by norm_num : (128:ℝ) ≤ 256)).trans hx
  have k : log 64 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 64) (by norm_num : (64:ℝ) ≤ 256)).trans hx
  have q := log_le_log (by positivity) hq
  have h := log_le_log (by positivity) hh
  have s := log_le_log (by positivity) hs
  have v := log_le_log (by positivity) hv
  have c := log_le_log (by positivity) hc
  have d := log_le_log (by positivity) hd
  have a := log_le_log (by positivity) hA
  rw [log_rpow (by positivity)] at a
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, Nat.cast_ofNat] at q h s v c d
  have b : log H - log U ≤ -(0.00019:ℝ) * log X := by
    linarith only [x,m,h,s,n,p]
  have u : 0 ≤ log U := by linarith only [x,t,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_9 =>
    unfold reach
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ A^8*H^2)]
    apply max_le
    all_goals
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch := positivity) only [log_mul,log_div,log_pow,log_sqrt,log_rpow,Nat.cast_ofNat]
    · linarith only [x,h,m,c,j,a]
    · linarith only [x,h,m,q,g,a]
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [log_mul, log_pow, log_rpow, log_one, Nat.cast_ofNat]
  · linarith only [x,q,g,m]
  · linarith only [x,t,v,i,h,m,hx]
  · linarith only [x,t,b,hx]
  · linarith only [x,b]
  · linarith only [x,t,b,m,a]
  · linarith only [x]
  · linarith only [x,h,m,s,n,v,i,p,g,uv]
  · linarith only [x,h,m,d,k,a]
  · linarith only [x,b]


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlFree -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem free_smooth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → a ≠ 0 → a.natAbs ≤ X → 2*(a.natAbs:ℝ) ≤ U →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*Q →
      (a.natAbs:ℝ)^8*(H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V →
      (a.natAbs:ℝ)^8*(H:ℝ)^2 * reach Q U V H ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 1 α →
        energy a Q V H U α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := block_smooth ε hε
  refine ⟨400*C, by positivity, ?_⟩
  intro X Q V H U z a hX hQX hV hQV hH hHU hUV hQU ha haX hsl hz hz' hz₁ hz₂ hz₄ hz₃ α hα hα'
  have h₁ : 2*(a.natAbs:ℝ)*H ≤ (H:ℝ)*U := by rw [mul_comm _ (U:ℝ)]; gcongr
  have hb := hc hX hQX hV hQV hH hHU hUV hQU (rfl : (H:ℝ) = H)
    ha haX hz hz' hz₁ hz₂ hz₄ hz₃
  exact (remove_phase (by positivity) h₁ hb α hα hα').trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlEnergy -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem saving_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ {Q V H U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ H → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) →
      (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (a.natAbs:ℝ) ≤ (X:ℝ)^(0.00005:ℝ) →
      (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9994:ℝ) →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 1 α →
      Dwork.Tau.Mean.energy a Q V H U α ≤
        C * (X:ℝ)^(-(0.00004:ℝ)) * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := free_smooth 0.00001 (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop
    (1000000*log 256))] with X hX hx'
  intro Q V H U g a hQ hV hH hU hg hUV hq hh ha haX hs hv hA hc₁ hc₂ α hα hα'
  have hx : log 256 ≤ 0.000001 * log (X:ℝ) := by
    change 1000000 * log 256 ≤ log (X:ℝ) at hx'
    linarith
  have x₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have x₀ := zero_lt_one.trans_le x₁
  have a₀ := Int.natAbs_pos.mpr ha
  obtain ⟨hqX,hQV,hQU,hhU,haH,hz,hz₁,hz₂,hz₄,hz₃⟩ :=
    smooth_range x₁ hx (by positivity) (by positivity) (by exact_mod_cast hH)
      (by positivity) (by exact_mod_cast hg) (by exact_mod_cast a₀) (by exact_mod_cast hUV)
      hq hh hs hv hA hc₁ hc₂
  refine (hc hX (by exact_mod_cast hqX) hV (by exact_mod_cast hQV)
    hH (by exact_mod_cast hhU) hUV (by exact_mod_cast hQU) ha haX
    haH (by positivity) hz hz₁ hz₂ hz₄ hz₃ α hα hα').trans_eq ?_
  rw [mul_assoc C, ← Real.rpow_add x₀, show (0.00001:ℝ) + -0.00005 = -0.00004 by norm_num]



end
end Linnik2.Skew.Prefix.Shift

end

/- RubyEnergy -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
-- Based on BlueLinnikSubpowerTripleVariance/ShiftedForms.
def SmoothLines (a : ℤ) (Q V H U : ℕ) (Y : ℝ) : Prop :=
  ∀ f : ℕ → ℕ → ℂ, (∀ k b, ‖f k b‖ ≤ 1) → Gentle H U 1 f →
  (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖) ≤ Y

theorem lines_from_energy {a : ℤ} {Q V H U : ℕ} {Y : ℝ} (hy : 0 ≤ Y)
    (he : ∀ f : ℕ → ℕ → ℂ, (∀ k b, ‖f k b‖ ≤ 1) → Gentle H U 1 f →
      energy a Q V H U f ≤ Y^2 * Q * V * (U:ℝ)^2) :
    SmoothLines a Q V H U (Y*Q*V*U) := by
  intro f hf hm
  let s : Finset ((_:ℕ) × ℕ) := (Ioc (Q/2) Q).sigma fun c => Recip.units c (V/2) V
  let z (p : (_:ℕ) × ℕ) := ‖line a H U p.1 p.2 f‖
  have hcard : (s.card:ℝ) ≤ (Q:ℝ)*V := by
    unfold s
    rw [card_sigma]
    exact_mod_cast card_outer Q V
  have hsq : (∑ p ∈ s, z p ^ 2) ≤ energy a Q V H U f := by
    rw [show (∑ p ∈ s, z p ^ 2) =
      ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖^2 from
        (sum_sigma' (Ioc (Q/2) Q) (fun c => Recip.units c (V/2) V) (fun c d => ‖line a H U c d f‖^2)).symm]
    exact sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg
      (fun d hd => Recip.mem_units.mpr
        ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (Recip.mem_units.mp hd).1.1,
          (Recip.mem_units.mp hd).1.2⟩, (Recip.mem_units.mp hd).2⟩)
      (fun _ _ _ => sq_nonneg _)
  rw [sum_sigma' _ (fun c => Recip.units c (V/2) V)]
  change ∑ p ∈ s, z p ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) z
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    _ ≤ (s.card:ℝ) * ∑ p ∈ s, z p ^ 2 := hcs
    _ ≤ (Q*V:ℝ) * (Y^2 * Q * V * (U:ℝ)^2) :=
      mul_le_mul hcard (hsq.trans (he _ hf hm)) (by positivity) (by positivity)
    _ = _ := by ring


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyBound -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
-- Based on BlueLinnikSubpowerTripleVariance/ShiftedForms.
theorem line_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (a.natAbs:ℝ) ≤ (X:ℝ)^(0.00005:ℝ) →
      (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9994:ℝ) →
      SmoothLines a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.00002:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := Shift.saving_smooth
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq ha ha' hs hv hA hcc hdd
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_from_energy (by positivity) ?_
  intro f hf hm
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.00002:ℝ))), ← Real.rpow_add hx,
      show -(0.00002:ℝ) + -0.00002 = -0.00004 by norm_num]
    exact h hQ hV hh hU hg hUV hq hsize ha ha' hs hv hA hcc hdd f hf hm
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity



end
end Linnik2.Skew.Prefix.Lines

end

/- RubyApply -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
-- Based on BlueLinnikSubpowerTripleVariance/ShiftedForms.
def Okay (H U : ℕ) (B : ℝ) (f : ℕ → ℕ → ℂ) : Prop :=
  (∀ k ≤ H, ∀ b : ℕ, U/2 < b → ‖f k b‖ ≤ B) ∧ Gentle H U B f

theorem SmoothLines.apply {a : ℤ} {Q V H U : ℕ} {Y B : ℝ}
    (he : SmoothLines a Q V H U Y) (hB : 0 < B)
    (f : ℕ → ℕ → ℂ) (hf : Okay H U B f) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖) ≤ B * Y := by
  let r (k b : ℕ) := if k ≤ H ∧ U/2 < b then f k b / (B:ℂ) else 0
  have hr : ∀ k b, ‖r k b‖ ≤ 1 := by
    intro k b
    unfold r
    split
    · rename_i h
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      exact (div_le_one hB).mpr (hf.1 k h.1 b h.2)
    · simp
  have hm : Gentle H U 1 r := by
    intro b hb k hk
    have he (i : ℕ) (hi : i ≤ H) : r i b = f i b / (B:ℂ) := ite_eq_left ⟨hi,hb⟩
    dsimp only
    rw [he (k+1) hk,he k hk.le,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hB,div_mul_eq_mul_div,div_le_one hB]
    exact hf.2 b hb k hk
  have eq : ∀ c d, line a H U c d f = (B:ℂ) * line a H U c d r := by
    intro c d
    unfold line
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have h : k ≤ H ∧ U/2 < b := ⟨(mem_Icc.mp hk).2,(Recip.mem_units.mp hb).1.1⟩
    rw [← mul_assoc, show r k b = f k b / (B:ℂ) from by simp [r,h], mul_div_cancel₀ _ (by exact_mod_cast hB.ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he r hr hm) hB.le)
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => le_of_eq ?_
  rw [eq c d, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyAbel -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
-- Based on BlueLinnikSubpowerTripleVariance/ShiftedForms.
theorem SmoothLines.abel {a : ℤ} {Q V H U : ℕ} {Y B D : ℝ}
    (he : SmoothLines a Q V H U Y) (hy : 0 ≤ Y) (hB : 0 < B) (hD : 0 < D)
    (f : ℕ → ℕ → ℕ → ℂ)
    (hf : Okay H U B (f (Q*V)))
    (hd : ∀ m : ℕ, Q*V ≤ 4*m → Okay H U D (fun k b => f (m+1) k b - f m k b)) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
       ‖line a H U c d (f (c*d))‖) ≤ (B + (Q:ℝ)*V*D) * Y := by
  let N := Q*V
  let s := Ico ((N+3)/4) N
  let δ (m k b : ℕ) := f (m+1) k b - f m k b
  have diff (m c d : ℕ) : line a H U c d (f (m+1)) - line a H U c d (f m) =
      line a H U c d (δ m) := by
    simp only [line, δ, sub_mul, sum_sub_distrib]
  have step : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ‖line a H U c d (f (c*d))‖ ≤ ‖line a H U c d (f N)‖ +
        ∑ m ∈ s, ‖line a H U c d (δ m)‖ := by
    intro c hc d hd'
    have hcd : N ≤ 4*(c*d) ∧ c*d ≤ N := product_region hc hd'
    have ht := sum_Ico_sub (fun m => line a H U c d (f m)) hcd.2
    simp only [diff] at ht
    have hin : line a H U c d (f (c*d)) =
        line a H U c d (f N) - ∑ m ∈ Ico (c*d) N, line a H U c d (δ m) := by
      rw [ht, sub_sub_cancel]
    rw [hin]
    apply (norm_sub_le _ _).trans
    gcongr
    apply (norm_sum_le _ _).trans
    exact sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (show (N+3)/4 ≤ c*d by omega) le_rfl)
      (fun _ _ _ => norm_nonneg _)
  have bound : ∀ m ∈ s, (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
      ‖line a H U c d (δ m)‖) ≤ D * Y := by
    intro m hm
    have hm' : (N+3)/4 ≤ m := (mem_Ico.mp hm).1
    exact he.apply hD (δ m) (hd m (show N ≤ 4*m by omega))
  refine (sum_le_sum fun c hc => sum_le_sum (step c hc)).trans ?_
  simp only [sum_add_distrib]
  rw [add_mul]
  refine add_le_add (he.apply hB (f N) hf) ?_
  simp_rw [sum_comm (s := Recip.units _ _ _) (t := s)]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul, mul_assoc _ D Y]
  have hc : (s.card:ℝ) ≤ (Q:ℝ)*V := by
    exact_mod_cast (show s.card ≤ Q*V by unfold s N; rw [Nat.card_Ico]; omega)
  exact mul_le_mul_of_nonneg_right hc (by positivity)



end
end Linnik2.Skew.Prefix.Lines

end

/- RubyCalm -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
structure Calm (F G : ℝ → ℂ) (C : ℝ) : Prop where
  dc : ∀ x, HasDerivAt F (G x) x
  val : ∀ x, ‖F x‖ ≤ C
  dx : ∀ x, ‖G x‖ ≤ C
  lip : ∀ x y, ‖G x - G y‖ ≤ C * |x-y|

lemma LipschitzFrom {F G : ℝ → ℂ} (d : ∀ x, HasDerivAt F (G x) x)
    (h : ∀ x, ‖G x‖ ≤ C) (x y : ℝ) :
    ‖F x - F y‖ ≤ C * |x-y| := by
  rw [←Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d z).hasDerivWithinAt) (fun z _ => h z) (Set.mem_univ y) (Set.mem_univ x)

lemma Calm.cost (h : Calm F G C) : 0 ≤ C := (norm_nonneg _).trans (h.val 0)

lemma Calm.first (h : Calm F G C) (x y : ℝ) :
    ‖F x - F y‖ ≤ C * |x-y| := LipschitzFrom h.dc h.dx x y

lemma Calm.flip (h : Calm F G C) : Calm (fun x => F (-x)) (fun x => -G (-x)) C := by
  refine ⟨fun x => ?_,fun x => h.val _,fun x => ?_,fun x y => ?_⟩
  · simpa [Function.comp_def] using (h.dc (-x)).scomp x (hasDerivAt_id' x).neg
  · rw [norm_neg]; exact h.dx _
  · simpa only [neg_sub_neg,abs_sub_comm y x] using h.lip (-y) (-x)


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyProduct -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
lemma lip_product {x y u v : ℂ} (hx : ‖x‖ ≤ C) (hv : ‖v‖ ≤ D)
    (hxy : ‖x-y‖ ≤ C*J) (huv : ‖u-v‖ ≤ D*J) :
    ‖x*u - y*v‖ ≤ 2*C*D*J := by
  have hc := (norm_nonneg _).trans hx
  rw [show x*u-y*v=x*(u-v)+(x-y)*v by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hx huv (norm_nonneg _) hc)
    (mul_le_mul hxy hv (norm_nonneg _) ((norm_nonneg _).trans hxy))).trans_eq (by ring)

lemma Calm.mul (h : Calm F G C) (h' : Calm L W D) :
    Calm (fun x => F x * L x) (fun x => G x * L x + F x * W x) (4*C*D) := by
  have hh := mul_nonneg h.cost h'.cost
  refine ⟨fun x => (h.dc x).mul (h'.dc x),fun x => ?_,fun x => ?_,fun x y => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (h.val _) (h'.val _) (norm_nonneg _) h.cost).trans (by linarith)
  · refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (h.dx _) (h'.val _) (norm_nonneg _) h.cost)
      (mul_le_mul (h.val _) (h'.dx _) (norm_nonneg _) h.cost)).trans (by linarith)
  · rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ?_
    exact (add_le_add (lip_product (h.dx x) (h'.val y) (h.lip x y) (h'.first x y))
      (lip_product (h.val x) (h'.dx y) (h.first x y) (h'.lip x y))).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyExpo -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
def slope (u : ℝ) : ℂ := 2 * Real.pi * Complex.I * (u:ℂ)

lemma slope_norm (hu : |u| ≤ 1) : ‖slope u‖ ≤ 8 := by
  simp only [slope,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,abs_of_pos Real.pi_pos]
  exact (mul_le_of_le_one_right (by positivity) hu).trans (by linarith [Real.pi_lt_four])

lemma ecalm (hu : |u| ≤ 1) :
    Calm (fun x : ℝ => expo (u*x)) (fun x : ℝ => expo (u*x)*slope u) 64 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => expo (u*y)) (expo (u*x)*slope u) x := by
    have h : HasDerivAt (fun y : ℝ => u*y) u x := by
      simpa using (hasDerivAt_id' x).const_mul u
    exact (h.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp
  have he (x : ℝ) : ‖expo (u*x)*slope u‖ ≤ 8 := by
    rw [norm_mul,norm_expo,one_mul]
    exact slope_norm hu
  refine ⟨hd,fun x => ?_,fun x => (he x).trans (by norm_num),fun x y => ?_⟩
  · rw [norm_expo]; norm_num
  rw [←sub_mul,norm_mul]
  exact (mul_le_mul (LipschitzFrom hd he x y) (slope_norm hu)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Lines

end

/- RubySchwartz -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
lemma Schwartz_uniform (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ Calm w (deriv w) C := by
  let D : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ w
  let E : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ D
  let M (f : 𝓢(ℝ, ℂ)) := SchwartzMap.seminorm ℝ 0 0 f
  let C := max 1 (max (M w) (max (M D) (M E)))
  have h (f : 𝓢(ℝ, ℂ)) (x : ℝ) : ‖f x‖ ≤ M f := SchwartzMap.norm_le_seminorm ℝ f x
  have hd : (D:ℝ → ℂ) = deriv w := by funext x; exact SchwartzMap.derivCLM_apply ℝ w x
  have he (x : ℝ) : E x = deriv D x := by exact SchwartzMap.derivCLM_apply ℝ D x
  refine ⟨C,le_max_left ..,?_⟩
  rw [←hd]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,?_⟩
  · rw [hd]
    exact (w.differentiable x).hasDerivAt
  · exact (h w x).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (h D x).trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  · apply LipschitzFrom (G:=E)
    · intro x; rw [he]; exact (D.differentiable x).hasDerivAt
    · intro x
      exact (h E x).trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyAmp -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
theorem amp_smooth (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 → ∃ G : ℝ → ℂ, Calm (amp w u) G C := by
  obtain ⟨D,hD,h⟩ := Schwartz_uniform (𝓕 w)
  refine ⟨4*D*64,by linarith,?_⟩
  intro u hu
  exact ⟨_,h.mul (ecalm (show |-u| ≤ 1 by rwa [abs_neg]))⟩


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyMixed -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
lemma change_bound (h : Calm F G C) {s t x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ H) (hd : |s-t| * H ≤ D) :
    ‖s • G (s*x) - t • G (t*x)‖ ≤ |s| *(C*D) + |s-t| *C := by
  have he : |s*x-t*x| ≤ D := by
    rw [←sub_mul,abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)).trans hd
  rw [show s • G (s*x) - t • G (t*x) =
    s • (G (s*x) - G (t*x)) + (s-t) • G (t*x) by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((h.lip ..).trans (mul_le_mul_of_nonneg_left he h.cost)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h.dx _) (abs_nonneg _))

lemma scaled_dc (h : Calm F G C) (s x : ℝ) :
    HasDerivAt (fun y => F (s*y)) (s • G (s*x)) x := by
  have hd : HasDerivAt (fun y : ℝ => s*y) s x := by
    simpa using (hasDerivAt_id' x).const_mul s
  exact (h.dc (s*x)).scomp x hd

lemma scaled_diff (h : Calm F G C) {s t : ℝ} (hd : |s-t| * H ≤ D) (hk : k < H) :
    ‖(F (s*(k+1:ℕ)) - F (t*(k+1:ℕ))) - (F (s*k) - F (t*k))‖ ≤
      |s| *(C*D) + |s-t| *C := by
  have hi : (k:ℝ) ∈ Set.Icc 0 (H:ℝ) := ⟨by positivity,by exact_mod_cast hk.le⟩
  have hi' : ((k+1:ℕ):ℝ) ∈ Set.Icc 0 (H:ℝ) := ⟨by positivity,by exact_mod_cast hk⟩
  have he := (convex_Icc (0:ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (0:ℝ) H) (fun x _ => ((scaled_dc h s x).sub (scaled_dc h t x)).hasDerivWithinAt)
    (fun _ hx => change_bound h hx.1 hx.2 hd) hi hi'
  simpa [Real.norm_eq_abs] using he


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyStretch -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
def stretch (X g m b : ℕ) : ℝ := (X:ℝ)/(g*m*b:ℝ)

lemma stretch_arg (X g m k b : ℕ) :
    arg X g m k b = stretch X g m b * k := by unfold arg stretch; ring

-- The dyadic range calculations are those of ShiftedForms.
private theorem arg_diff {X g Q V U H : ℕ} {T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    {m k b : ℕ} (hm : Q*V ≤ 4*m) (hk : k ≤ H) (hb : U/2 < b) :
    |arg X g (m+1) k b - arg X g m k b| ≤ 32*T / (Q*V:ℝ) := by
  have hp : 0 < Q*V := by positivity
  have hm' : (Q:ℝ)*V ≤ 4*(m:ℝ) := by exact_mod_cast hm
  have hb' : (U:ℝ) ≤ 2*b := by exact_mod_cast (show U ≤ 2*b by omega)
  have mpos : 0 < m := by omega
  have bpos : 0 < b := by omega
  have tpos : 0 < T := by linarith
  have hr : arg X g m k b ≤ 8*T := by
    apply (div_le_iff₀ (by positivity : 0 < (g*m*b:ℝ))).mpr
    calc
      (k:ℝ)*X ≤ (H:ℝ)*X := by gcongr
      _ ≤ T*Q*V*U*g := hH
      _ = T*(Q*V)*U*g := by ring
      _ ≤ T*(4*m)*(2*b)*g := by gcongr
      _ = 8*T*(g*m*b) := by ring
  have eq : arg X g m k b - arg X g (m+1) k b = arg X g m k b / ((m:ℝ)+1) := by
    unfold arg
    push_cast
    field_simp
    ring
  rw [abs_sub_comm, eq, abs_of_nonneg (by unfold arg; positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (8*T)*(4*m) := by gcongr
    _ ≤ 32*T*((m:ℝ)+1) := by nlinarith only [tpos]

lemma stretches {g : ℕ} (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hm : Q*V ≤ 4*m) (hb : U/2 < b) :
    |stretch X g m b| * H ≤ 8*T ∧
    |stretch X g (m+1) b - stretch X g m b| * H ≤ 32*T / (Q*V:ℝ) := by
  constructor
  · rw [abs_of_nonneg (by unfold stretch; positivity),←stretch_arg]
    have hm' : (Q:ℝ)*V ≤ 4*(m:ℝ) := by exact_mod_cast hm
    have hb' : (U:ℝ) ≤ 2*b := by exact_mod_cast (show U ≤ 2*b by omega)
    have hp : 0 < Q*V := by positivity
    have mpos : 0 < m := by omega
    have bpos : 0 < b := by omega
    have tpos : 0 < T := by linarith
    apply (div_le_iff₀ (by positivity : 0 < (g*m*b:ℝ))).mpr
    calc
      (H:ℝ)*X ≤ T*Q*V*U*g := hH
      _ = T*(Q*V)*U*g := by ring
      _ ≤ T*(4*m)*(2*b)*g := by gcongr
      _ = 8*T*(g*m*b) := by ring
  · have he := arg_diff hg hQ hV hT hH hm (le_refl _) hb
    rw [stretch_arg,stretch_arg,←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)] at he
    exact he


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyControl -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
lemma mixed_control (h : Calm F G C) {s t : ℝ}
    (hT : 1 ≤ T) (hs : |s| * H ≤ 8*T) (hd : |s-t| * H ≤ D) :
    (∀ k ≤ H, ‖F (s*k) - F (t*k)‖ ≤ 9*C*T*D) ∧
    Mild H (9*C*T*D) (fun k => F (s*k) - F (t*k)) := by
  have h₀ : 0 ≤ D := le_trans (by positivity) hd
  have hc := h.cost
  constructor
  · intro k hk
    refine (h.first ..).trans ?_
    rw [←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    have hd' : |s-t| * k ≤ D := (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk) (abs_nonneg _)).trans hd
    refine mul_le_mul (by linarith only [hc,le_mul_of_one_le_right hc hT])
      hd' (by positivity) (by positivity)
  · intro k hk
    refine (mul_le_mul_of_nonneg_right (scaled_diff h hd hk) (Nat.cast_nonneg H)).trans ?_
    rw [add_mul,mul_right_comm |s|,mul_right_comm |s-t|]
    refine (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C*D))
      (mul_le_mul_of_nonneg_right hd hc)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hT (show 0 ≤ C*D by positivity)]

lemma base_control (h : Calm F G C) {s : ℝ} (hT : 1 ≤ T) (hs : |s| * H ≤ 8*T) :
    (∀ k ≤ H, ‖F (s*k)‖ ≤ 8*C*T) ∧ Mild H (8*C*T) (fun k => F (s*k)) := by
  have hc := h.cost
  refine ⟨fun k _ => (h.val _).trans (by linarith [le_mul_of_one_le_right hc hT]),?_⟩
  intro k _
  refine (mul_le_mul_of_nonneg_right (h.first _ _) (Nat.cast_nonneg H)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_sub_cancel_left,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs hc).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyCoef -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
lemma coef_factor {A : ℕ → ℕ → ℂ} {γ : ℕ → ℂ}
    (hU : 1 ≤ U) (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hA : ∀ b, U/2 < b → (∀ k ≤ H, ‖A k b‖ ≤ B) ∧ Mild H B (fun k => A k b)) :
    Okay H U (2/(U:ℝ)*B) (fun k b => γ b / (b:ℂ) * A k b) := by
  have hc (b : ℕ) (hb : U/2 < b) : ‖γ b / b‖ ≤ 2/(U:ℝ) := by
    have hpos : 0 < b := by omega
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 1*(U:ℝ) := by gcongr; exact hγ _
      _ ≤ 2*b := by rw [one_mul]; exact_mod_cast (show U ≤ 2*b by omega)
  constructor
  · intro k hk b hb
    rw [norm_mul]
    exact mul_le_mul (hc b hb) ((hA b hb).1 k hk) (norm_nonneg _) (by positivity)
  · intro b hb k hk
    dsimp only
    rw [←mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul (hc b hb) ((hA b hb).2 k hk) (by positivity) (by positivity)


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyWeight -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
theorem weighted {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hy : 0 ≤ Y) (he : SmoothLines a Q V H U (Y*Q*V*U))
    (γ : ℕ → ℂ) (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (hF : Calm F G C) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
       ‖line a H U c d (coef X g γ F (c*d))‖) ≤ 592*C*T^2*Y*Q*V := by
  have tpos : 0 < T := by linarith
  have cpos : 0 < C := by linarith
  have hh := he.abel (by positivity) (show 0 < 2/(U:ℝ) * (8*C*T) by positivity)
    (show 0 < 2/(U:ℝ) * (9*C*T*(32*T/(Q*V:ℝ))) by positivity) (coef X g γ F)
  refine (hh ?_ ?_).trans ?_
  · unfold GBLin.ShiftSum.coef
    simp only [stretch_arg]
    refine coef_factor hU hγ fun b hb => ?_
    exact base_control hF hT
      (stretches hg hQ hV hT hH (by omega : Q*V ≤ 4*(Q*V)) hb).1
  · intro m hm
    simp only [GBLin.ShiftSum.coef,stretch_arg,←mul_sub]
    refine coef_factor hU hγ fun b hb => ?_
    exact mixed_control hF hT (stretches hg hQ hV hT hH (show Q*V ≤ 4*(m+1) by omega) hb).1
      (stretches hg hQ hV hT hH hm hb).2
  · calc
      _ = 16*C*T*Y*Q*V + 576*C*T^2*Y*Q*V := by field_simp; ring
      _ ≤ 16*C*T^2*Y*Q*V + 576*C*T^2*Y*Q*V := by
        gcongr
        exact le_self_pow₀ hT (by decide : (2:ℕ) ≠ 0)
      _ = _ := by ring


end
end Linnik2.Skew.Prefix.Lines

end

/- RubyShell -/
section
namespace Linnik2.Skew.Prefix.Lines
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
variable {F G L W : ℝ → ℂ} {J T Y : ℝ}
-- Shell expansion adapted from BlueLinnikSubpowerTripleVariance/ShiftedForms.
private theorem shell_tone_row (a : ℤ) (X g H U : ℕ)
    (α β γ : ℕ → ℂ) (F : ℝ → ℂ) (c d : ℕ) :
    (∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * tone a X g H F c d b) =
    (α c * β d * (X:ℂ) / (g*c*d:ℂ)) * line a H U c d (coef X g γ F (c*d)) := by
  unfold line
  rw [sum_comm (s := Icc _ _),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold tone
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have harg : arg X g (c*d) k b = (k:ℝ) * scale X g c d b := by
    unfold arg scale
    push_cast
    ring
  unfold GBLin.ShiftSum.coef
  rw [harg]
  generalize F _ = f
  unfold scale
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem smooth_shell {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hy : 0 ≤ Y) (he : SmoothLines a Q V H U (Y*Q*V*U))
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (hF : Calm F G C) :
    ‖shell Q V U α β γ (tone a X g H F)‖ ≤ 2368*C*T^2*Y*X := by
  have hrow := weighted hg hQ hV hU hT hH hy he γ hγ hC hF
  have hpre (c : ℕ) (hc : c ∈ Ioc (Q/2) Q) (d : ℕ) (hd : d ∈ Recip.units c (V/2) V) :
      ‖α c * β d * (X:ℂ) / (g*c*d:ℂ)‖ ≤ 4*X/(Q*V:ℝ) := by
    have cp : 0 < c := (Nat.zero_le _).trans_lt (mem_Ioc.mp hc).1
    have dp : 0 < d := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hd).1.1
    simp only [norm_div, norm_mul, Complex.norm_natCast]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hcd : (Q:ℝ)*V ≤ 4*(c*d:ℝ) := by exact_mod_cast (product_region hc hd).1
    calc
      _ ≤ 1*1*(X:ℝ)*(4*(c*d)) := by gcongr; exact hα _; exact hβ _
      _ = 4*X*(1*c*d:ℝ) := by ring
      _ ≤ 4*X*(g*c*d:ℝ) := by gcongr; exact_mod_cast hg
  calc
    _ ≤ 4*X/(Q*V:ℝ) * (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
        ‖line a H U c d (coef X g γ F (c*d))‖) := by
      unfold shell
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hc => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      rw [shell_tone_row, norm_mul]
      exact mul_le_mul_of_nonneg_right (hpre c hc d hd) (norm_nonneg _)
    _ ≤ 4*X/(Q*V:ℝ) * (592*C*T^2*Y*Q*V) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = _ := by field_simp; ring


end
end Linnik2.Skew.Prefix.Lines

end

/- CedarTurn -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def turnNo (m : ℕ) (z : ℤ) (u : ℝ) := round (((z:ℝ)-u)/m)

def near (m : ℕ) (z : ℤ) (u : ℝ) : ℤ := z - (m:ℤ) * turnNo m z u

lemma near_cast (m : ℕ) (z : ℤ) (u : ℝ) :
    (near m z u : ZMod m) = (z : ZMod m) := by
  rw [near,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero]

lemma near_fraction (hm : 0 < m) (z : ℤ) (u : ℝ) :
    ((near m z u:ℝ)-u)/m = ((z:ℝ)-u)/m - (turnNo m z u:ℝ) := by
  rw [near]
  push_cast
  field_simp
  ring

lemma near_bound (hm : 0 < m) (z : ℤ) (u : ℝ) :
    |((near m z u:ℝ)-u)/m| ≤ 1/2 := by
  rw [near_fraction hm]
  exact abs_sub_round _

lemma near_le (hm : 0 < m) (z : ℤ) (u : ℝ) :
    (near m z u).natAbs ≤ (m:ℝ) + |u| := by
  have h := near_bound hm z u
  rw [abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)),div_le_iff₀ (by positivity : 0 < (m:ℝ))] at h
  rw [← Int.cast_natCast (R:=ℝ) _,Int.natCast_natAbs,Int.cast_abs]
  have H := abs_add_le ((near m z u:ℝ)-u) u
  rw [sub_add_cancel] at H
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma near_phase (hm : 0 < m) (z : ℤ) (u : ℝ) :
    expo (((near m z u:ℝ)-u)/m) = expo (((z:ℝ)-u)/m) := by
  rw [near_fraction hm,expo_sub,expo_integer,map_one,mul_one]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarDistance -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma centered {r s u v : ℝ} :
    |r*s - u*v| ≤ |r-u| * |s-v| + |u| * |s-v| + |v| * |r-u| := by
  rw [show r*s-u*v=(r-u)*(s-v)+u*(s-v)+v*(r-u) by ring]
  simpa only [abs_mul] using (abs_add_le ((r-u)*(s-v)+u*(s-v)) (v*(r-u))).trans
    (add_le_add_left (abs_add_le ((r-u)*(s-v)) (u*(s-v))) _)

lemma tilted {r s u v R S H A Y m : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S)
    (ht : R ≤ H) (hk : S ≤ H) (hm : 0 < m)
    (ha : |u| ≤ 64*A) (hb : |v| ≤ 64*A)
    (hc : R * |r-u| ≤ 11*m) (hd : S * |s-v| ≤ 11*m)
    (he : H*H ≤ Y) (hf : H*A ≤ Y) (hg : m ≤ 200000*Y) :
    R*S*(1+|r*s-u*v|/m) ≤ 30000000*Y := by
  have hA : 0 ≤ A := by linarith only [abs_nonneg u,ha]
  have hH := hr.trans ht
  have hY : 0 ≤ Y := by linarith only [hm,hg]
  have h : R*S*|r*s-u*v| ≤ 121*m*m + 1408*(H*A)*m := by
    refine (mul_le_mul_of_nonneg_left (centered (r:=r) (s:=s) (u:=u) (v:=v))
      (mul_nonneg hr hs)).trans ?_
    calc
      _ = R*|r-u| * (S*|s-v|) + R*|u| * (S*|s-v|) + S*|v| * (R*|r-u|) := by ring
      _ ≤ 11*m*(11*m) + H*(64*A)*(11*m) + H*(64*A)*(11*m) := by gcongr
      _ = _ := by ring
  rw [mul_add,mul_one,←mul_div_assoc]
  have h₁ := (div_le_iff₀ hm).mpr (show R*S*|r*s-u*v| ≤ (121*m+1408*(H*A))*m from
    h.trans_eq (by ring))
  linarith only [h₁,mul_le_mul ht hk hs hH,hf,he,hg,hY]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarWave -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def traceSum (H : ℕ) (f : ℕ → ℂ) (x : ℝ) :=
  ∑ k ∈ Icc 1 H, f k * expo (k*x)

lemma trace_bound (hf : ∀ k, ‖f k‖ ≤ 1) (H : ℕ) (x : ℝ) : ‖traceSum H f x‖ ≤ H := by
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq ?_)
  · intro k _
    rw [norm_mul,norm_expo,mul_one]
    exact hf _
  simp [Nat.card_Icc]

lemma trace_mul (H : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    traceSum H f x * (expo x - 1) =
      (∑ k ∈ Icc 1 H, (f (k-1) - f k) * expo (k*x)) +
      (f H * expo ((H+1:ℝ)*x) - f 0 * expo x) := by
  induction H with
  | zero => simp [traceSum]
  | succ H ih =>
    have he : Icc 1 (H+1) = insert (H+1) (Icc 1 H) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hs : H+1 ∉ Icc 1 H := by simp
    unfold traceSum at *
    rw [he,sum_insert hs,sum_insert hs,add_mul,ih,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one, add_mul ((H:ℝ)+1),one_mul,expo_add]
    ring

lemma trace_period (H : ℕ) (f : ℕ → ℂ) (x : ℝ) (z : ℤ) :
    traceSum H f (x - z) = traceSum H f x := by
  refine sum_congr rfl fun k _ => ?_
  have e : expo (k*(z:ℝ)) = 1 := by
    simpa using expo_integer ((k:ℤ)*z)
  rw [mul_sub,expo_sub,e,map_one,mul_one]

lemma trace_mild (hf : ∀ k, ‖f k‖ ≤ 1) (hm : Mild H 9 f)
    (hx : |u| ≤ 1/2) : ‖traceSum H f u‖ * |u| ≤ 11 := by
  have h₁ : ‖traceSum H f u * (expo u - 1)‖ ≤ 9+2 := by
    rw [trace_mul]
    refine (norm_add_le ..).trans (add_le_add ((norm_sum_le ..).trans ?_) ((norm_sub_le ..).trans ?_))
    · simp only [norm_mul,norm_expo,mul_one]
      exact hm.total (by norm_num)
    · simp only [norm_mul,norm_expo,mul_one]
      linarith [hf H,hf 0]
  have he : expo u = Complex.exp (Complex.I*(2*Real.pi*u:ℝ)) := by
    unfold expo
    congr 1
    push_cast
    ring
  have h₂ : |u| ≤ ‖expo u - 1‖ := by
    rw [he]
    linarith [arc_chord hx,abs_nonneg u]
  rw [norm_mul] at h₁
  exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans (by norm_num at *; exact h₁)

lemma trace_near (hf : ∀ k, ‖f k‖ ≤ 1) (ht : Mild H 9 f) (hm : 0 < m) (u : ℝ) (z : ℤ) :
    ‖traceSum H f (((z:ℝ)-u)/m)‖ * |(near m z u:ℝ)-u| ≤ 11*m := by
  have h := trace_mild hf ht (near_bound hm z u)
  rw [abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)),←mul_div_assoc,
    div_le_iff₀ (by positivity),near_fraction hm,trace_period] at h
  exact h


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarPair -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Dwork.Tau.Mean.Geom.Collisions

def leftGap (a : ℤ) (m d : ℕ) (u : ℝ) := near m (a*d) u
def rightGap (a : ℤ) (m d W : ℕ) (v : ℝ) := near m (a*d.gcdA W) v
def joint (a : ℤ) (m d W : ℕ) (u v : ℝ) :=
  leftGap a m d u * rightGap a m d W v
def offset (a : ℤ) (m d W : ℕ) (u v : ℝ) := (joint a m d W u v - a^2)/(m:ℤ)

lemma exact_joint (a : ℤ) (u v : ℝ) (hd : d.Coprime W) (hm : m ∣ W) :
    joint a m d W u v = a^2 + (m:ℤ) * offset a m d W u v := by
  have he : ((a^2:ℤ):ZMod m) = (joint a m d W u v:ZMod m) := by
    rw [joint,leftGap,rightGap,Int.cast_mul,near_cast,near_cast,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,← inv_from_ab hd hm,Int.cast_pow,mul_mul_mul_comm,
      ZMod.coe_mul_inv_eq_one _ (hd.of_dvd_right hm),mul_one,pow_two]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  rw [offset,Int.mul_ediv_cancel' h]
  ring

def record (a : ℤ) (m d W : ℕ) (u v : ℝ) : ℤ :=
  if joint a m d W u v = 0 then 0 else leftGap a m d u

lemma record_cast (a : ℤ) (u v : ℝ) (hd : d.Coprime W) (hm : m ∣ W) :
    (record a m d W u v : ZMod m) = (a:ZMod m) * d := by
  unfold record
  split
  · rename_i h
    rw [Int.cast_zero]
    rcases mul_eq_zero.mp h with h₁|h₁
    · rw [← Int.cast_natCast (R:=ZMod m),← Int.cast_mul,← near_cast m _ u]
      change _ = (leftGap a m d u:ZMod m)
      rw [h₁,Int.cast_zero]
    have h₂ := congrArg (fun z : ℤ => (z:ZMod m)) h₁
    rw [rightGap,near_cast,Int.cast_mul,← inv_from_ab hd hm,Int.cast_zero] at h₂
    have ht : (a:ZMod m) = 0 := by
      have hf := congrArg (fun z : ZMod m => z * d) h₂
      rwa [mul_assoc,mul_comm _ (d:ZMod m),ZMod.coe_mul_inv_eq_one _ (hd.of_dvd_right hm),
        mul_one,zero_mul] at hf
    rw [ht,zero_mul]
  rw [leftGap,near_cast,Int.cast_mul,Int.cast_natCast]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarOrder -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def ways (A j l l' : ℕ) := l.gcd l' * (j*l.lcm l').gcd A

lemma twin_order {e : ℕ}
    (h₁ : A*d ≡ A*e [MOD j*l]) (h₂ : A*d ≡ A*e [MOD j*l']) :
    A*d ≡ A*e [MOD j*l.lcm l'] := by
  rw [← Nat.lcm_mul_left]
  rcases le_total (A*d) (A*e) with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' h).mp h₁)
      ((Nat.modEq_iff_dvd' h).mp h₂))
  exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' h).mp h₁.symm)
      ((Nat.modEq_iff_dvd' h).mp h₂.symm))).symm

lemma twin_card (S : Finset ℕ) (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l')
    (hs : ∀ d ∈ S, d < j*l*l')
    (he : ∀ d ∈ S, ∀ e ∈ S, (A*d ≡ A*e [MOD j*l]) ∧ (A*d ≡ A*e [MOD j*l'])) :
    S.card ≤ ways A j l l' := by
  let L := j*l.lcm l'
  let M := L/L.gcd A
  have hL : 0 < L := Nat.mul_pos hj (Nat.lcm_pos hl hl')
  have hD := L.gcd_dvd_left A
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hL hD) (Nat.gcd_pos_of_pos_left _ hL)
  have eq : M * ways A j l l' = j*l*l' := by
    unfold M ways
    change L/L.gcd A * (l.gcd l' * L.gcd A) = _
    rw [mul_comm (l.gcd l'),←mul_assoc,Nat.div_mul_cancel hD]
    unfold L
    rw [mul_assoc,mul_comm _ (l.gcd l'),Nat.gcd_mul_lcm,mul_assoc]
  rw [←card_range (ways A j l l')]
  refine card_le_card_of_injOn (fun d => d/M) (fun d hd => mem_range.mpr
    ((Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm,eq]; exact hs d hd))) ?_
  intro d hd e he' h
  have H := he d hd e he'
  have H' : d % M = e % M := (twin_order H.1 H.2).cancel_left_div_gcd hL
  change d/M = e/M at h
  have hr := Nat.mod_add_div d M
  rwa [H',h,Nat.mod_add_div,eq_comm] at hr


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarScope -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def labelOf (a : ℤ) (m W : ℕ) (u v : ℝ) (d : ℕ) :=
  (offset a m d W u v,record a m d W u v)
def keys (a : ℤ) (m W : ℕ) (u v : ℝ) :=
  (units W).image (labelOf a m W u v)
def packetId (a : ℤ) (m : ℕ) (i : ℤ) := a^2+(m:ℤ)*i
def Bounded (T m : ℕ) (a : ℤ) (u v : ℝ) :=
  0 < m ∧ 64*a.natAbs+m ≤ T ∧ |u| ≤ 64*(a.natAbs:ℝ) ∧ |v| ≤ 64*(a.natAbs:ℝ)

lemma Bounded.joint_le (h : Bounded T m a u v) (d W : ℕ) :
    (joint a m d W u v).natAbs ≤ T^2 := by
  obtain ⟨hm,hT,hu,hv⟩ := h
  have e : (m:ℝ)+64*(a.natAbs:ℝ) ≤ T := by rw [add_comm]; exact_mod_cast hT
  rw [joint,leftGap,rightGap,Int.natAbs_mul,pow_two]
  refine Nat.mul_le_mul (Nat.cast_le (α:=ℝ) |>.mp ?_) (Nat.cast_le (α:=ℝ) |>.mp ?_)
  · exact (near_le hm _ u).trans ((add_le_add le_rfl hu).trans e)
  · exact (near_le hm _ v).trans ((add_le_add le_rfl hv).trans e)

lemma Bounded.ticket_le (h : Bounded T m a u v) (d W : ℕ) :
    (offset a m d W u v).natAbs+1 ≤ 2*T^2+1 := by
  have ht : a.natAbs ≤ T := by have := h.2.1; omega
  unfold offset
  have he := (Int.natAbs_ediv_le_natAbs (joint a m d W u v-a^2) m).trans (Int.natAbs_sub_le ..)
  rw [Int.natAbs_pow] at he
  have h₁ := h.joint_le d W
  have h₂ := Nat.pow_le_pow_left ht 2
  omega

lemma key_valid (h : Bounded T m a u v) (hm : m ∣ W) (hr : (i,y) ∈ keys a m W u v) :
    (packetId a m i).natAbs ≤ T^2 ∧ (if packetId a m i = 0 then y = 0 else
       y.natAbs ∈ (packetId a m i).natAbs.divisors) := by
  obtain ⟨d,hd,e⟩ := mem_image.mp hr
  simp only [labelOf,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rw [packetId,←exact_joint a u v (mem_filter.mp hd).2 hm]
  refine ⟨h.joint_le d W,?_⟩
  unfold record
  split
  · simp
  · rename_i hn
    exact Nat.mem_divisors.mpr ⟨by rw [joint,Int.natAbs_mul]; exact dvd_mul_right _ _,
      Int.natAbs_ne_zero.mpr hn⟩


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarDecode -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma coded {e : ℕ} (hm : m ∣ W) (hd : d.Coprime W) (he : e.Coprime W)
    (h : labelOf a m W u v d = labelOf a m W u v e) :
    a.natAbs * d ≡ a.natAbs * e [MOD m] := by
  have h₁ := congrArg (fun x : ℤ × ℤ => (x.2 : ZMod m)) h
  simp only [labelOf,record_cast a u v hd hm,record_cast a u v he hm] at h₁
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_mul,←Int.cast_natCast (Int.natAbs a),Int.natCast_natAbs]
  rcases le_total 0 a with h₂|h₂
  · rwa [abs_of_nonneg h₂]
  rwa [abs_of_nonpos h₂,Int.cast_neg,neg_mul,neg_mul,neg_inj]

def twin (a : ℤ) (j l l' : ℕ) (u v : ℝ) (d : ℕ) :=
  (labelOf a (j*l) (j*l*l') u v d,labelOf a (j*l') (j*l*l') u v d)

lemma decode (a : ℤ) (hj : 0 < j) (hl : 0 < l) (hr : 0 < l') (u v : ℝ)
    (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    ((units (j*l*l')).filter (fun d => twin a j l l' u v d = e)).card ≤
      ways a.natAbs j l l' := by
  refine twin_card _ hj hl hr (fun d hd => mem_range.mp
    (mem_filter.mp (mem_filter.mp hd).1).1) ?_
  intro d hd n hn
  have he := (mem_filter.mp hd).2.trans (mem_filter.mp hn).2.symm
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have A := (mem_filter.mp (mem_filter.mp hd).1).2
  have B := (mem_filter.mp (mem_filter.mp hn).1).2
  refine ⟨coded (dvd_mul_right ..) A B h₁,coded ?_ A B h₂⟩
  rw [mul_right_comm]
  exact dvd_mul_right ..


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarTags -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def side (h : ℤ × ℤ) := (h.2.natAbs,decide (0 ≤ h.2))

lemma key_count (hh : Bounded T m a u v) (hm : m ∣ W) (ht : Price D T) (hD : 1 ≤ D) (i : ℤ) :
    (((keys a m W u v).filter (fun e => e.1 = i)).card:ℝ) ≤ 2*D := by
  let S := (keys a m W u v).filter (fun e => e.1 = i)
  let P := packetId a m i
  let R := if P = 0 then ({0}:Finset ℕ) else P.natAbs.divisors
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨⟨i₀,y⟩,hy⟩
  · simp only [he,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  change i₀ = i at he
  subst i₀
  have hc : (R.card:ℝ) ≤ D := by
    unfold R
    split
    · simpa using hD
    · rename_i hn
      exact ht _ (Int.natAbs_pos.mpr hn) (key_valid hh hm hy).1
  have hq : S.card ≤ (R ×ˢ (univ:Finset Bool)).card := by
    refine card_le_card_of_injOn side ?_ ?_
    · rintro ⟨k,t⟩ h
      obtain ⟨h,hk⟩ := mem_filter.mp h
      change k = i at hk
      subst k
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      have h₁ := (key_valid hh hm h).2
      change t.natAbs ∈ R
      change if P = 0 then t = 0 else t.natAbs ∈ P.natAbs.divisors at h₁
      by_cases hP : P = 0
      · rw [ite_eq_left hP] at h₁
        simp [R,hP,h₁]
      simpa only [R,ite_eq_right hP] using h₁
    · rintro ⟨k,t⟩ hk ⟨l,z⟩ hl eq
      have hx : k = i := (mem_filter.mp hk).2
      have hy : l = i := (mem_filter.mp hl).2
      simp only [side,Prod.mk.injEq,decide_eq_decide] at eq
      simp only [Prod.mk.injEq]
      omega
  rw [card_product,card_univ,Fintype.card_bool] at hq
  have h := Nat.cast_le (α:=ℝ) |>.mpr hq
  push_cast at h
  linarith


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarInvoice -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def debit (e : ℤ × ℤ) := ((e.1.natAbs : ℝ)+1)⁻¹

lemma key_tally (hh : Bounded T m a u v) (hm : m ∣ W)
    (ht : Price D T) (hD : 1 ≤ D) (n : ℕ) :
    (((keys a m W u v).filter (fun e => e.1.natAbs+1 = n)).card:ℝ) ≤ 4*D := by
  let S := keys a m W u v
  let y : ℤ := ((n-1:ℕ):ℤ)
  have h : S.filter (fun e => e.1.natAbs+1 = n) ⊆
      (S.filter (fun e => e.1=y)) ∪ S.filter (fun e => e.1= -y) := by
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    simp only [mem_union,mem_filter,he,true_and,y]
    omega
  have H := key_count hh hm ht hD
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card h).trans (card_union_le ..))
  rw [Nat.cast_add] at h₁
  change ((S.filter _).card:ℝ) ≤ 4*D
  exact h₁.trans ((add_le_add (H y) (H (-y))).trans_eq (by ring))

lemma key_bill (hh : Bounded T m a u v) (hm : m ∣ W)
    (ht : Price D T) (hD : 1 ≤ D) (hlog : 1+log (2*(T:ℝ)^2+1) ≤ D) :
    ∑ e ∈ keys a m W u v, debit e ≤ 4*D^2 := by
  let S := keys a m W u v
  let ord := fun e : ℤ × ℤ => e.1.natAbs+1
  let M := 2*T^2+1
  have H : ∀ e ∈ S, ord e ∈ Icc 1 M := by
    intro e he
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    exact mem_Icc.mpr ⟨Nat.le_add_left _ _,hh.ticket_le d W⟩
  have h₁ := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h₁
  simp only [Rat.cast_inv,Rat.cast_natCast] at h₁
  have h₂ : 1+log M ≤ D := by unfold M; push_cast; exact hlog
  rw [←sum_fiberwise_of_maps_to H]
  refine (sum_le_sum (g:=fun n : ℕ => (4*D)*(n:ℝ)⁻¹) ?_).trans ?_
  · intro n _
    refine (sum_congr rfl (g:=fun _ => (n:ℝ)⁻¹) ?_).le.trans ?_
    · intro e he
      rw [←(mem_filter.mp he).2]
      simp [ord,debit]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (key_tally hh hm ht hD n) (by positivity)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by linarith : 0 ≤ 4*D)).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarFee -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma debit_nn (e : ℤ × ℤ) : 0 ≤ debit e := by unfold debit; positivity

def tallies (a : ℤ) (j l l' : ℕ) (u v : ℝ) (d : ℕ) :=
  debit (twin a j l l' u v d).1 * debit (twin a j l l' u v d).2

lemma total (hj : 0 < j) (hl : 0 < l) (hr : 0 < l')
    (hh : Bounded T (j*l) a u v) (hk : Bounded T (j*l') a u v)
    (ht : Price D T) (hD : 1 ≤ D) (hlog : 1+log (2*(T:ℝ)^2+1) ≤ D) :
    ∑ d ∈ units (j*l*l'), tallies a j l l' u v d ≤
      (ways a.natAbs j l l':ℝ) * (4*D^2)^2 := by
  let N := j*l*l'
  let S := keys a (j*l) N u v
  let R := keys a (j*l') N u v
  let I := units N
  have e : ∀ d ∈ I, twin a j l l' u v d ∈ S ×ˢ R := fun d hd =>
    mem_product.mpr ⟨mem_image_of_mem _ hd,mem_image_of_mem _ hd⟩
  rw [←sum_fiberwise_of_maps_to e]
  refine (sum_le_sum (g:=fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    (ways a.natAbs j l l':ℝ) * (debit p.1 * debit p.2)) ?_).trans ?_
  · intro p _
    refine (sum_congr rfl (g:=fun _ => debit p.1 * debit p.2) ?_).le.trans ?_
    · intro d hd
      rw [tallies,(mem_filter.mp hd).2]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (decode a hj hl hr u v p))
      (mul_nonneg (debit_nn _) (debit_nn _))
  rw [←mul_sum,sum_product]
  simp_rw [←mul_sum]
  rw [←sum_mul,pow_two (4*D^2)]
  have hl₁ : j*l ∣ N := dvd_mul_right ..
  have hl₂ : j*l' ∣ N := by unfold N; rw [mul_right_comm]; exact dvd_mul_right ..
  exact mul_le_mul_of_nonneg_left (mul_le_mul (key_bill hh hl₁ ht hD hlog)
    (key_bill hk hl₂ ht hD hlog) (sum_nonneg fun _ _ => debit_nn _) (by positivity))
    (by positivity)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarTrace -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def weightPair (a : ℤ) (m W d H : ℕ) (f : ℕ → ℂ) (u v : ℝ) :=
  ‖traceSum H f (((a:ℝ)*d-u)/m)‖ * ‖traceSum H (fun k => conj (f k)) (((a:ℝ)*d.gcdA W-v)/m)‖

lemma weight_nn (a : ℤ) (m W d H : ℕ) (f : ℕ → ℂ) (u v : ℝ) :
    0 ≤ weightPair a m W d H f u v := by unfold weightPair; positivity

lemma offset_abs (hd : d.Coprime W) (hm : m ∣ W) (ha : u*v=(a:ℝ)^2) :
    (offset a m d W u v).natAbs =
      |(leftGap a m d u:ℝ)*(rightGap a m d W v:ℝ)-u*v|/(m:ℝ) := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (exact_joint a u v hd hm)
  unfold joint at he
  push_cast at he
  rw [ha,he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  have h : (offset a m d W u v).natAbs = |(offset a m d W u v:ℝ)| := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  by_cases h₀ : m = 0
  · simp [offset,h₀]
  field_simp

lemma charged (hh : Bounded T m a u v) (hd : d.Coprime W) (hm : m ∣ W)
    (ha : u*v=(a:ℝ)^2) (hf : ∀ k, ‖f k‖ ≤ 1) (hs : Mild H 9 f)
    (he : (H:ℝ)*H ≤ B*U) (hg : (H:ℝ)*a.natAbs ≤ B*U) (hj : (m:ℝ) ≤ 200000*(B*U)) :
    weightPair a m W d H f u v ≤
      30000000 * (B*U) * debit (labelOf a m W u v d) := by
  have h₀ : 0 < m := hh.1
  rw [debit,labelOf]
  dsimp only
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),add_comm,offset_abs hd hm ha,weightPair]
  have h₁ := trace_near hf hs h₀ u (a*d)
  have hf' : ∀ k, ‖conj (f k)‖ ≤ 1 := by intro k; rw [RCLike.norm_conj]; exact hf _
  have hs' : Mild H 9 (fun k => conj (f k)) := by
    intro k hk
    rw [←map_sub,RCLike.norm_conj]
    exact hs k hk
  have h₂ := trace_near (f:=fun k => conj (f k)) hf' hs' h₀ v (a*d.gcdA W)
  rw [Int.cast_mul,Int.cast_natCast] at h₁
  rw [Int.cast_mul] at h₂
  exact tilted (norm_nonneg _) (norm_nonneg _) (trace_bound hf _ _) (trace_bound (f:=fun k => conj (f k)) hf' _ _)
    (by positivity) hh.2.2.1 hh.2.2.2 h₁ h₂ he hg hj


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarHeight -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

structure Plan (T A H U : ℕ) (B D : ℝ) : Prop where
  one : 1 ≤ D
  price : Price D T
  logs : 1+log (2*(T:ℝ)^2+1) ≤ D
  high : 1 ≤ B
  time : H ≤ B
  length : H ≤ U
  tilt : (H:ℝ)*A ≤ B*U
  maxSize : 64*A + ⌊200000*B⌋₊*U ≤ T
  nonzero : 0 < A
  cap : U ≤ T

lemma Plan.bound (p : Plan T a.natAbs H U B D) (hj : 0 < j)
    (hj' : j ≤ ⌊200000*B⌋₊) (hl : l ∈ Ioc (U/2) U)
    (hu : |u| ≤ 64*(a.natAbs:ℝ)) (hv : |v| ≤ 64*(a.natAbs:ℝ)) :
    Bounded T (j*l) a u v := by
  obtain ⟨hl,hl'⟩ := mem_Ioc.mp hl
  exact ⟨Nat.mul_pos hj (by omega), (Nat.add_le_add_left (Nat.mul_le_mul hj' hl') _).trans
    p.maxSize,hu,hv⟩

lemma Plan.charge (p : Plan T a.natAbs H U B D) (hj : 0 < j)
    (hj' : j ≤ ⌊200000*B⌋₊) (hl : l ∈ Ioc (U/2) U)
    (hu : |u| ≤ 64*(a.natAbs:ℝ)) (hv : |v| ≤ 64*(a.natAbs:ℝ))
    (hd : d.Coprime W) (hm : j*l ∣ W)
    (ha : u*v=(a:ℝ)^2) (hf : ∀ k l, ‖α k l‖ ≤ 1) (hs : Gentle H U 9 α) :
    weightPair a (j*l) W d H (fun k => α k l) u v ≤
      30000000 * (B*U) * debit (labelOf a (j*l) W u v d) := by
  obtain ⟨hl₁,hl₂⟩ := mem_Ioc.mp hl
  refine charged (p.bound hj hj' hl hu hv) hd hm ha (fun k => hf k l)
    (hs l hl₁) (mul_le_mul p.time (Nat.cast_le.mpr p.length) (by positivity)
    (zero_le_one.trans p.high)) p.tilt ?_
  have ht : (j:ℝ) ≤ 200000*B :=
    (Nat.cast_le.mpr hj').trans (Nat.floor_le (by linarith [p.high]))
  rw [Nat.cast_mul,←mul_assoc]
  exact mul_le_mul ht (Nat.cast_le.mpr hl₂) (by positivity)
    (by linarith [p.high])


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarScale -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma Plan.size (P : Plan T A H U B D) : (A.divisors.card:ℝ) ≤ D := by
  have ht := P.maxSize
  have ha := P.nonzero
  exact P.price A ha ((show A ≤ T by omega).trans
    (Nat.le_self_pow (by decide) T))

lemma shrink_mem (hd : 0 < d) (hm : m ∈ Icc 1 n) (hv : d ∣ m) :
    m/d ∈ Icc 1 (n/d) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hv) hd,Nat.div_le_div_right hu⟩

lemma shrink_eq (hm : d ∣ m) (hn : d ∣ n) (h : m/d=n/d) : m=n := by
  rw [←Nat.div_mul_cancel hm,h,Nat.div_mul_cancel hn]

lemma scale (ha : 0 < A) {F : ℕ → ℝ} {G : ℕ → ℕ → ℝ} (hg : ∀ d i, 0 ≤ G d i)
    (hf : ∀ m ∈ Icc 1 n, F m ≤ G (m.gcd A) (m / m.gcd A)) :
    ∑ m ∈ Icc 1 n, F m ≤
      ∑ d ∈ A.divisors, ∑ i ∈ Icc 1 (n/d), G d i := by
  have hh : ∀ m ∈ Icc 1 n, m.gcd A ∈ A.divisors :=
    fun m _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m A,ha.ne'⟩
  rw [←sum_fiberwise_of_maps_to hh]
  refine sum_le_sum ?_
  intro d hd
  have h (m : ℕ) (hm : m ∈ (Icc 1 n).filter (fun k => k.gcd A = d)) :
      d ∣ m := (mem_filter.mp hm).2 ▸ Nat.gcd_dvd_left m A
  refine sum_le_sum_of_injOn (fun m => m/d) ?_ ?_ ?_ (fun i _ _ => hg d i)
  · intro m hm n hn
    exact shrink_eq (h m hm) (h n hn)
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    exact shrink_mem (Nat.pos_of_mem_divisors hd) (mem_filter.mp hm).1 (h m hm)
  · intro m hm
    exact (mem_filter.mp hm).2 ▸ hf m (mem_filter.mp hm).1

lemma Plan.harmonic (P : Plan T A H U B D) (hn : n ≤ T) :
    ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ ≤ D := by
  have hh := harmonic_le_one_add_log (2*T^2+1)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  have ht : n ≤ 2*T^2+1 := by have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) T; omega
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl ht)
    (fun _ _ _ => by positivity)).trans (hh.trans ?_)
  push_cast
  exact P.logs


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarGcd -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma Plan.gcd_sum (P : Plan T A H U B D) (n : ℕ) :
    ∑ m ∈ Icc 1 n, (m.gcd A:ℝ) ≤ D*n := by
  refine (scale P.nonzero (G := fun d _ => (d:ℝ)) (fun _ _ => by positivity)
    (fun _ _ => le_rfl)).trans ?_
  refine (sum_le_sum (g:=fun _ => (n:ℝ)) ?_).trans ?_
  · intro d _
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact_mod_cast Nat.div_mul_le_self n d
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right P.size (by positivity)

lemma Plan.gcd_log (P : Plan T A H U B D) (hn : n ≤ T) :
    ∑ m ∈ Icc 1 n, (m.gcd A:ℝ) / m ≤ D^2 := by
  refine (scale P.nonzero (G := fun _ i => (i:ℝ)⁻¹) (fun _ _ => by positivity)
    ?_).trans ?_
  · intro m hm
    have hm₀ : 0 < m := (mem_Icc.mp hm).1
    have hh : (((m / m.gcd A:ℕ):ℝ))*(m.gcd A:ℝ) = m := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m A)
    have hd : 0 < (m.gcd A:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left A hm₀
    rw [←hh,div_mul_eq_div_div,div_right_comm,div_self hd.ne',one_div]
  refine (sum_le_sum fun d _ => P.harmonic ((Nat.div_le_self n d).trans hn)).trans ?_
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right P.size (zero_le_one.trans P.one)

lemma gcd_split (ha : 0 < A) (m n : ℕ) :
    (m*n).gcd A ≤ m.gcd A * n.gcd A := by
  have ht {s k : ℕ} (hs : s ∣ A) : s.gcd k ∣ k.gcd A :=
    Nat.dvd_gcd (Nat.gcd_dvd_right s k) ((Nat.gcd_dvd_left s k).trans hs)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right m ha)
    (Nat.gcd_pos_of_pos_right n ha))
    ((Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left (m*n) A)).trans
      (Nat.mul_dvd_mul (ht (Nat.gcd_dvd_right _ A)) (ht (Nat.gcd_dvd_right _ A))))


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarStrip -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
def strip (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 H, α k l * expo (-(a : ℝ) * k * l' * x)

theorem pair_sep (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) :
    pairTrig a H l l' α x = strip a H l l' α x * conj (strip a H l' l α x) := by
  simp only [strip, pairTrig, map_sum, map_mul, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  have hn : -(freq a (k,l) (h,l') : ℝ) * x =
      -(a : ℝ) * k * l' * x - (-(a : ℝ) * h * l * x) := by
    simp only [freq, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hn, expo_sub]
  ring

lemma strip_weight {b : ℤ} (α : ℕ → ℕ → ℂ) (x y : ℝ) (hc : (c:ℝ) ≠ 0)
    (hr : (a:ℝ)*l'/c = (b:ℝ)/(j*(l:ℝ))) (d W : ℕ) :
    ‖strip a H l l' α (-(d:ℝ)/c + x)‖ *
    ‖strip a H l l' α ((d.gcdA W:ℝ)/c + y)‖ =
    weightPair b (j*l) W d H (fun k => α k l) (b*(c:ℝ)*x) (-(b:ℝ)*c*y) := by
  have h (u v : ℝ) : (a:ℝ)*l'*(u/c+v) =
      ((b:ℝ)*u+(b:ℝ)*c*v)/(j*(l:ℝ)) := by
    calc
      _ = ((a:ℝ)*l'/c)*(u+c*v) := by field_simp
      _ = _ := by rw [hr]; ring
  rw [← RCLike.norm_conj (strip a H l l' α ((d.gcdA W:ℝ)/c + y))]
  unfold weightPair
  push_cast
  refine congrArg₂ (· * ·) (congrArg norm ?_) (congrArg norm ?_)
  · refine sum_congr rfl fun k _ => ?_
    rw [show -(a:ℝ)*k*l'*(-(d:ℝ)/c+x) =
      (k:ℝ)*(((b:ℝ)*d-b*c*x)/(j*l)) by
        rw [show -(a:ℝ)*k*l'*(-(d:ℝ)/c+x) =
          -(k:ℝ)*(a*l'*(-(d:ℝ)/c+x)) by ring,h]
        ring]
  rw [strip,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul]
  have e (r : ℝ) : conj (expo r) = expo (-r) := by
    have h₁ := expo_sub 0 r
    rw [zero_sub,show expo 0 = 1 by simpa using expo_integer 0,one_mul] at h₁
    exact h₁.symm
  rw [e,show -(-(a:ℝ)*k*l'*((d.gcdA W:ℝ)/c+y)) =
    (k:ℝ)*(((b:ℝ)*d.gcdA W-(-b)*c*y)/(j*l)) by
      rw [show -(-(a:ℝ)*k*l'*((d.gcdA W:ℝ)/c+y)) =
        (k:ℝ)*(a*l'*((d.gcdA W:ℝ)/c+y)) by ring,h]
      ring]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarBound -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma predict {b : ℤ} (p : Plan T b.natAbs H U B D) (hj : 0 < j)
    (hj' : j ≤ ⌊200000*B⌋₊) (hl : l ∈ Ioc (U/2) U) (hr : l' ∈ Ioc (U/2) U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hs : Gentle H U 9 α)
    (hd : d.Coprime W) (hw : W=j*l*l') (hc : (c:ℝ) ≠ 0)
    (h1 : (a:ℝ)*l'/c = (b:ℝ)/(j*(l:ℝ))) (h2 : (a:ℝ)*l/c = (b:ℝ)/(j*(l':ℝ)))
    (x y : ℝ) (hu : u=b*(c:ℝ)*x) (hv : v= -(b:ℝ)*c*y)
    (hr₁ : |u| ≤ 64*(b.natAbs:ℝ)) (hr₂ : |v| ≤ 64*(b.natAbs:ℝ)) (ht : u*v=(b:ℝ)^2) :
    ‖pairTrig a H l l' α (-(d:ℝ)/c + x) *
      conj (pairTrig a H l l' α ((d.gcdA W:ℝ)/c + y))‖ ≤
    (30000000 * (B*U))^2 * tallies b j l l' u v d := by
  have he : j*l ∣ W := by rw [hw]; exact dvd_mul_right ..
  have he' : j*l' ∣ W := by rw [hw,mul_right_comm]; exact dvd_mul_right ..
  have A := p.charge hj hj' hl hr₁ hr₂ hd he ht hα hs
  have F := p.charge hj hj' hr hr₁ hr₂ hd he' ht hα hs
  have g := mul_le_mul A F (weight_nn ..) ((weight_nn ..).trans A)
  rw [mul_mul_mul_comm (30000000 * (B*U)),←pow_two] at g
  simp only [pair_sep,norm_mul,RCLike.norm_conj]
  rw [mul_mul_mul_comm,strip_weight α x y hc h1,strip_weight α x y hc h2,←hu,←hv]
  unfold tallies twin
  subst W
  exact g


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarHoriz -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def loss (D B : ℝ) (A j U l l' : ℕ) :=
  (30000000 * (B*U))^2 * ((ways A j l l':ℝ) * (4*D^2)^2)

lemma loss_nn (D B : ℝ) (A j U l l' : ℕ) : 0 ≤ loss D B A j U l l' := by
  unfold loss
  positivity

lemma horiz {b : ℤ} (p : Plan T b.natAbs H U B D) (hj : 0 < j)
    (hj' : j ≤ ⌊200000*B⌋₊) (hl : l ∈ Ioc (U/2) U) (hr : l' ∈ Ioc (U/2) U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hs : Gentle H U 9 α)
    (hw : c.natAbs=j*l*l') (hc : (c:ℝ) ≠ 0)
    (h1 : (a:ℝ)*l'/c = (b:ℝ)/(j*(l:ℝ))) (h2 : (a:ℝ)*l/c = (b:ℝ)/(j*(l':ℝ)))
    (x y : ℝ) (hu : u=b*(c:ℝ)*x) (hv : v= -(b:ℝ)*c*y)
    (hr₁ : |u| ≤ 64*(b.natAbs:ℝ)) (hr₂ : |v| ≤ 64*(b.natAbs:ℝ)) (ht : u*v=(b:ℝ)^2) :
    ‖∑ d ∈ units c.natAbs, pairTrig a H l l' α (-(d:ℝ)/c + x) *
      conj (pairTrig a H l l' α ((d.gcdA c.natAbs:ℝ)/c + y))‖ ≤
    loss D B b.natAbs j U l l' := by
  have hl₁ := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hl₂ := Nat.zero_lt_of_lt (mem_Ioc.mp hr).1
  have H₀ := total hj hl₁ hl₂ (p.bound hj hj' hl hr₁ hr₂)
    (p.bound hj hj' hr hr₁ hr₂) p.price p.one p.logs
  refine (norm_sum_le ..).trans ((sum_le_sum fun d hd => predict p hj hj' hl hr hα hs
    (mem_filter.mp hd).2 hw hc h1 h2 x y hu hv hr₁ hr₂ ht).trans ?_)
  rw [←mul_sum,hw,loss]
  exact mul_le_mul_of_nonneg_left H₀ (sq_nonneg _)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarCenters -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma center_small {s r : ℝ} (b c : ℤ) (hc : (c:ℝ) ≠ 0)
    (ht : 0 < t) (hs : 1/8 ≤ s) (hr : 1/8 ≤ r) (hr' : r ≤ 8) :
    |(b:ℝ)*c*(t*r/(t*c*s))| ≤ 64*(b.natAbs:ℝ) := by
  have h₀ : 0 < s := by linarith
  have h₁ : 0 < r := by linarith
  rw [show (b:ℝ)*c*(t*r/(t*c*s))=(b:ℝ)*(r/s) by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < r/s),
    ←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,mul_comm 64]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h₀).mpr (by linarith)) (abs_nonneg _)

lemma center_pair {s r : ℝ} (b c : ℤ) (hc : (c:ℝ) ≠ 0) (ht : 0 < t)
    (hs : 1/8 ≤ s) (hr : 1/8 ≤ r) :
    ((b:ℝ)*c*(t*r/(t*c*s)))*(-(b:ℝ)*c* -(t*s/(t*c*r))) = (b:ℝ)^2 := by
  have h₀ : 0 < s := by linarith
  have h₁ : 0 < r := by linarith
  field_simp


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarBlock -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
theorem block_contribution
    {Z : ℕ} (P : Plan Z a.natAbs H U B D) (hj : 0 < j) (hj' : j ≤ ⌊200000*B⌋₊)
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α)
    (hc : c.natAbs = j*l*l') {T : ℝ} (hT : 0 < T) :
    ‖plainBlock T T T β₀ β₀ (pairTrig a H l l' α) (pairTrig a H l l' α) c‖ ≤
      200000 * loss D B a.natAbs j U l l' := by
  have hl0 := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hl0' := Nat.zero_lt_of_lt (mem_Ioc.mp hl').1
  have hx : |(c : ℝ)| = (j : ℝ) * l * l' := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hc]
    push_cast
    rfl
  obtain ⟨b, hb, h1, h2⟩ : ∃ b : ℤ, b.natAbs = a.natAbs ∧
      (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ)) ∧
      (a : ℝ) * l / c = (b : ℝ) / (j * (l' : ℝ)) := by
    rcases le_total 0 (c : ℝ) with hn|hn
    · rw [abs_of_nonneg hn] at hx
      exact ⟨a, rfl, by rw [hx]; field_simp, by rw [hx]; field_simp⟩
    · rw [abs_of_nonpos hn, neg_eq_iff_eq_neg] at hx
      exact ⟨-a, Int.natAbs_neg _, by rw [hx, Int.cast_neg]; field_simp,
        by rw [hx, Int.cast_neg]; field_simp⟩
  have hc' : (c:ℝ) ≠ 0 := abs_pos.mp (by rw [hx]; positivity)
  have hp : Plan Z b.natAbs H U B D := hb.symm ▸ P
  have hm := (pairTrig_continuous a H l l' α).measurable
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hh := norm_mixed_sum_sub_le β₀_good β₀_good (units c.natAbs) hm hm
    ⟨K, fun x => ⟨hK x, hK x⟩⟩ ((c : ℝ) / T) (plainX T T c) (plainY T T c)
    (by intro; unfold Function.uncurry plainX; fun_prop)
    (by intro; unfold Function.uncurry plainY; fun_prop) 0 (loss_nn D B a.natAbs j U l l')
    (by
      intro u v hu hu' hv hv'
      rw [sub_zero]
      unfold plainX plainY
      simp only [sub_eq_add_neg]
      rw [←hb]
      refine horiz hp hj hj' hl hl' hα hα' hc hc' h1 h2 _ _ rfl rfl
        (center_small b c hc' (Real.sqrt_pos.mpr hT) hu hv hv') ?_
        (center_pair b c hc' (Real.sqrt_pos.mpr hT) hu hv)
      rw [neg_mul,neg_mul_neg]
      exact center_small b c hc' (Real.sqrt_pos.mpr hT) hv hu hu')
  rwa [zero_mul, sub_zero] at hh


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarOrbit -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
private theorem signed_pairs {r : ℕ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (F : ℤ → ℂ) (W : ℕ → ℝ) (hW : ∀ j, 0 ≤ W j)
    (hF : ∀ (c : ℤ) (j : ℕ), 0 < j → j ≤ ⌊200000*B⌋₊ → c.natAbs = j*r → ‖F c‖ ≤ 200000 * W j) :
    ‖∑ c ∈ Geom.mods (r*B) r, ((((r:ℝ)*B / |(c:ℝ)|):ℝ):ℂ) * F c‖ ≤
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, W j / j := by
  let S := Geom.mods (r*B) r
  let f := fun c : ℤ => c.natAbs / r
  have hmul (c : ℤ) (hc : c ∈ S) : f c * r = c.natAbs := by
    exact Nat.div_mul_cancel (by simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hc).2.2)
  have hmap (c : ℤ) (hc : c ∈ S) : f c ∈ Icc 1 ⌊200000*B⌋₊ := by
    obtain ⟨hI, hc0, _⟩ := mem_filter.mp hc
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    apply mem_Icc.mpr
    constructor
    · exact Nat.pos_of_ne_zero (fun he => by
        have ht := hmul c hc
        rw [he, zero_mul] at ht
        exact hc0 (Int.natAbs_eq_zero.mp ht.symm))
    · have ha : c.natAbs ≤ ⌊200000 * ((r:ℝ)*B)⌋₊ := by omega
      apply Nat.le_floor
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < r by positivity)
      rw [← Nat.cast_mul, hmul c hc]
      exact (Nat.floor_le (show (0:ℝ) ≤ 200000 * ((r:ℝ)*B) by positivity) |>.trans_eq
        (show 200000 * ((r:ℝ)*B) = 200000 * B * r by ring)) |>.trans'
          (Nat.cast_le.mpr ha)
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  let A := S.filter (fun c => f c = j)
  have he (c : ℤ) (hc : c ∈ A) : c.natAbs = j*r := by
    obtain ⟨hc',ht⟩ := mem_filter.mp hc
    rw [← ht, hmul c hc']
  have hn : A.card ≤ 2 := by
    refine (card_le_card (t := ({↑(j*r), -↑(j*r)} : Finset ℤ)) ?_).trans card_le_two
    intro c hc
    simp only [mem_insert, mem_singleton, ← he c hc]
    exact Int.natAbs_eq c
  calc
    _ ≤ ∑ _c ∈ A, B / (j : ℝ) * (200000 * W j) := by
        refine sum_le_sum fun c hc => ?_
        have hx : |(c : ℝ)| = (j : ℝ)*r := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, he c hc, Nat.cast_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hx,
          show (r:ℝ)*B / ((j:ℝ)*r) = B / j by field_simp, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hF c j hj0 (mem_Icc.mp hj).2 (he c hc)) (by positivity)
    _ ≤ (2:ℝ) * (B / (j : ℝ) * (200000 * W j)) := by
        rw [sum_const, nsmul_eq_mul]
        have := hW j
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 400000 * (B * (W j / j)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      have := hW j
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem orbit_step {Z : ℕ} (P : Plan Z a.natAbs H U B D)
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α) :
    let T := ((l*l' : ℕ) : ℝ)*B
    let F := seed T (pairTrig a H l l' α) β₀
    (dot (l*l') F F).re ≤ (∫ w, ‖F w‖^2 ∂μ) +
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D B a.natAbs j U l l' / j := by
  intro T F
  have hB0 : 0 < B := zero_lt_one.trans_le P.high
  have hl0 := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hl0' := Nat.zero_lt_of_lt (mem_Ioc.mp hl').1
  have hT : 0 < T := by unfold T; positivity
  have hm := (pairTrig_continuous a H l l' α).measurable
  have hp := pairTrig_periodic a H l l' α
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hf : ChartTest F := chartTest_seed hT β₀_good hm ⟨K,hK⟩
  rw [dot_eq_tsum _ hf hf]
  unfold F
  rw [plain_tsum _ hT hT (Real.mul_self_sqrt hT.le).symm β₀_good β₀_good hm hm
    ⟨K, fun x => ⟨hK x,hK x⟩⟩ hp hp
    (summable_of_hasFiniteSupport (dot_integral_finite _ hf hf)), Complex.add_re]
  refine add_le_add (le_of_eq ?_) ((Complex.re_le_norm _).trans ?_)
  · simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  · exact signed_pairs (Nat.mul_pos hl0 hl0') hB0.le _ (fun j => loss D B a.natAbs j U l l')
      (fun _ => loss_nn ..) (fun c j hj hj' hc =>
        block_contribution P hj hj' hl hl' hα hα' (by rw [hc,mul_assoc]) hT)



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarRows -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

def pairCost (a : ℤ) (U H : ℕ) (B D : ℝ) (p : ℕ × ℕ) : ℝ :=
  128000 * ((U:ℝ)^2 * B) * (2 * (p.1.gcd p.2:ℝ) * (H:ℝ)^2) +
    10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D B a.natAbs j U p.1 p.2 / j

variable {r : ℕ}

lemma cost_nonneg (hB : 1 ≤ B) (p : ℕ × ℕ) :
    0 ≤ pairCost a U H B D p := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    div_nonneg (loss_nn ..) (by positivity)))

lemma one_pair (ha : a ≠ 0) (hH : H ≤ U) (P : Plan T a.natAbs H U B D)
    (hα' : Gentle H U 9 α)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U) {p : ℕ × ℕ}
    (hp : p ∈ divisors U r) :
    let G := seed (r * B) (pairTrig a H p.1 p.2 α) β₀
    (dot r G G).re ≤ pairCost a U H B D p := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr₀,hrU⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have hb : 0 < B := zero_lt_one.trans_le P.high
  have ht : 0 < (r:ℝ)*B := by positivity
  have hr' : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hrU
  have h := orbit_step P (mem_product.mp hp).1 (mem_product.mp hp).2 hα hα'
  rw [he] at h
  refine h.trans (add_le_add_left ?_ _)
  refine (pair_diagonal ha hp hH hα ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' hb.le) (by positivity))
    (by positivity)

lemma one_row (ha : a ≠ 0) (hH : H ≤ U) (P : Plan T a.natAbs H U B D)
    (hα' : Gentle H U 9 α)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U)
    (hd : (r.divisors.card:ℝ) ≤ D) :
    let F := seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀
    (dot r F F).re ≤ D * ∑ p ∈ divisors U r, pairCost a U H B D p := by
  intro F
  let G := fun p : ℕ × ℕ => seed (r * B) (pairTrig a H p.1 p.2 α) β₀
  have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hb : 0 < B := zero_lt_one.trans_le P.high
  have ht : 0 < (r:ℝ)*B := by positivity
  have hF : ChartTest F :=
    chartTest_seed ht β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  have hG : ∀ p ∈ divisors U r, ChartTest (G p) :=
    fun _ hp => pair_chart a (mem_filter.mp hp).1 α ht
  have hc : ((divisors U r).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_divisors hr)).trans hd
  exact (sum_dot_le r hF hG (row_seed a U H r α _)).trans
    (mul_le_mul hc (sum_le_sum fun p hp => one_pair ha hH P hα' hα hr hp)
      (sum_nonneg (fun p hp => dot_nonneg r (hG p hp)))
      (le_trans (by positivity) hd))



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarBoxes -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Dwork.Tau.Mean.Geom.Collisions

def box (U d : ℕ) :=
  (denoms U).filter (fun p => p.1.gcd p.2=d)

lemma box_mem {p : ℕ × ℕ} (hp : p ∈ box U d) :
    (d ∣ p.1 ∧ d ∣ p.2) ∧ p.1 ∈ Icc 1 U ∧ p.2 ∈ Icc 1 U := by
  obtain ⟨ht,he⟩ := mem_filter.mp hp
  rw [←he]
  obtain ⟨hu,hv⟩ := mem_product.mp ht
  obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
  obtain ⟨hv,hv'⟩ := mem_Ioc.mp hv
  exact ⟨⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩, mem_Icc.mpr ⟨by omega,hu'⟩,
    mem_Icc.mpr ⟨by omega,hv'⟩⟩

lemma box_split {p : ℕ × ℕ} (ha : 0 < A) (hd : 0 < d) (hp : p ∈ box U d) :
    (ways A j p.1 p.2:ℝ) ≤
      (d * (j.gcd A:ℝ) * (d.gcd A:ℝ)) * (((p.1/d).gcd A:ℝ) * ((p.2/d).gcd A:ℝ)) := by
  have he : p.1.gcd p.2 = d := (mem_filter.mp hp).2
  obtain ⟨⟨hx,hy⟩,_⟩ := box_mem hp
  have hc : p.1.lcm p.2 = d * (p.1/d * (p.2/d)) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      _ = p.1*p.2 := by simpa only [he] using Nat.gcd_mul_lcm p.1 p.2
      _ = (d*(p.1/d))*(d*(p.2/d)) := by rw [Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy]
      _ = _ := by ring
  unfold ways
  rw [he,hc]
  norm_cast
  rw [mul_assoc d,mul_assoc d,mul_assoc (j.gcd A)]
  exact Nat.mul_le_mul_left _ ((gcd_split ha _ _).trans (Nat.mul_le_mul_left _
    ((gcd_split ha _ _).trans (Nat.mul_le_mul_left _ (gcd_split ha _ _)))))

lemma box_total (P : Plan T A H U B D) (hd : 0 < d) (j : ℕ) :
    ∑ p ∈ box U d, (ways A j p.1 p.2:ℝ) ≤
      (d * (j.gcd A:ℝ) * (d.gcd A:ℝ)) * (D*((U/d:ℕ):ℝ))^2 := by
  let K : ℝ := d * (j.gcd A:ℝ) * (d.gcd A:ℝ)
  let s := Icc 1 (U/d)
  refine le_trans (b := ∑ z ∈ s ×ˢ s, K * ((z.1.gcd A:ℝ) * (z.2.gcd A:ℝ))) ?_ ?_
  · refine sum_le_sum_of_injOn (fun p : ℕ × ℕ => (p.1/d,p.2/d)) ?_ ?_
      (fun _ hp => box_split P.nonzero hd hp) (fun _ _ _ => by unfold K; positivity)
    · intro p hp q hq he
      obtain ⟨hx,hy⟩ := (box_mem hp).1
      obtain ⟨hx',hy'⟩ := (box_mem hq).1
      exact Prod.ext (shrink_eq hx hx' (Prod.mk.inj he).1) (shrink_eq hy hy' (Prod.mk.inj he).2)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := box_mem hp
      exact mem_product.mpr ⟨shrink_mem hd hx' hx,shrink_mem hd hy' hy⟩
  rw [←mul_sum, sum_product]
  simp only [←mul_sum, ←sum_mul]
  rw [←sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (P.gcd_sum _) 2) (by unfold K; positivity)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarWays -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Dwork.Tau.Mean.Geom.Collisions

lemma box_reform (hd : 0 < d) (j U A : ℕ) (D : ℝ) :
    (d * (j.gcd A:ℝ) * (d.gcd A:ℝ)) * (D*((U/d:ℕ):ℝ))^2 ≤
    ((j.gcd A:ℝ) * (D * U)^2) * ((d.gcd A:ℝ)/d) := by
  have h : (d:ℝ)*((U/d:ℕ):ℝ) ≤ U := by exact_mod_cast Nat.mul_div_le U d
  calc
    _ = ((j.gcd A:ℝ) * (D * ((d:ℝ)*((U/d:ℕ):ℝ)))^2) * ((d.gcd A:ℝ)/d) := by
      have : (d:ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by rw [mul_pow D, mul_pow D]; gcongr

lemma ways_sum (P : Plan T A H U B D) (j : ℕ) :
    ∑ p ∈ denoms U, (ways A j p.1 p.2:ℝ) ≤ D^4 * (U:ℝ)^2 * (j.gcd A:ℝ) := by
  have hf : ∀ p ∈ denoms U, p.1.gcd p.2 ∈ Icc 1 U := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_Ioc.mp (mem_product.mp hp).1
    have hh : 0 < p.1 := by omega
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hh,
      (Nat.le_of_dvd hh (Nat.gcd_dvd_left ..)).trans h'⟩
  rw [←sum_fiberwise_of_maps_to hf]
  refine (sum_le_sum fun d hd => (box_total P (mem_Icc.mp hd).1 j).trans
    (box_reform (mem_Icc.mp hd).1 j U A D)).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (P.gcd_log P.cap) (by positivity)).trans_eq (by ring)

lemma ways_harmonic (P : Plan T A H U B D) (hU : 1 ≤ U) :
    (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, (ways A j p.1 p.2:ℝ) / j)
      ≤ D^6 * (U:ℝ)^2 := by
  have ht : ⌊200000*B⌋₊ ≤ T := (Nat.le_mul_of_pos_right _ hU).trans
    ((Nat.le_add_left _ _).trans P.maxSize)
  rw [sum_comm]
  simp_rw [←sum_div]
  refine (sum_le_sum fun j _ => div_le_div_of_nonneg_right (ways_sum P j)
    (by positivity : (0:ℝ) ≤ j)).trans ?_
  simp_rw [mul_div_assoc,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (P.gcd_log ht) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarSpend -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Dwork.Tau.Mean.Geom.Collisions

lemma spend (P : Plan T A H U B D) (hU : 1 ≤ U) :
    (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D B A j U p.1 p.2 / j)
      ≤ 10^17*D^10 * (U:ℝ)^4 * B^2 := by
  let K := (30000000 * (B*U))^2 * (4*D^2)^2
  have he (p : ℕ × ℕ) (j : ℕ) :
      loss D B A j U p.1 p.2 / j = K * ((ways A j p.1 p.2:ℝ) / j) := by
    unfold loss K
    ring
  simp_rw [he, ←mul_sum]
  refine (mul_le_mul_of_nonneg_left (ways_harmonic P hU) (by unfold K; positivity)).trans ?_
  unfold K
  rw [show (30000000 * (B*U))^2 * (4*D^2)^2 * (D^6 * (U:ℝ)^2) =
    14400000000000000*D^10 * (U:ℝ)^4 * B^2 by ring]
  gcongr
  norm_num


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarFirst -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

private lemma total_cost {Z : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U^2 → (n.divisors.card : ℝ) ≤ D)
    (hB : 1 ≤ B) (hHB : (H:ℝ) ≤ B) (hZ : (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D B a.natAbs j U p.1 p.2 / j)
      ≤ Z * (U:ℝ)^4 * B^2) :
    (∑ p ∈ denoms U, pairCost a U H B D p) ≤
      (256000*D + 10^9*Z) * B * (U:ℝ)^4 * B^2 := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (sum_gcd hD hdiv)
        (by positivity)) (pow_le_pow_left₀ (by positivity) hHB 2) (by positivity) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hZ (by positivity))) ?_
  exact le_of_eq (by ring)


lemma first (ha : a ≠ 0) (hH : 1 ≤ H) (P : Plan T a.natAbs H U B D)
    (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hα' : Gentle H U 9 α) :
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ 10^38 * D^11 * B * (U:ℝ)^4 * B^2 := by
  have hD := P.one
  have hB := P.high
  have hHU := P.length
  have hdiv := P.price.mono P.cap
  have hr' := spend P (hH.trans hHU)
  have hn := zero_le_one.trans hD
  have hd (r : ℕ) (hr : r ∈ rows U) : (r.divisors.card:ℝ) ≤ D :=
    (mem_Icc.mp (mem_filter.mp hr).1).elim (hdiv r)
  refine (sum_le_sum fun r h => one_row ha hHU P hα' hα h (hd r h)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    ((sum_divisors U _ (cost_nonneg hB)).trans (total_cost hn hdiv hB P.time hr')) hn).trans ?_
  have h₂ : D ≤ D^10 := le_self_pow₀ hD (by decide)
  rw [←mul_assoc D,←mul_assoc D,←mul_assoc D]
  have hb := zero_le_one.trans hB
  gcongr ?_ * B * (U:ℝ)^4 * B^2
  linarith only [mul_le_mul_of_nonneg_left h₂ hn, sq_nonneg D]



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarPrice -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
lemma top_size (hX : 3 ≤ X) (hUX : U ≤ X) (hA : A ≤ X) (hb : 0 ≤ B)
    (hBX : B ≤ (X:ℝ)) :
    64*A + ⌊200000*B⌋₊*U ≤ X^14 := by
  have h : 64+200000 ≤ X^12 := (show 64+200000 ≤ 3^12 by decide).trans
    (Nat.pow_le_pow_left hX _)
  have hf : ⌊200000*B⌋₊ ≤ 200000*X := by
    have hi := (Nat.floor_le (show 0 ≤ 200000*B by positivity)).trans
      (mul_le_mul_of_nonneg_left hBX (by norm_num : (0:ℝ) ≤ 200000))
    exact_mod_cast hi
  rw [show X^14 = X^12*X*X by ring]
  refine le_trans ?_ (Nat.mul_le_mul_right X (Nat.mul_le_mul_right X h))
  rw [add_mul,add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ hA).trans (Nat.le_mul_of_pos_right _ (by omega)))
    (Nat.mul_le_mul hf hUX)

lemma top_price (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℕ}, 3 ≤ X →
      let D := C*(X:ℝ)^(ε/11)
      1 ≤ D ∧ Price D (X^14) ∧ 1+log (2*((X^14:ℕ):ℝ)^2+1) ≤ D := by
  let η := ε/319
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  have hm : 0 < M := by linarith
  refine ⟨M+1+1/η,by linarith [show 0 < 1/η by positivity],?_⟩
  intro X hX D
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have he : 2*(X^14)^2 + 1 ≤ X^29 := by
    have hh := Nat.mul_le_mul_right ((X^14)^2) hX
    have hx' : 1 ≤ (X^14)^2 := one_le_pow₀ (one_le_pow₀ (show 1 ≤ X by omega))
    rw [show X^29=X*(X^14)^2 by ring]
    omega
  have hq : (X^14)^2 ≤ X^29 := by omega
  have ht (n : ℕ) (hn : n ≤ X^29) : (n:ℝ)^η ≤ (X:ℝ)^(ε/11) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn : (n:ℝ) ≤ (X:ℝ)^29)
      hη.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul (by positivity)]
    congr 1
    unfold η
    push_cast
    ring
  have hh : 1 ≤ (X:ℝ)^(ε/11) := Real.one_le_rpow hx (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith [show 0 < 1/η by positivity]) hh,?_,?_⟩
  · intro n hn hn'
    exact (hτ n hn).trans (mul_le_mul (by linarith [show 0 < 1/η by positivity])
      (ht n (hn'.trans hq)) (by positivity) (by positivity))
  · have hl := ht _ he
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow] at hl ⊢
    refine (add_le_add hh ((Real.log_le_rpow_div (by positivity) hη).trans
      (div_le_div_of_nonneg_right hl hη.le))).trans ?_
    unfold D
    rw [add_mul,add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarResult -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

/-- Smooth first-cusp energy at adjustable height, uniform in the additive shift. -/
theorem first_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H ≤ U → 1 ≤ B → (H:ℝ) ≤ B → B ≤ (X:ℝ) →
    (H:ℝ)*a.natAbs ≤ B*U → a.natAbs ≤ X →
    a ≠ 0 → ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 9 α →
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ C * (X : ℝ)^ε * B * (U : ℝ)^4 * B^2 := by
  obtain ⟨M,hM,hm⟩ := top_price ε hε
  refine ⟨10^38 * M^11, by positivity, ?_⟩
  intro X U H B a hX hUX hH hHU hB hBH hBX hTilt haX ha α hα hα'
  obtain ⟨hD,htop,hl⟩ := hm hX
  have ht : U ≤ X^14 := hUX.trans (Nat.le_self_pow (by decide) X)
  have hp : Plan (X^14) a.natAbs H U B (M*(X:ℝ)^(ε/11)) :=
    ⟨hD,htop,hl,hB,hBH,hHU,hTilt,top_size hX hUX haX (zero_le_one.trans hB) hBX,
      Int.natAbs_pos.mpr ha,ht⟩
  refine (first ha hH hp hα hα').trans_eq ?_
  have he : ((X:ℝ)^(ε/11))^11 = (X:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [mul_pow M,he]
  ring



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarCombo -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

theorem block_smooth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → (H:ℝ) ≤ B → B ≤ (Q:ℝ) → (H:ℝ)*a.natAbs ≤ B*U → a ≠ 0 → a.natAbs ≤ X →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*Q →
      B^2*(U:ℝ)^2 ≤ z^2*Q*V →
      B^2 * reach Q U V B ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 9 α →
        blockIntegral a Q V H U B α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := first_energy ε hε
  obtain ⟨D,hD,hg⟩ := second_cost ε hε
  obtain ⟨E,hE,he⟩ := mean_energy ε hε
  refine ⟨2*E + Real.sqrt (2*C*D), by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hBH hBQ hTilt ha haX hz hz' hz₁ hz₂ hz₄ hz₃ α hα hα'
  have hB : 1 ≤ B := (show 1 ≤ (H:ℝ) by exact_mod_cast hH).trans hBH
  have hHU' : H ≤ U := hHU
  have hU := hH.trans hHU'
  have hUQ : U ≤ Q := by omega
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q:ℝ) := by positivity
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hU₂ : 256 ≤ U^2 := hQU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)
  let M := (Q:ℝ)/(4*V)
  have hM : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV, Nat.cast_nonneg (α := ℝ) V]
  let P := fun r => scaledCross r Q B (fullTrig a U H α r) (gc M)
  let R := fun r => scaledCross r Q B (fullTrig a U H α r) (fc M)
  have h₁ := hf hX (hUQ.trans hQX) hH hHU hB hBH (hBQ.trans (Nat.cast_le.mpr hQX)) hTilt haX ha α hα hα'
  have h₂ := hg hV hQV hQU hUV hB hBQ
  have h₃ := he hX hQX hV hQV hH hHU' hUV hB hBQ ha haX α hα
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQX : (Q:ℝ) ≤ X) hε.le
  obtain ⟨hpos,hcross⟩ := pair_sq hQ' hB' hM hU₂ (insert 0 (ns a U H)) (cSum a U H α)
  have hc : (∑ r ∈ rows U, ‖R r‖) ≤
      Real.sqrt (2*C*D)*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 := by
    have hP : 0 ≤ B^2 := by positivity
    have hW : 0 ≤ reach Q U V B := le_max_of_le_left (by positivity)
    exact cross_cost (A:=(X:ℝ)^ε) hC hD (by positivity) hB' hQ'.le (by positivity)
      hz hP hz₄ hz₂ (h₁.trans_eq (by ring)) (h₂.trans (by gcongr)) hpos hcross
  have hd : (∑ r ∈ rows U, ‖P r - R r‖) ≤
      2*E*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 :=
    h₃.trans (pole_cost hE (by positivity) hQ'.le (by positivity)
      (by positivity) hz hz' hz₁ hz₃)
  calc
    _ ≤ ∑ r ∈ rows U, (P r).re := mixed_lower a hV hQV hU hB hBQ α
    _ ≤ ∑ r ∈ rows U, (‖P r - R r‖ + ‖R r‖) := by
      refine sum_le_sum fun r _ => (Complex.re_le_norm _).trans ?_
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact (add_le_add hd hc).trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarFree -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Shift

theorem free_smooth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → a ≠ 0 → a.natAbs ≤ X → (H:ℝ) ≤ B → B ≤ (Q:ℝ) →
      2*(a.natAbs:ℝ)*H ≤ B*U →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*Q →
      B^2*(U:ℝ)^2 ≤ z^2*Q*V →
      B^2 * reach Q U V B ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 1 α →
        energy a Q V H U α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := block_smooth ε hε
  refine ⟨400*C, by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU ha haX hBH hBQ hsl hz hz' hz₁ hz₂ hz₄ hz₃ α hα hα'
  have ht : (H:ℝ)*a.natAbs ≤ B*U := by
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
      (by positivity)) hsl
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hBH
  have hb := @hc X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hBH hBQ ht
    ha haX hz hz' hz₁ hz₂ hz₄ hz₃
  exact (@Shift.remove_phase a Q V H U B hB hsl (C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2) hb α hα hα').trans_eq (by ring)


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarSmall -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma smaller {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (hUV : 256*V ≤ Q) (hsl : U ≤ 2*A)
    (hq : Q*G ≤ 2*X^(0.6248:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hA : A ≤ X^(0.0627:ℝ)) :
    let z := X^(-(0.00005:ℝ))
    2*A ≤ Q ∧ (2*A)^2*U^2 ≤ z^2*Q*V ∧
      (2*A)^2 * reach Q U V (2*A) ≤ z^2*Q*V := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have q := log_le_log (by positivity) hq
  have h := log_le_log (by positivity) hh
  have a := log_le_log (by positivity) hA
  have u := log_le_log (by positivity) hsl
  have v := log_le_log (by positivity) ((le_mul_of_one_le_left hV.le
    (by norm_num : (1:ℝ) ≤ 256)).trans hUV)
  simp (disch := positivity) only [log_mul, log_rpow] at q h a u
  have w : 0.3124*log X ≤ log V := by linarith only [q,h,a,u,t,x,m]
  refine ⟨?_,?_,?_⟩
  case refine_3 =>
    unfold reach
    rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
    apply max_le
    all_goals
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch := positivity) only [log_mul,log_div,log_pow,log_sqrt,log_rpow,Nat.cast_ofNat]
    · linarith only [x,m,a,w]
    · linarith only [x,h,m,q,g,a,t]
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_pow,log_rpow,Nat.cast_ofNat]
    linarith only [x,m,a,w,u,v]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarBasic -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem basic_range {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.6248:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hs : A*(Q*V*G) ≤ 4*X^(0.9998:ℝ))
    (hv : U*V^2*G ≤ 8*X^(0.9998:ℝ))
    (hA : A ≤ X^(0.000001:ℝ))
    (hc : Q^3*U^3*V*G^3 ≤ 128*X^(2.9989:ℝ))
    (hd : Q*U^4*V*G^2 ≤ 64*X^(1.9998:ℝ)) :
    let z := X^(-(0.00005:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ 256 ≤ U ∧ H ≤ U ∧ 2*A ≤ U ∧
      z ≤ 1 ∧ H^2 ≤ z^2*Q ∧ A^8*H^2*U^2 ≤ z^2*Q*V ∧
      A^8*H^2 * reach Q U V H ≤ z^2*Q*V ∧ H ≤ z*U := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have p := log_nonneg ha
  have uv := log_le_log hU huv
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have n : log 4 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 256)).trans hx
  have i : log 8 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 256)).trans hx
  have j : log 128 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 128) (by norm_num : (128:ℝ) ≤ 256)).trans hx
  have k : log 64 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 64) (by norm_num : (64:ℝ) ≤ 256)).trans hx
  have q := log_le_log (by positivity) hq
  have h := log_le_log (by positivity) hh
  have s := log_le_log (by positivity) hs
  have v := log_le_log (by positivity) hv
  have c := log_le_log (by positivity) hc
  have d := log_le_log (by positivity) hd
  have a := log_le_log (by positivity) hA
  rw [log_rpow (by positivity)] at a
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, Nat.cast_ofNat] at q h s v c d
  have b : log H - log U ≤ -(0.00019:ℝ) * log X := by
    linarith only [x,m,h,s,n,p]
  have u : 0 ≤ log U := by linarith only [x,t,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_9 =>
    unfold reach
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ A^8*H^2)]
    apply max_le
    all_goals
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch := positivity) only [log_mul,log_div,log_pow,log_sqrt,log_rpow,Nat.cast_ofNat]
    · linarith only [x,h,m,c,j,a]
    · linarith only [x,h,m,q,g,a]
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [log_mul, log_pow, log_rpow, log_one, Nat.cast_ofNat]
  · linarith only [x,q,g,m]
  · linarith only [x,t,v,i,h,m,hx]
  · linarith only [x,t,b,hx]
  · linarith only [x,b]
  · linarith only [x,t,b,m,a]
  · linarith only [x]
  · linarith only [x,h,m,s,n,v,i,p,g,uv]
  · linarith only [x,h,m,d,k,a]
  · linarith only [x,b]


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarRange -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem smooth_range {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.6248:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hs : Q*V*G ≤ 4*X^(0.9998:ℝ))
    (hv : U*V^2*G ≤ 8*X^(0.9998:ℝ))
    (hA : A ≤ X^(0.0627:ℝ))
    (hc : Q^3*U^3*V*G^3 ≤ 128*X^(2.9989:ℝ))
    (hd : Q*U^4*V*G^2 ≤ 64*X^(1.9998:ℝ)) :
    let z := X^(-(0.00005:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ 256 ≤ U ∧ H ≤ U ∧ z ≤ 1 ∧ H^2 ≤ z^2*Q ∧ H ≤ z*U ∧
      ∃ B, H ≤ B ∧ B ≤ Q ∧ 2*A*H ≤ B*U ∧ B^2*U^2 ≤ z^2*Q*V ∧
      B^2 * reach Q U V B ≤ z^2*Q*V := by
  have ha' : (1:ℝ) ≤ X^(0.000001:ℝ) := Real.one_le_rpow hX (by norm_num)
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,h₈,h₉⟩ :=
    basic_range hX hx hQ hV hH hU hG le_rfl huv hq hh
      (by rw [one_mul]; exact hs) hv ha' hc hd
  simp only [one_pow,one_mul] at h₇ h₈
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₉,?_⟩
  rcases le_total (2*A) U with h|h
  · have hvq : V ≤ Q := (le_mul_of_one_le_left hV.le (by norm_num : (1:ℝ) ≤ 256)).trans h₂
    exact ⟨H,le_rfl,h₄.trans (huv.trans hvq),by rw [mul_comm H]; gcongr,h₇,h₈⟩
  · obtain ⟨hb,hw,hz⟩ := smaller hX hx hQ hV hH hU hG ha h₂ h hq hh hA
    exact ⟨2*A,h₄.trans h,hb,mul_le_mul_of_nonneg_left h₄ (by positivity),hw,hz⟩


end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarEnergy -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

theorem saving_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ {Q V H U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ H → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) →
      (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g →
      a ≠ 0 → a.natAbs ≤ X →
      (Q:ℝ)*V*g ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (a.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 1 α →
      Dwork.Tau.Mean.energy a Q V H U α ≤
        C * (X:ℝ)^(-(0.00004:ℝ)) * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := free_smooth 0.00001 (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop
    (1000000*log 256))] with X hX hx'
  intro Q V H U g a hQ hV hH hU hg hUV hq hh ha haX hs hv hA hc₁ hc₂ α hα hα'
  have hx : log 256 ≤ 0.000001 * log (X:ℝ) := by
    change 1000000 * log 256 ≤ log (X:ℝ) at hx'
    linarith
  have x₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have x₀ := zero_lt_one.trans_le x₁
  have a₀ := Int.natAbs_pos.mpr ha
  obtain ⟨hqX,hQV,hQU,hhU,hz,hz₁,hz₃,B,hBH,hBQ,hTilt,hz₂,hz₄⟩ :=
    smooth_range x₁ hx (by positivity) (by positivity) (by exact_mod_cast hH)
      (by positivity) (by exact_mod_cast hg) (by exact_mod_cast a₀) (by exact_mod_cast hUV)
      hq hh hs hv hA hc₁ hc₂
  refine (hc hX (by exact_mod_cast hqX) hV (by exact_mod_cast hQV)
    hH (by exact_mod_cast hhU) hUV (by exact_mod_cast hQU) ha haX
    hBH hBQ hTilt (by positivity) hz hz₁ hz₂ hz₄ hz₃ α hα hα').trans_eq ?_
  rw [mul_assoc C, ← Real.rpow_add x₀, show (0.00001:ℝ) + -0.00005 = -0.00004 by norm_num]



end
end Linnik2.Skew.Prefix.Cedar

end

/- CedarLines -/
section
namespace Linnik2.Skew.Prefix.Cedar
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b W A T : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Lines
open GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
-- Based on BlueLinnikSubpowerTripleVariance/ShiftedForms.
theorem line_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) →
      a ≠ 0 → a.natAbs ≤ X →
      (Q:ℝ)*V*g ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (a.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      SmoothLines a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.00002:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := saving_smooth
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq ha ha' hs hv hA hcc hdd
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_from_energy (by positivity) ?_
  intro f hf hm
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.00002:ℝ))), ← Real.rpow_add hx,
      show -(0.00002:ℝ) + -0.00002 = -0.00004 by norm_num]
    exact h hQ hV hh hU hg hUV hq hsize ha ha' hs hv hA hcc hdd f hf hm
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity



end
end Linnik2.Skew.Prefix.Cedar

end
