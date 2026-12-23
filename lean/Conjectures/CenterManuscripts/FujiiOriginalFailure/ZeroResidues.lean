import Conjectures.CenterManuscripts.FujiiOriginalFailure.GammaBranch
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter Set
open scoped Topology
namespace Fujii

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro he
  have hu : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).2 (by decide)
  have h₃ : chi4 (3 : ZMod 4) = 1 := he ▸ MulChar.one_apply hu
  change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = 1 at h₃
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 from ZMod.χ₄_nat_three_mod_four (n := 3) rfl] at h₃
  norm_num at h₃

theorem analyticAt_beta (ρ : ℂ) : AnalyticAt ℂ chi4.LFunction ρ :=
  (DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt ρ

theorem beta_order_finite (ρ : ℂ) : analyticOrderAt chi4.LFunction ρ ≠ ⊤ := by
  intro ht
  have hz : chi4.LFunction =ᶠ[𝓝 ρ] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp ht
  have ha : AnalyticOnNhd ℂ chi4.LFunction univ := fun z _ => analyticAt_beta z
  have he := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz
  exact (DirichletCharacter.LFunction_apply_one_ne_zero chi4_ne_one) (congrFun he 1)


abbrev StripZero := {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ chi4.LFunction ρ = 0}

def zeroMultiplicity (ρ : StripZero) : ℕ := analyticOrderNatAt chi4.LFunction ρ.1

theorem zeroMultiplicity_pos (ρ : StripZero) : 0 < zeroMultiplicity ρ := by
  apply Nat.pos_of_ne_zero
  intro h
  have hh : analyticOrderAt chi4.LFunction ρ.1 = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (beta_order_finite _)]
    change (zeroMultiplicity ρ : ℕ∞) = 0
    simp [h]
  exact (analyticOrderAt_eq_zero.mp hh).elim (fun hn => hn (analyticAt_beta _)) (fun hn => hn ρ.property.2.2)

theorem re_stripZero (hRH : RH4) (ρ : StripZero) : ρ.val.re = 1/2 :=
  hRH ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2


theorem logDeriv_beta_principalPart (ρ : StripZero) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ.1 ∧
      ∀ᶠ z in 𝓝[≠] ρ.1, logDeriv chi4.LFunction z = zeroMultiplicity ρ / (z - ρ.1) + h z := by
  obtain ⟨g, hg, hg₀, hfg⟩ := (analyticAt_beta _).analyticOrderAt_ne_top.mp (beta_order_finite ρ.1)
  have he : chi4.LFunction =ᶠ[𝓝 ρ.1] fun z => (z-ρ.1)^zeroMultiplicity ρ * g z := hfg
  refine ⟨logDeriv g, hg.deriv.div hg hg₀, ?_⟩
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    (hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hgz hgn hne
  have hn : z ≠ ρ.1 := hne
  have hD : DifferentiableAt ℂ (fun w : ℂ => w-ρ.1) z := by fun_prop
  rw [hz, logDeriv_fun_mul (f := fun w : ℂ => (w-ρ.1)^zeroMultiplicity ρ) (g := g) z (pow_ne_zero _ (sub_ne_zero.mpr hn)) hgn (hD.pow _) hgz.differentiableAt,
    logDeriv_fun_pow hD, logDeriv_apply]
  have hsub : deriv (fun w : ℂ => w-ρ.1) z = 1 := by
    simpa using ((hasDerivAt_id z).sub_const ρ.1).deriv
  rw [hsub, mul_one_div]


theorem tendsto_mul_logDeriv_beta (ρ : StripZero) :
    Tendsto (fun z => (z-ρ.1)*logDeriv chi4.LFunction z) (𝓝[≠] ρ.1) (𝓝 (zeroMultiplicity ρ : ℂ)) := by
  obtain ⟨h, hh, hpart⟩ := logDeriv_beta_principalPart ρ
  have hcont : ContinuousAt (fun z : ℂ => (zeroMultiplicity ρ : ℂ) + (z-ρ.1)*h z) ρ.1 :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hh.continuousAt)
  have ht : Tendsto (fun z : ℂ => (zeroMultiplicity ρ : ℂ) + (z-ρ.1)*h z)
      (𝓝[≠] ρ.1) (𝓝 (zeroMultiplicity ρ : ℂ)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [hpart,self_mem_nhdsWithin] with z hz hne
  have hn : z ≠ ρ.1 := hne
  rw [hz, mul_add]
  field_simp [sub_ne_zero.mpr hn]



theorem shifted_mellin_pole_coefficient (ρ : StripZero) {a : ℝ} (ha : 0 < a)
    (r u y : ℝ) (hu : u < ρ.1.re) :
    Tendsto (fun s : ℂ => (s - (ρ.1-u)) *
      (-logDeriv chi4.LFunction (s+u) * mellinSymbol a r s * Complex.exp (s*y)))
      (𝓝[≠] (ρ.1-u)) (𝓝 (-(zeroMultiplicity ρ : ℂ) * mellinSymbol a r (ρ.1-u) * Complex.exp ((ρ.1-u)*y))) := by
  have hshift : Tendsto (fun s : ℂ => s+u) (𝓝[≠] (ρ.1-u)) (𝓝[≠] ρ.1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : ContinuousAt (fun s : ℂ => s+(u:ℂ)) (ρ.1-u) := by fun_prop
      simpa only [sub_add_cancel] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (ρ.1-u) ≤ 𝓝 (ρ.1-u))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun he => hs (eq_sub_of_add_eq he)
  have hpos : ρ.1-(u:ℂ) ∈ rightHalfPlane := by change 0 < ρ.1.re - u; linarith
  have hM := ((analyticOnNhd_mellinSymbol ha r) _ hpos).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (ρ.1-u) ≤ 𝓝 (ρ.1-u))
  have hexp : ContinuousAt (fun s : ℂ => Complex.exp (s*(y:ℂ))) (ρ.1-u) := by fun_prop
  have h := ((((tendsto_mul_logDeriv_beta ρ).comp hshift).neg).mul hM).mul (hexp.tendsto.mono_left nhdsWithin_le_nhds)
  apply h.congr (fun s => ?_)
  dsimp [Function.comp]
  ring

end Fujii
