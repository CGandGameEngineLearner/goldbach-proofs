import Conjectures.Erdos.P388.Part053
import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part071
import Conjectures.Erdos.P388.Part086
import Conjectures.Erdos.P388.Part087
import Conjectures.Erdos.P388.Part089
import Conjectures.Erdos.P388.Part090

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

-- Runs.ProjBud
section FileProjBud
section
noncomputable section

namespace Consecutive.IntegerProbe.Parameters

open Real

variable {Γ g c b ρ M E H ζ X : ℝ} {T J : ℕ}

theorem helper_price (a : Parameters Γ g c b ρ M E H ζ T J) (hg : g ≤ 1)
    (hX : 0 ≤ X) :
    helperPrice a.prices (exp (-390 * X) * M) ≤ exp (-140 * X) * (T * H) := by
  let d := g + (1+c) + (c+(c+2))
  have hp : d * M ≤ H :=
    (mul_le_mul_of_nonneg_right (show d ≤ 3*c+4 from by unfold d; linarith)
      a.main_pos.le).trans a.observer
  have hh : 0 ≤ H :=
    (mul_nonneg (show 0 ≤ 3*c+4 by linarith only [a.plan.cost_nn]) a.main_pos.le).trans a.observer
  calc
    _ = exp (-390 * X) * (T * (d * M)) := by
      change d * T * (exp (-390 * X) * M) = _
      ring
    _ ≤ exp (-390 * X) * (T * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hX]))
      (mul_nonneg (Nat.cast_nonneg _) hh)

end Consecutive.IntegerProbe.Parameters

namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial NumberField
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Consecutive.IntegerProbe Consecutive.Decode Consecutive.IntegerProxy
open Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout

variable {U γ M ω E ρ H ζ : ℝ} {x k y l T J : ℕ} {P : Elim.Plan U γ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Frame

variable (h : Frame P x k y l M ω E) (F : P.Labels x k y l M ω z)
include h F

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem probe_bud (K : Type) [Field K] {S : Finset ℕ}
    {R : Tuning (Col (P.Digits x k y l M ω))} (band : R.Band H S)
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hζ : R.σ.zeta ≤ ζ)
    (hf : ‖P.f x k y l M ω‖ ≤ exp (exp (-390 * R.X) * M))
    (hy : ∀ p ∈ S, ∀ t j, |((P.table k l).lift (p^R.s) (z t) j : ℝ)| + 1 ≤
      exp (P.axisWeights x k y l M ω j * (exp (-390 * R.X) * M))) :
    let m := 2 * P.widths k l false + 1
    let n := 2 * P.widths k l true + 1
    let p := Label.highPair (P.Digits x k y l M ω)
    let Q := band.params (Rectangle (P.widths k l))
    let I := sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T
    let r := points (P.table k l) z S R.s
    Entries T (Price.Grid.tags (P := Q) K p m n (J/2) J r)
      (Price.Grid.rows (P := Q) K J T I (P.f x k y l M ω) r)
      a.prices.first (Prices.divisor |P.shared x k y l| T J (J/2)) := by
  intro m n p Q I r
  have hw : ∀ i, 0 ≤ P.axisWeights x k y l M ω i := fun i => (h.weights_pos i).le
  have hc := a.tag_budget hw h.axes_cost
  rw [spanCost, boxes_card, boxes_card] at hc
  have hH : 0 ≤ H :=
    (mul_nonneg (show 0 ≤ 3*P.multiplierCap+4 by linarith only [a.plan.cost_nn])
      a.main_pos.le).trans a.observer
  have hf' : ‖P.f x k y l M ω‖ ≤ exp M :=
    hf.trans (exp_le_exp.mpr (mul_le_of_le_one_left a.main_pos.le
      (exp_le_one_iff.mpr (by linarith only [R.X_pos]))))
  have hgrid := Rank.Moving.on_grid (P := Q) K (J/2) J T I r
    (Price.Grid.axes p m n (J/2) ℤ) (P.f x k y l M ω)
  refine OnGrid.grid_entries (A := m) (Bx := n) (u := p.i) (v := p.j)
    (D := a.prices) hgrid rfl hζ hH a.order_large (by omega)
    hw (h.probe_input F a hf') a.err_main hc
    (mul_nonneg (exp_pos _).le a.main_pos.le) ?_ hf (a.helper_price P.small R.X_pos.le)
  rintro ⟨(_|q),hq⟩
  · exact (hq rfl).elim
  exact hy _ q.property

end Frame

end Consecutive.Elim.Plan
end
end
end FileProjBud

-- Runs.ProjFee
section FileProjFee
section
noncomputable section

namespace Consecutive

open Real

theorem Label.basisCost_mono {Z Z' : Type} (h : Nat.card Z ≤ Nat.card Z')
    (c ρ δ : ℝ) (b : ℕ) :
    basisCost Z c ρ δ b ≤ basisCost Z' c ρ δ b := by
  unfold basisCost Decode.toll
  by_cases ha : radix c ρ δ = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hp : 0 < 2 * radix c ρ δ := by positivity
  have hn : 0 < Nat.card Bool := Nat.card_pos
  have hfac := Nat.factorial_pos (Nat.card Z)
  exact log_le_log (by positivity) (Nat.cast_le.mpr
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp h))
      (Nat.factorial_le h)))

theorem Price.Numeric.channelFloor_mono {f g : ℝ} (h : f ≤ g) (S c : ℝ) :
    channelFloor S c f ≤ channelFloor S c g := by
  unfold channelFloor Label.fee Label.charge
  exact Nat.ceil_mono (max_le_max le_rfl (max_le_max
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h dist_nonneg))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h dist_nonneg))))

namespace Elim.Plan

open Label Price

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

theorem Frame.others_card (h : Frame P x k y l M ω E) :
    Nat.card (Others (P.Digits x k y l M ω)) ≤ Nat.card (Others (P.maxDigits ω)) := by
  have hc : Fintype.card (Bool ⊕ Others (P.Digits x k y l M ω)) ≤
      Fintype.card (Bool ⊕ Others (P.maxDigits ω)) := h.card_le
  rw [Fintype.card_sum, Fintype.card_sum, Nat.add_le_add_iff_left] at hc
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem Frame.channel_fee (h : Frame P x k y l M ω E) (S ρ : ℝ) :
    let c := P.multiplierCap
    let δ := floorWeight P ω
    Numeric.channelFloor S (log 1296)
      (basisCost (Others (P.Digits x k y l M ω)) c ρ δ (radix c ρ δ)) ≤
    Numeric.channelFloor S (log 1296)
      (basisCost (Others (P.maxDigits ω)) c ρ δ (radix c ρ δ)) :=
  Numeric.channelFloor_mono (basisCost_mono h.others_card ..) _ _

end Elim.Plan
end Consecutive
end
end
end FileProjFee

-- Runs.TransportProbe
section FileTransportProbe
section
noncomputable section

namespace Consecutive.Elim.Plan

open Filter Real IntegerProbe

variable {U γ ρ ζ ω M E a : ℝ} {x k y l T J : ℕ} (P : Plan U γ)

theorem multiplierCap_pos : 0 < P.multiplierCap := by
  have := P.G_nonneg
  have := P.R_nonneg
  have := P.degree
  have := P.U_pos
  unfold multiplierCap Final.movingCap Final.cap
  positivity

def probeRadius : ℝ :=
  min (1/4) (min (P.g / (3*(P.multiplierCap+1))) (P.g / (2*(6*U+1))))

def probeTilt : ℝ := min (1/5) (P.g / (4*(P.multiplierCap+1)))

def observerRate : ℝ := 3*P.multiplierCap + 4

lemma probeRadius_pos : 0 < P.probeRadius := by
  have := P.U_pos
  have := P.saving
  have := P.multiplierCap_pos
  unfold probeRadius
  positivity

lemma probeTilt_pos : 0 < P.probeTilt := by
  have := P.saving
  have := P.multiplierCap_pos
  unfold probeTilt
  positivity

lemma probeTilt_le : P.probeTilt ≤ 1 :=
  (min_le_left ..).trans (by norm_num)

lemma observerRate_one : 1 ≤ P.observerRate := by
  unfold observerRate
  linarith only [P.multiplierCap_pos]

lemma observerRate_pos : 0 < P.observerRate := zero_lt_one.trans_le P.observerRate_one

namespace Frame

variable {P} (h : Frame P x k y l M ω E)
include h

theorem probe_price : P.price x k y l M ≤ P.multiplierCap :=
  (le_add_of_nonneg_right P.saving.le).trans (h.admissible.gamma_le_cap P.C₀)

theorem probe_plan (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) :
    Decode.Plan (P.price x k y l M) P.g P.multiplierCap (6*U) ρ := by
  have hc := P.multiplierCap_pos
  have hu := P.U_pos
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  refine ⟨hc.le, by positivity, P.saving, P.small, sub_nonneg.mpr h.Γ_lower, hr, h₁, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂, hr]
  · rw [le_div_iff₀ (by positivity)] at h₃
    linarith only [h₃]

theorem probe_parameters (ha : P.observerRate ≤ a)
    (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) (hz : 0 < ζ) (hz' : ζ ≤ P.g / a)
    (he : E ≤ P.probeTilt*M) (ht : 8 ≤ ρ*T) (hj : J = ⌊ρ*T⌋₊) :
    Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E (a*M) ζ T J := by
  have hc := P.multiplierCap_pos
  have hm := h.mass
  have he' := h.tilt
  refine ⟨h.probe_plan hr hr', h.probe_price, hm, he', ?_, ?_,
    mul_le_mul_of_nonneg_right ha hm.le, hz, ?_, ht, hj⟩
  · have h₁ := he.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hm.le)
    linarith only [h₁]
  · have h₂ := he.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hm.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂, he']
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (P.observerRate_pos.trans_le ha)).mp hz') hm.le

theorem eventual_probe (ha : P.observerRate ≤ a)
    (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) (hz : 0 < ζ) (hz' : ζ ≤ P.g / a)
    (he : E ≤ P.probeTilt*M) :
    ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E (a*M) ζ T ⌊ρ*T⌋₊ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hr).eventually
    (eventually_ge_atTop 8)] with T ht using h.probe_parameters ha hr hr' hz hz' he ht rfl

end Frame
end Consecutive.Elim.Plan
end
end
end FileTransportProbe

-- Runs.TransportMovingSchedule
section FileTransportMovingSchedule
section
noncomputable section

namespace Consecutive.Elim.Plan

open Filter Real IntegerProbe HighLabels IntegerProxy.PrimeTransport

variable {U γ : ℝ} (P : Plan U γ)

def channelCost (ω ρ : ℝ) : ℝ :=
  Label.basisCost (Label.Others (P.maxDigits ω)) P.multiplierCap ρ (Label.floorWeight P ω)
    (Label.radix P.multiplierCap ρ (Label.floorWeight P ω))

structure Schedule (P : Plan U γ) where
  a : ℝ
  ρ : ℝ
  ζ : ℝ
  ω : ℝ
  R : Tuning (Col (P.maxDigits ω))
  observer : P.observerRate ≤ a
  aperture : 0 < ρ
  small : ρ ≤ P.probeRadius
  positive : 0 < ζ
  cap : ζ ≤ P.g / a
  width : 0 < ω
  precision : ω ≤ P.precision
  digits : ω ≤ R.K⁻¹
  depth : R.s = P.m + 1
  degree : P.multiplierCap + 3 ≤ R.σ.Cstar
  radius : R.σ.rho ≤ ρ/2
  saving : R.σ.zeta ≤ ζ
  fee : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n

theorem schedule_exists : Nonempty P.Schedule := by
  have hζ := div_pos P.saving P.observerRate_pos
  obtain ⟨S,hS⟩ := (Tuning.hierarchy (C := P.multiplierCap + 3)
    (P.m+1) (P.slots.trans (Nat.le_succ _)) (half_pos P.probeRadius_pos) hζ).exists
  obtain ⟨K,hK,hK'⟩ := (hS.and (eventually_gt_atTop 0)).exists
  let ω := min P.precision K⁻¹
  have hω : 0 < ω := lt_min P.precision_pos (inv_pos.mpr hK')
  let n := Price.Numeric.channelFloor S (log 1296) (P.channelCost ω P.probeRadius)
  obtain ⟨R,hs,hS',he,hn,hc,hr,hz⟩ := hK (Col (P.maxDigits ω)) n
  exact ⟨⟨P.observerRate, P.probeRadius, _, ω, R, le_rfl, P.probeRadius_pos, le_rfl,
    hζ, le_rfl, hω, min_le_left .., by rw [he]; exact min_le_right .., hs, hc, hr, hz,
    by rw [hS']; exact hn⟩⟩

namespace Schedule

variable {P} (s : P.Schedule)

theorem one : 1 ≤ s.a := P.observerRate_one.trans s.observer

theorem eventual_parameters {x k y l : ℕ} {M E : ℝ}
    (h : Frame P x k y l M s.ω E) (he : E ≤ P.probeTilt * M) :
    ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) s.ρ M E (s.a*M) s.ζ T ⌊s.ρ*T⌋₊ :=
  h.eventual_probe s.observer s.aperture s.small s.positive s.cap he

end Schedule

end Consecutive.Elim.Plan
end
end
end FileTransportMovingSchedule
