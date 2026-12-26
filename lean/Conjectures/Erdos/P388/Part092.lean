import Conjectures.Erdos.P388.Part014
import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part071
import Conjectures.Erdos.P388.Part086
import Conjectures.Erdos.P388.Part090
import Conjectures.Erdos.P388.Part091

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

-- Runs.PricePrepared
section FilePricePrepared
section
noncomputable section

namespace Consecutive.Elim.Plan

open IntegerProbe IntegerProxy.PrimeTransport HighLabels Filter NumberField
open Real (log)

variable {U γ M ω E ρ ζ H A : ℝ} {x k y l : ℕ} {P : Plan U γ}
  {R : Tuning (Col (P.Digits x k y l M ω))} {S : Finset ℕ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Prepared

variable (D : P.Prepared x k y l M ω E H A R S z)

set_option maxHeartbeats 550000 in
theorem plans (K : Type) [Field K] [NumberField K]
    (hs : R.s = P.m + 1)
    (hC : P.multiplierCap + 3 ≤ R.σ.Cstar) (hr : R.σ.rho ≤ ρ/2)
    (hζ : R.σ.zeta ≤ ζ)
    (hc : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n)
    (ha : ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E H ζ T ⌊ρ*T⌋₊) :
    let σ := Col (P.Digits x k y l M ω)
    ∀ᶠ T : ℕ in atTop, Nonempty
      (Price.Readout.Plan D.params T
        (fun i j => (points (P.table k l) z S R.s i j : 𝓞 K))
        (integralMod K D.params) S (2*Fintype.card σ) 6 (2*Fintype.card σ+1)) := by
  intro σ
  let m := 2 * P.widths k l false + 1
  let n := 2 * P.widths k l true + 1
  have hN : m*n = Nat.card (Rectangle (P.widths k l)) := by
    rw [Nat.card_eq_fintype_card]
    exact Label.frame_card P k l
  obtain ⟨_,a₀⟩ := ha.exists
  have hw := Label.frame_weight D.frame
  have hpanel := Label.frame_panel K D.family D.selected.band D.selected.exclude D.lifts.widths
  have hfee := (D.frame.channel_fee R.σ.S ρ).trans hc
  filter_upwards [ha, eventually_ge_atTop (Fintype.card σ),
    Label.pair_size m n a₀.plan a₀.price_le D.frame.weights_pos] with T a ht hz
  have hcert := D.frame.probe_certified D.family K D.selected.band hs a ht hC hr
  have hbud := D.frame.probe_bud D.family K D.selected.band a hζ
    D.lifts.norm (fun p hp t => D.lifts.height p hp (z t))
  exact Price.Grid.possible (P := D.params) (K := K) (T := T)
    (x := points (P.table k l) z S R.s) (f := P.f x k y l M ω)
    (m := m) (n := n) (k := ⌊ρ*T⌋₊) (j := ⌊ρ*T⌋₊/2)
    (Label.highPair (P.Digits x k y l M ω)) hN
    a.plan a.price_le D.frame.weights_pos D.frame.weights_le a.order_pos rfl rfl
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hpanel (D.selected.band.covers _)
    D.integral hr hfee hcert hbud hz.1 hz.2.1 hz.2.2

include D in
theorem impossible (hs : R.s = P.m + 1)
    (hC : P.multiplierCap + 3 ≤ R.σ.Cstar) (hr : R.σ.rho ≤ ρ/2)
    (hζ : R.σ.zeta ≤ ζ)
    (hc : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n)
    (ha : ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E H ζ T ⌊ρ*T⌋₊) : False := by
  let r := 2 * Fintype.card (Col (P.Digits x k y l M ω))
  obtain ⟨_,hempty,⟨q⟩⟩ :=
    ((D.obstruction ℚ r 6 (r+1)).and (D.plans ℚ hs hC hr hζ hc ha)).exists
  exact hempty.false q

end Prepared

theorem eventual_no_frame (P : Plan U γ)
    {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (hs : Final.PairShape x k y l M) :
    ∃ ω, 0 < ω ∧ ω ≤ P.precision ∧ ∀ᶠ n in atTop,
      ∀ E ≤ P.probeTilt * M n, ¬ P.Frame (x n) (k n) (y n) (l n) (M n) ω E := by
  obtain ⟨s⟩ := P.schedule_exists
  obtain ⟨A,_,ha⟩ := P.prepare_eventually s.R hs s.width s.digits s.one
  refine ⟨s.ω,s.width,s.precision,?_⟩
  filter_upwards [ha] with n hn
  intro E he h
  obtain ⟨_,_,D⟩ := hn E h
  exact D.impossible s.depth s.degree s.radius s.saving s.fee (s.eventual_parameters h he)

end Consecutive.Elim.Plan
end
end
end FilePricePrepared

-- Runs.TransportEstimate
section FileTransportEstimate
section
namespace Consecutive.Final

open Filter Real Elim

theorem clean_pair : CleanPair := by
  intro x k y l M h hnc γ hγ hbig
  obtain ⟨U,P,hP⟩ := h.detector hnc hγ hbig
  obtain ⟨ω,hω,hω',hno⟩ := P.eventual_no_frame h
  have he := hP ω hω hω' P.probeTilt P.probeTilt_pos
    (fun n => P.probeTilt*M n) (h.mass_pos.mono fun n hn =>
      ⟨le_rfl, mul_le_of_le_one_left hn.le P.probeTilt_le⟩)
  obtain ⟨n,hf,he'⟩ := (he.and hno).exists
  exact he' _ le_rfl hf.1

theorem pair_estimate : PairEstimate := clean_pair.pairEstimate

end Consecutive.Final
end
end FileTransportEstimate
