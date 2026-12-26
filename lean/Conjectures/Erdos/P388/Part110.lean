import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part012
import Conjectures.Erdos.P388.Part039
import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part093
import Conjectures.Erdos.P388.Part105
import Conjectures.Erdos.P388.Part109
import Mathlib.NumberTheory.LegendreSymbol.Basic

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

-- Runs.GammaTransport
section FileGammaTransport
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
  Consecutive.Flat Consecutive.Fibre Correction

variable {s t q m ν N B A r ℓ d b : ℕ} {L a σ : ℝ} [NeZero s] [NeZero t]
    {S : Shape s t} {P : Family s t} [hℓ : Fact ℓ.Prime]
    {x u k c : ℤ} {z : ℤ_[ℓ]}

def ProxyTransport (P : Family s t) (place : Place ℓ d s x c u k z)
    (b N B r m ν A : ℕ) (L a σ : ℝ) (U : ℤ[X]) : Prop :=
  let F := fibrePolynomial ℤ d c
  let α := place.beta
  let Xs := expanded s L N B r m ν (Int.castRingHom (𝓞 (GroupField z)))
  ∃ y : ℤ, 0 ≤ y ∧ y < (ℓ : ℤ) ^ (2*s) ∧
    (ℓ : ℤ) ^ (2*s) ∣ (multiplier F u ℓ s : ℤ) * y - U.eval x ∧
    ((multiplier F u ℓ s : ℤ) * y).natAbs ≤ ℓ ^ (proxyCost s * d) ∧
    FixedRide (groupReduction z b) P
      (central s (((multiplier F u ℓ s : ℤ) * y : ℤ) : 𝓞 (GroupField z)) * Xs ·)
      (central s (scaleAt F u k ℓ s α * atRoot U α) * Xs ·)
      (2 * layerCost m ν (ℓ^b) (shiftCost s * log (ℓ : ℝ)))
      (10 / A + 2 * layerLoss s ν b a σ)

theorem group_transport (place : Place ℓ d s x c u k z)
    (hb : 0 < b) (hl : m ≤ ℓ)
    (fit : Fits s a σ q (N+s) m ν) (hm : 0 < m) (hν : 0 < ν)
    (str : Families.Strong S P a q) (w : Widths s L N B r m A)
    (hd : degreeCost s * d ≤ N) {U : ℤ[X]} (hU : U.natDegree ≤ d)
    (hB : ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass U) ≤ B) :
    ProxyTransport P place b N B r m ν A L a σ U := by
  exact fibre_transport (R := 𝓞 (GroupField z)) place place.beta_root (groupReduction z b)
    hb hl (place.beta_offset b) fit hm hν str w hd hU hB

theorem common_transport (S : Shape s t) (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq : (s : ℝ)^3 ≤ σ * q) :
    ∃ P : Families s t, P.Strong S a q ∧ (∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q) ∧
      ∀ {N B r A : ℕ} {L : ℝ},
      let m := Hermite.nodes σ (N+s)
      let ν := Hermite.copies σ q
      Widths s L N B r m A →
      ∀ {ℓ d b : ℕ} [Fact ℓ.Prime] {x u k c : ℤ} {z : ℤ_[ℓ]}
        (place : Place ℓ d s x c u k z), 0 < b → m ≤ ℓ → degreeCost s * d ≤ N →
      ∀ U : ℤ[X], U.natDegree ≤ d → ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass U) ≤ B →
        ProxyTransport P place b N B r m ν A L a σ U := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : σ ≤ 1 := by
    apply hσ'.trans
    rw [div_le_iff₀ (by positivity)]
    have hp : (1 : ℝ) ≤ (s : ℝ)^3 := one_le_pow₀ (by linarith)
    linarith
  have hq' : s^3 ≤ q := by
    exact_mod_cast hq.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)
  obtain ⟨P, strong, robust⟩ := realize_packets S ha ha' hq'
  refine ⟨P, strong, robust, ?_⟩
  intro N B r A L m ν w ℓ d b _ x u k c z place hb hl hd U hU hB
  have hm : 0 < m := by unfold m Hermite.nodes; positivity
  obtain ⟨fit, hν⟩ := fits_standard hs ha ha' hσ hσ' hq (N+s)
  exact group_transport place hb hl fit hm hν strong w hd hU hB

end Consecutive.Gamma
end
end
end FileGammaTransport

-- Runs.GammaBounds
section FileGammaBounds
section
noncomputable section

namespace Consecutive.Gamma

open Real Filter Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Box)

variable {s N A m ν r b B ℓ W q : ℕ} {L a σ c H : ℝ}

theorem copies_le (hσ : 0 < σ) (h1 : σ ≤ 1) (q : ℕ) : Hermite.copies σ q ≤ q := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) h1)

theorem nodes_le (hσ : 0 < σ) (h : 0 < N) :
    (Hermite.nodes σ N : ℝ) ≤ (2 / σ^2 + 1) * N := by
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add_right (by exact_mod_cast h) _

theorem length_poly (s : ℕ) (L : ℝ) (N B r m : ℕ) (hσ : 0 < σ) (h1 : σ ≤ 1) :
    ∀ᶠ q : ℕ in atTop, length s L N B r m (Hermite.copies σ q) ≤ q^2 := by
  let C := Fintype.card (Box s L) * Fintype.card (CoeffBox N B r) * m
  filter_upwards [eventually_ge_atTop C] with q hq
  rw [length_eq, ← coeffBox_card, ← mul_assoc, sq]
  exact Nat.mul_le_mul hq (copies_le hσ h1 q)

theorem uniform_ratio (h2 : 2 ≤ W) (hA : A ≤ W) (hN : N+1 ≤ W) (hm : m ≤ W) :
    ratioBound A N m ≤ W^6 := by
  calc
    _ ≤ W * W * W^2 * (W * W) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 hA) (Nat.pow_le_pow_left hN _))
        (Nat.mul_le_mul (Nat.le_of_succ_le hN) hm)
    _ = W^6 := by ring

theorem uniform_mask (hs : s+2 ≤ W) (hA : A ≤ W) (hm : m ≤ W) (hB : 0 < B) :
    A * s^2 * 2 * (s+2) * maskBound s N B (W^6) m ≤
      W ^ (5 + s*s + 6*N + s) * B := by
  have h2 : 2 ≤ W := by omega
  have hW : 0 < W := by omega
  have hs' : s ≤ W := by omega
  have ha : A * s^2 * 2 * (s+2) ≤ W^5 := by
    calc
      _ ≤ W * W^2 * W * W :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hs' _)) h2) hs
      _ = _ := by ring
  have hf : s.factorial ^ s ≤ W ^ (s*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hs' _)) _
  have ht : max (B * (W^6)^N) (m^s) ≤ B * W^(6*N) * W^s := by
    apply max_le
    · rw [← pow_mul]
      exact Nat.le_mul_of_pos_right _ (pow_pos hW _)
    · exact (Nat.pow_le_pow_left hm _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos hB (pow_pos hW _)))
  apply (Nat.mul_le_mul ha (Nat.mul_le_mul hf ht)).trans
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

theorem uniform_widths (hs : s+2 ≤ W) (hA : 0 < A) (hA' : A ≤ W)
    (hN : N+1 ≤ W) (hm : m ≤ W) (hB : 0 < B)
    (hL : log B + ((5 + s*s + 6*N + s : ℕ) : ℝ) * log W ≤ L) :
    Widths s L N B (W^6) m A := by
  have hW : 0 < W := by omega
  have hl : 0 ≤ log W := log_nonneg (by exact_mod_cast hW)
  have hb : 0 ≤ log B := log_nonneg (by exact_mod_cast hB)
  refine ⟨le_trans (by positivity) hL, hA, pow_pos hW _, uniform_ratio (by omega) hA' hN hm, ?_⟩
  apply le_trans _ (Real.exp_le_exp.mpr hL)
  rw [← Real.log_pow, exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity),
    mul_comm (B : ℝ)]
  exact_mod_cast uniform_mask (N := N) hs hA' hm hB

theorem rowCost_linear (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hq : (ν : ℝ) ≤ σ * q)
    (hb : (b : ℝ) ≤ c * q) :
    2 * layerCost m ν (ℓ^b) H ≤
      q * (20 * m * σ * (log (2 + m) + H) + 4 * (m * σ + c * log ℓ)) := by
  have hl : 0 ≤ log ℓ := log_nonneg (by exact_mod_cast hℓ)
  have hm : 0 ≤ log (2 + (m : ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hu : log (1 + (m : ℝ)*ν) ≤ (m : ℝ)*ν :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_left (layerCost_le m ν b H hℓ) (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ ≤ 2 * (10 * m * (σ * q) * (log (2 + m) + H) +
        2 * (m * (σ * q) + c * q * log ℓ)) := by
      have hn : 0 ≤ σ * q := (Nat.cast_nonneg _).trans hq
      gcongr
      exact hu.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = _ := by ring

theorem loss_le (hσ : 0 < σ) (hq : 1 ≤ σ * q) (hb : (b : ℝ) ≤ c * q)
    (ha : 0 < a) :
    10 / (A : ℝ) + 2 * layerLoss s (Hermite.copies σ q) b a σ ≤
      10 / A + 20 * (s : ℝ)^3 * σ / a + 4 * c / σ * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ) := by
  have hv : σ * q / 2 ≤ Hermite.copies σ q := (Nat.div_two_lt_floor hq).le
  have hp : (0 : ℝ) < q := pos_of_mul_pos_right (zero_lt_one.trans_le hq) hσ.le
  have hb' : (b : ℝ) / Hermite.copies σ q ≤ 2 * c / σ := by
    calc
      _ ≤ (b : ℝ) / (σ * q / 2) := by gcongr
      _ ≤ (c * q) / (σ * q / 2) := by gcongr
      _ = 2 * c / σ := by field_simp
  unfold layerLoss interpolationLoss
  calc
    _ ≤ 10 / (A : ℝ) + 2 * (10 * (s : ℝ)^3 * σ / a +
        2 * c / σ * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ)) := by gcongr
    _ = _ := by ring

end Consecutive.Gamma
end
end
end FileGammaBounds

-- Runs.GammaNetwork
section FileGammaNetwork
section
noncomputable section

namespace Consecutive.Gamma.Network

open Real OAI.NumberTheory.ABC Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

def step (P : ProbeParameters) := exp (-P.X)
def accuracy (P : ProbeParameters) := ⌈exp P.X⌉₊
def count (P : ProbeParameters) (N : ℕ) := Hermite.nodes (step P) (N + P.s)
def orders (P : ProbeParameters) (q : ℕ) := Hermite.copies (step P) q

variable {P : ProbeParameters} {N : ℕ}

theorem step_one (P : ProbeParameters) : step P ≤ 1 := by
  scl unfold [step] only [scale_bounds P]

theorem aperture (P : ProbeParameters) : 0 < P.σ.a ∧ P.σ.a ≤ 1/4 ∧
    step P ≤ P.σ.a / (2 * (P.s : ℝ)^3) := by
  scl unfold [step, Scale.a] only [scale_bounds P]

theorem enough (C : Setup P) : (P.s : ℝ)^3 ≤ step P * C.q := by
  scl unfold [step] only [scale_bounds P, C.huge]

theorem order_bound (C : Setup P) : step P * C.q / 2 ≤ orders P C.q ∧
    (orders P C.q : ℝ) ≤ step P * C.q := by
  have h1 : 1 ≤ step P * C.q := by scl only [scale_bounds P, enough C]
  exact ⟨(Nat.div_two_lt_floor h1).le, Nat.floor_le (zero_le_one.trans h1)⟩

theorem fit (C : Setup P) (N : ℕ) :
    Fits P.s P.σ.a (step P) C.q (N + P.s) (count P N) (orders P C.q) ∧
    0 < orders P C.q := by
  obtain ⟨ha, ha', hσ'⟩ := aperture P
  exact fits_standard (by have := P.s_lo; omega) ha ha' (exp_pos _) hσ' (enough C) _

theorem count_pos (P : ProbeParameters) (N : ℕ) : 0 < count P N := by
  have := P.s_lo
  unfold count Hermite.nodes step
  positivity

theorem count_upper (P : ProbeParameters) (N : ℕ) :
    (count P N : ℝ) ≤ exp (3*P.X) * (N + P.s) := by
  have hu := nodes_le (N := N + P.s) (hσ := exp_pos (-P.X))
    (by have := P.s_lo; omega)
  push_cast at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by scl only [scale_bounds P]) (by positivity))

theorem loss_ok (C : Setup P) :
    10 / (accuracy P : ℝ) + 2 * layerLoss P.s (orders P C.q) (P.prec C.T) P.σ.a (step P)
      ≤ error P / 2 := by
  have hdim : (8 * (P.s : ℝ)^2 / P.σ.a) ^ (P.s^3 : ℕ) ≤ exp P.X := by
    scl unfold [Scale.a] only [scale_bounds P]
  have ha : exp P.X ≤ accuracy P := Nat.le_ceil _
  have ho := (order_bound C).1
  have h := C.precision_hi
  have hcap : exp (-P.X) ≤ error P / 100 := by
    scl unfold [error, Scale.kappa, Scale.B] only [scale_bounds P]
  have he : (P.prec C.T : ℝ) / orders P C.q * (8 * (P.s : ℝ)^2 / P.σ.a) ^ (P.s^3 : ℕ) ≤
      exp (-P.X) := by
    scl unfold [step] only [scale_bounds P, C.q_pos, ho, h, hdim]
  have hi : interpolationLoss P.s P.σ.a (step P) ≤ error P / 10 := by
    scl unfold [interpolationLoss, Scale.a, step, error, Scale.kappa, Scale.B] only [scale_bounds P]
  unfold layerLoss
  have hb : 10 / (accuracy P : ℝ) ≤ 10 * exp (-P.X) := by scl only [ha]
  linarith only [exp_pos (-P.X), hcap, he, hi, hb]

theorem cost_ok (C : Setup P) {i : Label P} (hi : i ≠ P.star)
    (hN : ((N : ℝ) + P.s) * log (P.prime i) ≤ span P 380)
    (hl : count P N ≤ P.prime i) :
    2 * layerCost (count P N) (orders P C.q) (P.prime i ^ P.prec C.T)
        (shiftCost P.s * log (P.prime i)) ≤ allowance P C.T i / 2 := by
  obtain ⟨hp, hlo, hhi⟩ := prime_bounds P hi
  have hlog : 1 ≤ log (P.prime i) := by scl only [scale_bounds P, hlo]
  have hh : 0 ≤ (shiftCost P.s : ℝ) * log (P.prime i) :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hlog)
  apply (rowCost_linear (m := count P N) hp hh (order_bound C).2 C.precision_hi).trans
  have h1 : log (2 + (count P N : ℝ)) ≤ 2 * log (P.prime i) := by
    scl only [scale_bounds P, hlo, hl]
  have h2 : (shiftCost P.s : ℝ) ≤ exp P.X := by
    scl unfold [shiftCost, rootCost] only [scale_bounds P]
  have h3 : (count P N : ℝ) * log (P.prime i) ≤ span P 370 := by
    scl unfold [span] only [scale_bounds P, count_upper P N, hlog, hN]
  change _ ≤ C.rate i / 2
  scl unfold [step, span] only [scale_bounds P, hlog, h1, h2, h3, C.q_pos, C.rate_lo i, hhi]

end Consecutive.Gamma.Network
end
end
end FileGammaNetwork

-- Runs.GammaWindow
section FileGammaWindow
section
noncomputable section

namespace Consecutive.Gamma.Network

open Real Filter OAI.NumberTheory.ABC Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

def degree (P : ProbeParameters) (d : ℕ) := degreeCost P.s * d
def radiusBase (P : ProbeParameters) := ⌈exp (span P 365)⌉₊

structure Window (P : ProbeParameters) (d W : ℕ) : Prop where
  positive : 0 < d
  large : exp (4 * P.X) * d ≤ W
  budget : (d : ℝ) * log W ≤ span P 399

variable {P : ProbeParameters} {d W : ℕ} {L : ℝ}

theorem count_window (P : ProbeParameters) (hd : 0 < d) :
    (count P (degree P d) : ℝ) ≤ exp (4 * P.X) * d := by
  apply (count_upper P _).trans
  scl unfold [degree, degreeCost] only [scale_bounds P, hd]

theorem count_le_prime {i : P.I} (hd : 0 < d)
    (h : exp (4 * P.X) * d ≤ P.prime i) :
    count P (degree P d) ≤ P.prime i :=
  Nat.cast_le.mp ((count_window P hd).trans h)

theorem radius_upper (P : ProbeParameters) : log (radiusBase P) ≤ span P 360 := by
  scl unfold [radiusBase, span] only [scale_bounds P]

namespace Window

variable (w : Window P d W)
include w

theorem widths (hL : span P 300 ≤ L) :
    Widths P.s L (degree P d) (radiusBase P) (W^6) (count P (degree P d)) (accuracy P) := by
  have hN : (degree P d : ℝ) ≤ exp P.X * d := by
    scl unfold [degree, degreeCost] only [scale_bounds P, w.positive]
  apply uniform_widths
  · scl only [scale_bounds P, w.large, w.positive]
  · exact Nat.ceil_pos.mpr (exp_pos _)
  · scl unfold [accuracy] only [scale_bounds P, w.large, w.positive]
  · scl only [scale_bounds P, w.large, w.positive, hN]
  · exact Nat.cast_le.mp ((count_window P w.positive).trans w.large)
  · exact Nat.ceil_pos.mpr (exp_pos _)
  · apply le_trans _ hL
    scl unfold [span] only [scale_bounds P, w.large, w.positive, hN, w.budget, radius_upper P]

theorem small {ℓ : ℕ} (hl : ℓ ≤ W) :
    ((degree P d : ℝ) + P.s) * log ℓ ≤ span P 380 := by
  have hN : (degree P d : ℝ) + P.s ≤ exp P.X * d := by
    scl unfold [degree, degreeCost] only [scale_bounds P, w.positive]
  by_cases h0 : ℓ = 0
  · simpa [h0] using (span_pos P 380).le
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hN]

theorem mass_ok {ℓ : ℕ} (hp : 0 < ℓ) (hl : ℓ ≤ W) {n : ℕ}
    (hn : (n : ℝ) ≤ exp (span P 390)) :
    ℓ ^ (fibreCost P.s * d * totalCost P.s) * (1 + n) ≤ radiusBase P := by
  have hc : (fibreCost P.s : ℝ) * totalCost P.s ≤ exp P.X := by
    scl unfold [fibreCost, totalCost, degreeCost, firstCost] only [scale_bounds P]
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  have hu : (ℓ : ℝ) ^ (fibreCost P.s * d * totalCost P.s) ≤ exp (span P 380) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    push_cast
    rw [mul_right_comm (fibreCost P.s : ℝ)]
    scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil (exp (span P 365)))
  push_cast
  scl unfold [span] only [scale_bounds P, hu, hn]

theorem proxy_ok {ℓ : ℕ} (hp : 0 < ℓ) (hl : ℓ ≤ W) {y : ℤ}
    (hy : y.natAbs ≤ ℓ ^ (proxyCost P.s * d)) : |(y : ℝ)| ≤ exp (span P 388) := by
  have hc : (proxyCost P.s : ℝ) ≤ exp P.X := by
    scl unfold [proxyCost, fibreCost, multiplierCost] only [scale_bounds P]
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  apply (Nat.cast_le.mpr hy).trans
  rw [Nat.cast_pow]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow, Nat.cast_mul]
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]

end Window

def extra (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q : ℕ) :=
  length P.s L (degree P d) (radiusBase P) (W^6) (count P (degree P d)) (orders P q)

theorem extra_poly (P : ProbeParameters) (d W : ℕ) (L : ℝ) :
    ∀ᶠ q : ℕ in atTop, extra P d W L q ≤ q^2 :=
  length_poly _ _ _ _ _ _ (exp_pos _) (step_one P)

theorem extra_pos (C : Setup P) (d W : ℕ) (L : ℝ) : 0 < extra P d W L C.q := by
  let : NeZero (count P (degree P d)) := ⟨(count_pos _ _).ne'⟩
  let : NeZero (orders P C.q) := ⟨(fit C (degree P d)).2.ne'⟩
  unfold extra length
  exact Fintype.card_pos

end Consecutive.Gamma.Network
end
end
end FileGammaWindow

-- Runs.GammaMiddle
section FileGammaMiddle
section
noncomputable section

namespace Consecutive.Gamma.Network

open Real NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
  Consecutive.Fibre Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (EvenFibers Box)

variable {P : ProbeParameters} {d W : ℕ} {L : ℝ}

def Middle (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q T : ℕ)
    (Q : Families P.s P.s) (i : P.I) [Fact (P.prime i).Prime]
    (z : ℤ_[P.prime i]) (y : ℤ) (Y : 𝓞 (GroupField z)) : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (buf : τ → Box P.s L),
    EvenFibers buf → extra P d W L q ∣ Fintype.card τ →
    ∃ V : Matrix τ τ (𝓞 (GroupField z)),
      Good (GroupField z) Q
        (fun j => central P.s (y : 𝓞 (GroupField z)) *
          Unitriangular.map (Int.castRingHom _) (buf j).val)
        (fun j => central P.s Y * Unitriangular.map (Int.castRingHom _) (buf j).val)
        V (allowance P T i / 2) (error P / 2) ∧
      V.map (groupReduction z (P.prec T)) = 1

theorem middle (C : Setup P) (w : Window P d W) (hL : span P 300 ≤ L)
    {Q : Families P.s P.s} (str : Q.Strong (fullFlag P.s) P.σ.a C.q)
    {i : P.I} [hl : Fact (P.prime i).Prime] (hi : i ≠ P.star)
    (hlo : exp (4 * P.X) * d ≤ P.prime i) (hhi : P.prime i ≤ W)
    {x c u k : ℤ} {z : ℤ_[P.prime i]} (place : Place (P.prime i) d P.s x c u k z)
    {U : Polynomial ℤ} (hU : U.natDegree ≤ d) (hraw : (mass U : ℝ) ≤ exp (span P 390)) :
    let F := fibrePolynomial ℤ d c
    let Y := scaleAt F u k (P.prime i) P.s place.beta * atRoot U place.beta
    ∃ y : ℤ, |(y : ℝ)| ≤ exp (span P 388) ∧
      (P.prime i : ℤ) ^ (2 * P.s) ∣ y - U.eval x ∧
      Middle P d W L C.q C.T Q i z y Y := by
  intro F Y
  have hm := count_le_prime (i := i) w.positive hlo
  obtain ⟨hf, hν⟩ := fit C (degree P d)
  have hB := w.mass_ok hl.out.pos hhi hraw
  have hstep := group_transport place C.precision_lo hm hf (count_pos P _) hν
    str (w.widths hL) le_rfl hU hB
  obtain ⟨y₀, _, _, hproxy, hsmall, ride⟩ := hstep
  let y := (multiplier F u (P.prime i) P.s : ℤ) * y₀
  refine ⟨y, w.proxy_ok hl.out.pos hhi hsmall, hproxy, ?_⟩
  intro τ _ _ buf heven hcard
  let cast := Int.castRingHom (𝓞 (GroupField z))
  let src (a : Box P.s L) := central P.s (y : 𝓞 (GroupField z)) * Unitriangular.map cast a.val
  let dst (a : Box P.s L) := central P.s Y * Unitriangular.map cast a.val
  let proj := projection (s := P.s) (L := L) (N := degree P d) (B := radiusBase P) (r := W^6)
    (m := count P (degree P d)) (ν := orders P C.q)
  have h := FixedRide.enlarge (x := src) (y := dst) (f := proj) ride projection_even heven hcard
  obtain ⟨V, good, congr⟩ := (h.mono (cost_ok C hi (w.small hhi) hm) (loss_ok C)).forward
  exact ⟨V, good, congr⟩

end Consecutive.Gamma.Network
end
end
end FileGammaMiddle

-- Runs.GammaAsymptotic
section FileGammaAsymptotic
section
noncomputable section

namespace Consecutive.Gamma.Network

open Real Filter Consecutive.Fibre Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport

theorem eventually_window_bounds {ε A c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ H : ℝ, c * k * log k ≤ H →
      let d := fibreDegree ε k
      let W := ⌈2 * A * H⌉₊
      0 < d ∧ exp (4 * χ) * d ≤ A * H ∧ A * H ≤ W ∧
        d * log W ≤ exp (-399 * χ) * H := by
  scl unfold [fibreDegree] only [hε, hε', hA, hc]

theorem eventually_window {ε A c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ P : ProbeParameters, P.X = χ → c * k * log k ≤ P.H →
      let d := fibreDegree ε k
      let W := ⌈2 * A * P.H⌉₊
      Window P d W ∧ ∀ ℓ : ℕ, A * P.H < ℓ → (ℓ : ℝ) ≤ 2 * A * P.H →
        exp (4 * P.X) * d ≤ ℓ ∧ ℓ ≤ W := by
  filter_upwards [eventually_window_bounds χ hε hε' hA hc] with k hk
  intro P hχ hH d W
  obtain ⟨hd, hlo, hle, hbudget⟩ := hk P.H hH
  rw [← hχ] at hlo hbudget
  refine ⟨⟨hd, hlo.trans hle, hbudget⟩, ?_⟩
  intro ℓ h₁ h₂
  exact ⟨hlo.trans h₁.le, Nat.cast_le.mp (h₂.trans (Nat.le_ceil _))⟩

end Consecutive.Gamma.Network
end
end
end FileGammaAsymptotic

-- Runs.GammaHeights
section FileGammaHeights
section
noncomputable section

namespace Consecutive.Gamma.Network

open Polynomial NumberField Real Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {P : ProbeParameters} {d W ℓ : ℕ} {K : Type} [Field K]
    [hp : Fact ℓ.Prime] {x c u k : ℤ} {z : ℤ_[ℓ]} {β : 𝓞 K} {U : ℤ[X]}

theorem coefficient_bound {H : ℝ} (hH : 0 ≤ H) (hm : (mass U : ℝ) ≤ exp H) :
    log⁺ (coeffNorm U) ≤ H := by
  rw [← mass_eq_coeffNorm, Real.posLog_eq_log_max_one (Nat.cast_nonneg _)]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (max_le (Real.one_le_exp hH) hm)

theorem mass_bound {H : ℝ} (hm : log⁺ (coeffNorm U) ≤ H) :
    (mass U : ℝ) ≤ exp H := by
  rw [← mass_eq_coeffNorm, Real.posLog_eq_log_max_one (Nat.cast_nonneg _)] at hm
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hm)

theorem coordinate_excess (w : Window P d W) (hl : ℓ ≤ W) :
    (↑(scaleCost P.s + rootCost P.s) : ℝ) * d * log (ℓ : ℝ) ≤ span P 395 := by
  have hc : (↑(scaleCost P.s + rootCost P.s) : ℝ) ≤ exp P.X := by
    scl unfold [scaleCost, proxyCost, fibreCost, multiplierCost, derivativeCost, rootCost]
      only [scale_bounds P]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr hl : (ℓ : ℝ) ≤ W)
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]

theorem coordinate_arch (w : Window P d W) (hl : ℓ ≤ W)
    (g : Place ℓ d P.s x c u k z) (hβ : atRoot (fibrePolynomial ℤ d c) β = 0)
    (hd : U.natDegree ≤ d) (hm : (mass U : ℝ) ≤ exp (span P 391))
    (v : InfinitePlace K) :
    v (↑(coordinate (fibrePolynomial ℤ d c) U u k ℓ P.s β) : K) ≤ exp (span P 390) := by
  have hμ := coefficient_bound (span_pos P 391).le hm
  have h := (g.coordinate_height hβ hd v).trans (add_le_add hμ (coordinate_excess w hl))
  have he : log⁺ (v (↑(coordinate (fibrePolynomial ℤ d c) U u k ℓ P.s β) : K)) ≤
      span P 390 := h.trans (by scl unfold [span] only [scale_bounds P])
  rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)] at he
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp he)

omit [hp : Fact ℓ.Prime] in
theorem coordinate_finite [NumberField K] (F U : ℤ[X]) (β : 𝓞 K) (v : FinPlace K) :
    v.abv (↑(coordinate F U u k ℓ P.s β) : K) ≤ 1 := v.abv_le_one _

end Consecutive.Gamma.Network
end
end
end FileGammaHeights

-- Runs.GammaSpecialize
section FileGammaSpecialize
section
noncomputable section

namespace Consecutive.Gamma

open Filter NumberField OAI.NumberTheory.ABC.Witt
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {K : Type} [Field K] [NumberField K] {s : ℕ} [NeZero s]

omit [NumberField K] in
theorem mod_four_of_square_root {p : ℕ} [hp : Fact p.Prime] (h2 : 2 < p)
    (φ : 𝓞 K →+* W p s (ZMod p)) {u : 𝓞 K} (hu : u^2 = -1) : p % 4 = 1 := by
  let r := W.base.comp φ
  have hx : (r u)^2 = -1 := by rw [← map_pow, hu, map_neg, map_one]
  have hs : IsSquare (-1 : ZMod p) := ⟨r u, hx.symm.trans (pow_two _)⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have ho := hp.out.eq_two_or_odd
  omega

theorem specialize {I : Type} [Finite I] {u : 𝓞 K} (hu : u ^ 2 = -1)
    (z : I → 𝓞 K) (hz : ∀ i, z i ≠ 0)
    {P : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), P p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (e : K →+* ℚ_[p]),
      let φ := wittReduction s e
      p % 4 = 1 ∧ (∀ i, IsUnit (φ (z i))) ∧ P p φ := by
  have hm : ∀ᶠ p : ℕ in atTop, ∀ i, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)),
      IsUnit (φ (z i)) := eventually_all.mpr fun i => eventually_witt_isUnit (hz i) s
  refine ((frequently_padic K).and_eventually
    ((eventually_gt_atTop 2).and (hm.and h))).mono ?_
  rintro p ⟨⟨hp, ⟨e⟩⟩, h2, hφ, hP⟩
  exact ⟨hp, e, mod_four_of_square_root h2 (wittReduction s e) hu,
    fun i => hφ i _, hP _⟩

end Consecutive.Gamma
end
end
end FileGammaSpecialize
