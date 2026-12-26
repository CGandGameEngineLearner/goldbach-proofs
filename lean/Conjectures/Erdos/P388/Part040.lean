import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.TailSplit
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Group
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Effective.Fold.IntegralWord
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxBoundary
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxMain
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.EvenFibers
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.ExpansionMain
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Good
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Match
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Matrix
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part012
import Conjectures.Erdos.P388.Part039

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

-- Runs.TransportCongruenceCorrection
section FileTransportCongruenceCorrection
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

variable {P : ProbeParameters} {C : Setup P}

section

variable {M I J : Type} [Fintype I] [Fintype J] {e d : ℝ}

private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

private lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

private lemma word {j : Label P}
    {S : Set (Mask P)} {g : I → Mask P} {z : Mask P} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdentityTransport C j g (fun i => g i * a) e)
    (hz : z ∈ S ^ n) :
    IdentityTransport C j g (fun i => g i * z) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdentityTransport.refl C j g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha

    simp only [← mul_assoc]
    refine (trip.trans (IdentityTransport.rematch (· * b) m.symm (ih hb))).mono ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

end

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

private lemma large : (P.s : ℝ)^4 ≤ L := by
  scl unfold [span] only [scale_bounds P, hL]

private lemma scales : Scales P.s L (L / (8 * P.s)) :=
  Scales.of_ge (s_min P) (large hL)

private lemma stable {z : Mask P} (hz : Tiny (span P 360) z) :
    Match Box.val (fun i : Box P.s L => i.val * z) (exp (-P.X / 5) ^ 4) := by
  refine match_mono (Box.match_right (scales hL) ?_).symm ?_
  · refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    scl unfold [span] only [scale_bounds P, hL, show 1 ≤ r.step from r.step_pos]
  · scl unfold [span] only [scale_bounds P, hL]

private lemma initial_match {x : Mask P} (hx : Tiny (span P 380) x) :
    Match (fun b : (Box P.s L × A.J) => b.1.val) (fun b => b.1.val * x) (exp (-P.X / 5) ^ 4) :=
  match_batch fun _ => stable hL (hx.mono (by scl unfold [span] only [scale_bounds P]))

private lemma card (hL' : L ≤ P.H) :
    Fintype.card (Box P.s L × A.J) ≤ C.q ^ 3 := by
  rw [Fintype.card_prod, pow_succ']
  exact Nat.mul_le_mul (card_box C (large hL) hL') A.card

private lemma letter {j : Label P} (hj : j ≠ P.star) :
    ∀ a ∈ alphabet P.s (P.prime j) (span P 360),
      Match (fun b : (Box P.s L × A.J) => b.1.val) (fun b => b.1.val * a) (exp (-P.X / 5) ^ 4) ∧
      IdentityTransport C j (fun b : (Box P.s L × A.J) => b.1.val) (fun b => b.1.val * a)
        ((exp (-P.X / 5) ^ 4) + 2 * (exp (-P.X / 5) ^ 4)) := by
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ (span P 360) := (span_pos P _).le
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i hW ht)), ?_⟩

  have offsets : Match (fun b : (Box P.s L × A.J) => b.1.val)
      (fun b => b.1.val * simple i (A.node b.2)) (exp (-P.X / 5) ^ 4) := by
    refine match_batch fun k => ?_
    change Match Box.val (fun g : Box P.s L => g.val * simple i (A.node k)) (exp (-P.X / 5) ^ 4)
    refine stable hL (Tiny.simple i hW ?_)
    scl unfold [span] only [scale_bounds P, A.small k]
  refine IdentityTransport.rematch (· * simple i t) offsets (IdentityTransport.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
  have hd' : (P.prime j : ℤ) ∣ 0 - t := by rwa [zero_sub, dvd_neg]
  obtain ⟨R, good, congr⟩ := A.helper j hj i g.val 0 t ht hd' (.inr ⟨rfl, rfl⟩)
  exact IdentityTransport.mk good (congr.trans (red_one _))

private lemma repair {j : Label P} (hj : j ≠ P.star) {x y : Mask P} (hx : Tiny (span P 380) x)
    (hy : Tiny (span P 380) y) (hxy : reduceHom P.s (P.prime j) x = reduceHom P.s (P.prime j) y) :
    IdentityTransport C j (fun b : (Box P.s L × A.J) => b.1.val * x) (fun b => b.1.val * y)
      (delta P) := by
  have hlen := length_bound P
  have small : Tiny (span P 360) (x⁻¹ * y) := by
    refine ((hx.inv (span_pos P _).le).mul hy).mono ?_
    scl unfold [span] only [scale_bounds P, hlen]

  have t := word (letter hL A hj)
    (small.word (by rw [map_mul, map_inv, hxy, inv_mul_cancel]))
  have r := IdentityTransport.rematch (· * (x⁻¹ * y)) (initial_match hL A hx).symm t
  simp only [Function.comp_def, mul_assoc, mul_inv_cancel_left] at r
  refine r.mono ?_
  scl unfold [delta] only [scale_bounds P, hlen]

end

theorem exists_pad (C : Setup P) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    Nonempty (Pad C L) := by
  have f : InterpolationScale P (exp (-P.X / 5)) := ⟨le_rfl, by scl only [scale_bounds P]⟩
  obtain ⟨A⟩ := exists_samplingPattern C f
  exact ⟨{
    I := Box P.s L × A.J
    box := Prod.fst
    even := EvenFibers.fst
    card := card hL A hL'
    match_small hx := match_mono (initial_match hL A hx) (by scl unfold [delta] only [scale_bounds P])
    repair _ hj := repair hL A hj
  }⟩

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportCongruenceCorrection

-- Runs.TransportTranslationPath
section FileTransportTranslationPath
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

def translationBound (P : ProbeParameters) := exp (-(P.σ.S ^ 220))

variable {P : ProbeParameters}

structure CentralTransport (C : Setup P) (L : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  mask : I → Box P.s L
  even : EvenFibers mask
  trip (y) (hy : Admissible P y) :
    CongruentTransport C (fun _ i => (mask i).val)
      (fun a i => central P.s (y a) * (mask i).val) (translationBound P)

instance {C : Setup P} {L e} (a : CentralTransport C L e) : Fintype a.I := a.fin
instance {C : Setup P} {L e} (a : CentralTransport C L e) : Nonempty a.I := a.nonempty

private lemma reach (P : ProbeParameters) :
    ∃ j : ℕ, Range P (level P.s (span P 387) j) ∧
      10 * P.H / P.K ≤ level P.s (span P 387) j := by
  have low : span P 387 ≤ 10 * P.H / P.K := by
    scl unfold [span] only [scale_bounds P, digit_lower_bound P, K_le P]
  obtain ⟨_, ⟨j, rfl⟩, hj, hj'⟩ := cross P (span_pos P 387) low
  exact ⟨j, ⟨low.trans hj, hj'.trans (le_of_eq (by ring))⟩, hj⟩

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

private lemma budget (hv : Range P v) :
    connFee P + (costBound P v + strip P.s v + costBound P v) + connFee P ≤ translationBound P := by
  have hstrip : 0 < strip P.s v := exp_pos _
  scl unfold [connFee, delta, translationBound]
    only [scale_bounds P, costBound_pos P v, hv.admissible.2, hv.strip_le, hstrip]

private lemma via_path (hv : Range P v) (big : 10 * P.H / P.K ≤ v)
    (A : Arc b (span P 387) v (costBound P v) e) :
    Nonempty (CentralTransport C L (e + 3)) := by
  refine ⟨{
    I := A.I × b.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card b.card
    mask := b.box ∘ Prod.snd
    even := b.even.comp EvenFibers.snd
    trip := ?_ }⟩
  intro y hy
  have small := hy.star.trans (exp_le_exp.mpr (show _ ≤ v / 2 by
    scl only [scale_bounds P, digit_lower_bound P, big]))
  let u := central P.s (y P.star)
  have top : FoldableTransport C b.enc Box.val (fun w : Box P.s v => u * w.val) (strip P.s v) :=
    .of_match (boxTheorems.match_central (s_min P) hv.large _ small)
  have around :=
    (A.ride.trans (top.replicate A.even_right)).trans (A.ride.symm.leftTranslate u)
  exact (b.wrap y hy (x := fun i => (A.left i).val) (fun i => tiny_box P _) around).mono
    (budget hv)

theorem middle (P : ProbeParameters) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    ∃ e : ℕ, ∀ C : Setup P, Nonempty (CentralTransport C L e) := by
  obtain ⟨j, hv, big⟩ := reach P
  refine ⟨1 + 4*j + 3, fun C => ?_⟩
  obtain ⟨b⟩ := exists_pad C hL hL'
  obtain ⟨A⟩ := path b j hv
  exact via_path hv big A

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportTranslationPath

-- Runs.TransportNetworkExistence
section FileTransportNetworkExistence
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

private def start := 1000 * P.σ.S ^ 196

private structure Plan where
  hub : ℝ
  pad : ℝ
  hub_grid : ∃ j, hub = Expansion.level P.s (start P) j
  pad_grid : ∃ j, pad = Expansion.level P.s hub j
  hub_lo : P.σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * P.σ.S ^ 214
  pad_lo : span P 300 ≤ pad
  pad_hi : pad ≤ 2 * span P 300

set_option maxRecDepth 4000 in
private theorem plan : Nonempty (Plan P) := by
  have first : 0 < start P ∧ start P ≤ P.σ.S ^ 214 := by
    scl unfold [start] only [P.σ.hS]
  obtain ⟨hub, grid, lo, hi⟩ := cross P (u := start P) (x := P.σ.S ^ 214) first.1 first.2
  have second : 0 < hub ∧ hub ≤ span P 300 := by
    scl unfold [span] only [scale_bounds P, lo, hi]
  obtain ⟨pad, grid', lo', hi'⟩ := cross P (u := hub) (x := span P 300) second.1 second.2
  exact ⟨⟨hub, pad, grid, grid', lo, hi, lo', hi'⟩⟩

private def leakage (u : ℝ) := exp (-u / (64 * P.s))

private lemma leak_start : leakage P (start P) ≤ exp (-P.σ.lam * P.σ.B) := by
  scl unfold [leakage, start, Scale.lam, Scale.B] only [P.s_lo, P.s_hi]

private lemma size_minus :
    log (Fintype.card (Box P.s (start P))) ≤ P.σ.B := by
  refine (boxTheorems.log_card (s_min P) ?_).trans ?_
  all_goals scl unfold [start, Scale.B] only [P.s_lo, P.s_hi, P.σ.hS]

private lemma start_big : (P.σ.S ^ 8)^8 ≤ start P := by
  scl unfold [start] only [P.σ.hS]

variable {P} (r : Plan P)

namespace Plan

private lemma pad_le : r.pad ≤ P.H := by
  scl unfold [span] only [scale_bounds P, r.pad_hi]

private lemma hub_big : (P.σ.S ^ 8)^8 ≤ r.hub := by
  scl only [P.σ.hS, r.hub_lo]

private lemma size_plus :
    log (Fintype.card (Box P.s r.hub)) ≤ P.σ.cmask * P.σ.B := by
  refine (boxTheorems.log_card (s_min P) ?_).trans ?_
  all_goals
    scl unfold [Scale.cmask, Scale.B] only [P.s_lo, P.s_hi, r.hub_lo, r.hub_hi]

private lemma second_leak :
    leakage P r.hub + translationBound P + leakage P r.hub ≤ error P / 4 := by
  scl unfold [error, leakage, translationBound, Scale.kappa, Scale.B] only [P.s_lo, P.s_hi, r.hub_lo]

private lemma first_cost (C : Setup P) (i : Label P) :
    C.q * r.hub * exp (start P) ≤ C.rate i := by
  scl unfold [start, span] only [scale_bounds P, r.hub_lo, r.hub_hi, C.q_pos, C.rate_lo i]

private lemma outward_cost (C : Setup P) (i : Label P) :
    C.q * r.pad * exp r.hub ≤ leakage P r.hub * C.rate i := by
  scl unfold [span, leakage] only
    [scale_bounds P, r.hub_lo, r.hub_hi, r.pad_lo, r.pad_hi, C.q_pos, C.rate_lo i]

end Plan

section

variable {C : Setup P} {e : ℕ}

private theorem second_leg (M : CentralTransport C r.pad e) {k : ℕ}
    (hub : Fin k × M.I → Mask P)
    (outer : Ride C.W hub (fun j => (M.mask j.2).val)
      (C.q * r.pad * exp r.hub) (leakage P r.hub))
    (y : Label P → ℤ) (hy : Admissible P y) :
    CongruentTransport C (fun _ => hub) (fun i j => central P.s (y i) * (M.mask j.2).val)
      (error P / 4) := by
  have forward := CongruentTransport.of_trip outer.forward (r.outward_cost C)
  have middle : CongruentTransport C
      (fun _ (j : Fin k × M.I) => (M.mask j.2).val)
      (fun i j => central P.s (y i) * (M.mask j.2).val) (translationBound P) :=
    CongruentTransport.batch fun _ => M.trip y hy
  exact (forward.trans middle).mono ((le_add_of_nonneg_right (exp_pos _).le).trans r.second_leak)

private abbrev Expands (C : Setup P) (u v : ℝ) (n : ℕ) :=
  Shuttle C.W (fun g : Box P.s u => g.val) (fun g : Box P.s v => g.val)
    (C.q * v * exp u) (leakage P u) n

private theorem realize (M : CentralTransport C r.pad e)
    {m n : ℕ} (first : Expands C (start P) r.hub m) (outer : Expands C r.hub r.pad n)
    {y : Label P → (P.Target × Fin P.σ.n) → ℤ} (hy : ∀ j, Admissible P (fun i => y i j))
    (extra : ℕ) (h : 0 < extra) :
    ∃ net : Buffered P r.pad C.T C.W y, extra ∣ Fintype.card net.D ∧
      Fintype.card net.D ≤ extra * (m * n * C.q ^ e) := by
  classical
  let D := Fin (extra * (m * n)) × M.I
  have size : Fintype.card D = extra * (m * n * Fintype.card M.I) := by
    simp [D, Nat.mul_assoc]
  let : NeZero (extra * (m * n)) := ⟨(Nat.mul_pos h (Nat.mul_pos first.pos outer.pos)).ne'⟩
  have dm : m ∣ Fintype.card D := by
    rw [size]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right m n) _) _
  have dn : n ∣ Fintype.card D := by
    rw [size]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left n m) _) _
  obtain ⟨minus, even_minus⟩ := EvenFibers.exists_of_dvd (first.left.trans dm)
  obtain ⟨plus, even_plus⟩ := EvenFibers.exists_of_dvd (first.right.trans dm)
  obtain ⟨via, good⟩ := (first.ride dm even_minus even_plus).forward
  have pad : EvenFibers (fun i : D => M.mask i.2) := M.even.comp EvenFibers.snd
  have rr := outer.ride dn even_plus pad
  choose leg paid cong using fun j =>
    second_leg r M (fun i => (plus i).val) rr (fun i => y i j) (hy j)
  obtain ⟨back, hb⟩ := rr.backward
  have fee : error P ≤ 1 := by
    scl unfold [error, Scale.kappa, Scale.B] only [P.σ.hS]
  have hb' : leakage P r.hub ≤ error P / 4 :=
    (le_add_of_nonneg_left (add_nonneg (exp_pos _).le (exp_pos _).le)).trans r.second_leak
  have fee' (i : P.I) : error P / 4 * C.rate i ≤ allowance P C.T i / 4 := by
    change _ ≤ C.rate i / 4
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (C.rate_pos i).le fee) (by norm_num)
  refine ⟨{
    start := start P
    hub := r.hub
    D := D
    size_minus := size_minus P
    size_plus := r.size_plus
    minus := minus
    plus := plus
    buffer := fun i => M.mask i.2
    minus_even := even_minus
    plus_even := even_plus
    buffer_even := pad
    via := via
    outward := fun i j => leg j i
    back := back
    via_good i := good.mono (r.first_cost C i) (leak_start P)
    outward_good i j := (paid j i).mono (fee' i) le_rfl
    back_good i := hb.mono ((r.outward_cost C i).trans
      ((mul_le_mul_of_nonneg_right hb' (C.rate_pos i).le).trans (fee' i))) hb'
    outward_cong i _ j := cong j i
  }, ?_, size.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ M.card))⟩
  change extra ∣ Fintype.card D
  rw [size]
  exact dvd_mul_right ..

end

theorem buffered_networks : BufferedExist := by
  intro P
  obtain ⟨r⟩ := plan P

  have apos : 0 < P.σ.a := by scl unfold [Scale.a] only [P.σ.hS]
  have ale : P.σ.a ≤ 1 / 4 := by scl unfold [Scale.a] only [P.σ.hS]
  have rad : (P.s : ℝ) ≤ P.σ.S ^ 8 := by scl only [P.s_hi, P.σ.hS]
  have rad' : 1 / P.σ.a ≤ P.σ.S ^ 8 := by scl unfold [Scale.a] only [P.σ.hS]
  obtain ⟨j, hj⟩ := r.hub_grid
  obtain ⟨k, hk⟩ := r.pad_grid
  obtain ⟨e₁, first⟩ := Expansion.proved P.s_lo apos ale rad rad' (start_big P) j hj
  obtain ⟨e₂, outer⟩ := Expansion.proved P.s_lo apos ale rad rad' r.hub_big k hk

  obtain ⟨e₃, med⟩ := middle P r.pad_lo r.pad_le
  refine ⟨r.pad, e₁ + e₂ + e₃, r.pad_lo, r.pad_hi, ?_⟩
  have huge : ∀ᶠ q : ℕ in atTop, exp (P.H^2) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [huge, first, outer] with q hq h₁ h₂
  intro T W y extra hex lo hi strong hsm
  obtain ⟨target, helpers, cong⟩ := hsm
  let C : Setup P :=
    { q := q, huge := hq, T := T, Tlo := lo, Thi := hi, W := W, strong := strong }
  obtain ⟨M⟩ := med C
  obtain ⟨m, hm, fm⟩ := h₁ W strong
  obtain ⟨n, hn, on⟩ := h₂ W strong
  have hy : ∀ j, Admissible P (fun i => y i j) := fun j =>
    ⟨target j, fun i h => helpers i h j, fun i h => cong i h j⟩
  obtain ⟨net, dv, size⟩ := realize r M fm on hy extra hex
  rw [pow_add, pow_add]
  exact ⟨net, dv, size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hn)))⟩

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportNetworkExistence

-- Runs.TransportInteger
section FileTransportInteger
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

lemma allowance_nonneg (P : ProbeParameters) (T : ℕ) (i : P.I) : 0 ≤ allowance P T i := by
  have hh := H_pos P
  have hs : 0 < P.σ.S := lt_of_lt_of_le (by norm_num) P.σ.hS
  unfold allowance Scale.zeta height
  split <;> positivity

lemma err_nonneg (P : ProbeParameters) : 0 ≤ error P := (exp_pos _).le

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {W : PacketSys (G P.s ℤ)}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}

def Buffered.close (b : Buffered P L T W y) : Network P T W y where
  start := b.start
  hub := b.hub
  D := b.D
  size_minus := b.size_minus
  size_plus := b.size_plus
  minus := b.minus
  plus := b.plus
  minus_even := b.minus_even
  plus_even := b.plus_even
  via := b.via
  leg i j := b.back * b.outward i j
  via_good := b.via_good
  leg_good i j := by
    have h := (b.outward_good i j).trans ((b.back_good i).leftTranslate (central P.s (y i j)))
    simp_rw [← central_comm]
    exact h.mono (show _ ≤ allowance P T i by linarith only [allowance_nonneg P T i])
      (show _ ≤ error P by linarith only [err_nonneg P])
  leg_cong i hi j := by rw [red_mul, red_mul, b.outward_cong i hi j]

theorem networks_exist : NetworksExist := by
  intro P
  obtain ⟨_, e, _, _, h⟩ := buffered_networks P
  refine ⟨e, ?_⟩
  filter_upwards [h] with q hq
  intro T W y hT hT' str h₁ h₂ h₃
  obtain ⟨b, _, hb⟩ := hq T W y 1 one_pos hT hT' str ⟨h₁, h₂, h₃⟩
  rw [one_mul] at hb
  exact ⟨b.close, hb⟩

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportInteger

-- Runs.TransportSplice
section FileTransportSplice
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (red red_mul)

abbrev castMask (K : Type) [Field K] {s : ℕ} (u : G s ℤ) : G s (𝓞 K) :=
  Unitriangular.map (Int.castRingHom _) u

abbrev castMatrix (K : Type) [Field K] {D : Type} (U : Matrix D D ℤ) :
    Matrix D D (𝓞 K) := U.map (Int.castRingHom _)

lemma castMatrix_map {K : Type} [Field K] {D : Type} {m : ℕ}
    (φ : 𝓞 K →+* ZMod m) (U : Matrix D D ℤ) :
    (castMatrix K U).map φ = red m U := by
  ext i j
  simp [red]

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {W : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] [CharZero K]

namespace Buffered

variable (b : Buffered P L T W.onInt y) (i : P.I) (j : P.Target × Fin P.σ.n)

def Ready (z : 𝓞 K) (U : Matrix b.D b.D (𝓞 K)) : Prop :=
  Good K W (fun d => castMask K (b.plus d).val)
    (fun d => castMask K (b.plus d).val * central P.s z) U
    (allowance P T i) (error P)

def Middle (z : 𝓞 K) (V : Matrix b.D b.D (𝓞 K)) : Prop :=
  Good K W (fun d => central P.s (y i j : 𝓞 K) * castMask K (b.buffer d).val)
    (fun d => central P.s z * castMask K (b.buffer d).val)
    V (allowance P T i / 2) (error P / 2)

def join (V : Matrix b.D b.D (𝓞 K)) : Matrix b.D b.D (𝓞 K) :=
  castMatrix K b.back * (V * castMatrix K (b.outward i j))

theorem join_ready {z : 𝓞 K} {V : Matrix b.D b.D (𝓞 K)} (h : b.Middle i j z V) :
    b.Ready i z (b.join i j V) := by
  have hf := Good.of_int K (𝓞 K) (b.outward_good i j)
  have hr := (Good.of_int K (𝓞 K) (b.back_good i)).leftTranslate (central P.s z)
  simp only [Function.comp_def, map_mul, map_central, Int.coe_castRingHom] at hf
  unfold Middle at h
  have r := (hf.trans h).trans hr
  unfold Ready
  simp_rw [← central_comm]
  apply r.mono
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

omit [CharZero K] in
theorem join_cong (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    {V : Matrix b.D b.D (𝓞 K)} (hV : V.map φ = 1) :
    (b.join i j V).map φ = red (P.prime i ^ P.prec T) (b.close.leg P.star j) := by
  rw [join, Matrix.map_mul, Matrix.map_mul, castMatrix_map, castMatrix_map, hV,
    one_mul, b.outward_cong i hi j]
  exact (red_mul _ _ _).symm

theorem ready_int :
    b.Ready i (y i j : 𝓞 K) (castMatrix K (b.close.leg i j)) := by
  have h := Good.of_int K (𝓞 K) (b.close.leg_good i j)
  unfold Ready
  simpa only [Function.comp_def, map_mul, map_central, Int.coe_castRingHom] using! h

end Buffered

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportSplice

-- Runs.TransportFamily
section FileTransportFamily
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (discrepancy)
open OAI.NumberTheory.ABC.Witt (W)

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

structure Family (z : P.I → P.Target × Fin P.σ.n → 𝓞 K) where
  leg : P.I → P.Target × Fin P.σ.n → Matrix b.D b.D (𝓞 K)
  good (i j) : b.Ready i (z i j) (leg i j)
  at_star (j) : leg P.star j = castMatrix K (b.close.leg P.star j)

variable {b} {z : P.I → P.Target × Fin P.σ.n → 𝓞 K}

namespace Family

variable (A : b.Family z)

def ofInt [CharZero K] (b : Buffered P L T Q.onInt y) :
    b.Family (fun i j => (y i j : 𝓞 K)) where
  leg i j := castMatrix K (b.close.leg i j)
  good := b.ready_int
  at_star _ := rfl

def total (i : P.I) (j : P.Target × Fin P.σ.n) : Matrix b.D b.D (𝓞 K) :=
  A.leg i j * castMatrix K b.via

theorem via_good [CharZero K] (b : Buffered P L T Q.onInt y) (i : P.I) :
    Good K Q (fun d => castMask K (b.minus d).val) (fun d => castMask K (b.plus d).val)
      (castMatrix K b.via) (allowance P T i) (exp (-P.σ.lam * P.σ.B)) :=
  Good.of_int K (𝓞 K) (b.via_good i)

variable [CharZero K]

theorem total_good (i : P.I) (j : P.Target × Fin P.σ.n) :
    Good K Q (fun d => castMask K (b.minus d).val)
      (fun d => castMask K (b.plus d).val * central P.s (z i j))
      (A.total i j) (2 * allowance P T i)
      (exp (-P.σ.lam * P.σ.B) + error P) := by
  rw [two_mul]
  exact (via_good b i).trans (A.good i j)

theorem det_ne (i : P.I) (j : P.Target × Fin P.σ.n) : (A.total i j).det ≠ 0 :=
  (A.total_good i j).det_ne

theorem row (i : P.I) (j : P.Target × Fin P.σ.n) :
    RowCost K (A.total i j) (2 * allowance P T i) :=
  (A.total_good i j).row

theorem entry (i : P.I) (j : P.Target × Fin P.σ.n) (v : InfinitePlace K) (u w : b.D) :
    v ((A.total i j u w : 𝓞 K) : K) ≤ exp (2 * allowance P T i) :=
  (A.row i j).entry_le v u w

theorem split {I : Type} [Finite I] (a : I → P.I) (t : I → P.Target) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
      HasSplit P.σ.lam P.σ.kappa P.σ.B (n := P.σ.n)
        (fun i j => discrepancy
          ((Q p).F ∘ (fun u => Unitriangular.map φ (castMask K (b.minus u).val)))
          ((Q p).F ∘ (fun u => Unitriangular.map φ
            (castMask K (b.plus u).val * central P.s (z (a i) (t i, j)))))
          ((A.total (a i) (t i, j)).map (W.base.comp φ))) := by
  have g (i : I) (j : Fin P.σ.n) := A.good (a i) (t i, j)
  unfold Ready at g
  filter_upwards [(via_good (K := K) b P.star).eventually_leaks,
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (g i j).eventually_leaks] with p hv hl
  intro inst φ
  have h := hv φ
  have k := fun i j => hl i j φ
  simp only [total, Matrix.map_mul]
  exact FiniteObstruction.split_of_leaks h k

end Family
end Buffered

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFamily

-- Runs.TransportSent
section FileTransportSent
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (red red_mul)
open OAI.NumberTheory.ABC.Witt (W)

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

def goal (j : P.Target × Fin P.σ.n) := b.back * b.outward P.star j * b.via

def Sent (i : P.I) (j : P.Target × Fin P.σ.n) (z : 𝓞 K)
    (E : 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ U, b.Ready i z U ∧
    ∀ u v, E ((U * castMatrix K b.via) u v) ((b.goal j u v : ℤ) : 𝓞 K)

variable {b} {z : P.I → P.Target × Fin P.σ.n → 𝓞 K}

theorem assemble [CharZero K]
    (E : P.I → 𝓞 K → 𝓞 K → Prop)
    (hstar : ∀ j, z P.star j = (y P.star j : 𝓞 K))
    (h : ∀ i, i ≠ P.star → ∀ j, b.Sent i j (z i j) (E i)) :
    ∃ A : b.Family z, ∀ i, i ≠ P.star → ∀ j u v,
      E i (A.total i j u v) (A.total P.star j u v) := by
  have h' (i : P.I) (j : P.Target × Fin P.σ.n) :
      ∃ U, b.Ready i (z i j) U ∧
      (i = P.star → U = castMatrix K (b.close.leg P.star j)) ∧
      (i ≠ P.star → ∀ u v, E i ((U * castMatrix K b.via) u v) ((b.goal j u v : ℤ) : 𝓞 K)) := by
    by_cases hi : i = P.star
    · subst i
      rw [hstar]
      exact ⟨_, b.ready_int _ j, fun _ => rfl, fun hh => (hh rfl).elim⟩
    obtain ⟨U, hg, he⟩ := h i hi j
    exact ⟨U, hg, fun h0 => (hi h0).elim, fun _ => he⟩
  choose U hg h0 he using h'
  let A : b.Family z := ⟨U, hg, fun j => h0 _ j rfl⟩
  refine ⟨A, ?_⟩
  intro i hi j u v
  have htotal : A.total P.star j = castMatrix K (b.goal j) := by
    rw [Family.total, A.at_star, goal, castMatrix, castMatrix, castMatrix, Matrix.map_mul]
    rfl
  rw [htotal]
  exact he i j hi u v

variable {i : P.I} {j : P.Target × Fin P.σ.n} {E : 𝓞 K → 𝓞 K → Prop}

theorem sent_of_red
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v)
    {z' : 𝓞 K} {U : Matrix b.D b.D (𝓞 K)}
    (ready : b.Ready i z' U)
    (same : U.map φ = red (P.prime i ^ P.prec T) (b.close.leg P.star j)) :
    b.Sent i j z' E := by
  refine ⟨U, ready, ?_⟩
  intro u v
  apply he
  have eq : (U * castMatrix K b.via).map φ = (castMatrix K (b.goal j)).map φ := by
    rw [Matrix.map_mul, same, castMatrix_map, castMatrix_map, goal, red_mul]
    rfl
  exact congrArg (fun A => A u v) eq

theorem sent_integer [CharZero K] (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v) :
    b.Sent i j (y i j : 𝓞 K) E :=
  sent_of_red φ he (b.ready_int i j) ((castMatrix_map _ _).trans (b.close.leg_cong i hi j))

theorem sent_middle [CharZero K] (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v)
    {z' : 𝓞 K} {V : Matrix b.D b.D (𝓞 K)}
    (hv : b.Middle i j z' V) (hV : V.map φ = 1) :
    b.Sent i j z' E :=
  sent_of_red φ he (b.join_ready i j hv) (b.join_cong i j hi φ hV)

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportSent
