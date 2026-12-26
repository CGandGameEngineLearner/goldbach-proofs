import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Group
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.PacketStrong
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Effective.Fold.Padding
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Scale
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxBoundary
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxMain
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxSpec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.EvenFibers
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Good
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.HermiteMain
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Match
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Matrix
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Obstruction.HighPrecisionTransport
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl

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

-- Runs.TransportProbeParameters
section FileTransportProbeParameters
section
noncomputable section

namespace Consecutive.IntegerProxy

open Real (exp log)

structure ProbeParameters where

  σ : OAI.NumberTheory.ABC.Scale

  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S

  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n

  H : ℝ
  H_lo : exp (exp σ.n) ≤ H

  Target : Type

  I : Type
  [decI : DecidableEq I]
  star : I

  prime : I → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_lo : ∀ i, i ≠ star → exp (3 * (σ.n * σ.B)) ≤ prime i
  prime_hi : ∀ i, i ≠ star → log (prime i) ≤ exp (-399 * (σ.n * σ.B)) * H

instance  (a : ProbeParameters) : DecidableEq a.I := a.decI

def ProbeParameters.X (P : ProbeParameters) : ℝ := P.σ.n * P.σ.B

def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-400 * P.X) * T⌋₊

end Consecutive.IntegerProxy
end
end
end FileTransportProbeParameters

-- Runs.TransportNetwork
section FileTransportNetwork
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

instance s_ne_zero : NeZero P.s :=
  ⟨ne_of_gt (lt_of_lt_of_le (by positivity) P.s_lo)⟩

def height (T : ℕ) (i : P.I) : ℝ :=
  if i = P.star then T * P.H else exp (-210 * P.X) * (T * P.H)

structure Network (T : ℕ) (W : PacketSys (G P.s ℤ)) (y : P.I → (P.Target × Fin P.σ.n) → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size_minus : log (Fintype.card (Box P.s start)) ≤ P.σ.B
  size_plus : log (Fintype.card (Box P.s hub)) ≤ P.σ.cmask * P.σ.B
  minus : D → Box P.s start
  plus : D → Box P.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : P.I → (P.Target × Fin P.σ.n) → Matrix D D ℤ
  via_good (i : P.I) :
    Good W (fun x => (minus x).val) (fun x => (plus x).val)
      via (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.lam * P.σ.B))
  leg_good (i j) :
    Good W (fun x => (plus x).val) (fun x => (plus x).val * central P.s (y i j))
      (leg i j) (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.kappa * P.σ.B))
  leg_cong (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (leg i j) =
    red (P.prime i ^ P.prec T) (leg P.star j)

instance {T W y} (a : Network P T W y) : Fintype a.D := a.fin
instance {T W y} (a : Network P T W y) : DecidableEq a.D := a.dec
instance {T W y} (a : Network P T W y) : Nonempty a.D := a.nonempty

def NetworksExist : Prop :=
  ∀ P : ProbeParameters, ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ)
    (W : PacketSys (G P.s ℤ)) (y : P.I → (P.Target × Fin P.σ.n) → ℤ),
    P.σ.gamma * P.σ.n * q ≤ T →
    (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
    W.Strong P.σ.a q →
    (∀ j, |(y P.star j : ℝ)| ≤ exp (3 * P.H / P.K)) →
    (∀ i, i ≠ P.star → ∀ j, |(y i j : ℝ)| ≤ exp (exp (-388 * P.X) * P.H)) →
    (∀ i, i ≠ P.star → ∀ j, (P.prime i : ℤ) ^ P.s ∣ y P.star j - y i j) →
      ∃ net : Network P T W y, Fintype.card net.D ≤ q ^ e

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportNetwork

-- Runs.TransportParameters
section FileTransportParameters
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

abbrev Mask := G P.s ℤ
abbrev Label := P.I

def span (a : ℝ) : ℝ := exp (-a * P.X) * P.H

structure Setup where
  q : ℕ
  huge : exp (P.H ^ 2) ≤ q
  T : ℕ
  Tlo : P.σ.gamma * P.σ.n * q ≤ T
  Thi : (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q
  W : PacketSys (Mask P)
  strong : W.Strong P.σ.a q

lemma digit_lower_bound : exp (P.σ.S ^ 280) ≤ P.K := by
  scl only [P.σ.hS, P.K_lo]

lemma n_le : (P.σ.n : ℝ) ≤ P.X := by
  scl unfold [ProbeParameters.X, Scale.B] only [P.σ.hS]

lemma K_le : P.K ≤ P.X := by scl only [P.n_lo, n_le P]

private lemma height_lower_bound : exp (10000 * P.X) ≤ P.H := by
  scl unfold [ProbeParameters.X, Scale.B] only [P.σ.hS, digit_lower_bound P, P.n_lo, P.H_lo]

lemma scale_bounds : 10 ^ 6 ≤ P.s ∧ (P.s : ℝ) ≤ P.σ.S ∧
    P.σ.S ^ 300 ≤ P.X ∧ exp (10000 * P.X) ≤ P.H :=
  ⟨P.s_lo, P.s_hi, by scl only [P.σ.hS, digit_lower_bound P, K_le P], height_lower_bound P⟩

lemma H_pos : 0 < P.H := (exp_pos _).trans_le (height_lower_bound P)

lemma span_pos (a : ℝ) : 0 < span P a := mul_pos (exp_pos _) (H_pos P)

lemma prime_bounds {i : Label P} (hi : i ≠ P.star) :
    0 < P.prime i ∧
    exp (3 * P.X) ≤ P.prime i ∧ log (P.prime i) ≤ span P 399 :=
  ⟨(P.prime_prime i hi).pos, P.prime_lo i hi, P.prime_hi i hi⟩

namespace Setup

variable {P} (C : Setup P)

def rate (i : Label P) : ℝ := P.σ.zeta * height P C.T i / (8 * P.σ.n)

def modulus (i : Label P) : ℕ := P.prime i ^ P.prec C.T

lemma q_pos : 0 < C.q :=
  Nat.cast_pos.mp ((exp_pos _).trans_le C.huge)

lemma precision_lo : 0 < P.prec C.T := by
  scl unfold [ProbeParameters.prec, Scale.gamma] only [scale_bounds P, C.Tlo, C.huge, P.σ.hn]

lemma precision_hi : (P.prec C.T : ℝ) ≤ exp (-9 * P.X) * C.q := by
  scl unfold [ProbeParameters.prec, Scale.gamma] only [scale_bounds P, n_le P, C.Thi]

lemma star_rate : exp (-P.σ.S) * P.H * C.q ≤ C.rate P.star := by
  rw [rate, height, ite_eq_left rfl]
  scl unfold [Scale.zeta, Scale.gamma] only [P.σ.hS, C.Tlo, P.σ.hn, H_pos P]

lemma rate_lo (i : Label P) : span P 220 * C.q ≤ C.rate i := by
  by_cases e : i = P.star
  · rw [e]
    scl unfold [span] only [C.star_rate, scale_bounds P]
  · rw [rate, height, ite_eq_right e]
    scl unfold [span, Scale.zeta, Scale.gamma] only [scale_bounds P, C.Tlo, P.σ.hn]

lemma rate_pos (i : Label P) : 0 < C.rate i :=
  (mul_pos (span_pos P _) (Nat.cast_pos.mpr C.q_pos)).trans_le (C.rate_lo i)

end Setup

variable {P} {ι : Type} [Fintype ι]

abbrev BoundedTransport (C : Setup P) (i : Label P) (x y : ι → Mask P) (R : Matrix ι ι ℤ) (d : ℝ) :=
  Good C.W x y R (d * C.rate i) d

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

theorem transport_mono (t : BoundedTransport C i x y R d) (h : d ≤ e) :
    BoundedTransport C i x y R e :=
  t.mono (mul_le_mul_of_nonneg_right h (C.rate_pos i).le) h

theorem transport_trans (t : BoundedTransport C i x y R d) (u : BoundedTransport C i y z S e) :
    BoundedTransport C i x z (S * R) (d + e) := by
  rw [BoundedTransport, add_mul]
  exact t.trans u

theorem transport_one [DecidableEq ι]
    (h : (Nat.card {j // x j ≠ y j} : ℝ) ≤ d * Fintype.card ι) :
    BoundedTransport C i x y 1 d := by
  have base := Good.one C.W h
  refine ⟨base.det_ne, fun j => ?_, base.leaks⟩
  have : Nonempty ι := ⟨j⟩
  have hd := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact base.row.mono (mul_nonneg hd (C.rate_pos i).le) j

lemma s_min (P : ProbeParameters) : 1000 ≤ P.s :=
  (by norm_num : 1000 ≤ 10 ^ 6).trans P.s_lo

lemma length_bound (P : ProbeParameters) :
    (wordLength P.s : ℝ) ≤ exp ((P.s : ℝ)^2) :=
  boxTheorems.wordLength_le (s_min P)

lemma card_box (C : Setup P) {L : ℝ} (h : (P.s : ℝ)^4 ≤ L) (h' : L ≤ P.H) :
    Fintype.card (Box P.s L) ≤ C.q := by
  scl only [scale_bounds P, C.huge, boxTheorems.log_card (s_min P) h, h']

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportParameters

-- Runs.TransportBuffered
section FileTransportBuffered
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

def allowance (T : ℕ) (i : P.I) : ℝ :=
  P.σ.zeta * height P T i / (8 * P.σ.n)

def error (P : ProbeParameters) := exp (-P.σ.kappa * P.σ.B)

structure Buffered (L : ℝ) (T : ℕ) (W : PacketSys (G P.s ℤ))
    (y : P.I → P.Target × Fin P.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size_minus : log (Fintype.card (Box P.s start)) ≤ P.σ.B
  size_plus : log (Fintype.card (Box P.s hub)) ≤ P.σ.cmask * P.σ.B
  minus : D → Box P.s start
  plus : D → Box P.s hub
  buffer : D → Box P.s L
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  buffer_even : EvenFibers buffer
  via : Matrix D D ℤ
  outward : P.I → P.Target × Fin P.σ.n → Matrix D D ℤ
  back : Matrix D D ℤ
  via_good (i : P.I) :
    Good W (fun x => (minus x).val) (fun x => (plus x).val)
      via (allowance P T i) (exp (-P.σ.lam * P.σ.B))
  outward_good (i j) :
    Good W (fun x => (plus x).val) (fun x => central P.s (y i j) * (buffer x).val)
      (outward i j) (allowance P T i / 4) (error P / 4)
  back_good (i : P.I) :
    Good W (fun x => (buffer x).val) (fun x => (plus x).val)
      back (allowance P T i / 4) (error P / 4)
  outward_cong (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (outward i j) =
    red (P.prime i ^ P.prec T) (outward P.star j)

instance {L T W y} (a : Buffered P L T W y) : Fintype a.D := a.fin
instance {L T W y} (a : Buffered P L T W y) : DecidableEq a.D := a.dec
instance {L T W y} (a : Buffered P L T W y) : Nonempty a.D := a.nonempty

structure Small (y : P.I → P.Target × Fin P.σ.n → ℤ) : Prop where
  target (j) : |(y P.star j : ℝ)| ≤ exp (3 * P.H / P.K)
  helper (i) (hi : i ≠ P.star) (j) : |(y i j : ℝ)| ≤ exp (exp (-388 * P.X) * P.H)
  congr (i) (hi : i ≠ P.star) (j) : (P.prime i : ℤ) ^ P.s ∣ y P.star j - y i j

def BufferedExist : Prop :=
  ∀ P : ProbeParameters, ∃ (L : ℝ) (e : ℕ), span P 300 ≤ L ∧ L ≤ 2 * span P 300 ∧
    ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ) (W : PacketSys (G P.s ℤ)) (y)
      (extra : ℕ), 0 < extra →
      P.σ.gamma * P.σ.n * q ≤ T →
      (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
      W.Strong P.σ.a q → Small P y →
      ∃ b : Buffered P L T W y, extra ∣ Fintype.card b.D ∧ Fintype.card b.D ≤ extra * q ^ e

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportBuffered

-- Runs.TransportIdentityCongruences
section FileTransportIdentityCongruences
section
namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

def IdentityTransport (C : Setup P) (a : Label P) (x y : ι → Mask P) (e : ℝ) : Prop :=
  OAI.NumberTheory.ABC.Effective.Fold.IdTrip C.W (C.modulus a) x y (e * C.rate a) e

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : BoundedTransport C a x y R e) (red_eq : red (C.modulus a) R = 1) : IdentityTransport C a x y e :=
  OAI.NumberTheory.ABC.Effective.Fold.IdTrip.mk good red_eq

theorem mono (t : IdentityTransport C a x y e) (he : e ≤ e') :
    IdentityTransport C a x y e' :=
  OAI.NumberTheory.ABC.Effective.Fold.IdTrip.mono t (mul_le_mul_of_nonneg_right he (C.rate_pos a).le) he

theorem trans (t : IdentityTransport C a x y e) (u : IdentityTransport C a y z e') :
    IdentityTransport C a x z (e + e') := by
  unfold IdentityTransport
  rw [add_mul]
  exact OAI.NumberTheory.ABC.Effective.Fold.IdTrip.trans t u

theorem reindex (t : IdentityTransport C a x y e) (f : κ ≃ ι) :
    IdentityTransport C a (x ∘ f) (y ∘ f) e :=
  OAI.NumberTheory.ABC.Effective.Fold.IdTrip.reindex t f

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ i, IdentityTransport C a (fun k => x (i, k)) (fun k => y (i, k)) e) :
    IdentityTransport C a x y e :=
  OAI.NumberTheory.ABC.Effective.Fold.IdTrip.batch t

theorem of_close (C : Setup P) (a : Label P)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdentityTransport C a x y e := by
  classical
  exact mk (transport_one close) (red_one _)

theorem refl (C : Setup P) (a : Label P) (x : ι → Mask P) :
    IdentityTransport C a x x 0 :=
  of_close C a (by simp)

theorem rematch (f : Mask P → Mask P) (m : Match x y e')
    (t : IdentityTransport C a y (f ∘ y) e) :
    IdentityTransport C a x (f ∘ x) (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdentityTransport C a ((f ∘ y) ∘ π) (f ∘ x) e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdentityTransport C a x (y ∘ π) e' := of_close C a hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  exact (there.trans (t.reindex π)).trans back

end IdentityTransport
end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportIdentityCongruences

-- Runs.TransportPadding
section FileTransportPadding
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduceHom)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

def delta (P : ProbeParameters) := exp (-P.X / 2)

variable {P : ProbeParameters}

structure Pad (C : Setup P) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box P.s L
  even : EvenFibers box
  card : Fintype.card I ≤ C.q ^ 3
  match_small {x : Mask P} : Tiny (span P 380) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (delta P)
  repair (i : Label P) (hi : i ≠ P.star) {x y : Mask P} :
    Tiny (span P 380) x → Tiny (span P 380) y →
    reduceHom P.s (P.prime i) x = reduceHom P.s (P.prime i) y →
    IdentityTransport C i (fun j => (box j).val * x) (fun j => (box j).val * y) (delta P)

instance {C : Setup P} {L} (a : Pad C L) : Fintype a.I := a.finite
instance {C : Setup P} {L} (a : Pad C L) : Nonempty a.I := a.nonempty

abbrev Pad.mask {C : Setup P} {L : ℝ} (b : Pad C L)
    (i : b.I) : Mask P :=
  (b.box i).val

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPadding

-- Runs.TransportFamilies
section FileTransportFamilies
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

def CongruentTransport (C : Setup P) (x y : Label P → ι → Mask P) (l : ℝ) : Prop :=
  ∃ R : Label P → Matrix ι ι ℤ, (∀ i, BoundedTransport C i (x i) (y i) (R i) l) ∧
    ∀ i, red (C.modulus i) (R i) = red (C.modulus i) (R P.star)

namespace CongruentTransport

variable {x y z : Label P → ι → Mask P} {l l' : ℝ}

theorem mk {R₀ : Matrix ι ι ℤ}
    (target : BoundedTransport C P.star (x P.star) (y P.star) R₀ l)
    (helper : ∀ i, i ≠ P.star → ∃ R, BoundedTransport C i (x i) (y i) R l ∧
      red (C.modulus i) R = red (C.modulus i) R₀) :
    CongruentTransport C x y l := by
  choose R h c using helper
  refine ⟨fun i => if hi : i = P.star then R₀ else R i hi, fun i => ?_, fun i => ?_⟩
  all_goals dsimp only
  · split
    · subst i; exact target
    · exact h i _
  · by_cases hi : i = P.star
    · subst i; rfl
    · rw [dite_eq_right hi, dite_eq_left rfl, c]

theorem mono (t : CongruentTransport C x y l) (hl : l ≤ l') :
    CongruentTransport C x y l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => transport_mono (g i) hl, c⟩

theorem trans (t : CongruentTransport C x y l) (u : CongruentTransport C y z l') :
    CongruentTransport C x z (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => transport_trans (g i) (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

theorem reindex (t : CongruentTransport C x y l) (e f : κ ≃ ι) :
    CongruentTransport C (fun i => x i ∘ e) (fun i => y i ∘ f) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

theorem batch_right {x y : Label P → ι × κ → Mask P}
    (t : ∀ k : κ, CongruentTransport C (fun i j => x i (j, k)) (fun i j => y i (j, k)) l) :
    CongruentTransport C x y l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

theorem batch {x y : Label P → ι × κ → Mask P}
    (t : ∀ j : ι, CongruentTransport C (fun i k => x i (j, k)) (fun i k => y i (j, k)) l) :
    CongruentTransport C x y l := by
  have u : CongruentTransport C (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

theorem of_trip {x y : ι → Mask P} {h : ℝ}
    (t : Trip C.W x y h l) (hh : ∀ i, h ≤ l * C.rate i) :
    CongruentTransport C (fun _ => x) (fun _ => y) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun i => g.mono (hh i) le_rfl, fun _ => rfl⟩

theorem of_match (C : Setup P) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Label P → A → Mask P) :
    CongruentTransport C (fun i => f i ∘ x) (fun i => f i ∘ y) l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : CongruentTransport C (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) l := by
    refine ⟨fun _ => 1, fun i => transport_one ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    change Nat.card ↥{j : ι | f i (x j) ≠ f i (y (e j))} ≤ Nat.card ↥{j : ι | x j ≠ y (e j)}
    apply Nat.card_mono (Set.toFinite {j : ι | x j ≠ y (e j)})
    intro j hj h
    exact hj (congrArg (f i) h)
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem leftTranslate (t : CongruentTransport C x y l) (a : Label P → Mask P) :
    CongruentTransport C (fun i j => a i * x i j) (fun i j => a i * y i j) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end CongruentTransport
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFamilies

-- Runs.TransportFoldableTransport
section FileTransportFoldableTransport
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

def encode (f : Label P → Mask P → B → Mask P) (u : Mask P) (x : ι → Mask P) :
    Label P → ι × B → Mask P :=
  fun i jb => f i (u * x jb.1) jb.2

structure FoldableTransport (C : Setup P)
    (f : Label P → Mask P → B → Mask P) (x y : ι → Mask P) (l : ℝ) : Prop where
  forward (u : Mask P) : CongruentTransport C (encode f u x) (encode f u y) l
  backward (u : Mask P) : CongruentTransport C (encode f u y) (encode f u x) l

namespace FoldableTransport

theorem mono (t : FoldableTransport C f x y l) (hl : l ≤ l') :
    FoldableTransport C f x y l' :=
  ⟨fun u => (t.forward u).mono hl, fun u => (t.backward u).mono hl⟩

theorem symm (t : FoldableTransport C f x y l) : FoldableTransport C f y x l :=
  ⟨t.backward, t.forward⟩

theorem trans (s : FoldableTransport C f x y l) (t : FoldableTransport C f y z l') :
    FoldableTransport C f x z (l + l') := by
  refine ⟨fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldableTransport C f x y l) (e d : κ ≃ ι) :
    FoldableTransport C f (x ∘ e) (y ∘ d) l :=
  ⟨fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

private lemma batch_encoded {x y : ι × κ → Mask P} {u : Mask P}
    (t : ∀ j : ι, CongruentTransport C
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) l) :
    CongruentTransport C (encode f u x) (encode f u y) l := by
  let e := Equiv.prodAssoc ι κ B
  have v : CongruentTransport C
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) l :=
    CongruentTransport.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ j : ι, FoldableTransport C f (fun k => x (j, k)) (fun k => y (j, k)) l) :
    FoldableTransport C f x y l :=
  ⟨fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

theorem of_match (hm : Match x y l) : FoldableTransport C f x y l :=
  ⟨fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm
     (fun i g => f i (u * g) b),
   fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm.symm
     (fun i g => f i (u * g) b)⟩

theorem leftTranslate (t : FoldableTransport C f x y l) (a : Mask P) :
    FoldableTransport C f (fun j => a * x j) (fun j => a * y j) l := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

theorem refl : FoldableTransport C f x x 0 :=
  of_match ⟨.refl _, by simp⟩

theorem batch_right {x y : ι × κ → Mask P}
    (t : ∀ k : κ, FoldableTransport C f (fun j => x (j, k)) (fun j => y (j, k)) l) :
    FoldableTransport C f x y l := by
  have u : FoldableTransport C f (x ∘ Prod.swap) (y ∘ Prod.swap) l := batch t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

theorem replicate (t : FoldableTransport C f x y l)
    {p : κ → ι} (hp : EvenFibers p) :
    FoldableTransport C f (x ∘ p) (y ∘ p) l := by
  obtain ⟨e, he⟩ := hp.exists_prod
  have u : FoldableTransport C f
      (x ∘ (Prod.fst : ι × Fin (Fintype.card κ / Fintype.card ι) → ι)) (y ∘ Prod.fst) l :=
    batch_right fun _ => t
  simpa only [Function.comp_def, he] using u.reindex e e

theorem align {p q : κ → ι} (hp : EvenFibers p) (hq : EvenFibers q) :
    FoldableTransport C f (x ∘ p) (x ∘ q) 0 := by
  obtain ⟨e, he⟩ := hp.exists_perm hq
  exact of_match ⟨e, by simp [he]⟩

end FoldableTransport
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFoldableTransport

-- Runs.TransportSmallMasks
section FileTransportSmallMasks
section
namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

lemma tiny_box (x : Box P.s (span P 387)) : Tiny (span P 385) x.val := by
  apply Tiny.of_entry (span_pos P _).le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (Real.exp_le_exp.mpr ?_)
  scl unfold [span] only [scale_bounds P, r.step_le]

lemma small_mod {i : Label P} (hi : i ≠ P.star) (z : ℤ) :
    |((z % (P.prime i ^ P.s : ℕ) : ℤ) : ℝ)| ≤ exp (span P 385) := by
  have h : 0 < ((P.prime i ^ P.s : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (prime_bounds P hi).1 P.s
  have lt := (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans (Int.emod_lt_of_pos z h).le
  scl unfold [span] only [scale_bounds P, prime_bounds P hi, lt]

lemma tiny_reduce {i : Label P} (hi : i ≠ P.star) (x : Mask P) :
    Tiny (span P 385) (reduce (P.prime i) x) := by
  apply Tiny.of_entry (span_pos P _).le
  intro r
  rw [reduce, entry_ofEntry]
  exact small_mod P hi _

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportSmallMasks

-- Runs.TransportPadOps
section FileTransportPadOps
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

def FitsLabel (x : Label P → Mask P) : Prop :=
  ∀ i, i ≠ P.star → Tiny (span P 380) (x i) ∧
    reduceHom P.s (P.prime i) (x i) = reduceHom P.s (P.prime i) (x P.star)

def rep (x : Mask P) (i : Label P) : Mask P :=
  if i = P.star then x else reduce (P.prime i) x

lemma rep_star (x : Mask P) : rep x P.star = x := ite_eq_left rfl

lemma fits_rep (x : Mask P) : FitsLabel (rep x) := by
  intro i hi
  rw [rep_star, rep, ite_eq_right hi]
  exact ⟨(tiny_reduce P hi x).mono (by scl unfold [span] only [scale_bounds P]),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad C L)

def enc (i : Label P) (x : Mask P) (j : b.I) : Mask P :=
  b.mask j * rep x i

variable {x y : Label P → Mask P}

private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x P.star = y P.star) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (delta P) := by
  classical
  refine CongruentTransport.mk (transport_one ?_) ?_
  · simp [h]
    unfold delta
    positivity
  · intro i hi
    obtain ⟨R, good, eq⟩ := b.repair i hi (hx i hi).1 (hy i hi).1
      (by rw [(hx i hi).2, (hy i hi).2, h])
    exact ⟨R, good, eq.trans (red_one _).symm⟩

theorem to_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.enc i (x P.star) j)
      (delta P) :=
  b.amendment hx (fits_rep (x P.star)) (rep_star _).symm

theorem of_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.enc i (x P.star) j) (fun i j => b.mask j * x i)
      (delta P) :=
  b.amendment (fits_rep (x P.star)) hx (rep_star _)

end Pad
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPadOps

-- Runs.TransportPaddedPath
section FileTransportPaddedPath
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

structure Admissible (P : ProbeParameters) (y : Label P → ℤ) : Prop where
  star : |(y P.star : ℝ)| ≤ exp (3 * P.H / P.K)
  small : ∀ i, i ≠ P.star → |(y i : ℝ)| ≤ exp (span P 388)
  cong : ∀ i, i ≠ P.star → (P.prime i : ℤ)^P.s ∣ y P.star - y i

def connFee (P : ProbeParameters) : ℝ :=
  delta P + delta P

private theorem Pad.start {x : Mask P} (hx : Tiny (span P 380) x) :
    CongruentTransport C (fun _ => b.mask) (fun i => b.enc i x)
      (connFee P) := by
  have hx' : FitsLabel (P := P) (fun _ => x) := fun _ _ => ⟨hx, rfl⟩
  exact (CongruentTransport.of_match C (b.match_small hx) (fun _ => id)).trans
    (b.to_enc (x := fun _ => x) hx')

variable (y : Label P → ℤ)

private theorem Pad.stop {x : Mask P} (hx : Tiny (span P 380) x)
    (h : FitsLabel (fun i => central P.s (y i) * x)) :
    CongruentTransport C (fun i => b.enc i (central P.s (y P.star) * x))
      (fun i j => central P.s (y i) * b.mask j) (connFee P) := by
  refine (b.of_enc (x := fun i => central P.s (y i) * x) h).trans (l' := delta P) ?_

  have comm (i) (u : Mask P) :
      u * (central P.s (y i) * x) = central P.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact CongruentTransport.of_match C (b.match_small hx).symm (fun i u => central P.s (y i) * u)

variable (hy : Admissible P y)
include hy

private lemma fits_central {x : Mask P} (hx : Tiny (span P 385) x) :
    FitsLabel (fun i => central P.s (y i) * x) := by
  intro i hi
  refine ⟨((Tiny.central (span_pos P _).le (hy.small i hi)).mul hx).mono
    (by scl unfold [span] only [scale_bounds P]), ?_⟩
  have he : (y P.star : ZMod (P.prime i ^ P.s)) = y i := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact hy.cong i hi
  simp only [map_mul, reduceHom_central, he]

theorem Pad.wrap {J : Type} [Fintype J] {x : J → Mask P} (hx : ∀ j, Tiny (span P 385) (x j))
    {l : ℝ}
    (t : FoldableTransport C b.enc x (fun j => central P.s (y P.star) * x j) l) :
    CongruentTransport C (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central P.s (y i) * b.mask j.2)
      (connFee P + l + connFee P) := by
  have hx' j : Tiny (span P 380) (x j) := (hx j).mono (by scl unfold [span] only [scale_bounds P])
  have path := FoldableTransport.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (CongruentTransport.trans ?_ path).trans ?_
  · exact CongruentTransport.batch fun j => b.start (x := x j) (hx' j)
  · exact CongruentTransport.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y hy (x := x j) (hx j))

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPaddedPath

-- Runs.TransportHermiteCost
section FileTransportHermiteCost
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section
def InterpolationScale (P : ProbeParameters) (f : ℝ) : Prop :=
  exp (-P.X / 5) ≤ f ∧ f ≤ exp (-(P.σ.S ^ 230))

variable {P : ProbeParameters}

structure SamplingPattern (C : Setup P) (f : ℝ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  [nonempty : Nonempty J]
  card : Fintype.card J ≤ C.q ^ 2
  node : J → ℤ
  small (j : J) : |(node j : ℝ)| ≤ exp (3 * P.X)
  mat : ℤ → Matrix J J ℤ
  star (k : Fin P.s) (g : Mask P) (t : ℤ) :
    |(t : ℝ)| ≤ exp (f ^ 100 * P.H) →
      BoundedTransport C P.star
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) (mat t) (f ^ 4)
  helper (i : Label P) (hi : i ≠ P.star)
      (k : Fin P.s) (g : Mask P) (t₀ t : ℤ) {R₀ : Matrix J J ℤ} :
    |(t : ℝ)| ≤ exp (span P 360) →
    (P.prime i : ℤ) ∣ t₀ - t →
    (R₀ = mat t₀ ∨ t₀ = 0 ∧ R₀ = 1) →
      ∃ R, BoundedTransport C i
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) R (f ^ 4) ∧
      red (C.modulus i) R = red (C.modulus i) R₀

instance {C : Setup P} {f} (a : SamplingPattern C f) : Fintype a.J := a.fin
instance {C : Setup P} {f} (a : SamplingPattern C f) : DecidableEq a.J := a.dec
instance {C : Setup P} {f} (a : SamplingPattern C f) : Nonempty a.J := a.nonempty

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

private def Count (C : Setup P) (f : ℝ) (m ν : ℕ) : Prop :=
  10 / f ^ 10 ≤ m ∧ (m : ℝ) ≤ 20 / f ^ 10 ∧
  f ^ 5 * C.q / 2 ≤ ν ∧ (ν : ℝ) ≤ f ^ 5 * C.q

private lemma counts (C : Setup P) (hf : InterpolationScale P f) : ∃ m ν, Count C f m ν := by
  refine ⟨⌈10 / f ^ 10⌉₊, ⌊f ^ 5 * C.q⌋₊, Nat.le_ceil _, ?_, ?_, ?_⟩
  · scl unfold [InterpolationScale] only [scale_bounds P, hf]
  · scl unfold [InterpolationScale] only [scale_bounds P, C.huge, hf]
  · exact Nat.floor_le (by have := (exp_pos _).trans_le hf.1; positivity)

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

private lemma fits : Fits P.s P.σ.a (f ^ 5) C.q m ν := by
  refine ⟨pow_pos ((exp_pos _).trans_le hf.1) _, ?_, ?_, hc.2.2.2, ?_⟩
  · scl unfold [Scale.a] only [scale_bounds P, hf.2, (exp_pos _).trans_le hf.1]
  · scl only [scale_bounds P, C.huge, hf.1]
  · scl unfold [Count, Scale.a] only [scale_bounds P, (exp_pos _).trans_le hf.1, hc, C.q_pos]

private def price (m ν : ℕ) (t : ℤ) :=
  10 * (m : ℝ) * ν * log (2 + m + |(t : ℝ)|)

private def leak (P : ProbeParameters) (f : ℝ) :=
  10 * (P.s : ℝ)^3 * f ^ 5 / P.σ.a

private lemma ordinary (k : Fin P.s) (g : Mask P) (t : ℤ) :
    Good C.W
      (fun j : Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val)) (matrix t)
      (price m ν t) (leak P f) :=
  (fits hf hc).good C.W C.strong k g t

private lemma size : 0 < m ∧ 0 < ν ∧ (m : ℝ) ≤ exp (3 * P.X) := by
  scl unfold [Count] only [scale_bounds P, hf.1, hc, C.q_pos]

private lemma card : Fintype.card (Slot m ν) ≤ C.q ^ 2 := by
  simp only [Slot, Fintype.card_prod, Fintype.card_fin]
  scl unfold [Count] only [scale_bounds P, hf.1, hc, C.huge]

private lemma price_bound (t : ℤ) {D : ℝ} (h : 100 * P.X ≤ D) (ht : |(t : ℝ)| ≤ exp D) :
    price m ν t ≤ 1000 / f ^ 5 * C.q * D := by
  have hD : 0 < D := by scl only [scale_bounds P, h]
  have : log (2 + m + |(t : ℝ)|) ≤ 2 * D := by
    scl only [scale_bounds P, h, ht, (size hf hc).2.2]
  scl unfold [price, Count] only [(exp_pos _).trans_le hf.1, hc, this, C.q_pos, hD]

private lemma star_price (t : ℤ) (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    price m ν t ≤ f ^ 4 * C.rate P.star := by
  refine (price_bound hf hc t ?size ht).trans ?_
  case size => scl only [scale_bounds P, hf.1]
  scl unfold [InterpolationScale] only [scale_bounds P, hf, C.q_pos, C.star_rate]

omit hc in
private lemma leak_le : leak P f ≤ f ^ 4 / 2 := by
  scl unfold [leak, Scale.a] only [scale_bounds P, (exp_pos _).trans_le hf.1, hf.2]

private lemma large {i : Label P} (hi : i ≠ P.star) :
    m ≤ P.prime i := by
  exact_mod_cast ((size hf hc).2.2.trans (prime_bounds P hi).2.1)

private lemma helper_price {i : Label P} (hi : i ≠ P.star)
    (t : ℤ) (ht : |(t : ℝ)| ≤ exp (span P 360)) :
    price m ν t + (log m + log ν + P.prec C.T * log (P.prime i)) ≤ f ^ 4 * C.rate i := by
  have : price m ν t ≤ span P 350 * C.q := by
    refine (price_bound hf hc t ?size ht).trans ?_
    case size => scl unfold [span] only [scale_bounds P]
    scl unfold [span] only [scale_bounds P, hf.1, C.q_pos]
  have logs : log m + log ν ≤ span P 350 * C.q := by
    have card' := card hf hc
    simp only [Slot, Fintype.card_prod, Fintype.card_fin] at card'
    scl unfold [span] only [scale_bounds P, card', size hf hc, C.q_pos]
  have p : P.prec C.T * log (P.prime i) ≤ span P 350 * C.q := by
    scl unfold [span] only [scale_bounds P, C.precision_hi, (prime_bounds P hi).2.2, C.q_pos]
  refine (add_le_add this (add_le_add logs p)).trans ?_
  scl unfold [span] only [scale_bounds P, C.rate_lo i, hf.1, C.q_pos]

private def ratio (P : ProbeParameters) := (8 * (P.s : ℝ)^2 / P.σ.a)^(P.s^3 : ℕ)

private lemma helper_leak :
    leak P f + ratio P * P.prec C.T / ν ≤ f ^ 4 := by
  have dim : 0 < ratio P ∧ ratio P ≤ exp P.X := by
    scl unfold [ratio, Scale.a] only [scale_bounds P]
  have excess : ratio P * P.prec C.T / ν ≤ f ^ 4 / 2 := by
    scl only [scale_bounds P, dim, hf.1, hc.2.2.1, C.precision_hi, C.q_pos]
  exact (add_le_add (leak_le hf) excess).trans (add_halves _).le

omit hf hc

theorem exists_samplingPattern (C : Setup P) (hf : InterpolationScale P f) :
    Nonempty (SamplingPattern C f) := by
  obtain ⟨m, ν, hc⟩ := counts C hf
  obtain ⟨hm, hν, small⟩ := size hf hc
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero ν := ⟨hν.ne'⟩
  refine ⟨{
    J := Slot m ν
    card := card hf hc
    node := fun j => j.1.val
    small := fun j => by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans small
    mat := matrix
    star := fun k g t ht => (ordinary hf hc k g t).mono (star_price hf hc t ht)
      ((leak_le hf).trans (half_le_self (pow_nonneg ((exp_pos _).trans_le hf.1).le 4)))
    helper := ?_
  }⟩
  intro i hi k g t₀ t R₀ ht hd target
  obtain ⟨R, good, cong⟩ := OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision.correct hm hν C.precision_lo
    (P.prime_prime i hi) (large hf hc hi) (D := ratio P) (fun p _ => (C.strong p).dim)
    (fun j => g * simple k (t + j.val)) (ordinary hf hc k g t) hd target
  exact ⟨R, good.mono (helper_price hf hc hi t ht) (helper_leak hf hc), cong⟩

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportHermiteCost

-- Runs.TransportElementaryTransport
section FileTransportElementaryTransport
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport.Pad

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

private def shift (t : ℤ) (i : Label P) : ℤ :=
  if i = P.star then t else t % (P.prime i ^ P.s : ℕ)

private lemma shift_zero (i : Label P) : shift 0 i = 0 := by simp [shift]

private lemma shift_star (t : ℤ) : shift t P.star = t := ite_eq_left rfl

private lemma small_shift (t : ℤ) {i : Label P} (hi : i ≠ P.star) :
    |(shift t i : ℝ)| ≤ exp (span P 385) := by
  rw [shift, ite_eq_right hi]
  exact small_mod P hi t

private def point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) (i : Label P) :
    Mask P :=
  rep g i * simple k (shift t i + A.node j)

private lemma fits_point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) :
    FitsLabel (point A g k t j) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · have bound : |((shift t i + A.node j : ℤ) : ℝ)| ≤ exp (span P 383) := by
      rw [Int.cast_add]
      refine (abs_add_le ..).trans ?_
      scl unfold [span] only [scale_bounds P, A.small j, small_shift t hi]
    rw [point, rep, ite_eq_right hi]
    refine ((tiny_reduce P hi g).mul (Tiny.simple k (span_pos P _).le bound)).mono ?_
    scl unfold [span] only [scale_bounds P]
  · simp only [point, shift, rep, ite_eq_right hi, ite_eq_left, map_mul,
      reduceHom_reduce, reduceHom_simple, Int.cast_add, ZMod.intCast_mod]

private lemma raw (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i j => point A g k 0 j i)
      (fun i j => point A g k t j i)
      (f ^ 4) := by
  simp only [point, shift_zero, zero_add]
  refine CongruentTransport.mk (R₀ := A.mat t) ?_ ?_
  · simpa only [rep_star, shift_star] using A.star k g t ht
  · intro i hi
    refine A.helper i hi k (rep g i) t (shift t i) ?_ ?_ (.inl rfl)
    · scl unfold [span] only [scale_bounds P, small_shift t hi]
    · rw [shift, ite_eq_right hi]
      exact dvd_trans (b := ((P.prime i ^ P.s : ℕ) : ℤ))
        (by exact_mod_cast dvd_pow_self (P.prime i) (NeZero.ne P.s))
        (by exact Int.dvd_self_sub_emod ..)

private lemma padded (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i (jb : A.J × b.I) => b.enc i (point A g k 0 jb.1 P.star) jb.2)
      (fun i jb => b.enc i (point A g k t jb.1 P.star) jb.2)
      (delta P + f ^ 4 + delta P) := by
  let dst (t : ℤ) (i : Label P) (jb : A.J × b.I) :=
    b.mask jb.2 * point A g k t jb.1 i
  have along : CongruentTransport C (dst 0) (dst t) (f ^ 4) :=
    .batch_right fun v => (raw A g k t ht).leftTranslate (fun _ => b.mask v)
  refine (CongruentTransport.trans ?_ along).trans ?_
  · exact .batch fun j => b.of_enc (x := point A g k 0 j) (fits_point A g k 0 j)
  · exact .batch fun j => b.to_enc (x := point A g k t j) (fits_point A g k t j)

theorem move (k : Fin P.s) (g : Mask P) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    FoldableTransport C b.enc
      (fun j => g * simple k (A.node j))
      (fun j => g * simple k t * simple k (A.node j))
      (delta P + f ^ 4 + delta P) := by
  constructor
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, simple_add]
      using padded b A (u * g) k t ht
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, ← simple_add, add_neg_cancel_left]
      using padded b A (u * g * simple k t) k (-t) (by simpa using ht)

end Consecutive.IntegerProxy.PrimeTransport.Pad
end
end FileTransportElementaryTransport

-- Runs.TransportSchedule
section FileTransportSchedule
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

theorem cross {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = level P.s u t) ∧ x ≤ v ∧ v ≤ 2 * x := by

  let r := 1 + 1 / (8 * (P.s : ℝ))
  have hr : 1 < r ∧ r ≤ 2 := by scl unfold [r] only [P.s_lo]
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr.1
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := zero_le_one.trans hr.1.le
  exact mul_le_mul hr.2 ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

def Range (u : ℝ) : Prop :=
  span P 387 ≤ u ∧ u ≤ 20 * P.H / P.K

def costBound (u : ℝ) : ℝ :=
  exp (log (u / P.H) / 10000)

lemma costBound_pos (u : ℝ) : 0 < costBound P u := exp_pos _

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

lemma pos : 0 < u := (span_pos P _).trans_le h.1

lemma large : (P.s : ℝ)^4 ≤ u := by
  scl unfold [span] only [scale_bounds P, h.1]

lemma upper : u ≤ P.H := by
  scl only [scale_bounds P, digit_lower_bound P, h.2]

lemma offsets : exp (3 * P.X) ≤ exp (u / 4) := by
  scl unfold [span] only [scale_bounds P, h.1]

lemma le_costBound : exp (-P.X / 20) ≤ costBound P u := by
  scl unfold [span, costBound] only [scale_bounds P, h.1]

lemma admissible : InterpolationScale P (costBound P u) := by
  constructor
  · scl only [scale_bounds P, h.le_costBound]
  · scl unfold [costBound] only [scale_bounds P, digit_lower_bound P, h.pos, h.2]

lemma shift : exp (2 * u) ≤ exp (costBound P u ^ 100 * P.H) := by
  scl unfold [costBound] only [scale_bounds P, h.pos, h.admissible.2]

lemma strip_le : strip P.s u ≤ delta P := by
  scl unfold [strip, delta, span] only [scale_bounds P, h.1]

lemma budget :
    wordLength P.s *
      (strip P.s u + (delta P + costBound P u ^ 4 + delta P) + strip P.s u)
      + strip P.s u ≤ costBound P u ^ 2 := by
  have : 0 < strip P.s u := exp_pos _
  scl unfold [delta] only [scale_bounds P, length_bound P, h.le_costBound, h.admissible.2,
    h.strip_le, this]

lemma growth :
    costBound P u + costBound P u ^ 2 ≤ costBound P ((1 + 1 / (8 * P.s)) * u) := by
  let r := 1 + 1 / (8 * (P.s : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hlog : costBound P u ≤ log r / 10000 := by
    have key : 1 / (8 * (P.s : ℝ)) / r ≤ log r := by
      rw [show 1 / (8 * (P.s : ℝ)) = r - 1 from (add_sub_cancel_left _ _).symm,
        sub_div, div_self hr.ne', one_div]
      exact one_sub_inv_le_log_of_pos hr
    scl unfold [r] only [scale_bounds P, h.admissible.2, key]
  have eq : costBound P (r * u) = exp (log r / 10000) * costBound P u := by
    rw [costBound, mul_div_assoc, log_mul hr.ne' (div_pos h.pos (H_pos P)).ne', add_div, exp_add, costBound]
  rw [eq, sq, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (log r / 10000), hlog])
    (costBound_pos P u).le

end Range

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportSchedule

-- Runs.TransportPath
section FileTransportPath
noncomputable section
namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L u v : ℝ}

structure Arc (b : Pad C L) (u v d : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  left : I → Box P.s u
  right : I → Box P.s v
  even_left : EvenFibers left
  even_right : EvenFibers right
  ride : FoldableTransport C b.enc (fun i => (left i).val) (fun i => (right i).val) d

instance {b : Pad C L} {u v d e} (a : Arc b u v d e) : Fintype a.I := a.fin
instance {b : Pad C L} {u v d e} (a : Arc b u v d e) : Nonempty a.I := a.nonempty

variable (b : Pad C L)

private lemma refl (hu : Range P u) : Nonempty (Arc b u u (costBound P u) 1) :=
  ⟨{ I := Box P.s u
     card := by rw [pow_one]; exact card_box C hu.large hu.upper
     left := id
     right := id
     even_left := EvenFibers.id
     even_right := EvenFibers.id
     ride := FoldableTransport.refl.mono (costBound_pos P u).le }⟩

private lemma compose {w d₁ d₂ d : ℝ} {e₁ e₂ : ℕ}
    (A : Arc b u v d₁ e₁) (B : Arc b v w d₂ e₂) (hd : d₁ + d₂ ≤ d) :
    Nonempty (Arc b u w d (e₁ + e₂)) := by
  refine ⟨{
    I := A.I × B.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card B.card
    left := A.left ∘ Prod.fst
    right := B.right ∘ Prod.snd
    even_left := A.even_left.comp EvenFibers.fst
    even_right := B.even_right.comp EvenFibers.snd
    ride := ?_ }⟩
  have mid : FoldableTransport C b.enc (Box.val ∘ A.right ∘ Prod.fst) (Box.val ∘ B.left ∘ Prod.snd) 0 :=
    .align (A.even_right.comp EvenFibers.fst) (B.even_left.comp EvenFibers.snd)
  exact (((A.ride.replicate EvenFibers.fst).trans mid).trans
    (B.ride.replicate EvenFibers.snd)).mono (by rwa [add_zero])

section Word

variable (hu : Range P u) (A : SamplingPattern C (costBound P u))
include hu

private lemma letter
    (i : Fin P.s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * u))
    (x y : Box P.s u → Mask P)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (A.node j)) (strip P.s u))
    (hy : ∀ j, Match y (fun g => y g * simple i (A.node j)) (strip P.s u)) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => x gj.1) (fun gj => y gj.1)
      ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u)) := by
  let shift (z : Box P.s u → Mask P) (gj : Box P.s u × A.J) :=
    z gj.1 * simple i (A.node gj.2)

  have into : FoldableTransport C b.enc (fun gj => x gj.1) (shift x) (strip P.s u) :=
    .batch_right (fun j => .of_match (hx j))
  have along : FoldableTransport C b.enc (shift x) (shift y) (delta P + costBound P u ^ 4 + delta P) := by
    apply FoldableTransport.batch
    intro g
    simp only [shift, hxy]
    exact b.move A i (x g) t (ht.trans hu.shift)
  have out : FoldableTransport C b.enc (shift y) (fun gj => y gj.1) (strip P.s u) :=
    .batch_right (fun j => .of_match (hy j).symm)
  exact (into.trans along).trans out

variable (hv : v = (1 + 1 / (8 * P.s)) * u)
include hv

private lemma word (w : Box P.s v) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => gj.1.val)
      (fun gj => gj.1.val * w.val) (wordLength P.s * ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u))) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxTheorems.exists_word (s_min P) hu.large hv w
  rw [← hend]
  generalize wordLength P.s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul]
    exact .refl
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ih.trans ?_
    exact letter b hu A i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ ((A.small j).trans hu.offsets))
      (fun j => stable (k+1) i _ ((A.small j).trans hu.offsets))

private lemma step (hv' : Range P v) : Nonempty (Arc b u v (costBound P u ^ 2) 4) := by
  obtain ⟨A⟩ := exists_samplingPattern C hu.admissible
  refine ⟨{
    I := Box P.s v × Box P.s u × A.J
    card := by
      rw [Fintype.card_prod, Fintype.card_prod, pow_succ', pow_succ' _ 2]
      exact Nat.mul_le_mul (card_box C hv'.large hv'.upper)
        (Nat.mul_le_mul (card_box C hu.large hu.upper) A.card)
    left := Prod.fst ∘ Prod.snd
    right := Prod.fst
    even_left := EvenFibers.fst.comp EvenFibers.snd
    even_right := EvenFibers.fst
    ride := ?_ }⟩
  let mid (wgj : Box P.s v × Box P.s u × A.J) := wgj.2.1.val * wgj.1.val
  have follow : FoldableTransport C b.enc (fun wgj => wgj.2.1.val) mid (wordLength P.s * ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u))) :=
    .batch (word b hu A hv)
  have matchEnd : FoldableTransport C b.enc mid (fun wgj => wgj.1.val) (strip P.s u) :=
    .batch_right (fun gj => .of_match (boxTheorems.match_mul (s_min P) hu.large hv gj.1))
  exact (follow.trans matchEnd).mono hu.budget

end Word

theorem path (j : ℕ)
    (hr : Range P (level P.s (span P 387) j)) :
    Nonempty (Arc b (span P 387) (level P.s (span P 387) j)
      (costBound P (level P.s (span P 387) j)) (1 + 4*j)) := by
  induction j with
  | zero =>
    simp only [level, pow_zero, one_mul] at hr ⊢
    exact refl b hr
  | succ j ih =>
    have mono : Monotone (level P.s (span P 387)) := by
      intro i k le
      unfold level
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) le) (span_pos P _).le
    have hu : Range P (level P.s (span P 387) j) :=
      ⟨by simpa [level] using mono (Nat.zero_le j), (mono j.le_succ).trans hr.2⟩
    obtain ⟨A⟩ := ih hu
    obtain ⟨B⟩ := step b hu (level_succ ..) hr
    rw [Nat.mul_succ, ← add_assoc]
    exact compose b A B (by rw [level_succ]; exact hu.growth)

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportPath

-- Runs.TransportColumn
section FileTransportColumn
section
namespace Consecutive.IntegerProxy.PrimeTransport

abbrev Column (P : ProbeParameters) := P.Target × Fin P.σ.n

end Consecutive.IntegerProxy.PrimeTransport
end
end FileTransportColumn
