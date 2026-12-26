import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Assembly.Decode
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Assembly.Estimates
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Assembly.Plan
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Polar
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Polar.Signs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Good
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import Conjectures.Erdos.P388.Part035
import Conjectures.Erdos.P388.Part039
import Conjectures.Erdos.P388.Part040
import Conjectures.Erdos.P388.Part043
import Conjectures.Erdos.P388.Part044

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

namespace OAI.NumberTheory.ABC.Assembly
open Decoder Real Filter

variable {σ : Scale} {s T q : ℕ}

private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem radius (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (s : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (s : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

end OAI.NumberTheory.ABC.Assembly

-- Runs.TransportPacket
section FileTransportPacket
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (discrepancy Box)
open OAI.NumberTheory.ABC.Witt (W)

open OAI.NumberTheory.ABC Consecutive.Decode

variable {P : ProbeParameters} {L : ℝ} {T q p : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

section
variable [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))

def left (x : Box P.s b.start) : Matrix (Q p).V (Q p).B (ZMod p) :=
  (Q p).F (Unitriangular.map φ (castMask K x.val))

def right (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (i : P.I) (t : P.Target) (j : Fin P.σ.n) (x : Box P.s b.hub) :
    Matrix (Q p).V (Q p).B (ZMod p) :=
  (Q p).F (Unitriangular.map φ (castMask K x.val * central P.s (v i (t,j))))

theorem project_left (x : Box P.s b.start) :
    (Q p).π * b.left φ x = 1 :=
  (Q p).left_inv _

theorem project_right (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (i : P.I) (t : P.Target) (j : Fin P.σ.n) (x : Box P.s b.hub) :
    (Q p).π * b.right φ v i t j x = 1 :=
  (Q p).left_inv _

end

variable {b}

theorem Family.split_sections [CharZero K] (A : b.Family v)
    {I : Type} [Finite I] (a : I → P.I) (t : I → P.Target) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy (b.left φ ∘ b.minus) (b.right φ v (a i) (t i) j ∘ b.plus)
          ((A.total (a i) (t i,j)).map (W.base.comp φ))) :=
  A.split a t

variable {Axis Alt R C : Type} [Fintype Axis] [Fintype R] [Fintype C] [DecidableEq C]
    [Fintype P.Target] [DecidableEq P.Target]

theorem read (b : Buffered P L T Q.onInt y)
    {M : Fin P.σ.n → Axis → ℤ} (mom : Polar.Moments M)
    (a : Assembly.Fits P.σ T q)
    (grid : ∀ (p : ℕ) [Fact p.Prime], GridReader (Q p) P.σ.a q)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      (S : P.I × P.Target → Alt → Matrix R C (ZMod p)) (first : Alt),
      SimCert (fun i x => φ (z i x)) S first (Prod.mk P.star)
        (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1)) →
      ∃ D : (Fin P.σ.n → Box P.s b.hub) →
          Matrix ((Fin P.σ.n → (Q p).B) × R) ((Fin P.σ.n → (Q p).V) × R) (ZMod p),
        (∀ e i t l, Cost.Restore.Robust P.σ.beta (D e) (Q p).π
          (fun j => b.right φ v i t j (e j)) (S (i,t) first - S (i,t) l) 0) ∧
        ∀ e t, Cost.Restore.Robust P.σ.beta (D e) (Q p).π
          (fun j => b.right φ v P.star t j (e j))
          (S (P.star,t) first) (S (P.star,t) first) := by
  let _ : NeZero P.σ.n := ⟨P.σ.n_pos.ne'⟩
  filter_upwards [Polar.polar (s := P.s) mom (NeZero.pos _) a.two_le_q] with p hp
  intro inst φ S first cert
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  have packed := grid p pol (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Assembly.degree a) (by positivity))
    (mul_le_mul_of_nonneg_right (Assembly.radius P.s_hi a) (by positivity)) cert
  let mask (e : Fin P.σ.n → Box P.s b.hub) (j : Fin P.σ.n) :=
    Unitriangular.map φ (castMask K (e j).val)
  choose D hd ht using fun e => packed (mask e)
  refine ⟨D, ?_, ?_⟩
  · intro e i t l
    simpa only [right, packetCenter, mask, map_mul, map_central, expr, map_sum,
      map_intCast] using hd e (i,t) l
  · intro e t
    simpa only [right, packetCenter, mask, map_mul, map_central, expr, map_sum,
      map_intCast] using ht e t

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPacket

-- Runs.TransportReaders
section FileTransportReaders
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Transport (discrepancy Box)
open OAI.NumberTheory.ABC.Witt (W)
open Consecutive.Decode

variable {P : ProbeParameters} {L : ℝ} {T q p : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

structure Readers (P : ProbeParameters) (T : ℕ) (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) where
  q : ℕ
  fits : Assembly.Fits P.σ T q
  Q : Families P.s P.s
  shape : Shape P.s P.s
  strong : Q.Strong shape P.σ.a q
  grid (p : ℕ) [Fact p.Prime] : GridReader (Q p) P.σ.a q
  L : ℝ
  y : P.I → P.Target × Fin P.σ.n → ℤ
  b : Buffered P L T Q.onInt y
  A : b.Family v
  cong (i : P.I) (hi : i ≠ P.star) (j : P.Target × Fin P.σ.n) (r s : b.D) :
    E i (P.prec T) (A.total i j r s) (A.total P.star j r s)

namespace Readers

variable (r : Readers P T v E)

theorem aspect (p : ℕ) [Fact p.Prime] :
    log (Nat.card (r.Q p).V) ≤ P.σ.S^5 + log (Nat.card (r.Q p).B) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact FiniteObstruction.packet_aspect P.s_hi (r.strong p)

theorem growth :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nat.card (Fin P.σ.n → (r.Q p).B) ≤ p ^ e := by
  obtain ⟨e, he⟩ := FiniteObstruction.packet_size r.strong
  refine ⟨e * P.σ.n, ?_⟩
  filter_upwards [he] with p hp
  intro inst
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, pow_mul]
  apply Nat.pow_le_pow_left
  apply le_trans _ hp
  let m := (r.Q p).F (1 : Reduct P.s P.s p)
  calc
    _ = ((r.Q p).π * m).rank := by rw [(r.Q p).left_inv, Matrix.rank_one]
    _ ≤ (r.Q p).π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _

variable [CharZero K] [Finite P.I] [Fintype P.Target]

theorem split :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      {I : Type} (a : I → P.I) (t : I → P.Target),
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy (r.b.left φ ∘ r.b.minus)
          (r.b.right φ v (a i) (t i) j ∘ r.b.plus)
          ((r.A.total (a i) (t i,j)).map (W.base.comp φ))) := by
  filter_upwards [r.A.split_sections (I := P.I × P.Target) Prod.fst Prod.snd] with p hp
  intro inst φ I a t
  exact Rank.split_pull (fun i => (a i, t i)) (hp φ)

variable {Axis Alt R C : Type} [Fintype Axis] [Fintype R] [Fintype C] [DecidableEq C]
    [DecidableEq P.Target]

omit [Finite P.I] [CharZero K] in
theorem read
    {M : Fin P.σ.n → Axis → ℤ} (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      (S : P.I × P.Target → Alt → Matrix R C (ZMod p)) (first : Alt),
      SimCert (fun i x => φ (z i x)) S first (Prod.mk P.star)
        (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1)) →
      ∃ D : (Fin P.σ.n → Box P.s r.b.hub) →
          Matrix ((Fin P.σ.n → (r.Q p).B) × R) ((Fin P.σ.n → (r.Q p).V) × R) (ZMod p),
        (∀ e i t l, Cost.Restore.Robust P.σ.beta (D e) (r.Q p).π
          (fun j => r.b.right φ v i t j (e j)) (S (i,t) first - S (i,t) l) 0) ∧
        ∀ e t, Cost.Restore.Robust P.σ.beta (D e) (r.Q p).π
          (fun j => r.b.right φ v P.star t j (e j))
          (S (P.star,t) first) (S (P.star,t) first) :=
  r.b.read mom r.fits r.grid z expr

end Readers
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportReaders

-- Runs.TransportProduct
section FileTransportProduct
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Real OAI.NumberTheory.Transcendence.MatrixApprox

theorem allowance_eq (P : ProbeParameters) (T : ℕ) (i : P.I) :
    (P.σ.n : ℝ) * (2 * allowance P T i) = P.σ.zeta * height P T i / 4 := by
  have h : (P.σ.n : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.σ.n_pos).ne'
  unfold allowance
  field_simp
  ring

variable {P : ProbeParameters} {T : ℕ}
    {K : Type} [Field K] [CharZero K]
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Readers.product_entry (r : Readers P T v E)
    (w : InfinitePlace K) (i : P.I) (l : P.Target) (x y : Fin P.σ.n → r.b.D) :
    w (((piKronecker (fun j => r.A.total i (l,j)) x y : 𝓞 K) : K)) ≤
      exp (P.σ.zeta * height P T i / 4) := by
  simp only [piKronecker_apply, map_prod]
  calc
    _ ≤ ∏ _j : Fin P.σ.n, exp (2 * allowance P T i) := by
      exact Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _)
        (fun j _ => r.A.entry i (l,j) w (x j) (y j))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul, allowance_eq]

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportProduct

-- Runs.TransportSigning
section FileTransportSigning
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open OAI.NumberTheory.ABC

variable {Axis : Type} [Fintype Axis]

structure Signing (P : ProbeParameters) (Axis : Type) [Fintype Axis] where
  M : Fin P.σ.n → Axis → ℤ
  sign : ∀ j x, |M j x| = 1
  moments : Polar.Moments M

namespace Signing

theorem exists_of_dvd (P : ProbeParameters) (Axis : Type) [Fintype Axis]
    (Q : ℕ) (h₂ : 2 ≤ Q) (hQ : ∃ n : ℕ, Q = 2^n)
    (hc : Fintype.card Axis ≤ Q) (hd : Q^2 ∣ P.σ.n) :
    Nonempty (Signing P Axis) := by
  obtain ⟨M, hM, hm⟩ := Polar.signs Q h₂ hQ Axis P.σ.n hc hd
  exact ⟨⟨M, hM, hm⟩⟩

variable (A : Signing P Axis)

def encode (x : P.I × P.Target → Axis → 𝓞 K) (i : P.I) (j : Column P) : 𝓞 K :=
  ∑ a, (A.M j.2 a : 𝓞 K) * x (i,j.1) a

def total (j : Fin P.σ.n) (x : Axis → ℤ) : ℤ :=
  ∑ a, A.M j a * x a

theorem total_bound {x : Axis → ℤ} (j : Fin P.σ.n) {r : ℝ}
    (hx : ∀ a, |(x a : ℝ)| ≤ exp r) :
    |(A.total j x : ℝ)| ≤ Fintype.card Axis * exp r := by
  unfold total
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∑ _a : Axis, exp r = Fintype.card Axis * exp r := by simp
  rw [← hs]
  apply Finset.sum_le_sum
  intro a _
  rw [Int.cast_mul, abs_mul, ← Int.cast_abs, A.sign, Int.cast_one, one_mul]
  exact hx a

theorem total_congr (j : Fin P.σ.n) {x z : Axis → ℤ} {D : ℤ}
    (h : ∀ a, D ∣ x a - z a) : D ∣ A.total j x - A.total j z := by
  rw [total, total, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun a _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (h a) _

theorem total_cast (j : Fin P.σ.n) (x : Axis → ℤ) (R : Type) [CommRing R] :
    (A.total j x : R) = ∑ a, (A.M j a : R) * x a := by
  simp only [total, Int.cast_sum, Int.cast_mul]

end Signing

structure Room (P : ProbeParameters) (Axis : Type) [Fintype Axis] : Prop where
  target : Fintype.card Axis ≤ exp (P.H / P.K)
  helper : Fintype.card Axis ≤ exp (span P 391)

theorem Room.target_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (2 * P.H / P.K) ≤ exp (3 * P.H / P.K) := by
  apply (mul_le_mul_of_nonneg_right h.target (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem Room.helper_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (span P 391) ≤ exp (span P 390) := by
  apply (mul_le_mul_of_nonneg_right h.helper (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  scl unfold [span] only [scale_bounds P]

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportSigning

-- Runs.TransportPlain
section FileTransportPlain
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open OAI.NumberTheory.ABC.Transport (red red_mul)

variable [CharZero K]

def integralMod (K : Type) [Field K] (P : ProbeParameters) (i : P.I)
    (b : ℕ) (x y : 𝓞 K) : Prop :=
  (P.prime i : 𝓞 K)^b ∣ x - y

variable {y : P.I → Column P → ℤ}

theorem Buffered.integral_cong
    (b : Buffered P L T Q.onInt y) (i : P.I) (hi : i ≠ P.star)
    (j : Column P) (r s : b.D) :
    integralMod K P i (P.prec T) ((Buffered.Family.ofInt (K := K) b).total i j r s)
      ((Buffered.Family.ofInt (K := K) b).total P.star j r s) := by
  let M (i : P.I) := b.back * b.outward i j * b.via
  have red_eq : red (P.prime i ^ P.prec T) (M i) =
      red (P.prime i ^ P.prec T) (M P.star) := by
    simp only [M, red_mul, b.outward_cong i hi j]
  have he : (M i r s : ZMod (P.prime i ^ P.prec T)) = (M P.star r s : ZMod _) :=
    congrArg (fun A => A r s) red_eq
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at he
  have to_int (u : P.I) :
      (Buffered.Family.ofInt (K := K) b).total u j = castMatrix K (M u) := by
    change castMatrix K (b.back * b.outward u j) * castMatrix K b.via = _
    unfold M
    simp only [castMatrix, Matrix.map_mul]
  rw [to_int, to_int]
  have H := map_dvd (Int.castRingHom (𝓞 K)) he
  rw [map_sub, map_pow, map_natCast] at H
  exact H

theorem integer_readers (K : Type) [Field K] [CharZero K] (P : ProbeParameters)
    (y : P.I → Column P → ℤ) (h : Small P y) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop, ∃ r : Readers P T (fun i j => (y i j : 𝓞 K)) (integralMod K P),
      Fintype.card r.b.D ≤ T ^ e := by
  obtain ⟨L, e, _, _, hs⟩ := buffered_networks P
  refine ⟨2 * e, ?_⟩
  filter_upwards [OAI.NumberTheory.ABC.Assembly.eventually_fit P.σ
    ((eventually_ge_atTop (P.s^3)).and hs)] with T hT
  obtain ⟨q, fit, hq, hs⟩ := hT
  let shape : Shape P.s P.s := ⟨id, monotone_id, Function.surjective_id⟩
  obtain ⟨Q, str, grid⟩ := Decode.exists_readers shape P.σ.a q hq
    P.σ.a_pos P.σ.a_le
  obtain ⟨b, _, hc⟩ := hs T Q.onInt y 1 one_pos fit.lo fit.hi str.onInt h
  refine ⟨⟨q, fit, Q, shape, str, grid, L, y, b, Buffered.Family.ofInt b,
    b.integral_cong⟩, ?_⟩
  rw [one_mul] at hc
  rw [pow_mul]
  exact hc.trans (Nat.pow_le_pow_left fit.q_le _)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPlain

-- Runs.TransportIntegral
section FileTransportIntegral
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

variable {Axis : Type} [Fintype Axis]

theorem Room.integer_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (span P 390) ≤ exp (span P 388) := by
  apply (mul_le_mul_of_nonneg_right h.helper (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  scl unfold [span] only [scale_bounds P]

structure Integral (P : ProbeParameters) (x : P.I × P.Target → Axis → ℤ) : Prop where
  room : Room P Axis
  small (l a) : |(x (P.star,l) a : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny (i) (hi : i ≠ P.star) (l a) : |(x (i,l) a : ℝ)| ≤ exp (span P 390)
  cong (i) (hi : i ≠ P.star) (l a) :
    (P.prime i : ℤ)^P.s ∣ x (P.star,l) a - x (i,l) a

variable {x : P.I × P.Target → Axis → ℤ}

theorem Integral.small_sums (A : Signing P Axis) (h : Integral P x) :
    Small P (fun i j => A.total j.2 (x (i,j.1))) :=
  ⟨fun j => (A.total_bound j.2 (h.small j.1)).trans h.room.target_fee,
    fun i hi j => (A.total_bound j.2 (h.tiny i hi j.1)).trans h.room.integer_fee,
    fun i hi j => A.total_congr j.2 (h.cong i hi j.1)⟩

theorem Integral.readers (K : Type) [Field K] [CharZero K] (A : Signing P Axis)
    (h : Integral P x) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T (A.encode (fun i a => (x i a : 𝓞 K))) (integralMod K P),
        Fintype.card r.b.D ≤ T ^ e := by
  have t := integer_readers K P _ (h.small_sums A)
  have he : A.encode (fun i a => (x i a : 𝓞 K)) =
      (fun i (j : Column P) => (A.total j.2 (x (i,j.1)) : 𝓞 K)) := by
    funext i j
    exact (A.total_cast _ _ _).symm
  rw [he]
  exact t

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportIntegral

-- Runs.TransportPlan
section FileTransportPlan
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Real Filter OAI.NumberTheory.ABC

structure Tuning (Axis : Type) [Fintype Axis] where
  σ : Scale
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n
  M : Fin σ.n → Axis → ℤ
  sign : ∀ i x, |M i x| = 1
  moments : Polar.Moments M

variable {Axis : Type} [Fintype Axis]

namespace Tuning

variable (R : Tuning Axis)

def X := R.σ.n * R.σ.B

private theorem tuningScalePos (n : ℕ) (b : ℝ) (hn : 0 < n) (hb : 0 < b) :
    0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr hn) hb

set_option maxRecDepth 8000 in
theorem X_pos : 0 < R.X := by
  unfold X
  exact tuningScalePos R.σ.n R.σ.B R.σ.n_pos R.σ.B_pos
theorem K_pos : 0 < R.K := (exp_pos _).trans_le R.K_lo

structure Ready (R : Tuning Axis) (H : ℝ) : Prop where
  large : exp (exp R.σ.n) ≤ H
  target : Fintype.card Axis ≤ exp (H / R.K)
  helper : Fintype.card Axis ≤ exp (exp (-391 * R.X) * H)

theorem ready : ∀ᶠ H : ℝ in atTop, R.Ready H := by
  have hk := R.K_pos
  have h₁ := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hk)
  have h₂ := tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (exp_pos (-391 * R.X)))
  filter_upwards [eventually_ge_atTop (exp (exp R.σ.n)),
    h₁.eventually (eventually_ge_atTop (Fintype.card Axis : ℝ)),
    h₂.eventually (eventually_ge_atTop (Fintype.card Axis : ℝ))]
    with H h h₁ h₂ using ⟨h, h₁, h₂⟩

abbrev base (Λ : Type) {H : ℝ} (h : R.Ready H) : ProbeParameters where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  H := H
  H_lo := h.large
  Target := Λ
  I := Unit
  star := ()
  prime _ := 1
  prime_prime _ hi := (hi rfl).elim
  prime_lo _ hi := (hi rfl).elim
  prime_hi _ hi := (hi rfl).elim

theorem base_room (Λ : Type) {H : ℝ} (h : R.Ready H) :
    Room (R.base Λ h) Axis := ⟨h.target, h.helper⟩

theorem moments_cast {n : ℕ} (hn : n = R.σ.n) :
    Polar.Moments (fun i : Fin n => R.M (Fin.cast hn i)) := by
  subst n
  exact R.moments

def signs (P : ProbeParameters) (he : P.σ = R.σ) : Signing P Axis :=
  let hn := congrArg Scale.n he
  ⟨fun i => R.M (Fin.cast hn i), fun i => R.sign (Fin.cast hn i), R.moments_cast hn⟩

theorem prime_range {A : ℝ} (ha : 0 < A) :
    ∀ᶠ H : ℝ in atTop, ∀ p : ℕ, A*H < p → (p : ℝ) ≤ 2*A*H →
      exp (3 * R.X) ≤ p ∧ log p ≤ exp (-399 * R.X)*H := by
  scl only [ha]

theorem choose (s : ℕ) (hs : 10^6 ≤ s) (S : ℝ) (hS : 10^10 ≤ S) (hs' : s ≤ S)
    (K : ℝ) (hk : exp (exp (exp S)) ≤ K) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ R : Tuning Axis, R.s = s ∧ R.σ.S = S ∧ R.K = K ∧ n₀ ≤ R.σ.n := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀ + ⌈exp K⌉₊)
  have hQ : 1 + Fintype.card Axis + n₀ + ⌈exp K⌉₊ < Q := Nat.lt_two_pow_self
  have h : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have hr : exp K ≤ (↑(Q^2) : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈exp K⌉₊ ≤ Q^2 by omega))
  obtain ⟨M, hm, mom⟩ := Polar.signs Q (by omega) ⟨_, rfl⟩ Axis (Q ^ 2)
    (by omega) (dvd_refl _)
  exact ⟨⟨⟨S, hS, Q^2, by omega⟩, s, hs, hs', K, hk, hr, M, hm, mom⟩, rfl, rfl, rfl,
    show n₀ ≤ Q^2 by omega⟩

theorem hierarchy (s : ℕ) (hs : 10^6 ≤ s) {C ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
      ∀ (Axis : Type) [Fintype Axis] (n₀ : ℕ), ∃ R : Tuning Axis,
        R.s = s ∧ R.σ.S = S ∧ R.K = K ∧ n₀ ≤ R.σ.n ∧
        C ≤ R.σ.Cstar ∧ R.σ.rho ≤ ρ ∧ R.σ.zeta ≤ ζ := by
  have h : ∀ᶠ S : ℝ in atTop, C ≤ S^2 ∧ 1 / S^3 ≤ ρ ∧ 1 / S ≤ ζ := by
    scl only [hρ, hζ]
  filter_upwards [h, eventually_ge_atTop (10^10 : ℝ), eventually_ge_atTop (s : ℝ)]
    with S h hS hs'
  filter_upwards [eventually_ge_atTop (exp (exp (exp S)))] with K hK
  intro Axis _ n₀
  obtain ⟨r, hr, h₁, h₂, h₃⟩ := choose s hs S hS hs' K hK Axis n₀
  refine ⟨r, hr, h₁, h₂, h₃, ?_⟩
  rw [← h₁] at h
  exact h

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportPlan
