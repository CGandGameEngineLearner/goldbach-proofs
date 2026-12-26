import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part048
import Conjectures.Erdos.P388.Part050
import Conjectures.Erdos.P388.Part052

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

-- Runs.PriceConclusion
section FilePriceConclusion
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {U H : Type} [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

open OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical

variable {Axis σ C F J Y : Type} [Fintype Axis] [Finite σ] {M : Fin P.σ.n → Axis → ℤ}
  [Fintype C] [Nonempty C] [Fintype F] [Nonempty F] [Fintype J] [Nonempty J]
  [Finite Y] [Nonempty Y] [Nonempty P.Target] {a b u k : ℕ}

theorem incompatible
    (W : Tags P (Mon σ k) U (𝓞 K)) (S : Rows P H (Mon σ k) (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z) (i₀ : Helpers P)
    (dims : Rank.IntegralDims P σ W a b u (Nat.card (P.Target × J)))
    {c f : ℝ} (Q : Label.Supply C F U H K)
    (read : Label.Accept W S Q J Y)
    (hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card Y) + f)
    (hfee : Label.fee (Numeric.scene P.σ) c f ≤ P.σ.n)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (matchCols : Matches P T E primes W S)
    {x : ℝ} {d : ℤ} (bud : Entries T W S x d)
    (size : Numeric.Adequate P T (Nat.card (Full r (Mon σ k) U H))) :
    False := by
  apply impossible r J Y W S mom z expr cert i₀ _ (Label.fee_nonneg ..) hfee _
    hp mass matchCols bud size
  · intro A hA
    refine .of_forall fun p _ red => ?_
    exact ⟨dims.target red, dims.helpers red A hA⟩
  · obtain ⟨-, hg, -, ht, he, -⟩ := Numeric.geom P.σ
    exact fun p => geometric r p (Numeric.scene P.σ) W S Q Q
      (zero_lt_one.trans_le hg) ht he hc hf read.hz read.hz₀ read.hs read.hs₀

end Readout

end Consecutive.Price
end
end
end FilePriceConclusion

-- Runs.PriceEventual
section FilePriceEventual
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.Transcendence.PolyAction Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open scoped Classical

namespace Readout

variable {P : ProbeParameters} {K Axis : Type} [Field K] [NumberField K]
  [Fintype Axis] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]

structure Plan (P : ProbeParameters) [Fintype P.Target] [DecidableEq P.Target]
    (T : ℕ) (z : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (primes : Finset ℕ) (i j k : ℕ) where
  vars : Type
  [finiteVars : Finite vars]
  [decVars : DecidableEq vars]
  U : Type
  H : Type
  [fu : Fintype U]
  [fh : Fintype H]
  order : ℕ
  W : Tags P (Mon vars order) U (𝓞 K)
  S : Rows P H (Mon vars order) (𝓞 K)
  cert : Certified T S z
  a : ℕ
  b : ℕ
  u : ℕ
  J : Type
  Y : Type
  C : Type
  F : Type
  [fj : Fintype J]
  [nj : Nonempty J]
  [fy : Finite Y]
  [ny : Nonempty Y]
  [fc : Fintype C]
  [nc : Nonempty C]
  [ff : Fintype F]
  [nf : Nonempty F]
  dims : Rank.IntegralDims P vars W a b u (Nat.card (P.Target × J))
  Q : Label.Supply C F U H K
  read : Label.Accept W S Q J Y
  c : ℝ
  f : ℝ
  hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c
  hf : log (Nat.card F) ≤ log (Nat.card Y) + f
  hfee : Label.fee (Numeric.scene P.σ) c f ≤ P.σ.n
  matchCols : Matches P T E primes W S
  x : ℝ
  d : ℤ
  bud : Entries T W S x d
  orders : Nat.card (Mon vars order) ≤ T ^ i
  tags : Nat.card U ≤ T ^ j
  rows : Nat.card H ≤ T ^ k

instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Finite a.vars := a.finiteVars
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : DecidableEq a.vars := a.decVars
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Fintype a.U := a.fu
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Fintype a.H := a.fh
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Fintype a.J := a.fj
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Nonempty a.J := a.nj
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Finite a.Y := a.fy
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Nonempty a.Y := a.ny
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Fintype a.C := a.fc
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Nonempty a.C := a.nc
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Fintype a.F := a.ff
instance {T : ℕ} {z : P.I × P.Target → Axis → 𝓞 K} {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ} {i j k : ℕ} (a : Plan P T z E primes i j k) : Nonempty a.F := a.nf

omit [NumberField K] [Fintype Axis] [Finite P.I] [Fintype P.Target] [Nonempty P.Target] in
theorem change_decision {O H : Type} [Fintype O] [Fintype H]
    {T : ℕ} {S : Rows P H O (𝓞 K)} {z : P.I × P.Target → Axis → 𝓞 K}
    {e e' : DecidableEq O}
    (h : @Certified P K _ O H e _ _ Axis T S z) :
    @Certified P K _ O H e' _ _ Axis T S z := by
  cases Subsingleton.elim e e'
  exact h

theorem eventual_obstruction (A : Signing P Axis) (z : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (i₀ : Helpers P)
    (network : ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : PrimeTransport.Readers P T (A.encode z) E, Fintype.card r.b.D ≤ T ^ e)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : ∀ᶠ T : ℕ in atTop,
      exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty (Plan P T z E primes i j k) := by
  obtain ⟨e, he⟩ := network
  filter_upwards [he, mass, adequate P (v := A.encode z) (E := E) e i j k]
    with T hr hmass had
  obtain ⟨r, hsize⟩ := hr
  constructor
  intro q
  have hts := had r hsize q.orders q.tags q.rows
  exact incompatible r q.W q.S A.moments z (fun _ _ _ => rfl) (change_decision q.cert) i₀ q.dims q.Q
    q.read q.hc q.hf q.hfee hp hmass q.matchCols q.bud hts

end Readout

end Consecutive.Price
end
end
end FilePriceEventual

-- Runs.PriceFee
section FilePriceFee
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy

namespace Numeric

def channelFloor (S c f : ℝ) : ℕ :=
  ⌈Label.fee ⟨1/100,2*S^20,1/S^40,by norm_num,by positivity⟩ c f⌉₊

theorem channel_floor (σ : OAI.NumberTheory.ABC.Scale) {c f : ℝ}
    (h : channelFloor σ.S c f ≤ σ.n) :
    Label.fee (scene σ) c f ≤ σ.n :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr h)

theorem small_prec (P : ProbeParameters) :
    exp (-400 * P.X) ≤ P.σ.rho := by
  scl unfold [ProbeParameters.X, OAI.NumberTheory.ABC.Scale.B,
    OAI.NumberTheory.ABC.Scale.rho] only [P.σ.hS, P.σ.hn]

theorem prec_le (P : ProbeParameters) (T : ℕ) {ρ : ℝ} {J j : ℕ}
    (hρ : P.σ.rho ≤ ρ/2) (hJ : J = ⌊ρ*T⌋₊) (hj : j = J/2) :
    j + P.prec T ≤ J + 1 := by
  have ha : ((P.prec T : ℕ) : ℝ) ≤ ρ / 2 * T :=
    (Nat.floor_le (by positivity : 0 ≤ exp (-400 * P.X) * T)).trans
      (mul_le_mul_of_nonneg_right ((small_prec P).trans hρ) (Nat.cast_nonneg _))
  have hb : ρ * T < J + 1 := hJ.symm ▸ Nat.lt_floor_add_one _
  have hc : 2 * P.prec T < J + 1 := by
    exact_mod_cast (show 2 * (P.prec T : ℝ) < J + 1 from by linarith only [ha, hb])
  omega

end Numeric

end Consecutive.Price
end
end
end FilePriceFee
