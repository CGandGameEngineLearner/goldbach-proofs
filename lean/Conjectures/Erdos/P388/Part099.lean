import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part053
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part070
import Conjectures.Erdos.P388.Part098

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

-- Runs.DecodeFixed
section FileDecodeFixed
section
noncomputable section

namespace Consecutive.Detect.FixedSetup

open NumberField Consecutive.Realize
open Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : Params} {m A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {Q : ProbeParameters} [Finite Q.I] [Fintype Q.Target] [DecidableEq Q.Target]
  {K : Type} [Field K] [NumberField K]
  {δ : Q.Target → ℤ} {t : Q.Target → Slot len → ℤ}
  {x : Q.I × Q.Target → Slot len → 𝓞 K} {μ : Q.I × Q.Target → 𝓞 K}

theorem certified
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (hs : Q.s = m+1)
    (hd : ((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1 ≤ Q.σ.Cstar)
    (hρ : Q.σ.rho ≤ ρ/2)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (Q.star,i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Q.Target * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (Q.star,i) = 1)
    {r : Rows Q (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K)}
    (hr : ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
      Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) :
    Certified T r (fun i => homogeneous (μ i) (x i)) :=
  Decode.certified_of_eventual hs hd hρ
    (h.eventually_reduced (target := Prod.mk Q.star)
      (f := algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
      ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hμ hone hr)

end Consecutive.Detect.FixedSetup
end
end
end FileDecodeFixed

-- Runs.DecodeModel
section FileDecodeModel
section
noncomputable section

namespace Consecutive.Detect.FixedSetup

open Consecutive.Rank.FibrePair
open NumberField Consecutive.Realize
open Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : Params} {m A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {Q : ProbeParameters} [Finite Q.I] [Fintype Q.Target] [DecidableEq Q.Target]
  {K : Type} [Field K] [NumberField K]
  {δ : Q.Target → ℤ} {t : Q.Target → Slot len → ℤ}
  {x : Q.I × Q.Target → Slot len → 𝓞 K} {μ : Q.I × Q.Target → 𝓞 K}

def tagSize (Q : ProbeParameters) [Fintype Q.Target] (J₀ : ℕ) : ℕ :=
  Fintype.card Q.Target * (J₀/2 + 1)

abbrev Matrices (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (Q : ProbeParameters) [Fintype Q.Target] (U T J₀ : ℕ)
    (x : Q.I × Q.Target → Slot len → 𝓞 K) :=
  Model (P := Q) Slot.x P.B₀ U T (J₀/2) J₀ (tagSize Q J₀)
    (h.rows T) (ordinaryMultiplier K P len) x

def model (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hT : 0 < T) (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hL : tagSize Q J₀ ≤ U*T)
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x)) :
    h.Matrices Q U T J₀ x :=
  build_fixed Slot.x P.B₀ U T (J₀/2) J₀ (tagSize Q J₀) (h.rows T)
    P.b P.m (digitPoly len .D) (digitPoly len .Y) x
    (fun i => (hB i).jetLabel coefficient) hnU hT hL (fun a _ hi => h.row_lt plan hU hT a hi)

theorem model_certified
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (hs : Q.s = m+1)
    (hd : ((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1 ≤ Q.σ.Cstar)
    (hρ : Q.σ.rho ≤ ρ/2)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (Q.star,i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Q.Target * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (Q.star,i) = 1)
    (M : h.Matrices Q U T J₀ x) :
    Certified T M.S (fun i => homogeneous (μ i) (x i)) :=
  M.certified (h.certified hs hd hρ ht hδ hinj hx hc plan hsep hT hdim hj hU hnU
    hμ hone M.full_eq)

omit [Finite Q.I] [DecidableEq Q.Target] in
theorem model_small [Nonempty Q.Target]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (M : h.Matrices Q U T J₀ x) (hT : 0 < T) (hL : tagSize Q J₀ ≤ U*T)
    {S : Finset (Helpers Q)} (hS : (S.card : ℝ) ≤ Real.exp (101*Q.X)) :
    SmallTags M.W ((Fintype.card Q.Target:ℝ)*((J₀/2)/6+1:ℕ)) S :=
  M.small h.adm.clearing hT hL rfl (by omega) hS

end Consecutive.Detect.FixedSetup
end
end
end FileDecodeModel

-- Runs.DecodeUniform
section FileDecodeUniform
section
noncomputable section

namespace Consecutive.Decode

open Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price OAI.NumberTheory.ABC Real Filter

def feeCut (S cost ρ δ : ℝ) (d : ℕ) : ℕ :=
  (Finset.range (d+1)).sup (fun i =>
    Numeric.channelFloor S (log 18) (Label.basisCost (Fin i) cost ρ δ 1))

theorem feeCut_le {σ : Scale} {cost ρ δ : ℝ} {d : ℕ}
    (h : feeCut σ.S cost ρ δ d ≤ σ.n) (Z : Type) (hz : Nat.card Z ≤ d) :
    Numeric.channelFloor σ.S (log 18) (Label.basisCost Z cost ρ δ 1) ≤ σ.n := by
  have he : Label.basisCost Z cost ρ δ 1 =
      Label.basisCost (Fin (Nat.card Z)) cost ρ δ 1 := by
    rw [Label.basisCost,Label.basisCost,toll,toll,Nat.card_fin]
  rw [he]
  exact le_trans (Finset.le_sup (s := Finset.range (d+1))
    (f := fun i => Numeric.channelFloor σ.S (log 18) (Label.basisCost (Fin i) cost ρ δ 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hz))) h

structure Uniform (s d : ℕ) (S K cost ρ δ C ζ : ℝ) where
  scale : Scale
  level : scale.S = S
  axes : d ≤ scale.n
  digit : exp K ≤ scale.n
  fee : feeCut scale.S cost ρ δ d ≤ scale.n
  degree : C ≤ scale.Cstar
  radius : scale.rho ≤ ρ/2
  saving : scale.zeta ≤ ζ
  choice (Axis : Type) [Fintype Axis] (h : Fintype.card Axis ≤ d) :
    ∃ R : Tuning Axis, R.σ = scale ∧ R.s = s ∧ R.K = K

variable {s d : ℕ} {S K c ρ δ C ζ : ℝ}

namespace Uniform

theorem choose (s : ℕ) (hs : 10^6 ≤ s)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (C : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
      ∀ (d n₀ : ℕ) (c δ : ℝ), ∃ u : Uniform s d S K c ρ δ C ζ, n₀ ≤ u.scale.n := by
  have hsizing : ∀ᶠ S : ℝ in atTop, C ≤ S^2 ∧ 1/S^3 ≤ ρ/2 ∧ 1/S ≤ ζ := by
    have hp : 0 < ρ/2 := by positivity
    scl only [hp,hζ]
  filter_upwards [hsizing,eventually_ge_atTop (10^10:ℝ),eventually_ge_atTop (s:ℝ)]
    with S hx hS hs'
  filter_upwards [eventually_ge_atTop (exp (exp (exp S)))] with K hk
  intro d n₀ c δ
  let Q := 2 ^ (1 + n₀ + d + feeCut S c ρ δ d + ⌈exp K⌉₊)
  have hQ : 1 + n₀ + d + feeCut S c ρ δ d + ⌈exp K⌉₊ < Q := Nat.lt_two_pow_self
  have h : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have hr : exp K ≤ (↑(Q^2) : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈exp K⌉₊ ≤ Q^2 by omega))
  let σ : Scale := ⟨S,hS,Q^2,by omega⟩
  refine ⟨⟨σ,rfl,show d ≤ Q^2 by omega,hr,show feeCut S c ρ δ d ≤ Q^2 by omega,
    hx.1,hx.2.1,hx.2.2,?_⟩,show n₀ ≤ Q^2 by omega⟩
  intro Axis _ hd
  obtain ⟨M,hM,mom⟩ := Polar.signs Q (by omega) ⟨_,rfl⟩ Axis (Q^2)
    (by omega) (dvd_refl _)
  exact ⟨⟨σ,s,hs,hs',K,hk,hr,M,hM,mom⟩,rfl,rfl,rfl⟩

end Uniform
end Consecutive.Decode
end
end
end FileDecodeUniform
