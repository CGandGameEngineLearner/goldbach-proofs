import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.Rank
import Conjectures.Erdos.P388.Part037
import Conjectures.Erdos.P388.Part046
import Conjectures.Erdos.P388.Part047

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

-- Runs.PriceAdmits
section FilePriceAdmits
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
variable {O U H : Type} [Fintype O] [DecidableEq O] [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

variable {Axis : Type} [Fintype Axis] {M : Fin P.σ.n → Axis → ℤ}

abbrev coefficient : 𝓞 K →+* K := algebraMap _ _

abbrev helpersField (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : Helpers P) :=
  coefficient ∘ difference r J S i.val

abbrev targetField (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (a : Bool) :=
  coefficient ∘ payload r J S P.star a

theorem admits (g : Stage) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z)
    (A : Finset (Helpers P)) (hA : A.Nonempty) {Ns c : ℝ}
    (tags : SmallTags J Ns A) (hc : g.a * P.σ.beta * P.σ.lam = 100*c)
    (x u : ℝ) :
    g.Admits (stack (helpersField r J S) A 0) (spike (Helpers P) (targetField r J S false))
      x (log (Nat.card (Channels P.σ.n r.b.D))) u (log Ns) (P.σ.n * P.σ.S^5) (c * P.X) := by
  refine ⟨old r J S A, fresh r J S, 1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · rw [old, Integral.map_helper, one_smul]
  · rw [fresh, Integral.map_target, one_smul]
  · obtain ⟨e, he⟩ := eventual_trials r g J S mom z expr cert A hA tags hc x u
    refine ⟨e, ((Consecutive.Gamma.frequently_witt K P.s).and_eventually he).mono ?_⟩
    rintro p ⟨⟨hp, ⟨φ⟩⟩, tr⟩
    exact ⟨hp, tr φ⟩

end Readout

end Consecutive.Price
end
end
end FilePriceAdmits

-- Runs.RankReadout
section FileRankReadout
section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField
open Real (exp)

variable {P : ProbeParameters} {σ K F U : Type} {J j a b d : ℕ}
    [Field K] [Field F] {Ns : ℝ}

def allTags (P : ProbeParameters) {L : Type} [CommRing L] (j J : ℕ)
    (w : U → MvPolynomial σ L) (x : P.I → P.Target → σ → L) :
    Tags P (Mon σ J) U L :=
  fun i => if i = P.star then
    keepOrders (fun o => o.val.degree ≤ j) (tags J w (x i))
    else tags J w (x i)

theorem allTags_map (φ : 𝓞 K →+* F) (j J : ℕ)
    (w : U → MvPolynomial σ (𝓞 K)) (x : P.I → P.Target → σ → 𝓞 K) :
    tagsMap (allTags P j J w x) φ =
      allTags P j J (fun v => MvPolynomial.map φ (w v)) (fun i t => φ ∘ x i t) := by
  unfold tagsMap
  funext i
  by_cases hi : i = P.star
  · simp only [allTags, ite_eq_left hi]
    rw [map_keep,map_tags]
  · simp only [allTags, ite_eq_right hi]
    exact map_tags ..

variable [Finite σ] [Fintype U] [Fintype P.Target]

structure ReadoutDims (P : ProbeParameters) [Fintype P.Target] (σ : Type)
    (W : Tags P (Mon σ J) U F) (a b d : ℕ) (Ns : ℝ) where
  j : ℕ
  x : P.I → P.Target → σ → F
  w : U → MvPolynomial σ F
  family : Family w a b d
  dims : Uniform P.Target P.σ.n J a b d P.σ.B Ns
  eq : W = allTags P j J w x

variable {W : Tags P (Mon σ J) U F}

theorem ReadoutDims.target (D : ReadoutDims P σ W a b d Ns) :
    TagBound (W P.star) P.σ.n P.σ.B Ns := by
  have h := D.family.bound (D.dims P.Target (count_target (N := P.Target)
    (show 0 ≤ P.σ.B by unfold OAI.NumberTheory.ABC.Scale.B; positivity) P.σ.n)) (D.x P.star)
  rw [D.eq, allTags, ite_eq_left rfl]
  exact h.keep _

theorem ReadoutDims.helpers (D : ReadoutDims P σ W a b d Ns)
    (A : Finset (Helpers P)) (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    TagBound (chosen A (fun i : Helpers P => W i.val)) P.σ.n P.σ.B Ns := by
  have h := D.family.bound (D.dims (↥A × P.Target)
    (count_chosen (N := P.Target) (n := P.σ.n) (B := P.σ.B)
      (by unfold OAI.NumberTheory.ABC.Scale.B; positivity) hA))
    (chosen A (fun i : Helpers P => D.x i.val))
  have he : (fun i : Helpers P => W i.val) =
      fun i => tags J D.w (D.x i.val) := by
    funext i
    rw [congrFun D.eq i.val, allTags, ite_eq_right i.property]
  rw [he]
  exact h

def ReadoutDims.reduce {w : U → MvPolynomial σ (𝓞 K)}
    (x : P.I → P.Target → σ → 𝓞 K) (φ : 𝓞 K →+* F)
    (D : Uniform P.Target P.σ.n J a b d P.σ.B Ns)
    (hf : Family (fun v => MvPolynomial.map φ (w v)) a b d) :
    ReadoutDims P σ (tagsMap (allTags P j J w x) φ) a b d Ns :=
  ⟨j,fun i t => φ ∘ x i t,_,hf,D,allTags_map ..⟩

end Consecutive.Rank
end
end
end FileRankReadout

-- Runs.RankReduce
section FileRankReduce
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Price.Readout Consecutive.IntegerProxy
open NumberField
open Real (exp)

variable {R K F I T U : Type} [CommRing R] [Field K] [Field F]
    [Fintype I] [Fintype T] [Fintype U] {n : ℕ} {B Ns : ℝ}

theorem rank_under_map (M : Matrix T U R) {f : R →+* K}
    (hf : Function.Injective f) (φ : R →+* F) :
    (M.map φ).rank ≤ (M.map f).rank := by
  obtain ⟨a,b,h⟩ := ((M.map φ).le_rank_iff_minor _).mp le_rfl
  refine ((M.map f).le_rank_iff_minor _).mpr ⟨a,b,?_⟩
  have g : φ (M.submatrix a b).det ≠ 0 := by
    rw [φ.map_det]
    exact h
  have t : f (M.submatrix a b).det ≠ 0 := by
    rw [← map_zero f, hf.ne_iff]
    exact fun h => g (h ▸ map_zero φ)
  rw [f.map_det] at t
  exact t

theorem lowRank_under_map {M : Matrix T U R} {f : R →+* K}
    (hf : Function.Injective f) (φ : R →+* F)
    {r : ℝ} (h : LowRank r (M.map f)) : LowRank r (M.map φ) :=
  le_trans (Nat.cast_le.mpr (rank_under_map M hf φ)) h

theorem TagBound.reduce {M : I → Matrix T U R} {f : R →+* K}
    (h : TagBound (fun i => (M i).map f) n B Ns)
    (hf : Function.Injective f) (φ : R →+* F) :
    TagBound (fun i => (M i).map φ) n B Ns := by
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  exact ⟨hp,lowRank_under_map (M := vcat M) hf φ hs,
    v,hv,hc,fun i => lowRank_under_map hf φ (hi i)⟩

omit [Fintype T] in
theorem TagBound.smul {W : I → Matrix T U K} (h : TagBound W n B Ns)
    (a : K) : TagBound (a • W) n B Ns := by
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  exact ⟨hp,hs.smul _,v,hv,hc,fun i => (hi i).smul _⟩

def rowScale (a : T → K) (W : Matrix T U K) : Matrix T U K :=
  Matrix.of fun t u => a t * W t u

theorem TagBound.rows {W : I → Matrix T U K} (h : TagBound W n B Ns) (a : T → K) :
    TagBound (fun i => rowScale a (W i)) n B Ns := by
  classical
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  refine ⟨hp,?_,v,hv,hc,fun i => ?_⟩
  · have e : vcat (fun i => rowScale a (W i)) =
        Matrix.diagonal (fun t : I × T => a t.2) * vcat W := by
      ext t u
      simp [rowScale,vcat]
    rw [e]
    exact hs.mul_left _
  · have e : rowScale a (W i) = Matrix.diagonal a * W i := by
      ext
      simp [rowScale]
    rw [e]
    exact (hi i).mul_left _

variable {P : ProbeParameters} {σ : Type} [Finite σ] [Fintype P.Target] {J a b d : ℕ}
    {M : Tags P (Mon σ J) U (𝓞 K)} {W : Tags P (Mon σ J) U K}

structure IntegralDims (P : ProbeParameters) [Fintype P.Target] (σ : Type)
    (M : Tags P (Mon σ J) U (𝓞 K)) (a b d : ℕ) (Ns : ℝ) where
  W : Tags P (Mon σ J) U K
  c : Mon σ J × Mon σ J → K
  data : ReadoutDims P σ W a b d Ns
  lifts : tagsMap M (algebraMap _ K) = fun i t => rowScale c (W i t)

theorem IntegralDims.target (D : IntegralDims P σ M a b d Ns)
    (φ : 𝓞 K →+* F) :
    TagBound (tagsMap M φ P.star) P.σ.n P.σ.B Ns := by
  have h : TagBound (tagsMap M (algebraMap _ K) P.star) P.σ.n P.σ.B Ns := by
    rw [D.lifts]
    exact D.data.target.rows D.c
  exact TagBound.reduce (M := M P.star) h (fun _ _ e => Subtype.ext e) φ

theorem IntegralDims.helpers (D : IntegralDims P σ M a b d Ns)
    (φ : 𝓞 K →+* F) (A : Finset (Helpers P)) (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    TagBound (chosen A (fun i : Helpers P => tagsMap M φ i.val)) P.σ.n P.σ.B Ns := by
  have h : TagBound (chosen A (fun i : Helpers P => tagsMap M (algebraMap _ K) i.val))
      P.σ.n P.σ.B Ns := by
    rw [D.lifts]
    exact (D.data.helpers A hA).rows D.c
  exact TagBound.reduce (M := chosen A (fun i : Helpers P => M i.val))
    h (fun _ _ e => Subtype.ext e) φ

end Consecutive.Rank
end
end
end FileRankReduce
