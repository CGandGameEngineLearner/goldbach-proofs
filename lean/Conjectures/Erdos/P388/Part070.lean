import Conjectures.Erdos.P388.Part049
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part069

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

-- Runs.RankFibreCouple
section FileRankFibreCouple
section
noncomputable section

namespace Consecutive.Rank.FibrePair.Model

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)} [Fintype σ]

theorem ordinary (A : Model q B N T j J L I M x) (i : P.I) (b : Bool) :
    Integral.probeMap coefficient (Readout.probe A.W A.S i b) =
      couple (columns q B T j J L x i)
        (fun t => binomialProbe q B N T J J I (Decode.multiplier M T J) (coords x i t) b) := by
  rw [Readout.probe, Integral.map_couple]
  change couple (tagsMap A.W coefficient i) (fun t => rowsMap A.S coefficient (i,t) b) = _
  rw [A.tags_eq]
  funext t o u v r
  unfold couple
  refine Finset.sum_congr rfl fun o' _ => ?_
  simp only [A.rows_eq,rowScale,Matrix.of_apply,scale]
  rw [mul_comm (weight ..),mul_assoc,scaled_rows]
  rfl

theorem coupled (A : Model q B N T j J L I M x)
    (i : P.I) (a : Bool) (t : P.Target) (o : Mon σ J) (u v : Fin L) (r : Decode.Row I) :
    coefficient (Readout.probe A.W A.S i a t o u v r) =
      if i = P.star ∧ j < o.val.degree then 0 else
        coupledProbe q B N T J J I M (coords x i t) a u.val v.val r o := by
  change Integral.probeMap coefficient (Readout.probe A.W A.S i a) t o u v r = _
  have he := couple_eq q B N T J L I M (coords x i) a t o u v r
  rw [pieces_rows] at he
  rw [A.ordinary,columns,allTags]
  by_cases h : i = P.star
  · rw [ite_eq_left h, keep_couple]
    by_cases ht : o.val.degree ≤ j
    · simpa [ht,not_lt.mpr ht] using he
    · simp [ht, h,lt_of_not_ge ht]
  · rw [ite_eq_right h,ite_eq_right (fun g => h g.1)]
    exact he

theorem on_fibre {n b m : ℕ} {D Y : MvPolynomial σ ℤ}
    (A : Model q B N T j J L I (multiplier K q B n b m D Y) x) :
    IntegerProbe.Binomial.OnFibre j A.W A.S q B N T n b m D Y x :=
  fun i a t o u v r => A.coupled i a t o u v r

end Consecutive.Rank.FibrePair.Model
end
end
end FileRankFibreCouple

-- Runs.RankFibreCert
section FileRankFibreCert
section
noncomputable section

namespace Consecutive.Rank.FibrePair.Model

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)}

def full (A : Model q B N T j J L I M x) :
    Rows P (Decode.Row I) (Mon σ J) (𝓞 K) :=
  fun i a => Matrix.of fun r o =>
    ((N.lcmUpto ^ (J - o.val.degree) : ℕ) : 𝓞 K) * A.S i a r o

theorem full_eq (A : Model q B N T j J L I M x) (i : P.I × P.Target) (a : Bool) :
    (A.full i a).map coefficient = binomialProbe q B N T J J I
      (Decode.multiplier M T J) (coefficient ∘ x i) a := by
  ext r o
  rw [full,Matrix.map_apply,Matrix.of_apply,map_mul,map_natCast,Nat.cast_pow,
    ← scaled_rows]
  exact congrArg ((weight K N J o) * ·) (congrArg (fun Z => Z r o) (A.rows_eq i a))

theorem certified [DecidableEq P.Target] [Fintype σ] [DecidableEq σ]
    (A : Model q B N T j J L I M x) {Axis : Type} {z : P.I × P.Target → Axis → 𝓞 K}
    (h : Certified T A.full z) : Certified T A.S z :=
  h.compensate (fun o => N.lcmUpto^(J-o.val.degree))
    (fun _ => Nat.pow_pos (Nat.lcmUpto_pos _)) (fun _ _ _ _ => rfl)

theorem small [Fintype P.Target] [Nonempty P.Target] [CharZero K] [Fintype σ]
    (A : Model q B N T j J L I M x)
    (hB : 0 < B) (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Fintype.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) {S : Finset (Helpers P)}
    (hS : (S.card : ℝ) ≤ Real.exp (101*P.X)) :
    SmallTags A.W ((Fintype.card P.Target:ℝ)*(j/6+1:ℕ)) S :=
  (A.dims hB hT hL hl hj).small hS

end Consecutive.Rank.FibrePair.Model
end
end
end FileRankFibreCert

-- Runs.RankPlan
section FileRankPlan
section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} [Fintype P.Target] [Nonempty P.Target]
    {σ K : Type} [Field K] [Fintype σ] {j J k l : ℕ}

def Moving.plan (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ)
    (u v : σ) (hn : k*l = Nat.card P.Target) (hJ : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ
      (Moving.columns K j J x (grid (a := k*(j+1)) (b := l*(j+1)) (X u) (X v)))
      (k*(j+1)) (l*(j+1)) 2 (Nat.card (P.Target × Fin (side j * side j))) := by
  classical
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_mul,
    Nat.cast_mul,←pow_two]
  rw [Nat.card_eq_fintype_card] at hn
  exact Moving.dims (S := {u,v}) (X := X u) (Y := X v)
    (by rw [vars_X]; simp) (by rw [vars_X]; simp)
    ((Finset.card_insert_le u {v}).trans (by simp)) (Uniform.pair hn hJ)

variable [CharZero K] {q : σ} {B N T L : ℕ} {x : P.I × P.Target → σ → 𝓞 K}
  {M : MvPolynomial σ K} {I : Bool → Finset (σ →₀ ℕ)}

def FibrePair.Model.plan (A : FibrePair.Model q B N T j J L I M x)
    (hB : 0 < B) (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Nat.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ A.W L 1 1 (Nat.card (P.Target × Fin (singleSide j))) := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_mul]
  rw [Nat.card_eq_fintype_card] at hl
  exact A.dims hB hT hL hl hj

end Consecutive.Rank
end
end
end FileRankPlan

-- Runs.LabelModels
section FileLabelModels
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ U : Type} {P : ProbeParameters} [Field K] [Fintype σ]
  {q : σ} {B N T L j k : ℕ} {M : MvPolynomial σ K}
  {v : σ → ℝ} {Γ g c : ℝ} {I : Bool → Finset (σ →₀ ℕ)}

theorem coupled_model [CharZero K]
    {x : P.I × P.Target → σ → 𝓞 K} (hv : ∀ i, 0 < v i)
    (A : Rank.FibrePair.Model q B N T j k L (Decode.sets hv Γ g c T) M x)
    (hB : 0 < B) (hT : 0 < T)
    (hm : ∀ t, ∀ i ∈ Decode.sets hv Γ g c T t, i q < N*T) :
    Coupled A.W A.S j (Rank.FibrePair.coords x) (Rank.FibrePair.vec K q B T L)
      (Decode.sets hv Γ g c T) (Decode.multiplier M T k)
      (Fibre.rowChange K q B N T k (Decode.sets hv Γ g c T)) := by
  intro i a
  rw [A.ordinary]
  apply congrArg (couple (Rank.FibrePair.columns q B T j k L x i))
  funext t
  exact (Fibre.rowChange_mul_probe hv (Decode.budget Γ g c T)
    (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
    hT hm k k _ _ a).symm

theorem coupled_plain [DecidableEq σ]
    {x : P.I → P.Target → σ → K} {w : U → MvPolynomial σ K}
    {W : Tags P (Mon σ k) U (𝓞 K)}
    {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ i a, rowsMap S coefficient i a =
      Decode.probe k I (Decode.multiplier M T k) (x i.1 i.2) a) :
    Coupled W S j x w I (Decode.multiplier M T k) 1 := by
  intro i a
  rw [probe,Integral.map_couple]
  change couple (tagsMap W coefficient i) (fun t => rowsMap S coefficient (i,t) a) = _
  simp only [hw,hr,Matrix.one_mul]

end Consecutive.Label
end
end
end FileLabelModels
