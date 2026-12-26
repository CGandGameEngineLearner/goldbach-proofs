import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Place.Value
import Conjectures.Erdos.P388.Part048
import Conjectures.Erdos.P388.Part054
import Conjectures.Erdos.P388.Part056
import Conjectures.Erdos.P388.Part064
import Conjectures.Erdos.P388.Part066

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

-- Runs.RankFibreForms
section FileRankFibreForms
section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial

variable {σ K Λ : Type} [Field K] {q : σ} {B N T L J : ℕ}

def vec (K : Type) [Field K] (q : σ) (B T L : ℕ) : Fin L → MvPolynomial σ K :=
  fun v => tag K q B T v.val

def vecFamily (K : Type) [Field K] (q : σ)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) :
    Family (vec K q B T L) L 1 1 := by
  classical
  refine Family.one (X := X q) (S := {q}) (by simp) (by simp)
    (tagChange K B T L) ?_
  intro i
  rw [tagChange_eval₂ C (X q) hB hN hT hL]
  rw [vec, tag, liftUniv, Polynomial.aeval_def, algebraMap_eq]

def weight (K : Type) [Field K] (N J : ℕ) (o : Mon σ J) : K :=
  (N.lcmUpto : K) ^ (J - o.val.degree)

def pieces (q : σ) (B N T J L : ℕ) (x : Λ → σ → K) :
    Λ → Matrix (Mon σ J × Mon σ J) (Fin L × Fin L) K :=
  fun i => rowScale (fun p => weight K N J p.2) (tags J (vec K q B T L) x i)

def rows (q : σ) (B N T J : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (z : σ → K) (t : Bool) :
    Matrix (Decode.Row I) (Mon σ J) K :=
  Matrix.of fun r o => if r.1 = t then
    (N.lcmUpto : K) ^ o.val.degree * coeff o.val
      (translate z (M ^ blockExponent T J t * basisMonomial K q B T r.2.val)) else 0

theorem scaled_rows (q : σ) (B N T J : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (z : σ → K) (t : Bool) (r : Decode.Row I) (o : Mon σ J) :
    weight K N J o * rows q B N T J I M z t r o =
      binomialProbe q B N T J J I (Decode.multiplier M T J) z t r o := by
  rw [weight,rows,Matrix.of_apply,binomialProbe,Matrix.of_apply]
  split
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel o.le]
    cases t <;> simp [blockExponent,Decode.multiplier]
  · exact mul_zero _

theorem pieces_rows [Finite σ] (q : σ) (B N T J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : Λ → σ → K) (t : Bool) :
    couple (pieces q B N T J L x) (fun i => rows q B N T J I M (x i) t) =
      couple (tags J (vec K q B T L) x)
        (fun i => binomialProbe q B N T J J I (Decode.multiplier M T J) (x i) t) := by
  funext i o v w r
  unfold couple
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [pieces,rowScale,Matrix.of_apply,mul_comm (weight ..),mul_assoc,scaled_rows]

theorem couple_eq [Finite σ] (q : σ) (B N T J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : Λ → σ → K) (t : Bool)
    (i : Λ) (o : Mon σ J) (v w : Fin L) (r : Decode.Row I) :
    couple (pieces q B N T J L x) (fun i => rows q B N T J I M (x i) t) i o v w r =
      coupledProbe q B N T J J I M (x i) t v.val w.val r o := by
  rw [pieces_rows]
  let p := M ^ blockExponent T J t * basisMonomial K q B T r.2.val
  let y := vec K q B T L
  have he := congrFun (congrFun (congrFun (congrFun (congrFun
    (couple_tags J y x (fun _ (_ : Unit) => p)) i) o) v) w) ()
  simp only [couple, Matrix.of_apply, jetProbe] at he
  rw [coupledProbe,Matrix.of_apply]
  by_cases h : r.1 = t
  · rw [ite_eq_left h,probeEntry]
    have hp : Decode.multiplier M T J t = M ^ blockExponent T J t := by
      cases t <;> simp [blockExponent, Decode.multiplier]
    unfold couple
    simp only [binomialProbe,Matrix.of_apply,ite_eq_left h,hp]
    rw [show M ^ blockExponent T J t * freeProduct K q B T r.2.val v.val w.val =
      y v * y w * p by unfold y p vec freeProduct; ring]
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. |>.symm
  · simp [couple, binomialProbe,h]

end Consecutive.Rank.FibrePair
end
end
end FileRankFibreForms

-- Runs.RankFibreLift
section FileRankFibreLift
section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {σ K Λ : Type} [Field K] [CharZero K] {q : σ} {B N T L J : ℕ}
    {z : σ → K} {x : Λ → σ → K}

theorem integer_label (q : σ) (B N : ℕ) (x : σ → ℤ) :
    JetLabel (coefficient (K := K)) q B N (fun i => (x i : K)) := by
  obtain ⟨h₁,h₂⟩ := integer_jetLabel K q B N x
  have hu : (Int.castRingHom K).range ≤ (coefficient (K := K)).range := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(i : 𝓞 K),by simp⟩
  exact ⟨fun i => hu (h₁ i), fun i hi v => hu (h₂ i hi v)⟩

theorem helper_label {d : ℕ} {b : ℤ}
    (x : σ → 𝓞 K) (α : 𝓞 K) (hd : 0 < d)
    (hroot : (ascPochhammer K d).eval ((α:K) + 1) = (d.factorial:K) * (b:K))
    (v : ℤ) (hq : (x q : K) = (α:K) + v) (N : ℕ) :
    JetLabel coefficient q (clearing d N) N (coefficient ∘ x) := by
  have hsub : Algebra.adjoin ℤ ({(α:K)} : Set K) ≤ integralClosure ℤ K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr α.property)
  refine ⟨fun i => ⟨x i,rfl⟩, ?_⟩
  intro m hm u
  have he : (coefficient ∘ x) q = (α:K) + v := hq
  rw [he,add_assoc,← Int.cast_add]
  have ht := clearing_mul_multichoose_mem_adjoin hd hroot hm (v+u)
  exact ⟨⟨_,hsub ht⟩,rfl⟩

theorem diff_le {o m : Mon σ J} (hle : m.val ≤ o.val) :
    (o.val-m.val).degree ≤ J-m.val.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add] at h
  have ho := o.le
  omega

theorem integral_piece {z : Λ → σ → K} (i : Λ)
    (h : JetLabel coefficient q B N (z i))
    (hT : 0 < T) (hL : L ≤ N*T)
    (p : Mon σ J × Mon σ J) (v : Fin L × Fin L) :
    ∃ a : 𝓞 K, coefficient a = pieces q B N T J L z i p v := by
  classical
  rw [pieces,rowScale,Matrix.of_apply,tags,Matrix.of_apply]
  split
  next he =>
    rw [weight, map_mul]
    exact integralJets_coeff
      (Subring.mul_mem _ (h.tag_mem hT (v.1.isLt.trans_le hL))
        (h.tag_mem hT (v.2.isLt.trans_le hL))) (diff_le he)
  next => exact ⟨0, by simp⟩

set_option maxHeartbeats 1200000 in
theorem integral_row (h : JetLabel coefficient q B N z)
    (hT : 0 < T) {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) {M : MvPolynomial σ K}
    (hM : MvPolynomial.translate z M ∈ integralJets σ coefficient N.lcmUpto)
    (t : Bool) (r : Decode.Row I) (o : Mon σ J) :
    ∃ a : 𝓞 K, coefficient a = rows q B N T J I M z t r o := by
  rw [rows, Matrix.of_apply]
  split
  · have hp : MvPolynomial.translate z (basisMonomial K q B T r.2.val) ∈ integralJets σ coefficient N.lcmUpto := by
      have hf := h.freeProduct_mem hT (hi _ _ r.2.property)
        (Nat.zero_lt_of_lt (hi _ _ r.2.property)) (Nat.zero_lt_of_lt (hi _ _ r.2.property))
      rw [freeProduct_zero] at hf
      exact hf
    rw [map_mul,map_pow]
    exact integralJets_coeff (Subring.mul_mem _ (Subring.pow_mem _ hM _) hp) le_rfl
  · exact ⟨0,map_zero _⟩

end Consecutive.Rank.FibrePair
end
end
end FileRankFibreLift

-- Runs.CRTLocal
section FileCRTLocal
section
noncomputable section
namespace Consecutive.IntegerProbe
open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

namespace Local
variable {K : Type} [Field K] [NumberField K] {ℓ N b : ℕ}

abbrev integers (v : FinPlace K) := (v.valuation K).integer
abbrev includeRing (v : FinPlace K) : integers v →+* K := (integers v).subtype

theorem mem_iff (v : FinPlace K) {x : K} : x ∈ integers v ↔ v.abv x ≤ 1 :=
  (Valuation.mem_integer_iff ..).trans (v.abv_le_one_iff x).symm

def toLocal (v : FinPlace K) (x : 𝓞 K) : integers v :=
  ⟨(x:K), (mem_iff v).mpr (v.abv_le_one x)⟩

theorem dvd_iff (v : FinPlace K) (x y : integers v) :
    y ∣ x ↔ v.abv (x:K) ≤ v.abv (y:K) := by
  constructor
  · rintro ⟨a, rfl⟩
    change v.abv ((y:K)*(a:K)) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) ((mem_iff v).mp a.property)
  · intro h
    by_cases hy : (y:K) = 0
    · rw [hy, map_zero] at h
      have hx : (x:K) = 0 := by
        by_contra hn
        exact (v.abv.pos hn).not_ge h
      have : x = 0 := Subtype.ext hx
      exact this ▸ dvd_zero _
    have hm : (x:K)/(y:K) ∈ integers v := by
      rw [mem_iff, map_div₀]
      exact (div_le_one (v.abv.pos hy)).mpr h
    exact ⟨⟨(x:K)/(y:K),hm⟩, Subtype.ext (mul_div_cancel₀ _ hy).symm⟩

theorem factorial_unit (v : PPlace K ℓ) (h : N < ℓ) :
    IsUnit (N.factorial : integers v.val) := by
  have hp : ℓ.Prime := v.property ▸ v.val.resPrime.property
  have hne : (N.factorial : 𝓞 K) ∉ v.val.asIdeal := by
    have hn : (N.factorial : ℤ) ∉ Ideal.under ℤ v.val.asIdeal := by
      rw [v.val.under_int, Ideal.mem_span_singleton, v.property, Int.natCast_dvd_natCast,
        hp.dvd_factorial]
      exact h.not_ge
    rw [Ideal.mem_under, map_natCast] at hn
    exact hn
  have ho := (v.val.abv_eq_one_iff _).mpr hne
  change v.val.abv (Readout.coefficient (N.factorial : 𝓞 K)) = 1 at ho
  rw [map_natCast] at ho
  rw [isUnit_iff_dvd_one, dvd_iff]
  change v.val.abv (includeRing v.val 1) ≤ v.val.abv (includeRing v.val N.factorial)
  rw [map_one, map_one, map_natCast, ho]

theorem sub_dvd (v : FinPlace K) {x y : 𝓞 K}
    (h : v.abv ((x:K) - y) ≤ v.abv (ℓ:K)) : (ℓ : integers v) ∣ toLocal v x - toLocal v y := by
  rw [dvd_iff]
  change v.abv ((x:K)-y) ≤ v.abv (includeRing v ℓ)
  rw [map_natCast]
  exact h

theorem transport (v : FinPlace K) {x : integers v}
    (h : (ℓ:integers v)^b ∣ x) : v.abv (includeRing v x) ≤ v.abv ((ℓ:K)^b) := by
  have hh := (dvd_iff v _ _).mp h
  change v.abv (includeRing v x) ≤ v.abv (includeRing v ((ℓ:integers v)^b)) at hh
  rwa [map_pow, map_natCast] at hh

end Local

end Consecutive.IntegerProbe
end
end
end FileCRTLocal

-- Runs.CRTBinomial
section FileCRTBinomial
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
namespace Binomial
variable {σ K R : Type} [Field K] [CommRing R]
variable {T J j b B n m N L d ℓ : ℕ} {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
variable {D Y : MvPolynomial σ ℤ}

def polynomial (R : Type) [CommRing R] (q : σ) (B N T J n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (a : Bool) (u v : ℕ) (r : Row I) : MvPolynomial σ R :=
  if r.1 = a then
    C ((N.lcmUpto : R)^J) *
      (Decode.Local.factor R q B n b m D Y ^ Fibre.blockExponent T J a *
        Decode.Local.products R q B T r.2.val u v)
  else 0

theorem map_probe (φ : R →+* K) (hN : IsUnit (N.factorial : R))
    (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    (hu : L ≤ N*T) (x : σ → R) (o : Mon σ j) (a : Bool) (u v : Fin L) (r : Row I) :
    φ (coeff o.val (translate x (polynomial R q B N T J n b m D Y a u.val v.val r))) =
      Fibre.coupledProbe q B N T J j I
        (Fibre.multiplier K q B n b m D Y) (φ ∘ x) a u.val v.val r o := by
  rw [polynomial, Fibre.coupledProbe, Matrix.of_apply]
  by_cases hr : r.1 = a
  · rw [ite_eq_left hr, ite_eq_left hr, map_mul, translate_C, coeff_C_mul_apply]
    exact Decode.Local.map_entry φ hN hn hT (hi _ _ r.2.property)
      (u.isLt.trans_le hu) (v.isLt.trans_le hu) B J b m D Y x o.val _
  · simp [hr]

def entry (K : Type) [Field K] (q : σ) (B N T J n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (x : σ → K)
    (a : Bool) (u v : Fin L) (r : Row I) (o : Mon σ J) : K :=
  Fibre.coupledProbe q B N T J J I
    (Fibre.multiplier K q B n b m D Y) x a u.val v.val r o

theorem local_shift_dvd [Fintype σ] {x y : σ → R} {p : R}
    (hx : ∀ i, p ∣ x i - y i) (ht : j + d ≤ J + 1) (F : MvPolynomial σ R)
    (o : Mon σ J) :
    p^d ∣ (if j < o.val.degree then 0 else coeff o.val (translate x F)) -
      ∑ k : Mon σ J, coeff k.val (translate y F) * paddedShift J j x y k o := by
  by_cases ho : o.val.degree ≤ j
  · simp only [paddedShift, Matrix.of_apply, dite_eq_left ho, ite_eq_right (not_lt.mpr ho)]
    exact shift_dvd hx ht _ ⟨o.val,ho⟩
  · simp [paddedShift, ho, lt_of_not_ge ho]

def change [NumberField K] (w : FinPlace K) (j J : ℕ) (x y : σ → 𝓞 K)
    (m k : Mon σ J) : K :=
  Local.includeRing w (paddedShift J j (Local.toLocal w ∘ x) (Local.toLocal w ∘ y) k m)

theorem one_column [Fintype σ] [NumberField K]
    (w : PPlace K ℓ) (hℓ : N < ℓ)
    {x y : σ → 𝓞 K}
    (hx : ∀ i, w.val.abv ((x i:K)-y i) ≤ w.val.abv (ℓ:K))
    (ht : j + d ≤ J+1) (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) (hu : L ≤ N*T)
    (o : Mon σ J) (a : Bool) (u v : Fin L) (r : Row I) :
    w.val.abv ((if j < o.val.degree then 0 else
        entry K q B N T J n b m D Y (Readout.coefficient ∘ x) a u v r o) -
      ∑ k : Mon σ J, entry K q B N T J n b m D Y (Readout.coefficient ∘ y) a u v r k *
        change w.val j J x y o k) ≤ w.val.abv ((ℓ:K)^d) := by
  let R := Local.integers w.val
  let φ := Local.includeRing w.val
  let X' := Local.toLocal w.val ∘ x
  let Y' := Local.toLocal w.val ∘ y
  let A := polynomial R q B N T J n b m D Y a u.val v.val r
  have hd : ∀ i, (ℓ:R) ∣ X' i - Y' i := fun i => Local.sub_dvd w.val (hx i)
  have hh := Local.transport w.val (local_shift_dvd hd ht A o)
  have hmap (z : σ → 𝓞 K) (k : Mon σ J) :
      φ (coeff k.val (translate (Local.toLocal w.val ∘ z) A)) =
        entry K q B N T J n b m D Y (Readout.coefficient ∘ z) a u v r k :=
    map_probe φ (Local.factorial_unit w hℓ) hn hT hi hu _ k a u v r
  change w.val.abv (φ (_ - ∑ k : Mon σ J, coeff k.val (translate Y' A) *
    paddedShift J j X' Y' k o)) ≤ _ at hh
  simp only [map_sub, map_sum, map_mul, apply_ite φ, map_zero] at hh
  unfold X' Y' at hh
  simp only [hmap] at hh
  exact hh

end Binomial

end Consecutive.IntegerProbe
end
end
end FileCRTBinomial
