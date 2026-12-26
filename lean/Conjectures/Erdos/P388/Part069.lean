import Conjectures.Erdos.P388.Part062
import Conjectures.Erdos.P388.Part067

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

-- Runs.RankMoving
section FileRankMoving
section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open Consecutive.Decode Consecutive.Label
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Witt
open MvPolynomial NumberField Filter
open Real (exp)

variable {P : ProbeParameters} {σ K V : Type} [Field K] [Fintype σ]
  {j J a b d T : ℕ} {Ns : ℝ}

theorem IntegralDims.small [Fintype P.Target] [Fintype V]
    {M : Tags P (Mon σ J) V (𝓞 K)} (D : IntegralDims P σ M a b d Ns)
    {A : Finset (Helpers P)} (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    SmallTags M Ns A :=
  Eventually.of_forall fun _ _ φ => ⟨D.target φ,D.helpers φ A hA⟩

namespace Moving

def columns (K : Type) [Field K] (j J : ℕ) (x : P.I × P.Target → σ → ℤ)
    (w : V → MvPolynomial σ ℤ) : Tags P (Mon σ J) V (𝓞 K) :=
  allTags P j J (fun v => MvPolynomial.map (Int.castRingHom _) (w v))
    (fun i t => Int.castRingHom _ ∘ x (i,t))

def ordinary (K : Type) [Field K] (J T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (f : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → ℤ) :
    Rows P (Row I) (Mon σ J) (𝓞 K) :=
  fun i t => (Decode.probe J I (IntegerProbe.factor f T J) (x i) t).map (Int.castRingHom _)

variable {x : P.I × P.Target → σ → ℤ} {w : V → MvPolynomial σ ℤ}
    {f : MvPolynomial σ ℤ} {I : Bool → Finset (σ →₀ ℕ)}

omit [Fintype σ] in
theorem columns_eq (K : Type) [Field K] (j J : ℕ) (x : P.I × P.Target → σ → ℤ)
    (w : V → MvPolynomial σ ℤ) (i : P.I) (t : P.Target) :
    columns K j J x w i t =
    (allTags P j J w (fun i t => x (i,t)) i t).map (Int.castRingHom _) := by
  rw [columns,allTags,allTags]
  split
  · exact (congrFun ((map_keep (Int.castRingHom (𝓞 K))
      (fun o : Mon σ J => o.val.degree ≤ j) (tags J w (fun k => x (i,k)))).trans
      (congrArg (keepOrders (fun o : Mon σ J => o.val.degree ≤ j))
        (map_tags (Int.castRingHom (𝓞 K)) w (fun k => x (i,k)) J))) t).symm
  · exact (congrFun (map_tags (Int.castRingHom (𝓞 K)) w (fun k => x (i,k)) J) t).symm

theorem coupled_monomials (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ)
    (T J : ℕ) (x : P.Target → σ → ℤ) (w : V → MvPolynomial σ ℤ) (a : Bool) :
    couple (tags J w x) (fun l => Decode.probe J I (IntegerProbe.factor f T J) (x l) a) =
      IntegerProbe.coupled I f T J J x w a := by
  rw [IntegerProbe.coupled, ← couple_tags]
  congr 1
  funext l
  ext r m
  simp only [Decode.probe,Matrix.of_apply,IntegerProbe.row]
  split <;> simp

theorem on_grid (K : Type) [Field K] (j J T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (x : P.I × P.Target → σ → ℤ) (w : V → MvPolynomial σ ℤ)
    (f : MvPolynomial σ ℤ) :
    IntegerProbe.OnGrid j (columns K j J x w) (ordinary K J T I f x) f T x w := by
  intro i a l o v v' r
  have he : Readout.probe (columns K j J x w) (ordinary K J T I f x) i a l o v v' r =
      (couple (allTags P j J w (fun i t => x (i,t)) i)
        (fun t => Decode.probe J I (IntegerProbe.factor f T J) (x (i,t)) a) l o v v' r :
        ℤ) := by
    simp [Readout.probe,columns_eq,ordinary,couple,Int.cast_sum]
  rw [he,allTags]
  by_cases h : i = P.star
  · rw [ite_eq_left h,keep_couple,coupled_monomials (P := P)]
    by_cases ho : o.val.degree ≤ j
    · simp [h,ho,not_lt.mpr ho]
    · simp [h,ho,lt_of_not_ge ho]
  · simp [h,coupled_monomials (P := P)]

end Moving
end Consecutive.Rank
end
end
end FileRankMoving

-- Runs.RankFibreModel
section FileRankFibreModel
section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)}

def coords (x : P.I × P.Target → σ → 𝓞 K) (i : P.I) (t : P.Target) :=
  coefficient ∘ x (i,t)

def columns (q : σ) (B T j J L : ℕ) (x : P.I × P.Target → σ → 𝓞 K) :=
  allTags P j J (vec K q B T L) (coords x)

def scale (K : Type) [Field K] (N J : ℕ) (p : Mon σ J × Mon σ J) :=
  weight K N J p.2

structure Model (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : P.I × P.Target → σ → 𝓞 K) where
  W : Tags P (Mon σ J) (Fin L) (𝓞 K)
  S : Rows P (Decode.Row I) (Mon σ J) (𝓞 K)
  tags_eq : tagsMap W coefficient =
    fun i t => rowScale (scale K N J) (columns q B T j J L x i t)
  rows_eq : ∀ i a, rowsMap S coefficient i a = rows q B N T J I M (coefficient ∘ x i) a

variable [CharZero K]

set_option maxHeartbeats 1000000 in
def build (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : P.I × P.Target → σ → 𝓞 K)
    (hx : ∀ i, JetLabel coefficient q B N (coefficient ∘ x i))
    (hM : ∀ i, MvPolynomial.translate (coefficient ∘ x i) M ∈ integralJets σ coefficient N.lcmUpto)
    (hT : 0 < T) (hL : L ≤ N*T) (hi : ∀ t, ∀ i ∈ I t, i q < N*T) :
    Model q B N T j J L I M x := by
  classical
  have htag (i : P.I) (t : P.Target) (p : Mon σ J × Mon σ J) (v : Fin L × Fin L) :
      ∃ a : 𝓞 K, coefficient a = rowScale (scale K N J) (columns q B T j J L x i t) p v := by
    have hh := integral_piece (z := coords x i) t (hx (i,t)) hT hL p v
    unfold columns allTags
    by_cases h : i = P.star
    · rw [ite_eq_left h,rowScale,Matrix.of_apply,keepOrders,Matrix.of_apply]
      split
      · exact hh
      · exact ⟨0,by simp⟩
    · rw [ite_eq_right h]
      exact hh
  choose w hw using htag
  have hr (i : P.I × P.Target) (a : Bool) (r : Decode.Row I) (o : Mon σ J) :=
    integral_row (hx i) hT hi (hM i) a r o
  choose y hy using hr
  refine ⟨fun i t => Matrix.of (w i t),fun i a => Matrix.of (y i a),?_,?_⟩
  · funext i t
    ext p v
    exact hw i t p v
  · intro i a
    ext r o
    exact hy i a r o

def build_fixed (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    {n : ℕ} (b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → 𝓞 K)
    (hx : ∀ i, JetLabel coefficient q B N (coefficient ∘ x i))
    (hn : n ≤ N)
    (hT : 0 < T) (hL : L ≤ N*T) (hi : ∀ t, ∀ i ∈ I t, i q < N*T) :
    Model q B N T j J L I (multiplier K q B n b m D Y) x :=
  build q B N T j J L I _ x hx (fun i => (hx i).multiplier_mem hn b m D Y)
    hT hL hi

namespace Model

variable (A : Model q B N T j J L I M x) [Fintype P.Target] [Fintype σ]

def dims [Nonempty P.Target] (hB : 0 < B)
    (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Fintype.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ A.W L 1 1 ((Fintype.card P.Target:ℝ)*(j/6+1:ℕ)) := by
  refine ⟨columns q B T j J L x, scale K N J, ?_, A.tags_eq⟩
  refine ⟨j,coords x,vec K q B T L,vecFamily K q (by exact_mod_cast hB.ne')
    (by exact_mod_cast Nat.factorial_ne_zero N) hT hL,?_,rfl⟩
  rw [hl]
  exact Uniform.fixed hj

end Model
end Consecutive.Rank.FibrePair
end
end
end FileRankFibreModel

-- Runs.RankMovingCert
section FileRankMovingCert
section
noncomputable section

namespace Consecutive.Rank.Moving

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open Consecutive.Decode Consecutive.Label
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Witt
open MvPolynomial NumberField Filter
open Real (exp)

variable {P : ProbeParameters} {σ K : Type} [Field K] [Fintype σ] [Fintype P.Target]
  {j J a b d T : ℕ} {Ns : ℝ} {x : P.I × P.Target → σ → ℤ}
  {f : MvPolynomial σ ℤ} {I : Bool → Finset (σ →₀ ℕ)}

def dims {X Y : MvPolynomial σ ℤ} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (hd : S.card ≤ d)
    (hu : Uniform P.Target P.σ.n J a b d P.σ.B Ns) :
    IntegralDims P σ
      (columns K j J x (grid (a := a) (b := b) X Y)) a b d Ns := by
  let h := Int.castRingHom K
  let v := (grid (a := a) (b := b) (MvPolynomial.map h X) (MvPolynomial.map h Y))
  let y i t := h ∘ x (i,t)
  let w := allTags P j J v y
  refine ⟨w,fun _ => 1,⟨j,y,v,Family.powers
    ((vars_map ..).trans hx) ((vars_map ..).trans hy) hd,hu,rfl⟩,?_⟩
  have hc : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = h := Subsingleton.elim ..
  rw [columns,allTags_map]
  have hw : (fun u : Box a b => MvPolynomial.map (algebraMap (𝓞 K) K)
      (MvPolynomial.map (Int.castRingHom (𝓞 K)) (grid X Y u))) = v := by
    simp only [MvPolynomial.map_map,hc]
    exact map_grid ..
  rw [hw]
  have hy' : (fun i t => (algebraMap (𝓞 K) K) ∘ Int.castRingHom (𝓞 K) ∘ x (i,t)) = y := by
    funext i t s
    exact DFunLike.congr_fun hc (x (i,t) s)
  rw [hy']
  funext i t
  ext
  simp [rowScale,w]

theorem small [Nonempty P.Target] {A : Finset (Helpers P)} {k l : ℕ}
    (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ)
    (u v : σ) (hn : k*l = Fintype.card P.Target) (hJ : J+1 ≤ 2*(j+1))
    (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    SmallTags (columns K j J x (grid (a := k*(j+1)) (b := l*(j+1)) (X u) (X v)))
      ((Fintype.card P.Target:ℝ)*(j/12+1:ℕ)^2) A := by
  classical
  refine IntegralDims.small (dims (S := {u,v}) (X := X u) (Y := X v)
    (by rw [vars_X]; simp) (by rw [vars_X]; simp) ?_ (Uniform.pair hn hJ)) hA
  exact (Finset.card_insert_le u {v}).trans (by simp)

variable [DecidableEq σ] [DecidableEq P.Target] [NeZero P.s]
  {Axis : Type} [Fintype Axis] {z : P.I × P.Target → Axis → 𝓞 K}

omit [Fintype σ] [Fintype P.Target] [Fintype Axis] in
theorem certified (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
    SimCert (fun i t => φ (z i t))
      (fun i => Decode.probe J I
        (fun a => MvPolynomial.map (Int.castRingHom _) (IntegerProbe.factor f T J a))
        (fun s => (x i s : ZMod p)))
      false (Prod.mk P.star)
      (P.σ.Cstar*T*(p:ℝ)^(P.s-1)) (P.σ.rho*T*(p:ℝ)^(P.s-1))) :
    Certified T (ordinary K J T I f x) z := by
  filter_upwards [h] with p h
  intro inst φ
  have he : (W.base.comp φ).comp (Int.castRingHom _) = Int.castRingHom (ZMod p) :=
    Subsingleton.elim ..
  have mapeq (i : P.I × P.Target) (a : Bool) :
      rowsMap (ordinary K J T I f x) (W.base.comp φ) i a =
      Decode.probe J I
        (fun a => MvPolynomial.map (Int.castRingHom _) (IntegerProbe.factor f T J a))
        (fun s => (x i s : ZMod p)) a := by
    change ((Decode.probe J I (IntegerProbe.factor f T J) (x i) a).map
      ((W.base.comp φ).comp (Int.castRingHom _))) = _
    rw [he,map_probe]
    rfl
  rw [funext fun i => funext fun a => mapeq i a]
  exact h φ

end Consecutive.Rank.Moving
end
end
end FileRankMovingCert

-- Runs.CRTFibreMatch
section FileCRTFibreMatch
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
variable [Fintype σ] {P : ProbeParameters}
variable {x : P.I × P.Target → σ → 𝓞 K}
variable {G : Readout.Tags P (Mon σ J) (Fin L) (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}

def OnFibre (j : ℕ) (G : Readout.Tags P (Mon σ J) (Fin L) (𝓞 K))
    (S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K))
    (q : σ) (B N T n b m : ℕ) (D Y : MvPolynomial σ ℤ)
    (x : P.I × P.Target → σ → 𝓞 K) : Prop :=
  ∀ i a l o u v r, (Readout.probe G S i a l o u v r : K) =
    if i = P.star ∧ j < o.val.degree then 0
    else entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i,l)) a u v r o

theorem OnFibre.target
    (hg : OnFibre j G S q B N T n b m D Y x)
    (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.coefficient (Readout.probe G S P.star a l o u v r) =
      if j < o.val.degree then 0 else
        entry K q B N T J n b m D Y (Readout.coefficient ∘ x (P.star,l)) a u v r o := by
  simpa only [true_and] using hg P.star a l o u v r

theorem OnFibre.helper
    (hg : OnFibre j G S q B N T n b m D Y x) (i : Readout.Helpers P)
    (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.coefficient (Readout.probe G S i.val a l o u v r) =
      entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i.val,l)) a u v r o := by
  simpa only [i.property, false_and, ite_false] using hg i.val a l o u v r

variable [NumberField K]
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}

theorem OnFibre.matches
    (hg : OnFibre j G S q B N T n b m D Y x)
    (ht : j + P.prec T ≤ J + 1) (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ k ∈ I t, k q < N*T) (hu : L ≤ N*T)
    (hN : ∀ ℓ ∈ primes, N < ℓ)
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∀ l k, w.val.abv ((x (P.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ:K)) :
    Readout.Matches P T E primes G S := by
  intro ℓ hℓ w
  obtain ⟨i,he,hx⟩ := h ℓ hℓ w
  refine ⟨i, he, fun l => change w.val j J (x (P.star,l)) (x (i.val,l)), ?_⟩
  intro l o u v r
  change w.val.abv (Readout.coefficient (Readout.delta G S P.star l o u v r) - _) ≤ _
  simp only [Integral.applyCols, Integral.probeMap, Readout.delta, Pi.sub_apply,
    map_sub, hg.target, hg.helper i, sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  have hw : IsNonarchimedean w.val.abv := Place.isNonarchimedean (.fin w.val) (by simp)
  refine (hw _ _).trans (max_le ?_ ?_)
  · exact one_column w (hN ℓ hℓ) (hx l) ht hn hT hi hu o false u v r
  · rw [map_neg_eq_map]
    exact one_column w (hN ℓ hℓ) (hx l) ht hn hT hi hu o true u v r

end Binomial

end Consecutive.IntegerProbe
end
end
end FileCRTFibreMatch
