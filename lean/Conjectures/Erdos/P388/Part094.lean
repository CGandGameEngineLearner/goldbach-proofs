import Conjectures.Erdos.P388.Part053
import Conjectures.Erdos.P388.Part069
import Conjectures.Erdos.P388.Part070
import Conjectures.Erdos.P388.Part093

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

-- Runs.CRTFibreEntries
section FileCRTFibreEntries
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
variable {z : P.Target → σ → ℤ} {A : Bool → P.Target → Fibre.ProbeIndex I j L → ℤ}
variable {Q : Prices T J} {g : ℤ}

theorem OnFibre.other_zero (hg : OnFibre j G S q B N T n b m D Y x)
    (i : P.I) (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L)
    (r : Row I) (h : r.1 ≠ a) :
    Readout.coefficient (Readout.probe G S i a l o u v r) = 0 := by
  change (Readout.probe G S i a l o u v r : K) = 0
  rw [hg]
  simp [entry, Fibre.coupledProbe, h]

theorem OnFibre.delta_bound (hg : OnFibre j G S q B N T n b m D Y x)
    (i : P.I) (w : InfinitePlace K) (l : P.Target)
    (o : Mon σ J) (u v : Fin L) (r : Row I) {R : ℝ}
    (h : ∀ a, w ((Readout.probe G S i a l o u v r : 𝓞 K) : K) ≤ R) :
    w ((Readout.delta G S i l o u v r : 𝓞 K) : K) ≤ R := by
  change w (Readout.coefficient (Readout.delta G S i l o u v r)) ≤ R
  simp only [Readout.delta, Pi.sub_apply, map_sub]
  cases hr : r.1
  · rw [hg.other_zero i true l o u v r (by simp [hr]),sub_zero]
    exact h false
  · rw [hg.other_zero i false l o u v r (by simp [hr]),zero_sub]
    have he : w (-1:K) = 1 := by simpa using w.map_intCast (-1)
    rw [neg_eq_neg_one_mul,map_mul,he,one_mul]
    exact h true

theorem OnFibre.target_integer (hg : OnFibre j G S q B N T n b m D Y x)
    (hz : ∀ l k, x (P.star,l) k = (z l k : 𝓞 K))
    (hc : ∀ a l k, (A a l k : K) = Fibre.targetArray K q B N T J j L n b m D Y I z a l k)
    (l : P.Target) (a : Bool) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.probe G S P.star a l o u v r =
      if h : o.val.degree ≤ j then (A a l (⟨o.val,h⟩,u,v,r) : 𝓞 K) else 0 := by
  apply Subtype.ext
  change Readout.coefficient _ = Readout.coefficient _
  rw [hg.target]
  by_cases h : o.val.degree ≤ j
  · rw [ite_eq_right (not_lt.mpr h), dite_eq_left h, map_intCast, hc]
    have he : Readout.coefficient ∘ x (P.star,l) = fun i => (z l i : K) := by
      funext i
      rw [Function.comp_apply, hz, map_intCast]
    rw [he]
    rfl
  · rw [ite_eq_left (lt_of_not_ge h), dite_eq_right h, map_zero]

theorem OnFibre.entries (hg : OnFibre j G S q B N T n b m D Y x)
    (hH : Q.H = P.H) (hζ : P.σ.zeta ≤ Q.ζ) (hT : 0 ≤ P.H)
    (hz : ∀ l k, x (P.star,l) k = (z l k : 𝓞 K))
    (hs : Saving A Q g)
    (hc : ∀ a l k, (A a l k : K) = Fibre.targetArray K q B N T J j L n b m D Y I z a l k)
    (hh : ∀ i : Readout.Helpers P, ∀ (w : InfinitePlace K) l o (u v : Fin L) (r : Row I) a,
      w (entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i.val,l)) a u v r o)
        ≤ exp (exp (-140 * P.X) * Readout.weight P T)) :
    Readout.Entries T G S Q.first g := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro w l o u v r
    rw [hg.target_integer hz hc]
    split
    · rw [abs_cast]
      exact hs.arch l _
    · simp [(exp_pos _).le]
  · intro l o u v r
    rw [hg.target_integer hz hc]
    split
    · exact map_dvd (Int.castRingHom (𝓞 K)) (hs.finite l _)
    · simp
  · intro w l o u v r
    apply hg.delta_bound
    intro a
    rw [hg.target_integer hz hc]
    split
    · rw [abs_cast]
      refine (hs.upper a l _).trans (exp_le_exp.mpr ?_)
      rw [Readout.weight,hH]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hT]
    · simp [(exp_pos _).le]
  · intro i w l o u v r
    apply hg.delta_bound
    intro a
    change w (Readout.coefficient _) ≤ _
    rw [hg.helper i]
    exact hh i w l o u v r a
  · rw [Readout.weight, ← hH, ← mul_assoc]
    exact Q.first_upper
  · refine le_trans ?_ hs.gain
    rw [Readout.weight, hH]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hζ (mul_nonneg (Nat.cast_nonneg _) hT)) _

end Binomial

end Consecutive.IntegerProbe
end
end
end FileCRTFibreEntries

-- Runs.CRTFixedPlan
section FileCRTFixedPlan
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
variable {σ K : Type} [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
variable {P : ProbeParameters} [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
variable {T J j B N : ℕ} {q : σ} {v : σ → ℝ} {Γ g c β ρ δ : ℝ}
variable {x : P.I × P.Target → σ → 𝓞 K}
variable {z : P.I × P.Target → Option σ → 𝓞 K}
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}
variable {M : MvPolynomial σ K} {a : ℝ} {d : ℤ}

def axis (q : σ) : Label.Axis σ {z : σ // z ≠ q} where
  i := q
  e := Function.Embedding.subtype _
  hi := by
    rintro ⟨z,h⟩
    exact z.property h
  cover u := by
    by_cases h : u = q
    · exact Or.inl h
    · exact Or.inr ⟨⟨u,h⟩,rfl⟩

abbrev width (Λ : Type) [Fintype Λ] (j : ℕ) := Fintype.card Λ * (j+1)

def channelCost (q : σ) (c ρ δ : ℝ) :=
  Label.basisCost {z : σ // z ≠ q} c ρ δ 1

open scoped Classical

theorem plan_of_axis {Z : Type} [Fintype Z] (ax : Label.Axis σ Z)
    (pl : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j = J/2)
    (hd : 0 < δ) (hi : δ ≤ Fintype.card P.Target * v ax.i)
    (he : ∀ t, δ ≤ v (ax.e t))
    (hb : Fintype.card P.Target * v ax.i ≤ β)
    (hx : ∀ i, Function.Injective (fun l => x (i,l) ax.i))
    (hB : 0 < B) (hL : width P.Target j ≤ N*T)
    (hm : ∀ t, ∀ e ∈ Decode.sets hv Γ g c T t, e ax.i < N*T)
    (A : Rank.FibrePair.Model ax.i B N T j J (width P.Target j)
      (Decode.sets hv Γ g c T) M x)
    (hc : Readout.Certified T A.S z)
    (hs : Readout.Matches P T E primes A.W A.S)
    (hp : Readout.Entries T A.W A.S a d)
    (hn : Numeric.channelFloor P.σ.S (log 18) (Label.basisCost Z c ρ δ 1) ≤ P.σ.n)
    (h₁ : Nat.card (Mon σ J) ≤ T^(2*Fintype.card σ))
    (h₂ : Nat.card (Fin (width P.Target j)) ≤ T^3)
    (h₃ : Nat.card (Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1)) :
    Nonempty (Readout.Plan P T z E primes (2*Fintype.card σ) 3 (2*Fintype.card σ+1)) := by
  have ht : 0 < T := Nat.pos_of_ne_zero (fun e => by norm_num [e] at hT)
  have hpan : ∀ i, ax.Panel (Rank.FibrePair.coords x i) (Fintype.card P.Target) := by
    intro i
    apply Label.Axis.Panel.of_inj
    exact fun _ _ h => hx i (Subtype.ext h)
  obtain ⟨Q,hQ⟩ := ax.supply (K := K) (P := P) (m := Fintype.card P.Target) (M := M)
    (W := A.W) (S := A.S) (B := B) (N := N) (T := T) (k := J) (j := j)
    (x := Rank.FibrePair.coords (P := P) x) pl hΓ hv hv' hT hJ hj hd hi
    he hb hpan hB hL hm (Label.coupled_model (Γ := Γ) (g := g) (c := c) hv A hB ht hm)
  have hr : 0 < Label.radix c ρ δ := Label.radix_pos pl hd
  have : NeZero (Label.radix c ρ δ) := ⟨hr.ne'⟩
  have : NeZero (Label.radix c ρ δ * (j+1)) := ⟨by positivity⟩
  have : NeZero (width P.Target j) := ⟨by unfold width; positivity⟩
  have : NeZero (3 * width P.Target j) := ⟨by unfold width; positivity⟩
  have hdim : width P.Target j = Nat.card P.Target * (j+1) := by
    rw [Nat.card_eq_fintype_card]
  have hcharge := Label.single_cost (N := P.Target) j Nat.card_eq_fintype_card.symm
  have hbasis := Label.basis_charge Z c ρ δ 1 j
  have hfee := Numeric.channel_floor (c:=log 18) (f:=Label.basisCost Z c ρ δ 1) P.σ hn
  have hplan := A.plan hB ht hL hdim (by omega)
  have : NeZero (Label.singleSide j) := ⟨Nat.succ_ne_zero _⟩
  exact ⟨Readout.Plan.mk σ (Fin (width P.Target j))
    (Row (Decode.sets hv Γ g c T)) J A.W A.S hc (width P.Target j) 1 1
    (Fin (Label.singleSide j)) (Label.Rest Z j) (Fin (3 * width P.Target j))
    (Label.FibreCount Z c ρ δ 1 j)
    hplan Q hQ (log 18) (Label.basisCost Z c ρ δ 1) hcharge hbasis hfee hs a d hp h₁ h₂ h₃⟩

end Binomial

end Consecutive.IntegerProbe
end
end
end FileCRTFixedPlan
