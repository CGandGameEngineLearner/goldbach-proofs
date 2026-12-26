import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.EvenFibers
import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part048
import Conjectures.Erdos.P388.Part050
import Conjectures.Erdos.P388.Part051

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

-- Runs.LabelReadout
section FileLabelReadout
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

variable {K C F U H O σ J Y : Type} {P : ProbeParameters}
  [Field K] [Fintype C] [Fintype F] [Fintype U] [Fintype H]

structure Accept [Fintype O] (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (Q : Supply C F U H K) (J Y : Type) : Prop where
  hz : ∀ i, Q.spans (Integral.probeMap coefficient (aux W S i))
  hz₀ : Q.spans (Integral.probeMap coefficient (probe W S P.star false))
  hs : ∀ i, ∃ L : Reader P.Target J Y O U H K,
    L.good (Integral.probeMap coefficient (aux W S i))
  hs₀ : ∃ L : Reader P.Target J Y O U H K,
    L.good (Integral.probeMap coefficient (probe W S P.star false))

variable {j k : ℕ} [Finite σ] {x : P.I → P.Target → σ → K}
  {w : U → MvPolynomial σ K} {W : Tags P (Mon σ k) U (𝓞 K)}
  {S : Rows P H (Mon σ k) (𝓞 K)}

omit [Fintype U] [Fintype H] in
lemma map_target {r : P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ t, rowsMap S coefficient (P.star,t) false =
      matrixAt k (x P.star t) (r t)) :
    Integral.probeMap coefficient (probe W S P.star false) =
      pad j (jetProbe k (x P.star) w r) := by
  have he := congrFun hw P.star
  rw [Rank.allTags,ite_eq_left rfl] at he
  rw [probe,Integral.map_couple]
  rw [← pad_matrix]
  congr 1
  · exact funext hr

omit [Fintype U] [Fintype H] in
lemma map_aux (i : Helpers P) {r : P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ t, rowsMap S coefficient (i.val,t) false -
      rowsMap S coefficient (i.val,t) true =
      matrixAt k (x i.val t) (r t)) :
    Integral.probeMap coefficient (aux W S i) = jetProbe k (x i.val) w r := by
  have he := congrFun hw i.val
  rw [Rank.allTags,ite_eq_right i.property] at he
  rw [aux,probe,probe,Integral.couple_sub,Integral.map_couple,← couple_matrix]
  congr 1
  · funext t
    rw [← hr t]
    ext i q
    simp [rowsMap]

theorem accept_of_jets {Q : Supply C F U H K} {q : ℕ}
    {r : P.I → P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr₀ : ∀ t, rowsMap S coefficient (P.star,t) false =
      matrixAt k (x P.star t) (r P.star t))
    (hr : ∀ i : Helpers P, ∀ t, rowsMap S coefficient (i.val,t) false -
      rowsMap S coefficient (i.val,t) true = matrixAt k (x i.val t) (r i.val t))
    (ht : ∀ i : Helpers P, Tested Q (Fin q) Y (jetProbe k (x i.val) w (r i.val)))
    (ht₀ : Tested Q (Fin q) Y (jetProbe j (x P.star) w (r P.star)))
    (hj : j ≤ k) :
    Accept W S Q (Fin q) Y := by
  have tgt := map_target hw hr₀
  have aux' (i : Helpers P) := map_aux i hw (hr i)
  have t : Tested Q (Fin q) Y (Integral.probeMap coefficient (probe W S P.star false)) :=
    tgt.symm ▸ ht₀.padded hj
  have a (i : Helpers P) :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (aux W S i)) := by
    rw [aux']
    exact ht i
  exact ⟨fun i => (a i).span,t.span,fun i => (a i).read,t.read⟩

end Consecutive.Label
end
end
end FileLabelReadout

-- Runs.LabelTest
section FileLabelTest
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

variable {K C F U V H σ Y : Type} {P : ProbeParameters}
  [Field K] [Fintype C] [Fintype F] [Fintype U] [Fintype H]
  {I : Bool → Finset (σ →₀ ℕ)} {j k q : ℕ} [Finite σ]
  {x : P.I → P.Target → σ → K}
  {w : U → MvPolynomial σ K} {W : Tags P (Mon σ k) U (𝓞 K)}
  {S : Rows P H (Mon σ k) (𝓞 K)} {h : Bool → MvPolynomial σ K}
  {G : Matrix H (Decode.Row I) K}

def Coupled (W : Tags P (Mon σ k) U (𝓞 K)) (S : Rows P H (Mon σ k) (𝓞 K))
    (j : ℕ) (x : P.I → P.Target → σ → K) (w : U → MvPolynomial σ K)
    (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ K)
    (G : Matrix H (Decode.Row I) K) :=
  ∀ i a, Integral.probeMap coefficient (probe W S i a) =
    couple (Rank.allTags P j k w x i)
      (fun n => G * Decode.probe k I h (x i n) a)

def blockChoice (P : ProbeParameters) (i : P.I) : Bool → K :=
  if i = P.star then pick false else pick false - pick true

def polyRow (P : ProbeParameters) (I : Bool → Finset (σ →₀ ℕ))
    (h : Bool → MvPolynomial σ K) (G : Matrix H (Decode.Row I) K)
    (i : P.I) (_ : P.Target) : H → MvPolynomial σ K :=
  change G (weighted I h (blockChoice P i))

omit [Fintype H] [Fintype U] in
theorem Coupled.target (hC : Coupled W S j x w I h G) :
    Integral.probeMap coefficient (probe W S P.star false) =
      pad j (jetProbe k (x P.star) w (polyRow P I h G P.star)) := by
  rw [hC,Rank.allTags,ite_eq_left rfl,←pad_matrix]
  simp only [polyRow,blockChoice,ite_true,change_matrix,pick_matrix]

omit [Fintype H] [Fintype U] in
theorem Coupled.auxiliary (hC : Coupled W S j x w I h G) (i : Helpers P) :
    Integral.probeMap coefficient (aux W S i) =
      jetProbe k (x i.val) w (polyRow P I h G i.val) := by
  rw [←couple_matrix]
  have he := hC i.val false
  have he' := hC i.val true
  rw [Rank.allTags,ite_eq_right i.property] at he he'
  funext n o v v' r
  rw [aux]
  change coefficient ((probe W S i.val false - probe W S i.val true) n o v v' r) = _
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub]
  change Integral.probeMap coefficient (probe W S i.val false) n o v v' r -
    Integral.probeMap coefficient (probe W S i.val true) n o v v' r = _
  rw [he,he']
  simp only [polyRow,blockChoice,ite_eq_right i.property,change_matrix,
    diff_matrix,Matrix.mul_sub,couple,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem Coupled.accept {Q : Supply C F U H K} (hC : Coupled W S j x w I h G)
    (Haux : ∀ i : Helpers P,
      Tested Q (Fin q) Y (jetProbe k (x i.val) w (polyRow P I h G i.val)))
    (Htgt : Tested Q (Fin q) Y (jetProbe j (x P.star) w (polyRow P I h G P.star)))
    (hj : j ≤ k) :
    Accept W S Q (Fin q) Y := by
  have e (i : Helpers P) :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (aux W S i)) := by
    rw [hC.auxiliary]
    exact Haux i
  have e₀ :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (probe W S P.star false)) := by
    rw [hC.target]
    exact Htgt.padded hj
  exact ⟨fun i => (e i).span,e₀.span,fun i => (e i).read,e₀.read⟩

variable [DecidableEq σ] [DecidableEq P.Target]
  {v : σ → ℝ} {b : ℝ} {G' : Matrix (Decode.Row I) H K}

omit [Finite σ] in
lemma polyRow_left (hg : G' * G = 1) (i : P.I)
    (hx : Decode.Separated (x i) v b) (hv : ∀ l, v l ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hh : h false = 1) :
    StackBound.HasLeftInv (ordinary j (x i) (polyRow P I h G i)) := by
  apply change_full hg
  apply weighted_full hx hv hcov
  · simp [hh]
  · by_cases hi : i = P.star <;> simp [blockChoice,hi,pick]

theorem Coupled.test [CharZero K] {b₀ : F → H → U → K} {d : C → U → K}
    {J : C → MvPolynomial σ K}
    (hC : Coupled W S j x w I h G) (hg : G' * G = 1)
    (s : Scheme σ Y q j)
    (ht : Triple w d J)
    (hr : ∀ i, Represent w b₀ (polyRow P I h G i))
    (hw : ∀ i, Select j (x i) (fun _ => w) s.first)
    (hx : ∀ i, Decode.Separated (x i) v b) (hv : ∀ l, v l ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hh : h false = 1) (hj : j ≤ k) :
    Accept W S (supply d b₀) (Fin q) Y := by
  have full (i : P.I) := polyRow_left hg i (hx i) hv hcov hh
  exact hC.accept (fun i => tested_more s ht (hr i.val) (hw i.val) (full i.val) hj)
    (tested s ht (hr P.star) (hw P.star) (full P.star)) hj

end Consecutive.Label
end
end
end FileLabelTest

-- Runs.LabelPair
section FileLabelPair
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

variable {K σ Z : Type} {P : ProbeParameters}
  [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] [Fintype Z]
  [DecidableEq P.Target] {j k T m n a b l : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {M : MvPolynomial σ K}
  {x : P.I → P.Target → σ → K}
  {W : Tags P (Mon σ k) (Box m n) (𝓞 K)}
  {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)}
  {v : σ → ℝ} {β : ℝ}

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
lemma change_id {R : Type} [Fintype R] [DecidableEq R] (r : R → MvPolynomial σ K) :
    change 1 r = r := by
  funext t
  simp [change,lin, Matrix.one_apply,apply_ite]

theorem Pair.accept (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hC : Coupled W S j x (grid (X p.i) (X p.j)) I
      (Decode.multiplier M T k) 1)
    (hgrid : ∀ i, ∃ d f : Finset K, (∀ t, x i t p.i ∈ d) ∧
      (∀ t, x i t p.j ∈ f) ∧ d.card * (j+1) ≤ m ∧ f.card * (j+1) ≤ n)
    (hinj : ∀ i, Function.Injective (fun t => (x i t p.i, x i t p.j)))
    (hx : ∀ i, Decode.Separated (x i) v β) (hv : ∀ t, v t ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost β j))
    (ha : ∀ r : Decode.Row I, r.2.val p.i < a*m)
    (hb : ∀ r : Decode.Row I, r.2.val p.j < b*n)
    (hl : ∀ r : Decode.Row I, ∀ z, r.2.val (p.e z) < l)
    (hj : j ≤ k) :
    ∃ Q : Supply (Fin (3*m*(3*n))) (Fibres Bool Z a b l)
      (Box m n) (Decode.Row I) K,
      Accept W S Q (Fin (side j * side j)) (Rest Z j) := by
  let s := double j p.i p.j p.ne p.e p.hi p.hj
  have hc : Function.Injective (fun i : Fin (3*m*(3*n)) => (i.val : K)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  refine ⟨supply (fun (i : Fin (3*m*(3*n))) v => (i.val : K)^encode (3*m) v)
    (p.rows hm hn ha hb hl), ?_⟩
  refine hC.test (one_mul _) s (box_triple (X p.i) (X p.j) hc) ?_ ?_ hx hv hcov rfl hj
  · intro i
    unfold polyRow
    simp only [change_id]
    exact p.rep hm hn ha hb hl (fun _ : P.Target => Decode.multiplier M T k)
      (fun _ => blockChoice P i)
  · intro i
    obtain ⟨_,_,hd,hf,h₁,h₂⟩ := hgrid i
    exact double_tags p.i p.j p.ne p.e p.hi p.hj hd hf (hinj i) h₁ h₂

end Consecutive.Label
end
end
end FileLabelPair

-- Runs.TransportAdequate
section FileTransportAdequate
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Consecutive.Price Consecutive.Price.Readout
open OAI.NumberTheory.ABC.Transport (Box)

variable {P : ProbeParameters} {T : ℕ} {K : Type} [Field K]
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Readers.card_full (r : Readers P T v E)
    {O U H : Type} [Finite O] [Finite U] [Finite H]
    {a b c e : ℕ} (ht : Nat.card (Tag (Helpers P)) ≤ T) (hn : Nat.card P.Target ≤ T)
    (hD : Fintype.card r.b.D ≤ T ^ e) (hO : Nat.card O ≤ T ^ a)
    (hU : Nat.card U ≤ T ^ b) (hH : Nat.card H ≤ T ^ c) :
    Nat.card (Full r O U H) ≤ T ^ (2 + 4 * (e * P.σ.n) + a + 2*b + c) := by
  have dm : Nat.card (Box P.s r.b.start) ≤ T ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.le_of_dvd Fintype.card_pos r.b.minus_even.dvd).trans hD
  have dp : Nat.card (Box P.s r.b.hub) ≤ T ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.le_of_dvd Fintype.card_pos r.b.plus_even.dvd).trans hD
  have d : Nat.card r.b.D ≤ T ^ e := by rwa [Nat.card_eq_fintype_card]
  simp only [Full, Rank.Block, Placement.Raw, Placement.Body, Label.Col, Space,
    Rank.Channels, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  calc
    _ ≤ T * ((T * ((T^e)^P.σ.n * T^a)) *
        (((T^e)^P.σ.n * ((T^e)^P.σ.n * (T^b * (T^b * (T^e)^P.σ.n)))) * T^c)) := by
      gcongr
    _ = _ := by ring

theorem adequate (P : ProbeParameters)
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} (e a b c : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ (r : Readers P T v E)
      {O U H : Type} [Finite O] [Finite U] [Finite H],
      Fintype.card r.b.D ≤ T ^ e → Nat.card O ≤ T ^ a →
      Nat.card U ≤ T ^ b → Nat.card H ≤ T ^ c →
      Numeric.Adequate P T (Nat.card (Full r O U H)) := by
  filter_upwards [eventually_ge_atTop (Nat.card (Tag (Helpers P))),
    eventually_ge_atTop (Nat.card P.Target),
    Numeric.enough_eventually P (2 + 4 * (e * P.σ.n) + a + 2*b + c)]
    with T ht hn enough
  intro r O U H _ _ _ hd ho hu hh
  exact enough _ (r.card_full ht hn hd ho hu hh)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportAdequate

-- Runs.TransportLocal
section FileTransportLocal
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {P : ProbeParameters} {T : ℕ} {K : Type} [Field K] [NumberField K]
    {v : P.I → Column P → 𝓞 K}

theorem integralMod_local {i : P.I} {x y : 𝓞 K} {b : ℕ}
    (h : integralMod K P i b x y) (w : FinPlace K) :
    w.abv ((y : K) - (x : K)) ≤ w.abv ((P.prime i : K) ^ b) := by
  obtain ⟨c, hc⟩ := h
  have eq : (x : K) - (y : K) = (P.prime i : K) ^ b * (c : K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hc
  rw [← neg_sub, w.abv.map_neg, eq, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)

theorem Readers.integral_local (r : Readers P T v (integralMod K P))
    (i : P.I) (hi : i ≠ P.star) (w : FinPlace K) (j : Column P) (x y : r.b.D) :
    w.abv ((r.A.total P.star j x y : K) - (r.A.total i j x y : K)) ≤
      w.abv ((P.prime i : K) ^ P.prec T) :=
  integralMod_local (r.cong i hi j x y) w

theorem Readers.integral_match (r : Readers P T v (integralMod K P))
    {S : Finset ℕ} (hs : ∀ p ∈ S, ∃ i, i ≠ P.star ∧ P.prime i = p)
    (w : FinPlace K)
    (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ) ^ P.prec T) : K)) < 1) :
    ∃ i, i ≠ P.star ∧ w.resPrime.val = P.prime i ∧
      ∀ j x y, w.abv ((r.A.total P.star j x y : K) - (r.A.total i j x y : K)) ≤
        w.abv ((↑(∏ p ∈ S, (p : ℤ)^P.prec T) : K)) := by
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hs p hp
    exact P.prime_prime i hi
  obtain ⟨hp, he⟩ := Gamma.local_modulus w hS hw
  obtain ⟨i, hi, heq⟩ := hs _ hp
  refine ⟨i, hi, heq.symm, ?_⟩
  rw [he, ← heq]
  exact r.integral_local i hi w

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportLocal
