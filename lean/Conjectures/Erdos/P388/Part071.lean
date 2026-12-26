import Conjectures.Erdos.P388.Part052
import Conjectures.Erdos.P388.Part053
import Conjectures.Erdos.P388.Part064
import Conjectures.Erdos.P388.Part070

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

-- Runs.PriceGrid
section FilePriceGrid
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial Filter
open scoped Classical

namespace Grid

variable {K σ Z : Type} {P : ProbeParameters} [Field K] [NumberField K]
  [Fintype σ] [DecidableEq σ]
variable {m n j k T : ℕ} {x : P.I × P.Target → σ → ℤ}
  {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}

abbrev points (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ) :=
  fun i t => Int.castRingHom K ∘ x (i,t)

abbrev axes (p : Label.Pair σ Z) (m n j : ℕ) (L : Type) [CommRing L] :
    Label.Box (m*(j+1)) (n*(j+1)) → MvPolynomial σ L :=
  Label.grid (X p.i) (X p.j)

abbrev tags (K : Type) [Field K] (p : Label.Pair σ Z) (m n j k : ℕ)
    (x : P.I × P.Target → σ → ℤ) :=
  Rank.Moving.columns (P := P) K j k x (axes p m n j ℤ)

abbrev rows (K : Type) [Field K] (k T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (f : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → ℤ) :=
  Rank.Moving.ordinary (P := P) K k T I f x

omit [NumberField K] [DecidableEq σ] [Fintype σ] in
theorem coupled_columns (p : Label.Pair σ Z) :
    Readout.tagsMap (tags K p m n j k x) Readout.coefficient =
      Rank.allTags P j k (axes p m n j K) (points (P := P) K x) := by
  have hr : (Readout.coefficient : 𝓞 K →+* K).comp (Int.castRingHom (𝓞 K)) =
      Int.castRingHom K := Subsingleton.elim ..
  rw [tags, Rank.Moving.columns, Rank.allTags_map]
  have ha : (fun v => MvPolynomial.map Readout.coefficient
      (MvPolynomial.map (Int.castRingHom (𝓞 K)) (axes p m n j ℤ v))) = axes p m n j K := by
    simp only [MvPolynomial.map_map,hr]
    simpa only [axes, map_X] using Rank.map_grid (a := m*(j+1)) (b := n*(j+1))
      (Int.castRingHom K) (X (R := ℤ) p.i) (X p.j)
  rw [ha]
  congr 1

omit [NumberField K] [DecidableEq σ] [Fintype σ] in
theorem coupled_rows (i : P.I × P.Target) (a : Bool) :
    Readout.rowsMap (rows (P := P) K k T I f x) Readout.coefficient i a =
      Decode.probe k I (Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k)
        (points (P := P) K x i.1 i.2) a := by
  have hr : (Readout.coefficient : 𝓞 K →+* K).comp (Int.castRingHom (𝓞 K)) =
      Int.castRingHom K := Subsingleton.elim ..
  change ((Decode.probe k I (IntegerProbe.factor f T k) (x i) a).map
    (Readout.coefficient.comp (Int.castRingHom (𝓞 K)))) = _
  rw [hr, Decode.map_probe]
  have he : (fun t => MvPolynomial.map (Int.castRingHom K) (IntegerProbe.factor f T k t)) =
      Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k := by
    funext t
    cases t <;> simp [IntegerProbe.factor, Decode.multiplier]
  rw [he]

omit [NumberField K] in
theorem coupled (p : Label.Pair σ Z) :
    Label.Coupled (tags K p m n j k x) (rows (P := P) K k T I f x)
      j (points (P := P) K x) (axes p m n j K) I
      (Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k) 1 :=
  Label.coupled_plain (coupled_columns p) (coupled_rows)

end Grid

end Consecutive.Price
end
end
end FilePriceGrid

-- Runs.PriceGridPlan
section FilePriceGridPlan
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial Filter
open scoped Classical

namespace Grid

variable {K σ Z : Type} {P : ProbeParameters} [Field K] [NumberField K]
  [Fintype σ] [DecidableEq σ]
variable {m n j k T : ℕ} {x : P.I × P.Target → σ → ℤ}
  {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}

open Label

variable [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
variable [Fintype Z]

omit [DecidableEq σ] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
    [Fintype Z] in
theorem matched (p : Pair σ Z) {primes : Finset ℕ}
    (hc : ∀ q ∈ primes, ∃ i, i ≠ P.star ∧ P.prime i = q)
    (hi : PrimeTransport.Integral P x) (ht : j + P.prec T ≤ k + 1) :
    Readout.Matches P T (integralMod K P) primes (tags (P := P) K p m n j k x) (rows (P := P) K k T I f x) := by
  refine (Rank.Moving.on_grid (P := P) K j k T I x (axes p m n j ℤ) f).matches ht ?_
  intro q hq w
  obtain ⟨i,hne,rfl⟩ := hc q hq
  refine ⟨⟨i,hne⟩, fun _ _ h => integralMod_local h w.val, fun l t => ?_⟩
  have hs : 0 < P.s := lt_of_lt_of_le (by norm_num) P.s_lo
  have h := dvd_trans (dvd_pow_self (P.prime i : ℤ) hs.ne') (hi.cong i hne l t)
  exact (Int.modEq_iff_dvd.mpr h).symm

variable {v : σ → ℝ} {Γ g c β ρ δ : ℝ} {primes : Finset ℕ}

def otherCharge (Z : Type) (c ρ δ : ℝ) : ℝ :=
  basisCost Z c ρ δ (radix c ρ δ)

set_option maxHeartbeats 240000 in
theorem possible
    (p : Pair σ Z) (hN : m*n = Nat.card P.Target)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (hy : δ ≤ n * v p.j)
    (he : ∀ z, δ ≤ v (p.e z)) (hb : m * v p.i + n * v p.j ≤ β)
    (hx : ∀ i, p.Panel (points (P := P) K x i) m n)
    (hc : ∀ q ∈ primes, ∃ i, i ≠ P.star ∧ P.prime i = q)
    (hInt : PrimeTransport.Integral P x)
    (hρ : P.σ.rho ≤ ρ/2)
    (hfee : Numeric.channelFloor P.σ.S (log 1296) (otherCharge Z c ρ δ) ≤ P.σ.n)
    (cert : Readout.Certified T (rows (P := P) K k T (Decode.sets hv Γ g c T) f x)
      (fun i j => (x i j : 𝓞 K)))
    {a : ℝ} {d : ℤ}
    (bud : Readout.Entries T (tags (P := P) K p m n j k x)
      (rows (P := P) K k T (Decode.sets hv Γ g c T) f x) a d)
    (ho : Nat.card (Mon σ k) ≤ T^(2*Fintype.card σ))
    (hu : Nat.card (Box (m*(j+1)) (n*(j+1))) ≤ T^6)
    (hr : Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1)) :
    Nonempty (Readout.Plan P T (fun i j => (x i j : 𝓞 K)) (integralMod K P) primes
      (2*Fintype.card σ) 6 (2*Fintype.card σ+1)) := by
  have hcpl := coupled (K := K) (P := P) (x := x) (f := f)
    (I := Decode.sets hv Γ g c T) (T := T) (j := j) (k := k) (m := m) (n := n) p
  obtain ⟨Q, hQ⟩ := p.supply (P := P) (k := k) (j := j) (T := T) (m := m) (n := n) (M := MvPolynomial.map (Int.castRingHom K) f) plan hΓ hv hv' hT hK hj hd hi hy he hb hx hcpl
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hy)
  have hrad : 0 < radix c ρ δ := radix_pos plan hd
  have : NeZero (nPair m n j) := ⟨by unfold nPair; positivity⟩
  have : NeZero (radix c ρ δ) := ⟨hrad.ne'⟩
  have : NeZero (side j * side j) := ⟨by unfold side; positivity⟩
  exact ⟨{
    vars := σ, U := Box (m*(j+1)) (n*(j+1)), H := Decode.Row (Decode.sets hv Γ g c T)
    order := k, W := tags (P := P) K p m n j k x
    S := rows (P := P) K k T (Decode.sets hv Γ g c T) f x
    cert := cert
    a := m*(j+1), b := n*(j+1), u := 2
    J := Fin (side j * side j), Y := Rest Z j
    C := Fin (nPair m n j), F := FibreCount Z c ρ δ (radix c ρ δ) j
    dims := Rank.Moving.plan (P := P) (J := k) (j := j) K x p.i p.j hN (by omega)
    Q := Q, read := hQ
    c := log 1296, f := otherCharge Z c ρ δ
    hc := pair_cost j hN, hf := basis_charge Z c ρ δ (radix c ρ δ) j
    hfee := Numeric.channel_floor _ hfee
    matchCols := matched (m := m) (n := n) (K := K) (P := P) p hc hInt (Numeric.prec_le _ _ hρ hK hj)
    x := a, d := d, bud := bud
    orders := ho, tags := hu, rows := hr }⟩

end Grid

end Consecutive.Price
end
end
end FilePriceGridPlan
