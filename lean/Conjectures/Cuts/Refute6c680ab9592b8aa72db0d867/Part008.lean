import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part007
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.MasterDeletion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterDeletion

open MasterTag MasterRecord NegFifteenSupport NegFifteenProduct NegFifteenFullNeighbours
open MasterEnergy MasterThinning

variable {W d P : ℕ} {R : ℕ → ℕ} [NeZero d] [∀ a, NeZero (R a)]

set_option maxHeartbeats 480000 in
structure Sample (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ)
    {ι : Type} [Fintype ι] (Q : ℕ) [NeZero Q] (j : ι → ℕ) [∀ i, NeZero (j i)] where
  ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ
  y : ℕ → (ZMod Q)ˣ
  I : Finset ι
  place : Placement F b v α j ρ y X sel D I
  B : Finset ℕ
  sub : F ⊆ B
  target : ℕ
  hu : ∀ i ∈ B, (u i : ZMod d) = i
  hy : ∀ i ∈ B, (y i : ZMod Q) = i
  primes : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i
  old : ∀ i ∈ B, OldConditions i target d Q
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → target ^ 2 ≡ 1 [MOD M]
  p : ℝ
  hp : 0 ≤ p
  hp1 : p ≤ 1
  L : ℕ
  q : ℝ
  eq : q = 1 - (1-p)^L
  hq : 0 < q
  hq1 : q < 1
  E : ℕ
  M : ℕ
  hm : ∀ i : ℕ, 0 < i → i ≤ M → i ∣ E
  hL : E ∣ L
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L
  label : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L
  ε : ℝ
  δ : ℝ
  hε : 0 ≤ ε
  hδ : ε ≤ δ
  N : ℕ
  bound : ℕ
  H : ℕ
  n : ℕ
  z : ℕ
  hN : (∏ i, Nat.card (AddChar (Additive (ZMod (j i))ˣ) ℂ)) ≤ 2 ^ N
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ δ
  hn : n ≤ T.card
  quota : q₀ ≤ n
  gap : ∀ (ψ : Ch d) (ν : Ch Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i))‖ ^ 2)
      ≤ δ → mass ρ ν ≤ bound ∨ H < mass ρ ν
  test : ¬ pureLarge ρ B u y δ H →
    ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
      ∀ (ψ : Ch d) (ν : Ch Q) (χ : Ch (R a)),
      (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) *
        χ (Additive.ofMul (r a i))‖ ^ 2) < ε → M < orderOf χ → H < mass ρ ν
  sieve : primeLists ρ B T u y R r target E L bound (n+z) p q ε
  x : ℕ
  he : 0 ≤ e
  scaleF : (F.card : ℝ) * δ ≤ e^2
  hx : 0 < x
  htpos : 0 < t
  hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x
  hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H

set_option maxHeartbeats 480000 in
def ready (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ℕ) (_ : NeZero Q)
    (j : ι → ℕ) (_ : ∀ i, NeZero (j i)) (_ : ∀ i, IsCyclic (ZMod (j i))ˣ),
    Nonempty (Sample F b u v r α T X sel D l t e q₀ Q j)

set_option maxHeartbeats 480000 in
theorem product_of_shortage (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ)
    (hready : ready F b u v r α T X sel D l t e q₀)
    (hshort : ((T.filter (tags F b u v r α t e X D l sel)).card : ℝ) < q₀) :
    ∃ a ∈ T, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target d Q := by
  obtain ⟨ι, _, Q, _, j, _, _, ⟨s⟩⟩ := hready
  rcases witness_or_support s.ρ s.B T s.target u s.y R r s.hu s.hy s.primes s.old
    s.hd s.ht s.ht2 s.p s.hp s.hp1 s.L s.eq s.hq s.hq1 s.E s.M s.hm s.hL s.paid
    s.label s.ε s.δ s.hε s.hδ s.N s.bound s.H s.n s.z s.hN s.scale s.hn
    s.gap s.test s.sieve with ⟨a, ha, A, _, hw⟩ | ⟨U, hU, hsize, hall⟩
  · exact ⟨a, ha, A, s.target, Q, hw⟩
  · exfalso
    apply hshort.not_ge
    have hh : U ⊆ T.filter (tags F b u v r α t e X D l sel) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨hU ha,
        tag_of_support F b u v r α j s.ρ s.y X sel D s.I s.place s.B s.sub
          s.he s.scaleF s.hx s.htpos s.hcard s.hH (hall a ha)⟩
    exact s.quota.trans (by exact_mod_cast hsize.trans (Finset.card_le_card hh))

variable {Ω : Type*} [NeZero W]

set_option maxHeartbeats 480000 in
theorem product_of_sparse (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s))
    (huniform : ∀ ω ∈ Ω₀, ∀ X : Finset ℕ, X.card < h*s → (X ∩ selected ω).card ≤ k →
      ready F b u v r α T X (selected ω) D l t e q₀) :
    ∃ a ∈ T, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target d Q := by
  obtain ⟨ω, hω, X, hx, hk, hs⟩ := scarce_records F b u v r α hR hF hB hD hbin hsmall
    M Ω₀ T selected p w hρ hρ1 hq hp hw hLower hNeed hscarce
  exact product_of_shortage F b u v r α T X (selected ω) D l t e q₀
    (huniform ω hω X hx hk) hs

end BPSW.MasterDeletion
end

/- Adapted from BPSW.MasterResidual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterResidual

open BPSW.MasterDiagonal

theorem card_squarefree_divisors_le {a z L : ℕ} (S : Finset ℕ)
    (ha : 0 < a) (hz : 2 ≤ z) (hSize : a ≤ z ^ L)
    (hSquarefree : ∀ W ∈ S, Squarefree W)
    (hFactors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p) :
    (S.filter fun W => W ∣ a).card ≤ 2 ^ L := by
  let P := a.primeFactors.filter fun p => z ≤ p
  have hDvd : (∏ p ∈ P, p) ∣ a :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)).trans
      a.prod_primeFactors_dvd
  have hCard : P.card ≤ L := by
    have hProd : z ^ P.card ≤ ∏ p ∈ P, p :=
      Finset.pow_card_le_prod P (fun p => p) z (fun p hp => (Finset.mem_filter.mp hp).2)
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by decide : 1 < 2) hz)).mp
      (hProd.trans ((Nat.le_of_dvd ha hDvd).trans hSize))
  calc
    _ ≤ P.powerset.card := by
      apply Finset.card_le_card_of_injOn Nat.primeFactors
      · intro W hW
        obtain ⟨hWS, hWa⟩ := Finset.mem_filter.mp hW
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_filter.mpr
          ⟨hPrime.mem_primeFactors (hDvd.trans hWa) ha.ne', hFactors W hWS p hPrime hDvd⟩
      · intro W₁ h₁ W₂ h₂ hEq
        have h₁S := (Finset.mem_filter.mp h₁).1
        have h₂S := (Finset.mem_filter.mp h₂).1
        rw [← Nat.prod_primeFactors_of_squarefree (hSquarefree W₁ h₁S),
          ← Nat.prod_primeFactors_of_squarefree (hSquarefree W₂ h₂S), hEq]
    _ = 2 ^ P.card := Finset.card_powerset P
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hCard

variable {ι : Type*} [Fintype ι]

theorem weighted_residualCount_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    {X z j L : ℕ} {H : ℝ} (hz : 2 ≤ z) (hSize : X ^ j ≤ z ^ L)
    (hb : ∀ i, b i ≤ X) (hSquarefree : ∀ W ∈ S, Squarefree W)
    (hFactors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p)
    (hH : 0 ≤ H) (hWeight : ∀ W ∈ S, w W * (W.totient : ℝ) ≤ H) :
    (∑ W ∈ S, w W * (W.totient : ℝ) * (residualCount b W j : ℝ)) ≤
      (Fintype.card ι : ℝ) ^ (2 * j) * 2 ^ L * H := by
  let a (uv : (Fin j → ι) × (Fin j → ι)) : ℕ :=
    Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))
  let term (W : ℕ) (uv : (Fin j → ι) × (Fin j → ι)) : ℝ :=
    if integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧ W ∣ a uv then
      w W * (W.totient : ℝ) else 0
  have hExpand (W : ℕ) :
      w W * (W.totient : ℝ) * (residualCount b W j : ℝ) = ∑ uv, term W uv := by
    unfold residualCount term a
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hProd (u : Fin j → ι) : integerTupleProduct b u ≤ X ^ j := by
    have h := Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin j)))
      (f := fun k => b (u k)) (g := fun _ => X) (fun k _ => hb (u k))
    simpa only [integerTupleProduct, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hPair (uv : (Fin j → ι) × (Fin j → ι)) :
      (∑ W ∈ S, term W uv) ≤ (2 : ℝ) ^ L * H := by
    by_cases hNe : integerTupleProduct b uv.1 = integerTupleProduct b uv.2
    · simp [term, hNe, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ L) hH]
    · have hPos : 0 < a uv := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hNe))
      have hDiff : a uv ≤ X ^ j := by
        dsimp [a]
        rcases le_total (integerTupleProduct b uv.1) (integerTupleProduct b uv.2) with h | h
        · rw [Int.natAbs_natCast_sub_natCast_of_le h]
          exact (Nat.sub_le _ _).trans (hProd uv.2)
        · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
          exact (Nat.sub_le _ _).trans (hProd uv.1)
      have hd : ((S.filter fun W => W ∣ a uv).card : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast card_squarefree_divisors_le S hPos hz (hDiff.trans hSize) hSquarefree hFactors
      have hFilter : (S.filter fun W =>
          integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧ W ∣ a uv) =
          S.filter (fun W => W ∣ a uv) := by
        ext W
        simp [hNe]
      simp only [term, ← Finset.sum_filter, hFilter]
      calc
        _ ≤ ∑ W ∈ S.filter (fun W => W ∣ a uv), H :=
          Finset.sum_le_sum (fun W hW => hWeight W (Finset.mem_filter.mp hW).1)
        _ ≤ (2 : ℝ) ^ L * H := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hd hH
  calc
    _ = ∑ W ∈ S, ∑ uv, term W uv := Finset.sum_congr rfl fun W _ => hExpand W
    _ = ∑ uv, ∑ W ∈ S, term W uv := Finset.sum_comm
    _ ≤ ∑ _uv : (Fin j → ι) × (Fin j → ι), (2 : ℝ) ^ L * H :=
      Finset.sum_le_sum (fun uv _ => hPair uv)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi_const, Nat.cast_mul, Nat.cast_pow, ← pow_add, two_mul, mul_assoc]

end BPSW.MasterResidual
end

/- Adapted from BPSW.MasterUpper in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterUpper

open BPSW.MasterEnergy BPSW.MasterDiagonal BPSW.MasterResidual

variable {ι : Type*} [Fintype ι] [Nonempty ι]

structure MomentData (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (X z j L : ℕ) (H : ℝ) : Prop where
  injective : Function.Injective b
  prime : ∀ i, (b i).Prime
  label_le : ∀ i, b i ≤ X
  two_le : 2 ≤ z
  power_le : X ^ j ≤ z ^ L
  squarefree : ∀ W ∈ S, Squarefree W
  large_factors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p
  weight_nonneg : ∀ W ∈ S, 0 ≤ w W
  bound_nonneg : 0 ≤ H
  weight_le : ∀ W ∈ S, w W * (W.totient : ℝ) ≤ H

theorem weighted_normalizedCollision_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    (∑ W ∈ S, w W * (W.totient : ℝ) *
      ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
        (Fintype.card ι : ℝ) ^ (2 * j)) ≤
      (∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H := by
  let c : ℝ := Fintype.card ι
  let t (W : ℕ) : ℝ := w W * (W.totient : ℝ)
  let d : ℝ := ∑ W ∈ S, t W
  have hc : 0 < c := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos
  have hD : 0 ≤ d :=
    Finset.sum_nonneg fun W hW => mul_nonneg (h.weight_nonneg W hW) (Nat.cast_nonneg _)
  have hDiag : (diagonalCount b j : ℝ) ≤ c ^ j * (j.factorial : ℝ) := by
    change (diagonalCount b j : ℝ) ≤ (Fintype.card ι : ℝ) ^ j * (j.factorial : ℝ)
    exact_mod_cast diagonalCount_le_card_pow_mul_factorial b h.injective h.prime j
  have hResidual :=
    weighted_residualCount_le S b w h.two_le h.power_le h.label_le h.squarefree
      h.large_factors h.bound_nonneg h.weight_le
  have hSum :
      (∑ W ∈ S, t W * ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ))) ≤
        d * (c ^ j * (j.factorial : ℝ)) + c ^ (2 * j) * 2 ^ L * H := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hDiag hD) hResidual
  change (∑ W ∈ S, t W * ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
    c ^ (2 * j)) ≤ d * (j.factorial : ℝ) / c ^ j + 2 ^ L * H
  rw [← Finset.sum_div]
  calc
    _ ≤ (d * (c ^ j * (j.factorial : ℝ)) + c ^ (2 * j) * 2 ^ L * H) /
        c ^ (2 * j) := div_le_div_of_nonneg_right hSum (pow_nonneg hc.le _)
    _ = _ := by
      rw [two_mul, pow_add]
      field_simp [hc.ne']

theorem weighted_unit_normalized_even_moment_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    (∑ W : ↥S, w W.val * ∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
        (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) ≤
      (∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  have hTerm (W : ↥S) :
      w W.val * (∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
        (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) =
      w W.val * (W.val.totient : ℝ) * ((diagonalCount b j : ℝ) +
        (residualCount b W.val j : ℝ)) / (Fintype.card ι : ℝ) ^ (2 * j) := by
    rw [unit_normalized_even_moment_eq_collisionCount,
      collisionCount_eq_diagonalCount_add_residualCount b (b' W) (hb' W),
      Nat.cast_add, ← mul_div_assoc, mul_assoc (w W.val)]
  calc
    _ = ∑ W : ↥S, w W.val * (W.val.totient : ℝ) *
        ((diagonalCount b j : ℝ) + (residualCount b W.val j : ℝ)) /
          (Fintype.card ι : ℝ) ^ (2 * j) := Finset.sum_congr rfl fun W _ => hTerm W
    _ ≤ _ := by
      rw [Finset.sum_coe_sort S (fun W => w W * (W.totient : ℝ) *
        ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
          (Fintype.card ι : ℝ) ^ (2 * j))]
      exact weighted_normalizedCollision_le S b w h

theorem weighted_card_unit_largeCharacters_half_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    (∑ W : ↥S, w W.val * ((Finset.univ.filter
      fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card : ℝ)) ≤
      (2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H) := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  let moment (W : ↥S) : ℝ := ∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
    (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)
  have hBound (W : ↥S) :
      ((Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card : ℝ) ≤
          (2 : ℝ) ^ (2 * j) * moment W := by
    dsimp only [moment]
    rw [unit_normalized_even_moment_eq_collisionCount]
    exact card_unit_largeCharacters_half_le (b' W) j
  calc
    _ ≤ ∑ W : ↥S, w W.val * ((2 : ℝ) ^ (2 * j) * moment W) :=
      Finset.sum_le_sum fun W _ =>
        mul_le_mul_of_nonneg_left (hBound W) (h.weight_nonneg W.val W.property)
    _ = (2 : ℝ) ^ (2 * j) * ∑ W : ↥S, w W.val * moment W := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun W _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weighted_unit_normalized_even_moment_le S b w b' hb' h) (by positivity)

end BPSW.MasterUpper
end

/- Adapted from BPSW.MasterException in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterException

open MasterEnergy MasterUpper

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem exists_sparse (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L n d R : ℕ} {H : ℝ} (h : MomentData S b w X z j L H)
    (T : Finset ↥S)
    (hgap : (R : ℝ) * ((2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H)) <
      (∑ W ∈ T, w W.val) * (d : ℝ) ^ n) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    ∃ W ∈ T, R * (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card < d ^ n := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  let count (W : ↥S) := (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card
  change ∃ W ∈ T, R * count W < d ^ n
  by_contra! contra
  apply not_le_of_gt hgap
  have hp (W : ↥S) (hW : W ∈ T) : (d : ℝ) ^ n ≤ (R : ℝ) * (count W : ℝ) := by
    exact_mod_cast contra W hW
  calc
    (∑ W ∈ T, w W.val) * (d : ℝ) ^ n ≤ ∑ W ∈ T, (R : ℝ) * (w W.val * (count W : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun W hW => ?_
      rw [mul_left_comm (R : ℝ)]
      exact mul_le_mul_of_nonneg_left (hp W hW) (h.weight_nonneg W.val W.property)
    _ ≤ ∑ W : ↥S, (R : ℝ) * (w W.val * (count W : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h.weight_nonneg _ W.property) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weighted_card_unit_largeCharacters_half_le S b w b' hb' h) (Nat.cast_nonneg _)

end BPSW.MasterException
end

/- Adapted from BPSW.MasterWeights in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterWeights

open MasterUpper MasterException

theorem weight_le_power {W k : ℕ} {a w : ℝ} (p : ℕ → ℝ)
    (hs : Squarefree W) (hk : W.primeFactors.card ≤ k) (ha : 1 ≤ a)
    (hw : 0 ≤ w) (hinc : w ≤ ∏ r ∈ W.primeFactors, p r)
    (hp : ∀ r ∈ W.primeFactors, 0 ≤ p r ∧ p r * (r : ℝ) ≤ a) :
    w * (W.totient : ℝ) ≤ a ^ k := by
  calc
    _ ≤ w * (W : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast W.totient_le) hw
    _ ≤ (∏ r ∈ W.primeFactors, p r) * (W : ℝ) :=
      mul_le_mul_of_nonneg_right hinc (Nat.cast_nonneg _)
    _ = ∏ r ∈ W.primeFactors, (p r * (r : ℝ)) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    _ ≤ ∏ _r ∈ W.primeFactors, a :=
      Finset.prod_le_prod₀ (fun r hr => mul_nonneg (hp r hr).1 (Nat.cast_nonneg _))
        (fun r hr => (hp r hr).2)
    _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ ha hk

theorem total_le_power {S : Finset ℕ} {X k : ℕ} {w : ℕ → ℝ}
    (hX : 0 < X) (hw : ∀ W ∈ S, 0 ≤ w W) (hmass : ∑ W ∈ S, w W ≤ 1)
    (hs : ∀ W ∈ S, Squarefree W) (hk : ∀ W ∈ S, W.primeFactors.card ≤ k)
    (hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, r ≤ X) :
    ∑ W ∈ S, w W * (W.totient : ℝ) ≤ (X : ℝ) ^ k := by
  calc
    _ ≤ ∑ W ∈ S, w W * (X : ℝ) ^ k := by
      refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (hw W hW)
      have hWle : W.totient ≤ X ^ k := calc
        _ ≤ W := W.totient_le
        _ = ∏ r ∈ W.primeFactors, r := (Nat.prod_primeFactors_of_squarefree (hs W hW)).symm
        _ ≤ ∏ _r ∈ W.primeFactors, X := Finset.prod_le_prod' (hp W hW)
        _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hX (hk W hW)
      exact_mod_cast hWle
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hmass

theorem numerical_gap {S : Finset ℕ} {w : ℕ → ℝ} {a X k j L R M N d n : ℕ}
    (hN : 0 < N) (hsum : ∑ W ∈ S, w W * (W.totient : ℝ) ≤ (X : ℝ) ^ k)
    (hdiag : X ^ k * j ^ j ≤ N ^ j)
    (T : Finset ↥S) (hmass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val))
    (hgap : M * (R * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < d ^ n) :
    (R : ℝ) * ((2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (N : ℝ) ^ j + (2 : ℝ) ^ L * (a : ℝ) ^ k)) <
      (∑ W ∈ T, w W.val) * (d : ℝ) ^ n := by
  have hfrac : (∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (N : ℝ) ^ j ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (N : ℝ) ^ j)).mpr
    refine le_trans (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)) ?_
    exact_mod_cast (Nat.mul_le_mul_left (X ^ k) j.factorial_le_pow).trans hdiag
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  calc
    _ ≤ (M : ℝ) * ((R : ℝ) * ((2 : ℝ) ^ (2 * j) *
        (1 + (2 : ℝ) ^ L * (a : ℝ) ^ k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left hfrac _) (by positivity))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ < (d : ℝ) ^ n := by exact_mod_cast hgap
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hmass

end BPSW.MasterWeights
end

/- Adapted from BPSW.MasterModulus in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterModulus

open MasterEnergy MasterUpper MasterWeights MasterException
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem exists_modulus (S : Finset ℕ) (b : ι → ℕ) (w p : ℕ → ℝ)
    (T : Finset ↥S) {a X z k j L R M d n : ℕ}
    (hinj : Function.Injective b) (hb : ∀ i, (b i).Prime) (hbX : ∀ i, b i ≤ X)
    (hX : 0 < X) (hz : 2 ≤ z) (hpow : X ^ j ≤ z ^ L)
    (hs : ∀ W ∈ S, Squarefree W) (hk : ∀ W ∈ S, W.primeFactors.card ≤ k)
    (hc : ∀ W : ↥S, ∀ i, (b i).Coprime W.val)
    (ha : 1 ≤ a)
    (hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, z ≤ r ∧ r ≤ X ∧
      0 ≤ p r ∧ p r * (r : ℝ) ≤ a)
    (hw : ∀ W ∈ S, 0 ≤ w W) (hinc : ∀ W ∈ S, w W ≤ ∏ r ∈ W.primeFactors, p r)
    (htotal : ∑ W ∈ S, w W ≤ 1) (hmass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val))
    (hdiag : X ^ k * j ^ j ≤ (Fintype.card ι) ^ j)
    (hgap : M * (R * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < d ^ n) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(hs _ W.property).ne_zero⟩
    ∃ W ∈ T, R * (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 *
        ‖characterSum (fun i => ZMod.unitOfCoprime (b i) (hc W i)) χ‖).card < d ^ n := by
  have h : MomentData S b w X z j L ((a : ℝ) ^ k) := by
    refine ⟨hinj, hb, hbX, hz, hpow, hs, ?_, hw, by positivity, ?_⟩
    · intro W hW r hr hd
      exact (hp W hW r (hr.mem_primeFactors hd (hs W hW).ne_zero)).1
    · intro W hW
      exact weight_le_power p (hs W hW) (hk W hW) (by exact_mod_cast ha)
        (hw W hW) (hinc W hW) (fun r hr => (hp W hW r hr).2.2)
  have hsum := total_le_power hX hw htotal hs hk (fun W hW r hr => (hp W hW r hr).2.1)
  exact exists_sparse S b w (fun W i => ZMod.unitOfCoprime (b i) (hc W i))
    (fun W i => ZMod.coe_unitOfCoprime _ _) h T
    (numerical_gap Fintype.card_pos hsum hdiag T hmass hgap)

end BPSW.MasterModulus
end

/- Adapted from BPSW.MasterAssembly in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterAssembly

open MasterDeletion MasterModulus MasterRecord MasterThinning MasterEnergy NegFifteenProduct

set_option maxHeartbeats 480000 in
structure Draw (F : Finset ℕ) (W : ℕ) (b : ℕ → (ZMod W)ˣ)
    (t n cost : ℕ) (d : ℕ) [NeZero d] (R : ℕ → ℕ) [∀ a, NeZero (R a)] where
  P : ℕ
  u : ℕ → (ZMod d)ˣ
  v : ℕ → (ZMod P)ˣ
  r : ∀ a, ℕ → (ZMod (R a))ˣ
  α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ
  B : ℕ
  D : ℕ
  m : ℕ
  h : ℕ
  s : ℕ
  A : ℕ
  e : ℝ
  steps : n = h * s
  price : Fintype.card (Ch d × Ch P) * A ^ s ≤ cost
  hR : 0 < A
  hF : ∀ a, Fintype.card (Ch (R a)) ≤ A
  hB : 0 < B
  hD : D ≤ B
  hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F
  Ω : Type
  outcomes : Finset Ω
  T : Finset ℕ
  selected : Ω → Finset ℕ
  p : ℕ → ℝ
  w : Ω → ℝ
  l : ℕ
  N : ℕ
  k : ℕ
  ρ : ℝ
  quota : ℝ
  hρ : 0 ≤ ρ
  hρ1 : ρ ≤ 1
  hq : 0 ≤ quota
  hp : ∀ i ∈ W.primeFactors, 0 ≤ p i ∧ p i ≤ ρ
  hw : DominatedThinning W.primeFactors outcomes selected p w
  hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ outcomes, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * quota
  hNeed : B ^ h * m ≤ (B - D) ^ h * N
  uniform : ∀ ω ∈ outcomes, ∀ X : Finset ℕ, X.card < h*s → (X ∩ selected ω).card ≤ k →
    ready F b u v r α T X (selected ω) D l t e quota

set_option maxHeartbeats 480000 in
theorem product_of_draw {F : Finset ℕ} {W : ℕ} [NeZero W] {b : ℕ → (ZMod W)ˣ}
    {t n cost d : ℕ} [NeZero d] {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    (a : Draw F W b t n cost d R)
    (hs : cost * (Finset.univ.filter fun ψ : Ch W =>
      (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ n) :
    ∃ A B : Finset ℕ, ∃ target d Q : ℕ, ProductWitness A B target d Q := by
  rw [a.steps] at hs
  obtain ⟨z, _, A, t₀, Q, h⟩ :=
    product_of_sparse F b a.u a.v a.r a.α a.hR a.hF a.hB a.hD a.hbin a.hsmall
      W.primeFactors a.outcomes a.T a.selected a.p a.w a.hρ a.hρ1 a.hq a.hp a.hw a.hLower
      a.hNeed ((Nat.mul_le_mul_right _ a.price).trans_lt hs) a.uniform
  exact ⟨A, {z}, t₀, d, Q, h⟩

set_option maxHeartbeats 480000 in
structure Assembly where
  F : Finset ℕ
  nonempty : F.Nonempty
  S : Finset ℕ
  T : Finset ↥S
  p : ℕ → ℝ
  w : ℕ → ℝ
  a : ℕ
  X : ℕ
  z : ℕ
  k : ℕ
  j : ℕ
  L : ℕ
  cost : ℕ
  M : ℕ
  t : ℕ
  n : ℕ
  primes : ∀ i ∈ F, i.Prime
  size : ∀ i ∈ F, i ≤ X
  hX : 0 < X
  hz : 2 ≤ z
  hpow : X ^ j ≤ z ^ L
  hs : ∀ W ∈ S, Squarefree W
  hk : ∀ W ∈ S, W.primeFactors.card ≤ k
  hc : ∀ W : ↥S, ∀ i : ↥F, i.val.Coprime W.val
  ha : 1 ≤ a
  hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, z ≤ r ∧ r ≤ X ∧
    0 ≤ p r ∧ p r * (r : ℝ) ≤ a
  hw : ∀ W ∈ S, 0 ≤ w W
  hinc : ∀ W ∈ S, w W ≤ ∏ r ∈ W.primeFactors, p r
  total : ∑ W ∈ S, w W ≤ 1
  mass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val)
  diag : X ^ k * j ^ j ≤ (Fintype.card ↥F) ^ j
  gap : M * (cost * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < t ^ n
  good : ∀ W ∈ T, ∃ (b : ℕ → (ZMod W.val)ˣ) (d : ℕ) (_ : NeZero d)
    (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
    (∀ i : ↥F, b i.val = ZMod.unitOfCoprime i.val (hc W i)) ∧
    Nonempty (Draw F W.val b t n cost d R)

set_option maxHeartbeats 480000 in
theorem product_of_assembly (m : Assembly) :
    ∃ A B : Finset ℕ, ∃ target d Q : ℕ, ProductWitness A B target d Q := by
  letI : Nonempty ↥m.F := m.nonempty.to_subtype
  letI : ∀ W : ↥m.S, NeZero W.val := fun W => ⟨(m.hs _ W.property).ne_zero⟩
  obtain ⟨W, hW, hshort⟩ := exists_modulus m.S (fun i : ↥m.F => i.val) m.w m.p m.T
    Subtype.val_injective (fun i => m.primes i.val i.property) (fun i => m.size i.val i.property)
    m.hX m.hz m.hpow m.hs m.hk m.hc m.ha m.hp m.hw m.hinc m.total m.mass m.diag m.gap
  obtain ⟨b, d, _, R, _, hb, ⟨a⟩⟩ := m.good W hW
  apply product_of_draw a
  rw [show (fun i : ↥m.F => b i.val) = (fun i : ↥m.F => ZMod.unitOfCoprime i.val (m.hc W i))
    from funext hb]
  exact hshort

set_option maxHeartbeats 480000 in
theorem not_correct_ss_of_assembly (m : Assembly) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  not_correct_ss_of_exists_product (product_of_assembly m)

end BPSW.MasterAssembly
end

/- Adapted from BPSW.MasterExperiment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterExperiment

open MasterBernoulli MasterAverage MasterLaw MasterAssembly MasterCrt

set_option maxHeartbeats 420000 in
structure Experiment where
  F : Finset ℕ
  nonempty : F.Nonempty
  labels : Finset ℕ
  primes : Primes F
  high : Primes labels
  disj : Disjoint F labels
  p : ℕ → ℝ
  q : ℕ → ℝ
  event : Finset ℕ → Prop
  θ : ℝ
  a : ℕ
  X : ℕ
  z : ℕ
  k : ℕ
  j : ℕ
  L : ℕ
  cost : ℕ
  M : ℕ
  t : ℕ
  n : ℕ
  hθ : 0 ≤ θ
  hM : 0 < M
  bounds : ∀ i ∈ labels, 0 ≤ p i ∧ p i ≤ 1
  thinBounds : ∀ i ∈ labels, 0 ≤ q i ∧ q i ≤ 1
  size : ∀ i ∈ F, i ≤ X
  hX : 0 < X
  hz : 2 ≤ z
  hpow : X ^ j ≤ z ^ L
  ha : 1 ≤ a
  hp : ∀ r ∈ labels, z ≤ r ∧ r ≤ X ∧ p r * (r : ℝ) ≤ a
  diag : X ^ k * j ^ j ≤ (Fintype.card ↥F) ^ j
  gap : M * (cost * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < t ^ n
  success : θ + (∑ i ∈ labels, p i) / ((k : ℝ)+1) + 1 / M ≤
    chance labels (fun i => p i * q i) event
  interpret : ∀ J ⊆ labels, J.card ≤ k → θ ≤ chance J q event →
    ∃ (b : ℕ → (ZMod (modulus J))ˣ) (d : ℕ) (_ : NeZero d)
      (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
      (∀ i ∈ F, (b i : ZMod (modulus J)) = i) ∧ Nonempty (Draw F (modulus J) b t n cost d R)

set_option maxHeartbeats 420000 in
theorem exists_assembly (m : Experiment) : Nonempty Assembly := by
  let U := masters m.labels m.q m.event m.k m.θ
  let S := U.image modulus
  have hU : U ⊆ m.labels.powerset := Finset.filter_subset _ _
  have prime (J : Finset ℕ) (hJ : J ∈ U) : Primes J :=
    fun _ hj => m.high _ (Finset.mem_powerset.mp (hU hJ) hj)
  have he (W : ℕ) (hW : W ∈ S) : W.primeFactors ∈ U ∧ Squarefree W := by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨by rw [show (modulus J).primeFactors = J from Nat.primeFactors_prod (prime J hJ)]
              exact hJ, MasterLaw.squarefree (prime J hJ)⟩
  have hsub (W : ℕ) (hW : W ∈ S) := Finset.mem_powerset.mp (hU (he W hW).1)
  have hc (W : ↥S) (i : ↥m.F) : i.val.Coprime W.val := by
    have hh := coprime_product (prime _ (he _ W.property).1) (m.primes _ i.property)
      (fun hi => Finset.disjoint_left.mp m.disj i.property (hsub _ W.property hi))
    rwa [show modulus W.val.primeFactors = W.val from
      Nat.prod_primeFactors_of_squarefree (he _ W.property).2] at hh
  have hi (W : ℕ) (hW : W ∈ S) :
      ∃ (b : ℕ → (ZMod W)ˣ) (d : ℕ) (_ : NeZero d)
        (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
        (∀ i ∈ m.F, (b i : ZMod W) = i) ∧ Nonempty (Draw m.F W b m.t m.n m.cost d R) := by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨hJM, hsize, hmass⟩ := Finset.mem_filter.mp hJ
    exact m.interpret J (Finset.mem_powerset.mp hJM) hsize hmass
  have hm := image_mass m.high m.p U hU
  refine ⟨{
    F := m.F
    nonempty := m.nonempty
    S := S
    T := S.attach
    p := m.p
    w := weight m.labels m.p
    a := m.a
    X := m.X
    z := m.z
    k := m.k
    j := m.j
    L := m.L
    cost := m.cost
    M := m.M
    t := m.t
    n := m.n
    primes := m.primes
    size := m.size
    hX := m.hX
    hz := m.hz
    hpow := m.hpow
    hs := fun W hW => (he W hW).2
    hk := fun W hW => (Finset.mem_filter.mp (he W hW).1).2.1
    hc := hc
    ha := m.ha
    hp := ?_
    hw := fun W hW => positive m.bounds _ (hU (he W hW).1)
    hinc := fun W hW => inclusion m.p m.bounds W (hsub W hW)
    total := ?_
    mass := ?_
    diag := m.diag
    gap := m.gap
    good := ?_ }⟩
  · intro W hW r hr
    have hh := hsub W hW hr
    obtain ⟨h₁, h₂, h₃⟩ := m.hp r hh
    exact ⟨h₁, h₂, (m.bounds r hh).1, h₃⟩
  · refine hm.trans_le ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hU (fun A hA _ => positive m.bounds A hA)).trans_eq
      (total m.labels m.p)
  · rw [Finset.sum_attach S (weight m.labels m.p), hm, mul_comm]
    have hpos : (0 : ℝ) < m.M := by exact_mod_cast m.hM
    exact (div_le_iff₀ hpos).mp (good_mass m.labels m.p m.q m.event m.k m.hθ
      m.bounds m.thinBounds m.success)
  · intro W _
    obtain ⟨b, d, hd, R, hR, hb, a⟩ := hi _ W.property
    refine ⟨b, d, hd, R, hR, ?_, a⟩
    intro i
    exact Units.ext ((hb _ i.property).trans (ZMod.coe_unitOfCoprime _ _).symm)

end BPSW.MasterExperiment
end

/- Adapted from BPSW.MasterDraw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterDraw

open MasterExperiment MasterAssembly MasterCrt MasterAverage MasterDeletion JointBernoulli
open MasterRecord RoughSize

theorem char_bound (x : ℕ) [NeZero x] : Fintype.card (Ch x) ≤ x := by
  unfold Ch NegFifteenClass.Char
  rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : (ZMod x)ˣ ≃ Additive (ZMod x)ˣ).symm]
  exact unit_card x

theorem of_event {J F : Finset ℕ} (hj : Primes J)
    (b : ℕ → (ZMod (modulus J))ˣ)
    {d P : ℕ} [NeZero d] [NeZero P] {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ) (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (T : Finset ℕ) (event : Finset ℕ → Prop) (q : ℕ → ℝ)
    {B D m h s A t l k N : ℕ} {e ρ θ quota : ℝ}
    (hR : ∀ a, R a ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ quota)
    (hp : ∀ i ∈ J, 0 ≤ q i ∧ q i ≤ ρ)
    (hprob : θ ≤ chance J q event)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      (θ - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * quota)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hall : ∀ sel ⊆ J, event sel → ∀ X : Finset ℕ, X.card < h*s → (X ∩ sel).card ≤ k →
      ready F b u v r (includeAt hj) T X sel D l t e quota) :
    Nonempty (Draw F (modulus J) b t (h*s) (d * P * A ^ s) d R) := by
  have heq : (modulus J).primeFactors = J := Nat.primeFactors_prod hj
  refine ⟨{
    P := P
    u := u
    v := v
    r := r
    α := includeAt hj
    B := B
    D := D
    m := m
    h := h
    s := s
    A := A
    e := e
    steps := rfl
    price := ?_
    hR := (NeZero.pos (R 0)).trans_le (hR 0)
    hF := fun a => (char_bound (R a)).trans (hR a)
    hB := hB
    hD := hD
    hbin := hbin
    hsmall := hsmall
    Ω := Finset ℕ
    outcomes := J.powerset.filter event
    T := T
    selected := id
    p := q
    w := bernoulliWeight J q
    l := l
    N := N
    k := k
    ρ := ρ
    quota := quota
    hρ := hρ
    hρ1 := hρ1
    hq := hq
    hp := heq.symm ▸ hp
    hw := ?_
    hLower := hLower.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub hprob le_rfl) hq)
    hNeed := hNeed
    uniform := ?_ }⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (char_bound d) (char_bound P))
  · rw [heq]
    exact restrict_law (fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans hρ1⟩) event
  · intro sel hsel
    obtain ⟨hsub, hgood⟩ := Finset.mem_filter.mp hsel
    exact hall sel (Finset.mem_powerset.mp hsub) hgood

end BPSW.MasterDraw
end

/- Adapted from BPSW.MasterRelay in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterRelay

open MasterCrt LocalPrescription
variable {S T P : Finset ℕ}

private noncomputable def cut (S T : Finset ℕ) : Factors S →* Factors T where
  toFun x q := if h : q.val ∈ S then x ⟨q.val, h⟩ else 1
  map_one' := by funext q; simp
  map_mul' x y := by funext q; simp only [Pi.mul_apply]; split <;> simp

noncomputable def relay (hS : Primes S) (hT : Primes T) :
    (ZMod (modulus S))ˣ →* (ZMod (modulus T))ˣ :=
  (split hT).symm.toMonoidHom.comp ((cut S T).comp (split hS).toMonoidHom)

theorem relay_apply (hS : Primes S) (hT : Primes T)
    (x : (ZMod (modulus S))ˣ) (q : ↥T) :
    split hT (relay hS hT x) q =
      if h : q.val ∈ S then split hS x ⟨q.val, h⟩ else 1 := by
  simp [relay, cut]

theorem relay_axis (hS : Primes S) (hT : Primes T) (p : ↥T) (hp : p.val ∈ S) :
    (relay hS hT).comp (includeAt hS p.val) = axis (split hT).symm p := by
  apply MonoidHom.ext
  intro x
  apply (split hT).injective
  funext q
  rw [MonoidHom.comp_apply, relay_apply]
  by_cases he : q = p
  · subst q
    rw [dif_pos hp, same hS ⟨p.val, hp⟩ x]
    simp [axis]
  · have hn : q.val ≠ p.val := fun h => he (Subtype.ext h)
    split
    · rw [other hS _ x _ hn]
      simp [axis, he]
    · simp [axis, he]

theorem relay_off (hS : Primes S) (hT : Primes T) (p : ℕ) (hp : p ∉ S ∩ T) :
    (relay hS hT).comp (includeAt hS p) = 1 := by
  apply MonoidHom.ext
  intro x
  apply (split hT).injective
  funext q
  rw [MonoidHom.comp_apply, relay_apply]
  split
  · next hq =>
      have hn : q.val ≠ p := fun h => hp (h ▸ Finset.mem_inter.mpr ⟨hq, q.property⟩)
      rw [other hS _ x _ hn]
      simp
  · simp

theorem point (hS : Primes S) (hP : Primes P) (hT : Primes T)
    (hd : Disjoint S P) (hsub : T ⊆ S ∪ P)
    (x : (ZMod (modulus S))ˣ) (y : (ZMod (modulus P))ˣ) (z : (ZMod (modulus T))ˣ)
    (n : ℕ) (hx : (x : ZMod (modulus S)) = n) (hy : (y : ZMod (modulus P)) = n)
    (hz : (z : ZMod (modulus T)) = n) :
    z = relay hS hT x * relay hP hT y := by
  apply (split hT).injective
  funext q
  rw [map_mul, Pi.mul_apply, relay_apply, relay_apply]
  rcases Finset.mem_union.mp (hsub q.property) with hs | hp
  · rw [dif_pos hs, dif_neg (Finset.disjoint_left.mp hd hs), mul_one]
    exact Units.ext ((split_nat hT z n hz q).trans (split_nat hS x n hx ⟨q.val, hs⟩).symm)
  · rw [dif_neg (Finset.disjoint_right.mp hd hp), dif_pos hp, one_mul]
    exact Units.ext ((split_nat hT z n hz q).trans (split_nat hP y n hy ⟨q.val, hp⟩).symm)

end BPSW.MasterRelay
end

/- Adapted from BPSW.MasterPlacement in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterPlacement

open MasterCrt MasterTag MasterRelay
variable {S T P : Finset ℕ}

def excluded (S T : Finset ℕ) : Finset ↥T :=
  Finset.univ.filter fun q => q.val ∉ S

theorem excluded_le (hsub : T ⊆ S ∪ P) : (excluded S T).card ≤ P.card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro q hq
    exact (Finset.mem_union.mp (hsub q.property)).resolve_left (Finset.mem_filter.mp hq).2
  · exact Subtype.val_injective.injOn

noncomputable def place (hS : Primes S) (hP : Primes P) (hT : Primes T)
    (hd : Disjoint S P) (hsub : T ⊆ S ∪ P)
    (F X sel : Finset ℕ) (D : ℕ)
    (hsize : T.card ≤ D) (hsel : S ∩ T ⊆ sel) (havoid : Disjoint X (S ∩ T))
    (b : ℕ → (ZMod (modulus S))ˣ) (v : ℕ → (ZMod (modulus P))ˣ)
    (y : ℕ → (ZMod (modulus T))ˣ)
    (hb : ∀ i ∈ F, (b i : ZMod (modulus S)) = i)
    (hv : ∀ i ∈ F, (v i : ZMod (modulus P)) = i)
    (hy : ∀ i ∈ F, (y i : ZMod (modulus T)) = i) :
    Placement F b v (includeAt hS) (fun q : ↥T => q.val) (split hT).symm y X sel D
      (excluded S T) where
  left := relay hS hT
  right := relay hP hT
  full := S ∩ T
  inj := Subtype.val_injective
  size := (Finset.card_le_card Finset.inter_subset_right).trans hsize
  sub := hsel
  avoid := fun _ h => Finset.disjoint_left.mp havoid h
  keep := by
    intro i hi
    have hh : i.val ∈ S := by simpa [excluded] using hi
    exact Finset.mem_inter.mpr ⟨hh, i.property⟩
  axis_eq := by
    intro i hi
    exact relay_axis hS hT i (by simpa [excluded] using hi)
  off := relay_off hS hT
  points := fun k hk =>
    point hS hP hT hd hsub _ _ _ k (hb k hk) (hv k hk) (hy k hk)

theorem deletion (hd : Disjoint S P) {sel : Finset ℕ} (hsel : sel ⊆ S) (X : Finset ℕ) :
    P ∪ (sel \ X) ⊆ S ∪ P ∧ S ∩ (P ∪ (sel \ X)) ⊆ sel ∧
      Disjoint X (S ∩ (P ∪ (sel \ X))) := by
  have he : S ∩ (P ∪ (sel \ X)) = sel \ X := by
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hd,
      Finset.empty_union, Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hsel)]
  rw [he]
  refine ⟨?_, Finset.sdiff_subset, Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (hsel (Finset.mem_sdiff.mp h).1)

end BPSW.MasterPlacement
end

/- Adapted from BPSW.CutSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange

namespace BPSW.CutSize

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {a : Finset β}

theorem unit_card (c : Cut P a) (i : c.T) : Nat.card (ZMod i.val)ˣ ≤ P.X := by
  letI : NeZero i.val := ⟨(c.hT _ i.property).ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  exact (RoughSize.unit_card i.val).trans (P.hs _ (WordLabels.high_subset l a (c.subT i.property))).2

theorem char_prod (c : Cut P a) {N : ℕ} (hsize : c.T.card ≤ P.k)
    (hcap : P.X ^ P.k ≤ 2 ^ N) :
    (∏ i : c.T, Nat.card (AddChar (Additive (ZMod i.val)ˣ) ℂ)) ≤ 2 ^ N := by
  calc
    _ ≤ ∏ _i : c.T, P.X := by
      apply Finset.prod_le_prod'
      intro i _
      letI : NeZero i.val := ⟨(c.hT _ i.property).ne_zero⟩
      change Nat.card (MasterRecord.Ch i.val) ≤ P.X
      rw [Nat.card_eq_fintype_card]
      exact (MasterDraw.char_bound i.val).trans
        (P.hs _ (WordLabels.high_subset l a (c.subT i.property))).2
    _ = P.X ^ c.T.card := by simp
    _ ≤ _ := (Nat.pow_le_pow_right (zero_lt_one.trans P.hX) hsize).trans hcap

theorem threshold (c : Cut P a) {t l' H : ℕ} (ht : 0 < t) (hsize : c.T.card ≤ P.k)
    (hcap : t ^ P.k * P.X ^ (l' - 1) ≤ H) (S : Finset ℕ) (hTS : c.T ⊆ S) :
    t ^ Fintype.card ↥c.T * P.X ^ (l' + (MasterPlacement.excluded S c.T).card - 1) ≤ H := by
  have hEmpty : MasterPlacement.excluded S c.T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (Finset.mem_filter.mp hi).2 (hTS i.property)
  rw [hEmpty, Finset.card_empty, Nat.add_zero, Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hsize)).trans hcap

theorem rep (c : Cut P a) : ∀ i ∈ c.C.image P.b, (c.y i : ZMod (modulus c.T)) = i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact c.hy j hj

end BPSW.CutSize
end

/- Adapted from BPSW.WordGap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.WordGap

variable {ι β κ : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}

def gap (P : Population ι l d) (bound H : ℕ) (a : Finset β) : Prop :=
  ∀ (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)),
    (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i))‖ ^ 2)
      ≤ c.δ → mass (split c.hT).symm ν ≤ bound ∨ H < mass (split c.hT).symm ν

def covers (A : κ → Band P) (bound H : ℕ) : Prop :=
  ∀ n : ℕ, bound < n → n ≤ H → ∃ j, (A j).lo < n ∧ n ≤ (A j).hi

theorem failure {A : κ → Band P} {bound H : ℕ} (hc : covers A bound H) {a : Finset β}
    (h : ¬ gap P bound H a) : ∃ j, Nonempty (Failure (A j) a) := by
  by_contra hn
  apply h
  intro c ψ ν hnear
  by_cases hb : mass (split c.hT).symm ν ≤ bound
  · exact Or.inl hb
  right
  by_contra! hh
  obtain ⟨j,hlo,hhi⟩ := hc _ (lt_of_not_ge hb) hh
  exact hn ⟨j,⟨⟨c,ψ,ν,hnear,hlo,hhi⟩⟩⟩

theorem remove [Fintype κ] {p : β → ℝ} (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (base keep : Finset β → Prop) (bad : κ → Finset β → Prop) (price : κ → ℝ)
    (cover : ∀ a ∈ M.powerset, base a → ¬ keep a → ∃ j, bad j a)
    (hprice : ∀ j, chance M p (fun a => base a ∧ bad j a) ≤ price j) :
    chance M p base - (∑ j, price j) ≤ chance M p (fun a => base a ∧ keep a) := by
  let w := bernoulliWeight M p
  let I (a : Finset β) (j : κ) : ℝ := if base a ∧ bad j a then w a else 0
  rw [sub_le_iff_le_add]
  calc
    _ ≤ chance M p (fun a => base a ∧ keep a) + ∑ a ∈ M.powerset, ∑ j, I a j := by
      unfold chance
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      have hw : 0 ≤ w a := MasterBernoulli.positive hp a ha
      have hi (j) (_ : j ∈ Finset.univ) : 0 ≤ I a j := ite_nonneg hw le_rfl
      by_cases hb : base a
      · rw [if_pos hb]
        by_cases hk : keep a
        · rw [if_pos ⟨hb,hk⟩]
          exact le_add_of_nonneg_right (Finset.sum_nonneg hi)
        obtain ⟨j,hj⟩ := cover a ha hb hk
        rw [if_neg (fun h => hk h.2), zero_add]
        have he : w a = I a j := (if_pos (And.intro hb hj)).symm
        exact he.trans_le (Finset.single_le_sum hi (Finset.mem_univ _))
      · rw [if_neg hb, if_neg (fun h => hb h.1), zero_add]
        exact Finset.sum_nonneg hi
    _ ≤ _ := by
      rw [Finset.sum_comm (s := M.powerset)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      refine le_trans (le_of_eq ?_) (hprice j)
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : base a ∧ bad j a <;> simp [I,w,h]

theorem rare_chance [Nonempty ι] (A : Band P) (event : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, event a → fits A a)
    (hf : ∀ a, event a → Nonempty (Failure A a)) :
    chance M P.p event ≤ Real.sqrt (cost A) := by
  unfold chance
  exact WordRange.rare (Finset.filter_subset event _)
    (fun a ha => ht a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    (fun a ha => hf a (Finset.mem_filter.mp ha).2)

theorem success [Nonempty ι] [Fintype κ] {A : κ → Band P} {bound H : ℕ}
    (hc : covers A bound H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a) :
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) ≤
      chance M P.p (fun a => base a ∧ gap P bound H a) := by
  refine remove P.prob base _ (fun j a => Nonempty (Failure (A j) a)) _
    (fun _ _ _ h => failure hc h) ?_
  intro j
  exact rare_chance (A j) _ (fun a ha h => ht a ha h.1 j) (fun _ h => h.2)

theorem chain {n bound H : ℕ} (A : Fin n → Band P) (t : ℕ → ℕ)
    (ht : t 0 ≤ bound) (hh : H ≤ t n)
    (hlo : ∀ i, (A i).lo ≤ t i.val) (hhi : ∀ i, t (i.val+1) ≤ (A i).hi) :
    covers A bound H := by
  intro r hr hr'
  have step (k : ℕ) (hk : k ≤ n) (hu : r ≤ t k) : ∃ j, (A j).lo < r ∧ r ≤ (A j).hi := by
    induction k with
    | zero => exact False.elim ((not_lt_of_ge (hu.trans ht)) hr)
    | succ k ih =>
      by_cases h : r ≤ t k
      · exact ih (by omega) h
      · exact ⟨⟨k,hk⟩,(hlo ⟨k,hk⟩).trans_lt (lt_of_not_ge h),hu.trans (hhi ⟨k,hk⟩)⟩
  exact step n le_rfl (hr'.trans hh)

theorem uniform [Nonempty ι] {n bound H : ℕ} {A : Fin n → Band P}
    (hc : covers A bound H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ j, cost (A j) ≤ ε ^ 2) :
    chance M P.p base - n * ε ≤ chance M P.p (fun a => base a ∧ gap P bound H a) := by
  refine le_trans (sub_le_sub le_rfl ?_) (success hc base ht)
  calc
    _ ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun i _ =>
      (Real.sqrt_le_sqrt (h i)).trans_eq (Real.sqrt_sq he)
    _ = _ := by simp

end BPSW.WordGap
end

/- Adapted from BPSW.MixMarkov in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.MixMarkov

variable {α β κ : Type*} {M : Finset β} {p : β → ℝ}

theorem union (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset κ)
    (event : Finset β → Prop) (E : κ → Finset β → Prop)
    (h : ∀ a ∈ M.powerset, event a → ∃ j ∈ I, E j a)
    {t : ℝ} (ht : ∀ j ∈ I, chance M p (E j) ≤ t) :
    chance M p event ≤ I.card * t := by
  let f (a : Finset β) (j : κ) := if E j a then bernoulliWeight M p a else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ j ∈ I, f a j := by
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun a ha => ?_
      have hn (j) (_ : j ∈ I) : 0 ≤ f a j := ite_nonneg (positive hp a ha) le_rfl
      split
      · next he =>
          obtain ⟨j,hj,hE⟩ := h a ha he
          exact (show bernoulliWeight M p a = f a j from (if_pos hE).symm).trans_le
            (Finset.single_le_sum hn hj)
      · exact Finset.sum_nonneg hn
    _ = ∑ j ∈ I, chance M p (E j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _j ∈ I, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem count (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (U : Finset α)
    (D : Finset β → Finset α)
    (hs : ∀ a ∈ M.powerset, D a ⊆ U)
    {t : ℝ} (ht : ∀ x ∈ U, chance M p (fun a => x ∈ D a) ≤ t)
    {T : ℝ} (hT : 0 < T) :
    chance M p (fun a => T ≤ (D a).card) ≤ U.card * t / T := by
  let event := fun a => T ≤ ((D a).card : ℝ)
  let f (a : Finset β) (x : α) := if x ∈ D a then bernoulliWeight M p a else 0
  change chance M p event ≤ _
  rw [le_div_iff₀ hT]
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ x ∈ U, f a x := by
      unfold chance
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have he : U.filter (fun x => x ∈ D a) = D a := by
        ext x
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => hs a ha h)
      unfold f
      rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_comm]
      split
      · next h => exact mul_le_mul_of_nonneg_right h (positive hp a ha)
      · rw [mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (positive hp a ha)
    _ = ∑ x ∈ U, chance M p (fun a => x ∈ D a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : x ∈ D a <;> simp [f,h]
    _ ≤ ∑ _x ∈ U, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end BPSW.MixMarkov
end

/- Adapted from BPSW.MixPair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.MixPair

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

def close (z : ℕ → ℂ) (a : Finset β) : Prop :=
  ∃ c : Cut P a, (∑ i ∈ c.C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * c.δ

def means (z : ℕ → ℂ) (j : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < j →
    ‖∑ i, z (P.b i) ^ k‖ ≤ (Fintype.card ι : ℝ) / (j : ℝ) ^ 2

theorem rare (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) {j : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (h : means P z j) :
    chance M P.p (close P z) ≤ (8 * 32 ^ P.s) / (j : ℝ) ^ P.s := by
  let E := M.powerset.filter (close P z)
  have hc (a) (ha : a ∈ E) := (Finset.mem_filter.mp ha).2
  let c (a) (ha : a ∈ E) := Classical.choose (hc a ha)
  let B (a : Finset β) := if ha : a ∈ E then (c a ha).B else ∅
  let C (a : Finset β) := if ha : a ∈ E then (c a ha).C else ∅
  unfold chance
  rw [le_div_iff₀ (by positivity)]
  refine TestRms.rare M P.p P.labels E B C (fun _ => 1) (Finset.filter_subset _ _)
    P.prob ?_ ?_ P.hR P.hρ P.rate ?_ (D := P.width) (L := P.D)
    (fun _ _ i _ => P.hwid i) ?_ (fun i => z (P.b i)) (fun i => hz _) hj h ?_
  · intro a ha
    simpa only [B,C,dif_pos ha] using (c a ha).sub
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).induced
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).marginal
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).degree
  · intro a ha
    simp only [B,C,dif_pos ha]
    have he : (∑ i ∈ (c a ha).C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * (c a ha).δ :=
      Classical.choose_spec (hc a ha)
    rw [Finset.sum_image P.inj.injOn] at he
    have hh := (c a ha).room
    have hm : (j : ℝ)^2 ≤ (P.qmax : ℝ)^2 := by gcongr
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 400 * (j : ℝ)^2)
    have h2 := mul_le_mul_of_nonneg_right hm (c a ha).positive
    have h3 : 0 ≤ (P.m : ℝ) * P.D := by positivity
    linarith only [h1,h2,h3,hh]

variable {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)

noncomputable def ratio {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :=
  χ (Additive.ofMul (r a i)) / μ (Additive.ofMul (r b i))

theorem ratio_norm {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :
    ‖ratio r χ μ i‖ = 1 := by
  rw [ratio,norm_div,AddChar.norm_apply,AddChar.norm_apply,div_one]

noncomputable def bucket (R : ℕ → ℕ) (J j a : ℕ) :=
  Finset.univ.filter fun χ : Ch (R a) => min (orderOf χ) J = j

noncomputable def pairs (T : Finset ℕ) (J j : ℕ) (a : Finset β) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ =>
    ∃ χ : Ch (R ab.1), χ ∈ bucket R J j ab.1 ∧ ∃ μ : Ch (R ab.2), μ ∈ bucket R J j ab.2 ∧
      means P (ratio r (a := ab.1) (b := ab.2) χ μ) j ∧ close P (ratio r (a := ab.1) (b := ab.2) χ μ) a

theorem price_one (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C)
    (ab : ℕ × ℕ) (hab : ab ∈ T ×ˢ T) :
    chance M P.p (fun a => ab ∈ pairs P r T J j a) ≤
      ((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s) := by
  let V := bucket R J j ab.1 ×ˢ bucket R J j ab.2
  let I := V.filter (fun v => means P (ratio r v.1 v.2) j)
  have hc' : I.card ≤ C * C := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    unfold V
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hc _ (Finset.mem_product.mp hab).1) (hc _ (Finset.mem_product.mp hab).2)
  refine le_trans (MixMarkov.union P.prob I _ (fun v => close P (ratio r v.1 v.2))
    ?_ (fun v hv => rare P _ (ratio_norm r v.1 v.2) hj hmax (Finset.mem_filter.mp hv).2)) ?_
  · intro a ha he
    obtain ⟨χ,hχ,μ,hμ,hz,hclose⟩ := (Finset.mem_filter.mp he).2
    exact ⟨(χ,μ),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hχ,hμ⟩,hz⟩,hclose⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

theorem price (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C) {t : ℝ} (ht : 0 < t) :
    chance M P.p (fun a => t ≤ (pairs P r T J j a).card) ≤
      ((T.card : ℝ) * T.card) * (((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / t := by
  have he := MixMarkov.count P.prob (T ×ˢ T) (pairs P r T J j)
    (fun _ _ => Finset.filter_subset _ _) (price_one P r T hj hmax hc) ht
  rwa [Finset.card_product,Nat.cast_mul] at he

end BPSW.MixPair
end

/- Adapted from BPSW.MixFibre in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MixFibre

variable {α κ τ : Type*}

theorem layers (T : Finset α) (I : Finset κ) (V : κ → Finset τ)
    (matchAt : κ → τ → α → Prop) (pairs : κ → Finset (α × α))
    (price limit : κ → ℝ)
    (hw : ∀ j ∈ I, ((V j).card : ℝ) ≤ limit j)
    (hp : ∀ j ∈ I, 0 ≤ price j)
    (hc : ∀ j ∈ I, ((pairs j).card : ℝ) ≤ price j ^ 2)
    (hh : ∀ j ∈ I, ∀ v ∈ V j, ∀ a ∈ T, matchAt j v a → ∀ b ∈ T,
      matchAt j v b → (a,b) ∈ pairs j) :
    ∃ Z : Finset α, (Z.card : ℝ) ≤ ∑ j ∈ I, limit j * price j ∧
      ∀ a ∈ T, a ∉ Z → ∀ j ∈ I, ∀ v ∈ V j, ¬ matchAt j v a := by
  let F (j : κ) (v : τ) := T.filter (matchAt j v)
  let S (j : κ) := (V j).biUnion (F j)
  have bound (j) (hj : j ∈ I) (v) (hv : v ∈ V j) : ((F j v).card : ℝ) ≤ price j := by
    have hs : F j v ×ˢ F j v ⊆ pairs j := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      exact hh j hj v hv a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    have hcard := Finset.card_le_card hs
    rw [Finset.card_product, ← sq] at hcard
    have hsq : ((F j v).card : ℝ) ^ 2 ≤ (pairs j).card := by exact_mod_cast hcard
    exact (Real.le_sqrt_of_sq_le (hsq.trans (hc j hj))).trans_eq (Real.sqrt_sq (hp j hj))
  refine ⟨I.biUnion S,?_,?_⟩
  · calc
      _ ≤ ∑ j ∈ I, ((S j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ ∑ v ∈ V j, ((F j v).card : ℝ) := by
            unfold S
            exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ V j, price j := Finset.sum_le_sum (bound j hj)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hw j hj) (hp j hj)
  · intro a ha hn j hj v hv he
    exact hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨ha,he⟩⟩⟩)

private theorem pair_point (t x y : ℂ) (ht : ‖t‖ = 1) (hy : ‖y‖ = 1) :
    ‖x / y - 1‖ ^ 2 ≤ 2 * ‖1 - t*x‖ ^ 2 + 2 * ‖1 - t*y‖ ^ 2 := by
  have hn := norm_ne_zero_iff.mp (by rw [hy]; norm_num : ‖y‖ ≠ 0)
  have he : ‖x / y - 1‖ = ‖t*x - t*y‖ := by
    rw [div_sub_one hn,norm_div,hy,div_one,← mul_sub,norm_mul,ht,one_mul]
  have hh : ‖t*x - t*y‖ ≤ ‖1 - t*x‖ + ‖1 - t*y‖ := by
    rw [norm_sub_rev 1 (t*x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖1 - t*x‖ - ‖1 - t*y‖)]

theorem pair (S : Finset α) (t x y : α → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) {ε : ℝ}
    (hx : (∑ i ∈ S, ‖1 - t i * x i‖ ^ 2) < ε)
    (hy' : (∑ i ∈ S, ‖1 - t i * y i‖ ^ 2) < ε) :
    (∑ i ∈ S, ‖x i / y i - 1‖ ^ 2) < 4 * ε := by
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := S)
    (fun i _ => pair_point (t i) (x i) (y i) (ht i) (hy i))) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hx,hy']

private theorem pow_bound (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖1 - z^m‖ ≤ (m : ℝ) * ‖1-z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    calc
      _ = ‖(1-z) + z * (1-z^m)‖ := by congr 1; ring
      _ ≤ ‖1-z‖ + ‖z * (1-z^m)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hz, one_mul]; exact add_le_add le_rfl ih

open BPSW.MasterRecord BPSW.NegFifteenSupport BPSW.LocalPrescription

variable {d Q R : ℕ} {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

theorem power_gap (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (S : Finset ℕ)
    (u : ℕ → (ZMod d)ˣ) (y : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {δ ε : ℝ} {L H m : ℕ}
    (hg : ∀ (ψ : Ch d) (ν : Ch Q),
      (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i))‖ ^ 2)
        ≤ δ → mass ρ ν ≤ L ∨ H < mass ρ ν)
    (ψ : Ch d) (ν : Ch Q) (χ : Ch R) (hm : orderOf χ = m)
    (hs : (m : ℝ)^2 * ε ≤ δ) (hν : mass ρ ν ≤ H)
    (h : (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < ε) :
    mass ρ (ν ^ m) ≤ L := by
  have hk : χ ^ m = 1 := hm ▸ pow_orderOf_eq_one χ
  have hl : mass ρ (ν ^ m) ≤ mass ρ ν := by
    unfold mass
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [map_pow]
    exact Nat.le_of_dvd (orderOf_pos _) (orderOf_pow_dvd m)
  refine (hg (ψ ^ m) (ν ^ m) ?_).resolve_right (not_lt.mpr (hl.trans hν))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.le (sq_nonneg (m : ℝ))).trans hs)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) * χ (Additive.ofMul (r i))
  have hz : ‖z‖ = 1 := by simp [z,AddChar.norm_apply]
  have he := pow_le_pow_left₀ (norm_nonneg _) (pow_bound z hz m) 2
  simpa only [z,mul_pow,← AddChar.pow_apply,hk,AddChar.one_apply,mul_one] using he

end BPSW.MixFibre
end

/- Adapted from BPSW.MixCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.LocalPrescription BPSW.NegFifteenSupport

namespace BPSW.MixCount

private theorem local_card_kernel (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Nat.card {x : WordPower.C p // x ^ m = 1} ≤ Nat.gcd (p - 1) m := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic (WordPower.C p) := LocalVector.cyclic ((ZMod p)ˣ)
  let d := Nat.gcd (p - 1) m
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m (Nat.sub_pos_of_lt hp.one_lt)
  have he (x : WordPower.C p) : x ^ m = 1 ↔ x ^ d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    have hn : orderOf x ∣ p - 1 := by
      simpa only [WordPower.card p hp] using orderOf_dvd_natCard x
    exact ⟨Nat.dvd_gcd hn, fun h => h.trans (Nat.gcd_dvd_right _ _)⟩
  letI : Fintype {x : WordPower.C p // x ^ d = 1} := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hd

variable {T : Finset ℕ}

theorem card_power_kernel (hT : Primes T) (m : ℕ) :
    Nat.card {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  let f (ν : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1}) (p : T) :
      {x : WordPower.C p.val // x ^ m = 1} :=
    ⟨localChar (split hT).symm p ν.val, by rw [← map_pow, ν.property, map_one]⟩
  have hf : Function.Injective f := by
    intro ν μ h
    apply Subtype.ext
    apply LocalVector.injective (split hT).symm
    funext p
    exact congrArg Subtype.val (congrFun h p)
  calc
    _ ≤ Nat.card (∀ p : T, {x : WordPower.C p.val // x ^ m = 1}) :=
      Nat.card_le_card_of_injective f hf
    _ = ∏ p : T, Nat.card {x : WordPower.C p.val // x ^ m = 1} := Nat.card_pi
    _ ≤ ∏ p : T, Nat.gcd (p.val - 1) m :=
      Finset.prod_le_prod' fun p _ => local_card_kernel p.val (hT _ p.property) m
    _ = _ := Finset.prod_coe_sort T (fun p => Nat.gcd (p - 1) m)

theorem card_power_fiber (hT : Primes T) (m : ℕ) (μ : NegFifteenClass.Char (modulus T)) :
    Nat.card {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  by_cases he : Nonempty {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ}
  · obtain ⟨ν, hν⟩ := he.some
    let f (x : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ}) :
        {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1} :=
      ⟨x.val / ν, by rw [div_pow x.val ν m, x.property, hν, div_self']⟩
    refine (Nat.card_le_card_of_injective f ?_).trans (card_power_kernel hT m)
    intro x y h
    apply Subtype.ext
    exact div_left_inj.mp (congrArg Subtype.val h)
  · letI : IsEmpty {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} :=
      not_nonempty_iff.mp he
    simp

theorem count (hT : Primes T) (S : Finset (NegFifteenClass.Char (modulus T))) (L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm ν ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card := by
  letI : ∀ p : T, Fintype ((ZMod p.val)ˣ) := fun _ => Fintype.ofFinite _
  letI : ∀ p : T, IsCyclic ((ZMod p.val)ˣ) := fun p => by
    letI : Fact p.val.Prime := ⟨hT _ p.property⟩
    infer_instance
  have hb : ∀ ν ∈ S, (mass (split hT).symm ν : ℝ) ≤ (L : ℝ) :=
    fun ν hν => Nat.cast_le.mpr (h ν hν)
  have hCount := LocalVector.count (split hT).symm S (Nat.cast_nonneg L) hb
  rw [Fintype.card_coe] at hCount
  exact_mod_cast hCount

theorem count_power (hT : Primes T) (S : Finset (NegFifteenClass.Char (modulus T))) (m L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm (ν ^ m) ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by
  let f (ν : NegFifteenClass.Char (modulus T)) := ν ^ m
  have hImage : (S.image f).card ≤ L ^ 3 * 2 ^ T.card := by
    apply count hT _ L
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
    exact h ν hν
  have hFiber (μ : NegFifteenClass.Char (modulus T)) :
      (S.filter fun ν => f ν = μ).card ≤ ∏ p ∈ T, Nat.gcd (p - 1) m := by
    let g (ν : ↥(S.filter fun ν => f ν = μ)) :
        {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} :=
      ⟨ν.val, (Finset.mem_filter.mp ν.property).2⟩
    have hg : Function.Injective g := by
      intro x y ht
      apply Subtype.ext
      exact congrArg (fun u : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} => u.val) ht
    have hCard := (Nat.card_le_card_of_injective g hg).trans (card_power_fiber hT m μ)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  calc
    _ = ∑ μ ∈ S.image f, (S.filter fun ν => f ν = μ).card := Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _μ ∈ S.image f, ∏ p ∈ T, Nat.gcd (p - 1) m :=
      Finset.sum_le_sum fun μ _ => hFiber μ
    _ = (S.image f).card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hImage

end BPSW.MixCount
end

/- Adapted from BPSW.MixTest in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli BPSW.MixPair

namespace BPSW.MixTest

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    {L H J j : ℕ}

set_option maxHeartbeats 550000 in
noncomputable def words (c : Cut P a) (L H J j : ℕ) :=
  Finset.univ.filter fun ν : Ch (modulus c.T) =>
    mass (split c.hT).symm ν ≤ H ∧
      (j < J → mass (split c.hT).symm (ν ^ j) ≤ L)

set_option maxHeartbeats 550000 in
noncomputable def names (c : Cut P a) (L H J j : ℕ) :=
  (Finset.univ : Finset (Ch d)) ×ˢ words c L H J j

set_option maxHeartbeats 550000 in
noncomputable def size (c : Cut P a) (L H J j : ℕ) :=
  Fintype.card (Ch d) *
    (if j < J then min (H^3 * 2^c.T.card)
      (L^3 * 2^c.T.card * ∏ p ∈ c.T, Nat.gcd (p-1) j)
    else H^3 * 2^c.T.card)

set_option maxHeartbeats 550000 in
theorem names_le (c : Cut P a) (L H J j : ℕ) :
    (names c L H J j).card ≤ size c L H J j := by
  rw [names,size,Finset.card_product,Finset.card_univ]
  apply Nat.mul_le_mul_left
  have hh := MixCount.count c.hT (words c L H J j) H fun _ h => (Finset.mem_filter.mp h).2.1
  split
  · next hj => exact le_min hh (MixCount.count_power c.hT _ j L
      (fun _ h => (Finset.mem_filter.mp h).2.2 hj))
  · exact hh

set_option maxHeartbeats 550000 in
def eligible (c : Cut P a) (ε : ℝ) (J j : ℕ) (v : Ch d × Ch (modulus c.T)) (b : ℕ) :=
  ∃ χ : Ch (R b), χ ∈ bucket R J j b ∧
    (∑ i ∈ c.C.image P.b, ‖1 - v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε

set_option maxHeartbeats 550000 in
theorem member (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hv : eligible r c ε J j v b)
    (hh : mass (split c.hT).symm v.2 ≤ H) :
    v ∈ names c L H J j := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hh,?_⟩⟩
  intro hj
  obtain ⟨χ,hχ,hclose⟩ := hv
  have hm : min (orderOf χ) J = j := (Finset.mem_filter.mp hχ).2
  have ho : orderOf χ = j := by omega
  have hs' : (j : ℝ)^2 * ε ≤ c.δ := by
    refine le_trans ?_ hs
    gcongr
  letI : ∀ i : c.T, Fintype (ZMod i.val)ˣ := fun _ => Fintype.ofFinite _
  exact MixFibre.power_gap (split c.hT).symm _ _ _ (r b) (hg c) _ _ χ ho hs' hh hclose

set_option maxHeartbeats 550000 in
def regular (P : Population ι l d) (T : Finset ℕ) (J j : ℕ)
    (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ b ∈ T, ∀ b' ∈ T, (b,b') ∉ D →
    ∀ χ ∈ bucket R J j b, ∀ μ ∈ bucket R J j b', means P (ratio r χ μ) j

set_option maxHeartbeats 550000 in
theorem cross (c : Cut P a) {ε : ℝ} (he : ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} (reg : regular r P T J j D)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hb : b ∈ T) (h : eligible r c ε J j v b)
    (b' : ℕ) (hb' : b' ∈ T) (h' : eligible r c ε J j v b') :
    (b,b') ∈ D ∪ pairs P r T J j a := by
  by_cases hd : (b,b') ∈ D
  · exact Finset.mem_union_left _ hd
  obtain ⟨χ,hχ,hx⟩ := h
  obtain ⟨μ,hμ,hy⟩ := h'
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,χ,hχ,μ,hμ,reg b hb b' hb' hd χ hχ μ hμ,c,?_⟩)
  have hh := MixFibre.pair (c.C.image P.b)
    (fun i => v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)))
    (fun i => χ (Additive.ofMul (r b i))) (fun i => μ (Additive.ofMul (r b' i)))
    (fun i => by rw [norm_mul,AddChar.norm_apply,AddChar.norm_apply,one_mul])
    (fun i => μ.norm_apply _) hx hy
  exact hh.le.trans (mul_le_mul_of_nonneg_left he (by norm_num))

set_option maxHeartbeats 550000 in
def test (c : Cut P a) (T : Finset ℕ) (m H z : ℕ) (ε : ℝ) :=
  ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ b ∈ T, b ∉ Z →
    ∀ (ψ : Ch d) (ν : Ch (modulus c.T)) (χ : Ch (R b)),
    (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε → m < orderOf χ → H < mass (split c.hT).symm ν

set_option maxHeartbeats 550000 in
theorem of_pairs (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ c.δ) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} {m z : ℕ} (hm : m < J)
    (reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D)
    (t : ℕ → ℝ)
    (hp : ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ t j)
    (hcost : (∑ j ∈ Finset.Ioc m J,
      (size c L H J j : ℝ) * Real.sqrt (D.card + t j)) ≤ z) :
    test r c T m H z ε := by
  have sq (j) (hj : j ∈ Finset.Ioc m J) :
      ((D ∪ pairs P r T J j a).card : ℝ) ≤ (Real.sqrt (D.card + t j))^2 := by
    have ht := (Nat.cast_nonneg _).trans (hp j hj)
    rw [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) ht)]
    have hu : ((D ∪ pairs P r T J j a).card : ℝ) ≤ D.card + ((pairs P r T J j a).card : ℝ) :=
      by exact_mod_cast Finset.card_union_le D (pairs P r T J j a)
    exact hu.trans (add_le_add le_rfl (hp j hj))
  obtain ⟨Z,hZ,hout⟩ := MixFibre.layers T (Finset.Ioc m J) (names c L H J)
    (eligible r c ε J) (fun j => D ∪ pairs P r T J j a)
    (fun j => Real.sqrt (D.card + t j)) (fun j => (size c L H J j : ℝ))
    (fun j _ => Nat.cast_le.mpr (names_le _ _ _ _ _)) (fun _ _ => Real.sqrt_nonneg _) sq
    (fun j hj v _ => cross r c he' (reg j hj) v)
  refine ⟨Z,Nat.cast_le.mp (hZ.trans hcost),?_⟩
  intro b hb hnb ψ ν χ hnear ho
  by_contra! hsmall
  let j := min (orderOf χ) J
  have hj : j ∈ Finset.Ioc m J := Finset.mem_Ioc.mpr ⟨lt_min ho hm,min_le_right _ _⟩
  have hel : eligible r c ε J j (ψ,ν) b :=
    ⟨χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hnear⟩
  exact hout b hb hnb j hj (ψ,ν) (member r c hg he hs _ b hel hsmall) hel

end BPSW.MixTest
end

/- Adapted from BPSW.WordProject in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordLabels
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.WordProject

variable {α β : Type*}

private theorem expectation_filter_preimage (S : Finset α) (M : Finset β)
    (tag : α → β) (htag : Function.Injective tag)
    (hM : ∀ r ∈ S, tag r ∈ M) (p : β → ℝ) (f : Finset α → ℝ) :
    expectation M p (fun A => f (S.filter fun r => tag r ∈ A)) =
      expectation S (fun r => p (tag r)) f := by
  induction S using Finset.induction_on generalizing M f with
  | empty =>
    simp only [Finset.filter_empty]
    unfold expectation
    rw [← Finset.sum_mul, total, one_mul]
    simp [bernoulliWeight]
  | @insert r S hr ih =>
    let M' := M.erase (tag r)
    have hErase : tag r ∉ M' := Finset.notMem_erase _ _
    have hIns : insert (tag r) M' = M :=
      Finset.insert_erase (hM r (Finset.mem_insert_self r S))
    have hSmall : ∀ s ∈ S, tag s ∈ M' := by
      intro s hs
      exact Finset.mem_erase.mpr
        ⟨fun h => hr (htag h ▸ hs), hM s (Finset.mem_insert_of_mem hs)⟩
    have hAbsent (A : Finset β) (hA : A ∈ M'.powerset) :
        (insert r S).filter (fun s => tag s ∈ A) = S.filter (fun s => tag s ∈ A) := by
      have hNot : tag r ∉ A := fun h => hErase (Finset.mem_powerset.mp hA h)
      ext s
      by_cases h : s = r
      · subst s
        simp [hNot]
      · simp [h]
    have hPresent (A : Finset β) :
        (insert r S).filter (fun s => tag s ∈ insert (tag r) A) =
          insert r (S.filter (fun s => tag s ∈ A)) := by
      ext s
      by_cases h : s = r
      · subst s
        simp
      · have hne : tag s ≠ tag r := fun he => h (htag he)
        simp [h, hne]
    have ha :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ A)) =
          expectation S (fun s => p (tag s)) f := by
      calc
        _ = expectation M' p (fun A => f (S.filter fun s => tag s ∈ A)) := by
          unfold expectation
          exact Finset.sum_congr rfl fun A hA => by simp only [hAbsent A hA]
        _ = _ := ih M' hSmall f
    have hb :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ insert (tag r) A)) =
          expectation S (fun s => p (tag s)) (fun J => f (insert r J)) := by
      calc
        _ = expectation M' p (fun A => f (insert r (S.filter fun s => tag s ∈ A))) := by
          simp only [hPresent]
        _ = _ := ih M' hSmall (fun J => f (insert r J))
    rw [← hIns, expectation_insert hErase, expectation_insert hr, ha, hb]

theorem expectation_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (f : Finset ℕ → ℝ) :
    expectation M p (fun a => f (high l a)) =
      expectation l.S (fun r => p (l.tag r)) f :=
  expectation_filter_preimage l.S M l.tag l.left.injective l.mem p f

private theorem chance_eq_expectation (M : Finset α) (p : α → ℝ) (event : Finset α → Prop) :
    chance M p event = expectation M p (fun A => if event A then 1 else 0) := by
  simp [chance, expectation, Finset.sum_filter]

theorem chance_high {M : Finset β} (l : Labels M) (p : β → ℝ) (e : Finset ℕ → Prop) :
    chance M p (fun a => e (high l a)) = chance l.S (fun r => p (l.tag r)) e := by
  simpa only [chance_eq_expectation] using
    expectation_high l p (fun a => if e a then 1 else 0)

theorem chance_le_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (good : Finset β → Prop) (e : Finset ℕ → Prop)
    (hgood : ∀ a ∈ M.powerset, good a → e (high l a)) :
    chance M p good ≤ chance l.S (fun r => p (l.tag r)) e := by
  rw [← chance_high l p e]
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hA, hG⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hA, hgood a hA hG⟩
  · intro a ha _
    exact positive hp a (Finset.mem_filter.mp ha).1

end BPSW.WordProject
end

/- Adapted from BPSW.MixSuccess in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli BPSW.MixPair BPSW.MixTest

namespace BPSW.MixSuccess

variable {ι β κ : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {R : ℕ → ℕ}
    {T : Finset ℕ} {m J L H : ℕ}
    {r : ∀ a, ℕ → (ZMod (R a))ˣ}

set_option maxHeartbeats 480000 in
structure Input (P : Population ι l d) (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (T : Finset ℕ) (m J : ℕ) where
  D : Finset (ℕ × ℕ)
  C : ℕ → ℕ
  t : ℕ → ℝ
  pos : ∀ j ∈ Finset.Ioc m J, 0 < t j
  lt : m < J
  max : J ≤ P.qmax
  card : ∀ j ∈ Finset.Ioc m J, ∀ b ∈ T, (bucket R J j b).card ≤ C j
  reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D

variable (U : Input P r T m J)

set_option maxHeartbeats 480000 in
noncomputable def fee (j : ℕ) : ℝ :=
  ((T.card : ℝ) * T.card) *
    (((U.C j : ℝ) * U.C j) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / U.t j

set_option maxHeartbeats 480000 in
def valid (a : Finset β) : Prop :=
  ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ U.t j

set_option maxHeartbeats 480000 in
theorem success (base : Finset β → Prop) :
    chance M P.p base - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance M P.p (fun a => base a ∧ valid U a) := by
  let I := Finset.Ioc m J
  let bad (j : ↥I) (a : Finset β) := U.t j.val ≤ ((pairs P r T J j.val a).card : ℝ)
  rw [← Finset.sum_coe_sort I (fee U)]
  refine WordGap.remove P.prob base _ bad _ ?_ ?_
  · intro a _ _ hn
    by_contra hb
    apply hn
    intro j hj
    exact le_of_not_ge (fun h => hb ⟨⟨j,hj⟩,h⟩)
  · intro j
    have hj := Finset.mem_Ioc.mp j.property
    have hh : chance M P.p (fun a => base a ∧ bad j a) ≤ chance M P.p (bad j) := by
      unfold chance
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1,ha.2.2⟩
      · intro a ha _
        exact MasterBernoulli.positive P.prob a (Finset.mem_filter.mp ha).1
    exact hh.trans (price P r T (Nat.zero_le m |>.trans_lt hj.1) (hj.2.trans U.max)
      (U.card j.val j.property) (U.pos j.val j.property))

set_option maxHeartbeats 480000 in
noncomputable def loss (L H : ℕ) {a : Finset β} (c : Cut P a) : ℝ :=
  ∑ j ∈ Finset.Ioc m J, (size c L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

set_option maxHeartbeats 480000 in
def both (L H : ℕ) (a : Finset β) : Prop :=
  WordGap.gap P L H a ∧
  ∀ (c : Cut P a) (ε : ℝ) (z : ℕ), 0 ≤ ε → ε ≤ c.δ → (J : ℝ)^2 * ε ≤ c.δ →
    loss U L H c ≤ z → test r c T m H z ε

set_option maxHeartbeats 480000 in
theorem combine {a : Finset β} (hg : WordGap.gap P L H a) (hv : valid U a) :
    both U L H a :=
  ⟨hg,fun c _ _ he he' hs hcost =>
    of_pairs r c hg he he' hs U.lt U.reg U.t hv hcost⟩

set_option maxHeartbeats 480000 in
theorem project [Nonempty ι] [Fintype κ] {A : κ → Band P}
    (hc : WordGap.covers A L H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a)
    (event : Finset ℕ → Prop)
    (h : ∀ a ∈ M.powerset, base a → both U L H a → event (WordLabels.high l a)) :
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance l.S (fun i => P.p (l.tag i)) event := by
  have he := WordGap.success hc base ht
  have hm := success U (fun a => base a ∧ WordGap.gap P L H a)
  refine ((sub_le_sub he le_rfl).trans hm).trans ?_
  exact WordProject.chance_le_high l P.p P.prob _ event
    (fun a ha hg => h a ha hg.1.1 (combine U hg.1.2 hg.2))

end BPSW.MixSuccess
end

/- Adapted from BPSW.CutSample in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterPlacement BPSW.MasterDeletion BPSW.MixSuccess
open BPSW.NegFifteenSupport BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.CutSample

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} [NeZero d]
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {T F S X : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H t k : ℕ} {e quota : ℝ}

omit [NeZero d] in
set_option maxHeartbeats 500000 in
theorem nonzero (c : Cut P a) : NeZero (modulus c.T) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (c.hT p hp).ne_zero⟩

set_option maxHeartbeats 500000 in
structure Old (U : Input P r T m J) (F X : Finset ℕ) (c : Cut P a)
    (L H k t : ℕ) (e quota : ℝ) where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  target : ℕ
  paidRep : ∀ i ∈ c.C.image P.b, (P.v i : ZMod d) = i
  primes : ∀ i ∈ c.C.image P.b, i.Prime ∧ 13 < i ∧ Residues i
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → target ^ 2 ≡ 1 [MOD M]
  p : ℝ
  hp : 0 ≤ p
  hp1 : p ≤ 1
  A : ℕ
  q : ℝ
  eq : q = 1 - (1-p)^A
  hq : 0 < q
  hq1 : q < 1
  E : ℕ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hL : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  label : 2 ^ (Monoid.exponent (ZMod (modulus c.T))ˣ).factorization 2 ∣ A
  ε : ℝ
  hε : 0 ≤ ε
  hδ : ε ≤ c.δ
  power : (J : ℝ)^2 * ε ≤ c.δ
  N : ℕ
  n : ℕ
  z : ℕ
  hN : P.X ^ P.k ≤ 2 ^ N
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ c.δ
  hn : n ≤ T.card
  quota_le : quota ≤ n
  loss_le : loss U L H c ≤ z
  sieve : letI := nonzero c
          primeLists (split c.hT).symm (c.C.image P.b) T P.v c.y R r target E A L (n+z) p q ε
  he : 0 ≤ e
  scaleF : (F.card : ℝ) * c.δ ≤ e^2
  htpos : 0 < t
  hH : t ^ P.k * P.X ^ (k - 1) ≤ H

set_option maxHeartbeats 500000 in
noncomputable def emptyUnit (_ : ℕ) : (ZMod (modulus ∅))ˣ := 1

set_option maxHeartbeats 500000 in
theorem empty_rep (i : ℕ) : (emptyUnit i : ZMod (modulus ∅)) = i := by
  simp only [Finset.prod_empty]
  exact Subsingleton.elim _ _

set_option maxHeartbeats 500000 in
theorem ready_of_old (hS : Primes S) (b : ℕ → (ZMod (modulus S))ˣ)
    (hb : ∀ i ∈ F, (b i : ZMod (modulus S)) = i)
    {U : Input P r T m J} {c : Cut P a} (o : Old U F X c L H k t e quota)
    (hg : both U L H a) (hsel : WordLabels.high l a ⊆ S) :
    ready F b P.v emptyUnit r (includeAt hS) T X (WordLabels.high l a) P.k k t e quota := by
  letI : NeZero (modulus c.T) := nonzero c
  letI : ∀ i : c.T, NeZero i.val := fun i => ⟨(c.hT _ i.property).ne_zero⟩
  letI : ∀ i : c.T, IsCyclic (ZMod i.val)ˣ := fun i => by
    letI : Fact i.val.Prime := ⟨c.hT _ i.property⟩
    infer_instance
  have hc := c.subT.trans hsel
  have hP : Primes ∅ := by simp [Primes]
  have pl := place hS hP c.hT (by simp) (hc.trans Finset.subset_union_left)
    F X (WordLabels.high l a) P.k o.small (Finset.inter_subset_right.trans c.subT)
    (o.avoid.mono_right Finset.inter_subset_right) b emptyUnit c.y hb
    (fun i _ => empty_rep i) (fun i hi => CutSize.rep c i (o.sub hi))
  refine ⟨↥c.T,inferInstance,modulus c.T,inferInstance,(fun i : c.T => i.val),
    inferInstance,inferInstance,⟨{
      ρ := (split c.hT).symm
      y := c.y
      I := excluded S c.T
      place := pl
      B := c.C.image P.b
      sub := o.sub
      target := o.target
      hu := o.paidRep
      hy := CutSize.rep c
      primes := o.primes
      old := o.old
      hd := o.hd
      ht := o.ht
      ht2 := o.ht2
      p := o.p
      hp := o.hp
      hp1 := o.hp1
      L := o.A
      q := o.q
      eq := o.eq
      hq := o.hq
      hq1 := o.hq1
      E := o.E
      M := m
      hm := o.hm
      hL := o.hL
      paid := o.paid
      label := o.label
      ε := o.ε
      δ := c.δ
      hε := o.hε
      hδ := o.hδ
      N := o.N
      bound := L
      H := H
      n := o.n
      z := o.z
      hN := CutSize.char_prod c o.small o.hN
      scale := o.scale
      hn := o.hn
      quota := o.quota_le
      gap := hg.1 c
      test := fun _ => hg.2 c o.ε o.z o.hε o.hδ o.power o.loss_le
      sieve := o.sieve
      x := P.X
      he := o.he
      scaleF := o.scaleF
      hx := Nat.zero_lt_of_lt P.hX
      htpos := o.htpos
      hcard := CutSize.unit_card c
      hH := CutSize.threshold c o.htpos o.small o.hH S hc }⟩⟩

end BPSW.CutSample
end

/- Adapted from BPSW.HitSieve in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.NegFifteenClass BPSW.NegFifteenSupport BPSW.OldProjection
open BPSW.LocalImage BPSW.OldPowerImage BPSW.MasterCrt

namespace BPSW.HitSieve

variable {d Q : ℕ} [NeZero d] [NeZero Q]
    {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    {r : ∀ a, ℕ → (ZMod (R a))ˣ} {T B F W : Finset ℕ}
    {u : ℕ → (ZMod d)ˣ} {v : ℕ → (ZMod Q)ˣ}
    {target E A L total Y k X : ℕ} {p ε cap : ℝ}

set_option maxHeartbeats 560000 in
def Lists (W T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (R : ℕ → ℕ)
    (target E A L total : ℕ) (S : Finset ℕ) (hS : Primes S) : Prop :=
  ∀ (m : ↥S → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ L^2 →
    let K := localImage (split hS).symm m
    (powerImage K E).index ≤ L^2 * Nat.card {z : (ZMod (modulus S))ˣ // z ^ E = 1} →
    ∀ g : oldGroup (ZMod d)ˣ K E, Odd (orderOf (g ^ A)) →
      (∃ J ⊆ W, (∏ i ∈ J, u i) = g.1) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible W target a (R a) K E (g ^ A)

set_option maxHeartbeats 560000 in
structure Bounds (d X Y k E A : ℕ) (cap p ε : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1
  hA : 0 < A
  hE : 0 < E
  he : 0 ≤ ε
  half : (A : ℝ)*p ≤ 1/2
  coll : 64 * A * cap * (p * (E : ℝ)^k)^2 ≤ 1
  hlog : ((A : ℝ) + 1) * Real.log (2 * ((d * (X * Y) : ℕ) : ℝ)) < p*ε/4

omit [NeZero d] in
set_option maxHeartbeats 560000 in
theorem union_prob (b : Bounds d X Y k E A cap p ε) :
    0 < 1 - (1-p)^A ∧ 1 - (1-p)^A < 1 := by
  obtain ⟨hl,hu⟩ := OldPrimeList.union_bounds b.hp.le b.hp1 b.hA
  exact ⟨b.hp.trans_le hl,hu.trans_lt (b.half.trans_lt (by norm_num))⟩

set_option maxHeartbeats 560000 in
theorem supply {S : Finset ℕ} (hS : Primes S) [NeZero (modulus S)]
    (v : ℕ → (ZMod (modulus S))ˣ) (b : Bounds d X Y k E A cap p ε)
    (hQ : modulus S ≤ X) (hB : B ⊆ W) (hcap : (B.card : ℝ) ≤ cap)
    (hes : ε ≤ B.card) (hs : 0 < B.card) (hY : 0 < Y)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ W, (r a i : ZMod (R a)) = i)
    (hlists : Lists W T u R target E A L total S hS) :
    primeLists (split hS).symm B T u v R r target E A L total p (1 - (1-p)^A) ε := by
  have hd : 0 < d := NeZero.pos _
  have hq : 0 < modulus S := NeZero.pos _
  refine OldPrimeList.of_eligible (split hS).symm B T u v R r target E A L total k Y
    p _ ε b.he hes hs b.hp b.hp1 b.hA b.hE rfl b.half ?_ ?_ hrough
    (fun a ha i hi => hlift a ha i (hB hi)) ?_
  · refine le_trans ?_ b.coll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity)) (sq_nonneg _)
  · refine lt_of_le_of_lt ?_ b.hlog
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left d (Nat.mul_le_mul_right Y hQ))) (by norm_num))) (by positivity)
  · intro m hm hmL K hindex g hodd hrep
    obtain ⟨J,hJ,hg⟩ := hrep
    have hu : (∏ i ∈ J, u i) = g.1 := by
      rw [← hg]
      exact (map_prod (MonoidHom.fst _ _) (labels K E u v) J).symm
    obtain ⟨U,hU,hn,he⟩ := hlists m hm hmL hindex g hodd ⟨J,hJ.trans hB,hu⟩
    refine ⟨U,hU,hn,fun a ha => ?_⟩
    have hh := he a ha
    exact ⟨fun hin => hh.outside (hB hin),hh.prime,hh.paid,hh.lift,hh.split⟩

end BPSW.HitSieve
end

/- Adapted from BPSW.SieveLift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.NegFifteenFullNeighbours

namespace BPSW.SieveLift

variable {a b d p : ℕ}

set_option maxHeartbeats 480000 in
def safe (d b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]

set_option maxHeartbeats 480000 in
private theorem at_two (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ¬ b^2 ≡ 1 [MOD 2^(d.factorization 2+1)] := by
  have hh : 3 ≤ d.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp h8
  intro he
  have h16 : b^2 ≡ 1 [MOD 16] := he.of_dvd (pow_dvd_pow 2 (show 4 ≤ d.factorization 2+1 by omega))
  have hr : b ≡ 5 [MOD 16] ∨ b ≡ 13 [MOD 16] := by
    unfold Nat.ModEq
    omega
  rcases hr with h | h
  · exact (by decide : ¬ (5:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)
  · exact (by decide : ¬ (13:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)

set_option maxHeartbeats 480000 in
private theorem next_dvd (p d : ℕ) :
    p^(d.factorization p+1) ∣ d*p := by
  rw [pow_succ]
  exact mul_dvd_mul (Nat.ordProj_dvd d p) dvd_rfl

set_option maxHeartbeats 480000 in
private theorem perturb (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ d)
    {m : ℕ} (hm : ¬p ∣ m) (hb : b^2 ≡ 1 [MOD p^(d.factorization p+1)]) :
    ¬ (b+d*m)^2 ≡ 1 [MOD p^(d.factorization p+1)] := by
  have hn : ¬ p ∣ b := by
    intro hh
    have hu := hb.of_dvd (dvd_pow_self p (Nat.succ_ne_zero (d.factorization p)))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hu.symm.trans
      (dvd_pow (by exact hh) (by decide : 2 ≠ 0)).modEq_zero_nat))
  have hh : ¬ p ∣ m * (2*b+d*m) := by
    intro hu
    have he := (hp.dvd_mul.mp hu).resolve_left hm
    have hh' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h m)).mpr he
    exact hn ((hp.dvd_mul.mp hh').resolve_left
      (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)))
  intro he
  rw [show (b+d*m)^2 = b^2 + d*(m*(2*b+d*m)) by ring] at he
  have hs : p^(d.factorization p+1) ∣ d*(m*(2*b+d*m)) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' (b^2)
    rw [add_zero]
    exact he.trans hb.symm
  have hc := (hp.coprime_iff_not_dvd.mpr hh).pow_left (d.factorization p+1)
  exact Nat.pow_succ_factorization_not_dvd hd.ne' hp (hc.dvd_of_dvd_mul_right hs)

set_option maxHeartbeats 480000 in
theorem exists_safe (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ∃ c : ℕ, c ≡ b [MOD d] ∧ safe d c := by
  let S := d.primeFactors.filter fun p => ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  let m := ∏ p ∈ S, p
  have he : b+d*m ≡ b [MOD d] := by
    simpa only [add_zero] using (dvd_mul_right d m).modEq_zero_nat.add_left b
  refine ⟨b+d*m,he,?_⟩
  intro p hp h
  by_cases hp2 : p = 2
  · subst p
    exact at_two hd h8 ((he.of_dvd h8).trans (show b ≡ 5 [MOD 8] from hb))
  by_cases hs : b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  · apply perturb hd hp hp2 h _ hs
    intro hm
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hm
    obtain ⟨hqd,hqn⟩ := Finset.mem_filter.mp hq
    have hh := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hqd).1).mp hpq
    exact hqn (hh ▸ hs)
  · have hm : p ∣ m := Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩,hs⟩)
    have hu := (next_dvd p d).trans (mul_dvd_mul (dvd_refl d) hm)
    have hc : b+d*m ≡ b [MOD p^(d.factorization p+1)] := by
      simpa only [add_zero] using hu.modEq_zero_nat.add_left b
    exact fun hbad => hs ((hc.symm.pow 2).trans hbad)

set_option maxHeartbeats 480000 in
theorem valuation (hs : safe d b) (ha : a ≡ b [MOD d^2]) (hp : p.Prime) (h : p ∣ d) :
    (a^2-1).factorization p ≤ d.factorization p := by
  by_cases hz : a^2-1 = 0
  · simp [hz]
  by_contra! hlt
  have he := (hp.pow_dvd_iff_le_factorization hz).mpr (Nat.succ_le_of_lt hlt)
  have hh : 1 ≡ a^2 [MOD p^(d.factorization p+1)] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ a^2)).mpr he
  have hd : p^(d.factorization p+1) ∣ d^2 := by
    rw [sq]
    exact (next_dvd p d).trans (mul_dvd_mul dvd_rfl h)
  exact hs p hp h (((ha.of_dvd hd).symm.pow 2).trans hh.symm)

end BPSW.SieveLift
end

/- Adapted from BPSW.SievePaid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.NegFifteenFullNeighbours BPSW.SieveLift

namespace BPSW.SievePaid

set_option maxHeartbeats 480000 in
abbrev small := 8 * 3 * 5 * 7 * 11 * 13

variable {a b d t A : ℕ}

set_option maxHeartbeats 480000 in
theorem residues (ht : Residues t) (ha : a ≡ t [MOD small]) : Residues a := by
  have hh (r : ℕ) (hr : r ∣ small) : a % r = t % r := ha.of_dvd hr
  exact ⟨(hh 8 (by decide)).trans ht.1,
    (hh 3 (by decide)).trans ht.2.1,
    (hh 5 (by decide)).trans ht.2.2.1,
    (hh 7 (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide)).trans ht.2.2.2.2.2⟩

set_option maxHeartbeats 480000 in
private theorem fixed {r : ℕ} [NeZero r] (hr : r ∣ d)
    (x : (ZMod d)ˣ) (he : Nat.totient r ∣ A)
    (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    a ≡ t [MOD r] := by
  have hc : Nat.card (ZMod r)ˣ = Nat.totient r := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have hx : ZMod.unitsMap hr (x^A) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (hc ▸ he))
  have hy : ZMod.castHom hr (ZMod r) (↑(x ^ A) : ZMod d) = 1 := by
    have hu := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) hx
    rw [ZMod.unitsMap_val] at hu
    exact hu
  have hu := congrArg (ZMod.castHom hr (ZMod r)) ha
  rw [map_mul,map_natCast,hy,mul_one,map_natCast] at hu
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hu

set_option maxHeartbeats 480000 in
theorem paid_residues (hd : small ∣ d) (ht : Residues t)
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    Residues a := by
  have hh (r : ℕ) [NeZero r] (hr : r ∣ small) (he : Nat.totient r ∣ 60) :
      a % r = t % r := fixed (hr.trans hd) x (he.trans hA) ha
  exact ⟨(hh 8 (by decide) (by decide)).trans ht.1,
    (hh 3 (by decide) (by decide)).trans ht.2.1,
    (hh 5 (by decide) (by decide)).trans ht.2.2.1,
    (hh 7 (by decide) (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide) (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide) (by decide)).trans ht.2.2.2.2.2⟩

private theorem coprime_of_ht2 (ht5 : t % 5 = 3)
    (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M]) : t.Coprime d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_left t d)
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right t d)
  by_cases hp5 : p = 5
  · subst hp5
    have := Nat.mod_eq_zero_of_dvd hpt
    omega
  · have hcp : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp5)
    have hsq := ht2 p hpd hcp
    have h0 : t ^ 2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hpt.trans (dvd_pow_self t (by decide)))
    have h10 : 1 ≡ 0 [MOD p] := hsq.symm.trans h0
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h10)

set_option maxHeartbeats 480000 in
theorem lift [NeZero d] (hd : small ∣ d) (ht : Residues t)
    (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M])
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) :
    ∃ b : ℕ, b.Coprime d ∧ Residues b ∧ safe d b ∧
      (b : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
  let y : (ZMod d)ˣ := ZMod.unitOfCoprime t (coprime_of_ht2 ht.2.2.1 ht2)
  let v := y * (x ^ A)⁻¹
  let a := (v : ZMod d).val
  have hu : (a : ZMod d) = (v : ZMod d) := ZMod.natCast_zmod_val _
  have ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
    rw [hu,← Units.val_mul,show v * x^A = y by simp [v],ZMod.coe_unitOfCoprime]
  have hs := paid_residues hd ht x hA ha
  obtain ⟨b,hb,hc⟩ := exists_safe (NeZero.pos d) ((by decide : 8 ∣ small).trans hd) hs.1
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  refine ⟨b,?_,residues hs (hb.of_dvd hd),hc,by rw [h,ha]⟩
  exact (ZMod.isUnit_iff_coprime b d).mp (by rw [h,hu]; exact v.isUnit)

end BPSW.SievePaid
end

/- Adapted from BPSW.HitExponent in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.HitExponent

theorem label (S : Finset ℕ) (hS : Primes S) (A : ℕ) (hA : 0 < A)
    (h : ∀ r ∈ S, 2 ^ (r - 1).factorization 2 ∣ A) :
    2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ A := by
  let B := ∏ r ∈ S, ordCompl[2] (r - 1)
  have hLocalPos (r : ℕ) (hr : r ∈ S) : 0 < r - 1 := Nat.sub_pos_of_lt (hS r hr).one_lt
  have hOddPart (r : ℕ) (hr : r ∈ S) : 0 < ordCompl[2] (r - 1) :=
    Nat.ordCompl_pos 2 (hLocalPos r hr).ne'
  have hB : 0 < B := Finset.prod_pos hOddPart
  have hBVal : B.factorization 2 = 0 := by
    unfold B
    rw [Nat.factorization_prod_apply (fun r hr => (hOddPart r hr).ne')]
    exact Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_ordCompl Nat.prime_two (hLocalPos r hr).ne')
  have hLocal (r : ℕ) (hr : r ∈ S) : r - 1 ∣ A * B := by
    calc
      _ = 2 ^ (r - 1).factorization 2 * ordCompl[2] (r - 1) :=
        (Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2).symm
      _ ∣ _ := mul_dvd_mul (h r hr) (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (s - 1)) hr)
  have hGlobal : Monoid.exponent (ZMod (modulus S))ˣ ∣ A * B := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    apply (split hS).injective
    rw [map_pow, map_one]
    funext r
    change (split hS x r) ^ (A * B) = 1
    letI : NeZero r.val := ⟨(hS _ r.property).ne_zero⟩
    have hc : Nat.card (ZMod r.val)ˣ = r.val - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hS _ r.property)]
    have hd := orderOf_dvd_natCard (split hS x r)
    rw [hc] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp (hd.trans (hLocal r.val r.property))
  have hExp : Monoid.exponent (ZMod (modulus S))ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hVal := ((Nat.factorization_le_iff_dvd hExp (mul_ne_zero hA.ne' hB.ne')).mpr hGlobal) 2
  rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply, hBVal, add_zero] at hVal
  exact (pow_dvd_pow 2 hVal).trans (Nat.ordProj_dvd A 2)

end BPSW.HitExponent
end

/- Adapted from BPSW.SieveCoset in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.OldOddPower

namespace BPSW.SieveCoset

variable {Q A E a p : ℕ}

set_option maxHeartbeats 480000 in
def meets (a : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) (A : ℕ) : Prop :=
  ∃ y ∈ H, (a : ZMod Q) * (↑(x ^ A * y) : ZMod Q) + 1 = 0

set_option maxHeartbeats 480000 in
def powers (H : Subgroup (ZMod Q)ˣ) (E : ℕ) :=
  ∀ y ∈ H, ∃ z : (ZMod Q)ˣ, z ^ E = y

set_option maxHeartbeats 480000 in
theorem odd_power {S : Finset ℕ} (hS : Primes S) (hE : 0 < E)
    (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} (hc : powers H E)
    {x : (ZMod (modulus S))ˣ} (hA : E ∣ A) (ha : meets a H x A) :
    ∃ n : ℕ, Odd n ∧ modulus S ∣ a^n + 1 := by
  obtain ⟨y,hy,h⟩ := ha
  obtain ⟨z,rfl⟩ := hc y hy
  obtain ⟨m,rfl⟩ := hA
  rw [Nat.mul_comm E m,pow_mul,← mul_pow] at h
  obtain ⟨n,ho,hn⟩ := exists_odd_power_of_exponent (HitExponent.label S hS E hE ht)
    (x^m * z)
  have he := congrArg (fun u : ZMod (modulus S) => u ^ n) (eq_neg_of_add_eq_zero_left h)
  have hf := congrArg (Units.coeHom (ZMod (modulus S))) hn
  rw [map_pow,map_one] at hf
  change (↑((x^m*z)^E) : ZMod (modulus S))^n = 1 at hf
  rw [mul_pow,hf,mul_one,ho.neg_one_pow] at he
  refine ⟨n,ho,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,he,neg_add_cancel]

set_option maxHeartbeats 480000 in
theorem exclude (hp : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1) : ¬ p ∣ a-1 := by
  obtain ⟨n,_,hd⟩ := hn
  intro hh
  have he := (Nat.modEq_iff_dvd' ha).mpr hh
  have hu := ((he.pow n).add_right 1).trans (hq.trans hd).modEq_zero_nat
  rw [one_pow] at hu
  exact (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 1+1) (Nat.modEq_zero_iff_dvd.mp hu))

set_option maxHeartbeats 480000 in
theorem shared (hp : p.Prime) (hp2 : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1)
    (hs : ¬ p^2 ∣ a+1) (hd : p ∣ a^2-1) :
    p ∣ a+1 ∧ ¬ p^2 ∣ a^2-1 := by
  have he : a^2-1 = (a-1)*(a+1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he] at hd ⊢
  have hh := exclude hp2 hq ha hn
  exact ⟨(hp.dvd_mul.mp hd).resolve_left hh, fun hbad =>
    hs (((hp.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_left hbad)⟩

end BPSW.SieveCoset
end

/- Adapted from BPSW.SieveSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveSplit

def rough (n z : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => z < p), p

private theorem factorization_one {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hSquare : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.ne' hpn
  have hhi : ¬2 ≤ n.factorization p := fun h =>
    hSquare ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  omega

private theorem prime_products_coprime (M R : Finset ℕ) (e f : ℕ → ℕ)
    (hM : ∀ p ∈ M, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hDis : Disjoint M R) :
    (∏ p ∈ M, p ^ e p).Coprime (∏ p ∈ R, p ^ f p) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes (e p) (f q) (hM p hp) (hR q hq)
    (fun he => Finset.disjoint_left.mp hDis hp (he.symm ▸ hq))

private theorem prime_product_dvd (T : Finset ℕ) {n : ℕ}
    (h : T ⊆ n.primeFactors) : (∏ p ∈ T, p) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n)

theorem split (n d Q a z : ℕ) (hn : 0 < n) (hd : 0 < d) (hq : 0 < Q) (hc : d.Coprime Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z →
      (p ∣ d ∧ n.factorization p ≤ d.factorization p) ∨ (p ∣ Q ∧ p ∣ a + 1 ∧ ¬p ^ 2 ∣ n))
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → z < p → ¬p ^ 2 ∣ n) :
    ∃ m j : ℕ, n = m * j * rough n z ∧ m.Coprime j ∧ (m * j).Coprime (rough n z) ∧
      m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1 := by
  let T := n.primeFactors.filter fun p => p ≤ z
  let M := T.filter fun p => p ∣ d
  let J := T.filter fun p => ¬p ∣ d
  let R := n.primeFactors.filter fun p => z < p
  let m := ∏ p ∈ M, p ^ n.factorization p
  let j := ∏ p ∈ J, p
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∣ n ∧ p ≤ z := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hcut⟩
  have hM (p : ℕ) (hp : p ∈ M) : p.Prime ∧ p ∣ d ∧ n.factorization p ≤ d.factorization p := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    rcases hs p hPrime hpn hcut with hp1 | hp2
    · exact ⟨hPrime, hp1.1, hp1.2⟩
    · exact (Nat.not_coprime_of_dvd_of_dvd hPrime.one_lt hpd hp2.1 hc).elim
  have hJ (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ∣ Q ∧ p ∣ a + 1 ∧ n.factorization p = 1 := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    obtain ⟨hpq, hpa, hSquare⟩ := (hs p hPrime hpn hcut).resolve_left (fun h => hpd h.1)
    exact ⟨hPrime, hpq, hpa, factorization_one hn hPrime hpn hSquare⟩
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ n.factorization p = 1 := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    have hPrime := Nat.prime_of_mem_primeFactors hp'
    have hpn := Nat.dvd_of_mem_primeFactors hp'
    exact ⟨hPrime, factorization_one hn hPrime hpn (hl p hPrime hpn hcut)⟩
  have hJPower : (∏ p ∈ J, p ^ n.factorization p) = j :=
    Finset.prod_congr rfl fun p hp => by rw [(hJ p hp).2.2.2, pow_one]
  have hRPower : (∏ p ∈ R, p ^ n.factorization p) = rough n z :=
    Finset.prod_congr rfl fun p hp => by rw [(hR p hp).2, pow_one]
  have hTProd : (∏ p ∈ T, p ^ n.factorization p) = m * j := by
    rw [← hJPower]
    exact (Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ d)
      (fun p => p ^ n.factorization p)).symm
  have hProd : n = m * j * rough n z := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.ne'
      _ = (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ R, p ^ n.factorization p := by
        simpa only [T, R, not_le] using
          (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ z)
            (fun p => p ^ n.factorization p)).symm
      _ = _ := by rw [hTProd, hRPower]
  have hmd : m ∣ d := by
    have hMd : M ⊆ d.primeFactors := fun p hp =>
      (hM p hp).1.mem_primeFactors (hM p hp).2.1 hd.ne'
    calc
      _ ∣ ∏ p ∈ M, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hM p hp).2.2
      _ ∣ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hMd
      _ = _ := (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  have hjQ : j ∣ Q := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.1 hq.ne'
  have hja : j ∣ a + 1 := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.2.1 (Nat.succ_ne_zero a)
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun p hp hpr =>
    (not_lt_of_ge ((hT p hp).2.2)) (Finset.mem_filter.mp hpr).2
  have hmR : m.Coprime (rough n z) := by
    simpa only [m, R, rough, pow_one] using prime_products_coprime M R n.factorization (fun _ => 1)
      (fun p hp => (hM p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  have hjR : j.Coprime (rough n z) := by
    simpa only [j, R, rough, pow_one] using prime_products_coprime J R (fun _ => 1) (fun _ => 1)
      (fun p hp => (hJ p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  exact ⟨m, j, hProd, hc.of_dvd hmd hjQ, Nat.coprime_mul_iff_left.mpr ⟨hmR, hjR⟩, hmd, hjQ, hja⟩

end BPSW.SieveSplit
end

/- Adapted from BPSW.SieveClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SievePaid BPSW.SieveLift
open BPSW.NegFifteenClass BPSW.NegFifteenFullNeighbours BPSW.OldProjection
open BPSW.OldPowerImage

namespace BPSW.SieveClass

variable {S : Finset ℕ} {a b d Q A E z t : ℕ} {W : Finset ℕ}

set_option maxHeartbeats 550000 in
structure Allowed (a b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) : Prop where
  prime : a.Prime
  paid : a ≡ b [MOD d^2]
  high : meets a H x A
  lift : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p^2 ∣ a+1
  sieve : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → p ∣ a^2-1 → p ∣ Q

set_option maxHeartbeats 550000 in
theorem project {K : Subgroup (ZMod Q)ˣ} {x : (ZMod Q)ˣ}
    (h : meets a (powerImage K E) x A) :
    ∃ w : (ZMod Q)ˣ, (a : ZMod Q) * (w : ZMod Q) + 1 = 0 ∧
      QuotientGroup.mk' (powerImage K E) w = (QuotientGroup.mk' (powerImage K E) x)^A := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨x^A*y,he,?_⟩
  have hh : QuotientGroup.mk' (powerImage K E) y = 1 :=
    (QuotientGroup.eq_one_iff y).mpr hy
  rw [map_mul,map_pow,hh,mul_one]

set_option maxHeartbeats 550000 in
theorem factors (hS : Primes S) (hd : 0 < d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} {x : (ZMod (modulus S))ˣ} (hh : powers H E)
    (hb : safe d b) (ha : Allowed a b d z A H x)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    ∃ m j : ℕ, a^2-1 = m * j * SieveSplit.rough (a^2-1) z ∧ m.Coprime j ∧
      (m*j).Coprime (SieveSplit.rough (a^2-1) z) ∧ m ∣ d ∧ j ∣ modulus S ∧ j ∣ a+1 := by
  have hn := odd_power hS hE ht hh hdiv ha.high
  have hq : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hpos : 0 < a^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha.prime.one_lt (by decide : 2 ≠ 0))
  refine SieveSplit.split _ _ _ _ _ hpos hd hq hc ?_ (fun p hp _ hz => hl p hp hz)
  intro p hp hpn hsmall
  by_cases h : p ∣ d
  · exact Or.inl ⟨h,valuation hb ha.paid hp h⟩
  · have hq' := ha.sieve p hp hsmall h hpn
    exact Or.inr ⟨hq',shared hp (hodd p hp hq') hq' ha.prime.one_le hn (ha.lift p hp hq') hpn⟩

set_option maxHeartbeats 550000 in
theorem eligible (hS : Primes S) (hd : 0 < d) (hd' : small ∣ d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {K : Subgroup (ZMod (modulus S))ˣ} (g : oldGroup (ZMod d)ˣ K E)
    {x : (ZMod (modulus S))ˣ} (hx : QuotientGroup.mk' (powerImage K E) x = g.2)
    (hb : safe d b) (hres : Residues b)
    (he : (b : ZMod d) * (↑(g.1 ^ A) : ZMod d) = t)
    (ha : Allowed a b d z A (powerImage K E) x) (hout : a ∉ W) (h13 : 13 < a)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    Eligible W t a (SieveSplit.rough (a^2-1) z) K E (g^A) := by
  have hh : powers (powerImage K E) E := by
    intro y hy
    obtain ⟨w,_,hw⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨w,hw⟩
  have h : a ≡ b [MOD d] := ha.paid.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨hout,⟨ha.prime,h13,residues hres (h.of_dvd hd')⟩,?_,?_,
    factors hS hd hc hodd hE hdiv ht hh hb ha hl⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
    exact he
  · obtain ⟨w,hw,hy⟩ := project ha.high
    rw [hx] at hy
    exact ⟨w,hw,hy⟩

end BPSW.SieveClass
end

/- Adapted from BPSW.SieveSquares in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveSquares

noncomputable def bad (T : Finset ℕ) (z : ℕ) : Finset ℕ :=
  T.filter fun a => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ a ^ 2 - 1

private theorem dvd_neighbor {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hp₂ : 2 < p)
    (h : p ^ 2 ∣ a ^ 2 - 1) : p ^ 2 ∣ a - 1 ∨ p ^ 2 ∣ a + 1 := by
  have he : a - 1 + 1 = a := by omega
  have hFact : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    calc
      _ = ((a - 1) + 1) ^ 2 - 1 := by rw [he]
      _ = (a - 1) * ((a - 1) + 1 + 1) := by
        have hPoly : ((a - 1) + 1) ^ 2 = (a - 1) * ((a - 1) + 1 + 1) + 1 := by ring
        rw [hPoly, Nat.add_sub_cancel]
      _ = _ := by rw [he]
  rw [hFact] at h
  by_cases hLeft : p ∣ a - 1
  · have hRight : ¬p ∣ a + 1 := by
      intro hd
      have hTwo := Nat.dvd_sub hd hLeft
      rw [show a + 1 - (a - 1) = 2 by omega] at hTwo
      exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hTwo)
    exact Or.inl ((hp.coprime_pow_of_not_dvd hRight).symm.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hp.coprime_pow_of_not_dvd hLeft).symm.dvd_of_dvd_mul_left h)

private theorem card_multiples (T : Finset ℕ) (f : ℕ → ℕ) (N d : ℕ) (hd : 0 < d)
    (hInj : Set.InjOn f (↑T : Set ℕ)) (h : ∀ a ∈ T, 0 < f a ∧ f a ≤ N) :
    (T.filter fun a => d ∣ f a).card ≤ N / d := by
  have hCount : (T.filter fun a => d ∣ f a).card ≤ (Finset.range (N / d)).card := by
    apply Finset.card_le_card_of_injOn (fun a => f a / d - 1)
    · intro a ha
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      have hPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hLe : f a / d ≤ N / d := Nat.div_le_div_right (h a haT).2
      exact Finset.mem_range.mpr (by change f a / d - 1 < N / d; omega)
    · intro a ha b hb heq
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hbDvd⟩ := Finset.mem_filter.mp hb
      have haPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hbPos : 0 < f b / d := Nat.div_pos (Nat.le_of_dvd (h b hbT).1 hbDvd) hd
      have hDiv : f a / d = f b / d := by
        change f a / d - 1 = f b / d - 1 at heq
        omega
      apply hInj haT hbT
      have hMul := congrArg (fun t => t * d) hDiv
      simpa only [Nat.div_mul_cancel haDvd, Nat.div_mul_cancel hbDvd] using hMul
  simpa only [Finset.card_range] using hCount

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

theorem bound (T : Finset ℕ) (z Y : ℕ) (hz : 2 ≤ z)
    (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) :
    ((bad T z).card : ℝ) ≤ 2 * ((Y : ℝ) + 1) / z := by
  let k := Y + 1 - z
  let q (i : ℕ) := z + i + 1
  let band (i : ℕ) :=
    (T.filter fun a => q i ^ 2 ∣ a - 1) ∪ (T.filter fun a => q i ^ 2 ∣ a + 1)
  have hCover : bad T z ⊆ (Finset.range k).biUnion band := by
    intro a ha
    obtain ⟨haT, p, hPrime, hpz, hpDvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨haOne, haY⟩ := hT a haT
    have hSide := dvd_neighbor haOne hPrime (lt_of_le_of_lt hz hpz) hpDvd
    have hP : p ≤ Y + 1 := by
      apply (le_self_pow₀ hPrime.one_lt.le (by decide : (2 : ℕ) ≠ 0)).trans
      rcases hSide with hMinus | hPlus
      · exact (Nat.le_of_dvd (by omega : 0 < a - 1) hMinus).trans (by omega)
      · exact (Nat.le_of_dvd (Nat.succ_pos a) hPlus).trans (by omega)
    let i := p - z - 1
    have hi : i ∈ Finset.range k := Finset.mem_range.mpr (by unfold i k; omega)
    have hq : q i = p := by unfold q i; omega
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr ?_⟩
    rw [hq]
    exact hSide.imp (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
  have hBand (i : ℕ) : (band i).card ≤ 2 * ((Y + 1) / q i ^ 2) := by
    have hq : 0 < q i ^ 2 := pow_pos (by unfold q; omega) _
    have hMinus := card_multiples T (fun a => a - 1) (Y + 1) (q i ^ 2) hq
      (by
        intro a ha b hb he
        have ha' := (hT a ha).1
        have hb' := (hT b hb).1
        change a - 1 = b - 1 at he
        omega)
      (fun a ha => by obtain ⟨h1, hY⟩ := hT a ha; omega)
    have hPlus := card_multiples T (fun a => a + 1) (Y + 1) (q i ^ 2) hq
      (fun _ _ _ _ he => Nat.add_right_cancel he)
      (fun a ha => ⟨Nat.succ_pos _, Nat.add_le_add_right (hT a ha).2 1⟩)
    simpa only [two_mul] using (Finset.card_union_le _ _).trans (Nat.add_le_add hMinus hPlus)
  have hCard : (bad T z).card ≤ ∑ i ∈ Finset.range k, 2 * ((Y + 1) / q i ^ 2) :=
    ((Finset.card_le_card hCover).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ => hBand i)
  have hz' : 0 < z := by omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (2 : ℝ) * (((Y + 1) / q i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hCard
    _ ≤ ∑ i ∈ Finset.range k, (2 * ((Y : ℝ) + 1)) * (1 / ((z : ℝ) + i + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hq : (0 : ℝ) < (q i : ℝ) ^ 2 := by
        have hp : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i by unfold q; omega)
        positivity
      have hd : (((Y + 1) / q i ^ 2 : ℕ) : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / (q i : ℝ) ^ 2 :=
        (le_div_iff₀ hq).mpr (by exact_mod_cast Nat.div_mul_le_self (Y + 1) (q i ^ 2))
      have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [q, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_assoc, one_mul] using hh
    _ = (2 * ((Y : ℝ) + 1)) * ∑ i ∈ Finset.range k, 1 / ((z : ℝ) + i + 1) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← one_div]
      have hTail := (reciprocal_tail z k hz').trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((z : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left hTail (by positivity)

end BPSW.SieveSquares
end

