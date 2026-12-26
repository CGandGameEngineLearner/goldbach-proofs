import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band07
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
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section MasterDeletion. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterDeletion

open MasterTag MasterRecord NeighbourSupport NeighbourProduct NeighbourFullNeighbours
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
  hd : 16 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 4 ≡ 1 [MOD d]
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

end FiveCycle.MasterDeletion
end

/- Upstream section MasterResidual. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterResidual

open FiveCycle.MasterDiagonal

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

end FiveCycle.MasterResidual
end

/- Upstream section MasterUpper. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterUpper

open FiveCycle.MasterEnergy FiveCycle.MasterDiagonal FiveCycle.MasterResidual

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

end FiveCycle.MasterUpper
end

/- Upstream section MasterException. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterException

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

end FiveCycle.MasterException
end

/- Upstream section MasterWeights. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterWeights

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

end FiveCycle.MasterWeights
end

/- Upstream section MasterModulus. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterModulus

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

end FiveCycle.MasterModulus
end

/- Upstream section MasterAssembly. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterAssembly

open MasterDeletion MasterModulus MasterRecord MasterThinning MasterEnergy NeighbourProduct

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

end FiveCycle.MasterAssembly
end

/- Upstream section MasterExperiment. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterExperiment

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

end FiveCycle.MasterExperiment
end

/- Upstream section MasterDraw. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterDraw

open MasterExperiment MasterAssembly MasterCrt MasterAverage MasterDeletion JointBernoulli
open MasterRecord RoughSize

theorem char_bound (x : ℕ) [NeZero x] : Fintype.card (Ch x) ≤ x := by
  unfold Ch NeighbourClass.Char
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

end FiveCycle.MasterDraw
end

/- Upstream section MasterRelay. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterRelay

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

end FiveCycle.MasterRelay
end

/- Upstream section MasterPlacement. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterPlacement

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

end FiveCycle.MasterPlacement
end

/- Upstream section CutSize. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange

namespace FiveCycle.CutSize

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

end FiveCycle.CutSize
end

/- Upstream section WordGap. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange
open FiveCycle.NeighbourSupport FiveCycle.MasterRecord
open FiveCycle.MasterAverage FiveCycle.JointBernoulli

namespace FiveCycle.WordGap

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

end FiveCycle.WordGap
end

/- Upstream section MixMarkov. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterAverage FiveCycle.MasterBernoulli FiveCycle.JointBernoulli

namespace FiveCycle.MixMarkov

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

end FiveCycle.MixMarkov
end

/- Upstream section MixPair. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange
open FiveCycle.NeighbourSupport FiveCycle.MasterRecord
open FiveCycle.MasterAverage FiveCycle.JointBernoulli

namespace FiveCycle.MixPair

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

end FiveCycle.MixPair
end

/- Upstream section MixFibre. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MixFibre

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

open FiveCycle.MasterRecord FiveCycle.NeighbourSupport FiveCycle.LocalPrescription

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

end FiveCycle.MixFibre
end
