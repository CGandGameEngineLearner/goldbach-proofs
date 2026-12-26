import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Eliminate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Seeds.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Realize a polynomial with nonnegative coefficients as a finite set of labelled monomials. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
open R45 (atom load load_atom load_add)
open R46 (two_iff strong)

def positiveCoeffs (P : ℤ[X]) := ∀ j, 0 ≤ P.coeff j
def Good (f : Family) : Prop :=
  positiveCoeffs f.R ∧ ∀ i j, positiveCoeffs ((f.pair i).P.coeff j)

variable {f : Family} (m : f.G → ℕ)
theorem factor_positive (a : Good f) (g : f.G) : positiveCoeffs (factor m g) := by
  intro j
  rw [factor,coeff_C_mul]
  apply mul_nonneg (Int.natCast_nonneg _)
  split
  · exact a.1 j
  rw [coeff_one]
  split <;> simp

abbrev tokens (P : ℤ[X]) := (j : Fin (P.natDegree+1)) × Fin (P.coeff j.val).toNat
abbrev pairs (P : Bi) := (k : Fin (P.natDegree+1)) × tokens (P.coeff k.val)
abbrev Seed := ((g : f.G) × tokens (factor m g)) ⊕ ((i : f.I) × pairs (f.pair i).P)

theorem token_sum {M : Type} [AddCommGroup M] (P : ℤ[X]) (a : positiveCoeffs P)
    (F : ℕ → M) :
    (∑ t : tokens P, F t.1.val) = ∑ j ∈ range (P.natDegree+1), P.coeff j • F j := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [sum_const,card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg (a _)]

theorem pair_sum {M : Type} [AddCommGroup M] (P : Bi) (a : ∀ k, positiveCoeffs (P.coeff k))
    (F : ℕ → ℕ → M) :
    (∑ t : pairs P, F t.1.val t.2.1.val) =
      ∑ k ∈ range (P.natDegree+1), ∑ j ∈ range ((P.coeff k).natDegree+1),
        (P.coeff k).coeff j • F k j := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  exact token_sum _ (a k.val) (F k.val)

def widthU (i : f.I) : ℕ := if (f.pair i).odd then 2 else 1
def gm (g : f.G) (j : ℕ) : f.V → ℕ := atom none j + atom (ga g) 2
def bm (i : f.I) (k j : ℕ) : f.V → ℕ :=
  atom none j + atom (ax i false) k + atom (ax i true) (widthU i)

def powers : Seed m → f.V → ℕ
  | .inl ⟨g,t⟩ => gm g t.1.val
  | .inr ⟨i,t⟩ => bm i t.1.val t.2.1.val

theorem power_sum {M : Type} [AddCommGroup M] (a : Good f) (F : (f.V → ℕ) → M) :
    (∑ t : Seed m, F (powers m t)) =
      (∑ g : f.G, ∑ j ∈ range ((factor m g).natDegree+1),
        (factor m g).coeff j • F (gm g j)) +
      ∑ i : f.I, ∑ k ∈ range ((f.pair i).P.natDegree+1),
        ∑ j ∈ range (((f.pair i).P.coeff k).natDegree+1),
          ((f.pair i).P.coeff k).coeff j • F (bm i k j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun g _ => token_sum (factor m g) (factor_positive m a g) (F ∘ gm g))
    (sum_congr rfl fun i _ => pair_sum (f.pair i).P (a.2 i) (fun k j => F (bm i k j)))

def degreeBound (f : Family) :=
  f.R.natDegree+2 + ∑ i, ((f.pair i).P.natDegree + height (f.pair i).P)

theorem factor_degree (g : f.G) : (factor m g).natDegree ≤ f.R.natDegree := by
  rw [factor]
  apply (natDegree_C_mul_le _ _).trans
  split
  · exact le_rfl
  rw [natDegree_one]
  exact Nat.zero_le _

theorem load_le (j : Seed m) (r : ℕ) :
    load (fun _ => r) (powers m j) ≤ r * f.degreeBound := by
  rcases j with ⟨g,k,d⟩|⟨i,k,a,d⟩
  · simp only [powers,gm,load_add,load_atom,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have e := (Nat.le_of_lt_succ k.isLt).trans (factor_degree m g)
    unfold degreeBound
    omega
  simp only [powers,bm,load_add,load_atom,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have v := Nat.le_of_lt_succ k.isLt
  have u := (Nat.le_of_lt_succ a.isLt).trans (coeff_height (f.pair i).P v)
  have d := single_le_sum (f:=fun i => (f.pair i).P.natDegree + height (f.pair i).P)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold degreeBound widthU
  split <;> omega

def band (z : f.V → ℤ) := ∀ v, isOdd v = true → ∃ n : ℤ, z v = 2*n+1

theorem powers_even (j : Seed m) {v : f.V} (a : isOdd v = true) : 2 ∣ powers m j v := by
  rcases v with _|g|⟨i,t⟩
  · contradiction
  · rcases j with ⟨g',e⟩|⟨i',e⟩ <;> simp [powers,gm,bm,atom,ga,ax]
    split <;> simp
  obtain ⟨rfl,b⟩ := Bool.and_eq_true _ _ |>.mp a
  rcases j with ⟨g',e⟩|⟨i',e⟩
  · simp [powers,gm,atom,ga]
  by_cases h : i = i'
  · subst i'
    simp [powers,bm,atom,ax,widthU,b]
  simp [powers,bm,atom,ax,h]

abbrev spec : Spec where
  Axis := f.V
  Seed := Seed m
  axF := inferInstance
  axD := inferInstance
  sdF := inferInstance
  sdD := inferInstance
  home := powers m
  band := band
  d := f.degreeBound
  cost := fun j => (load_le m j 48).trans (by omega)
  stable := by
    intro u j
    refine forall_congr' fun v => forall_congr' fun a => ?_
    obtain ⟨k,hk⟩ := powers_even m j a
    simp only [R47.shove,hk,Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> rintro ⟨n,h⟩
    · exact ⟨n+k,by omega⟩
    exact ⟨n-k,by omega⟩
  close := by
    intro p hp l a u v e
    let : Fact p.Prime := ⟨hp⟩
    refine forall_congr' fun i => forall_congr' fun b => ?_
    exact two_iff (strong (by omega : 1344 ≤ p)) _ _ _ (dvd_sum
      (fun j _ => dvd_mul_of_dvd_left (powers_even m j b) _)) (e i)
  anchor := none

end OGP.Dw.Family
