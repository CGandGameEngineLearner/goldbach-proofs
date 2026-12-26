import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Selection
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.PairFormula

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Finite.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Fixed cells and finite sums, following RedTeamAHeckeProgressionMoments.G03.

noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R41 R42 R44 R45 Finset Filter Topology
variable {f : Family} {p n d : ℕ} [hp : Fact p.Prime] (m : f.G → ℕ)
  {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)

def shrink (v : f.V → ℕ) (i : f.V) := reduced (isOdd i) (v i)
def small (j : Seed m) := shrink (powers m j)
def charMask (p : ℕ) [Fact p.Prime] (x : f.V → F) :=
  ∏ i, mask ℂ_[p] (isOdd i) (x i)

theorem move_twice (k : Seed m → ℕ) (i : f.V) (e : isOdd i = true) :
    2 * move (small m) k i = move (powers m) k i := by
  rw [move,move,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,small,shrink,reduced,e,ite_eq_left rfl,Nat.mul_div_cancel' (powers_even m j e)]

theorem move_small (k : Seed m → ℕ) (i : f.V) :
    reduced (isOdd i) (move (powers m) k i) = move (small m) k i := by
  cases b : isOdd i
  · simp [move,small,shrink,reduced,b]
  rw [← move_twice m k i b,reduced,ite_eq_left rfl,Nat.mul_div_cancel_left _ (by decide)]

theorem eval_tally (two : ringChar F ≠ 2) (k : Fin n × Seed m → Fin d) :
    tally m ℂ_[p] (Fintype.card F) (collect p (Function.curry k)) =
      ∑ x : f.V → F, charMask p x *
        Scale.mono L k (fun j => monomial (small m j) x) := by
  have y (k : Seed m → ℕ) (i : f.V) :
      (∑ b : Bool, portion ℂ_[p] (isOdd i) b (Fintype.card F) (move (powers m) k i)) =
      ∑ x : F, mask ℂ_[p] (isOdd i) x * L.rep x ^ move (small m) k i := by
    rw [portion_eq L two _ _ (fun e => ⟨_,(move_twice _ k i e).symm⟩),move_small]
  simp only [tally,y,Fintype.prod_sum,prod_mul_distrib,charMask,mono_product]

variable (D : Scale p) (C : f.chart m p)
include L in
theorem pool_tally (two : ringChar F ≠ 2) (h : Fintype.card F = p^n) (d : ℕ) :
    (layout D C.table C.large).pool (tally m ℂ_[p] (p^n)) n d =
      ∑ x : f.V → F, charMask p x * D.box L n d (fun j => monomial (small m j) x) := by
  rw [convert_pool,← h]
  simp only [eval_tally m L two,D.box_expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]

variable [Algebra (ZMod p) F]
def total {z : ℂ_[p]} (h : IsPrimitiveRoot z p) (F : Type)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] :=
  ∑ x : f.V → F, charMask p x * absolute h F (phase (small m) x)

include L in
theorem tally_limit (two : ringChar F ≠ 2) (h : Fintype.card F = p^n)
    (e : Module.finrank (ZMod p) F = n) :
    Tendsto ((layout D C.table C.large).pool (tally m ℂ_[p] (p^n)) n) atTop
      (𝓝 (total m (D.unity_primitive C.large) F)) := by
  have a : Nat.card F=p^n := by rw [← Fintype.card_eq_nat_card,h]
  apply Tendsto.congr (fun d => (pool_tally m L D C two h d).symm)
  exact tendsto_finsetSum _ fun x _ =>
    (D.box_lim C.large L e a (fun j => monomial (small m j) x)).const_mul _

include L in
theorem traced (two : ringChar F ≠ 2) (hn : 0 < n) (h : Fintype.card F = p^n)
    (e : Module.finrank (ZMod p) F = n) :
    Traced (parity p (core (spec m)) * C.frob D ^ n)
      (total m (D.unity_primitive C.large) F) := by
  classical
  have a : 1 < p^n := one_lt_pow₀ hp.out.one_lt hn.ne'
  apply (C.packet D).traced hn signed (fun _ => sign_le _ _) (fun _ => rfl)
    adjusted (fun _ => toll_le _) _ _ (tally_limit m L D C two h e)
  · intro k i j y
    rw [((C.first D k i j).mp y).1]
  intro k
  simp only [Equiv.refl_apply,combine]
  exact select_tally m _ (pow_pos hp.out.pos n) a k

theorem actual (hn : 0 < n) [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    Traced (parity p (core (spec m)) * C.frob D ^ n)
      (total m (D.unity_primitive C.large) (GaloisField p n)) := by
  obtain ⟨L⟩ := ordinary_lift p n hn
  apply traced m L D C _ hn _ (GaloisField.finrank p hn.ne')
  · rw [ringChar.eq (GaloisField p n) p]
    have := C.large
    omega
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne']
end OGP.Dw.Family
