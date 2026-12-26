import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Seeds

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Selection.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Adapts the fixed-cell expansion in RedTeamAHeckeProgressionMoments.G03
-- to an arbitrary collection of odd directions.

noncomputable section
namespace OGP.Dw
open R40.PAdic R41 R44 R45 R52 Finset
variable {p q : ℕ} {K : Type} {F : Type} [Field F] [Fintype F] [DecidableEq F]

def admits (o b : Bool) (q d : ℕ) : Prop :=
  ∃ x : ℤ, Floor b x ∧ (o = true → ∃ n : ℤ, x = 2*n+1) ∧ Eqn q d x

open Classical in
def portion (K : Type) [Field K] (o b : Bool) (q d : ℕ) : K :=
  if admits o b q d then faceVal K q b else 0

def mask (K : Type) [Field K] (o : Bool) (x : F) : K :=
  if o then (quadraticChar F x : K) else 1
def reduced (o : Bool) (d : ℕ) := if o then d/2 else d

theorem portion_off [Field K] (b : Bool) (d : ℕ) (h : 1 < q) :
    portion K false b q d = term K false b q d := by
  have e : admits false b q d ↔ fits false b q d := by
    constructor
    · rintro ⟨x,a,_,c⟩
      exact fits_of h (eqn_iff.mp c) (Or.inr a)
    intro v
    obtain ⟨x,a,b⟩ := fits_witness h v
    exact ⟨x,b.resolve_left (by decide),by simp,eqn_iff.mpr a⟩
  unfold portion term
  by_cases a : fits false b q d
  · exact (ite_eq_left (e.mpr a)).trans (ite_eq_left a).symm
  exact (ite_eq_right (mt e.mp a)).trans (ite_eq_right a).symm

open Classical in
theorem portion_on [Field K] (b : Bool) (d : ℕ) (h : 1 < q) :
    portion K true b q d = if OddSlot q d then faceVal K q b else 0 := by
  classical
  have e : admits true b q d ↔ OddSlot q d := by
    simp only [admits,forall_const]
    exact odd_slot h b
  simp only [portion,e]

variable [hp : Fact p.Prime] (L : Lift p F)
theorem portion_eq (two : ringChar F ≠ 2) (o : Bool) (d : ℕ)
    (e : o = true → 2 ∣ d) :
    (∑ b : Bool, portion ℂ_[p] o b (Fintype.card F) d) =
      ∑ x : F, mask ℂ_[p] o x * L.rep x^reduced o d := by
  classical
  cases o
  · simp only [portion_off _ _ Fintype.one_lt_card,reduced,mask,Bool.false_eq_true,ite_false]
    simpa only [keep,Bool.false_eq_true,false_and,ite_false] using value_axis L false d
  obtain ⟨a,rfl⟩ := e rfl
  simp only [mask,reduced,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    mul_comm (quadraticChar F _ : ℂ_[p]) _,L.gaussian two,Fintype.sum_bool,
    portion_on _ _ Fintype.one_lt_card,faceVal,OddSlot,Bool.false_eq_true,ite_false]
  split <;> simp [sub_eq_add_neg,add_comm]

namespace Family
variable {f : Family} (m : f.G → ℕ)
def tally (K : Type) [Field K] (q : ℕ) (k : Seed m → ℕ) :=
  ∏ i, ∑ b : Bool, portion K (isOdd i) b q (move (powers m) k i)

theorem select_tally (K : Type) [NontriviallyNormedField K] (pos : 0 < q) (hq : 1 < q)
    (k : Seed m → ℕ) :
    Selected (jump (core (spec m)) (powers m) pos k) (Equiv.refl _)
      (fun x => grade K q x.face) (tally m K q k) := by
  classical
  rw [tally,Fintype.prod_sum]
  apply select_of_inj _ _ Key.face (grade K q)
  · intro x y a b h
    exact fixed_eq (x:=x) (y:=y) hq a.2 b.2 h
  · intro x a
    apply prod_congr rfl
    intro i _
    have e : admits (isOdd i) (x.face i) q (move (powers m) k i) := by
      refine ⟨x.pos i,(x.valid.1 i).resolve_left (by simp),x.valid.2 i,?_⟩
      exact eqn_iff.mpr (step_fix.mp a.2 i)
    rw [portion,ite_eq_left e]
  intro b h
  by_cases e : ∀ i, admits (isOdd i) (b i) q (move (powers m) k i)
  · choose u a c d using e
    exact False.elim (h ⟨⟨b,u,fun i => Or.inr (a i),c⟩,rfl,rfl,
      step_fix.mpr (fun i => eqn_iff.mp (d i))⟩)
  obtain ⟨i,hi⟩ := not_forall.mp e
  apply prod_eq_zero (mem_univ i)
  rw [portion,ite_eq_right hi]
end Family
end OGP.Dw
