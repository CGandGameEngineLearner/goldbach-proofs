import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Coords

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Weights.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Passage between weighted coefficient boxes and arrays of controlled growth. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 R51 Finset
open R45 (Chart)
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (h : Room (spec m) p)

abbrev faces (f : Family) := f.V → Bool
def input (f : Family) := slope f + 2
def output (f : Family) := budget f (input f)
def margin (f : Family) := 192 + output f + slope f
def threshold (f : Family) := 1344*(f.degreeBound+1) + margin f * (f.degreeBound+1)

def room (a : f.threshold ≤ p) : Room (spec m) p where
  fine := (Nat.le_add_right _ _).trans a
  a := margin f
  alo := by rw [margin];omega
  ahi := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ((Nat.le_add_left _ _).trans a)
  price := fun j => (load_le m j _).trans ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
    ((Nat.le_add_left _ _).trans a))

omit hp in
include h in
theorem large : 48 ≤ p := by have := h.fine; omega

abbrev chart (f : Family) (m : f.G → ℕ) (p : ℕ) := Chart p (core (spec m)) (powers m)

def arrays (C : f.chart m p) (x : Board (spec m) p) :=
  table m D ((C.space D).get x)

theorem arrays_ext (C : f.chart m p) {x y : Board (spec m) p}
    (e : ∀ b, arrays D m C x b = arrays D m C y b) : x = y :=
  (C.space D).ext (congrFun (table_ext m D e))

theorem arrays_zero (C : f.chart m p) (b : f.faces) : arrays D m C 0 b = 0 := by
  funext w
  rw [arrays,table,Weight.get]
  change _ * (_ * 0) = 0
  simp

theorem arrays_marked (C : f.chart m p) (x : Board (spec m) p) (B : f.faces → Prop) :
    R50.Marked B x ↔ ∀ b, ¬ B b → arrays D m C x b = 0 := by
  constructor
  · intro v b a
    funext w
    have r : x (stamp m b w) = 0 := by
      by_contra t
      exact a (v _ t)
    rw [arrays,table,(R49.row_zero _ _ _).mpr r,mul_zero]
    rfl
  intro v y a
  by_contra e
  have q := congrFun (v y.face e) (addr m y)
  change (weight D y.face (addr m y))⁻¹ * (C.space D).get x (stamp m y.face (addr m y)) = 0 at q
  rw [stamp_addr m y] at q
  exact a ((R49.row_zero _ _ _).mp
    ((mul_eq_zero.mp q).resolve_left (inv_ne_zero (weight_ne D y.face _))))

theorem fine_tame (x : Board (spec m) p) (b : f.faces) :
    tame D (input f) (arrays D m (curveChart h.fine) x b) := by
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt ‖x‖ (base_large D)
  refine ⟨extra f p + Fintype.card f.V + n,fun w => ?_⟩
  have k := (fineW D h).size x (stamp m b w)
  rw [fine_norm] at k
  have e := (weight_bound D (large m h) b w).2
  change ‖(weight D b w)⁻¹ * (fineW D h).get x (stamp m b w)‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul e (k.trans (mul_le_mul_of_nonneg_left l.le
    (pow_nonneg (base_pos _).le _))) (norm_nonneg _) (pow_nonneg (base_pos _).le _)).trans
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (base_large D).le
  rw [input,Nat.add_mul]
  have v := (stamp_cost m b w).2
  omega

theorem tame_wide (a : output f + slope f ≤ h.a) {X : f.faces → f.Store p}
    (x : ∀ b, tame D (output f) (X b)) :
    ∃ y : Board (spec m) p, ∀ b, arrays D m (loose h) y b = X b := by
  choose n e using x
  let B := base D^(extra f p + ∑ b, n b)
  have k (v : Tile (spec m)) :
      ‖realize m D X v‖ ≤ ‖(wideW D h).val v‖ * B := by
    rw [wide_norm,realize,norm_mul]
    apply (mul_le_mul (weight_bound D (large m h) v.face (addr m v)).1 (e v.face (addr m v))
      (norm_nonneg _) (pow_nonneg (base_pos _).le _)).trans
    unfold B
    rw [← pow_add,← pow_add]
    apply pow_le_pow_right₀ (base_large D).le
    have h₀ := Nat.mul_le_mul a (addr_cost m v)
    rw [Nat.add_mul] at h₀
    have d : n v.face ≤ ∑ b, n b := single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ (α:=f.faces) v.face)
    omega
  let y := (wideW D h).build (realize m D X) (B:=B) k
  refine ⟨y,fun b => ?_⟩
  change table m D ((wideW D h).get y) b = _
  rw [show (wideW D h).get y = _ from Weight.build_get _ _ k,table_realize]
end OGP.Dw.Family
