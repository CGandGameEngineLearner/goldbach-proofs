import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Finite

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Evaluate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Evaluation of the family phase on its finite-field coordinates. -/
noncomputable section
namespace OGP.Dw
open R40.PAdic R41 R44 Finset Polynomial Rows

def atS {F : Type} [CommRing F] (s : F) : ℤ[X] →+* F :=
  eval₂RingHom (Int.castRingHom F) s
def atXY {F : Type} [CommRing F] (s y : F) : Bi →+* F :=
  eval₂RingHom (atS s) y
theorem atS_sum {F : Type} [CommRing F] (s : F) (P : ℤ[X]) :
    atS s P = ∑ i ∈ range (P.natDegree+1), P.coeff i • s^i := by
  change eval₂ (Int.castRingHom F) s P = _
  rw [eval₂_eq_sum_range]
  simp only [Int.coe_castRingHom,zsmul_eq_mul]
theorem atXY_sum {F : Type} [CommRing F] (s y : F) (P : Bi) :
    atXY s y P = ∑ k ∈ range (P.natDegree+1),
      ∑ i ∈ range ((P.coeff k).natDegree+1), (P.coeff k).coeff i • (s^i * y^k) := by
  change eval₂ (atS s) y P = _
  rw [eval₂_eq_sum_range]
  simp only [atS_sum,sum_mul,smul_mul_assoc]

namespace Family
open R45 (phase monomial monomial_add monomial_atom atom)
variable {f : Family} (m : f.G → ℕ) {F : Type} [Field F]

theorem shrink_gm (g : f.G) (n : ℕ) :
    shrink (gm g n) = atom none n + atom (ga g) 1 := by
  funext v
  rcases v with _|a|⟨i,t⟩
  · simp [shrink,gm,reduced,atom,isOdd,ga]
  · by_cases e : a = g <;> simp [shrink,gm,reduced,atom,isOdd,ga,e]
  simp [shrink,gm,reduced,atom,isOdd,ga]

theorem shrink_bm (i : f.I) (d n : ℕ) :
    shrink (bm i d n) = atom none n + atom (ax i false) d + atom (ax i true) 1 := by
  funext v
  rcases v with _|a|⟨j,t⟩
  · simp [shrink,bm,reduced,atom,isOdd,ax]
  · simp [shrink,bm,reduced,atom,isOdd,ax]
  by_cases e : j = i
  · subst j
    cases t <;> cases h : (f.pair i).odd <;> simp [shrink,bm,reduced,atom,isOdd,ax,widthU,h]
  simp [shrink,bm,reduced,atom,isOdd,ax,e]

theorem phase_eval (good : Good f) (x : f.V → F) :
    phase (small m) x =
      (∑ g, atS (x none) (factor m g) * x (ga g)) +
      ∑ i, atXY (x none) (x (ax i false)) (f.pair i).P * x (ax i true) := by
  unfold phase small
  rw [power_sum m good (fun u => monomial (shrink u) x)]
  simp only [shrink_gm,shrink_bm,monomial_add,monomial_atom,pow_one,atXY_sum,
    atS_sum,sum_mul,smul_mul_assoc]

variable {p : ℕ} [Fact p.Prime] [Fintype F] [DecidableEq F]

theorem eval_mask (x : f.V → F) :
    charMask p x = (∏ g : f.G, (quadraticChar F (x (ga g)):ℂ_[p])) *
      ∏ i, mask ℂ_[p] (f.pair i).odd (x (ax i true)) := by
  unfold charMask
  rw [Fintype.prod_option,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [isOdd,mask,ga,ax,Fintype.prod_bool,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_true,ite_false,one_mul,mul_one]

def grid (f : Family) (F : Type) :
    (F × (f.G → F) × (f.I → Bool → F)) ≃ (f.V → F) where
  toFun z
    | none => z.1
    | some (.inl g) => z.2.1 g
    | some (.inr (i,b)) => z.2.2 i b
  invFun x := (x none, fun g => x (ga g), fun i b => x (ax i b))
  left_inv _ := rfl
  right_inv x := by funext v; rcases v with _|g|⟨i,b⟩ <;> rfl

variable {K : Type} [Field K] (ψ : AddChar F K)
omit [Fintype F] [DecidableEq F] in
theorem additive_prod {I : Type} [Fintype I] (u : I → F) :
    ψ (∑ i, u i) = ∏ i, ψ (u i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

def linear (o : Bool) (a : F) := ∑ x : F, mask K o x * ψ (a*x)
def sectionSum (s : F) (o : Bool) (P : Bi) := ∑ y : F, linear ψ o (atXY s y P)

def twoCells (F : Type) : (F × F) ≃ (Bool → F) where
  toFun z b := if b then z.2 else z.1
  invFun x := (x false,x true)
  left_inv _ := rfl
  right_inv _ := by funext b; cases b <;> rfl

theorem section_sum (s : F) (o : Bool) (P : Bi) :
    sectionSum ψ s o P =
      ∑ x : Bool → F, mask K o (x true) * ψ (atXY s (x false) P * x true) := by
  rw [← (twoCells F).sum_comp,Fintype.sum_prod_type]
  rfl

variable [Algebra (ZMod p) F] {z : ℂ_[p]} (h : IsPrimitiveRoot z p)
theorem total_eval (good : Good f) :
    total m h F =
      ∑ s : F, (∏ g : f.G, linear (absolute h F) true (atS s (factor m g))) *
        ∏ i, sectionSum (absolute h F) s (f.pair i).odd (f.pair i).P := by
  rw [total,← (grid f F).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [section_sum,linear,Fintype.prod_sum]
  rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [eval_mask,phase_eval m good,AddChar.map_add_eq_mul,additive_prod,additive_prod,
    mul_mul_mul_comm,← prod_mul_distrib,← prod_mul_distrib]
  rfl
end Family
end OGP.Dw
