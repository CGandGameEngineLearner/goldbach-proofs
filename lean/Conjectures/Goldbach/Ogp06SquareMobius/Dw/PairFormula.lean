import Conjectures.Goldbach.Ogp06SquareMobius.Dw.PairFace
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Ceiling

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.PairFormula.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Relative differentials and the one-dimensional spectral estimate. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (good : Good f) (i : f.I) (b : f.faces) (w : f.Addr)

include good in
theorem terms_u (h : b (ax i true) = false) (x : Tile (spec m) → ℂ_[p]) :
    terms D m (read x (setAt (ax i true) true b)) (encode b w) (ax i true) =
    weight D b w * (D.pi*(widthU i:ℂ_[p]) *
      op (plug (f.baseS p)) (f.pair i).P
        (slice i (table m D x (setAt (ax i true) true b)) (nextU i true w))
        (w (ax i false)) w) := by
  rw [terms_ax D m good,op_base,← eval_mul,← eval_mul]
  congr 1
  funext d n
  rw [show d = nextY true d by rfl] -- normalize the shifted slot
  rw [read_move D m i true b w h]
  exact mul_left_comm _ _ _

include good in
theorem terms_y (h : b (ax i false) = false) (x : Tile (spec m) → ℂ_[p]) :
    terms D m (read x (setAt (ax i false) true b)) (encode b w) (ax i false) =
    weight D b w * (D.pi *
      op (plug (f.baseS p)) (derivative (f.pair i).P)
        (slice i (table m D x (setAt (ax i false) true b)) (w (ax i true)+1))
        (w (ax i false)) w) := by
  rw [terms_ax D m good,op_base]
  let F := fun d n => read x (setAt (ax i false) true b) (shove (encode b w) (bm i d n))
  change evaluatePoly (f.pair i).P (fun d n => D.pi*(d:ℂ_[p])*F d n) = _
  simp only [mul_assoc]
  rw [eval_mul,eval_derivative,mul_left_comm (weight D b w),← eval_mul _ _ (weight D b w)]
  congr 2
  funext d n
  exact read_move D m i false b w h x d n

theorem down_j : put i (w (ax i true)-1) (w (ax i false)) w =
    Function.update w (ax i true) (w (ax i true)-1) := by
  unfold put
  conv_lhs =>
    arg 3
    rw [← Function.update_of_ne (show ax i false ≠ ax i true by simp [ax]) (w (ax i true)-1) w]
  rw [Function.update_eq_self]

theorem down_k : put i (w (ax i true)) (w (ax i false)-1) w =
    Function.update w (ax i false) (w (ax i false)-1) := by simp [put]

include good in
theorem u_formula : Formula D m (ax i true) := by
  intro x b w h
  let r := setAt (ax i true) true b
  let T := table m D x r
  change ((encode b w (ax i true)):ℂ_[p]) * read x r (encode b w) +
    terms D m (read x r) (encode b w) (ax i true) =
      weight D b w * delta D m (ax i true) T w
  rw [pair_eq,assemble,onPair,block_true,DU,terms_u D m good i b w h]
  cases e : (f.pair i).odd
  · simp only [Bool.false_eq_true,ite_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      nextU,e,Bool.not_false,Bool.and_true,ite_true,Nat.add_zero,widthU,
      Nat.cast_one,mul_one,mul_add]
    rw [read_down D m i true b w (by simp [isOdd,ax,e]) h]
    simp only [slice,pull_at,down_j]
    rfl
  simp only [ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,nextU,e,Bool.not_true,
    Bool.and_false,Bool.false_eq_true,ite_false,widthU,Nat.cast_ofNat,mul_add]
  rw [show (encode b w (ax i true):ℂ_[p]) = ((2*w (ax i true)+1:ℕ):ℂ_[p])
      by simp [encode,ax,isOdd,e],
    encode_raise (v:=ax i true) (by simp [ax,isOdd,e]) b,read_at,
    weight_pair D i true b w _ (fun _ => rfl),mul_left_comm, mul_comm D.pi 2]
  rw [nsmul_eq_mul]
  rw [show slice i T (w (ax i true)) (w (ax i false)) w = T w from
    congrArg T (put_id i w)]

include good in
theorem y_formula : Formula D m (ax i false) := by
  intro x b w h
  let r := setAt (ax i false) true b
  let T := table m D x r
  change ((encode b w (ax i false)):ℂ_[p]) * read x r (encode b w) +
    terms D m (read x r) (encode b w) (ax i false) =
      weight D b w * delta D m (ax i false) T w
  rw [pair_eq,assemble,onPair,block_false,DY,second,terms_y D m good i b w h,
    read_down D m i false b w rfl h]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
  congr 2
  change _ = w (ax i false) • T (put i (w (ax i true)) (w (ax i false)-1) w)
  rw [down_k]

include good in
theorem formulas : ∀ v, v ≠ none → Formula D m v := by
  rintro (_|g|⟨i,t⟩) h
  · exact False.elim (h rfl)
  · exact gaussian_formula D m good g
  cases t
  · exact y_formula D m good i
  exact u_formula D m good i
end OGP.Dw.Family
