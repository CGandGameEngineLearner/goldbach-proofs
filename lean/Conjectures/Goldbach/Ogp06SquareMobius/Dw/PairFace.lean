import Conjectures.Goldbach.Ogp06SquareMobius.Dw.GaFace

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.PairFace.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Coefficient transformations at ordinary and odd relative slots. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 Rows Polynomial Module Finset
open R45 (atom)
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (i : f.I) (t : Bool) (b : f.faces) (w : f.Addr)

theorem weight_pair (u : f.Addr) (a : ∀ g, u (ga g) = w (ga g)) :
    weight D (setAt (ax i t) true b) u = weight D b w := by
  unfold weight
  apply prod_congr rfl
  intro g _
  rw [a g]
  simp [ga,ax,setAt]

theorem down_bm (bo : isOdd (ax i t) = false) (h : b (ax i t) = false)
    (e : w (ax i t) ≠ 0) :
    encode b w = encode (setAt (ax i t) true b)
      (Function.update w (ax i t) (w (ax i t)-1)) := by
  funext v
  by_cases a : v = ax i t
  · subst v
    simp [encode,h,bo,setAt]
    omega
  simp [encode,setAt,Function.update_of_ne a]

theorem read_down (bo : isOdd (ax i t) = false) (h : b (ax i t) = false)
    (x : Tile (spec m) → ℂ_[p]) :
    (encode b w (ax i t):ℂ_[p]) * read x (setAt (ax i t) true b) (encode b w) =
      weight D b w * (w (ax i t) • table m D x (setAt (ax i t) true b)
        (Function.update w (ax i t) (w (ax i t)-1))) := by
  rw [show (encode b w (ax i t):ℂ_[p]) = (w (ax i t):ℂ_[p]) by simp [encode,bo,h]]
  by_cases e : w (ax i t) = 0
  · rw [e,Nat.cast_zero,zero_mul,zero_smul,mul_zero]
  rw [down_bm i t b w bo h e,read_at,weight_pair D i t b w _ (by intro g; simp [ga,ax]),
    nsmul_eq_mul,mul_left_comm]

def nextU := w (ax i true) + (if t && !(f.pair i).odd then 0 else 1)
def nextY (d : ℕ) := d + (if t then 0 else 1)
theorem advance_bm (h : b (ax i t) = false) (d n : ℕ) :
    shove (encode b w) (bm i (nextY t d) n) =
    encode (setAt (ax i t) true b)
      (put i (nextU i t w) (w (ax i false)+d) (advance w n)) := by
  funext v
  rcases v with _|g|⟨a,z⟩
  · simp [shove,encode,bm,atom,put,setAt,ax,isOdd]
    ring
  · simp [shove,encode,bm,atom,put,setAt,ax,isOdd]
  by_cases ha : a = i
  · subst a
    cases t <;> cases z <;> cases e : (f.pair i).odd <;>
      simp [shove,encode,bm,atom,put,setAt,ax,isOdd,nextU,nextY,widthU,e] at h ⊢ <;>
      first | exact h | (simp only [h, Bool.false_eq_true, ite_false] <;> ring) | ring
  simp [shove,encode,bm,atom,put,setAt,ax,isOdd,ha]

theorem read_move (h : b (ax i t) = false) (x : Tile (spec m) → ℂ_[p]) (d n : ℕ) :
    read x (setAt (ax i t) true b) (shove (encode b w) (bm i (nextY t d) n)) =
    weight D b w *
      slice i (table m D x (setAt (ax i t) true b))
        (nextU i t w) (w (ax i false)+d) (advance w n) := by
  rw [advance_bm i t b w h,read_at,weight_pair D i t b w _ (by intro g; simp [put,ga,ax])]
  rfl

end OGP.Dw.Family
