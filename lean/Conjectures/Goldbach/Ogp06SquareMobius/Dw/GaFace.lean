import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Expand
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Preimage

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.GaFace.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Gaussian faces and their scaled operators. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 Rows Polynomial Module Finset
open R45 (atom)
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (good : Good f)

theorem encode_raise {v : f.V} (e : isOdd v = true) (b : f.faces) (w : f.Addr) :
    encode b w = encode (setAt v true b) w := by
  funext a
  by_cases h : a = v
  · subst a
    simp [encode,e]
  simp [encode,setAt,Function.update_of_ne h]

theorem advance_gm (g : f.G) (b : f.faces) (w : f.Addr) (n : ℕ) :
    shove (encode b w) (gm g n) = encode (setAt (ga g) true b)
      (bump (ga g) (advance w n)) := by
  rw [← encode_raise (v:=ga g) rfl]
  funext a
  rcases a with _|i|⟨i,t⟩
  · simp [shove,encode,isOdd,gm,atom,ga,bump]
    ring
  · by_cases h : i = g
    · subst i
      simp [shove,encode,isOdd,gm,atom,ga,bump]
      ring
    simp [shove,encode,isOdd,gm,atom,ga,bump,h,Ne.symm h]
  simp [shove,encode,isOdd,gm,atom,ga,bump]

theorem weight_ga {g : f.G} {b : f.faces} (h : b (ga g) = false) (w u : f.Addr)
    (a : ∀ i, i ≠ g → u (ga i) = w (ga i)) (c : ℂ_[p])
    (e : D.odd (w (ga g)) = c * D.gauss (u (ga g))) :
    weight D b w = c * weight D (setAt (ga g) true b) u := by
  rw [weight,weight,← mul_prod_erase _ _ (mem_univ g),← mul_prod_erase _
    (fun i => weightAt D (setAt (ga g) true b (ga i)) (u (ga i))) (mem_univ g),
    ← mul_assoc]
  apply congrArg₂ (· * ·)
  · simpa [weightAt,h,setAt] using e
  apply prod_congr rfl
  intro i hi
  have z := (mem_erase.mp hi).1
  rw [a i z]
  simp [setAt,ga,z]

include good in
theorem gaussian_formula (g : f.G) : Formula D m (ga g) := by
  intro x b w h
  let r := setAt (ga g) true b
  let T := table m D x r
  change ((encode b w (ga g)):ℂ_[p]) * read x r (encode b w) +
    terms D m (read x r) (encode b w) (ga g) =
    weight D b w * delta D m (ga g) T w
  rw [gauss_eq,Pi.sub_apply,mul_sub,sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · have e : (encode b w (ga g):ℂ_[p]) = 2*(w (ga g):ℂ_[p])+1 := by
      simp [encode,ga,isOdd]
    rw [e,encode_raise (v:=ga g) rfl b,read_at,← mul_assoc]
    exact congrArg (· * T w) (weight_ga D h w w (fun _ _ => rfl) _ (D.odd_eq _)).symm
  rw [terms_ga D m good,plug_base,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  let u := bump (ga g) (advance w n)
  have a : ∀ i, i ≠ g → u (ga i) = w (ga i) := by
    intro i e
    simp [u,bump,ga,e]
  have d := weight_ga D h w u a (-2*D.pi) (by
    dsimp [u]
    rw [bump_at,advance_ga]
    rfl)
  rw [advance_gm,read_at,d,mul_smul_comm,← smul_neg]
  apply congrArg (_ • ·)
  change D.pi*2*(weight D r u*T u) = -(-2*D.pi*weight D r u*T u)
  ring
end OGP.Dw.Family
