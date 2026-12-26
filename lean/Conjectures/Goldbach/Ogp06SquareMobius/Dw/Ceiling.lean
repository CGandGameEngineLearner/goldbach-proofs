import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Target

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Ceiling.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- The root-cut argument uses the amplified Dwork traces as in
-- RedTeamAHeckeProgressionMoments.G05, with variable dimension and degree.

noncomputable section
namespace OGP.Dw
open R40.PAdic R42 R43 R45 Filter Finset
variable {Ω : Spec} {p : ℕ} [hp : Fact p.Prime] {a : ℂ_[p] → ℤ} {f : ℕ → ℤ}

def BoundedBelow (p : ℕ) [Fact p.Prime] (r : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ a : ℂ_[p] → ℤ, Expands f a ∧ ∀ x : ℂ, coord a x < 0 → ‖x‖^2 ≤ (p:ℝ)^r

theorem squeeze (s : Sends a (broad Ω p)) {x : ℂ} (d : coord a x < 0) :
    ‖x‖^2 ≤ (p:ℝ)^dim Ω := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  by_cases hx : x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  refine root_cut (C:=(p:ℝ)^(dim Ω+2)) (by positivity) ?_
  intro n
  obtain ⟨k,hk,c,hc,t⟩ := s n
  have u := square_bound (by positivity) (wide_bound (Ω:=Ω) (p:=p) k)
  have l := present (a:=c) hc u.growth
  have z := l.descend u (by positivity) d hx t
  refine ⟨k,hk,?_⟩
  have y := pow_le_pow_left₀ (by positivity) z 2
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm k,pow_mul,pow_add,pow_mul,
    mul_comm _ ((p:ℝ)^(dim Ω+2))] at y
  exact y

def direction (Ω : Spec) : ℤ := -((-1:ℤ)^dim Ω)

theorem direction_sq (Ω : Spec) : direction Ω * direction Ω = 1 := by
  rw [direction,neg_mul_neg,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem ceiling (D : Scale p) (h : Room Ω p) {S : Set Ω.Axis} {i : Ω.Axis}
    (l : Cleared D h S) (e : insert i S = Set.univ) (g : i ∉ S)
    (u : ∀ n : ℕ, 0 < n → Traced (parity p (core Ω) * (curveChart h.fine).frob D ^ n)
        ((direction Ω * f n : ℤ) : ℂ_[p])) :
    BoundedBelow p (dim Ω) f := by
  let C := curveChart h.fine
  let a (z : ℂ_[p]) := direction Ω * C.euler D z
  have b : Expands f a := by
    have t := (C.expansion D u).mul (direction Ω : ℂ_[p])
    refine R45.agree t (fun n _ => ?_) (fun z _ => ?_)
    · simp only [Pi.smul_apply,smul_eq_mul,← Int.cast_mul,← mul_assoc,direction_sq,one_mul]
    simp only [a,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  have r : Sends a (broad Ω p) := by
    apply sends D h.fine
    intro z hz v
    apply gain_root D h hz l e g
    change direction Ω * (curveChart h.fine).euler D z < 0 at v
    rwa [direction,neg_mul,neg_lt_zero] at v
  exact ⟨a,b,fun _ d => squeeze r d⟩
end OGP.Dw
