import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Modular
import Conjectures.Goldbach.Ogp06SquareMobius.Roots

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Satake.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The local square sum rules out coincidence with the exceptional pole. -/
noncomputable section
namespace OGP.Form
open Spec RamanujanPeterssonNebentypus

variable {N k p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  (f : Form N k χ a) [hp : Fact p.Prime]

theorem char_p [NeZero N] (h : p.Coprime N) (χ : DirichletCharacter ℂ N) : ‖χ p‖ = 1 := by
  simpa [ZMod.coe_unitOfCoprime] using χ.unit_norm_eq_one (ZMod.unitOfCoprime p h)

include f in
theorem unscale (l : k = w+2) (t : 5*N < p) {x y : ℂ}
    (e : x+y = (χ p)⁻¹ * a p) (b : x*y = (p:ℂ)^(w+1:ℕ)*(χ p)⁻¹) :
    (χ p * x + χ p * y = a p) ∧ (χ p * x)*(χ p * y) = χ p*(p:ℂ)^(k-1) ∧
    ‖χ p * x‖ = ‖x‖ ∧ ‖χ p * y‖ = ‖y‖ := by
  haveI : NeZero N := ⟨f.level.ne'⟩
  have h : p.Coprime N := hp.out.coprime_iff_not_dvd.mpr
    (fun d => (show N < p by omega).not_ge (Nat.le_of_dvd f.level d))
  have u := char_p h χ
  have z := norm_pos_iff.mp (show 0 < ‖χ p‖ by rw [u];norm_num)
  refine ⟨?_,?_,by rw [norm_mul,u,one_mul],by rw [norm_mul,u,one_mul]⟩
  · rw [← mul_add,e,mul_inv_cancel_left₀ z]
  rw [mul_mul_mul_comm,b,show k-1=w+1 by omega]
  field_simp

include f in
theorem bound_roots {Z : Dw.Pencil} {j : ℤ}
    (g : Geo.Models Z j (Geo.cover N) (Geo.exclude N) Geo.fibre Geo.disc)
    (l : k = w+2) (d : Z.threshold w ≤ p) (t : 5*N < p) {A : Multiset ℂ}
    (h : Fits p w (raw p N w) A)
    {x y : ℂ} (a₁ : x ∈ A) (a₂ : y ∈ A)
    (e : x+y = (χ p)⁻¹ * a p) (b : x*y = (p:ℂ)^(w+1:ℕ)*(χ p)⁻¹) :
    ∀ n : ℕ, wt k a (p^n) ≤ (n+1:ℝ)^2 := by
  obtain ⟨s,m,c,r⟩ := f.unscale l t e b
  have b₁ : x ≠ pole p w := by
    intro o
    apply f.off_pole hp.out s m
    rw [c,o,pole_sq,l]
  have b₂ : y ≠ pole p w := by
    intro o
    apply f.off_pole hp.out ((add_comm _ _).trans s) ((mul_comm _ _).trans m)
    rw [r,o,pole_sq,l]
  have q : 3 < p := by have := f.level;omega
  exact f.good_power hp.out s m (c.le.trans (geom_bound g q d h x a₁ b₁))
    (r.le.trans (geom_bound g q d h y a₂ b₂))
    (by rw [rad_sq,show k-1=w+1 by omega])
end OGP.Form
