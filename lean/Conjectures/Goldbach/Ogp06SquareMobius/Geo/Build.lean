import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Triangle

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Build.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! From a finite étale open fibre and a cubic to the polynomial family in the trace bound. -/
noncomputable section
namespace OGP.Geo
open Polynomial Filter Finset Dw Dw.Rows

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def marked (H B : Poly) (s : F) : ℕ :=
  (univ.filter fun y : F => atXY s y H = 0 ∧ atXY s y B ≠ 0).card

theorem roots_shift {H B Q : Poly} {s : F} {R : ℤ[X]} (b : Bez Q B R)
    (d : ∃ D : Poly, H = D*Q ∧ D ∣ B) (a : ℤ) (N : ℕ) (e : atS (s+a) R ≠ 0) :
    nroots s (tri a N Q) = marked H B (s+a) := by
  obtain ⟨D,rfl,v⟩ := d
  let z := (s+a)^N
  have t (y : F) : (atXY (s+a) y (D*Q) = 0 ∧ atXY (s+a) y B ≠ 0) ↔
      atXY (s+a) y Q = 0 := by
    rw [map_mul,mul_eq_zero]
    constructor
    · rintro ⟨f,g⟩
      exact f.resolve_left (fun k => g (zero_dvd_iff.mp (k ▸ map_dvd (atXY (s+a) y) v)))
    exact fun g => ⟨Or.inr g,b.open_ne e g⟩
  unfold nroots marked
  apply card_bij' (fun y _ => y+z) (fun y _ => y-z)
  · intro y h
    simp only [mem_filter,mem_univ,true_and,tri_at,t] at h ⊢
    exact h
  · intro y h
    simp only [mem_filter,mem_univ,true_and,tri_at,t] at h ⊢
    rwa [show y-z+(s+(a:F))^N=y from sub_add_cancel _ _]
  · exact fun _ _ => add_sub_cancel_right _ _
  exact fun _ _ => sub_add_cancel _ _

theorem trace_shift (s : F) (a : ℤ) (N : ℕ) (E : Poly) :
    Dw.trace s (tri a N E) = Dw.trace (s+a) E := by
  simp only [Dw.trace,tri_at]
  exact congrArg Neg.neg (Equiv.sum_comp (Equiv.addRight ((s+(a:F))^N))
    (fun y => quadraticChar F (atXY (s+a) y E)))

def Models (Z : Pencil) (a : ℤ) (H B E : Poly) (Δ : ℤ[X]) :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : F), atS s Z.R ≠ 0 →
    atS (s+a) Δ ≠ 0 ∧ nroots s Z.Y.P = marked H B (s+a) ∧
    Dw.trace s Z.E.P = Dw.trace (s+a) E

theorem build (H B E : Poly) (Δ : ℤ[X]) (d : Δ ≠ 0)
    (m : H.Monic) (u : Regular H) (v : E.Monic) (w : Regular E) (k : E.natDegree = 3) :
    ∃ (Z : Pencil) (a : ℤ), Models Z a H B E Δ := by
  obtain ⟨Q,z,r,t,D,e,j⟩ := extract H B m u
  obtain ⟨S,hS,y⟩ := r.bez
  obtain ⟨T,hT,c⟩ := w.bez
  let R := (Δ * D * S * T)^2
  have hn : R ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero d e) hS) hT)
  have hl : 0 ≤ R.leadingCoeff := by unfold R; rw [leadingCoeff_pow]; exact sq_nonneg _
  have dy : S ∣ R := dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide)
  have dc : T ∣ R := dvd_pow (dvd_mul_left _ _) (by decide)
  obtain ⟨N,hq,he⟩ := ((translate_outer _ z).and (translate_outer _ v)).exists
  obtain ⟨a,ha,hq',he'⟩ := ((eventual_translate R hl).and ((tri_pos _ hq).and
    (tri_pos _ he))).exists
  obtain ⟨L₁,G₁,g₁⟩ := (y.scale dy).tri_diff a N
  obtain ⟨L₂,G₂,g₂⟩ := (c.scale dc).tri_diff a N
  let Y : Block (trans a R) := ⟨tri a N Q,tri_monic _ _ z,false,by simp,L₁,G₁,g₁⟩
  let U : Block (trans a R) := ⟨tri a N E,tri_monic _ _ v,true,
    fun _ => as_cubic (tri_monic _ _ v) ((tri_degree _ _ v).trans k),L₂,G₂,g₂⟩
  have nz : trans a R ≠ 0 := mt (taylor_eq_zero a R).mp hn
  let Z : Pencil := ⟨trans a R,nz,Y,U,rfl,rfl,ha,hq',he'⟩
  refine ⟨Z,a,?_⟩
  intro F _ _ _ s p
  change atS s (trans a R) ≠ 0 at p
  rw [trans_at] at p
  have l : atS (s+a) Δ ≠ 0 ∧ atS (s+a) D ≠ 0 := by
    unfold R at p
    simp only [map_mul,map_pow,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      not_or] at p
    exact p.1.1
  exact ⟨l.1,roots_shift j t a N l.2,trace_shift _ _ _ _⟩
end OGP.Geo
