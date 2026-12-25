import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Basic

/-!
Manuscript (local24): modulo `S`, the Vieta involutions act on normalized coordinates
`(U - α, V - β, W - γ) / S` by the reflection matrices at `(A, B, C) = (α, β, γ)`.
Generic commutative ring version.
-/

namespace SurfaceCore

open MvPolynomial Matrix

variable {R : Type*} [CommRing R]

/-- Evaluation `A, B, C ↦ α, β, γ`. -/
noncomputable def evABC (α β γ : R) : P3 →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![α, β, γ]

theorem local24 (α β γ S K a b c : R) (hK : S ^ 2 ∣ K - 1)
    (ha : S ^ 2 ∣ a - (2 * α - β * γ)) (hb : S ^ 2 ∣ b - (2 * β - α * γ))
    (hc : S ^ 2 ∣ c - (2 * γ - α * β)) (σ : List (Fin 3)) :
    ∃ n : Fin 3 → R, act K a b c σ ![α, β, γ + S] = (fun j => ![α, β, γ] j + S * n j) ∧
      ∀ j, S ∣ n j - (((wmat σ).map (evABC α β γ)) *ᵥ ![0, 0, 1]) j := by
  obtain ⟨κ, hκ⟩ := hK
  obtain ⟨a1, ha1⟩ := ha
  obtain ⟨b1, hb1⟩ := hb
  obtain ⟨c1, hc1⟩ := hc
  have hKe : K = 1 + S ^ 2 * κ := by linear_combination hκ
  have hae : a = 2 * α - β * γ + S ^ 2 * a1 := by linear_combination ha1
  have hbe : b = 2 * β - α * γ + S ^ 2 * b1 := by linear_combination hb1
  have hce : c = 2 * γ - α * β + S ^ 2 * c1 := by linear_combination hc1
  subst hKe hae hbe hce
  induction σ with
  | nil =>
    refine ⟨![0, 0, 1], ?_, ?_⟩
    · funext j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | cons i σ ih =>
    obtain ⟨n, hn, hdiv⟩ := ih
    rw [act_cons]
    set M := (wmat σ).map (evABC α β γ)
    have hM' : (wmat (i :: σ)).map (evABC α β γ) = (Smat i).map (evABC α β γ) * M := by
      rw [wmat_cons, Matrix.map_mul]
    set p := act (1 + S ^ 2 * κ) (2 * α - β * γ + S ^ 2 * a1) (2 * β - α * γ + S ^ 2 * b1)
      (2 * γ - α * β + S ^ 2 * c1) σ ![α, β, γ + S]
    have h0 : p 0 = α + S * n 0 := by rw [hn]; simp
    have h1 : p 1 = β + S * n 1 := by rw [hn]; simp
    have h2 : p 2 = γ + S * n 2 := by rw [hn]; simp
    clear_value p
    -- the new normalized vector
    let n' : Fin 3 → R := match i with
      | 0 => ![-n 0 + γ * n 1 + β * n 2 + S * (n 1 * n 2 + κ * p 1 * p 2 + a1), n 1, n 2]
      | 1 => ![n 0, -n 1 + γ * n 0 + α * n 2 + S * (n 0 * n 2 + κ * p 0 * p 2 + b1), n 2]
      | 2 => ![n 0, n 1, -n 2 + β * n 0 + α * n 1 + S * (n 0 * n 1 + κ * p 0 * p 1 + c1)]
    refine ⟨n', ?_, ?_⟩
    · funext j
      fin_cases i <;> fin_cases j <;>
        simp [n', vieta, h0, h1, h2] <;> ring
    · intro j
      rw [hM', ← Matrix.mulVec_mulVec]
      have key : ∀ j, S ∣ n' j - ((Smat i).map (evABC α β γ) *ᵥ n) j := by
        intro j
        fin_cases i <;> fin_cases j <;>
          simp [n', Smat, evABC, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          first
          | (refine ⟨n 1 * n 2 + κ * p 1 * p 2 + a1, ?_⟩; ring1)
          | (refine ⟨n 0 * n 2 + κ * p 0 * p 2 + b1, ?_⟩; ring1)
          | (refine ⟨n 0 * n 1 + κ * p 0 * p 1 + c1, ?_⟩; ring1)
          | (refine ⟨0, ?_⟩; ring1)
      have lin : ∀ j, S ∣ ((Smat i).map (evABC α β γ) *ᵥ n) j -
          ((Smat i).map (evABC α β γ) *ᵥ (M *ᵥ ![0, 0, 1])) j := by
        intro j
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum (fun t _ => dvd_mul_of_dvd_right (by simpa using hdiv t) _)
      have := dvd_add (key j) (lin j)
      simpa [M] using this
end SurfaceCore
