import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.ReadTwo

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
open Matrix
variable {G : Cfg} {W : ℕ → Prop}
abbrev point (G : Cfg) (i : Fin G.n) := ![G.ρ i, C (((G.τ i).b : ℤ) : ℚ), (1 : ℚ[X])]
abbrev value (G : Cfg) (i : Fin G.n) (p : P3) := ((MvPolynomial.eval (G.τ i).pt p : ℤ) : ℚ)

-- Two levels of each of the first two entries, following SurfaceCore.Cfg.read_one.
theorem jet (h : G.Ok W) (w : List (Fin 3)) (i : Fin G.n) (n : ℕ) (hn : n ≤ G.k)
    (a : Fin 3) (A B p q : P3)
    (hE : MvPolynomial.homogeneousComponent n (wmat w a 2) = A * SurfaceCore.sq p)
    (hE' : MvPolynomial.homogeneousComponent (n+1) (wmat w a 2) = B * SurfaceCore.sq q)
    (hX : toQ G.F ^ n ∣ toQ (G.nu w a)) :
    G.fQ i ^ (n+2) ∣ toQ (G.nu w a) -
      (toQ G.F ^ n * (C ((G.Dc : ℚ)^n) * (evQ (point G i) A * C (value G i p))) +
      toQ G.F ^ (n+1) * (C ((G.Dc : ℚ)^(n+1)) * (evQ (point G i) B * C (value G i q)))) := by
  set f := G.fQ i
  set g := ∏ j ∈ Finset.univ.erase i, G.fQ j
  have hFfg := toQF_eq h i
  have hf0 := fQ_ne i
  have hcop := cop_rest h i
  obtain ⟨α1, hα1⟩ := h.Fα
  obtain ⟨β1, hβ1⟩ := h.Fβ
  obtain ⟨γ1, hγ1⟩ := h.Fγ
  have hdiv : ∀ (x y : Polynomial ℤ) (z : Polynomial ℚ), x = G.F * y →
      f ^ (G.k + 4) ∣ toQ x - toQ G.F * z → f ^ (n + 2) ∣ toQ y - z := by
    intro x y z hxy hd
    rw [hxy, toQ_mul, ← mul_sub, hFfg] at hd
    have := dvd_of_fg hf0 hcop (G.k + 3) hd
    exact (pow_dvd_pow f (by omega)).trans this
  have hα' := hdiv _ _ _ hα1 (by have := h.cα i; rwa [mul_assoc] at this)
  have hβ' := hdiv _ _ _ hβ1 (by have := h.cβ i; rwa [mul_assoc] at this)
  have hγ' := hdiv _ _ _ hγ1 (h.cγ i)
  have hloc := nu_loc h w a
  have hloc' : f ^ (n + 2) ∣ toQ (G.nu w a) -
      evQ ![f * g * toQ α1, f * g * toQ β1, f * g * toQ γ1] (wmat w a 2) := by
    have e1 : ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) a = evABC G.α G.β G.γ (wmat w a 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [e1] at hloc
    have h2 := Polynomial.map_dvd (Int.castRingHom ℚ) hloc
    rw [Polynomial.map_sub] at h2
    rw [show Polynomial.map (Int.castRingHom ℚ) (evABC G.α G.β G.γ (wmat w a 2)) =
      toQ (evABC G.α G.β G.γ (wmat w a 2)) from rfl, toQ_evABC] at h2
    have e2 : ![toQ G.α, toQ G.β, toQ G.γ] = ![f * g * toQ α1, f * g * toQ β1, f * g * toQ γ1] := by
      rw [hα1, hβ1, hγ1]; simp only [toQ_mul, hFfg]; rfl
    rw [e2] at h2
    refine dvd_trans ?_ h2
    have : toQ G.S = (f * g) ^ G.m := by rw [S, toQ_pow, hFfg]
    rw [show Polynomial.map (Int.castRingHom ℚ) G.S = toQ G.S from rfl, this, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow f (by have := m_ge G; omega)) _
  have hρ2 : f ^ (n + 2) ∣ G.ρ i ^ 2 - C (((G.τ i).r : ℤ) : ℚ) :=
    (pow_dvd_pow f (by omega)).trans (h.ρ2 i)
  have hlin : ∀ x y : ℚ, f ∣ C x + C y * (X - C ((G.cs i : ℤ) : ℚ)) → x = 0 ∧ y = 0 := by
    intro x y hxy; rw [show f = _ from fQ_eq i] at hxy; exact lin_dvd_f hxy
  have hread := readingTwo n ((G.cs i : ℤ) : ℚ) (((G.τ i).r : ℤ) : ℚ) f (G.ρ i) g hf0 hlin (h.ρ1 i) hρ2 hcop
    (G.Dc : ℚ) (((G.τ i).b : ℤ) : ℚ) (toQ α1) (toQ β1) (toQ γ1) hα' (by rw [map_mul]; exact hβ') hγ'
    (wmat w a 2) (toQ (G.nu w a)) hloc' (by rwa [← hFfg])
  have hs (P : P3) : f^(n+2) ∣ evQ (point G i) (SurfaceCore.sq P) - C (value G i P) := by
    rw [evQ_sq,show C (value G i P) = _ from (evQ_pt (G.τ i) P).symm]
    refine evQ_congr _ _ _ (fun j => ?_) _
    fin_cases j
    · exact hρ2
    · simp [point]
    · simp [point]
  rw [← hFfg,hE,hE',map_mul,map_mul] at hread
  have ha (j : ℕ) (D P : P3) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (hs P) (evQ (point G i) D)) (C ((G.Dc:ℚ)^j))) (toQ G.F^j)
  have := dvd_add hread (dvd_add (ha n A p) (ha (n+1) B q))
  convert this using 1
  unfold point; ring

end
end SFP
