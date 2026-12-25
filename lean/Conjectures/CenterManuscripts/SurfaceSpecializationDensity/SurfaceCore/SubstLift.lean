import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftMain
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalMat

/-!
Main chain, block (B): the hypotheses `LiftHyp` of Lemma lift25 for the explicit data
`G.data` of the construction (sub24).

* `Cfg.lift_nu` : the normalized coordinates `G.nu w` are the coordinates `n` of (local24),
  so `orb w = centre + S nu w` and `S | nu w - M(w)(alpha, beta, gamma) e3`.
* `Cfg.lift_orb`, `Cfg.lift_loc` : the two consequences.
* `Cfg.liftHyp` : the structure, with `FX = F^k`, `FY = F^(k+1)`, `H = G.H`, `M = G.M`,
  `g0 ge gx gy = G.g0 G.ge G.gx G.gy`, `nu = G.nu`, `phi = evABC alpha beta gamma`,
  `y = (alpha, beta, gamma) /F`, `v0 = e3`.
* `Cfg.liftHyp_Q` : its carry polynomial is `cst * Qb`.
-/

namespace SurfaceCore

open Polynomial Matrix

namespace Cfg

noncomputable section

variable {G : Cfg} {W : ℕ → Prop}

theorem lift_S_monic (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem lift_fZ_monic (i : Fin G.n) : (G.fZ i).Monic := by
  unfold fZ
  apply Monic.sub_of_left ((monic_X_sub_C _).pow 2)
  refine degree_C_le.trans_lt ?_
  rw [degree_pow, degree_X_sub_C]
  norm_num

theorem lift_H_monic (h : G.Ok W) : G.H.Monic :=
  (h.F_monic.pow _).mul (monic_prod_of_monic _ _ fun i _ => lift_fZ_monic i)

theorem lift_H_dvd (h : G.Ok W) : G.H ∣ G.F ^ G.m := by
  have hF2 : G.F2 ∣ G.F := by
    rw [h.F_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  calc G.H = G.F ^ (2 * G.k) * G.F2 := rfl
    _ ∣ G.F ^ (2 * G.k) * G.F := mul_dvd_mul_left _ hF2
    _ = G.F ^ (2 * G.k + 1) := (pow_succ _ _).symm
    _ ∣ G.F ^ G.m := pow_dvd_pow _ (by unfold k m; omega)

theorem lift_div (h : G.Ok W) {p : Polynomial ℤ} (hp : G.F ∣ p) : G.F * (p /ₘ G.F) = p := by
  have e := modByMonic_add_div p G.F
  rw [(modByMonic_eq_zero_iff_dvd h.F_monic).2 hp, zero_add] at e
  exact e

/-- `nu` is the `n` of (local24). -/
theorem lift_nu (h : G.Ok W) (w : List (Fin 3)) :
    G.data.orb w = (fun j => ![G.α, G.β, G.γ] j + G.S * G.nu w j) ∧
      ∀ j, G.S ∣ G.nu w j - (((wmat w).map (evABC G.α G.β G.γ)) *ᵥ ![0, 0, 1]) j := by
  obtain ⟨n, hn, hloc⟩ :=
    local24 G.α G.β G.γ G.S G.K G.a G.b G.c h.cong_K h.cong_a h.cong_b h.cong_c w
  have e : G.data.orb w = act G.K G.a G.b G.c w ![G.α, G.β, G.γ + G.S] := rfl
  have hnu : ∀ j, G.nu w j = n j := by
    intro j
    unfold nu
    rw [e, hn]
    simp only [add_sub_cancel_left]
    exact mul_divByMonic_cancel_left (n j) (lift_S_monic h)
  refine ⟨?_, fun j => ?_⟩
  · rw [e, hn]
    funext j
    rw [hnu]
  · rw [hnu]
    exact hloc j

theorem lift_orb (h : G.Ok W) (w : List (Fin 3)) :
    G.data.orb w = fun j => ![G.α, G.β, G.γ] j + G.S * G.nu w j :=
  (lift_nu h w).1

theorem lift_loc (h : G.Ok W) (w : List (Fin 3)) (j : Fin 3) :
    G.F ^ G.m ∣ G.nu w j
      - ((evABC G.α G.β G.γ).mapMatrix (wmat w) *ᵥ ![0, 0, 1]) j :=
  (lift_nu h w).2 j

theorem lift_scale (h : G.Ok W) : (G.M : Polynomial ℚ) * C (1 / (G.M : ℚ)) = 1 := by
  have hM : (G.M : ℚ) ≠ 0 := by
    have : 0 < G.M := Nat.mul_pos h.cst_pos (Nat.mul_pos (by norm_num) h.e2_pos)
    exact_mod_cast this.ne'
  rw [← map_natCast C, ← C_mul, mul_one_div_cancel hM, C_1]

theorem lift_Mz : toQ G.Mz = (G.M : Polynomial ℚ) := by
  simp [Mz]

theorem lift_cne (h : G.Ok W) (j : ℕ) (t : ℤ) : (G.S * G.F ^ j).eval t ≠ 0 := by
  rw [eval_mul, eval_pow]
  unfold S
  rw [eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (h.F_root t)) (pow_ne_zero _ (h.F_root t))

/-- The hypotheses of lift25 for the construction. -/
def liftHyp (h : G.Ok W) : LiftHyp G.data where
  F := G.F
  m := G.m
  FX := G.F ^ G.k
  FY := G.F ^ (G.k + 1)
  H := G.H
  FX_monic := h.F_monic.pow _
  FY_monic := h.F_monic.pow _
  H_monic := lift_H_monic h
  cX_eq := rfl
  cY_eq := rfl
  FX_dvd := pow_dvd_pow _ (by unfold k m; omega)
  FY_dvd := pow_dvd_pow _ (by unfold k m; omega)
  H_dvd := lift_H_dvd h
  M := G.M
  M_pos := Nat.mul_pos h.cst_pos (Nat.mul_pos (by norm_num) h.e2_pos)
  g0 := G.g0
  ge := G.ge
  gx := G.gx
  gy := G.gy
  w0_eq := by
    show (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ (G.Mz * G.γ + G.S * G.g0) - toQ G.γ)
      = toQ (G.S * G.g0)
    have e1 := lift_scale h
    simp only [Polynomial.map_add, Polynomial.map_mul, lift_Mz]
    linear_combination ((G.M : Polynomial ℚ) * toQ G.γ + toQ G.S * toQ G.g0) * e1
  we_eq := by
    show (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ (G.S * G.ge)) = toQ (G.S * G.ge)
    linear_combination toQ (G.S * G.ge) * lift_scale h
  wx_eq := by
    show (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ (G.S * G.F ^ G.k * G.gx))
      = toQ (G.S * G.F ^ G.k * G.gx)
    linear_combination toQ (G.S * G.F ^ G.k * G.gx) * lift_scale h
  wy_eq := by
    show (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ (G.S * G.F ^ (G.k + 1) * G.gy))
      = toQ (G.S * G.F ^ (G.k + 1) * G.gy)
    linear_combination toQ (G.S * G.F ^ (G.k + 1) * G.gy) * lift_scale h
  wz_eq := by
    show (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ (G.S * G.H)) = toQ (G.S * G.H)
    linear_combination toQ (G.S * G.H) * lift_scale h
  ν := G.nu
  orb_eq := by
    intro w
    rw [lift_orb h w]
    funext j
    fin_cases j <;> rfl
  y := ![G.α /ₘ G.F, G.β /ₘ G.F, G.γ /ₘ G.F]
  φ := evABC G.α G.β G.γ
  φX := by
    intro i
    simp only [evABC, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    fin_cases i
    · exact (lift_div h h.Fα).symm
    · exact (lift_div h h.Fβ).symm
    · exact (lift_div h h.Fγ).symm
  v0 := ![0, 0, 1]
  loc := lift_loc h
  cX_ne := lift_cne h G.k
  cY_ne := lift_cne h (G.k + 1)

/-- The carry polynomial of `liftHyp` is `cst * Qb`. -/
theorem liftHyp_Q (h : G.Ok W) (e : ℕ) (w : List (Fin 3)) :
    (G.liftHyp h).Q e w = C (G.cst : ℤ) * G.Qb e w := by
  show C ((G.M : ℕ) : ℤ) * G.nu w 2 - G.g0 - C (e : ℤ) * G.ge - G.gx * G.nu w 0
      - G.gy * G.nu w 1 = _
  unfold M g0 ge gx gy Qb
  rw [show ((G.cst * (2 * G.e2) : ℕ) : ℤ) = (G.cst : ℤ) * (2 * (G.e2 : ℤ)) by push_cast; ring,
    C_mul]
  ring

end

end Cfg

end SurfaceCore
