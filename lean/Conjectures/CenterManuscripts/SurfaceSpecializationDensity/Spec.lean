import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Bridge

/-!
# `SpecData` at every integer specialization, from `SurfaceCore.Data.Good`
-/

namespace SurfaceSpecializationDensity

open MvPolynomial

section core

variable {W : ℕ → Prop} (D : SurfaceCore.Data) (hD : D.Good W)

/-- Linear part of the inverse of the forward map at `T = t`. -/
noncomputable def invL (e : ℕ) (t : ℤ) : Fin 3 → Fin 3 → ℚ :=
  let cX : ℚ := ((D.cX.eval t : ℤ) : ℚ)
  let cY : ℚ := ((D.cY.eval t : ℤ) : ℚ)
  let wx : ℚ := D.wx.eval (t : ℚ)
  let wy : ℚ := D.wy.eval (t : ℚ)
  let wz : ℚ := D.wz.eval (t : ℚ)
  let _ := e
  ![![1 / cX, 0, 0], ![0, 1 / cY, 0], ![-wx / (wz * cX), -wy / (wz * cY), 1 / wz]]

/-- Constant part of the inverse of the forward map at `T = t`. -/
noncomputable def invC (e : ℕ) (t : ℤ) : Fin 3 → ℚ :=
  let cX : ℚ := ((D.cX.eval t : ℤ) : ℚ)
  let cY : ℚ := ((D.cY.eval t : ℤ) : ℚ)
  let α : ℚ := ((D.α.eval t : ℤ) : ℚ)
  let β : ℚ := ((D.β.eval t : ℤ) : ℚ)
  let w0 : ℚ := D.w0.eval (t : ℚ)
  let we : ℚ := D.we.eval (t : ℚ)
  let wx : ℚ := D.wx.eval (t : ℚ)
  let wy : ℚ := D.wy.eval (t : ℚ)
  let wz : ℚ := D.wz.eval (t : ℚ)
  ![-α / cX, -β / cY, (-w0 - we * (e : ℚ) + wx * α / cX + wy * β / cY) / wz]

include hD in
theorem fwd_aff (e : ℕ) (t : ℤ) (q : Fin 3 → ℚ) :
    D.fwdAt t e (eval q (affPoly (invL D e t) (invC D e t) 0))
      (eval q (affPoly (invL D e t) (invC D e t) 1))
      (eval q (affPoly (invL D e t) (invC D e t) 2)) = q := by
  have hX : ((D.cX.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.cX_ne t
  have hY : ((D.cY.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.cY_ne t
  have hZ : D.wz.eval (t : ℚ) ≠ 0 := hD.wz_ne t
  funext i
  fin_cases i <;> simp [eval_affPoly, invL, invC, SurfaceCore.Data.fwdAt] <;> field_simp <;> ring

include hD in
theorem aff_fwd (e : ℕ) (t : ℤ) (x y z : ℚ) :
    (fun i => eval (D.fwdAt t e x y z) (affPoly (invL D e t) (invC D e t) i)) = ![x, y, z] := by
  have hX : ((D.cX.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.cX_ne t
  have hY : ((D.cY.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.cY_ne t
  have hZ : D.wz.eval (t : ℚ) ≠ 0 := hD.wz_ne t
  funext i
  fin_cases i <;> simp [eval_affPoly, invL, invC, SurfaceCore.Data.fwdAt] <;> field_simp <;> ring

include hD in
theorem specData_nonempty (e : ℕ) (t : ℤ) :
    Nonempty (SpecData (fun p : Fin 3 → ℚ => MvPolynomial.eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ)) ![(e : ℚ), p 0, p 1, p 2] D.P = 0)) := by
  obtain ⟨w, x, y, z, hw⟩ := hD.fibre e t
  obtain ⟨w', hred, hweq⟩ := exists_reduced D.K D.a D.b D.c w D.seed
  set s : Fin 3 → ℤ := fun i => (D.seed i).eval t with hsdef
  have hs : ∀ k, 1 ≤ s k := by
    intro k
    have h1 := hD.α_pos t
    have h2 := hD.β_pos t
    have h3 := hD.γ_pos t
    have h4 := hD.S_pos t
    fin_cases k <;> simp [hsdef, SurfaceCore.Data.seed] <;> linarith
  have hK : |D.a.eval t| + |D.b.eval t| + |D.c.eval t| + 2 * (s 0 + s 1 + s 2) + 6 < D.K.eval t := by
    have := hD.growth t
    simp [hsdef, SurfaceCore.Data.seed]
    linarith
  set q0 : Fin 3 → ℤ := fun i => (D.orb w i).eval t with hq0def
  have hq0 : q0 = SurfaceCore.act (D.K.eval t) (D.a.eval t) (D.b.eval t) (D.c.eval t) w' s := by
    have := act_map' D.K D.a D.b D.c (Polynomial.evalRingHom t) w' D.seed
    simp only [Polynomial.coe_evalRingHom] at this
    rw [hsdef, ← this, hweq]
    rfl
  have hpos : ∀ k, 1 ≤ q0 k := by
    rw [hq0]
    exact (pos_reduced _ _ _ _ s hs hK w' hred).1
  have hon : mk (D.K.eval t) (D.a.eval t) (D.b.eval t) (D.c.eval t) q0 = D.κ.eval t := by
    rw [hq0, mk_act]
    have := mk_map D.K D.a D.b D.c (Polynomial.evalRingHom t) D.seed
    simp only [Polynomial.coe_evalRingHom] at this
    rw [hsdef, ← this]
    rfl
  have hcast : (fun j => ((q0 j : ℤ) : ℚ)) = D.fwdAt t e x y z := by
    rw [hw]
    rfl
  have hint : IntPre (affPoly (invL D e t) (invC D e t)) q0 := by
    refine ⟨![x, y, z], ?_⟩
    rw [hcast, aff_fwd D hD]
    funext i
    fin_cases i <;> simp
  exact ⟨{
    K := D.K.eval t
    a := D.a.eval t
    b := D.b.eval t
    c := D.c.eval t
    κ := D.κ.eval t
    dom := dom_of_growth _ _ _ _ s hs hK
    ψ := affPoly (invL D e t) (invC D e t)
    Φ := fun p => D.fwdAt t e (p 0) (p 1) (p 2)
    hΦ := by
      intro p hp
      refine ⟨(zp_iff D hD e t p).1 hp, ?_⟩
      rw [aff_fwd D hD]
      funext i
      fin_cases i <;> rfl
    hψ := by
      intro q hq
      have h := (zp_iff D hD e t (fun i => eval q (affPoly (invL D e t) (invC D e t) i))).2
      beta_reduce at h
      rw [fwd_aff D hD] at h
      exact h hq
    d := comDen (invL D e t)
    hd := comDen_pos _
    per := fun q q' h => per_affine _ _ _ (comDen_int _) q q' h
    q0 := q0
    pos := hpos
    on := hon
    int0 := hint }⟩

end core

end SurfaceSpecializationDensity
