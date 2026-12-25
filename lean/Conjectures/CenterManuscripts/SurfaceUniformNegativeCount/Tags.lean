import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Orbit

namespace SGrid
open Filter Topology Polynomial SIO
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap
variable {D : Data} {X : Aux D} {T : ℂ} {e C2 : ℕ}

def Tag (X : Aux D) (T : ℂ) (e : ℕ) (w : Word) (x y z : ℂ) :=
  ev D.α T + ev D.cX T * x = ev (D.orb w 0) T ∧
  ev D.β T + ev D.cY T * y = ev (D.orb w 1) T ∧
  wnumC X T e x y z = (X.M : ℂ) * ev (D.orb w 2) T

lemma tag_unique (B : BigC D X C2 T) {w : Word} {x y z u v r : ℂ}
    (h : Tag X T e w x y z) (h' : Tag X T e w u v r) : x = u ∧ y = v ∧ z = r := by
  have hd := B.g7
  have hx : ev D.cX T ≠ 0 := fun h => hd (by simp [pden, ev_mul, h])
  have hy : ev D.cY T ≠ 0 := fun h => hd (by simp [pden, ev_mul, h])
  have hz : ev X.Wz T ≠ 0 := fun h => hd (by simp [pden, ev_mul, h])
  have he := mul_left_cancel₀ hx (add_left_cancel (h.1.trans h'.1.symm))
  have he' := mul_left_cancel₀ hy (add_left_cancel (h.2.1.trans h'.2.1.symm))
  subst u v
  exact ⟨rfl,rfl,sub_left_inj.mp (mul_left_cancel₀ hz
    (add_left_cancel (h.2.2.trans h'.2.2.symm)))⟩

lemma tag_inj (B : BigC D X C2 T) {w u : Word} (hw : Reduced w) (hu : Reduced u) {x y z : ℂ}
    (h : Tag X T e w x y z) (h' : Tag X T e u x y z) : w = u := by
  apply orbit_inj (growth B) hw hu
  rw [← orbC, ← orbC]
  funext i
  fin_cases i
  · exact h.1.symm.trans h'.1
  · exact h.2.1.symm.trans h'.2.1
  · exact mul_left_cancel₀ (show (X.M : ℂ) ≠ 0 by exact_mod_cast X.Mpos.ne')
      (h.2.2.symm.trans h'.2.2)

lemma tag_zero {w : Word} {x y z : ℂ} (h : Tag X T e w x y z) :
    evPC (pdOf X).P T e x y z = 0 := by
  rw [evPC_pd, h.1, h.2.1, h.2.2, Gp_cub]
  have he : ![ev (D.orb w 0) T, ev (D.orb w 1) T, ev (D.orb w 2) T] =
      fun i => ev (D.orb w i) T := by funext i; fin_cases i <;> rfl
  rw [he, orbC, SurfaceDigitLength.cub_act, kappaC, sub_self, mul_zero]

def LiftOK (L : LiftHyp D) (C r : ℕ) : Prop :=
  ∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ), IsO q t →
      (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
      ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
      ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w

-- Portions adapted from jiazhenz026, SurfaceImaginaryOrders, commit 7db68c92 (Apache-2.0).

set_option maxHeartbeats 2000000 in
theorem word_info {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) (L : LiftHyp D)
    (hc : Compat D X L) {C r : ℕ} (hlift : LiftOK L C r)
    {q : Qd} {T : ℂ} (hTO : IsO q T) (B : BigC D X C2 T) (e : ℕ) (he : (e : ℝ) ≤ ‖T‖)
    (x y z : ℂ) (hx : IsO q x) (hy : IsO q y) (hz : IsO q z)
    (h0 : evPC (pdOf X).P T e x y z = 0) :

    ∃ w : Word, Reduced w ∧ Tag X T e w x y z ∧
      ((C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖T‖ → D.Exact e w) ∧
      ∀ j, ‖T‖ ^ expVec w j ≤ ‖T‖ ^ C2 * max 1 ‖z‖ := by
  obtain ⟨⟨w,hred,hu0,hv0,hw2⟩,-⟩ := soundC hD X L hc hlift hTO B e he x y z hx hy hz h0
  have heO : IsO q (e : ℂ) := IsO.natCast e
  set U := ev D.α T + ev D.cX T * x with hU
  set V := ev D.β T + ev D.cY T * y with hV
  set w' := wnumC X T e x y z with hw'
  set zu := z - T ^ X.d * (1 + e + x + y) with hzu
  have hzuO : IsO q zu := hz.sub ((hTO.pow _).mul (((IsO.one.add heO).add hx).add hy))

  have hw'W : w' = (X.M : ℂ) * ev (D.orb w 2) T := hw2
  have hS0 : ev D.S T ≠ 0 := by
    intro h; have := B.lt0; rw [h, norm_zero] at this; linarith [norm_nonneg ((X.M : ℂ) * ev D.α T)]
  have hcXe : ev D.cX T = ev D.S T * ev L.FX T := by rw [L.cX_eq, ev_mul]
  have hcYe : ev D.cY T = ev D.S T * ev L.FY T := by rw [L.cY_eq, ev_mul]
  have hW0e : ev X.W0 T = (X.M : ℂ) * ev D.γ T + ev D.S T * ev L.g0 T := by
    rw [hc.W0_eq, ev_add, ev_mul, ev_mul, ev_C]; push_cast; ring
  have hWee : ev X.We T = ev D.S T * ev L.ge T := by rw [hc.We_eq, ev_mul]
  have hWxe : ev X.Wx T = ev D.S T * ev L.FX T * ev L.gx T := by rw [hc.Wx_eq, ev_mul, ev_mul]
  have hWye : ev X.Wy T = ev D.S T * ev L.FY T * ev L.gy T := by rw [hc.Wy_eq, ev_mul, ev_mul]
  have hWze : ev X.Wz T = ev D.S T * ev L.H T := by rw [hc.Wz_eq, ev_mul]
  have hw'e : w' = (X.M : ℂ) * ev D.γ T + ev D.S T * (ev L.g0 T + ev L.ge T * e
      + ev L.FX T * ev L.gx T * x + ev L.FY T * ev L.gy T * y + ev L.H T * zu) := by
    rw [hw', wnumC, hW0e, hWee, hWxe, hWye, hWze]; ring

  refine ⟨w,hred,⟨hu0,hv0,hw2⟩,?_,?_⟩
  · intro hlt
    -- normalized coordinates
    have horb0 : ev (D.orb w 0) T = ev D.α T + ev D.S T * ev (L.ν w 0) T := by
      rw [L.orb0, ev_add, ev_mul]
    have horb1 : ev (D.orb w 1) T = ev D.β T + ev D.S T * ev (L.ν w 1) T := by
      rw [L.orb1, ev_add, ev_mul]
    have horb2 : ev (D.orb w 2) T = ev D.γ T + ev D.S T * ev (L.ν w 2) T := by
      rw [L.orb2, ev_add, ev_mul]
    have hX1 : ev L.FX T * x = ev (L.ν w 0) T := by
      apply mul_left_cancel₀ hS0
      have := hu0; rw [hU, horb0, hcXe] at this
      linear_combination this
    have hY1 : ev L.FY T * y = ev (L.ν w 1) T := by
      apply mul_left_cancel₀ hS0
      have := hv0; rw [hV, horb1, hcYe] at this
      linear_combination this
    have hZ1 : ev L.H T * zu = ev (L.Q e w) T := by
      have h2 : w' = (X.M : ℂ) * ev (D.orb w 2) T := hw'W
      rw [hw'e, horb2] at h2
      have h3 : ev D.S T * ((X.M : ℂ) * ev (L.ν w 2) T) = ev D.S T * (ev L.g0 T + ev L.ge T * e
          + ev L.FX T * ev L.gx T * x + ev L.FY T * ev L.gy T * y + ev L.H T * zu) := by
        linear_combination -h2
      have h4 := mul_left_cancel₀ hS0 h3
      simp only [LiftHyp.Q, ev_sub, ev_mul, ev_C]
      rw [← hc.M_eq]
      push_cast
      rw [← hX1, ← hY1]
      linear_combination -h4
    exact hlift q e w T hTO hlt ⟨x, hx, hX1.symm⟩ ⟨y, hy, hY1.symm⟩ ⟨zu, hzuO, hZ1.symm⟩

  · intro j
    have hT1 := B.T1
    have hz1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
    have hTC : (1 : ℝ) ≤ ‖T‖ ^ C2 := one_le_pow₀ hT1
    cases w with
    | nil =>
      rw [expVec, pow_zero]
      exact one_le_mul_of_one_le_of_one_le hTC hz1
    | cons i w'' =>
      set k0 := ‖ev D.K T‖ / 2 with hk0
      have hG := growth B
      let Wc := ev (D.orb (i :: w'') 2) T
      let p := fun j => ev (D.orb (i :: w'') j) T
      have hp : p = ![U,V,Wc] := by
        funext j
        fin_cases j
        · exact hu0.symm
        · exact hv0.symm
        · rfl
      obtain ⟨-, hdom, hgrow⟩ := growC hG w'' i hred
      rw [← orbC] at hdom hgrow
      change ∀ j, j ≠ i → k0 * ‖p j‖ ≤ ‖p i‖ at hdom
      change k0 ^ (w''.length + 1) ≤ ‖p i‖ at hgrow
      have hk1 : 1 ≤ k0 := by
        have := B.gT; linarith
      have hc4 : ‖ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T‖ ≤
          ‖ev (pc4a X) T‖ + ‖T‖ * ‖ev (pc4b X) T‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        have := mul_le_mul_of_nonneg_right he (norm_nonneg (ev (pc4b X) T))
        linarith
      have hpi1 : k0 ≤ ‖p i‖ := by
        have : k0 ≤ k0 ^ (w''.length + 1) := le_self_pow₀ hk1 (by omega)
        linarith
      have hz := zlow ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T]
        (ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T) p i k0 (by linarith) hdom
        (by fin_cases i
            · simpa using B.g31
            · simpa using B.g32
            · simpa using B.g33)
        (by simpa using B.g4)
        (by have := B.g5; linarith)
      have hid := den_identity X T e x y z U V Wc rfl rfl hw'W
      have hsum : ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 0 * p 0
          + ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 1 * p 1
          + ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 2 * p 2
          + (ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T) = ev (pden X) T * z := by
        rw [hid]; rw [hp]; rfl
      rw [hsum, norm_mul] at hz

      have hpow := powers hG _ hred j
      rw [← orbC] at hpow
      have hle : ‖p j‖ ≤ ‖p i‖ := by
        by_cases hji : j = i
        · rw [hji]
        exact (le_mul_of_one_le_left (norm_nonneg _) hk1).trans (hdom j hji)
      have h6 := B.g6
      have hzz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
      have h7 : ‖p i‖ ≤ 4 * ‖ev (pden X) T‖ * ‖z‖ := by linarith
      have h8 : 4 * ‖ev (pden X) T‖ * ‖z‖ ≤ ‖T‖ ^ C2 * max 1 ‖z‖ :=
        mul_le_mul h6 hzz (norm_nonneg _) (by positivity)

      exact (pow_le_pow_left₀ (norm_nonneg T) B.gT _).trans
        (hpow.trans (hle.trans (h7.trans h8)))

end
end SGrid
