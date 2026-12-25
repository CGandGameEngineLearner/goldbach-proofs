import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstProps
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstLift
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstExists
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstFibre
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.EncodeFwd
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.EncodeRev
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.MainCompare
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftFinal
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.WordsMain

/-!
Manuscript Thm 2.1 (th:cubic24): assembly.

`exists_cfg` builds a configuration satisfying `Cfg.Ok W`; `Cfg.good` checks every field of
`Data.Good W` for `G.data`.
-/

namespace SurfaceCore

namespace Cfg

variable {G : Cfg} {W : ℕ → Prop}

theorem good (h : G.Ok W) : G.data.Good W := by
  have hencode : ∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc G.data.P ℤ e x y z := by
    intro e
    refine ⟨encode_mp_of (G := G) (h := h) (fun w e p q hp hq Xq Yq hX hY hw1 i =>
        compare h w e p q hp hq Xq Yq hX hY hw1 i) e, ?_⟩
    exact encode_mpr_of (G := G) (h := h) (fun w e p q hp hq X Y hX hY hw1 i hd =>
      (compare h w e p q hp hq X Y hX hY hw1 i).mp hd) e
  have horbit := good_orbit (G := G) (h := h)
  exact
    { deg3 := good_deg3 (G := G) (h := h)
      encode := hencode
      integral := good_integral (G := G) (h := h)
      q_ne := good_q_ne (G := G) (h := h)
      P_eq := good_P_eq (G := G) (h := h)
      orbit := horbit
      long_words := (liftHyp h).long_words_of W (start_of G.data W hencode horbit)
      lift := (liftHyp h).lift_of
      fibre := good_fibre_of (G := G) (h := h) (fun w e p q hp hq X0 Y0 hX hY hw1 i hv =>
        (compare h w e p q hp hq X0 Y0 hX hY hw1 i).mpr hv)
      cX_ne := good_cX_ne (G := G) (h := h)
      cY_ne := good_cY_ne (G := G) (h := h)
      wz_ne := good_wz_ne (G := G) (h := h)
      α_pos := good_α_pos (G := G) (h := h)
      β_pos := good_β_pos (G := G) (h := h)
      γ_pos := good_γ_pos (G := G) (h := h)
      S_pos := good_S_pos (G := G) (h := h)
      growth := good_growth (G := G) (h := h)
      K_monic := good_K_monic (G := G) (h := h)
      α_monic := good_α_monic (G := G) (h := h)
      β_monic := good_β_monic (G := G) (h := h)
      γS_monic := good_γS_monic (G := G) (h := h)
      S_monic := good_S_monic (G := G) (h := h)
      F_monic := good_F_monic (G := G) (h := h)
      F_deg := good_F_deg (G := G) (h := h)
      F_root := good_F_root (G := G) (h := h)
      gap_a := good_gap_a (G := G) (h := h)
      gap_b := good_gap_b (G := G) (h := h)
      gap_c := good_gap_c (G := G) (h := h)
      gap_K := good_gap_K (G := G) (h := h)
      α_lt := good_α_lt (G := G) (h := h)
      β_lt := good_β_lt (G := G) (h := h)
      γ_lt := good_γ_lt (G := G) (h := h)
      cX_lt := good_cX_lt (G := G) (h := h)
      cY_lt := good_cY_lt (G := G) (h := h)
      cX_lc := good_cX_lc (G := G) (h := h)
      cY_lc := good_cY_lc (G := G) (h := h)
      wz_lc := good_wz_lc (G := G) (h := h)
      wz_lt := good_wz_lt (G := G) (h := h)
      cong_K := good_cong_K (G := G) (h := h)
      cong_a := good_cong_a (G := G) (h := h)
      cong_b := good_cong_b (G := G) (h := h)
      cong_c := good_cong_c (G := G) (h := h)
      cong_fwd := good_cong_fwd (G := G) (h := h) }

end Cfg

/-- Manuscript Thm 2.1, without hypotheses. -/
theorem thm21 : Thm21 := by
  intro W hW
  obtain ⟨G, h⟩ := exists_cfg W hW
  exact ⟨G.data, Cfg.good h⟩

end SurfaceCore
