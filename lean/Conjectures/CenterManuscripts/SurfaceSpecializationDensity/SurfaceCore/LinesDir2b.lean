import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDir2

/-!
Direction (2) of Lemma lines24, assembled.
-/

namespace SurfaceCore

open MvPolynomial

namespace LCfg

noncomputable section

variable (C : LCfg)

theorem lpoly_homog (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) : (C.lpoly xZ u).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ 0).add (isHomogeneous_C_mul_X _ 2)

theorem pF_homog (xZ : Fin C.n → ℤ) : (C.pF xZ).IsHomogeneous C.d := by
  have := (isHomogeneous_C (Fin 3) C.Lc).mul (sum_Hf_homog C.R (fun i => C.Dd * C.xW xZ i) C.d
    (fun i hi => by rw [Finset.card_erase_of_mem hi]; simp [R]))
  simpa [pF] using this

theorem qF_homog (xZ : Fin C.n → ℤ) : (C.qF xZ).IsHomogeneous (C.d + 1) := by
  have hs : (∑ u : Fin C.gs.length, C.lpoly xZ u * Hf C.J (C.opl u)).IsHomogeneous C.d := by
    refine IsHomogeneous.sum _ _ _ (fun u _ => ?_)
    have := (C.lpoly_homog xZ u).mul (Hf_homog C.J (C.opl u))
    rwa [Finset.card_erase_of_mem (C.opl_mem u), C.J_card,
      show 1 + (C.d - 1) = C.d by have := C.hd; omega] at this
  have := (isHomogeneous_C (Fin 3) C.Lc).mul ((isHomogeneous_X ℤ (1 : Fin 3)).mul hs)
  rw [qF]
  convert this using 1
  omega

theorem pF_dvd (xZ : Fin C.n → ℤ) (s : Fin 3 →₀ ℕ) : C.Lc ∣ (C.pF xZ).coeff s := by
  rw [pF, coeff_C_mul]; exact dvd_mul_right _ _

theorem qF_dvd (xZ : Fin C.n → ℤ) (s : Fin 3 →₀ ℕ) : C.Lc ∣ (C.qF xZ).coeff s := by
  rw [qF, coeff_C_mul]; exact dvd_mul_right _ _

theorem qF_coeff0 (xZ : Fin C.n → ℤ) : (C.qF xZ).coeff (Finsupp.single 0 (C.d + 1)) = 0 := by
  rw [qF, coeff_C_mul, coeff_X_mul']
  simp

theorem dir2 (e : ℕ) (xZ : Fin C.n → ℤ) (hg : ∀ g ∈ C.gs, g.holds (fun i => (xZ i : ℚ)))
    (hpin : xZ C.pin = e) : ∀ τ ∈ C.tests, τ.val (C.pF xZ) (C.qF xZ) e = 0 := by
  intro τ hτ
  simp only [tests, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · simp only [tP, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := h
    rw [val_lin, pt_ipt, pF, map_mul, sum_Hf_zero _ _ _ _ ha hb hab]
    simp
  · simp only [tQ0, List.mem_map, List.mem_range] at h
    obtain ⟨l, -, rfl⟩ := h
    rw [val_lin, qF]
    simp
  · simp only [tQ, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := h
    rw [val_lin, pt_ipt, qF, map_mul, map_mul, map_sum]
    rw [Finset.sum_eq_zero (fun u _ => by rw [map_mul, Hf_zero _ _ _ ha hb hab, mul_zero])]
    simp
  · simp only [tG, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨u, hu⟩ := h
    exact C.gate_test xZ hg u e τ hu
  · have hjR : C.aux ∉ C.R := by rw [C.mem_R]; unfold aux; omega
    have hw : C.pin.val ∈ C.R := C.mem_R.mpr (by have := C.pin.isLt; have := C.hn; omega)
    rw [tPin, val_lin, pt_ipt, C.pF_eval xZ _ _ hw]
    have hx : C.xW xZ C.pin.val = e := by simp [xW, hpin]
    rw [hx]
    have hBs := C.Bs_ne
    have hom := C.om_ne C.pin.val
    have hpi := C.pi_ne C.pin.val C.aux hjR
    unfold Kp
    push_cast
    field_simp
    ring

end

end LCfg

end SurfaceCore
