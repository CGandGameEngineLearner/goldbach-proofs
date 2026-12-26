import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Forms

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg
open MvPolynomial
variable (C : LCfg)
-- Based on the gate interpolation proof of SurfaceCore.LCfg.gate_test.
set_option maxHeartbeats 800000 in
theorem gate_pass (r : ℤ) (hr : r ≠ 0) (xZ : Fin C.n → ℤ) (hg : ∀ g ∈ C.gs, g.holds (fun i => (xZ i : ℚ)))
    (u : Fin C.gs.length) (e : ℕ) : ∀ τ ∈ gates C r u, τ.val (C.pF xZ) (full C r xZ) e = 0 := by
  set G := C.gd xZ u with hG
  have hsum : G.F1 + G.F2 + G.F3 = 0 := by
    have := hg _ (List.get_mem C.gs u)
    simp only [Gate.holds] at this
    rw [← qz_cast, ← qz_cast, ← qz_cast] at this
    have h' : ((qz (C.gs.get u).f1 (xZ (C.gs.get u).i1) + qz (C.gs.get u).f2 (xZ (C.gs.get u).i2) +
        qz (C.gs.get u).f3 (xZ (C.gs.get u).i3) : ℤ) : ℚ) = 0 := by push_cast; exact this
    exact_mod_cast h'
  obtain ⟨i1, i2, i3⟩ := G.interp hsum
  have hDd := C.Dd_eq xZ u
  rw [← hG] at hDd
  have hN : G.N ≠ 0 := by
    intro h; rw [h, zero_mul] at hDd; exact C.Dd_ne hDd
  have hK : C.Kg xZ u ≠ 0 := by
    intro h; rw [h, mul_zero] at hDd; exact C.Dd_ne hDd
  obtain ⟨m1, m2, m3⟩ := C.gd_mem xZ u
  have hjR : C.opl u ∉ C.R := by rw [C.mem_R]; unfold opl; omega
  have hjJ := C.opl_mem u
  -- the generic slot
  have slot : ∀ (w : ℕ) (hw : w ∈ C.R) (x : ℤ) (hx : C.xW xZ w = x) (f : Quad) (F lam : ℤ)
      (hF : qz f x = F) (hint : lam * (G.Pm * mh w + G.Pn) = F * G.N),
      (mkT (mh w + mh (C.opl u)) (bb w (C.opl u)) f (C.Kp w (C.opl u)) lam
        (den C r w (C.opl u))).val (C.pF xZ) (full C r xZ) e = 0 := by
    intro w hw x hx f F lam hF hint
    have hwJ : w ∉ C.J := by rw [C.mem_J]; rw [C.mem_R] at hw; omega
    rw [mkT_val _ _ _ _ _ _ (C.Kp_ne _ _ hjR), pt_ipt]
    have hBs := C.Bs_ne
    have hom := C.om_ne w
    have hpi := C.pi_ne w (C.opl u) hjR
    have hps := C.ps_ne (C.opl u)
    have hps' := C.ps'_ne w (C.opl u) hwJ
    have hm1 : (mh w : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
    have hm2 : (mh (C.opl u) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
    have hNq : (G.N : ℚ) ≠ 0 := by exact_mod_cast hN
    have hKq : (C.Kg xZ u : ℚ) ≠ 0 := by exact_mod_cast hK
    have e1 : ((eval (ipt w (C.opl u)) (C.pF xZ) : ℤ) : ℚ) / C.Kp w (C.opl u) = x := by
      rw [C.pF_eval xZ w _ hw, hx]
      unfold Kp; push_cast; field_simp
    have hgap : (gap w (C.opl u) : ℚ) ≠ 0 := by
      exact_mod_cast gap_ne (i := w) (j := C.opl u) (fun h => hwJ (h.symm ▸ hjJ))
    have e2 : ((eval (ipt w (C.opl u)) (full C r xZ) : ℤ) : ℚ) / den C r w (C.opl u) =
        (G.Pm * mh w + G.Pn : ℤ) / (G.N : ℚ) := by
      rw [full_gate C r xZ w u, Finset.prod_mul_distrib]
      have hq' : den C r w (C.opl u) = (C.Lc * G.N * C.Kg xZ u * (r * mh (C.opl u) * gap w (C.opl u)) *
          C.ps (C.opl u) * C.ps' w (C.opl u) : ℤ) := by
        unfold den Bs; rw [hDd]; push_cast; ring
      rw [hq']
      have hLc : (C.Lc : ℚ) ≠ 0 := by exact_mod_cast C.Lc_ne
      have : ((C.Lc * G.N * C.Kg xZ u * (r * mh (C.opl u) * gap w (C.opl u)) * C.ps (C.opl u) *
          C.ps' w (C.opl u) : ℤ) : ℚ) ≠ 0 := by
        push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hLc hNq) hKq) (mul_ne_zero (mul_ne_zero (by exact_mod_cast hr) hm2) hgap)) (by exact_mod_cast hps)) (by exact_mod_cast hps')
      rw [div_eq_div_iff this hNq]
      unfold ps ps'
      push_cast
      ring
    rw [e1, e2, ← qz_cast, hF]
    have hint' : (lam : ℚ) * (G.Pm * mh w + G.Pn) = F * G.N := by exact_mod_cast hint
    push_cast
    field_simp
    linarith
  intro τ hτ
  simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl
  · have := slot _ m1 _ (by simp [xW, G, gd]) _ G.F1 _ rfl i1
    convert this using 3 <;> simp [G, gd, GD.l1]
  · have := slot _ m2 _ (by simp [xW, G, gd]) _ G.F2 _ rfl i2
    convert this using 3 <;> simp [G, gd, GD.l2]
  · have := slot _ m3 _ (by simp [xW, G, gd]) _ G.F3 _ rfl i3
    convert this using 3 <;> simp [G, gd, GD.l3]

theorem complete (r : ℤ) (hr : r ≠ 0) (e : ℕ) (xZ : Fin C.n → ℤ) (hg : ∀ g ∈ C.gs, g.holds (fun i => (xZ i : ℚ)))
    (hpin : xZ C.pin = e) : ∀ τ ∈ trials C r, τ.val (C.pF xZ) (full C r xZ) e = 0 := by
  intro τ hτ
  simp only [trials, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · simp only [tP, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := h
    rw [val_lin, pt_ipt, pF, map_mul, sum_Hf_zero _ _ _ _ ha hb hab]
    simp
  · simp only [two,List.mem_flatMap, Finset.mem_toList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h
    obtain ⟨j,hj,h⟩ := h
    rcases h with rfl | rfl
    · have := full_two C r xZ j hj 1 (Or.inl rfl)
      norm_num at this
      rw [val_lin,this];simp
    · have := full_two C r xZ j hj 5 (Or.inr rfl)
      norm_num at this
      rw [val_lin,this];simp
  · simp only [tQ, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := h
    rw [val_lin, pt_ipt, readForm]
    rw [Finset.sum_eq_zero (fun u _ => by rw [term, map_mul, Hf_zero _ _ _ ha hb hab, mul_zero,mul_zero])]
    simp
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨u, hu⟩ := h
    exact gate_pass C r hr xZ hg u e τ hu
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
end SFP
