import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.TwoPoints

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg
open MvPolynomial
variable (C : LCfg)
-- Adapted from SurfaceCore.LCfg.dir1 with two auxiliary points per gate.
set_option maxHeartbeats 1000000 in
theorem sound (r : ℤ) (hr : r ≠ 0) (e : ℕ) (p q : P3) (hp : p.IsHomogeneous C.d) (hq : q.IsHomogeneous (C.d + 2))
    (hT : ∀ τ ∈ trials C r, τ.val p q e = 0) :
    ∃ x : Fin C.n → ℚ, (∀ g ∈ C.gs, g.holds x) ∧ x C.pin = e ∧
      ∀ w, ∃ z : ℤ, ((C.Bs * ∏ i ∈ C.R, C.om i : ℤ) : ℚ) * x w = z := by
  -- vanishing of p
  have hvp : ∀ i h, i ≤ C.d → h ≤ C.d → i ≠ h → eval (ipt i h) p = 0 := by
    intro i h hi hh hih
    have := hT ⟨mh i + mh h, bb i h, false, 1, 0, 0, 0⟩ (by
      simp only [trials, List.mem_append, tP, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_product]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, h), ⟨⟨C.mem_R.mpr hi, C.mem_R.mpr hh⟩, hih⟩, rfl⟩))))
    rw [val_lin, pt_ipt] at this
    simp at this
    exact this
  have hc : ∀ i, ∃ c : ℤ, i ≤ C.d → ∀ j, eval (ipt i j) p = c * C.pi' i j := by
    intro i
    by_cases hi : i ≤ C.d
    · obtain ⟨c, hc⟩ := read_wire C.d p (homog_td hp) i hi (fun h hh hne => hvp i h hi hh (Ne.symm hne))
      exact ⟨c, fun _ j => hc j⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  -- vanishing of q
  have hTwo : ∀ τ ∈ two C, τ.val p q e = 0 := fun τ h => hT τ (by
    simp only [trials,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hvq : ∀ j h, j ∈ C.J → h ∈ C.J → j ≠ h → eval (ipt j h) q = 0 := by
    intro j h hj hh hjh
    have := hT ⟨mh j + mh h, bb j h, false, 0, 1, 0, 0⟩ (by
      simp only [trials, List.mem_append, tQ, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(j, h), ⟨⟨hj, hh⟩, hjh⟩, rfl⟩)))
    rw [val_lin, pt_ipt] at this
    simpa using this
  have hab : ∀ j, ∃ ab : ℤ × ℤ, j ∈ C.J → ∀ i, eval (ipt i j) q =
      gap i j * C.ps' i j * (ab.1 * (mh i + mh j) + ab.2) := by
    intro j
    by_cases hj : j ∈ C.J
    · obtain ⟨a, b, hab⟩ := read2 C.d q (homog_td hq) C.J C.J_card j hj
        (by have := hTwo ⟨2 * mh j,mh j,false,0,1,0,0⟩
              (List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr hj,by simp⟩)
            rw [val_lin] at this; simpa using this)
        (by have := hTwo ⟨26 * mh j,5 * mh j,false,0,1,0,0⟩
              (List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr hj,by simp⟩)
            rw [val_lin] at this; simpa using this)
        (fun h hh hne => hvq j h hj hh (Ne.symm hne))
      exact ⟨(a, b), fun _ i => hab i⟩
    · exact ⟨(0, 0), fun h => absurd h hj⟩
  choose ab hab using hab
  -- the solution
  refine ⟨fun w => (c w.val : ℚ) / (C.Bs * C.om w.val), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, rfl⟩ := List.get_of_mem hg
    set g := C.gs.get u
    have hu : u.val < C.d := lt_of_lt_of_le u.isLt C.hg
    have hjJ : C.opl u ∈ C.J := C.mem_J.mpr ⟨by unfold opl; omega, by unfold opl; omega⟩
    have hjR : C.opl u ∉ C.R := by rw [C.mem_R]; unfold opl; omega
    have hwR : ∀ w : Fin C.n, w.val ∉ C.J := fun w => by
      rw [C.mem_J]; have := w.isLt; have := C.hn; omega
    have hw : ∀ w : Fin C.n, w.val ≤ C.d := fun w => by have := w.isLt; have := C.hn; omega
    -- reading at a gate test
    have read : ∀ (w : Fin C.n) (f : Quad) (lam : ℚ),
        mkT (mh w.val + mh (C.opl u)) (bb w.val (C.opl u)) f (C.Kp w.val (C.opl u)) lam
          (den C r w.val (C.opl u)) ∈ trials C r →
        f.ev ((c w.val : ℚ) / (C.Bs * C.om w.val)) =
          lam * (((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) + (ab (C.opl u)).2 : ℤ) /
            (C.Bs * (r * mh (C.opl u) : ℤ) * C.ps (C.opl u)) : ℚ) := by
      intro w f lam hmem
      have h1 := (mkT_val _ _ f _ lam _ (C.Kp_ne _ _ hjR) p q e).mp (hT _ hmem)
      rw [pt_ipt, hc w.val (hw w), hab (C.opl u) hjJ] at h1
      have hpi := C.pi_ne w.val (C.opl u) hjR
      have hps' := C.ps'_ne w.val (C.opl u) (hwR w)
      have hBs := C.Bs_ne
      have hom := C.om_ne w.val
      have hps := C.ps_ne (C.opl u)
      have hm1 : (mh w.val : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
      have hm2 : (mh (C.opl u) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
      have e1 : ((c w.val * C.pi' w.val (C.opl u) : ℤ) : ℚ) / C.Kp w.val (C.opl u) =
          (c w.val : ℚ) / (C.Bs * C.om w.val) := by
        unfold Kp; push_cast; field_simp
      have hgap : (gap w.val (C.opl u) : ℚ) ≠ 0 := by
        exact_mod_cast gap_ne (i := w.val) (j := C.opl u) (fun h => hwR w (h.symm ▸ hjJ))
      have e2 : ((gap w.val (C.opl u) * C.ps' w.val (C.opl u) * ((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) +
          (ab (C.opl u)).2) : ℤ) : ℚ) / den C r w.val (C.opl u) =
          (((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) + (ab (C.opl u)).2 : ℤ) /
            (C.Bs * (r * mh (C.opl u) : ℤ) * C.ps (C.opl u)) : ℚ) := by
        unfold den; push_cast; field_simp
      rw [e1, e2] at h1
      linarith
    have m1 : gates C r u ⊆ trials C r := by
      intro τ hτ
      simp only [trials, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨u, hτ⟩)
    have r1 := read g.i1 g.f1 (mh g.i2.val - mh g.i3.val) (m1 (by unfold gates; simp [g]))
    have r2 := read g.i2 g.f2 (mh g.i3.val - mh g.i1.val) (m1 (by unfold gates; simp [g]))
    have r3 := read g.i3 g.f3 (mh g.i1.val - mh g.i2.val) (m1 (by unfold gates; simp [g]))
    simp only [Gate.holds]
    rw [r1, r2, r3]
    push_cast
    ring
  · -- the pin
    have hpin := hT C.tPin (by simp [trials])
    have hjR : C.aux ∉ C.R := by rw [C.mem_R]; unfold aux; omega
    have hw : C.pin.val ≤ C.d := by have := C.pin.isLt; have := C.hn; omega
    rw [tPin, val_lin, pt_ipt, hc _ hw] at hpin
    have hpi := C.pi_ne C.pin.val C.aux hjR
    have hBs := C.Bs_ne
    have hom := C.om_ne C.pin.val
    simp only at hpin ⊢
    unfold Kp at hpin
    push_cast at hpin
    field_simp at hpin
    field_simp
    linarith
  · intro w
    have hw : w.val ∈ C.R := C.mem_R.mpr (by have := w.isLt; have := C.hn; omega)
    refine ⟨c w.val * ∏ i ∈ C.R.erase w.val, C.om i, ?_⟩
    have hBs := C.Bs_ne
    have hom := C.om_ne w.val
    rw [← Finset.mul_prod_erase _ _ hw]
    push_cast
    field_simp

end
end SFP
