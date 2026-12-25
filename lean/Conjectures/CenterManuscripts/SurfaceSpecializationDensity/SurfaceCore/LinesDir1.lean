import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesCfg

/-!
Direction (1) of Lemma lines24: forms passing all tests give a rational circuit solution
with bounded denominators.
-/

namespace SurfaceCore

open MvPolynomial

namespace LCfg

noncomputable section

variable (C : LCfg)

theorem val_lin (r b : ℤ) (α β c0 c1 : ℚ) (p q : P3) (e : ℕ) :
    (⟨r, b, false, α, β, c0, c1⟩ : Test).val p q e =
      α * ((eval ![r, b ^ 2, 1] p : ℤ) : ℚ) + β * ((eval ![r, b ^ 2, 1] q : ℤ) : ℚ) + c0 + c1 * e := by
  simp [Test.val, Test.pt]

theorem homog_td {p : P3} {n : ℕ} (hp : p.IsHomogeneous n) : p.totalDegree ≤ n := by
  by_cases h0 : p = 0
  · simp [h0]
  · exact (hp.totalDegree h0).le

theorem dir1 (e : ℕ) (p q : P3) (hp : p.IsHomogeneous C.d) (hq : q.IsHomogeneous (C.d + 1))
    (hT : ∀ τ ∈ C.tests, τ.val p q e = 0) :
    ∃ x : Fin C.n → ℚ, (∀ g ∈ C.gs, g.holds x) ∧ x C.pin = e ∧
      ∀ w, ∃ z : ℤ, ((C.Bs * ∏ i ∈ C.R, C.om i : ℤ) : ℚ) * x w = z := by
  -- vanishing of p
  have hvp : ∀ i h, i ≤ C.d → h ≤ C.d → i ≠ h → eval (ipt i h) p = 0 := by
    intro i h hi hh hih
    have := hT ⟨mh i + mh h, bb i h, false, 1, 0, 0, 0⟩ (by
      simp only [tests, List.mem_append, tP, List.mem_map, Finset.mem_toList, Finset.mem_filter,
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
  have hq0 : ∀ l < C.d + 2, eval ![3 * (l : ℤ) + 2, 0, 1] q = 0 := by
    intro l hl
    have := hT ⟨3 * (l : ℤ) + 2, 0, false, 0, 1, 0, 0⟩ (by
      simp only [tests, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)))))
    rw [val_lin] at this
    simpa using this
  have hvq : ∀ j h, j ∈ C.J → h ∈ C.J → j ≠ h → eval (ipt j h) q = 0 := by
    intro j h hj hh hjh
    have := hT ⟨mh j + mh h, bb j h, false, 0, 1, 0, 0⟩ (by
      simp only [tests, List.mem_append, tQ, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(j, h), ⟨⟨hj, hh⟩, hjh⟩, rfl⟩)))
    rw [val_lin, pt_ipt] at this
    simpa using this
  have hab : ∀ j, ∃ ab : ℤ × ℤ, j ∈ C.J → ∀ i, eval (ipt i j) q =
      mh i * C.ps' i j * (ab.1 * (mh i + mh j) + ab.2) := by
    intro j
    by_cases hj : j ∈ C.J
    · obtain ⟨a, b, hab⟩ := read_op C.d q (homog_td hq) C.J C.J_card j hj hq0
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
          (C.Kq w.val (C.opl u)) ∈ C.tests →
        f.ev ((c w.val : ℚ) / (C.Bs * C.om w.val)) =
          lam * (((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) + (ab (C.opl u)).2 : ℤ) /
            (C.Bs * mh (C.opl u) * C.ps (C.opl u)) : ℚ) := by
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
      have e2 : ((mh w.val * C.ps' w.val (C.opl u) * ((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) +
          (ab (C.opl u)).2) : ℤ) : ℚ) / C.Kq w.val (C.opl u) =
          (((ab (C.opl u)).1 * (mh w.val + mh (C.opl u)) + (ab (C.opl u)).2 : ℤ) /
            (C.Bs * mh (C.opl u) * C.ps (C.opl u)) : ℚ) := by
        unfold Kq; push_cast; field_simp
      rw [e1, e2] at h1
      linarith
    have m1 : C.gTests u ⊆ C.tests := by
      intro τ hτ
      simp only [tests, List.mem_append, tG, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨u, hτ⟩)
    have r1 := read g.i1 g.f1 (mh g.i2.val - mh g.i3.val) (m1 (by unfold gTests; simp [g]))
    have r2 := read g.i2 g.f2 (mh g.i3.val - mh g.i1.val) (m1 (by unfold gTests; simp [g]))
    have r3 := read g.i3 g.f3 (mh g.i1.val - mh g.i2.val) (m1 (by unfold gTests; simp [g]))
    simp only [Gate.holds]
    rw [r1, r2, r3]
    push_cast
    ring
  · -- the pin
    have hpin := hT C.tPin (by simp [tests])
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

end LCfg

end SurfaceCore
