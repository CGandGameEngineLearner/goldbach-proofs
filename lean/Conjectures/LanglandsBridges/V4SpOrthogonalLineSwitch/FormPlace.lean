import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Form

namespace OL

private theorem moveAux {k J : Type} [Field k] [CharZero k]
    (F : LinearMap.BilinForm k (J → k)) (hs : F.IsSymm)
    (y x : J → k) (hy : F y y = 1) (hx : F x x = 1) (hne : 1 - F y x ≠ 0) :
    ∃ E : (J → k) ≃ₗ[k] (J → k), E y = x ∧ ∀ v w, F (E v) (E w) = F v w := by
  let z := y - x
  let d := 1 - F y x
  have hd : d ≠ 0 := hne
  have hzy : F z y = d := by
    dsimp [z,d]
    rw [map_sub, LinearMap.sub_apply, hy, hs.eq x y]
  have hzz : F z z = d+d := by
    change F z (y - x) = _
    rw [map_sub, hzy]
    have hzx : F z x = F y x - 1 := by
      unfold z
      rw [map_sub, LinearMap.sub_apply, hx]
    rw [hzx]
    unfold d
    ring
  let H : Module.End k (J → k) := LinearMap.id - (d⁻¹ • F z).smulRight z
  have hH (u : J → k) : H u = u - (d⁻¹ * F z u) • z := rfl
  have hi : Function.Involutive H := by
    intro u
    have hf : F z (H u) = -F z u := by
      rw [hH, map_sub, map_smul, smul_eq_mul, hzz]
      field_simp
      <;> ring
    rw [hH (H u), hf, hH, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  refine ⟨LinearEquiv.ofInvolutive H hi, ?_, ?_⟩
  · change H y = x
    rw [hH, hzy, inv_mul_cancel₀ hd, one_smul]
    exact sub_sub_cancel y x
  · intro v w
    change F (H v) (H w) = _
    simp only [hH, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hzz, hs.eq v z]
    field_simp
    <;> ring

private theorem move {k J : Type} [Field k] [CharZero k]
    (F : LinearMap.BilinForm k (J → k)) (hs : F.IsSymm)
    (y x : J → k) (hy : F y y = 1) (hx : F x x = 1) :
    ∃ E : (J → k) ≃ₗ[k] (J → k), E y = x ∧ ∀ v w, F (E v) (E w) = F v w := by
  by_cases h : 1 - F y x = 0
  · have hne : 1 - F y (-x) ≠ 0 := by
      rw [map_neg, ← sub_eq_zero.mp h]
      norm_num
    obtain ⟨E,hE,hf⟩ := moveAux F hs y (-x) hy (by simp [hx]) hne
    refine ⟨E.trans (LinearEquiv.neg k), ?_, ?_⟩
    · change -(E y) = x
      rw [hE, neg_neg]
    · intro v w
      change F (-(E v)) (-(E w)) = _
      simp [hf]
  · exact moveAux F hs y x hy hx h

theorem place {k L J : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (B : Matrix L L k) (D : Matrix J J k)
    (h : Fintype.card L = Fintype.card J) (hB : IsUnit B) (hb : B.transpose = B)
    (hD : IsUnit D) (hd : D.transpose = D)
    (i : L) (hi : B i i = 1) (x : J → k) (hx : dotProduct x (D.mulVec x) = 1) :
    ∃ (T : Matrix J L k) (U : Matrix L J k),
      T * U = 1 ∧ U * T = 1 ∧ T.transpose * D * T = B ∧ T.col i = x := by
  obtain ⟨F,hf⟩ := isoLinear B D h hB hb hD hd
  have hsD := Matrix.isSymm_toBilin'_iff_isSymm.mpr (show D.IsSymm from hd)
  let y := F (Pi.single i 1)
  have hy : D.toBilin' y y = 1 := by unfold y; rw [hf, Matrix.toBilin'_single, hi]
  obtain ⟨E,hE,hfE⟩ := move D.toBilin' hsD y x hy (by rw [Matrix.toBilin'_apply']; exact hx)
  let G := F.trans E
  have hg : ∀ u v, D.toBilin' (G u) (G v) = B.toBilin' u v :=
    fun u v => (hfE _ _).trans (hf u v)
  have hm := matic B D G hg
  refine ⟨G.toLinearMap.toMatrix',G.symm.toLinearMap.toMatrix',hm.1,hm.2.1,hm.2.2,?_⟩
  funext j
  change G.toLinearMap.toMatrix' j i = x j
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hE j

end OL
