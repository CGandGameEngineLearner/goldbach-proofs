import Mathlib

namespace OL

theorem isoLinear {k L J : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (B : Matrix L L k) (D : Matrix J J k)
    (h : Fintype.card L = Fintype.card J) (hB : IsUnit B) (hb : B.transpose = B)
    (hD : IsUnit D) (hd : D.transpose = D) :
    ∃ F : (L → k) ≃ₗ[k] (J → k), ∀ u v, D.toBilin' (F u) (F v) = B.toBilin' u v := by
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  have hsB := Matrix.isSymm_toBilin'_iff_isSymm.mpr (show B.IsSymm from hb)
  have hsD := Matrix.isSymm_toBilin'_iff_isSymm.mpr (show D.IsSymm from hd)
  have hmB : QuadraticMap.associatedHom k B.toBilin'.toQuadraticMap = B.toBilin' :=
    QuadraticMap.associated_left_inverse k hsB.eq
  have hmD : QuadraticMap.associatedHom k D.toBilin'.toQuadraticMap = D.toBilin' :=
    QuadraticMap.associated_left_inverse k hsD.eq
  have hnB : (QuadraticMap.associatedHom k B.toBilin'.toQuadraticMap).SeparatingLeft := by
    rw [hmB]
    exact (Matrix.nondegenerate_toBilin'_iff.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero)).1
  have hnD : (QuadraticMap.associatedHom k D.toBilin'.toQuadraticMap).SeparatingLeft := by
    rw [hmD]
    exact (Matrix.nondegenerate_toBilin'_iff.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det D).mp hD).ne_zero)).1
  have hqB := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed _ hnB
  have hqD := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed _ hnD
  have hr : Module.finrank k (L → k) = Module.finrank k (J → k) := by
    simpa using h
  rw [hr] at hqB
  obtain ⟨F⟩ := hqB.trans hqD.symm
  refine ⟨F.toLinearEquiv, ?_⟩
  have he : D.toBilin'.toQuadraticMap.comp F.toLinearEquiv.toLinearMap =
      B.toBilin'.toQuadraticMap := QuadraticMap.ext F.map_app
  have eq := congrArg (QuadraticMap.associatedHom k) he
  rw [QuadraticMap.associated_comp, hmD, hmB] at eq
  exact fun u v => DFunLike.congr_fun (DFunLike.congr_fun eq u) v

theorem matic {k L J : Type} [Field k] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (B : Matrix L L k) (D : Matrix J J k)
    (F : (L → k) ≃ₗ[k] (J → k)) (hf : ∀ u v, D.toBilin' (F u) (F v) = B.toBilin' u v) :
    let T := F.toLinearMap.toMatrix'
    let U := F.symm.toLinearMap.toMatrix'
    T * U = 1 ∧ U * T = 1 ∧ T.transpose * D * T = B := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have he : F.toLinearMap.comp F.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => F.apply_symm_apply x
    rw [he, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have he : F.symm.toLinearMap.comp F.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => F.symm_apply_apply x
    rw [he, LinearMap.toMatrix'_id]
  · have he : D.toBilin'.comp F.toLinearMap F.toLinearMap = B.toBilin' :=
      LinearMap.ext₂ hf
    have eq := congrArg LinearMap.BilinForm.toMatrix' he
    rw [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
      LinearMap.BilinForm.toMatrix'_toBilin'] at eq
    exact eq

theorem iso {k L J : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (B : Matrix L L k) (D : Matrix J J k)
    (h : Fintype.card L = Fintype.card J) (hB : IsUnit B) (hb : B.transpose = B)
    (hD : IsUnit D) (hd : D.transpose = D) :
    ∃ (T : Matrix J L k) (U : Matrix L J k),
      T * U = 1 ∧ U * T = 1 ∧ T.transpose * D * T = B := by
  obtain ⟨F,hf⟩ := isoLinear B D h hB hb hD hd
  exact ⟨_,_,matic B D F hf⟩

end OL
