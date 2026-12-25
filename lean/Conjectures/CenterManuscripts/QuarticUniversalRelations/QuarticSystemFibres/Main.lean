import Conjectures.CenterManuscripts.QuarticNormalParameter
import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.FG

/-! Assembly of the main theorem. -/

open Polynomial

namespace QSF
noncomputable section

/-- the embedding as a Z-algebra map -/
def iotaA (m : ℕ) : Bl m →ₐ[ℤ] RatFunc ℚ :=
  { toRingHom := iota m
    commutes' := fun r => by
      rw [eq_intCast (algebraMap ℤ (Bl m)), eq_intCast (algebraMap ℤ (RatFunc ℚ))]
      exact map_intCast (iota m) r }

lemma iotaA_apply (m : ℕ) (b : Bl m) : iotaA m b = iota m b := rfl

/-- pi on Aq -/
def piA (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Aq m H →+* ℚ where
  toFun b := piQ m b
  map_one' := piQ_eq _ 1 (C 1) (by simp) (by simp)
  map_mul' b b' := piQ_mul H b.2 b'.2
  map_zero' := piQ_eq _ 0 (C 0) (by simp) (by simp)
  map_add' b b' := piQ_add H b.2 b'.2

lemma res_pull {m : ℕ} (x y z : Bl m)
    (h : resultant (((X : (RatFunc ℚ)[X]) - 2) ^ 4 - C (60 + 73 * iota m y) * X)
      ((X - 2) ^ 2 * (1 + C (73 * iota m z) * (X - 2)) - C (31 + 73 * iota m x) * X) = 0) :
    resultant (((X : (Bl m)[X]) - 2) ^ 4 - C (60 + 73 * y) * X)
      ((X - 2) ^ 2 * (1 + C (73 * z) * (X - 2)) - C (31 + 73 * x) * X) = 0 := by
  have hF : (((X : (Bl m)[X]) - 2) ^ 4 - C (60 + 73 * y) * X).map (iota m) =
      ((X : (RatFunc ℚ)[X]) - 2) ^ 4 - C (60 + 73 * iota m y) * X := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add,
      map_mul, map_ofNat]
  have hG : (((X : (Bl m)[X]) - 2) ^ 2 * (1 + C (73 * z) * (X - 2)) - C (31 + 73 * x) * X).map
      (iota m) = ((X : (RatFunc ℚ)[X]) - 2) ^ 2 * (1 + C (73 * iota m z) * (X - 2)) -
        C (31 + 73 * iota m x) * X := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add,
      map_mul, map_ofNat]
  rw [← hF, ← hG, natDegree_map_eq_of_injective (iota_injective m),
    natDegree_map_eq_of_injective (iota_injective m), resultant_map_map] at h
  exact (map_eq_zero_iff _ (iota_injective m)).mp h

theorem main : (by
  classical
  exact ∀ m : ℕ, ∀ H : Finset (MvPolynomial (Fin (m+1)) ℤ), (∀ g ∈ H, g.totalDegree ≤ 2) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ z : A, (D z ↔ ∃ n : (Fin (m+1) → ℤ), (n 0 : ℚ) = f z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0)) := by
  intro m H hH
  refine ⟨(Aq m H).map (iotaA m), (Aq_fg H).map _, ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨z, -, hz⟩ := Subalgebra.mem_map.mp hq
      exact iota_const m z q hz
    · rintro ⟨z, rfl⟩
      refine Subalgebra.mem_map.mpr ⟨(z : Bl m), intCast_mem _ z, ?_⟩
      rw [iotaA_apply, map_intCast, map_intCast]
  · intro D
    let e := Subalgebra.equivMapOfInjective (Aq m H) (iotaA m) (iota_injective m)
    have hw : ∀ w : (Aq m H).map (iotaA m), iota m ((e.symm w : Aq m H) : Bl m) = w := by
      intro w
      conv_rhs => rw [← e.apply_symm_apply w]
      rfl
    refine ⟨(piA m H).comp e.symm.toAlgHom.toRingHom, ?_, ?_⟩
    · intro a
      constructor
      · rintro ⟨w, rfl⟩
        exact piQ_mem (e.symm w).2
      · rintro ⟨z, k, rfl⟩
        obtain ⟨b, hb⟩ := const_real (m := m) z k
        have hg : b ∈ Aq m H := good_const H _ hb
        refine ⟨e ⟨b, hg⟩, ?_⟩
        show piQ m ((e.symm (e ⟨b, hg⟩) : Aq m H) : Bl m) = _
        rw [e.symm_apply_apply]
        exact piQ_eq b _ _ hb (by rw [sub_self]; exact dvd_zero _)
    · intro w
      have hz : good m H ((e.symm w : Aq m H) : Bl m) := (e.symm w).2
      have hfw : ((piA m H).comp e.symm.toAlgHom.toRingHom) w =
          piQ m ((e.symm w : Aq m H) : Bl m) := rfl
      rw [hfw]
      dsimp only [D]
      constructor
      · rintro ⟨x, y, hx, hy, hres⟩
        obtain ⟨x0, hx0, rfl⟩ := Subalgebra.mem_map.mp hx
        obtain ⟨y0, hy0, rfl⟩ := Subalgebra.mem_map.mp hy
        rw [← hw] at hres
        simp only [iotaA_apply] at hres
        have hres' := res_pull x0 y0 _ hres
        obtain ⟨u, ⟨hf, hg, h16, h73⟩, -⟩ :=
          Conjectures.CenterManuscripts.QuarticNormalParameter (Bl m) (not_unit_73 m)
            ((e.symm w : Aq m H) : Bl m) x0 y0 hres'
        simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, eval_add,
          eval_one] at hf hg
        exact forward hH hx0 hy0 hz (by linear_combination hf) (by linear_combination hg) h16 h73
      · rintro ⟨n, hn0, hn⟩
        obtain ⟨x0, y0, hx0, hy0, hY, hX⟩ := converse hH n hn hz hn0.symm
        refine ⟨iota m x0, iota m y0, Subalgebra.mem_map.mpr ⟨x0, hx0, rfl⟩,
          Subalgebra.mem_map.mpr ⟨y0, hy0, rfl⟩, ?_⟩
        rw [← hw]
        set r := iota m (UU m 1 n : Bl m)
        have hFr : eval r (((X : (RatFunc ℚ)[X]) - 2) ^ 4 - C (60 + 73 * iota m y0) * X) = 0 := by
          have := congrArg (iota m) hY
          simp only [map_pow, map_sub, map_mul, map_add, map_ofNat] at this
          simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat]
          linear_combination this
        have hGr : eval r (((X : (RatFunc ℚ)[X]) - 2) ^ 2 * (1 + C (73 * iota m
            ((e.symm w : Aq m H) : Bl m)) * (X - 2)) - C (31 + 73 * iota m x0) * X) = 0 := by
          have := congrArg (iota m) hX
          simp only [map_pow, map_sub, map_mul, map_add, map_ofNat, map_one] at this
          simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, eval_add, eval_one]
          linear_combination this
        refine resultant_eq_zero_iff.mpr ⟨Or.inl ?_, ?_⟩
        · intro h0
          have := congrArg (eval 0) h0
          simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, eval_zero] at this
          norm_num at this
        · rintro ⟨a, b, hab⟩
          have := congrArg (eval r) hab
          rw [eval_add, eval_mul, eval_mul, hFr, hGr, eval_one] at this
          simp at this

end
end QSF
