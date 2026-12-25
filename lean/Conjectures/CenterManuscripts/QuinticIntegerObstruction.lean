import Mathlib

alias plainNat29 := map_ofNat
alias plainCpr29 := isCoprime_of_dvd
open Polynomial

theorem commonFactor29 (f g : Polynomial ℤ) (hf : f.Monic)
    (hc : ¬ IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ))) :
    ∃ d : Polynomial ℤ, d.Monic ∧ 0 < d.natDegree ∧ d ∣ f ∧ d ∣ g := by
  by_contra hn
  apply hc
  apply plainCpr29 _ _ (fun h => (hf.map (algebraMap ℤ ℚ)).ne_zero h.1)
  intro z hz h0 hzf hzg
  have hm : (normalize z).Monic := monic_normalize h0
  have hnf : normalize z ∣ f.map (algebraMap ℤ ℚ) := normalize_dvd_iff.mpr hzf
  have hng : normalize z ∣ g.map (algebraMap ℤ ℚ) := normalize_dvd_iff.mpr hzg
  obtain ⟨d,hd⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf hnf
  rw [hm.leadingCoeff, C_1, mul_one] at hd
  have dp : d.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hd.symm ▸ hm)
  rw [← hd] at hnf hng
  apply hn
  refine ⟨d, dp, dp.natDegree_pos_of_not_isUnit ?_,
    dp.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hnf,
    dp.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hng⟩
  intro hu
  have h : IsUnit (d.map (algebraMap ℤ ℚ)) := hu.map (Polynomial.mapRingHom (algebraMap ℤ ℚ))
  rw [hd, isUnit_iff_dvd_one, normalize_dvd_iff, ← isUnit_iff_dvd_one] at h
  exact hz h


open Polynomial

set_option maxHeartbeats 1600000 in
theorem reduce29 (e : ℕ) (x y : ℤ) (d : Polynomial ℤ)
    (hf : d ∣ (X-1)^3*(X-2)^2-C (14+17*y)*X)
    (hg : d ∣ (X-1)^2*(X-2)*(1+C (17*(e:ℤ))*(X-1))-C (7+17*x)*X) :
    d.map (Int.castRingHom (ZMod 17)) ∣ X - 3 := by
  have hz : (17 : ZMod 17) = 0 := by simpa using ZMod.natCast_self 17
  have hp : (17 : Polynomial (ZMod 17)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 17 →+* Polynomial (ZMod 17)) hz
  have h₁ := Polynomial.map_dvd (Int.castRingHom (ZMod 17)) hf
  have h₂ := Polynomial.map_dvd (Int.castRingHom (ZMod 17)) hg
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_ofNat, map_X, map_C, map_add, map_mul, map_ofNat,
    hp, zero_mul, add_zero, mul_one] at h₁ h₂
  have ident : (X - 3 : Polynomial (ZMod 17)) =
      (8-7*X) * ((X-1)^3*(X-2)^2-14*X) +
      (7*X^3+5*X^2+2*X-6) * ((X-1)^2*(X-2)-7*X) := by
    calc
      (X-3 : Polynomial (ZMod 17)) = (X - 3 + 17*(2*X^5 - 13*X^4 + 17*X^3 - 12*X^2 + 3*X - 1) : Polynomial (ZMod 17)) := by
        rw [hp, zero_mul, add_zero]
      _ = _ := by ring
  rw [ident]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)


open Polynomial

theorem impossible29 (y : ℤ) (d : Polynomial ℤ) (hd : d.Monic) (hp : 0 < d.natDegree)
    (hf : d ∣ (X-1)^3*(X-2)^2-C (14+17*y)*X)
    (hm : d.map (Int.castRingHom (ZMod 17)) ∣ X - 3) : False := by
  let : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
  let f := Int.castRingHom (ZMod 17)
  have hdiv : d.map f ∣ X - C (3 : ZMod 17) := by rw [map_ofNat]; exact hm
  have he : X - C (3 : ZMod 17) = d.map f :=
    eq_of_monic_of_dvd_of_natDegree_le (hd.map f) (monic_X_sub_C _) hdiv
      (by rw [natDegree_X_sub_C, hd.natDegree_map f]; exact hp)
  have hc : ((d.eval 0 : ℤ) : ZMod 17) = -3 := by
    change f (d.eval 0) = _
    rw [← eval_map_apply, ← he]
    simp
  have hdv : d.eval 0 ∣ (4 : ℤ) := by
    have h := Polynomial.eval_dvd (x := (0 : ℤ)) hf
    norm_num [eval_sub, eval_pow, eval_mul] at h
    exact h
  have hb := Int.natAbs_le_of_dvd_ne_zero hdv (by decide : (4 : ℤ) ≠ 0)
  have h17 : (17 : ℤ) ∣ d.eval 0 + 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    simp [hc]
  have h3 : d.eval 0 = -3 := by omega
  rw [h3] at hdv
  exact (by decide : ¬ (-3 : ℤ) ∣ 4) hdv


set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.QuinticIntegerObstruction : (by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; ∀ e : ℕ, ∀ x y : ℤ, ¬ q e x y) := by
  classical
  intro q e x y hz
  let f : Polynomial ℤ := (X-1)^3*(X-2)^2-C (14+17*y)*X
  let g : Polynomial ℤ := (X-1)^2*(X-2)*(1+C (17*(e:ℤ))*(X-1))-C (7+17*x)*X
  have hf : f.Monic := by
    have m1 : Monic (X - 1 : Polynomial ℤ) := by simpa using monic_X_sub_C (1:ℤ)
    have m2 : Monic (X - 2 : Polynomial ℤ) := by simpa using monic_X_sub_C (2:ℤ)
    apply ((m1.pow 3).mul (m2.pow 2)).sub_of_left
    have l : natDegree (X - 1 : Polynomial ℤ) = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
    have r : natDegree (X - 2 : Polynomial ℤ) = 1 := by simpa using natDegree_X_sub_C (2:ℤ)
    apply degree_lt_degree
    rw [natDegree_mul (m1.pow 3).ne_zero (m2.pow 2).ne_zero,natDegree_pow,natDegree_pow,l,r]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X]; decide)
  have hn : ¬ IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) := by
    intro h
    have hc := h.map (Polynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)))
    dsimp [q] at hz
    apply (Polynomial.resultant_eq_zero_iff.mp hz).2
    simpa [plainNat29,f,g,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_add] using hc
  obtain ⟨d,hd,hp,hf',hg'⟩ := commonFactor29 f g hf hn
  exact impossible29 y d hd hp hf' (reduce29 e x y d hf' hg')
