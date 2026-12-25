import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Expand

/-! The critical point argument in E2 (P7) and the second order jets in E3 (P8). -/

open Polynomial

namespace QFE
noncomputable section

theorem span_le32 (k : ℕ) : Ideal.span {Jq k ^ 3} ≤ Ideal.span {Jq k ^ 2} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by norm_num))

/-- projection E3 -> E2 -/
def pr32 (k : ℕ) : EN k 3 →+* EN k 2 := Ideal.Quotient.factor (span_le32 k)

theorem pr32_mk (k : ℕ) (p : ℚ[X]) : pr32 k (mkN k 3 p) = mkN k 2 p :=
  Ideal.Quotient.factor_mk _ _

theorem pr32_rho (k : ℕ) (b : BB k) : pr32 k (rhoN k 3 b) = rhoN k 2 b := by
  have : (pr32 k).comp (rhoN k 3) = rhoN k 2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (FA k))
    ext a
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, rhoN_alg, pr32_mk]
  exact congrArg (fun f => f b) this

theorem mkN_surj (k N : ℕ) (z : EN k N) : ∃ p, z = mkN k N p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p, hp.symm⟩

theorem lift2 (k : ℕ) (z : EN k 3) (L : ℚ[X]) (h : pr32 k z = mkN k 2 (1 + Jq k * L)) :
    ∃ M, z = mkN k 3 (1 + Jq k * L + Jq k ^ 2 * M) := by
  obtain ⟨p, rfl⟩ := mkN_surj k 3 z
  rw [pr32_mk, mkN_eq_iff] at h
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rw [← hM]; ring_nf⟩

theorem no_rat_root (w : ℚ) : w ^ 2 - w - 1 ≠ 0 := by
  intro h
  have h5 : (2 * w - 1) ^ 2 = 5 := by linear_combination 4 * h
  have irr := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  apply irr
  refine ⟨|2 * w - 1|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [← Rat.cast_pow, h5]
  norm_num

theorem crit (k : ℕ) (u xb : BB k) (w : ℚ) (L : ℚ[X]) (hL : L ≠ 0)
    (hLd : L.natDegree < dd k) (hu : rhoN k 2 u = ev k w L) (γ : ℚ)
    (hx : rhoN k 2 xb = mkN k 2 (C γ)) (heq : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2)) :
    w = 1 := by
  have e := congrArg (rhoN k 2) heq
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu, hx, ev] at e
  have e' : mkN k 2 (C w * (1 + Jq k * L) * (7 + 17 * C γ)) =
      mkN k 2 ((C w * (1 + Jq k * L) - 1) ^ 2 * (C w * (1 + Jq k * L) - 2)) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e
  rw [mkN_eq_iff] at e'
  have hid : C w * (1 + Jq k * L) * (7 + 17 * C γ) -
      (C w * (1 + Jq k * L) - 1) ^ 2 * (C w * (1 + Jq k * L) - 2) =
      (C (w * (7 + 17 * γ) - (w - 1) ^ 2 * (w - 2)) +
        Jq k * (C (w * (7 + 17 * γ) - w * (3 * w ^ 2 - 8 * w + 5)) * L)) +
      Jq k ^ 2 * (-(C (3 * w - 4) * C w ^ 2 * L ^ 2) - C w ^ 3 * Jq k * L ^ 3) := by
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one]
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  have hd0 : (C (w * (7 + 17 * γ) - (w - 1) ^ 2 * (w - 2))).degree < (Jq k).degree :=
    deg_lt_of_natDeg k _ (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (C (w * (7 + 17 * γ) - w * (3 * w ^ 2 - 8 * w + 5)) * L).degree < (Jq k).degree :=
    deg_lt_of_natDeg k _ (lt_of_le_of_lt (natDegree_C_mul_le _ _) hLd)
  obtain ⟨z0, z1⟩ := digits2 k _ _ hd0 hd1 ((mkN_eq_zero k 2 _).mpr e2)
  rw [C_eq_zero] at z0
  rcases mul_eq_zero.mp z1 with z1 | z1
  · rw [C_eq_zero] at z1
    have h3 : 2 * (w - 1) * (w ^ 2 - w - 1) = 0 := by linear_combination z0 - z1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 (no_rat_root w)
  · exact absurd z1 hL

/-! E3 jets -/

theorem cop_t (k : ℕ) (L M : ℚ[X]) : IsCoprime (1 + Jq k * L + Jq k ^ 2 * M) (Jq k ^ 3) := by
  apply IsCoprime.pow_right
  exact ⟨1, -(L + Jq k * M), by ring⟩

theorem jetx (k : ℕ) (u xb : BB k) (L M : ℚ[X])
    (hu : rhoN k 3 u = mkN k 3 (1 + Jq k * L + Jq k ^ 2 * M))
    (heq : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2)) :
    rhoN k 3 (7 + 17 * xb) = mkN k 3 (-(Jq k ^ 2 * L ^ 2)) := by
  obtain ⟨P, hP⟩ := mkN_surj k 3 (rhoN k 3 (7 + 17 * xb))
  have e := congrArg (rhoN k 3) heq
  rw [map_mul, hP, hu] at e
  have e' : mkN k 3 ((1 + Jq k * L + Jq k ^ 2 * M) * P) =
      mkN k 3 ((1 + Jq k * L + Jq k ^ 2 * M - 1) ^ 2 * (1 + Jq k * L + Jq k ^ 2 * M - 2)) := by
    rw [map_mul, e]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu]
  rw [mkN_eq_iff] at e'
  rw [hP, mkN_eq_iff]
  have hid : (1 + Jq k * L + Jq k ^ 2 * M) * P -
      (1 + Jq k * L + Jq k ^ 2 * M - 1) ^ 2 * (1 + Jq k * L + Jq k ^ 2 * M - 2) =
      (1 + Jq k * L + Jq k ^ 2 * M) * (P - -(Jq k ^ 2 * L ^ 2)) +
      Jq k ^ 3 * (-(L + Jq k * M) * L ^ 2 + (2 * L * M + Jq k * M ^ 2) -
        (L + Jq k * M) ^ 3) := by
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_t k L M).symm.dvd_of_dvd_mul_left e2

theorem jety (k : ℕ) (u yb : BB k) (L M : ℚ[X])
    (hu : rhoN k 3 u = mkN k 3 (1 + Jq k * L + Jq k ^ 2 * M))
    (heq : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2) :
    rhoN k 3 (14 + 17 * yb) = 0 := by
  obtain ⟨P, hP⟩ := mkN_surj k 3 (rhoN k 3 (14 + 17 * yb))
  have e := congrArg (rhoN k 3) heq
  rw [map_mul, hP, hu] at e
  have e' : mkN k 3 ((1 + Jq k * L + Jq k ^ 2 * M) * P) =
      mkN k 3 ((1 + Jq k * L + Jq k ^ 2 * M - 1) ^ 3 * (1 + Jq k * L + Jq k ^ 2 * M - 2) ^ 2) := by
    rw [map_mul, e]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hu]
  rw [mkN_eq_iff] at e'
  rw [hP, mkN_eq_zero]
  have hid : (1 + Jq k * L + Jq k ^ 2 * M) * P -
      (1 + Jq k * L + Jq k ^ 2 * M - 1) ^ 3 * (1 + Jq k * L + Jq k ^ 2 * M - 2) ^ 2 =
      (1 + Jq k * L + Jq k ^ 2 * M) * P +
      Jq k ^ 3 * (-((L + Jq k * M) ^ 3 * (Jq k * L + Jq k ^ 2 * M - 1) ^ 2)) := by
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_t k L M).symm.dvd_of_dvd_mul_left e2

end
end QFE
