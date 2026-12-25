import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Jets

/-! Reduction modulo 73 (at X = 0) and the congruence u = 5 mod 73. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- evaluation at 0 followed by reduction mod 73 -/
def g73 : ℤ[X] →+* ZMod 73 := (Int.castRingHom (ZMod 73)).comp (evalRingHom 0)

lemma GG_eval0 (m : ℕ) : (GG m).eval 0 = 5 := by
  rw [← coeff_zero_eq_eval_zero, GG_coeff, if_pos rfl, if_neg (dd_pos m).ne]
  rfl

lemma FF_eval0 (m i : ℕ) : (FF m i).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, FF_coeff0]

/-- the unit 5 of ZMod 73 -/
def u5 : (ZMod 73)ˣ := ⟨5, 44, by decide, by decide⟩

lemma g73_FP (m : ℕ) : g73 (FP m) = 5 := by
  simp only [g73, FP, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_prod, GG_eval0,
    FF_eval0, Finset.prod_const_one, mul_one]
  rfl

lemma ev_unit (m : ℕ) : IsUnit (g73 (FP m)) := by rw [g73_FP]; exact u5.isUnit

/-- the reduction map -/
def ev (m : ℕ) : Bl m →+* ZMod 73 := IsLocalization.Away.lift (FP m) (ev_unit m)

@[simp] lemma ev_alg (p : ℤ[X]) : ev m (algebraMap ℤ[X] (Bl m) p) = g73 p :=
  IsLocalization.Away.lift_eq _ _ _

/-- the reduction map on units -/
def evU (m : ℕ) : (Bl m)ˣ →* (ZMod 73)ˣ := Units.map (ev m).toMonoidHom

lemma evU_val (u : (Bl m)ˣ) : ((evU m u : (ZMod 73)ˣ) : ZMod 73) = ev m u := rfl

lemma evU_uG : evU m (uG m) = u5 := by
  ext
  rw [evU_val, uG_val, ev_alg]
  simp only [g73, RingHom.comp_apply, coe_evalRingHom, GG_eval0]
  rfl

lemma evU_uF (i : Fin (m + 1)) : evU m (uF m i) = 1 := by
  ext
  rw [evU_val, uF_val, ev_alg]
  simp only [g73, RingHom.comp_apply, coe_evalRingHom, FF_eval0, Units.val_one, map_one]

lemma ev_UU (k : ℤ) (n : Fin (m + 1) → ℤ) :
    ev m (UU m k n : Bl m) = ((u5 ^ k : (ZMod 73)ˣ) : ZMod 73) := by
  rw [← evU_val]
  unfold UU
  rw [map_mul, map_zpow, map_prod, evU_uG]
  simp [map_zpow, evU_uF]

lemma ev_of_dvd {u : Bl m} (h : (73 : Bl m) ∣ u - 5) : ev m u = 5 := by
  obtain ⟨r, hr⟩ := h
  have h1 := congrArg (ev m) hr
  have h0 : (73 : ZMod 73) = 0 := by decide
  rw [map_sub, map_mul, map_ofNat, map_ofNat, h0, zero_mul, sub_eq_zero] at h1
  exact h1

lemma k_ne_zero (α : ℕ) (hα : α ≤ 4) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : (ε : ZMod 73) * 2 ^ α = 5) : False := by
  rcases hε with rfl | rfl <;> interval_cases α <;> revert h <;> decide

lemma alpha_zero (α : ℕ) (hα : α ≤ 4)
    (h : (2 : ZMod 73) ^ α * ((u5 ^ ((1:ℤ) - α) : (ZMod 73)ˣ) : ZMod 73) = 5) : α = 0 := by
  have e : ((u5 ^ ((1:ℤ) - α) : (ZMod 73)ˣ) : ZMod 73) * 5 ^ α = 5 := by
    have h2 : u5 ^ ((1:ℤ) - α) * u5 ^ (α : ℤ) = u5 := by
      rw [← zpow_add, sub_add_cancel, zpow_one]
    have h3 := congrArg (fun v : (ZMod 73)ˣ => (v : ZMod 73)) h2
    simp only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val] at h3
    exact h3
  have h4 : (2 : ZMod 73) ^ α * 5 = 5 * 5 ^ α := by
    calc (2 : ZMod 73) ^ α * 5 = 2 ^ α * (((u5 ^ ((1:ℤ) - α) : (ZMod 73)ˣ) : ZMod 73) * 5 ^ α) := by
          rw [e]
      _ = (2 ^ α * ((u5 ^ ((1:ℤ) - α) : (ZMod 73)ˣ) : ZMod 73)) * 5 ^ α := by ring
      _ = 5 * 5 ^ α := by rw [h]
  interval_cases α
  · rfl
  all_goals (revert h4; decide)

/-- the units congruent to 1 mod 73 -/
def S73 (m : ℕ) : Subgroup (Bl m)ˣ where
  carrier := {v | (73 : Bl m) ∣ (v : Bl m) - 1}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r * b + s, by rw [Units.val_mul]; linear_combination (b : Bl m) * hr + hs⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    intro a ha
    obtain ⟨r, hr⟩ := ha
    refine ⟨-(r * ((a⁻¹ : (Bl m)ˣ) : Bl m)), ?_⟩
    have hi : (a : Bl m) * ((a⁻¹ : (Bl m)ˣ) : Bl m) = 1 := Units.mul_inv a
    show ((a⁻¹ : (Bl m)ˣ) : Bl m) - 1 = _
    linear_combination (-((a⁻¹ : (Bl m)ˣ) : Bl m)) * hr + hi

lemma ff_coeff0 (m i : ℕ) : (ff ℤ m i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [ff, JJ]

lemma uF_mem (i : Fin (m + 1)) : uF m i ∈ S73 m := by
  have hx : X ∣ ff ℤ m i - 1 := by
    rw [X_dvd_iff, coeff_sub, ff_coeff0]
    simp
  obtain ⟨Q, hQ⟩ := hx
  have e : FF m i - 1 = C 73 * (X * Q.comp (C 73 * X)) := by
    have := congrArg (fun p : ℤ[X] => p.comp (C 73 * X)) hQ
    simp only [sub_comp, one_comp, mul_comp, X_comp] at this
    rw [FF, this]
    ring
  refine ⟨algebraMap ℤ[X] (Bl m) (X * Q.comp (C 73 * X)), ?_⟩
  show (algebraMap ℤ[X] (Bl m) (FF m i)) - 1 = _
  rw [← map_one (algebraMap ℤ[X] (Bl m)), ← map_sub, e, map_mul, map_ofNat C 73, map_ofNat]

lemma GG_mod73 (m : ℕ) : (73 : Bl m) ∣ algebraMap ℤ[X] (Bl m) (GG m) - 5 := by
  have e : GG m - 5 = C 73 * (C ((73:ℤ) ^ (3 ^ (m + 1))) * X ^ dd m) := by
    rw [GG_eq, show dd m = 3 ^ (m + 1) + 1 from rfl, pow_succ]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  refine ⟨algebraMap ℤ[X] (Bl m) (C ((73:ℤ) ^ (3 ^ (m + 1))) * X ^ dd m), ?_⟩
  rw [← map_ofNat (algebraMap ℤ[X] (Bl m)) 5, ← map_sub, e, map_mul, map_ofNat C 73, map_ofNat]

lemma UU1_mod73 (n : Fin (m + 1) → ℤ) : (73 : Bl m) ∣ (UU m 1 n : Bl m) - 5 := by
  have hp : (∏ i, uF m i ^ n i) ∈ S73 m :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (uF_mem i) _
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := GG_mod73 m
  unfold UU
  rw [zpow_one, Units.val_mul, uG_val]
  refine ⟨s * ((∏ i, uF m i ^ n i : (Bl m)ˣ) : Bl m) + 5 * r, ?_⟩
  linear_combination ((∏ i, uF m i ^ n i : (Bl m)ˣ) : Bl m) * hs + 5 * hr

end
end QSF
