import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Defs

open Polynomial

namespace QSF
noncomputable section

lemma dd_pos (m : ℕ) : 0 < dd m := by unfold dd; exact Nat.succ_pos _

lemma pow_lt_dd {m i : ℕ} (hi : i ≤ m) : 3 * 3 ^ i < dd m := by
  unfold dd
  have : 3 ^ i ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hi
  rw [pow_succ]
  omega

lemma JJ_monic (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) : (JJ R m).Monic := by
  unfold JJ
  rw [add_comm]
  exact monic_X_pow_add_C _ (dd_pos m).ne'

lemma JJ_natDegree (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) :
    (JJ R m).natDegree = dd m := by
  unfold JJ
  rw [add_comm]
  exact natDegree_X_pow_add_C

lemma ff_natDegree_aux {m i : ℕ} (hi : i ≤ m) :
    (1 + C (2:ℤ) * X ^ (3 ^ i) * JJ ℤ m).natDegree < (JJ ℤ m ^ 4 * X ^ (i + 1)).natDegree := by
  have hm : (JJ ℤ m ^ 4 * X ^ (i + 1)).natDegree = 4 * dd m + (i + 1) := by
    rw [((JJ_monic ℤ m).pow 4).natDegree_mul (monic_X_pow _), natDegree_pow, JJ_natDegree,
      natDegree_X_pow]
  rw [hm]
  have h3 := pow_lt_dd hi
  calc (1 + C (2:ℤ) * X ^ (3 ^ i) * JJ ℤ m).natDegree
      ≤ max (1 : ℤ[X]).natDegree (C (2:ℤ) * X ^ (3 ^ i) * JJ ℤ m).natDegree := natDegree_add_le _ _
    _ ≤ 3 ^ i + dd m := by
        rw [natDegree_one]
        refine max_le (Nat.zero_le _) ?_
        refine (natDegree_mul_le).trans ?_
        rw [JJ_natDegree]
        refine Nat.add_le_add_right ?_ _
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X_pow]
    _ < 4 * dd m + (i + 1) := by omega

lemma ff_natDegree {m i : ℕ} (hi : i ≤ m) : (ff ℤ m i).natDegree = 4 * dd m + (i + 1) := by
  have hm : (JJ ℤ m ^ 4 * X ^ (i + 1)).natDegree = 4 * dd m + (i + 1) := by
    rw [((JJ_monic ℤ m).pow 4).natDegree_mul (monic_X_pow _), natDegree_pow, JJ_natDegree,
      natDegree_X_pow]
  unfold ff
  rw [mul_assoc (C (2:ℤ)) (JJ ℤ m ^ 4), natDegree_add_eq_right_of_natDegree_lt,
    natDegree_C_mul (by norm_num), hm]
  rw [natDegree_C_mul (by norm_num)]
  exact ff_natDegree_aux hi

lemma ff_leadingCoeff {m i : ℕ} (hi : i ≤ m) : (ff ℤ m i).leadingCoeff = 2 := by
  unfold ff
  rw [mul_assoc (C (2:ℤ)) (JJ ℤ m ^ 4), leadingCoeff_add_of_degree_lt, leadingCoeff_mul,
    leadingCoeff_C, (((JJ_monic ℤ m).pow 4).mul (monic_X_pow _)).leadingCoeff, mul_one]
  apply degree_lt_degree
  rw [natDegree_C_mul (by norm_num)]
  exact ff_natDegree_aux hi

lemma lin73_natDegree : (C (73:ℤ) * X).natDegree = 1 := natDegree_C_mul_X _ (by norm_num)

lemma lin73_leadingCoeff : (C (73:ℤ) * X).leadingCoeff = 73 := by
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

lemma FF_natDegree {m i : ℕ} (hi : i ≤ m) : (FF m i).natDegree = 4 * dd m + (i + 1) := by
  unfold FF
  rw [natDegree_comp, lin73_natDegree, mul_one, ff_natDegree hi]

lemma FF_leadingCoeff {m i : ℕ} (hi : i ≤ m) :
    (FF m i).leadingCoeff = 2 * 73 ^ (4 * dd m + (i + 1)) := by
  unfold FF
  rw [leadingCoeff_comp (by rw [lin73_natDegree]; norm_num), lin73_leadingCoeff,
    ff_leadingCoeff hi, ff_natDegree hi]

lemma FF_coeff0 (m i : ℕ) : (FF m i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [FF, ff, JJ]

lemma FF_mod2 (m i : ℕ) : (FF m i).map (Int.castRingHom (ZMod 2)) = 1 := by
  have e : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  have hf : (ff ℤ m i).map (Int.castRingHom (ZMod 2)) = 1 := by
    simp only [ff, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_one, Polynomial.map_X, e, C_0, zero_mul, add_zero]
  unfold FF
  rw [Polynomial.map_comp, hf, one_comp]

/-- a polynomial congruent to 1 mod 2 whose leading coefficient is not divisible by 4 is
irreducible -/
lemma irreducible_mod2 (F : ℤ[X]) (h1 : F.map (Int.castRingHom (ZMod 2)) = 1)
    (hc : F.coeff 0 = 1) (hl : ¬ (4:ℤ) ∣ F.leadingCoeff) (hd : 0 < F.natDegree) :
    Irreducible F := by
  rw [irreducible_iff]
  refine ⟨fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at hd; exact lt_irrefl 0 hd, ?_⟩
  intro a b hab
  have hm : a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [← Polynomial.map_mul, ← hab, h1]
  have even (c : ℤ[X]) (hc : IsUnit (c.map (Int.castRingHom (ZMod 2)))) (hp : 0 < c.natDegree) :
      (2:ℤ) ∣ c.leadingCoeff := by
    have h0 := natDegree_eq_zero_of_isUnit hc
    have hz : (c.map (Int.castRingHom (ZMod 2))).coeff c.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_map, eq_intCast] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c.coeff c.natDegree) 2).mp hz
  have unitc (c e : ℤ[X]) (hce : F = c * e) (h0 : c.natDegree = 0) : IsUnit c := by
    rw [eq_C_of_natDegree_eq_zero h0]
    apply isUnit_C.mpr
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hce
    simp only [hc, mul_coeff_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  by_cases ha : a.natDegree = 0
  · exact Or.inl (unitc a b hab ha)
  by_cases hb : b.natDegree = 0
  · exact Or.inr (unitc b a (by rw [hab, mul_comm]) hb)
  exfalso
  apply hl
  have ea := even a (IsUnit.of_mul_eq_one _ hm) (Nat.pos_of_ne_zero ha)
  have eb := even b (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hm)) (Nat.pos_of_ne_zero hb)
  rw [hab, leadingCoeff_mul, show (4:ℤ) = 2 * 2 by norm_num]
  exact mul_dvd_mul ea eb

lemma FF_irreducible {m i : ℕ} (hi : i ≤ m) : Irreducible (FF m i) := by
  apply irreducible_mod2 _ (FF_mod2 m i) (FF_coeff0 m i)
  · rw [FF_leadingCoeff hi]
    intro h
    have h2 : (2:ℤ) ∣ 73 ^ (4 * dd m + (i + 1)) := by
      rw [show (4:ℤ) = 2 * 2 by norm_num] at h
      exact (mul_dvd_mul_iff_left (by norm_num)).mp h
    have := Int.Prime.dvd_pow' (by norm_num) h2
    norm_num at this
  · rw [FF_natDegree hi]; omega

end
end QSF
