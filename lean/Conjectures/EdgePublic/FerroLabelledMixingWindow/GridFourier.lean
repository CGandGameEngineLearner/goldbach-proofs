import Conjectures.EdgePublic.FerroLabelledMixingWindow.FixedKExt

namespace FerroPermCmp

open Finset BigOperators

section GridFourier

noncomputable def zmodChar (n : ℕ) (a x : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) * (x.val : ℝ)) / (n : ℝ))

lemma zmodChar_zero_left (n : ℕ) (x : ZMod n) : zmodChar n 0 x = 1 := by
  simp [zmodChar]

lemma zmodChar_mul_conj (n : ℕ) (a b x : ZMod n) :
    zmodChar n a x * starRingEnd ℂ (zmodChar n b x) =
      Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℝ) - (b.val : ℝ)) * (x.val : ℝ)) / (n : ℝ)) := by
  unfold zmodChar
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma zmodChar_sum_orth (l : ℕ) (a b : ZMod (l + 3)) :
    ∑ x : ZMod (l + 3), zmodChar (l + 3) a x * starRingEnd ℂ (zmodChar (l + 3) b x) =
      if a = b then ((l + 3 : ℕ) : ℂ) else 0 := by
  have hR_ne : (((l + 3 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 : ∀ x : ZMod (l + 3),
        zmodChar (l + 3) a x * starRingEnd ℂ (zmodChar (l + 3) a x) = 1 := fun x => by
      rw [zmodChar_mul_conj]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [hab, ite_false]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ))
    have hterm : ∀ x : ZMod (l + 3),
        zmodChar (l + 3) a x * starRingEnd ℂ (zmodChar (l + 3) b x) = ω ^ x.val := by
      intro x
      rw [zmodChar_mul_conj]
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    have hsum_range : ∑ x : ZMod (l + 3), ω ^ x.val = ∑ r ∈ Finset.range (l + 3), ω ^ r := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt) ?_ ?_ ?_
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective (l + 3) h
      · intro r hr
        refine ⟨(r : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
      · intro _ _; rfl
    rw [hsum_range]
    have hω_pow : ω ^ (l + 3) = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : ((l + 3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ)) =
          (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hR_ne' : ((l : ℂ) + 3) ≠ 0 := by exact_mod_cast (show l + 3 ≠ 0 by omega)
        have h1 : (((l + 3 : ℕ) : ℝ) : ℂ) = ((l + 3 : ℕ) : ℂ) := by norm_cast
        rw [h1]; push_cast; field_simp [hR_ne']
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a.val : ℤ) - (b.val : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hne_val : a.val ≠ b.val := fun h => hab (ZMod.val_injective (l + 3) h)
      have him : ((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ) = (m : ℝ) := by
        have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hEq : (((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * ↑Real.pi * Complex.I * ((a.val : ℝ) - (b.val : ℝ)) / ((l + 3 : ℕ) : ℝ) := by
                push_cast; ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        have hC := mul_right_cancel₀ hI hEq
        exact_mod_cast hC
      have hmul : (a.val : ℤ) - (b.val : ℤ) = m * ((l + 3 : ℕ) : ℤ) := by
        have hR : (a.val : ℝ) - (b.val : ℝ) = (m : ℝ) * ((l + 3 : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
          rw [← him]; field_simp
        exact_mod_cast hR
      have ha_lt : a.val < l + 3 := a.val_lt
      have hb_lt : b.val < l + 3 := b.val_lt
      have hm0 : m = 0 := by
        by_contra hm_ne
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have : m ≤ -1 := by omega
          have : m * ((l + 3 : ℕ) : ℤ) ≤ -((l + 3 : ℕ) : ℤ) := by nlinarith
          omega
        · have : 1 ≤ m := by omega
          have : ((l + 3 : ℕ) : ℤ) ≤ m * ((l + 3 : ℕ) : ℤ) := by nlinarith
          omega
      rw [hm0, zero_mul] at hmul
      omega
    have hgeom := mul_geom_sum ω (l + 3)
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)

noncomputable def gridChar (l k : ℕ) (m z : Grid l k) : ℂ :=
  ∏ j : Fin k, ∏ d : Fin 3, zmodChar (l + 3) (m j d) (z j d)

lemma gridChar_norm (l k : ℕ) (m z : Grid l k) : ‖gridChar l k m z‖ = 1 := by
  unfold gridChar zmodChar
  rw [norm_prod]
  apply Finset.prod_eq_one; intro j _
  rw [norm_prod]
  apply Finset.prod_eq_one; intro d _
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (((m j d).val : ℝ) * ((z j d).val : ℝ)) / ((l + 3 : ℕ) : ℝ)) =
      (((2 * Real.pi * ((m j d).val * (z j d).val) / ((l + 3 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma zmodChar_conj_eq_neg (l : ℕ) (a x : ZMod (l + 3)) :
    starRingEnd ℂ (zmodChar (l + 3) a x) = zmodChar (l + 3) (-a) x := by
  unfold zmodChar
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  by_cases h0 : a = 0
  · simp [h0]
  · have hneg : (-a).val = l + 3 - a.val := zmod_val_neg h0
    have hle : a.val ≤ l + 3 := a.val_lt.le
    rw [hneg]
    have hsub : (((l + 3 - a.val : ℕ) : ℝ) : ℂ) = ((l : ℂ) + 3) - (a.val : ℂ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hne : ((l : ℂ) + 3) ≠ 0 := by exact_mod_cast (show l + 3 ≠ 0 by omega)
    have hdiff : (2 * (Real.pi : ℂ) * Complex.I * ((((l + 3 - a.val : ℕ) : ℝ) : ℂ) * ((x.val : ℝ) : ℂ)) /
          (((l + 3 : ℕ) : ℝ) : ℂ)) =
        (2 * (Real.pi : ℂ) * (-Complex.I) * (((a.val : ℝ) : ℂ) * ((x.val : ℝ) : ℂ)) /
          (((l + 3 : ℕ) : ℝ) : ℂ)) +
        ((x.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsub]; push_cast; field_simp [hne]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma gridChar_conj_eq_neg (l k : ℕ) (m z : Grid l k) :
    starRingEnd ℂ (gridChar l k m z) = gridChar l k (fun j d => -(m j d)) z := by
  unfold gridChar
  simp only [map_prod]
  apply Finset.prod_congr rfl; intro j _
  apply Finset.prod_congr rfl; intro d _
  exact zmodChar_conj_eq_neg l (m j d) (z j d)

lemma torusChar_orth (l : ℕ) (a b : Torus l) :
    ∑ u : Torus l, ∏ d : Fin 3,
        zmodChar (l + 3) (a d) (u d) * starRingEnd ℂ (zmodChar (l + 3) (b d) (u d)) =
      if a = b then (((l + 3) ^ 3 : ℕ) : ℂ) else 0 := by
  have hps2 : ∑ u : Torus l, ∏ d : Fin 3,
        zmodChar (l + 3) (a d) (u d) * starRingEnd ℂ (zmodChar (l + 3) (b d) (u d)) =
      ∏ d : Fin 3, ∑ x : ZMod (l + 3),
        zmodChar (l + 3) (a d) x * starRingEnd ℂ (zmodChar (l + 3) (b d) x) := by
    convert (Fintype.prod_sum (fun d x =>
      zmodChar (l + 3) (a d) x * starRingEnd ℂ (zmodChar (l + 3) (b d) x))).symm
  rw [hps2]
  simp_rw [zmodChar_sum_orth]
  by_cases hmj : a = b
  · subst hmj
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  · simp only [hmj, ite_false]
    have hex : ∃ d : Fin 3, a d ≠ b d := by
      by_contra h; push Not at h; exact hmj (funext h)
    obtain ⟨d, hd⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])

lemma gridChar_orth (l k : ℕ) (m m' : Grid l k) :
    ∑ z : Grid l k, gridChar l k m z * starRingEnd ℂ (gridChar l k m' z) =
      if m = m' then ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) else 0 := by
  have h1 : ∀ z : Grid l k,
      gridChar l k m z * starRingEnd ℂ (gridChar l k m' z) =
      ∏ j : Fin k, ∏ d : Fin 3,
        zmodChar (l + 3) (m j d) (z j d) * starRingEnd ℂ (zmodChar (l + 3) (m' j d) (z j d)) := by
    intro z
    unfold gridChar
    simp only [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps : ∑ z : Grid l k, ∏ j : Fin k, ∏ d : Fin 3,
        zmodChar (l + 3) (m j d) (z j d) * starRingEnd ℂ (zmodChar (l + 3) (m' j d) (z j d)) =
      ∏ j : Fin k, ∑ u : Torus l, ∏ d : Fin 3,
        zmodChar (l + 3) (m j d) (u d) * starRingEnd ℂ (zmodChar (l + 3) (m' j d) (u d)) := by
    convert (Fintype.prod_sum (fun (j : Fin k) (u : Torus l) => ∏ d : Fin 3,
      zmodChar (l + 3) (m j d) (u d) * starRingEnd ℂ (zmodChar (l + 3) (m' j d) (u d)))).symm
  rw [hps]
  simp_rw [torusChar_orth]
  by_cases hm : m = m'
  · subst hm
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hm, ite_false]
    have hex : ∃ j : Fin k, m j ≠ m' j := by
      by_contra h; push Not at h; exact hm (funext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

noncomputable def gridHat (l k : ℕ) (g : Grid l k → ℝ) (m : Grid l k) : ℂ :=
  ∑ z : Grid l k, (g z : ℂ) * starRingEnd ℂ (gridChar l k m z)

lemma gridHat_neg (l k : ℕ) (g : Grid l k → ℝ) (m : Grid l k) :
    gridHat l k g (fun j d => -(m j d)) = starRingEnd ℂ (gridHat l k g m) := by
  unfold gridHat
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl; intro z _
  rw [Complex.conj_conj, gridChar_conj_eq_neg]
  have hneg2 : (fun j d => - -(m j d)) = m := by funext j d; simp
  rw [hneg2]

lemma grid_inv (l k : ℕ) (g : Grid l k → ℝ) (z : Grid l k) :
    (g z : ℂ) = (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
      ∑ m : Grid l k, gridHat l k g m * gridChar l k m z := by
  have hN_ne : ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (by positivity))
  unfold gridHat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ z' : Grid l k,
      ∑ m : Grid l k, (g z' : ℂ) * starRingEnd ℂ (gridChar l k m z') * gridChar l k m z =
      (g z' : ℂ) * ∑ m : Grid l k, gridChar l k z m * starRingEnd ℂ (gridChar l k z' m) := by
    intro z'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    have hsym : ∀ a b : Grid l k, gridChar l k a b = gridChar l k b a := by
      intro a b; unfold gridChar zmodChar
      apply Finset.prod_congr rfl; intro j _
      apply Finset.prod_congr rfl; intro d _
      congr 1; ring
    rw [hsym m z, hsym m z']; ring
  simp_rw [hswap, gridChar_orth]
  rw [Finset.sum_eq_single z]
  · simp only [ite_true]; field_simp
  · intro z' _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ z) h

lemma grid_plancherel (l k : ℕ) (u v : Grid l k → ℝ) :
    (∑ z : Grid l k, (u z : ℂ) * (v z : ℂ)) =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
        ∑ m : Grid l k, gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := by
  have hN_ne : ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (by positivity))
  have hinner : ∑ m : Grid l k, gridHat l k u m * starRingEnd ℂ (gridHat l k v m) =
      (∑ z : Grid l k, (u z : ℂ) * (v z : ℂ)) * ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) := by
    unfold gridHat
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ z₁ : Grid l k,
        ∑ m : Grid l k, ∑ z₂ : Grid l k,
          (u z₁ : ℂ) * starRingEnd ℂ (gridChar l k m z₁) * ((v z₂ : ℂ) * gridChar l k m z₂) =
        ∑ z₂ : Grid l k, (u z₁ : ℂ) * (v z₂ : ℂ) *
          ∑ m : Grid l k, gridChar l k z₂ m * starRingEnd ℂ (gridChar l k z₁ m) := by
      intro z₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      have hsym : ∀ a b : Grid l k, gridChar l k a b = gridChar l k b a := by
        intro a b; unfold gridChar zmodChar
        apply Finset.prod_congr rfl; intro j _
        apply Finset.prod_congr rfl; intro d _
        congr 1; ring
      rw [hsym m z₁, hsym m z₂]; ring
    simp_rw [hstep, gridChar_orth]
    have hdiag : ∀ z₁ : Grid l k,
        ∑ z₂ : Grid l k, (u z₁ : ℂ) * (v z₂ : ℂ) *
          (if z₂ = z₁ then ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) else 0) =
        (u z₁ : ℂ) * (v z₁ : ℂ) * ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) := by
      intro z₁
      rw [Finset.sum_eq_single z₁]
      · simp
      · intro z₂ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    simp_rw [hdiag]
  rw [hinner]
  field_simp

lemma grid_parseval (l k : ℕ) (g : Grid l k → ℝ) :
    ∑ z : Grid l k, (g z) ^ 2 =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k)) * ∑ m : Grid l k, ‖gridHat l k g m‖ ^ 2 := by
  have h := congr_arg Complex.re (grid_plancherel l k g g)
  have hL : (∑ z : Grid l k, (g z : ℂ) * (g z : ℂ)).re = ∑ z : Grid l k, (g z) ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hR : ((1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
      ∑ m : Grid l k, gridHat l k g m * starRingEnd ℂ (gridHat l k g m)).re =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k)) * ∑ m : Grid l k, ‖gridHat l k g m‖ ^ 2 := by
    have hmul : ∀ m : Grid l k, gridHat l k g m * starRingEnd ℂ (gridHat l k g m) =
        ((‖gridHat l k g m‖ ^ 2 : ℝ) : ℂ) := fun m => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hmul, ← Complex.ofReal_sum]
    have hfac : (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) =
        (((1 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hfac, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hL, ← hR]
  exact h

lemma zmodChar_add_one (l : ℕ) (a x : ZMod (l + 3)) :
    zmodChar (l + 3) a (x + 1) =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / ((l + 3 : ℕ) : ℝ)) * zmodChar (l + 3) a x := by
  unfold zmodChar
  rw [← Complex.exp_add]
  by_cases hwrap : x.val + 1 < l + 3
  · have hval : (x + 1).val = x.val + 1 := by
      have hc : (((x.val + 1 : ℕ) : ZMod (l + 3))) = x + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hc, ZMod.val_natCast_of_lt hwrap]
    rw [hval]; congr 1; push_cast; ring
  · have hx_top : x.val = l + 2 := by have := x.val_lt; omega
    have hval : (x + 1).val = 0 := by
      have hc : (((l + 3 : ℕ) : ZMod (l + 3))) = x + 1 := by
        have h1 : (((l + 2 : ℕ) : ZMod (l + 3))) = x := by rw [← hx_top, ZMod.natCast_zmod_val]
        have h2 : (((l + 3 : ℕ) : ZMod (l + 3))) = (((l + 2 : ℕ) : ZMod (l + 3))) + 1 := by
          push_cast; ring
        rw [h2, h1]
      rw [← hc, ZMod.natCast_self, ZMod.val_zero]
    rw [hval, hx_top]
    have hne : ((l : ℂ) + 3) ≠ 0 := by exact_mod_cast (show l + 3 ≠ 0 by omega)
    have hEq : (2 * ↑Real.pi * Complex.I * (a.val : ℝ) / ((l + 3 : ℕ) : ℝ)) +
        (2 * ↑Real.pi * Complex.I * ((a.val : ℝ) * ((l + 2 : ℕ) : ℝ)) / ((l + 3 : ℕ) : ℝ)) =
        ((a.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hne]; ring
    rw [hEq, Complex.exp_int_mul_two_pi_mul_I]; simp

lemma gridChar_update_edgeTip (l k : ℕ) (m z : Grid l k) (j : Fin k) (d : Fin 3) :
    gridChar l k m (Function.update z j (edgeTip (z j) d)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) *
        gridChar l k m z := by
  unfold gridChar
  have hrow : ∀ r : Fin k,
      (∏ i : Fin 3, zmodChar (l + 3) (m r i) ((Function.update z j (edgeTip (z j) d)) r i)) =
      (if r = j then Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) else 1) *
        (∏ i : Fin 3, zmodChar (l + 3) (m r i) (z r i)) := by
    intro r
    by_cases hr : r = j
    · subst hr
      simp only [ite_true, Function.update_self]
      have hcol : ∀ i : Fin 3,
          zmodChar (l + 3) (m r i) (edgeTip (z r) d i) =
          (if i = d then Complex.exp (2 * Real.pi * Complex.I * ((m r d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) else 1) *
            zmodChar (l + 3) (m r i) (z r i) := by
        intro i
        by_cases hi : i = d
        · subst hi; simp only [ite_true, edgeTip]; exact zmodChar_add_one l (m r i) (z r i)
        · simp [hi, edgeTip]
      simp_rw [hcol, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    · simp [hr]
  simp_rw [hrow, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

lemma gridHat_shift (l k : ℕ) (g : Grid l k → ℝ) (j : Fin k) (d : Fin 3) (m : Grid l k) :
    gridHat l k (fun z => g (Function.update z j (edgeTip (z j) d)) - g z) m =
      (Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1) *
        gridHat l k g m := by
  unfold gridHat
  have hsub : ∑ z : Grid l k, ((g (Function.update z j (edgeTip (z j) d)) - g z : ℝ) : ℂ) *
        starRingEnd ℂ (gridChar l k m z) =
      (∑ z : Grid l k, (g (Function.update z j (edgeTip (z j) d)) : ℂ) *
        starRingEnd ℂ (gridChar l k m z)) -
      ∑ z : Grid l k, (g z : ℂ) * starRingEnd ℂ (gridChar l k m z) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _; push_cast; ring
  rw [hsub, sub_mul, one_mul]
  congr 1
  let stepE : Equiv.Perm (Grid l k) :=
    { toFun := fun z => Function.update z j (edgeTip (z j) d)
      invFun := fun z => Function.update z j (fun i => if i = d then z j d - 1 else z j i)
      left_inv := fun z => by
        funext r i
        by_cases hr : r = j
        · subst hr; simp only [Function.update_self, edgeTip]
          by_cases hi : i = d
          · subst hi; simp
          · simp [hi]
        · simp [Function.update_of_ne hr]
      right_inv := fun z => by
        funext r i
        by_cases hr : r = j
        · subst hr; simp only [Function.update_self, edgeTip]
          by_cases hi : i = d
          · subst hi; simp
          · simp [hi]
        · simp [Function.update_of_ne hr] }
  have hstep_char : ∀ z : Grid l k,
      starRingEnd ℂ (gridChar l k m z) =
        Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) *
          starRingEnd ℂ (gridChar l k m (stepE z)) := by
    intro z
    have h1 := congr_arg (starRingEnd ℂ) (gridChar_update_edgeTip l k m z j d)
    simp only [map_mul, ← Complex.exp_conj, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I] at h1
    have h2 := congr_arg
      (fun w => Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) * w) h1
    rw [← mul_assoc, ← Complex.exp_add] at h2
    have hzero : 2 * ↑Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ) +
        2 * ↑Real.pi * (-Complex.I) * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ) = 0 := by ring
    rw [hzero, Complex.exp_zero, one_mul] at h2
    exact h2.symm
  have hrew : ∑ z : Grid l k, (g (Function.update z j (edgeTip (z j) d)) : ℂ) *
        starRingEnd ℂ (gridChar l k m z) =
      Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) *
        ∑ z : Grid l k, (g (stepE z) : ℂ) * starRingEnd ℂ (gridChar l k m (stepE z)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [hstep_char z]
    have hs : stepE z = Function.update z j (edgeTip (z j) d) := rfl
    rw [hs]; ring
  rw [hrew, Equiv.sum_comp stepE (fun z => (g z : ℂ) * starRingEnd ℂ (gridChar l k m z))]

noncomputable def freeEig (l k : ℕ) (m : Grid l k) : ℝ :=
  ∑ j : Fin k, ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3)))

noncomputable def freeEnergyInner (l k : ℕ) (u v : Grid l k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : Grid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (u (Function.update z j (edgeTip (z j) d)) - u z) *
      (v (Function.update z j (edgeTip (z j) d)) - v z)

lemma freeEnergyInner_self (l k : ℕ) (g : Grid l k → ℝ) :
    freeEnergyInner l k g g = freeEnergy l k g := by
  unfold freeEnergyInner freeEnergy
  congr 1; apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro d _; ring

lemma grid_freeEnergyInner_fourier (l k : ℕ) (u v : Grid l k → ℝ) :
    freeEnergyInner l k u v =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k)) *
        (∑ m : Grid l k, ((freeEig l k m : ℂ) * gridHat l k u m *
          starRingEnd ℂ (gridHat l k v m))).re := by
  unfold freeEnergyInner
  have hcomm : ∑ z : Grid l k, ∑ j : Fin k, ∑ d : Fin 3,
        (u (Function.update z j (edgeTip (z j) d)) - u z) *
          (v (Function.update z j (edgeTip (z j) d)) - v z) =
      ∑ j : Fin k, ∑ d : Fin 3, ∑ z : Grid l k,
        (u (Function.update z j (edgeTip (z j) d)) - u z) *
          (v (Function.update z j (edgeTip (z j) d)) - v z) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
  rw [hcomm]
  have hterm : ∀ (j : Fin k) (d : Fin 3),
      ((∑ z : Grid l k, (u (Function.update z j (edgeTip (z j) d)) - u z) *
        (v (Function.update z j (edgeTip (z j) d)) - v z) : ℝ) : ℂ) =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * ∑ m : Grid l k,
        ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
          gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := by
    intro j d
    have hp := grid_plancherel l k
      (fun z => u (Function.update z j (edgeTip (z j) d)) - u z)
      (fun z => v (Function.update z j (edgeTip (z j) d)) - v z)
    rw [Complex.ofReal_sum]
    have hL : ∑ z : Grid l k, (((u (Function.update z j (edgeTip (z j) d)) - u z) *
        (v (Function.update z j (edgeTip (z j) d)) - v z) : ℝ) : ℂ) =
        ∑ z : Grid l k, ((u (Function.update z j (edgeTip (z j) d)) - u z : ℝ) : ℂ) *
          ((v (Function.update z j (edgeTip (z j) d)) - v z : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun z _ => Complex.ofReal_mul _ _
    rw [hL, hp]
    congr 1; apply Finset.sum_congr rfl; intro m _
    rw [gridHat_shift, gridHat_shift, map_mul]
    set θ : ℝ := 2 * Real.pi * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)
    have hθ_eq : 2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3) = θ := by
      dsimp [θ]; push_cast; rfl
    have harg : 2 * ↑Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ) = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg, hθ_eq]
    have hsq : (Complex.exp ((θ : ℂ) * Complex.I) - 1) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
        ((2 * (1 - Real.cos θ) : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply, Complex.exp_mul_I]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq θ
      exact_mod_cast (by nlinarith : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ = 2 * (1 - Real.cos θ))
    calc (Complex.exp ((θ : ℂ) * Complex.I) - 1) * gridHat l k u m *
          (starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) - 1) * starRingEnd ℂ (gridHat l k v m))
        = ((Complex.exp ((θ : ℂ) * Complex.I) - 1) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) - 1)) *
            gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := by ring
      _ = ((2 * (1 - Real.cos θ) : ℝ) : ℂ) * gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := by rw [hsq]
  have hC : ((∑ j : Fin k, ∑ d : Fin 3, ∑ z : Grid l k,
        (u (Function.update z j (edgeTip (z j) d)) - u z) *
          (v (Function.update z j (edgeTip (z j) d)) - v z) : ℝ) : ℂ) =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * (2 : ℂ) *
        ∑ m : Grid l k, ((freeEig l k m : ℂ) * gridHat l k u m * starRingEnd ℂ (gridHat l k v m)) := by
    rw [Complex.ofReal_sum]
    have hinner : ∀ j : Fin k,
        ((∑ d : Fin 3, ∑ z : Grid l k,
          (u (Function.update z j (edgeTip (z j) d)) - u z) *
            (v (Function.update z j (edgeTip (z j) d)) - v z) : ℝ) : ℂ) =
        ∑ d : Fin 3, ((∑ z : Grid l k,
          (u (Function.update z j (edgeTip (z j) d)) - u z) *
            (v (Function.update z j (edgeTip (z j) d)) - v z) : ℝ) : ℂ) :=
      fun _ => Complex.ofReal_sum _ _
    simp_rw [hinner, hterm]
    have hpull1 : ∀ j : Fin k,
        ∑ d : Fin 3, (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
          ∑ m : Grid l k, ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
            gridHat l k u m * starRingEnd ℂ (gridHat l k v m) =
        (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * ∑ d : Fin 3, ∑ m : Grid l k,
          ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
            gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := fun j => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull1]
    rw [← Finset.mul_sum, mul_assoc]
    congr 1
    calc ∑ j : Fin k, ∑ d : Fin 3, ∑ m : Grid l k,
            ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
              gridHat l k u m * starRingEnd ℂ (gridHat l k v m)
        = ∑ j : Fin k, ∑ m : Grid l k, ∑ d : Fin 3,
            ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
              gridHat l k u m * starRingEnd ℂ (gridHat l k v m) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m : Grid l k, ∑ j : Fin k, ∑ d : Fin 3,
            ((2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) : ℝ) : ℂ) *
              gridHat l k u m * starRingEnd ℂ (gridHat l k v m) := Finset.sum_comm
      _ = (2 : ℂ) * ∑ m : Grid l k, ((freeEig l k m : ℂ) * gridHat l k u m * starRingEnd ℂ (gridHat l k v m)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          unfold freeEig
          simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro d _
          push_cast; ring
  have hre := congr_arg Complex.re hC
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hreal_fac : ((1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * (2 : ℂ)) =
      (((2 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k) : ℝ) : ℂ)) := by push_cast; ring
  rw [hreal_fac, Complex.re_ofReal_mul]
  ring

lemma grid_freeEnergy_fourier (l k : ℕ) (g : Grid l k → ℝ) :
    freeEnergy l k g =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k)) *
        ∑ m : Grid l k, freeEig l k m * ‖gridHat l k g m‖ ^ 2 := by
  rw [← freeEnergyInner_self, grid_freeEnergyInner_fourier]
  congr 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma one_sub_cos_zmod_eq_dist (l : ℕ) (a : ZMod (l + 3)) :
    1 - Real.cos (2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)) =
      1 - Real.cos (2 * Real.pi * (zmodDist (l + 3) a 0 : ℝ) / ((l : ℝ) + 3)) := by
  unfold zmodDist
  simp only [zero_sub, sub_zero]
  rcases le_total (-a).val a.val with hle | hle
  · rw [min_eq_left hle]
    by_cases ha : a = 0
    · simp [ha]
    · have hneg : (-a).val = l + 3 - a.val := zmod_val_neg ha
      rw [hneg, Nat.cast_sub a.val_lt.le]
      have harg : 2 * Real.pi * (((l + 3 : ℕ) : ℝ) - (a.val : ℝ)) / ((l : ℝ) + 3) =
          2 * Real.pi - 2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3) := by
        have hpos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
        push_cast; field_simp
      rw [harg, Real.cos_two_pi_sub]
  · rw [min_eq_right hle]

lemma one_sub_cos_zmod_ge_sq (l : ℕ) (a : ZMod (l + 3)) :
    8 / ((l : ℝ) + 3) ^ 2 * (zmodDist (l + 3) a 0 : ℝ) ^ 2 ≤
      1 - Real.cos (2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)) := by
  rw [one_sub_cos_zmod_eq_dist]
  let R : ℝ := (l : ℝ) + 3
  let d : ℕ := zmodDist (l + 3) a 0
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hd_le : 2 * d ≤ l + 3 := by
    dsimp only [d, zmodDist]; simp only [zero_sub, sub_zero]
    by_cases ha : a = 0
    · simp [ha]
    · have hneg : (-a).val = l + 3 - a.val := zmod_val_neg ha
      have hlt := a.val_lt
      omega
  set x : ℝ := Real.pi * (d : ℝ) / R
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ Real.pi / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hR_pos (by norm_num)]
    have hdR : 2 * (d : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hd_le
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hx_nn hx_le
  have hcos_eq : 1 - Real.cos (2 * Real.pi * (d : ℝ) / R) = 2 * Real.sin x ^ 2 := by
    have h2 : 2 * Real.pi * (d : ℝ) / R = 2 * x := by dsimp [x]; ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [hcos_eq]
  have hsq : (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have heq : 2 * (2 / Real.pi * x) ^ 2 = 8 / R ^ 2 * (d : ℝ) ^ 2 := by
    dsimp only [x]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  linarith

lemma freeEig_coord_ge_dist_sq (l : ℕ) (u : Torus l) :
    8 / (3 * ((l : ℝ) + 3) ^ 2) * (torusDist l u 0 : ℝ) ^ 2 ≤
      ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3))) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d : Fin 3 => (zmodDist (l + 3) (u d) 0 : ℝ))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  push_cast at hcs
  have hdist : (torusDist l u 0 : ℝ) = ∑ d : Fin 3, (zmodDist (l + 3) (u d) 0 : ℝ) := by
    unfold torusDist; push_cast; rfl
  have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => one_sub_cos_zmod_ge_sq l (u d)
  rw [← Finset.mul_sum] at hsum
  have hR_pos : (0 : ℝ) < ((l : ℝ) + 3) ^ 2 := by positivity
  rw [hdist]
  have hmul : 8 / (3 * ((l : ℝ) + 3) ^ 2) * (∑ d : Fin 3, (zmodDist (l + 3) (u d) 0 : ℝ)) ^ 2 ≤
      8 / ((l : ℝ) + 3) ^ 2 * ∑ d : Fin 3, (zmodDist (l + 3) (u d) 0 : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ 8 / (3 * ((l : ℝ) + 3) ^ 2) by positivity)
    have h2 : 8 / (3 * ((l : ℝ) + 3) ^ 2) * (3 * ∑ d : Fin 3, (zmodDist (l + 3) (u d) 0 : ℝ) ^ 2) =
        8 / ((l : ℝ) + 3) ^ 2 * ∑ d : Fin 3, (zmodDist (l + 3) (u d) 0 : ℝ) ^ 2 := by
      field_simp
    linarith
  exact hmul.trans hsum

lemma freeEig_coord_ge_gap (l : ℕ) {u : Torus l} (hu : u ≠ 0) :
    1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) ≤
      ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3))) := by
  have hex : ∃ d : Fin 3, u d ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨d, hd⟩ := hex
  have hsingle : 1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)) ≤
      ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3))) :=
    Finset.single_le_sum (f := fun i : Fin 3 => 1 - Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)))
      (fun i _ => by linarith [Real.cos_le_one (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3))])
      (Finset.mem_univ d)
  refine le_trans ?_ hsingle
  rw [one_sub_cos_zmod_eq_dist]
  have hd_pos : 1 ≤ zmodDist (l + 3) (u d) 0 :=
    Nat.pos_of_ne_zero fun h0 => hd ((zmodDist_eq_zero_iff (l + 3) (u d) 0).mp h0)
  have hd_le : 2 * zmodDist (l + 3) (u d) 0 ≤ l + 3 := by
    unfold zmodDist; simp only [zero_sub, sub_zero]
    have hneg : (-(u d)).val = l + 3 - (u d).val := zmod_val_neg hd
    have := (u d).val_lt; omega
  have hR_pos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
  have hθ1 : 2 * Real.pi / ((l : ℝ) + 3) ≤ 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) := by
    apply div_le_div_of_nonneg_right _ hR_pos.le
    have h1 : (1 : ℝ) ≤ (zmodDist (l + 3) (u d) 0 : ℝ) := by exact_mod_cast hd_pos
    nlinarith [Real.pi_pos]
  have hθ2 : 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) ≤ Real.pi := by
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * (zmodDist (l + 3) (u d) 0 : ℝ) ≤ (l : ℝ) + 3 := by exact_mod_cast hd_le
    nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, hθ1.trans hθ2⟩ ⟨by positivity, hθ2⟩ hθ1
  linarith

lemma freeEig_coord_ge_two_gap (l : ℕ) (hl : 3 ≤ l) {u : Torus l} (hu : 2 ≤ torusDist l u 0) :
    2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) ≤
      ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3))) := by
  have hR_pos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
  by_cases htwo : ∃ d₁ d₂ : Fin 3, d₁ ≠ d₂ ∧ u d₁ ≠ 0 ∧ u d₂ ≠ 0
  · obtain ⟨d₁, d₂, hne, h1, h2⟩ := htwo
    have hge1 : ∀ d : Fin 3, u d ≠ 0 →
        1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) ≤
          1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)) := by
      intro d hd
      rw [one_sub_cos_zmod_eq_dist]
      have hd_pos : 1 ≤ zmodDist (l + 3) (u d) 0 :=
        Nat.pos_of_ne_zero fun h0 => hd ((zmodDist_eq_zero_iff (l + 3) (u d) 0).mp h0)
      have hd_le : 2 * zmodDist (l + 3) (u d) 0 ≤ l + 3 := by
        unfold zmodDist; simp only [zero_sub, sub_zero]
        have hneg : (-(u d)).val = l + 3 - (u d).val := zmod_val_neg hd
        have := (u d).val_lt; omega
      have hθ1 : 2 * Real.pi / ((l : ℝ) + 3) ≤ 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        have : (1 : ℝ) ≤ (zmodDist (l + 3) (u d) 0 : ℝ) := by exact_mod_cast hd_pos
        nlinarith [Real.pi_pos]
      have hθ2 : 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) ≤ Real.pi := by
        rw [div_le_iff₀ hR_pos]
        have : 2 * (zmodDist (l + 3) (u d) 0 : ℝ) ≤ (l : ℝ) + 3 := by exact_mod_cast hd_le
        nlinarith [Real.pi_pos]
      have hcos := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, hθ1.trans hθ2⟩ ⟨by positivity, hθ2⟩ hθ1
      linarith
    have hsub : {d₁, d₂} ⊆ (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun d : Fin 3 => 1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)))
      (fun d _ _ => by linarith [Real.cos_le_one (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3))])
    rw [Finset.sum_pair hne] at hle
    linarith [hge1 d₁ h1, hge1 d₂ h2]
  · push Not at htwo
    have hex : ∃ d : Fin 3, 2 ≤ zmodDist (l + 3) (u d) 0 := by
      by_contra hall; push Not at hall
      have hsum : ∑ d : Fin 3, zmodDist (l + 3) (u d) 0 ≤ 1 := by
        by_cases hex0 : ∃ d : Fin 3, u d ≠ 0
        · obtain ⟨d, hd⟩ := hex0
          rw [Finset.sum_eq_single d]
          · exact Nat.lt_succ_iff.mp (hall d)
          · intro d' _ hne
            have : u d' = 0 := htwo d d' hne.symm hd
            rw [this, zmodDist_self]
          · intro h; exact absurd (Finset.mem_univ d) h
        · push Not at hex0
          have h0 : ∑ d : Fin 3, zmodDist (l + 3) (u d) 0 = 0 :=
            Finset.sum_eq_zero fun d _ => by rw [hex0 d, zmodDist_self]
          omega
      have hu' : 2 ≤ ∑ d : Fin 3, zmodDist (l + 3) (u d) 0 := hu
      omega
    obtain ⟨d, hd⟩ := hex
    have hsingle : 1 - Real.cos (2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)) ≤
        ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3))) :=
      Finset.single_le_sum (f := fun i : Fin 3 => 1 - Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)))
        (fun i _ => by linarith [Real.cos_le_one (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3))])
        (Finset.mem_univ d)
    refine le_trans ?_ hsingle
    rw [one_sub_cos_zmod_eq_dist]
    have hd_ne : u d ≠ 0 := fun h => by rw [h, zmodDist_self] at hd; omega
    have hd_le : 2 * zmodDist (l + 3) (u d) 0 ≤ l + 3 := by
      unfold zmodDist; simp only [zero_sub, sub_zero]
      have hneg : (-(u d)).val = l + 3 - (u d).val := zmod_val_neg hd_ne
      have := (u d).val_lt; omega
    have hθ1 : 2 * (2 * Real.pi / ((l : ℝ) + 3)) ≤ 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) := by
      rw [show 2 * (2 * Real.pi / ((l : ℝ) + 3)) = 2 * Real.pi * 2 / ((l : ℝ) + 3) by ring]
      apply div_le_div_of_nonneg_right _ hR_pos.le
      have : (2 : ℝ) ≤ (zmodDist (l + 3) (u d) 0 : ℝ) := by exact_mod_cast hd
      nlinarith [Real.pi_pos]
    have hθ2 : 2 * Real.pi * (zmodDist (l + 3) (u d) 0 : ℝ) / ((l : ℝ) + 3) ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have : 2 * (zmodDist (l + 3) (u d) 0 : ℝ) ≤ (l : ℝ) + 3 := by exact_mod_cast hd_le
      nlinarith [Real.pi_pos]
    have hcos_mono := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, hθ1.trans hθ2⟩ ⟨by positivity, hθ2⟩ hθ1
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
      have hle_pi3 : 2 * Real.pi / ((l : ℝ) + 3) ≤ Real.pi / 3 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num)]
        have hlR : (6 : ℝ) ≤ (l : ℝ) + 3 := by exact_mod_cast (show 6 ≤ l + 3 by omega)
        nlinarith [Real.pi_pos]
      have hmono := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, hle_pi3.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle_pi3
      rw [Real.cos_pi_div_three] at hmono
      exact hmono
    have hdouble : 1 - Real.cos (2 * (2 * Real.pi / ((l : ℝ) + 3))) =
        2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 + Real.cos (2 * Real.pi / ((l : ℝ) + 3))) := by
      rw [Real.cos_two_mul]; ring
    have hgap_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
      linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
    nlinarith

lemma freeEig_ge_k_plus_one_gap (l k : ℕ) (hl : 3 ≤ l) {m : Grid l k}
    (hnonzero : ∀ j : Fin k, m j ≠ 0)
    (hnot6 : ¬ ∀ j : Fin k, torusDist l (m j) 0 = 1) :
    ((k : ℝ) + 1) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) ≤ freeEig l k m := by
  push Not at hnot6
  obtain ⟨j0, hj0⟩ := hnot6
  have hj0_ge : 2 ≤ torusDist l (m j0) 0 := by
    have hpos : 0 < torusDist l (m j0) 0 :=
      Nat.pos_of_ne_zero fun h0 => hnonzero j0 ((torusDist_eq_zero_iff l (m j0) 0).mp h0)
    omega
  unfold freeEig
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h1 := freeEig_coord_ge_two_gap l hl hj0_ge
  have h2 : ∑ j ∈ Finset.univ.erase j0,
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) ≤
      ∑ j ∈ Finset.univ.erase j0,
        ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / ((l : ℝ) + 3))) :=
    Finset.sum_le_sum fun j _ => freeEig_coord_ge_gap l (hnonzero j)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact j0.elim0
  rw [Nat.cast_sub hk1] at h2
  push_cast at h2
  linarith

end GridFourier

end FerroPermCmp
