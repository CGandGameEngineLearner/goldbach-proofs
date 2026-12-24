import Mathlib

/-!
# Task L-center-manuscripts-unit-relative-mahler

Source of the statement: Taoyu Zhu, Hilbert tenth problem in two variables: number fields and
finitely generated subrings, Section 6. The proof uses Mathlib only. The key Mathlib results
are `NumberField.exists_nat_le_mulHeight₁` (a positive denominator `N` of `x` with
`N ≤ mulHeight₁ x`), `NumberField.mulHeight₁_eq` (the product formula for the relative
height) and `NumberField.Embeddings.range_eval_eq_rootSet_minpoly` (the complex roots of the
minimal polynomial are the images under the field embeddings).

Steps of the proof. Let `N` be the denominator and `y = N * x`, an algebraic integer. Let `g`
be the monic minimal polynomial of `y` over the integers. Its degree is at most the field
degree. The polynomial `f = g (N * X)` has the root `x`, the same degree, and the leading
coefficient `N ^ deg g`. Its complex roots are `w / N`, where `w` is a complex root of `g`.
Each `w` is the image of `y` under a field embedding. Thus the absolute value of `w` is at
most `N` times the relative height of `x`. Each factor `N * max 1 (|w| / N)` is thus at most
the square of `exp n`.
-/

namespace UnitRelativeMahlerAux

open Polynomial

/-- The value of an infinite place is at most the relative multiplicative height. -/
theorem place_le_height {K : Type} [Field K] [NumberField K] (x : K)
    (v : NumberField.InfinitePlace K) : v x ≤ Height.mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ w : NumberField.FinitePlace K, max (w x) 1 :=
    one_le_finprod fun _ => le_max_right _ _
  have h2 : max (v x) 1 ≤ ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult := by
    calc max (v x) 1
        = ∏ w : NumberField.InfinitePlace K, (if w = v then max (v x) 1 else 1) := by simp
      _ ≤ ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult := by
        refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
        · split_ifs
          · exact le_trans zero_le_one (le_max_right _ _)
          · exact zero_le_one
        · split_ifs with h
          · subst h
            exact le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
          · exact one_le_pow₀ (le_max_right _ _)
  have h3 : (0 : ℝ) ≤ ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  calc v x ≤ max (v x) 1 := le_max_left _ _
    _ ≤ ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult := h2
    _ ≤ (∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult) *
          ∏ᶠ w : NumberField.FinitePlace K, max (w x) 1 := le_mul_of_one_le_right h3 h1

theorem main {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ)
    (hd : Module.finrank ℚ K ≤ n) (hh : Height.logHeight₁ x ≤ (n : ℝ)) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧
      e ≤ 2 * n ∧ ∃ (c : ℂ) (z : Fin e → ℂ),
        Polynomial.map (Int.castRingHom ℂ) f =
          Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧
        ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * ((2 * n : ℕ) : ℝ)) := by
  classical
  obtain ⟨N, hN0, hNle, hNint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hHle : Height.mulHeight₁ x ≤ Real.exp n := by
    have hpos := Height.mulHeight₁_pos x
    have h1 := Real.exp_le_exp.mpr hh
    rwa [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log hpos] at h1
  have hE : (1 : ℝ) ≤ Real.exp n := Real.one_le_exp (Nat.cast_nonneg n)
  have hNE : (N : ℝ) ≤ Real.exp n := hNle.trans hHle
  have hgm : (minpoly ℤ ((N : K) * x)).Monic := minpoly.monic hNint
  have hgy : Polynomial.aeval ((N : K) * x) (minpoly ℤ ((N : K) * x)) = 0 := minpoly.aeval ℤ _
  have hgQ : minpoly ℚ ((N : K) * x) = (minpoly ℤ ((N : K) * x)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hNint
  have hgdeg : (minpoly ℤ ((N : K) * x)).natDegree ≤ n := by
    have h1 : (minpoly ℚ ((N : K) * x)).natDegree ≤ Module.finrank ℚ K := minpoly.natDegree_le _
    rw [hgQ, hgm.natDegree_map] at h1
    exact h1.trans hd
  have hpm : ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).Monic := hgm.map _
  have hps : ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hpdeg : ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).natDegree =
      (minpoly ℤ ((N : K) * x)).natDegree := hgm.natDegree_map _
  have hprod := hps.eq_prod_roots_of_monic hpm
  have hlen : ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length =
      (minpoly ℤ ((N : K) * x)).natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hpdeg]
  have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hroot : ∀ w ∈ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList,
      ‖w‖ ≤ N * Real.exp n := by
    intro w hw
    have hw' := Multiset.mem_toList.mp hw
    have h0 : Polynomial.eval w ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)) = 0 :=
      Polynomial.isRoot_of_mem_roots hw'
    have hw2 : w ∈ (minpoly ℚ ((N : K) * x)).rootSet ℂ := by
      rw [hgQ]
      refine Polynomial.mem_rootSet.mpr ⟨(hgm.map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact h0
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ ((N : K) * x)] at hw2
    obtain ⟨φ, rfl⟩ := hw2
    have h3 : ‖φ ((N : K) * x)‖ = N * (NumberField.InfinitePlace.mk φ) x := by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, NumberField.InfinitePlace.apply]
    show ‖φ ((N : K) * x)‖ ≤ N * Real.exp n
    rw [h3]
    exact mul_le_mul_of_nonneg_left ((place_le_height x _).trans hHle) hNpos.le
  have hfac : ∀ w ∈ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList,
      (N : ℝ) * max 1 ‖w / (N : ℂ)‖ ≤ Real.exp (2 * n) := by
    intro w hw
    have h1 := hroot w hw
    have h2 : Real.exp (2 * n) = Real.exp n * Real.exp n := by
      rw [← Real.exp_add]
      ring_nf
    have h4 : (N : ℝ) * (‖w‖ / N) = ‖w‖ := by field_simp
    rw [norm_div, Complex.norm_natCast, mul_max_of_nonneg _ _ hNpos.le, mul_one, h4, h2]
    refine max_le ?_ ?_
    · nlinarith
    · calc ‖w‖ ≤ N * Real.exp n := h1
        _ ≤ Real.exp n * Real.exp n := by nlinarith [Real.exp_pos (n : ℝ)]
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN0
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hfdeg : ((minpoly ℤ ((N : K) * x)).comp (C (N : ℤ) * X)).natDegree =
      (minpoly ℤ ((N : K) * x)).natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hNZ, mul_one]
  have hmap : Polynomial.map (Int.castRingHom ℂ) ((minpoly ℤ ((N : K) * x)).comp (C (N : ℤ) * X)) =
      Polynomial.C ((N : ℂ) ^ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length) *
        ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          (Polynomial.X - Polynomial.C
            (((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ))) := by
    have hq : Polynomial.map (Int.castRingHom ℂ) (C (N : ℤ) * X) = C (N : ℂ) * X := by simp
    rw [Polynomial.map_comp, hq]
    have hl : ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)) =
        ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          (X - C (((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1])) := by
      conv_lhs => rw [hprod]
      rw [← List.prod_ofFn,
        List.ofFn_getElem_eq_map _ (fun a : ℂ => (X - C a : Polynomial ℂ)),
        ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    conv_lhs => rw [hl]
    have hR : ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          (C (N : ℂ) * (X - C
            (((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ)))) =
        C (N : ℂ) ^ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length *
        ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          (X - C (((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] /
            (N : ℂ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Polynomial.prod_comp, Polynomial.C_pow, ← hR]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← Polynomial.C_mul,
      mul_div_cancel₀ _ hNC]
  refine ⟨(minpoly ℤ ((N : K) * x)).comp (C (N : ℤ) * X), ?_, ?_,
    ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length, ?_, ?_,
    (N : ℂ) ^ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
    fun i => ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ),
    hmap, ?_⟩
  · intro hf0
    rw [hf0, Polynomial.map_zero] at hmap
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hNC))
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)) hmap.symm
  · rw [Polynomial.aeval_comp]
    have h5 : Polynomial.aeval x (C (N : ℤ) * X) = (N : K) * x := by simp
    rw [h5]
    exact hgy
  · rw [hlen, hfdeg]
  · rw [hlen]
    exact hgdeg.trans (by omega)
  · have h6 : ‖(N : ℂ) ^ ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length‖ *
        ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          max 1 ‖((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ)‖ =
        ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          ((N : ℝ) * max 1
            ‖((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ)‖) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow,
        Complex.norm_natCast]
    rw [h6]
    calc ∏ i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          ((N : ℝ) * max 1
            ‖((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList[i.1] / (N : ℂ)‖)
        ≤ ∏ _i : Fin ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length,
          Real.exp (2 * n) :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg hNpos.le (le_trans zero_le_one (le_max_left _ _)))
            (fun i _ => hfac _ (List.getElem_mem _))
      _ = Real.exp (2 * n) ^
          ((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((((minpoly ℤ ((N : K) * x)).map (Int.castRingHom ℂ)).roots.toList.length : ℝ) *
          ((2 * n : ℕ) : ℝ)) := by
          rw [Real.exp_nat_mul]
          push_cast
          rfl

end UnitRelativeMahlerAux

theorem Conjectures.CenterManuscripts.UnitRelativeMahler : (by
  classical
  exact let H := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧ e ≤ n ∧ ∃ (c : ℂ) (z : Fin e → ℂ), Polynomial.map (Int.castRingHom ℂ) f = Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * n); ∀ (K : Type) [Field K] [NumberField K], ∀ (x : K) (n : ℕ), Module.finrank ℚ K ≤ n → Height.logHeight₁ x ≤ (n : ℝ) → H x (2*n)) := by
  classical
  intro H K _ _ x n hd hh
  exact UnitRelativeMahlerAux.main x n hd hh
