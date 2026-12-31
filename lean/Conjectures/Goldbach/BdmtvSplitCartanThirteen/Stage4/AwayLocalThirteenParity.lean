import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteenMove

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`, Parity): Splitting of Degree-`≤ 3` Finite Places & `A_6` Newton Polygon

Proves the geometric foundations for the `SmoothAt13` Representative Theorem:
1. `evalV_mulV_1_2`, formal coord derivatives `evalDx`/`evalDy`, tangent functional `psiTan`,
   and general multiplicity-1 criterion `divHom_eq_one_of_jacobian_ne_zero`.
2. `mapDiv_single_fin_eq_sum_emb`: exact multiplicity-1 splitting of `mapDiv (single (Place.fin w) 1)`
   over all `ℚ`-algebra embeddings `(QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar`.
3. `v13_pow3_le_thirteen_of_deg_le_3`, `v13_U_ge_one_of_redPt13_ne_S13`, `v13_U_sq_eq_thirteen`,
   and `parity_and_bounds_of_fin_place`: for any finite place `w` of degree `≤ 3`, either
   `SmoothAt13 (single (Place.fin w) 1)`, or `deg w ∈ {2, 3}` and exactly two embeddings reduce to
   `S13_pt`, with `v13(U1 + U2) ≤ v13 13`, `v13(U1 - U2)^2 = v13 13`, `v13 V1^2 ≤ v13 13`,
   `v13 V2^2 ≤ v13 13`.
-/

namespace BdmtvSplitCartan13.Stage4

open BdmtvSplitCartan13.Stage2
open scoped Classical

/-- The defining equation `qfPoly (affX F) (affY F) 1 = 0` in `QfAffRing F`. -/
theorem qfPoly_aff (F : Type*) [Field F] : qfPoly (affX F) (affY F) 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (qfPolyY F)
  have hY : AdjoinRoot.of (qfPolyY F) Polynomial.X = affY F := rfl
  have hX : AdjoinRoot.root (qfPolyY F) = affX F := rfl
  conv_lhs at h => arg 3; unfold qfPolyY
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, map_add, map_sub, map_neg, map_mul,
    map_pow, map_one, map_ofNat, hY, hX] at h
  unfold qfPoly; linear_combination h

/-- Ultrametric subtraction inequality for `v13`. -/
theorem v13_sub_le_max (x y : Qbar) : v13 (x - y) ≤ max (v13 x) (v13 y) := by
  rw [sub_eq_add_neg]; simpa only [v13.map_neg] using v13.map_add x (-y)

/-- Exact evaluation of `mulV 1 2` in ANY `CommRing R` (no `qfPoly = 0` hypothesis needed, since
degree `3 < 4` undergoes no reduction modulo `qfPoly`). -/
theorem evalV_mulV_1_2 {R : Type*} [CommRing R] (L : V 1 R) (Q : V 2 R) (x y z : R) :
    evalV 3 (mulV 1 2 L Q) x y z = evalV 1 L x y z * evalV 2 Q x y z := by
  have hred3 : ∀ (a b c : ℕ), a + b + c = 3 → ∀ (t : ReducedMon 3),
      redMonCoeff a b c t.1 = if t.1 = (a, b, c) then 1 else 0 := by
    intro a b c habc t
    have hnot : ¬ (3 ≤ a ∧ 1 ≤ c) := by omega
    rw [redMonCoeff, dite_eq_right_of_eq_false (eq_false hnot)]
    simp [eq_comm]
  simp only [evalV, mulV, LinearMap.mk₂_apply, Finset.sum_mul, Finset.mul_sum]
  trans ∑ m1 : ReducedMon 1, ∑ m2 : ReducedMon 2,
      ∑ t : ReducedMon 3,
        L m1 * Q m2 * (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t.1 : R) *
          x ^ t.1.1 * y ^ t.1.2.1 * z ^ t.1.2.2
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_comm]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
    have hsum3 : (m1.1.1 + m2.1.1) + (m1.1.2.1 + m2.1.2.1) + (m1.1.2.2 + m2.1.2.2) = 3 := by
      have := m1.2.1; have := m2.2.1; omega
    let t0 : ReducedMon 3 := ⟨(m1.1.1 + m2.1.1, m1.1.2.1 + m2.1.2.1, m1.1.2.2 + m2.1.2.2),
      ⟨hsum3, by intro h; simp only at h; omega⟩⟩
    rw [Finset.sum_eq_single t0]
    · rw [hred3 _ _ _ hsum3 t0]
      simp only [t0, ↓reduceIte, Int.cast_one, mul_one, pow_add]; ring
    · intro t _ hne
      have hne1 : t.1 ≠ (m1.1.1 + m2.1.1, m1.1.2.1 + m2.1.2.1, m1.1.2.2 + m2.1.2.2) :=
        fun h => hne (Subtype.ext h)
      rw [hred3 _ _ _ hsum3 t]
      simp [hne1]
    · intro h; exact absurd (Finset.mem_univ t0) h

/-- Formal `x`-coord derivative of `evalV d C x y z`. -/
def evalDx (d : ℕ) {R : Type*} [CommRing R] (C : V d R) (x y z : R) : R :=
  ∑ m : ReducedMon d, C m * (m.1.1 : R) * x ^ (m.1.1 - 1) * y ^ m.1.2.1 * z ^ m.1.2.2

/-- Formal `y`-coord derivative of `evalV d C x y z`. -/
def evalDy (d : ℕ) {R : Type*} [CommRing R] (C : V d R) (x y z : R) : R :=
  ∑ m : ReducedMon d, C m * (m.1.2.1 : R) * x ^ m.1.1 * y ^ (m.1.2.1 - 1) * z ^ m.1.2.2

/-- Tangent functional along the `S13_pt` tangent line `x = 6 - 4T, y = 11 + T, z = 1`:
`psiTan C = (evalV 3 C (6 - 4T) (11 + T) 1).coeff 1 = (∂_y C - 4 ∂_x C)(6, 11, 1)`. -/
noncomputable def psiTan {R : Type*} [CommRing R] (C : V 3 R) : R :=
  (evalV 3 (mapV 3 Polynomial.C C) (6 - 4 * Polynomial.X) (11 + Polynomial.X) 1).coeff 1

theorem psiTan_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (C : V 3 R) :
    psiTan (mapV 3 φ C) = φ (psiTan C) := by
  unfold psiTan
  have h1 : evalV 3 (mapV 3 Polynomial.C (mapV 3 φ C)) (6 - 4 * Polynomial.X) (11 + Polynomial.X) 1 =
      (evalV 3 (mapV 3 Polynomial.C C) (6 - 4 * Polynomial.X) (11 + Polynomial.X) 1).map φ := by
    simp only [evalV, mapV, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
  rw [h1, Polynomial.coeff_map]

theorem psiTan_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → V 3 R) :
    psiTan (∑ i ∈ s, f i) = ∑ i ∈ s, psiTan (f i) := by
  unfold psiTan
  rw [mapV_sum, evalV_sum]
  exact map_sum (Polynomial.lcoeff R 1) _ s

private lemma affPtSpectrum_asIdeal_eq_span' {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    (affPtSpectrum a b hQ).asIdeal =
      Ideal.span {affX F - algebraMap F (QfAffRing F) a, affY F - algebraMap F (QfAffRing F) b} := by
  let I := Ideal.span ({affX F - algebraMap F (QfAffRing F) a,
      affY F - algebraMap F (QfAffRing F) b} : Set (QfAffRing F))
  apply le_antisymm
  · intro r hr
    rw [affPtSpectrum, RingHom.mem_ker] at hr
    have hr0 : evAffPt a b hQ r = 0 := hr
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    have hdivX : p = (p /ₘ (Polynomial.X - Polynomial.C (Polynomial.C a))) *
        (Polynomial.X - Polynomial.C (Polynomial.C a)) +
        Polynomial.C (p.eval (Polynomial.C a)) := by
      have h1 := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (Polynomial.C a))
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
      linear_combination h1.symm
    let qY : Polynomial F := p.eval (Polynomial.C a)
    have hdivY : qY = (qY /ₘ (Polynomial.X - Polynomial.C b)) * (Polynomial.X - Polynomial.C b) +
        Polynomial.C (qY.eval b) := by
      have h1 := Polynomial.modByMonic_add_div qY (Polynomial.X - Polynomial.C b)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
      linear_combination h1.symm
    have hXmem : AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a)) ∈ I := by
      have : AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a)) =
          affX F - algebraMap F (QfAffRing F) a := by
        simp [affX, AdjoinRoot.mk_X, AdjoinRoot.mk_C]; rfl
      rw [this]; exact Ideal.subset_span (by simp)
    have hYmem : AdjoinRoot.of (qfPolyY F) (Polynomial.X - Polynomial.C b) ∈ I := by
      have : AdjoinRoot.of (qfPolyY F) (Polynomial.X - Polynomial.C b) =
          affY F - algebraMap F (QfAffRing F) b := by
        simp [affY]; rfl
      rw [this]; exact Ideal.subset_span (by simp)
    have hval0 : qY.eval b = 0 := by
      have hmk := congrArg (evAffPt a b hQ ∘ AdjoinRoot.mk (qfPolyY F)) hdivX
      simp only [Function.comp_apply, map_add, map_mul, AdjoinRoot.mk_C] at hmk
      have hXa : evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a))) = 0 := by
        rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_sub]
        change evAffPt a b hQ (affX F) - evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) (Polynomial.C a)) = 0
        rw [evAffPt_affX]; simp [evAffPt]
      rw [hr0, hXa, mul_zero, zero_add] at hmk
      have hqYev : evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) qY) = qY.eval b := by simp [evAffPt]
      exact hqYev.symm.trans hmk.symm
    rw [hdivX, map_add, map_mul]
    refine Ideal.add_mem I (Ideal.mul_mem_left I _ hXmem) ?_
    rw [AdjoinRoot.mk_C]; change AdjoinRoot.of (qfPolyY F) qY ∈ I
    rw [hdivY, hval0, map_zero, add_zero, map_mul]
    exact Ideal.mul_mem_left I _ hYmem
  · rw [Ideal.span_le]
    rintro r (rfl | rfl)
    · change evAffPt a b hQ (affX F - algebraMap F (QfAffRing F) a) = 0
      simp [evAffPt_affX, AlgHom.commutes]
    · change evAffPt a b hQ (affY F - algebraMap F (QfAffRing F) b) = 0
      simp [evAffPt_affY, AlgHom.commutes]

theorem psiTan_smul {R : Type*} [CommRing R] (c : R) (C : V 3 R) :
    psiTan (c • C) = c * psiTan C := by
  unfold psiTan
  rw [mapV_smul, evalV_smul, Polynomial.coeff_C_mul]

/-- General multiplicity-1 criterion for ANY degree `d` form `C : V d F` at an affine point
`mkAffPt a b hQ` where the Jacobian `∂_x C * qfDy - ∂_y C * qfDx` is nonzero. -/
theorem divHom_eq_one_of_jacobian_ne_zero {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (C : V d F) (hC : C ≠ 0) {a b : F} (hQ : qfPoly a b 1 = 0)
    (hC0 : evalV d C a b 1 = 0)
    (hjac : evalDx d C a b 1 * qfDy a b 1 - evalDy d C a b 1 * qfDx a b 1 ≠ 0) :
    divHom d C hC (ptPlace (mkAffPt a b hQ)) = 1 := by
  set w := affPtSpectrum a b hQ
  have hpos : 0 < divHom d C hC (ptPlace (mkAffPt a b hQ)) := by
    change 0 < divHom d C hC (ptPlace (mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ))
    rw [divHom_ptPlace_pos_iff]; exact hC0
  have hle1 : divHom d C hC (ptPlace (mkAffPt a b hQ)) ≤ 1 := by
    by_contra hgt
    have hge2 : (2 : ℤ) ≤ divHom d C hC (ptPlace (mkAffPt a b hQ)) := by omega
    rw [ptPlace_mkAffPt] at hge2
    have haff_ne : toAffFunc d C ≠ 0 := fun h0 => hC (toFuncField_injective d (by
      rw [map_zero]
      change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d C) = 0; rw [h0, map_zero]))
    have hord2 : (2 : ℤ) ≤ (multiplicity w.asIdeal (Ideal.span ({toAffFunc d C} : Set (QfAffRing F))) : ℤ) := by
      have h1 : divHom d C hC (Place.fin w) = ordAt (Place.fin w) (toFuncFieldUnit d C hC) := by
        simp [divHom, divFuncRaw_apply, H_Z_apply_fin]
      rw [h1] at hge2
      have h2 := ordAt_fin_algebraMap w haff_ne
      have hu : toFuncFieldUnit d C hC = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d C))
          (by intro h0; exact haff_ne (affToFuncField_injective F (by rwa [map_zero]))) := by
        ext; rfl
      rw [hu, h2] at hge2
      exact hge2
    have hnat2 : 2 ≤ multiplicity w.asIdeal (Ideal.span ({toAffFunc d C} : Set (QfAffRing F))) := by
      exact_mod_cast hord2
    have hdvd2 : w.asIdeal ^ 2 ∣ Ideal.span ({toAffFunc d C} : Set (QfAffRing F)) :=
      pow_dvd_of_le_multiplicity (by exact_mod_cast hnat2)
    have hC_mem2 : toAffFunc d C ∈ w.asIdeal ^ 2 :=
      Ideal.le_of_dvd hdvd2 (Ideal.subset_span rfl)
    let u : QfAffRing F := affX F - algebraMap F (QfAffRing F) a
    let v : QfAffRing F := affY F - algebraMap F (QfAffRing F) b
    have hu_mem : u ∈ w.asIdeal := by
      rw [affPtSpectrum_asIdeal_eq_span']; exact Ideal.subset_span (by simp [u])
    have hv_mem : v ∈ w.asIdeal := by
      rw [affPtSpectrum_asIdeal_eq_span']; exact Ideal.subset_span (by simp [v])
    have hu2 : u ^ 2 ∈ w.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hu_mem hu_mem
    have huv : u * v ∈ w.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hu_mem hv_mem
    have hv2 : v ^ 2 ∈ w.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hv_mem hv_mem
    have hpow_taylor : ∀ (A x : QfAffRing F) (hx : x ∈ w.asIdeal) (k : ℕ),
        (A + x) ^ k - A ^ k - (k : QfAffRing F) * A ^ (k - 1) * x ∈ w.asIdeal ^ 2 := by
      intro A x hx k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (A + x) ^ (k + 1) - A ^ (k + 1) - ((k + 1 : ℕ) : QfAffRing F) * A ^ k * x =
            (A + x) * ((A + x) ^ k - A ^ k - (k : QfAffRing F) * A ^ (k - 1) * x) +
            (k : QfAffRing F) * A ^ (k - 1) * (x * x) := by
          cases k with
          | zero => simp
          | succ m => simp [pow_succ]; ring
        simp only [Nat.add_sub_cancel]
        rw [hstep]
        have h1 := Ideal.mul_mem_left _ (A + x) ih
        have h2 : (k : QfAffRing F) * A ^ (k - 1) * (x * x) ∈ w.asIdeal ^ 2 :=
          Ideal.mul_mem_left _ _ (by rw [sq]; exact Ideal.mul_mem_mul hx hx)
        exact Ideal.add_mem _ h1 h2
    set A := algebraMap F (QfAffRing F) a
    set B := algebraMap F (QfAffRing F) b
    have hXeq : affX F = A + u := by simp [u, A]
    have hYeq : affY F = B + v := by simp [v, B]
    have hC_taylor : toAffFunc d C - (algebraMap F (QfAffRing F) (evalDx d C a b 1) * u +
        algebraMap F (QfAffRing F) (evalDy d C a b 1) * v) ∈ w.asIdeal ^ 2 := by
      have h0 : algebraMap F (QfAffRing F) (evalV d C a b 1) = 0 := by rw [hC0, map_zero]
      have htoAff : toAffFunc d C = ∑ m : ReducedMon d,
          algebraMap F (QfAffRing F) (C m) * (A + u) ^ m.1.1 * (B + v) ^ m.1.2.1 := by
        rw [toAffFunc_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Algebra.smul_def, hXeq, hYeq]; ring
      have h0' : ∑ m : ReducedMon d, algebraMap F (QfAffRing F) (C m) * A ^ m.1.1 * B ^ m.1.2.1 = 0 := by
        simpa [evalV, A, B, map_sum, map_mul, map_pow, one_pow, mul_one] using h0
      have hdx' : algebraMap F (QfAffRing F) (evalDx d C a b 1) * u =
          ∑ m : ReducedMon d, algebraMap F (QfAffRing F) (C m) * (m.1.1 : QfAffRing F) *
            A ^ (m.1.1 - 1) * B ^ m.1.2.1 * u := by
        simp only [evalDx, A, B, map_sum, map_mul, map_pow, map_natCast, one_pow, mul_one, Finset.sum_mul]
      have hdy' : algebraMap F (QfAffRing F) (evalDy d C a b 1) * v =
          ∑ m : ReducedMon d, algebraMap F (QfAffRing F) (C m) * (m.1.2.1 : QfAffRing F) *
            A ^ m.1.1 * B ^ (m.1.2.1 - 1) * v := by
        simp only [evalDy, A, B, map_sum, map_mul, map_pow, map_natCast, one_pow, mul_one, Finset.sum_mul]
      have hsub_eq : toAffFunc d C - (algebraMap F (QfAffRing F) (evalDx d C a b 1) * u +
          algebraMap F (QfAffRing F) (evalDy d C a b 1) * v) =
          ∑ m : ReducedMon d, algebraMap F (QfAffRing F) (C m) *
            ((A + u) ^ m.1.1 * (B + v) ^ m.1.2.1 - A ^ m.1.1 * B ^ m.1.2.1 -
              (m.1.1 : QfAffRing F) * A ^ (m.1.1 - 1) * B ^ m.1.2.1 * u -
              (m.1.2.1 : QfAffRing F) * A ^ m.1.1 * B ^ (m.1.2.1 - 1) * v) := by
        rw [htoAff, hdx', hdy', ← sub_zero (∑ m : ReducedMon d, _), ← h0']
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsub_eq]
      refine Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ ?_
      set p := (A + u) ^ m.1.1 - A ^ m.1.1 - (m.1.1 : QfAffRing F) * A ^ (m.1.1 - 1) * u
      set q := (B + v) ^ m.1.2.1 - B ^ m.1.2.1 - (m.1.2.1 : QfAffRing F) * B ^ (m.1.2.1 - 1) * v
      have hp2 : p ∈ w.asIdeal ^ 2 := hpow_taylor A u hu_mem m.1.1
      have hq2 : q ∈ w.asIdeal ^ 2 := hpow_taylor B v hv_mem m.1.2.1
      have hid : (A + u) ^ m.1.1 * (B + v) ^ m.1.2.1 - A ^ m.1.1 * B ^ m.1.2.1 -
          (m.1.1 : QfAffRing F) * A ^ (m.1.1 - 1) * B ^ m.1.2.1 * u -
          (m.1.2.1 : QfAffRing F) * A ^ m.1.1 * B ^ (m.1.2.1 - 1) * v =
          p * (B + v) ^ m.1.2.1 + A ^ m.1.1 * q +
          (m.1.1 : QfAffRing F) * A ^ (m.1.1 - 1) * u * q +
          (m.1.1 : QfAffRing F) * (m.1.2.1 : QfAffRing F) * A ^ (m.1.1 - 1) * B ^ (m.1.2.1 - 1) * (u * v) := by
        dsimp only [p, q]; ring
      rw [hid]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ hp2) (Ideal.mul_mem_left _ _ hq2))
        (Ideal.mul_mem_left _ _ hq2)) (Ideal.mul_mem_left _ _ huv)
    have hC_lin_mem2 : algebraMap F (QfAffRing F) (evalDx d C a b 1) * u +
        algebraMap F (QfAffRing F) (evalDy d C a b 1) * v ∈ w.asIdeal ^ 2 := by
      have := Ideal.sub_mem _ hC_mem2 hC_taylor
      simpa using this
    have hQ_ring : qfPoly (affX F) (affY F) 1 = 0 := qfPoly_aff F
    have hQ_taylor : algebraMap F (QfAffRing F) (qfDx a b 1) * u +
        algebraMap F (QfAffRing F) (qfDy a b 1) * v ∈ w.asIdeal ^ 2 := by
      have hqa : algebraMap F (QfAffRing F) (qfPoly a b 1) = 0 := by rw [hQ, map_zero]
      have hquad : algebraMap F (QfAffRing F) (qfDx a b 1) * u +
          algebraMap F (QfAffRing F) (qfDy a b 1) * v =
          -(u ^ 2 * (3 * A - B ^ 2 - 2 * B * v + u - v ^ 2 - 3) +
            u * v * (-4 * A * B + 3 * B ^ 2 + v ^ 2 + v * (-2 * A + 3 * B) + 2) +
            v ^ 2 * (-A ^ 2 + 3 * A * B + A * v + 1)) := by
        have hdiff : qfPoly (A + u) (B + v) 1 - qfPoly A B 1 = 0 := by
          rw [← hXeq, ← hYeq, hQ_ring, zero_sub]
          have hAB : qfPoly A B 1 = algebraMap F (QfAffRing F) (qfPoly a b 1) := by
            simp [qfPoly, A, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
          rw [hAB, hqa, neg_zero]
        have hdX_eq : algebraMap F (QfAffRing F) (qfDx a b 1) = qfDx A B 1 := by
          simp [qfDx, A, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
        have hdY_eq : algebraMap F (QfAffRing F) (qfDy a b 1) = qfDy A B 1 := by
          simp [qfDy, A, B, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
        rw [hdX_eq, hdY_eq]; unfold qfPoly at hdiff; unfold qfDx qfDy; linear_combination hdiff
      rw [hquad]
      exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ hu2) (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2))
    set det := evalDx d C a b 1 * qfDy a b 1 - evalDy d C a b 1 * qfDx a b 1
    have hdet_u : algebraMap F (QfAffRing F) det * u ∈ w.asIdeal ^ 2 := by
      have hid : algebraMap F (QfAffRing F) det * u =
          algebraMap F (QfAffRing F) (qfDy a b 1) *
            (algebraMap F (QfAffRing F) (evalDx d C a b 1) * u +
             algebraMap F (QfAffRing F) (evalDy d C a b 1) * v) -
          algebraMap F (QfAffRing F) (evalDy d C a b 1) *
            (algebraMap F (QfAffRing F) (qfDx a b 1) * u +
             algebraMap F (QfAffRing F) (qfDy a b 1) * v) := by
        simp only [det, map_sub, map_mul]; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hC_lin_mem2) (Ideal.mul_mem_left _ _ hQ_taylor)
    have hdet_v : algebraMap F (QfAffRing F) det * v ∈ w.asIdeal ^ 2 := by
      have hid : algebraMap F (QfAffRing F) det * v =
          algebraMap F (QfAffRing F) (evalDx d C a b 1) *
            (algebraMap F (QfAffRing F) (qfDx a b 1) * u +
             algebraMap F (QfAffRing F) (qfDy a b 1) * v) -
          algebraMap F (QfAffRing F) (qfDx a b 1) *
            (algebraMap F (QfAffRing F) (evalDx d C a b 1) * u +
             algebraMap F (QfAffRing F) (evalDy d C a b 1) * v) := by
        simp only [det, map_sub, map_mul]; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hQ_taylor) (Ideal.mul_mem_left _ _ hC_lin_mem2)
    have hu_in2 : u ∈ w.asIdeal ^ 2 := by
      have h1 := Ideal.mul_mem_left _ (algebraMap F (QfAffRing F) det⁻¹) hdet_u
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hjac, map_one, one_mul] at h1
    have hv_in2 : v ∈ w.asIdeal ^ 2 := by
      have h1 := Ideal.mul_mem_left _ (algebraMap F (QfAffRing F) det⁻¹) hdet_v
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hjac, map_one, one_mul] at h1
    have hle_sq : w.asIdeal ≤ w.asIdeal ^ 2 := by
      conv_lhs => rw [affPtSpectrum_asIdeal_eq_span']
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact hu_in2
      · exact hv_in2
    have hpow_eq : w.asIdeal ^ 2 = w.asIdeal := le_antisymm (Ideal.pow_le_self (by norm_num)) hle_sq
    have h1 : w.asIdeal * w.asIdeal = w.asIdeal * 1 := by rw [← sq, hpow_eq, mul_one]
    have htop : w.asIdeal = 1 := mul_left_cancel₀ w.ne_bot h1
    exact w.isPrime.ne_top (by rwa [Ideal.one_eq_top] at htop)
  omega

/-- Point in `QfPoint Qbar` associated to a `ℚ`-embedding `σ : (QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar`. -/
noncomputable def ptOfEmb (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ))
    (σ : (QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar) : QfPoint Qbar :=
  mkAffPt (σ (Ideal.Quotient.mk w.asIdeal (affX ℚ))) (σ (Ideal.Quotient.mk w.asIdeal (affY ℚ))) (by
    have h1 := congrArg (fun r => σ (Ideal.Quotient.mk w.asIdeal r)) (qfPoly_aff ℚ)
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using h1)

theorem ptOfEmb_injective (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ)) :
    Function.Injective (ptOfEmb w) := by
  intro σ1 σ2 heq
  have hxy : σ1 (Ideal.Quotient.mk w.asIdeal (affX ℚ)) = σ2 (Ideal.Quotient.mk w.asIdeal (affX ℚ)) ∧
      σ1 (Ideal.Quotient.mk w.asIdeal (affY ℚ)) = σ2 (Ideal.Quotient.mk w.asIdeal (affY ℚ)) := by
    rcases mkPt_eq_iff.mp heq with ⟨u, _, hx, hy, hz⟩
    have hu : u = 1 := by simpa using hz.symm
    subst hu; simpa using And.intro hx hy
  have hc_eq_all : ∀ c : Polynomial ℚ,
      σ1 (Ideal.Quotient.mk w.asIdeal (AdjoinRoot.of (qfPolyY ℚ) c)) =
      σ2 (Ideal.Quotient.mk w.asIdeal (AdjoinRoot.of (qfPolyY ℚ) c)) := by
    intro c
    induction c using Polynomial.induction_on' with
    | add c1 c2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial j q =>
      have hc_eq : AdjoinRoot.of (qfPolyY ℚ) (Polynomial.monomial j q) =
          algebraMap ℚ (QfAffRing ℚ) q * (affY ℚ) ^ j := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      simp only [hc_eq, map_mul, map_pow, hxy.2]
      have hq1 : σ1 (Ideal.Quotient.mk w.asIdeal (algebraMap ℚ (QfAffRing ℚ) q)) = algebraMap ℚ Qbar q :=
        σ1.commutes q
      have hq2 : σ2 (Ideal.Quotient.mk w.asIdeal (algebraMap ℚ (QfAffRing ℚ) q)) = algebraMap ℚ Qbar q :=
        σ2.commutes q
      rw [hq1, hq2]
  apply AlgHom.ext; intro r
  obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction r0 using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial k c =>
      have hmk : AdjoinRoot.mk (qfPolyY ℚ) (Polynomial.monomial k c) =
          AdjoinRoot.of (qfPolyY ℚ) c * (AdjoinRoot.root (qfPolyY ℚ)) ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C]; rfl
      have hx_eq : σ1 (Ideal.Quotient.mk w.asIdeal (AdjoinRoot.root (qfPolyY ℚ))) =
          σ2 (Ideal.Quotient.mk w.asIdeal (AdjoinRoot.root (qfPolyY ℚ))) := hxy.1
      simp only [hmk, map_mul, map_pow, hc_eq_all c, hx_eq]

/-- Explicit splitting of `mapDiv (Rat.castHom Qbar) (single (Place.fin w) 1)` as the multiplicity-1
sum over all `ℚ`-algebra embeddings `σ : (QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar`. -/
theorem mapDiv_single_fin_eq_sum_emb (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ)) :
    let _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let _ : FiniteDimensional ℚ (QfAffRing ℚ ⧸ w.asIdeal) := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    mapDiv (Rat.castHom Qbar) (Finsupp.single (Place.fin w) (1 : ℤ)) =
      ∑ σ : (QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w σ)) (1 : ℤ) := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : FiniteDimensional ℚ (QfAffRing ℚ ⧸ w.asIdeal) := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
  let L := QfAffRing ℚ ⧸ w.asIdeal
  let S_sum : Stage2.Div Qbar :=
    ∑ σ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w σ)) (1 : ℤ)
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun σ _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hE1_nn : 0 ≤ Finsupp.single (Place.fin w) (1 : ℤ) := Finsupp.single_nonneg.mpr (by norm_num)
  have hdeg_S : degDiv S_sum = degDiv (Finsupp.single (Place.fin w) (1 : ℤ)) := by
    rw [map_sum, degDiv_single, mul_one]
    have h1 : ∑ σ : L →ₐ[ℚ] Qbar, degDiv (Finsupp.single (ptPlace (ptOfEmb w σ)) (1 : ℤ)) =
        (Fintype.card (L →ₐ[ℚ] Qbar) : ℤ) := by
      simp [degDiv_single, placeDeg_ptPlace]
    rw [h1, AlgHom.card ℚ L Qbar]; rfl
  let d : ℕ := 2 * (degDiv (Finsupp.single (Place.fin w) (1 : ℤ))).toNat + 3
  have hhom_le : homSpace d (mapDiv (Rat.castHom Qbar) (Finsupp.single (Place.fin w) (1 : ℤ))) ≤
      homSpace d S_sum := by
    have hsp := specSubspace_homSpace_eq (R := ℚ) (K := ℚ) (Rat.castHom Qbar) hE1_nn (by omega : _ ≤ d)
    rw [← specDiv_of_nonneg (R := ℚ) (K := ℚ) (Rat.castHom Qbar) hE1_nn] at hsp
    change homSpace d (specDiv ℚ (Rat.castHom Qbar) _) ≤ homSpace d S_sum
    rw [← hsp, specSubspace, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    intro hvQ u
    have hnn_div := divHom_nonneg d (mapV d (Rat.castHom Qbar) v) hvQ u
    simp only [Finsupp.zero_apply] at hnn_div
    by_cases hu : ∃ σ : L →ₐ[ℚ] Qbar, u = ptPlace (ptOfEmb w σ)
    · rcases hu with ⟨σ, rfl⟩
      have hS_val : S_sum (ptPlace (ptOfEmb w σ)) = 1 := by
        dsimp only [S_sum]
        rw [show (∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ)) (ptPlace (ptOfEmb w σ)) =
            ∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ) (ptPlace (ptOfEmb w σ)) from
          map_sum (Finsupp.applyAddHom (ptPlace (ptOfEmb w σ))) _ _, Finset.sum_eq_single σ]
        · simp
        · intro τ _ hne
          exact Finsupp.single_eq_of_ne (fun h => hne (ptOfEmb_injective w (ptPlace_injective Qbar h.symm)))
        · intro h; exact absurd (Finset.mem_univ σ) h
      rw [hS_val]
      have hv_mem : toAffFunc d v ∈ w.asIdeal := by
        have hv' : v ∈ homSpace d (idealDiv w.asIdeal w.ne_bot) := by
          rw [idealDiv_prime w]
          have h1 : mapV d (algebraMap ℚ ℚ) v ∈ homSpace d (Finsupp.single (Place.fin w) (1 : ℤ)) := hv
          have hid : mapV d (algebraMap ℚ ℚ) v = v := by ext m; rfl
          rwa [hid] at h1
        exact (mem_homSpace_idealDiv_iff w.ne_bot d v).mp hv'
      have hev0 : evalV d (mapV d (Rat.castHom Qbar) v)
          (σ (Ideal.Quotient.mk w.asIdeal (affX ℚ))) (σ (Ideal.Quotient.mk w.asIdeal (affY ℚ))) 1 = 0 := by
        have hmk0 : σ (Ideal.Quotient.mk w.asIdeal (toAffFunc d v)) = 0 := by
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hv_mem, map_zero]
        rw [← hmk0, toAffFunc_apply]
        simp only [evalV, map_sum, map_mul, map_pow, Algebra.smul_def,
          one_pow, mul_one, mapV]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hq : σ (Ideal.Quotient.mk w.asIdeal (algebraMap ℚ (QfAffRing ℚ) (v m))) =
            Rat.castHom Qbar (v m) := by
          change σ (algebraMap ℚ L (v m)) = _; rw [AlgHom.commutes]; rfl
        rw [hq]; ring
      have hpos : 0 < divHom d (mapV d (Rat.castHom Qbar) v) hvQ (ptPlace (ptOfEmb w σ)) := by
        change 0 < divHom d (mapV d (Rat.castHom Qbar) v) hvQ
          (ptPlace (mkPt _ _ 1 (Or.inr (Or.inr one_ne_zero)) _))
        rw [divHom_ptPlace_pos_iff]; exact hev0
      omega
    · have hS0 : S_sum u = 0 := by
        dsimp only [S_sum]
        rw [show (∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ)) u =
            ∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ) u from
          map_sum (Finsupp.applyAddHom u) _ _]
        refine Finset.sum_eq_zero fun σ _ => Finsupp.single_eq_of_ne (fun h => hu ⟨σ, h⟩)
      rw [hS0]; exact hnn_div
  have hle : S_sum ≤ mapDiv (Rat.castHom Qbar) (Finsupp.single (Place.fin w) (1 : ℤ)) :=
    le_of_homSpace_le (mapDiv_nonneg _ hE1_nn) hS_nn
      (by rw [degDiv_mapDiv, hdeg_S]; omega) hhom_le
  exact (eq_of_le_of_degDiv_eq hle (by rw [hdeg_S, degDiv_mapDiv])).symm

/-- Elementary valuation bound for algebraic elements of degree `≤ 3` over `ℚ`:
if `v13 α < 1` and `(minpoly ℚ α).natDegree ≤ 3`, then `v13 α ^ 3 ≤ v13 13`. -/
theorem v13_pow3_le_thirteen_of_deg_le_3 {α : Qbar} (hlt : v13 α < 1)
    (hdeg : (minpoly ℚ α).natDegree ≤ 3) :
    v13 α ^ 3 ≤ v13 (13 : Qbar) := by
  by_cases hα0 : α = 0
  · subst hα0; simp
  set p := minpoly ℚ α
  have hp_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hp_mon : p.Monic := minpoly.monic hp_int
  have hp_aeval : Polynomial.aeval α p = 0 := minpoly.aeval ℚ α
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hd0
    rw [hp1, map_one] at hp_aeval; exact one_ne_zero hp_aeval
  have hsum0 : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : Qbar) * α ^ i = 0 := by
    rw [← hp_aeval, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
  let f : ℕ → O13.ValueGroup := fun i => v13 ((p.coeff i : Qbar) * α ^ i)
  have hne_r : (Finset.range (p.natDegree + 1)).Nonempty :=
    ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (p.natDegree + 1)) f hne_r
  have hα_pos : 0 < v13 α := zero_lt_iff.mpr ((Valuation.ne_zero_iff v13).mpr hα0)
  have hm_pos : 0 < f m := by
    have hd_mem : p.natDegree ∈ Finset.range (p.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hd_val : f p.natDegree = v13 α ^ p.natDegree := by
      dsimp only [f]; rw [hp_mon.coeff_natDegree, Rat.cast_one, one_mul, map_pow]
    exact lt_of_lt_of_le (hd_val ▸ pow_pos hα_pos _) (hm_max p.natDegree hd_mem)
  have hex_other : ∃ n ∈ Finset.range (p.natDegree + 1), n ≠ m ∧ f n = f m := by
    by_contra hall; push Not at hall
    have hlt_rest : v13 (∑ i ∈ (Finset.range (p.natDegree + 1)).erase m, (p.coeff i : Qbar) * α ^ i) < f m := by
      refine Valuation.map_sum_lt v13 (ne_of_gt hm_pos) fun i hi => ?_
      have hi_mem := Finset.mem_of_mem_erase hi
      have hi_ne := Finset.ne_of_mem_erase hi
      exact lt_of_le_of_ne (hm_max i hi_mem) (hall i hi_mem hi_ne)
    have hsplit : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : Qbar) * α ^ i =
        (p.coeff m : Qbar) * α ^ m +
        ∑ i ∈ (Finset.range (p.natDegree + 1)).erase m, (p.coeff i : Qbar) * α ^ i :=
      (Finset.add_sum_erase _ _ hm_mem).symm
    rw [hsplit] at hsum0
    have hvm : v13 ((p.coeff m : Qbar) * α ^ m +
        ∑ i ∈ (Finset.range (p.natDegree + 1)).erase m, (p.coeff i : Qbar) * α ^ i) = f m :=
      Valuation.map_add_eq_of_lt_left v13 hlt_rest
    rw [hsum0, map_zero] at hvm
    exact ne_of_gt hm_pos hvm.symm
  obtain ⟨n, hn_mem, hnm, hfn_eq⟩ := hex_other
  have hij : ∃ i j : ℕ, i < j ∧ j ≤ p.natDegree ∧ f i = f j ∧ 0 < f i := by
    rcases lt_or_gt_of_ne hnm with hlt' | hgt'
    · exact ⟨n, m, hlt', Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem), hfn_eq, hfn_eq.symm ▸ hm_pos⟩
    · exact ⟨m, n, hgt', Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem), hfn_eq.symm, hm_pos⟩
  rcases hij with ⟨i, j, hlt_ij, hj_le, hf_eq, hfi_pos⟩
  have hci : p.coeff i ≠ 0 := fun h0 => by
    have : f i = 0 := by simp [f, h0]
    rw [this] at hfi_pos; exact lt_irrefl 0 hfi_pos
  have hcj : p.coeff j ≠ 0 := fun h0 => by
    have : f j = 0 := by simp [f, h0]
    rw [hf_eq, this] at hfi_pos; exact lt_irrefl 0 hfi_pos
  have hrat_eq : v13 α ^ (j - i) = v13 (((p.coeff i / p.coeff j : ℚ) : Qbar)) := by
    have h1 : v13 (p.coeff i : Qbar) * v13 α ^ i = v13 (p.coeff j : Qbar) * v13 α ^ j := by
      simpa [f, map_mul, map_pow] using hf_eq
    have hj_split : v13 α ^ j = v13 α ^ i * v13 α ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt_ij)]
    rw [hj_split] at h1
    have h2 : v13 (p.coeff i : Qbar) = v13 (p.coeff j : Qbar) * v13 α ^ (j - i) :=
      mul_right_cancel₀ (pow_ne_zero i (ne_of_gt hα_pos)) (by
        rw [h1, mul_assoc, mul_comm (v13 α ^ i), ← mul_assoc])
    have hcj_v : v13 (p.coeff j : Qbar) ≠ 0 :=
      (Valuation.ne_zero_iff v13).mpr (Rat.cast_ne_zero.mpr hcj)
    rw [Rat.cast_div, map_div₀, h2, mul_div_cancel_left₀ _ hcj_v]
  rw [v13_rat_eq_pow (p.coeff i / p.coeff j) (div_ne_zero hci hcj)] at hrat_eq
  set k := padicValRat 13 (p.coeff i / p.coeff j)
  have hpow_lt : v13 α ^ (j - i) < 1 := pow_lt_one₀ (le_of_lt hα_pos) hlt (by omega)
  have hk_ge1 : (1 : ℤ) ≤ k := by
    by_contra hle0; push Not at hle0
    have hge1 : (1 : O13.ValueGroup) ≤ v13 (13 : Qbar) ^ k := by
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hle : v13 (13 : Qbar) ^ r ≤ 1 := pow_le_one' (le_of_lt v13_thirteen_lt_one) r
      have hinv : v13 (13 : Qbar) ^ k = (v13 (13 : Qbar) ^ r)⁻¹ := by
        rw [← zpow_natCast, ← hr, zpow_neg, inv_inv]
      rw [hinv]
      exact (one_le_inv₀ (pow_pos (zero_lt_iff.mpr v13_thirteen_ne_zero) r)).mpr hle
    rw [← hrat_eq] at hge1; exact not_lt_of_ge hge1 hpow_lt
  have hzk_le : v13 (13 : Qbar) ^ k ≤ v13 (13 : Qbar) := by
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
    have hk_eq : k = (r + 1 : ℕ) := by omega
    rw [hk_eq, zpow_natCast, pow_succ]
    calc v13 (13 : Qbar) ^ r * v13 (13 : Qbar) ≤ 1 * v13 (13 : Qbar) :=
          mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt v13_thirteen_lt_one) r) zero_le
      _ = v13 (13 : Qbar) := one_mul _
  have h3_le : v13 α ^ 3 ≤ v13 α ^ (j - i) := by
    have hsub_le : j - i ≤ 3 := by omega
    have : v13 α ^ 3 = v13 α ^ (j - i) * v13 α ^ (3 - (j - i)) := by
      rw [← pow_add, Nat.add_sub_of_le hsub_le]
    rw [this]
    calc v13 α ^ (j - i) * v13 α ^ (3 - (j - i)) ≤ v13 α ^ (j - i) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one' (le_of_lt hlt) _) zero_le
      _ = v13 α ^ (j - i) := mul_one _
  exact h3_le.trans (hrat_eq ▸ hzk_le)

/-- For ANY `r : ℚ`, if `v13 (r : Qbar) < 1`, then `v13 (r : Qbar) ≤ v13 13`. -/
theorem v13_rat_le_thirteen_of_lt_one {r : ℚ} (hlt : v13 (r : Qbar) < 1) :
    v13 (r : Qbar) ≤ v13 (13 : Qbar) := by
  by_cases hr : r = 0
  · subst hr; simp
  rw [v13_rat_eq_pow r hr] at hlt ⊢
  set k := padicValRat 13 r
  have hk_ge1 : (1 : ℤ) ≤ k := by
    by_contra hle0; push Not at hle0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hge1 : (1 : O13.ValueGroup) ≤ v13 (13 : Qbar) ^ k := by
      have hinv : v13 (13 : Qbar) ^ k = (v13 (13 : Qbar) ^ m)⁻¹ := by
        rw [← zpow_natCast, ← hm, zpow_neg, inv_inv]
      rw [hinv]
      exact (one_le_inv₀ (pow_pos (zero_lt_iff.mpr v13_thirteen_ne_zero) m)).mpr
        (pow_le_one' (le_of_lt v13_thirteen_lt_one) m)
    exact not_lt_of_ge hge1 hlt
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
  have hk_eq : k = (m + 1 : ℕ) := by omega
  rw [hk_eq, zpow_natCast, pow_succ]
  calc v13 (13 : Qbar) ^ m * v13 (13 : Qbar) ≤ 1 * v13 (13 : Qbar) :=
        mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt v13_thirteen_lt_one) m) zero_le
    _ = v13 (13 : Qbar) := one_mul _

/-- The tangent line `X + 4Y - 50Z = 0` meets `Q_f mod 13` exclusively at `S13_pt`:
every affine point `(a, b, 1)` on `Q_f(Qbar)` with `redPt13 ≠ S13_pt` satisfies
`1 ≤ v13 (a + 4 * b - 50)`. -/
theorem v13_U_ge_one_of_redPt13_ne_S13 {a b : Qbar} (hQ : qfPoly a b 1 = 0)
    (hne : redPt13 (mkAffPt a b hQ) ≠ S13_pt) :
    1 ≤ v13 (a + 4 * b - 50) := by
  by_contra hlt; push Not at hlt
  by_cases hab : v13 a ≤ 1 ∧ v13 b ≤ 1
  · let aO : O13 := ⟨a, (O13.valuation_le_one_iff a).mp hab.1⟩
    let bO : O13 := ⟨b, (O13.valuation_le_one_iff b).mp hab.2⟩
    have hQO : qfPoly aO bO 1 = 0 := Subtype.ext (by
      change qfPoly (aO : Qbar) (bO : Qbar) 1 = 0; exact hQ)
    have hred_eq : redPt13 (mkAffPt a b hQ) = mkPt (ψ13 aO) (ψ13 bO) 1 (Or.inr (Or.inr one_ne_zero))
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using congrArg ψ13 hQO) := by
      have h1 := redPt13_mkPt_primitive (x := aO) (y := bO) (z := 1)
        (hneK := Or.inr (Or.inr one_ne_zero)) (hQK := hQ) hQO (Or.inr (Or.inr (by simp)))
      simpa [mkAffPt, aO, bO] using h1
    have hU0 : ψ13 (aO + 4 * bO - 50) = 0 := by
      have hnotu : ¬ IsUnit (aO + 4 * bO - 50 : O13) := fun hu => by
        have h1 := (isUnit_O13_iff_v13_eq_one (aO + 4 * bO - 50)).mp hu
        exact ne_of_lt hlt h1
      by_contra hnz
      exact hnotu ((isUnit_O13_iff_ψ13_ne_zero _).mpr hnz)
    set vb : k13 := ψ13 bO - 11
    have ha_bar : ψ13 aO = 6 - 4 * vb := by
      simp only [map_sub, map_add, map_mul, map_ofNat] at hU0
      dsimp only [vb]; linear_combination hU0
    have hb_bar : ψ13 bO = 11 + vb := by dsimp only [vb]; ring
    have hQ_bar : qfPoly (ψ13 aO) (ψ13 bO) 1 = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using congrArg ψ13 hQO
    rw [ha_bar, hb_bar] at hQ_bar
    have hv4 : (6 : k13) * vb ^ 4 = 0 := by
      have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
      unfold qfPoly at hQ_bar
      linear_combination hQ_bar + (2 * vb ^ 4 + 38 * vb ^ 3 + 149 * vb ^ 2 - 117 * vb - 305) * h13
    have h6ne : (6 : k13) ≠ 0 := fun h0 => by
      have hd := (CharP.cast_eq_zero_iff k13 13 6).mp h0; omega
    have hvb0 : vb = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv4).resolve_left h6ne)
    apply hne
    rw [hred_eq]
    apply mkPt_eq_iff.mpr
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
    · rw [ha_bar, hvb0]; ring
    · rw [hb_bar, hvb0]; ring
    · ring
  · obtain ⟨p⟩ := exists_primPt13 (mkAffPt a b hQ)
    rcases p with ⟨x, y, z, hQp, hredp, hneK, hQK, hPeq⟩
    rcases mkPt_eq_iff.mp hPeq with ⟨u, hu, hux, huy, huz⟩
    have hzK : (z : Qbar) ≠ 0 := fun h0 => by
      have : (1 : Qbar) = 0 := by rw [huz, h0, mul_zero]
      exact one_ne_zero this
    have ha_eq : a = (x : Qbar) / (z : Qbar) := by
      have h1 : a = u * (x : Qbar) := hux
      have h2 : (1 : Qbar) = u * (z : Qbar) := huz
      field_simp [hzK]; linear_combination (z : Qbar) * h1 - (x : Qbar) * h2
    have hb_eq : b = (y : Qbar) / (z : Qbar) := by
      have h1 : b = u * (y : Qbar) := huy
      have h2 : (1 : Qbar) = u * (z : Qbar) := huz
      field_simp [hzK]; linear_combination (z : Qbar) * h1 - (y : Qbar) * h2
    have hvz_lt : v13 (z : Qbar) < 1 := by
      refine lt_of_le_of_ne ((O13.valuation_le_one_iff _).mpr z.2) fun hv1 => hab ⟨?_, ?_⟩
      · rw [ha_eq, map_div₀, hv1, div_one]; exact (O13.valuation_le_one_iff _).mpr x.2
      · rw [hb_eq, map_div₀, hv1, div_one]; exact (O13.valuation_le_one_iff _).mpr y.2
    have hψz : ψ13 z = 0 := by
      by_contra hnz
      exact ne_of_lt hvz_lt ((isUnit_O13_iff_v13_eq_one z).mp ((isUnit_O13_iff_ψ13_ne_zero z).mpr hnz))
    have hvlin : v13 ((x + 4 * y - 50 * z : O13) : Qbar) < 1 := by
      have heq : ((x + 4 * y - 50 * z : O13) : Qbar) = (a + 4 * b - 50) * (z : Qbar) := by
        change (x : Qbar) + 4 * (y : Qbar) - 50 * (z : Qbar) = _
        rw [ha_eq, hb_eq]; field_simp [hzK]
      rw [heq, map_mul]
      calc v13 (a + 4 * b - 50) * v13 (z : Qbar) < 1 * 1 :=
            mul_lt_mul'' hlt hvz_lt zero_le zero_le
        _ = 1 := one_mul 1
    have hψlin : ψ13 (x + 4 * y - 50 * z) = 0 := by
      by_contra hnz
      exact ne_of_lt hvlin ((isUnit_O13_iff_v13_eq_one _).mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hnz))
    simp only [map_sub, map_add, map_mul, map_ofNat, hψz, mul_zero, sub_zero] at hψlin
    have hψx : ψ13 x = -4 * ψ13 y := by linear_combination hψlin
    have hQ_bar : qfPoly (ψ13 x) (ψ13 y) 0 = 0 := by
      have h1 := congrArg ψ13 hQp
      simpa [qfPoly, hψz, map_add, map_sub, map_mul, map_pow, map_ofNat] using h1
    rw [hψx] at hQ_bar
    have hy4 : (6 : k13) * (ψ13 y) ^ 4 = 0 := by
      have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
      unfold qfPoly at hQ_bar
      linear_combination hQ_bar + 2 * (ψ13 y) ^ 4 * h13
    have h6ne : (6 : k13) ≠ 0 := fun h0 => by
      have hd := (CharP.cast_eq_zero_iff k13 13 6).mp h0; omega
    have hψy0 : ψ13 y = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy4).resolve_left h6ne)
    rw [hψy0, mul_zero] at hψx
    rcases hredp with h | h | h <;> contradiction

/-- Exact `O13` coordinates of any `mkAffPt a b hQ` reducing to `S13_pt`:
`v13 (a - 6) < 1`, `v13 (b - 11) < 1`, and `v13 (a + 4*b - 50) < 1`. -/
theorem v13_lt_one_of_redPt13_eq_S13 {a b : Qbar} (hQ : qfPoly a b 1 = 0)
    (heq : redPt13 (mkAffPt a b hQ) = S13_pt) :
    v13 (a - 6) < 1 ∧ v13 (b - 11) < 1 ∧ v13 (a + 4 * b - 50) < 1 := by
  obtain ⟨p⟩ := exists_primPt13 (mkAffPt a b hQ)
  rcases p with ⟨x, y, z, hQp, hredp, hneK, hQK, hPeq⟩
  rw [hPeq, redPt13_mkPt_primitive hQp hredp] at heq
  rcases mkPt_eq_iff.mp heq with ⟨u, hu, hux, huy, huz⟩
  have hψz : ψ13 z ≠ 0 := by rw [huz, mul_one]; exact hu
  have hzu : IsUnit z := (isUnit_O13_iff_ψ13_ne_zero z).mpr hψz
  have hzK : (z : Qbar) ≠ 0 := fun h0 => hψz (by rw [show z = 0 from Subtype.ext h0, map_zero])
  rcases mkPt_eq_iff.mp hPeq with ⟨c, hc, hcx, hcy, hcz⟩
  have ha_eq : a = (x : Qbar) / (z : Qbar) := by
    have h1 : a = c * (x : Qbar) := hcx
    have h2 : (1 : Qbar) = c * (z : Qbar) := hcz
    field_simp [hzK]; linear_combination (z : Qbar) * h1 - (x : Qbar) * h2
  have hb_eq : b = (y : Qbar) / (z : Qbar) := by
    have h1 : b = c * (y : Qbar) := hcy
    have h2 : (1 : Qbar) = c * (z : Qbar) := hcz
    field_simp [hzK]; linear_combination (z : Qbar) * h1 - (y : Qbar) * h2
  rcases isUnit_iff_exists_inv.mp hzu with ⟨zi, hzi⟩
  have hziK : (zi : Qbar) = (z : Qbar)⁻¹ := by
    have h1 : (z : Qbar) * (zi : Qbar) = 1 := congrArg O13.subtype hzi
    exact eq_inv_of_mul_eq_one_right h1
  let aO : O13 := x * zi
  let bO : O13 := y * zi
  have haO : (aO : Qbar) = a := by
    change (x : Qbar) * (zi : Qbar) = a; rw [hziK, ha_eq, div_eq_mul_inv]
  have hbO : (bO : Qbar) = b := by
    change (y : Qbar) * (zi : Qbar) = b; rw [hziK, hb_eq, div_eq_mul_inv]
  have hψzi : ψ13 zi = u⁻¹ := by
    have h1 : ψ13 z * ψ13 zi = 1 := by rw [← map_mul, hzi, map_one]
    rw [huz, mul_one] at h1; exact eq_inv_of_mul_eq_one_right h1
  have hψa : ψ13 aO = 6 := by
    change ψ13 (x * zi) = 6
    rw [map_mul, hux, hψzi]; field_simp [hu]
  have hψb : ψ13 bO = 11 := by
    change ψ13 (y * zi) = 11
    rw [map_mul, huy, hψzi]; field_simp [hu]
  have hlt_of_ψ0 : ∀ r : O13, ψ13 r = 0 → v13 (r : Qbar) < 1 := fun r hr =>
    lt_of_le_of_ne ((O13.valuation_le_one_iff _).mpr r.2) fun h1 =>
      ((isUnit_O13_iff_ψ13_ne_zero r).mp ((isUnit_O13_iff_v13_eq_one r).mpr h1)) hr
  have h1 : v13 (a - 6) < 1 := by
    have h := hlt_of_ψ0 (aO - 6) (by rw [map_sub, hψa, map_ofNat, sub_self])
    have hcoe : ((aO - 6 : O13) : Qbar) = a - 6 := by change (aO : Qbar) - 6 = a - 6; rw [haO]
    rwa [hcoe] at h
  have h2 : v13 (b - 11) < 1 := by
    have h := hlt_of_ψ0 (bO - 11) (by rw [map_sub, hψb, map_ofNat, sub_self])
    have hcoe : ((bO - 11 : O13) : Qbar) = b - 11 := by change (bO : Qbar) - 11 = b - 11; rw [hbO]
    rwa [hcoe] at h
  have h3 : v13 (a + 4 * b - 50) < 1 := by
    have heqU : a + 4 * b - 50 = (a - 6) + 4 * (b - 11) := by ring
    rw [heqU]
    have h4le : v13 (4 : Qbar) ≤ 1 := by
      rw [show (4 : Qbar) = ((4 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide)]
    exact Valuation.map_add_lt v13 h1 (by
      rw [map_mul]; calc v13 4 * v13 (b - 11) ≤ 1 * v13 (b - 11) := mul_le_mul_of_nonneg_right h4le zero_le
        _ = v13 (b - 11) := one_mul _
        _ < 1 := h2)
  exact ⟨h1, h2, h3⟩

/-- **Exact `A_6` Newton-polygon equation at `S13_pt`**: for any `(a, b)` on `Q_f(Qbar)` reducing to
`S13_pt` with `v13 (b - 11) ^ 3 ≤ v13 13`, we have `v13 (a + 4 * b - 50) ^ 2 = v13 13`. -/
theorem v13_U_sq_eq_thirteen {a b : Qbar} (hQ : qfPoly a b 1 = 0)
    (hUlt : v13 (a + 4 * b - 50) < 1)
    (hVlt : v13 (b - 11) < 1) (hV3 : v13 (b - 11) ^ 3 ≤ v13 (13 : Qbar)) :
    v13 (a + 4 * b - 50) ^ 2 = v13 (13 : Qbar) := by
  set V := b - 11
  set U := a + 4 * b - 50
  set W := U - 6 * V ^ 2 - V ^ 3
  set γ := v13 (13 : Qbar)
  have hγ_pos : 0 < γ := zero_lt_iff.mpr v13_thirteen_ne_zero
  have hγ_lt : γ < 1 := v13_thirteen_lt_one
  have hV_le1 : v13 V ≤ 1 := le_of_lt hVlt
  have hv_int_le : ∀ n : ℤ, v13 (n : Qbar) ≤ 1 := fun n => by
    rw [O13.valuation_le_one_iff]; exact (n : O13).2
  have hv_13_mul : ∀ n : ℤ, v13 (((13 * n : ℤ) : Qbar)) ≤ γ := fun n => by
    rw [Int.cast_mul, map_mul]
    calc v13 (13 : Qbar) * v13 (n : Qbar) ≤ γ * 1 := mul_le_mul_of_nonneg_left (hv_int_le n) zero_le
      _ = γ := mul_one _
  have hV6 : v13 V ^ 6 ≤ γ ^ 2 := by
    have : v13 V ^ 6 = (v13 V ^ 3) ^ 2 := by rw [← pow_mul]
    rw [this]; exact pow_le_pow_left' hV3 2
  have hV_lt_γ : ∀ k ≥ 7, v13 V ^ k < γ := fun k hk => by
    have h7 : v13 V ^ 7 ≤ γ ^ 2 := by
      calc v13 V ^ 7 = v13 V ^ 6 * v13 V := pow_succ (v13 V) 6
        _ ≤ γ ^ 2 * 1 := mul_le_mul' hV6 hV_le1
        _ = γ ^ 2 := mul_one _
    have hk_le : v13 V ^ k ≤ v13 V ^ 7 := by
      have : v13 V ^ k = v13 V ^ 7 * v13 V ^ (k - 7) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [this]
      calc v13 V ^ 7 * v13 V ^ (k - 7) ≤ v13 V ^ 7 * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hV_le1 _) zero_le
        _ = v13 V ^ 7 := mul_one _
    exact lt_of_le_of_lt (hk_le.trans h7) (by
      calc γ ^ 2 = γ * γ := sq γ
        _ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
        _ = γ := mul_one γ)
  have hW_lt1 : v13 W < 1 := by
    have hV2_lt : v13 (6 * V ^ 2) < 1 := by
      rw [map_mul, map_pow]
      calc v13 6 * v13 V ^ 2 ≤ 1 * v13 V ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 6) zero_le
        _ = v13 V ^ 2 := one_mul _
        _ < 1 := pow_lt_one₀ zero_le hVlt (by norm_num)
    have hV3_lt : v13 (V ^ 3) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num)
    exact Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13 hUlt hV2_lt) hV3_lt
  have hfWV : (3965 : Qbar) + (-106) * W ^ 2 +
      (V ^ 9 + 17 * V ^ 8 + 62 * V ^ 7 - 325 * V ^ 6 - 2197 * V ^ 5 - 1417 * V ^ 4 +
        5174 * V ^ 3 - 2093 * V ^ 2 + 1521 * V +
       W ^ 3 + W ^ 2 * (3 * V ^ 3 + 17 * V ^ 2 - 34 * V) +
       W * (3 * V ^ 6 + 34 * V ^ 5 + 28 * V ^ 4 - 611 * V ^ 3 - 1027 * V ^ 2 + 949 * V - 26)) = 0 := by
    have ha : a = 6 + W - 4 * V + 6 * V ^ 2 + V ^ 3 := by dsimp only [W, U, V]; ring
    have hb : b = 11 + V := by dsimp only [V]; ring
    rw [ha, hb] at hQ
    unfold qfPoly at hQ; linear_combination hQ
  set M := max γ (v13 W ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le hγ_pos (le_max_left _ _)
  have hγ_le_M : γ ≤ M := le_max_left _ _
  have hW2_le_M : v13 W ^ 2 ≤ M := le_max_right _ _
  have h13_term : ∀ (n : ℤ) (x : Qbar), v13 x < 1 → v13 (((13 * n : ℤ) : Qbar) * x) < M := fun n x hx => by
    rw [map_mul]
    calc v13 ((13 * n : ℤ) : Qbar) * v13 x ≤ γ * v13 x := mul_le_mul_of_nonneg_right (hv_13_mul n) zero_le
      _ < γ * 1 := mul_lt_mul_of_pos_left hx hγ_pos
      _ = γ := mul_one _
      _ ≤ M := hγ_le_M
  have hVk_term : ∀ (n : ℤ) (k : ℕ), 7 ≤ k → v13 ((n : Qbar) * V ^ k) < M := fun n k hk => by
    rw [map_mul, map_pow]
    calc v13 (n : Qbar) * v13 V ^ k ≤ 1 * v13 V ^ k := mul_le_mul_of_nonneg_right (hv_int_le n) zero_le
      _ = v13 V ^ k := one_mul _
      _ < γ := hV_lt_γ k hk
      _ ≤ M := hγ_le_M
  have hWVk_term : ∀ (n : ℤ) (k : ℕ), 4 ≤ k → v13 (W * ((n : Qbar) * V ^ k)) < M := fun n k hk => by
    by_contra hge; push Not at hge
    have hsq : M ^ 2 ≤ v13 (W * ((n : Qbar) * V ^ k)) ^ 2 := pow_le_pow_left' hge 2
    have hlt2 : v13 (W * ((n : Qbar) * V ^ k)) ^ 2 < M ^ 2 := by
      rw [map_mul, map_mul, map_pow, mul_pow, mul_pow, ← pow_mul]
      have h2k : v13 V ^ (k * 2) < γ := hV_lt_γ (k * 2) (by omega)
      have hn2 : v13 (n : Qbar) ^ 2 ≤ 1 := pow_le_one' (hv_int_le n) 2
      calc v13 W ^ 2 * (v13 (n : Qbar) ^ 2 * v13 V ^ (k * 2))
          ≤ M * (1 * v13 V ^ (k * 2)) := mul_le_mul' hW2_le_M (mul_le_mul_of_nonneg_right hn2 zero_le)
        _ = M * v13 V ^ (k * 2) := by rw [one_mul]
        _ < M * γ := mul_lt_mul_of_pos_left h2k hM_pos
        _ ≤ M * M := mul_le_mul_of_nonneg_left hγ_le_M zero_le
        _ = M ^ 2 := (sq M).symm
    exact not_lt_of_ge hsq hlt2
  have hW2Vk_term : ∀ (n : ℤ) (k : ℕ), 1 ≤ k → v13 (W ^ 2 * ((n : Qbar) * V ^ k)) < M := fun n k hk => by
    rw [map_mul, map_mul, map_pow, map_pow]
    have hvk : v13 V ^ k < 1 := pow_lt_one₀ zero_le hVlt (by omega)
    calc v13 W ^ 2 * (v13 (n : Qbar) * v13 V ^ k)
        ≤ M * (1 * v13 V ^ k) := mul_le_mul' hW2_le_M (mul_le_mul_of_nonneg_right (hv_int_le n) zero_le)
      _ = M * v13 V ^ k := by rw [one_mul]
      _ < M * 1 := mul_lt_mul_of_pos_left hvk hM_pos
      _ = M := mul_one _
  have htail_lt : v13 (V ^ 9 + 17 * V ^ 8 + 62 * V ^ 7 - 325 * V ^ 6 - 2197 * V ^ 5 - 1417 * V ^ 4 +
        5174 * V ^ 3 - 2093 * V ^ 2 + 1521 * V +
       W ^ 3 + W ^ 2 * (3 * V ^ 3 + 17 * V ^ 2 - 34 * V) +
       W * (3 * V ^ 6 + 34 * V ^ 5 + 28 * V ^ 4 - 611 * V ^ 3 - 1027 * V ^ 2 + 949 * V - 26)) < M := by
    have hV9 : v13 (V ^ 9) < M := by simpa using hVk_term 1 9 (by omega)
    have hV8 : v13 ((17 : Qbar) * V ^ 8) < M := by exact_mod_cast hVk_term 17 8 (by omega)
    have hV7 : v13 ((62 : Qbar) * V ^ 7) < M := by exact_mod_cast hVk_term 62 7 (by omega)
    have hV6 : v13 ((325 : Qbar) * V ^ 6) < M := by
      have h := h13_term 25 (V ^ 6) (by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num))
      simpa [show ((13 * (25 : ℤ) : ℤ) : Qbar) = (325 : Qbar) by norm_num] using h
    have hV5 : v13 ((2197 : Qbar) * V ^ 5) < M := by
      have h := h13_term 169 (V ^ 5) (by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num))
      simpa [show ((13 * (169 : ℤ) : ℤ) : Qbar) = (2197 : Qbar) by norm_num] using h
    have hV4 : v13 ((1417 : Qbar) * V ^ 4) < M := by
      have h := h13_term 109 (V ^ 4) (by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num))
      simpa [show ((13 * (109 : ℤ) : ℤ) : Qbar) = (1417 : Qbar) by norm_num] using h
    have hV3t : v13 ((5174 : Qbar) * V ^ 3) < M := by
      have h := h13_term 398 (V ^ 3) (by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num))
      simpa [show ((13 * (398 : ℤ) : ℤ) : Qbar) = (5174 : Qbar) by norm_num] using h
    have hV2t : v13 ((2093 : Qbar) * V ^ 2) < M := by
      have h := h13_term 161 (V ^ 2) (by rw [map_pow]; exact pow_lt_one₀ zero_le hVlt (by norm_num))
      simpa [show ((13 * (161 : ℤ) : ℤ) : Qbar) = (2093 : Qbar) by norm_num] using h
    have hV1t : v13 ((1521 : Qbar) * V) < M := by
      have h := h13_term 117 V hVlt
      simpa [show ((13 * (117 : ℤ) : ℤ) : Qbar) = (1521 : Qbar) by norm_num] using h
    have hW3 : v13 (W ^ 3) < M := by
      rw [map_pow, pow_succ (v13 W) 2]
      calc v13 W ^ 2 * v13 W ≤ M * v13 W := mul_le_mul_of_nonneg_right hW2_le_M zero_le
        _ < M * 1 := mul_lt_mul_of_pos_left hW_lt1 hM_pos
        _ = M := mul_one _
    have hW2p : v13 (W ^ 2 * (3 * V ^ 3 + 17 * V ^ 2 - 34 * V)) < M := by
      have heq : W ^ 2 * (3 * V ^ 3 + 17 * V ^ 2 - 34 * V) =
          W ^ 2 * ((3 : Qbar) * V ^ 3) + W ^ 2 * ((17 : Qbar) * V ^ 2) - W ^ 2 * ((34 : Qbar) * V) := by ring
      rw [heq]
      refine Valuation.map_sub_lt v13 (Valuation.map_add_lt v13
        (by exact_mod_cast hW2Vk_term 3 3 (by omega)) (by exact_mod_cast hW2Vk_term 17 2 (by omega)))
        (by have h := hW2Vk_term 34 1 (by omega); simpa [pow_one] using h)
    have hWp : v13 (W * (3 * V ^ 6 + 34 * V ^ 5 + 28 * V ^ 4 - 611 * V ^ 3 - 1027 * V ^ 2 + 949 * V - 26)) < M := by
      have heq : W * (3 * V ^ 6 + 34 * V ^ 5 + 28 * V ^ 4 - 611 * V ^ 3 - 1027 * V ^ 2 + 949 * V - 26) =
          W * ((3 : Qbar) * V ^ 6) + W * ((34 : Qbar) * V ^ 5) + W * ((28 : Qbar) * V ^ 4) -
          (611 : Qbar) * (W * V ^ 3) - (1027 : Qbar) * (W * V ^ 2) + (949 : Qbar) * (W * V) - (26 : Qbar) * W := by ring
      rw [heq]
      have hWV3 : v13 (W * V ^ 3) < 1 := by
        rw [map_mul, map_pow]; calc v13 W * v13 V ^ 3 ≤ v13 W * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hV_le1 3) zero_le
          _ = v13 W := mul_one _
          _ < 1 := hW_lt1
      have hWV2 : v13 (W * V ^ 2) < 1 := by
        rw [map_mul, map_pow]; calc v13 W * v13 V ^ 2 ≤ v13 W * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hV_le1 2) zero_le
          _ = v13 W := mul_one _
          _ < 1 := hW_lt1
      have hWV1 : v13 (W * V) < 1 := by
        rw [map_mul]; calc v13 W * v13 V ≤ v13 W * 1 := mul_le_mul_of_nonneg_left hV_le1 zero_le
          _ = v13 W := mul_one _
          _ < 1 := hW_lt1
      refine Valuation.map_sub_lt v13 (Valuation.map_add_lt v13 (Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13
        (Valuation.map_add_lt v13 (Valuation.map_add_lt v13
          (by exact_mod_cast hWVk_term 3 6 (by omega))
          (by exact_mod_cast hWVk_term 34 5 (by omega)))
          (by exact_mod_cast hWVk_term 28 4 (by omega)))
        (by simpa [show ((13 * (47 : ℤ) : ℤ) : Qbar) = (611 : Qbar) by norm_num] using h13_term 47 (W * V ^ 3) hWV3))
        (by simpa [show ((13 * (79 : ℤ) : ℤ) : Qbar) = (1027 : Qbar) by norm_num] using h13_term 79 (W * V ^ 2) hWV2))
        (by simpa [show ((13 * (73 : ℤ) : ℤ) : Qbar) = (949 : Qbar) by norm_num] using h13_term 73 (W * V) hWV1))
        (by simpa [show ((13 * (2 : ℤ) : ℤ) : Qbar) = (26 : Qbar) by norm_num] using h13_term 2 W hW_lt1)
    refine Valuation.map_add_lt v13 (Valuation.map_add_lt v13 (Valuation.map_add_lt v13 (Valuation.map_add_lt v13
      (Valuation.map_sub_lt v13 (Valuation.map_add_lt v13 (Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13
        (Valuation.map_sub_lt v13 (Valuation.map_add_lt v13 (Valuation.map_add_lt v13 hV9 hV8) hV7) hV6) hV5) hV4)
        hV3t) hV2t) hV1t) hW3) hW2p) hWp
  have hv3965 : v13 (3965 : Qbar) = γ := by
    rw [show (3965 : Qbar) = (13 : Qbar) * ((305 : ℤ) : Qbar) by norm_num, map_mul,
      v13_intCast_eq_one (by decide), mul_one]
  have hv106 : v13 ((-106 : Qbar) * W ^ 2) = v13 W ^ 2 := by
    rw [map_mul, show (-106 : Qbar) = ((-106 : ℤ) : Qbar) by norm_num,
      v13_intCast_eq_one (by decide), one_mul, map_pow]
  have hsum_lt : v13 ((3965 : Qbar) + (-106) * W ^ 2) < M := by
    have hneg : (3965 : Qbar) + (-106) * W ^ 2 = -(V ^ 9 + 17 * V ^ 8 + 62 * V ^ 7 - 325 * V ^ 6 -
        2197 * V ^ 5 - 1417 * V ^ 4 + 5174 * V ^ 3 - 2093 * V ^ 2 + 1521 * V +
       W ^ 3 + W ^ 2 * (3 * V ^ 3 + 17 * V ^ 2 - 34 * V) +
       W * (3 * V ^ 6 + 34 * V ^ 5 + 28 * V ^ 4 - 611 * V ^ 3 - 1027 * V ^ 2 + 949 * V - 26)) := by
      linear_combination hfWV
    rw [hneg, v13.map_neg]; exact htail_lt
  have hW2_eq_γ : v13 W ^ 2 = γ := by
    rcases lt_trichotomy γ (v13 W ^ 2) with hlt | heq | hgt
    · have hM_eq : M = v13 W ^ 2 := max_eq_right (le_of_lt hlt)
      have hv_sum : v13 ((3965 : Qbar) + (-106) * W ^ 2) = v13 W ^ 2 := by
        rw [add_comm, Valuation.map_add_eq_of_lt_left v13 (by rw [hv3965, hv106]; exact hlt), hv106]
      rw [hv_sum, hM_eq] at hsum_lt; exact absurd hsum_lt (lt_irrefl _)
    · exact heq.symm
    · have hM_eq : M = γ := max_eq_left (le_of_lt hgt)
      have hv_sum : v13 ((3965 : Qbar) + (-106) * W ^ 2) = γ := by
        rw [Valuation.map_add_eq_of_lt_left v13 (by rw [hv3965, hv106]; exact hgt), hv3965]
      rw [hv_sum, hM_eq] at hsum_lt; exact absurd hsum_lt (lt_irrefl _)
  have hshift_lt : v13 (6 * V ^ 2 + V ^ 3) < v13 W := by
    have hV2_lt_W : v13 V ^ 2 < v13 W := by
      by_contra hge; push Not at hge
      have h6 : (v13 W ^ 2) ^ 3 ≤ (v13 V ^ 2) ^ 6 := by
        have h1 : (v13 W) ^ 6 ≤ (v13 V ^ 2) ^ 6 := pow_le_pow_left' hge 6
        simpa [← pow_mul] using h1
      have hV12 : (v13 V ^ 2) ^ 6 ≤ γ ^ 4 := by
        have : (v13 V ^ 2) ^ 6 = (v13 V ^ 3) ^ 4 := by rw [← pow_mul, ← pow_mul]
        rw [this]; exact pow_le_pow_left' hV3 4
      rw [hW2_eq_γ] at h6
      have hlt4 : γ ^ 4 < γ ^ 3 := by
        rw [pow_succ]; calc γ ^ 3 * γ < γ ^ 3 * 1 := mul_lt_mul_of_pos_left hγ_lt (pow_pos hγ_pos 3)
          _ = γ ^ 3 := mul_one _
      exact not_lt_of_ge (h6.trans hV12) hlt4
    refine Valuation.map_add_lt v13 ?_ ?_
    · rw [map_mul, map_pow]
      calc v13 6 * v13 V ^ 2 ≤ 1 * v13 V ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 6) zero_le
        _ = v13 V ^ 2 := one_mul _
        _ < v13 W := hV2_lt_W
    · rw [map_pow, pow_succ (v13 V) 2]
      calc v13 V ^ 2 * v13 V ≤ v13 V ^ 2 * 1 := mul_le_mul_of_nonneg_left hV_le1 zero_le
        _ = v13 V ^ 2 := mul_one _
        _ < v13 W := hV2_lt_W
  have hU_eq : U = W + (6 * V ^ 2 + V ^ 3) := by dsimp only [W]; ring
  rw [hU_eq, Valuation.map_add_eq_of_lt_left v13 hshift_lt, hW2_eq_γ]

private lemma elem_symm_rat_deg2 {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (σ1 σ2 : L →ₐ[ℚ] Qbar) (hne : σ1 ≠ σ2) (hcard : Fintype.card (L →ₐ[ℚ] Qbar) = 2) (z : L) :
    (∃ r : ℚ, (r : Qbar) = σ1 z * σ2 z) ∧ (∃ r : ℚ, (r : Qbar) = σ1 z + σ2 z) := by
  have huniv : (Finset.univ : Finset (L →ₐ[ℚ] Qbar)) = {σ1, σ2} :=
    (Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
      (by rw [Finset.card_pair hne, Finset.card_univ, hcard])).symm
  have hprod : ∀ x : L, (Algebra.norm ℚ x : Qbar) = σ1 x * σ2 x := fun x => by
    have h := Algebra.norm_eq_prod_embeddings ℚ Qbar x
    change (Algebra.norm ℚ x : Qbar) = ∏ σ : L →ₐ[ℚ] Qbar, σ x at h
    rw [h, huniv, Finset.prod_pair hne]
  refine ⟨⟨Algebra.norm ℚ z, hprod z⟩,
    ⟨Algebra.norm ℚ (1 + z) - Algebra.norm ℚ z - 1, ?_⟩⟩
  push_cast
  have h1 := hprod (1 + z); have h2 := hprod z
  simp only [map_add, map_one] at h1
  linear_combination h1 - h2

private lemma elem_symm_rat_deg3 {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (σ1 σ2 σ3 : L →ₐ[ℚ] Qbar) (h12 : σ1 ≠ σ2) (h13 : σ1 ≠ σ3) (h23 : σ2 ≠ σ3)
    (hcard : Fintype.card (L →ₐ[ℚ] Qbar) = 3) (z : L) :
    (∃ r : ℚ, (r : Qbar) = σ1 z * σ2 z * σ3 z) ∧
    (∃ r : ℚ, (r : Qbar) = σ1 z * σ2 z + σ1 z * σ3 z + σ2 z * σ3 z) ∧
    (∃ r : ℚ, (r : Qbar) = σ1 z + σ2 z + σ3 z) := by
  have hnot1 : σ1 ∉ ({σ2, σ3} : Finset _) := by simp [h12, h13]
  have huniv : (Finset.univ : Finset (L →ₐ[ℚ] Qbar)) = {σ1, σ2, σ3} :=
    (Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
      (by rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair h23, Finset.card_univ, hcard])).symm
  have hprod : ∀ x : L, (Algebra.norm ℚ x : Qbar) = σ1 x * σ2 x * σ3 x := fun x => by
    have h := Algebra.norm_eq_prod_embeddings ℚ Qbar x
    change (Algebra.norm ℚ x : Qbar) = ∏ σ : L →ₐ[ℚ] Qbar, σ x at h
    rw [h, huniv, Finset.prod_insert hnot1, Finset.prod_pair h23, mul_assoc]
  have hp0 := hprod z
  have hp1 := hprod (1 + z)
  have hm1 := hprod (1 - z)
  simp only [map_add, map_sub, map_one] at hp1 hm1
  refine ⟨⟨Algebra.norm ℚ z, hp0⟩,
    ⟨((Algebra.norm ℚ (1 + z) - 1 - Algebra.norm ℚ z) +
      (Algebra.norm ℚ (1 - z) - 1 + Algebra.norm ℚ z)) / 2, ?_⟩,
    ⟨((Algebra.norm ℚ (1 + z) - 1 - Algebra.norm ℚ z) -
      (Algebra.norm ℚ (1 - z) - 1 + Algebra.norm ℚ z)) / 2, ?_⟩⟩
  · push_cast; field_simp; linear_combination hp1 + hm1
  · push_cast; field_simp; linear_combination hp1 - hm1 - 2 * hp0

/-- **Parity & Valuation Bounds for Degree-`≤ 3` Finite Places**:
for any finite place `w` of `Q_f / ℚ` with `placeDeg (Place.fin w) ≤ 3`, EITHER
`SmoothAt13 (single (Place.fin w) 1)`, OR `placeDeg (Place.fin w) ∈ {2, 3}` and EXACTLY TWO
embeddings `σ1 ≠ σ2` reduce to `S13_pt`, satisfying:
`v13 (U1 + U2) ≤ γ`, `v13 (U1 - U2)^2 = γ`, `v13 V1^2 ≤ γ`, `v13 V2^2 ≤ γ`! -/
theorem parity_and_bounds_of_fin_place
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ))
    (hdeg : placeDeg (Place.fin w) ≤ 3) :
    let _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let _ : FiniteDimensional ℚ (QfAffRing ℚ ⧸ w.asIdeal) := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    SmoothAt13 (Finsupp.single (Place.fin w) (1 : ℤ)) ∨
    ∃ (σ1 σ2 : (QfAffRing ℚ ⧸ w.asIdeal) →ₐ[ℚ] Qbar),
      σ1 ≠ σ2 ∧
      (∀ σ, redPt13 (ptOfEmb w σ) = S13_pt ↔ σ = σ1 ∨ σ = σ2) ∧
      (let xw := Ideal.Quotient.mk w.asIdeal (affX ℚ)
       let yw := Ideal.Quotient.mk w.asIdeal (affY ℚ)
       let U1 := σ1 xw + 4 * σ1 yw - 50
       let U2 := σ2 xw + 4 * σ2 yw - 50
       let V1 := σ1 yw - 11
       let V2 := σ2 yw - 11
       v13 (U1 + U2) ≤ v13 (13 : Qbar) ∧
       v13 (U1 - U2) ^ 2 = v13 (13 : Qbar) ∧
       v13 V1 ^ 2 ≤ v13 (13 : Qbar) ∧
       v13 V2 ^ 2 ≤ v13 (13 : Qbar)) := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : FiniteDimensional ℚ (QfAffRing ℚ ⧸ w.asIdeal) := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
  let L := QfAffRing ℚ ⧸ w.asIdeal
  let xw : L := Ideal.Quotient.mk w.asIdeal (affX ℚ)
  let yw : L := Ideal.Quotient.mk w.asIdeal (affY ℚ)
  let uw : L := xw + 4 * yw - 50
  let vw : L := yw - 11
  let tw : L := xw - 6
  set γ := v13 (13 : Qbar)
  have hγ_pos : 0 < γ := zero_lt_iff.mpr v13_thirteen_ne_zero
  have hγ_lt : γ < 1 := v13_thirteen_lt_one
  have hcard : Fintype.card (L →ₐ[ℚ] Qbar) = placeDeg (Place.fin w) := AlgHom.card ℚ L Qbar
  have hm_pos : 1 ≤ placeDeg (Place.fin w) := placeDeg_pos (Place.fin w)
  have hmap := mapDiv_single_fin_eq_sum_emb w
  have hmin_deg : ∀ (σ : L →ₐ[ℚ] Qbar) (z : L), (minpoly ℚ (σ z)).natDegree ≤ 3 := fun σ z => by
    have h1 : minpoly ℚ (σ z) = minpoly ℚ z := minpoly.algHom_eq σ σ.injective z
    rw [h1]
    have hle : (minpoly ℚ z).natDegree ≤ Module.finrank ℚ L := by
      have hfin := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)
      have hsub := Submodule.finrank_le (IntermediateField.adjoin ℚ ({z} : Set L)).toSubmodule
      rw [← hfin]; exact hsub
    exact hle.trans hdeg
  have hQσ : ∀ σ : L →ₐ[ℚ] Qbar, qfPoly (σ xw) (σ yw) 1 = 0 := fun σ => by
    simpa [qfPoly, xw, yw, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using
      congrArg (fun r => σ (Ideal.Quotient.mk w.asIdeal r)) (qfPoly_aff ℚ)
  have hU_eq : ∀ σ : L →ₐ[ℚ] Qbar, σ uw = σ xw + 4 * σ yw - 50 := fun σ => by
    simp [uw, map_sub, map_add, map_mul, map_ofNat]
  have hV_eq : ∀ σ : L →ₐ[ℚ] Qbar, σ vw = σ yw - 11 := fun σ => by
    simp [vw, map_sub, map_ofNat]
  have hX_eq : ∀ σ : L →ₐ[ℚ] Qbar, σ tw = σ xw - 6 := fun σ => by
    simp [tw, map_sub, map_ofNat]
  have hU_bad : ∀ σ : L →ₐ[ℚ] Qbar, redPt13 (ptOfEmb w σ) = S13_pt → v13 (σ uw) ^ 2 = γ := by
    intro σ hred
    have hlt := v13_lt_one_of_redPt13_eq_S13 (hQσ σ) hred
    have hV3 := v13_pow3_le_thirteen_of_deg_le_3 hlt.2.1 (by rw [← hV_eq σ]; exact hmin_deg σ vw)
    rw [hU_eq σ]; exact v13_U_sq_eq_thirteen (hQσ σ) hlt.2.2 hlt.2.1 hV3
  have hU_good : ∀ σ : L →ₐ[ℚ] Qbar, redPt13 (ptOfEmb w σ) ≠ S13_pt → 1 ≤ v13 (σ uw) := by
    intro σ hne; rw [hU_eq σ]; exact v13_U_ge_one_of_redPt13_ne_S13 (hQσ σ) hne
  have hrat_not_odd_pow : ∀ (r : ℚ) (n : ℕ), Odd n → v13 (r : Qbar) ^ 2 ≠ γ ^ n := by
    intro r n hn heq
    by_cases hr : r = 0
    · subst hr; simp at heq; exact pow_ne_zero n v13_thirteen_ne_zero heq.symm
    · rw [v13_rat_eq_pow r hr] at heq
      set k := padicValRat 13 r
      have hpow_eq : γ ^ (2 * k) = γ ^ (n : ℤ) := by
        rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
        exact heq
      have h2k_eq : (2 * k : ℤ) = (n : ℤ) := by
        by_contra hne
        have hdiff_ne : (2 * k - (n : ℤ)) ≠ 0 := sub_ne_zero.mpr hne
        have h1 : γ ^ (2 * k - (n : ℤ)) = 1 := by
          rw [zpow_sub₀ v13_thirteen_ne_zero, hpow_eq, div_self (zpow_ne_zero _ v13_thirteen_ne_zero)]
        rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(2 * k - n) by omega)
          have hmpos : 0 < m := by omega
          have hlt1 : γ ^ m < 1 := pow_lt_one₀ zero_le hγ_lt (Nat.ne_of_gt hmpos)
          have hinv : γ ^ (2 * k - n) = (γ ^ m)⁻¹ := by rw [← zpow_natCast, ← hm, zpow_neg, inv_inv]
          rw [hinv] at h1
          exact ne_of_gt ((one_lt_inv₀ (pow_pos hγ_pos m)).mpr hlt1) h1
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
          have hmpos : 0 < m := by omega
          rw [hm, zpow_natCast] at h1
          exact ne_of_lt (pow_lt_one₀ zero_le hγ_lt (Nat.ne_of_gt hmpos)) h1
      rcases hn with ⟨m, rfl⟩
      omega
  let bad : Finset (L →ₐ[ℚ] Qbar) := Finset.univ.filter fun σ => redPt13 (ptOfEmb w σ) = S13_pt
  by_cases hbad0 : bad = ∅
  · left
    intro hmem
    have hnn : 0 ≤ Finsupp.single (Place.fin w) (1 : ℤ) := Finsupp.single_nonneg.mpr (by norm_num)
    rw [redPts13_of_nonneg hnn, hmap, Finset.mem_image] at hmem
    rcases hmem with ⟨v, hv, hv_red⟩
    have hv_ex : ∃ σ : L →ₐ[ℚ] Qbar, v = ptPlace (ptOfEmb w σ) := by
      by_contra hall; push Not at hall
      have h0 := Finsupp.mem_support_iff.mp hv
      rw [show (∑ σ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w σ)) (1 : ℤ)) v =
          ∑ σ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w σ)) (1 : ℤ) v from
        map_sum (Finsupp.applyAddHom v) _ _] at h0
      exact h0 (Finset.sum_eq_zero fun σ _ => Finsupp.single_eq_of_ne (fun h => hall σ h))
    rcases hv_ex with ⟨σ, rfl⟩
    rw [ptOfPlaceQbar_ptPlace] at hv_red
    have hmem_bad : σ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_red⟩
    rw [hbad0] at hmem_bad; exact Finset.notMem_empty _ hmem_bad
  have hbad_pos : 1 ≤ bad.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hbad0)
  have hbad_le : bad.card ≤ Fintype.card (L →ₐ[ℚ] Qbar) := Finset.card_le_univ _
  have hm_cases : placeDeg (Place.fin w) = 1 ∨ placeDeg (Place.fin w) = 2 ∨ placeDeg (Place.fin w) = 3 := by omega
  rcases hm_cases with hm1 | hm2 | hm3
  · exfalso
    obtain ⟨σ, hσ_bad⟩ := Finset.nonempty_iff_ne_empty.mpr hbad0
    have hσ_red : redPt13 (ptOfEmb w σ) = S13_pt := (Finset.mem_filter.mp hσ_bad).2
    have huniv1 : (Finset.univ : Finset (L →ₐ[ℚ] Qbar)) = {σ} :=
      (Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
        (by rw [Finset.card_singleton, Finset.card_univ, hcard, hm1])).symm
    have hrat : (Algebra.norm ℚ uw : Qbar) = σ uw := by
      have h := Algebra.norm_eq_prod_embeddings ℚ Qbar uw
      change (Algebra.norm ℚ uw : Qbar) = ∏ τ : L →ₐ[ℚ] Qbar, τ uw at h
      rw [h, huniv1, Finset.prod_singleton]
    have hsq := hU_bad σ hσ_red
    rw [← hrat] at hsq
    exact hrat_not_odd_pow (Algebra.norm ℚ uw) 1 odd_one (by simpa using hsq)
  · have hcard2 : Fintype.card (L →ₐ[ℚ] Qbar) = 2 := by rw [hcard, hm2]
    obtain ⟨σ1, σ2, h12, huniv2⟩ : ∃ σ1 σ2 : L →ₐ[ℚ] Qbar, σ1 ≠ σ2 ∧
        (Finset.univ : Finset (L →ₐ[ℚ] Qbar)) = {σ1, σ2} := by
      have hc : (Finset.univ : Finset (L →ₐ[ℚ] Qbar)).card = 2 := by rw [Finset.card_univ, hcard2]
      rcases Finset.card_eq_two.mp hc with ⟨σ1, σ2, h12, h⟩
      exact ⟨σ1, σ2, h12, h⟩
    obtain ⟨⟨pU, hpU⟩, ⟨sU, hsU⟩⟩ := elem_symm_rat_deg2 σ1 σ2 h12 hcard2 uw
    have hboth_bad : redPt13 (ptOfEmb w σ1) = S13_pt ∧ redPt13 (ptOfEmb w σ2) = S13_pt := by
      have h1or2 : redPt13 (ptOfEmb w σ1) = S13_pt ∨ redPt13 (ptOfEmb w σ2) = S13_pt := by
        obtain ⟨τ, hτ⟩ := Finset.nonempty_iff_ne_empty.mpr hbad0
        have hmem : τ ∈ ({σ1, σ2} : Finset _) := huniv2 ▸ Finset.mem_univ τ
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact Or.inl (Finset.mem_filter.mp hτ).2
        · exact Or.inr (Finset.mem_singleton.mp h2 ▸ (Finset.mem_filter.mp hτ).2)
      have hcontra : ∀ (τ1 τ2 : L →ₐ[ℚ] Qbar),
          (pU : Qbar) = τ1 uw * τ2 uw → (sU : Qbar) = τ1 uw + τ2 uw →
          redPt13 (ptOfEmb w τ1) = S13_pt → redPt13 (ptOfEmb w τ2) ≠ S13_pt → False := by
        intro τ1 τ2 hp hs hb hg
        have hv1 : v13 (τ1 uw) ^ 2 = γ := hU_bad τ1 hb
        have hv1_lt : v13 (τ1 uw) < 1 := by
          by_contra hge; push Not at hge
          have : (1 : O13.ValueGroup) ≤ v13 (τ1 uw) ^ 2 := one_le_pow₀ hge
          rw [hv1] at this; exact not_lt_of_ge this hγ_lt
        have hv2 : 1 ≤ v13 (τ2 uw) := hU_good τ2 hg
        have hvs : v13 (sU : Qbar) = v13 (τ2 uw) := by
          rw [hs, add_comm, Valuation.map_add_eq_of_lt_left v13 (lt_of_lt_of_le hv1_lt hv2)]
        have hv2_ne : v13 (τ2 uw) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hv2)
        have hrat_sq : v13 ((pU / sU : ℚ) : Qbar) ^ 2 = γ := by
          rw [Rat.cast_div, map_div₀, hp, map_mul, hvs, mul_div_cancel_right₀ _ hv2_ne, hv1]
        exact hrat_not_odd_pow (pU / sU) 1 odd_one (by simpa using hrat_sq)
      rcases h1or2 with h1 | h2
      · refine ⟨h1, ?_⟩
        by_contra h2; exact hcontra σ1 σ2 hpU hsU h1 h2
      · refine ⟨?_, h2⟩
        by_contra h1; exact hcontra σ2 σ1 (by rw [hpU, mul_comm]) (by rw [hsU, add_comm]) h2 h1
    have hU1_sq : v13 (σ1 uw) ^ 2 = γ := hU_bad σ1 hboth_bad.1
    have hU2_sq : v13 (σ2 uw) ^ 2 = γ := hU_bad σ2 hboth_bad.2
    have hU1_lt : v13 (σ1 uw) < 1 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hU1_sq ▸ one_le_pow₀ hge) hγ_lt
    have hU2_lt : v13 (σ2 uw) < 1 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hU2_sq ▸ one_le_pow₀ hge) hγ_lt
    have hsU_le : v13 (σ1 uw + σ2 uw) ≤ γ := by
      rw [← hsU]
      exact v13_rat_le_thirteen_of_lt_one (hsU.symm ▸ Valuation.map_add_lt v13 hU1_lt hU2_lt)
    have hdiff_sq : v13 (σ1 uw - σ2 uw) ^ 2 = γ := by
      have h2U1 : v13 ((2 : Qbar) * σ1 uw) = v13 (σ1 uw) := by
        rw [map_mul, show (2 : Qbar) = ((2 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
      have hγ_lt_U1 : γ < v13 (σ1 uw) := by
        by_contra hge; push Not at hge
        have hsq : v13 (σ1 uw) ^ 2 ≤ γ ^ 2 := pow_le_pow_left' hge 2
        rw [hU1_sq] at hsq
        have hlt2 : γ ^ 2 < γ := by rw [sq]; calc γ * γ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
          _ = γ := mul_one _
        exact not_lt_of_ge hsq hlt2
      have hsub : σ1 uw - σ2 uw = (2 : Qbar) * σ1 uw - (σ1 uw + σ2 uw) := by ring
      rw [hsub, Valuation.map_sub_eq_of_lt_left v13 (by rw [h2U1]; exact lt_of_le_of_lt hsU_le hγ_lt_U1), h2U1, hU1_sq]
    obtain ⟨⟨pV, hpV⟩, ⟨sV, hsV⟩⟩ := elem_symm_rat_deg2 σ1 σ2 h12 hcard2 vw
    have hV1_lt : v13 (σ1 vw) < 1 := by rw [hV_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ σ1) hboth_bad.1).2.1
    have hV2_lt : v13 (σ2 vw) < 1 := by rw [hV_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ σ2) hboth_bad.2).2.1
    have hpV_le : v13 (σ1 vw * σ2 vw) ≤ γ := by
      rw [← hpV]; refine v13_rat_le_thirteen_of_lt_one ?_
      rw [hpV, map_mul]
      calc v13 (σ1 vw) * v13 (σ2 vw) ≤ v13 (σ1 vw) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hV2_lt) zero_le
        _ = v13 (σ1 vw) := mul_one _
        _ < 1 := hV1_lt
    have hsV_le : v13 (σ1 vw + σ2 vw) ≤ γ := by
      rw [← hsV]; exact v13_rat_le_thirteen_of_lt_one (hsV.symm ▸ Valuation.map_add_lt v13 hV1_lt hV2_lt)
    have hV1_sq : v13 (σ1 vw) ^ 2 ≤ γ := by
      have hid : σ1 vw ^ 2 = σ1 vw * (σ1 vw + σ2 vw) - σ1 vw * σ2 vw := by ring
      rw [← map_pow, hid]
      refine (v13_sub_le_max _ _).trans (max_le ?_ hpV_le)
      rw [map_mul]; calc v13 (σ1 vw) * v13 (σ1 vw + σ2 vw) ≤ 1 * γ := mul_le_mul' (le_of_lt hV1_lt) hsV_le
        _ = γ := one_mul _
    have hV2_sq : v13 (σ2 vw) ^ 2 ≤ γ := by
      have hid : σ2 vw ^ 2 = σ2 vw * (σ1 vw + σ2 vw) - σ1 vw * σ2 vw := by ring
      rw [← map_pow, hid]
      refine (v13_sub_le_max _ _).trans (max_le ?_ hpV_le)
      rw [map_mul]; calc v13 (σ2 vw) * v13 (σ1 vw + σ2 vw) ≤ 1 * γ := mul_le_mul' (le_of_lt hV2_lt) hsV_le
        _ = γ := one_mul _
    right
    refine ⟨σ1, σ2, h12, fun σ => ⟨fun _ => ?_, ?_⟩, ?_⟩
    · have hmem : σ ∈ ({σ1, σ2} : Finset _) := huniv2 ▸ Finset.mem_univ σ
      simpa using hmem
    · rintro (rfl | rfl)
      · exact hboth_bad.1
      · exact hboth_bad.2
    · dsimp only
      rw [← hU_eq σ1, ← hU_eq σ2, ← hV_eq σ1, ← hV_eq σ2]
      exact ⟨hsU_le, hdiff_sq, hV1_sq, hV2_sq⟩
  · have hcard3 : Fintype.card (L →ₐ[ℚ] Qbar) = 3 := by rw [hcard, hm3]
    obtain ⟨σ1, σ2, σ3, h12, h13, h23, huniv3⟩ : ∃ σ1 σ2 σ3 : L →ₐ[ℚ] Qbar,
        σ1 ≠ σ2 ∧ σ1 ≠ σ3 ∧ σ2 ≠ σ3 ∧ (Finset.univ : Finset (L →ₐ[ℚ] Qbar)) = {σ1, σ2, σ3} := by
      have hc : (Finset.univ : Finset (L →ₐ[ℚ] Qbar)).card = 3 := by rw [Finset.card_univ, hcard3]
      rcases Finset.card_eq_three.mp hc with ⟨σ1, σ2, σ3, h12, h13, h23, h⟩
      exact ⟨σ1, σ2, σ3, h12, h13, h23, h⟩
    have hbad_eq2 : bad.card = 2 := by
      have hle3 : bad.card ≤ 3 := by omega
      have hcases : bad.card = 1 ∨ bad.card = 2 ∨ bad.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · exfalso
        rcases Finset.card_eq_one.mp hc1 with ⟨τ1, hbad_eq⟩
        have hτ1_mem : τ1 ∈ bad := hbad_eq.symm ▸ Finset.mem_singleton_self τ1
        have hτ1_bad : redPt13 (ptOfEmb w τ1) = S13_pt := (Finset.mem_filter.mp hτ1_mem).2
        have hrest_card : (Finset.univ.erase τ1).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3]
        rcases Finset.card_eq_two.mp hrest_card with ⟨τ2, τ3, hτ23, herase⟩
        have hτ12 : τ1 ≠ τ2 := fun h => by
          have : τ2 ∈ Finset.univ.erase τ1 := herase ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_erase.mp this).1 h.symm
        have hτ13 : τ1 ≠ τ3 := fun h => by
          have : τ3 ∈ Finset.univ.erase τ1 := herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.mem_erase.mp this).1 h.symm
        have hτ2_good : redPt13 (ptOfEmb w τ2) ≠ S13_pt := fun hb =>
          hτ12.symm (Finset.mem_singleton.mp (hbad_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
        have hτ3_good : redPt13 (ptOfEmb w τ3) ≠ S13_pt := fun hb =>
          hτ13.symm (Finset.mem_singleton.mp (hbad_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
        obtain ⟨⟨e3, he3⟩, ⟨e2, he2⟩, _⟩ := elem_symm_rat_deg3 τ1 τ2 τ3 hτ12 hτ13 hτ23 hcard3 uw
        have hv1 : v13 (τ1 uw) ^ 2 = γ := hU_bad τ1 hτ1_bad
        have hv1_lt : v13 (τ1 uw) < 1 := by
          by_contra hge; push Not at hge; exact not_lt_of_ge (hv1 ▸ one_le_pow₀ hge) hγ_lt
        have hv2 : 1 ≤ v13 (τ2 uw) := hU_good τ2 hτ2_good
        have hv3 : 1 ≤ v13 (τ3 uw) := hU_good τ3 hτ3_good
        have hv23_pos : 0 < v13 (τ2 uw) * v13 (τ3 uw) :=
          mul_pos (lt_of_lt_of_le zero_lt_one hv2) (lt_of_lt_of_le zero_lt_one hv3)
        have hve2 : v13 (e2 : Qbar) = v13 (τ2 uw) * v13 (τ3 uw) := by
          have heq2 : (e2 : Qbar) = τ2 uw * τ3 uw + (τ1 uw * τ2 uw + τ1 uw * τ3 uw) := by linear_combination he2
          rw [heq2, Valuation.map_add_eq_of_lt_left v13]
          · rw [map_mul]
          · rw [map_mul]
            refine Valuation.map_add_lt v13 ?_ ?_
            · rw [map_mul]; calc v13 (τ1 uw) * v13 (τ2 uw) < 1 * v13 (τ2 uw) :=
                  mul_lt_mul_of_pos_right hv1_lt (lt_of_lt_of_le zero_lt_one hv2)
                _ = v13 (τ2 uw) := one_mul _
                _ ≤ v13 (τ2 uw) * v13 (τ3 uw) := le_mul_of_one_le_right zero_le hv3
            · rw [map_mul]; calc v13 (τ1 uw) * v13 (τ3 uw) < 1 * v13 (τ3 uw) :=
                  mul_lt_mul_of_pos_right hv1_lt (lt_of_lt_of_le zero_lt_one hv3)
                _ = v13 (τ3 uw) := one_mul _
                _ ≤ v13 (τ2 uw) * v13 (τ3 uw) := le_mul_of_one_le_left zero_le hv2
        have hrat_sq : v13 ((e3 / e2 : ℚ) : Qbar) ^ 2 = γ := by
          rw [Rat.cast_div, map_div₀, he3, map_mul, map_mul, hve2, mul_assoc,
            mul_div_cancel_right₀ _ (ne_of_gt hv23_pos), hv1]
        exact hrat_not_odd_pow (e3 / e2) 1 odd_one (by simpa using hrat_sq)
      · exact hc2
      · exfalso
        have hbad_univ : bad = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [hc3, Finset.card_univ, hcard3])
        have hb1 : redPt13 (ptOfEmb w σ1) = S13_pt := (Finset.mem_filter.mp (show σ1 ∈ bad from hbad_univ.symm ▸ Finset.mem_univ σ1)).2
        have hb2 : redPt13 (ptOfEmb w σ2) = S13_pt := (Finset.mem_filter.mp (show σ2 ∈ bad from hbad_univ.symm ▸ Finset.mem_univ σ2)).2
        have hb3 : redPt13 (ptOfEmb w σ3) = S13_pt := (Finset.mem_filter.mp (show σ3 ∈ bad from hbad_univ.symm ▸ Finset.mem_univ σ3)).2
        obtain ⟨⟨e3, he3⟩, _, _⟩ := elem_symm_rat_deg3 σ1 σ2 σ3 h12 h13 h23 hcard3 uw
        have hrat_sq : v13 (e3 : Qbar) ^ 2 = γ ^ 3 := by
          rw [he3, map_mul, map_mul, mul_pow, mul_pow, hU_bad σ1 hb1, hU_bad σ2 hb2, hU_bad σ3 hb3,
            pow_succ, sq]
        exact hrat_not_odd_pow e3 3 (by decide) hrat_sq
    rcases Finset.card_eq_two.mp hbad_eq2 with ⟨τ1, τ2, hτ12, hbad_pair⟩
    have hτ1_bad : redPt13 (ptOfEmb w τ1) = S13_pt :=
      (Finset.mem_filter.mp (show τ1 ∈ bad from hbad_pair.symm ▸ Finset.mem_insert_self _ _)).2
    have hτ2_bad : redPt13 (ptOfEmb w τ2) = S13_pt :=
      (Finset.mem_filter.mp (show τ2 ∈ bad from hbad_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    have hcomp_card : (Finset.univ \ bad).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard3, hbad_eq2]
    rcases Finset.card_eq_one.mp hcomp_card with ⟨τ3, hcomp_eq⟩
    have hτ3_not_bad : τ3 ∉ bad := (Finset.mem_sdiff.mp (show τ3 ∈ Finset.univ \ bad from hcomp_eq.symm ▸ Finset.mem_singleton_self τ3)).2
    have hτ3_good : redPt13 (ptOfEmb w τ3) ≠ S13_pt := fun hb =>
      hτ3_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hτ13 : τ1 ≠ τ3 := fun h => hτ3_not_bad (h ▸ hbad_pair.symm ▸ Finset.mem_insert_self _ _)
    have hτ23 : τ2 ≠ τ3 := fun h => hτ3_not_bad (h ▸ hbad_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdeg3_small_pair : ∀ z : L, v13 (τ1 z) < 1 → v13 (τ2 z) < 1 → 1 ≤ v13 (τ3 z) →
        v13 (τ1 z + τ2 z) ≤ γ ∧ v13 (τ1 z * τ2 z) ≤ γ ∧ v13 (τ1 z) ^ 2 ≤ γ ∧ v13 (τ2 z) ^ 2 ≤ γ := by
      intro z hz1 hz2 hz3
      obtain ⟨⟨e3, he3⟩, ⟨e2, he2⟩, ⟨e1, he1⟩⟩ := elem_symm_rat_deg3 τ1 τ2 τ3 hτ12 hτ13 hτ23 hcard3 z
      have hz3_pos : 0 < v13 (τ3 z) := lt_of_lt_of_le zero_lt_one hz3
      have hve1 : v13 (e1 : Qbar) = v13 (τ3 z) := by
        have h1 : (e1 : Qbar) = τ3 z + (τ1 z + τ2 z) := by linear_combination he1
        rw [h1, Valuation.map_add_eq_of_lt_left v13
          (lt_of_lt_of_le (Valuation.map_add_lt v13 hz1 hz2) hz3)]
      have hprod_le : v13 (τ1 z * τ2 z) ≤ γ := by
        have hrat_eq : v13 ((e3 / e1 : ℚ) : Qbar) = v13 (τ1 z * τ2 z) := by
          rw [Rat.cast_div, map_div₀, he3, map_mul, hve1, mul_div_cancel_right₀ _ (ne_of_gt hz3_pos)]
        rw [← hrat_eq]
        refine v13_rat_le_thirteen_of_lt_one ?_
        rw [hrat_eq, map_mul]
        calc v13 (τ1 z) * v13 (τ2 z) ≤ v13 (τ1 z) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hz2) zero_le
          _ = v13 (τ1 z) := mul_one _
          _ < 1 := hz1
      have hsum_le : v13 (τ1 z + τ2 z) ≤ γ := by
        have hrat_lt : v13 ((e2 / e1 : ℚ) : Qbar) < 1 := by
          rw [Rat.cast_div, map_div₀, hve1, div_lt_iff₀ hz3_pos, one_mul]
          have h2 : (e2 : Qbar) = τ3 z * (τ1 z + τ2 z) + τ1 z * τ2 z := by linear_combination he2
          rw [h2]
          refine Valuation.map_add_lt v13 ?_ ?_
          · rw [map_mul]; calc v13 (τ3 z) * v13 (τ1 z + τ2 z) < v13 (τ3 z) * 1 :=
                mul_lt_mul_of_pos_left (Valuation.map_add_lt v13 hz1 hz2) hz3_pos
              _ = v13 (τ3 z) := mul_one _
          · calc v13 (τ1 z * τ2 z) ≤ γ := hprod_le
              _ < 1 := hγ_lt
              _ ≤ v13 (τ3 z) := hz3
        have hrat_le := v13_rat_le_thirteen_of_lt_one hrat_lt
        rw [Rat.cast_div, map_div₀, hve1, div_le_iff₀ hz3_pos] at hrat_le
        have hsub : τ3 z * (τ1 z + τ2 z) = (e2 : Qbar) - τ1 z * τ2 z := by linear_combination -he2
        have hmul_le : v13 (τ3 z) * v13 (τ1 z + τ2 z) ≤ γ * v13 (τ3 z) := by
          rw [← map_mul, hsub]
          refine (v13_sub_le_max _ _).trans (max_le hrat_le ?_)
          exact hprod_le.trans (le_mul_of_one_le_right zero_le hz3)
        exact le_of_mul_le_mul_left (by rwa [mul_comm γ] at hmul_le) hz3_pos
      have hsq1 : v13 (τ1 z) ^ 2 ≤ γ := by
        have hid : τ1 z ^ 2 = τ1 z * (τ1 z + τ2 z) - τ1 z * τ2 z := by ring
        rw [← map_pow, hid]
        refine (v13_sub_le_max _ _).trans (max_le ?_ hprod_le)
        rw [map_mul]; calc v13 (τ1 z) * v13 (τ1 z + τ2 z) ≤ 1 * γ := mul_le_mul' (le_of_lt hz1) hsum_le
          _ = γ := one_mul _
      have hsq2 : v13 (τ2 z) ^ 2 ≤ γ := by
        have hid : τ2 z ^ 2 = τ2 z * (τ1 z + τ2 z) - τ1 z * τ2 z := by ring
        rw [← map_pow, hid]
        refine (v13_sub_le_max _ _).trans (max_le ?_ hprod_le)
        rw [map_mul]; calc v13 (τ2 z) * v13 (τ1 z + τ2 z) ≤ 1 * γ := mul_le_mul' (le_of_lt hz2) hsum_le
          _ = γ := one_mul _
      exact ⟨hsum_le, hprod_le, hsq1, hsq2⟩
    have hU1_sq : v13 (τ1 uw) ^ 2 = γ := hU_bad τ1 hτ1_bad
    have hU1_lt : v13 (τ1 uw) < 1 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (hU1_sq ▸ one_le_pow₀ hge) hγ_lt
    have hU2_lt : v13 (τ2 uw) < 1 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (hU_bad τ2 hτ2_bad ▸ one_le_pow₀ hge) hγ_lt
    have hU3_ge : 1 ≤ v13 (τ3 uw) := hU_good τ3 hτ3_good
    have ⟨hUsum_le, _, _, _⟩ := hdeg3_small_pair uw hU1_lt hU2_lt hU3_ge
    have hUdiff_sq : v13 (τ1 uw - τ2 uw) ^ 2 = γ := by
      have h2U1 : v13 ((2 : Qbar) * τ1 uw) = v13 (τ1 uw) := by
        rw [map_mul, show (2 : Qbar) = ((2 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
      have hγ_lt_U1 : γ < v13 (τ1 uw) := by
        by_contra hge; push Not at hge
        have hsq : v13 (τ1 uw) ^ 2 ≤ γ ^ 2 := pow_le_pow_left' hge 2
        rw [hU1_sq] at hsq
        have hlt2 : γ ^ 2 < γ := by rw [sq]; calc γ * γ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
          _ = γ := mul_one _
        exact not_lt_of_ge hsq hlt2
      have hsub : τ1 uw - τ2 uw = (2 : Qbar) * τ1 uw - (τ1 uw + τ2 uw) := by ring
      rw [hsub, Valuation.map_sub_eq_of_lt_left v13 (by rw [h2U1]; exact lt_of_le_of_lt hUsum_le hγ_lt_U1), h2U1, hU1_sq]
    have hV1_lt : v13 (τ1 vw) < 1 := by rw [hV_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ τ1) hτ1_bad).2.1
    have hV2_lt : v13 (τ2 vw) < 1 := by rw [hV_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ τ2) hτ2_bad).2.1
    have hV_sq : v13 (τ1 vw) ^ 2 ≤ γ ∧ v13 (τ2 vw) ^ 2 ≤ γ := by
      by_cases hV3 : 1 ≤ v13 (τ3 vw)
      · have h := hdeg3_small_pair vw hV1_lt hV2_lt hV3; exact ⟨h.2.2.1, h.2.2.2⟩
      · push Not at hV3
        have hX3 : 1 ≤ v13 (τ3 tw) := by
          by_contra hXlt; push Not at hXlt
          have h4V3 : v13 ((4 : Qbar) * τ3 vw) < 1 := by
            rw [map_mul, show (4 : Qbar) = ((4 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
            exact hV3
          have heq : τ3 uw = τ3 tw + 4 * τ3 vw := by rw [hU_eq, hX_eq, hV_eq]; ring
          have hlt1 : v13 (τ3 uw) < 1 := heq ▸ Valuation.map_add_lt v13 hXlt h4V3
          exact not_lt_of_ge hU3_ge hlt1
        have hX1_lt : v13 (τ1 tw) < 1 := by rw [hX_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ τ1) hτ1_bad).1
        have hX2_lt : v13 (τ2 tw) < 1 := by rw [hX_eq]; exact (v13_lt_one_of_redPt13_eq_S13 (hQσ τ2) hτ2_bad).1
        have ⟨_, _, hX1_sq, hX2_sq⟩ := hdeg3_small_pair tw hX1_lt hX2_lt hX3
        have hded : ∀ τ : L →ₐ[ℚ] Qbar, v13 (τ uw) ^ 2 = γ → v13 (τ tw) ^ 2 ≤ γ → v13 (τ vw) ^ 2 ≤ γ := by
          intro τ hU hX
          have h4V : (4 : Qbar) * τ vw = τ uw - τ tw := by rw [hU_eq, hX_eq, hV_eq]; ring
          have hv : v13 (τ vw) = v13 (τ uw - τ tw) := by
            have := congrArg v13 h4V
            rwa [map_mul, show (4 : Qbar) = ((4 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul] at this
          rw [hv]
          have hmax : v13 (τ uw - τ tw) ≤ max (v13 (τ uw)) (v13 (τ tw)) := v13_sub_le_max _ _
          rcases le_total (v13 (τ uw)) (v13 (τ tw)) with hle | hle
          · rw [max_eq_right hle] at hmax; exact (pow_le_pow_left' hmax 2).trans hX
          · rw [max_eq_left hle] at hmax; exact (pow_le_pow_left' hmax 2).trans (le_of_eq hU)
        exact ⟨hded τ1 hU1_sq hX1_sq, hded τ2 (hU_bad τ2 hτ2_bad) hX2_sq⟩
    right
    refine ⟨τ1, τ2, hτ12, fun σ => ?_, ?_⟩
    · have hiff : σ ∈ bad ↔ σ = τ1 ∨ σ = τ2 := by rw [hbad_pair]; simp
      simpa [bad] using hiff
    · dsimp only
      rw [← hU_eq τ1, ← hU_eq τ2, ← hV_eq τ1, ← hV_eq τ2]
      exact ⟨hUsum_le, hUdiff_sq, hV_sq.1, hV_sq.2⟩

end BdmtvSplitCartan13.Stage4
