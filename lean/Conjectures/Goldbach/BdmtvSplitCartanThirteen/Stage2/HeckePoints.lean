import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeDiv
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeData
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Point-Fiber Valuation Infrastructure & Triple Fibers `T₂(P₀) = 3 P₀`, `T₂(P₆) = 3 P₂`

Builds on `Stage2.HeckeDiv`, `Stage2.HeckeData`, and `Stage2.FiniteFields` to prove:
1. `mapDiv_injective` for any field homomorphism `φ : F →+* L` between char-0 fields.
2. `norm_t2ZRoot_sub : Algebra.norm (QfFuncField F) (t2ZRoot F - algebraMap _ _ c) = -(t2PolyK F).eval c`.
3. `t2ZRoot_mem_t2IntRing_of_coeffs` and local coordinate / valuation helpers for `T₂`.
4. Exact ramified/triple-root fibers:
   - `T2Place_P0 : T2Place (Place.inf .P0) = 3 • Finsupp.single (Place.inf .P0) 1`
   - `T2Place_P6 : T2Place (ptPlace (mkPt 5 3 2 ...)) = 3 • Finsupp.single (Place.inf .P2) 1`
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

instance instCharZeroK13 : CharZero Stage3.K13 :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg Stage3.K13.a h)⟩

/-! ## Section 1: Injectivity of `mapDiv`, Norm of `t2ZRoot - c`, and Valuation Helpers -/

theorem map_t2Den_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2Den x y z) = t2Den (f x) (f y) (f z) := by simp only [t2Den, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem map_t2E1z_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E1z x y z) = t2E1z (f x) (f y) (f z) := by simp only [t2E1z, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem map_t2E2z_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E2z x y z) = t2E2z (f x) (f y) (f z) := by simp only [t2E2z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
theorem map_t2E3z_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E3z x y z) = t2E3z (f x) (f y) (f z) := by simp only [t2E3z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
theorem map_t2P0_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P0 x y z) = t2P0 (f x) (f y) (f z) := by simp only [t2P0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
theorem map_t2P1_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P1 x y z) = t2P1 (f x) (f y) (f z) := by simp only [t2P1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
theorem map_t2P2_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P2 x y z) = t2P2 (f x) (f y) (f z) := by simp only [t2P2, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem map_t2P3_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P3 x y z) = t2P3 (f x) (f y) (f z) := by simp only [t2P3, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma finsupp_sum_apply_hp {F : Type*} [Field F] {α : Type*} {s : Finset α}
    (f : α → Div F) (u : Place F) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- `mapDiv φ : Div F →+ Div L` is injective for any field homomorphism `φ : F →+* L`
between characteristic-0 fields. -/
theorem mapDiv_injective {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) : Function.Injective (mapDiv φ) := by
  intro D1 D2 h
  have h0 : mapDiv φ (D1 - D2) = 0 := by rw [map_sub, h, sub_self]
  suffices hsub : D1 - D2 = 0 from sub_eq_zero.mp hsub
  ext w
  by_contra hne
  have hdeg : degDiv (mapDiv φ (Finsupp.single w (1 : ℤ))) = (placeDeg w : ℤ) := by
    rw [degDiv_mapDiv, degDiv_single]; ring
  have hne_single : mapDiv φ (Finsupp.single w (1 : ℤ)) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hdeg
    have hpos := placeDeg_pos w
    omega
  have hex : ∃ u : Place L, mapDiv φ (Finsupp.single w (1 : ℤ)) u ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_single (Finsupp.ext hall)
  rcases hex with ⟨u, hu⟩
  have hrepr : D1 - D2 = ∑ x ∈ (D1 - D2).support, Finsupp.single x ((D1 - D2) x) :=
    (Finsupp.sum_single _).symm
  have hval := congrArg (fun E : Div L => E u) h0
  rw [hrepr, map_sum, finsupp_sum_apply_hp, Finsupp.zero_apply] at hval
  have hw_supp : w ∈ (D1 - D2).support := Finsupp.mem_support_iff.mpr hne
  rw [Finset.sum_eq_single w] at hval
  · have hsm : Finsupp.single w ((D1 - D2) w) = (D1 - D2) w • Finsupp.single w (1 : ℤ) := by
      ext y; by_cases hy : y = w <;> simp [hy]
    rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hval
    exact mul_ne_zero hne hu hval
  · intro x _ hxw
    have hx0 : mapDiv φ (Finsupp.single x (1 : ℤ)) u = 0 := by
      by_contra hne'
      exact hxw (mapDiv_single_unique φ u hne' hu)
    have hsm : Finsupp.single x ((D1 - D2) x) = (D1 - D2) x • Finsupp.single x (1 : ℤ) := by
      ext y; by_cases hy : y = x <;> simp [hy]
    rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul, hx0, mul_zero]
  · intro hnot; exact absurd hw_supp hnot

/-- Abstract monic cubic norm lemma over ANY field `K`: avoids unfolding `QfFuncField` during `whnf`. -/
private lemma norm_adjoinRoot_cubic_sub {K : Type*} [Field K] (e1 e2 e3 c : K) :
    let p : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C e1 * Polynomial.X ^ 2 +
      Polynomial.C e2 * Polynomial.X - Polynomial.C e3
    Algebra.norm K (AdjoinRoot.root p - algebraMap K (AdjoinRoot p) c) = -(p.eval c) := by
  intro p
  have hlt : (-(Polynomial.C e1 * Polynomial.X ^ 2) + Polynomial.C e2 * Polynomial.X - Polynomial.C e3).degree <
      (Polynomial.X ^ 3 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg]
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (Polynomial.C e1).degree + (Polynomial.X ^ 2 : Polynomial K).degree ≤ (2 : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add Polynomial.degree_C_le le_rfl
        exact lt_of_le_of_lt h1 (by decide)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (Polynomial.C e2).degree + (Polynomial.X : Polynomial K).degree ≤ (1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
        exact lt_of_le_of_lt h1 (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hp_eq : p = Polynomial.X ^ 3 + (-(Polynomial.C e1 * Polynomial.X ^ 2) +
      Polynomial.C e2 * Polynomial.X - Polynomial.C e3) := by dsimp [p]; ring
  have hmon : p.Monic := by rw [hp_eq]; exact (Polynomial.monic_X_pow 3).add_of_left hlt
  have hdeg : p.natDegree = 3 := by
    have hd : p.degree = (3 : ℕ) := by
      rw [hp_eq, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let b : Module.Basis (Fin 3) K (AdjoinRoot p) := pb.basis.reindex e
  have hb0 : b 0 = 1 := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]; simp [e]
  have hb1 : b 1 = AdjoinRoot.root p := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]; simp [e, pb]
  have hb2 : b 2 = AdjoinRoot.root p ^ 2 := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]; simp [e, pb]
  have hz3 : AdjoinRoot.root p ^ 3 = e1 • b 2 - e2 • b 1 + e3 • b 0 := by
    have hroot := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hroot
    rw [hb0, hb1, hb2]
    simp only [Algebra.smul_def, mul_one]
    change AdjoinRoot.root p ^ 3 = AdjoinRoot.of p e1 * AdjoinRoot.root p ^ 2 -
      AdjoinRoot.of p e2 * AdjoinRoot.root p + AdjoinRoot.of p e3
    linear_combination hroot
  let x := AdjoinRoot.root p - algebraMap K (AdjoinRoot p) c
  have hcol0 : x * b 0 = (-c) • b 0 + (1 : K) • b 1 + (0 : K) • b 2 := by
    rw [hb0, hb1, hb2]; simp only [x, Algebra.smul_def, map_neg, map_one, map_zero]; ring
  have hcol1 : x * b 1 = (0 : K) • b 0 + (-c) • b 1 + (1 : K) • b 2 := by
    rw [hb0, hb1, hb2]; simp only [x, Algebra.smul_def, map_neg, map_one, map_zero]; ring
  have hcol2 : x * b 2 = e3 • b 0 + (-e2) • b 1 + (e1 - c) • b 2 := by
    have h1 : x * b 2 = AdjoinRoot.root p ^ 3 - c • b 2 := by
      rw [hb2]; simp only [x, Algebra.smul_def]; ring
    rw [h1, hz3, sub_smul, neg_smul]; abel
  have hmat : Algebra.leftMulMatrix b x = !![-c, 0, e3; 1, -c, -e2; 0, 1, e1 - c] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · dsimp; rw [hcol0]; simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]; fin_cases i <;> simp
    · dsimp; rw [hcol1]; simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]; fin_cases i <;> simp
    · dsimp; rw [hcol2]; simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]; fin_cases i <;> simp
  rw [Algebra.norm_eq_matrix_det b, hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead,
    p, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Exact norm of `t2ZRoot F - c`: `Norm(z' - c) = -(t2PolyK F).eval c`. -/
theorem norm_t2ZRoot_sub {F : Type*} [Field F] [CharZero F] (c : QfFuncField F) :
    Algebra.norm (QfFuncField F) (t2ZRoot F - algebraMap (QfFuncField F) (T2FuncField F) c) =
      -(t2PolyK F).eval c :=
  norm_adjoinRoot_cubic_sub
    (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) c

/-- Standalone integrality criterion for `t2ZRoot F`: avoids `whnf` on `placeValRing v` expressions. -/
theorem t2ZRoot_mem_t2IntRing_of_coeffs {F : Type*} [Field F] [CharZero F] (v : Place F)
    (c1 c2 c3 : placeValRing v)
    (hc1 : c1.val = t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (hc2 : c2.val = t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (hc3 : c3.val = t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) :
    t2ZRoot F ∈ t2IntRing v := by
  let pR : Polynomial (placeValRing v) :=
    Polynomial.X ^ 3 - Polynomial.C c1 * Polynomial.X ^ 2 +
    Polynomial.C c2 * Polynomial.X - Polynomial.C c3
  refine ⟨pR, ?_, ?_⟩
  · have hlt : (-(Polynomial.C c1 * Polynomial.X ^ 2) + Polynomial.C c2 * Polynomial.X - Polynomial.C c3).degree <
        (Polynomial.X ^ 3 : Polynomial (placeValRing v)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_neg]
          refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have h1 : (Polynomial.C c1).degree + (Polynomial.X ^ 2 : Polynomial (placeValRing v)).degree ≤ (2 : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl
          exact lt_of_le_of_lt h1 (by decide)
        · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have h1 : (Polynomial.C c2).degree + (Polynomial.X : Polynomial (placeValRing v)).degree ≤ (1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
          exact lt_of_le_of_lt h1 (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have heq : pR = Polynomial.X ^ 3 + (-(Polynomial.C c1 * Polynomial.X ^ 2) +
        Polynomial.C c2 * Polynomial.X - Polynomial.C c3) := by dsimp [pR]; ring
    rw [heq]; exact (Polynomial.monic_X_pow 3).add_of_left hlt
  · simp only [pR, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have halg : ∀ r : placeValRing v, algebraMap (placeValRing v) (T2FuncField F) r = t2Proj1 F r.val :=
      fun r => IsScalarTower.algebraMap_apply (placeValRing v) (QfFuncField F) (T2FuncField F) r
    rw [halg c1, halg c2, halg c3, hc1, hc2, hc3]
    have hcub := t2Cubic_t2ZRoot F; unfold t2Cubic at hcub
    have hd : t2Proj1 F (t2Den (affXK F) (affYK F) 1) ≠ 0 :=
      fun h0 => t2DenK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
    apply mul_left_cancel₀ hd
    rw [mul_zero]; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ (t2DenK_ne_zero F), mul_div_cancel₀ _ (t2DenK_ne_zero F),
      mul_div_cancel₀ _ (t2DenK_ne_zero F)]
    rw [show t2Proj1 F (t2Den (affXK F) (affYK F) 1) = t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2Den_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E1z (affXK F) (affYK F) 1) = t2E1z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E1z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E2z (affXK F) (affYK F) 1) = t2E2z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E2z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E3z (affXK F) (affYK F) 1) = t2E3z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E3z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1]
    exact hcub

/-- If every prime `W | v` maps to the same place `u` with `placeDeg u = placeDeg v`,
then `T2Place v = 3 • Finsupp.single u 1`! -/
theorem T2Place_eq_three_smul_of_all_map_to {F : Type*} [Field F] [CharZero F]
    (v u : Place F) (hdeg : placeDeg u = placeDeg v)
    (hall : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), t2Proj2Place v W = u) :
    T2Place v = (3 : ℤ) • Finsupp.single u (1 : ℤ) := by
  have hzero : ∀ x : Place F, x ≠ u → T2Place v x = 0 := by
    intro x hxu
    simp only [T2Place, finsupp_sum_apply_hp, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun W _ => ?_
    have h1 : (t2SwapPair ⟨v, W⟩).1 = u := hall W
    have hs : (Finsupp.single (t2SwapPair ⟨v, W⟩).1 (1 : ℤ)) x = 0 := by
      rw [h1]; exact Finsupp.single_eq_of_ne hxu
    rw [hs, mul_zero]
  have hsingle : T2Place v = Finsupp.single u (T2Place v u) := by
    ext x
    by_cases hx : x = u
    · subst hx; simp
    · rw [hzero x hx, Finsupp.single_eq_of_ne hx]
  have hdeg_eq := degDiv_T2Place v
  rw [hsingle, degDiv_single, hdeg] at hdeg_eq
  have hv_pos : (0 : ℤ) < (placeDeg v : ℤ) := Nat.cast_pos.mpr (placeDeg_pos v)
  have hcoeff : T2Place v u = 3 := mul_right_cancel₀ (ne_of_gt hv_pos) (by linarith)
  rw [hsingle, hcoeff]
  ext x; by_cases hx : x = u <;> simp [hx]

/-- Auxiliary valuations of `affXK` and `affYK` at the three infinite places. -/
theorem ordAt_inf_affXK_P0 (F : Type*) [Field F] [CharZero F] :
    ordAt (Place.inf .P0) (Units.mk0 (affXK F) (affXK_ne_zero F)) = -2 := by
  change (infEmb F .P0 (affXK F)).order = -2
  rw [show affXK F = algebraMap (QfAffRing F) (QfFuncField F) (affX F) from rfl, infEmb_affX]
  exact infAlpha_order_P0 F

theorem ordAt_inf_affXK_P1 (F : Type*) [Field F] [CharZero F] :
    ordAt (Place.inf .P1) (Units.mk0 (affXK F) (affXK_ne_zero F)) = 1 := by
  change (infEmb F .P1 (affXK F)).order = 1
  rw [show affXK F = algebraMap (QfAffRing F) (QfFuncField F) (affX F) from rfl, infEmb_affX]
  exact infAlpha_order_P1 F

theorem ordAt_inf_affXK_P2 (F : Type*) [Field F] [CharZero F] :
    ordAt (Place.inf .P2) (Units.mk0 (affXK F) (affXK_ne_zero F)) = -1 := by
  change (infEmb F .P2 (affXK F)).order = -1
  rw [show affXK F = algebraMap (QfAffRing F) (QfFuncField F) (affX F) from rfl, infEmb_affX]
  exact infAlpha_order_P2 F

theorem affYK_ne_zero (F : Type*) [Field F] : affYK F ≠ 0 := by
  intro h0
  have h1 : affY F = 0 := affToFuncField_injective F (by rwa [map_zero])
  have h2 := congrArg (evAffPt (1 : F) 1 (by unfold qfPoly; ring)) h1
  rw [evAffPt_affY, map_zero] at h2
  exact one_ne_zero h2

theorem ordAt_inf_affYK (F : Type*) [Field F] [CharZero F] (p : InfPlace) :
    ordAt (Place.inf p) (Units.mk0 (affYK F) (affYK_ne_zero F)) = -1 := by
  change (infEmb F p (affYK F)).order = -1
  rw [show affYK F = algebraMap (QfAffRing F) (QfFuncField F) (affY F) from rfl, infEmb_affY,
    laurentTInv, HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]

/-- Criterion identifying `t2Proj2Place v W = Place.inf .P0`:
`ord_W(t2Proj2 affXK) < 0` and `ord_W(t2Proj2 (affXK / affYK)) < 0`. -/
theorem t2Proj2Place_eq_P0_of_ord {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (hX : t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))) < 0)
    (hXY : t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F) /
      Units.mk0 (affYK F) (affYK_ne_zero F))) < 0) :
    t2Proj2Place v W = Place.inf .P0 := by
  rw [t2OrdAt_t2Proj2] at hX hXY
  have he_pos : (0 : ℤ) < (t2Proj2RamIdx v W : ℤ) := Nat.cast_pos.mpr (t2Proj2RamIdx_pos v W)
  have hX' : ordAt (t2Proj2Place v W) (Units.mk0 (affXK F) (affXK_ne_zero F)) < 0 := by nlinarith
  have hXY' : ordAt (t2Proj2Place v W) (Units.mk0 (affXK F) (affXK_ne_zero F) /
      Units.mk0 (affYK F) (affYK_ne_zero F)) < 0 := by nlinarith
  cases hw : t2Proj2Place v W with
  | inl u =>
    rw [hw] at hX'
    have hnn : 0 ≤ ordAt (Sum.inl u) (Units.mk0 (affXK F) (affXK_ne_zero F)) := by
      have ha0 : affX F ≠ 0 := fun h0 => affXK_ne_zero F (by
        change algebraMap (QfAffRing F) (QfFuncField F) (affX F) = 0; rw [h0, map_zero])
      change 0 ≤ ordAt (Place.fin u) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) _)
      rw [ordAt_fin_algebraMap u ha0]; exact Nat.cast_nonneg _
    omega
  | inr p =>
    rw [hw] at hX' hXY'
    cases p with
    | P0 => rfl
    | P1 => rw [ordAt_inf_affXK_P1] at hX'; omega
    | P2 =>
      rw [ordAt_div, ordAt_inf_affXK_P2, ordAt_inf_affYK] at hXY'
      omega

/-- Criterion identifying `t2Proj2Place v W = Place.inf .P2`:
`ord_W(t2Proj2 affXK) < 0` and `ord_W(t2Proj2 (affXK / affYK)) = 0`. -/
theorem t2Proj2Place_eq_P2_of_ord {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (hX : t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))) < 0)
    (hXY : t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F) /
      Units.mk0 (affYK F) (affYK_ne_zero F))) = 0) :
    t2Proj2Place v W = Place.inf .P2 := by
  rw [t2OrdAt_t2Proj2] at hX hXY
  have he_pos : (0 : ℤ) < (t2Proj2RamIdx v W : ℤ) := Nat.cast_pos.mpr (t2Proj2RamIdx_pos v W)
  have hX' : ordAt (t2Proj2Place v W) (Units.mk0 (affXK F) (affXK_ne_zero F)) < 0 := by nlinarith
  have hXY' : ordAt (t2Proj2Place v W) (Units.mk0 (affXK F) (affXK_ne_zero F) /
      Units.mk0 (affYK F) (affYK_ne_zero F)) = 0 := by nlinarith
  cases hw : t2Proj2Place v W with
  | inl u =>
    rw [hw] at hX'
    have hnn : 0 ≤ ordAt (Sum.inl u) (Units.mk0 (affXK F) (affXK_ne_zero F)) := by
      have ha0 : affX F ≠ 0 := fun h0 => affXK_ne_zero F (by
        change algebraMap (QfAffRing F) (QfFuncField F) (affX F) = 0; rw [h0, map_zero])
      change 0 ≤ ordAt (Place.fin u) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) _)
      rw [ordAt_fin_algebraMap u ha0]; exact Nat.cast_nonneg _
    omega
  | inr p =>
    rw [hw] at hX' hXY'
    cases p with
    | P0 => rw [ordAt_div, ordAt_inf_affXK_P0, ordAt_inf_affYK] at hXY'; omega
    | P1 => rw [ordAt_inf_affXK_P1] at hX'; omega
    | P2 => rfl

/-- Criterion identifying `t2Proj2Place v W = Place.fin u`:
if `t2Proj2(affXK)` and `t2Proj2(affYK)` have nonnegative `t2OrdAt v W` and every nonzero element
of `u.asIdeal` maps to positive `t2OrdAt v W`, then `t2Proj2Place v W = Place.fin u`. -/
theorem t2Proj2Place_eq_fin_of_ideal {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (u : IsDedekindDomain.HeightOneSpectrum (QfAffRing F))
    (hX : 0 ≤ t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))))
    (hY : 0 ≤ t2OrdAt v W (t2Proj2U F (Units.mk0 (affYK F) (affYK_ne_zero F))))
    (hI : ∀ r ∈ u.asIdeal, ∀ hr : r ≠ 0,
      0 < t2OrdAt v W (t2Proj2U F (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r)
        (fun h0 => hr (affToFuncField_injective F (by rwa [map_zero])))))) :
    t2Proj2Place v W = Place.fin u := by
  rw [t2OrdAt_t2Proj2] at hX hY
  have he_pos : (0 : ℤ) < (t2Proj2RamIdx v W : ℤ) := Nat.cast_pos.mpr (t2Proj2RamIdx_pos v W)
  have hX' : 0 ≤ ordAt (t2Proj2Place v W) (Units.mk0 (affXK F) (affXK_ne_zero F)) := by nlinarith
  have hY' : 0 ≤ ordAt (t2Proj2Place v W) (Units.mk0 (affYK F) (affYK_ne_zero F)) := by nlinarith
  cases hw : t2Proj2Place v W with
  | inr p =>
    rw [hw] at hX' hY'
    cases p with
    | P0 => rw [ordAt_inf_affXK_P0] at hX'; omega
    | P1 => rw [ordAt_inf_affYK] at hY'; omega
    | P2 => rw [ordAt_inf_affXK_P2] at hX'; omega
  | inl u' =>
    congr 1
    have hmax : u.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime u.ne_bot u.isPrime
    apply IsDedekindDomain.HeightOneSpectrum.ext
    refine (hmax.eq_of_le u'.isPrime.ne_top fun r hr => ?_).symm
    by_cases hr0 : r = 0
    · rw [hr0]; exact Ideal.zero_mem _
    · have hpos := hI r hr hr0
      rw [t2OrdAt_t2Proj2, hw] at hpos
      have hpos' : 0 < ordAt (Place.fin u') (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r)
          (fun h0 => hr0 (affToFuncField_injective F (by rwa [map_zero])))) := by nlinarith
      rw [ordAt_fin_algebraMap u' hr0] at hpos'
      have hfin : FiniteMultiplicity u'.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left u'.prime (mt Ideal.span_singleton_eq_bot.mp hr0)
      have hge1 : 1 ≤ multiplicity u'.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) := by omega
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem] at hge1
      exact hge1

/-- Specialization of `t2Proj2Place_eq_fin_of_ideal` to an affine point `mkAffPt a b hQ`:
it suffices that `t2Proj2(affXK) - a` and `t2Proj2(affYK) - b` lie in the maximal ideal of `O_W`! -/
theorem t2Proj2Place_eq_ptPlace_mkAffPt {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (a b : F) (hQ : qfPoly a b 1 = 0)
    (ha_mem : t2Proj2 F (affXK F) - algebraMap F (T2FuncField F) a = 0 ∨
      ∃ h : t2Proj2 F (affXK F) - algebraMap F (T2FuncField F) a ≠ 0,
        0 < t2OrdAt v W (Units.mk0 _ h))
    (hb_mem : t2Proj2 F (affYK F) - algebraMap F (T2FuncField F) b = 0 ∨
      ∃ h : t2Proj2 F (affYK F) - algebraMap F (T2FuncField F) b ≠ 0,
        0 < t2OrdAt v W (Units.mk0 _ h)) :
    t2Proj2Place v W = ptPlace (mkAffPt a b hQ) := by
  rw [ptPlace_mkAffPt]
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  have hge0_sub : ∀ (z : T2FuncField F) (c : F),
      (z - algebraMap F (T2FuncField F) c = 0 ∨
        ∃ h : z - algebraMap F (T2FuncField F) c ≠ 0, 0 < V.val (Units.mk0 _ h)) →
      ∀ hz : z ≠ 0, 0 ≤ V.val (Units.mk0 z hz) := by
    intro z c hsub hz
    by_cases hc : algebraMap F (T2FuncField F) c = 0
    · rw [hc, sub_zero] at hsub
      rcases hsub with h0 | ⟨_, hp⟩
      · exact absurd h0 hz
      · omega
    · rcases hsub with h0 | ⟨hs, hp⟩
      · have hzc : z = algebraMap F (T2FuncField F) c := sub_eq_zero.mp h0
        have hu : Units.mk0 z hz = Units.mk0 (algebraMap F (T2FuncField F) c) hc := Units.ext hzc
        rw [hu, V.trivial_base c hc]
      · have hsum : z = (z - algebraMap F (T2FuncField F) c) + algebraMap F (T2FuncField F) c := by ring
        have hu : Units.mk0 z hz = Units.mk0 _ (hsum ▸ hz) := Units.ext hsum
        rw [hu]
        have hmin := V.ultrametric hs hc (hsum ▸ hz)
        rw [V.trivial_base c hc] at hmin
        omega
  have hX_nn : 0 ≤ t2OrdAt v W (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))) :=
    hge0_sub (t2Proj2 F (affXK F)) a ha_mem (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))).ne_zero
  have hY_nn : 0 ≤ t2OrdAt v W (t2Proj2U F (Units.mk0 (affYK F) (affYK_ne_zero F))) :=
    hge0_sub (t2Proj2 F (affYK F)) b hb_mem (t2Proj2U F (Units.mk0 (affYK F) (affYK_ne_zero F))).ne_zero
  have hmem_M : ∀ r : QfAffRing F,
      let z := t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) r) -
        algebraMap F (T2FuncField F) (evAffPt a b hQ r)
      z = 0 ∨ ∃ h : z ≠ 0, 0 < V.val (Units.mk0 z h) := by
    have hM_add : ∀ z1 z2 : T2FuncField F,
        (z1 = 0 ∨ ∃ h : z1 ≠ 0, 0 < V.val (Units.mk0 z1 h)) →
        (z2 = 0 ∨ ∃ h : z2 ≠ 0, 0 < V.val (Units.mk0 z2 h)) →
        (z1 + z2 = 0 ∨ ∃ h : z1 + z2 ≠ 0, 0 < V.val (Units.mk0 (z1 + z2) h)) := by
      intro z1 z2 h1 h2
      by_cases h12 : z1 + z2 = 0
      · exact Or.inl h12
      · right; refine ⟨h12, ?_⟩
        rcases h1 with rfl | ⟨hz1, hp1⟩
        · simp only [zero_add] at h12 ⊢
          rcases h2 with rfl | ⟨_, hp2⟩
          · exact absurd rfl h12
          · simpa using hp2
        · rcases h2 with rfl | ⟨hz2, hp2⟩
          · simpa using hp1
          · exact lt_of_lt_of_le (lt_min hp1 hp2) (V.ultrametric hz1 hz2 h12)
    have hM_mul_nn : ∀ z1 z2 : T2FuncField F,
        (z1 = 0 ∨ ∃ h : z1 ≠ 0, 0 ≤ V.val (Units.mk0 z1 h)) →
        (z2 = 0 ∨ ∃ h : z2 ≠ 0, 0 < V.val (Units.mk0 z2 h)) →
        (z1 * z2 = 0 ∨ ∃ h : z1 * z2 ≠ 0, 0 < V.val (Units.mk0 (z1 * z2) h)) := by
      intro z1 z2 h1 h2
      by_cases h12 : z1 * z2 = 0
      · exact Or.inl h12
      · right; refine ⟨h12, ?_⟩
        have hz1 : z1 ≠ 0 := fun h0 => h12 (by rw [h0, zero_mul])
        have hz2 : z2 ≠ 0 := fun h0 => h12 (by rw [h0, mul_zero])
        rcases h1 with rfl | ⟨_, hn1⟩
        · exact absurd rfl hz1
        · rcases h2 with rfl | ⟨_, hp2⟩
          · exact absurd rfl hz2
          · have hu : Units.mk0 (z1 * z2) h12 = Units.mk0 z1 hz1 * Units.mk0 z2 hz2 := by ext; rfl
            rw [hu, V.val_mul]; omega
    have hM_poly : ∀ p : Polynomial F,
        let z := t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) -
          algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) p))
        z = 0 ∨ ∃ h : z ≠ 0, 0 < V.val (Units.mk0 z h) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        have hsum : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) (p1 + p2))) -
            algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) (p1 + p2))) =
            (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p1)) -
              algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) p1))) +
            (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p2)) -
              algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) p2))) := by
          simp only [map_add]; ring
        rw [hsum]; exact hM_add _ _ ih1 ih2
      | monomial n c =>
        have hmon : AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n c) =
            algebraMap F (QfAffRing F) c * (affY F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        have hprod : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n c))) -
            algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n c))) =
            algebraMap F (T2FuncField F) c *
              ((t2Proj2 F (affYK F)) ^ n - (algebraMap F (T2FuncField F) b) ^ n) := by
          rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, evAffPt_affY]
          have hc1 : algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c) =
              algebraMap F (QfFuncField F) c := (IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F) c).symm
          have hc2 : t2Proj2 F (algebraMap F (QfFuncField F) c) = algebraMap F (T2FuncField F) c :=
            (t2Proj2 F).commutes c
          have hc3 : evAffPt a b hQ (algebraMap F (QfAffRing F) c) = c := (evAffPt a b hQ).commutes c
          rw [hc1, hc2, hc3, map_mul, map_pow]
          change algebraMap F (T2FuncField F) c * (t2Proj2 F (affYK F)) ^ n -
            algebraMap F (T2FuncField F) c * (algebraMap F (T2FuncField F) b) ^ n = _
          ring
        rw [hprod]
        have hpow : ∀ k : ℕ,
            (t2Proj2 F (affYK F)) ^ k - (algebraMap F (T2FuncField F) b) ^ k = 0 ∨
            ∃ h : (t2Proj2 F (affYK F)) ^ k - (algebraMap F (T2FuncField F) b) ^ k ≠ 0,
              0 < V.val (Units.mk0 _ h) := by
          intro k
          induction k with
          | zero => left; simp
          | succ m ihm =>
            have hstep : (t2Proj2 F (affYK F)) ^ (m + 1) - (algebraMap F (T2FuncField F) b) ^ (m + 1) =
                (t2Proj2 F (affYK F)) ^ m * (t2Proj2 F (affYK F) - algebraMap F (T2FuncField F) b) +
                algebraMap F (T2FuncField F) b * ((t2Proj2 F (affYK F)) ^ m - (algebraMap F (T2FuncField F) b) ^ m) := by
              ring
            rw [hstep]
            have hYpow_nn : (t2Proj2 F (affYK F)) ^ m = 0 ∨
                ∃ h : (t2Proj2 F (affYK F)) ^ m ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
              right
              have hne : (t2Proj2 F (affYK F)) ^ m ≠ 0 :=
                pow_ne_zero m (t2Proj2U F (Units.mk0 (affYK F) (affYK_ne_zero F))).ne_zero
              refine ⟨hne, ?_⟩
              have hu : Units.mk0 ((t2Proj2 F (affYK F)) ^ m) hne =
                  (t2Proj2U F (Units.mk0 (affYK F) (affYK_ne_zero F))) ^ m := by ext; rfl
              rw [hu, V.val_pow]; exact mul_nonneg (Nat.cast_nonneg _) hY_nn
            have hb_nn : algebraMap F (T2FuncField F) b = 0 ∨
                ∃ h : algebraMap F (T2FuncField F) b ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
              by_cases hb0 : algebraMap F (T2FuncField F) b = 0
              · exact Or.inl hb0
              · exact Or.inr ⟨hb0, by rw [V.trivial_base b hb0]⟩
            exact hM_add _ _ (hM_mul_nn _ _ hYpow_nn hb_mem) (hM_mul_nn _ _ hb_nn ihm)
        have hc_nn : algebraMap F (T2FuncField F) c = 0 ∨
            ∃ h : algebraMap F (T2FuncField F) c ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
          by_cases hc0 : algebraMap F (T2FuncField F) c = 0
          · exact Or.inl hc0
          · exact Or.inr ⟨hc0, by rw [V.trivial_base c hc0]⟩
        exact hM_mul_nn _ _ hc_nn (hpow n)
    intro r
    induction r using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on' with
      | add q1 q2 ih1 ih2 =>
        have hsum : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.mk (qfPolyY F) (q1 + q2))) -
            algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) (q1 + q2))) =
            (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.mk (qfPolyY F) q1)) -
              algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) q1))) +
            (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.mk (qfPolyY F) q2)) -
              algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) q2))) := by
          simp only [map_add]; ring
        rw [hsum]; exact hM_add _ _ ih1 ih2
      | monomial n p =>
        have hmk : AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n p) =
            AdjoinRoot.of (qfPolyY F) p * (affX F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        have hprod : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n p))) -
            algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n p))) =
            t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) *
              ((t2Proj2 F (affXK F)) ^ n - (algebraMap F (T2FuncField F) a) ^ n) +
            (algebraMap F (T2FuncField F) a) ^ n *
              (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) -
                algebraMap F (T2FuncField F) (evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) p))) := by
          rw [hmk, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, evAffPt_affX, map_mul, map_pow]
          change t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) *
            (t2Proj2 F (affXK F)) ^ n - _ = _
          ring
        rw [hprod]
        have hp_nn : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) = 0 ∨
            ∃ h : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) ≠ 0,
              0 ≤ V.val (Units.mk0 _ h) := by
          by_cases h0 : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, hge0_sub _ _ (hM_poly p) h0⟩
        have hpowX : ∀ k : ℕ,
            (t2Proj2 F (affXK F)) ^ k - (algebraMap F (T2FuncField F) a) ^ k = 0 ∨
            ∃ h : (t2Proj2 F (affXK F)) ^ k - (algebraMap F (T2FuncField F) a) ^ k ≠ 0,
              0 < V.val (Units.mk0 _ h) := by
          intro k
          induction k with
          | zero => left; simp
          | succ m ihm =>
            have hstep : (t2Proj2 F (affXK F)) ^ (m + 1) - (algebraMap F (T2FuncField F) a) ^ (m + 1) =
                (t2Proj2 F (affXK F)) ^ m * (t2Proj2 F (affXK F) - algebraMap F (T2FuncField F) a) +
                algebraMap F (T2FuncField F) a * ((t2Proj2 F (affXK F)) ^ m - (algebraMap F (T2FuncField F) a) ^ m) := by
              ring
            rw [hstep]
            have hXpow_nn : (t2Proj2 F (affXK F)) ^ m = 0 ∨
                ∃ h : (t2Proj2 F (affXK F)) ^ m ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
              right
              have hne : (t2Proj2 F (affXK F)) ^ m ≠ 0 :=
                pow_ne_zero m (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))).ne_zero
              refine ⟨hne, ?_⟩
              have hu : Units.mk0 ((t2Proj2 F (affXK F)) ^ m) hne =
                  (t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F))) ^ m := by ext; rfl
              rw [hu, V.val_pow]; exact mul_nonneg (Nat.cast_nonneg _) hX_nn
            have ha_nn : algebraMap F (T2FuncField F) a = 0 ∨
                ∃ h : algebraMap F (T2FuncField F) a ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
              by_cases ha0 : algebraMap F (T2FuncField F) a = 0
              · exact Or.inl ha0
              · exact Or.inr ⟨ha0, by rw [V.trivial_base a ha0]⟩
            exact hM_add _ _ (hM_mul_nn _ _ hXpow_nn ha_mem) (hM_mul_nn _ _ ha_nn ihm)
        have han_nn : (algebraMap F (T2FuncField F) a) ^ n = 0 ∨
            ∃ h : (algebraMap F (T2FuncField F) a) ^ n ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := by
          rw [← map_pow]
          by_cases h0 : algebraMap F (T2FuncField F) (a ^ n) = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, by rw [V.trivial_base (a ^ n) h0]⟩
        exact hM_add _ _ (hM_mul_nn _ _ hp_nn (hpowX n)) (hM_mul_nn _ _ han_nn (hM_poly p))
  refine t2Proj2Place_eq_fin_of_ideal v W (affPtSpectrum a b hQ) hX_nn hY_nn fun r hr hr0 => ?_
  have hev0 : evAffPt a b hQ r = 0 := hr
  have hm := hmem_M r
  rw [hev0, map_zero, sub_zero] at hm
  have hrK : algebraMap (QfAffRing F) (QfFuncField F) r ≠ 0 :=
    fun h0 => hr0 (affToFuncField_injective F (by rwa [map_zero]))
  have hrt : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) r) ≠ 0 :=
    (t2Proj2U F (Units.mk0 _ hrK)).ne_zero
  rcases hm with h0 | ⟨_, hp⟩
  · exact absurd h0 hrt
  · exact hp

/-! ## Section 2: Local Homogeneous Coordinates at Any Point `P = mkPt x0 y0 z0` -/

/-- At ANY point `P = mkPt x0 y0 z0` on `Q_f(F)`, there exist `xR, yR, zR ∈ placeValRing (ptPlace P)`
and a nonzero scalar `t ∈ F` and a unit `s ∈ (QfFuncField F)ˣ` such that
`(xR, yR, zR) = (affXK / s, affYK / s, 1 / s)` and `(xR - t*x0, yR - t*y0, zR - t*z0)` all lie in
`maximalIdeal (placeValRing (ptPlace P))`! -/
theorem exists_local_coords_ptPlace {F : Type*} [Field F] [CharZero F]
    {x0 y0 z0 : F} (hne : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0) (hQ : qfPoly x0 y0 z0 = 0) :
    let v := ptPlace (mkPt x0 y0 z0 hne hQ)
    ∃ (t : F) (_ht : t ≠ 0) (s : (QfFuncField F)ˣ) (xR yR zR : placeValRing v),
      xR.val = affXK F / s.val ∧ yR.val = affYK F / s.val ∧ zR.val = 1 / s.val ∧
      xR - algebraMap F (placeValRing v) (t * x0) ∈ IsLocalRing.maximalIdeal (placeValRing v) ∧
      yR - algebraMap F (placeValRing v) (t * y0) ∈ IsLocalRing.maximalIdeal (placeValRing v) ∧
      zR - algebraMap F (placeValRing v) (t * z0) ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
  intro v
  by_cases hz : z0 = 0
  · subst hz
    have hxy : x0 ≠ 0 ∨ y0 ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl h
    rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩
    · -- P0: (x0, y0, 0) = t • (1, 0, 0), s = affXK
      have hpt : mkPt x0 y0 0 hne hQ = P0_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hv : v = Place.inf .P0 := by dsimp [v]; rw [hpt, ptPlace_P0]
      let s := Units.mk0 (affXK F) (affXK_ne_zero F)
      have hx_mem : affXK F / s.val ∈ placeValRing v := by
        rw [show affXK F / s.val = 1 from div_self (affXK_ne_zero F)]; exact (placeValRing v).one_mem
      have hy_ord : ordAt v (Units.mk0 (affYK F) (affYK_ne_zero F) / s) = 1 := by
        rw [hv, ordAt_div, ordAt_inf_affYK, ordAt_inf_affXK_P0]; norm_num
      have hy_mem : affYK F / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (div_ne_zero (affYK_ne_zero F) (affXK_ne_zero F))).mpr (by
          have hu : Units.mk0 (affYK F / s.val) (div_ne_zero (affYK_ne_zero F) (affXK_ne_zero F)) =
              Units.mk0 (affYK F) (affYK_ne_zero F) / s := by ext; simp [s]
          change 0 ≤ ordAt v (Units.mk0 (affYK F / s.val) _)
          rw [hu, hy_ord]; omega)
      have hz_ord : ordAt v s⁻¹ = 2 := by
        rw [hv, ordAt_inv, ordAt_inf_affXK_P0]; norm_num
      have hz_mem : 1 / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (one_div_ne_zero (affXK_ne_zero F))).mpr (by
          have hu : Units.mk0 (1 / s.val) (one_div_ne_zero (affXK_ne_zero F)) = s⁻¹ := by
            ext; simp [s, one_div]
          change 0 ≤ ordAt v (Units.mk0 (1 / s.val) _)
          rw [hu, hz_ord]; omega)
      refine ⟨t⁻¹, inv_ne_zero ht, s, ⟨_, hx_mem⟩, ⟨_, hy_mem⟩, ⟨_, hz_mem⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [mem_maximalIdeal_placeValRing_iff]; left
        change affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0) = 0
        rw [hx, mul_one, inv_mul_cancel₀ ht, map_one, show affXK F / s.val = 1 from div_self (affXK_ne_zero F), sub_self]
      · rw [mem_maximalIdeal_placeValRing_iff]; right
        have h0 : t⁻¹ * y0 = 0 := by rw [hy, mul_zero, mul_zero]
        have hne_y : affYK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * y0) ≠ 0 := by
          rw [h0, map_zero, sub_zero]; exact div_ne_zero (affYK_ne_zero F) (affXK_ne_zero F)
        refine ⟨hne_y, ?_⟩
        have hu : Units.mk0 (affYK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * y0)) hne_y =
            Units.mk0 (affYK F) (affYK_ne_zero F) / s := by ext; simp [h0, s]
        change 0 < ordAt v (Units.mk0 (affYK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * y0)) hne_y)
        rw [hu, hy_ord]; omega
      · rw [mem_maximalIdeal_placeValRing_iff]; right
        have hne_z : 1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0) ≠ 0 := by
          rw [mul_zero, map_zero, sub_zero]; exact one_div_ne_zero (affXK_ne_zero F)
        refine ⟨hne_z, ?_⟩
        have hu : Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z = s⁻¹ := by
          ext; simp [s, one_div]
        change 0 < ordAt v (Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z)
        rw [hu, hz_ord]; omega
    · -- P1: (x0, y0, 0) = t • (0, 1, 0), s = affYK
      have hpt : mkPt x0 y0 0 hne hQ = P1_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hv : v = Place.inf .P1 := by dsimp [v]; rw [hpt, ptPlace_P1]
      let s := Units.mk0 (affYK F) (affYK_ne_zero F)
      have hx_ord : ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F) / s) = 2 := by
        rw [hv, ordAt_div, ordAt_inf_affXK_P1, ordAt_inf_affYK]; norm_num
      have hx_mem : affXK F / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F))).mpr (by
          have hu : Units.mk0 (affXK F / s.val) (div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F)) =
              Units.mk0 (affXK F) (affXK_ne_zero F) / s := by ext; simp [s]
          change 0 ≤ ordAt v (Units.mk0 (affXK F / s.val) _)
          rw [hu, hx_ord]; omega)
      have hy_mem : affYK F / s.val ∈ placeValRing v := by
        rw [show affYK F / s.val = 1 from div_self (affYK_ne_zero F)]; exact (placeValRing v).one_mem
      have hz_ord : ordAt v s⁻¹ = 1 := by
        rw [hv, ordAt_inv, ordAt_inf_affYK]; norm_num
      have hz_mem : 1 / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (one_div_ne_zero (affYK_ne_zero F))).mpr (by
          have hu : Units.mk0 (1 / s.val) (one_div_ne_zero (affYK_ne_zero F)) = s⁻¹ := by
            ext; simp [s, one_div]
          change 0 ≤ ordAt v (Units.mk0 (1 / s.val) _)
          rw [hu, hz_ord]; omega)
      refine ⟨t⁻¹, inv_ne_zero ht, s, ⟨_, hx_mem⟩, ⟨_, hy_mem⟩, ⟨_, hz_mem⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [mem_maximalIdeal_placeValRing_iff]; right
        have h0 : t⁻¹ * x0 = 0 := by rw [hx, mul_zero, mul_zero]
        have hne_x : affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0) ≠ 0 := by
          rw [h0, map_zero, sub_zero]; exact div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F)
        refine ⟨hne_x, ?_⟩
        have hu : Units.mk0 (affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0)) hne_x =
            Units.mk0 (affXK F) (affXK_ne_zero F) / s := by ext; simp [h0, s]
        change 0 < ordAt v (Units.mk0 (affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0)) hne_x)
        rw [hu, hx_ord]; omega
      · rw [mem_maximalIdeal_placeValRing_iff]; left
        change affYK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * y0) = 0
        rw [hy, mul_one, inv_mul_cancel₀ ht, map_one, show affYK F / s.val = 1 from div_self (affYK_ne_zero F), sub_self]
      · rw [mem_maximalIdeal_placeValRing_iff]; right
        have hne_z : 1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0) ≠ 0 := by
          rw [mul_zero, map_zero, sub_zero]; exact one_div_ne_zero (affYK_ne_zero F)
        refine ⟨hne_z, ?_⟩
        have hu : Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z = s⁻¹ := by
          ext; simp [s, one_div]
        change 0 < ordAt v (Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z)
        rw [hu, hz_ord]; omega
    · -- P2: (x0, y0, 0) = t • (1, 1, 0), s = affYK (since affXK/affYK = 1 + w2Z at P2!)
      have hpt : mkPt x0 y0 0 hne hQ = P2_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hv : v = Place.inf .P2 := by dsimp [v]; rw [hpt, ptPlace_P2]
      let s := Units.mk0 (affYK F) (affYK_ne_zero F)
      have hx_diff_ord : ∀ h : affXK F / s.val - 1 ≠ 0, 0 < ordAt v (Units.mk0 _ h) := fun h => by
        rw [hv]
        change 0 < (infEmb F .P2 (affXK F / affYK F - 1)).order
        have hemb : infEmb F .P2 (affXK F / affYK F - 1) = psIntToLaurent F w2Z := by
          rw [map_sub, map_div₀, map_one,
            show affXK F = algebraMap (QfAffRing F) (QfFuncField F) (affX F) from rfl,
            show affYK F = algebraMap (QfAffRing F) (QfFuncField F) (affY F) from rfl,
            infEmb_affX, infEmb_affY, infAlpha]
          have ht_ne : laurentTInv F ≠ 0 := by
            intro h0; exact (one_ne_zero : (1 : F) ≠ 0) (by
              simpa [laurentTInv] using congrArg (fun u : LaurentSeries F => u.coeff (-1)) h0)
          rw [mul_div_cancel_left₀ _ ht_ne, add_sub_cancel_left]
        rw [hemb]
        have hord1 : (psIntToLaurent F w2Z).order = 1 := by
          refine laurent_order_eq ?_ ?_
          · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, psIntToLaurent_coeff_ofNat, w2Z_coeff_one]
            simp
          · intro j hj
            by_cases hj0 : j < 0
            · exact psIntToLaurent_coeff_neg F w2Z hj0
            · have hj_eq : j = ((0 : ℕ) : ℤ) := by omega
              rw [hj_eq, psIntToLaurent_coeff_ofNat, w2Z_coeff_zero]; simp
        rw [hord1]; omega
      have hx_ord : ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F) / s) = 0 := by
        rw [hv, ordAt_div, ordAt_inf_affXK_P2, ordAt_inf_affYK]; norm_num
      have hx_mem : affXK F / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F))).mpr (by
          have hu : Units.mk0 (affXK F / s.val) (div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F)) =
              Units.mk0 (affXK F) (affXK_ne_zero F) / s := by ext; simp [s]
          change 0 ≤ ordAt v (Units.mk0 (affXK F / s.val) _)
          rw [hu, hx_ord])
      have hy_mem : affYK F / s.val ∈ placeValRing v := by
        rw [show affYK F / s.val = 1 from div_self (affYK_ne_zero F)]; exact (placeValRing v).one_mem
      have hz_ord : ordAt v s⁻¹ = 1 := by
        rw [hv, ordAt_inv, ordAt_inf_affYK]; norm_num
      have hz_mem : 1 / s.val ∈ placeValRing v :=
        (mem_placeValRing_iff v (one_div_ne_zero (affYK_ne_zero F))).mpr (by
          have hu : Units.mk0 (1 / s.val) (one_div_ne_zero (affYK_ne_zero F)) = s⁻¹ := by
            ext; simp [s, one_div]
          change 0 ≤ ordAt v (Units.mk0 (1 / s.val) _)
          rw [hu, hz_ord]; omega)
      refine ⟨t⁻¹, inv_ne_zero ht, s, ⟨_, hx_mem⟩, ⟨_, hy_mem⟩, ⟨_, hz_mem⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [mem_maximalIdeal_placeValRing_iff]
        have htx : t⁻¹ * x0 = 1 := by rw [hx, mul_one, inv_mul_cancel₀ ht]
        by_cases h0 : affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0) = 0
        · exact Or.inl h0
        · right; refine ⟨h0, ?_⟩
          have h1 : affXK F / s.val - 1 ≠ 0 := by simpa [htx] using h0
          have hu : Units.mk0 (affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0)) h0 =
              Units.mk0 (affXK F / s.val - 1) h1 := by ext; simp [htx]
          change 0 < ordAt v (Units.mk0 (affXK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * x0)) h0)
          rw [hu]; exact hx_diff_ord h1
      · rw [mem_maximalIdeal_placeValRing_iff]; left
        change affYK F / s.val - algebraMap F (QfFuncField F) (t⁻¹ * y0) = 0
        rw [hy, mul_one, inv_mul_cancel₀ ht, map_one, show affYK F / s.val = 1 from div_self (affYK_ne_zero F), sub_self]
      · rw [mem_maximalIdeal_placeValRing_iff]; right
        have hne_z : 1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0) ≠ 0 := by
          rw [mul_zero, map_zero, sub_zero]; exact one_div_ne_zero (affYK_ne_zero F)
        refine ⟨hne_z, ?_⟩
        have hu : Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z = s⁻¹ := by
          ext; simp [s, one_div]
        change 0 < ordAt v (Units.mk0 (1 / s.val - algebraMap F (QfFuncField F) (t⁻¹ * 0)) hne_z)
        rw [hu, hz_ord]; omega
  · -- Finite point `z0 ≠ 0`: `t = z0⁻¹`, `s = 1`, `(xR, yR, zR) = (affXK, affYK, 1)`!
    let a := z0⁻¹ * x0
    let b := z0⁻¹ * y0
    have hQ1 : qfPoly a b 1 = 0 := by
      have h1 : z0⁻¹ * z0 = 1 := inv_mul_cancel₀ hz
      rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hpt : mkPt x0 y0 z0 hne hQ = mkAffPt a b hQ1 :=
      mkPt_eq_iff.mpr ⟨z0, hz, (mul_inv_cancel_left₀ hz x0).symm, (mul_inv_cancel_left₀ hz y0).symm, by ring⟩
    let w := affPtSpectrum a b hQ1
    have hv : v = Place.fin w := by dsimp [v]; rw [hpt, ptPlace_mkAffPt]
    have haff_mem : ∀ r : QfAffRing F, algebraMap (QfAffRing F) (QfFuncField F) r ∈ placeValRing v := fun r => by
      by_cases hr : algebraMap (QfAffRing F) (QfFuncField F) r = 0
      · rw [hr]; exact (placeValRing v).zero_mem
      · have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
        rw [mem_placeValRing_iff v hr, hv, ordAt_fin_algebraMap w hr0]
        exact Nat.cast_nonneg _
    have haff_max : ∀ r : QfAffRing F, evAffPt a b hQ1 r = 0 →
        (⟨algebraMap (QfAffRing F) (QfFuncField F) r, haff_mem r⟩ : placeValRing v) ∈
          IsLocalRing.maximalIdeal (placeValRing v) := fun r hev => by
      rw [mem_maximalIdeal_placeValRing_iff]
      by_cases hr : algebraMap (QfAffRing F) (QfFuncField F) r = 0
      · exact Or.inl hr
      · right; refine ⟨hr, ?_⟩
        have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
        change 0 < ordAt v (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r) hr)
        rw [hv, ordAt_fin_algebraMap w hr0]
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hr0)
        have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hev
        omega
    refine ⟨z0⁻¹, inv_ne_zero hz, 1, ⟨affXK F, haff_mem (affX F)⟩, ⟨affYK F, haff_mem (affY F)⟩,
      1, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · have h1 := haff_max (affX F - algebraMap F (QfAffRing F) a) (by simp [evAffPt_affX])
      convert h1 using 1
      apply Subtype.ext
      change affXK F - algebraMap F (QfFuncField F) a =
        algebraMap (QfAffRing F) (QfFuncField F) (affX F - algebraMap F (QfAffRing F) a)
      rw [map_sub, ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]; rfl
    · have h1 := haff_max (affY F - algebraMap F (QfAffRing F) b) (by simp [evAffPt_affY])
      convert h1 using 1
      apply Subtype.ext
      change affYK F - algebraMap F (QfFuncField F) b =
        algebraMap (QfAffRing F) (QfFuncField F) (affY F - algebraMap F (QfAffRing F) b)
      rw [map_sub, ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]; rfl
    · rw [mem_maximalIdeal_placeValRing_iff]; left
      change (1 : QfFuncField F) - algebraMap F (QfFuncField F) (z0⁻¹ * z0) = 0
      rw [inv_mul_cancel₀ hz, map_one, sub_self]

/-- Any polynomial expression `P : R → R → R → R` commutes with `Ideal.Quotient.mk` and `algebraMap`. -/
theorem sub_mem_of_poly_eval {F : Type*} [Field F] [CharZero F] (v : Place F)
    {xR yR zR : placeValRing v} {x1 y1 z1 : F}
    (hx : xR - algebraMap F (placeValRing v) x1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hy : yR - algebraMap F (placeValRing v) y1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hz : zR - algebraMap F (placeValRing v) z1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (P : ∀ {R : Type _} [CommRing R], R → R → R → R)
    (hP : ∀ {R S : Type _} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R),
      f (P a b c) = P (f a) (f b) (f c)) :
    P xR yR zR - algebraMap F (placeValRing v) (P x1 y1 z1) ∈
      IsLocalRing.maximalIdeal (placeValRing v) := by
  let mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal (placeValRing v))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hP mk, hP (algebraMap F (placeValRing v)), hP mk]
  have hmx : mk xR = mk (algebraMap F (placeValRing v) x1) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hmy : mk yR = mk (algebraMap F (placeValRing v) y1) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  have hmz : mk zR = mk (algebraMap F (placeValRing v) z1) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hz)
  rw [hmx, hmy, hmz]; exact sub_self _

/-- If `r ∈ placeValRing v` satisfies `r - c ∈ m_v` with `c ∈ Fˣ`, then `r` is a unit
in `placeValRing v` and `r⁻¹ - c⁻¹ ∈ m_v`. -/
theorem isUnit_of_sub_mem_max {F : Type*} [Field F] [CharZero F] (v : Place F)
    {r : placeValRing v} {c : F} (hc : c ≠ 0)
    (hsub : r - algebraMap F (placeValRing v) c ∈ IsLocalRing.maximalIdeal (placeValRing v)) :
    IsUnit r ∧ ∃ rinv : placeValRing v, r * rinv = 1 ∧
      rinv - algebraMap F (placeValRing v) c⁻¹ ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
  have hr_nmem : r ∉ IsLocalRing.maximalIdeal (placeValRing v) := by
    intro hmem
    have hc_mem : algebraMap F (placeValRing v) c ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
      have : algebraMap F (placeValRing v) c = r - (r - algebraMap F (placeValRing v) c) := by ring
      rw [this]; exact Ideal.sub_mem _ hmem hsub
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hc_mem
      ((isUnit_iff_ne_zero.mpr hc).map (algebraMap F (placeValRing v))))
  have hu : IsUnit r := (IsLocalRing.notMem_maximalIdeal.mp hr_nmem)
  rcases hu.exists_right_inv with ⟨rinv, hmul⟩
  refine ⟨hu, rinv, hmul, ?_⟩
  have h1 : rinv - algebraMap F (placeValRing v) c⁻¹ =
      -(rinv * algebraMap F (placeValRing v) c⁻¹) * (r - algebraMap F (placeValRing v) c) := by
    have hc1 : algebraMap F (placeValRing v) c⁻¹ * algebraMap F (placeValRing v) c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    calc rinv - algebraMap F (placeValRing v) c⁻¹
        = rinv * 1 - 1 * algebraMap F (placeValRing v) c⁻¹ := by ring
      _ = rinv * (algebraMap F (placeValRing v) c⁻¹ * algebraMap F (placeValRing v) c) -
            (r * rinv) * algebraMap F (placeValRing v) c⁻¹ := by rw [hc1, hmul]
      _ = -(rinv * algebraMap F (placeValRing v) c⁻¹) * (r - algebraMap F (placeValRing v) c) := by ring
  rw [h1]; exact Ideal.mul_mem_left _ _ hsub

/-- Zero-`whnf` ratio helper for degree-3 homogeneous polynomials in `placeValRing v`. -/
theorem ratio_val_deg3 {F : Type*} [Field F] [CharZero F] (v : Place F)
    {s : (QfFuncField F)ˣ} {D P Dinv : placeValRing v} {D0 P0 : QfFuncField F}
    (hD : D.val = D0 / s.val ^ 3) (hP : P.val = P0 / s.val ^ 3) (hDmul : D * Dinv = 1) :
    (P * Dinv).val = P0 / D0 := by
  have hdm : D.val * Dinv.val = 1 := congrArg Subtype.val hDmul
  have hinv_eq : Dinv.val = D.val⁻¹ := eq_inv_of_mul_eq_one_right hdm
  change P.val * Dinv.val = P0 / D0
  rw [hinv_eq, hP, hD, ← div_eq_mul_inv, div_div_div_cancel_right₀ (pow_ne_zero 3 s.ne_zero)]

/-! ## Section 3: Exact Triple Fibers `T₂(P₀) = 3 P₀` and `T₂(P₆) = 3 P₂` -/

/-- If `e₁, e₂, e₃ ∈ m_v` (as ratios `t2E_i / t2Den`), then `ord_W(t2ZRoot) > 0` for every `W | v`. -/
private lemma t2OrdAt_t2ZRoot_pos_of_coeffs_max {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (q1 q2 q3 : placeValRing v)
    (hq1 : q1.val = t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (hq2 : q2.val = t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (hq3 : q3.val = t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)
    (hm1 : q1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hm2 : q2 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hm3 : q3 ∈ IsLocalRing.maximalIdeal (placeValRing v)) :
    0 < (t2PrimeDiscVal v W).val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) := by
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  have hval_max : ∀ r ∈ IsLocalRing.maximalIdeal (placeValRing v),
      r.val = 0 ∨ ∃ hr : r.val ≠ 0, 0 < V.val (t2Proj1U F (Units.mk0 r.val hr)) := fun r hr => by
    rcases (mem_maximalIdeal_placeValRing_iff v r).mp hr with h0 | ⟨hr0, hp⟩
    · exact Or.inl h0
    · right; refine ⟨hr0, ?_⟩
      change 0 < t2OrdAt v W (t2Proj1U F (Units.mk0 r.val hr0))
      rw [t2OrdAt_t2Proj1]; exact mul_pos (Nat.cast_pos.mpr (t2RamIdx_pos v W)) hp
  by_contra hle; push Not at hle
  set rz := V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))
  have hz_eq : t2ZRoot F ^ 3 =
      t2Proj1 F q1.val * t2ZRoot F ^ 2 - t2Proj1 F q2.val * t2ZRoot F + t2Proj1 F q3.val := by
    rw [hq1, hq2, hq3]
    have hcub := t2Cubic_t2ZRoot F; unfold t2Cubic at hcub
    have hd : t2Proj1 F (t2Den (affXK F) (affYK F) 1) ≠ 0 :=
      fun h0 => t2DenK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
    apply mul_left_cancel₀ hd
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ (t2DenK_ne_zero F), mul_div_cancel₀ _ (t2DenK_ne_zero F),
      mul_div_cancel₀ _ (t2DenK_ne_zero F)]
    rw [show t2Proj1 F (t2Den (affXK F) (affYK F) 1) = t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2Den_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E1z (affXK F) (affYK F) 1) = t2E1z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E1z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E2z (affXK F) (affYK F) 1) = t2E2z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E2z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2E3z (affXK F) (affYK F) 1) = t2E3z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2E3z_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1]
    linear_combination hcub
  have hterm_gt : ∀ (r : placeValRing v) (hr : r ∈ IsLocalRing.maximalIdeal (placeValRing v)) (k : ℕ) (hk : k ≤ 2),
      ∀ hne : t2Proj1 F r.val * t2ZRoot F ^ k ≠ 0,
        3 * rz < V.val (Units.mk0 _ hne) := fun r hr k hk hne => by
    have hr0 : r.val ≠ 0 := fun h0 => hne (by rw [h0, map_zero, zero_mul])
    rcases hval_max r hr with h0 | ⟨_, hp⟩
    · exact absurd h0 hr0
    · have hu : Units.mk0 (t2Proj1 F r.val * t2ZRoot F ^ k) hne =
          t2Proj1U F (Units.mk0 r.val hr0) * (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) ^ k := by ext; rfl
      rw [hu, V.val_mul, V.val_pow]
      have hr_le : (3 : ℤ) * rz ≤ (k : ℤ) * rz := by nlinarith
      have : V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) = rz := rfl
      linarith
  have h3_ne : t2ZRoot F ^ 3 ≠ 0 := pow_ne_zero 3 (t2ZRoot_ne_zero F)
  have h3_val : V.val (Units.mk0 (t2ZRoot F ^ 3) h3_ne) = 3 * rz := by
    have hu : Units.mk0 (t2ZRoot F ^ 3) h3_ne = (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) ^ 3 := by ext; rfl
    rw [hu, V.val_pow]; rfl
  let f : Fin 3 → T2FuncField F := fun i => match i with
    | 0 => t2Proj1 F q1.val * t2ZRoot F ^ 2
    | 1 => -(t2Proj1 F q2.val * t2ZRoot F)
    | 2 => t2Proj1 F q3.val
  have hsum_eq : ∑ i : Fin 3, f i = t2ZRoot F ^ 3 := by
    rw [Fin.sum_univ_three, hz_eq]
    change t2Proj1 F q1.val * t2ZRoot F ^ 2 + -(t2Proj1 F q2.val * t2ZRoot F) + t2Proj1 F q3.val = _
    ring
  have hsum_ge := V.val_sum_ge Finset.univ f (3 * rz + 1) (fun i _ hi => by
    fin_cases i
    · dsimp [f] at hi ⊢; have := hterm_gt q1 hm1 2 le_rfl hi; omega
    · have h' : t2Proj1 F q2.val * t2ZRoot F ^ 1 ≠ 0 := by simpa [f] using hi
      have hu : Units.mk0 (f 1) hi = -(Units.mk0 _ h') := by ext; simp [f]
      change 3 * rz + 1 ≤ V.val (Units.mk0 (f 1) hi)
      rw [hu, V.val_neg]; have := hterm_gt q2 hm2 1 (by omega) h'; omega
    · have h' : t2Proj1 F q3.val * t2ZRoot F ^ 0 ≠ 0 := by simpa [f] using hi
      have hu : Units.mk0 (f 2) hi = Units.mk0 _ h' := by ext; simp [f]
      change 3 * rz + 1 ≤ V.val (Units.mk0 (f 2) hi)
      rw [hu]; have := hterm_gt q3 hm3 0 (by omega) h'; omega) (by rw [hsum_eq]; exact h3_ne)
  have hu_eq : Units.mk0 (∑ i : Fin 3, f i) (by rw [hsum_eq]; exact h3_ne) = Units.mk0 (t2ZRoot F ^ 3) h3_ne :=
    Units.ext hsum_eq
  rw [hu_eq, h3_val] at hsum_ge; omega

/-- Opaque helper for `T2Place_P0`: given a vanishing quadratic relation in `(y', z')` with
unit `y'^2` coefficient, `ord_W(z') > 0`, and `1, y'` coefficients in `m_v`, deduce `ord_W(y') > 0`. -/
private lemma t2OrdAt_t2YRoot_pos_of_conic {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (c_y2 c_z2 c_1 c_yz c_y c_z : placeValRing v)
    (hc_y2_unit : IsUnit c_y2)
    (hc_1_mem : c_1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hc_y_mem : c_y ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hz_pos : 0 < (t2PrimeDiscVal v W).val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)))
    (hrel : t2Proj1 F c_y2.val * t2YRoot F ^ 2 +
      (t2Proj1 F c_z2.val * t2ZRoot F ^ 2 + t2Proj1 F c_1.val +
       t2Proj1 F c_yz.val * (t2YRoot F * t2ZRoot F) +
       t2Proj1 F c_y.val * t2YRoot F + t2Proj1 F c_z.val * t2ZRoot F) = 0) :
    t2YRoot F = 0 ∨ ∃ hy : t2YRoot F ≠ 0,
      0 < (t2PrimeDiscVal v W).val (Units.mk0 (t2YRoot F) hy) := by
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  change 0 < V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) at hz_pos
  have hval_max : ∀ r ∈ IsLocalRing.maximalIdeal (placeValRing v),
      r.val = 0 ∨ ∃ hr : r.val ≠ 0, 0 < V.val (t2Proj1U F (Units.mk0 r.val hr)) := fun r hr => by
    rcases (mem_maximalIdeal_placeValRing_iff v r).mp hr with h0 | ⟨hr0, hp⟩
    · exact Or.inl h0
    · right; refine ⟨hr0, ?_⟩
      change 0 < t2OrdAt v W (t2Proj1U F (Units.mk0 r.val hr0))
      rw [t2OrdAt_t2Proj1]; exact mul_pos (Nat.cast_pos.mpr (t2RamIdx_pos v W)) hp
  have hval_r_ge0 : ∀ r : placeValRing v, ∀ hr : r.val ≠ 0,
      0 ≤ V.val (t2Proj1U F (Units.mk0 r.val hr)) := fun r hr => by
    change 0 ≤ t2OrdAt v W (t2Proj1U F (Units.mk0 r.val hr))
    rw [t2OrdAt_t2Proj1]
    exact mul_nonneg (Nat.cast_nonneg _) ((mem_placeValRing_iff v hr).mp r.2)
  by_cases hy0 : t2YRoot F = 0
  · exact Or.inl hy0
  · right; refine ⟨hy0, ?_⟩
    by_contra hle; push Not at hle
    set ry := V.val (Units.mk0 (t2YRoot F) hy0)
    have hc_y2_val0 : ∀ hne : t2Proj1 F c_y2.val ≠ 0, V.val (Units.mk0 _ hne) = 0 := fun hne => by
      have hc0 : c_y2.val ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
      have hord0 : ordAt v (Units.mk0 c_y2.val hc0) = 0 := by
        have hnn := (mem_placeValRing_iff v hc0).mp c_y2.2
        have hnotpos : ¬ (0 < ordAt v (Units.mk0 c_y2.val hc0)) := fun hp =>
          IsLocalRing.notMem_maximalIdeal.mpr hc_y2_unit
            ((mem_maximalIdeal_placeValRing_iff v c_y2).mpr (Or.inr ⟨hc0, hp⟩))
        omega
      have hu : Units.mk0 (t2Proj1 F c_y2.val) hne = t2Proj1U F (Units.mk0 c_y2.val hc0) := by ext; rfl
      rw [hu]; change t2OrdAt v W (t2Proj1U F (Units.mk0 c_y2.val hc0)) = 0
      rw [t2OrdAt_t2Proj1, hord0, mul_zero]
    have hlead_ne : t2Proj1 F c_y2.val * t2YRoot F ^ 2 ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 2 hy0)
      intro h0
      have hc0 : c_y2 = 0 := Subtype.ext ((t2Proj1 F).injective (by
        change t2Proj1 F c_y2.val = t2Proj1 F 0; rw [h0, map_zero]))
      exact hc_y2_unit.ne_zero hc0
    have hlead_val : V.val (Units.mk0 _ hlead_ne) = 2 * ry := by
      have h1 : t2Proj1 F c_y2.val ≠ 0 := fun h0 => hlead_ne (by rw [h0, zero_mul])
      have hu : Units.mk0 (t2Proj1 F c_y2.val * t2YRoot F ^ 2) hlead_ne =
          Units.mk0 _ h1 * (Units.mk0 (t2YRoot F) hy0) ^ 2 := by ext; rfl
      rw [hu, V.val_mul, hc_y2_val0 h1, zero_add, V.val_pow]; rfl
    let g5 : Fin 5 → T2FuncField F := fun i => match i with
      | 0 => t2Proj1 F c_z2.val * t2ZRoot F ^ 2
      | 1 => t2Proj1 F c_1.val
      | 2 => t2Proj1 F c_yz.val * (t2YRoot F * t2ZRoot F)
      | 3 => t2Proj1 F c_y.val * t2YRoot F
      | 4 => t2Proj1 F c_z.val * t2ZRoot F
    have hsum_conic : t2Proj1 F c_y2.val * t2YRoot F ^ 2 + ∑ i : Fin 5, g5 i = 0 := by
      rw [Fin.sum_univ_five]; exact hrel
    have htail_ge : ∀ h : ∑ i : Fin 5, g5 i ≠ 0, 2 * ry + 1 ≤ V.val (Units.mk0 _ h) := fun h => by
      refine V.val_sum_ge Finset.univ g5 (2 * ry + 1) (fun i _ hi => ?_) h
      fin_cases i
      · dsimp [g5] at hi ⊢
        have hc0 : c_z2.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul])
        have hu : Units.mk0 _ hi = t2Proj1U F (Units.mk0 c_z2.val hc0) * (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) ^ 2 := by ext; rfl
        rw [hu, V.val_mul, V.val_pow]; have := hval_r_ge0 c_z2 hc0; omega
      · dsimp [g5] at hi ⊢
        have hc0 : c_1.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero])
        rcases hval_max c_1 hc_1_mem with h0 | ⟨_, hp⟩
        · exact absurd h0 hc0
        · have hu : Units.mk0 _ hi = t2Proj1U F (Units.mk0 c_1.val hc0) := by ext; rfl
          rw [hu]; omega
      · dsimp [g5] at hi ⊢
        have hc0 : c_yz.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul])
        have hu : Units.mk0 _ hi = t2Proj1U F (Units.mk0 c_yz.val hc0) *
            (Units.mk0 (t2YRoot F) hy0 * Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) := by ext; rfl
        rw [hu, V.val_mul, V.val_mul]; have := hval_r_ge0 c_yz hc0
        have : V.val (Units.mk0 (t2YRoot F) hy0) = ry := rfl; omega
      · dsimp [g5] at hi ⊢
        have hc0 : c_y.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul])
        rcases hval_max c_y hc_y_mem with h0 | ⟨_, hp⟩
        · exact absurd h0 hc0
        · have hu : Units.mk0 _ hi = t2Proj1U F (Units.mk0 c_y.val hc0) * Units.mk0 (t2YRoot F) hy0 := by ext; rfl
          rw [hu, V.val_mul]
          have : V.val (Units.mk0 (t2YRoot F) hy0) = ry := rfl; omega
      · dsimp [g5] at hi ⊢
        have hc0 : c_z.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul])
        have hu : Units.mk0 _ hi = t2Proj1U F (Units.mk0 c_z.val hc0) * Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F) := by ext; rfl
        rw [hu, V.val_mul]; have := hval_r_ge0 c_z hc0; omega
    by_cases ht0 : ∑ i : Fin 5, g5 i = 0
    · rw [ht0, add_zero] at hsum_conic; exact hlead_ne hsum_conic
    · obtain ⟨hs_ne, _⟩ := V.val_add_eq_left_of_lt hlead_ne ht0 (by have := htail_ge ht0; omega)
      exact hs_ne hsum_conic

private lemma map_t2Conic1_hp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c u v w : R) :
    f (t2Conic1 a b c u v w) = t2Conic1 (f a) (f b) (f c) (f u) (f v) (f w) := by
  simp only [t2Conic1, evalBiquad, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hq : ∀ (p q r : R) (k : Fin 6), f (quadVec p q r k) = quadVec (f p) (f q) (f r) k := by
    intro p q r k; fin_cases k <;> simp [quadVec, map_mul, map_pow]
  rw [hq, hq]

/-- **Exact `T₂` fiber at `P₀ = (1 : 0 : 0)`**: `T2Place (Place.inf .P0) = 3 • single (Place.inf .P0) 1`. -/
theorem T2Place_P0 (F : Type*) [Field F] [CharZero F] :
    T2Place (Place.inf .P0 : Place F) = (3 : ℤ) • Finsupp.single (Place.inf .P0 : Place F) (1 : ℤ) := by
  have hv0 : (Place.inf .P0 : Place F) = ptPlace (mkPt (1 : F) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) :=
    (ptPlace_P0 F).symm
  rw [hv0]
  let v := ptPlace (mkPt (1 : F) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring))
  refine T2Place_eq_three_smul_of_all_map_to v v rfl fun W => ?_
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  obtain ⟨t, ht, s, xR, yR, zR, hxR, hyR, hzR, hxM, hyM, hzM⟩ :=
    exists_local_coords_ptPlace (x0 := (1 : F)) (y0 := 0) (z0 := 0) (Or.inl one_ne_zero)
      (by unfold qfPoly; ring)
  have hden0 : t2Den (t * 1) (t * 0) (t * 0) = 27 * t ^ 3 := by simp [t2Den]
  have hden_ne : t2Den (t * 1) (t * 0) (t * 0) ≠ 0 := by rw [hden0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)
  have he1_0 : t2E1z (t * 1) (t * 0) (t * 0) = 0 := by simp [t2E1z]
  have he2_0 : t2E2z (t * 1) (t * 0) (t * 0) = 0 := by simp [t2E2z]
  have he3_0 : t2E3z (t * 1) (t * 0) (t * 0) = 0 := by simp [t2E3z]
  have hden_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2Den a b c) (fun f => map_t2Den_hp f)
  have he1_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E1z a b c) (fun f => map_t2E1z_hp f)
  have he2_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E2z a b c) (fun f => map_t2E2z_hp f)
  have he3_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E3z a b c) (fun f => map_t2E3z_hp f)
  rw [he1_0, map_zero, sub_zero] at he1_sub
  rw [he2_0, map_zero, sub_zero] at he2_sub
  rw [he3_0, map_zero, sub_zero] at he3_sub
  obtain ⟨_, denInv, hden_mul, _⟩ := isUnit_of_sub_mem_max v hden_ne hden_sub
  have hden_v : (t2Den xR yR zR).val = t2Den (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2Den xR yR zR).val = t2Den xR.val yR.val zR.val from map_t2Den_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2Den_homog, inv_pow, ← div_eq_inv_mul]
  have he1_v : (t2E1z xR yR zR).val = t2E1z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E1z xR yR zR).val = t2E1z xR.val yR.val zR.val from map_t2E1z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E1z_homog, inv_pow, ← div_eq_inv_mul]
  have he2_v : (t2E2z xR yR zR).val = t2E2z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E2z xR yR zR).val = t2E2z xR.val yR.val zR.val from map_t2E2z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E2z_homog, inv_pow, ← div_eq_inv_mul]
  have he3_v : (t2E3z xR yR zR).val = t2E3z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E3z xR yR zR).val = t2E3z xR.val yR.val zR.val from map_t2E3z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E3z_homog, inv_pow, ← div_eq_inv_mul]
  have hz_pos : 0 < V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) :=
    t2OrdAt_t2ZRoot_pos_of_coeffs_max v W _ _ _
      (ratio_val_deg3 v hden_v he1_v hden_mul)
      (ratio_val_deg3 v hden_v he2_v hden_mul)
      (ratio_val_deg3 v hden_v he3_v hden_mul)
      (Ideal.mul_mem_right _ _ he1_sub)
      (Ideal.mul_mem_right _ _ he2_sub)
      (Ideal.mul_mem_right _ _ he3_sub)
  -- Next prove `0 < t2OrdAt v W (t2YRoot F)` using `t2Conic1`!
  have hconic : t2Conic1 (t2Proj1 F xR.val) (t2Proj1 F yR.val) (t2Proj1 F zR.val) 1 (t2YRoot F) (t2ZRoot F) = 0 := by
    have hQ1 : qfPoly (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = 0 := by
      have hm := map_qfPoly (t2Proj1 F).toRingHom (affXK F) (affYK F) 1
      rw [qfPoly_affXK_affYK, map_zero, map_one] at hm
      exact hm.symm
    have hinc := (t2_primary_implies_InT2Conic hQ1
      (t2Cubic_t2ZRoot F) (t2YRel_t2YRoot F) (t2Den_proj1_ne_zero F) (t2P3_proj1_ne_zero F)).1
    have hx' : t2Proj1 F xR.val = (t2Proj1 F s.val)⁻¹ * t2Proj1 F (affXK F) := by
      rw [hxR, map_div₀, div_eq_inv_mul]
    have hy' : t2Proj1 F yR.val = (t2Proj1 F s.val)⁻¹ * t2Proj1 F (affYK F) := by
      rw [hyR, map_div₀, div_eq_inv_mul]
    have hz' : t2Proj1 F zR.val = (t2Proj1 F s.val)⁻¹ * 1 := by
      rw [hzR, map_div₀, map_one, div_eq_inv_mul]
    rw [hx', hy', hz']; unfold t2Conic1 at hinc ⊢
    rw [evalBiquad_homog_left t2SymMat1, hinc, mul_zero]
  have hconic_exp : ∀ (a b c y' z' : T2FuncField F),
      t2Conic1 a b c 1 y' z' =
        (t2Conic1 a b c 0 1 0) * y' ^ 2 +
        ((t2Conic1 a b c 0 0 1) * z' ^ 2 + (t2Conic1 a b c 1 0 0) +
         (t2Conic1 a b c 0 1 1 - t2Conic1 a b c 0 1 0 - t2Conic1 a b c 0 0 1) * (y' * z') +
         (t2Conic1 a b c 1 1 0 - t2Conic1 a b c 1 0 0 - t2Conic1 a b c 0 1 0) * y' +
         (t2Conic1 a b c 1 0 1 - t2Conic1 a b c 1 0 0 - t2Conic1 a b c 0 0 1) * z') := by
    intro a b c y' z'
    simp only [t2Conic1, evalBiquad, Fin.sum_univ_six]; dsimp [quadVec, t2SymMat1]; dsimp; ring
  have hc_y2_0 : t2Conic1 (t * 1) (t * 0) (t * 0) 0 1 0 = -5 * t ^ 2 := by
    simp [t2Conic1, evalBiquad, quadVec, t2SymMat1, Fin.sum_univ_six]
  have hc_1_0 : t2Conic1 (t * 1) (t * 0) (t * 0) 1 0 0 = 0 := by
    simp [t2Conic1, evalBiquad, quadVec, t2SymMat1, Fin.sum_univ_six]
  have hc_y_0 : t2Conic1 (t * 1) (t * 0) (t * 0) 1 1 0 - t2Conic1 (t * 1) (t * 0) (t * 0) 1 0 0 -
      t2Conic1 (t * 1) (t * 0) (t * 0) 0 1 0 = 0 := by
    simp [t2Conic1, evalBiquad, quadVec, t2SymMat1, Fin.sum_univ_six]
  let c_y2 : placeValRing v := t2Conic1 xR yR zR 0 1 0
  let c_z2 : placeValRing v := t2Conic1 xR yR zR 0 0 1
  let c_1 : placeValRing v := t2Conic1 xR yR zR 1 0 0
  let c_yz : placeValRing v := t2Conic1 xR yR zR 0 1 1 - c_y2 - c_z2
  let c_y : placeValRing v := t2Conic1 xR yR zR 1 1 0 - c_1 - c_y2
  let c_z : placeValRing v := t2Conic1 xR yR zR 1 0 1 - c_1 - c_z2
  have hc_y2_sub : c_y2 - algebraMap F (placeValRing v) (-5 * t ^ 2) ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    rw [← hc_y2_0]
    exact sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2Conic1 a b c 0 1 0)
      (fun f a b c => by simpa only [map_zero, map_one] using map_t2Conic1_hp f a b c 0 1 0)
  have hc_y2_unit := (isUnit_of_sub_mem_max v (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) hc_y2_sub).1
  have hc_1_mem : c_1 ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    have h := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2Conic1 a b c 1 0 0)
      (fun f a b c => by simpa only [map_zero, map_one] using map_t2Conic1_hp f a b c 1 0 0)
    rwa [hc_1_0, map_zero, sub_zero] at h
  have hc_y_mem : c_y ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    have h := sub_mem_of_poly_eval v hxM hyM hzM
      (fun a b c => t2Conic1 a b c 1 1 0 - t2Conic1 a b c 1 0 0 - t2Conic1 a b c 0 1 0)
      (fun f a b c => by
        simp only [map_sub]
        rw [map_t2Conic1_hp f a b c 1 1 0, map_t2Conic1_hp f a b c 1 0 0, map_t2Conic1_hp f a b c 0 1 0]
        simp only [map_zero, map_one])
    rwa [hc_y_0, map_zero, sub_zero] at h
  have hrel : t2Proj1 F c_y2.val * t2YRoot F ^ 2 +
      (t2Proj1 F c_z2.val * t2ZRoot F ^ 2 + t2Proj1 F c_1.val +
       t2Proj1 F c_yz.val * (t2YRoot F * t2ZRoot F) +
       t2Proj1 F c_y.val * t2YRoot F + t2Proj1 F c_z.val * t2ZRoot F) = 0 := by
    have h1 := hconic_exp (t2Proj1 F xR.val) (t2Proj1 F yR.val) (t2Proj1 F zR.val) (t2YRoot F) (t2ZRoot F)
    rw [hconic] at h1
    have hcoe : ∀ (u1 u2 u3 : placeValRing v),
        t2Proj1 F (t2Conic1 xR yR zR u1 u2 u3).val =
          t2Conic1 (t2Proj1 F xR.val) (t2Proj1 F yR.val) (t2Proj1 F zR.val)
            (t2Proj1 F u1.val) (t2Proj1 F u2.val) (t2Proj1 F u3.val) := fun u1 u2 u3 =>
      map_t2Conic1_hp ((t2Proj1 F).toRingHom.comp (placeValRing v).subtype) xR yR zR u1 u2 u3
    have hc_sub : ∀ a b : placeValRing v, (a - b).val = a.val - b.val := fun _ _ => rfl
    dsimp only [c_y2, c_z2, c_1, c_yz, c_y, c_z]
    simp only [hc_sub, map_sub, hcoe]
    have hz0 : t2Proj1 F (0 : placeValRing v).val = 0 := map_zero _
    have ho1 : t2Proj1 F (1 : placeValRing v).val = 1 := map_one _
    simp only [hz0, ho1]
    exact h1.symm
  have hy_pos := t2OrdAt_t2YRoot_pos_of_conic v W c_y2 c_z2 c_1 c_yz c_y c_z hc_y2_unit hc_1_mem hc_y_mem hz_pos hrel
  have hY_ne : t2YRoot F ≠ 0 := by
    intro h0
    have h1 : t2Proj2 F (affYK F) = t2Proj2 F 0 := by rw [t2Proj2_affYK, h0, zero_div, map_zero]
    exact affYK_ne_zero F ((t2Proj2 F).injective h1)
  rcases hy_pos with h0 | ⟨_, hy_p⟩
  · exact absurd h0 hY_ne
  · refine (t2Proj2Place_eq_P0_of_ord v W ?_ ?_).trans hv0
    · have hu : t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F)) =
          (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ := by
        ext; change t2Proj2 F (affXK F) = (t2ZRoot F)⁻¹; rw [t2Proj2_affXK]
      rw [hu, t2OrdAt_inv]; exact neg_lt_zero.mpr hz_pos
    · have hu : t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F) / Units.mk0 (affYK F) (affYK_ne_zero F)) =
          (Units.mk0 (t2YRoot F) hY_ne)⁻¹ := by
        rw [map_div]; ext
        rw [Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
        change t2Proj2 F (affXK F) / t2Proj2 F (affYK F) = (t2YRoot F)⁻¹
        rw [t2Proj2_affXK, t2Proj2_affYK]
        field_simp [t2ZRoot_ne_zero F, hY_ne]
      rw [hu, t2OrdAt_inv]; exact neg_lt_zero.mpr hy_p

/-- Opaque helper for `T2Place_P6`: if `t2P_i / t2P3` lie in `placeValRing v` with `d0 + 1 ∈ m_v`
and `ord_W(t2ZRoot) > 0`, then `ord_W(t2YRoot) = 0`. -/
private lemma t2OrdAt_t2YRoot_zero_of_coeffs {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (d0 d1 d2 : placeValRing v)
    (hd0 : d0.val = t2P0 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1)
    (hd1 : d1.val = t2P1 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1)
    (hd2 : d2.val = t2P2 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1)
    (hd0_sub : d0 + 1 ∈ IsLocalRing.maximalIdeal (placeValRing v))
    (hz_pos : 0 < (t2PrimeDiscVal v W).val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)))
    (hy : t2YRoot F ≠ 0) :
    (t2PrimeDiscVal v W).val (Units.mk0 (t2YRoot F) hy) = 0 := by
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  change 0 < V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) at hz_pos
  have hval_max : ∀ r ∈ IsLocalRing.maximalIdeal (placeValRing v),
      r.val = 0 ∨ ∃ hr : r.val ≠ 0, 0 < V.val (t2Proj1U F (Units.mk0 r.val hr)) := fun r hr => by
    rcases (mem_maximalIdeal_placeValRing_iff v r).mp hr with h0 | ⟨hr0, hp⟩
    · exact Or.inl h0
    · right; refine ⟨hr0, ?_⟩
      change 0 < t2OrdAt v W (t2Proj1U F (Units.mk0 r.val hr0))
      rw [t2OrdAt_t2Proj1]; exact mul_pos (Nat.cast_pos.mpr (t2RamIdx_pos v W)) hp
  have hval_r_ge0 : ∀ r : placeValRing v, ∀ hr : r.val ≠ 0,
      0 ≤ V.val (t2Proj1U F (Units.mk0 r.val hr)) := fun r hr => by
    change 0 ≤ t2OrdAt v W (t2Proj1U F (Units.mk0 r.val hr))
    rw [t2OrdAt_t2Proj1]
    exact mul_nonneg (Nat.cast_nonneg _) ((mem_placeValRing_iff v hr).mp r.2)
  have hy_eq : t2YRoot F =
      -(t2Proj1 F d0.val + t2Proj1 F d1.val * t2ZRoot F + t2Proj1 F d2.val * t2ZRoot F ^ 2) := by
    rw [hd0, hd1, hd2]
    have hyrel := t2YRel_t2YRoot F; unfold t2YRel at hyrel
    have hp3 : t2Proj1 F (t2P3 (affXK F) (affYK F) 1) ≠ 0 :=
      fun h0 => t2P3K_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
    apply mul_left_cancel₀ hp3
    simp only [mul_neg, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ (t2P3K_ne_zero F), mul_div_cancel₀ _ (t2P3K_ne_zero F),
      mul_div_cancel₀ _ (t2P3K_ne_zero F)]
    rw [show t2Proj1 F (t2P0 (affXK F) (affYK F) 1) = t2P0 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2P0_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2P1 (affXK F) (affYK F) 1) = t2P1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2P1_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2P2 (affXK F) (affYK F) 1) = t2P2 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2P2_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
      show t2Proj1 F (t2P3 (affXK F) (affYK F) 1) = t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
        simpa using map_t2P3_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1]
    linear_combination hyrel
  set err : T2FuncField F :=
    -(t2Proj1 F (d0 + 1).val) - t2Proj1 F d1.val * t2ZRoot F - t2Proj1 F d2.val * t2ZRoot F ^ 2
  have hy_1_err : t2YRoot F = 1 + err := by
    have hadd_v : (d0 + 1).val = d0.val + 1 := rfl
    simp only [err, hadd_v, map_add, map_one]
    rw [hy_eq]; ring
  have herr_ge1 : ∀ h : err ≠ 0, 1 ≤ V.val (Units.mk0 err h) := fun h => by
    let f3 : Fin 3 → T2FuncField F := fun i => match i with
      | 0 => -(t2Proj1 F (d0 + 1).val)
      | 1 => -(t2Proj1 F d1.val * t2ZRoot F)
      | 2 => -(t2Proj1 F d2.val * t2ZRoot F ^ 2)
    have hsum : ∑ i : Fin 3, f3 i = err := by
      rw [Fin.sum_univ_three]
      change -(t2Proj1 F (d0 + 1).val) + -(t2Proj1 F d1.val * t2ZRoot F) +
        -(t2Proj1 F d2.val * t2ZRoot F ^ 2) = err
      dsimp only [err]; ring
    have hu_err : Units.mk0 err h = Units.mk0 (∑ i : Fin 3, f3 i) (by rwa [hsum]) := Units.ext hsum.symm
    rw [hu_err]
    refine V.val_sum_ge Finset.univ f3 1 (fun i _ hi => ?_) (by rwa [hsum])
    fin_cases i
    · dsimp [f3] at hi ⊢
      have hc0 : (d0 + 1).val ≠ 0 := fun h0 => hi (by change -(t2Proj1 F (d0 + 1).val) = 0; rw [h0, map_zero, neg_zero])
      rcases hval_max _ hd0_sub with h0 | ⟨_, hp⟩
      · exact absurd h0 hc0
      · have hu : Units.mk0 _ hi = -(t2Proj1U F (Units.mk0 _ hc0)) := by ext; rfl
        rw [hu, V.val_neg]; omega
    · dsimp [f3] at hi ⊢
      have hc0 : d1.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul, neg_zero])
      have hu : Units.mk0 _ hi = -(t2Proj1U F (Units.mk0 _ hc0) * Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) := by ext; rfl
      rw [hu, V.val_neg, V.val_mul]; have := hval_r_ge0 _ hc0; omega
    · dsimp [f3] at hi ⊢
      have hc0 : d2.val ≠ 0 := fun h0 => hi (by rw [h0, map_zero, zero_mul, neg_zero])
      have hu : Units.mk0 _ hi = -(t2Proj1U F (Units.mk0 _ hc0) * (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) ^ 2) := by ext; rfl
      rw [hu, V.val_neg, V.val_mul, V.val_pow]; have := hval_r_ge0 _ hc0; omega
  by_cases herr0 : err = 0
  · have hu : Units.mk0 (t2YRoot F) hy = 1 := Units.ext (by change t2YRoot F = 1; rw [hy_1_err, herr0, add_zero])
    change V.val (Units.mk0 (t2YRoot F) hy) = 0; rw [hu, V.val_one]
  · have h1u : Units.mk0 (1 : T2FuncField F) one_ne_zero = 1 := by ext; rfl
    obtain ⟨h1e, hv1e⟩ := V.val_add_eq_left_of_lt (one_ne_zero : (1 : T2FuncField F) ≠ 0) herr0
      (by have := herr_ge1 herr0; rw [h1u, V.val_one]; omega)
    have hu : Units.mk0 (t2YRoot F) hy = Units.mk0 (1 + err) h1e := Units.ext hy_1_err
    change V.val (Units.mk0 (t2YRoot F) hy) = 0; rw [hu, hv1e, h1u, V.val_one]

/-- **Exact `T₂` fiber at `P₆ = (5 : 3 : 2)`**: `T2Place (ptPlace P₆) = 3 • single (Place.inf .P2) 1`. -/
theorem T2Place_P6 (F : Type*) [Field F] [CharZero F] :
    T2Place (ptPlace (mkPt (5 : F) 3 2 (Or.inl (by norm_num)) (by unfold qfPoly; ring))) =
      (3 : ℤ) • Finsupp.single (Place.inf .P2 : Place F) (1 : ℤ) := by
  let P6 := mkPt (5 : F) 3 2 (Or.inl (by norm_num)) (by unfold qfPoly; ring)
  let v := ptPlace P6
  have hdeg : placeDeg (Place.inf .P2 : Place F) = placeDeg v := by
    rw [placeDeg_ptPlace]; rfl
  refine T2Place_eq_three_smul_of_all_map_to v (Place.inf .P2) hdeg fun W => ?_
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  obtain ⟨t, ht, s, xR, yR, zR, hxR, hyR, hzR, hxM, hyM, hzM⟩ :=
    exists_local_coords_ptPlace (x0 := (5 : F)) (y0 := 3) (z0 := 2)
      (Or.inl (by norm_num)) (by unfold qfPoly; ring)
  have hden0 : t2Den (t * 5) (t * 3) (t * 2) = 617 * t ^ 3 := by simp [t2Den]; ring
  have he1_0 : t2E1z (t * 5) (t * 3) (t * 2) = 0 := by simp [t2E1z]; ring
  have he2_0 : t2E2z (t * 5) (t * 3) (t * 2) = 0 := by simp [t2E2z]; ring
  have he3_0 : t2E3z (t * 5) (t * 3) (t * 2) = 0 := by simp [t2E3z]; ring
  have hp3_0 : t2P3 (t * 5) (t * 3) (t * 2) = 20459 * t ^ 3 := by simp [t2P3]; ring
  have hp0_0 : t2P0 (t * 5) (t * 3) (t * 2) = -20459 * t ^ 3 := by simp [t2P0]; ring
  have hden_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2Den a b c) (fun f => map_t2Den_hp f)
  have he1_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E1z a b c) (fun f => map_t2E1z_hp f)
  have he2_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E2z a b c) (fun f => map_t2E2z_hp f)
  have he3_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E3z a b c) (fun f => map_t2E3z_hp f)
  have hp3_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P3 a b c) (fun f => map_t2P3_hp f)
  have hp0_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P0 a b c) (fun f => map_t2P0_hp f)
  rw [he1_0, map_zero, sub_zero] at he1_sub
  rw [he2_0, map_zero, sub_zero] at he2_sub
  rw [he3_0, map_zero, sub_zero] at he3_sub
  obtain ⟨_, denInv, hden_mul, _⟩ := isUnit_of_sub_mem_max v
    (by rw [hden0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)) hden_sub
  obtain ⟨_, p3Inv, hp3_mul, hp3Inv_sub⟩ := isUnit_of_sub_mem_max v
    (by rw [hp3_0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)) hp3_sub
  have hden_v : (t2Den xR yR zR).val = t2Den (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2Den xR yR zR).val = t2Den xR.val yR.val zR.val from map_t2Den_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2Den_homog, inv_pow, ← div_eq_inv_mul]
  have he1_v : (t2E1z xR yR zR).val = t2E1z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E1z xR yR zR).val = t2E1z xR.val yR.val zR.val from map_t2E1z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E1z_homog, inv_pow, ← div_eq_inv_mul]
  have he2_v : (t2E2z xR yR zR).val = t2E2z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E2z xR yR zR).val = t2E2z xR.val yR.val zR.val from map_t2E2z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E2z_homog, inv_pow, ← div_eq_inv_mul]
  have he3_v : (t2E3z xR yR zR).val = t2E3z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E3z xR yR zR).val = t2E3z xR.val yR.val zR.val from map_t2E3z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E3z_homog, inv_pow, ← div_eq_inv_mul]
  have hp3_v : (t2P3 xR yR zR).val = t2P3 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P3 xR yR zR).val = t2P3 xR.val yR.val zR.val from map_t2P3_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P3_homog, inv_pow, ← div_eq_inv_mul]
  have hp0_v : (t2P0 xR yR zR).val = t2P0 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P0 xR yR zR).val = t2P0 xR.val yR.val zR.val from map_t2P0_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P0_homog, inv_pow, ← div_eq_inv_mul]
  have hp1_v : (t2P1 xR yR zR).val = t2P1 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P1 xR yR zR).val = t2P1 xR.val yR.val zR.val from map_t2P1_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P1_homog, inv_pow, ← div_eq_inv_mul]
  have hp2_v : (t2P2 xR yR zR).val = t2P2 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P2 xR yR zR).val = t2P2 xR.val yR.val zR.val from map_t2P2_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P2_homog, inv_pow, ← div_eq_inv_mul]
  have hz_pos : 0 < V.val (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) :=
    t2OrdAt_t2ZRoot_pos_of_coeffs_max v W _ _ _
      (ratio_val_deg3 v hden_v he1_v hden_mul)
      (ratio_val_deg3 v hden_v he2_v hden_mul)
      (ratio_val_deg3 v hden_v he3_v hden_mul)
      (Ideal.mul_mem_right _ _ he1_sub)
      (Ideal.mul_mem_right _ _ he2_sub)
      (Ideal.mul_mem_right _ _ he3_sub)
  have hq0_sub : t2P0 xR yR zR * p3Inv + 1 ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    have h1 : t2P0 xR yR zR * p3Inv + 1 =
        (t2P0 xR yR zR - algebraMap F (placeValRing v) (-20459 * t ^ 3)) * p3Inv +
        algebraMap F (placeValRing v) (-20459 * t ^ 3) *
          (p3Inv - algebraMap F (placeValRing v) (20459 * t ^ 3)⁻¹) := by
      have hc : algebraMap F (placeValRing v) (-20459 * t ^ 3) *
          algebraMap F (placeValRing v) (20459 * t ^ 3)⁻¹ = -1 := by
        rw [← map_mul, show (-20459 * t ^ 3) * (20459 * t ^ 3)⁻¹ = -1 by
          field_simp [pow_ne_zero 3 ht], map_neg, map_one]
      rw [sub_mul, mul_sub, hc]; ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (by rwa [hp0_0] at hp0_sub))
      (Ideal.mul_mem_left _ _ (by rwa [hp3_0] at hp3Inv_sub))
  have hY_ne : t2YRoot F ≠ 0 := fun h0 => affYK_ne_zero F ((t2Proj2 F).injective (by
    change t2Proj2 F (affYK F) = t2Proj2 F 0; rw [t2Proj2_affYK, h0, zero_div, map_zero]))
  have hy_val0 : V.val (Units.mk0 (t2YRoot F) hY_ne) = 0 :=
    t2OrdAt_t2YRoot_zero_of_coeffs v W _ _ _
      (ratio_val_deg3 v hp3_v hp0_v hp3_mul)
      (ratio_val_deg3 v hp3_v hp1_v hp3_mul)
      (ratio_val_deg3 v hp3_v hp2_v hp3_mul)
      hq0_sub hz_pos hY_ne
  refine t2Proj2Place_eq_P2_of_ord v W ?_ ?_
  · have hu : t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F)) =
        (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ := by
      ext; change t2Proj2 F (affXK F) = (t2ZRoot F)⁻¹; rw [t2Proj2_affXK]
    rw [hu, t2OrdAt_inv]; exact neg_lt_zero.mpr hz_pos
  · have hu : t2Proj2U F (Units.mk0 (affXK F) (affXK_ne_zero F) / Units.mk0 (affYK F) (affYK_ne_zero F)) =
        (Units.mk0 (t2YRoot F) hY_ne)⁻¹ := by
      rw [map_div]; ext
      rw [Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
      change t2Proj2 F (affXK F) / t2Proj2 F (affYK F) = (t2YRoot F)⁻¹
      rw [t2Proj2_affXK, t2Proj2_affYK]
      field_simp [t2ZRoot_ne_zero F, hY_ne]
    rw [hu, t2OrdAt_inv]
    change -V.val (Units.mk0 (t2YRoot F) hY_ne) = 0
    rw [hy_val0, neg_zero]

end Stage2
end BdmtvSplitCartan13
