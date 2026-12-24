import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel_Segre

noncomputable section

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

private lemma shortCurve_eval₂_eq_zero_K (A B : ℚ) {u v : K}
    (h : v ^ 2 = u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B) :
    (JacobianDescent.shortCurve A B).toAffine.polynomial.eval₂ (aeval u).toRingHom v = 0 := by
  simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add,
    eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_add, map_mul, map_pow, map_zero, aeval_X, aeval_C, zero_mul, add_zero]
  linear_combination h

private lemma aeval_poly_X0 {F : Type*} [CommRing F] [Algebra ℚ F] (u v : F) (r : ℚ[X]) :
    MvPolynomial.aeval ![u, v] (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) r) =
      Polynomial.aeval u r := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [MvPolynomial.aeval_X]

theorem exists_yesSpec {l : T} (h1 : one l) (hinf : (Z l).Infinite) : YesSpec l := by
  have hsmooth : ∃ u₀ ∈ JacobianDescent.Z l, ¬ JacobianDescent.bad l u₀ :=
    PlaneG0.infinite_smooth h1.1 hinf
  obtain ⟨A, B, hEll, ⟨x, y, hzero, htr⟩, hiff⟩ :=
    JacobianDescent.exists_birational_elliptic_of_smooth_full h1 hsmooth
  have hEllS : (shortE A B).IsElliptic := hEll
  have hInfE : Infinite (shortE A B).toAffine.Point := hiff.mp hinf
  have hrankPos : 0 < Module.finrank ℤ (shortE A B).toAffine.Point := by
    by_contra hr
    have hr0 : Module.finrank ℤ (shortE A B).toAffine.Point = 0 := Nat.eq_zero_of_not_pos hr
    have hfinE : Finite (shortE A B).toAffine.Point := finite_of_finrank_eq_zero (shortE A B) hr0
    exact not_finite (shortE A B).toAffine.Point
  let E := (JacobianDescent.shortCurve A B).toAffine
  obtain ⟨a₁, b₁, d₁, hd₁, hx⟩ := represent E x
  obtain ⟨a₂, b₂, d₂, hd₂, hy⟩ := represent E y
  have hdn₁ : aeval (U E) d₁ ≠ 0 := fun h => trU E ⟨d₁, hd₁, h⟩
  have hdn₂ : aeval (U E) d₂ ≠ 0 := fun h => trU E ⟨d₂, hd₂, h⟩
  let p₁ : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0) a₁ + Polynomial.aeval (MvPolynomial.X 0) b₁ * MvPolynomial.X 1
  let q₁ : MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 0) d₁
  let p₂ : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0) a₂ + Polynomial.aeval (MvPolynomial.X 0) b₂ * MvPolynomial.X 1
  let q₂ : MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 0) d₂
  have hmapW : MvPolynomial.map (algebraMap ℚ ℚ) (weierPoly A B) = weierPoly A B :=
    MvPolynomial.map_id _
  have hnd_q₁ : ¬ weierPoly A B ∣ q₁ := by
    rw [← hmapW]
    have hcan : q₁ = Polynomial.aeval (MvPolynomial.X 0) d₁ +
        Polynomial.aeval (MvPolynomial.X 0) (0 : ℚ[X]) * MvPolynomial.X 1 +
        0 * MvPolynomial.map (algebraMap ℚ ℚ) (weierPoly A B) := by
      simp [q₁]
    rw [weierPoly_dvd_iff_canonical_zero A B hcan]
    exact fun h => hd₁ h.1
  have hnd_q₂ : ¬ weierPoly A B ∣ q₂ := by
    rw [← hmapW]
    have hcan : q₂ = Polynomial.aeval (MvPolynomial.X 0) d₂ +
        Polynomial.aeval (MvPolynomial.X 0) (0 : ℚ[X]) * MvPolynomial.X 1 +
        0 * MvPolynomial.map (algebraMap ℚ ℚ) (weierPoly A B) := by
      simp [q₂]
    rw [weierPoly_dvd_iff_canonical_zero A B hcan]
    exact fun h => hd₂ h.1
  have hnc_aux : ∀ (a b d : ℚ[X]) (hd : d ≠ 0) (z : E.FunctionField),
      z = (aeval (U E) a + aeval (U E) b * V E) / aeval (U E) d →
      Transcendental ℚ z →
      ∀ c₀ : ℚ, ¬ weierPoly A B ∣
        (Polynomial.aeval (MvPolynomial.X 0) a +
          Polynomial.aeval (MvPolynomial.X 0) b * MvPolynomial.X 1) -
        MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0) d := by
    intro a b d hd z hz htrz c₀
    rw [← hmapW]
    have hcan : (Polynomial.aeval (MvPolynomial.X 0) a +
          Polynomial.aeval (MvPolynomial.X 0) b * MvPolynomial.X 1) -
        MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0) d =
        Polynomial.aeval (MvPolynomial.X 0) (a - C c₀ * d) +
        Polynomial.aeval (MvPolynomial.X 0) b * MvPolynomial.X 1 +
        0 * MvPolynomial.map (algebraMap ℚ ℚ) (weierPoly A B) := by
      simp only [map_sub, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, zero_mul, add_zero]
      ring
    rw [weierPoly_dvd_iff_canonical_zero A B hcan]
    rintro ⟨ha0, hb0⟩
    have ha_eq : a = C c₀ * d := sub_eq_zero.mp ha0
    have hdn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
    have hz_eq : z = algebraMap ℚ E.FunctionField c₀ := by
      rw [hz, ha_eq, hb0, map_mul, aeval_C, map_zero, zero_mul, add_zero, mul_div_cancel_right₀ _ hdn]
    exact htrz (hz_eq ▸ isAlgebraic_algebraMap c₀)
  have hnonconst : (∀ x₀ : ℚ, ¬ weierPoly A B ∣ p₁ - MvPolynomial.C x₀ * q₁) ∨
      (∀ y₀ : ℚ, ¬ weierPoly A B ∣ p₂ - MvPolynomial.C y₀ * q₂) :=
    htr.imp (hnc_aux a₁ b₁ d₁ hd₁ x hx) (hnc_aux a₂ b₂ d₂ hd₂ y hy)
  let num₁ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing a₁ +
    algebraMap ℚ[X] E.CoordinateRing b₁ * AdjoinRoot.root E.polynomial
  let den₁ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing d₁
  let num₂ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing a₂ +
    algebraMap ℚ[X] E.CoordinateRing b₂ * AdjoinRoot.root E.polynomial
  let den₂ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing d₂
  let M : ℕ := (l.map (fun t => max t.2.1 t.2.2)).sum
  let P_hom : E.CoordinateRing :=
    (l.map (fun t => (t.1 : E.CoordinateRing) * num₁ ^ t.2.1 * num₂ ^ t.2.2 *
      den₁ ^ (M - t.2.1) * den₂ ^ (M - t.2.2))).sum
  have hM_ge : ∀ t ∈ l, t.2.1 ≤ M ∧ t.2.2 ≤ M := by
    intro t ht
    have hle : max t.2.1 t.2.2 ≤ M :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) (max t.2.1 t.2.2) (List.mem_map_of_mem ht)
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  have hP_hom_zero : P_hom = 0 := by
    apply IsFractionRing.injective E.CoordinateRing E.FunctionField
    rw [map_zero]
    have hx_eq : x = algebraMap E.CoordinateRing E.FunctionField num₁ /
        algebraMap E.CoordinateRing E.FunctionField den₁ := by
      rw [hx]
      simp only [num₁, den₁, map_add, map_mul]
      rw [JacobianDescent.eval_poly_coordRing E a₁, JacobianDescent.eval_poly_coordRing E b₁,
        JacobianDescent.eval_poly_coordRing E d₁]
      rfl
    have hy_eq : y = algebraMap E.CoordinateRing E.FunctionField num₂ /
        algebraMap E.CoordinateRing E.FunctionField den₂ := by
      rw [hy]
      simp only [num₂, den₂, map_add, map_mul]
      rw [JacobianDescent.eval_poly_coordRing E a₂, JacobianDescent.eval_poly_coordRing E b₂,
        JacobianDescent.eval_poly_coordRing E d₂]
      rfl
    have hd1_ne : algebraMap E.CoordinateRing E.FunctionField den₁ ≠ 0 := by
      rw [JacobianDescent.eval_poly_coordRing E d₁]; exact hdn₁
    have hd2_ne : algebraMap E.CoordinateRing E.FunctionField den₂ ≠ 0 := by
      rw [JacobianDescent.eval_poly_coordRing E d₂]; exact hdn₂
    have hmul_sum : algebraMap E.CoordinateRing E.FunctionField P_hom =
        algebraMap E.CoordinateRing E.FunctionField den₁ ^ M *
        algebraMap E.CoordinateRing E.FunctionField den₂ ^ M *
        MvPolynomial.aeval ![x, y] (poly l) := by
      dsimp only [P_hom]
      unfold poly
      rw [map_list_sum, map_list_sum, JacobianDescent.list_mul_sum]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      obtain ⟨h1', h2'⟩ := hM_ge t ht
      simp only [Function.comp_apply, map_mul, map_pow, map_intCast, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hcast : algebraMap ℤ E.FunctionField t.1 = (t.1 : E.FunctionField) :=
        eq_intCast (algebraMap ℤ E.FunctionField) t.1
      rw [hcast, hx_eq, hy_eq, div_pow, div_pow]
      have hpow1 : algebraMap E.CoordinateRing E.FunctionField den₁ ^ M =
          algebraMap E.CoordinateRing E.FunctionField den₁ ^ t.2.1 *
          algebraMap E.CoordinateRing E.FunctionField den₁ ^ (M - t.2.1) := by
        rw [← pow_add, Nat.add_sub_cancel' h1']
      have hpow2 : algebraMap E.CoordinateRing E.FunctionField den₂ ^ M =
          algebraMap E.CoordinateRing E.FunctionField den₂ ^ t.2.2 *
          algebraMap E.CoordinateRing E.FunctionField den₂ ^ (M - t.2.2) := by
        rw [← pow_add, Nat.add_sub_cancel' h2']
      rw [hpow1, hpow2]
      field_simp [hd1_ne, hd2_ne]
    have hzero' : MvPolynomial.aeval ![x, y] (poly l) = 0 := hzero
    rw [hmul_sum, hzero', mul_zero]
  refine ⟨{
    A := A
    B := B
    p₁ := p₁
    q₁ := q₁
    p₂ := p₂
    q₂ := q₂
    isElliptic := hEllS
    rankPos := hrankPos
    ndvd_q₁ := hnd_q₁
    ndvd_q₂ := hnd_q₂
    nonconst := hnonconst
    maps_into := fun u v huv hq1 hq2 => by
      let evCoord : E.CoordinateRing →ₐ[ℚ] K :=
        AdjoinRoot.liftAlgHom E.polynomial (aeval u) v (shortCurve_eval₂_eq_zero_K A B huv)
      have hev_poly (r : ℚ[X]) : evCoord (algebraMap ℚ[X] E.CoordinateRing r) =
          MvPolynomial.aeval ![u, v] (Polynomial.aeval (MvPolynomial.X 0) r) :=
        (AdjoinRoot.liftAlgHom_of E.polynomial (aeval u) v
          (shortCurve_eval₂_eq_zero_K A B huv) r).trans (aeval_poly_X0 u v r).symm
      have hev_root : evCoord (AdjoinRoot.root E.polynomial) = v :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      have hev_num₁ : evCoord num₁ = MvPolynomial.aeval ![u, v] p₁ := by
        simp only [num₁, p₁, map_add, map_mul, hev_poly, hev_root, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hev_den₁ : evCoord den₁ = MvPolynomial.aeval ![u, v] q₁ := hev_poly d₁
      have hev_num₂ : evCoord num₂ = MvPolynomial.aeval ![u, v] p₂ := by
        simp only [num₂, p₂, map_add, map_mul, hev_poly, hev_root, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hev_den₂ : evCoord den₂ = MvPolynomial.aeval ![u, v] q₂ := hev_poly d₂
      have h0 : evCoord P_hom = 0 := by rw [hP_hom_zero, map_zero]
      have hmul : evCoord P_hom =
          MvPolynomial.aeval ![u, v] q₁ ^ M * MvPolynomial.aeval ![u, v] q₂ ^ M *
          MvPolynomial.aeval
            ![MvPolynomial.aeval ![u, v] p₁ / MvPolynomial.aeval ![u, v] q₁,
              MvPolynomial.aeval ![u, v] p₂ / MvPolynomial.aeval ![u, v] q₂] (poly l) := by
        dsimp only [P_hom]
        unfold poly
        rw [map_list_sum, map_list_sum, JacobianDescent.list_mul_sum]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro t ht
        obtain ⟨h1', h2'⟩ := hM_ge t ht
        simp only [Function.comp_apply, map_mul, map_pow, map_intCast, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hev_num₁, hev_den₁, hev_num₂, hev_den₂]
        have hcast : algebraMap ℤ K t.1 = (t.1 : K) := eq_intCast (algebraMap ℤ K) t.1
        rw [hcast, div_pow, div_pow]
        have hpow1 : MvPolynomial.aeval ![u, v] q₁ ^ M =
            MvPolynomial.aeval ![u, v] q₁ ^ t.2.1 * MvPolynomial.aeval ![u, v] q₁ ^ (M - t.2.1) := by
          rw [← pow_add, Nat.add_sub_cancel' h1']
        have hpow2 : MvPolynomial.aeval ![u, v] q₂ ^ M =
            MvPolynomial.aeval ![u, v] q₂ ^ t.2.2 * MvPolynomial.aeval ![u, v] q₂ ^ (M - t.2.2) := by
          rw [← pow_add, Nat.add_sub_cancel' h2']
        rw [hpow1, hpow2]
        field_simp [hq1, hq2]
      rw [hmul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero M hq1) (pow_ne_zero M hq2))
  }⟩

theorem exists_noASpec_of_rank_zero {l : T} (h1 : one l)
    (data : JacobianDescent.JacobianData l)
    (hr0 : Module.finrank ℤ (shortE data.A data.B).toAffine.Point = 0) :
    NoASpec l := by
  obtain ⟨r₁, d₁, r₂, d₂, hd₁, hd₂, hnc, hwe⟩ :=
    JacobianDescent.exists_rational_map_of_jacobian_data h1 data
  exact ⟨{
    A := data.A
    B := data.B
    r₁ := r₁
    d₁ := d₁
    r₂ := r₂
    d₂ := d₂
    isElliptic := data.isElliptic
    rankZero := hr0
    ndvd_d₁ := hd₁
    ndvd_d₂ := hd₂
    nonconst := hnc
    weierstrass_dvd := hwe
  }⟩

theorem exists_noSpec {l : T} (h1 : one l) (hfin : (Z l).Finite) :
    NoASpec l ∨ NoBSpec l := by
  obtain ⟨data⟩ := JacobianDescent.exists_jacobian_data h1
  by_cases hr0 : Module.finrank ℤ (shortE data.A data.B).toAffine.Point = 0
  · exact Or.inl (exists_noASpec_of_rank_zero h1 data hr0)
  · exact Or.inr (exists_noBSpec_of_pos_rank h1 data hfin (Nat.pos_of_ne_zero hr0))

end Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel
