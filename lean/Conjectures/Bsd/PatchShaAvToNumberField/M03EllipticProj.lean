import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful

/-!
Projective closure scheme `ellOver K a b` of a short Weierstrass curve
`Y^2 Z = X^3 + a X Z^2 + b Z^3`, its two explicit affine charts `AZ` and `AY`,
properness, geometric integrality, and chart transition compatibility.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory Limits AlgebraicGeometry
open Conjectures.Bsd.PatchShaFaithful
open scoped DirectSum Classical TensorProduct

variable (K : Type) [Field K] (a b : K)

def shortCurve : WeierstrassCurve.Affine K := ⟨0, 0, 0, a, b⟩

lemma shortCurve_isShortNF : (shortCurve K a b).IsShortNF := ⟨rfl, rfl, rfl⟩

lemma shortCurve_isElliptic [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortCurve K a b).IsElliptic := by
  let _ : (shortCurve K a b).IsShortNF := shortCurve_isShortNF K a b
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF]
  exact ((by norm_num : (-16 : K) ≠ 0).isUnit).mul hΔ.isUnit

abbrev R3 := MvPolynomial (Fin 3) K

def weierPoly : R3 K :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3 -
    MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C b * MvPolynomial.X 2 ^ 3

lemma weierPoly_isHomogeneous : (weierPoly K a b).IsHomogeneous 3 := by
  have hX (i : Fin 3) : (MvPolynomial.X (R := K) i).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K i
  have hX2 (i : Fin 3) : (MvPolynomial.X (R := K) i ^ 2).IsHomogeneous 2 :=
    (hX i).pow 2
  have hX3 (i : Fin 3) : (MvPolynomial.X (R := K) i ^ 3).IsHomogeneous 3 :=
    (hX i).pow 3
  have hC (c : K) : (MvPolynomial.C (σ := Fin 3) c).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3) c
  exact (((hX2 1).mul (hX 2)).sub (hX3 0)).sub
    ((((hC a).mul (hX 0)).mul (hX2 2))) |>.sub ((hC b).mul (hX3 2))

def weierIdeal : Ideal (R3 K) := Ideal.span {weierPoly K a b}

lemma weierIdeal_isHomogeneous :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
    (weierIdeal K a b).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) K) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  refine (Ideal.IsHomogeneous.iff_exists _ _).mpr
    ⟨{⟨weierPoly K a b, ⟨3, weierPoly_isHomogeneous K a b⟩⟩}, ?_⟩
  simp [weierIdeal]

abbrev CoordRing := R3 K ⧸ weierIdeal K a b

def mkC : R3 K →ₐ[K] CoordRing K a b :=
  Ideal.Quotient.mkₐ K (weierIdeal K a b)

def grading (n : ℕ) : Submodule K (CoordRing K a b) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) K n).map (mkC K a b).toLinearMap

private def qMap (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K n →+ grading K a b n where
  toFun p := ⟨mkC K a b p.1, ⟨p.1, p.2, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (mkC K a b))
  map_add' x y := Subtype.ext (map_add (mkC K a b) x.1 y.1)

private def decomposeCoord : CoordRing K a b → ⨁ n, grading K a b n :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  Quotient.lift
    (fun p : R3 K => DirectSum.map (qMap K a b)
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p))
    (fun p₁ p₂ h => by
      have hsub : p₁ - p₂ ∈ weierIdeal K a b := Ideal.Quotient.eq.mp (Quotient.sound h)
      ext n
      change (mkC K a b (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p₁ n) :
          CoordRing K a b) =
        mkC K a b (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p₂ n)
      rw [← sub_eq_zero, ← map_sub]
      change Ideal.Quotient.mk (weierIdeal K a b) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hcomp := (weierIdeal_isHomogeneous K a b).mem_iff.mp hsub n
      have hds : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) (p₁ - p₂) =
          DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p₁ -
            DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p₂ :=
        map_sub (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) K)) p₁ p₂
      rw [hds, DirectSum.sub_apply, Submodule.coe_sub] at hcomp
      exact hcomp)

instance gradedRingCoord : GradedRing (grading K a b) where
  one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) K, map_one (mkC K a b)⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, map_mul (mkC K a b) p q⟩
  decompose' := decomposeCoord K a b
  left_inv := by
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
    intro x
    induction x using Quotient.inductionOn' with
    | h p =>
      change DirectSum.coeAddMonoidHom (grading K a b)
        (DirectSum.map (qMap K a b)
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p)) = mkC K a b p
      have hcomp : (DirectSum.coeAddMonoidHom (grading K a b)).comp
          (DirectSum.map (qMap K a b)) =
          (mkC K a b).toAddMonoidHom.comp
            (DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule (Fin 3) K)) := by
        ext n y
        rfl
      have h1 := DFunLike.congr_fun hcomp
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p)
      have h2 : DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p) = p :=
        DirectSum.Decomposition.left_inv p
      exact h1.trans (by simp only [AddMonoidHom.comp_apply, h2]; rfl)
  right_inv := by
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
    intro d
    induction d using DirectSum.induction_on with
    | zero =>
      change decomposeCoord K a b 0 = 0
      change DirectSum.map (qMap K a b)
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) 0) = 0
      simp
    | of n y =>
      rcases y with ⟨_, ⟨p, hp, rfl⟩⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change DirectSum.map (qMap K a b)
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p) =
        DirectSum.of (fun n => grading K a b n) n ⟨mkC K a b p, ⟨p, hp, rfl⟩⟩
      rw [DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin 3) K) hp]
      simp [qMap]
    | add x y hx hy =>
      rw [map_add]
      have hadd : ∀ u v : CoordRing K a b,
          decomposeCoord K a b (u + v) = decomposeCoord K a b u + decomposeCoord K a b v := by
        intro u v
        induction u using Quotient.inductionOn' with
        | h p =>
          induction v using Quotient.inductionOn' with
          | h q =>
            change DirectSum.map (qMap K a b)
              (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) (p + q)) =
              DirectSum.map (qMap K a b)
                (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p) +
              DirectSum.map (qMap K a b)
                (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) q)
            rw [show DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) (p + q) =
                DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) p +
                DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) q from
              map_add (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) K)) p q,
              map_add]
      rw [hadd, hx, hy]

def zeroEquiv : K ≃+* grading K a b 0 := by
  have hinj : Function.Injective (fun c : K =>
      (⟨mkC K a b (MvPolynomial.C c), ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 3) c, rfl⟩⟩ :
        grading K a b 0)) := by
    intro c₁ c₂ h
    have hmem : MvPolynomial.C c₁ - MvPolynomial.C c₂ ∈ weierIdeal K a b :=
      Ideal.Quotient.eq.mp (congrArg Subtype.val h)
    rw [weierIdeal, Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) hg
    simp only [map_sub, MvPolynomial.eval_C, map_mul, map_pow, weierPoly, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      mul_zero, sub_self, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hsurj : Function.Surjective (fun c : K =>
      (⟨mkC K a b (MvPolynomial.C c), ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 3) c, rfl⟩⟩ :
        grading K a b 0)) := by
    rintro ⟨_, ⟨p, hp, rfl⟩⟩
    have hdeg : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    exact congrArg (mkC K a b) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg).symm
  exact
    { toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
      map_mul' := fun c₁ c₂ => Subtype.ext (by simp [map_mul])
      map_add' := fun c₁ c₂ => Subtype.ext (by simp [map_add]) }

def xS : CoordRing K a b := mkC K a b (MvPolynomial.X 0)
def yS : CoordRing K a b := mkC K a b (MvPolynomial.X 1)
def zS : CoordRing K a b := mkC K a b (MvPolynomial.X 2)

lemma xS_mem : xS K a b ∈ grading K a b 1 :=
  ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X K 0, rfl⟩

lemma yS_mem : yS K a b ∈ grading K a b 1 :=
  ⟨MvPolynomial.X 1, MvPolynomial.isHomogeneous_X K 1, rfl⟩

lemma zS_mem : zS K a b ∈ grading K a b 1 :=
  ⟨MvPolynomial.X 2, MvPolynomial.isHomogeneous_X K 2, rfl⟩

lemma weier_rel_S :
    yS K a b ^ 2 * zS K a b =
      xS K a b ^ 3 + mkC K a b (MvPolynomial.C a) * xS K a b * zS K a b ^ 2 +
        mkC K a b (MvPolynomial.C b) * zS K a b ^ 3 := by
  have h0 : mkC K a b (weierPoly K a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  unfold weierPoly at h0
  simp only [map_sub, map_mul, map_pow] at h0
  change yS K a b ^ 2 * zS K a b - xS K a b ^ 3 -
      mkC K a b (MvPolynomial.C a) * xS K a b * zS K a b ^ 2 -
      mkC K a b (MvPolynomial.C b) * zS K a b ^ 3 = 0 at h0
  linear_combination h0

lemma adjoin_xyz_eq_top :
    Algebra.adjoin (grading K a b 0) ({xS K a b, yS K a b, zS K a b} : Set (CoordRing K a b)) = ⊤ := by
  have hs : ∀ s : CoordRing K a b,
      s ∈ Algebra.adjoin (grading K a b 0) ({xS K a b, yS K a b, zS K a b} : Set (CoordRing K a b)) := by
    intro s
    induction s using Quotient.inductionOn' with
    | h p =>
      induction p using MvPolynomial.induction_on with
      | C c =>
        change mkC K a b (MvPolynomial.C c) ∈ _
        exact Subalgebra.algebraMap_mem _ (zeroEquiv K a b c)
      | add p q hp hq =>
        change mkC K a b (p + q) ∈ _
        rw [map_add]
        exact Subalgebra.add_mem _ hp hq
      | mul_X p i hp =>
        change mkC K a b (p * MvPolynomial.X i) ∈ _
        rw [map_mul]
        refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
        fin_cases i
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact eq_top_iff.mpr fun s _ => hs s

lemma finiteTypeCoord :
    Algebra.FiniteType (grading K a b 0) (CoordRing K a b) := by
  refine ⟨⟨{xS K a b, yS K a b, zS K a b}, ?_⟩⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using adjoin_xyz_eq_top K a b

def ellProj : Scheme.{0} :=
  AlgebraicGeometry.Proj (grading K a b)

def ellStruct : ellProj K a b ⟶ Spec (.of K) :=
  Proj.toSpecZero (grading K a b) ≫ Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom)

def ellOver : Over (Spec (.of K)) := Over.mk (ellStruct K a b)

lemma ellOver_isProper : IsProper (ellOver K a b).hom := by
  have : Algebra.FiniteType (grading K a b 0) (CoordRing K a b) := finiteTypeCoord K a b
  have : IsIso (Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom)) := by
    have : IsIso (CommRingCat.ofHom (zeroEquiv K a b).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (zeroEquiv K a b).bijective
    infer_instance
  change IsProper (Proj.toSpecZero (grading K a b) ≫
    Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom))
  infer_instance

lemma basicOpen_zS_sup_yS :
    Proj.basicOpen (grading K a b) (zS K a b) ⊔ Proj.basicOpen (grading K a b) (yS K a b) = ⊤ := by
  have hcov : ⨆ i : Fin 3, Proj.basicOpen (grading K a b) (![xS K a b, yS K a b, zS K a b] i) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' (grading K a b) ![xS K a b, yS K a b, zS K a b]
      (fun i => by fin_cases i <;> [exact ⟨1, xS_mem K a b⟩; exact ⟨1, yS_mem K a b⟩; exact ⟨1, zS_mem K a b⟩]) ?_
    have hr : Set.range ![xS K a b, yS K a b, zS K a b] = {xS K a b, yS K a b, zS K a b} := by
      ext u
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, eq_comm]
    rw [hr]
    exact adjoin_xyz_eq_top K a b
  have hxz : Proj.basicOpen (grading K a b) (xS K a b) ≤ Proj.basicOpen (grading K a b) (zS K a b) := by
    rw [← Proj.basicOpen_pow (grading K a b) (xS K a b) 3 (by decide)]
    refine Proj.basicOpen_mono (grading K a b) (zS K a b) (xS K a b ^ 3) ⟨
      yS K a b ^ 2 - mkC K a b (MvPolynomial.C a) * xS K a b * zS K a b -
        mkC K a b (MvPolynomial.C b) * zS K a b ^ 2, ?_⟩
    linear_combination -(weier_rel_S K a b)
  rw [eq_top_iff, ← hcov, iSup_le_iff]
  intro i
  fin_cases i
  · exact hxz.trans le_sup_left
  · exact le_sup_right
  · exact le_sup_left

/-! ### Two Explicit Affine Charts `AZ` and `AY` -/

abbrev AZ : Type := (shortCurve K a b).CoordinateRing

def xZ : AZ K a b := AdjoinRoot.of _ Polynomial.X
def yZ : AZ K a b := AdjoinRoot.root _

lemma yZ_sq :
    yZ K a b ^ 2 = xZ K a b ^ 3 + algebraMap K (AZ K a b) a * xZ K a b + algebraMap K (AZ K a b) b := by
  have hpoly : (shortCurve K a b).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [WeierstrassCurve.Affine.polynomial, shortCurve]
  have h : Polynomial.aeval (yZ K a b)
      (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)) = 0 := by
    rw [← hpoly, show yZ K a b = AdjoinRoot.root (shortCurve K a b).polynomial from rfl,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
  have hC : algebraMap (Polynomial K) (AZ K a b)
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) =
      xZ K a b ^ 3 + algebraMap K (AZ K a b) a * xZ K a b + algebraMap K (AZ K a b) b := by
    simp only [map_add, map_mul, map_pow]
    rfl
  rw [hC] at h
  exact sub_eq_zero.mp h

def polyY : Polynomial (Polynomial K) :=
  Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) * Polynomial.X +
    Polynomial.C (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X)

lemma polyY_monic : (polyY K a b).Monic := by
  unfold polyY
  rw [add_assoc]
  apply (Polynomial.monic_X_pow 3).add_of_left
  rw [Polynomial.degree_X_pow]
  compute_degree!

abbrev AY : Type := AdjoinRoot (polyY K a b)

def zY : AY K a b := AdjoinRoot.of _ Polynomial.X
def tY : AY K a b := AdjoinRoot.root _

lemma zY_eq :
    zY K a b = tY K a b ^ 3 + algebraMap K (AY K a b) a * tY K a b * zY K a b ^ 2 +
      algebraMap K (AY K a b) b * zY K a b ^ 3 := by
  have h : Polynomial.aeval (tY K a b)
      (Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X)) = 0 :=
    (AdjoinRoot.aeval_eq (polyY K a b)).trans (AdjoinRoot.mk_self)
  rw [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, Polynomial.aeval_C] at h
  have h1 : algebraMap (Polynomial K) (AY K a b) (Polynomial.C a * Polynomial.X ^ 2) =
      algebraMap K (AY K a b) a * zY K a b ^ 2 := by
    simp only [map_mul, map_pow]
    rfl
  have h2 : algebraMap (Polynomial K) (AY K a b) (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X) =
      algebraMap K (AY K a b) b * zY K a b ^ 3 - zY K a b := by
    simp only [map_sub, map_mul, map_pow]
    rfl
  rw [h1, h2] at h
  linear_combination -h

private lemma eval_homog_scale {R : Type*} [CommRing R] [Algebra K R]
    (p : R3 K) (d : ℕ) (hp : p.IsHomogeneous d) (v : Fin 3 → R) (u : R) :
    MvPolynomial.aeval (u • v) p = u ^ d * MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  rw [← hdeg]
  have hprod : ∏ i : Fin 3, (u • v) i ^ m i = u ^ m.degree * ∏ i : Fin 3, v i ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    exact (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
  rw [hprod]
  ring

lemma loc_mul_mk {R : Type*} [CommRing R] (s r : R) :
    algebraMap R (Localization.Away s) s *
      Localization.mk r (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) =
    algebraMap R (Localization.Away s) r := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

lemma loc_mk_mul {R : Type*} [CommRing R] (s r : R) :
    Localization.mk r (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) *
      algebraMap R (Localization.Away s) s =
    algebraMap R (Localization.Away s) r := by
  rw [mul_comm]
  exact loc_mul_mk s r

def evZ : CoordRing K a b →ₐ[K] AZ K a b :=
  let evZ0 : R3 K →ₐ[K] AZ K a b := MvPolynomial.aeval ![xZ K a b, yZ K a b, 1]
  have hevZ0 : evZ0 (weierPoly K a b) = 0 := by
    simp only [weierPoly, evZ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    linear_combination yZ_sq K a b
  Ideal.Quotient.liftₐ (weierIdeal K a b) evZ0 (fun p hp => by
    rw [weierIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨g, rfl⟩ := hp
    rw [map_mul, hevZ0, zero_mul])

lemma evZ_xS : evZ K a b (xS K a b) = xZ K a b := by
  change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.X 0) = _
  simp

lemma evZ_yS : evZ K a b (yS K a b) = yZ K a b := by
  change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.X 1) = _
  simp

lemma evZ_zS : evZ K a b (zS K a b) = 1 := by
  change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.X 2) = _
  simp

private def toAZ_loc : Localization.Away (zS K a b) →+* AZ K a b :=
  IsLocalization.Away.lift (zS K a b) (g := (evZ K a b).toRingHom)
    (by change IsUnit (evZ K a b (zS K a b)); rw [evZ_zS]; exact isUnit_one)

private lemma toAZ_loc_algebraMap (r : CoordRing K a b) :
    toAZ_loc K a b (algebraMap (CoordRing K a b) (Localization.Away (zS K a b)) r) =
      evZ K a b r :=
  IsLocalization.Away.lift_eq (zS K a b) _ r

def toAZHom : HomogeneousLocalization.Away (grading K a b) (zS K a b) →+* AZ K a b :=
  (toAZ_loc K a b).comp (algebraMap (HomogeneousLocalization.Away (grading K a b) (zS K a b))
    (Localization.Away (zS K a b)))

def isoZ : HomogeneousLocalization.Away (grading K a b) (zS K a b) ≃+* AZ K a b := by
  let zMem : Submonoid.powers (zS K a b) := ⟨zS K a b, Submonoid.mem_powers _⟩
  let uX : HomogeneousLocalization.Away (grading K a b) (zS K a b) :=
    HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩, zMem.2⟩
  let uY : HomogeneousLocalization.Away (grading K a b) (zS K a b) :=
    HomogeneousLocalization.mk ⟨1, ⟨yS K a b, yS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩, zMem.2⟩
  let cMap : K →+* HomogeneousLocalization.Away (grading K a b) (zS K a b) :=
    (HomogeneousLocalization.fromZeroRingHom (grading K a b) _).comp (zeroEquiv K a b).toRingHom
  let ιL : CoordRing K a b →+* Localization.Away (zS K a b) :=
    algebraMap (CoordRing K a b) (Localization.Away (zS K a b))
  have hrel : Polynomial.eval₂ (Polynomial.eval₂RingHom cMap uX) uY (shortCurve K a b).polynomial = 0 := by
    have hpoly : (shortCurve K a b).polynomial =
        Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      simp [WeierstrassCurve.Affine.polynomial, shortCurve]
    rw [hpoly]
    apply HomogeneousLocalization.val_injective
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      HomogeneousLocalization.val_sub, HomogeneousLocalization.val_add,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_zero]
    have hvalX : uX.val = Localization.mk (xS K a b) zMem := rfl
    have hvalY : uY.val = Localization.mk (yS K a b) zMem := rfl
    have hvalC (c : K) : (cMap c).val = ιL (mkC K a b (MvPolynomial.C c)) := by
      change Localization.mk (mkC K a b (MvPolynomial.C c)) 1 = _
      exact (Localization.mk_one_eq_algebraMap _).symm
    rw [hvalX, hvalY, hvalC a, hvalC b]
    have hz : ιL (zS K a b) * Localization.mk (xS K a b) zMem = ιL (xS K a b) :=
      loc_mul_mk (zS K a b) (xS K a b)
    have hy : ιL (zS K a b) * Localization.mk (yS K a b) zMem = ιL (yS K a b) :=
      loc_mul_mk (zS K a b) (yS K a b)
    have hu : IsUnit (ιL (zS K a b)) := IsLocalization.Away.algebraMap_isUnit (zS K a b)
    apply (hu.pow 3).mul_left_cancel
    rw [mul_zero]
    have hEq := congrArg ιL (weier_rel_S K a b)
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow] at hEq
    linear_combination hEq +
      (ιL (zS K a b) * Localization.mk (yS K a b) zMem + ιL (yS K a b)) * ιL (zS K a b) * hy -
      ((ιL (zS K a b) * Localization.mk (xS K a b) zMem) ^ 2 +
        (ιL (zS K a b) * Localization.mk (xS K a b) zMem) * ιL (xS K a b) + ιL (xS K a b) ^ 2 +
        ιL (mkC K a b (MvPolynomial.C a)) * ιL (zS K a b) ^ 2) * hz
  let ofAZ : AZ K a b →+* HomogeneousLocalization.Away (grading K a b) (zS K a b) :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom cMap uX) uY hrel
  have hofZ_x : ofAZ (xZ K a b) = uX := by
    change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = uX
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hofZ_y : ofAZ (yZ K a b) = uY := AdjoinRoot.lift_root hrel
  have hofZ_c (c : K) : ofAZ (algebraMap K (AZ K a b) c) = cMap c := by
    change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C c)) = cMap c
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  refine RingEquiv.ofRingHom (toAZHom K a b) ofAZ ?_ ?_
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change toAZHom K a b (ofAZ (algebraMap K (AZ K a b) c)) = algebraMap K (AZ K a b) c
        rw [hofZ_c]
        change toAZ_loc K a b (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
        rw [Localization.mk_one_eq_algebraMap, toAZ_loc_algebraMap]
        change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.C c) = _
        simp
      · change toAZHom K a b (ofAZ (xZ K a b)) = xZ K a b
        rw [hofZ_x]
        change toAZ_loc K a b (Localization.mk (xS K a b) zMem) = xZ K a b
        have heq := congrArg (toAZ_loc K a b) (loc_mk_mul (zS K a b) (xS K a b))
        rw [RingHom.map_mul, toAZ_loc_algebraMap, toAZ_loc_algebraMap, evZ_zS, mul_one, evZ_xS] at heq
        exact heq
    · change toAZHom K a b (ofAZ (yZ K a b)) = yZ K a b
      rw [hofZ_y]
      change toAZ_loc K a b (Localization.mk (yS K a b) zMem) = yZ K a b
      have heq := congrArg (toAZ_loc K a b) (loc_mk_mul (zS K a b) (yS K a b))
      rw [RingHom.map_mul, toAZ_loc_algebraMap, toAZ_loc_algebraMap, evZ_zS, mul_one, evZ_yS] at heq
      exact heq
  · apply RingHom.ext
    intro w
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective w
    change zS K a b ^ k = den at hk
    rcases hnum with ⟨p, hp, rfl⟩
    change ofAZ (toAZHom K a b (HomogeneousLocalization.mk ⟨d, ⟨mkC K a b p, _⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩)) = _
    by_cases hzk : zS K a b ^ k = 0
    · have hsub : Subsingleton (HomogeneousLocalization.Away (grading K a b) (zS K a b)) :=
        HomogeneousLocalization.subsingleton (grading K a b) ⟨k, hzk⟩
      exact hsub.elim _ _
    · have hdk : d = k := by
        have hmem_k : den ∈ grading K a b k := by
          rw [← hk]
          simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (zS_mem K a b)
        exact DirectSum.degree_eq_of_mem_mem (grading K a b) hden hmem_k (hk ▸ hzk)
      subst hdk
      apply HomogeneousLocalization.val_injective
      have hto : toAZHom K a b (HomogeneousLocalization.mk ⟨d, ⟨mkC K a b p, ⟨p, hp, rfl⟩⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
          evZ K a b (mkC K a b p) := by
        change toAZ_loc K a b (Localization.mk (mkC K a b p) ⟨den, ⟨d, hk⟩⟩) = evZ K a b (mkC K a b p)
        have hnum' : toAZ_loc K a b (ιL (mkC K a b p)) = evZ K a b (mkC K a b p) :=
          toAZ_loc_algebraMap K a b _
        have hden' : toAZ_loc K a b (ιL den) = 1 := by
          rw [toAZ_loc_algebraMap, ← hk, map_pow, evZ_zS, one_pow]
        have heq_den : toAZ_loc K a b (Localization.mk (mkC K a b p) ⟨den, ⟨d, hk⟩⟩) *
            toAZ_loc K a b (ιL den) = toAZ_loc K a b (ιL (mkC K a b p)) := by
          rw [← RingHom.map_mul]
          congr 1
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [mul_comm]⟩
        rw [hden', mul_one, hnum'] at heq_den
        exact heq_den
      rw [hto]
      let _ : Algebra K (Localization.Away (zS K a b)) :=
        (ιL.comp (algebraMap K (CoordRing K a b))).toAlgebra
      have hc_eq : (algebraMap (HomogeneousLocalization.Away (grading K a b) (zS K a b))
          (Localization.Away (zS K a b))).comp (ofAZ.comp (algebraMap K (AZ K a b))) =
          algebraMap K (Localization.Away (zS K a b)) := by
        ext c
        change (ofAZ (algebraMap K (AZ K a b) c)).val = ιL (mkC K a b (MvPolynomial.C c))
        rw [hofZ_c]
        exact (Localization.mk_one_eq_algebraMap _).symm
      have hval_eval : ∀ q : R3 K,
          (ofAZ (evZ K a b (mkC K a b q))).val = MvPolynomial.aeval ![uX.val, uY.val, 1] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          have h1 : evZ K a b (mkC K a b (MvPolynomial.C c)) = algebraMap K (AZ K a b) c := by
            change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.C c) = _
            simp
          rw [h1, MvPolynomial.aeval_C]
          exact RingHom.congr_fun hc_eq c
        | add q₁ q₂ h₁ h₂ =>
          rw [map_add, map_add, RingHom.map_add, HomogeneousLocalization.val_add, map_add, h₁, h₂]
        | mul_X q i hq =>
          rw [map_mul, map_mul, RingHom.map_mul, HomogeneousLocalization.val_mul, map_mul, hq]
          congr 1
          fin_cases i
          · change (ofAZ (evZ K a b (xS K a b))).val = _
            rw [evZ_xS, hofZ_x]; simp
          · change (ofAZ (evZ K a b (yS K a b))).val = _
            rw [evZ_yS, hofZ_y]; simp
          · change (ofAZ (evZ K a b (zS K a b))).val = _
            rw [evZ_zS, RingHom.map_one, HomogeneousLocalization.val_one]; simp
      rw [hval_eval p]
      have hu : IsUnit (ιL (zS K a b)) := IsLocalization.Away.algebraMap_isUnit (zS K a b)
      apply (hu.pow d).mul_left_cancel
      rw [← eval_homog_scale K p d hp ![uX.val, uY.val, 1] (ιL (zS K a b))]
      have hvec : (ιL (zS K a b)) • ![uX.val, uY.val, 1] =
          ![ιL (xS K a b), ιL (yS K a b), ιL (zS K a b)] := by
        funext i
        fin_cases i
        · exact loc_mul_mk (zS K a b) (xS K a b)
        · exact loc_mul_mk (zS K a b) (yS K a b)
        · simp
      rw [hvec]
      have hlhs : ∀ q : R3 K, MvPolynomial.aeval
          ![ιL (xS K a b), ιL (yS K a b), ιL (zS K a b)] q = ιL (mkC K a b q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          rfl
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, RingHom.map_add, h₁, h₂]
        | mul_X q i hq =>
          rw [map_mul, map_mul, RingHom.map_mul, hq]
          congr 1
          fin_cases i
          · exact (MvPolynomial.aeval_X _ 0).trans rfl
          · exact (MvPolynomial.aeval_X _ 1).trans rfl
          · exact (MvPolynomial.aeval_X _ 2).trans rfl
      rw [hlhs p]
      let denMem : Submonoid.powers (zS K a b) := ⟨den, ⟨d, hk⟩⟩
      change ιL (mkC K a b p) = ιL (zS K a b) ^ d * Localization.mk (mkC K a b p) denMem
      rw [← RingHom.map_pow, hk,
        show ιL (mkC K a b p) = Localization.mk (mkC K a b p) 1 from (Localization.mk_one_eq_algebraMap _).symm,
        show ιL den = Localization.mk den 1 from (Localization.mk_one_eq_algebraMap _).symm,
        Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [denMem]⟩

lemma isoZ_comm :
    (isoZ K a b).toRingHom.comp
      ((HomogeneousLocalization.fromZeroRingHom (grading K a b) _).comp (zeroEquiv K a b).toRingHom) =
      algebraMap K (AZ K a b) := by
  ext c
  change toAZ_loc K a b (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
  rw [Localization.mk_one_eq_algebraMap, toAZ_loc_algebraMap]
  change MvPolynomial.aeval ![xZ K a b, yZ K a b, 1] (MvPolynomial.C c) = _
  simp

lemma isoZ_uX :
    isoZ K a b (HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩,
      Submonoid.mem_powers _⟩) = xZ K a b := by
  let zMem : Submonoid.powers (zS K a b) := ⟨zS K a b, Submonoid.mem_powers _⟩
  change toAZ_loc K a b (Localization.mk (xS K a b) zMem) = xZ K a b
  have heq := congrArg (toAZ_loc K a b) (loc_mk_mul (zS K a b) (xS K a b))
  rw [RingHom.map_mul, toAZ_loc_algebraMap, toAZ_loc_algebraMap, evZ_zS, mul_one, evZ_xS] at heq
  exact heq

lemma isoZ_uY :
    isoZ K a b (HomogeneousLocalization.mk ⟨1, ⟨yS K a b, yS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩,
      Submonoid.mem_powers _⟩) = yZ K a b := by
  let zMem : Submonoid.powers (zS K a b) := ⟨zS K a b, Submonoid.mem_powers _⟩
  change toAZ_loc K a b (Localization.mk (yS K a b) zMem) = yZ K a b
  have heq := congrArg (toAZ_loc K a b) (loc_mk_mul (zS K a b) (yS K a b))
  rw [RingHom.map_mul, toAZ_loc_algebraMap, toAZ_loc_algebraMap, evZ_zS, mul_one, evZ_yS] at heq
  exact heq

def evY : CoordRing K a b →ₐ[K] AY K a b :=
  let evY0 : R3 K →ₐ[K] AY K a b := MvPolynomial.aeval ![tY K a b, 1, zY K a b]
  have hevY0 : evY0 (weierPoly K a b) = 0 := by
    simp only [weierPoly, evY0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, one_mul]
    linear_combination zY_eq K a b
  Ideal.Quotient.liftₐ (weierIdeal K a b) evY0 (fun p hp => by
    rw [weierIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨g, rfl⟩ := hp
    rw [map_mul, hevY0, zero_mul])

lemma evY_xS : evY K a b (xS K a b) = tY K a b := by
  change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.X 0) = _
  simp

lemma evY_yS : evY K a b (yS K a b) = 1 := by
  change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.X 1) = _
  simp

lemma evY_zS : evY K a b (zS K a b) = zY K a b := by
  change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.X 2) = _
  simp

private def toAY_loc : Localization.Away (yS K a b) →+* AY K a b :=
  IsLocalization.Away.lift (yS K a b) (g := (evY K a b).toRingHom)
    (by change IsUnit (evY K a b (yS K a b)); rw [evY_yS]; exact isUnit_one)

private lemma toAY_loc_algebraMap (r : CoordRing K a b) :
    toAY_loc K a b (algebraMap (CoordRing K a b) (Localization.Away (yS K a b)) r) =
      evY K a b r :=
  IsLocalization.Away.lift_eq (yS K a b) _ r

def toAYHom : HomogeneousLocalization.Away (grading K a b) (yS K a b) →+* AY K a b :=
  (toAY_loc K a b).comp (algebraMap (HomogeneousLocalization.Away (grading K a b) (yS K a b))
    (Localization.Away (yS K a b)))

def isoY : HomogeneousLocalization.Away (grading K a b) (yS K a b) ≃+* AY K a b := by
  let yMem : Submonoid.powers (yS K a b) := ⟨yS K a b, Submonoid.mem_powers _⟩
  let vT : HomogeneousLocalization.Away (grading K a b) (yS K a b) :=
    HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩, yMem.2⟩
  let vZ : HomogeneousLocalization.Away (grading K a b) (yS K a b) :=
    HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩, yMem.2⟩
  let cMap : K →+* HomogeneousLocalization.Away (grading K a b) (yS K a b) :=
    (HomogeneousLocalization.fromZeroRingHom (grading K a b) _).comp (zeroEquiv K a b).toRingHom
  let ιL : CoordRing K a b →+* Localization.Away (yS K a b) :=
    algebraMap (CoordRing K a b) (Localization.Away (yS K a b))
  have hrel : Polynomial.eval₂ (Polynomial.eval₂RingHom cMap vZ) vT (polyY K a b) = 0 := by
    unfold polyY
    apply HomogeneousLocalization.val_injective
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      HomogeneousLocalization.val_sub, HomogeneousLocalization.val_add,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_zero]
    have hvalT : vT.val = Localization.mk (xS K a b) yMem := rfl
    have hvalZ : vZ.val = Localization.mk (zS K a b) yMem := rfl
    have hvalC (c : K) : (cMap c).val = ιL (mkC K a b (MvPolynomial.C c)) := by
      change Localization.mk (mkC K a b (MvPolynomial.C c)) 1 = _
      exact (Localization.mk_one_eq_algebraMap _).symm
    rw [hvalT, hvalZ, hvalC a, hvalC b]
    have hx : ιL (yS K a b) * Localization.mk (xS K a b) yMem = ιL (xS K a b) :=
      loc_mul_mk (yS K a b) (xS K a b)
    have hz : ιL (yS K a b) * Localization.mk (zS K a b) yMem = ιL (zS K a b) :=
      loc_mul_mk (yS K a b) (zS K a b)
    have hu : IsUnit (ιL (yS K a b)) := IsLocalization.Away.algebraMap_isUnit (yS K a b)
    apply (hu.pow 3).mul_left_cancel
    rw [mul_zero]
    have hEq := congrArg ιL (weier_rel_S K a b)
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow] at hEq
    linear_combination -hEq +
      ((ιL (yS K a b) * Localization.mk (xS K a b) yMem) ^ 2 +
        (ιL (yS K a b) * Localization.mk (xS K a b) yMem) * ιL (xS K a b) + ιL (xS K a b) ^ 2 +
        ιL (mkC K a b (MvPolynomial.C a)) * (ιL (yS K a b) * Localization.mk (zS K a b) yMem) ^ 2) * hx +
      (ιL (mkC K a b (MvPolynomial.C a)) * ιL (xS K a b) *
          (ιL (yS K a b) * Localization.mk (zS K a b) yMem + ιL (zS K a b)) +
        ιL (mkC K a b (MvPolynomial.C b)) *
          ((ιL (yS K a b) * Localization.mk (zS K a b) yMem) ^ 2 +
            (ιL (yS K a b) * Localization.mk (zS K a b) yMem) * ιL (zS K a b) + ιL (zS K a b) ^ 2) -
        ιL (yS K a b) ^ 2) * hz
  let ofAY : AY K a b →+* HomogeneousLocalization.Away (grading K a b) (yS K a b) :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom cMap vZ) vT hrel
  have hofY_z : ofAY (zY K a b) = vZ := by
    change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = vZ
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hofY_t : ofAY (tY K a b) = vT := AdjoinRoot.lift_root hrel
  have hofY_c (c : K) : ofAY (algebraMap K (AY K a b) c) = cMap c := by
    change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C c)) = cMap c
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  refine RingEquiv.ofRingHom (toAYHom K a b) ofAY ?_ ?_
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change toAYHom K a b (ofAY (algebraMap K (AY K a b) c)) = algebraMap K (AY K a b) c
        rw [hofY_c]
        change toAY_loc K a b (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
        rw [Localization.mk_one_eq_algebraMap, toAY_loc_algebraMap]
        change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.C c) = _
        simp
      · change toAYHom K a b (ofAY (zY K a b)) = zY K a b
        rw [hofY_z]
        change toAY_loc K a b (Localization.mk (zS K a b) yMem) = zY K a b
        have heq := congrArg (toAY_loc K a b) (loc_mk_mul (yS K a b) (zS K a b))
        rw [RingHom.map_mul, toAY_loc_algebraMap, toAY_loc_algebraMap, evY_yS, mul_one, evY_zS] at heq
        exact heq
    · change toAYHom K a b (ofAY (tY K a b)) = tY K a b
      rw [hofY_t]
      change toAY_loc K a b (Localization.mk (xS K a b) yMem) = tY K a b
      have heq := congrArg (toAY_loc K a b) (loc_mk_mul (yS K a b) (xS K a b))
      rw [RingHom.map_mul, toAY_loc_algebraMap, toAY_loc_algebraMap, evY_yS, mul_one, evY_xS] at heq
      exact heq
  · apply RingHom.ext
    intro w
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective w
    change yS K a b ^ k = den at hk
    rcases hnum with ⟨p, hp, rfl⟩
    change ofAY (toAYHom K a b (HomogeneousLocalization.mk ⟨d, ⟨mkC K a b p, _⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩)) = _
    by_cases hyk : yS K a b ^ k = 0
    · have hsub : Subsingleton (HomogeneousLocalization.Away (grading K a b) (yS K a b)) :=
        HomogeneousLocalization.subsingleton (grading K a b) ⟨k, hyk⟩
      exact hsub.elim _ _
    · have hdk : d = k := by
        have hmem_k : den ∈ grading K a b k := by
          rw [← hk]
          simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (yS_mem K a b)
        exact DirectSum.degree_eq_of_mem_mem (grading K a b) hden hmem_k (hk ▸ hyk)
      subst hdk
      apply HomogeneousLocalization.val_injective
      have hto : toAYHom K a b (HomogeneousLocalization.mk ⟨d, ⟨mkC K a b p, ⟨p, hp, rfl⟩⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
          evY K a b (mkC K a b p) := by
        change toAY_loc K a b (Localization.mk (mkC K a b p) ⟨den, ⟨d, hk⟩⟩) = evY K a b (mkC K a b p)
        have hnum' : toAY_loc K a b (ιL (mkC K a b p)) = evY K a b (mkC K a b p) :=
          toAY_loc_algebraMap K a b _
        have hden' : toAY_loc K a b (ιL den) = 1 := by
          rw [toAY_loc_algebraMap, ← hk, map_pow, evY_yS, one_pow]
        have heq_den : toAY_loc K a b (Localization.mk (mkC K a b p) ⟨den, ⟨d, hk⟩⟩) *
            toAY_loc K a b (ιL den) = toAY_loc K a b (ιL (mkC K a b p)) := by
          rw [← RingHom.map_mul]
          congr 1
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [mul_comm]⟩
        rw [hden', mul_one, hnum'] at heq_den
        exact heq_den
      rw [hto]
      let _ : Algebra K (Localization.Away (yS K a b)) :=
        (ιL.comp (algebraMap K (CoordRing K a b))).toAlgebra
      have hc_eq : (algebraMap (HomogeneousLocalization.Away (grading K a b) (yS K a b))
          (Localization.Away (yS K a b))).comp (ofAY.comp (algebraMap K (AY K a b))) =
          algebraMap K (Localization.Away (yS K a b)) := by
        ext c
        change (ofAY (algebraMap K (AY K a b) c)).val = ιL (mkC K a b (MvPolynomial.C c))
        rw [hofY_c]
        exact (Localization.mk_one_eq_algebraMap _).symm
      have hval_eval : ∀ q : R3 K,
          (ofAY (evY K a b (mkC K a b q))).val = MvPolynomial.aeval ![vT.val, 1, vZ.val] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          have h1 : evY K a b (mkC K a b (MvPolynomial.C c)) = algebraMap K (AY K a b) c := by
            change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.C c) = _
            simp
          rw [h1, MvPolynomial.aeval_C]
          exact RingHom.congr_fun hc_eq c
        | add q₁ q₂ h₁ h₂ =>
          rw [map_add, map_add, RingHom.map_add, HomogeneousLocalization.val_add, map_add, h₁, h₂]
        | mul_X q i hq =>
          rw [map_mul, map_mul, RingHom.map_mul, HomogeneousLocalization.val_mul, map_mul, hq]
          congr 1
          fin_cases i
          · change (ofAY (evY K a b (xS K a b))).val = _
            rw [evY_xS, hofY_t]; simp
          · change (ofAY (evY K a b (yS K a b))).val = _
            rw [evY_yS, RingHom.map_one, HomogeneousLocalization.val_one]; simp
          · change (ofAY (evY K a b (zS K a b))).val = _
            rw [evY_zS, hofY_z]; simp
      rw [hval_eval p]
      have hu : IsUnit (ιL (yS K a b)) := IsLocalization.Away.algebraMap_isUnit (yS K a b)
      apply (hu.pow d).mul_left_cancel
      rw [← eval_homog_scale K p d hp ![vT.val, 1, vZ.val] (ιL (yS K a b))]
      have hvec : (ιL (yS K a b)) • ![vT.val, 1, vZ.val] =
          ![ιL (xS K a b), ιL (yS K a b), ιL (zS K a b)] := by
        funext i
        fin_cases i
        · exact loc_mul_mk (yS K a b) (xS K a b)
        · simp
        · exact loc_mul_mk (yS K a b) (zS K a b)
      rw [hvec]
      have hlhs : ∀ q : R3 K, MvPolynomial.aeval
          ![ιL (xS K a b), ιL (yS K a b), ιL (zS K a b)] q = ιL (mkC K a b q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          rfl
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, RingHom.map_add, h₁, h₂]
        | mul_X q i hq =>
          rw [map_mul, map_mul, RingHom.map_mul, hq]
          congr 1
          fin_cases i
          · exact (MvPolynomial.aeval_X _ 0).trans rfl
          · exact (MvPolynomial.aeval_X _ 1).trans rfl
          · exact (MvPolynomial.aeval_X _ 2).trans rfl
      rw [hlhs p]
      let denMem : Submonoid.powers (yS K a b) := ⟨den, ⟨d, hk⟩⟩
      change ιL (mkC K a b p) = ιL (yS K a b) ^ d * Localization.mk (mkC K a b p) denMem
      rw [← RingHom.map_pow, hk,
        show ιL (mkC K a b p) = Localization.mk (mkC K a b p) 1 from (Localization.mk_one_eq_algebraMap _).symm,
        show ιL den = Localization.mk den 1 from (Localization.mk_one_eq_algebraMap _).symm,
        Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [denMem]⟩

lemma isoY_comm :
    (isoY K a b).toRingHom.comp
      ((HomogeneousLocalization.fromZeroRingHom (grading K a b) _).comp (zeroEquiv K a b).toRingHom) =
      algebraMap K (AY K a b) := by
  ext c
  change toAY_loc K a b (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
  rw [Localization.mk_one_eq_algebraMap, toAY_loc_algebraMap]
  change MvPolynomial.aeval ![tY K a b, 1, zY K a b] (MvPolynomial.C c) = _
  simp

lemma isoY_vT :
    isoY K a b (HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩,
      Submonoid.mem_powers _⟩) = tY K a b := by
  let yMem : Submonoid.powers (yS K a b) := ⟨yS K a b, Submonoid.mem_powers _⟩
  change toAY_loc K a b (Localization.mk (xS K a b) yMem) = tY K a b
  have heq := congrArg (toAY_loc K a b) (loc_mk_mul (yS K a b) (xS K a b))
  rw [RingHom.map_mul, toAY_loc_algebraMap, toAY_loc_algebraMap, evY_yS, mul_one, evY_xS] at heq
  exact heq

lemma isoY_vZ :
    isoY K a b (HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩,
      Submonoid.mem_powers _⟩) = zY K a b := by
  let yMem : Submonoid.powers (yS K a b) := ⟨yS K a b, Submonoid.mem_powers _⟩
  change toAY_loc K a b (Localization.mk (zS K a b) yMem) = zY K a b
  have heq := congrArg (toAY_loc K a b) (loc_mk_mul (yS K a b) (zS K a b))
  rw [RingHom.map_mul, toAY_loc_algebraMap, toAY_loc_algebraMap, evY_yS, mul_one, evY_zS] at heq
  exact heq

/-! ### Open Immersions of the Two Charts, Overlap Compatibility, and Geometric Integrality -/

def chartImmZ : SAV.spec K (AZ K a b) ⟶ ellOver K a b :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (isoZ K a b).toRingHom) ≫
      Proj.awayι (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one)
    (by
      change (Spec.map (CommRingCat.ofHom (isoZ K a b).toRingHom) ≫
        Proj.awayι (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one) ≫
        (Proj.toSpecZero (grading K a b) ≫ Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (AZ K a b)))
      rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (isoZ_comm K a b))

def chartImmY : SAV.spec K (AY K a b) ⟶ ellOver K a b :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
      Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one)
    (by
      change (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
        Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one) ≫
        (Proj.toSpecZero (grading K a b) ≫ Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (AY K a b)))
      rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (isoY_comm K a b))

instance isOpenImmersion_chartImmZ : IsOpenImmersion (chartImmZ K a b).left := by
  have : IsIso (CommRingCat.ofHom (isoZ K a b).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (isoZ K a b).bijective
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (isoZ K a b).toRingHom) ≫
    ((Proj.basicOpenIsoSpec (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one).inv ≫
      (Proj.basicOpen (grading K a b) (zS K a b)).ι))
  exact IsOpenImmersion.comp _ _

instance isOpenImmersion_chartImmY : IsOpenImmersion (chartImmY K a b).left := by
  have : IsIso (CommRingCat.ofHom (isoY K a b).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (isoY K a b).bijective
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
    ((Proj.basicOpenIsoSpec (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one).inv ≫
      (Proj.basicOpen (grading K a b) (yS K a b)).ι))
  exact IsOpenImmersion.comp _ _

lemma opensRange_chartImmZ :
    (chartImmZ K a b).left.opensRange = Proj.basicOpen (grading K a b) (zS K a b) := by
  have : IsIso (CommRingCat.ofHom (isoZ K a b).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (isoZ K a b).bijective
  have : IsOpenImmersion (Proj.awayι (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one) := by
    change IsOpenImmersion ((Proj.basicOpenIsoSpec (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one).inv ≫
      (Proj.basicOpen (grading K a b) (zS K a b)).ι)
    exact IsOpenImmersion.comp _ _
  change (Spec.map (CommRingCat.ofHom (isoZ K a b).toRingHom) ≫
    Proj.awayι (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one).opensRange = _
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma opensRange_chartImmY :
    (chartImmY K a b).left.opensRange = Proj.basicOpen (grading K a b) (yS K a b) := by
  have : IsIso (CommRingCat.ofHom (isoY K a b).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (isoY K a b).bijective
  have : IsOpenImmersion (Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one) := by
    change IsOpenImmersion ((Proj.basicOpenIsoSpec (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one).inv ≫
      (Proj.basicOpen (grading K a b) (yS K a b)).ι)
    exact IsOpenImmersion.comp _ _
  change (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
    Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one).opensRange = _
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma chartImmZ_eq_chartImmY {R : Type} [CommRing R] [Algebra K R]
    (fZ : AZ K a b →ₐ[K] R) (fY : AY K a b →ₐ[K] R)
    (hzy : fY (zY K a b) * fZ (yZ K a b) = 1)
    (htx : fY (tY K a b) * fZ (yZ K a b) = fZ (xZ K a b)) :
    SAV.specMap fZ ≫ chartImmZ K a b = SAV.specMap fY ≫ chartImmY K a b := by
  let ψ0 : R3 K →ₐ[K] R := MvPolynomial.aeval ![fZ (xZ K a b), fZ (yZ K a b), 1]
  have hψ0 : ψ0 (weierPoly K a b) = 0 := by
    simp only [weierPoly, ψ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    have hEq := congrArg fZ (yZ_sq K a b)
    simp only [map_add, map_mul, map_pow, AlgHom.commutes] at hEq
    linear_combination hEq
  let ψ : CoordRing K a b →ₐ[K] R :=
    Ideal.Quotient.liftₐ (weierIdeal K a b) ψ0 (fun p hp => by
      rw [weierIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨g, rfl⟩ := hp
      rw [map_mul, hψ0, zero_mul])
  have hψ_x : ψ (xS K a b) = fZ (xZ K a b) := by
    change ψ0 (MvPolynomial.X 0) = _; simp [ψ0]
  have hψ_y : ψ (yS K a b) = fZ (yZ K a b) := by
    change ψ0 (MvPolynomial.X 1) = _; simp [ψ0]
  have hψ_z : ψ (zS K a b) = 1 := by
    change ψ0 (MvPolynomial.X 2) = 1; simp [ψ0]
  have hu_y : IsUnit (fZ (yZ K a b)) :=
    IsUnit.of_mul_eq_one (fY (zY K a b)) (by rw [mul_comm]; exact hzy)
  have hu_zy : IsUnit (ψ.toRingHom (zS K a b * yS K a b)) := by
    change IsUnit (ψ (zS K a b * yS K a b))
    rw [map_mul, hψ_z, one_mul, hψ_y]
    exact hu_y
  let ψ_loc : Localization.Away (zS K a b * yS K a b) →+* R :=
    IsLocalization.Away.lift (zS K a b * yS K a b) hu_zy
  let ψ_zy : HomogeneousLocalization.Away (grading K a b) (zS K a b * yS K a b) →+* R :=
    ψ_loc.comp (algebraMap _ _)
  have hz1 : zS K a b ^ 1 ∈ grading K a b 1 := by rw [pow_one]; exact zS_mem K a b
  have hy1 : yS K a b ^ 1 ∈ grading K a b 1 := by rw [pow_one]; exact yS_mem K a b
  have hL : ψ_zy.comp (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl) =
      fZ.toRingHom.comp (isoZ K a b).toRingHom := by
    have hcomp : (ψ_zy.comp (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl)).comp
        (isoZ K a b).symm.toRingHom = fZ.toRingHom := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl
            ((isoZ K a b).symm (algebraMap K (AZ K a b) c))) = fZ (algebraMap K (AZ K a b) c)
          have h1 : (isoZ K a b).symm (algebraMap K (AZ K a b) c) =
              HomogeneousLocalization.fromZeroRingHom (grading K a b) _ (zeroEquiv K a b c) := by
            apply (isoZ K a b).injective
            rw [(isoZ K a b).apply_symm_apply]
            exact (RingHom.congr_fun (isoZ_comm K a b) c).symm
          rw [h1, HomogeneousLocalization.awayMap_fromZeroRingHom]
          change ψ_loc (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
          rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
          change ψ0 (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C, AlgHom.commutes]
        · change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl
            ((isoZ K a b).symm (xZ K a b))) = fZ (xZ K a b)
          have hmem_z1 : zS K a b ^ 1 ∈ Submonoid.powers (zS K a b) := ⟨1, rfl⟩
          have h1 : (isoZ K a b).symm (xZ K a b) =
              HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨zS K a b ^ 1, hz1⟩, hmem_z1⟩ := by
            apply (isoZ K a b).injective
            rw [(isoZ K a b).apply_symm_apply]
            have hmk : HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨zS K a b ^ 1, hz1⟩, hmem_z1⟩ =
                HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩,
                  Submonoid.mem_powers _⟩ :=
              HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
            rw [hmk]
            exact (isoZ_uX K a b).symm
          rw [h1]
          change ψ_loc (HomogeneousLocalization.val
            (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl _)) = fZ (xZ K a b)
          rw [HomogeneousLocalization.val_awayMap_mk]
          have hmul := congrArg ψ_loc (loc_mk_mul (zS K a b * yS K a b) (xS K a b * yS K a b))
          rw [RingHom.map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hmul
          change ψ_loc (Localization.mk (xS K a b * yS K a b) _) * ψ (zS K a b * yS K a b) =
            ψ (xS K a b * yS K a b) at hmul
          rw [map_mul, map_mul, hψ_z, one_mul, hψ_x, hψ_y] at hmul
          exact hu_y.mul_right_cancel (by simpa [pow_one] using hmul)
      · change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl
          ((isoZ K a b).symm (yZ K a b))) = fZ (yZ K a b)
        have hmem_z1 : zS K a b ^ 1 ∈ Submonoid.powers (zS K a b) := ⟨1, rfl⟩
        have h1 : (isoZ K a b).symm (yZ K a b) =
            HomogeneousLocalization.mk ⟨1, ⟨yS K a b, yS_mem K a b⟩, ⟨zS K a b ^ 1, hz1⟩, hmem_z1⟩ := by
          apply (isoZ K a b).injective
          rw [(isoZ K a b).apply_symm_apply]
          have hmk : HomogeneousLocalization.mk ⟨1, ⟨yS K a b, yS_mem K a b⟩, ⟨zS K a b ^ 1, hz1⟩, hmem_z1⟩ =
              HomogeneousLocalization.mk ⟨1, ⟨yS K a b, yS_mem K a b⟩, ⟨zS K a b, zS_mem K a b⟩,
                Submonoid.mem_powers _⟩ :=
            HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
          rw [hmk]
          exact (isoZ_uY K a b).symm
        rw [h1]
        change ψ_loc (HomogeneousLocalization.val
          (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl _)) = fZ (yZ K a b)
        rw [HomogeneousLocalization.val_awayMap_mk]
        have hmul := congrArg ψ_loc (loc_mk_mul (zS K a b * yS K a b) (yS K a b * yS K a b))
        rw [RingHom.map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hmul
        change ψ_loc (Localization.mk (yS K a b * yS K a b) _) * ψ (zS K a b * yS K a b) =
          ψ (yS K a b * yS K a b) at hmul
        rw [map_mul, map_mul, hψ_z, one_mul, hψ_y] at hmul
        exact hu_y.mul_right_cancel (by simpa [pow_one] using hmul)
    ext u
    have := RingHom.congr_fun hcomp (isoZ K a b u)
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply] using this
  have hR : ψ_zy.comp (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)) =
      fY.toRingHom.comp (isoY K a b).toRingHom := by
    have hcomp : (ψ_zy.comp (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _))).comp
        (isoY K a b).symm.toRingHom = fY.toRingHom := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)
            ((isoY K a b).symm (algebraMap K (AY K a b) c))) = fY (algebraMap K (AY K a b) c)
          have h1 : (isoY K a b).symm (algebraMap K (AY K a b) c) =
              HomogeneousLocalization.fromZeroRingHom (grading K a b) _ (zeroEquiv K a b c) := by
            apply (isoY K a b).injective
            rw [(isoY K a b).apply_symm_apply]
            exact (RingHom.congr_fun (isoY_comm K a b) c).symm
          rw [h1, HomogeneousLocalization.awayMap_fromZeroRingHom]
          change ψ_loc (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = _
          rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
          change ψ0 (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C, AlgHom.commutes]
        · change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)
            ((isoY K a b).symm (zY K a b))) = fY (zY K a b)
          have hmem_y1 : yS K a b ^ 1 ∈ Submonoid.powers (yS K a b) := ⟨1, rfl⟩
          have h1 : (isoY K a b).symm (zY K a b) =
              HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b ^ 1, hy1⟩, hmem_y1⟩ := by
            apply (isoY K a b).injective
            rw [(isoY K a b).apply_symm_apply]
            have hmk : HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b ^ 1, hy1⟩, hmem_y1⟩ =
                HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩,
                  Submonoid.mem_powers _⟩ :=
              HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
            rw [hmk]
            exact (isoY_vZ K a b).symm
          rw [h1]
          change ψ_loc (HomogeneousLocalization.val
            (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _) _)) = fY (zY K a b)
          rw [HomogeneousLocalization.val_awayMap_mk]
          have hmul := congrArg ψ_loc (loc_mk_mul (zS K a b * yS K a b) (zS K a b * zS K a b))
          rw [RingHom.map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hmul
          change ψ_loc (Localization.mk (zS K a b * zS K a b) _) * ψ (zS K a b * yS K a b) =
            ψ (zS K a b * zS K a b) at hmul
          rw [map_mul, map_mul, hψ_z, one_mul, hψ_y] at hmul
          exact hu_y.mul_right_cancel (by simpa [pow_one, hzy] using hmul)
      · change ψ_zy (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)
          ((isoY K a b).symm (tY K a b))) = fY (tY K a b)
        have hmem_y1 : yS K a b ^ 1 ∈ Submonoid.powers (yS K a b) := ⟨1, rfl⟩
        have h1 : (isoY K a b).symm (tY K a b) =
            HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨yS K a b ^ 1, hy1⟩, hmem_y1⟩ := by
          apply (isoY K a b).injective
          rw [(isoY K a b).apply_symm_apply]
          have hmk : HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨yS K a b ^ 1, hy1⟩, hmem_y1⟩ =
              HomogeneousLocalization.mk ⟨1, ⟨xS K a b, xS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩,
                Submonoid.mem_powers _⟩ :=
            HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
          rw [hmk]
          exact (isoY_vT K a b).symm
        rw [h1]
        change ψ_loc (HomogeneousLocalization.val
          (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _) _)) = fY (tY K a b)
        rw [HomogeneousLocalization.val_awayMap_mk]
        have hmul := congrArg ψ_loc (loc_mk_mul (zS K a b * yS K a b) (xS K a b * zS K a b))
        rw [RingHom.map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hmul
        change ψ_loc (Localization.mk (xS K a b * zS K a b) _) * ψ (zS K a b * yS K a b) =
          ψ (xS K a b * zS K a b) at hmul
        rw [map_mul, map_mul, hψ_z, one_mul, mul_one, hψ_x, hψ_y] at hmul
        exact hu_y.mul_right_cancel (by simpa [pow_one, htx] using hmul)
    ext u
    have := RingHom.congr_fun hcomp (isoY K a b u)
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply] using this
  ext1
  change Spec.map (CommRingCat.ofHom fZ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (isoZ K a b).toRingHom) ≫
        Proj.awayι (grading K a b) (zS K a b) (zS_mem K a b) zero_lt_one) =
    Spec.map (CommRingCat.ofHom fY.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
        Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one)
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  have h1 : CommRingCat.ofHom (isoZ K a b).toRingHom ≫ CommRingCat.ofHom fZ.toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (grading K a b) (yS_mem K a b) rfl) ≫
        CommRingCat.ofHom ψ_zy := CommRingCat.hom_ext hL.symm
  have h2 : CommRingCat.ofHom (isoY K a b).toRingHom ≫ CommRingCat.ofHom fY.toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)) ≫
        CommRingCat.ofHom ψ_zy := CommRingCat.hom_ext hR.symm
  rw [h1, h2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma yZ_ne_zero (L : Type) [Field L] (a' b' : L) : yZ L a' b' ≠ 0 := by
  let pb := AdjoinRoot.powerBasis' (shortCurve L a' b').monic_polynomial
  have hdim : 1 < pb.dim := by
    change 1 < (AdjoinRoot.powerBasis' (shortCurve L a' b').monic_polynomial).dim
    rw [AdjoinRoot.powerBasis'_dim, WeierstrassCurve.Affine.natDegree_polynomial]
    omega
  have hne := pb.basis.ne_zero ⟨1, hdim⟩
  rw [PowerBasis.coe_basis] at hne
  dsimp only at hne
  rw [pow_one] at hne
  exact hne

lemma zY_regular (L : Type) [Field L] (a' b' : L) (r : AY L a' b')
    (hr : zY L a' b' * r = 0) : r = 0 := by
  let pb := AdjoinRoot.powerBasis' (polyY_monic L a' b')
  have : Module.Free (Polynomial L) (AY L a' b') := Module.Free.of_basis pb.basis
  have hsmul : (Polynomial.X : Polynomial L) • r = 0 := by
    rw [Algebra.smul_def]
    exact hr
  exact (smul_eq_zero.mp hsmul).resolve_left Polynomial.X_ne_zero

lemma instIsDomainAY (L : Type) [Field L] (a' b' : L) : IsDomain (AY L a' b') := by
  have hAZ_dom : IsDomain (AZ L a' b') := inferInstance
  have hyZ_nzd : Submonoid.powers (yZ L a' b') ≤ nonZeroDivisors (AZ L a' b') := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n (yZ_ne_zero L a' b')
  have hLocAZ_dom : IsDomain (Localization.Away (yZ L a' b')) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (yZ L a' b')) hyZ_nzd
  have hzY_nzd : Submonoid.powers (zY L a' b') ≤ nonZeroDivisors (AY L a' b') := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero =>
      change (1 : AY L a' b') ∈ nonZeroDivisors (AY L a' b')
      exact one_mem _
    | succ k hk =>
      change zY L a' b' ^ (k + 1) ∈ nonZeroDivisors (AY L a' b')
      rw [pow_succ']
      exact Submonoid.mul_mem _ (by
        rw [mem_nonZeroDivisors_iff]
        exact ⟨fun x hx => zY_regular L a' b' x hx,
          fun x hx => zY_regular L a' b' x (by rw [mul_comm]; exact hx)⟩) hk
  have hinj_alg : Function.Injective (algebraMap (AY L a' b') (Localization.Away (zY L a' b'))) :=
    IsLocalization.injective (Localization.Away (zY L a' b')) hzY_nzd
  let yMem : Submonoid.powers (yZ L a' b') := ⟨yZ L a' b', Submonoid.mem_powers _⟩
  let zMem : Submonoid.powers (zY L a' b') := ⟨zY L a' b', Submonoid.mem_powers _⟩
  let ιZ : AZ L a' b' →+* Localization.Away (yZ L a' b') := algebraMap _ _
  let ιY : AY L a' b' →+* Localization.Away (zY L a' b') := algebraMap _ _
  let uZ_in_AZ : Localization.Away (yZ L a' b') := Localization.mk 1 yMem
  let uT_in_AZ : Localization.Away (yZ L a' b') := Localization.mk (xZ L a' b') yMem
  have hrel_f : Polynomial.eval₂
      (Polynomial.eval₂RingHom (ιZ.comp (algebraMap L (AZ L a' b'))) uZ_in_AZ)
      uT_in_AZ (polyY L a' b') = 0 := by
    unfold polyY
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      RingHom.comp_apply]
    have h1 : ιZ (yZ L a' b') * uZ_in_AZ = 1 :=
      (loc_mul_mk (yZ L a' b') 1).trans (RingHom.map_one ιZ)
    have h2 : ιZ (yZ L a' b') * uT_in_AZ = ιZ (xZ L a' b') :=
      loc_mul_mk (yZ L a' b') (xZ L a' b')
    have hu : IsUnit (ιZ (yZ L a' b')) := IsLocalization.Away.algebraMap_isUnit (yZ L a' b')
    apply (hu.pow 3).mul_left_cancel
    rw [mul_zero]
    have hEq := congrArg ιZ (yZ_sq L a' b')
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow] at hEq
    linear_combination -hEq +
      ((ιZ (yZ L a' b') * uT_in_AZ) ^ 2 + (ιZ (yZ L a' b') * uT_in_AZ) * ιZ (xZ L a' b') +
        ιZ (xZ L a' b') ^ 2 + ιZ (algebraMap L (AZ L a' b') a') * (ιZ (yZ L a' b') * uZ_in_AZ) ^ 2) * h2 +
      (ιZ (algebraMap L (AZ L a' b') a') * ιZ (xZ L a' b') * (ιZ (yZ L a' b') * uZ_in_AZ + 1) +
        ιZ (algebraMap L (AZ L a' b') b') *
          ((ιZ (yZ L a' b') * uZ_in_AZ) ^ 2 + ιZ (yZ L a' b') * uZ_in_AZ + 1) -
        ιZ (yZ L a' b') ^ 2) * h1
  let f0 : AY L a' b' →+* Localization.Away (yZ L a' b') :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom (ιZ.comp (algebraMap L (AZ L a' b'))) uZ_in_AZ) uT_in_AZ hrel_f
  have hf0_z : f0 (zY L a' b') = uZ_in_AZ := by
    change AdjoinRoot.lift _ _ hrel_f (AdjoinRoot.of _ Polynomial.X) = _
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hf0_t : f0 (tY L a' b') = uT_in_AZ := AdjoinRoot.lift_root hrel_f
  have hf0_c (c : L) : f0 (algebraMap L (AY L a' b') c) = ιZ (algebraMap L (AZ L a' b') c) := by
    change AdjoinRoot.lift _ _ hrel_f (AdjoinRoot.of _ (Polynomial.C c)) = _
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
  have hu_f0z : IsUnit (f0 (zY L a' b')) := by
    rw [hf0_z]
    exact IsUnit.of_mul_eq_one (ιZ (yZ L a' b'))
      ((loc_mk_mul (yZ L a' b') 1).trans (RingHom.map_one ιZ))
  let fLoc : Localization.Away (zY L a' b') →+* Localization.Away (yZ L a' b') :=
    IsLocalization.Away.lift (zY L a' b') hu_f0z
  let uY_in_AY : Localization.Away (zY L a' b') := Localization.mk 1 zMem
  let uX_in_AY : Localization.Away (zY L a' b') := Localization.mk (tY L a' b') zMem
  have hrel_g : Polynomial.eval₂
      (Polynomial.eval₂RingHom (ιY.comp (algebraMap L (AY L a' b'))) uX_in_AY)
      uY_in_AY (shortCurve L a' b').polynomial = 0 := by
    have hpoly : (shortCurve L a' b').polynomial =
        Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a' * Polynomial.X + Polynomial.C b') := by
      simp [WeierstrassCurve.Affine.polynomial, shortCurve]
    rw [hpoly]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      RingHom.comp_apply]
    have h1 : ιY (zY L a' b') * uY_in_AY = 1 :=
      (loc_mul_mk (zY L a' b') 1).trans (RingHom.map_one ιY)
    have h2 : ιY (zY L a' b') * uX_in_AY = ιY (tY L a' b') :=
      loc_mul_mk (zY L a' b') (tY L a' b')
    have hu : IsUnit (ιY (zY L a' b')) := IsLocalization.Away.algebraMap_isUnit (zY L a' b')
    apply (hu.pow 3).mul_left_cancel
    rw [mul_zero]
    have hEq := congrArg ιY (zY_eq L a' b')
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow] at hEq
    linear_combination hEq +
      (ιY (zY L a' b') * uY_in_AY + 1) * ιY (zY L a' b') * h1 -
      ((ιY (zY L a' b') * uX_in_AY) ^ 2 + (ιY (zY L a' b') * uX_in_AY) * ιY (tY L a' b') +
        ιY (tY L a' b') ^ 2 + ιY (algebraMap L (AY L a' b') a') * ιY (zY L a' b') ^ 2) * h2
  let g0 : AZ L a' b' →+* Localization.Away (zY L a' b') :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom (ιY.comp (algebraMap L (AY L a' b'))) uX_in_AY) uY_in_AY hrel_g
  have hg0_x : g0 (xZ L a' b') = uX_in_AY := by
    change AdjoinRoot.lift _ _ hrel_g (AdjoinRoot.of _ Polynomial.X) = _
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hg0_y : g0 (yZ L a' b') = uY_in_AY := AdjoinRoot.lift_root hrel_g
  have hg0_c (c : L) : g0 (algebraMap L (AZ L a' b') c) = ιY (algebraMap L (AY L a' b') c) := by
    change AdjoinRoot.lift _ _ hrel_g (AdjoinRoot.of _ (Polynomial.C c)) = _
    rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
  have hu_g0y : IsUnit (g0 (yZ L a' b')) := by
    rw [hg0_y]
    exact IsUnit.of_mul_eq_one (ιY (zY L a' b'))
      ((loc_mk_mul (zY L a' b') 1).trans (RingHom.map_one ιY))
  let gLoc : Localization.Away (yZ L a' b') →+* Localization.Away (zY L a' b') :=
    IsLocalization.Away.lift (yZ L a' b') hu_g0y
  have hcomp : gLoc.comp fLoc = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (zY L a' b'))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change gLoc (fLoc (ιY (algebraMap L (AY L a' b') c))) = ιY (algebraMap L (AY L a' b') c)
        rw [IsLocalization.Away.lift_eq, hf0_c, IsLocalization.Away.lift_eq, hg0_c]
      · change gLoc (fLoc (ιY (zY L a' b'))) = ιY (zY L a' b')
        rw [IsLocalization.Away.lift_eq, hf0_z]
        have hu : IsUnit (gLoc (ιZ (yZ L a' b'))) := by
          rw [IsLocalization.Away.lift_eq]; exact hu_g0y
        apply hu.mul_left_cancel
        rw [← RingHom.map_mul, (loc_mul_mk (yZ L a' b') 1).trans (RingHom.map_one ιZ),
          RingHom.map_one, IsLocalization.Away.lift_eq, hg0_y,
          mul_comm, (loc_mul_mk (zY L a' b') 1).trans (RingHom.map_one ιY)]
    · change gLoc (fLoc (ιY (tY L a' b'))) = ιY (tY L a' b')
      rw [IsLocalization.Away.lift_eq, hf0_t]
      have hu : IsUnit (gLoc (ιZ (yZ L a' b'))) := by
        rw [IsLocalization.Away.lift_eq]; exact hu_g0y
      apply hu.mul_left_cancel
      rw [← RingHom.map_mul, loc_mul_mk (yZ L a' b') (xZ L a' b'),
        IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hg0_x, hg0_y]
      have hu2 : IsUnit (ιY (zY L a' b')) := IsLocalization.Away.algebraMap_isUnit (zY L a' b')
      apply hu2.mul_left_cancel
      rw [← mul_assoc, (loc_mul_mk (zY L a' b') 1).trans (RingHom.map_one ιY), one_mul]
      exact loc_mul_mk (zY L a' b') (tY L a' b')
  have hinj_fLoc : Function.Injective fLoc :=
    Function.LeftInverse.injective (g := gLoc) (f := fLoc) (fun x => RingHom.congr_fun hcomp x)
  exact Function.Injective.isDomain (fLoc.comp ιY) (hinj_fLoc.comp hinj_alg)

private lemma azBaseHom_rel {L : Type} [Field L] [Algebra K L] :
    Polynomial.eval₂
      (Polynomial.eval₂RingHom (algebraMap K (AZ L (algebraMap K L a) (algebraMap K L b)))
        (xZ L (algebraMap K L a) (algebraMap K L b)))
      (yZ L (algebraMap K L a) (algebraMap K L b)) (shortCurve K a b).polynomial = 0 := by
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  have hpoly : (shortCurve K a b).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [WeierstrassCurve.Affine.polynomial, shortCurve]
  rw [hpoly]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
  have hca : algebraMap K (AZ L a' b') a = algebraMap L (AZ L a' b') a' :=
    IsScalarTower.algebraMap_apply K L (AZ L a' b') a
  have hcb : algebraMap K (AZ L a' b') b = algebraMap L (AZ L a' b') b' :=
    IsScalarTower.algebraMap_apply K L (AZ L a' b') b
  rw [hca, hcb]
  linear_combination yZ_sq L a' b'

private def azBaseHom {L : Type} [Field L] [Algebra K L] :
    AZ K a b →ₐ[K] AZ L (algebraMap K L a) (algebraMap K L b) :=
  { AdjoinRoot.lift
      (Polynomial.eval₂RingHom (algebraMap K (AZ L (algebraMap K L a) (algebraMap K L b)))
        (xZ L (algebraMap K L a) (algebraMap K L b)))
      (yZ L (algebraMap K L a) (algebraMap K L b)) (azBaseHom_rel K a b) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ (azBaseHom_rel K a b) (AdjoinRoot.of _ (Polynomial.C c)) = _
      rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] }

private lemma azBaseHom_xZ {L : Type} [Field L] [Algebra K L] :
    azBaseHom K a b (xZ K a b) = xZ L (algebraMap K L a) (algebraMap K L b) := by
  change AdjoinRoot.lift _ _ (azBaseHom_rel K a b) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private lemma azBaseHom_yZ {L : Type} [Field L] [Algebra K L] :
    azBaseHom K a b (yZ K a b) = yZ L (algebraMap K L a) (algebraMap K L b) :=
  AdjoinRoot.lift_root (azBaseHom_rel K a b)

private def azTensorEquiv (L : Type) [Field L] [Algebra K L] :
    TensorProduct K (AZ K a b) L ≃+* AZ L (algebraMap K L a) (algebraMap K L b) := by
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  let toL : TensorProduct K (AZ K a b) L →+* AZ L a' b' :=
    (Algebra.TensorProduct.lift (azBaseHom K a b) ((Algebra.ofId L (AZ L a' b')).restrictScalars K)
      (fun _ _ => mul_comm _ _)).toRingHom
  have hrel : Polynomial.eval₂
      (Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := K) (A := AZ K a b) (B := L)).toRingHom
        (xZ K a b ⊗ₜ[K] (1 : L)))
      (yZ K a b ⊗ₜ[K] (1 : L)) (shortCurve L a' b').polynomial = 0 := by
    have hpoly : (shortCurve L a' b').polynomial =
        Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a' * Polynomial.X + Polynomial.C b') := by
      simp [WeierstrassCurve.Affine.polynomial, shortCurve]
    rw [hpoly]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have hp2 : (yZ K a b ⊗ₜ[K] (1 : L)) ^ 2 = (yZ K a b ^ 2) ⊗ₜ[K] (1 : L) := by
      rw [sq, sq, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hp3 : (xZ K a b ⊗ₜ[K] (1 : L)) ^ 3 = (xZ K a b ^ 3) ⊗ₜ[K] (1 : L) := by
      rw [pow_succ, sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, ← sq, ← pow_succ]
    have ha' : (1 : AZ K a b) ⊗ₜ[K] a' = (algebraMap K (AZ K a b) a) ⊗ₜ[K] (1 : L) := by
      change (1 : AZ K a b) ⊗ₜ[K] (algebraMap K L a) = (algebraMap K (AZ K a b) a) ⊗ₜ[K] (1 : L)
      rw [← mul_one (algebraMap K L a), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have hb' : (1 : AZ K a b) ⊗ₜ[K] b' = (algebraMap K (AZ K a b) b) ⊗ₜ[K] (1 : L) := by
      change (1 : AZ K a b) ⊗ₜ[K] (algebraMap K L b) = (algebraMap K (AZ K a b) b) ⊗ₜ[K] (1 : L)
      rw [← mul_one (algebraMap K L b), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rw [hp2, hp3, ha', hb', Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.sub_tmul,
      yZ_sq K a b, sub_self, TensorProduct.zero_tmul]
  let ofL : AZ L a' b' →+* TensorProduct K (AZ K a b) L :=
    AdjoinRoot.lift
      (Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := K) (A := AZ K a b) (B := L)).toRingHom
        (xZ K a b ⊗ₜ[K] (1 : L)))
      (yZ K a b ⊗ₜ[K] (1 : L)) hrel
  refine RingEquiv.ofRingHom toL ofL ?_ ?_
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change toL (ofL (algebraMap L (AZ L a' b') c)) = algebraMap L (AZ L a' b') c
        have h1 : ofL (algebraMap L (AZ L a' b') c) = (1 : AZ K a b) ⊗ₜ[K] c := by
          change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C c)) = _
          rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        rw [h1]
        change azBaseHom K a b 1 * algebraMap L (AZ L a' b') c = _
        rw [map_one, one_mul]
      · change toL (ofL (xZ L a' b')) = xZ L a' b'
        have h1 : ofL (xZ L a' b') = xZ K a b ⊗ₜ[K] (1 : L) := by
          change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = _
          rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [h1]
        change azBaseHom K a b (xZ K a b) * algebraMap L (AZ L a' b') 1 = _
        rw [map_one, mul_one, azBaseHom_xZ]
    · change toL (ofL (yZ L a' b')) = yZ L a' b'
      have h1 : ofL (yZ L a' b') = yZ K a b ⊗ₜ[K] (1 : L) := AdjoinRoot.lift_root hrel
      rw [h1]
      change azBaseHom K a b (yZ K a b) * algebraMap L (AZ L a' b') 1 = _
      rw [map_one, mul_one, azBaseHom_yZ]
  · apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul u l =>
      change ofL (toL (u ⊗ₜ[K] l)) = u ⊗ₜ[K] l
      have hto : toL (u ⊗ₜ[K] l) = azBaseHom K a b u * algebraMap L (AZ L a' b') l := rfl
      rw [hto, RingHom.map_mul]
      have hl : ofL (algebraMap L (AZ L a' b') l) = (1 : AZ K a b) ⊗ₜ[K] l := by
        change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C l)) = _
        rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      have hu : ofL (azBaseHom K a b u) = u ⊗ₜ[K] (1 : L) := by
        have heq : ofL.comp (azBaseHom K a b).toRingHom =
            (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := AZ K a b) (B := L)).toRingHom := by
          apply AdjoinRoot.ringHom_ext
          · apply Polynomial.ringHom_ext
            · intro c
              change ofL (azBaseHom K a b (algebraMap K (AZ K a b) c)) = algebraMap K (AZ K a b) c ⊗ₜ[K] (1 : L)
              rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AZ L a' b') c]
              change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C (algebraMap K L c))) = _
              rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
              change (1 : AZ K a b) ⊗ₜ[K] (algebraMap K L c) = algebraMap K (AZ K a b) c ⊗ₜ[K] (1 : L)
              rw [← mul_one (algebraMap K L c), ← Algebra.smul_def, TensorProduct.tmul_smul,
                TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
            · change ofL (azBaseHom K a b (xZ K a b)) = xZ K a b ⊗ₜ[K] (1 : L)
              rw [azBaseHom_xZ]
              change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = _
              rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          · change ofL (azBaseHom K a b (yZ K a b)) = yZ K a b ⊗ₜ[K] (1 : L)
            rw [azBaseHom_yZ]
            exact AdjoinRoot.lift_root hrel
        exact RingHom.congr_fun heq u
      rw [hu, hl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma ayBaseHom_rel {L : Type} [Field L] [Algebra K L] :
    Polynomial.eval₂
      (Polynomial.eval₂RingHom (algebraMap K (AY L (algebraMap K L a) (algebraMap K L b)))
        (zY L (algebraMap K L a) (algebraMap K L b)))
      (tY L (algebraMap K L a) (algebraMap K L b)) (polyY K a b) = 0 := by
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  conv_lhs => rw [show polyY K a b =
    Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X) from rfl]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
  have hca : algebraMap K (AY L a' b') a = algebraMap L (AY L a' b') a' :=
    IsScalarTower.algebraMap_apply K L (AY L a' b') a
  have hcb : algebraMap K (AY L a' b') b = algebraMap L (AY L a' b') b' :=
    IsScalarTower.algebraMap_apply K L (AY L a' b') b
  rw [hca, hcb]
  linear_combination -(zY_eq L a' b')

private def ayBaseHom {L : Type} [Field L] [Algebra K L] :
    AY K a b →ₐ[K] AY L (algebraMap K L a) (algebraMap K L b) :=
  { AdjoinRoot.lift
      (Polynomial.eval₂RingHom (algebraMap K (AY L (algebraMap K L a) (algebraMap K L b)))
        (zY L (algebraMap K L a) (algebraMap K L b)))
      (tY L (algebraMap K L a) (algebraMap K L b)) (ayBaseHom_rel K a b) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ (ayBaseHom_rel K a b) (AdjoinRoot.of _ (Polynomial.C c)) = _
      rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] }

private lemma ayBaseHom_zY {L : Type} [Field L] [Algebra K L] :
    ayBaseHom K a b (zY K a b) = zY L (algebraMap K L a) (algebraMap K L b) := by
  change AdjoinRoot.lift _ _ (ayBaseHom_rel K a b) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private lemma ayBaseHom_tY {L : Type} [Field L] [Algebra K L] :
    ayBaseHom K a b (tY K a b) = tY L (algebraMap K L a) (algebraMap K L b) :=
  AdjoinRoot.lift_root (ayBaseHom_rel K a b)

private def ayTensorEquiv (L : Type) [Field L] [Algebra K L] :
    TensorProduct K (AY K a b) L ≃+* AY L (algebraMap K L a) (algebraMap K L b) := by
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  let toL : TensorProduct K (AY K a b) L →+* AY L a' b' :=
    (Algebra.TensorProduct.lift (ayBaseHom K a b) ((Algebra.ofId L (AY L a' b')).restrictScalars K)
      (fun _ _ => mul_comm _ _)).toRingHom
  have hrel : Polynomial.eval₂
      (Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := K) (A := AY K a b) (B := L)).toRingHom
        (zY K a b ⊗ₜ[K] (1 : L)))
      (tY K a b ⊗ₜ[K] (1 : L)) (polyY L a' b') = 0 := by
    conv_lhs => rw [show polyY L a' b' =
      Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a' * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.C b' * Polynomial.X ^ 3 - Polynomial.X) from rfl]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have hp2 : (zY K a b ⊗ₜ[K] (1 : L)) ^ 2 = (zY K a b ^ 2) ⊗ₜ[K] (1 : L) := by
      rw [sq, sq, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hp3z : (zY K a b ⊗ₜ[K] (1 : L)) ^ 3 = (zY K a b ^ 3) ⊗ₜ[K] (1 : L) := by
      rw [pow_succ, sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, ← sq, ← pow_succ]
    have hp3t : (tY K a b ⊗ₜ[K] (1 : L)) ^ 3 = (tY K a b ^ 3) ⊗ₜ[K] (1 : L) := by
      rw [pow_succ, sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, ← sq, ← pow_succ]
    have ha' : (1 : AY K a b) ⊗ₜ[K] a' = (algebraMap K (AY K a b) a) ⊗ₜ[K] (1 : L) := by
      change (1 : AY K a b) ⊗ₜ[K] (algebraMap K L a) = (algebraMap K (AY K a b) a) ⊗ₜ[K] (1 : L)
      rw [← mul_one (algebraMap K L a), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have hb' : (1 : AY K a b) ⊗ₜ[K] b' = (algebraMap K (AY K a b) b) ⊗ₜ[K] (1 : L) := by
      change (1 : AY K a b) ⊗ₜ[K] (algebraMap K L b) = (algebraMap K (AY K a b) b) ⊗ₜ[K] (1 : L)
      rw [← mul_one (algebraMap K L b), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rw [hp2, hp3z, hp3t, ha', hb', Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, ← TensorProduct.add_tmul, ← TensorProduct.sub_tmul,
      ← TensorProduct.add_tmul]
    have hz : tY K a b ^ 3 + algebraMap K (AY K a b) a * zY K a b ^ 2 * tY K a b +
        (algebraMap K (AY K a b) b * zY K a b ^ 3 - zY K a b) = 0 := by
      linear_combination -(zY_eq K a b)
    rw [hz, TensorProduct.zero_tmul]
  let ofL : AY L a' b' →+* TensorProduct K (AY K a b) L :=
    AdjoinRoot.lift
      (Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := K) (A := AY K a b) (B := L)).toRingHom
        (zY K a b ⊗ₜ[K] (1 : L)))
      (tY K a b ⊗ₜ[K] (1 : L)) hrel
  refine RingEquiv.ofRingHom toL ofL ?_ ?_
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change toL (ofL (algebraMap L (AY L a' b') c)) = algebraMap L (AY L a' b') c
        have h1 : ofL (algebraMap L (AY L a' b') c) = (1 : AY K a b) ⊗ₜ[K] c := by
          change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C c)) = _
          rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        rw [h1]
        change ayBaseHom K a b 1 * algebraMap L (AY L a' b') c = _
        rw [map_one, one_mul]
      · change toL (ofL (zY L a' b')) = zY L a' b'
        have h1 : ofL (zY L a' b') = zY K a b ⊗ₜ[K] (1 : L) := by
          change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = _
          rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [h1]
        change ayBaseHom K a b (zY K a b) * algebraMap L (AY L a' b') 1 = _
        rw [map_one, mul_one, ayBaseHom_zY]
    · change toL (ofL (tY L a' b')) = tY L a' b'
      have h1 : ofL (tY L a' b') = tY K a b ⊗ₜ[K] (1 : L) := AdjoinRoot.lift_root hrel
      rw [h1]
      change ayBaseHom K a b (tY K a b) * algebraMap L (AY L a' b') 1 = _
      rw [map_one, mul_one, ayBaseHom_tY]
  · apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul u l =>
      change ofL (toL (u ⊗ₜ[K] l)) = u ⊗ₜ[K] l
      have hto : toL (u ⊗ₜ[K] l) = ayBaseHom K a b u * algebraMap L (AY L a' b') l := rfl
      rw [hto, RingHom.map_mul]
      have hl : ofL (algebraMap L (AY L a' b') l) = (1 : AY K a b) ⊗ₜ[K] l := by
        change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C l)) = _
        rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      have hu : ofL (ayBaseHom K a b u) = u ⊗ₜ[K] (1 : L) := by
        have heq : ofL.comp (ayBaseHom K a b).toRingHom =
            (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := AY K a b) (B := L)).toRingHom := by
          apply AdjoinRoot.ringHom_ext
          · apply Polynomial.ringHom_ext
            · intro c
              change ofL (ayBaseHom K a b (algebraMap K (AY K a b) c)) = algebraMap K (AY K a b) c ⊗ₜ[K] (1 : L)
              rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AY L a' b') c]
              change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ (Polynomial.C (algebraMap K L c))) = _
              rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
              change (1 : AY K a b) ⊗ₜ[K] (algebraMap K L c) = algebraMap K (AY K a b) c ⊗ₜ[K] (1 : L)
              rw [← mul_one (algebraMap K L c), ← Algebra.smul_def, TensorProduct.tmul_smul,
                TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
            · change ofL (ayBaseHom K a b (zY K a b)) = zY K a b ⊗ₜ[K] (1 : L)
              rw [ayBaseHom_zY]
              change AdjoinRoot.lift _ _ hrel (AdjoinRoot.of _ Polynomial.X) = _
              rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          · change ofL (ayBaseHom K a b (tY K a b)) = tY K a b ⊗ₜ[K] (1 : L)
            rw [ayBaseHom_tY]
            exact AdjoinRoot.lift_root hrel
        exact RingHom.congr_fun heq u
      rw [hu, hl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma irreducibleSpace_of_two_opens {X : Type*} [TopologicalSpace X]
    {U V : TopologicalSpace.Opens X}
    (hcov : U ⊔ V = ⊤) (hU : IsPreirreducible (U : Set X)) (hV : IsPreirreducible (V : Set X))
    (hinter : ∃ p : X, p ∈ U ∧ p ∈ V) : IrreducibleSpace X := by
  refine { toNonempty := ⟨hinter.choose⟩, isPreirreducible_univ := ?_ }
  intro W₁ W₂ hW₁ hW₂ hne₁ hne₂
  have hmeetU : ∀ W : Set X, IsOpen W → W.Nonempty → (U.1 ∩ W).Nonempty := by
    intro W hW ⟨w, hw⟩
    have hmem : w ∈ (U ⊔ V : TopologicalSpace.Opens X) := by rw [hcov]; trivial
    rcases hmem with hwU | hwV
    · exact ⟨w, hwU, hw⟩
    · have hUV : (V.1 ∩ (U.1 ∩ W)).Nonempty :=
        hV U.1 W U.isOpen hW ⟨hinter.choose, hinter.choose_spec.2, hinter.choose_spec.1⟩ ⟨w, hwV, hw⟩
      obtain ⟨z, _, hzU, hzW⟩ := hUV
      exact ⟨z, hzU, hzW⟩
  obtain ⟨z, _, hz1, hz2⟩ :=
    hU W₁ W₂ hW₁ hW₂ (hmeetU W₁ hW₁ ⟨hne₁.choose, hne₁.choose_spec.2⟩)
      (hmeetU W₂ hW₂ ⟨hne₂.choose, hne₂.choose_spec.2⟩)
  exact ⟨z, trivial, hz1, hz2⟩

lemma ellOver_geometricallyIntegral : GeometricallyIntegral (ellOver K a b).hom := by
  refine ⟨?_⟩
  intro L _ y Z fst snd hpb
  let φ : K →+* L := (Spec.preimage y).hom
  have hy : Spec.map (CommRingCat.ofHom φ) = y := Spec.map_preimage y
  let _ : Algebra K L := φ.toAlgebra
  let a' : L := algebraMap K L a
  let b' : L := algebraMap K L b
  let fZ := pullback.snd (chartImmZ K a b).left fst
  let fY := pullback.snd (chartImmY K a b).left fst
  have hpbZ : IsPullback (pullback.fst (chartImmZ K a b).left fst) (fZ ≫ snd)
      ((chartImmZ K a b).left ≫ (ellOver K a b).hom) y :=
    (IsPullback.of_hasPullback (chartImmZ K a b).left fst).paste_vert hpb
  have hpbY : IsPullback (pullback.fst (chartImmY K a b).left fst) (fY ≫ snd)
      ((chartImmY K a b).left ≫ (ellOver K a b).hom) y :=
    (IsPullback.of_hasPullback (chartImmY K a b).left fst).paste_vert hpb
  have hwZ : (chartImmZ K a b).left ≫ (ellOver K a b).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (AZ K a b))) := (chartImmZ K a b).w
  have hwY : (chartImmY K a b).left ≫ (ellOver K a b).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (AY K a b))) := (chartImmY K a b).w
  have hpbZ' : IsPullback (pullback.fst (chartImmZ K a b).left fst) (fZ ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap K (AZ K a b))))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rwa [hwZ, ← hy] at hpbZ
  have hpbY' : IsPullback (pullback.fst (chartImmY K a b).left fst) (fY ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap K (AY K a b))))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rwa [hwY, ← hy] at hpbY
  let eZ : pullback (chartImmZ K a b).left fst ≅ Spec (.of (AZ L a' b')) :=
    hpbZ'.isoPullback ≪≫ pullbackSpecIso K (AZ K a b) L ≪≫
      Scheme.Spec.mapIso (azTensorEquiv K a b L).symm.toCommRingCatIso.op
  let eY : pullback (chartImmY K a b).left fst ≅ Spec (.of (AY L a' b')) :=
    hpbY'.isoPullback ≪≫ pullbackSpecIso K (AY K a b) L ≪≫
      Scheme.Spec.mapIso (ayTensorEquiv K a b L).symm.toCommRingCatIso.op
  have : IsDomain (AZ L a' b') := inferInstance
  have : IsDomain (AY L a' b') := instIsDomainAY L a' b'
  have : IsIntegral (pullback (chartImmZ K a b).left fst) := IsIntegral.of_isIso eZ.inv
  have : IsIntegral (pullback (chartImmY K a b).left fst) := IsIntegral.of_isIso eY.inv
  have hUZ : fZ.opensRange = fst ⁻¹ᵁ Proj.basicOpen (grading K a b) (zS K a b) := by
    rw [Scheme.Hom.opensRange_pullbackSnd, opensRange_chartImmZ]
  have hUY : fY.opensRange = fst ⁻¹ᵁ Proj.basicOpen (grading K a b) (yS K a b) := by
    rw [Scheme.Hom.opensRange_pullbackSnd, opensRange_chartImmY]
  have hcov : fZ.opensRange ⊔ fY.opensRange = ⊤ := by
    rw [hUZ, hUY]
    ext z
    constructor
    · intro _; trivial
    · intro _
      have hz : fst z ∈ Proj.basicOpen (grading K a b) (zS K a b) ⊔ Proj.basicOpen (grading K a b) (yS K a b) := by
        rw [basicOpen_zS_sup_yS]; trivial
      exact hz
  let F := FractionRing (AZ L a' b')
  let _ : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let ψ0 : R3 K →ₐ[K] F :=
    MvPolynomial.aeval ![algebraMap (AZ L a' b') F (xZ L a' b'), algebraMap (AZ L a' b') F (yZ L a' b'), 1]
  have hψ0 : ψ0 (weierPoly K a b) = 0 := by
    simp only [weierPoly, ψ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    have hca : algebraMap K F a = algebraMap (AZ L a' b') F (algebraMap L (AZ L a' b') a') := by
      change algebraMap L F a' = _
      exact IsScalarTower.algebraMap_apply L (AZ L a' b') F a'
    have hcb : algebraMap K F b = algebraMap (AZ L a' b') F (algebraMap L (AZ L a' b') b') := by
      change algebraMap L F b' = _
      exact IsScalarTower.algebraMap_apply L (AZ L a' b') F b'
    rw [hca, hcb]
    have hEq := congrArg (algebraMap (AZ L a' b') F) (yZ_sq L a' b')
    simp only [map_add, map_mul, map_pow] at hEq
    linear_combination hEq
  let ψ : CoordRing K a b →ₐ[K] F :=
    Ideal.Quotient.liftₐ (weierIdeal K a b) ψ0 (fun p hp => by
      rw [weierIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨g, rfl⟩ := hp
      rw [map_mul, hψ0, zero_mul])
  have hψ_z : ψ (zS K a b) = 1 := by
    change ψ0 (MvPolynomial.X 2) = 1; simp [ψ0]
  have hψ_y : ψ (yS K a b) = algebraMap (AZ L a' b') F (yZ L a' b') := by
    change ψ0 (MvPolynomial.X 1) = _; simp [ψ0]
  have hψ_zy_unit : IsUnit (ψ.toRingHom (zS K a b * yS K a b)) := by
    change IsUnit (ψ (zS K a b * yS K a b))
    rw [map_mul, hψ_z, one_mul, hψ_y]
    refine IsUnit.mk0 _ ?_
    intro h0
    exact yZ_ne_zero L a' b' ((IsFractionRing.injective (AZ L a' b') F) (h0.trans (map_zero _).symm))
  let ψ_loc : Localization.Away (zS K a b * yS K a b) →+* F :=
    IsLocalization.Away.lift (zS K a b * yS K a b) hψ_zy_unit
  let ψ_zy : HomogeneousLocalization.Away (grading K a b) (zS K a b * yS K a b) →+* F :=
    ψ_loc.comp (algebraMap _ _)
  have hzy_mem : zS K a b * yS K a b ∈ grading K a b 2 :=
    SetLike.mul_mem_graded (zS_mem K a b) (yS_mem K a b)
  let fL : Spec (.of F) ⟶ ellProj K a b :=
    Spec.map (CommRingCat.ofHom ψ_zy) ≫ Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem (by decide)
  let fR : Spec (.of F) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L F))
  have hcomm : fL ≫ (ellOver K a b).hom = fR ≫ y := by
    change (Spec.map (CommRingCat.ofHom ψ_zy) ≫
      Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem (by decide)) ≫
      (Proj.toSpecZero (grading K a b) ≫ Spec.map (CommRingCat.ofHom (zeroEquiv K a b).toRingHom)) =
      Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ y
    rw [← hy, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext c
    change ψ_loc (Localization.mk (mkC K a b (MvPolynomial.C c)) 1) = algebraMap L F (algebraMap K L c)
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    change ψ0 (MvPolynomial.C c) = algebraMap K F c
    simp [ψ0]
  let pt : Spec (.of F) ⟶ Z := hpb.lift fL fR hcomm
  let qF : Spec (.of F) := IsLocalRing.closedPoint F
  let p0 : Z := pt qF
  have hp0_mem : fst p0 ∈ Proj.basicOpen (grading K a b) (zS K a b * yS K a b) := by
    have hfp : fst p0 = fL qF := by
      have h1 := hpb.lift_fst fL fR hcomm
      exact congrArg (fun m : Spec (.of F) ⟶ ellProj K a b => m qF) h1
    rw [hfp, ← Proj.opensRange_awayι (grading K a b) (zS K a b * yS K a b) hzy_mem (by decide)]
    exact ⟨Spec.map (CommRingCat.ofHom ψ_zy) qF, rfl⟩
  rw [Proj.basicOpen_mul] at hp0_mem
  have hinter : ∃ p : Z, p ∈ fZ.opensRange ∧ p ∈ fY.opensRange :=
    ⟨p0, by rw [hUZ]; exact hp0_mem.1, by rw [hUY]; exact hp0_mem.2⟩
  have hpreZ : IsPreirreducible (fZ.opensRange : Set Z) := by
    have h1 : IsPreirreducible (Set.univ : Set ↥(pullback (chartImmZ K a b).left fst)) :=
      PreirreducibleSpace.isPreirreducible_univ
    simpa only [Scheme.Hom.coe_opensRange, Set.image_univ] using h1.image fZ fZ.continuous.continuousOn
  have hpreY : IsPreirreducible (fY.opensRange : Set Z) := by
    have h1 : IsPreirreducible (Set.univ : Set ↥(pullback (chartImmY K a b).left fst)) :=
      PreirreducibleSpace.isPreirreducible_univ
    simpa only [Scheme.Hom.coe_opensRange, Set.image_univ] using h1.image fY fY.continuous.continuousOn
  have : IrreducibleSpace Z := irreducibleSpace_of_two_opens hcov hpreZ hpreY hinter
  let 𝒰 : Z.OpenCover :=
    { I₀ := Bool
      X := fun i => match i with
        | true => pullback (chartImmY K a b).left fst
        | false => pullback (chartImmZ K a b).left fst
      f := fun i => match i with
        | true => fY
        | false => fZ
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z => ?_, fun i => by cases i <;> infer_instance⟩
        have hz : z ∈ fZ.opensRange ⊔ fY.opensRange := by rw [hcov]; trivial
        rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact ⟨false, x, rfl⟩
        · exact ⟨true, x, rfl⟩ }
  have : ∀ i : Bool, IsReduced (𝒰.X i) := fun i => by cases i <;> infer_instance
  have : IsReduced Z := IsReduced.of_openCover (𝒰 := 𝒰)
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
