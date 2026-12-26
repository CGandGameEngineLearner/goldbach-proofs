import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticTransport
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

private noncomputable abbrev gouGuard_AstraGWXBudget_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraModTwoTop
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r : ℕ)







set_option maxHeartbeats 1300000 in
theorem topModLow (hn : (2:k) ≠ 0) (M : (ModuleCat.{1} (AstraPower.R 0))) (q : ℤ) (hq : q < ((2*(r:ℤ)))) :
    IsZero (((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin r))) q).obj (CF (AstraPower.R 0) (aff k (Fin r)) M)) := by
  obtain ⟨u⟩ := shiftV k r hn M
  let T := (DerivedCategory.singleFunctor _ ((2*(r:ℤ)))).obj (CF (AstraPower.R 0) (Spec (.of k)) M)
  exact IsZero.of_iso (DerivedCategory.isZero_of_isGE T ((2*(r:ℤ))) q hq)
    ((DerivedCategory.homologyFunctor _ q).mapIso u)
set_option maxHeartbeats 1300000 in
theorem topModRegular (hn : (2:k) ≠ 0) (M : (ModuleCat.{1} (AstraPower.R 0))) :
    Nonempty ((((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).obj (((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin r))) ((2*(r:ℤ)))).obj (CF (AstraPower.R 0) (aff k (Fin r)) M))) ≃ M) := by
  obtain ⟨u⟩ := shiftV k r hn M
  let J := ((Spec (.of k))).smallEtaleTopology
  let T := constantSheaf J (ModuleCat.{1} (AstraPower.R 0))
  let e := T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0)))
  let v : ((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin r))) ((2*(r:ℤ)))).obj (CF (AstraPower.R 0) (aff k (Fin r)) M) ≅ T.obj M :=
    (DerivedCategory.homologyFunctor _ ((2*(r:ℤ)))).mapIso u ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ ((2*(r:ℤ)))).app _
  exact ⟨(((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso v ≪≫ e.symm.app _ ≪≫ T.asEquivalence.unitIso.symm.app M).toLinearEquiv.toEquiv⟩


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSliceInterface
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
noncomputable section


namespace AstraPencil
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k n)

def HypFinite : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k n), (2:k) ≠ 0 →
    ∀ i : ℤ, Finite (AstraK2.geoTwo k (hyp p) i (𝟙_ _))

end AstraPencil
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteHypActual
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBezCore
section
section
open Polynomial Matrix
open scoped BigOperators Classical
namespace AstraBez
noncomputable section


set_option maxHeartbeats 2000000 in
private lemma coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.lcoeff_apply]

set_option maxHeartbeats 2000000 in
private lemma isUnit_of_mul_eq_one' {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

set_option maxHeartbeats 2000000 in
private lemma isUnit_finset_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) (hf : ∀ i ∈ s, IsUnit (f i)) :
    IsUnit (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

set_option maxHeartbeats 2000000 in
private lemma totalDegree_sum_le {R σ : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_cons_self a s))
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))

set_option maxHeartbeats 2000000 in
private lemma C_mul_modByMonic' {R : Type*} [CommRing R] (c : R) (p : R[X]) {D : R[X]}
    (hD : D.Monic) :
    (Polynomial.C c * p) %ₘ D = Polynomial.C c * (p %ₘ D) := by
  by_cases hnt : Nontrivial R
  · have hdiv := Polynomial.modByMonic_add_div p D
    have hmul : Polynomial.C c * p =
        Polynomial.C c * (p %ₘ D) + D * (Polynomial.C c * (p /ₘ D)) := by
      calc Polynomial.C c * p
          = Polynomial.C c * (p %ₘ D + D * (p /ₘ D)) := by rw [hdiv]
        _ = Polynomial.C c * (p %ₘ D) + D * (Polynomial.C c * (p /ₘ D)) := by ring
    have hlt : (Polynomial.C c * (p %ₘ D)).degree < D.degree := by
      rw [← Polynomial.smul_eq_C_mul]
      exact lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt p hD)
    rw [hmul, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr (dvd_mul_right D _), add_zero,
      (Polynomial.modByMonic_eq_self_iff hD).mpr hlt]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _



section GenericMatrices

variable {R : Type*} [CommRing R]


set_option maxHeartbeats 2000000 in
def sylvEquiv {n : ℕ} (hn : 1 ≤ n) : Fin (n - 1) ⊕ Fin n ≃ Fin (2 * n - 1) :=
  finSumFinEquiv.trans (finCongr (by omega))



set_option maxHeartbeats 2000000 in
def sylvMat {n : ℕ} (hn : 1 ≤ n) (f g : R[X]) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  fun k c =>
    match (sylvEquiv hn).symm c with
    | Sum.inl j => (Polynomial.X ^ j.1 * f).coeff k.1
    | Sum.inr j => (Polynomial.X ^ j.1 * g).coeff k.1


set_option maxHeartbeats 2000000 in
def sylvPolyA {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → R) : R[X] :=
  ∑ j : Fin (n - 1), Polynomial.monomial j.1 (v (sylvEquiv hn (Sum.inl j)))


set_option maxHeartbeats 2000000 in
def sylvPolyB {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial j.1 (v (sylvEquiv hn (Sum.inr j)))


set_option maxHeartbeats 2000000 in
def sylvVec {n : ℕ} (hn : 1 ≤ n) (A B : R[X]) : Fin (2 * n - 1) → R :=
  fun c =>
    match (sylvEquiv hn).symm c with
    | Sum.inl j => A.coeff j.1
    | Sum.inr j => B.coeff j.1

set_option maxHeartbeats 2000000 in
lemma sylvPolyA_sylvVec {n : ℕ} (hn : 1 ≤ n) {A B : R[X]}
    (hA : A = 0 ∨ A.natDegree < n - 1) :
    sylvPolyA hn (sylvVec hn A B) = A := by
  ext k
  unfold sylvPolyA sylvVec
  rw [coeff_finset_sum]
  simp only [Equiv.symm_apply_apply, Polynomial.coeff_monomial]
  by_cases hk : k < n - 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have : j.1 ≠ k := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · rcases hA with rfl | hdeg
      · simp
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j _
      have : j.1 ≠ k := by omega
      simp [this]

set_option maxHeartbeats 2000000 in
lemma sylvPolyB_sylvVec {n : ℕ} (hn : 1 ≤ n) {A B : R[X]}
    (hB : B = 0 ∨ B.natDegree < n) :
    sylvPolyB hn (sylvVec hn A B) = B := by
  ext k
  unfold sylvPolyB sylvVec
  rw [coeff_finset_sum]
  simp only [Equiv.symm_apply_apply, Polynomial.coeff_monomial]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have : j.1 ≠ k := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · rcases hB with rfl | hdeg
      · simp
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j _
      have : j.1 ≠ k := by omega
      simp [this]

set_option maxHeartbeats 2000000 in
lemma sylvMat_mulVec_eq_coeff {n : ℕ} (hn : 1 ≤ n) (f g : R[X])
    (v : Fin (2 * n - 1) → R) (k : Fin (2 * n - 1)) :
    (sylvMat hn f g).mulVec v k =
      (sylvPolyA hn v * f + sylvPolyB hn v * g).coeff k.1 := by
  rw [Matrix.mulVec, dotProduct]
  rw [← (sylvEquiv hn).sum_comp]
  rw [Fintype.sum_sum_type]
  unfold sylvMat sylvPolyA sylvPolyB
  simp only [Equiv.symm_apply_apply, Polynomial.coeff_add, Finset.sum_mul, coeff_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul, mul_comm]

set_option maxHeartbeats 2000000 in
lemma sylvMat_map {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} (hn : 1 ≤ n) (f g : R[X]) :
    (sylvMat hn f g).map φ = sylvMat hn (f.map φ) (g.map φ) := by
  ext k c
  simp only [Matrix.map_apply, sylvMat]
  cases h : (sylvEquiv hn).symm c with
  | inl j =>
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | inr j =>
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

set_option maxHeartbeats 2000000 in
lemma sylvMat_mapMatrix {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} (hn : 1 ≤ n) (f g : R[X]) :
    φ.mapMatrix (sylvMat hn f g) = sylvMat hn (f.map φ) (g.map φ) :=
  sylvMat_map φ hn f g

set_option maxHeartbeats 2000000 in
lemma natDegree_sylvPolyA_lt {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → R) :
    sylvPolyA hn v = 0 ∨ (sylvPolyA hn v).natDegree < n - 1 := by
  by_cases h0 : sylvPolyA hn v = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < n - 1 := by
      by_contra hle
      have h0' : n - 1 = 0 := by omega
      apply h0
      unfold sylvPolyA
      rw [Finset.sum_eq_zero]
      intro j _
      exact absurd j.2 (by omega)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hpos, fun j _ => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans_lt j.2

set_option maxHeartbeats 2000000 in
lemma natDegree_sylvPolyB_lt {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → R) :
    sylvPolyB hn v = 0 ∨ (sylvPolyB hn v).natDegree < n := by
  by_cases h0 : sylvPolyB hn v = 0
  · exact Or.inl h0
  · right
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans_lt j.2

set_option maxHeartbeats 2000000 in
lemma sylvPoly_mul_add_coeff_eq_zero_of_ge {n : ℕ} (hn : 1 ≤ n) {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g = 0 ∨ g.natDegree < n)
    (v : Fin (2 * n - 1) → R) {k : ℕ} (hk : 2 * n - 1 ≤ k) :
    (sylvPolyA hn v * f + sylvPolyB hn v * g).coeff k = 0 := by
  rw [Polynomial.coeff_add]
  have h1 : (sylvPolyA hn v * f).coeff k = 0 := by
    rcases natDegree_sylvPolyA_lt hn v with hA0 | hAdeg
    · simp [hA0]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  have h2 : (sylvPolyB hn v * g).coeff k = 0 := by
    rcases natDegree_sylvPolyB_lt hn v with hB0 | hBdeg
    · simp [hB0]
    · rcases hg with rfl | hgdeg
      · simp
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  rw [h1, h2, add_zero]




set_option maxHeartbeats 2000000 in
theorem isUnit_det_sylvMat_of_bezout {n : ℕ} (hn : 1 ≤ n) {f g A B : R[X]}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (hg_deg : g = 0 ∨ g.natDegree < n)
    (hbez : A * f + B * g = 1) :
    IsUnit (sylvMat hn f g).det := by
  by_cases hnt : Nontrivial R
  · let remOf : Fin (2 * n - 1) → R[X] := fun k => (Polynomial.X ^ k.1 * B) %ₘ f
    let qOf : Fin (2 * n - 1) → R[X] := fun k => (Polynomial.X ^ k.1 * B) /ₘ f
    let aOf : Fin (2 * n - 1) → R[X] := fun k => Polynomial.X ^ k.1 * A + qOf k * g
    have hrem_deg : ∀ k : Fin (2 * n - 1), remOf k = 0 ∨ (remOf k).natDegree < n := by
      intro k
      by_cases h0 : remOf k = 0
      · exact Or.inl h0
      · right
        have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k.1 * B) hf_monic
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf_monic.ne_zero,
          hf_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hrel : ∀ k : Fin (2 * n - 1), aOf k * f + remOf k * g = Polynomial.X ^ k.1 := by
      intro k
      have hdiv : remOf k + f * qOf k = Polynomial.X ^ k.1 * B :=
        Polynomial.modByMonic_add_div (Polynomial.X ^ k.1 * B) f
      calc aOf k * f + remOf k * g
          = Polynomial.X ^ k.1 * A * f + (remOf k + f * qOf k) * g := by
              dsimp only [aOf]; ring
        _ = Polynomial.X ^ k.1 * A * f + Polynomial.X ^ k.1 * B * g := by rw [hdiv]
        _ = Polynomial.X ^ k.1 * (A * f + B * g) := by ring
        _ = Polynomial.X ^ k.1 := by rw [hbez, mul_one]
    have ha_deg : ∀ k : Fin (2 * n - 1), aOf k = 0 ∨ (aOf k).natDegree < n - 1 := by
      intro k
      by_cases h0 : aOf k = 0
      · exact Or.inl h0
      · right
        have hmul_deg : (aOf k * f).natDegree = (aOf k).natDegree + n := by
          rw [mul_comm, hf_monic.natDegree_mul' h0, add_comm, hf_deg]
        have hsub : aOf k * f = Polynomial.X ^ k.1 - remOf k * g :=
          eq_sub_of_add_eq (hrel k)
        have hlt1 : (Polynomial.X ^ k.1 : R[X]).natDegree < 2 * n - 1 :=
          (Polynomial.natDegree_X_pow_le k.1).trans_lt k.2
        have hlt2 : (remOf k * g).natDegree < 2 * n - 1 := by
          rcases hrem_deg k with hr0 | hrdeg
          · simp [hr0]; omega
          · rcases hg_deg with rfl | hgdeg
            · simp; omega
            · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
        have hlt_af : (aOf k * f).natDegree < 2 * n - 1 := by
          rw [hsub]
          exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hlt1 hlt2)
        omega
    let N : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
      fun c k => sylvVec hn (aOf k) (remOf k) c
    have hMN : sylvMat hn f g * N = 1 := by
      ext i k
      change (sylvMat hn f g).mulVec (sylvVec hn (aOf k) (remOf k)) i = (1 : Matrix _ _ R) i k
      rw [sylvMat_mulVec_eq_coeff, sylvPolyA_sylvVec hn (ha_deg k),
        sylvPolyB_sylvVec hn (hrem_deg k), hrel k, Polynomial.coeff_X_pow, Matrix.one_apply]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        simp [hik, hne]
    have hdet : (sylvMat hn f g).det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact isUnit_of_mul_eq_one' hdet
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isUnit_of_subsingleton _



set_option maxHeartbeats 2000000 in
def sylvCramerVec {n : ℕ} (hn : 1 ≤ n) {f g : R[X]}
    (hu : IsUnit (sylvMat hn f g).det) : Fin (2 * n - 1) → R :=
  (↑hu.unit⁻¹ : R) • ((sylvMat hn f g).adjugate.mulVec (Pi.single ⟨0, by omega⟩ 1))

set_option maxHeartbeats 2000000 in
lemma sylvMat_mulVec_sylvCramerVec {n : ℕ} (hn : 1 ≤ n) {f g : R[X]}
    (hu : IsUnit (sylvMat hn f g).det) :
    (sylvMat hn f g).mulVec (sylvCramerVec hn hu) = Pi.single ⟨0, by omega⟩ 1 := by
  unfold sylvCramerVec
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have h1 : (↑hu.unit⁻¹ : R) * (sylvMat hn f g).det = 1 := by simp
  rw [h1, one_smul]

set_option maxHeartbeats 2000000 in
lemma sylvMat_mulVec_injective {n : ℕ} (hn : 1 ≤ n) {f g : R[X]}
    (hu : IsUnit (sylvMat hn f g).det) :
    Function.Injective (sylvMat hn f g).mulVec := by
  intro v₁ v₂ hv
  have h1 := congrArg (fun w => (↑hu.unit⁻¹ : R) • ((sylvMat hn f g).adjugate.mulVec w)) hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    smul_smul, smul_smul] at h1
  have h2 : (↑hu.unit⁻¹ : R) * (sylvMat hn f g).det = 1 := by simp
  rwa [h2, one_smul, one_smul] at h1



set_option maxHeartbeats 2000000 in
theorem det_sylvMat_ne_zero_iff_isCoprime {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    {f g : k[X]} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (hg_deg : g = 0 ∨ g.natDegree < n) :
    (sylvMat hn f g).det ≠ 0 ↔ IsCoprime f g := by
  constructor
  · intro hne
    have hu : IsUnit (sylvMat hn f g).det := isUnit_iff_ne_zero.mpr hne
    let v := sylvCramerVec hn hu
    refine ⟨sylvPolyA hn v, sylvPolyB hn v, ?_⟩
    ext m
    by_cases hm : m < 2 * n - 1
    · have hmv := congrFun (sylvMat_mulVec_sylvCramerVec hn hu) ⟨m, hm⟩
      rw [sylvMat_mulVec_eq_coeff] at hmv
      rw [hmv, Polynomial.coeff_one]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [hm0]
    · rw [sylvPoly_mul_add_coeff_eq_zero_of_ge hn (le_of_eq hf_deg) hg_deg v (by omega),
        Polynomial.coeff_one]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
  · rintro ⟨A, B, hbez⟩
    exact (isUnit_det_sylvMat_of_bezout hn hf_monic hf_deg hg_deg hbez).ne_zero





set_option maxHeartbeats 2000000 in
def modMulMat (e : ℕ) (D f : R[X]) : Matrix (Fin e) (Fin e) R :=
  fun k j => ((Polynomial.X ^ j.1 * f) %ₘ D).coeff k.1


set_option maxHeartbeats 2000000 in
def modPoly (e : ℕ) (v : Fin e → R) : R[X] :=
  ∑ j : Fin e, Polynomial.monomial j.1 (v j)

set_option maxHeartbeats 2000000 in
lemma modMulMat_mulVec_eq_coeff (e : ℕ) {D : R[X]} (hD : D.Monic) (f : R[X])
    (v : Fin e → R) (k : Fin e) :
    (modMulMat e D f).mulVec v k = ((modPoly e v * f) %ₘ D).coeff k.1 := by
  rw [Matrix.mulVec, dotProduct]
  unfold modMulMat modPoly
  rw [Finset.sum_mul]
  have hmod_sum : ∀ (s : Finset (Fin e)) (p : Fin e → R[X]),
      (∑ j ∈ s, p j) %ₘ D = ∑ j ∈ s, (p j %ₘ D) := by
    intro s p
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Polynomial.add_modByMonic, ih, Finset.sum_cons]
  rw [hmod_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, C_mul_modByMonic' _ _ hD,
    Polynomial.coeff_C_mul, mul_comm]

set_option maxHeartbeats 2000000 in
lemma modMulMat_map {S : Type*} [CommRing S] (φ : R →+* S) (e : ℕ) {D : R[X]}
    (hD : D.Monic) (f : R[X]) :
    (modMulMat e D f).map φ = modMulMat e (D.map φ) (f.map φ) := by
  ext k j
  simp only [Matrix.map_apply, modMulMat]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ hD,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

set_option maxHeartbeats 2000000 in
lemma modMulMat_mapMatrix {S : Type*} [CommRing S] (φ : R →+* S) (e : ℕ) {D : R[X]}
    (hD : D.Monic) (f : R[X]) :
    φ.mapMatrix (modMulMat e D f) = modMulMat e (D.map φ) (f.map φ) :=
  modMulMat_map φ e hD f

set_option maxHeartbeats 2000000 in
lemma modMulMat_mul (e : ℕ) {D : R[X]} (hD_monic : D.Monic) (hD_deg : D.natDegree = e)
    (f g : R[X]) :
    modMulMat e D f * modMulMat e D g = modMulMat e D (f * g) := by
  by_cases hnt : Nontrivial R
  · ext i j
    change (modMulMat e D f).mulVec (fun r => ((Polynomial.X ^ j.1 * g) %ₘ D).coeff r.1) i =
      ((Polynomial.X ^ j.1 * (f * g)) %ₘ D).coeff i.1
    rw [modMulMat_mulVec_eq_coeff e hD_monic]
    have hmod_eq : modPoly e (fun r => ((Polynomial.X ^ j.1 * g) %ₘ D).coeff r.1) =
        (Polynomial.X ^ j.1 * g) %ₘ D := by
      ext m
      unfold modPoly
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_monomial]
      by_cases hm : m < e
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro r _ hr
          have : r.1 ≠ m := fun h => hr (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · by_cases h0 : (Polynomial.X ^ j.1 * g) %ₘ D = 0
          · simp [h0]
          · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ j.1 * g) hD_monic
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hD_monic.ne_zero,
              hD_deg] at hlt
            have hlt' : ((Polynomial.X ^ j.1 * g) %ₘ D).natDegree < e := WithBot.coe_lt_coe.mp hlt
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro r _
          have : r.1 ≠ m := by omega
          simp [this]
    rw [hmod_eq]
    have hcong : (((Polynomial.X ^ j.1 * g) %ₘ D) * f) %ₘ D =
        (Polynomial.X ^ j.1 * (f * g)) %ₘ D := by
      have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ j.1 * g) D
      have hdiff : Polynomial.X ^ j.1 * (f * g) =
          ((Polynomial.X ^ j.1 * g) %ₘ D) * f + D * (((Polynomial.X ^ j.1 * g) /ₘ D) * f) := by
        calc Polynomial.X ^ j.1 * (f * g)
            = (Polynomial.X ^ j.1 * g) * f := by ring
          _ = ((Polynomial.X ^ j.1 * g) %ₘ D + D * ((Polynomial.X ^ j.1 * g) /ₘ D)) * f := by rw [h1]
          _ = ((Polynomial.X ^ j.1 * g) %ₘ D) * f + D * (((Polynomial.X ^ j.1 * g) /ₘ D) * f) := by ring
      rw [hdiff, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hD_monic).mpr (dvd_mul_right D _), add_zero]
    rw [hcong]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

set_option maxHeartbeats 2000000 in
lemma modMulMat_one (e : ℕ) {D : R[X]} (hD_monic : D.Monic) (hD_deg : D.natDegree = e) :
    modMulMat e D 1 = 1 := by
  by_cases hnt : Nontrivial R
  · ext i j
    unfold modMulMat
    rw [mul_one, Matrix.one_apply]
    have hlt : (Polynomial.X ^ j.1 : R[X]).degree < D.degree := by
      rw [Polynomial.degree_eq_natDegree hD_monic.ne_zero, hD_deg]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le j.1) (WithBot.coe_lt_coe.mpr j.2)
    rw [(Polynomial.modByMonic_eq_self_iff hD_monic).mpr hlt, Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [hij, hne]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _



set_option maxHeartbeats 2000000 in
theorem isUnit_det_modMulMat_of_bezout (e : ℕ) {D f E : R[X]}
    (hD_monic : D.Monic) (hD_deg : D.natDegree = e)
    (hE : (E * f) %ₘ D = 1 %ₘ D) :
    IsUnit (modMulMat e D f).det := by
  have hmul : modMulMat e D f * modMulMat e D E = 1 := by
    rw [modMulMat_mul e hD_monic hD_deg, mul_comm f E]
    have heq : modMulMat e D (E * f) = modMulMat e D 1 := by
      ext i j
      unfold modMulMat
      have h1 := Polynomial.modByMonic_add_div (E * f) D
      have h2 := Polynomial.modByMonic_add_div (1 : R[X]) D
      have hdiff : Polynomial.X ^ j.1 * (E * f) =
          Polynomial.X ^ j.1 * 1 +
            D * (Polynomial.X ^ j.1 * ((E * f) /ₘ D - 1 /ₘ D)) := by
        calc Polynomial.X ^ j.1 * (E * f)
            = Polynomial.X ^ j.1 * ((E * f) %ₘ D + D * ((E * f) /ₘ D)) := by rw [h1]
          _ = Polynomial.X ^ j.1 * (1 %ₘ D + D * ((E * f) /ₘ D)) := by rw [hE]
          _ = Polynomial.X ^ j.1 * ((1 %ₘ D + D * (1 /ₘ D)) + D * ((E * f) /ₘ D - 1 /ₘ D)) := by ring
          _ = Polynomial.X ^ j.1 * 1 + D * (Polynomial.X ^ j.1 * ((E * f) /ₘ D - 1 /ₘ D)) := by
                rw [h2]; ring
      rw [hdiff, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hD_monic).mpr (dvd_mul_right D _), add_zero]
    rw [heq, modMulMat_one e hD_monic hD_deg]
  have hdet : (modMulMat e D f).det * (modMulMat e D E).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_of_mul_eq_one' hdet



set_option maxHeartbeats 2000000 in
def modCramerVec (e : ℕ) {D f : R[X]} (hu : IsUnit (modMulMat e D f).det) : Fin e → R :=
  (↑hu.unit⁻¹ : R) • ((modMulMat e D f).adjugate.mulVec (fun k => if k.1 = 0 then 1 else 0))

set_option maxHeartbeats 2000000 in
lemma modMulMat_mulVec_modCramerVec (e : ℕ) {D f : R[X]} (hu : IsUnit (modMulMat e D f).det) :
    (modMulMat e D f).mulVec (modCramerVec e hu) = fun k => if k.1 = 0 then 1 else 0 := by
  unfold modCramerVec
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have h1 : (↑hu.unit⁻¹ : R) * (modMulMat e D f).det = 1 := by simp
  rw [h1, one_smul]

set_option maxHeartbeats 2000000 in
lemma modMulMat_mulVec_injective (e : ℕ) {D f : R[X]} (hu : IsUnit (modMulMat e D f).det) :
    Function.Injective (modMulMat e D f).mulVec := by
  intro v₁ v₂ hv
  have h1 := congrArg (fun w => (↑hu.unit⁻¹ : R) • ((modMulMat e D f).adjugate.mulVec w)) hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    smul_smul, smul_smul] at h1
  have h2 : (↑hu.unit⁻¹ : R) * (modMulMat e D f).det = 1 := by simp
  rwa [h2, one_smul, one_smul] at h1



set_option maxHeartbeats 2000000 in
theorem det_modMulMat_ne_zero_iff_isCoprime {k : Type*} [Field k] (e : ℕ) {D f : k[X]}
    (hD_monic : D.Monic) (hD_deg : D.natDegree = e) :
    (modMulMat e D f).det ≠ 0 ↔ IsCoprime f D := by
  constructor
  · intro hne
    by_cases he0 : e = 0
    · subst he0
      have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hD_monic hD_deg
      rw [hD1]; exact isCoprime_one_right
    · have hu : IsUnit (modMulMat e D f).det := isUnit_iff_ne_zero.mpr hne
      let v := modCramerVec e hu
      have hmod1 : (modPoly e v * f) %ₘ D = 1 := by
        ext m
        by_cases hm : m < e
        · have hmv := congrFun (modMulMat_mulVec_modCramerVec e hu) ⟨m, hm⟩
          rw [modMulMat_mulVec_eq_coeff e hD_monic] at hmv
          rw [hmv, Polynomial.coeff_one]
        · rw [Polynomial.coeff_one]
          have hm0 : m ≠ 0 := by omega
          simp only [hm0, ↓reduceIte]
          by_cases h0 : (modPoly e v * f) %ₘ D = 0
          · simp [h0]
          · have hlt := Polynomial.degree_modByMonic_lt (modPoly e v * f) hD_monic
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hD_monic.ne_zero,
              hD_deg] at hlt
            have hlt' : ((modPoly e v * f) %ₘ D).natDegree < e := WithBot.coe_lt_coe.mp hlt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨modPoly e v, -((modPoly e v * f) /ₘ D), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div (modPoly e v * f) D
      rw [hmod1] at hdiv
      linear_combination -hdiv
  · rintro ⟨E, Q, hEQ⟩
    have hE : (E * f) %ₘ D = 1 %ₘ D := by
      have h1 : E * f = 1 + D * (-Q) := by linear_combination hEQ
      rw [h1, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hD_monic).mpr (dvd_mul_right D _), add_zero]
    exact (isUnit_det_modMulMat_of_bezout e hD_monic hD_deg hE).ne_zero

end GenericMatrices
set_option maxHeartbeats 2000000 in
abbrev AuxIdx {s : ℕ} (n : Fin s → ℕ) (e : ℕ) :=
  (Σ i : Fin s, Fin (2 * n i - 1)) ⊕ Fin e


set_option maxHeartbeats 2000000 in
theorem card_auxIdx {s : ℕ} (n : Fin s → ℕ) (hn : ∀ i, 1 ≤ n i) (e : ℕ) :
    Fintype.card (AuxIdx n e) = 2 * (∑ i : Fin s, n i) - s + e := by
  simp only [AuxIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  congr 1
  have hsum : (∑ i : Fin s, (2 * n i - 1)) + ∑ _i : Fin s, 1 = 2 * ∑ i : Fin s, n i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hn i
    omega
  have hs_eq : (∑ _i : Fin s, 1) = s := by simp
  rw [hs_eq] at hsum
  omega
section
variable (k : Type) [Field k]
set_option maxHeartbeats 2000000 in
abbrev CoordX0 (k : Type) (L : ℕ) [Field k] := MvPolynomial (Fin L) k
set_option maxHeartbeats 2000000 in
def WpolyX0 (L : ℕ) : (CoordX0 k L)[X] :=
  ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 (MvPolynomial.X ℓ)


set_option maxHeartbeats 2000000 in
def FpolyX0 {L s : ℕ} (a b : Fin s → k[X]) (i : Fin s) :
    (CoordX0 k L)[X] :=
  (a i).map (algebraMap k _) * WpolyX0 k L + (b i).map (algebraMap k _)
set_option maxHeartbeats 2000000 in
lemma totalDegree_coeff_FpolyX0_le_one {L s : ℕ} (a b : Fin s → k[X]) (i : Fin s) (m : ℕ) :
    ((FpolyX0 k (L := L) a b i).coeff m).totalDegree ≤ 1 := by
  unfold FpolyX0 WpolyX0
  rw [Polynomial.coeff_add, Finset.mul_sum, coeff_finset_sum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_sum_le _ _ 1 fun ℓ _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm _ (Polynomial.C _),
      mul_assoc, Polynomial.coeff_C_mul]
    have h1 : (MvPolynomial.X ℓ : CoordX0 k L).totalDegree ≤ 1 := by
      simp
    have h2 : (((a i).map (algebraMap k (CoordX0 k L)) *
        Polynomial.X ^ ℓ.1).coeff m).totalDegree ≤ 0 := by
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs
      · rw [Polynomial.coeff_map]
        change (MvPolynomial.C _).totalDegree ≤ 0
        simp
      · simp
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · rw [Polynomial.coeff_map]
    change (MvPolynomial.C _).totalDegree ≤ 1
    simp
set_option maxHeartbeats 2000000 in
lemma totalDegree_coeff_modByMonic_const_le_one {σ : Type*} {D : k[X]} (hD : D.Monic)
    (P : (MvPolynomial σ k)[X]) (hP : ∀ m, (P.coeff m).totalDegree ≤ 1) :
    ∀ m, ((P %ₘ (D.map (algebraMap k (MvPolynomial σ k)))).coeff m).totalDegree ≤ 1 := by
  have hdecomp : P %ₘ (D.map (algebraMap k (MvPolynomial σ k))) =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff m) * ((Polynomial.X ^ m %ₘ D).map (algebraMap k (MvPolynomial σ k))) := by
    have hPsum : P = ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    conv_lhs => rw [hPsum]
    have hmod_sum : ∀ (t : Finset ℕ) (g : ℕ → (MvPolynomial σ k)[X]),
        (∑ m ∈ t, g m) %ₘ (D.map (algebraMap k _)) =
          ∑ m ∈ t, (g m %ₘ (D.map (algebraMap k _))) := by
      intro t g
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Polynomial.add_modByMonic, ih, Finset.sum_cons]
    rw [hmod_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_modByMonic' _ _ (hD.map _), Polynomial.map_modByMonic (algebraMap k _) hD,
      Polynomial.map_pow, Polynomial.map_X]
  intro m
  rw [hdecomp, coeff_finset_sum]
  refine totalDegree_sum_le _ _ 1 fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hconst : (algebraMap k (MvPolynomial σ k) ((Polynomial.X ^ j %ₘ D).coeff m)).totalDegree ≤ 0 := by
    change (MvPolynomial.C _).totalDegree ≤ 0; simp
  exact (MvPolynomial.totalDegree_mul _ _).trans (by have := hP j; omega)
end
set_option maxHeartbeats 2000000 in
theorem sylv_solve {k : Type} [Field k] {n : ℕ} (hn : 1 ≤ n)
    {f g : k[X]} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (hg_deg : g = 0 ∨ g.natDegree < n) (v : Fin (2*n-1) → k)
    (he : (sylvMat hn f g).mulVec v = fun j => if j.val = 0 then 1 else 0) :
    (sylvMat hn f g).det ≠ 0 := by
    apply (det_sylvMat_ne_zero_iff_isCoprime hn hf_monic hf_deg hg_deg).mpr
    refine ⟨sylvPolyA hn v, sylvPolyB hn v, ?_⟩
    ext m
    by_cases hm : m < 2 * n - 1
    · have hmv := congrFun he ⟨m, hm⟩
      rw [sylvMat_mulVec_eq_coeff] at hmv
      rw [hmv, Polynomial.coeff_one]
    · rw [sylvPoly_mul_add_coeff_eq_zero_of_ge hn (le_of_eq hf_deg) hg_deg v (by omega),
        Polynomial.coeff_one]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
set_option maxHeartbeats 2000000 in
theorem mod_solve {k : Type} [Field k] (e : ℕ) {D f : k[X]}
    (hD_monic : D.Monic) (hD_deg : D.natDegree = e)
    (v : Fin e → k)
    (he : (modMulMat e D f).mulVec v = fun j => if j.val = 0 then 1 else 0) :
    (modMulMat e D f).det ≠ 0 := by
    apply (det_modMulMat_ne_zero_iff_isCoprime e hD_monic hD_deg).mpr
    by_cases he0 : e = 0
    · subst he0
      have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hD_monic hD_deg
      rw [hD1]; exact isCoprime_one_right
    · have hmod1 : (modPoly e v * f) %ₘ D = 1 := by
        ext m
        by_cases hm : m < e
        · have hmv := congrFun he ⟨m, hm⟩
          rw [modMulMat_mulVec_eq_coeff e hD_monic] at hmv
          rw [hmv, Polynomial.coeff_one]
        · rw [Polynomial.coeff_one]
          have hm0 : m ≠ 0 := by omega
          simp only [hm0, ↓reduceIte]
          by_cases h0 : (modPoly e v * f) %ₘ D = 0
          · simp [h0]
          · have hlt := Polynomial.degree_modByMonic_lt (modPoly e v * f) hD_monic
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hD_monic.ne_zero,
              hD_deg] at hlt
            have hlt' : ((modPoly e v * f) %ₘ D).natDegree < e := WithBot.coe_lt_coe.mp hlt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨modPoly e v, -((modPoly e v * f) /ₘ D), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div (modPoly e v * f) D
      rw [hmod1] at hdiv
      linear_combination -hdiv
end
end AstraBez


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBezAlgebra
section
section
open Polynomial Matrix
namespace AstraBez
noncomputable section



section
variable {k : Type} [Field k] {J : Type} [Fintype J] [DecidableEq J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (A : ∀ j, Matrix (I j) (I j) k)
omit [∀ j, DecidableEq (I j)] in
set_option maxHeartbeats 1900000 in
lemma diag_on (x : (Σ j, I j) → k) (j : J) (i : I j) :
    (blockDiagonal' A *ᵥ x) ⟨j,i⟩ = (A j *ᵥ (x ∘ Sigma.mk j)) i := by
  simp only [mulVec,dotProduct,Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    apply Finset.sum_eq_zero
    intro i' _
    rw [blockDiagonal'_apply_ne _ _ _ h.symm,zero_mul]
  · simp

set_option maxHeartbeats 1900000 in
lemma diag_det : (blockDiagonal' A).det ≠ 0 ↔ ∀ j, (A j).det ≠ 0 := by
  have stage {V : Type} [Fintype V] [DecidableEq V] (B : Matrix V V k) :
      B.det ≠ 0 ↔ Function.Surjective B.mulVec := by
    rw [mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  simp only [stage]
  constructor
  · intro h j y
    let v : (Σ j, I j) → k := Function.extend (Sigma.mk j) y 0
    obtain ⟨x,hx⟩ := h v
    refine ⟨x ∘ Sigma.mk j,funext fun i => ?_⟩
    rw [← diag_on A, hx]
    exact Function.Injective.extend_apply (fun _ _ h' => by simpa using h') _ _ _
  · intro h y
    choose v hv using fun j => h j (y ∘ Sigma.mk j)
    refine ⟨fun a => v a.fst a.snd,?_⟩
    ext ⟨j,i⟩
    rw [diag_on A]
    exact congrFun (hv j) i
end

variable {k : Type} [Field k] {s : ℕ} (L : ℕ) (a b : Fin s → k[X]) (D : k[X])
    (hs : 1 ≤ s) (hpos : ∀ i, 0 < (b i).natDegree)
set_option maxHeartbeats 1900000 in
abbrev Idx := AuxIdx (fun i => (b i).natDegree) D.natDegree
set_option maxHeartbeats 1900000 in
abbrev F (i : Fin s) := FpolyX0 k (L:=L) a b i
set_option maxHeartbeats 1900000 in
abbrev scaled (i : Fin s) :=
  C (MvPolynomial.C ((b i).leadingCoeff⁻¹) : CoordX0 k L) * F L a b i
set_option maxHeartbeats 1900000 in
abbrev monD := C D.leadingCoeff⁻¹ * D
set_option maxHeartbeats 1900000 in
abbrev Dc := (monD D).map (MvPolynomial.C : k →+* CoordX0 k L)
set_option maxHeartbeats 1900000 in
abbrev block (hpos : ∀ i, 0 < (b i).natDegree) (i : Fin s) := sylvMat (hpos i) (scaled L a b i) (F L a b i).derivative
set_option maxHeartbeats 1900000 in
abbrev tailBlock := modMulMat D.natDegree (Dc L D) (F L a b ⟨0,hs⟩)
set_option maxHeartbeats 1900000 in
def M (hpos : ∀ i, 0 < (b i).natDegree) : Matrix (Idx b D) (Idx b D) (CoordX0 k L) :=
  fromBlocks (blockDiagonal' (block L a b hpos)) 0 0 (tailBlock L a b D hs)
set_option maxHeartbeats 1900000 in
def e : Idx b D → k := Sum.elim (fun i => if i.snd.val = 0 then 1 else 0)
      (fun j => if j.val = 0 then 1 else 0)
include hpos in
set_option maxHeartbeats 1900000 in
theorem card_idx : Fintype.card (Idx b D) = 2 * (∑ i, (b i).natDegree) - s + D.natDegree :=
  card_auxIdx (fun i => (b i).natDegree) hpos _

set_option maxHeartbeats 1900000 in
lemma monD_data (hD : D ≠ 0) : (monD D).Monic ∧ (monD D).natDegree = D.natDegree := by
  have hc := leadingCoeff_ne_zero.mpr hD
  constructor
  · rw [monD,Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hc]
  · exact natDegree_C_mul (inv_ne_zero hc)
set_option maxHeartbeats 1900000 in
lemma scaled_data (i : Fin s)
    (hb : b i ≠ 0) (hdeg : a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) :
    (scaled L a b i).Monic ∧ (scaled L a b i).natDegree = (b i).natDegree := by
  let emb : k →+* CoordX0 k L := MvPolynomial.C
  have hemb : Function.Injective emb := MvPolynomial.C_injective (Fin L) k
  have hbm : (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).Monic := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul]
    have hmon : (Polynomial.C (b i).leadingCoeff⁻¹ * b i).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb)]
    exact hmon.map emb
  have hdeg_b : (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).natDegree = (b i).natDegree := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hemb,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb))]
  unfold scaled F FpolyX0
  rw [mul_add]
  rcases hdeg with ha0 | hlt
  · simpa [ha0] using And.intro hbm hdeg_b
  · have hdeg_aW : ((Polynomial.C (emb (b i).leadingCoeff⁻¹) *
        ((a i).map emb * WpolyX0 k L))).degree <
        (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).degree := by
      rw [Polynomial.degree_eq_natDegree hbm.ne_zero, hdeg_b]
      by_cases hW0 : WpolyX0 k L = 0
      · simp [hW0]
      by_cases ha_eq0 : a i = 0
      · simp [ha_eq0]
      have hLpos : 0 < L := by
        by_contra hL0
        have : L = 0 := by omega
        subst this
        exact hW0 (by simp [WpolyX0])
      have hdegW : (WpolyX0 k L).natDegree < L := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hW0]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (L : WithBot ℕ) from WithBot.bot_lt_coe L)).mpr ?_
        intro ℓ _
        exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.mpr ℓ.2)
      have hdegA : ((a i).map emb).natDegree = (a i).natDegree :=
        Polynomial.natDegree_map_eq_of_injective hemb (a i)
      have hcne : emb (b i).leadingCoeff⁻¹ ≠ 0 := by
        intro h0
        have : (b i).leadingCoeff⁻¹ = 0 := hemb (h0.trans (map_zero emb).symm)
        exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb) this
      calc (Polynomial.C (emb (b i).leadingCoeff⁻¹) * ((a i).map emb * WpolyX0 k L)).degree
          = ((a i).map emb * WpolyX0 k L).degree := Polynomial.degree_C_mul hcne
        _ ≤ ((a i).map emb).degree + (WpolyX0 k L).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ ((a i).map emb).natDegree + (WpolyX0 k L).natDegree :=
            (add_le_add Polynomial.degree_le_natDegree Polynomial.degree_le_natDegree)
        _ < ((b i).natDegree : WithBot ℕ) := by
            rw [hdegA]
            exact_mod_cast (show (a i).natDegree + (WpolyX0 k L).natDegree < (b i).natDegree by omega)
    rw [add_comm]
    refine ⟨hbm.add_of_left hdeg_aW,?_⟩
    exact (Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_aW).trans hdeg_b

set_option maxHeartbeats 1900000 in
lemma degree_M (hD : D ≠ 0) (i j : Idx b D) :
    (M L a b D hs hpos i j).totalDegree ≤ 1 := by
  have hf (t m) := totalDegree_coeff_FpolyX0_le_one k (L:=L) a b t m
  have hv (t : Fin s) (m : ℕ) : ((F L a b t).derivative.coeff m).totalDegree ≤ 1 := by
    rw [coeff_derivative]
    have hc : ((m : CoordX0 k L) + 1) = MvPolynomial.C ((m : k) + 1) := by simp
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [hc,MvPolynomial.totalDegree_C,add_zero]
    exact hf t _
  unfold M
  rcases i with ⟨⟨u,i⟩⟩ | i <;> rcases j with ⟨⟨v,j⟩⟩ | j
  · rw [fromBlocks_apply₁₁]
    by_cases h : u=v
    · subst v
      rw [blockDiagonal'_apply_eq]
      unfold block sylvMat
      cases hk : (sylvEquiv (hpos u)).symm j with
      | inl y =>
        dsimp only
        rw [coeff_X_pow_mul']
        split_ifs
        · rw [scaled,coeff_C_mul]
          apply (MvPolynomial.totalDegree_mul _ _).trans
          rw [MvPolynomial.totalDegree_C,zero_add]
          exact hf u _
        · simp
      | inr y =>
        dsimp only
        rw [coeff_X_pow_mul']
        split_ifs
        · exact hv u _
        · simp
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      simp
  · simp
  · simp
  · rw [fromBlocks_apply₂₂]
    unfold tailBlock modMulMat
    apply totalDegree_coeff_modByMonic_const_le_one k (monD_data D hD).1
    intro m
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hf _ _
    · simp

variable {Ω : Type} [Field Ω] (φ : CoordX0 k L →+* Ω)
set_option maxHeartbeats 1900000 in
lemma map_block (i : Fin s) :
    (block L a b hpos i).map φ =
    sylvMat (hpos i) ((scaled L a b i).map φ) ((F L a b i).map φ).derivative := by
  rw [block,sylvMat_map,derivative_map]
set_option maxHeartbeats 1900000 in
lemma map_tail (hD : D ≠ 0) :
    (tailBlock L a b D hs).map φ =
    modMulMat D.natDegree ((Dc L D).map φ) ((F L a b ⟨0,hs⟩).map φ) :=
  modMulMat_map φ _ ((monD_data D hD).1.map _) _
set_option maxHeartbeats 1900000 in
lemma map_M :
    (M L a b D hs hpos).map φ =
      fromBlocks (blockDiagonal' (fun i => (block L a b hpos i).map φ)) 0 0
        ((tailBlock L a b D hs).map φ) := by
  rw [M,fromBlocks_map,blockDiagonal'_map _ _ (map_zero φ)]
  congr 1 <;> ext <;> simp
set_option maxHeartbeats 1900000 in
lemma map_det :
    φ (M L a b D hs hpos).det ≠ 0 ↔
    (∀ i, ((block L a b hpos i).map φ).det ≠ 0) ∧ ((tailBlock L a b D hs).map φ).det ≠ 0 := by
  rw [RingHom.map_det]
  change ((M L a b D hs hpos).map φ).det ≠ 0 ↔ _
  rw [map_M,det_fromBlocks_zero₂₁,mul_ne_zero_iff,diag_det]
variable (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
  (hD : D ≠ 0)
include hpos in
set_option maxHeartbeats 1900000 in
lemma derivative_deg (i : Fin s) (hb' : b i ≠ 0)
    (hdeg' : a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) :
    (((F L a b i).map φ).derivative).natDegree < (b i).natDegree := by
  have hne : φ (MvPolynomial.C (b i).leadingCoeff⁻¹) ≠ 0 :=
    (gouGuard_AstraGWXBudget_map_ne_zero (φ.comp MvPolynomial.C)).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hb'))
  obtain ⟨hm,hd⟩ := scaled_data L a b i hb' hdeg'
  have hn := (hm.natDegree_map φ).trans hd
  rw [scaled,Polynomial.map_mul,Polynomial.map_C,natDegree_C_mul hne] at hn
  exact (natDegree_derivative_lt (by rw [hn];exact (hpos i).ne')).trans_eq hn

include hb hdeg hD in
set_option maxHeartbeats 1900000 in
theorem det_of_solution (x : Idx b D → Ω)
    (hx : (M L a b D hs hpos).map φ *ᵥ x = φ ∘ (MvPolynomial.C ∘ e b D)) :
    φ (M L a b D hs hpos).det ≠ 0 := by
  rw [map_M,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero] at hx
  rw [map_det]
  constructor
  · intro i
    obtain ⟨hm,hd⟩ := scaled_data L a b i (hb i) (hdeg i)
    rw [map_block]
    apply sylv_solve (hpos i) (hm.map φ) ((hm.natDegree_map φ).trans hd)
      (Or.inr (derivative_deg L a b hpos φ i (hb i) (hdeg i))) (fun j => x (Sum.inl ⟨i,j⟩))
    funext j
    have h := congrFun hx (Sum.inl ⟨i,j⟩)
    simp only [Sum.elim_inl,diag_on] at h
    rw [map_block] at h
    simpa [Function.comp_def,e,apply_ite] using h
  · obtain ⟨hm,hd⟩ := monD_data D hD
    have hc : (Dc L D).Monic := hm.map _
    rw [map_tail L a b D hs φ hD]
    apply mod_solve _ (hc.map φ) ((hc.natDegree_map φ).trans
      ((hm.natDegree_map (MvPolynomial.C : k →+* CoordX0 k L)).trans hd)) (x ∘ Sum.inr)
    funext j
    have h := congrFun hx (Sum.inr j)
    simp only [Sum.elim_inr, map_tail L a b D hs φ hD] at h
    simpa [Function.comp_def,e,apply_ite] using h
variable [IsAlgClosed Ω]
include hb hdeg hD in
set_option maxHeartbeats 1900000 in
theorem roots_iff :
    φ (M L a b D hs hpos).det ≠ 0 ↔
      ∀ t : Ω, ¬ ((∃ i, ((F L a b i).map φ).eval t = 0 ∧
        ((F L a b i).map φ).derivative.eval t = 0) ∨
        ((D.map (φ.comp MvPolynomial.C)).eval t = 0 ∧
        ((F L a b ⟨0,hs⟩).map φ).eval t = 0)) := by
  have hev (t : Ω) (f : Polynomial Ω) : aeval t f = f.eval t := rfl
  have hi (i : Fin s) : ((block L a b hpos i).map φ).det ≠ 0 ↔
      ∀ t : Ω, ((F L a b i).map φ).eval t ≠ 0 ∨
      ((F L a b i).map φ).derivative.eval t ≠ 0 := by
    obtain ⟨hm,hd⟩ := scaled_data L a b i (hb i) (hdeg i)
    have hu : φ (MvPolynomial.C (b i).leadingCoeff⁻¹) ≠ 0 :=
      (gouGuard_AstraGWXBudget_map_ne_zero (φ.comp MvPolynomial.C)).mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr (hb i)))
    rw [map_block,det_sylvMat_ne_zero_iff_isCoprime (hpos i) (hm.map φ)
      ((hm.natDegree_map φ).trans hd) (Or.inr (derivative_deg L a b hpos φ i (hb i) (hdeg i))),
      Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω]
    simp only [hev,scaled,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,
      mul_ne_zero_iff,and_iff_right hu]
  have ht : ((tailBlock L a b D hs).map φ).det ≠ 0 ↔
      ∀ t : Ω, ((F L a b ⟨0,hs⟩).map φ).eval t ≠ 0 ∨
        (D.map (φ.comp MvPolynomial.C)).eval t ≠ 0 := by
    obtain ⟨hm,hd⟩ := monD_data D hD
    have hc : (Dc L D).Monic := hm.map _
    have hu : (φ.comp MvPolynomial.C) D.leadingCoeff⁻¹ ≠ 0 :=
      (gouGuard_AstraGWXBudget_map_ne_zero (φ.comp MvPolynomial.C)).mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))
    change φ (MvPolynomial.C D.leadingCoeff⁻¹) ≠ 0 at hu
    rw [map_tail L a b D hs φ hD, det_modMulMat_ne_zero_iff_isCoprime _ (hc.map φ)
      ((hc.natDegree_map φ).trans ((hm.natDegree_map (MvPolynomial.C : k →+* CoordX0 k L)).trans hd)),
      Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω]
    simp only [hev,Dc,Polynomial.map_map,monD,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,
      mul_ne_zero_iff,and_iff_right hu]
  rw [map_det,ht]
  simp_rw [hi]
  constructor
  · rintro ⟨h,h'⟩ t (⟨i,hf,hg⟩|⟨hd,hf⟩)
    · exact (h i t).elim (fun z => z hf) (fun z => z hg)
    · exact (h' t).elim (fun z => z hf) (fun z => z hd)
  · intro h
    constructor
    · intro i t
      by_cases hf : ((F L a b i).map φ).eval t = 0
      · exact Or.inr (fun hg => h t (Or.inl ⟨i,hf,hg⟩))
      · exact Or.inl hf
    · intro t
      by_cases hf : ((F L a b ⟨0,hs⟩).map φ).eval t = 0
      · exact Or.inr (fun hd => h t (Or.inr ⟨hd,hf⟩))
      · exact Or.inl hf


end
end AstraBez


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBezGeom
section
section
namespace AstraBez
theorem open_iff {R : Type} [CommRing R] (x : PrimeSpectrum R) (U : Set (PrimeSpectrum R)) (det : R)
    (h : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : R →+* Ω) (p : PrimeSpectrum Ω),
      PrimeSpectrum.comap φ p ∈ U ↔ φ det ≠ 0) :
    x ∈ U ↔ det ∉ x.asIdeal := by
  classical
  let B := R ⧸ x.asIdeal
  let T := FractionRing B
  let Ω := AlgebraicClosure T
  let φ : R →+* Ω :=
    (algebraMap T Ω).comp ((algebraMap B T).comp (Ideal.Quotient.mk x.asIdeal))
  let p : PrimeSpectrum Ω := ⟨⊥,inferInstance⟩
  have hφ (w : R) : φ w = 0 ↔ w ∈ x.asIdeal := by
    unfold φ
    rw [RingHom.comp_apply,RingHom.comp_apply,
      (algebraMap T Ω).injective.eq_iff' (map_zero _),
      (IsFractionRing.injective B T).eq_iff' (map_zero _),
      Ideal.Quotient.eq_zero_iff_mem]
  have he : PrimeSpectrum.comap φ p = x := by
    ext w
    exact hφ w
  have hu := h φ p
  rw [he] at hu
  exact hu.trans (not_congr (hφ det))

end AstraBez

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBezOpen
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraGWX AstraHermite
namespace AstraBez
noncomputable section


variable {k : Type} [Field k] (L r : ℕ)
  {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
  (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
  (hD : D ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)
set_option maxHeartbeats 1800000 in
theorem mem_iff (x : PrimeSpectrum (MvPolynomial (Fin L) k)) :
    x ∈ (zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD) ↔
      (M L a b D hs hpos).det ∉ x.asIdeal := by
  apply AstraBez.open_iff
  intro Ω _ _ φ p
  classical
  have hu := memU L r a b D hs hb hdeg hD φ p
  change PrimeSpectrum.comap φ p ∈ _ ↔ _ at hu
  rw [Finset.eq_empty_iff_forall_notMem] at hu
  refine hu.trans ?_
  refine Iff.trans ?_ (roots_iff L a b D hs hpos φ hb hdeg hD).symm
  exact forall_congr' fun t => not_congr
    (GouGWXOnePointRealJ.mem_badRootsFinset L a b D hs φ hb hdeg hD t)

end
end AstraBez


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGWXBudget
section
section
open CategoryTheory AlgebraicGeometry AstraHermite Polynomial AstraBez
namespace AstraGWX
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)

include hpos in
set_option maxHeartbeats 1800000 in
theorem bezoutBound (hr : ∑ i, (b i).natDegree = r)
    (hn : (2:k) ≠ 0) (hk : AstraElim.Cubics k (L+2*(2*r-s+D.natDegree))) :
    ∃ (n : ℕ), n = L+(2*r-s+D.natDegree) ∧
      ∃ (i : (((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD)) : Scheme) ⟶ aff k (Fin n)) (_ : IsClosedImmersion i),
        ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD)).ι ≫ aC k (Fin L) = i ≫ aC k (Fin n) ∧ ∀ S : Finset ℤ,
         ∏ q ∈ S, AstraK2.openCard k n (complement i) (q+1) ≤ 2^(6*5^(2*n-L)) := by
  let i₀ : Fin s := ⟨0,hs⟩
  have : Nonempty (Idx b D) := ⟨Sum.inl ⟨i₀,⟨0,(by change 0 < 2 * (b i₀).natDegree - 1; have hi := hpos i₀; omega)⟩⟩⟩
  refine ⟨_,rfl,AstraMatrix.graphBudget (M L a b D hs hpos) (e b D) ?_ _ ?_ ?_
    (degree_M L a b D hs hpos hD) hn hk⟩
  · intro Ω _ _ φ x hx
    exact det_of_solution (L := L) (a := a) (b := b) (D := D) (hs := hs) (hpos := hpos) (φ := φ) (hb := hb) (hdeg := hdeg) (hD := hD) x hx
  · exact mem_iff L r a b D hs hb hdeg hD hpos
  · rw [card_idx b D hpos,hr]

end
end AstraGWX

end
end
