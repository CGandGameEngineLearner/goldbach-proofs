import Conjectures.Liuxiv.SimpleSubquotientDirectSum
import Mathlib.RingTheory.PowerSeries.Basic

open PowerSeries
open Liuxiv.SimpleSubquotientDirectSum

namespace Liuxiv.EisensteinLeadingEigenfunction


theorem exists_coeff_ne_zero {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) : ∃ n : ℕ, ∃ x : X, PowerSeries.coeff n (F x) ≠ 0 := by
  obtain ⟨x, hx⟩ := hF
  by_contra! h
  apply hx
  ext n
  simp [h]

noncomputable def minOrder {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) : ℕ := by
  classical
  exact Nat.find (exists_coeff_ne_zero F hF)

theorem minOrder_spec {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) : ∃ x : X, PowerSeries.coeff (minOrder F hF) (F x) ≠ 0 := by
  classical
  exact Nat.find_spec (exists_coeff_ne_zero F hF)

theorem coeff_lt_minOrder_eq_zero {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) {j : ℕ} (hj : j < minOrder F hF)
    (x : X) : PowerSeries.coeff j (F x) = 0 := by
  classical
  by_contra h
  exact Nat.find_min (exists_coeff_ne_zero F hF) hj ⟨x, h⟩

theorem minOrder_eq_iff {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0)
    (n : ℕ) : minOrder F hF = n ↔ (∃ x : X, PowerSeries.coeff n (F x) ≠ 0) ∧ (∀ j < n, ∀ x : X, PowerSeries.coeff j (F x) = 0) := by
  constructor
  · rintro rfl
    exact ⟨minOrder_spec F hF, fun _ hj => coeff_lt_minOrder_eq_zero F hF hj⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨y, hy⟩ := minOrder_spec F hF
    exact le_antisymm (le_of_not_gt fun lt => hx (coeff_lt_minOrder_eq_zero F hF lt x))
      (le_of_not_gt fun lt => hy (h _ lt y))

noncomputable def leadingCoeff {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) : X → k := fun x => coeff (minOrder F hF) (F x)

theorem leadingCoeff_ne_zero {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0) : leadingCoeff F hF ≠ 0 := by
  obtain ⟨x, hx⟩ := minOrder_spec F hF
  exact fun h => hx (congrFun h x)

theorem coeff_mul_minOrder {k X : Type*} [CommRing k]
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0)
    (lam : PowerSeries k)
    (x : X) : PowerSeries.coeff (minOrder F hF) (lam * F x) = PowerSeries.constantCoeff lam * leadingCoeff F hF x := by
  rw [coeff_mul, Finset.sum_eq_single (0, minOrder F hF)]
  · simp [leadingCoeff]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    have lt : j < minOrder F hF := by
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [coeff_lt_minOrder_eq_zero F hF lt]
  · simp

def heckeOp {k X G : Type*} [CommRing k]
    (act : X → G → X) (h : G →₀ k) (φ : X → k) : X → k := fun x => ∑ g ∈ h.support, h g * φ (act x g)

noncomputable def heckeOpSeries {k X G : Type*} [CommRing k]
    (act : X → G → X) (h : G →₀ k)
    (F : X → PowerSeries k) : X → PowerSeries k := fun x => ∑ g ∈ h.support, h g • F (act x g)

theorem coeff_heckeOpSeries {k X G : Type*} [CommRing k]
    (act : X → G → X) (h : G →₀ k)
    (F : X → PowerSeries k)
    (n : ℕ)
    (x : X) : PowerSeries.coeff n (heckeOpSeries act h F x) = heckeOp act h (fun y => PowerSeries.coeff n (F y)) x := by
  simp [heckeOpSeries, heckeOp]

theorem leadingCoeff_invariant {k X G : Type*} [CommRing k]
    (act : X → G → X)
    (K : Set G)
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0)
    (hK : ∀ x : X, ∀ u ∈ K, F (act x u) = F x) : ∀ x : X, ∀ u ∈ K, leadingCoeff F hF (act x u) = leadingCoeff F hF x := by
  intro x u hu
  simp only [leadingCoeff, hK x u hu]

theorem leadingCoeff_hecke_eigen {k X G : Type*} [CommRing k]
    (act : X → G → X) (h : G →₀ k)
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0)
    (lam : PowerSeries k)
    (heig : ∀ x : X, heckeOpSeries act h F x = lam * F x) : heckeOp act h (leadingCoeff F hF) = PowerSeries.constantCoeff lam • leadingCoeff F hF := by
  funext x
  exact (coeff_heckeOpSeries act h F (minOrder F hF) x).symm.trans
    ((congrArg (coeff (minOrder F hF)) (heig x)).trans (coeff_mul_minOrder F hF lam x))

theorem leadingCoeff_hecke_eigen_family {k X G Place : Type*} [CommRing k]
    (U : Set Place) (HAlg : Place → Type*)
    (act : X → G → X)
    (op : ∀ v, HAlg v → (G →₀ k))
    (F : X → PowerSeries k)
    (hF : ∃ x, F x ≠ 0)
    (chi : ∀ v, HAlg v → PowerSeries k)
    (heig : ∀ v ∈ U, ∀ a : HAlg v, ∀ x : X, heckeOpSeries act (op v a) F x = chi v a * F x) : ∀ v ∈ U, ∀ a : HAlg v, heckeOp act (op v a) (leadingCoeff F hF) = PowerSeries.constantCoeff (chi v a) • leadingCoeff F hF := by
  intro v hv a
  exact leadingCoeff_hecke_eigen act _ F hF _ (heig v hv a)

theorem exists_simple_hecke_quotient {k R M Place : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (U : Set Place) (HAlg : Place → Type*)
    (f₀ : M) (hf₀ : f₀ ≠ 0)
    (KFix : Set R)
    (hK : ∀ r ∈ KFix, r • f₀ = f₀)
    (T : ∀ v, HAlg v → R)
    (chi : ∀ v, HAlg v → k)
    (hEig : ∀ v ∈ U, ∀ a : HAlg v, T v a • f₀ = chi v a • f₀) :
    ∃ N : Submodule R (Submodule.span R ({f₀} : Set M)),
    IsSimpleModule R (Submodule.span R ({f₀} : Set M) ⧸ N) ∧
    let v₀ : Submodule.span R ({f₀} : Set M) ⧸ N :=
      Submodule.Quotient.mk (p := N) ⟨f₀, Submodule.mem_span_singleton_self f₀⟩;
    v₀ ≠ 0 ∧ (∀ r ∈ KFix, r • v₀ = v₀) ∧
    (∀ v ∈ U, ∀ a : HAlg v, T v a • v₀ = chi v a • v₀) := by
  obtain ⟨N, hs, hn⟩ := exists_simple_quotient_of_ne_zero (R := R) f₀ hf₀
  let s : Submodule.span R ({f₀} : Set M) := ⟨f₀, Submodule.mem_span_singleton_self f₀⟩
  refine ⟨N, hs, hn, ?_, ?_⟩
  · intro r hr
    have h : r • s = s := Subtype.ext (hK r hr)
    exact congrArg (Submodule.Quotient.mk (p := N)) h
  · intro v hv a
    have h : T v a • s = chi v a • s := Subtype.ext (hEig v hv a)
    exact quotient_mk_smul_eq_smul_of_algebra N h

structure Prop37EisensteinData (k R M X G Place : Type*) [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (U : Set Place) (HAlg : Place → Type*) where
  isFullLevi : Prop
  act : X → G → X
  KSet : Set G
  KFix : Set R
  heckeOpOf : ∀ v, HAlg v → (G →₀ k)
  heckeElem : ∀ v, HAlg v → R
  targetEigen : ∀ v, HAlg v → k
  cuspVec : isFullLevi → M
  cuspVec_ne_zero : ∀ h, cuspVec h ≠ 0
  cuspVec_inv : ∀ h, ∀ r ∈ KFix, r • cuspVec h = cuspVec h
  cuspVec_eig : ∀ h, ∀ v ∈ U, ∀ a, heckeElem v a • cuspVec h = targetEigen v a • cuspVec h
  eisFamily : (¬ isFullLevi) → X → PowerSeries k
  eisFamily_nonzero : ∀ h, ∃ x, eisFamily h x ≠ 0
  eisFamily_inv : ∀ h x, ∀ u ∈ KSet, eisFamily h (act x u) = eisFamily h x
  eisEigenSeries : ∀ v, HAlg v → PowerSeries k
  eisEigenSeries_const : ∀ v ∈ U, ∀ a, constantCoeff (eisEigenSeries v a) = targetEigen v a
  eisFamily_hecke : ∀ h, ∀ v ∈ U, ∀ a x,
    heckeOpSeries act (heckeOpOf v a) (eisFamily h) x = eisEigenSeries v a * eisFamily h x
  realize : (X → k) →ₗ[k] M
  admissible : (X → k) → Prop
  leading_admissible : ∀ h, admissible (leadingCoeff (eisFamily h) (eisFamily_nonzero h))
  realize_ne_zero : ∀ f, admissible f → f ≠ 0 → realize f ≠ 0
  realize_inv : ∀ f, admissible f → (∀ x, ∀ u ∈ KSet, f (act x u) = f x) →
    ∀ r ∈ KFix, r • realize f = realize f
  realize_hecke : ∀ f, admissible f → ∀ v ∈ U, ∀ a,
    heckeElem v a • realize f = realize (heckeOp act (heckeOpOf v a) f)

theorem prop3_7_of_eisenstein_data {k R M X G Place : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {U : Set Place} {HAlg : Place → Type*}
    (ctx : Prop37EisensteinData k R M X G Place U HAlg) : ∃
    (f₀ : M) (N : Submodule R (Submodule.span R ({f₀} : Set M))), (∀ h : ctx.isFullLevi, f₀ = ctx.cuspVec h) ∧
    IsSimpleModule R (Submodule.span R ({f₀} : Set M) ⧸ N) ∧
    let v₀ : Submodule.span R ({f₀} : Set M) ⧸ N :=
      Submodule.Quotient.mk (p := N) ⟨f₀, Submodule.mem_span_singleton_self f₀⟩;
    v₀ ≠ 0 ∧ (∀ r ∈ ctx.KFix, r • v₀ = v₀) ∧
    (∀ v ∈ U, ∀ a : HAlg v, ctx.heckeElem v a • v₀ = ctx.targetEigen v a • v₀) := by
  by_cases h : ctx.isFullLevi
  · obtain ⟨N, hs, hv⟩ := exists_simple_hecke_quotient U HAlg _ (ctx.cuspVec_ne_zero h)
      ctx.KFix (ctx.cuspVec_inv h) ctx.heckeElem ctx.targetEigen (ctx.cuspVec_eig h)
    exact ⟨_, N, fun _ => rfl, hs, hv⟩
  · let f := leadingCoeff (ctx.eisFamily h) (ctx.eisFamily_nonzero h)
    have hadm := ctx.leading_admissible h
    have hinv := leadingCoeff_invariant ctx.act ctx.KSet _ (ctx.eisFamily_nonzero h)
      (ctx.eisFamily_inv h)
    have heig := leadingCoeff_hecke_eigen_family U HAlg ctx.act ctx.heckeOpOf _
      (ctx.eisFamily_nonzero h) ctx.eisEigenSeries (ctx.eisFamily_hecke h)
    have he : ∀ v ∈ U, ∀ a, ctx.heckeElem v a • ctx.realize f =
        ctx.targetEigen v a • ctx.realize f := by
      intro v hv a
      rw [ctx.realize_hecke f hadm v hv a]
      unfold f
      rw [heig v hv a, ctx.eisEigenSeries_const v hv a, map_smul]
    obtain ⟨N, hs, hv⟩ := exists_simple_hecke_quotient U HAlg _
      (ctx.realize_ne_zero f hadm (leadingCoeff_ne_zero _ _)) ctx.KFix
      (ctx.realize_inv f hadm hinv) ctx.heckeElem ctx.targetEigen he
    exact ⟨_, N, fun hh => (h hh).elim, hs, hv⟩

noncomputable def sampleFamily : Fin 2 → PowerSeries ℚ := fun i => if i = 0 then X ^ 2 + X ^ 3 else C 2 * X ^ 2

theorem sampleFamily_nonzero : ∃ x : Fin 2, sampleFamily x ≠ 0 := by
  refine ⟨0, fun h => ?_⟩
  have hc := congrArg (coeff 2) h
  simp [sampleFamily, coeff_X_pow] at hc

theorem sampleFamily_minOrder_eq_two : minOrder sampleFamily sampleFamily_nonzero = 2 := by
  rw [minOrder_eq_iff]
  constructor
  · exact ⟨0, by simp [sampleFamily, coeff_X_pow]⟩
  · intro j hj i
    have h2 : 2 ≠ j := by omega
    have h3 : 3 ≠ j := by omega
    unfold sampleFamily
    split <;> simp [coeff_X_pow, Ne.symm h2, Ne.symm h3]

theorem sampleFamily_leadingCoeff_zero : leadingCoeff sampleFamily sampleFamily_nonzero 0 = 1 := by
  simp [leadingCoeff, sampleFamily_minOrder_eq_two, sampleFamily, coeff_X_pow]

theorem sampleFamily_leadingCoeff_one : leadingCoeff sampleFamily sampleFamily_nonzero 1 = 2 := by
  simp [leadingCoeff, sampleFamily_minOrder_eq_two, sampleFamily, coeff_X_pow]

noncomputable def sampleEigenSeries : PowerSeries ℚ := C 3 + C 5 * X

theorem sampleEigenSeries_spec_zero : PowerSeries.coeff 2 (sampleEigenSeries * sampleFamily 0) = 3 := by
  have h := coeff_mul_minOrder sampleFamily sampleFamily_nonzero sampleEigenSeries 0
  rw [sampleFamily_minOrder_eq_two, sampleFamily_leadingCoeff_zero] at h
  simpa [sampleEigenSeries] using h

end Liuxiv.EisensteinLeadingEigenfunction
