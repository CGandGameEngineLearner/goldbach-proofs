import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeF1
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.DivisorEval
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.UnramifiedDescent
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.WeilPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobi

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 3: Galois Descent for `Pic0` & Inertia Obstruction for Degree-7 Extensions of `K13`

Proves the two structural descent theorems on `J(Q_f)` needed to complete the 7-descent:
1. **Full Galois Descent for `Pic0`** (`pic0_galois_descent`): for ANY finite Galois extension
   `M / F` of char-0 fields, `(Pic0 M)^{Gal(M/F)} = mapPic0 (algebraMap F M) (Pic0 F)`.
   Proof uses the collinear / non-collinear dichotomy on an effective degree-3 representative:
   - Collinear (`homSpace 1 E ≠ ⊥`): `z = [P₁ + P₂ - P₀ - Q]`, rigidity via `jEmb_injective`
     forces `Q` to be Galois-fixed, descending `Q` to `QfPoint F`.
   - Non-collinear (`homSpace 1 E = ⊥`): rigidity via `noncollinear_deg3_ne_zero` forces `E`
     to be Galois-fixed; Speiser's trace-dual-basis lemma descends the affine ideal `I_M` to
     `I_F = I_M.comap (mapAff ι)`, descending `E` to an effective `F`-divisor `E_F`.
2. **Good-Prime Inertia Obstruction** (`no_galois_deg7_cusp_cocycle`): no Galois degree-7
   number field `L / K13` admits a `z : Pic0 L` with faithful Galois cocycle
   `g(z) - z ∈ ⟨[C₁ - C₂]⟩`. At every prime `Q` of `𝓞 L` away from `13`, the valuation
   subring `V = (Q.valuation L).valuationSubring` is a PID; inertia `σ ∈ V.inertiaSubgroup K13`
   acts trivially on `specPic0 V (residue V)`, whereas `[C₁ - C₂]` has exact order `7`
   modulo `Q` by `cusp_diff_ne_zero_of_hom`, contradicting
   `no_galois_deg7_ext_K13_trivial_valuation_inertia_away_13`.
-/

namespace BdmtvSplitCartan13
namespace Stage3

open scoped Classical NumberField
open Stage2

/-! ## Section 1: Galois Fixed Elements, Points, and Ideals via Trace Dual Basis -/

/-- An element of a finite Galois extension `M / F` fixed by every `g : M ≃ₐ[F] M` lies in `F`. -/
theorem exists_algebraMap_of_galois_fixed {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {x : M} (hfix : ∀ g : M ≃ₐ[F] M, g x = x) :
    ∃ c : F, algebraMap F M c = x := by
  have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := fun ⟨g, _⟩ => hfix g
  have hbot : IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) = (⊥ : IntermediateField F M) := by
    rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup]
  rw [hbot] at hx_mem
  exact IntermediateField.mem_bot.mp hx_mem

/-- Two effective divisors `E₁, E₂ ≥ 0` with identical `homSpace d` for all large `d` are equal! -/
theorem eq_of_homSpace_eq_large {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E1 E2 : Stage2.Div F} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hN : ∃ N : ℕ, ∀ d : ℕ, N ≤ d → homSpace d E1 = homSpace d E2) :
    E1 = E2 := by
  obtain ⟨N, hhom⟩ := hN
  have hle : ∀ {A B : Stage2.Div F}, 0 ≤ A →
      (∀ d : ℕ, N ≤ d → homSpace d A = homSpace d B) → B ≤ A := by
    intro A B hA hAB v
    let d : ℕ := max N ((degDiv A).toNat + placeDeg v + 7)
    have hdN : N ≤ d := le_max_left _ _
    have hdA : (degDiv A).toNat + (∑ u ∈ ({v} : Finset (Place F)), placeDeg u) + 7 ≤ 4 * d := by
      simp only [Finset.sum_singleton]; dsimp only [d]; omega
    obtain ⟨g, hg_ne, hg_mem, hg_av⟩ := exists_avoiding_homSpace hA {v} d hdA
    have hgB : g ∈ homSpace d B := hAB d hdN ▸ hg_mem
    have hBv : B v ≤ divHom d g hg_ne v := (mem_homSpace_iff.mp hgB) hg_ne v
    have hAv : (divHom d g hg_ne - A) v = 0 := hg_av v (Finset.mem_singleton_self v)
    simp only [Finsupp.sub_apply] at hAv
    omega
  exact le_antisymm (hle hE2 fun d hd => (hhom d hd).symm) (hle hE1 hhom)

private lemma mapDiv_single_inf {K L : Type*} [Field K] [Field L]
    [Fact ((13 : K) ≠ 0)] [Fact ((13 : L) ≠ 0)] (ψ : K →+* L) (p : InfPlace) :
    mapDiv ψ (Finsupp.single (Place.inf p) (1 : ℤ)) = Finsupp.single (Place.inf p) (1 : ℤ) := by
  cases p with
  | P0 =>
    rw [← ptPlace_P0 K, mapDiv_ptPlace,
      show mapPt ψ (P0_pt K) = P0_pt L from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      ptPlace_P0 L]
  | P1 =>
    rw [← ptPlace_P1 K, mapDiv_ptPlace,
      show mapPt ψ (P1_pt K) = P1_pt L from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      ptPlace_P1 L]
  | P2 =>
    rw [← ptPlace_P2 K, mapDiv_ptPlace,
      show mapPt ψ (P2_pt K) = P2_pt L from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      ptPlace_P2 L]

/-- Galois descent for projective points `QfPoint M`. -/
theorem galois_descent_qfPoint {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (Q : QfPoint M) (hfix : ∀ g : M ≃ₐ[F] M, mapPt g.toRingHom Q = Q) :
    ∃ QF : QfPoint F, mapPt (algebraMap F M) QF = Q := by
  induction Q using Quotient.inductionOn with
  | h t =>
    by_cases hz : t.z ≠ 0
    · let a : M := t.x / t.z
      let b : M := t.y / t.z
      have hQ1 : qfPoly a b 1 = 0 := by
        have h := qfPoly_homog t.z⁻¹ t.x t.y t.z
        rw [t.hQ, mul_zero, inv_mul_cancel₀ hz] at h
        simpa only [a, b, div_eq_inv_mul] using h
      have hQ_eq : (⟦t⟧ : QfPoint M) = mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1 :=
        Quotient.sound ⟨t.z, hz, by simp [a, mul_div_cancel₀ _ hz],
          by simp [b, mul_div_cancel₀ _ hz], by simp⟩
      have ha_fix : ∀ g : M ≃ₐ[F] M, g a = a := fun g => by
        have hg := hfix g
        rw [hQ_eq] at hg
        change mkPt (g a) (g b) (g 1) _ _ = mkPt a b 1 _ _ at hg
        obtain ⟨c, _, hca, _, hc1⟩ := mkPt_eq_iff.mp hg
        rw [map_one, mul_one] at hc1
        rw [← hc1, one_mul] at hca; exact hca
      have hb_fix : ∀ g : M ≃ₐ[F] M, g b = b := fun g => by
        have hg := hfix g
        rw [hQ_eq] at hg
        change mkPt (g a) (g b) (g 1) _ _ = mkPt a b 1 _ _ at hg
        obtain ⟨c, _, _, hcb, hc1⟩ := mkPt_eq_iff.mp hg
        rw [map_one, mul_one] at hc1
        rw [← hc1, one_mul] at hcb; exact hcb
      obtain ⟨aF, haF⟩ := exists_algebraMap_of_galois_fixed ha_fix
      obtain ⟨bF, hbF⟩ := exists_algebraMap_of_galois_fixed hb_fix
      have hQF : qfPoly aF bF 1 = 0 := by
        apply (algebraMap F M).injective
        rw [map_zero]; unfold qfPoly
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, haF, hbF]
        exact hQ1
      refine ⟨mkPt aF bF 1 (Or.inr (Or.inr one_ne_zero)) hQF, ?_⟩
      rw [hQ_eq]
      exact mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp [haF], by simp [hbF], by simp⟩
    · push Not at hz
      by_cases hy : t.y ≠ 0
      · let a : M := t.x / t.y
        have hQ1 : qfPoly a 1 0 = 0 := by
          have h := qfPoly_homog t.y⁻¹ t.x t.y t.z
          rw [t.hQ, mul_zero, inv_mul_cancel₀ hy, hz, mul_zero] at h
          simpa only [a, div_eq_inv_mul] using h
        have hQ_eq : (⟦t⟧ : QfPoint M) = mkPt a 1 0 (Or.inr (Or.inl one_ne_zero)) hQ1 :=
          Quotient.sound ⟨t.y, hy, by simp [a, mul_div_cancel₀ _ hy], by simp, by simp [hz]⟩
        have ha_fix : ∀ g : M ≃ₐ[F] M, g a = a := fun g => by
          have hg := hfix g
          rw [hQ_eq] at hg
          change mkPt (g a) (g 1) (g 0) _ _ = mkPt a 1 0 _ _ at hg
          obtain ⟨c, _, hca, hc1, _⟩ := mkPt_eq_iff.mp hg
          rw [map_one, mul_one] at hc1
          rw [← hc1, one_mul] at hca; exact hca
        obtain ⟨aF, haF⟩ := exists_algebraMap_of_galois_fixed ha_fix
        have hQF : qfPoly aF 1 0 = 0 := by
          apply (algebraMap F M).injective
          rw [map_zero]; unfold qfPoly
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, haF]
          exact hQ1
        refine ⟨mkPt aF 1 0 (Or.inr (Or.inl one_ne_zero)) hQF, ?_⟩
        rw [hQ_eq]
        exact mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp [haF], by simp, by simp⟩
      · push Not at hy
        have hx : t.x ≠ 0 := by
          rcases t.hne with h | h | h
          · exact h
          · exact absurd hy h
          · exact absurd hz h
        refine ⟨P0_pt F, ?_⟩
        have hQ_eq : (⟦t⟧ : QfPoint M) = P0_pt M :=
          Quotient.sound ⟨t.x, hx, by simp, by simp [hy], by simp [hz]⟩
        rw [hQ_eq]
        exact mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

/-- Helper: trace-dual basis decomposition `x = ∑ j, trace(b' j * x) • b j` in any finite
separable (e.g. char-0) field extension `M / F`. -/
private lemma exists_trace_dual_basis (F M : Type*) [Field F] [Field M] [CharZero F]
    [Algebra F M] [FiniteDimensional F M] :
    ∃ (n : ℕ) (b b' : Fin n → M),
      ∀ x : M, x = ∑ j : Fin n, Algebra.trace F M (b' j * x) • b j := by
  let b := Module.finBasis F M
  have hnd : (Algebra.traceForm F M).Nondegenerate := traceForm_nondegenerate F M
  let b' := (Algebra.traceForm F M).dualBasis hnd b
  refine ⟨Module.finrank F M, b, b', fun x => ?_⟩
  have h1 : ∀ i : Fin (Module.finrank F M),
      b.repr x i = Algebra.trace F M (b' i * x) := fun i => by
    conv_rhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      have hbi : Algebra.trace F M (b' i * b i) = 1 := by
        have h := (Algebra.traceForm F M).apply_dualBasis_left hnd b i i
        simpa [Algebra.traceForm_apply] using h
      rw [hbi, mul_one]
    · intro j _ hji
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      have hbj : Algebra.trace F M (b' i * b j) = 0 := by
        have h := (Algebra.traceForm F M).apply_dualBasis_left hnd b i j
        simpa [Algebra.traceForm_apply, hji] using h
      rw [hbj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 j]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Trace operator `traceAff : QfAffRing M → QfAffRing F` for a finite Galois extension `M / F`,
characterized by `mapAff (algebraMap F M) (traceAff a) = ∑ g : M ≃ₐ[F] M, mapAff g.toRingHom a`. -/
private lemma exists_traceAff {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M] (a : QfAffRing M) :
    ∃ aF : QfAffRing F,
      mapAff (algebraMap F M) aF = ∑ g : M ≃ₐ[F] M, mapAff g.toRingHom a := by
  let pbM := AdjoinRoot.powerBasis' (qfPolyY_monic M)
  have hdimM : pbM.dim = 3 := by simp [pbM, qfPolyY_natDegree]
  let bM : Module.Basis (Fin 3) (Polynomial M) (QfAffRing M) := pbM.basis.reindex (finCongr hdimM)
  have hbM : ∀ i : Fin 3, bM i = (affX M) ^ (i : ℕ) := fun i => by
    have hgen : pbM.gen = affX M := AdjoinRoot.powerBasis'_gen (qfPolyY_monic M)
    simp [bM, hgen]
  have ha_repr : a = ∑ i : Fin 3, (bM.repr a i) • bM i := (bM.sum_repr a).symm
  have hpoly_desc : ∀ p : Polynomial M, ∃ pF : Polynomial F,
      pF.map (algebraMap F M) = ∑ g : M ≃ₐ[F] M, p.map g.toRingHom := fun p => by
    have hcoeff_fix : ∀ k : ℕ, ∃ c : F,
        algebraMap F M c = (∑ g : M ≃ₐ[F] M, p.map g.toRingHom).coeff k := fun k => by
      apply exists_algebraMap_of_galois_fixed
      intro h
      rw [poly_coeff_sum, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp only [Polynomial.coeff_map]
      rfl
    let pF : Polynomial F :=
      ∑ k ∈ (∑ g : M ≃ₐ[F] M, p.map g.toRingHom).support,
        Polynomial.monomial k (Classical.choose (hcoeff_fix k))
    refine ⟨pF, ?_⟩
    ext k
    rw [Polynomial.coeff_map, poly_coeff_sum]
    by_cases hk : k ∈ (∑ g : M ≃ₐ[F] M, p.map g.toRingHom).support
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial_same]
        exact Classical.choose_spec (hcoeff_fix k)
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero (fun j hj => by
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        simp [Polynomial.coeff_monomial, hjk]), map_zero]
      exact (Polynomial.notMem_support_iff.mp hk).symm
  choose pF hpF using fun i : Fin 3 => hpoly_desc (bM.repr a i)
  refine ⟨∑ i : Fin 3, AdjoinRoot.of (qfPolyY F) (pF i) * (affX F) ^ (i : ℕ), ?_⟩
  rw [map_sum]
  conv_rhs =>
    arg 2; ext g
    rw [ha_repr, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, mapAff_of, mapAff_affX, hpF i, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hbM i, Algebra.smul_def, map_mul, map_pow, mapAff_affX]
  change AdjoinRoot.of (qfPolyY M) ((bM.repr a i).map g.toRingHom) * (affX M) ^ (i : ℕ) =
    mapAff g.toRingHom (AdjoinRoot.of (qfPolyY M) (bM.repr a i)) * (affX M) ^ (i : ℕ)
  rw [mapAff_of]

/-- Trace-dual-basis reconstruction identity on `QfAffRing M`! -/
private lemma qfAffRing_eq_sum_trace {F M : Type*} [Field F] [Field M] [CharZero F]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {n : ℕ} {b b' : Fin n → M}
    (hdual : ∀ x : M, x = ∑ j : Fin n, Algebra.trace F M (b' j * x) • b j)
    (a : QfAffRing M) :
    a = ∑ j : Fin n, algebraMap M (QfAffRing M) (b j) *
      (∑ g : M ≃ₐ[F] M, mapAff g.toRingHom (algebraMap M (QfAffRing M) (b' j) * a)) := by
  let pbM := AdjoinRoot.powerBasis' (qfPolyY_monic M)
  have hdimM : pbM.dim = 3 := by simp [pbM, qfPolyY_natDegree]
  let bM : Module.Basis (Fin 3) (Polynomial M) (QfAffRing M) := pbM.basis.reindex (finCongr hdimM)
  have hbM : ∀ i : Fin 3, bM i = (affX M) ^ (i : ℕ) := fun i => by
    have hgen : pbM.gen = affX M := AdjoinRoot.powerBasis'_gen (qfPolyY_monic M)
    simp [bM, hgen]
  have hpoly : ∀ p : Polynomial M,
      p = ∑ j : Fin n, Polynomial.C (b j) *
        (∑ g : M ≃ₐ[F] M, (Polynomial.C (b' j) * p).map g.toRingHom) := fun p => by
    ext k
    rw [poly_coeff_sum]
    have hterm : ∀ j : Fin n,
        (Polynomial.C (b j) * ∑ g : M ≃ₐ[F] M, (Polynomial.C (b' j) * p).map g.toRingHom).coeff k =
          Algebra.trace F M (b' j * p.coeff k) • b j := fun j => by
      rw [Polynomial.coeff_C_mul, poly_coeff_sum]
      have h1 : ∀ g : M ≃ₐ[F] M,
          ((Polynomial.C (b' j) * p).map g.toRingHom).coeff k = g (b' j * p.coeff k) := fun g => by
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]; rfl
      simp_rw [h1, ← trace_eq_sum_automorphisms (b' j * p.coeff k)]
      rw [Algebra.smul_def, mul_comm]
    simp_rw [hterm]
    exact hdual (p.coeff k)
  have ha_repr : a = ∑ i : Fin 3, AdjoinRoot.of (qfPolyY M) (bM.repr a i) * (affX M) ^ (i : ℕ) := by
    conv_lhs => rw [← bM.sum_repr a]
    refine Finset.sum_congr rfl fun i _ => by rw [hbM i, Algebra.smul_def]; rfl
  conv_lhs => rw [ha_repr]
  have hterm : ∀ i : Fin 3,
      AdjoinRoot.of (qfPolyY M) (bM.repr a i) * (affX M) ^ (i : ℕ) =
      ∑ j : Fin n, algebraMap M (QfAffRing M) (b j) *
        (∑ g : M ≃ₐ[F] M, mapAff g.toRingHom
          (algebraMap M (QfAffRing M) (b' j) *
            (AdjoinRoot.of (qfPolyY M) (bM.repr a i) * (affX M) ^ (i : ℕ)))) := fun i => by
    conv_lhs => rw [hpoly (bM.repr a i)]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
    have hC_alg : ∀ c : M, AdjoinRoot.of (qfPolyY M) (Polynomial.C c) = algebraMap M (QfAffRing M) c :=
      fun _ => rfl
    rw [hC_alg (b j)]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, map_mul, map_pow, mapAff_affX, ← mul_assoc, ← hC_alg (b' j), ← map_mul,
      ← map_mul, mapAff_of]
  conv_lhs =>
    arg 2; ext i; rw [hterm i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← map_sum, ← Finset.mul_sum, ← ha_repr]

/-- Spanning half of `finrank_quot_galois_descent`. -/
private lemma finrank_quot_galois_descent_span {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {I : Ideal (QfAffRing M)} {IF : Ideal (QfAffRing F)}
    (fQ : (QfAffRing F ⧸ IF) →+* (QfAffRing M ⧸ I))
    (hfQ_mk : ∀ a : QfAffRing F, fQ (Ideal.Quotient.mk IF a) =
      Ideal.Quotient.mk I (mapAff (algebraMap F M) a))
    {r : ℕ} (eF : Module.Basis (Fin r) F (QfAffRing F ⧸ IF))
    {n : ℕ} {b b' : Fin n → M}
    (hdual : ∀ x : M, x = ∑ j : Fin n, Algebra.trace F M (b' j * x) • b j) :
    Submodule.span M (Set.range fun k : Fin r => fQ (eF k)) = ⊤ := by
  have hrep : ∀ k : Fin r, ∃ a : QfAffRing F, Ideal.Quotient.mk IF a = eF k := fun k =>
    Ideal.Quotient.mk_surjective (eF k)
  let aF : Fin r → QfAffRing F := fun k => Classical.choose (hrep k)
  have haF : ∀ k : Fin r, Ideal.Quotient.mk IF (aF k) = eF k := fun k => Classical.choose_spec (hrep k)
  rw [eq_top_iff]; intro q _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [qfAffRing_eq_sum_trace hdual a, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨tF, htF⟩ := exists_traceAff (F := F) (algebraMap M (QfAffRing M) (b' j) * a)
  rw [← htF, map_mul]
  have hsm : Ideal.Quotient.mk I (algebraMap M (QfAffRing M) (b j)) *
      Ideal.Quotient.mk I (mapAff (algebraMap F M) tF) =
      b j • fQ (Ideal.Quotient.mk IF tF) := by
    rw [← map_mul, ← Algebra.smul_def, hfQ_mk]
    exact map_smul (Ideal.Quotient.mkₐ M I) (b j) (mapAff (algebraMap F M) tF)
  rw [hsm]
  refine Submodule.smul_mem _ (b j) ?_
  have hrepr : Ideal.Quotient.mk IF tF = ∑ k : Fin r, eF.repr (Ideal.Quotient.mk IF tF) k • eF k :=
    (eF.sum_repr _).symm
  rw [hrepr, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hfQ_sm : fQ (eF.repr (Ideal.Quotient.mk IF tF) k • eF k) =
      algebraMap F M (eF.repr (Ideal.Quotient.mk IF tF) k) • fQ (eF k) := by
    have h1 : fQ (eF.repr (Ideal.Quotient.mk IF tF) k • Ideal.Quotient.mk IF (aF k)) =
        algebraMap F M (eF.repr (Ideal.Quotient.mk IF tF) k) • fQ (Ideal.Quotient.mk IF (aF k)) := by
      have hL : eF.repr (Ideal.Quotient.mk IF tF) k • Ideal.Quotient.mk IF (aF k) =
          Ideal.Quotient.mk IF (algebraMap F (QfAffRing F) (eF.repr (Ideal.Quotient.mk IF tF) k) * aF k) := by
        rw [← Algebra.smul_def]
        exact (map_smul (Ideal.Quotient.mkₐ F IF) _ (aF k)).symm
      rw [hL, hfQ_mk, map_mul, mapAff_algebraMap, ← Algebra.smul_def, hfQ_mk]
      exact map_smul (Ideal.Quotient.mkₐ M I) _ (mapAff (algebraMap F M) (aF k))
    rwa [haF k] at h1
  rw [hfQ_sm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Linear independence half of `finrank_quot_galois_descent`. -/
private lemma finrank_quot_galois_descent_lind {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {I : Ideal (QfAffRing M)} {IF : Ideal (QfAffRing F)}
    (hIF_eq : IF = I.comap (mapAff (algebraMap F M)))
    (hI_inv : ∀ g : M ≃ₐ[F] M, ∀ a ∈ I, mapAff g.toRingHom a ∈ I)
    (fQ : (QfAffRing F ⧸ IF) →+* (QfAffRing M ⧸ I))
    (hfQ_mk : ∀ a : QfAffRing F, fQ (Ideal.Quotient.mk IF a) =
      Ideal.Quotient.mk I (mapAff (algebraMap F M) a))
    {r : ℕ} (eF : Module.Basis (Fin r) F (QfAffRing F ⧸ IF))
    {n : ℕ} {b b' : Fin n → M}
    (hdual : ∀ x : M, x = ∑ j : Fin n, Algebra.trace F M (b' j * x) • b j) :
    LinearIndependent M (fun k : Fin r => fQ (eF k)) := by
  have hrep : ∀ k : Fin r, ∃ a : QfAffRing F, Ideal.Quotient.mk IF a = eF k := fun k =>
    Ideal.Quotient.mk_surjective (eF k)
  let aF : Fin r → QfAffRing F := fun k => Classical.choose (hrep k)
  have haF : ∀ k : Fin r, Ideal.Quotient.mk IF (aF k) = eF k := fun k => Classical.choose_spec (hrep k)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmemI : ∑ k : Fin r, algebraMap M (QfAffRing M) (c k) * mapAff (algebraMap F M) (aF k) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have hterm : ∀ k : Fin r,
        Ideal.Quotient.mk I (algebraMap M (QfAffRing M) (c k) * mapAff (algebraMap F M) (aF k)) =
          c k • fQ (eF k) := fun k => by
      rw [← haF k, hfQ_mk, ← Algebra.smul_def]
      exact map_smul (Ideal.Quotient.mkₐ M I) (c k) (mapAff (algebraMap F M) (aF k))
    simp_rw [hterm]; exact hc
  have htr_zero : ∀ j : Fin n, ∀ k : Fin r, Algebra.trace F M (b' j * c k) = 0 := fun j => by
    have htr_I : ∑ g : M ≃ₐ[F] M, mapAff g.toRingHom
        (algebraMap M (QfAffRing M) (b' j) *
          ∑ k : Fin r, algebraMap M (QfAffRing M) (c k) * mapAff (algebraMap F M) (aF k)) ∈ I :=
      Ideal.sum_mem I fun g _ => hI_inv g _ (I.mul_mem_left _ hmemI)
    have htr_eq : ∑ g : M ≃ₐ[F] M, mapAff g.toRingHom
        (algebraMap M (QfAffRing M) (b' j) *
          ∑ k : Fin r, algebraMap M (QfAffRing M) (c k) * mapAff (algebraMap F M) (aF k)) =
        mapAff (algebraMap F M) (∑ k : Fin r,
          algebraMap F (QfAffRing F) (Algebra.trace F M (b' j * c k)) * aF k) := by
      rw [map_sum, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext g; rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mapAff_algebraMap]
      have hcomp : ∀ g : M ≃ₐ[F] M,
          mapAff g.toRingHom (mapAff (algebraMap F M) (aF k)) =
            mapAff (algebraMap F M) (aF k) := fun g => by
        have hhom : (mapAff g.toRingHom).comp (mapAff (algebraMap F M)) =
            mapAff (algebraMap F M) := by
          apply AdjoinRoot.ringHom_ext
          · apply Polynomial.ringHom_ext'
            · ext c
              change mapAff g.toRingHom (mapAff (algebraMap F M) (algebraMap F (QfAffRing F) c)) =
                mapAff (algebraMap F M) (algebraMap F (QfAffRing F) c)
              rw [mapAff_algebraMap, mapAff_algebraMap]
              exact congrArg (algebraMap M (QfAffRing M)) (g.commutes c)
            · change mapAff g.toRingHom (mapAff (algebraMap F M) (affY F)) =
                mapAff (algebraMap F M) (affY F)
              simp [mapAff_affY]
          · change mapAff g.toRingHom (mapAff (algebraMap F M) (affX F)) =
              mapAff (algebraMap F M) (affX F)
            simp [mapAff_affX]
        exact RingHom.congr_fun hhom (aF k)
      have hterm : ∀ g : M ≃ₐ[F] M,
          mapAff g.toRingHom (algebraMap M (QfAffRing M) (b' j) *
            (algebraMap M (QfAffRing M) (c k) * mapAff (algebraMap F M) (aF k))) =
          algebraMap M (QfAffRing M) (g (b' j * c k)) * mapAff (algebraMap F M) (aF k) := fun g => by
        rw [← mul_assoc, ← map_mul, map_mul, mapAff_algebraMap, hcomp g]; rfl
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum,
        ← trace_eq_sum_automorphisms (b' j * c k)]
    rw [htr_eq] at htr_I
    have hmemIF : ∑ k : Fin r,
        algebraMap F (QfAffRing F) (Algebra.trace F M (b' j * c k)) * aF k ∈ IF := hIF_eq ▸ htr_I
    have hsum0 : ∑ k : Fin r, Algebra.trace F M (b' j * c k) • eF k = 0 := by
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmemIF
      rw [map_sum] at h0
      have hterm : ∀ k : Fin r,
          Ideal.Quotient.mk IF (algebraMap F (QfAffRing F) (Algebra.trace F M (b' j * c k)) * aF k) =
            Algebra.trace F M (b' j * c k) • eF k := fun k => by
        rw [← haF k, ← Algebra.smul_def]
        exact map_smul (Ideal.Quotient.mkₐ F IF) _ (aF k)
      simp_rw [hterm] at h0; exact h0
    exact Fintype.linearIndependent_iff.mp eF.linearIndependent _ hsum0
  intro k
  rw [hdual (c k)]
  exact Finset.sum_eq_zero fun j _ => by rw [htr_zero j k, zero_smul]

private lemma finrank_eq_of_span_lind {F M A B : Type*} [Field F] [Field M]
    [AddCommGroup A] [Module F A] [Module.Finite F A]
    [AddCommGroup B] [Module M B]
    {r : ℕ} (eF : Module.Basis (Fin r) F A) (f : A → B)
    (hspan : Submodule.span M (Set.range fun k : Fin r => f (eF k)) = ⊤)
    (hlind : LinearIndependent M (fun k : Fin r => f (eF k))) :
    Module.finrank M B = Module.finrank F A := by
  let bM : Module.Basis (Fin r) M B := Module.Basis.mk hlind (by rw [hspan])
  rw [Module.finrank_eq_card_basis bM, Module.finrank_eq_card_basis eF]

private lemma comap_ne_bot_of_galois {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {I : Ideal (QfAffRing M)} (hI : I ≠ ⊥)
    (hI_inv : ∀ g : M ≃ₐ[F] M, ∀ a ∈ I, mapAff g.toRingHom a ∈ I) :
    I.comap (mapAff (algebraMap F M)) ≠ ⊥ := by
  obtain ⟨n, b, b', hdual⟩ := exists_trace_dual_basis F M
  intro hbot
  have hex : ∃ a ∈ I, a ≠ 0 := by
    by_contra hall; push Not at hall; exact hI (eq_bot_iff.mpr hall)
  rcases hex with ⟨a, haI, ha0⟩
  have htr_zero : ∀ j : Fin n,
      ∑ g : M ≃ₐ[F] M, mapAff g.toRingHom (algebraMap M (QfAffRing M) (b' j) * a) = 0 := fun j => by
    obtain ⟨tF, htF⟩ := exists_traceAff (F := F) (algebraMap M (QfAffRing M) (b' j) * a)
    have htF_mem : tF ∈ I.comap (mapAff (algebraMap F M)) := by
      change mapAff (algebraMap F M) tF ∈ I
      rw [htF]
      exact Ideal.sum_mem I fun g _ => hI_inv g _ (I.mul_mem_left _ haI)
    rw [hbot, Submodule.mem_bot] at htF_mem
    rw [← htF, htF_mem, map_zero]
  have ha_zero : a = 0 := by
    rw [qfAffRing_eq_sum_trace hdual a]
    simp_rw [htr_zero, mul_zero, Finset.sum_const_zero]
  exact ha0 ha_zero

/-- Quotient finrank preservation under Galois descent of a `Gal(M/F)`-invariant ideal of `QfAffRing M`. -/
private lemma finrank_quot_galois_descent {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {I : Ideal (QfAffRing M)} {IF : Ideal (QfAffRing F)}
    (hIF_eq : IF = I.comap (mapAff (algebraMap F M))) (hIF_ne : IF ≠ ⊥)
    (hI_inv : ∀ g : M ≃ₐ[F] M, ∀ a ∈ I, mapAff g.toRingHom a ∈ I) :
    Module.finrank M (QfAffRing M ⧸ I) = Module.finrank F (QfAffRing F ⧸ IF) := by
  obtain ⟨n, b, b', hdual⟩ := exists_trace_dual_basis F M
  have hfinF : Module.Finite F (QfAffRing F ⧸ IF) := qfAffRing_quot_finite_of_ne_bot IF hIF_ne
  let fQ : (QfAffRing F ⧸ IF) →+* (QfAffRing M ⧸ I) :=
    Ideal.Quotient.lift IF ((Ideal.Quotient.mk I).comp (mapAff (algebraMap F M)))
      (fun a ha => by
        rw [hIF_eq] at ha
        change Ideal.Quotient.mk I (mapAff (algebraMap F M) a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hfQ_mk : ∀ a : QfAffRing F, fQ (Ideal.Quotient.mk IF a) =
      Ideal.Quotient.mk I (mapAff (algebraMap F M) a) := fun _ =>
    Ideal.Quotient.lift_mk IF _ _
  let eF := Module.finBasis F (QfAffRing F ⧸ IF)
  have hspan := finrank_quot_galois_descent_span (I := I) (IF := IF) fQ hfQ_mk eF hdual
  have hlind := finrank_quot_galois_descent_lind (I := I) (IF := IF) hIF_eq hI_inv fQ hfQ_mk eF hdual
  exact finrank_eq_of_span_lind eF fQ hspan hlind

/-- Galois descent for `Gal(M/F)`-invariant ideals of `QfAffRing M` and their `idealDiv`. -/
theorem galois_descent_idealDiv {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {I : Ideal (QfAffRing M)} (hI : I ≠ ⊥)
    (hI_inv : ∀ g : M ≃ₐ[F] M, ∀ a ∈ I, mapAff g.toRingHom a ∈ I) :
    let IF : Ideal (QfAffRing F) := I.comap (mapAff (algebraMap F M))
    ∃ hIF : IF ≠ ⊥, mapDiv (algebraMap F M) (idealDiv IF hIF) = idealDiv I hI := by
  intro IF
  have hIF_ne : IF ≠ ⊥ := comap_ne_bot_of_galois hI hI_inv
  have hfin_eq : Module.finrank M (QfAffRing M ⧸ I) = Module.finrank F (QfAffRing F ⧸ IF) :=
    finrank_quot_galois_descent rfl hIF_ne hI_inv
  have hdeg_eq : degDiv (idealDiv I hI) = degDiv (idealDiv IF hIF_ne) := by
    rw [degDiv_idealDiv_eq_finrank hI, degDiv_idealDiv_eq_finrank hIF_ne, hfin_eq]
  have hmap_nn : 0 ≤ mapDiv (algebraMap F M) (idealDiv IF hIF_ne) := by
    rw [mapDiv, specDiv_of_nonneg (R := F) (algebraMap F M) (idealDiv_nonneg hIF_ne)]
    exact specEff_nonneg (R := F) (algebraMap F M) (idealDiv_nonneg hIF_ne)
  have hmap_deg : degDiv (mapDiv (algebraMap F M) (idealDiv IF hIF_ne)) = degDiv (idealDiv I hI) := by
    rw [degDiv_mapDiv, hdeg_eq]
  refine ⟨hIF_ne, eq_of_homSpace_eq_large hmap_nn (idealDiv_nonneg hI)
    ⟨(degDiv (idealDiv IF hIF_ne)).toNat + 3, fun d hd => ?_⟩⟩
  have hle_hom : homSpace d (mapDiv (algebraMap F M) (idealDiv IF hIF_ne)) ≤ homSpace d (idealDiv I hI) := by
    have hsp : specSubspace F (algebraMap F M) d (homSpace d (idealDiv IF hIF_ne)) =
        homSpace d (mapDiv (algebraMap F M) (idealDiv IF hIF_ne)) := by
      rw [mapDiv, specDiv_of_nonneg (R := F) (algebraMap F M) (idealDiv_nonneg hIF_ne)]
      exact specSubspace_homSpace_eq (R := F) (algebraMap F M) (idealDiv_nonneg hIF_ne) hd
    rw [← hsp, specSubspace, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change mapV d (algebraMap F M) v ∈ homSpace d (idealDiv I hI)
    change v ∈ homSpace d (idealDiv IF hIF_ne) at hv
    rw [mem_homSpace_idealDiv_iff hI]
    rw [mem_homSpace_idealDiv_iff hIF_ne] at hv
    rw [← mapAff_toAffFunc]
    exact hv
  have hdim_eq : Module.finrank M (homSpace d (mapDiv (algebraMap F M) (idealDiv IF hIF_ne))) =
      Module.finrank M (homSpace d (idealDiv I hI)) := by
    have hnn_F := degDiv_nonneg_of_nonneg (idealDiv_nonneg hIF_ne)
    rw [finrank_homSpace_eq d hmap_nn (by rw [hmap_deg, hdeg_eq]; omega),
      finrank_homSpace_eq d (idealDiv_nonneg hI) (by rw [hdeg_eq]; omega),
      hmap_deg]
  exact Submodule.eq_of_le_of_finrank_eq hle_hom hdim_eq

/-- Every element of `QfAffRing M` equals `toAffFunc d v` for some `d : ℕ` and `v : V d M`. -/
private lemma exists_toAffFunc_eq {M : Type*} [Field M] [Fact ((13 : M) ≠ 0)] (a : QfAffRing M) :
    ∃ (d : ℕ) (v : V d M), toAffFunc d v = a := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, 0, map_zero _⟩
  · let u : (QfFuncField M)ˣ :=
      Units.mk0 (algebraMap (QfAffRing M) (QfFuncField M) a)
        (fun h0 => ha (affToFuncField_injective M (by rwa [map_zero])))
    let d : ℕ :=
      max (max (-ordAt (Place.inf .P0) u).toNat (-ordAt (Place.inf .P1) u).toNat)
        (-ordAt (Place.inf .P2) u).toNat + 1
    have hu_rr : u.val ∈ rrSpace (d • H_Z M) := by
      intro hne p
      have heq : Units.mk0 u.val hne = u := by ext; rfl
      rw [heq]
      cases p with
      | inl w =>
        rw [Finsupp.smul_apply, H_Z_apply_fin, smul_zero, neg_zero]
        have hord := ordAt_fin_algebraMap w ha
        have heq' : u = Units.mk0 (algebraMap (QfAffRing M) (QfFuncField M) a)
            (by intro h0; exact ha (affToFuncField_injective M (by rwa [map_zero]))) := by
          ext; rfl
        change (0 : ℤ) ≤ ordAt (Place.fin w) u
        rw [heq', hord]; exact Nat.cast_nonneg _
      | inr q =>
        rw [Finsupp.smul_apply, nsmul_eq_mul]
        cases q with
        | P0 =>
          change -((d : ℤ) * H_Z M (Place.inf .P0)) ≤ ordAt (Place.inf .P0) u
          rw [H_Z_apply_P0]; dsimp only [d]; omega
        | P1 =>
          change -((d : ℤ) * H_Z M (Place.inf .P1)) ≤ ordAt (Place.inf .P1) u
          rw [H_Z_apply_P1]; dsimp only [d]; omega
        | P2 =>
          change -((d : ℤ) * H_Z M (Place.inf .P2)) ≤ ordAt (Place.inf .P2) u
          rw [H_Z_apply_P2]; dsimp only [d]; omega
    obtain ⟨v, hv⟩ := toFuncField_surj_rrSpace d hu_rr
    exact ⟨d, v, affToFuncField_injective M hv⟩

/-- Galois descent for effective divisors `0 ≤ E` fixed by `Gal(M/F)`. -/
theorem galois_descent_eff_div {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    {E : Stage2.Div M} (hE : 0 ≤ E)
    (hfix : ∀ g : M ≃ₐ[F] M, mapDiv g.toRingHom E = E) :
    ∃ EF : Stage2.Div F, 0 ≤ EF ∧ mapDiv (algebraMap F M) EF = E := by
  let E_inf : Stage2.Div M :=
    E (Place.inf .P0) • Finsupp.single (Place.inf .P0) (1 : ℤ) +
    E (Place.inf .P1) • Finsupp.single (Place.inf .P1) (1 : ℤ) +
    E (Place.inf .P2) • Finsupp.single (Place.inf .P2) (1 : ℤ)
  let E_inf_F : Stage2.Div F :=
    E (Place.inf .P0) • Finsupp.single (Place.inf .P0) (1 : ℤ) +
    E (Place.inf .P1) • Finsupp.single (Place.inf .P1) (1 : ℤ) +
    E (Place.inf .P2) • Finsupp.single (Place.inf .P2) (1 : ℤ)
  have hEinf_map : mapDiv (algebraMap F M) E_inf_F = E_inf := by
    simp only [E_inf_F, E_inf, map_add, map_zsmul, mapDiv_single_inf]
  have hEinf_fix : ∀ g : M ≃ₐ[F] M, mapDiv g.toRingHom E_inf = E_inf := fun g => by
    simp only [E_inf, map_add, map_zsmul, mapDiv_single_inf]
  let E_fin : Stage2.Div M := E - E_inf
  have hEfin_nn : 0 ≤ E_fin := fun v => by
    cases v with
    | inl w =>
      have hw : (0 : ℤ) ≤ E (Place.fin w) := hE (Place.fin w)
      simpa [E_fin, E_inf] using hw
    | inr p => cases p <;> simp [E_fin, E_inf]
  have hEfin_inf : ∀ p : InfPlace, E_fin (Place.inf p) = 0 := fun p => by
    cases p <;> simp [E_fin, E_inf]
  have hEfin_fix : ∀ g : M ≃ₐ[F] M, mapDiv g.toRingHom E_fin = E_fin := fun g => by
    simp only [E_fin, map_sub, hfix g, hEinf_fix g]
  let S_fin : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing M)) :=
    E_fin.support.filterMap (fun v => match v with | Sum.inl w => some w | Sum.inr _ => none)
      (fun a b c ha hb => by cases a <;> cases b <;> simp_all)
  let I : Ideal (QfAffRing M) := ∏ w ∈ S_fin, w.asIdeal ^ (E_fin (Place.fin w)).toNat
  have hI_ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
  have hI_div : idealDiv I hI_ne = E_fin := by
    ext v
    cases v with
    | inr p => rw [idealDiv_apply_inf, hEfin_inf p]
    | inl w =>
      rw [idealDiv_apply_fin]
      have hmult_prod : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing M)))
          (f : IsDedekindDomain.HeightOneSpectrum (QfAffRing M) → ℕ),
          multiplicity w.asIdeal (∏ u ∈ T, u.asIdeal ^ f u) = if w ∈ T then f w else 0 := by
        intro T f
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
          exact multiplicity_eq_zero_of_not_dvd (by
            rw [Ideal.dvd_iff_le, Ideal.one_eq_top, top_le_iff]; exact w.isPrime.ne_top)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hfin_prod : FiniteMultiplicity w.asIdeal (a.asIdeal ^ f a * ∏ u ∈ s, u.asIdeal ^ f u) :=
            FiniteMultiplicity.of_prime_left w.prime (mul_ne_zero (pow_ne_zero _ a.ne_bot)
              (Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ u.ne_bot))
          rw [multiplicity_mul w.prime hfin_prod, ih]
          by_cases hwa : w = a
          · subst hwa
            simp only [Finset.mem_insert_self, ↓reduceIte, ha, add_zero]
            exact multiplicity_pow_self w.ne_bot w.prime.not_isUnit (f w)
          · have hm0 : multiplicity w.asIdeal (a.asIdeal ^ f a) = 0 := by
              rw [multiplicity_pow w.prime]
              have hndvd : ¬ w.asIdeal ∣ a.asIdeal := by
                rw [Ideal.dvd_iff_le]; intro hle
                have hmax : a.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime a.ne_bot a.isPrime
                exact hwa (IsDedekindDomain.HeightOneSpectrum.ext
                  (hmax.eq_of_le w.isPrime.ne_top hle)).symm
              rw [multiplicity_eq_zero_of_not_dvd hndvd, mul_zero]
            simp only [hm0, zero_add, Finset.mem_insert, hwa, false_or]
      rw [hmult_prod S_fin (fun u => (E_fin (Place.fin u)).toNat)]
      have hge0 : (0 : ℤ) ≤ E_fin (Place.fin w) := hEfin_nn (Place.fin w)
      by_cases hw : w ∈ S_fin
      · simp only [hw, ↓reduceIte]; change ((E_fin (Place.fin w)).toNat : ℤ) = E_fin (Place.fin w); omega
      · simp only [hw, ↓reduceIte, Nat.cast_zero]
        by_contra hne
        apply hw
        rw [Finset.mem_filterMap]
        exact ⟨Place.fin w, Finsupp.mem_support_iff.mpr (Ne.symm hne), rfl⟩
  have hI_inv : ∀ g : M ≃ₐ[F] M, ∀ a ∈ I, mapAff g.toRingHom a ∈ I := by
    intro g a ha
    obtain ⟨d, v, hv⟩ := exists_toAffFunc_eq a
    have hv_hom : v ∈ homSpace d (idealDiv I hI_ne) := (mem_homSpace_idealDiv_iff hI_ne d v).mpr (hv.symm ▸ ha)
    have hgv_hom : mapV d g.toRingHom v ∈ homSpace d (idealDiv I hI_ne) := by
      by_cases hv0 : v = 0
      · subst hv0; rw [mapV_zero]; exact Submodule.zero_mem _
      · rw [mem_homSpace_iff]; intro _
        have hle : E_fin ≤ divHom d v hv0 := (mem_homSpace_iff.mp (hI_div ▸ hv_hom)) hv0
        have hsub_nn : 0 ≤ mapDiv g.toRingHom (divHom d v hv0 - E_fin) := by
          rw [mapDiv, specDiv_of_nonneg (R := M) g.toRingHom (sub_nonneg.mpr hle)]
          exact specEff_nonneg (R := M) g.toRingHom (sub_nonneg.mpr hle)
        rw [map_sub, hEfin_fix g, mapDiv_divHom g.toRingHom v hv0] at hsub_nn
        rw [hI_div]
        exact sub_nonneg.mp hsub_nn
    rw [← hv, mapAff_toAffFunc]
    exact (mem_homSpace_idealDiv_iff hI_ne d (mapV d g.toRingHom v)).mp hgv_hom
  obtain ⟨hIF_ne, hmap_IF⟩ := galois_descent_idealDiv hI_ne hI_inv
  refine ⟨idealDiv (I.comap (mapAff (algebraMap F M))) hIF_ne + E_inf_F, ?_, ?_⟩
  · refine add_nonneg (idealDiv_nonneg hIF_ne) (fun v => ?_)
    cases v with
    | inl w => simp [E_inf_F]
    | inr p =>
      cases p with
      | P0 => have h := hE (Place.inf .P0); simpa [E_inf_F] using h
      | P1 => have h := hE (Place.inf .P1); simpa [E_inf_F] using h
      | P2 => have h := hE (Place.inf .P2); simpa [E_inf_F] using h
  · rw [map_add, hmap_IF, hI_div, hEinf_map]
    dsimp only [E_fin]; abel

/-! ## Section 2: Full Galois Descent for `Pic0` -/

/-- Collinear case of Galois descent: if `z = [E - 3•P₀]` with `homSpace 1 E ≠ ⊥`, then
`z = jEmb P₁ + jEmb P₂ - jEmb Q` for a unique `Q : QfPoint M`. -/
private lemma pic0_eq_jEmb_sub_of_collinear {M : Type*} [Field M] [Fact ((13 : M) ≠ 0)]
    {E : Stage2.Div M} (hE_deg : degDiv E = 3) (hcoll : homSpace 1 E ≠ ⊥) :
    ∃ Q : QfPoint M,
      mkPic0 (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1)
        (by rw [map_sub, hE_deg, map_zsmul, degDiv_single, placeDeg]; norm_num) =
      jEmb (P1_pt M) + jEmb (P2_pt M) - jEmb Q := by
  have hex : ∃ ℓ : V 1 M, ℓ ∈ homSpace 1 E ∧ ℓ ≠ 0 := by
    by_contra hall; push Not at hall; exact hcoll (eq_bot_iff.mpr hall)
  rcases hex with ⟨ℓ, hℓ_mem, hℓ_ne⟩
  let R : Stage2.Div M := divHom 1 ℓ hℓ_ne - E
  have hR_nn : 0 ≤ R := sub_nonneg.mpr ((mem_homSpace_iff.mp hℓ_mem) hℓ_ne)
  have hR_deg : degDiv R = 1 := by rw [map_sub, degDiv_divHom, hE_deg]; norm_num
  have hex_v : ∃ v : Place M, R = Finsupp.single v 1 ∧ placeDeg v = 1 := by
    have hne0 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR_deg; norm_num at hR_deg
    obtain ⟨v0, hv0⟩ := Finsupp.support_nonempty_iff.mpr hne0
    have hv0_pos : 0 < R v0 := by
      have h0 : (0 : ℤ) ≤ R v0 := hR_nn v0
      have hne := Finsupp.mem_support_iff.mp hv0; omega
    have hdeg_v0 : placeDeg v0 = 1 ∧ R v0 = 1 := by
      have hsum : degDiv R = ∑ v ∈ R.support, (placeDeg v : ℤ) * R v := rfl
      have hle : (placeDeg v0 : ℤ) * R v0 ≤ degDiv R := by
        rw [hsum]
        exact Finset.single_le_sum (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hR_nn v)) hv0
      have hp_pos : 1 ≤ placeDeg v0 := placeDeg_pos v0
      rw [hR_deg] at hle
      constructor <;> nlinarith
    refine ⟨v0, ?_, hdeg_v0.1⟩
    ext v
    by_cases hv : v = v0
    · subst hv; rw [Finsupp.single_eq_same, hdeg_v0.2]
    · rw [Finsupp.single_eq_of_ne hv]
      by_contra hvnz
      have hv_mem : v ∈ R.support := Finsupp.mem_support_iff.mpr hvnz
      have hv_pos : 0 < R v := by have h0 : (0 : ℤ) ≤ R v := hR_nn v; omega
      have hsum : degDiv R = ∑ u ∈ R.support, (placeDeg u : ℤ) * R u := rfl
      have h2 : (placeDeg v0 : ℤ) * R v0 + (placeDeg v : ℤ) * R v ≤ degDiv R := by
        have hpair : ∑ u ∈ ({v0, v} : Finset (Place M)), (placeDeg u : ℤ) * R u =
            (placeDeg v0 : ℤ) * R v0 + (placeDeg v : ℤ) * R v := Finset.sum_pair (Ne.symm hv)
        rw [hsum, ← hpair]
        refine Finset.sum_le_sum_of_subset_of_nonneg (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
          (fun u _ _ => mul_nonneg (Nat.cast_nonneg _) (hR_nn u))
      have hpv : (1 : ℤ) ≤ (placeDeg v : ℤ) := Int.ofNat_le.mpr (placeDeg_pos v)
      rw [hR_deg, hdeg_v0.1, hdeg_v0.2, Nat.cast_one] at h2
      nlinarith
  obtain ⟨v0, hR_eq, hv0_deg⟩ := hex_v
  obtain ⟨Q, rfl⟩ := exists_ptPlace_of_placeDeg_eq_one hv0_deg
  refine ⟨Q, ?_⟩
  have hdiv_lin : E + Finsupp.single (ptPlace Q) 1 = divFuncRaw (toFuncFieldUnit 1 ℓ hℓ_ne) + H_Z M := by
    have h1 : E + R = divHom 1 ℓ hℓ_ne := add_sub_cancel _ _
    rw [hR_eq] at h1
    simpa [divHom] using h1
  have hHZ : H_Z M = (2 : ℤ) • Finsupp.single (Place.inf .P0) 1 +
      Finsupp.single (Place.inf .P1) 1 + Finsupp.single (Place.inf .P2) 1 := by
    ext v; cases v with
    | inl w => simp [H_Z_apply_fin]
    | inr p => cases p <;> simp [H_Z_apply_P0, H_Z_apply_P1, H_Z_apply_P2]
  have hdiff_prin : (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) -
      ((Finsupp.single (ptPlace (P1_pt M)) 1 - Finsupp.single (Place.inf .P0) 1) +
       (Finsupp.single (ptPlace (P2_pt M)) 1 - Finsupp.single (Place.inf .P0) 1) -
       (Finsupp.single (ptPlace Q) 1 - Finsupp.single (Place.inf .P0) 1)) =
      divFuncRaw (toFuncFieldUnit 1 ℓ hℓ_ne) := by
    rw [ptPlace_P1, ptPlace_P2]
    have h1 := hdiv_lin; rw [hHZ] at h1
    have h2 : E = divFuncRaw (toFuncFieldUnit 1 ℓ hℓ_ne) +
        ((2 : ℤ) • Finsupp.single (Place.inf .P0) 1 +
         Finsupp.single (Place.inf .P1) 1 + Finsupp.single (Place.inf .P2) 1) -
        Finsupp.single (ptPlace Q) 1 := eq_sub_of_add_eq h1
    rw [h2]; ext p
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rw [← sub_eq_zero]
  unfold jEmb
  rw [← mkPic0_add, ← mkPic0_sub, ← mkPic0_sub, mkPic0_eq_zero_iff]
  exact ⟨toFuncFieldUnit 1 ℓ hℓ_ne, hdiff_prin.symm⟩

/-- **Full Galois Descent for `Pic0`**:
For ANY finite Galois extension `M / F` of char-0 fields, every Galois-fixed class in `Pic0 M`
comes from `Pic0 F`! -/
theorem pic0_galois_descent {F M : Type*} [Field F] [Field M] [CharZero F] [CharZero M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (z : Pic0 M) (hfix : ∀ g : M ≃ₐ[F] M, mapPic0 g.toRingHom z = z) :
    ∃ x : Pic0 F, mapPic0 (algebraMap F M) x = z := by
  obtain ⟨E, hE_nn, hE_deg, hz⟩ := exists_eff_deg3_rep z
  have hdeg30 : degDiv (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) = 0 := by
    rw [map_sub, hE_deg, map_zsmul, degDiv_single, placeDeg]; norm_num
  have hz' : z = mkPic0 (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) hdeg30 := by
    rw [hz]; congr 1
  by_cases hcoll : homSpace 1 E = ⊥
  · have hE_fix : ∀ g : M ≃ₐ[F] M, mapDiv g.toRingHom E = E := fun g => by
      by_contra hne
      have hgE_nn : 0 ≤ mapDiv g.toRingHom E := by
        rw [mapDiv, specDiv_of_nonneg (R := M) g.toRingHom hE_nn]
        exact specEff_nonneg (R := M) g.toRingHom hE_nn
      have hgE_deg : degDiv (mapDiv g.toRingHom E) = 3 := by rw [degDiv_mapDiv, hE_deg]
      have hsub0 : mkPic0 (E - mapDiv g.toRingHom E) (by rw [map_sub, hE_deg, hgE_deg, sub_self]) = 0 := by
        have h1 : z - mapPic0 g.toRingHom z = 0 := by rw [hfix g, sub_self]
        rw [hz', mapDiv_mkPic0 (hD := hdeg30), ← mkPic0_sub] at h1
        have hdiff : (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) -
            mapDiv g.toRingHom (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) =
            E - mapDiv g.toRingHom E := by
          rw [map_sub, map_zsmul, mapDiv_single_inf]; abel
        simpa only [hdiff] using h1
      exact noncollinear_deg3_ne_zero hE_nn hgE_nn hE_deg hgE_deg hcoll (Ne.symm hne) hsub0
    obtain ⟨EF, hEF_nn, hEF_map⟩ := galois_descent_eff_div hE_nn hE_fix
    have hEF_deg : degDiv EF = 3 := by rw [← degDiv_mapDiv (algebraMap F M), hEF_map, hE_deg]
    have hdeg30F : degDiv (EF - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) = 0 := by
      rw [map_sub, hEF_deg, map_zsmul, degDiv_single, placeDeg]; norm_num
    refine ⟨mkPic0 (EF - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) hdeg30F, ?_⟩
    have hdiv_eq : mapDiv (algebraMap F M) (EF - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) =
        E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1 := by
      rw [map_sub, map_zsmul, hEF_map, mapDiv_single_inf]
    rw [mapDiv_mkPic0 (hD := hdeg30F), hz']
    simp only [hdiv_eq]
  · obtain ⟨Q, hQ_eq⟩ := pic0_eq_jEmb_sub_of_collinear hE_deg hcoll
    have hz_jEmb : z = jEmb (P1_pt M) + jEmb (P2_pt M) - jEmb Q := hz'.trans hQ_eq
    have hQ_fix : ∀ g : M ≃ₐ[F] M, mapPt g.toRingHom Q = Q := fun g => by
      apply jEmb_injective M
      have h1 := hfix g
      rw [hz_jEmb, map_sub, map_add, mapPic0_jEmb, mapPic0_jEmb, mapPic0_jEmb,
        show mapPt g.toRingHom (P1_pt M) = P1_pt M from
          mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
        show mapPt g.toRingHom (P2_pt M) = P2_pt M from
          mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩] at h1
      exact neg_inj.mp (add_left_cancel (by
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact h1))
    obtain ⟨QF, hQF⟩ := galois_descent_qfPoint Q hQ_fix
    refine ⟨jEmb (P1_pt F) + jEmb (P2_pt F) - jEmb QF, ?_⟩
    rw [map_sub, map_add, mapPic0_jEmb, mapPic0_jEmb, mapPic0_jEmb, hQF,
      show mapPt (algebraMap F M) (P1_pt F) = P1_pt M from
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      show mapPt (algebraMap F M) (P2_pt F) = P2_pt M from
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      hz_jEmb]

/-! ## Section 3: PID Specialization Functoriality & Good-Prime Inertia Obstruction -/

/-- Functoriality of `specPic0` under an extension of PIDs `ιR : R1 →+* R2` compatible with
fraction fields `ιK : K1 →+* K2` and residue map `res2 : R2 →+* k`! -/
theorem specPic0_mapPic0_of_pid_hom
    {R1 R2 K1 K2 k : Type*}
    [CommRing R1] [IsDomain R1] [IsPrincipalIdealRing R1]
    [CommRing R2] [IsDomain R2] [IsPrincipalIdealRing R2]
    [Field K1] [Algebra R1 K1] [IsFractionRing R1 K1] [Fact ((13 : K1) ≠ 0)]
    [Field K2] [Algebra R2 K2] [IsFractionRing R2 K2] [Fact ((13 : K2) ≠ 0)]
    [Field k] [Fact ((13 : k) ≠ 0)]
    (ιR : R1 →+* R2) (ιK : K1 →+* K2) (res2 : R2 →+* k)
    (hcomm : ∀ r : R1, algebraMap R2 K2 (ιR r) = ιK (algebraMap R1 K1 r))
    (x : Pic0 K1) :
    specPic0 R2 res2 (mapPic0 ιK x) = specPic0 R1 (res2.comp ιR) x := by
  have heff : ∀ (E : Stage2.Div K1) (hE : 0 ≤ E),
      specEff R2 res2 (mapDiv ιK E) (by
        rw [mapDiv, specDiv_of_nonneg (R := K1) ιK hE]; exact specEff_nonneg (R := K1) ιK hE) =
      specEff R1 (res2.comp ιR) E hE := by
    intro E hE
    let EK2 := mapDiv ιK E
    have hEK2_nn : 0 ≤ EK2 := by
      rw [show EK2 = mapDiv ιK E from rfl, mapDiv, specDiv_of_nonneg (R := K1) ιK hE]
      exact specEff_nonneg (R := K1) ιK hE
    have hdeg_eq : degDiv EK2 = degDiv E := degDiv_mapDiv ιK E
    refine eq_of_homSpace_eq_large (specEff_nonneg (R := R2) res2 hEK2_nn)
      (specEff_nonneg (R := R1) (res2.comp ιR) hE) ⟨(degDiv E).toNat + 3, fun d hd => ?_⟩
    have hle : specSubspace R1 (res2.comp ιR) d (homSpace d E) ≤
        specSubspace R2 res2 d (homSpace d EK2) := by
      rw [specSubspace, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      have hmap_v : mapV d (algebraMap R2 K2) (mapV d ιR v) = mapV d ιK (mapV d (algebraMap R1 K1) v) := by
        funext m; exact hcomm (v m)
      have hv_EK2 : mapV d (algebraMap R2 K2) (mapV d ιR v) ∈ homSpace d EK2 := by
        rw [hmap_v]
        have hsp_K : specSubspace K1 ιK d (homSpace d E) = homSpace d EK2 := by
          rw [show EK2 = mapDiv ιK E from rfl, mapDiv, specDiv_of_nonneg (R := K1) ιK hE]
          exact specSubspace_homSpace_eq (R := K1) ιK hE hd
        rw [← hsp_K]
        exact Submodule.subset_span ⟨mapV d (algebraMap R1 K1) v, hv, rfl⟩
      have hres_v : mapV d res2 (mapV d ιR v) = mapV d (res2.comp ιR) v := rfl
      rw [← hres_v]
      exact Submodule.subset_span ⟨mapV d ιR v, hv_EK2, rfl⟩
    have hdim_eq : Module.finrank k (specSubspace R1 (res2.comp ιR) d (homSpace d E)) =
        Module.finrank k (specSubspace R2 res2 d (homSpace d EK2)) := by
      have hnn := degDiv_nonneg_of_nonneg hE
      rw [specSubspace_homSpace_eq (R := R1) (res2.comp ιR) hE hd,
        specSubspace_homSpace_eq (R := R2) res2 hEK2_nn (by rw [hdeg_eq]; exact hd),
        finrank_homSpace_eq d (specEff_nonneg (R := R1) (res2.comp ιR) hE)
          (by rw [degDiv_specEff (R := R1) (res2.comp ιR) hE]; omega),
        finrank_homSpace_eq d (specEff_nonneg (R := R2) res2 hEK2_nn)
          (by rw [degDiv_specEff (R := R2) res2 hEK2_nn, hdeg_eq]; omega),
        degDiv_specEff (R := R1) (res2.comp ιR) hE,
        degDiv_specEff (R := R2) res2 hEK2_nn, hdeg_eq]
    rw [← specSubspace_homSpace_eq (R := R2) res2 hEK2_nn (by rw [hdeg_eq]; exact hd),
      ← specSubspace_homSpace_eq (R := R1) (res2.comp ιR) hE hd]
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq).symm
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hD0 : degDiv D.1 = 0 := D.2
    have hD_map : degDiv (mapDiv ιK D.1) = 0 := by rw [degDiv_mapDiv, hD0]
    have hdiv : specDiv R2 res2 (mapDiv ιK D.1) = specDiv R1 (res2.comp ιR) D.1 := by
      have hD_eq : D.1 = divPosPart D.1 - divNegPart D.1 := (divPosPart_sub_divNegPart D.1).symm
      conv_lhs => rw [hD_eq, map_sub, map_sub]
      conv_rhs => rw [hD_eq, map_sub]
      rw [specDiv_of_nonneg (R := R2) res2 (by
          rw [mapDiv, specDiv_of_nonneg (R := K1) ιK (divPosPart_nonneg D.1)]
          exact specEff_nonneg (R := K1) ιK _),
        specDiv_of_nonneg (R := R2) res2 (by
          rw [mapDiv, specDiv_of_nonneg (R := K1) ιK (divNegPart_nonneg D.1)]
          exact specEff_nonneg (R := K1) ιK _),
        specDiv_of_nonneg (R := R1) (res2.comp ιR) (divPosPart_nonneg D.1),
        specDiv_of_nonneg (R := R1) (res2.comp ιR) (divNegPart_nonneg D.1),
        heff _ (divPosPart_nonneg D.1), heff _ (divNegPart_nonneg D.1)]
    change specPic0 R2 res2 (mapPic0 ιK (mkPic0 D.1 hD0)) = specPic0 R1 (res2.comp ιR) (mkPic0 D.1 hD0)
    rw [mapDiv_mkPic0 (hD := hD0), specPic0_mkPic0 (hD := hD_map), specPic0_mkPic0 (hD := hD0)]
    congr 1

private lemma valSubring_isPrincipalIdealRing {L : Type*} [Field L] [NumberField L]
    (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    IsPrincipalIdealRing (Q.valuation L).valuationSubring := by
  let V := (Q.valuation L).valuationSubring
  have hV_eq : Q.valuationSubringAtPrime L = V :=
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring Q
  have hV_noeth : IsNoetherianRing V := by
    let eV : Q.valuationSubringAtPrime L ≃+* V :=
      RingEquiv.subringCongr (congrArg ValuationSubring.toSubring hV_eq)
    exact isNoetherianRing_of_ringEquiv (Q.valuationSubringAtPrime L) eV
  change IsPrincipalIdealRing V
  refine ⟨fun I => ?_⟩
  obtain ⟨s, hs⟩ := hV_noeth.noetherian I
  rw [← hs]; clear hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t _ ih =>
    rcases ih with ⟨b, hb⟩
    rw [Finset.coe_insert, Submodule.span_insert, hb]
    rcases ValuationRing.dvd_total a b with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨a, le_antisymm (sup_le le_rfl
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))) le_sup_left⟩
      rw [hc]; exact Ideal.mul_mem_right c _ (Submodule.subset_span rfl)
    · refine ⟨b, le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        le_rfl) le_sup_right⟩
      rw [hc]; exact Ideal.mul_mem_right c _ (Submodule.subset_span rfl)

private lemma seven_smul_cuspDiffPic0_eq_zero {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) : (7 : ℤ) • cuspDiffPic0 φ = 0 := by
  have h7K : (7 : ℤ) • cuspDiffPic0 K13.ofOK = 0 := by
    rw [cuspDiffPic0, ← mkPic0_zsmul, mkPic0_eq_zero_iff]
    exact ⟨F1_ratio_K13, divFuncRaw_F1_ratio⟩
  have h1 := congrArg (redPic0_OK13 φ) h7K
  rw [map_zsmul, map_zero, redPic0_OK13_cuspDiffPic0] at h1
  exact h1

/-- **Good-Prime Inertia Obstruction for Degree-7 Cusp Cocycles**:
No Galois degree-7 number field `L / K13` admits a `z : Pic0 L` whose Galois cocycle takes values
in `⟨[C₁ - C₂]⟩` and acts faithfully on `z`! -/
theorem no_galois_deg7_cusp_cocycle
    (L : Type*) [Field L] [NumberField L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (z : Pic0 L)
    (hcocycle : ∀ g : L ≃ₐ[K13] L, ∃ k : ZMod 7,
      mapPic0 g.toRingHom z - z =
        (k.val : ℤ) • mapPic0 (algebraMap K13 L) (cuspDiffPic0 K13.ofOK))
    (hfaithful : ∀ g : L ≃ₐ[K13] L, mapPic0 g.toRingHom z = z → g = 1) :
    False := by
  refine no_galois_deg7_ext_K13_trivial_valuation_inertia_away_13 L hdeg ?_
  intro q Q hlo h13 σ hσ
  let V : ValuationSubring L := (Q.valuation L).valuationSubring
  have : IsPrincipalIdealRing V := valSubring_isPrincipalIdealRing Q
  let kV := IsLocalRing.ResidueField V
  let resV : V →+* kV := IsLocalRing.residue V
  have h13_notQ : (13 : NumberField.RingOfIntegers L) ∉ Q.asIdeal := by
    intro hmem
    apply h13
    have h1 : (13 : NumberField.RingOfIntegers K13) ∈ q.asIdeal := by
      have heq := hlo.over
      rw [heq, Ideal.mem_comap, map_ofNat]
      exact hmem
    simpa using h1
  have : Fact ((13 : kV) ≠ 0) := ⟨by
    intro h0
    have hmem_m : (13 : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]; exact h0
    rw [Valuation.mem_maximalIdeal_iff] at hmem_m
    have hval1 : Q.valuation L (algebraMap (NumberField.RingOfIntegers L) L 13) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem Q).mpr h13_notQ
    have hcast : ((13 : V) : L) = algebraMap (NumberField.RingOfIntegers L) L 13 := by
      rw [map_ofNat]; rfl
    rw [hcast, hval1] at hmem_m
    exact lt_irrefl 1 hmem_m⟩
  let σV : V →+* V :=
    { toFun := fun x => σ • x
      map_one' := smul_one σ
      map_mul' := fun x y => smul_mul' σ x y
      map_zero' := smul_zero σ
      map_add' := fun x y => smul_add σ x y }
  have hσV_comm : ∀ x : V, algebraMap V L (σV x) = (σ : L ≃ₐ[K13] L).toRingHom (algebraMap V L x) :=
    fun _ => rfl
  have hres_σV : resV.comp σV = resV := by
    ext x
    change IsLocalRing.residue V (σ • x) = IsLocalRing.residue V x
    have h1 : MulSemiringAction.toRingAut (V.decompositionSubgroup K13) (IsLocalRing.ResidueField V) σ
        (IsLocalRing.residue V x) = IsLocalRing.residue V x := by
      rw [hσ]; rfl
    exact h1
  have htriv_spec : specPic0 V resV (mapPic0 (σ : L ≃ₐ[K13] L).toRingHom z) = specPic0 V resV z := by
    rw [specPic0_mapPic0_of_pid_hom σV (σ : L ≃ₐ[K13] L).toRingHom resV hσV_comm z, hres_σV]
  let ιOK_V : OK13 →+* V :=
    { toFun := fun r => ⟨algebraMap K13 L (K13.ofOK r), by
        have h1 : algebraMap (NumberField.RingOfIntegers L) L
            (algebraMap (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L)
              (ringOfIntegersEquivOK13.symm r)) ∈ V := by
          change Q.valuation L (algebraMap (NumberField.RingOfIntegers L) L
            (algebraMap (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L)
              (ringOfIntegersEquivOK13.symm r))) ≤ 1
          exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one Q _
        have hval : (algebraMap (NumberField.RingOfIntegers L) L
            (algebraMap (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L)
              (ringOfIntegersEquivOK13.symm r))) = algebraMap K13 L (K13.ofOK r) := by
          rw [← IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L) L,
            IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K13) K13 L]
          congr 1
          have h2 := IsIntegralClosure.algebraMap_equiv ℤ (NumberField.RingOfIntegers K13) K13 OK13
            (ringOfIntegersEquivOK13.symm r)
          change algebraMap (NumberField.RingOfIntegers K13) K13 (ringOfIntegersEquivOK13.symm r) =
            algebraMap OK13 K13 r
          rw [← h2]
          exact congrArg (algebraMap OK13 K13) (ringOfIntegersEquivOK13.apply_symm_apply r)
        rwa [← hval]⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hιOK_comm : ∀ r : OK13, algebraMap V L (ιOK_V r) = algebraMap K13 L (algebraMap OK13 K13 r) :=
    fun _ => rfl
  let φ : OK13 →+* kV := resV.comp ιOK_V
  have hC_spec : specPic0 V resV (mapPic0 (algebraMap K13 L) (cuspDiffPic0 K13.ofOK)) = cuspDiffPic0 φ := by
    rw [specPic0_mapPic0_of_pid_hom ιOK_V (algebraMap K13 L) resV hιOK_comm (cuspDiffPic0 K13.ofOK)]
    exact redPic0_OK13_cuspDiffPic0 φ
  obtain ⟨k, hk⟩ := hcocycle (σ : L ≃ₐ[K13] L)
  have hk_spec := congrArg (specPic0 V resV) hk
  rw [map_sub, htriv_spec, sub_self, map_zsmul, hC_spec] at hk_spec
  have h7C : (7 : ℤ) • cuspDiffPic0 φ = 0 := seven_smul_cuspDiffPic0_eq_zero φ
  have hk0 : k = 0 := by
    by_contra hne
    have hne_val : k.val ≠ 0 := fun h => hne ((ZMod.val_eq_zero k).mp h)
    have hlt : k.val < 7 := k.val_lt
    have hex_m : ∃ m q0 : ℤ, m * (k.val : ℤ) + q0 * 7 = 1 := by
      have hcases : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
      rcases hcases with h | h | h | h | h | h <;> rw [h]
      · exact ⟨1, 0, by norm_num⟩
      · exact ⟨4, -1, by norm_num⟩
      · exact ⟨5, -2, by norm_num⟩
      · exact ⟨2, -1, by norm_num⟩
      · exact ⟨3, -2, by norm_num⟩
      · exact ⟨6, -5, by norm_num⟩
    rcases hex_m with ⟨m, q0, hmq⟩
    have hC0 : cuspDiffPic0 φ = 0 := by
      calc cuspDiffPic0 φ = (1 : ℤ) • cuspDiffPic0 φ := (one_zsmul _).symm
        _ = (m * (k.val : ℤ) + q0 * 7) • cuspDiffPic0 φ := by rw [hmq]
        _ = m • ((k.val : ℤ) • cuspDiffPic0 φ) + q0 • ((7 : ℤ) • cuspDiffPic0 φ) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = 0 := by rw [← hk_spec, h7C, smul_zero, smul_zero, add_zero]
    exact cusp_diff_ne_zero_of_hom φ hC0
  rw [hk0] at hk
  have hval0 : (0 : ZMod 7).val = 0 := rfl
  rw [hval0, Nat.cast_zero, zero_zsmul, sub_eq_zero] at hk
  exact hfaithful (σ : L ≃ₐ[K13] L) hk

end Stage3
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 3: Complete `π₇`-Descent `ker(phi7Hom) = range(pi7Endo)` on `Pic0 ℚ`

Combines:
- `Stage3.KummerMap` (`phi7Hom`, `phi7Hom_spec`, `phi7Hom_D1`, `phi7Hom_pi7Endo`),
- `Stage3.WeilPairing` (`weilPairC`, `weilPairC_pow_seven`, `weilPairC_cuspDiff`,
  `weilPairC_mapPic0_gal`, `weilPairC_coboundary`),
- `Stage3.GaloisDescent` (`pic0_galois_descent`, `no_galois_deg7_cusp_cocycle`), and
- `Stage3.ComplexAbelJacobi` (`pi7Endo_surjective_of_isAlgClosed_emb`,
  `card_ker_pi7Endo_of_isAlgClosed_emb`, `seven_smul_eq_zero_of_mem_ker_pi7Endo`)

to prove the exact `π₇`-descent theorem **`ker_phi7Hom_le_range_pi7Endo`**:
for every `x : Pic0 ℚ`, if `phi7Hom x = 0`, then `∃ y : Pic0 ℚ, pi7Endo y = x`!
-/

namespace BdmtvSplitCartan13
namespace Stage3

open scoped Polynomial Classical
open Stage2

/-! ## Section 1: Complex Embedding `embLC : AlgebraicClosure K13 →+* ℂ` & `IsGalois ℚ K13` -/

/-- Canonical embedding `K13 →+* ℂ` via the real embedding `embedRealK13`. -/
noncomputable def embK13C : K13 →+* ℂ :=
  Complex.ofRealHom.comp embedRealK13

/-- Fixed complex embedding `AlgebraicClosure K13 →+* ℂ` extending `embK13C`. -/
noncomputable def embLC : AlgebraicClosure K13 →+* ℂ :=
  let _ : Algebra K13 ℂ := embK13C.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K13 →ₐ[K13] ℂ).toRingHom

/-- `ℚ`-algebra automorphism of `K13` given by `K13.sigma`. -/
def K13.sigmaAlg : K13 ≃ₐ[ℚ] K13 where
  toRingEquiv := K13.sigma
  commutes' q := by
    have hrat : algebraMap ℚ K13 = ratToK13 := Subsingleton.elim _ _
    rw [hrat]
    exact RingHom.congr_fun sigma_comp_ratToK13 q

theorem K13.sigmaAlg_ne_one : K13.sigmaAlg ≠ 1 := by
  intro h
  have hw := congrArg (fun g : K13 ≃ₐ[ℚ] K13 => (g (K13.ofOK OK13.w)).b) h
  have h1 : (K13.sigmaAlg (K13.ofOK OK13.w)).b = -1 := by
    change (K13.sigma (K13.ofOK OK13.w)).b = -1
    simp [K13.sigma, K13.ofOK, OK13.w]
  have h2 : ((1 : K13 ≃ₐ[ℚ] K13) (K13.ofOK OK13.w)).b = 1 := by
    change (K13.ofOK OK13.w).b = 1
    simp [K13.ofOK, OK13.w]
  linarith

theorem gal_K13_eq_one_or_sigma (g : K13 ≃ₐ[ℚ] K13) : g = 1 ∨ g = K13.sigmaAlg := by
  let w : K13 := K13.ofOK OK13.w
  have hw_poly : w ^ 2 - w - 3 = 0 := by
    have h := congrArg K13.ofOK OK13.w_sq
    simp only [map_pow, map_add, map_ofNat] at h
    exact sub_eq_zero.mpr (by linear_combination h)
  have hgw_poly : g w ^ 2 - g w - 3 = 0 := by
    have h := congrArg g hw_poly
    simp only [map_sub, map_pow, map_ofNat, map_zero] at h
    exact h
  have hfac : (g w - w) * (g w - (1 - w)) = 0 := by
    linear_combination hgw_poly - hw_poly
  have hdecomp : ∀ x : K13, x = algebraMap ℚ K13 x.a + algebraMap ℚ K13 x.b * w := fun x => by
    have hrat : algebraMap ℚ K13 = ratToK13 := Subsingleton.elim _ _
    rw [hrat]
    apply K13.ext <;> simp [w, ratToK13, K13.ofOK, OK13.w]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    apply AlgEquiv.ext; intro x
    have hgw : g w = w := sub_eq_zero.mp h1
    rw [hdecomp x, map_add, map_mul, g.commutes, g.commutes, hgw]
    rfl
  · right
    apply AlgEquiv.ext; intro x
    have hgw : g w = 1 - w := sub_eq_zero.mp h2
    have hsw : K13.sigmaAlg w = 1 - w := by
      dsimp only [w]
      apply K13.ext <;> simp [K13.sigmaAlg, K13.sigma, K13.ofOK, OK13.w]
    rw [hdecomp x, map_add, map_mul, g.commutes, g.commutes, hgw,
      map_add, map_mul, K13.sigmaAlg.commutes, K13.sigmaAlg.commutes, hsw]

instance instIsGaloisRatK13 : IsGalois ℚ K13 := by
  have hcard : Nat.card (K13 ≃ₐ[ℚ] K13) = Module.finrank ℚ K13 := by
    rw [finrank_K13]
    let f : Bool → (K13 ≃ₐ[ℚ] K13) := fun b => if b then K13.sigmaAlg else 1
    have hf_bij : Function.Bijective f := by
      refine ⟨fun b1 b2 h => ?_, fun g => ?_⟩
      · cases b1 <;> cases b2 <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · exact absurd h.symm K13.sigmaAlg_ne_one
        · exact absurd h K13.sigmaAlg_ne_one
      · rcases gal_K13_eq_one_or_sigma g with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
    simp
  exact IsGalois.of_card_aut_eq_finrank ℚ K13 hcard

/-! ## Section 2: Surjectivity & Exact Kernel of `weilPairC` on `AlgebraicClosure K13` -/

/-- For every `x : Pic0 ℚ`, there is a purely affine degree-0 divisor `D` representing `x`
avoiding `divHom 12 NF1_V12_rat` (hence `mapDiv ratToK13 D` avoids `C₁ - C₂`). -/
private lemma exists_rat_affine_avoid_NF1 (x : Pic0 ℚ) :
    ∃ (D : Stage2.Div ℚ) (hD : degDiv D = 0),
      mkPic0 D hD = x ∧
      (∀ p : InfPlace, D (Place.inf p) = 0) ∧
      Disjoint D.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support ∧
      Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
  let S : Finset (Place ℚ) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪ (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdeg, hx, hDA_av, hDB_av⟩ := exists_disjoint_rep x S
  let D := D_B - D_A
  have hD : degDiv D = 0 := by simp [D, hdeg]
  have hD_inf : ∀ p : InfPlace, D (Place.inf p) = 0 := fun p => by
    have hp : Place.inf p ∈ S := by cases p <;> simp [S]
    simp [D, hDA_av _ hp, hDB_av _ hp]
  have hD_disj_eff : ∀ {X : Stage2.Div ℚ}, (∀ v ∈ S, X v = 0) →
      Disjoint X.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := fun hX => by
    rw [Finset.disjoint_right]; intro v hv
    exact Finsupp.notMem_support_iff.mpr (hX v (Finset.mem_union_right _ hv))
  have hDA_disj := hD_disj_eff hDA_av
  have hDB_disj := hD_disj_eff hDB_av
  have hD_disj : Disjoint D.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := by
    rw [Finset.disjoint_right]; intro v hv
    exact Finsupp.notMem_support_iff.mpr (by
      simp [D, Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDA_disj hv),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDB_disj hv)])
  have hdisj_cusp : ∀ {X : Stage2.Div ℚ} (hX : 0 ≤ X),
      Disjoint X.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support →
      Disjoint (mapDiv ratToK13 X).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    intro X hX hXd
    have hdN := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hX hXd
    have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
      rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
    have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
      have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
      rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
        divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
    rw [Finset.disjoint_left]; intro v hv hvC
    have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdN hv)
    rw [hdiv_prod, Finsupp.add_apply] at h0
    have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
    have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
    simp only [Finsupp.zero_apply] at ha hb
    have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
      have h := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h ⊢
      linarith
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  have hD_cusp : Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [show D = D_B - D_A from rfl, map_sub, Finset.disjoint_right]; intro v hvC
    exact Finsupp.notMem_support_iff.mpr (by
      rw [Finsupp.sub_apply,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (hdisj_cusp hDB_nn hDB_disj) hvC),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (hdisj_cusp hDA_nn hDA_disj) hvC),
        sub_self])
  exact ⟨D, hD, hx.symm, hD_inf, hD_disj, hD_cusp⟩

/-- Over `L := AlgebraicClosure K13`, `weilPairC` takes a nontrivial 7th-root-of-unity value! -/
theorem exists_weilPairC_ne_one :
    ∃ u : (pi7Endo (F := AlgebraicClosure K13)).ker,
      weilPairC (algebraMap K13 (AlgebraicClosure K13)) u ≠ 1 := by
  let L := AlgebraicClosure K13
  let φ : K13 →+* L := algebraMap K13 L
  obtain ⟨D1', hD1', hpic1, hD1'_inf, hD1'_disj, hD1'_cusp⟩ := exists_rat_affine_avoid_NF1 (D1_pic0 ℚ)
  obtain ⟨w1, hw1_ne, hw1_eq⟩ := phi7Hom_spec hD1' hD1'_cusp
  rw [hpic1, phi7Hom_D1] at hw1_eq
  obtain ⟨z1, hz1⟩ := pi7Endo_surjective_of_isAlgClosed_emb embLC
    (mapPic0 (φ.comp ratToK13) (D1_pic0 ℚ))
  obtain ⟨α1, hα1_ne, hα1_pow, hα1_gal⟩ :=
    weilPairC_coboundary hD1' hpic1 hD1'_inf hD1'_disj hz1
  have hnot_range : α1 ∉ Set.range (algebraMap K13 L) := by
    rintro ⟨a, ha⟩
    have ha_ne : a ≠ 0 := fun h0 => hα1_ne (by rw [← ha, h0, map_zero])
    have heq : (K13.ofOK OK13.eps13) ^ (1 : ZMod 7).val * (a * w1) ^ 7 =
        (K13.ofOK OK13.eps13) ^ (0 : ZMod 7).val * (1 : K13) ^ 7 := by
      apply (algebraMap K13 L).injective
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_mul, map_one, one_pow,
        ZMod.val_zero, pow_zero, one_mul, ha]
      have h1 := hα1_pow
      rw [hw1_eq, map_mul, map_pow, map_pow] at h1
      linear_combination h1
    have h01 := eps13_pow_eq_pow7_unique (mul_ne_zero ha_ne hw1_ne) one_ne_zero heq
    exact absurd h01 (by decide)
  have hnot_fix : ¬ ∀ g : L ≃ₐ[K13] L, g α1 = α1 := fun hfix =>
    hnot_range ((InfiniteGalois.mem_range_algebraMap_iff_fixed α1).mpr hfix)
  push Not at hnot_fix
  rcases hnot_fix with ⟨g, hg⟩
  refine ⟨⟨mapPic0 g.toRingHom z1 - z1, by
    change pi7Endo (mapPic0 g.toRingHom z1 - z1) = 0
    rw [map_sub, ← mapPic0_pi7Endo, hz1]
    have hcomp : g.toRingHom.comp (φ.comp ratToK13) = φ.comp ratToK13 := by
      ext q; exact g.commutes (ratToK13 q)
    rw [← mapPic0_comp, hcomp, sub_self]⟩, ?_⟩
  intro h1
  have hval := hα1_gal g
  rw [h1, Units.val_one] at hval
  exact hg (((div_eq_iff hα1_ne).mp hval.symm).trans (one_mul α1))

/-- Injectivity of `k ↦ ζ₁^k` on `Fin 7` for any nontrivial 7th root of unity. -/
private lemma pow_inj_mu7 {L : Type*} [Field L] {ζ1 : Lˣ} (h7 : ζ1 ^ 7 = 1) (hne : ζ1 ≠ 1) :
    Function.Injective (fun k : Fin 7 => (ζ1.val : L) ^ k.1) := by
  intro a b hab
  have habU : ζ1 ^ a.1 = ζ1 ^ b.1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hab)
  wlog hle : a.1 ≤ b.1 generalizing a b
  · exact (this hab.symm habU.symm (le_of_not_ge hle)).symm
  by_contra hne_ab
  have hd_pos : 0 < b.1 - a.1 := by have : a.1 ≠ b.1 := fun h => hne_ab (Fin.ext h); omega
  have hd_lt : b.1 - a.1 < 7 := by omega
  have hpow_d : ζ1 ^ (b.1 - a.1) = 1 := by
    apply mul_right_cancel (b := ζ1 ^ a.1)
    rw [← pow_add, Nat.sub_add_cancel hle, one_mul, habU]
  have hcop : Nat.Coprime (b.1 - a.1) 7 :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
  have hbez := Nat.gcd_eq_gcd_ab (b.1 - a.1) 7
  rw [hcop.gcd_eq_one] at hbez
  have h1 : ζ1 = 1 := by
    calc ζ1 = ζ1 ^ (1 : ℤ) := (zpow_one ζ1).symm
      _ = ζ1 ^ (((b.1 - a.1 : ℕ) : ℤ) * Nat.gcdA (b.1 - a.1) 7 +
          ((7 : ℕ) : ℤ) * Nat.gcdB (b.1 - a.1) 7) := by rw [← hbez]; norm_cast
      _ = (ζ1 ^ (b.1 - a.1)) ^ Nat.gcdA (b.1 - a.1) 7 * (ζ1 ^ 7) ^ Nat.gcdB (b.1 - a.1) 7 := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = 1 := by rw [hpow_d, h7, one_zpow, one_zpow, mul_one]
  exact hne h1

/-- Elementary cyclic-group surjectivity onto `μ₇(L)` from a single nontrivial 7th root of unity. -/
private lemma pow_surj_mu7 {L : Type*} [Field L] {ζ1 : Lˣ} (h7 : ζ1 ^ 7 = 1) (hne : ζ1 ≠ 1)
    {ζ : Lˣ} (hζ7 : ζ ^ 7 = 1) : ∃ k : Fin 7, ζ1 ^ k.1 = ζ := by
  have hinj := pow_inj_mu7 h7 hne
  let P : Polynomial L := Polynomial.X ^ 7 - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial L => p.coeff 7) h0
    simp [P, Polynomial.coeff_one] at hc
  have hP_deg : P.natDegree = 7 := by
    have hlt : (1 : Polynomial L).natDegree < (Polynomial.X ^ 7 : Polynomial L).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]; simp
  let img : Finset L := Finset.univ.image (fun k : Fin 7 => (ζ1.val : L) ^ k.1)
  have himg_card : img.card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have himg_sub : img ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : (ζ1.val ^ k.1) ^ 7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, h7, Units.val_one, one_pow]
    rw [h1, sub_self]
  have hroots_card : P.roots.toFinset.card ≤ 7 := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 7 := hP_deg
  have hfeq : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hζ_mem : (ζ.val : L) ∈ img := by
    rw [hfeq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← Units.val_pow_eq_pow_val, hζ7, Units.val_one, sub_self]
  rcases Finset.mem_image.mp hζ_mem with ⟨k, _, hk⟩
  exact ⟨k, Units.ext (by simpa [Units.val_pow_eq_pow_val] using hk)⟩

/-- **Surjectivity onto `μ₇`**: every 7th root of unity in `AlgebraicClosure K13` is in the
image of `weilPairC`. -/
theorem weilPairC_surjective_mu7 {ζ : (AlgebraicClosure K13)ˣ} (hζ7 : ζ ^ 7 = 1) :
    ∃ u : (pi7Endo (F := AlgebraicClosure K13)).ker,
      weilPairC (algebraMap K13 (AlgebraicClosure K13)) u = ζ := by
  let φ := algebraMap K13 (AlgebraicClosure K13)
  obtain ⟨u1, hu1⟩ := exists_weilPairC_ne_one
  obtain ⟨k, hk⟩ := pow_surj_mu7 (weilPairC_pow_seven φ u1) hu1 hζ7
  refine ⟨k.1 • u1, ?_⟩
  have hpow : weilPairC φ (k.1 • u1) = (weilPairC φ u1) ^ k.1 := by
    change weilPairCHom φ (Multiplicative.ofAdd (k.1 • u1)) = (weilPairCHom φ (Multiplicative.ofAdd u1)) ^ k.1
    rw [ofAdd_nsmul, map_pow]
  rw [hpow, hk]

/-- Exact 7-torsion order of `mapPic0 φ (cuspDiffPic0 K13.ofOK)` over any char-0 field `F`. -/
theorem zsmul_cuspDiffPic0_eq_zero_iff {F : Type*} [Field F] [CharZero F]
    (φ : K13 →+* F) (k : ZMod 7) :
    (k.val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK) = 0 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hne (by
      have : (k.val : ZMod 7) = 0 := by simp [h0]
      rwa [ZMod.natCast_zmod_val] at this)
    have hlt : k.val < 7 := ZMod.val_lt k
    have hcop : Nat.Coprime k.val 7 :=
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    have hbez := Nat.gcd_eq_gcd_ab k.val 7
    rw [hcop.gcd_eq_one] at hbez
    simp only [Nat.cast_one, Nat.cast_ofNat] at hbez
    have h7C : (7 : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK) = 0 := by
      rw [← map_zsmul, seven_smul_cuspDiffPic0, map_zero]
    have hC0 : mapPic0 φ (cuspDiffPic0 K13.ofOK) = 0 := by
      calc mapPic0 φ (cuspDiffPic0 K13.ofOK)
          = (1 : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK) := (one_zsmul _).symm
        _ = ((k.val : ℤ) * Nat.gcdA k.val 7 + (7 : ℤ) * Nat.gcdB k.val 7) •
              mapPic0 φ (cuspDiffPic0 K13.ofOK) := by rw [← hbez]
        _ = Nat.gcdA k.val 7 • ((k.val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK)) +
              Nat.gcdB k.val 7 • ((7 : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK)) := by
            rw [add_zsmul, mul_comm (k.val : ℤ), mul_comm (7 : ℤ), mul_zsmul, mul_zsmul]
        _ = 0 := by rw [hk, h7C, smul_zero, smul_zero, add_zero]
    exact cusp_diff_ne_zero_K13 (mapPic0_injective φ (by rwa [map_zero]))
  · rintro rfl; simp

/-- **Exact Kernel Classification of `weilPairC`**:
Over `L := AlgebraicClosure K13`, `ker(weilPairC φ) = ⟨[C₁ - C₂]⟩`! -/
theorem ker_weilPairC_eq_zmultiples_cusp
    (u : (pi7Endo (F := AlgebraicClosure K13)).ker)
    (hu : weilPairC (algebraMap K13 (AlgebraicClosure K13)) u = 1) :
    ∃ k : ZMod 7, u.1 = (k.val : ℤ) • mapPic0 (algebraMap K13 (AlgebraicClosure K13)) (cuspDiffPic0 K13.ofOK) := by
  let L := AlgebraicClosure K13
  let φ := algebraMap K13 L
  let H := weilPairCHom φ
  -- Step 1: `Nat.card H.range = 7`.
  obtain ⟨u1, hu1⟩ := exists_weilPairC_ne_one
  let ζ1 := weilPairC φ u1
  have hcard_range : Nat.card H.range = 7 := by
    let fR : Fin 7 → H.range := fun k => ⟨ζ1 ^ k.1, ⟨Multiplicative.ofAdd (k.1 • u1), by
      change weilPairCHom φ (Multiplicative.ofAdd (k.1 • u1)) = (weilPairCHom φ (Multiplicative.ofAdd u1)) ^ k.1
      rw [ofAdd_nsmul, map_pow]⟩⟩
    have hfR_inj : Function.Injective fR := fun a b hab => by
      have hab' : (ζ1.val : L) ^ a.1 = (ζ1.val : L) ^ b.1 := by
        simpa [fR, Units.val_pow_eq_pow_val] using congrArg (fun x : H.range => (x.1 : L)) hab
      exact pow_inj_mu7 (weilPairC_pow_seven φ u1) hu1 hab'
    have hfR_surj : Function.Surjective fR := fun ⟨ζ, hζ⟩ => by
      rcases hζ with ⟨v, rfl⟩
      obtain ⟨k, hk⟩ := pow_surj_mu7 (weilPairC_pow_seven φ u1) hu1 (weilPairC_pow_seven φ (Multiplicative.toAdd v))
      exact ⟨k, Subtype.ext hk⟩
    rw [← Nat.card_congr (Equiv.ofBijective fR ⟨hfR_inj, hfR_surj⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Step 2: `Nat.card H.ker = 7` since `Nat.card (ker pi7Endo) = 49`!
  have hcard_dom : Nat.card (Multiplicative (pi7Endo (F := L)).ker) = 49 := by
    rw [Nat.card_congr Multiplicative.toAdd, card_ker_pi7Endo_of_isAlgClosed_emb embLC]
  have hfin_dom : Finite (Multiplicative (pi7Endo (F := L)).ker) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dom]; norm_num)
  have hcard_ker : Nat.card H.ker = 7 := by
    have hmul := Subgroup.card_mul_index H.ker
    have hidx : H.ker.index = Nat.card H.range := by
      rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange H).toEquiv]
    rw [hidx, hcard_range, hcard_dom] at hmul
    omega
  -- Step 3: `ZMod 7 → H.ker` via `k ↦ k • [C₁ - C₂]` is injective, hence surjective!
  let uC : (pi7Endo (F := L)).ker := ⟨mapPic0 φ (cuspDiffPic0 K13.ofOK), by
    change pi7Endo (mapPic0 φ (cuspDiffPic0 K13.ofOK)) = 0
    rw [← mapPic0_pi7Endo, pi7Endo_cuspDiffPic0_K13, map_zero]⟩
  let fC : ZMod 7 → H.ker := fun k => ⟨Multiplicative.ofAdd ((k.val : ℤ) • uC), by
    change H (Multiplicative.ofAdd ((k.val : ℤ) • uC)) = 1
    rw [ofAdd_zsmul, map_zpow]
    have h1 : H (Multiplicative.ofAdd uC) = 1 := weilPairC_cuspDiff φ
    rw [h1, one_zpow]⟩
  have hfC_inj : Function.Injective fC := fun k1 k2 h => by
    have hval : ((k1.val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK)) =
        ((k2.val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK)) := by
      have h1 := congrArg (fun x : H.ker => (Multiplicative.toAdd x.1).1) h
      simpa [fC, uC] using h1
    have hsub : (((k1 - k2).val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK)) = 0 := by
      have hmod : ((k1 - k2).val : ℤ) ≡ (k1.val : ℤ) - (k2.val : ℤ) [ZMOD (7 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
      rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
      have h7C : (7 : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK) = 0 := by
        rw [← map_zsmul, seven_smul_cuspDiffPic0, map_zero]
      have hq' : ((k1 - k2).val : ℤ) = ((k1.val : ℤ) - (k2.val : ℤ)) + q * 7 := by
        push_cast at hq; linarith
      rw [hq', add_zsmul, sub_zsmul, mul_zsmul, h7C, smul_zero, add_zero, hval, add_neg_cancel]
    exact sub_eq_zero.mp ((zsmul_cuspDiffPic0_eq_zero_iff φ (k1 - k2)).mp hsub)
  have hfin_ker : Finite H.ker := Nat.finite_of_card_ne_zero (by rw [hcard_ker]; norm_num)
  have : Fintype H.ker := Fintype.ofFinite H.ker
  have hfC_surj : Function.Surjective fC :=
    ((Fintype.bijective_iff_injective_and_card fC).mpr
      ⟨hfC_inj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_ker]⟩).2
  obtain ⟨k, hk⟩ := hfC_surj ⟨Multiplicative.ofAdd u, hu⟩
  refine ⟨k, ?_⟩
  have h1 := congrArg (fun x : H.ker => (Multiplicative.toAdd x.1).1) hk
  simpa [fC, uC] using h1.symm

/-! ## Section 3: Descending a `⟨C⟩`-Cocycle from `AlgebraicClosure K13` to `K13` -/

/-- Every class `z' : Pic0 (AlgebraicClosure K13)` is defined over some finite Galois subextension
`M0 : FiniteGaloisIntermediateField K13 (AlgebraicClosure K13)`. -/
private lemma exists_finiteGalois_rep (z' : Pic0 (AlgebraicClosure K13)) :
    ∃ (M0 : FiniteGaloisIntermediateField K13 (AlgebraicClosure K13)) (z0 : Pic0 M0),
      mapPic0 M0.toIntermediateField.val.toRingHom z0 = z' := by
  let L := AlgebraicClosure K13
  obtain ⟨E, hE_nn, hE_deg, hz'⟩ := exists_eff_deg3_rep z'
  choose Pt hPt using fun v : Place L => exists_ptPlace_of_isAlgClosed v
  let rep : Place L → QfTriple L := fun v => Quotient.out (Pt v)
  have hrep_mk : ∀ v : Place L, ⟦rep v⟧ = Pt v := fun v => Quotient.out_eq (Pt v)
  let S : Finset L := E.support.biUnion (fun v => {(rep v).x, (rep v).y, (rep v).z})
  let M0 : FiniteGaloisIntermediateField K13 L := FiniteGaloisIntermediateField.adjoin K13 (S : Set L)
  have hmemS : ∀ v ∈ E.support, (rep v).x ∈ M0.toIntermediateField ∧
      (rep v).y ∈ M0.toIntermediateField ∧ (rep v).z ∈ M0.toIntermediateField := fun v hv => by
    have hsub := FiniteGaloisIntermediateField.subset_adjoin K13 (S : Set L)
    exact ⟨hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩)),
      hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩)),
      hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩))⟩
  let ι0 : M0 →+* L := M0.toIntermediateField.val.toRingHom
  have hpt0 : ∀ v : Place L, v ∈ E.support →
      ∃ P0 : QfPoint M0, mapPt ι0 P0 = Pt v := fun v hv => by
    obtain ⟨hx, hy, hz⟩ := hmemS v hv
    let x0 : M0 := ⟨(rep v).x, hx⟩
    let y0 : M0 := ⟨(rep v).y, hy⟩
    let z0 : M0 := ⟨(rep v).z, hz⟩
    have hne0 : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0 := by
      rcases (rep v).hne with h | h | h
      · exact Or.inl fun h0 => h (congrArg Subtype.val h0)
      · exact Or.inr (Or.inl fun h0 => h (congrArg Subtype.val h0))
      · exact Or.inr (Or.inr fun h0 => h (congrArg Subtype.val h0))
    have hQ0 : qfPoly x0 y0 z0 = 0 := by
      apply ι0.injective
      rw [map_zero, map_qfPoly]
      exact (rep v).hQ
    refine ⟨mkPt x0 y0 z0 hne0 hQ0, ?_⟩
    rw [← hrep_mk v]
    exact Quotient.sound ⟨1, one_ne_zero, by simp [x0, ι0], by simp [y0, ι0], by simp [z0, ι0]⟩
  let E0 : Stage2.Div M0 := ∑ v ∈ E.support,
    if hv : v ∈ E.support then E v • Finsupp.single (ptPlace (Classical.choose (hpt0 v hv))) (1 : ℤ) else 0
  have hE0_map : mapDiv ι0 E0 = E := by
    dsimp only [E0]
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single E]
    change ∑ v ∈ E.support, _ = ∑ v ∈ E.support, Finsupp.single v (E v)
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceDIte, map_zsmul, mapDiv_ptPlace, Classical.choose_spec (hpt0 v hv), hPt v]
    ext u; by_cases huv : u = v <;> simp [huv]
  have hE0_deg : degDiv E0 = 3 := by rw [← degDiv_mapDiv ι0, hE0_map, hE_deg]
  have hdeg0 : degDiv (E0 - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) = 0 := by
    rw [map_sub, hE0_deg, map_zsmul, degDiv_single, placeDeg]; norm_num
  have hdegL : degDiv (E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) = 0 := by
    rw [map_sub, hE_deg, map_zsmul, degDiv_single, placeDeg]; norm_num
  refine ⟨M0, mkPic0 (E0 - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) hdeg0, ?_⟩
  rw [mapDiv_mkPic0 (hD := hdeg0), hz']
  have hdiv : mapDiv ι0 (E0 - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1) =
      E - (3 : ℤ) • Finsupp.single (Place.inf .P0) 1 := by
    rw [map_sub, map_zsmul, hE0_map]
    have hP0 : mapDiv ι0 (Finsupp.single (Place.inf .P0) (1 : ℤ)) = Finsupp.single (Place.inf .P0) 1 := by
      have h := mapDiv_ptPlace ι0 (P0_pt M0)
      have hpt : mapPt ι0 (P0_pt M0) = P0_pt L :=
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      simpa only [ptPlace_P0, hpt] using h
    rw [hP0]
  have hmk_congr : ∀ {D1 D2 : Stage2.Div L} {h1 : degDiv D1 = 0} {h2 : degDiv D2 = 0},
      D1 = D2 → mkPic0 D1 h1 = mkPic0 D2 h2 := by rintro _ _ _ _ rfl; rfl
  exact hmk_congr hdiv

/-- Abstract finite-Galois cocycle descent to `K13` (factored out over an abstract field `M0`
to avoid `whnf` unfolding of `FiniteGaloisIntermediateField`). -/
private lemma descent_of_finiteGalois_cusp_cocycle
    (M0 : Type*) [Field M0] [CharZero M0] [Algebra K13 M0] [FiniteDimensional K13 M0] [IsGalois K13 M0]
    (z0 : Pic0 M0)
    (hcoc0 : ∀ g : M0 ≃ₐ[K13] M0, ∃ k : ZMod 7,
      mapPic0 g.toRingHom z0 - z0 = (k.val : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK)) :
    ∃ zK : Pic0 K13, mapPic0 (algebraMap K13 M0) zK = z0 := by
  choose cf hcf using hcoc0
  have hcf_uniq : ∀ (g : M0 ≃ₐ[K13] M0) (k : ZMod 7),
      mapPic0 g.toRingHom z0 - z0 = (k.val : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) →
      k = cf g := fun g k hk => by
    have hdiff : ((k - cf g).val : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) = 0 := by
      have hmod : ((k - cf g).val : ℤ) ≡ (k.val : ℤ) - ((cf g).val : ℤ) [ZMOD (7 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
      have h7C : (7 : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) = 0 := by
        rw [← map_zsmul, seven_smul_cuspDiffPic0, map_zero]
      have hq' : ((k - cf g).val : ℤ) = ((k.val : ℤ) - ((cf g).val : ℤ)) + q * 7 := by
        push_cast at hq; linarith
      rw [hq', add_zsmul, sub_zsmul, mul_zsmul, h7C, smul_zero, add_zero, ← hk, ← hcf g, add_neg_cancel]
    exact sub_eq_zero.mp ((zsmul_cuspDiffPic0_eq_zero_iff (algebraMap K13 M0) (k - cf g)).mp hdiff)
  let cHom : (M0 ≃ₐ[K13] M0) →* Multiplicative (ZMod 7) :=
    { toFun := fun g => Multiplicative.ofAdd (cf g)
      map_one' := by
        have h1 : (0 : ZMod 7) = cf 1 := hcf_uniq 1 0 (by
          have h1id : (1 : M0 ≃ₐ[K13] M0).toRingHom = RingHom.id M0 := rfl
          rw [h1id, mapPic0_id, sub_self]; simp)
        rw [← h1]; rfl
      map_mul' := fun g1 g2 => by
        have hmul_eq : mapPic0 (g1 * g2).toRingHom z0 - z0 =
            ((cf g1 + cf g2).val : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) := by
          have hcomp : (g1 * g2).toRingHom = g1.toRingHom.comp g2.toRingHom := rfl
          have hg1K : g1.toRingHom.comp (algebraMap K13 M0) = algebraMap K13 M0 := by
            apply RingHom.ext; intro c; exact g1.commutes c
          have hstep : mapPic0 (g1 * g2).toRingHom z0 - z0 =
              mapPic0 g1.toRingHom (mapPic0 g2.toRingHom z0 - z0) + (mapPic0 g1.toRingHom z0 - z0) := by
            rw [hcomp, mapPic0_comp, map_sub]; abel
          rw [hstep, hcf g2, hcf g1, map_zsmul, ← mapPic0_comp, hg1K, ← add_zsmul]
          have hmod : ((cf g1 + cf g2).val : ℤ) ≡ ((cf g2).val : ℤ) + ((cf g1).val : ℤ) [ZMOD (7 : ℕ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [add_comm]
          rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
          have h7C : (7 : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) = 0 := by
            rw [← map_zsmul, seven_smul_cuspDiffPic0, map_zero]
          have hq' : ((cf g1 + cf g2).val : ℤ) = ((cf g2).val : ℤ) + ((cf g1).val : ℤ) + q * 7 := by
            push_cast at hq; linarith
          rw [hq', add_zsmul, add_zsmul, mul_zsmul, h7C, smul_zero, add_zero]
          exact (add_zsmul _ _ _).symm
        have heq := hcf_uniq (g1 * g2) (cf g1 + cf g2) hmul_eq
        rw [← heq]; rfl }
  let H : Subgroup (M0 ≃ₐ[K13] M0) := cHom.ker
  have hH_norm : H.Normal := cHom.normal_ker
  have hidx_dvd : H.index ∣ 7 := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange cHom).toEquiv]
    have h7 : Nat.card (Multiplicative (ZMod 7)) = 7 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
    have hdvd := Subgroup.card_subgroup_dvd_card cHom.range
    rwa [h7] at hdvd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hidx_dvd with hidx1 | hidx7
  · have hfix0 : ∀ g : M0 ≃ₐ[K13] M0, mapPic0 g.toRingHom z0 = z0 := fun g => by
      have hgH : g ∈ H := by
        rw [Subgroup.index_eq_one.mp hidx1]; exact Subgroup.mem_top g
      have hcf0 : cf g = 0 := Multiplicative.ofAdd.injective (show Multiplicative.ofAdd (cf g) = 1 from hgH)
      have hsub := hcf g
      rw [hcf0, ZMod.val_zero, Nat.cast_zero, zero_zsmul] at hsub
      exact sub_eq_zero.mp hsub
    exact pic0_galois_descent (F := K13) (M := M0) z0 hfix0
  · exfalso
    let M : IntermediateField K13 M0 := IntermediateField.fixedField H
    have hfin_M : FiniteDimensional K13 M :=
      Module.Finite.of_injective M.val.toLinearMap M.val.injective
    have : IsGalois K13 M := IsGalois.of_fixedField_normal_subgroup H
    have : IsGalois M M0 := IsGalois.tower_top_of_isGalois K13 M M0
    have hfin_MM0 : FiniteDimensional M M0 := Module.Finite.right K13 M M0
    have hdeg_M : Module.finrank K13 M = 7 := by
      have htower := Module.finrank_mul_finrank K13 M M0
      have hcardH : Module.finrank M M0 = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      have hcardG : Nat.card (M0 ≃ₐ[K13] M0) = Module.finrank K13 M0 :=
        IsGalois.card_aut_eq_finrank K13 M0
      have hlag : Nat.card H * H.index = Nat.card (M0 ≃ₐ[K13] M0) := Subgroup.card_mul_index H
      have hposH : 0 < Nat.card H := by rw [← hcardH]; exact Module.finrank_pos
      rw [hcardH, ← hcardG, ← hlag, hidx7] at htower
      have hmul : Module.finrank K13 M * Nat.card H = 7 * Nat.card H := by linarith
      exact Nat.eq_of_mul_eq_mul_right hposH hmul
    have hNF_M : NumberField M := by
      have : IsScalarTower ℚ K13 M :=
        IsScalarTower.of_algebraMap_eq fun q => by
          have h1 : algebraMap ℚ M = (algebraMap K13 M).comp (algebraMap ℚ K13) :=
            Subsingleton.elim _ _
          exact RingHom.congr_fun h1 q
      have : FiniteDimensional ℚ M := Module.Finite.trans K13 M
      exact ⟨⟩
    have hfix_M : ∀ σ : M0 ≃ₐ[M] M0, mapPic0 σ.toRingHom z0 = z0 := fun σ => by
      let σK : M0 ≃ₐ[K13] M0 :=
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun c => by
            have h1 : algebraMap K13 M0 c = algebraMap M M0 (algebraMap K13 M c) := rfl
            rw [h1]; exact σ.commutes _ }
      have hσ_mem : σK ∈ H := by
        rw [← IntermediateField.fixingSubgroup_fixedField H]
        intro ⟨x, hx⟩
        exact σ.commutes ⟨x, hx⟩
      have hcf0 : cf σK = 0 := Multiplicative.ofAdd.injective (show Multiplicative.ofAdd (cf σK) = 1 from hσ_mem)
      have hsub := hcf σK
      rw [hcf0, ZMod.val_zero, Nat.cast_zero, zero_zsmul] at hsub
      exact sub_eq_zero.mp hsub
    obtain ⟨zM, hzM⟩ := pic0_galois_descent (F := M) (M := M0) z0 hfix_M
    have hcoc_M : ∀ τ : M ≃ₐ[K13] M, ∃ k : ZMod 7,
        mapPic0 τ.toRingHom zM - zM = (k.val : ℤ) • mapPic0 (algebraMap K13 M) (cuspDiffPic0 K13.ofOK) := by
      intro τ
      obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K13) (K₁ := M) (E := M0) τ
      refine ⟨cf g, mapPic0_injective (algebraMap M M0) ?_⟩
      have hcomm : g.toRingHom.comp (algebraMap M M0) = (algebraMap M M0).comp τ.toRingHom := by
        apply RingHom.ext; intro x
        have h1 := AlgEquiv.restrictNormal_commutes g M x
        rw [show g.restrictNormal M = τ from hg] at h1
        exact h1.symm
      have hKM : (algebraMap M M0).comp (algebraMap K13 M) = algebraMap K13 M0 := rfl
      rw [map_sub, map_zsmul, ← mapPic0_comp, ← mapPic0_comp, hKM, ← hcomm,
        mapPic0_comp, hzM, hcf g]
    have hfaith_M : ∀ τ : M ≃ₐ[K13] M, mapPic0 τ.toRingHom zM = zM → τ = 1 := by
      intro τ hτ
      obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K13) (K₁ := M) (E := M0) τ
      have hcomm : g.toRingHom.comp (algebraMap M M0) = (algebraMap M M0).comp τ.toRingHom := by
        apply RingHom.ext; intro x
        have h1 := AlgEquiv.restrictNormal_commutes g M x
        rw [show g.restrictNormal M = τ from hg] at h1
        exact h1.symm
      have hg_fix : mapPic0 g.toRingHom z0 = z0 := by
        rw [← hzM, ← mapPic0_comp, hcomm, mapPic0_comp, hτ]
      have hg_mem : g ∈ H := by
        have h0 : (0 : ZMod 7) = cf g := hcf_uniq g 0 (by rw [hg_fix, sub_self]; simp)
        change Multiplicative.ofAdd (cf g) = 1
        rw [← h0]; rfl
      have hfix_elem : ∀ x : M, g (algebraMap M M0 x) = algebraMap M M0 x := fun x => x.2 ⟨g, hg_mem⟩
      apply AlgEquiv.ext; intro x
      apply (algebraMap M M0).injective
      have h1 := AlgEquiv.restrictNormal_commutes g M x
      rw [show g.restrictNormal M = τ from hg] at h1
      rw [h1, hfix_elem x]; rfl
    exact no_galois_deg7_cusp_cocycle M hdeg_M zM hcoc_M hfaith_M

/-- **Galois-Cocycle Descent from `AlgebraicClosure K13` to `K13`**:
Any `z' : Pic0 (AlgebraicClosure K13)` whose `Gal(L / K13)`-cocycle takes values in `⟨[C₁ - C₂]⟩`
descends to `Pic0 K13` (otherwise its fixed field would contradict `no_galois_deg7_cusp_cocycle`)! -/
theorem descent_of_cusp_cocycle_to_K13 (z' : Pic0 (AlgebraicClosure K13))
    (hcoc : ∀ g : AlgebraicClosure K13 ≃ₐ[K13] AlgebraicClosure K13, ∃ k : ZMod 7,
      mapPic0 g.toRingHom z' - z' =
        (k.val : ℤ) • mapPic0 (algebraMap K13 (AlgebraicClosure K13)) (cuspDiffPic0 K13.ofOK)) :
    ∃ zK : Pic0 K13, mapPic0 (algebraMap K13 (AlgebraicClosure K13)) zK = z' := by
  let L := AlgebraicClosure K13
  let φ := algebraMap K13 L
  obtain ⟨M0, z0, hz0⟩ := exists_finiteGalois_rep z'
  let ι0 : M0 →+* L := M0.toIntermediateField.val.toRingHom
  have hι0_comp : ι0.comp (algebraMap K13 M0) = φ := by
    apply RingHom.ext; intro c; exact M0.toIntermediateField.val.commutes c
  have hcoc0 : ∀ g : M0 ≃ₐ[K13] M0, ∃ k : ZMod 7,
      mapPic0 g.toRingHom z0 - z0 = (k.val : ℤ) • mapPic0 (algebraMap K13 M0) (cuspDiffPic0 K13.ofOK) := by
    intro g
    obtain ⟨gL, hgL⟩ := AlgEquiv.restrictNormalHom_surjective (F := K13) (K₁ := M0) (E := L) g
    obtain ⟨k, hk⟩ := hcoc gL
    refine ⟨k, mapPic0_injective ι0 ?_⟩
    have hcomm : gL.toRingHom.comp ι0 = ι0.comp g.toRingHom := by
      apply RingHom.ext; intro x
      have h1 := AlgEquiv.restrictNormal_commutes gL M0 x
      rw [show gL.restrictNormal M0 = g from hgL] at h1
      exact h1.symm
    rw [map_sub, map_zsmul, ← mapPic0_comp, ← mapPic0_comp, hι0_comp, ← hcomm,
      mapPic0_comp, hz0, hk]
  obtain ⟨zK, hzK⟩ := descent_of_finiteGalois_cusp_cocycle M0 z0 hcoc0
  refine ⟨zK, ?_⟩
  change mapPic0 φ zK = z'
  rw [← hι0_comp, mapPic0_comp, hzK, hz0]

/-! ## Section 4: The Complete `π₇`-Descent Theorem `ker(phi7Hom) ⊆ range(pi7Endo)` -/

/-- **Main `π₇`-Descent Theorem on `Pic0 ℚ`**:
For EVERY `x : Pic0 ℚ`, if `phi7Hom x = 0`, then `∃ y : Pic0 ℚ, pi7Endo y = x`! -/
theorem ker_phi7Hom_le_range_pi7Endo {x : Pic0 ℚ} (hx : phi7Hom x = 0) :
    ∃ y : Pic0 ℚ, pi7Endo y = x := by
  let L := AlgebraicClosure K13
  let φ : K13 →+* L := algebraMap K13 L
  -- Step 1: Pick a purely affine rational representative `D` avoiding `NF1_V12_rat`, so `evalDiv = w ^ 7`.
  obtain ⟨D, hD, hpic, hD_inf, hD_disj, hD_cusp⟩ := exists_rat_affine_avoid_NF1 x
  obtain ⟨w, hw_ne, hw_eq⟩ := phi7Hom_spec hD hD_cusp
  rw [hpic, hx, ZMod.val_zero, pow_zero, one_mul] at hw_eq
  -- Step 2: Lift `x` along `pi7Endo` over `L := AlgebraicClosure K13`.
  obtain ⟨z, hz⟩ := pi7Endo_surjective_of_isAlgClosed_emb embLC (mapPic0 (φ.comp ratToK13) x)
  obtain ⟨α, hα_ne, hα_pow, hα_gal⟩ := weilPairC_coboundary hD hpic hD_inf hD_disj hz
  rw [hw_eq, map_pow] at hα_pow
  have hζ_ne : α * φ w ≠ 0 := mul_ne_zero hα_ne (fun h0 => hw_ne (φ.injective (by rwa [map_zero])))
  let ζ : Lˣ := Units.mk0 (α * φ w) hζ_ne
  have hζ7 : ζ ^ 7 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (α * φ w) ^ 7 = 1
    rw [mul_pow]; exact hα_pow
  -- Step 3: Shift `z' := z - u0` by `u0 ∈ ker(pi7Endo)` with `weilPairC φ u0 = ζ`, killing `weilPairC` on the cocycle!
  obtain ⟨u0, hu0⟩ := weilPairC_surjective_mu7 hζ7
  let z' : Pic0 L := z - u0.1
  have hz' : pi7Endo z' = mapPic0 (φ.comp ratToK13) x := by
    dsimp only [z']
    rw [map_sub, hz, u0.2, sub_zero]
  have hcoc_z' : ∀ g : L ≃ₐ[K13] L, ∃ k : ZMod 7,
      mapPic0 g.toRingHom z' - z' = (k.val : ℤ) • mapPic0 φ (cuspDiffPic0 K13.ofOK) := by
    intro g
    let ug : (pi7Endo (F := L)).ker := ⟨mapPic0 g.toRingHom z' - z', by
      change pi7Endo (mapPic0 g.toRingHom z' - z') = 0
      rw [map_sub, ← mapPic0_pi7Endo, hz']
      have hcomp : g.toRingHom.comp (φ.comp ratToK13) = φ.comp ratToK13 := by
        ext q; exact g.commutes (ratToK13 q)
      rw [← mapPic0_comp, hcomp, sub_self]⟩
    have hwp_ug : weilPairC φ ug = 1 := by
      let uz : (pi7Endo (F := L)).ker := ⟨mapPic0 g.toRingHom z - z, by
        change pi7Endo (mapPic0 g.toRingHom z - z) = 0
        rw [map_sub, ← mapPic0_pi7Endo, hz]
        have hcomp : g.toRingHom.comp (φ.comp ratToK13) = φ.comp ratToK13 := by
          ext q; exact g.commutes (ratToK13 q)
        rw [← mapPic0_comp, hcomp, sub_self]⟩
      let u0g : (pi7Endo (F := L)).ker := ⟨mapPic0 g.toRingHom u0.1, by
        change pi7Endo (mapPic0 g.toRingHom u0.1) = 0
        rw [← mapPic0_pi7Endo, u0.2, map_zero]⟩
      have hadd_eq : ug + u0g = uz + u0 := by
        apply Subtype.ext
        change (mapPic0 g.toRingHom (z - u0.1) - (z - u0.1)) + mapPic0 g.toRingHom u0.1 =
          (mapPic0 g.toRingHom z - z) + u0.1
        rw [map_sub]; abel
      have hwp_eq := congrArg (weilPairC φ) hadd_eq
      rw [weilPairC_add, weilPairC_add] at hwp_eq
      have hval_eq := congrArg Units.val hwp_eq
      rw [Units.val_mul, Units.val_mul, weilPairC_mapPic0_gal g u0, hα_gal g, hu0] at hval_eq
      have hφw_ne : φ w ≠ 0 := fun h0 => hw_ne (φ.injective (by rwa [map_zero]))
      have hgζ : g (ζ.val) = g α * φ w := by
        change g (α * φ w) = g α * φ w
        rw [map_mul, g.commutes w]
      have hζ_val : ζ.val = α * φ w := rfl
      rw [hgζ, hζ_val] at hval_eq
      have hrhs : g α / α * (α * φ w) = g α * φ w := by field_simp [hα_ne]
      rw [hrhs] at hval_eq
      have hgα_ne : g α ≠ 0 := fun h0 => hα_ne (g.injective (by rwa [map_zero]))
      apply Units.ext
      rw [Units.val_one]
      exact mul_right_cancel₀ (mul_ne_zero hgα_ne hφw_ne) (by rw [hval_eq, one_mul])
    exact ker_weilPairC_eq_zmultiples_cusp ug hwp_ug
  -- Step 4: Descend `z'` to `zK : Pic0 K13`!
  obtain ⟨zK, hzK⟩ := descent_of_cusp_cocycle_to_K13 z' hcoc_z'
  have hpi_zK : pi7Endo zK = mapPic0 ratToK13 x := by
    apply mapPic0_injective φ
    rw [mapPic0_pi7Endo, hzK, hz', ← mapPic0_comp]
  -- Step 5: Symmetrize `zK` under `K13.sigma` (`z_sym = zK - 4 • (zK - σ zK)`) and descend to `ℚ`!
  let u : Pic0 K13 := zK - mapPic0 K13.sigma.toRingHom zK
  have hpi_u : pi7Endo u = 0 := by
    dsimp only [u]
    rw [map_sub, ← mapPic0_pi7Endo, hpi_zK, ← mapPic0_comp, sigma_comp_ratToK13, sub_self]
  have h7u : (7 : ℤ) • u = 0 := seven_smul_eq_zero_of_mem_ker_pi7Endo embK13C hpi_u
  have hσ_u : mapPic0 K13.sigma.toRingHom u = -u := by
    dsimp only [u]
    rw [map_sub, ← mapPic0_comp]
    have hss : K13.sigma.toRingHom.comp K13.sigma.toRingHom = RingHom.id K13 := by
      apply RingHom.ext; intro c; exact K13.sigma_sigma c
    rw [hss, mapPic0_id, neg_sub]
  let z_sym : Pic0 K13 := zK - (4 : ℤ) • u
  have hpi_zsym : pi7Endo z_sym = mapPic0 ratToK13 x := by
    dsimp only [z_sym]
    rw [map_sub, map_zsmul, hpi_zK, hpi_u, smul_zero, sub_zero]
  have hσ_zsym : mapPic0 K13.sigma.toRingHom z_sym = z_sym := by
    dsimp only [z_sym]
    rw [map_sub, map_zsmul, hσ_u, zsmul_neg, sub_neg_eq_add]
    have hσz : mapPic0 K13.sigma.toRingHom zK = zK - u := by dsimp only [u]; abel
    rw [hσz]
    calc (zK - u) + (4 : ℤ) • u
        = zK - (4 : ℤ) • u + (7 : ℤ) • u := by module
      _ = zK - (4 : ℤ) • u := by rw [h7u, add_zero]
  have hfix_rat : ∀ g : K13 ≃ₐ[ℚ] K13, mapPic0 g.toRingHom z_sym = z_sym := fun g => by
    rcases gal_K13_eq_one_or_sigma g with rfl | rfl
    · exact mapPic0_id z_sym
    · exact hσ_zsym
  obtain ⟨y, hy⟩ := pic0_galois_descent (F := ℚ) (M := K13) z_sym hfix_rat
  have hrat_eq : algebraMap ℚ K13 = ratToK13 := Subsingleton.elim _ _
  rw [hrat_eq] at hy
  refine ⟨y, mapPic0_injective ratToK13 ?_⟩
  rw [mapPic0_pi7Endo, hy, hpi_zsym]

end Stage3
end BdmtvSplitCartan13

end MergedPart1

section MergedPart2

/-!
# Stage 3 Main Theorem: Exact `7`-adic Mordell–Weil Saturation on `J(Q_f)(ℚ)`

Combines `ker_phi7Hom_le_range_pi7Endo` (`Stage3.Pi7Descent`) with the Hecke cubic relation
`π₇³ = 7 · (T₂ + 2)²` (`Stage3.ComplexAbelJacobi`) and the explicit `T₂`-action on `D₁, D₂, D₄`
(`Stage2.HeckeCorresp`) to prove **`stage3_mordell_weil_saturation`**:
for EVERY `k : ℕ` and EVERY `x : Pic0 ℚ`,
`x ∈ ⟨D₁, D₂, D₄⟩ + 7^k · Pic0 ℚ`!
-/

namespace BdmtvSplitCartan13
namespace Stage3

open Stage2

/-- Exact cubic relation `π₇³ = 7 • (T₂² + 4 T₂ + 4)` on `Pic0 ℚ`. -/
theorem pi7Endo_cube_eq_seven_mul (x : Pic0 ℚ) :
    pi7Endo (pi7Endo (pi7Endo x)) =
      (7 : ℤ) • (T2Endo (T2Endo x) + (4 : ℤ) • T2Endo x + (4 : ℤ) • x) := by
  have hch := T2Endo_charpoly_of_emb (Rat.castHom ℂ) x
  apply sub_eq_zero.mp
  trans (T2Endo (T2Endo (T2Endo x)) + (2 : ℤ) • T2Endo (T2Endo x) - T2Endo x - x)
  · simp only [pi7Endo_apply, map_add, map_zsmul]
    module
  · exact hch

theorem pi7Endo_D1 :
    pi7Endo (D1_pic0 ℚ) = (3 : ℤ) • D1_pic0 ℚ - D4_pic0 ℚ := by
  rw [pi7Endo_apply, T2Endo_D1]; abel

theorem pi7Endo_pi7Endo_D1 :
    pi7Endo (pi7Endo (D1_pic0 ℚ)) =
      (9 : ℤ) • D1_pic0 ℚ + D2_pic0 ℚ - (5 : ℤ) • D4_pic0 ℚ := by
  rw [pi7Endo_D1, pi7Endo_apply, map_sub, map_zsmul, T2Endo_D1, T2Endo_D4]
  module

/-- Single-step `π₇`-division: every `x : Pic0 ℚ` equals `a • D₁ + π₇(y)` for some `a : ℤ, y : Pic0 ℚ`. -/
theorem mordell_weil_mod_pi7 (x : Pic0 ℚ) :
    ∃ (a : ℤ) (y : Pic0 ℚ), x = a • D1_pic0 ℚ + pi7Endo y := by
  let a : ℤ := (phi7Hom x).val
  have hker : phi7Hom (x - a • D1_pic0 ℚ) = 0 := by
    rw [map_sub, map_zsmul, phi7Hom_D1, zsmul_eq_mul, mul_one]
    dsimp only [a]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨y, hy⟩ := ker_phi7Hom_le_range_pi7Endo hker
  refine ⟨a, y, ?_⟩
  rw [hy]; abel

/-- Mod-`7` Mordell–Weil generation: every `x : Pic0 ℚ` lies in `⟨D₁, D₂, D₄⟩ + 7 · Pic0 ℚ`. -/
theorem mordell_weil_mod_seven (x : Pic0 ℚ) :
    ∃ (n1 n2 n4 : ℤ) (y : Pic0 ℚ),
      x = n1 • D1_pic0 ℚ + n2 • D2_pic0 ℚ + n4 • D4_pic0 ℚ + (7 : ℤ) • y := by
  obtain ⟨a, y1, hx1⟩ := mordell_weil_mod_pi7 x
  obtain ⟨b, y2, hy1⟩ := mordell_weil_mod_pi7 y1
  obtain ⟨c, y3, hy2⟩ := mordell_weil_mod_pi7 y2
  refine ⟨a + 3 * b + 9 * c, c, -b - 5 * c,
    T2Endo (T2Endo y3) + (4 : ℤ) • T2Endo y3 + (4 : ℤ) • y3, ?_⟩
  rw [hx1, hy1, map_add, map_zsmul, pi7Endo_D1, hy2, map_add, map_zsmul,
    map_add, map_zsmul, pi7Endo_pi7Endo_D1, pi7Endo_cube_eq_seven_mul y3]
  module

/-- **Stage 3 Main Theorem (`7`-adic Mordell–Weil Saturation)**:
For EVERY `k : ℕ` and EVERY `x : Pic0 ℚ`,
`∃ (n1 n2 n4 : ℤ) (y : Pic0 ℚ), x = n1 • D₁ + n2 • D₂ + n4 • D₄ + (7 ^ k : ℤ) • y`! -/
theorem stage3_mordell_weil_saturation (k : ℕ) (x : Pic0 ℚ) :
    ∃ (n1 n2 n4 : ℤ) (y : Pic0 ℚ),
      x = n1 • D1_pic0 ℚ + n2 • D2_pic0 ℚ + n4 • D4_pic0 ℚ + (7 ^ k : ℤ) • y := by
  induction k with
  | zero =>
    refine ⟨0, 0, 0, x, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨a1, a2, a4, y, hx⟩ := ih
    obtain ⟨b1, b2, b4, z, hy⟩ := mordell_weil_mod_seven y
    refine ⟨a1 + (7 ^ k : ℤ) * b1, a2 + (7 ^ k : ℤ) * b2, a4 + (7 ^ k : ℤ) * b4, z, ?_⟩
    rw [hx, hy, pow_succ]
    simp only [add_zsmul, mul_zsmul]
    module

end Stage3
end BdmtvSplitCartan13

end MergedPart2
