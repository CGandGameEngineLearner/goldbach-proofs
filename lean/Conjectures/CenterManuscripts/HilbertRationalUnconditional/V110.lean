import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V109
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V043
import Conjectures.CenterManuscripts.UnitClassRegulatorMajorant
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V050

-- Merged module: Conjectures.CenterManuscripts.HighHeightUniform
section
/- SPDX-License-Identifier: Apache-2.0
   The plane model construction follows FieldSmoothHighAux.finite from the
   verified FieldSmoothHighFinite. The height estimate is H31PlaneCurve from
   PlaneHighFiniteness, adapted from lsernau/abc-lean at
   6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al.
   Copyright 2026 Anthropic, PBC. See the imported module for attribution.
   We use the algorithmic bounds on coefficients and the ground field and
   take an integer majorant before specializing the two exponents. -/

section
/- The degree and discriminant estimates use the verified UnitClassRegulatorMajorant,
   Goldbach-Proofs/goldbach-proofs, Apache-2.0, SHA-256 c127d85d194fba68ac0b0f930cdd05810d67fffb5e69eecd54808c262c52c0d0.
   The logarithm identity is the elementary calculation in MerelAllDimensions.M007,
   NumberField.log_rootDiscr. -/
open UnitClassRegulatorMajorantAux

private theorem uniformGroundFieldSize : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A → ℕ, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → Module.finrank ℚ K ≤ f l ∧ Real.log (NumberField.rootDiscr K) ≤ (f l : ℝ)) := by
  classical
  intro A P pol valid val Z
  refine ⟨fun l => l.length + discrBound l,
    (Primrec.nat_add.comp Primrec.list_length prim_discrBound).to_comp, ?_⟩
  intro K _ _ a l hl
  obtain ⟨hmin, hadj⟩ := hl
  have hdeg : Module.finrank ℚ K ≤ l.length := by
    let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
      ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv)
    rw [pba.finrank]
    simp [pba, Algebra.adjoin.powerBasis,
      show minpoly ℚ a = polOf l from hmin, natDegree_polOf_le]
  refine ⟨hdeg.trans (Nat.le_add_right _ _), ?_⟩
  have hd : |(NumberField.discr K : ℝ)| ≤ (discrBound l : ℝ) :=
    abs_discr_le_discrBound hmin hadj
  have hn : (1 : ℝ) ≤ Module.finrank ℚ K :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  rw [NumberField.rootDiscr_def, Real.log_rpow (by simpa using NumberField.discr_ne_zero K),
    Int.cast_abs, inv_mul_eq_div]
  exact (div_le_self (show 0 ≤ Real.log |(NumberField.discr K : ℝ)| by
    simpa using Real.log_intCast_nonneg (NumberField.discr K)) hn).trans
      ((Real.log_le_self (abs_nonneg _)).trans
        (hd.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))))

end

namespace UniformFieldBounds
open NumberField MvPolynomial

def major (r s : ℕ) (t : ℕ × ℕ) : ℕ :=
  (15 * t.1) ^ r * (t.1 + t.2) + (15 * t.1 * (1 + t.2)) ^ s

theorem majorP (r s : ℕ) : Primrec (major r s) := by
  have h : Primrec (fun t : ℕ × ℕ => 15 * t.1) :=
    Primrec.nat_mul.comp (Primrec.const 15) Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (UnitClassRegulatorMajorantAux.prim_pow h (Primrec.const r))
      (Primrec.nat_add.comp Primrec.fst Primrec.snd))
    (UnitClassRegulatorMajorantAux.prim_pow
      (Primrec.nat_mul.comp h (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))
      (Primrec.const s))

theorem major_le (r s d n : ℕ) (x y : ℝ) (hx : x ≤ n) (hy : y ≤ n) (hp : 0 ≤ y) :
    (15 * (d : ℝ)) ^ r * (d + x) + (15 * (d : ℝ) * (1 + y)) ^ s ≤
      (major r s (d, n) : ℝ) := by
  simp only [major, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) (by positivity))
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (by positivity)) _)

theorem uniform {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] (i : K →+* L)
    (G : MvPolynomial (Fin 2) K) (irr : Irreducible (G.map i))
    (no : FieldSmoothHighAux.High (G.map i)) {d n : ℕ}
    (hd : G.totalDegree ≤ d) (hc : ∀ e, absLogHeight₁ (G.coeff e) ≤ (d : ℝ))
    (hn : Module.finrank ℚ K ≤ n) (hdisc : Real.log (rootDiscr K) ≤ (n : ℝ))
    (p : Fin 2 → K) (hp : eval p G = 0) (j : Fin 2) :
    absLogHeight₁ (p j) ≤ (major (2 * 10 ^ 8) (10 ^ 15) (d,n) : ℝ) := by
  classical
  have hp' : eval (i ∘ p) (G.map i) = 0 := by rw [← map_eval, hp, map_zero]
  obtain ⟨F, _, _, x, y, model⟩ :=
    Curve.exists_isPlaneModel_of_irreducible irr (FieldSmoothHighAux.second no hp')
  have bound := PlaneModel.absLogHeight₁_le_of_two_le_genus model hd hc
    (FieldSmoothHighAux.lower no model) hp j
  have hlog : Real.log (Module.finrank ℚ K) ≤ (n : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hn)
  have hzero : 0 ≤ Real.log (Module.finrank ℚ K) :=
    Real.log_natCast_nonneg _
  try simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at bound
  exact bound.trans (major_le _ _ d n _ _ hdisc hlog hzero)

end UniformFieldBounds

open MvPolynomial Conjectures.CenterManuscripts UniformFieldBounds

set_option maxHeartbeats 1600000 in
theorem Conjectures.CenterManuscripts.HighHeightUniform : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let bounded := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (b : ℤ) => ∀ u ∈ Z a p, max (NumberField.absLogHeight₁ u.1) (NumberField.absLogHeight₁ u.2) ≤ (b : ℝ); ∃ f : A × P → ℕ, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Hi a p → bounded a p (f (l,p) : ℤ)) := by
  classical
  intro A P pol valid val Z H Abs Hi bounded
  obtain ⟨c,hc,sc⟩ := HighHeightCoefficients
  obtain ⟨g,hg,sg⟩ := uniformGroundFieldSize
  refine ⟨fun z => major (2 * 10 ^ 8) (10 ^ 15) (c z, g z.1),
    (majorP (2 * 10 ^ 8) (10 ^ 15)).to_comp.comp (hc.pair (hg.comp Computable.fst)), ?_⟩
  intro K _ _ a l hl p irr no u hu
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ K L
  have hp : eval ![u.1, u.2] (H a p) = 0 := by
    change (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 at hu
    simpa [H, map_list_sum, List.map_map, Function.comp_def] using hu
  obtain ⟨hd, hb⟩ := sc K a l hl p
  obtain ⟨hn, hr⟩ := sg K a l hl
  have h := UniformFieldBounds.uniform (algebraMap K L) (H a p) irr no hd hb hn hr
    ![u.1, u.2] hp
  rw [Int.cast_natCast]
  exact max_le (h 0) (h 1)
end

-- Merged module: Conjectures.CenterManuscripts.FieldHighPointList
section
set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.FieldHighPointList : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∃ F : A × P →. List (A × A), Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Hi a p → ∃ w ∈ F (l,p), let v := w.map (fun x => (val a x.1,val a x.2)); v.Nodup ∧ ∀ u, (u ∈ v ↔ u ∈ Z a p)) := by
  classical
  intro A P pol valid val Z H Abs Hi
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.HighHeightUniform
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.HighHeightList
  refine ⟨fun t => g (t, Int.ofNat (f t)),
    cg.comp (Computable.id.pair (FieldSysCommon.primrec_int_ofNat.to_comp.comp cf)), ?_⟩
  intro K inst nf a l hl p ha hh
  obtain ⟨z,hz,hd,he⟩ := hg K a l hl p (f (l,p) : ℤ) (hf K a l hl p ha hh)
  refine ⟨z,hz,hd,?_⟩
  intro u
  have h := Set.ext_iff.mp he u
  rw [Finset.mem_coe, List.mem_toFinset] at h
  exact h
end
