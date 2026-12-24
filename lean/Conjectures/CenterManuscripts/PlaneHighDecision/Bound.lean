import Conjectures.CenterManuscripts.PlaneHighDecision.Quadratic
import Conjectures.CenterManuscripts.PlaneHighDecision.Cover

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem bi_image (l : Input) :
    Bivariate.equivMvPolynomial K (bi K l) =
      MvPolynomial.map (Int.castRingHom K) (sparse l) := by
  induction l with
  | nil => simp [bi, sparse]
  | cons t l ih =>
    simp only [bi, sparse, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      Bivariate.equivMvPolynomial_C_X, Bivariate.equivMvPolynomial_X, map_intCast,
      MvPolynomial.map_C, MvPolynomial.map_X, Int.coe_castRingHom] at ih ⊢
    rw [ih]

theorem rel_move {M : Type*} [Field M] [Algebra K M] (g : F →ₐ[K] M) (x y : F)
    (p : K[X][Y]) :
    aevalAeval (g x) (g y) p = g (aevalAeval x y p) := by
  have h : aevalAeval (R := K) (g x) (g y) = g.comp (aevalAeval x y) := by
    apply (aevalAevalEquiv K M).symm.injective
    simp [aevalAevalEquiv, aevalAeval]
  exact DFunLike.congr_fun h p

theorem bound_coord [CharZero K] [IsAlgClosed K] (a b : K)
    (g : F →ₐ[K] (curve a b).FunctionField) (u : F) (hu : g u = U (curve a b))
    (x y : F) (hg : ∀ L : IntermediateField K F, x ∈ L → y ∈ L → L = ⊤)
    (hf : Transcendental K x → FiniteDimensional K⟮x⟯ F)
    (p : K[X][Y]) (hp : p ≠ 0) (he : aevalAeval x y p = 0)
    (n : ℕ) (hn : p.natDegree ≤ n) :
    ∃ c : FracData K, small (2 * n + 3) c ∧ c.d ≠ 0 ∧ c.value (curve a b) = g x := by
  by_cases ht : IsAlgebraic K x
  · have hm := mem_algebraicClosure_iff.mpr ht
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hm
    refine ⟨⟨C c, 0, 1⟩, by simp [small], one_ne_zero, ?_⟩
    simp [FracData.value]
  have := hf ht
  obtain ⟨q, hq, hz, hd⟩ := relation_of_rank ht u
  apply rel_small a b (g x) q hq _ (hd.trans ((bound_simple ht hg p hp he).trans hn))
  rw [← hu, rel_move, hz, map_zero]

def bound (l : Input) := 2 * weight l + 3

def bounded (K : Type*) [Field K] (l : Input) : Prop :=
  ∃ (a b : K) (r s : FracData K), small (bound l) r ∧ small (bound l) s ∧
    (curve a b).Δ ≠ 0 ∧ r.d ≠ 0 ∧ s.d ≠ 0 ∧ (r.varying ∨ s.varying) ∧
    MvPolynomial.aeval ![r.value (curve a b), s.value (curve a b)] (sparse l) = 0

theorem small_cover [CharZero K] [IsAlgClosed K] (l : Input)
    (p : PlaneRing K) (hp : Irreducible p)
    (hpl : p = MvPolynomial.map (Int.castRingHom K) (sparse l))
    (v : Fin 2 → F) (hk : RingHom.ker (MvPolynomial.aeval (R := K) v) = Ideal.span {p})
    (hg : ∀ L : IntermediateField K F, (∀ i, v i ∈ L) → L = ⊤)
    (hn : ¬obstructionCert K F) : bounded K l := by
  obtain ⟨i, hi⟩ := variable_transcendental p hp v hk
  have he : MvPolynomial.aeval v p = 0 := by
    change p ∈ RingHom.ker (MvPolynomial.aeval (R := K) v)
    rw [hk]
    exact Ideal.subset_span rfl
  have hdep : ¬AlgebraicIndependent K v := fun h => hp.ne_zero
    ((algebraicIndependent_iff_injective_aeval.mp h) (he.trans (map_zero _).symm))
  have hf := finite_of_generators v hdep hg
  have := hf i hi
  have hd := dim_of_finite hi
  obtain ⟨P⟩ := pole_exists hd hi
  obtain ⟨a, b, hell, g, u, hu⟩ := P.low_cover hd hn
  have hgen (L : IntermediateField K F) (h₀ : v 0 ∈ L) (h₁ : v 1 ∈ L) : L = ⊤ := by
    apply hg
    intro j
    fin_cases j <;> assumption
  have hbi : bi K l ≠ 0 := by
    intro h
    exact hp.ne_zero (hpl.trans (by rw [← bi_image, h, map_zero]))
  have hbe : aevalAeval (v 0) (v 1) (bi K l) = 0 := by rw [bi_at, ← hpl, he]
  obtain ⟨r, hr, hrn, hrz⟩ := bound_coord a b g u hu (v 0) (v 1) hgen (hf 0)
    _ hbi hbe _ (bi_deg K l).1
  obtain ⟨s, hs, hsn, hsz⟩ := bound_coord a b g u hu (v 1) (v 0)
    (fun L h k => hgen L k h) (hf 1) _ (mt (map_eq_zero_iff _ Bivariate.swap.injective).mp hbi)
    ((Bivariate.aevalAeval_swap _ _ _).trans hbe) _ (bi_deg K l).2
  let E := curve a b
  refine ⟨a, b, r, s, hr, hs, E.isUnit_Δ.ne_zero, hrn, hsn, ?_, ?_⟩
  · rw [r.varying_iff E hrn, s.varying_iff E hsn, hrz, hsz]
    have ht : Transcendental K (g (v i)) :=
      fun ha => hi ((isAlgebraic_algHom_iff g g.injective).mp ha)
    fin_cases i
    · exact Or.inl ht
    · exact Or.inr ht
  · rw [hrz, hsz]
    have h := (rel_move g _ _ _).trans ((congrArg g hbe).trans (map_zero g))
    have hh := bi_at (K := K) ![g (v 0), g (v 1)] l
    have hw := hh.symm.trans h
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom] at hw
    rw [MvPolynomial.aeval_eq_eval₂Hom, Subsingleton.elim (algebraMap ℤ E.FunctionField)
      ((algebraMap K E.FunctionField).comp (Int.castRingHom K))]
    exact hw

end Conjectures.CenterManuscripts.PlaneHighAux
