import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M05CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Minimal uniqueness of formal parameter arcs (Smooth implicit uniqueness).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open MvPolynomial

namespace ArcUniq

private lemma dPol_zero' {ι : Type*} [Fintype ι] (z v : ι → ℂ) :
    SAV.AV.dPol (0 : MvPolynomial ι ℂ) z v = 0 := by
  simp [SAV.AV.dPol]

private lemma dPol_C' {ι : Type*} [Fintype ι] (c : ℂ) (z v : ι → ℂ) :
    SAV.AV.dPol (C c : MvPolynomial ι ℂ) z v = 0 := by
  simp [SAV.AV.dPol]

private lemma dPol_X' {ι : Type*} [Fintype ι] (i : ι) (z v : ι → ℂ) :
    SAV.AV.dPol (X i : MvPolynomial ι ℂ) z v = v i := by
  classical
  simp [SAV.AV.dPol, pderiv_X, Pi.single_apply]

private lemma dPol_add' {ι : Type*} [Fintype ι] (f g : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    SAV.AV.dPol (f + g) z v = SAV.AV.dPol f z v + SAV.AV.dPol g z v := by
  simp [SAV.AV.dPol, map_add, mul_add, Finset.sum_add_distrib]

private lemma dPol_mul' {ι : Type*} [Fintype ι] (f g : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    SAV.AV.dPol (f * g) z v = eval z f * SAV.AV.dPol g z v + eval z g * SAV.AV.dPol f z v := by
  simp [SAV.AV.dPol, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dPol_sum' {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → MvPolynomial ι ℂ)
    (z v : ι → ℂ) : SAV.AV.dPol (∑ a ∈ s, f a) z v = ∑ a ∈ s, SAV.AV.dPol (f a) z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPol_zero']
  | @insert a s ha hs => rw [Finset.sum_insert ha, Finset.sum_insert ha, dPol_add', hs]

private def shiftPol {ι : Type*} (c : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  bind₁ fun i => X i + C (c i)

private lemma aeval_shiftPol {ι R : Type*} [CommSemiring R] [Algebra ℂ R]
    (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → R) :
    aeval z (shiftPol c f) = aeval (fun i => z i + algebraMap ℂ R (c i)) f := by
  rw [shiftPol, aeval_bind₁]; simp

private lemma eval_shiftPol {ι : Type*} (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (shiftPol c f) = eval (z + c) f := by
  change _ = eval (fun i => z i + c i) f
  simpa using aeval_shiftPol c f z

private lemma dPol_shiftPol {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : MvPolynomial ι ℂ)
    (z v : ι → ℂ) : SAV.AV.dPol (shiftPol c f) z v = SAV.AV.dPol f (z + c) v := by
  induction f using MvPolynomial.induction_on with
  | C => simp [shiftPol, dPol_C']
  | add f g hf hg => rw [map_add, dPol_add', hf, hg, dPol_add']
  | mul_X f i hf =>
    have hX : shiftPol c (X i) = X i + C (c i) := by simp [shiftPol]
    rw [map_mul, dPol_mul', eval_shiftPol, eval_shiftPol, hf, hX, dPol_add',
        dPol_X', dPol_C', add_zero, dPol_mul', dPol_X']

private lemma exists_divided_row {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℂ R] [Aug R] {v w : ι → R}
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0) (f : MvPolynomial ι ℂ) :
    ∃ L : ι → R, (∀ j, Aug.res (L j) = SAV.AV.dPol f 0 (Pi.single j 1)) ∧
      aeval v f - aeval w f = ∑ j, L j * (v j - w j) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [dPol_C'], by simp⟩
  | add f g ihf ihg =>
    obtain ⟨L, hL, eL⟩ := ihf; obtain ⟨M, hM, eM⟩ := ihg
    refine ⟨L + M, by simp [hL, hM, dPol_add'], ?_⟩
    rw [map_add, map_add, add_sub_add_comm, eL, eM]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X f i ih =>
    obtain ⟨L, _, eL⟩ := ih
    refine ⟨fun j => v i * L j + if j = i then aeval w f else 0, ?_, ?_⟩
    · intro j
      have hf : Aug.res (aeval w f) = eval 0 f := by
        change (Aug.res.comp (aeval w)) f = _
        have : Aug.res.comp (aeval w) = aeval (0 : ι → ℂ) := by
          apply MvPolynomial.algHom_ext; intro k; simp [hw k]
        rw [this]; rfl
      by_cases h : j = i
      · subst j; simp [hv, hf, dPol_mul', dPol_X']
      · simp [h, hv, dPol_mul', dPol_X', Ne.symm h]
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← eL,
        map_mul, aeval_X, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

private lemma implicit_unique {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R] [Aug R]
    {v w : ι → R} (q : ι → MvPolynomial ι ℂ) (hjac : ∀ i z, SAV.AV.dPol (q i) 0 z = z i)
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (heq : ∀ i, aeval v (q i) = aeval w (q i)) : v = w := by
  classical
  choose L hL eL using fun i => exists_divided_row hv hw (q i)
  let M := Matrix.of L
  have hres : (Aug.res (R := R)).mapMatrix M = 1 := by
    ext i j; change Aug.res (L i j) = _
    rw [hL, hjac, Matrix.one_apply, Pi.single_apply]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply Aug.unit
    rw [AlgHom.map_det, hres, Matrix.det_one]
    exact one_ne_zero
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  change ∑ j, L i j * (v j - w j) = 0
  rw [← eL, heq, sub_self]

private def linPol {X : SAV.AV} (p : Params X) (a : Fin (SAV.AV.g X)) : MvPolynomial X.ι ℂ :=
  letI := X.fin; ∑ j, C (p.mat a j) * MvPolynomial.X j

private lemma linPol_eval {X : SAV.AV} (p : Params X) (a : Fin (SAV.AV.g X)) (z : X.ι → ℂ) :
    eval z (linPol p a) = letI := X.fin; ∑ j, p.mat a j * z j := by
  letI := X.fin; simp [linPol]

private lemma dPol_linPol {X : SAV.AV} (p : Params X) (a : Fin (SAV.AV.g X)) (z v : X.ι → ℂ) :
    letI := X.fin; SAV.AV.dPol (linPol p a) z v = ∑ j, p.mat a j * v j := by
  letI := X.fin; simp [linPol, dPol_sum', dPol_mul', dPol_C', dPol_X']

private def Row {X : SAV.AV} (p : Params X) (x : X.pts) (q : MvPolynomial X.ι ℂ)
    (A : Fin (SAV.AV.g X) → ℂ) : Prop :=
  letI := X.add
  ∀ y : X.pts, X.coord y (SAV.AV.den X) ≠ 0 →
    eval (PVH.aff X.toPV y (SAV.AV.den X) - PVH.aff X.toPV x (SAV.AV.den X)) q =
      ∑ a, A a * (p.eval y a - p.eval x a)

private lemma eval_aff_eq_zero {X : SAV.PV} {x : X.pts} {i : X.ι} (hx : X.coord x i ≠ 0)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d) (hv : ∀ y, eval (X.coord y) f = 0) :
    eval (PVH.aff X x i) f = 0 := by
  have heq : eval (PVH.aff X x i) f = (X.coord x i)⁻¹ ^ d * eval (X.coord x) f := by
    have : PVH.aff X x i = fun j => (X.coord x i)⁻¹ * X.coord x j := funext fun j => div_eq_inv_mul _ _
    rw [this]; exact hf.eval_smul (X.coord x i)⁻¹ (X.coord x)
  rw [heq, hv x, mul_zero]

private lemma row_separates {X : SAV.AV} {p : Params X} {x : X.pts} (hx : p.Reg x)
    (v : X.ι → ℂ) (h : ∀ q A, Row p x q A → letI := X.fin; SAV.AV.dPol q 0 v = 0) : v = 0 := by
  letI := X.add; letI := X.fin
  apply hx.2 v
  · rw [SAV.PV.mem_tangent_aff X.toPV hx.1]
    constructor
    · have hr : Row p x (MvPolynomial.X (SAV.AV.den X)) 0 := fun y hy => by
        simp [PVH.aff, hx.1, hy]
      simpa [dPol_X'] using h _ _ hr
    · intro d f hf hv
      have hr : Row p x (shiftPol (PVH.aff X.toPV x (SAV.AV.den X)) f) 0 := fun y hy => by
        rw [eval_shiftPol, sub_add_cancel, eval_aff_eq_zero hy hf hv]; simp
      have h0 := h _ _ hr
      rw [dPol_shiftPol, zero_add] at h0
      exact h0
  · intro a
    have hr : Row p x (linPol p a) (Pi.single a 1) := fun y _ => by
      rw [linPol_eval]
      simp [Params.eval, PVH.aff, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    simpa [dPol_linPol] using h _ _ hr

theorem ext_inf {X : SAV.AV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (p : Params X) {ξ η : Inf X.toPV R} {x : X.pts} (hx : p.Reg x)
    (hξ : ξ.base = x) (hη : η.base = x)
    (he : ∀ a, p.evalInf ξ a = p.evalInf η a) : ξ = η := by
  letI := X.add; letI := X.fin
  let s : Set ((X.ι → ℂ) →ₗ[ℂ] ℂ) :=
    {D | ∃ q A, Row p x q A ∧ ∀ v, SAV.AV.dPol q 0 v = D v}
  have hs : Submodule.span ℂ s = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! hall
    exact hz (row_separates hx z fun q A hr => hall (SAV.AV.dPol q 0) ⟨q, A, hr, fun _ => rfl⟩)
  have hall (D : (X.ι → ℂ) →ₗ[ℂ] ℂ) : D ∈ s := by
    have hd : D ∈ Submodule.span ℂ s := hs.symm ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem D h => exact h
    | zero => exact ⟨0, 0, by simp [Row], by simp [dPol_zero']⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨q, A, hr, hq⟩ := h1; obtain ⟨q', A', hr', hq'⟩ := h2
      exact ⟨q + q', A + A',
        fun y hy => by simp [hr y hy, hr' y hy, add_mul, Finset.sum_add_distrib],
        by simp [dPol_add', hq, hq']⟩
    | smul c _ _ h1 =>
      obtain ⟨q, A, hr, hq⟩ := h1
      exact ⟨C c * q, c • A,
        fun y hy => by simp [hr y hy, mul_assoc, Finset.mul_sum],
        by simp [dPol_mul', dPol_C', hq]⟩
  choose q A hr hj using fun i : X.ι => hall (LinearMap.proj i)
  have hnξ : X.coord ξ.base (SAV.AV.den X) ≠ 0 := hξ.symm ▸ hx.1
  have hnη : X.coord η.base (SAV.AV.den X) ≠ 0 := hη.symm ▸ hx.1
  have eqn_inf (i : X.ι) (ζ : Inf X.toPV R) (hζ : X.coord ζ.base (SAV.AV.den X) ≠ 0) :
      aeval (fun j => ζ.aff (SAV.AV.den X) j - algebraMap ℂ R (PVH.aff X.toPV x (SAV.AV.den X) j)) (q i) =
        ∑ a, algebraMap ℂ R (A i a) * (p.evalInf ζ a - algebraMap ℂ R (p.eval x a)) := by
    let g : MvPolynomial X.ι ℂ :=
      shiftPol (-(PVH.aff X.toPV x (SAV.AV.den X))) (q i - ∑ a, C (A i a) * linPol p a)
    have h0 : ζ.eval (fun y => eval (SAV.PV.aff X.toPV y (SAV.AV.den X)) g) = 0 :=
      SAV.PV.Inf.eval_eq_zero ζ ((SAV.PV.eventually_ne_zero X.toPV (SAV.PV.var_mem X.toPV _) hζ).mono fun y hy => by
        rw [eval_shiftPol, ← sub_eq_add_neg]
        simp only [map_sub, map_sum, map_mul, eval_C, linPol_eval, Pi.sub_apply]
        have heq_y : eval (SAV.PV.aff X.toPV y (SAV.AV.den X) - PVH.aff X.toPV x (SAV.AV.den X)) (q i) =
            ∑ a, A i a * (p.eval y a - p.eval x a) := hr i y hy
        rw [heq_y]
        have hsum_eq : ∑ a, A i a * (p.eval y a - p.eval x a) =
            ∑ a, A i a * ∑ j, p.mat a j * (SAV.PV.aff X.toPV y (SAV.AV.den X) j - PVH.aff X.toPV x (SAV.AV.den X) j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1; simp [Params.eval, PVH.aff, SAV.PV.aff, mul_sub, Finset.sum_sub_distrib]
        rw [hsum_eq, sub_self])
    rw [SAV.PV.Inf.eval_poly_aff ζ hζ g, aeval_shiftPol] at h0
    simp only [Pi.neg_apply, map_neg, ← sub_eq_add_neg, map_sub, sub_eq_zero] at h0
    rw [h0]
    simp [linPol, mul_sub, Finset.sum_sub_distrib, Params.evalInf, Params.eval, PVH.aff]
  refine SAV.PV.Inf.ext_aff ξ (hξ.trans hη.symm) hnξ ?_
  have heq_sub :
      (fun j => ξ.aff (SAV.AV.den X) j - algebraMap ℂ R (PVH.aff X.toPV x (SAV.AV.den X) j)) =
      (fun j => η.aff (SAV.AV.den X) j - algebraMap ℂ R (PVH.aff X.toPV x (SAV.AV.den X) j)) := by
    refine implicit_unique q hj ?_ ?_ fun i => ?_
    · intro j; change Aug.res (ξ.aff _ j - algebraMap ℂ R _) = 0
      rw [map_sub, SAV.PV.Inf.res_aff ξ (SAV.AV.den X) j, hξ, AlgHom.commutes]; exact sub_self _
    · intro j; change Aug.res (η.aff _ j - algebraMap ℂ R _) = 0
      rw [map_sub, SAV.PV.Inf.res_aff η (SAV.AV.den X) j, hη, AlgHom.commutes]; exact sub_self _
    · exact (eqn_inf i ξ hnξ).trans (by simp_rw [he]; exact (eqn_inf i η hnη).symm)
  funext j
  have h := congrFun heq_sub j
  exact sub_left_inj.mp h

end ArcUniq
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
