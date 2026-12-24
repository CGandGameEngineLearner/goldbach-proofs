import Mathlib
import Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization

/- The public Hilbert specialization theorem is applied once. Everything
else uses only equivariance and injectivity of the chosen projection.
The constant polynomial handles the empty singular locus as well. -/
namespace ProjectedOrbit
open Polynomial
noncomputable section

lemma transport {K L : Type} [Field K] [Field L] (f : K →+* L)
    (p : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![f x,f y] p = f (MvPolynomial.aeval ![x,y] p) := by
  have e : (MvPolynomial.aeval ![f x,f y] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] L) =
      f.toIntAlgHom.comp (MvPolynomial.aeval ![x,y]) := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun e p

lemma rootOrbit {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K] [Normal ℚ K]
    (p : Polynomial ℚ) (hp : p = 1 ∨ Irreducible p) :
    {x : K | aeval x p = 0}.ncard = p.natDegree ∧
    ∀ x y : K, aeval x p = 0 → aeval y p = 0 → ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  rcases hp with rfl | hp
  · simp
  constructor
  · have h : {x : K | aeval x p = 0} = p.rootSet K :=
      Set.ext fun _ => (mem_rootSet_of_ne hp.ne_zero).symm
    rw [h,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hp.separable (IsAlgClosed.splits _)
  · intro x y hx hy
    apply minpoly.exists_algEquiv_of_root (show IsAlgebraic ℚ y from ⟨p,hp.ne_zero,hy⟩)
    rw [← minpoly.eq_of_irreducible hp hy,map_mul,hx,zero_mul]

end
end ProjectedOrbit


theorem Conjectures.CenterManuscripts.ModelNodeOrbit : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let S := fun w => {u : K × K | ev w u = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly w)) = 0}; let proj := fun (c : ℚ) (u : K × K) => u.1 + (c : K)*u.2; let encoded := fun w c (f : Polynomial ℚ) => Set.BijOn (proj c) (S w) {z : K | Polynomial.aeval z f = 0}; let family := fun (N : ℕ) (G : List (ℤ × ℕ × ℕ) → Prop) => ∃ (m : ℕ) (b : MvPolynomial (Fin m) ℚ) (P : Polynomial (MvPolynomial (Fin m) ℚ)) (c : ℚ), b ≠ 0 ∧ P.natDegree = N ∧ ((N = 0 ∧ P = 1 ∧ b = 1) ∨ (2 ≤ N ∧ Irreducible P)) ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∃ w, G w ∧ encoded w c (P.map (MvPolynomial.eval x)); ∀ (N : ℕ) (G : List (ℤ × ℕ × ℕ) → Prop), family N G → ∃ w, G w ∧ (∀ u, ¬ bad w u) ∧ (S w).ncard = N ∧ ∀ u ∈ S w, ∀ v ∈ S w, ∃ σ : K ≃ₐ[ℚ] K, (σ u.1, σ u.2) = v) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso S proj encoded family N G hf
  obtain ⟨m,b,P,c,hb,hd,tag,realize⟩ := hf
  have special : ∃ (w : List (ℤ × ℕ × ℕ)) (q : Polynomial ℚ), G w ∧ encoded w c q ∧
      q.natDegree = N ∧ (q = 1 ∨ Irreducible q) ∧ ∀ t : ℚ, q.eval t ≠ 0 := by
    rcases tag with ⟨rfl,rfl,rfl⟩ | ⟨low,irr⟩
    · obtain ⟨w,hw,h⟩ := realize 0 (by simp)
      exact ⟨w,1,hw,by simpa using h,by simp,Or.inl rfl,by simp⟩
    · obtain ⟨x,hx,iq,dq,nq⟩ :=
        Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization m P b irr
          (hd.symm ▸ low) hb
      obtain ⟨w,hw,h⟩ := realize x hx
      exact ⟨w,_,hw,h,dq.trans hd,Or.inr iq,nq⟩
  obtain ⟨w,q,hw,h,dq,iq,nq⟩ := special
  obtain ⟨card,orbit⟩ := ProjectedOrbit.rootOrbit (K := AlgebraicClosure ℚ) q iq
  refine ⟨w,hw,?_,h.ncard_eq.trans (card.trans dq),?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    let f := algebraMap ℚ K
    have mem : (f x, f y) ∈ S w := by
      change MvPolynomial.aeval ![f x,f y] (poly w) = 0 ∧
        ∀ i, MvPolynomial.aeval ![f x,f y] (MvPolynomial.pderiv i (poly w)) = 0
      have eq : MvPolynomial.aeval ![x,y] (poly w) = 0 := hx
      constructor
      · exact (ProjectedOrbit.transport f _ x y).trans ((congrArg f eq).trans (map_zero f))
      · intro i
        exact (ProjectedOrbit.transport f _ x y).trans ((congrArg f (hy i)).trans (map_zero f))
    have root : Polynomial.aeval (proj c (f x,f y)) q = 0 := h.mapsTo mem
    have projEq : proj c (f x,f y) = f (x + c*y) := by
      simp [proj,f]
    apply nq (x+c*y)
    apply f.injective
    rwa [map_zero,← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,← projEq]
  · intro u hu v hv
    obtain ⟨σ,hσ⟩ := orbit _ _ (h.mapsTo hu) (h.mapsTo hv)
    refine ⟨σ,h.injOn ?_ hv ?_⟩
    · have move (p : MvPolynomial (Fin 2) ℤ)
          (e : MvPolynomial.aeval ![u.1,u.2] p = 0) :
          MvPolynomial.aeval ![σ u.1,σ u.2] p = 0 :=
        (ProjectedOrbit.transport σ.toRingEquiv.toRingHom p u.1 u.2).trans
          ((congrArg σ.toRingEquiv.toRingHom e).trans (map_zero _))
      exact ⟨move _ hu.1,fun i => move _ (hu.2 i)⟩
    · simpa [proj] using hσ
