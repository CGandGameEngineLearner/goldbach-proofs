import Mathlib
import Conjectures.CenterManuscripts.ModelUnmarkedFamily.Incidence
import Conjectures.CenterManuscripts.ModelUnmarkedFamily.DescentAndEval
import Conjectures.CenterManuscripts.ModelGenericNodeOrbit
import Conjectures.CenterManuscripts.CubicSingularParametrization

/- SPDX-License-Identifier: Apache-2.0
   Short cubic coordinates from ModelSectionProducts. The fraction field
   constructions follow PlaneHighDecision.Plane and PlaneHighDecision.ModelMap
   by yuukiyuri-code at goldbach-proofs 37e20861c0. -/

noncomputable section
namespace Unmarked
open Conjectures.CenterManuscripts
open ModelProjectionEquation PlaneHighAux PlaneHighAux.SimplePole

variable {M L : Type} [Field M] [Field L] [Algebra KQ M] [Algebra KQ L]

open MvPolynomial in
lemma equivalence (d : CurveData) (x y : M)
    (h : Curve.IsPlaneModel (fE KQ d.l) x y) :
    letI := planeCoord_isPrime d.hl_absq
    Nonempty (Fn d ≃ₐ[KQ] M) := by
  have := planeCoord_isPrime d.hl_absq
  let I := Ideal.span ({fE KQ d.l} : Set (MvPolynomial (Fin 2) KQ))
  let g := aeval (R := KQ) ![x,y]
  have e (p) : g p = 0 ↔ p ∈ I :=
    (h.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd p).trans Ideal.mem_span_singleton.symm
  let f : Base d →ₐ[KQ] M := Ideal.Quotient.liftₐ I g (fun p hp => (e p).mpr hp)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun hp => Ideal.Quotient.eq_zero_iff_mem.mpr ((e p).mp hp)
  let φ : Fn d →ₐ[KQ] M := IsFractionRing.liftAlgHom hf
  have ht : φ.fieldRange = ⊤ := by
    apply top_unique
    rw [← h.adjoin_eq_top]
    apply IntermediateField.adjoin_le_iff.mpr
    have mem (p) : g p ∈ φ.fieldRange :=
      ⟨algebraMap (Base d) (Fn d) (Ideal.Quotient.mk I p),
        IsFractionRing.lift_algebraMap (g := f.toRingHom) hf _⟩
    rintro z (rfl|hz)
    · simpa [g] using mem (X 0)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      simpa [g] using mem (X 1)
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective,AlgHom.fieldRange_eq_top.mp ht⟩⟩

section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

lemma cubicMap (a b : KQ) (x y : M) (hx : Transcendental KQ x)
    (hy : y^2 = x^3 + algebraMap KQ M a * x + algebraMap KQ M b) :
    Nonempty ((shortCurve a b).toAffine.FunctionField →ₐ[KQ] M) := by
  let E := (shortCurve a b).toAffine
  have he : E.polynomial.eval₂ (Polynomial.aeval (R := KQ) x).toRingHom y = 0 := by
    simp only [E, Affine.polynomial, shortCurve, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
      eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
      map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
    exact hy
  let g : E.CoordinateRing →ₐ[KQ] M := AdjoinRoot.liftAlgHom E.polynomial (Polynomial.aeval x) y he
  have hpoly (p : KQ[X]) : g (algebraMap KQ[X] E.CoordinateRing p) = Polynomial.aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    by_contra hn
    obtain ⟨d,hd,r,hr⟩ := clear_denom E z hn
    exact hx ⟨d,hd,by rw [← hpoly,hr,map_mul,hz,zero_mul]⟩
  exact ⟨IsFractionRing.liftAlgHom hi⟩

end

lemma transportTr (f : M →ₐ[KQ] L) {x : M} (h : Transcendental KQ x) :
    Transcendental KQ (f x) := by
  intro ha
  obtain ⟨a,ha⟩ := constant ha
  rw [← f.commutes] at ha
  exact h ((f.injective ha) ▸ isAlgebraic_algebraMap a)

lemma generates (E : WeierstrassCurve.Affine KQ) (T : IntermediateField KQ E.FunctionField)
    (hu : U E ∈ T) (hv : V E ∈ T) : T = ⊤ := by
  have mem (p : Polynomial KQ) : Polynomial.aeval (U E) p ∈ T := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact T.mul_mem (T.algebraMap_mem a) (pow_mem hu n)
  apply top_unique
  intro z _
  obtain ⟨p,q,d,_,rfl⟩ := represent E z
  exact T.div_mem (T.add_mem (mem _) (T.mul_mem (mem _) hv)) (mem _)

lemma coordinates (a b : KQ) :
    let E := (shortCurve a b).toAffine
    V E ^ 2 = U E ^ 3 + algebraMap KQ E.FunctionField a * U E +
      algebraMap KQ E.FunctionField b := by
  intro E
  have h := pair_rel E
  rw [show E.a₁ = 0 from rfl, show E.a₂ = 0 from rfl, show E.a₃ = 0 from rfl,
      show E.a₄ = a from rfl, show E.a₆ = b from rfl] at h
  simp only [map_add,map_mul,map_pow,map_zero,Polynomial.aeval_X,
    Polynomial.aeval_C,zero_mul,add_zero,sub_zero] at h
  exact h

lemma makeModel (d : CurveData) (hlarge : 4 ≤ d.n) (a b : KQ)
    (x y : (shortCurve a b).toAffine.FunctionField)
    (h : Curve.IsPlaneModel (fE KQ d.l) x y) :
    letI := planeCoord_isPrime d.hl_absq
    ∃ D : Model KQ (Fn d) d.n, D.A = a ∧ D.B = b ∧ D.sec = sections d := by
  have := planeCoord_isPrime d.hl_absq
  obtain ⟨e⟩ := equivalence d x y h
  let E := (shortCurve a b).toAffine
  let f := e.symm.toAlgHom
  have hgen : ∀ T : IntermediateField KQ (Fn d), f (U E) ∈ T → f (V E) ∈ T → T = ⊤ := by
    intro T hu hv
    have eq := generates E (T.comap f) hu hv
    apply top_unique
    intro t _
    obtain ⟨s,rfl⟩ := e.symm.surjective t
    change s ∈ T.comap f
    rw [eq]
    trivial
  have hrel : f (V E)^2 = f (U E)^3 + algebraMap KQ (Fn d) a * f (U E) +
      algebraMap KQ (Fn d) b := by
    simpa only [map_add,map_mul,map_pow,AlgHom.commutes] using congrArg f (coordinates a b)
  have hw : ∃ W : Submodule KQ (Fn d), FiniteDimensional KQ W ∧
      Module.finrank KQ W = 2*d.n ∧ ∀ i j, sections d i * sections d j ∈ W := by
    refine ⟨d.W KQ d.hl_absq 2, ?_, d.finrank_W_K 2 (by decide), fun i j =>
      d.W_mul_mem KQ d.hl_absq (d.sig_mem_W1 KQ d.hl_absq i) (d.sig_mem_W1 KQ d.hl_absq j)⟩
    unfold CurveData.W
    exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact ⟨⟨a,b,f (U E),f (V E),sections d,transportTr f (trU E),hrel,hgen,secGen d,hw,hlarge⟩,
    rfl,rfl,rfl⟩

open ModelUnmarkedFamily.Sections

set_option maxHeartbeats 1600000 in
lemma noCollision (d : CurveData) (hl : ModelPaddedExistenceCore.one d.l) (hn : 4 ≤ d.n)
    (c : Fin d.m → L) (hi : AlgebraicIndependent KQ c)
    [IsGalois (IntermediateField.adjoin KQ (Set.range c)) L]
    (r s : L × L) (hr : good d r) (hs : good d s) (hne : r ≠ s)
    (he : image d c r = image d c s)
    (hfix : ∀ i, image d c r i ∈ IntermediateField.adjoin KQ (Set.range c)) : False := by
  have := planeCoord_isPrime d.hl_absq
  obtain ⟨a,b,_,v,_,_,h,_,_⟩ := planeModel_of_one hl
  obtain ⟨D,ha,hb,hd⟩ := makeModel d hn a b (v 0) (v 1) h
  obtain ⟨p,q,hpq,hp,hq,li⟩ := identify d r s hr hs hne c hi he
  have ep : D.proj c p = image d c r := by
    funext j
    simp only [Model.proj,image,hd,hp]
  have eq : D.proj c q = D.proj c p := by
    rw [ep,he]
    funext j
    simp only [Model.proj,image,hd,hq]
  obtain ⟨u,w,hu,hw⟩ := D.descent hi p q hpq eq (by rw [hd]; exact li)
    (by rw [ep]; exact hfix)
  rw [ha,hb] at hw
  obtain ⟨ψ⟩ := cubicMap a b u w hu hw
  apply hl.2.2
  refine ⟨ψ (v 0),ψ (v 1),?_,fun hh => transportTr ψ h.transcendental hh.1⟩
  rw [← aeval_map_int_eq']
  have hzero := congrArg ψ h.aeval_eq_zero
  rw [MvPolynomial.comp_aeval_apply,map_zero] at hzero
  have e : (fun i : Fin 2 => ψ (![v 0,v 1] i)) = ![ψ (v 0),ψ (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at hzero
  exact hzero

section
variable {F : Type} [Field F] [Algebra F L] [Algebra.IsAlgebraic F L]

omit [Algebra KQ L] in
lemma finiteOrbit (F : Type) [Field F] [Algebra F L] [Algebra.IsAlgebraic F L]
    (S : Set (L × L))
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ σ : L ≃ₐ[F] L, σ x.1 = y.1 ∧ σ x.2 = y.2) : S.Finite := by
  classical
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact e.symm ▸ Set.finite_empty
  let T (a : L) := ((minpoly F a).aroots L).toFinset
  have mem (a : L) (σ : L ≃ₐ[F] L) : σ a ∈ T a := by
    unfold T
    rw [Multiset.mem_toFinset,Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_⟩
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  refine ((T x.1).finite_toSet.prod (T x.2).finite_toSet).subset fun y hy => ?_
  obtain ⟨σ,e₁,e₂⟩ := h x hx y hy
  exact ⟨e₁ ▸ mem x.1 σ,e₂ ▸ mem x.2 σ⟩

lemma galoisAux [IsAlgClosed L] (E : IntermediateField KQ L)
    (h : Algebra.IsAlgebraic E L) : IsGalois E L := by
  have : IsAlgClosure E L := ⟨inferInstance,h⟩
  exact IsGalois.mk

lemma galoisOver [IsAlgClosed L] (E : IntermediateField KQ L)
    (h : ∀ x : F, algebraMap F L x ∈ E) : IsGalois E L := by
  let f := (algebraMap F L).codRestrict E h
  apply galoisAux
  let : Algebra F E := f.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) E

variable {m : ℕ} [CharZero F] [CharZero L] [Algebra (MvPolynomial (Fin m) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin m) ℚ) F]

omit [Algebra.IsAlgebraic F L] in
open MvPolynomial in
lemma coeffField (x : F) :
    algebraMap F L x ∈ IntermediateField.adjoin KQ (Set.range (CM013.coeff F L m)) := by
  let R := MvPolynomial (Fin m) ℚ
  let E := IntermediateField.adjoin KQ (Set.range (CM013.coeff F L m))
  have mem (p : R) : algebraMap F L (algebraMap R F p) ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have e : algebraMap F L (algebraMap R F (C a)) =
          algebraMap KQ L (algebraMap ℚ KQ a) :=
        DFunLike.congr_fun (RingHom.ext_rat
          (((algebraMap F L).comp (algebraMap R F)).comp C)
          ((algebraMap KQ L).comp (algebraMap ℚ KQ))) a
      rw [e]
      exact E.algebraMap_mem _
    | add p q hp hq => rw [map_add,map_add]; exact E.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,map_mul]
      exact E.mul_mem hp (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀]
  exact E.div_mem (mem a) (mem b)

end

set_option maxHeartbeats 1200000 in
lemma rationalPair (d : CurveData) (hl : ModelPaddedExistenceCore.one d.l)
    (hn : 4 ≤ d.n) (r s : d.L × d.L) (hr : good d r) (hs : good d s) (hne : r ≠ s)
    (u : d.F × d.F)
    (ha : (image d (CM013.coeff d.F d.L d.m) r false,
        image d (CM013.coeff d.F d.L d.m) r true) =
      (algebraMap d.F d.L u.1, algebraMap d.F d.L u.2))
    (hb : (image d (CM013.coeff d.F d.L d.m) s false,
        image d (CM013.coeff d.F d.L d.m) s true) =
      (algebraMap d.F d.L u.1, algebraMap d.F d.L u.2)) : False := by
  let : Algebra KQ d.L := (IsAlgClosed.lift : KQ →ₐ[ℚ] d.L).toRingHom.toAlgebra
  let c := CM013.coeff d.F d.L d.m
  have hi : AlgebraicIndependent KQ c := CM013.generic (F := d.F) (m := d.m)
  let E := IntermediateField.adjoin KQ (Set.range c)
  have mem (x : d.F) : algebraMap d.F d.L x ∈ E := coeffField (m := d.m) x
  have : IsGalois E d.L := galoisOver E mem
  apply noCollision d hl hn c hi r s hr hs hne
  · funext i
    cases i
    · exact congrArg Prod.fst (ha.trans hb.symm)
    · exact congrArg Prod.snd (ha.trans hb.symm)
  · intro i
    cases i
    · exact (show image d c r false = algebraMap d.F d.L u.1 from
        congrArg Prod.fst ha).symm ▸ mem u.1
    · exact (show image d c r true = algebraMap d.F d.L u.2 from
        congrArg Prod.snd ha).symm ▸ mem u.2

lemma up {F T : Type} [Field F] [Field T] [Algebra F T] (x y : F)
    (p : MvPolynomial (Fin 2) F) (h : MvPolynomial.aeval ![x,y] p = 0) :
    MvPolynomial.aeval ![algebraMap F T x,algebraMap F T y] p = 0 := by
  have he := congrArg (Algebra.ofId F T) h
  rw [MvPolynomial.comp_aeval_apply,map_zero] at he
  have e : (fun i : Fin 2 => (Algebra.ofId F T) (![x,y] i)) =
      ![algebraMap F T x,algebraMap F T y] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at he
  exact he

def projected (d : CurveData) (x : d.L × d.L) :=
  (image d (CM013.coeff d.F d.L d.m) x false,image d (CM013.coeff d.F d.L d.m) x true)

set_option maxHeartbeats 600000 in
lemma exclude (d : CurveData) (hl : ModelPaddedExistenceCore.one d.l) (hn : 4 ≤ d.n)
    (T : Finset (MvPolynomial (Fin 2) d.R))
    (hlift : ∀ z : d.L × d.L,
      (∀ f ∈ T, MvPolynomial.aeval ![z.1,z.2] (MvPolynomial.map (algebraMap d.R d.F) f) = 0) →
      ∃ x, good d x ∧ ∃ y, good d y ∧ x ≠ y ∧ projected d x = z ∧ projected d y = z) :
    ∀ u : d.F × d.F, ¬ (∀ f ∈ T,
      MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap d.R d.F) f) = 0) := by
  intro u hu
  let z := (algebraMap d.F d.L u.1,algebraMap d.F d.L u.2)
  obtain ⟨x,hx,y,hy,hne,hxz,hyz⟩ := hlift z (fun f hf => up (T := d.L) u.1 u.2 _ (hu f hf))
  exact rationalPair d hl hn x y hx hy hne u hxz hyz

end Unmarked

open Conjectures.CenterManuscripts
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Unmarked

/- The generic singularities form a single orbit if nonempty. A rational
   singularity would lift to a pair whose chord cuts out a third point
   over a purely transcendental field, contradicting nonrationality. -/
set_option maxHeartbeats 400000 in
theorem Conjectures.CenterManuscripts.ModelUnmarkedFamily : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → ∃ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∃ (g : MvPolynomial (Fin 2) R) (b : R), let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; b ≠ 0 ∧ W.Finite ∧ (∀ u : F × F, ¬ (∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0)) ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∃ w p q, one w ∧ (poly w).totalDegree = (poly l).totalDegree ∧ iso l w p q ∧ (∃ a : ℚ, a ≠ 0 ∧ MvPolynomial.map (MvPolynomial.eval x) g = MvPolynomial.C a * MvPolynomial.map (Int.castRingHom ℚ) (poly w)) ∧ ∀ u : ℚ × ℚ, bad w u → (∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0)) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso marked l hl hb hm
  have hn : 4 ≤ (poly l).totalDegree := by
    have h3 : 3 ≤ (poly l).totalDegree := PlaneOneDegree l hl
    by_contra h
    obtain ⟨u,hu⟩ := hb
    have hd : (poly l).totalDegree = 3 := by omega
    exact CubicSingularParametrization l hl hd u hu
  obtain ⟨D,r,hs⟩ := ModelUnmarkedFamily.Sections.model_section_products_main l hl
  let d : CurveData :=
    { l := l, D := D, r := r, hl_absq := hl.1, hV := hs.1, h1 := hs.2.1,
      hx := hs.2.2.1, hy := hs.2.2.2.1, hdim := hs.2.2.2.2 }
  obtain ⟨g,b,hg,hb',hopen⟩ := ModelProjectionEquation l hl hb hm D r hs
  let n := (poly l).totalDegree
  let F := FractionRing (MvPolynomial (Fin (n+n)) ℚ)
  let L := AlgebraicClosure F
  refine ⟨n+n,g,b,hb',?_,?_,hopen⟩
  · exact finiteOrbit (L := L) F _ (ModelGenericNodeOrbit l hl hb hm D r hs g hg)
  let R := MvPolynomial (Fin (n+n)) ℚ
  let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
  have lifts := ModelGenericSingularLifts l hl hb hm D r hs g hg
  refine exclude d hl hn T ?_
  intro z hz
  obtain ⟨a,ha,b',hb'',ne,ea,eb⟩ := lifts z hz
  let e := fun (t : AList) (v : L × L) => MvPolynomial.aeval ![v.1,v.2] (poly t)
  have ee (t : AList) (v : L × L) : CM013.atPoint (mpoly t) v = e t v := by
    unfold CM013.atPoint e
    congr 2 <;> exact Subsingleton.elim _ _
  have hp (v : L × L) : projected d v =
      (∑ i : Fin n, algebraMap F L (algebraMap R F (MvPolynomial.X (Fin.castAdd n i))) *
        (e (r i) v / e D v),
       ∑ i : Fin n, algebraMap F L (algebraMap R F (MvPolynomial.X (Fin.natAdd n i))) *
        (e (r i) v / e D v)) := by
    have sum (z : Fin n → L) :
        (∑ i, z i * (CM013.atPoint (mpoly (r i)) v / CM013.atPoint (mpoly D) v)) =
        ∑ i, z i * (e (r i) v / e D v) := by simp only [ee]
    exact Prod.ext (sum (fun i => algebraMap F L (algebraMap R F
      (MvPolynomial.X (Fin.castAdd n i))))) (sum (fun i => algebraMap F L
      (algebraMap R F (MvPolynomial.X (Fin.natAdd n i)))))
  refine ⟨a,?_,b',?_,ne,(hp a).trans ea,(hp b').trans eb⟩
  · exact ⟨(ee l a).trans ha.1, fun h => ha.2 ((ee D a).symm.trans h)⟩
  · exact ⟨(ee l b').trans hb''.1, fun h => hb''.2 ((ee D b').symm.trans h)⟩

