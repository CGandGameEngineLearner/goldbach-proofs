import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.FieldWholePlaneTest
import Conjectures.CenterManuscripts.FieldAnisotropicMerge
import Conjectures.CenterManuscripts.FieldPowerCanonical

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §6, 53bd725dcc, paper/sections/integral-values.tex.
Auxiliary result for IntegralSplitExceptions.

The conjugate-factor argument is inspired by @cokefishf's rational-case
HilbertConjugateSingularity (OurProof sub_73770ef3c6231f0c870212873267cc87,
CGandGameEngineLearner/goldbach-proofs at 00163429f099ba31ef6fad5f95f3a76049047d85).
Here the cofactor is uniquely normalized to value 1 at the point. We
descend both factors using InfiniteGalois and the range of MvPolynomial.map. -/

namespace SplitGeom
open MvPolynomial

variable {K L : Type} [Field K] [Field L]

private lemma through (z : Fin 2 → L) (P : MvPolynomial (Fin 2) L)
    (hp : P ≠ 0) (hv : eval z P = 0) :
    ∃ q, Prime q ∧ eval z q = 0 ∧ q ∣ P := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ x hx => exact ((hx.map (eval z)).ne_zero hv).elim
  | h₃ x q hx hq ih =>
    rw [map_mul,mul_eq_zero] at hv
    rcases hv with h | h
    · exact ⟨q,hq,h,dvd_mul_right _ _⟩
    · obtain ⟨t,ht,he,hd⟩ := ih hx h
      exact ⟨t,ht,he,dvd_mul_of_dvd_right hd q⟩

private lemma unique_pair (z : Fin 2 → L) (q r u w : MvPolynomial (Fin 2) L)
    (h : q*r = u*w) (hq : Prime q) (hu : Prime u)
    (hz : eval z q = 0) (hr : eval z r = 1) (hw : eval z w = 1) :
    u = q ∧ w = r := by
  have huq : q ∣ u := by
    apply (hq.dvd_or_dvd (show q ∣ u*w by rw [← h]; exact dvd_mul_right _ _)).resolve_right
    rintro ⟨t,ht⟩
    rw [ht,map_mul,hz,zero_mul] at hw
    exact zero_ne_one hw
  obtain ⟨t,ht⟩ := huq
  have unit := (hu.irreducible.isUnit_or_isUnit ht).resolve_left hq.not_isUnit
  obtain ⟨c,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp unit
  rw [ht,mul_assoc] at h
  have e := mul_left_cancel₀ hq.ne_zero h
  have hc : c = 1 := by
    rw [e,map_mul,eval_C,hw,mul_one] at hr
    exact hr
  rw [hc,map_one,mul_one] at ht
  rw [hc,map_one,one_mul] at e
  exact ⟨ht,e.symm⟩

private lemma descend [Algebra K L] [IsGalois K L] (f : MvPolynomial (Fin 2) L)
    (h : ∀ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom f = f) :
    ∃ g, MvPolynomial.map (algebraMap K L) g = f := by
  classical
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  change σ.toRingHom (f.coeff m) = _
  rw [← coeff_map,h]

private lemma descend_pair [Algebra K L] [IsGalois K L]
    (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) (v : Fin 2 → K)
    (q r : MvPolynomial (Fin 2) L)
    (h : MvPolynomial.map (algebraMap K L) p = q*r) (hq : Prime q)
    (hz : eval (algebraMap K L ∘ v) q = 0) (hr : eval (algebraMap K L ∘ v) r = 1) :
    Irreducible (MvPolynomial.map (algebraMap K L) p) := by
  have fixed (σ : L ≃ₐ[K] L) :
      MvPolynomial.map σ.toRingHom q = q ∧ MvPolynomial.map σ.toRingHom r = r := by
    have comm : σ.toRingHom.comp (algebraMap K L) = algebraMap K L :=
      RingHom.ext fun x => σ.commutes x
    have hfix : σ.toRingHom ∘ (algebraMap K L ∘ v) = algebraMap K L ∘ v :=
      funext fun j => σ.commutes (v j)
    have prime : Prime (MvPolynomial.map σ.toRingHom q) :=
      (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv).toMulEquiv).mpr hq
    refine unique_pair _ _ _ _ _ ?_ hq prime hz hr ?_
    · rw [← map_mul,← h,map_map,comm]
    · rw [← hfix,← map_eval,hr,map_one]
  obtain ⟨u,hu⟩ := descend (K := K) q fun σ => (fixed σ).1
  obtain ⟨w,hw⟩ := descend (K := K) r fun σ => (fixed σ).2
  have fac : p = u*w := by
    apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    rw [map_mul,hu,hw,h]
  rcases hp.isUnit_or_isUnit fac with su | sw
  · exact (hq.not_isUnit (hu ▸ su.map (MvPolynomial.map (algebraMap K L)))).elim
  · have unit : IsUnit r := hw ▸ sw.map (MvPolynomial.map (algebraMap K L))
    rw [h]
    exact (associated_mul_unit_right q r unit).irreducible hq.irreducible

theorem singular {K : Type} [Field K] [NumberField K]
    (p : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hn : ¬ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (v : Fin 2 → K) (hv : MvPolynomial.eval v p = 0) (i : Fin 2) :
    MvPolynomial.eval v (MvPolynomial.pderiv i p) = 0 := by
  let F := AlgebraicClosure K
  let e := algebraMap K F
  let z := e ∘ v
  let P := MvPolynomial.map e p
  have hP : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective e e.injective)).mpr hp.ne_zero
  have ev : eval z P = 0 := (map_eval e v p).symm.trans (by rw [hv,map_zero])
  obtain ⟨q,hq,hz,r,fac⟩ := through z P hP ev
  by_cases hr : eval z r = 0
  · apply e.injective
    rw [map_zero, map_eval, ← pderiv_map]
    change eval z (pderiv i P) = 0
    rw [fac,pderiv_mul,map_add,map_mul,map_mul,hr,hz,mul_zero,zero_mul,add_zero]
  · have : IsGalois K F := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
    let c := eval z r
    have hc : c ≠ 0 := hr
    have unit : IsUnit (C c : MvPolynomial (Fin 2) F) :=
      (isUnit_iff_ne_zero.mpr hc).map C
    apply (hn (descend_pair p hp v (C c * q) (C c⁻¹ * r) ?_
      ((associated_unit_mul_right q (C c) unit).prime hq) ?_ ?_)).elim
    · change P = _
      rw [fac,mul_mul_mul_comm (C c) q,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    · change eval z _ = 0
      rw [map_mul,hz,mul_zero]
    · change eval z _ = 1
      rw [map_mul,eval_C]
      exact inv_mul_cancel₀ hc

end SplitGeom

/- Dimension argument adapted from our FieldSmoothReduction. We use
Module.finite_iff_krullDimLE_zero (Junyan Xu and Andrew Yang, Mathlib,
RingTheory/Jacobson/Artinian.lean) to produce integer eliminants. -/
namespace SplitDim
open MvPolynomial
open scoped ENat

variable {K : Type} [Field K] [CharZero K]

-- Choose a monomial of positive degree in some variable. Its derivative is
-- nonzero and has strictly smaller degree in that variable.
private theorem select_partial (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    ∃ i : Fin 2, ¬ p ∣ pderiv i p := by
  classical
  have hex : ∃ m ∈ p.support, ∃ i, m i ≠ 0 := by
    by_contra! h
    have hc : p = C (p.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst m
        simp
      · rw [coeff_C_of_ne_zero hm]
        by_contra hne
        exact hm (Finsupp.ext fun i => h m (mem_support_iff.mpr hne) i)
    have hn : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      exact hp.ne_zero hc
    exact hp.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, hc⟩)
  obtain ⟨m, hm, i, hi⟩ := hex
  have hd : pderiv i p ≠ 0 := by
    let n := m - Finsupp.single i 1
    have hne : (pderiv i p).coeff n ≠ 0 := by
      rw [coeff_pderiv, show n + Finsupp.single i 1 = m from
        Finsupp.sub_add_single_one_cancel hi]
      exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (n i))
    intro he
    simp [he] at hne
  have deg : (pderiv i p).degreeOf i < p.degreeOf i := by
    apply (degreeOf_lt_iff ((Nat.pos_of_ne_zero hi).trans_le
      (le_degreeOf_of_mem_support i hm))).mpr
    intro n hn
    have hmn : n + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff, coeff_pderiv] at hn
      exact mem_support_iff.mpr (left_ne_zero_of_mul hn)
    simpa using le_degreeOf_of_mem_support i hmn
  refine ⟨i, ?_⟩
  rintro ⟨q, hq⟩
  have hn : q ≠ 0 := by
    intro h
    exact hd (by rw [hq, h, mul_zero])
  rw [hq, degreeOf_mul_eq hp.ne_zero hn] at deg
  exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) deg

-- In the affine plane a prime strictly above (p) is already maximal.
omit [CharZero K] in
private theorem minimal_at (p d : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hd : ¬ p ∣ d) (M : Ideal (MvPolynomial (Fin 2) K)) [M.IsPrime]
    (hle : Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K)) ≤ M) :
    M ∈ (Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K))).minimalPrimes := by
  refine ⟨⟨inferInstance, hle⟩, ?_⟩
  intro Q hQ hQM
  have : Q.IsPrime := hQ.1
  let P := Ideal.span ({p} : Set (MvPolynomial (Fin 2) K))
  have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have bP : ⊥ < P := bot_lt_iff_ne_bot.mpr (by simpa [P] using hp.ne_zero)
  have pq : P < Q := by
    refine lt_of_le_not_ge (Q.span_singleton_le_iff_mem.mpr
      (hQ.2 (Ideal.subset_span (by simp)))) ?_
    intro h
    exact hd (Ideal.mem_span_singleton.mp (h (hQ.2 (Ideal.subset_span (by simp)))))
  by_contra h
  have qm := lt_of_le_not_ge hQM h
  have one : 1 ≤ P.height := by
    exact (le_add_self).trans (Ideal.height_add_one_le_of_lt_of_isPrime bP)
  have two : 2 ≤ Q.height :=
    (show (2 : ℕ∞) ≤ P.height + 1 by rw [show (2 : ℕ∞) = 1 + 1 by norm_num]; exact add_le_add one le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pq)
  have three : 3 ≤ M.height :=
    (show (3 : ℕ∞) ≤ Q.height + 1 by rw [show (3 : ℕ∞) = 2 + 1 by norm_num]; exact add_le_add two le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime qm)
  have ub : (M.height : WithBot ℕ∞) ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using M.height_le_ringKrullDim_of_isPrime
  have bad : (3 : WithBot ℕ∞) ≤ 2 :=
    (show (3 : WithBot ℕ∞) ≤ M.height by
      rw [show (3 : WithBot ℕ∞) = ↑(3 : ℕ∞) by rfl]
      exact WithBot.coe_le_coe.mpr three).trans ub
  norm_num at bad


omit [CharZero K] in
private theorem mod_finite (p d : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hd : ¬ p ∣ d) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span {p,d}) := by
  let I := Ideal.span ({p,d} : Set (MvPolynomial (Fin 2) K))
  let π := Ideal.Quotient.mk I
  apply (Module.finite_iff_krullDimLE_zero K _).mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro Q hQ
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  have hqp : (Ideal.comap π Q).IsPrime := Ideal.comap_isPrime _ _
  have hmp : (Ideal.comap π M).IsPrime := Ideal.comap_isPrime _ _
  have aboveI (J : Ideal (_ ⧸ I)) : I ≤ Ideal.comap π J := by
    intro x hx
    exact Ideal.mem_comap.mpr (by rw [show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact zero_mem J)
  have aux := minimal_at p d hp hd (Ideal.comap π M) (aboveI M)
  have he := aux.2 (show (Ideal.comap π Q).IsPrime ∧ I ≤ Ideal.comap π Q from ⟨hqp,aboveI Q⟩) (Ideal.comap_mono hle)
  have ht : M ≤ Q := by
    have t := Ideal.map_mono (f := π) he
    rwa [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective] at t
  rwa [le_antisymm hle ht]

omit [CharZero K] in
theorem eliminants [NumberField K] (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    ∃ i : Fin 2, ∀ j : Fin 2, ∃ g : Polynomial ℤ, g ≠ 0 ∧
      ∃ a b : MvPolynomial (Fin 2) K, a*p + b*pderiv i p =
        Polynomial.aeval (X j : MvPolynomial (Fin 2) K) g := by
  obtain ⟨i, hi⟩ := select_partial p hp
  refine ⟨i, fun j => ?_⟩
  let I := Ideal.span ({p,pderiv i p} : Set (MvPolynomial (Fin 2) K))
  let π := Ideal.Quotient.mkₐ ℤ I
  have : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) :=
    mod_finite p _ hp hi
  have hak : IsAlgebraic K (π (X j)) := Algebra.IsAlgebraic.isAlgebraic _
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨g,hg,he⟩ := (hak.restrictScalars ℚ).restrictScalars ℤ
  refine ⟨g,hg,Ideal.mem_span_pair.mp ?_⟩
  rw [Polynomial.aeval_algHom_apply] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
end SplitDim

/- Derivatives and the identity test are adapted from our FieldSmoothReduction
(submission da2a708d5450e9b78e4ccb49f9aad453c7e7932c). FieldSystemVerification
provides FieldSysCommon.pol_coeff. FieldWholePlaneTest handles polynomial
identity over the infinite field. We use product and scaling operations from
FieldAnisotropicMerge and minimization from FieldPowerCanonical. All are from
CGandGameEngineLearner/goldbach-proofs, lean/Conjectures/CenterManuscripts. -/
namespace SplitCert
open MvPolynomial
open FieldAnisotropicMergeAux (times scale scaleA)

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)

noncomputable def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 :
    ℚ × ℕ → Polynomial ℚ)).sum

noncomputable def val {K : Type} [Field K] [NumberField K] (a : K) (v : A) : K :=
  Polynomial.aeval a (pol v)

noncomputable def H {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

def dx (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)

def dy (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)

section Programs
open Primrec

private theorem copiesP : Primrec₂ (fun t : A × ℕ × ℕ => fun n : ℕ => List.replicate n t) := by
  have h := Primrec.nat_rec (g := fun t : A × ℕ × ℕ => fun u : ℕ × P => t :: u.2)
    (const []) (list_cons.comp fst (snd.comp snd)).to₂
  refine h.of_eq ?_
  intro t n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (List.cons t) ih

theorem dxC : Computable dx := by
  have term : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)) :=
    copiesP.comp (fst.pair ((nat_sub.comp (fst.comp snd) (const 1)).pair (snd.comp snd)))
      (fst.comp snd)
  exact (list_flatMap Primrec.id (term.comp snd).to₂).to_comp

theorem dyC : Computable dy := by
  have term : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)) :=
    copiesP.comp (fst.pair ((fst.comp snd).pair (nat_sub.comp (snd.comp snd) (const 1))))
      (snd.comp snd)
  exact (list_flatMap Primrec.id (term.comp snd).to₂).to_comp

end Programs
variable {K : Type} [Field K] [NumberField K] (a : K)

theorem eval_H (p : P) (x : Fin 2 → K) :
    eval x (H a p) = FieldAnisotropicMergeAux.evalP a p (x 0) (x 1) := by
  simp [H, FieldAnisotropicMergeAux.evalP, map_list_sum, Function.comp_def, val, pol,
    FieldAnisotropicMergeAux.val, FieldAnisotropicMergeAux.pol]

theorem H_times (p q : P) : H a (times p q) = H a p * H a q := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_H, eval_H, eval_H, FieldAnisotropicMergeAux.eval_times]

theorem H_append (p q : P) : H a (p ++ q) = H a p + H a q := by
  simp [H]

theorem H_scale (p : P) : H a (scale (-1) p) = -H a p := by
  apply MvPolynomial.funext
  intro x
  rw [map_neg, eval_H, eval_H, FieldAnisotropicMergeAux.eval_scale, map_neg, map_one, neg_one_mul]

private theorem H_cons (t : A × ℕ × ℕ) (p : P) :
    H a (t :: p) = C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + H a p := by
  simp [H]

private theorem H_copies (n : ℕ) (t : A × ℕ × ℕ) :
    H a (List.replicate n t) =
      (n : MvPolynomial (Fin 2) K) * (C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2) := by
  simp [H, List.sum_replicate, nsmul_eq_mul]

theorem H_dx (p : P) : H a (dx p) = pderiv 0 (H a p) := by
  induction p with
  | nil => simp [dx,H]
  | cons t p ih =>
    change H a (List.replicate t.2.1 (t.1,t.2.1-1,t.2.2) ++ dx p) = _
    rw [H_append, H_copies, ih, H_cons, map_add, pderiv_mul, pderiv_mul, pderiv_pow,
      pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring

theorem H_dy (p : P) : H a (dy p) = pderiv 1 (H a p) := by
  induction p with
  | nil => simp [dy,H]
  | cons t p ih =>
    change H a (List.replicate t.2.2 (t.1,t.2.1,t.2.2-1) ++ dy p) = _
    rw [H_append, H_copies, ih, H_cons, map_add, pderiv_mul, pderiv_mul, pderiv_pow,
      pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring

end SplitCert
namespace SplitCert
open MvPolynomial
noncomputable section

variable {K : Type} [Field K] [NumberField K]
theorem Hval (a : K) (p : P) (u : K × K) :
    aeval ![u.1,u.2] (H a p) =
    (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum := by
  simp [H,map_list_sum,List.map_map,Function.comp_def]

theorem identTest :
    ∃ z : A × P → Bool, Computable z ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤ →
      ∀ p, z (l,p) = true ↔ H a p = 0 := by
  classical
  obtain ⟨f,cf,sf⟩ := Conjectures.CenterManuscripts.FieldWholePlaneTest
  refine ⟨fun t => f (t.1,[t.2]),cf.comp (Computable.fst.pair
    (Computable.list_cons.comp Computable.snd (Computable.const []))),?_⟩
  intro K _ _ a l hl p
  refine Iff.trans (sf K a l hl [p]) ?_
  simp only [Set.eq_univ_iff_forall,Set.mem_ofPred_eq,List.mem_singleton,forall_eq]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hx : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]
    exact (Hval a p (x 0,x 1)).trans (h (x 0,x 1))
  · intro he u
    exact (Hval a p u).symm.trans (by rw [he,map_zero])


theorem valCover (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  let l := List.ofFn fun i : Fin (p.natDegree+1) => p.coeff i
  have eq : pol l = p := by
    ext i
    change (FieldSysCommon.pol l).coeff i = _
    rw [FieldSysCommon.pol_coeff]
    by_cases hi : i < p.natDegree+1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [l,hi])]
      simp only [Option.getD_some, l, List.getElem_ofFn]
    · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)
      simp [List.getD, l, hi, hz]
  exact ⟨l, by rw [val,eq]⟩
theorem ontoH (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (H a) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,hv⟩ := valCover a ha x
    change val a v = x at hv
    exact ⟨[(v,0,0)],by simp [H,hv]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v,by simp [H]⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    fin_cases i
    · change ∃ v, H a v = H a u * X 0
      refine ⟨u.map (fun t => (t.1,t.2.1+1,t.2.2)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
    · change ∃ v, H a v = H a u * X 1
      refine ⟨u.map (fun t => (t.1,t.2.1,t.2.2+1)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
end
end SplitCert

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §6 (53bd725dcc), IntegralSplitExceptions.
   We use the integer polynomial coding, coefficient estimates and primitive
   recursive operations of the verified goldbach.tech module
   Conjectures.CenterManuscripts.FieldBoundedRootTable, namespace RootC
   (SHA-256 f9680ae347752197cd8ac4d7cda873180e6a1adaba831d7121cc49bab32cd87b).
   The same Horner construction embeds a certificate into either coordinate. -/

namespace SplitBound
open MvPolynomial

abbrev D := List ℤ
abbrev P := List (List ℚ × ℕ × ℕ)

noncomputable def poly (l : D) : Polynomial ℤ := RootC.iz l

theorem onto : Function.Surjective poly := by
  intro f
  obtain ⟨l,h,_,_⟩ := RootC.all_iz f
  exact ⟨l,h⟩

def bound (l : D) : ℕ := l.length + (l.map Int.natAbs).sum

theorem boundC : Computable bound :=
  (Primrec.nat_add.comp Primrec.list_length RootC.sizeP).to_comp

theorem nzC : Computable RootC.nz := RootC.nzP.to_comp

theorem bound_spec (l : D) :
    (poly l).natDegree ≤ bound l ∧ ∀ j, ((poly l).coeff j).natAbs ≤ bound l := by
  refine ⟨RootC.support_iz l (by unfold bound; omega), RootC.small_iz ?_⟩
  intro z hz
  have hs : z.natAbs ≤ (l.map Int.natAbs).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hb : z.natAbs ≤ bound l := hs.trans (Nat.le_add_left _ _)
  simpa using (Int.ofNat_le.mpr hb)

private def shift (i j : ℕ) (p : P) : P :=
  p.map fun t => (t.1, t.2.1 + i, t.2.2 + j)

private def encodeAt (i j : ℕ) (l : D) : P :=
  l.foldr (fun (z : ℤ) (p : P) => ([(z : ℚ)],0,0) :: shift i j p) []

def ux : D → P := encodeAt 1 0
def uy : D → P := encodeAt 0 1

section
open Primrec

private theorem shiftP (i j : ℕ) : Primrec (shift i j) :=
  list_map Primrec.id ((fst.comp snd).pair
    ((nat_add.comp (fst.comp (snd.comp snd)) (const i)).pair
      (nat_add.comp (snd.comp (snd.comp snd)) (const j)))).to₂

private theorem encodeAtP (i j : ℕ) : Primrec (encodeAt i j) := by
  have h : Primrec (fun z : ℤ => ([(z : ℚ)], (0 : ℕ), (0 : ℕ))) :=
    (list_cons.comp RootC.intRatP (const [])).pair (const (0,0))
  have step : Primrec₂ (fun _ : D => fun t : ℤ × P =>
      ([(t.1 : ℚ)],0,0) :: shift i j t.2) :=
    (list_cons.comp (h.comp (fst.comp snd)) ((shiftP i j).comp (snd.comp snd))).to₂
  exact list_foldr (@Primrec.id D _) (const ([] : P)) step

theorem uxC : Computable ux := (encodeAtP 1 0).to_comp
theorem uyC : Computable uy := (encodeAtP 0 1).to_comp

end

noncomputable def pol (v : List ℚ) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 :
    ℚ × ℕ → Polynomial ℚ)).sum

noncomputable def val {K : Type} [Field K] [NumberField K] (a : K) (v : List ℚ) : K :=
  Polynomial.aeval a (pol v)

noncomputable def H {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

variable {K : Type} [Field K] [NumberField K] (a : K)

private theorem H_shift (i j : ℕ) (p : P) :
    H a (shift i j p) = H a p * (X 0 ^ i * X 1 ^ j) := by
  induction p with
  | nil => simp [H,shift]
  | cons t p ih =>
    change H a ((t.1,t.2.1+i,t.2.2+j) :: shift i j p) = _
    simp only [H,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih, pow_add, pow_add]
    ring

private theorem H_encodeAt (i j : ℕ) (l : D) :
    H a (encodeAt i j l) =
      Polynomial.aeval ((X 0 ^ i * X 1 ^ j) : MvPolynomial (Fin 2) K) (poly l) := by
  induction l with
  | nil => simp [encodeAt,H,poly,RootC.iz]
  | cons z l ih =>
    change H a (([(z : ℚ)],0,0) :: shift i j (encodeAt i j l)) = _
    have hc (v : List ℚ) (p : P) : H a ((v,0,0)::p) = C (val a v) + H a p := by
      simp [H]
    rw [hc, H_shift, ih]
    simp [poly,RootC.iz,val,pol,List.zipIdx]

theorem Hux (l : D) :
    H a (ux l) = Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (poly l) := by
  simpa [ux] using H_encodeAt a 1 0 l

theorem Huy (l : D) :
    H a (uy l) = Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) (poly l) := by
  simpa [uy] using H_encodeAt a 0 1 l

end SplitBound

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §6 (53bd725dcc), paper/sections/integral-values.tex.
This last step for IntegralSplitExceptions adapts the candidate square
from our IntegralPositiveEnumeration proof. The equation test is total.

Verified sources at CGandGameEngineLearner/goldbach-proofs
00163429f099ba31ef6fad5f95f3a76049047d85:
* FieldBoundedRootTable by @h1tz1yang, sub_dc824920f3f654199dd692b78fc8a453,
  for the table of possible coordinates.
* FieldSystemVerification by @wuumark, sub_d6827759bd965a1de235ddab346b3a9d,
  for FieldSysCommon's polynomial evaluation, zero test and computable fold. -/

namespace SplitFinish

open FieldSysCommon Computable
noncomputable section

abbrev Inp := A × P
abbrev Point := A × A

def zeroAt (t : Inp) (u : Point) := evalZero t.1 t.2 u.1 u.2

def screen (t : Inp) (v : List A) := (v ×ˢ v).filter (zeroAt t)

private lemma squareP : Primrec (fun l : List A => l ×ˢ l) := by
  open Primrec in
    exact list_flatMap Primrec.id
      (list_map Primrec.fst ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

private lemma screenC : Computable₂ screen := by
  have test : Computable₂ zeroAt :=
    (isZeroAC.comp (fst.comp fst) (evalPolyAC.comp snd (snd.comp fst))).to₂
  have cb : Computable₂ (fun t : Inp × List A => fun p : Point × List Point =>
      cond (zeroAt t.1 p.1) (p.1 :: p.2) p.2) :=
    (Computable.cond (test.comp (fst.comp fst) (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  apply (foldC (squareP.to_comp.comp snd) (const []) cb).of_eq
  rintro ⟨t,v⟩
  change (v ×ˢ v).foldr (fun x r => cond (zeroAt t x) (x :: r) r) [] =
    (v ×ˢ v).filter (zeroAt t)
  induction v ×ˢ v with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldr_cons,ih,List.filter_cons]
    cases zeroAt t x <;> simp

def enum (b : Inp →. ℕ) (r : A × ℕ →. List A) (t : Inp) : Part (List Point) :=
  ((b t).bind fun n => r (t.1,n)).map (screen t)

private lemma enumC {b : Inp →. ℕ} {r : A × ℕ →. List A}
    (cb : Partrec b) (cr : Partrec r) : Partrec (enum b r) := by
  have ht : Partrec (fun t : Inp => (b t).bind fun n => r (t.1,n)) :=
    cb.bind (cr.comp ((fst.comp fst).pair snd)).to₂
  exact ht.map screenC

theorem finish : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p));
    let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) =>
      ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧
        (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0;
    (∃ B : A × P →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p →
        ∃ n ∈ B (l,p), ∀ u ∈ Z a p, roots u.1 n ∧ roots u.2 n) →
    (∃ f : A × P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p → ∃ w ∈ f (l,p), (↑(w.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) = Z a p)) := by
  classical
  intro A P pol valid val Z H Abs roots bound
  obtain ⟨b,cb,hb⟩ := bound
  obtain ⟨r,cr,hr⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  refine ⟨enum b r,enumC cb cr,?_⟩
  intro K _ _ a l hl p hp ha
  obtain ⟨n,hn,box⟩ := hb K a l hl p hp ha
  obtain ⟨v,hv,_,table⟩ := hr K a l hl n
  have member : v ∈ (b (l,p)).bind (fun m => r (l,m)) := Part.mem_bind hn hv
  refine ⟨screen (l,p) v,Part.mem_map _ member,?_⟩
  have test (t : Point) : zeroAt (l,p) t = true ↔ (val a t.1,val a t.2) ∈ Z a p :=
    FieldSysCommon.evalZero_iff a hl.1 p t.1 t.2
  ext u
  rw [Finset.mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (test t).mp (List.mem_filter.mp ht).2
  · intro hu
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp ((table u.1).mpr (box u hu).1)
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp ((table u.2).mpr (box u hu).2)
    have e : (val a x,val a y) = u := Prod.ext ex ey
    exact ⟨(x,y),List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hx,hy⟩,
      (test (x,y)).mpr (e.symm ▸ hu)⟩, e⟩

end
end SplitFinish

namespace SplitCert
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open Computable MvPolynomial
open SplitBound (ux uy uxC uyC bound boundC poly)
noncomputable section

abbrev W := (List ℤ × List ℤ) × List P
def atP (s : W) (i : ℕ) := s.2.getD i []
def relation (q p u v w : P) : P :=
  ((times u p ++ times v (dx p)) ++ times w (dy p)) ++ scale (-1) q
def checkElim (z : A × P → Bool) (x : A × P) (s : W) :=
  RootC.nz s.1.1 && (RootC.nz s.1.2 &&
  (z (x.1,relation (ux s.1.1) x.2 (atP s 0) (atP s 1) (atP s 2)) &&
   z (x.1,relation (uy s.1.2) x.2 (atP s 3) (atP s 4) (atP s 5))))

private theorem relationC {D : Type} [Primcodable D] {q p u v w : D → P}
    (cq : Computable q) (cp : Computable p) (cu : Computable u)
    (cv : Computable v) (cw : Computable w) :
    Computable (fun d => relation (q d) (p d) (u d) (v d) (w d)) :=
  list_append.comp (list_append.comp (list_append.comp (timesC.comp cu cp)
    (timesC.comp cv (dxC.comp cp))) (timesC.comp cw (dyC.comp cp)))
    (scaleC.comp (const (-1)) cq)

theorem checkC {z : A × P → Bool} (cz : Computable z) : Computable₂ (checkElim z) := by
  let D := (A × P) × W
  have cl : Computable (fun t : D => t.1.1) := fst.comp fst
  have cp : Computable (fun t : D => t.1.2) := snd.comp fst
  have cx : Computable (fun t : D => t.2.1.1) := fst.comp (fst.comp snd)
  have cy : Computable (fun t : D => t.2.1.2) := snd.comp (fst.comp snd)
  have c (i : ℕ) : Computable (fun t : D => atP t.2 i) :=
    (Primrec.list_getD ([] : P)).to_comp.comp (snd.comp snd) (const i)
  have aa := Primrec.and.to_comp
  have rx := relationC (uxC.comp cx) cp (c 0) (c 1) (c 2)
  have ry := relationC (uyC.comp cy) cp (c 3) (c 4) (c 5)
  exact (aa.comp (RootC.nzP.to_comp.comp cx) (aa.comp (RootC.nzP.to_comp.comp cy)
    (aa.comp (cz.comp (cl.pair rx)) (cz.comp (cl.pair ry))))).to₂

def budget (s : W) := bound s.1.1 + bound s.1.2
theorem budgetC : Computable budget :=
  Primrec.nat_add.to_comp.comp (boundC.comp (fst.comp fst)) (boundC.comp (snd.comp fst))

variable {K : Type} [Field K] [NumberField K] (a : K)
private theorem relation_zero (q p u v w : P) :
    H a (relation q p u v w) = 0 ↔
    H a u * H a p + H a v * pderiv 0 (H a p) + H a w * pderiv 1 (H a p) = H a q := by
  rw [relation,H_append,H_append,H_append,H_times,H_times,H_times,H_scale,
    H_dx,H_dy,← sub_eq_add_neg,sub_eq_zero]

private theorem combine_deriv (p : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (j : Fin 2) :
    ∃ l : List ℤ, poly l ≠ 0 ∧ ∃ u v w : MvPolynomial (Fin 2) K,
      u*p + v*pderiv 0 p + w*pderiv 1 p =
        Polynomial.aeval (X j : MvPolynomial (Fin 2) K) (poly l) := by
  obtain ⟨i,hi⟩ := SplitDim.eliminants p hp
  obtain ⟨g,hg,u,v,eq⟩ := hi j
  obtain ⟨l,rfl⟩ := SplitBound.onto g
  refine ⟨l,hg,?_⟩
  fin_cases i
  · exact ⟨u,v,0,by simpa using eq⟩
  · exact ⟨u,0,v,by simpa using eq⟩

theorem exists_check (z : A × P → Bool) (l : A)
    (test : ∀ p, z (l,p) = true ↔ H a p = 0)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (p : P) (hp : Irreducible (H a p)) :
    ∃ s, checkElim z (l,p) s = true := by
  obtain ⟨x,hx,u,v,w,h⟩ := combine_deriv _ hp 0
  obtain ⟨y,hy,b,c,d,k⟩ := combine_deriv _ hp 1
  obtain ⟨U,rfl⟩ := ontoH a ha u
  obtain ⟨V,rfl⟩ := ontoH a ha v
  obtain ⟨W',rfl⟩ := ontoH a ha w
  obtain ⟨B,rfl⟩ := ontoH a ha b
  obtain ⟨C',rfl⟩ := ontoH a ha c
  obtain ⟨D,rfl⟩ := ontoH a ha d
  refine ⟨((x,y),[U,V,W',B,C',D]), ?_⟩
  simp only [checkElim,Bool.and_eq_true,RootC.nz_iff,test,relation_zero]
  exact ⟨hx,hy,h.trans (SplitBound.Hux a x).symm,k.trans (SplitBound.Huy a y).symm⟩

theorem root_of_relation (p : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hn : ¬ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (x : Fin 2 → K) (hx : eval x p = 0) (i : Fin 2)
    (l : List ℤ) (u v w : MvPolynomial (Fin 2) K)
    (h : u*p + v*pderiv 0 p + w*pderiv 1 p =
        Polynomial.aeval (X i : MvPolynomial (Fin 2) K) (poly l)) :
    Polynomial.aeval (x i) (poly l) = 0 := by
  let ev := (aeval x : MvPolynomial (Fin 2) K →ₐ[K] K).restrictScalars ℤ
  have he : ev (X i) = x i := by simp [ev]
  have hs (j : Fin 2) : ev (pderiv j p) = 0 := by
    simpa [ev,aeval_eq_eval] using SplitGeom.singular p hp hn x hx j
  have hz : ev p = 0 := by simpa [ev,aeval_eq_eval] using hx
  rw [← he,Polynomial.aeval_algHom_apply,← h,map_add,map_add,map_mul,map_mul,map_mul,
    hz,hs,hs]
  simp

end
end SplitCert

open SplitCert Computable
set_option maxHeartbeats 500000 in

theorem Conjectures.CenterManuscripts.IntegralSplitExceptions : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); ∃ f : A × P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p → ∃ w ∈ f (l,p), (↑(w.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) = Z a p) := by
  classical
  apply SplitFinish.finish
  obtain ⟨z,cz,tz⟩ := identTest
  obtain ⟨seek,cs,ss⟩ := FieldPowerCanonicalAux.search (checkC cz)
  refine ⟨fun t => (seek t).map budget,cs.map (budgetC.comp snd).to₂,?_⟩
  intro K _ _ a l hl p hp hn
  have test := tz K a l hl
  obtain ⟨s,hm,hs⟩ := ss (l,p) (exists_check a z l test hl.2 p hp)
  refine ⟨budget s,Part.mem_map budget hm,?_⟩
  simp only [checkElim,Bool.and_eq_true,RootC.nz_iff,test,relation_zero] at hs
  intro u hu
  have hz : MvPolynomial.eval ![u.1,u.2] (H a p) = 0 := by
    rw [← MvPolynomial.aeval_eq_eval,Hval a p u]
    exact hu
  have r := root_of_relation (H a p) hp hn ![u.1,u.2] hz
  obtain ⟨bx,cx⟩ := SplitBound.bound_spec s.1.1
  obtain ⟨by',cy⟩ := SplitBound.bound_spec s.1.2
  have le₁ : SplitBound.bound s.1.1 ≤ budget s := Nat.le_add_right _ _
  have le₂ : SplitBound.bound s.1.2 ≤ budget s := Nat.le_add_left _ _
  constructor
  · exact ⟨SplitBound.poly s.1.1,hs.1,bx.trans le₁,fun j => (cx j).trans le₁,
      r 0 s.1.1 _ _ _ (hs.2.2.1.trans (SplitBound.Hux a _))⟩
  · exact ⟨SplitBound.poly s.1.2,hs.2.1,by'.trans le₂,fun j => (cy j).trans le₂,
      r 1 s.1.2 _ _ _ (hs.2.2.2.trans (SplitBound.Huy a _))⟩
