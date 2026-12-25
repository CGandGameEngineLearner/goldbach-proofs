import Mathlib
import Conjectures.CenterManuscripts.HighMaskIrreducible

/-
  Geometric and algebraic transfer engine for FieldPositiveFibreDeletion.
  Imports only Mathlib and HighMaskIrreducible (no FieldSmoothReduction /
  FieldSystemWitness, avoiding FieldSysCommon diamond clash with
  FieldZeroDimensionalList).
  Exports:
  - ParPred, HiPred
  - hiPred_imp_not_parPred
  - certificate_with_B
  - sound_full
-/

namespace Conjectures.CenterManuscripts.FieldPositiveFibreDeletionAux

open MvPolynomial
open scoped ENat

section Preds

abbrev ParPred {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) : Prop :=
  let L := AlgebraicClosure K
  let f := MvPolynomial.map (algebraMap K L) p
  ∃ x y : RatFunc L, MvPolynomial.aeval ![x, y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y)

abbrev HiPred {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) : Prop :=
  let L := AlgebraicClosure K
  let f := MvPolynomial.map (algebraMap K L) p
  ∀ E : WeierstrassCurve L, ∀ [E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x, y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y

private def ParF {L : Type} [Field L] (f : MvPolynomial (Fin 2) L) : Prop :=
  ∃ x y : RatFunc L, MvPolynomial.aeval ![x, y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y)

private def HiF {L : Type} [Field L] (f : MvPolynomial (Fin 2) L) : Prop :=
  ∀ E : WeierstrassCurve L, ∀ [E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x, y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y

private theorem hiF_imp_not_parF {L : Type} [Field L] [CharZero L]
    (f : MvPolynomial (Fin 2) L) (hHi : HiF f) : ¬ ParF f := by
  rintro ⟨x, y, hxy, hna⟩
  let E : WeierstrassCurve L := ⟨0, 0, 0, 0, 1⟩
  have : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  let emb : Polynomial L →ₐ[L] E.toAffine.FunctionField :=
    (IsScalarTower.toAlgHom L E.toAffine.CoordinateRing E.toAffine.FunctionField).comp
      (IsScalarTower.toAlgHom L (Polynomial L) E.toAffine.CoordinateRing)
  have hinj : Function.Injective emb :=
    (IsFractionRing.injective E.toAffine.CoordinateRing E.toAffine.FunctionField).comp
      (FaithfulSMul.algebraMap_injective (Polynomial L) E.toAffine.CoordinateRing)
  let φ : RatFunc L →ₐ[L] E.toAffine.FunctionField := IsFractionRing.liftAlgHom hinj
  have hφxy : aeval ![φ x, φ y] f = 0 := by
    have hcomp : aeval ![φ x, φ y] f = φ (aeval ![x, y] f) := by
      rw [MvPolynomial.comp_aeval_apply]
      have heq : (![φ x, φ y] : Fin 2 → E.toAffine.FunctionField) = fun i => φ (![x, y] i) := by
        funext i; fin_cases i <;> rfl
      rw [heq]
    rw [hcomp, hxy, map_zero]
  obtain ⟨hx, hy⟩ := hHi E (φ x) (φ y) hφxy
  have pull {z : RatFunc L} (hz : IsAlgebraic L (φ z)) : IsAlgebraic L z := by
    obtain ⟨g, hgnz, hgz⟩ := hz
    refine ⟨g, hgnz, ?_⟩
    rw [Polynomial.aeval_algHom_apply] at hgz
    exact φ.injective (hgz.trans (map_zero φ).symm)
  exact hna ⟨pull hx, pull hy⟩

theorem hiPred_imp_not_parPred {K : Type} [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) K) (hHi : HiPred p) : ¬ ParPred p :=
  hiF_imp_not_parF (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) hHi

private lemma ratFunc_X_not_isAlgebraic {L : Type} [Field L] :
    ¬ IsAlgebraic L (RatFunc.X : RatFunc L) := by
  rintro ⟨g, hgnz, hg⟩
  have h1 : Polynomial.aeval (RatFunc.X : RatFunc L) =
      IsScalarTower.toAlgHom L (Polynomial L) (RatFunc L) := by
    apply Polynomial.algHom_ext
    simp [RatFunc.algebraMap_X]
  have h1g : Polynomial.aeval (RatFunc.X : RatFunc L) g =
      algebraMap (Polynomial L) (RatFunc L) g := DFunLike.congr_fun h1 g
  rw [h1g] at hg
  exact hgnz ((IsFractionRing.injective (Polynomial L) (RatFunc L)) (hg.trans (map_zero _).symm))

private noncomputable def line {K : Type} [Field K] (x : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C x, Polynomial.X]

private lemma line_sub {K : Type} [Field K] (x : K) (P : MvPolynomial (Fin 2) K) :
    (X 0 - C x) ∣ P - Polynomial.aeval (X 1) (line x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line]
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    have hX : (X 0 - C x : MvPolynomial (Fin 2) K) ∣
        X i - Polynomial.aeval (X 1) (line x (X i)) := by
      fin_cases i <;> simp [line]
    rw [map_mul, map_mul]
    rw [show P * X i - Polynomial.aeval (X 1) (line x P) *
        Polynomial.aeval (X 1) (line x (X i)) =
        (P - Polynomial.aeval (X 1) (line x P)) * X i +
        Polynomial.aeval (X 1) (line x P) *
          (X i - Polynomial.aeval (X 1) (line x (X i))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hX _)

private theorem line_ne_zero_of_not_parF {L : Type} [Field L]
    (P : MvPolynomial (Fin 2) L) (hnp : ¬ ParF P) (x : L) : line x P ≠ 0 := by
  intro hz
  have hd := line_sub x P
  rw [hz, map_zero, sub_zero] at hd
  obtain ⟨Q, hQ⟩ := hd
  apply hnp
  refine ⟨algebraMap L (RatFunc L) x, RatFunc.X, ?_, fun h => ratFunc_X_not_isAlgebraic h.2⟩
  rw [hQ, map_mul, map_sub, aeval_X, aeval_C]
  simp

end Preds

section Certificate

private theorem select_partial {K : Type} [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    ∃ i : Fin 2, ¬ p ∣ pderiv i p := by
  classical
  have hex : ∃ m ∈ p.support, ∃ i, m i ≠ 0 := by
    by_contra! h
    have hc : p = C (p.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst m; simp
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

private theorem minimal_at {K : Type} [Field K] (p d : MvPolynomial (Fin 2) K)
    (hp : Irreducible p) (hd : ¬ p ∣ d) (M : Ideal (MvPolynomial (Fin 2) K)) [M.IsPrime]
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
  have one : 1 ≤ P.height :=
    le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime bP)
  have two : 2 ≤ Q.height :=
    (show (2 : ℕ∞) ≤ P.height + 1 by
      rw [show (2 : ℕ∞) = 1 + 1 by norm_num]; exact add_le_add one le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pq)
  have three : 3 ≤ M.height :=
    (show (3 : ℕ∞) ≤ Q.height + 1 by
      rw [show (3 : ℕ∞) = 2 + 1 by norm_num]; exact add_le_add two le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime qm)
  have ub : (M.height : WithBot ℕ∞) ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using M.height_le_ringKrullDim_of_isPrime
  have bad : (3 : WithBot ℕ∞) ≤ 2 :=
    (show (3 : WithBot ℕ∞) ≤ M.height by
      rw [show (3 : WithBot ℕ∞) = ↑(3 : ℕ∞) by rfl]
      exact WithBot.coe_le_coe.mpr three).trans ub
  norm_num at bad

private theorem singular_finite {K : Type} [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    {x : Fin 2 → K | aeval x p = 0 ∧ ∀ i, aeval x (pderiv i p) = 0}.Finite := by
  obtain ⟨i, hi⟩ := select_partial p hp
  let I := Ideal.span ({p, pderiv i p} : Set (MvPolynomial (Fin 2) K))
  refine Set.Finite.of_injOn (f := fun x => vanishingIdeal K {x}) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I)
  · intro x hx
    apply minimal_at p (pderiv i p) hp hi
    rw [Ideal.span_le]
    intro r hr
    apply (mem_vanishingIdeal_singleton_iff x r).mpr
    rcases Set.mem_insert_iff.mp hr with h | h
    · exact h.symm ▸ hx.1
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hx.2 i
  · intro x _ y _ he
    change vanishingIdeal K {x} = vanishingIdeal K {y} at he
    funext j
    have h : X j - C (x j) ∈ vanishingIdeal K {x} := by
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [he, mem_vanishingIdeal_singleton_iff] at h
    simpa [sub_eq_zero, eq_comm] using h

private theorem safe_of_not_parF {L : Type} [Field L] [CharZero L]
    (P : MvPolynomial (Fin 2) L) (hnp : ¬ ParF P) (s : Set L) (hs : s.Finite) :
    ∃ c : ℤ, ∀ x ∈ s, aeval ![x, (c : L)] P ≠ 0 := by
  have hf : (⋃ x ∈ s, (line x P).rootSet L).Finite :=
    hs.biUnion fun x _ => (line x P).rootSet_finite L
  have hb : ((fun c : ℤ => (c : L)) ⁻¹' (⋃ x ∈ s, (line x P).rootSet L)).Finite :=
    hf.preimage Int.cast_injective.injOn
  obtain ⟨c, hc⟩ := hb.exists_notMem
  refine ⟨c, fun x hx hxy => hc ?_⟩
  refine Set.mem_iUnion₂.mpr
    ⟨x, hx, Polynomial.mem_rootSet.mpr ⟨line_ne_zero_of_not_parF P hnp x, ?_⟩⟩
  change Polynomial.aeval (c : L) (aeval ![Polynomial.C x, Polynomial.X] P) = 0
  have e : (fun i => Polynomial.aeval (c : L) (![Polynomial.C x, Polynomial.X] i)) =
      ![x, (c : L)] := by
    funext i; fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, e]
  exact hxy

private lemma power_in {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin 2) K))
    (g : MvPolynomial (Fin 2) K)
    (hg : ∀ z ∈ zeroLocus (AlgebraicClosure K) I, aeval z g = 0) :
    ∃ n : ℕ, g ^ n ∈ I := by
  apply Ideal.mem_radical_iff.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  exact mem_vanishingIdeal_iff.mpr hg

theorem certificate_with_B {K : Type} [Field K] [NumberField K]
    (p : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hpos : HiPred p ∨ ¬ ParPred p)
    (S : Finset K) :
    ∃ (h : Polynomial K) (c : K) (u v w b d : MvPolynomial (Fin 2) K),
      h ≠ 0 ∧
      (∀ s ∈ S, Polynomial.eval s h = 0) ∧
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h =
        u * p + v * pderiv 0 p + w * pderiv 1 p ∧
      (1 : MvPolynomial (Fin 2) K) =
        b * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h + d * aeval ![X 0, C c] p := by
  classical
  let L := AlgebraicClosure K
  let P := MvPolynomial.map (algebraMap K L) p
  have hnp : ¬ ParF P := hpos.elim (hiF_imp_not_parF P) id
  let Sing := {z : Fin 2 → L | aeval z P = 0 ∧ ∀ i, aeval z (pderiv i P) = 0}
  have lift (z : Fin 2 → L) (q : MvPolynomial (Fin 2) K) :
      aeval z (MvPolynomial.map (algebraMap K L) q) = aeval z q :=
    eval_map (algebraMap K L) z q
  have mem (z : Fin 2 → L) (hz : aeval z p = 0)
      (hd : ∀ i, aeval z (pderiv i p) = 0) : z ∈ Sing := by
    refine ⟨(lift z p).trans hz, fun i => ?_⟩
    unfold P
    rw [pderiv_map, lift, hd]
  have hs : Sing.Finite := singular_finite P hp
  have alg (x : L) : ∃ q : Polynomial K, q ≠ 0 ∧ Polynomial.aeval x q = 0 :=
    Algebra.IsAlgebraic.isAlgebraic x
  choose q hq eq using alg
  let fS : Polynomial K := ∏ z ∈ hs.toFinset, q (z 0)
  have hfS : fS ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hq _
  let fB : Polynomial K := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
  have hfB : fB ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => Polynomial.X_sub_C_ne_zero s
  let f : Polynomial K := fS * fB
  have hf : f ≠ 0 := mul_ne_zero hfS hfB
  obtain ⟨cInt, hcInt⟩ := safe_of_not_parF P hnp (f.rootSet L) (f.rootSet_finite L)
  let c : K := (cInt : K)
  let g : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f
  have eg (z : Fin 2 → L) : aeval z g = Polynomial.aeval (z 0) f := by
    unfold g
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  let I := Ideal.span ({p, pderiv 0 p, pderiv 1 p} : Set (MvPolynomial (Fin 2) K))
  have van (z : Fin 2 → L) (hz : z ∈ zeroLocus L I) : aeval z g = 0 := by
    rw [eg]
    have hzm : z ∈ Sing := mem z (hz p (Ideal.subset_span (by simp))) fun i =>
      hz (pderiv i p) (Ideal.subset_span (by fin_cases i <;> simp))
    change Polynomial.aeval (z 0) (fS * fB) = 0
    rw [map_mul, show Polynomial.aeval (z 0) fS = 0 from by
      unfold fS
      rw [map_prod]
      exact Finset.prod_eq_zero (hs.mem_toFinset.mpr hzm) (eq _), zero_mul]
  obtain ⟨n, hn⟩ := power_in I g van
  have hn1 : g ^ (n + 1) ∈ I := by
    rw [pow_succ]
    exact I.mul_mem_right g hn
  obtain ⟨u, t, ht, heq⟩ := Ideal.mem_span_insert.mp hn1
  obtain ⟨v, w, hvw⟩ := Ideal.mem_span_pair.mp ht
  let r : MvPolynomial (Fin 2) K := aeval ![X 0, C c] p
  let J := Ideal.span ({g ^ (n + 1), r} : Set (MvPolynomial (Fin 2) K))
  have empty (z : Fin 2 → L) (hz : z ∈ zeroLocus L J) :
      aeval z (1 : MvPolynomial (Fin 2) K) = 0 := by
    have e := hz (g ^ (n + 1)) (Ideal.subset_span (by simp))
    rw [map_pow, eg] at e
    have e' := hz r (Ideal.subset_span (by simp))
    have sub : (fun i => aeval z (![X 0, C c] i : MvPolynomial (Fin 2) K)) =
        ![z 0, algebraMap K L c] := by
      funext i; fin_cases i <;> simp
    unfold r at e'
    rw [MvPolynomial.comp_aeval_apply, sub] at e'
    have hroot : z 0 ∈ f.rootSet L :=
      Polynomial.mem_rootSet.mpr ⟨hf, eq_zero_of_pow_eq_zero e⟩
    have hc' : aeval ![z 0, (cInt : L)] P = 0 := by
      rw [lift]
      simpa [c] using e'
    exact (hcInt (z 0) hroot hc').elim
  obtain ⟨m, hm⟩ := power_in J 1 empty
  rw [one_pow] at hm
  obtain ⟨b, d, hbd⟩ := Ideal.mem_span_pair.mp hm
  refine ⟨f ^ (n + 1), c, u, v, w, b, d, pow_ne_zero (n + 1) hf, ?_, ?_, ?_⟩
  · intro s hsS
    rw [Polynomial.eval_pow]
    have hfs : Polynomial.eval s f = 0 := by
      change Polynomial.eval s (fS * fB) = 0
      rw [Polynomial.eval_mul]
      have hfBs : Polynomial.eval s fB = 0 := by
        change Polynomial.evalRingHom s (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) = 0
        rw [map_prod]
        exact Finset.prod_eq_zero hsS (by simp)
      rw [hfBs, mul_zero]
    rw [hfs, zero_pow (Nat.succ_ne_zero n)]
  · rw [map_pow]
    exact heq.trans (by rw [← hvw, add_assoc])
  · rw [map_pow]
    exact hbd.symm

end Certificate

section SoundTransfer

private lemma aeval_Hx {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (h : Polynomial K) (x y : R) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h) = Polynomial.aeval x h := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

private lemma Hx_fixed {K : Type} [Field K] (h : Polynomial K) :
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h =
      aeval ![X 0, (0 : MvPolynomial (Fin 2) K)]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h) := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

private lemma chain_pderiv {K : Type} [Field K] (g : Fin 2 → MvPolynomial (Fin 2) K)
    (i : Fin 2) (p : MvPolynomial (Fin 2) K) :
    pderiv i (bind₁ g p) =
      bind₁ g (pderiv 0 p) * pderiv i (g 0) +
      bind₁ g (pderiv 1 p) * pderiv i (g 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp, pderiv_X] <;> ring

private lemma fixed_eval_gen {K : Type} [Field K] {H : MvPolynomial (Fin 2) K}
    (fixed : H = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] H)
    {R : Type*} [CommRing R] [Algebra K R] (x y : R) :
    aeval ![x, y] H = aeval ![x, (0 : R)] H := by
  calc
    _ = aeval ![x, y] (aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] H) :=
        congrArg (aeval ![x, y]) fixed
    _ = _ := by
      rw [MvPolynomial.comp_aeval_apply]
      have ha : (fun i => aeval ![x, y] (![X 0, (0 : MvPolynomial (Fin 2) K)] i)) =
          ![x, (0 : R)] := by
        funext i; fin_cases i <;> simp
      rw [ha]

private lemma shear_eval_alg {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (H : MvPolynomial (Fin 2) K) (c : K) (x y : R) (p : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (aeval ![X 0, C c + H * X 1] p) =
      aeval ![x, algebraMap K R c + aeval ![x, y] H * y] p := by
  rw [MvPolynomial.comp_aeval_apply]
  have e : (fun i => aeval ![x, y] (![X 0, C c + H * X 1] i : MvPolynomial (Fin 2) K)) =
      ![x, algebraMap K R c + aeval ![x, y] H * y] := by
    funext i; fin_cases i <;> simp
  rw [e]

private lemma safeAt_alg {K : Type} [Field K] {R : Type*} [CommRing R] [Nontrivial R] [Algebra K R]
    {p H b d : MvPolynomial (Fin 2) K} {c : K}
    (avoid : (1 : MvPolynomial (Fin 2) K) = b * H + d * aeval ![X 0, C c] p)
    (x : R) (hx : aeval ![x, (0 : R)] H = 0) :
    aeval ![x, algebraMap K R c] p ≠ 0 := by
  intro e
  have hc : (fun i => aeval ![x, (0 : R)] (![X 0, C c] i : MvPolynomial (Fin 2) K)) =
      ![x, algebraMap K R c] := by
    funext i; fin_cases i <;> simp
  have u := congrArg (aeval ![x, (0 : R)]) avoid
  rw [map_one, map_add, map_mul, map_mul, MvPolynomial.comp_aeval_apply, hc, hx,
    e, mul_zero, mul_zero, zero_add] at u
  exact one_ne_zero u

private lemma prime_shear {K : Type} [Field K] [NumberField K]
    {p H b d : MvPolynomial (Fin 2) K} {c : K}
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : H ≠ 0) (fixed : H = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] H)
    (avoid : (1 : MvPolynomial (Fin 2) K) = b * H + d * aeval ![X 0, C c] p) :
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (aeval ![X 0, C c + H * X 1] p)) := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have cast (r : MvPolynomial (Fin 2) K) (x y : L) :
      aeval ![x, y] (MvPolynomial.map j r) = aeval ![x, y] r := by
    rw [aeval_eq_eval, eval_map, aeval_def]
  have nz : MvPolynomial.map j H ≠ 0 := by
    intro eq
    exact hn (map_injective j j.injective (eq.trans (map_zero _).symm))
  change Irreducible (MvPolynomial.map j (bind₁ ![X 0, C c + H * X 1] p))
  have g : (fun i => MvPolynomial.map j (![X 0, C c + H * X 1] i)) =
      ![X 0, C (j c) + MvPolynomial.map j H * X 1] := by
    funext i; fin_cases i <;> simp
  rw [map_bind₁, g]
  refine MaskPrime.preserve (j c) (fun x : L => aeval ![x, (0 : L)] H)
    (fun x y => (cast H x y).trans (fixed_eval_gen fixed x y)) nz hp ?_
  intro x hx
  rw [cast]
  exact safeAt_alg avoid x hx

private lemma smooth_over_field {K L : Type} [Field K] [Field L] [Algebra K L]
    {p H u v w b d : MvPolynomial (Fin 2) K} {c : K}
    (fixed : H = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] H)
    (sing : H = u * p + v * pderiv 0 p + w * pderiv 1 p)
    (avoid : (1 : MvPolynomial (Fin 2) K) = b * H + d * aeval ![X 0, C c] p)
    (z : Fin 2 → L)
    (hz : aeval z (aeval ![X 0, C c + H * X 1] p) = 0) :
    ∃ i : Fin 2, aeval z (pderiv i (aeval ![X 0, C c + H * X 1] p)) ≠ 0 := by
  let j := algebraMap K L
  have hz' : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  rw [hz'] at hz ⊢
  let x := z 0
  let y := z 1
  let hx : L := aeval ![x, (0 : L)] H
  let t : L := j c + hx * y
  have hpt : aeval ![x, t] p = 0 := by
    rw [shear_eval_alg, fixed_eval_gen fixed x y] at hz
    exact hz
  have hne : hx ≠ 0 := by
    intro h0
    have hpc : aeval ![x, j c] p = 0 := by
      have ht0 : t = j c := by simp [t, h0]
      rw [← ht0]
      exact hpt
    exact safeAt_alg avoid x h0 hpc
  have dh : pderiv 1 H = 0 := by
    calc
      pderiv 1 H = pderiv 1 (bind₁ ![X 0, (0 : MvPolynomial (Fin 2) K)] H) :=
        congrArg (pderiv 1) fixed
      _ = 0 := by rw [chain_pderiv]; simp [pderiv_X]
  let g : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, C c + H * X 1]
  have ev_g (r : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ g r) = aeval ![x, t] r :=
    (shear_eval_alg H c x y r).trans (by rw [fixed_eval_gen fixed x y])
  by_contra bad
  have vanish (i : Fin 2) : aeval ![x, y] (pderiv i (bind₁ g p)) = 0 := by
    by_contra hi
    exact bad ⟨i, hi⟩
  have vy := vanish 1
  rw [chain_pderiv, map_add, map_mul, map_mul, ev_g, ev_g] at vy
  have py : aeval ![x, t] (pderiv 1 p) = 0 := by
    apply (mul_eq_zero.mp
      (_ : aeval ![x, t] (pderiv 1 p) * hx = 0)).resolve_right hne
    simpa [g, pderiv_mul, pderiv_X, dh, fixed_eval_gen fixed x y, hx] using vy
  have vx := vanish 0
  rw [chain_pderiv, map_add, map_mul, map_mul, ev_g, ev_g, py, zero_mul, add_zero] at vx
  have px : aeval ![x, t] (pderiv 0 p) = 0 := by simpa [g] using vx
  have hmask := congrArg (aeval ![x, t]) sing
  rw [fixed_eval_gen fixed x t, map_add, map_add, map_mul, map_mul, map_mul, px, py, hpt,
    mul_zero, mul_zero, mul_zero, zero_add, zero_add] at hmask
  exact hne hmask

private lemma isAlgebraic_inv_of_ne_zero {L F : Type} [Field L] [Field F] [Algebra L F]
    {a : F} (ha : a ≠ 0) (halg : IsAlgebraic L a) : IsAlgebraic L a⁻¹ := by
  obtain ⟨g, hgnz, hg⟩ := halg
  let d := g.natDegree
  let r : Polynomial L := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (g.coeff i)
  refine ⟨r, ?_, ?_⟩
  · intro hr0
    have hcoeff0 : r.coeff 0 = 0 := by rw [hr0, Polynomial.coeff_zero]
    have hsum : r.coeff 0 = g.coeff d := by
      change (Polynomial.lcoeff L 0) r = g.coeff d
      dsimp only [r]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        rw [Polynomial.coeff_monomial]
        have hlt : i < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
        simp [show d - i ≠ 0 by omega]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    rw [hsum] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hgnz hcoeff0
  · have hev : Polynomial.aeval a⁻¹ r = a⁻¹ ^ d * Polynomial.aeval a g := by
      dsimp only [r]
      rw [map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.aeval_monomial]
      have hpow : a⁻¹ ^ (d - i) = a⁻¹ ^ d * a ^ i := by
        calc
          a⁻¹ ^ (d - i) = a⁻¹ ^ (d - i) * (a⁻¹ ^ i * a ^ i) := by
            rw [← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]
          _ = (a⁻¹ ^ (d - i) * a⁻¹ ^ i) * a ^ i := by ring
          _ = a⁻¹ ^ (d - i + i) * a ^ i := by rw [← pow_add]
          _ = a⁻¹ ^ d * a ^ i := by rw [Nat.sub_add_cancel hle]
      rw [hpow, Algebra.smul_def]
      ring
    rw [hev, hg, mul_zero]

private lemma transfer_isAlgebraic {K : Type} [Field K] [NumberField K]
    {F : Type} [Field F] [Algebra (AlgebraicClosure K) F]
    {p H b d : MvPolynomial (Fin 2) K} {c : K}
    (fixed : H = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] H)
    (avoid : (1 : MvPolynomial (Fin 2) K) = b * H + d * aeval ![X 0, C c] p)
    (hpF : ∀ x y : F, aeval ![x, y] (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) = 0 →
      IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y)
    (x y : F)
    (hq : aeval ![x, y]
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (aeval ![X 0, C c + H * X 1] p)) = 0) :
    IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  let : Algebra K F := ((algebraMap L F).comp j).toAlgebra
  have : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hlift (r : MvPolynomial (Fin 2) K) (u v : F) :
      aeval ![u, v] (MvPolynomial.map j r) = aeval ![u, v] r := by
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom]
    rfl
  let hxF : F := aeval ![x, (0 : F)] H
  let cF : F := algebraMap K F c
  let y' : F := cF + hxF * y
  have hy'0 : aeval ![x, y'] (MvPolynomial.map j p) = 0 := by
    rw [hlift] at hq ⊢
    rw [shear_eval_alg, fixed_eval_gen fixed x y] at hq
    exact hq
  obtain ⟨hxAlg, hy'Alg⟩ := hpF x y' hy'0
  have hne : hxF ≠ 0 := by
    intro h0
    have hpc : aeval ![x, cF] p = 0 := by
      have h1 : y' = cF := by simp [y', h0]
      rw [hlift, h1] at hy'0
      exact hy'0
    exact safeAt_alg avoid x h0 hpc
  have hhAlg : IsAlgebraic L hxF := by
    have heq : hxF = aeval ![x, (0 : F)] (MvPolynomial.map j H) := (hlift H x 0).symm
    rw [heq]
    induction (MvPolynomial.map j H) using MvPolynomial.induction_on with
    | C r =>
      simpa using isAlgebraic_algebraMap (R := L) (A := F) r
    | add r s hr hs =>
      rw [map_add]
      exact hr.add hs
    | mul_X r i hr =>
      rw [map_mul]
      fin_cases i
      · simpa using hr.mul hxAlg
      · simp [isAlgebraic_zero]
  have hcAlg : IsAlgebraic L cF := by
    change IsAlgebraic L (algebraMap L F (j c))
    exact isAlgebraic_algebraMap (j c)
  have hyEq : y = (y' - cF) / hxF := by
    dsimp [y']
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
  refine ⟨hxAlg, ?_⟩
  rw [hyEq, div_eq_mul_inv]
  exact (hy'Alg.sub hcAlg).mul (isAlgebraic_inv_of_ne_zero hne hhAlg)

private lemma not_dvd_X0_sub_C_of_not_parF {L : Type} [Field L]
    {P : MvPolynomial (Fin 2) L} (hP : Irreducible P) (hnp : ¬ ParF P) (r : L) :
    ¬ P ∣ (X 0 - C r : MvPolynomial (Fin 2) L) := by
  rintro ⟨S, hS⟩
  have hSunit : IsUnit S := by
    have hirr : Irreducible (X 0 - C r : MvPolynomial (Fin 2) L) := by
      refine ⟨?_, ?_⟩
      · intro hu
        have h1 := (hu.map (aeval ![r, r])).ne_zero
        simp at h1
      · intro a b hab
        have htd : (X 0 - C r : MvPolynomial (Fin 2) L).totalDegree = 1 := by
          have h1 : (X 0 - C r : MvPolynomial (Fin 2) L).totalDegree ≤ 1 := by
            calc
              (X 0 - C r : MvPolynomial (Fin 2) L).totalDegree ≤
                  max (X 0 : MvPolynomial (Fin 2) L).totalDegree (C r).totalDegree :=
                totalDegree_sub _ _
              _ ≤ 1 := by simp
          have h2 : 1 ≤ (X 0 - C r : MvPolynomial (Fin 2) L).totalDegree := by
            have hmem : Finsupp.single (0 : Fin 2) 1 ∈
                (X 0 - C r : MvPolynomial (Fin 2) L).support := by
              rw [mem_support_iff, coeff_sub, coeff_X, coeff_C]
              have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 :=
                (Finsupp.single_ne_zero.mpr one_ne_zero).symm
              simp [hne]
            have hle := le_totalDegree hmem
            simpa using hle
          omega
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hab
          have := congrArg (aeval ![r + 1, 0]) hab
          simp at this
        have hb0 : b ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hab
          have := congrArg (aeval ![r + 1, 0]) hab
          simp at this
        have hsum : a.totalDegree + b.totalDegree = 1 := by
          rw [← htd, hab]
          exact (totalDegree_mul_of_isDomain ha0 hb0).symm
        rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with ha | hb
        · left
          rw [totalDegree_eq_zero_iff_eq_C.mp ha] at ha0 ⊢
          exact (isUnit_iff_ne_zero.mpr (by simpa using ha0)).map C
        · right
          rw [totalDegree_eq_zero_iff_eq_C.mp hb] at hb0 ⊢
          exact (isUnit_iff_ne_zero.mpr (by simpa using hb0)).map C
    exact (hirr.isUnit_or_isUnit hS).resolve_left hP.not_isUnit
  have hlin : line r P = 0 := by
    have h0 := congrArg (line r) hS
    have hlr : line r (X 0 - C r) = 0 := by simp [line]
    rw [hlr, map_mul] at h0
    have hSu : line r S ≠ 0 := (hSunit.map (line r)).ne_zero
    exact (mul_eq_zero.mp h0.symm).resolve_right hSu
  exact line_ne_zero_of_not_parF P hnp r hlin

private lemma not_dvd_uni_of_not_parF {L : Type} [Field L] [IsAlgClosed L]
    {P : MvPolynomial (Fin 2) L} (hP : Irreducible P) (hnp : ¬ ParF P) :
    ∀ n : ℕ, ∀ f : Polynomial L, f.natDegree ≤ n → f ≠ 0 →
      ¬ P ∣ Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) f
  | 0, f, hdeg, hf, hdvd => by
    have h0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : f.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hC; exact hf hC
    rw [hC, Polynomial.aeval_C] at hdvd
    exact hP.not_isUnit (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hc0).map C))
  | n + 1, f, hdeg, hf, hdvd => by
    by_cases h0 : f.natDegree = 0
    · exact not_dvd_uni_of_not_parF hP hnp 0 f (Nat.le_of_eq h0) hf hdvd
    · have hfdeg : f.degree ≠ 0 := by
        intro hd0
        exact h0 (Polynomial.natDegree_eq_of_degree_eq_some hd0)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hfdeg
      obtain ⟨f', hf'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hf'nz : f' ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hf'; exact hf hf'
      have hf'deg : f'.natDegree ≤ n := by
        have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hf'nz
        rw [← hf', Polynomial.natDegree_X_sub_C] at hm
        omega
      rw [hf', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hdvd
      rcases hP.prime.dvd_or_dvd hdvd with h1 | h2
      · exact not_dvd_X0_sub_C_of_not_parF hP hnp r h1
      · exact not_dvd_uni_of_not_parF hP hnp n f' hf'deg hf'nz h2

private theorem krullDim_fibre_le_zero {K : Type} [Field K] [NumberField K]
    {p : MvPolynomial (Fin 2) K} {h : Polynomial K}
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hnp : ¬ ParF (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : h ≠ 0) :
    let L := AlgebraicClosure K
    let Hx : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h
    let J := Ideal.span ({MvPolynomial.map (algebraMap K L) p,
      MvPolynomial.map (algebraMap K L) Hx} : Set (MvPolynomial (Fin 2) L))
    ringKrullDim (MvPolynomial (Fin 2) L ⧸ J) ≤ 0 := by
  intro L Hx J
  let j := algebraMap K L
  let P := MvPolynomial.map j p
  let Hm := MvPolynomial.map j Hx
  have hHm_eq : Hm = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (h.map j) := by
    unfold Hm Hx
    change MvPolynomial.map j (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 0) h) = _
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    · ext x
      simp [j]
    · simp
  have hf_nz : h.map j ≠ 0 := by
    intro h0
    exact hn (Polynomial.map_injective j j.injective (h0.trans (Polynomial.map_zero j).symm))
  rw [ringKrullDim]
  refine iSup_le fun s => ?_
  by_contra hlen
  have hpos : 0 < s.length := by
    by_contra h0
    have hle : (s.length : WithBot ℕ∞) ≤ 0 := by
      have : s.length = 0 := Nat.eq_zero_of_not_pos h0
      simp [this]
    exact hlen hle
  let π := Ideal.Quotient.mk J
  let Q0 : Ideal (MvPolynomial (Fin 2) L) := (s ⟨0, Nat.lt_succ_of_lt hpos⟩).asIdeal.comap π
  let Q1 : Ideal (MvPolynomial (Fin 2) L) := (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal.comap π
  have : Q0.IsPrime := Ideal.comap_isPrime π _
  have : Q1.IsPrime := Ideal.comap_isPrime π _
  have hlt_q : (s ⟨0, Nat.lt_succ_of_lt hpos⟩).asIdeal <
      (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal :=
    s.strictMono (show (⟨0, Nat.lt_succ_of_lt hpos⟩ : Fin (s.length + 1)) <
      ⟨1, Nat.succ_lt_succ hpos⟩ from Nat.zero_lt_one)
  have hlt : Q0 < Q1 := by
    refine lt_of_le_of_ne (Ideal.comap_mono hlt_q.le) ?_
    intro heq
    have : (s ⟨0, Nat.lt_succ_of_lt hpos⟩).asIdeal =
        (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal := by
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact SetLike.ext_iff.mp heq x
    exact hlt_q.ne this
  have hJ0 : J ≤ Q0 := by
    intro x hx
    change π x ∈ (s ⟨0, Nat.lt_succ_of_lt hpos⟩).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Submodule.zero_mem _
  have hndvd : ¬ P ∣ Hm := by
    rw [hHm_eq]
    exact not_dvd_uni_of_not_parF hp hnp (h.map j).natDegree (h.map j) le_rfl hf_nz
  let IP : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {P}
  have : IP.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have bP : ⊥ < IP := bot_lt_iff_ne_bot.mpr (by simpa [IP] using hp.ne_zero)
  have hPQ0 : IP < Q0 := by
    refine lt_of_le_not_ge (Q0.span_singleton_le_iff_mem.mpr
      (hJ0 (Ideal.subset_span (by simp [P, j])))) ?_
    intro hle
    exact hndvd (Ideal.mem_span_singleton.mp (hle (hJ0 (Ideal.subset_span (by simp [Hm, j])))))
  have one : 1 ≤ IP.height :=
    le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime bP)
  have two : 2 ≤ Q0.height :=
    (show (2 : ℕ∞) ≤ IP.height + 1 by
      rw [show (2 : ℕ∞) = 1 + 1 by norm_num]; exact add_le_add one le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hPQ0)
  have three : 3 ≤ Q1.height :=
    (show (3 : ℕ∞) ≤ Q0.height + 1 by
      rw [show (3 : ℕ∞) = 2 + 1 by norm_num]; exact add_le_add two le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have ub : (Q1.height : WithBot ℕ∞) ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using Q1.height_le_ringKrullDim_of_isPrime
  have bad : (3 : WithBot ℕ∞) ≤ 2 :=
    (show (3 : WithBot ℕ∞) ≤ Q1.height by
      rw [show (3 : WithBot ℕ∞) = ↑(3 : ℕ∞) by rfl]
      exact WithBot.coe_le_coe.mpr three).trans ub
  norm_num at bad

theorem sound_full {K : Type} [Field K] [NumberField K]
    (p : MvPolynomial (Fin 2) K) (h : Polynomial K) (c : K)
    (u v w b d : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hpos : HiPred p ∨ ¬ ParPred p)
    (hn : h ≠ 0)
    (hsing : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h =
      u * p + v * pderiv 0 p + w * pderiv 1 p)
    (havoid : (1 : MvPolynomial (Fin 2) K) =
      b * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h + d * aeval ![X 0, C c] p) :
    let Hx : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h
    let q : MvPolynomial (Fin 2) K := aeval ![X 0, C c + Hx * X 1] p
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) q) ∧
    ¬ ParPred q ∧
    (∀ x y : K, aeval ![x, y] q = 0 → ∃ i : Fin 2, aeval ![x, y] (pderiv i q) ≠ 0) ∧
    (∀ z : Fin 2 → AlgebraicClosure K, aeval z q = 0 → ∃ i : Fin 2, aeval z (pderiv i q) ≠ 0) ∧
    (HiPred p → HiPred q) ∧
    Set.BijOn (fun z : K × K => (z.1, c + Polynomial.eval z.1 h * z.2))
      {z : K × K | aeval ![z.1, z.2] q = 0}
      {z : K × K | aeval ![z.1, z.2] p = 0 ∧ Polynomial.eval z.1 h ≠ 0} ∧
    (∀ x y : K, aeval ![x, y] q = aeval ![x, c + Polynomial.eval x h * y] p) ∧
    ringKrullDim (MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸
      Ideal.span ({MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p,
        MvPolynomial.map (algebraMap K (AlgebraicClosure K)) Hx} :
          Set (MvPolynomial (Fin 2) (AlgebraicClosure K)))) ≤ 0 := by
  intro Hx q
  have hHx_ne : Hx ≠ 0 := by
    intro e
    have hid : (aeval ![Polynomial.X, (0 : Polynomial K)]).comp
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)) = AlgHom.id K (Polynomial K) := by
      apply Polynomial.algHom_ext
      simp
    have h0 : h = 0 := by
      calc
        h = (AlgHom.id K (Polynomial K)) h := rfl
        _ = aeval ![Polynomial.X, (0 : Polynomial K)] Hx := (DFunLike.congr_fun hid h).symm
        _ = 0 := by rw [e, map_zero]
    exact hn h0
  have hfix : Hx = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] Hx := Hx_fixed h
  have hnp : ¬ ParF (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) :=
    hpos.elim (hiF_imp_not_parF _) id
  have heval : ∀ x y : K, aeval ![x, y] q = aeval ![x, c + Polynomial.eval x h * y] p := fun x y => by
    dsimp only [q, Hx]
    rw [shear_eval_alg, aeval_Hx]
    rfl
  have hnzK : ∀ z : K × K, aeval ![z.1, z.2] q = 0 → Polynomial.eval z.1 h ≠ 0 := by
    intro z hz h0
    rw [heval, h0, zero_mul, add_zero] at hz
    have h0' : aeval ![z.1, (0 : K)] Hx = 0 := by
      dsimp only [Hx]
      rw [aeval_Hx]
      exact h0
    exact safeAt_alg havoid z.1 h0' (by simpa using hz)
  refine ⟨prime_shear hp hHx_ne hfix havoid, ?_, ?_, ?_, ?_, ?_, heval,
    krullDim_fibre_le_zero hp hnp hn⟩
  · rintro ⟨x, y, hxy, hna⟩
    have hpF : ∀ r s : RatFunc (AlgebraicClosure K),
        aeval ![r, s] (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) = 0 →
        IsAlgebraic (AlgebraicClosure K) r ∧ IsAlgebraic (AlgebraicClosure K) s := by
      intro r s hrs
      by_contra hbad
      exact hnp ⟨r, s, hrs, hbad⟩
    exact hna (transfer_isAlgebraic hfix havoid hpF x y hxy)
  · intro x y hxy
    exact smooth_over_field hfix hsing havoid ![x, y] hxy
  · intro z hz
    exact smooth_over_field hfix hsing havoid z hz
  · intro hHi E _ x y hxy
    exact transfer_isAlgebraic hfix havoid (hHi E) x y hxy
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact ⟨(heval z.1 z.2).symm.trans hz, hnzK z hz⟩
    · intro z1 hz1 z2 hz2 heq
      dsimp only at heq
      have h1 : z1.1 = z2.1 := (Prod.mk.inj heq).1
      have h2 : c + Polynomial.eval z1.1 h * z1.2 = c + Polynomial.eval z2.1 h * z2.2 :=
        (Prod.mk.inj heq).2
      rw [← h1] at h2
      have hne : Polynomial.eval z1.1 h ≠ 0 := hnzK z1 hz1
      exact Prod.ext h1 (mul_left_cancel₀ hne (add_left_cancel h2))
    · rintro ⟨x, y⟩ ⟨hxy, hne⟩
      refine ⟨(x, (y - c) / Polynomial.eval x h), ?_, ?_⟩
      · change aeval ![x, (y - c) / Polynomial.eval x h] q = 0
        rw [heval, mul_div_cancel₀ _ hne, add_sub_cancel]
        exact hxy
      · exact Prod.ext rfl (by dsimp only; rw [mul_div_cancel₀ _ hne, add_sub_cancel])

end SoundTransfer

end Conjectures.CenterManuscripts.FieldPositiveFibreDeletionAux
