import Mathlib
import Conjectures.CenterManuscripts.HighMaskFiniteRemainder
import Conjectures.CenterManuscripts.HighMaskSmooth
import Conjectures.CenterManuscripts.HighMaskTransfer

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5, v7.2 (6a1c1f1dbf). We use our three earlier Goldbach results
   (@rrnadesuwa), and our own proofs for the singular locus and the
   localization argument developed for the two related desk questions.
   We produce the sparse integral model directly by induction. -/

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5, v7.2 (6a1c1f1dbf). The problem asks about the affine substitution.
   Our approach uses the weak Nullstellensatz and a localization of the
   original quotient. Every point on the transformed curve avoids the
   mask, so the inverse substitution works over the entire new quotient.
   Its kernel is exactly the ideal of the transformed polynomial. -/

namespace CMX
open Ideal.Quotient

theorem pull {R : Type} [CommRing R] [IsDomain R] (t : R →+* R)
    (p h : R) (hp : Prime p) (hn : mk (Ideal.span {p}) h ≠ 0)
    (hu : IsUnit (mk (Ideal.span {t p}) h)) (th : t h = h)
    (solve : ∀ (B : Type) [CommRing B] (q : R →+* B), IsUnit (q h) →
      ∃ s : R →+* B, ∀ x, s (t x) = q x)
    (unique : ∀ (B : Type) [CommRing B] (q s : R →+* B), IsUnit (q h) →
      (∀ x, s (t x) = q (t x)) → s = q) : Irreducible (t p) := by
  let I : Ideal R := Ideal.span {p}
  let J : Ideal R := Ideal.span {t p}
  have hh : h ≠ 0 := by rintro rfl; exact hn (map_zero _)
  have fn : t p ≠ 0 := by
    let L := Localization.Away h
    obtain ⟨s,hs⟩ := solve L (algebraMap R L)
      (IsLocalization.Away.algebraMap_isUnit h)
    intro ez
    have hin : Function.Injective (algebraMap R L) :=
      IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
    apply hp.ne_zero
    apply hin
    rw [← hs, ez, map_zero, map_zero]
  let A := R ⧸ I
  let B := R ⧸ J
  let : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let : IsDomain A := by unfold A; infer_instance
  let b : A := mk I h
  let S := Localization.Away b
  let : IsDomain S := IsLocalization.Away.isDomain (S := S) (show b ≠ 0 from hn)
  let a : R →+* S := (algebraMap A S).comp (mk I)
  obtain ⟨s,hs⟩ := solve S a (IsLocalization.Away.algebraMap_isUnit b)
  have zero : s (t p) = 0 := by
    rw [hs]
    have hv : mk I p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change algebraMap A S (mk I p) = 0
    rw [hv, map_zero]
  let g : A →+* B := Ideal.Quotient.lift I ((mk J).comp t) (by
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [RingHom.comp_apply, map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  have gm (x : R) : g (mk I x) = mk J (t x) := rfl
  have unit : IsUnit (g b) := by
    change IsUnit (g (mk I h))
    rw [gm, th]
    exact hu
  let back : S →+* B := IsLocalization.Away.lift b unit
  have split : back.comp s = mk J := by
    apply unique B (mk J) _ hu
    intro x
    rw [RingHom.comp_apply, hs]
    change back (algebraMap A S (mk I x)) = _
    exact (IsLocalization.Away.lift_eq b unit (mk I x)).trans (gm x)
  have dv (x : R) : t p ∣ x ↔ s x = 0 := by
    constructor
    · rintro ⟨r,rfl⟩
      rw [map_mul, zero, zero_mul]
    intro hx
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk J x = 0
    rw [← split,RingHom.comp_apply,hx,map_zero]
  have prime : Prime (t p) := by
    refine ⟨fn, fun v => (v.map s).ne_zero zero, ?_⟩
    intro x y hxy
    rw [dv, map_mul, mul_eq_zero] at hxy
    rwa [dv, dv]
  exact prime.irreducible
end CMX

namespace CMX
open MvPolynomial

-- The weak Nullstellensatz identifies any maximal ideal containing F and h
-- with a common affine zero. Thus a Bézout identity exists modulo F.
theorem hunit {K : Type} [Field K] [IsAlgClosed K] (F h : MvPolynomial (Fin 2) K)
    (hn : ∀ x : Fin 2 → K, aeval x h = 0 → aeval x F ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {F}) h) := by
  have ht : Ideal.span ({h, F} : Set (MvPolynomial (Fin 2) K)) = ⊤ := by
    by_contra hh
    obtain ⟨m, hm, incl⟩ := Ideal.exists_le_maximal _ hh
    obtain ⟨x, he⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
    rw [he, Ideal.span_le] at incl
    exact hn x ((mem_vanishingIdeal_singleton_iff x h).mp (incl (by simp)))
      ((mem_vanishingIdeal_singleton_iff x F).mp (incl (by simp)))
  have h1 : (1 : MvPolynomial (Fin 2) K) ∈ Ideal.span ({h, F} : Set (MvPolynomial (Fin 2) K)) := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨a, b, eq⟩ := Ideal.mem_span_pair.mp h1
  have z : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have e := congrArg (Ideal.Quotient.mk (Ideal.span {F})) eq
  rw [map_add, map_mul, map_mul, z, mul_zero, add_zero, map_one] at e
  exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {F}) a, (mul_comm _ _).trans e⟩

end CMX

namespace CMX

open MvPolynomial

theorem hnonzero {K : Type} [Field K] [IsAlgClosed K] (p : MvPolynomial (Fin 2) K)
    (h : Polynomial K) (c : K) (hp : Irreducible p) (hne : h ≠ 0)
    (hn : ∀ x : K, h.eval x = 0 → aeval ![x,c] p ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {p}) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h) ≠ 0 := by
  intro hzero
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  rw [(IsAlgClosed.splits h).eq_prod_roots, map_mul, Polynomial.aeval_C,
    map_multiset_prod, Multiset.map_map] at hd
  rcases hp.prime.dvd_or_dvd hd with hu | hd
  · have hu' : IsUnit h.leadingCoeff := isUnit_iff_ne_zero.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hne)
    exact hp.not_isUnit (isUnit_of_dvd_unit hu (hu'.map _))
  obtain ⟨a, ha, had⟩ := hp.prime.exists_mem_multiset_map_dvd hd
  change p ∣ Polynomial.aeval (X 0) (Polynomial.X - Polynomial.C a) at had
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at had
  have hlin : Irreducible (X 0 - C a : MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.irreducible_of_totalDegree_eq_one
    · rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
      simp
    · intro r hr
      have hs : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro he
        have hv := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
        simp at hv
      exact isUnit_iff_dvd_one.mpr (by simpa [hs] using hr (Finsupp.single 0 1))
  obtain ⟨q, hq⟩ := (hp.associated_of_dvd hlin had).symm.dvd
  apply hn a ((Polynomial.mem_roots hne).mp ha)
  rw [hq, map_mul, map_sub, aeval_X, aeval_C]
  change (a - a) * _ = 0
  rw [sub_self, zero_mul]

end CMX

namespace CMX
open MvPolynomial

theorem main {K : Type} [Field K] [IsAlgClosed K] (p : MvPolynomial (Fin 2) K)
    (h : Polynomial K) (c : K) (hp : Irreducible p) (hne : h ≠ 0)
    (hn : ∀ x : K, h.eval x = 0 → aeval ![x,c] p ≠ 0) :
    Irreducible (aeval ![X 0, C c + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h * X 1] p) := by
  let R := MvPolynomial (Fin 2) K
  let H : R := Polynomial.aeval (X 0 : R) h
  let v : Fin 2 → R := ![X 0, C c + H * X 1]
  let t : R →+* R := (aeval v : R →ₐ[K] R).toRingHom
  have tc (k : K) : t (C k) = C k := by
    change aeval v (C k) = _
    rw [aeval_C]; rfl
  have tx : t (X 0) = X 0 := by change aeval v (X 0 : R) = _; rw [aeval_X]; rfl
  have ty : t (X 1) = C c + H * X 1 := by change aeval v (X 1 : R) = _; rw [aeval_X]; rfl
  have th : t H = H := by
    change aeval v (Polynomial.aeval (X 0 : R) h) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X]; rfl
  have good (z : Fin 2 → K) (hz : aeval z H = 0) : aeval z (t p) ≠ 0 := by
    intro he
    apply hn (z 0) (by
      change aeval z (Polynomial.aeval (X 0 : R) h) = 0 at hz
      rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval] at hz
      exact hz)
    have eq : (aeval z).comp (aeval v : R →ₐ[K] R) = aeval ![z 0,c] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rw [aeval_eq_eval] at hz
      fin_cases i <;> simp [v,hz]
    rw [← eq]
    exact he
  refine pull t p H hp.prime (hnonzero p h c hp hne hn) (hunit (t p) H good) th ?_ ?_
  · intro B _ q unit
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
    let s : R →+* B := eval₂Hom (q.comp C) ![q (X 0), (q (X 1) - q (C c)) * u]
    have sc (a : K) : s (C a) = q (C a) := by unfold s; rw [eval₂Hom_C]; rfl
    have sx : s (X 0) = q (X 0) := by unfold s; rw [eval₂Hom_X']; rfl
    have sy : s (X 1) = (q (X 1) - q (C c)) * u := by unfold s; rw [eval₂Hom_X']; rfl
    have sh : s H = q H := by
      have eq : s.comp (Polynomial.aeval (X 0 : R) : Polynomial K →ₐ[K] R).toRingHom =
          q.comp (Polynomial.aeval (X 0 : R) : Polynomial K →ₐ[K] R).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            Polynomial.aeval_C]
          exact sc a
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            Polynomial.aeval_X]
          exact sx
      exact DFunLike.congr_fun eq h
    have eq : s.comp t = q := by
      apply MvPolynomial.ringHom_ext
      · intro k; rw [RingHom.comp_apply,tc,sc]
      intro i
      rw [RingHom.comp_apply]
      fin_cases i
      · exact (congrArg s tx).trans sx
      · change s (t (X 1)) = q (X 1)
        rw [ty,map_add,map_mul,sc,sh,sy,mul_left_comm,hu,mul_one]
        ring
    exact ⟨s, fun x => DFunLike.congr_fun eq x⟩
  · intro B _ q s unit same
    have sc (k : K) := same (C k)
    have sc' (k : K) : s (C k) = q (C k) := by simpa only [tc] using sc k
    apply MvPolynomial.ringHom_ext sc'
    intro i
    fin_cases i
    · change s (X 0) = q (X 0)
      rw [← tx]; exact same (X 0)
    have sh : s H = q H := by simpa only [th] using same H
    have hy := same (X 1)
    rw [ty,map_add,map_add,map_mul,map_mul,sc',sh] at hy
    exact unit.mul_right_inj.mp (add_left_cancel hy)

end CMX

open MvPolynomial in
theorem CMXlocal : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); let sub := fun l (h : Polynomial ℤ) (c : ℤ) => let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0; MvPolynomial.bind₁ ![X,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C X h * MvPolynomial.X 1] (poly l); ∀ l h c, high l → good l h c → ∀ w, poly w = sub l h c → Irreducible (MvPolynomial.map (Int.castRingHom K) (poly w))) := by
  classical
  intro poly Z high K root regular smooth mask good sub l h c hp hg w hw
  let ι := Int.castRingHom K
  have hn : h.map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective ι from Int.cast_injective)).mpr hg.1
  have hnz : ∀ x : K, (h.map ι).eval x = 0 →
      aeval ![x,(c : K)] (MvPolynomial.map ι (poly l)) ≠ 0 := by
    intro x hx
    rw [Polynomial.eval_map] at hx
    rw [aeval_eq_eval, eval_map]
    exact hg.2.2 x hx
  have hm : MvPolynomial.map ι (Polynomial.eval₂ C (X 0 : MvPolynomial (Fin 2) ℤ) h) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (h.map ι) := by
    rw [← MvPolynomial.algebraMap_eq, ← Polynomial.aeval_def]
    rw [Polynomial.map_aeval_eq_aeval_map (φ := ι) (by ext; simp), map_X]
  have hs : (fun i : Fin 2 => MvPolynomial.map ι
      (![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1] i : MvPolynomial (Fin 2) ℤ)) =
      ![X 0, C (c : K) + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (h.map ι) * X 1] := by
    funext i
    fin_cases i
    · exact map_X _ _
    · change MvPolynomial.map ι (C c + Polynomial.eval₂ C (X 0) h * X 1) = _
      rw [map_add, map_mul, map_C, hm, map_X]
      rfl
  rw [hw]
  unfold sub
  change Irreducible (MvPolynomial.map ι (bind₁
    ![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1] (poly l)))
  rw [map_bind₁, hs]
  exact CMX.main _ _ _ hp.1 hn hnz

/- Statement and application to smoothing from Taoyu Zhu, Hilbert's Tenth Problem
in Two Variables over the Rationals, §5 (v7.2, commit 6a1c1f1dbf), as specified in
L-center-manuscripts-high-singular-mask. We prove finiteness via height two and
Noetherian finiteness of minimal primes, without elimination. -/

namespace CMZ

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

theorem singular (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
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

end CMZ



namespace CMZ

theorem mask (s : Set (Fin 2 → AlgebraicClosure ℚ)) (hs : s.Finite) :
    ∃ h : Polynomial ℤ, h ≠ 0 ∧ ∀ x ∈ s, Polynomial.aeval (x 0) h = 0 := by
  classical
  have halg (x : AlgebraicClosure ℚ) : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure ℚ)).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)
  have hex (x : AlgebraicClosure ℚ) :
      ∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval x p = 0 := halg x
  choose p hp he using hex
  refine ⟨∏ x ∈ hs.toFinset, p (x 0), Finset.prod_ne_zero_iff.mpr (fun x _ => hp _), ?_⟩
  intro x hx
  rw [map_prod]
  exact Finset.prod_eq_zero (hs.mem_toFinset.mpr hx) (he _)

theorem roots (h : Polynomial ℤ) (hh : h ≠ 0) :
    {x : AlgebraicClosure ℚ | Polynomial.aeval x h = 0}.Finite := by
  exact (h.rootSet_finite (AlgebraicClosure ℚ)).subset fun _ hx =>
    (Polynomial.mem_rootSet_of_ne hh).mpr hx

end CMZ



namespace CMZ
open MvPolynomial

private noncomputable def line {K : Type} [Field K] (x : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C x, Polynomial.X]

private lemma line_sub {K : Type} [Field K] (x : K) (P : MvPolynomial (Fin 2) K) :
    (X 0 - C x) ∣ P - Polynomial.aeval (X 1) (line x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [line, aeval_C]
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

private lemma line_ne_zero {K : Type} [Field K] (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (u : Fin 2 → K)
    (hu : ∀ i : Fin 2, aeval u (pderiv i P) = 0) (x : K) : line x P ≠ 0 := by
  intro hz
  have hd := line_sub x P
  rw [hz, map_zero, sub_zero] at hd
  obtain ⟨Q,hQ⟩ := hd
  have hnu : ¬ IsUnit (X 0 - C x : MvPolynomial (Fin 2) K) := by
    intro he
    have hn := (he.map (aeval ![x,x])).ne_zero
    simp at hn
  have hunit := (hP.isUnit_or_isUnit hQ).resolve_left hnu
  obtain ⟨a,ha,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  have he := hu 0
  rw [hQ, pderiv_mul, map_sub, pderiv_X_self, pderiv_C, pderiv_C] at he
  apply ha.ne_zero
  simpa using he

theorem safe {K : Type} [Field K] [CharZero K] (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (u : Fin 2 → K)
    (hu : ∀ i : Fin 2, aeval u (pderiv i P) = 0) (s : Set K) (hs : s.Finite) :
    ∃ c : ℤ, ∀ x ∈ s, aeval ![x,(c : K)] P ≠ 0 := by
  have hf : (⋃ x ∈ s, (line x P).rootSet K).Finite :=
    hs.biUnion fun x _ => (line x P).rootSet_finite K
  have hb : ((fun c : ℤ => (c : K)) ⁻¹' (⋃ x ∈ s, (line x P).rootSet K)).Finite :=
    hf.preimage Int.cast_injective.injOn
  obtain ⟨c,hc⟩ := hb.exists_notMem
  refine ⟨c, fun x hx hxy => hc ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨x, hx, Polynomial.mem_rootSet.mpr ⟨line_ne_zero P hP u hu x, ?_⟩⟩
  change Polynomial.aeval (c : K) (aeval ![Polynomial.C x, Polynomial.X] P) = 0
  have e : (fun i => Polynomial.aeval (c : K) (![Polynomial.C x, Polynomial.X] i)) =
      ![x,(c : K)] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, e]
  exact hxy

end CMZ

namespace CMZ

open MvPolynomial
private abbrev Kbar := AlgebraicClosure ℚ

private lemma eval_int (p : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → Kbar) :
    aeval z (MvPolynomial.map (Int.castRingHom Kbar) p) = aeval z p :=
  eval_map (Int.castRingHom Kbar) z p

private theorem choose_mask (p : MvPolynomial (Fin 2) ℤ)
    (hp : Irreducible (MvPolynomial.map (Int.castRingHom Kbar) p)) :
    ∃ (h : Polynomial ℤ) (c : ℤ), h ≠ 0 ∧
      (∀ x y : Kbar, aeval ![x,y] p = 0 →
       ¬ (∃ i : Fin 2, aeval ![x,y] (pderiv i p) ≠ 0) → Polynomial.aeval x h = 0) ∧
      (∀ x : Kbar, Polynomial.aeval x h = 0 → ¬ aeval ![x,(c : Kbar)] p = 0) := by
  classical
  let P := MvPolynomial.map (Int.castRingHom Kbar) p
  let S := {z : Fin 2 → Kbar | aeval z P = 0 ∧ ∀ i, aeval z (pderiv i P) = 0}
  have mem (x y : Kbar) (hr : aeval ![x,y] p = 0)
      (hs : ¬ (∃ i : Fin 2, aeval ![x,y] (pderiv i p) ≠ 0)) : ![x,y] ∈ S := by
    refine ⟨(eval_int p _).trans hr, fun i => ?_⟩
    unfold P
    rw [pderiv_map, eval_int]
    exact not_ne_iff.mp (fun hi => hs ⟨i,hi⟩)
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu⟩ := hS
    obtain ⟨h, hh, hmask⟩ := mask S (singular P hp)
    obtain ⟨c, hc⟩ := safe P hp u hu.2 _ (roots h hh)
    refine ⟨h, c, hh, fun x y hx hs => hmask ![x,y] (mem x y hx hs), ?_⟩
    exact fun x hx hz => hc x hx ((eval_int p _).trans hz)
  · exact ⟨1, 0, one_ne_zero, fun x y hr hs => (hS ⟨_, mem x y hr hs⟩).elim,
      fun x hx => (one_ne_zero (by simpa only [map_one] using hx : (1 : Kbar) = 0)).elim⟩

end CMZ

theorem CMZlocal : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); ∀ l, high l → ∃ (h : Polynomial ℤ) (c : ℤ), good l h c) := by
  classical
  intro poly Z high K root regular smooth mask good l hl
  exact CMZ.choose_mask (poly l) hl.1

namespace CMList
open MvPolynomial

noncomputable def term (t : ℤ × ℕ × ℕ) : MvPolynomial (Fin 2) ℤ :=
  C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2

theorem sparse (p : MvPolynomial (Fin 2) ℤ) :
    ∃ w, (List.map term w).sum = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨[(a,0,0)],by simp [term]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v, by simp⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    let step := fun t : ℤ × ℕ × ℕ =>
      if i = 0 then (t.1,t.2.1+1,t.2.2) else (t.1,t.2.1,t.2.2+1)
    have inc (t) : term (step t) = term t * X i := by
      fin_cases i <;> simp [step,term,pow_succ] <;> ring
    refine ⟨u.map step, ?_⟩
    induction u with
    | nil => simp
    | cons t u ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, inc, ih]
end CMList

open Conjectures.CenterManuscripts


theorem Conjectures.CenterManuscripts.HighSmoothSuffices : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; (∀ l, high l → smooth l → (Z l).Finite) → ∀ l, high l → (Z l).Finite) := by
  classical
  intro poly Z high K root regular smooth hs l hl
  obtain ⟨h,c,hg⟩ := CMZlocal l hl
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  obtain ⟨w,hw⟩ := CMList.sparse (MvPolynomial.bind₁
    ![x,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C x h * MvPolynomial.X 1] (poly l))
  have hi := CMXlocal l h c hl hg w hw
  have hh := HighMaskTransfer l h c hl hg w hw hi
  have sm := HighMaskSmooth l h c hg w hw
  exact (HighMaskFiniteRemainder l h c hl hg w hw).mp (hs w hh sm)
