import Mathlib

open MvPolynomial

namespace SingularMask

variable {k : Type*} [Field k]
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

/-- A closed intersection of a prime plane curve with a polynomial which does not
contain the curve is zero-dimensional. Distinct rational points give distinct
minimal primes, so there are only finitely many. -/
theorem section_finite {P D : A k} (hp : Irreducible P) (hd : ¬ P ∣ D) :
    {v : Fin 2 → k | aeval v P = 0 ∧ aeval v D = 0}.Finite := by
  let I := Ideal.span ({P,D} : Set (A k))
  let J := Ideal.span ({P} : Set (A k))
  have jprime : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hJ : (⊥ : Ideal (A k)) < J := bot_lt_iff_ne_bot.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  let ev (v : Fin 2 → k) := RingHom.ker (aeval v : A k →ₐ[k] k)
  refine Set.Finite.of_injOn (f := ev) (t := I.minimalPrimes) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  · intro v hv
    have : (ev v).IsPrime := RingHom.ker_isPrime _
    refine ⟨⟨this, Ideal.span_le.mpr ?_⟩, ?_⟩
    · intro p h
      rcases Set.mem_insert_iff.mp h with rfl|h
      · exact RingHom.mem_ker.mpr hv.1
      · cases Set.mem_singleton_iff.mp h
        exact RingHom.mem_ker.mpr hv.2
    · intro L hL hle
      have : L.IsPrime := hL.1
      by_contra h
      have hj : J < L := by
        refine lt_of_le_not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (hL.2 (Ideal.subset_span (by simp))))) ?_
        intro h'
        exact hd (Ideal.mem_span_singleton.mp (h' (hL.2 (Ideal.subset_span (by simp)))))
      have ha := Ideal.height_add_one_le_of_lt_of_isPrime hJ
      have hb := Ideal.height_add_one_le_of_lt_of_isPrime hj
      have hc := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge hle h)
      have bound : (3 : ℕ∞) ≤ (ev v).height := by
        calc
          _ = (0 : ℕ∞) + 1 + 1 + 1 := by norm_num
          _ ≤ (⊥ : Ideal (A k)).height + 1 + 1 + 1 := by gcongr; exact bot_le
          _ ≤ _ := by grw [ha, hb, hc]
      have dim := (WithBot.coe_le_coe.mpr bound).trans
        (Ideal.height_le_ringKrullDim_of_isPrime (I := ev v))
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField k), Nat.card_fin] at dim
      norm_num at dim
  · intro u _ v _ h
    funext i
    have hu : X i - C (u i) ∈ ev u := RingHom.mem_ker.mpr (by simp)
    rw [h] at hu
    symm
    simpa [sub_eq_zero] using RingHom.mem_ker.mp hu

theorem transverse [CharZero k] {P : A k} (hp : Irreducible P) :
    ∃ i, ¬ P ∣ pderiv i P := by
  classical
  have hnc : ∃ m ≠ 0, P.coeff m ≠ 0 := by
    by_contra! hh
    have he : P = C (P.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · simp [hh m hm, coeff_C, Ne.symm hm]
    apply hp.not_isUnit
    rw [he]
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr fun h => hp.ne_zero (he.trans (by rw [h, map_zero]))
  obtain ⟨m,hm,hc⟩ := hnc
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (by ext j; exact h j)
  have pos := le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)
  have he : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have ne : pderiv i P ≠ 0 := by
    intro h
    have a := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h, he] at a
    have h0 : (0 : MvPolynomial (Fin 2) k).coeff (m - Finsupp.single i 1) = 0 := by simp
    rw [h0] at a
    exact (mul_ne_zero hc (by exact_mod_cast Nat.succ_ne_zero ((m - Finsupp.single i (1 : ℕ) : Fin 2 →₀ ℕ) i))) a.symm
  have de : degreeOf i (pderiv i P) ≤ degreeOf i P - 1 := by
    apply degreeOf_le_iff.mpr
    intro d hd
    rw [mem_support_iff, coeff_pderiv] at hd
    have ht := le_degreeOf_of_mem_support i (p := P)
      (mem_support_iff.mpr (left_ne_zero_of_mul hd))
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at ht
    omega
  refine ⟨i, ?_⟩
  rintro ⟨q,hq⟩
  have nz : q ≠ 0 := fun he => ne (by rw [hq, he, mul_zero])
  rw [hq, degreeOf_mul_eq hp.ne_zero nz] at de
  omega


theorem cover (alg : ∀ x : k, IsAlgebraic ℤ x) {T : Set k} (ht : T.Finite) :
    ∃ h : Polynomial ℤ, h ≠ 0 ∧ ∀ x ∈ T, Polynomial.aeval x h = 0 := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨p,hp,ha⟩ := alg a
    obtain ⟨q,hq,h⟩ := ih
    refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
    intro x hx
    rw [map_mul]
    rcases Set.mem_insert_iff.mp hx with rfl|hs
    · rw [ha, zero_mul]
    · rw [h x hs, mul_zero]

theorem choose_mask [CharZero k] (alg : ∀ x : k, IsAlgebraic ℤ x)
    (P : A k) (hp : Irreducible P) :
    ∃ (h : Polynomial ℤ) (c : ℤ), h ≠ 0 ∧
      (∀ x y : k, aeval ![x,y] P = 0 →
        ¬ (∃ i, aeval ![x,y] (pderiv i P) ≠ 0) → Polynomial.aeval x h = 0) ∧
      (∀ x : k, Polynomial.aeval x h = 0 → ¬ aeval ![x,(c : k)] P = 0) := by
  classical
  by_cases smooth : ∀ x y : k, aeval ![x,y] P = 0 → ∃ i, aeval ![x,y] (pderiv i P) ≠ 0
  · exact ⟨1,0,one_ne_zero, fun x y h ns => (ns (smooth x y h)).elim, by simp⟩
  push Not at smooth
  obtain ⟨x₀,y₀,hr,hs⟩ := smooth
  have fiber (x : k) : ¬ P ∣ X 0 - C x := by
    rintro ⟨q,hq⟩
    have ht := congrArg (fun f => aeval ![x₀,y₀] (pderiv 0 f)) hq
    simp only [aeval_eq_eval] at hr hs
    simp [hr, hs] at ht
  obtain ⟨i,hi⟩ := transverse hp
  obtain ⟨h,hn,he⟩ := cover alg ((section_finite hp hi).image (fun v => v 0))
  let T := {x : k | Polynomial.aeval x h = 0}
  have ft : T.Finite := by
    have ht : h.map (algebraMap ℤ k) ≠ 0 :=
      fun e => hn (Polynomial.map_injective _ (algebraMap ℤ k).injective_int
        (e.trans (Polynomial.map_zero _).symm))
    refine (Polynomial.finite_setOfPred_isRoot ht).subset ?_
    intro x hx
    change Polynomial.eval x _ = 0
    rw [Polynomial.eval_map]
    exact hx
  let V (x : k) := {v : Fin 2 → k | aeval v P = 0 ∧ aeval v (X 0 - C x) = 0}
  have fv : (⋃ x ∈ T, V x).Finite :=
    ft.biUnion fun x _ => section_finite hp (fiber x)
  obtain ⟨c,hc⟩ := ((fv.image (fun v => v 1)).preimage
    (Int.cast_injective (α := k)).injOn).exists_notMem
  refine ⟨h,c,hn,?_,?_⟩
  · intro x y hy ns
    exact he x ⟨![x,y], ⟨hy, by by_contra h; exact ns ⟨i,h⟩⟩, rfl⟩
  · intro x hx hx'
    apply hc
    exact ⟨![x,(c : k)], Set.mem_iUnion₂.mpr ⟨x,hx,hx',by simp⟩,rfl⟩

theorem cast_eval (v : Fin 2 → k) (p : (MvPolynomial (Fin 2) ℤ)) :
    aeval v (MvPolynomial.map (Int.castRingHom k) p) = aeval v p := by
  rw [aeval_eq_eval, eval_map, aeval_def]
  rfl

end SingularMask

open SingularMask

theorem Conjectures.CenterManuscripts.HighSingularMask : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); ∀ l, high l → ∃ (h : Polynomial ℤ) (c : ℤ), good l h c) := by
  classical
  intro poly Z high K root regular smooth mask good l hl
  have alg (x : K) : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨h,c,hn,he,ha⟩ := choose_mask alg _ hl.1
  refine ⟨h,c,hn,?_,?_⟩
  · intro x y hr hs
    apply he x y
    · rw [cast_eval]; exact hr
    · rintro ⟨i,hi⟩
      rw [pderiv_map, cast_eval] at hi
      exact hs ⟨i,hi⟩
  · intro x hx
    have e := ha x hx
    rw [cast_eval] at e
    exact e
