import Mathlib

open MvPolynomial

namespace FactorDescent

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


variable {L : Type*} [Field L] [Algebra k L]

/-- A nonzero equation over a larger field gives a nonzero equation over
the ground field of at most the same degree on ground-field points. -/
theorem descend (k : Type*) [Field k] [Algebra k L] (Q : A L) (hn : Q ≠ 0) :
    ∃ D : A k, D ≠ 0 ∧ D.totalDegree ≤ Q.totalDegree ∧
      ∀ v : Fin 2 → k, eval (algebraMap k L ∘ v) Q = 0 → aeval v D = 0 := by
  classical
  have : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hn)
  obtain ⟨m,hm⟩ := this
  let b := Module.Free.chooseBasis k L
  obtain ⟨i,hi⟩ : ∃ i, b.coord i (Q.coeff m) ≠ 0 := by
    by_contra! h
    apply mem_support_iff.mp hm
    apply b.ext_elem
    intro i
    simpa only [Module.Basis.coord_apply, map_zero, Finsupp.zero_apply] using h i
  let f := b.coord i
  let D : A k := ∑ n ∈ Q.support, monomial n (f (Q.coeff n))
  refine ⟨D,?_,totalDegree_finsetSum_le (fun n h => (totalDegree_monomial_le _ _).trans
    (le_totalDegree h)),?_⟩
  · intro h
    have h' := congrArg (fun D : A k => D.coeff m) h
    simp [D, coeff_monomial, hm, f] at h'
    exact hi h'
  · intro v h
    have t := congrArg f h
    rw [eval_eq, map_sum, map_zero] at t
    rw [aeval_eq_eval]
    unfold D
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) t
    intro n _
    rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def,
      Finsupp.prod, map_prod]
    simp only [map_pow, Function.comp_apply, mul_comm]


theorem low {P : A k} (hp : Irreducible P) (Q : A L) (hn : Q ≠ 0)
    (hd : Q.totalDegree < P.totalDegree) :
    {v : Fin 2 → k | aeval v P = 0 ∧ eval (algebraMap k L ∘ v) Q = 0}.Finite := by
  obtain ⟨D,ne,le,h⟩ := descend k Q hn
  have hnd : ¬ P ∣ D := by
    rintro ⟨R,hr⟩
    have hr' : R ≠ 0 := fun e => ne (by rw [hr,e,mul_zero])
    rw [hr,totalDegree_mul_of_isDomain hp.ne_zero hr'] at le
    omega
  exact (section_finite hp hnd).subset (fun _ hv => ⟨hv.1,h _ hv.2⟩)

theorem deg (Q : A L) (hn : Q ≠ 0) (hu : ¬ IsUnit Q) : 0 < Q.totalDegree := by
  refine Nat.pos_of_ne_zero fun h => hu ?_
  have he := totalDegree_eq_zero_iff_eq_C.mp h
  rw [he]
  exact IsUnit.map _ (isUnit_iff_ne_zero.mpr fun e => hn (he.trans (by rw [e,map_zero])))

theorem geometric (L : Type*) [Field L] [Algebra k L] {P : A k} (hp : Irreducible P)
    (hi : {v : Fin 2 → k | aeval v P = 0}.Infinite) :
    Irreducible (MvPolynomial.map (algebraMap k L) P) := by
  let j := algebraMap k L
  have ne : MvPolynomial.map j P ≠ 0 := fun e => hp.ne_zero
    (MvPolynomial.map_injective j j.injective (e.trans (map_zero _).symm))
  have vanish (v : Fin 2 → k) (hv : aeval v P = 0) :
      eval (j ∘ v) (MvPolynomial.map j P) = 0 := by
    rw [← map_eval, ← aeval_eq_eval, hv, map_zero]
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩ := hi.nonempty
    intro hu
    exact ((hu.map (eval (j ∘ v))).ne_zero) (vanish v hv)
  · intro Q R h
    by_contra! hu
    have nm : Q * R ≠ 0 := h ▸ ne
    have q := left_ne_zero_of_mul nm
    have r := right_ne_zero_of_mul nm
    have d : (MvPolynomial.map j P).totalDegree ≤ P.totalDegree :=
      Finset.sup_mono (support_map_subset j P)
    change MvPolynomial.map j P = Q * R at h
    rw [h,totalDegree_mul_of_isDomain q r] at d
    have a := deg Q q hu.1
    have b := deg R r hu.2
    apply hi
    apply ((low hp Q q (by omega)).union (low hp R r (by omega))).subset
    intro v hv
    have hv' := vanish v hv
    rw [h,map_mul,mul_eq_zero] at hv'
    exact hv'.imp (fun hq => ⟨hv,hq⟩) (fun hr => ⟨hv,hr⟩)

end FactorDescent

theorem Conjectures.CenterManuscripts.FieldSplitFactorFinite : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p → (Z a p).Finite) := by
  classical
  intro A P pol valid val Z H Abs K _ _ a l _ p hp hn
  by_contra hi
  apply hn
  apply FactorDescent.geometric _ hp
  intro hf
  apply hi
  refine Set.Finite.of_injOn (f := fun u : K × K => ![u.1,u.2]) ?_ ?_ hf
  · intro u hu
    change (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 at hu
    change aeval ![u.1,u.2] (H a p) = 0
    simpa [H, map_list_sum, List.map_map, Function.comp_def] using hu
  · intro u _ v _ h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
