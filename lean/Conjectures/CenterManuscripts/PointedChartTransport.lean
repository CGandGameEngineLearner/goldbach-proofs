import Mathlib

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §4 (53bd725dcc).
   Our finite-intersection argument is adapted from our ModelRationalTransport.
   For the polynomial of an elliptic curve we use Mathlib's bivariate equivalence,
   as in @nobody519's PlanePointedCubicReduction, commit 9318c1aee627.
   We restrict both maps to rational points by commutation with the embedding. -/
namespace Pct

noncomputable section
open MvPolynomial
open scoped ENat
variable {K : Type} [Field K]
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

private theorem intersection (p d : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hd : ¬ p ∣ d) :
    {x : Fin 2 → K | aeval x p = 0 ∧ aeval x d = 0}.Finite := by
  let I := Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K))
  refine Set.Finite.of_injOn (f := fun x => vanishingIdeal K {x}) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I)
  · intro x hx
    apply minimal_at p d hp hd
    rw [Ideal.span_le]
    intro r hr
    apply (mem_vanishingIdeal_singleton_iff x r).mpr
    rcases Set.mem_insert_iff.mp hr with h | h
    · exact h.symm ▸ hx.1
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hx.2
  · intro x _ y _ he
    change vanishingIdeal K {x} = vanishingIdeal K {y} at he
    funext j
    have h : X j - C (x j) ∈ vanishingIdeal K {x} := by
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [he, mem_vanishingIdeal_singleton_iff] at h
    simpa [sub_eq_zero, eq_comm] using h


abbrev L (K : Type) [Field K] := AlgebraicClosure K
def up (u : K × K) : L K × L K := (algebraMap K (L K) u.1, algebraMap K (L K) u.2)
def base (U : Set (L K × L K)) : Set (K × K) := {z | up z ∈ U}
def atPair (p : MvPolynomial (Fin 2) K) (z : K × K) := eval ![z.1,z.2] p

lemma up_inj : Function.Injective (up (K := K)) := by
  intro u v e
  exact Prod.ext ((algebraMap K (L K)).injective (congrArg Prod.fst e))
    ((algebraMap K (L K)).injective (congrArg Prod.snd e))

lemma big (p d : MvPolynomial (Fin 2) (L K)) (hp : Irreducible p)
    (S : Set (K × K)) (U : Set (L K × L K))
    (hs : ∀ z, z ∈ S ↔ atPair p (up z) = 0)
    (hu : ∀ z, z ∈ U ↔ atPair p z = 0 ∧ atPair d z ≠ 0)
    (hex : U.Nonempty) : S.Infinite ↔ (base (K := K) U).Infinite := by
  obtain ⟨a,ha⟩ := hex
  obtain ⟨hpa,hda⟩ := (hu a).mp ha
  have nd : ¬ p ∣ d := by
    rintro ⟨q,rfl⟩
    apply hda
    unfold atPair at *
    rw [map_mul,hpa,zero_mul]
  let E := {u ∈ S | atPair d (up u) = 0}
  have hf : E.Finite := by
    refine Set.Finite.of_injOn (f := fun z : K × K => ![(up z).1,(up z).2]) ?_ ?_
      (intersection p d hp nd)
    · intro z hz
      exact ⟨(hs z).mp hz.1,hz.2⟩
    · intro z _ w _ he
      exact up_inj (Prod.ext (congrFun he 0) (congrFun he 1))
  constructor
  · intro hi
    apply (hi.sdiff hf).mono
    intro z hz
    exact (hu _).mpr ⟨(hs z).mp hz.1,fun he => hz.2 ⟨hz.1,he⟩⟩
  · intro hi
    exact hi.mono fun z hz => (hs z).mpr ((hu (up z)).mp hz).1

def eqp (E : WeierstrassCurve K) : Set (K × K) := {z | E.toAffine.Equation z.1 z.2}

lemma points (E : WeierstrassCurve K) (h : E.IsElliptic) :
    (eqp E).Infinite ↔ Infinite E.toAffine.Point := by
  let f : Option (eqp E) → E.toAffine.Point
    | none => .zero
    | some z => .some z.1.1 z.1.2 (E.toAffine.equation_iff_nonsingular.mp z.2)
  have hf : Function.Injective f := by
    rintro (_ | z) (_ | w) e
    · rfl
    · cases e
    · cases e
    · have e' := WeierstrassCurve.Affine.Point.some.inj e
      exact congrArg some (Subtype.ext (Prod.ext e'.1 e'.2))
  have hg : Function.Surjective f := by
    rintro (_|⟨x,y,hxy⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨(x,y), E.toAffine.equation_iff_nonsingular.mpr hxy⟩,rfl⟩
  constructor
  · intro hi
    let := Set.infinite_coe_iff.mpr hi
    exact Infinite.of_injective f hf
  · intro hi hfin
    let := hfin.to_subtype
    exact hi.not_finite (Finite.of_surjective f hg)

def weq (E : WeierstrassCurve K) := (Polynomial.Bivariate.equivMvPolynomial K) E.toAffine.polynomial

lemma weq_ev (E : WeierstrassCurve K) (z : K × K) :
    E.toAffine.Equation z.1 z.2 ↔ atPair (weq E) z = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp [atPair,weq,WeierstrassCurve.Affine.polynomial, Polynomial.Bivariate.equivMvPolynomial_C_C,
    Polynomial.Bivariate.equivMvPolynomial_C_X,Polynomial.Bivariate.equivMvPolynomial_X,add_mul,add_assoc]

lemma restrict_move {U V : Set (L K × L K)} (f g : L K × L K → L K × L K)
    (F : K × K → K × K) (hh : ∀ z, up (F z) = f (up z))
    (h : ∀ z ∈ U, f z ∈ V ∧ g (f z) = z)
    (hi : (base (K := K) U).Infinite) : (base (K := K) V).Infinite := by
  have hj : Set.InjOn F (base U) := by
    intro u hu v hv he
    apply up_inj
    calc
      up u = g (f (up u)) := (h _ hu).2.symm
      _ = g (f (up v)) := by rw [← hh,← hh,he]
      _ = up v := (h _ hv).2
  apply ((Set.infinite_image_iff hj).mpr hi).mono
  rintro _ ⟨u,hu,rfl⟩
  change up (F u) ∈ V
  rw [hh]
  exact (h _ hu).1

end
end Pct

open Pct

theorem Conjectures.CenterManuscripts.PointedChartTransport : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let T := A × A × A × A × A; let B := P × P × P; let W := T × B × B; let curve := fun {K : Type} [Field K] [NumberField K] (a : K) (t : T) => (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K); let ok := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (w : W) => let L := AlgebraicClosure K; let e := curve a w.1; let ev := fun (q : P) (z : L × L) => MvPolynomial.eval ![z.1,z.2] (MvPolynomial.map (algebraMap K L) (H a q)); let loc := fun (r : B) (z : L × L) => ev r.2.2 z ≠ 0; let act := fun (r : B) (z : L × L) => (ev r.1 z / ev r.2.2 z,ev r.2.1 z / ev r.2.2 z); let U := {z : L × L | ev p z = 0 ∧ loc w.2.1 z}; let V := {z : L × L | (e.map (algebraMap K L)).toAffine.Equation z.1 z.2 ∧ loc w.2.2 z}; e.IsElliptic ∧ U.Nonempty ∧ V.Nonempty ∧ (∀ z ∈ U, act w.2.1 z ∈ V ∧ act w.2.2 (act w.2.1 z) = z) ∧ (∀ z ∈ V, act w.2.2 z ∈ U ∧ act w.2.1 (act w.2.2 z) = z); ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∀ w : W, ok a p w → (curve a w.1).IsElliptic ∧ ((Z a p).Infinite ↔ Infinite (curve a w.1).toAffine.Point)) := by
  classical
  intro A P pol valid val Z H Abs T B W curve ok K fld nf a l _ p hp w hw
  let ι := algebraMap K (L K)
  let e := curve a w.1
  let G := e.map ι
  let q := fun s : P => MvPolynomial.map ι (H a s)
  let ev := fun (s : P) (z : L K × L K) => atPair (q s) z
  let ev0 := fun (s : P) (z : K × K) => atPair (H a s) z
  let act := fun (b : B) (z : L K × L K) =>
    (ev b.1 z / ev b.2.2 z, ev b.2.1 z / ev b.2.2 z)
  let act0 := fun (b : B) (z : K × K) =>
    (ev0 b.1 z / ev0 b.2.2 z, ev0 b.2.1 z / ev0 b.2.2 z)
  let U := {z : L K × L K | ev p z = 0 ∧ ev w.2.1.2.2 z ≠ 0}
  let V := {z : L K × L K | G.toAffine.Equation z.1 z.2 ∧ ev w.2.2.2.2 z ≠ 0}
  obtain ⟨hel,hu,hv,hf,hg⟩ := hw
  have commute (s : P) (z : K × K) : ι (ev0 s z) = ev s (up z) := by
    have h : ι ∘ ![z.1,z.2] = ![(up z).1,(up z).2] := by
      funext i
      fin_cases i <;> rfl
    exact (MvPolynomial.map_eval ι ![z.1,z.2] (H a s)).trans (by rw [h]; rfl)
  have pass (b : B) (z : K × K) : up (act0 b z) = act b (up z) := by
    change (ι (ev0 b.1 z / ev0 b.2.2 z), ι (ev0 b.2.1 z / ev0 b.2.2 z)) = _
    rw [map_div₀, map_div₀, commute, commute, commute]
  have hs (z : K × K) : z ∈ Z a p ↔ atPair (q p) (up z) = 0 := by
    change z ∈ Z a p ↔ ev p (up z) = 0
    rw [← commute, map_eq_zero_iff ι ι.injective]
    simp [Z,ev0,atPair,H,map_list_sum, List.map_map,Function.comp_def]
  have ht (z : K × K) : z ∈ eqp e ↔ atPair (weq G) (up z) = 0 := by
    rw [← weq_ev]
    exact (e.toAffine.map_equation ι.injective z.1 z.2).symm
  have hir : Irreducible (weq G) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial (L K)).toMulEquiv).mpr
      G.toAffine.irreducible_polynomial
  have left := big (q p) (q w.2.1.2.2) hp (Z a p) U hs (fun _ => Iff.rfl) hu
  have right := big (weq G) (q w.2.2.2.2) hir (eqp e) V ht
    (fun z => and_congr (weq_ev G z) Iff.rfl) hv
  refine ⟨hel, ?_⟩
  rw [left, ← points e hel, right]
  exact ⟨restrict_move (act w.2.1) (act w.2.2) (act0 w.2.1) (pass w.2.1) hf,
    restrict_move (act w.2.2) (act w.2.1) (act0 w.2.2) (pass w.2.2) hg⟩
