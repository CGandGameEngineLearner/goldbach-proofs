import Mathlib
import Conjectures.CenterManuscripts.FieldSystemClassification.D12Witness
import Conjectures.CenterManuscripts.FieldWholePlaneTest
import Conjectures.CenterManuscripts.HighMaskIrreducible
import Conjectures.CenterManuscripts.FieldSystemCompression
import Conjectures.CenterManuscripts.FieldPointedEllipticModel

/-
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldSmoothReduction.lean
Adjusted module names and imports. The shared definitions come from FieldSystemVerification.
High genus proof uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §4 (53bd725dcc), FieldSmoothReduction.
We adapt our earlier HighSingularMask proof of finiteness and avoidance
over the algebraic closure. The mask now has coefficients in the number
field itself. Two uses of the Nullstellensatz yield certificates there. -/

namespace SmoothCertificate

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

private theorem singular (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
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

private noncomputable def line {K : Type} [Field K] (x : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C x, Polynomial.X]

private lemma line_sub {K : Type} [Field K] (x : K) (P : MvPolynomial (Fin 2) K) :
    (X 0 - C x) ∣ P - Polynomial.aeval (X 1) (line x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [line]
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

private theorem safe {K : Type} [Field K] [CharZero K] (P : MvPolynomial (Fin 2) K)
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

private lemma mask (p : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    ∃ (h : Polynomial K) (c : K), h ≠ 0 ∧
      (∀ z : Fin 2 → AlgebraicClosure K, aeval z p = 0 →
        (∀ i, aeval z (pderiv i p) = 0) → Polynomial.aeval (z 0) h = 0) ∧
      (∀ x : AlgebraicClosure K, Polynomial.aeval x h = 0 →
        aeval ![x,algebraMap K (AlgebraicClosure K) c] p ≠ 0) := by
  classical
  let L := AlgebraicClosure K
  let P := MvPolynomial.map (algebraMap K L) p
  let S := {z : Fin 2 → L | aeval z P = 0 ∧ ∀ i, aeval z (pderiv i P) = 0}
  have lift (z : Fin 2 → L) (q : MvPolynomial (Fin 2) K) :
      aeval z (MvPolynomial.map (algebraMap K L) q) = aeval z q :=
    eval_map (algebraMap K L) z q
  have mem (z : Fin 2 → L) (hz : aeval z p = 0)
      (hd : ∀ i, aeval z (pderiv i p) = 0) : z ∈ S := by
    refine ⟨(lift z p).trans hz, fun i => ?_⟩
    unfold P
    rw [pderiv_map, lift, hd]
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu⟩ := hS
    have hs : S.Finite := singular P hp
    have alg (x : L) : ∃ q : Polynomial K, q ≠ 0 ∧ Polynomial.aeval x q = 0 :=
      Algebra.IsAlgebraic.isAlgebraic x
    choose q hq eq using alg
    let h := ∏ z ∈ hs.toFinset, q (z 0)
    have hh : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hq _
    obtain ⟨c,hc⟩ := safe P hp u hu.2 (h.rootSet L) (h.rootSet_finite L)
    refine ⟨h,(c : K),hh,?_,?_⟩
    · intro z hz hd
      unfold h
      rw [map_prod]
      exact Finset.prod_eq_zero (hs.mem_toFinset.mpr (mem z hz hd)) (eq _)
    · intro x hx he
      apply hc x (Polynomial.mem_rootSet.mpr ⟨hh,hx⟩)
      rw [map_intCast] at he
      exact (lift _ p).trans he
  · exact ⟨1,0,one_ne_zero,fun z hz hd => (hS ⟨z, mem z hz hd⟩).elim,
      fun _ h => (one_ne_zero (by simpa only [map_one] using h :
        (1 : AlgebraicClosure K) = 0)).elim⟩

omit [CharZero K] in
private lemma power_in (I : Ideal (MvPolynomial (Fin 2) K)) (g : MvPolynomial (Fin 2) K)
    (hg : ∀ z ∈ zeroLocus (AlgebraicClosure K) I, aeval z g = 0) :
    ∃ n : ℕ, g ^ n ∈ I := by
  apply Ideal.mem_radical_iff.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  exact mem_vanishingIdeal_iff.mpr hg

theorem certificate {K : Type} [Field K] [NumberField K] (p : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    ∃ (h : MvPolynomial (Fin 2) K) (c : K)
      (u v w b d : MvPolynomial (Fin 2) K), h ≠ 0 ∧
      h = aeval ![X 0,(0 : MvPolynomial (Fin 2) K)] h ∧
      h = u*p + v*pderiv 0 p + w*pderiv 1 p ∧
      (1 : MvPolynomial (Fin 2) K) = b*h + d*aeval ![X 0,C c] p := by
  obtain ⟨f, c, hf, kill, avoid⟩ := mask p hp
  let L := AlgebraicClosure K
  let g := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f
  have hg : g ≠ 0 := fun e => MvPolynomial.transcendental_X K (0 : Fin 2) ⟨f, hf, e⟩
  have eg (z : Fin 2 → L) : aeval z g = Polynomial.aeval (z 0) f := by
    unfold g
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  let I := Ideal.span ({p,pderiv 0 p,pderiv 1 p} : Set (MvPolynomial (Fin 2) K))
  have van (z : Fin 2 → L) (hz : z ∈ zeroLocus L I) : aeval z g = 0 := by
    rw [eg]
    apply kill z (hz p (Ideal.subset_span (by simp)))
    intro i
    apply hz
    apply Ideal.subset_span
    fin_cases i <;> simp
  obtain ⟨n,hn⟩ := power_in I g van
  obtain ⟨u,t,ht,eq⟩ := Ideal.mem_span_insert.mp hn
  obtain ⟨v,w,hvw⟩ := Ideal.mem_span_pair.mp ht
  let r : MvPolynomial (Fin 2) K := aeval ![X 0,C c] p
  let J := Ideal.span ({g^n,r} : Set (MvPolynomial (Fin 2) K))
  have empty (z : Fin 2 → L) (hz : z ∈ zeroLocus L J) :
      aeval z (1 : MvPolynomial (Fin 2) K) = 0 := by
    have e := hz (g^n) (Ideal.subset_span (by simp))
    rw [map_pow, eg] at e
    have e' := hz r (Ideal.subset_span (by simp))
    have sub : (fun i => aeval z (![X 0,C c] i : MvPolynomial (Fin 2) K)) =
        ![z 0,algebraMap K L c] := by
      funext i
      fin_cases i <;> simp
    unfold r at e'
    rw [MvPolynomial.comp_aeval_apply, sub] at e'
    exact (avoid (z 0) (Classical.byContradiction fun h => pow_ne_zero n h e) e').elim
  obtain ⟨m,hm⟩ := power_in J 1 empty
  rw [one_pow] at hm
  obtain ⟨b,d,hbd⟩ := Ideal.mem_span_pair.mp hm
  refine ⟨g^n,c,u,v,w,b,d,pow_ne_zero n hg,?_,?_,hbd.symm⟩
  · unfold g
    rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X] <;> rfl
  · rw [eq, ← hvw, add_assoc]

end SmoothCertificate

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §§2–4, 53bd725dcc, paper/sections/classification.tex.
   We use MaskPrime.preserve and MaskPrime.shear_eval by @carl-joseph-lee,
   HighMaskIrreducible, sub_4fdc7d689a392ff850d34f43857d61d9.
   The chain rule and fibre specializations generalize our local drafts for HighMaskSmooth
   and SingleGenusOneBranch. The certificate supplies a Bézout
   identity ensuring that each deleted vertical fibre is finite. -/

namespace SmoothCertificate

open MvPolynomial
variable {K : Type} [Field K]

def locus (p : MvPolynomial (Fin 2) K) : Set (K × K) :=
  {z | aeval ![z.1,z.2] p = 0}

private abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K

private lemma fixed_eval {h : Plane K} (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    {L : Type} [Field L] [Algebra K L] (x y : L) :
    aeval ![x,y] h = aeval ![x,(0 : L)] h := by
  calc
    _ = aeval ![x,y] (aeval ![X 0,(0 : Plane K)] h) := congrArg (aeval ![x,y]) fixed
    _ = _ := by
      rw [MvPolynomial.comp_aeval_apply]
      have ha : (fun i => aeval ![x,y] (![X 0,(0 : Plane K)] i)) = ![x,(0 : L)] := by
        funext i
        fin_cases i <;> simp
      rw [ha]

private lemma safeAt {p h b d : Plane K} {c : K}
    (avoid : (1 : Plane K) = b*h + d*aeval ![X 0,C c] p)
    {L : Type} [Field L] [Algebra K L] (x : L)
    (hx : aeval ![x,(0 : L)] h = 0) : aeval ![x,algebraMap K L c] p ≠ 0 := by
  intro e
  have hc : (fun i => aeval ![x,(0 : L)] (![X 0,C c] i : Plane K)) =
      ![x,algebraMap K L c] := by
    funext i
    fin_cases i <;> simp
  have u := congrArg (aeval ![x,(0 : L)]) avoid
  rw [map_one, map_add, map_mul, map_mul, MvPolynomial.comp_aeval_apply, hc, hx,
    e, mul_zero, mul_zero, zero_add] at u
  exact one_ne_zero u

private lemma prime [NumberField K] {p h b d : Plane K} {c : K}
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (avoid : (1 : Plane K) = b*h + d*aeval ![X 0,C c] p) :
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (aeval ![X 0,C c+h*X 1] p)) := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have cast (r : Plane K) (x y : L) :
      aeval ![x,y] (MvPolynomial.map j r) = aeval ![x,y] r := by
    rw [aeval_eq_eval, eval_map, aeval_def]
  have nz : MvPolynomial.map j h ≠ 0 := by
    intro eq
    exact hn (map_injective j j.injective (eq.trans (map_zero _).symm))
  change Irreducible (MvPolynomial.map j (bind₁ ![X 0,C c+h*X 1] p))
  have g : (fun i => MvPolynomial.map j (![X 0,C c+h*X 1] i)) =
      ![X 0,C (j c) + MvPolynomial.map j h * X 1] := by
    funext i
    fin_cases i <;> simp
  rw [map_bind₁, g]
  refine MaskPrime.preserve (j c) (fun x : L => aeval ![x,(0 : L)] h)
    (fun x y => (cast h x y).trans (fixed_eval fixed x y)) nz hp ?_
  intro x hx
  rw [cast]
  exact safeAt avoid x hx

private lemma chain (g : Fin 2 → Plane K) (i : Fin 2) (p : Plane K) :
    pderiv i (bind₁ g p) =
      bind₁ g (pderiv 0 p) * pderiv i (g 0) +
      bind₁ g (pderiv 1 p) * pderiv i (g 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp, pderiv_X] <;> ring

private lemma regular {p h u v w : Plane K} {c : K}
    (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (sing : h = u*p + v*pderiv 0 p + w*pderiv 1 p) (x y : K)
    (hx : aeval ![x,(0 : K)] h ≠ 0)
    (hz : aeval ![x,c + aeval ![x,(0 : K)] h * y] p = 0) :
    ∃ i : Fin 2, aeval ![x,y] (pderiv i (aeval ![X 0,C c+h*X 1] p)) ≠ 0 := by
  let g : Fin 2 → Plane K := ![X 0,C c+h*X 1]
  let t := c + aeval ![x,(0 : K)] h * y
  have dh : pderiv 1 h = 0 := by
    calc
      _ = pderiv 1 (bind₁ ![X 0,(0 : Plane K)] h) := congrArg (pderiv 1) fixed
      _ = 0 := by rw [chain]; simp [pderiv_X]
  have ev (r : Plane K) : aeval ![x,y] (bind₁ g r) = aeval ![x,t] r := by
    exact (MaskPrime.shear_eval h c x y r).trans (by rw [fixed_eval fixed x y])
  by_contra bad
  have vanish (i : Fin 2) : aeval ![x,y] (pderiv i (bind₁ g p)) = 0 := by
    by_contra hi
    exact bad ⟨i, hi⟩
  have vy := vanish 1
  rw [chain, map_add, map_mul, map_mul, ev, ev] at vy
  have py : aeval ![x,t] (pderiv 1 p) = 0 := by
    apply (mul_eq_zero.mp (_ : aeval ![x,t] (pderiv 1 p) * aeval ![x,(0 : K)] h = 0)).resolve_right hx
    simpa [g, pderiv_mul, pderiv_X, dh, fixed_eval fixed x y] using vy
  have vx := vanish 0
  rw [chain, map_add, map_mul, map_mul, ev, ev, py, zero_mul, add_zero] at vx
  have px : aeval ![x,t] (pderiv 0 p) = 0 := by simpa [g] using vx
  have mask := congrArg (aeval ![x,t]) sing
  change aeval ![x,t] p = 0 at hz
  rw [fixed_eval fixed x t, map_add, map_add, map_mul, map_mul, map_mul, px, py, hz,
    mul_zero, mul_zero, mul_zero, zero_add, zero_add] at mask
  exact hx mask

private lemma deleted {p h : Plane K} {c : K}
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (avoid : ∀ x : K, aeval ![x,(0 : K)] h = 0 → aeval ![x,c] p ≠ 0) :
    {z ∈ locus p | aeval ![z.1,(0 : K)] h = 0}.Finite := by
  let H : Polynomial K := aeval ![Polynomial.X,(0 : Polynomial K)] h
  have hH {B : Type} [CommSemiring B] [Algebra K B] (x : B) :
      Polynomial.aeval x H = aeval ![x,(0 : B)] h := by
    unfold H
    rw [MvPolynomial.comp_aeval_apply]
    have hc : (fun i => Polynomial.aeval x (![Polynomial.X,(0 : Polynomial K)] i)) =
        ![x,(0 : B)] := by
      funext i
      fin_cases i <;> simp
    rw [hc]
  have nH : H ≠ 0 := by
    intro he
    apply hn
    exact fixed.trans ((hH (X 0 : Plane K)).symm.trans (by rw [he, map_zero]))
  let fibre (x : K) : Polynomial K := aeval ![Polynomial.C x,Polynomial.X] p
  have spec (x y : K) : Polynomial.aeval y (fibre x) = aeval ![x,y] p := by
    unfold fibre
    rw [MvPolynomial.comp_aeval_apply]
    have hc : (fun i => Polynomial.aeval y (![Polynomial.C x,Polynomial.X] i)) = ![x,y] := by
      funext i
      fin_cases i <;> simp
    rw [hc]
  have hf : (⋃ x ∈ H.rootSet K, Prod.mk x '' (fibre x).rootSet K).Finite :=
    (H.rootSet_finite K).biUnion fun x _ =>
      ((fibre x).rootSet_finite K).image (Prod.mk x)
  refine hf.subset ?_
  rintro ⟨x,y⟩ ⟨hp,hx⟩
  have nz : fibre x ≠ 0 := by
    intro he
    exact avoid x hx ((spec x c).symm.trans (by rw [he, map_zero]))
  exact Set.mem_iUnion₂.mpr ⟨x, Polynomial.mem_rootSet.mpr ⟨nH,(hH x).trans hx⟩, y,
    Polynomial.mem_rootSet.mpr ⟨nz,(spec x y).trans hp⟩, rfl⟩

theorem sound [NumberField K] (p h : MvPolynomial (Fin 2) K) (c : K)
    (u v w b d : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : MvPolynomial (Fin 2) K)] h)
    (sing : h = u*p + v*pderiv 0 p + w*pderiv 1 p)
    (avoid : (1 : MvPolynomial (Fin 2) K) = b*h + d*aeval ![X 0,C c] p) :
    let q := aeval ![X 0,C c+h*X 1] p
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) q) ∧
      (∀ z ∈ locus q, ∃ i : Fin 2, aeval ![z.1,z.2] (pderiv i q) ≠ 0) ∧
      ((locus p).Infinite ↔ (locus q).Infinite) := by
  intro q
  let m (x : K) := aeval ![x,(0 : K)] h
  have ha (x : K) (hx : m x = 0) : aeval ![x,c] p ≠ 0 := by
    simpa using safeAt avoid x hx
  have eq (x y : K) : aeval ![x,y] q = aeval ![x,c + m x * y] p :=
    (MaskPrime.shear_eval h c x y p).trans (by rw [fixed_eval fixed x y])
  have nz (x y : K) (hz : (x,y) ∈ locus q) : m x ≠ 0 := by
    intro hx
    change aeval ![x,y] q = 0 at hz
    rw [eq, hx, zero_mul, add_zero] at hz
    exact ha x hx hz
  refine ⟨prime hp hn fixed avoid, ?_, ?_⟩
  · rintro ⟨x,y⟩ hz
    exact regular fixed sing x y (nz x y hz) ((eq x y).symm.trans hz)
  constructor
  · intro inf fin
    apply inf
    refine ((fin.image (fun z => (z.1,c + m z.1 * z.2))).union (deleted hn fixed ha)).subset ?_
    rintro ⟨x,y⟩ hxy
    by_cases hx : m x = 0
    · exact Or.inr ⟨hxy,hx⟩
    have recov : c + m x * ((y-c)/m x) = y := by rw [mul_div_cancel₀ _ hx, add_sub_cancel]
    refine Or.inl ⟨(x,(y-c)/m x), ?_, Prod.ext rfl recov⟩
    change aeval ![x,(y-c)/m x] q = 0
    rw [eq, recov]
    exact hxy
  · intro inf fin
    apply inf
    refine (fin.image (fun z => (z.1,(z.2-c)/m z.1))).subset ?_
    rintro ⟨x,y⟩ hxy
    refine ⟨(x,c + m x * y), (eq x y).symm.trans hxy, Prod.ext rfl ?_⟩
    change (c + m x * y - c) / m x = y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (nz x y hxy)]

end SmoothCertificate

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number
   Fields and Finitely Generated Subrings, §4 (53bd725dcc).
   Verified goldbach.tech modules in lean/Conjectures/CenterManuscripts:
   FieldAnisotropicMerge.lean, sparse multiplication, scaling and their
   evaluation and computability laws (SHA-256
   bf5092a4412d561869c663cfcdc0dd94bd3d7fde521dc9536547719345f58f6d).
   FieldPowerCanonical.lean, FieldPowerCanonicalAux.foldC (SHA-256
   206afded3fb7327b113f1539a13fafb932600807d4b65eb4751bcdf83b34e1b7).
   We represent differentiation by repeating the decremented monomial. -/

namespace SmoothCertificate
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

private noncomputable def powerY (y : P) (n : ℕ) : P :=
  Nat.rec (motive := fun _ => P) [([1],0,0)] (fun _ r => times r y) n

private noncomputable def shearedY (h : P) (c : A) : P :=
  (c,0,0) :: times h [([1],0,1)]

noncomputable def shear (h : P) (c : A) (p : P) : P :=
  p.foldr (fun t r => times [(t.1,t.2.1,0)] (powerY (shearedY h c) t.2.2) ++ r) []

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

section ShearProgram
open Computable
open FieldAnisotropicMergeAux (timesC)
open FieldPowerCanonicalAux (foldC)

private theorem powerYC : Computable₂ powerY :=
  (Computable.nat_rec (h := fun u : P × ℕ => fun t : ℕ × P => times t.2 u.1)
    snd (const [([1],0,0)]) (timesC.comp (snd.comp snd) (fst.comp fst)).to₂).to₂

private theorem shearedYC : Computable₂ shearedY :=
  (list_cons.comp (snd.pair (const (0,0))) (timesC.comp fst (const [([1],0,1)]))).to₂

theorem shearC : Computable (fun t : P × A × P => shear t.1 t.2.1 t.2.2) := by
  have base : Computable (fun t : A × ℕ × ℕ => [(t.1,t.2.1,0)]) :=
    list_cons.comp (fst.pair ((fst.comp snd).pair (const 0))) (const [])
  have y : Computable (fun t : P × A × P => shearedY t.1 t.2.1) :=
    shearedYC.comp fst (fst.comp snd)
  have step : Computable₂ (fun u : P × A × P => fun v : (A × ℕ × ℕ) × P =>
      times [(v.1.1,v.1.2.1,0)] (powerY (shearedY u.1 u.2.1) v.1.2.2) ++ v.2) :=
    (list_append.comp (timesC.comp (base.comp (fst.comp snd))
      (powerYC.comp (y.comp fst) (snd.comp (snd.comp (fst.comp snd))))) (snd.comp snd)).to₂
  exact foldC (snd.comp snd) (const []) step

end ShearProgram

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

theorem H_scaleA (c : A) (p : P) : H a (scaleA c p) = C (val a c) * H a p := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_H, eval_H, eval_C, FieldAnisotropicMergeAux.eval_scaleA]
  rfl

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

private theorem val_unit : val a [1] = 1 := by
  simp [val, pol, List.zipIdx]

private theorem H_shearedY (h : P) (c : A) :
    H a (shearedY h c) = C (val a c) + H a h * X 1 := by
  rw [shearedY, H_cons, H_times]
  simp [H, val_unit]

private theorem H_powerY (y : P) (n : ℕ) : H a (powerY y n) = (H a y)^n := by
  induction n with
  | zero => simp [powerY, H, val_unit]
  | succ n ih =>
    change H a (times (powerY y n) y) = _
    rw [H_times, ih, pow_succ]

theorem H_shear (h : P) (c : A) (p : P) :
    H a (shear h c p) = MvPolynomial.aeval ![X 0, C (val a c) + H a h * X 1] (H a p) := by
  induction p with
  | nil => simp [shear, H]
  | cons t p ih =>
    change H a (times [(t.1,t.2.1,0)] (powerY (shearedY h c) t.2.2) ++ shear h c p) = _
    rw [H_append, H_times, H_powerY, H_shearedY, ih, H_cons a t p, map_add]
    congr 1
    simp [H]

end SmoothCertificate

/- For coded field elements we use the verified FieldSysCommon.val_onto
   from FieldSystemWitness. FieldWholePlaneTest tests identities by
   evaluation at all pairs over the (infinite) field. Both modules are in
   CGandGameEngineLearner/goldbach-proofs, lean/Conjectures/CenterManuscripts. -/
namespace SmoothCertificate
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
  simp only [Set.eq_univ_iff_forall,Set.mem_setOf_eq,List.mem_singleton,forall_eq]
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

theorem ontoH (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (H a) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,hv⟩ := FieldSysCommon.val_onto a ha x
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
end SmoothCertificate

namespace SmoothCertificate
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open Computable MvPolynomial
noncomputable section

abbrev Witness := A × List P
def partAt (s : Witness) (n : ℕ) := s.2.getD n ([] : P)

theorem partC (n : ℕ) : Computable (fun s => partAt s n) :=
  (Primrec.list_getD ([] : P)).to_comp.comp snd (const n)

def difference (f g : P) : P := f ++ scale (-1) g

def testCert (z : A × P → Bool) (t : A × P) (h : P) (c : A) (u v w b d : P) : Bool :=
  let p := t.2
  let expr := (times u p ++ times v (dx p)) ++ times w (dy p)
  let bez := times b h ++ times d (shear [] c p)
  (!z (t.1,h)) && (z (t.1,difference h (shear [] [] h)) &&
    (z (t.1,difference h expr) && z (t.1,difference [([1],0,0)] bez)))

def probe (z : A × P → Bool) (t : A × P) (s : Witness) : Bool :=
  testCert z t (partAt s 0) s.1 (partAt s 1) (partAt s 2) (partAt s 3) (partAt s 4) (partAt s 5)

private theorem probeAux {D : Type} [Primcodable D] {z : A × P → Bool} (cz : Computable z)
    {l c : D → A} {p h u v w b d : D → P}
    (cl : Computable l) (cp : Computable p) (ch : Computable h) (cc : Computable c)
    (cu : Computable u) (cv : Computable v) (cw : Computable w)
    (cb : Computable b) (cd : Computable d) :
    Computable (fun a : D => testCert z (l a,p a) (h a) (c a) (u a) (v a) (w a) (b a) (d a)) := by
  have ce := list_append.comp (list_append.comp (timesC.comp cu cp)
      (timesC.comp cv (dxC.comp cp))) (timesC.comp cw (dyC.comp cp))
  have cbz := list_append.comp (timesC.comp cb ch)
      (timesC.comp cd (shearC.comp ((const []).pair (cc.pair cp))))
  have diff {f g : D → P} (hf : Computable f) (hg : Computable g) :
      Computable (fun a => z (l a,difference (f a) (g a))) :=
    cz.comp (cl.pair (list_append.comp hf (scaleC.comp (const (-1)) hg)))
  have andC := Primrec.and.to_comp
  have comb := andC.comp (Primrec.not.to_comp.comp (cz.comp (cl.pair ch)))
    (andC.comp (diff ch (shearC.comp ((const []).pair ((const []).pair ch))))
      (andC.comp (diff ch ce) (diff (const [([1],0,0)]) cbz)))
  exact comb.of_eq fun _ => rfl

theorem probeC {z : A × P → Bool} (cz : Computable z) : Computable₂ (probe z) := by
  have pick (i : ℕ) : Computable (fun a : (A × P) × Witness => partAt a.2 i) :=
    (partC i).comp snd
  have cl : Computable (fun a : (A × P) × Witness => a.1.1) := fst.comp fst
  have cp : Computable (fun a : (A × P) × Witness => a.1.2) := snd.comp fst
  have cc : Computable (fun a : (A × P) × Witness => a.2.1) := fst.comp snd
  have cj := probeAux cz cl cp (pick 0) cc (pick 1) (pick 2) (pick 3) (pick 4) (pick 5)
  exact cj.to₂

theorem runSearch {z : A × P → Bool} (cz : Computable z) :
    ∃ f : A × P →. P, Partrec f ∧ ∀ (l : A) (p : P),
    (∃ s, probe z (l,p) s = true) → ∃ s, probe z (l,p) s = true ∧
      shear (partAt s 0) s.1 p ∈ f (l,p) := by
  obtain ⟨seek,cs,ss⟩ := FieldPowerCanonicalAux.search (probeC cz)
  let op := fun (t : A × P) (s : Witness) => shear (partAt s 0) s.1 t.2
  have co : Computable₂ op := (shearC.comp (((partC 0).comp snd).pair
        ((fst.comp snd).pair (snd.comp fst)))).to₂
  refine ⟨fun t => (seek t).map (op t),cs.map co,?_⟩
  intro l p hit
  obtain ⟨s,hm,ok⟩ := ss (l,p) hit
  exact ⟨s,ok,Part.mem_map (op (l,p)) hm⟩

private lemma evaluate_one {K : Type} [Field K] [NumberField K] (a : K) :
    H a [([1],0,0)] = 1 := by simp [H,val,pol,List.zipIdx]

theorem probe_spec {K : Type} [Field K] [NumberField K] (a : K) (l : A) (z : A × P → Bool)
    (hz : ∀ r, z (l,r) = true ↔ H a r = 0) (p h : P) (c : A) (u v w b d : P) :
    testCert z (l,p) h c u v w b d = true ↔
    H a h ≠ 0 ∧ H a h = aeval ![X 0, (0 : MvPolynomial (Fin 2) K)] (H a h) ∧
    H a h = H a u * H a p + H a v * pderiv 0 (H a p) + H a w * pderiv 1 (H a p) ∧
    (1 : MvPolynomial (Fin 2) K) =
      H a b * H a h + H a d * aeval ![X 0,C (val a c)] (H a p) := by
  have check (r s : P) : z (l,difference r s) = true ↔ H a r = H a s := by
    rw [hz,difference,H_append,H_scale,← sub_eq_add_neg,sub_eq_zero]
  have nz : (!z (l,h)) = true ↔ H a h ≠ 0 := by
    simpa using (not_congr (hz h))
  have n0 : H a [] = 0 := by simp [H]
  have v0 : val a [] = 0 := by simp [val,pol]
  simp only [testCert,Bool.and_eq_true,nz,check,H_shear,n0,v0,map_zero,zero_mul,add_zero,
    H_append,H_times,H_dx,H_dy,evaluate_one]
end
end SmoothCertificate

open SmoothCertificate Computable
set_option maxHeartbeats 500000 in

theorem FieldCurve.smooth : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; ∃ f : A × P →. P, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∃ q ∈ f (l,p), Abs a q ∧ Sm a q ∧ ((Z a p).Infinite ↔ (Z a q).Infinite)) := by
  classical
  intro A P pol valid val Z H Abs Sm
  obtain ⟨z,cz,sz⟩ := SmoothCertificate.identTest
  obtain ⟨alg,cg,success⟩ := SmoothCertificate.runSearch cz
  refine ⟨alg,cg,?_⟩
  intro K _ _ a l hl p hp
  have check := SmoothCertificate.probe_spec a l z (sz K a l hl) p
  have found : ∃ s, SmoothCertificate.probe z (l,p) s = true := by
    obtain ⟨h,c,u,v,w,b,d,cert⟩ := SmoothCertificate.certificate (H a p) hp
    have cover := SmoothCertificate.ontoH a hl.2
    obtain ⟨h',rfl⟩ := cover h
    obtain ⟨c',rfl⟩ := (show Function.Surjective (SmoothCertificate.val a) from FieldSysCommon.val_onto a hl.2) c
    obtain ⟨u',rfl⟩ := cover u
    obtain ⟨v',rfl⟩ := cover v
    obtain ⟨w',rfl⟩ := cover w
    obtain ⟨b',rfl⟩ := cover b
    obtain ⟨d',rfl⟩ := cover d
    exact ⟨(c',[h',u',v',w',b',d']),(check h' c' u' v' w' b' d').mpr cert⟩
  obtain ⟨s,ok,hm⟩ := success l p found
  let h := SmoothCertificate.partAt s 0
  let c := s.1
  let u := SmoothCertificate.partAt s 1
  let v := SmoothCertificate.partAt s 2
  let w := SmoothCertificate.partAt s 3
  let b := SmoothCertificate.partAt s 4
  let d := SmoothCertificate.partAt s 5
  obtain ⟨nz,fix,sing,avoid⟩ := (check h c u v w b d).mp ok
  have result := SmoothCertificate.sound (H a p) (H a h) (val a c) (H a u) (H a v) (H a w) (H a b)
    (H a d) hp nz fix sing avoid
  refine ⟨SmoothCertificate.shear h c p,hm,?_⟩
  have loci (r : P) : Z a r = SmoothCertificate.locus (SmoothCertificate.H a r) := by
    ext t
    change _ ↔ MvPolynomial.aeval ![t.1,t.2] (SmoothCertificate.H a r) = 0
    rw [SmoothCertificate.Hval]
    rfl
  change Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (SmoothCertificate.H a (SmoothCertificate.shear h c p))) ∧
    (∀ t ∈ Z a (SmoothCertificate.shear h c p), ∃ i : Fin 2,
      MvPolynomial.aeval ![t.1,t.2] (MvPolynomial.pderiv i (SmoothCertificate.H a (SmoothCertificate.shear h c p))) ≠ 0) ∧
    ((Z a p).Infinite ↔ (Z a (SmoothCertificate.shear h c p)).Infinite)
  rw [loci,loci,SmoothCertificate.H_shear]
  exact result
