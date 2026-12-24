import Mathlib
import Conjectures.CenterManuscripts.FieldParamNormalize
import Conjectures.CenterManuscripts.FieldParamUnique
import Conjectures.CenterManuscripts.FieldParamDescent
import Conjectures.CenterManuscripts.FieldParamInfinite
import Conjectures.CenterManuscripts.IntegralSplitExceptions

/- SPDX-License-Identifier: Apache-2.0 -/

/-!
Rational open cover for genus-zero plane curves over number fields.

Follows Section 6 of Taoyu Zhu, Hilbert Tenth Problem in Two Variables:
Number Fields and Finitely Generated Subrings (53bd725dcc).
Reuses verified Goldbach modules FieldParamNormalize, FieldParamUnique,
FieldParamDescent, FieldParamInfinite, FieldBoundedRootTable,
FieldSystemVerification, and IntegralSplitExceptions.
-/

namespace RatCoverGeom

open MvPolynomial IntermediateField

noncomputable section

lemma irred_of_map {K : Type} [Field K] (p : MvPolynomial (Fin 2) K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    Irreducible p := by
  let f := algebraMap K (AlgebraicClosure K)
  have reflect (q : MvPolynomial (Fin 2) K) (hq : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨h₁, h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hq
    rw [coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C, coeff_map, ← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma plane_kernel {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (z : Fin 2 → RatFunc K) (hz : aeval z p = 0)
    (htr : ¬ (IsAlgebraic K (z 0) ∧ IsAlgebraic K (z 1)))
    (q : MvPolynomial (Fin 2) K) (hq : aeval z q = 0) : p ∣ q := by
  let I := RingHom.ker (aeval z : MvPolynomial (Fin 2) K →ₐ[K] RatFunc K)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hi.ne_top
  have hlt : I < M := by
    refine lt_of_le_of_ne hle ?_
    intro he
    have hmax : I.IsMaximal := he ▸ hm
    let _ : Field (MvPolynomial (Fin 2) K ⧸ I) := Ideal.Quotient.field I
    have hfin : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) := by
      apply (Module.finite_iff_krullDimLE_zero K _).mpr
      apply Ring.krullDimLE_zero_iff.mpr
      intro Q hQ
      exact Ideal.IsMaximal.eq_of_le (Ideal.bot_isMaximal) hQ.ne_top bot_le ▸ Ideal.bot_isMaximal
    let lift : (MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] RatFunc K :=
      Ideal.Quotient.liftₐ I (aeval z) (fun _ ha => RingHom.mem_ker.mp ha)
    have halg (i : Fin 2) : IsAlgebraic K (z i) := by
      have ha : IsAlgebraic K (Ideal.Quotient.mk I (X i)) := Algebra.IsAlgebraic.isAlgebraic _
      have hmap : lift (Ideal.Quotient.mk I (X i)) = z i := by
        change aeval z (X i) = z i
        simp
      rw [← hmap]
      exact ha.algHom lift
    exact htr ⟨halg 0, halg 1⟩
  have hEq : I = Ideal.span {p} :=
    PointedGenerator.curve_ideal hp hi (RingHom.mem_ker.mpr hz) hm.isPrime hlt
  have hmem : q ∈ Ideal.span ({p} : Set (MvPolynomial (Fin 2) K)) :=
    hEq ▸ RingHom.mem_ker.mpr hq
  exact Ideal.mem_span_singleton.mp hmem

theorem eliminants_pair {K : Type} [Field K] [NumberField K]
    (p d : MvPolynomial (Fin 2) K) (hp : Irreducible p) (hd : ¬ p ∣ d) (j : Fin 2) :
    ∃ g : Polynomial ℤ, g ≠ 0 ∧ ∃ u v : MvPolynomial (Fin 2) K,
      u * p + v * d = Polynomial.aeval (X j : MvPolynomial (Fin 2) K) g := by
  let I := Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K))
  let π := Ideal.Quotient.mk I
  have hfin : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) := by
    apply (Module.finite_iff_krullDimLE_zero K _).mpr
    apply Ring.krullDimLE_zero_iff.mpr
    intro Q hQ
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    have hQ' : (Ideal.comap π Q).IsPrime := Ideal.comap_isPrime _ _
    have hM' : (Ideal.comap π M).IsPrime := Ideal.comap_isPrime _ _
    have hsub (J : Ideal (MvPolynomial (Fin 2) K ⧸ I)) : I ≤ Ideal.comap π J := by
      intro x hx
      exact Ideal.mem_comap.mpr
        (by rw [show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact zero_mem J)
    have heq : Ideal.comap π Q = Ideal.comap π M := by
      by_contra hne
      have hlt : Ideal.comap π Q < Ideal.comap π M := lt_of_le_of_ne (Ideal.comap_mono hle) hne
      have hpQ : p ∈ Ideal.comap π Q := hsub Q (Ideal.subset_span (by simp))
      have hdQ : d ∈ Ideal.comap π Q := hsub Q (Ideal.subset_span (by simp))
      have hc := PointedGenerator.curve_ideal hp hQ' hpQ hM' hlt
      exact hd (Ideal.mem_span_singleton.mp (hc ▸ hdQ))
    have hMQ : M ≤ Q := by
      have hm := Ideal.map_mono (f := π) heq.ge
      rwa [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective,
        Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective] at hm
    rwa [le_antisymm hle hMQ]
  let πZ := Ideal.Quotient.mkₐ ℤ I
  have hak : IsAlgebraic K (πZ (X j)) := Algebra.IsAlgebraic.isAlgebraic _
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨g, hg, he⟩ := (hak.restrictScalars ℚ).restrictScalars ℤ
  refine ⟨g, hg, Ideal.mem_span_pair.mp ?_⟩
  rw [Polynomial.aeval_algHom_apply] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem birational_param {K : Type} [Field K] [NumberField K]
    (h : MvPolynomial (Fin 2) K)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h))
    (hPar : ∃ x y : RatFunc (AlgebraicClosure K),
      MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y))
    (u : Fin 2 → K) (hu : MvPolynomial.aeval u h = 0)
    (i : Fin 2) (hi : MvPolynomial.aeval u (MvPolynomial.pderiv i h) ≠ 0) :
    ∃ z : Fin 2 → RatFunc K,
      MvPolynomial.aeval z h = 0 ∧
      IntermediateField.adjoin K (Set.range z) = ⊤ ∧
      ¬ (IsAlgebraic K (z 0) ∧ IsAlgebraic K (z 1)) := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hPar' : ∃ y : Fin 2 → RatFunc (AlgebraicClosure K),
      MvPolynomial.aeval y (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure K) (y 0) ∧ IsAlgebraic (AlgebraicClosure K) (y 1)) := by
    obtain ⟨x, y, hxy, htr⟩ := hPar
    exact ⟨![x, y], hxy, htr⟩
  obtain ⟨x₀, hx₀⟩ :=
    Conjectures.CenterManuscripts.FieldParamNormalize K h hAbs u i j hij hu hi hPar'
  have huniq : ∃! x : Fin 2 → RatFunc (AlgebraicClosure K),
      (MvPolynomial.aeval x (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) = 0 ∧
      IntermediateField.adjoin (AlgebraicClosure K) (Set.range x) = ⊤ ∧
      (∀ a, (x a).denom.eval 0 ≠ 0 ∧
        (x a).num.eval 0 = algebraMap K (AlgebraicClosure K) (u a) * (x a).denom.eval 0) ∧
      (Polynomial.X : Polynomial (AlgebraicClosure K)) ^ 3 ∣
        (x j).num - (Polynomial.C (algebraMap K (AlgebraicClosure K) (u j)) + Polynomial.X) * (x j).denom) :=
    ⟨x₀, hx₀, fun y hy =>
      (Conjectures.CenterManuscripts.FieldParamUnique K h hAbs u i j hij hu hi x₀ y hx₀ hy).symm⟩
  obtain ⟨w, hw, htrw⟩ := Conjectures.CenterManuscripts.FieldParamDescent K h u j huniq
  let E := IntermediateField.adjoin K (Set.range w)
  have hwmem (k : Fin 2) : w k ∈ E := IntermediateField.subset_adjoin K _ ⟨k, rfl⟩
  have hE : E ≠ ⊥ := by
    intro he
    have halg (k : Fin 2) : IsAlgebraic K (w k) := by
      have hm := hwmem k
      rw [he, IntermediateField.mem_bot] at hm
      obtain ⟨c, hc⟩ := hm
      exact hc ▸ isAlgebraic_algebraMap c
    exact htrw ⟨halg 0, halg 1⟩
  let e := RatFunc.Luroth.algEquiv hE
  let g : RatFunc K →ₐ[K] RatFunc K := E.val.comp e.toAlgHom
  let z : Fin 2 → RatFunc K := fun k => e.symm ⟨w k, hwmem k⟩
  have gz (k : Fin 2) : g (z k) = w k := by
    change (e (e.symm ⟨w k, hwmem k⟩)).val = _
    rw [e.apply_symm_apply]
  refine ⟨z, ?_, ?_, ?_⟩
  · apply g.injective
    change g _ = g 0
    rw [comp_aeval_apply, map_zero, show (fun k => g (z k)) = w from funext gz]
    exact hw
  · apply top_unique
    intro r _
    have hm : g r ∈ E := (e r).property
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff K w _).mp hm
    apply (IntermediateField.mem_adjoin_range_iff K z r).mpr
    refine ⟨p, q, g.injective ?_⟩
    change g r = g (aeval z p / aeval z q)
    rw [map_div₀]
    change g r = g (aeval z p) / g (aeval z q)
    rw [comp_aeval_apply, comp_aeval_apply, show (fun k => g (z k)) = w from funext gz, hpq]
  · rintro ⟨h0, h1⟩
    exact htrw ⟨gz 0 ▸ h0.algHom g, gz 1 ▸ h1.algHom g⟩

end

end RatCoverGeom

namespace RatCoverPoly

open MvPolynomial Computable
open FieldAnisotropicMergeAux (times scale timesC scaleC)

abbrev A := SplitCert.A
abbrev P := SplitCert.P
abbrev UPol := List A
abbrev Chart := P × P × List P

def oneP : P := [([1], 0, 0)]
def varX : P := [([1], 1, 0)]
def varY : P := [([1], 0, 1)]
def subP (p q : P) : P := p ++ scale (-1) q
def shiftX (p : P) : P := p.map fun t => (t.1, t.2.1 + 1, t.2.2)
def toP (u : UPol) : P := u.foldr (fun c r => (c, 0, 0) :: shiftX r) []
def deg (f : P) : ℕ := f.foldr (fun t r => max (t.2.1 + t.2.2) r) 0
def powP (p : P) (n : ℕ) : P := Nat.rec oneP (fun _ r => times r p) n
def substTerm (n₀ n₁ d : P) (m : ℕ) (t : A × ℕ × ℕ) : P :=
  times [(t.1, 0, 0)]
    (times (powP n₀ t.2.1) (times (powP n₁ t.2.2) (powP d (m - (t.2.1 + t.2.2)))))
def substHom (f n₀ n₁ d : P) (m : ℕ) : P :=
  f.foldr (fun t r => substTerm n₀ n₁ d m t ++ r) []
def hom1 (p pA pB : P) : P := substHom p pA [] pB (deg p)

def onlyX (p : P) : Prop := ∀ t ∈ p, t.2.2 = 0

section Computability

lemma subPC : Computable₂ subP :=
  (list_append.comp fst (scaleC.comp (const (-1)) snd)).to₂

lemma shiftXP : Primrec shiftX :=
  Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 1)).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂

lemma toPP : Primrec toP := by
  have step : Primrec₂ (fun _ : UPol => fun t : A × P => (t.1, 0, 0) :: shiftX t.2) :=
    (Primrec.list_cons.comp
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.const (0, 0)))
      (shiftXP.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : P)) step

lemma toPC : Computable toP := toPP.to_comp

lemma maxP : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq fun p => by
    simp [max_def]

lemma degP : Primrec deg := by
  have step : Primrec₂ (fun _ : P => fun t : (A × ℕ × ℕ) × ℕ =>
      max (t.1.2.1 + t.1.2.2) t.2) :=
    (maxP.comp
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) step

lemma degC : Computable deg := degP.to_comp

lemma powPC : Computable₂ powP :=
  Computable.nat_rec snd (const oneP)
    (timesC.comp (snd.comp snd) (fst.comp fst)).to₂

lemma substHomC {D : Type} [Primcodable D]
    {f n₀ n₁ d : D → P} {m : D → ℕ}
    (cf : Computable f) (c0 : Computable n₀) (c1 : Computable n₁)
    (cd : Computable d) (cm : Computable m) :
    Computable (fun x => substHom (f x) (n₀ x) (n₁ x) (d x) (m x)) := by
  have hterm : Computable₂ (fun (x : D) (t : A × ℕ × ℕ) =>
      substTerm (n₀ x) (n₁ x) (d x) (m x) t) := by
    have ca : Computable (fun p : D × (A × ℕ × ℕ) => p.2.1) := fst.comp snd
    have ci : Computable (fun p : D × (A × ℕ × ℕ) => p.2.2.1) := fst.comp (snd.comp snd)
    have cj : Computable (fun p : D × (A × ℕ × ℕ) => p.2.2.2) := snd.comp (snd.comp snd)
    have cconst : Computable (fun p : D × (A × ℕ × ℕ) => [(p.2.1, 0, 0)]) :=
      list_cons.comp (ca.pair (const ((0 : ℕ), (0 : ℕ)))) (const ([] : P))
    have cp0 := powPC.comp (c0.comp fst) ci
    have cp1 := powPC.comp (c1.comp fst) cj
    have crem := Primrec.nat_sub.to_comp.comp (cm.comp fst) (Primrec.nat_add.to_comp.comp ci cj)
    have cpd := powPC.comp (cd.comp fst) crem
    exact (timesC.comp cconst (timesC.comp cp0 (timesC.comp cp1 cpd))).to₂
  have hstep : Computable₂ (fun (x : D) (tr : (A × ℕ × ℕ) × P) =>
      substTerm (n₀ x) (n₁ x) (d x) (m x) tr.1 ++ tr.2) :=
    (list_append.comp (hterm.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  exact FieldSysCommon.foldC cf (const ([] : P)) hstep

lemma hom1C {D : Type} [Primcodable D] {p pA pB : D → P}
    (cp : Computable p) (cA : Computable pA) (cB : Computable pB) :
    Computable (fun x => hom1 (p x) (pA x) (pB x)) :=
  substHomC cp cA (const ([] : P)) cB (degC.comp cp)

end Computability

section Algebra

noncomputable section

variable {K : Type} [Field K] [NumberField K] (a : K)

private lemma list_mul_sum {R : Type} [Semiring R] (c : R) (l : List R) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

def unipol : UPol → Polynomial K
  | [] => 0
  | c :: cs => Polynomial.C (SplitCert.val a c) + Polynomial.X * unipol cs

def proj0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, 0]

lemma H_oneP : SplitCert.H a oneP = 1 := by
  simp [oneP, SplitCert.H, SplitCert.val, SplitCert.pol, List.zipIdx]

lemma H_varX : SplitCert.H a varX = X 0 := by
  simp [varX, SplitCert.H, SplitCert.val, SplitCert.pol, List.zipIdx]

lemma H_varY : SplitCert.H a varY = X 1 := by
  simp [varY, SplitCert.H, SplitCert.val, SplitCert.pol, List.zipIdx]

lemma H_subP (p q : P) : SplitCert.H a (subP p q) = SplitCert.H a p - SplitCert.H a q := by
  rw [subP, SplitCert.H_append, SplitCert.H_scale, sub_eq_add_neg]

lemma H_shiftX (p : P) : SplitCert.H a (shiftX p) = SplitCert.H a p * X 0 := by
  induction p with
  | nil => simp [shiftX, SplitCert.H]
  | cons t p ih =>
    change SplitCert.H a ((t.1, t.2.1 + 1, t.2.2) :: shiftX p) = _
    simp only [SplitCert.H, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

lemma H_toP (u : UPol) :
    SplitCert.H a (toP u) = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (unipol a u) := by
  induction u with
  | nil => simp [toP, unipol, SplitCert.H]
  | cons c cs ih =>
    change SplitCert.H a ((c, 0, 0) :: shiftX (toP cs)) = _
    have hcons : SplitCert.H a ((c, 0, 0) :: shiftX (toP cs)) =
        C (SplitCert.val a c) + SplitCert.H a (shiftX (toP cs)) := by
      simp [SplitCert.H]
    rw [hcons, H_shiftX, ih, unipol, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [algebraMap_eq]
    ring

lemma onto_unipol (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (unipol a) := by
  intro f
  have haux : ∀ n : ℕ, ∀ g : Polynomial K, g.natDegree ≤ n → ∃ u, unipol a u = g := by
    intro n
    induction n with
    | zero =>
      intro g hg
      obtain ⟨c, hc⟩ := SplitCert.valCover a ha (g.coeff 0)
      refine ⟨[c], ?_⟩
      simp only [unipol, mul_zero, add_zero, hc]
      exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hg)).symm
    | succ n ih =>
      intro g hg
      have hdiv : g.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      obtain ⟨cs, hcs⟩ := ih g.divX hdiv
      obtain ⟨c, hc⟩ := SplitCert.valCover a ha (g.coeff 0)
      refine ⟨c :: cs, ?_⟩
      simp only [unipol, hc, hcs]
      rw [mul_comm, add_comm, Polynomial.divX_mul_X_add]
  exact haux f.natDegree f le_rfl

lemma H_powP (p : P) (n : ℕ) : SplitCert.H a (powP p n) = (SplitCert.H a p) ^ n := by
  induction n with
  | zero => simp [powP, H_oneP]
  | succ n ih =>
    change SplitCert.H a (times (powP p n) p) = _
    rw [SplitCert.H_times, ih, pow_succ]

lemma le_deg {f : P} {t : A × ℕ × ℕ} (ht : t ∈ f) : t.2.1 + t.2.2 ≤ deg f := by
  induction f with
  | nil => cases ht
  | cons x xs ih =>
    simp only [deg, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

lemma le_maxDeg (gs : List P) {g : P} (hg : g ∈ gs) :
    deg g ≤ gs.foldr (fun x r => max (deg x) r) 0 := by
  induction gs with
  | nil => cases hg
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

lemma H_substTerm (n₀ n₁ d : P) (m : ℕ) (t : A × ℕ × ℕ) :
    SplitCert.H a (substTerm n₀ n₁ d m t) =
      C (SplitCert.val a t.1) * (SplitCert.H a n₀) ^ t.2.1 *
        (SplitCert.H a n₁) ^ t.2.2 * (SplitCert.H a d) ^ (m - (t.2.1 + t.2.2)) := by
  unfold substTerm
  rw [SplitCert.H_times, SplitCert.H_times, SplitCert.H_times, H_powP, H_powP, H_powP]
  have hc : SplitCert.H a [(t.1, 0, 0)] = C (SplitCert.val a t.1) := by simp [SplitCert.H]
  rw [hc]
  ring

lemma H_substHom (f n₀ n₁ d : P) (m : ℕ) :
    SplitCert.H a (substHom f n₀ n₁ d m) =
      (f.map fun t => C (SplitCert.val a t.1) * (SplitCert.H a n₀) ^ t.2.1 *
        (SplitCert.H a n₁) ^ t.2.2 * (SplitCert.H a d) ^ (m - (t.2.1 + t.2.2))).sum := by
  induction f with
  | nil => simp [substHom, SplitCert.H]
  | cons t f ih =>
    change SplitCert.H a (substTerm n₀ n₁ d m t ++ substHom f n₀ n₁ d m) = _
    rw [SplitCert.H_append, H_substTerm, ih]
    simp

lemma aeval_substHom {E : Type} [Field E] [Algebra K E]
    (Φ : MvPolynomial (Fin 2) K →ₐ[K] E)
    (f n₀ n₁ d : P) {m : ℕ} (hm : deg f ≤ m) (hd : Φ (SplitCert.H a d) ≠ 0) :
    Φ (SplitCert.H a (substHom f n₀ n₁ d m)) =
      (Φ (SplitCert.H a d)) ^ m *
        MvPolynomial.aeval ![Φ (SplitCert.H a n₀) / Φ (SplitCert.H a d),
          Φ (SplitCert.H a n₁) / Φ (SplitCert.H a d)] (SplitCert.H a f) := by
  have hRHS : MvPolynomial.aeval ![Φ (SplitCert.H a n₀) / Φ (SplitCert.H a d),
      Φ (SplitCert.H a n₁) / Φ (SplitCert.H a d)] (SplitCert.H a f) =
      (f.map fun t => algebraMap K E (SplitCert.val a t.1) *
        (Φ (SplitCert.H a n₀) / Φ (SplitCert.H a d)) ^ t.2.1 *
        (Φ (SplitCert.H a n₁) / Φ (SplitCert.H a d)) ^ t.2.2).sum := by
    simp [SplitCert.H, map_list_sum, Function.comp_def]
  rw [H_substHom, map_list_sum, hRHS, list_mul_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hle : t.2.1 + t.2.2 ≤ m := (le_deg ht).trans hm
  simp only [Function.comp_apply, map_mul, map_pow, div_pow]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hpow : (Φ (SplitCert.H a d)) ^ m =
      (Φ (SplitCert.H a d)) ^ t.2.1 * (Φ (SplitCert.H a d)) ^ t.2.2 *
        (Φ (SplitCert.H a d)) ^ (m - (t.2.1 + t.2.2)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hle]
  have hd1 : (Φ (SplitCert.H a d)) ^ t.2.1 ≠ 0 := pow_ne_zero _ hd
  have hd2 : (Φ (SplitCert.H a d)) ^ t.2.2 ≠ 0 := pow_ne_zero _ hd
  rw [hpow]
  field_simp [hd1, hd2]

lemma aeval_hom1 {E : Type} [Field E] [Algebra K E]
    (Φ : MvPolynomial (Fin 2) K →ₐ[K] E) (p pA pB : P) (hB : Φ (SplitCert.H a pB) ≠ 0) :
    Φ (SplitCert.H a (hom1 p pA pB)) =
      (Φ (SplitCert.H a pB)) ^ (deg p) *
        MvPolynomial.aeval ![Φ (SplitCert.H a pA) / Φ (SplitCert.H a pB), 0] (SplitCert.H a p) := by
  have h0 : Φ (SplitCert.H a []) = 0 := by simp [SplitCert.H]
  simpa [hom1, h0] using aeval_substHom a Φ p pA [] pB le_rfl hB

lemma H_substHom_mul (f n₀ n₁ d N₀ N₁ D : P) (w : MvPolynomial (Fin 2) K)
    {m : ℕ} (hm : deg f ≤ m)
    (h0 : SplitCert.H a N₀ = SplitCert.H a n₀ * w)
    (h1 : SplitCert.H a N₁ = SplitCert.H a n₁ * w)
    (hd : SplitCert.H a D = SplitCert.H a d * w) :
    SplitCert.H a (substHom f N₀ N₁ D m) = w ^ m * SplitCert.H a (substHom f n₀ n₁ d m) := by
  rw [H_substHom, H_substHom, list_mul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hle : t.2.1 + t.2.2 ≤ m := (le_deg ht).trans hm
  simp only [Function.comp_apply, h0, h1, hd, mul_pow]
  have hw : w ^ m = w ^ t.2.1 * w ^ t.2.2 * w ^ (m - (t.2.1 + t.2.2)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hle]
  rw [hw]
  ring

lemma onlyX_nil : onlyX [] := fun _ h => by cases h

lemma onlyX_oneP : onlyX oneP := by
  intro t ht
  simp [oneP] at ht
  rcases ht with rfl
  rfl

lemma onlyX_varX : onlyX varX := by
  intro t ht
  simp [varX] at ht
  rcases ht with rfl
  rfl

lemma onlyX_append {p q : P} (hp : onlyX p) (hq : onlyX q) : onlyX (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

lemma onlyX_shiftX {p : P} (hp : onlyX p) : onlyX (shiftX p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

lemma onlyX_toP (u : UPol) : onlyX (toP u) := by
  induction u with
  | nil => exact onlyX_nil
  | cons c cs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · rfl
    · exact onlyX_shiftX ih t h

lemma onlyX_scale (c : ℚ) {p : P} (hp : onlyX p) : onlyX (scale c p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

lemma onlyX_shift {p : P} (hp : onlyX p) : onlyX (FieldAnisotropicMergeAux.shift p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

lemma onlyX_scaleA (v : A) {p : P} (hp : onlyX p) :
    onlyX (FieldAnisotropicMergeAux.scaleA v p) := by
  induction v with
  | nil => exact onlyX_nil
  | cons c v ih =>
    exact onlyX_append (onlyX_scale c hp) (onlyX_shift ih)

lemma onlyX_bump {i : ℕ × ℕ} (hi : i.2 = 0) {p : P} (hp : onlyX p) :
    onlyX (FieldAnisotropicMergeAux.bump i p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simp [hi, hp s hs]

lemma onlyX_times {p q : P} (hp : onlyX p) (hq : onlyX q) : onlyX (times p q) := by
  induction p with
  | nil => exact onlyX_nil
  | cons t p ih =>
    exact onlyX_append (onlyX_bump (hp t (List.mem_cons_self ..)) (onlyX_scaleA t.1 hq))
      (ih fun s hs => hp s (List.mem_cons_of_mem _ hs))

lemma onlyX_subP {p q : P} (hp : onlyX p) (hq : onlyX q) : onlyX (subP p q) :=
  onlyX_append hp (onlyX_scale (-1) hq)

lemma onlyX_powP {p : P} (hp : onlyX p) (n : ℕ) : onlyX (powP p n) := by
  induction n with
  | zero => exact onlyX_oneP
  | succ n ih => exact onlyX_times ih hp

lemma onlyX_substHom (f : P) {n₀ n₁ d : P} (h0 : onlyX n₀) (h1 : onlyX n₁) (hd : onlyX d)
    (m : ℕ) : onlyX (substHom f n₀ n₁ d m) := by
  induction f with
  | nil => exact onlyX_nil
  | cons t f ih =>
    apply onlyX_append _ ih
    have hc : onlyX [(t.1, 0, 0)] := by intro s hs; simp at hs; rcases hs with rfl; rfl
    exact onlyX_times hc
      (onlyX_times (onlyX_powP h0 _) (onlyX_times (onlyX_powP h1 _) (onlyX_powP hd _)))

lemma H_eq_aeval_proj0 {p : P} (hp : onlyX p) :
    SplitCert.H a p = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (proj0 (SplitCert.H a p)) := by
  induction p with
  | nil => simp [SplitCert.H]
  | cons t p ih =>
    have ht0 : t.2.2 = 0 := hp t (List.mem_cons_self ..)
    have hrest : onlyX p := fun s hs => hp s (List.mem_cons_of_mem _ hs)
    simp only [SplitCert.H, List.map_cons, List.sum_cons, ht0, pow_zero, mul_one, map_add] at ih ⊢
    congr 1
    · simp only [proj0, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
    · exact ih hrest

omit [NumberField K] in
lemma proj0_aeval_X0 (q : Polynomial K) :
    proj0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) q) = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp [proj0, ← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq]

omit [NumberField K] in
lemma aeval_ratFunc_aeval_X0 (q : Polynomial K) :
    MvPolynomial.aeval ![RatFunc.X, (0 : RatFunc K)]
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) q) =
      algebraMap (Polynomial K) (RatFunc K) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_X]

lemma H_eq_zero_of_aeval_ratFunc {p : P} (hp : onlyX p)
    (h0 : MvPolynomial.aeval ![RatFunc.X, (0 : RatFunc K)] (SplitCert.H a p) = 0) :
    SplitCert.H a p = 0 := by
  rw [H_eq_aeval_proj0 a hp] at h0 ⊢
  rw [aeval_ratFunc_aeval_X0] at h0
  have hq : proj0 (SplitCert.H a p) = 0 :=
    RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)
  rw [hq, map_zero]

lemma H_ux (l : List ℤ) :
    SplitCert.H a (SplitBound.ux l) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (SplitBound.poly l) :=
  SplitBound.Hux a l

lemma H_uy (l : List ℤ) :
    SplitCert.H a (SplitBound.uy l) =
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) (SplitBound.poly l) :=
  SplitBound.Huy a l

end

end Algebra

end RatCoverPoly

namespace RatCoverCert

open MvPolynomial Computable RatCoverPoly
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open FieldSysCommon (mapC allC)

-- Compact certificate layout with small product depth for fast Primcodable synthesis:
-- s.1     = (ex, ey) : List ℤ × List ℤ
-- s.2.1.1 = us : List UPol, where [uD, uN0, uN1, uM_0, ...]
-- s.2.1.2 = ps : List P,    where [pA, pB, pSq, pSb, pQ1, pQ2, u0, v0, u1, v1]
-- s.2.2   = (kq, kb) : ℕ × ℕ
abbrev Cert := (List ℤ × List ℤ) × (List UPol × List P) × (ℕ × ℕ)
abbrev Out := P × P × P × List P × List (A × A)

def eqZ (z : A × P → Bool) (l : A) (p q : P) : Bool := z (l, subP p q)

def checkPull (z : A × P → Bool) (l : A) (q : P) (gs : List P)
    (us : List UPol) : Bool :=
  let pD := toP (us.getD 0 [])
  let pN0 := toP (us.getD 1 [])
  let pN1 := toP (us.getD 2 [])
  (List.range gs.length).all fun i =>
    let g := gs.getD i []
    let uM := us.getD (3 + i) []
    eqZ z l
      (times (powP pD (deg q + 1)) (substHom g pN0 pN1 pD (deg g)))
      (times (times (toP uM) (powP pD (deg g))) (substHom q pN0 pN1 pD (deg q)))

def checkSmooth (z : A × P → Bool) (inp : A × Chart) (s : Cert) : Bool :=
  let l := inp.1
  let f := inp.2.1
  let q := inp.2.2.1
  let gs := inp.2.2.2
  let ex := s.1.1
  let ey := s.1.2
  let us := s.2.1.1
  let ps := s.2.1.2
  let kq := s.2.2.1
  let kb := s.2.2.2
  let pD := toP (us.getD 0 [])
  let pN0 := toP (us.getD 1 [])
  let pN1 := toP (us.getD 2 [])
  let pA := ps.getD 0 []
  let pB := ps.getD 1 []
  let pSq := ps.getD 2 []
  let pSb := ps.getD 3 []
  let pQ1 := ps.getD 4 []
  let pQ2 := ps.getD 5 []
  let u0 := ps.getD 6 []
  let v0 := ps.getD 7 []
  let u1 := ps.getD 8 []
  let v1 := ps.getD 9 []
  let bad := times pB (hom1 pD pA pB)
  !z (l, pD) &&
  z (l, substHom f pN0 pN1 pD (deg f)) &&
  eqZ z l (times (substHom q pN0 pN1 pD (deg q)) pSq) (powP pD kq) &&
  checkPull z l q gs us &&
  eqZ z l (times (substHom pB pN0 pN1 pD (deg pB)) pSb) (powP pD kb) &&
  eqZ z l
    (times (powP pD (deg pB)) (substHom pA pN0 pN1 pD (deg pA)))
    (times (times varX (powP pD (deg pA))) (substHom pB pN0 pN1 pD (deg pB))) &&
  eqZ z l
    (subP (times (powP pB (deg pD)) (hom1 pN0 pA pB))
      (times (times varX (powP pB (deg pN0))) (hom1 pD pA pB)))
    (times pQ1 f) &&
  eqZ z l
    (subP (times (powP pB (deg pD)) (hom1 pN1 pA pB))
      (times (times varY (powP pB (deg pN1))) (hom1 pD pA pB)))
    (times pQ2 f) &&
  RootC.nz ex &&
  RootC.nz ey &&
  eqZ z l (times u0 f ++ times v0 bad) (SplitBound.ux ex) &&
  eqZ z l (times u1 f ++ times v1 bad) (SplitBound.uy ey)

section ProgramComputability

private lemma eqZC {D : Type} [Primcodable D] {z : A × P → Bool} (cz : Computable z)
    {l : D → A} {p q : D → P} (cl : Computable l) (cp : Computable p) (cq : Computable q) :
    Computable (fun d => eqZ z (l d) (p d) (q d)) :=
  cz.comp (cl.pair (subPC.comp cp cq))

private lemma substSelfC {D : Type} [Primcodable D] {g n0 n1 d : D → P}
    (cg : Computable g) (c0 : Computable n0) (c1 : Computable n1) (cd : Computable d) :
    Computable (fun x => substHom (g x) (n0 x) (n1 x) (d x) (deg (g x))) :=
  substHomC cg c0 c1 cd (degC.comp cg)

private lemma andC {D : Type} [Primcodable D] {a b : D → Bool}
    (ca : Computable a) (cb : Computable b) : Computable (fun d => a d && b d) :=
  Primrec.and.to_comp.comp ca cb

set_option maxHeartbeats 1200000 in
lemma checkSmoothC {z : A × P → Bool} (cz : Computable z) : Computable₂ (checkSmooth z) := by
  let D := (A × Chart) × Cert
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have cf : Computable (fun d : D => d.1.2.1) := fst.comp (snd.comp fst)
  have cq : Computable (fun d : D => d.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have cgs : Computable (fun d : D => d.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have cex : Computable (fun d : D => d.2.1.1) := fst.comp (fst.comp snd)
  have cey : Computable (fun d : D => d.2.1.2) := snd.comp (fst.comp snd)
  have cus : Computable (fun d : D => d.2.2.1.1) := fst.comp (fst.comp (snd.comp snd))
  have cps : Computable (fun d : D => d.2.2.1.2) := snd.comp (fst.comp (snd.comp snd))
  have ckq : Computable (fun d : D => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have ckb : Computable (fun d : D => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have getU (k : ℕ) : Computable (fun d : D => d.2.2.1.1.getD k []) :=
    (Primrec.list_getD ([] : UPol)).to_comp.comp cus (const k)
  have getP (k : ℕ) : Computable (fun d : D => d.2.2.1.2.getD k []) :=
    (Primrec.list_getD ([] : P)).to_comp.comp cps (const k)
  have cpD := toPC.comp (getU 0)
  have cpN0 := toPC.comp (getU 1)
  have cpN1 := toPC.comp (getU 2)
  have cpA := getP 0
  have cpB := getP 1
  have cpSq := getP 2
  have cpSb := getP 3
  have cpQ1 := getP 4
  have cpQ2 := getP 5
  have cu0 := getP 6
  have cv0 := getP 7
  have cu1 := getP 8
  have cv1 := getP 9
  have chD := hom1C cpD cpA cpB
  have chN0 := hom1C cpN0 cpA cpB
  have chN1 := hom1C cpN1 cpA cpB
  have cbad := timesC.comp cpB chD
  have c1 := Primrec.not.to_comp.comp (cz.comp (cl.pair cpD))
  have c2 := cz.comp (cl.pair (substSelfC cf cpN0 cpN1 cpD))
  have c3 := eqZC cz cl (timesC.comp (substSelfC cq cpN0 cpN1 cpD) cpSq) (powPC.comp cpD ckq)
  have cpull : Computable (fun d : D =>
      checkPull z d.1.1 d.1.2.2.1 d.1.2.2.2 d.2.2.1.1) := by
    have cstep : Computable₂ (fun (d : D) (i : ℕ) =>
        let pD := toP (d.2.2.1.1.getD 0 [])
        let pN0 := toP (d.2.2.1.1.getD 1 [])
        let pN1 := toP (d.2.2.1.1.getD 2 [])
        let g := d.1.2.2.2.getD i []
        let uM := d.2.2.1.1.getD (3 + i) []
        eqZ z d.1.1
          (times (powP pD (deg d.1.2.2.1 + 1)) (substHom g pN0 pN1 pD (deg g)))
          (times (times (toP uM) (powP pD (deg g)))
            (substHom d.1.2.2.1 pN0 pN1 pD (deg d.1.2.2.1)))) := by
      have pfst : Computable (fun x : D × ℕ => x.1) := fst
      have psnd : Computable (fun x : D × ℕ => x.2) := snd
      have cg : Computable (fun x : D × ℕ => x.1.1.2.2.2.getD x.2 []) :=
        (Primrec.list_getD ([] : P)).to_comp.comp (cgs.comp pfst) psnd
      have cuM : Computable (fun x : D × ℕ => x.1.2.2.1.1.getD (3 + x.2) []) :=
        (Primrec.list_getD ([] : UPol)).to_comp.comp (cus.comp pfst)
          (Primrec.nat_add.to_comp.comp (const (3 : ℕ)) psnd)
      have cpD' := cpD.comp pfst
      have cpN0' := cpN0.comp pfst
      have cpN1' := cpN1.comp pfst
      have cq' := cq.comp pfst
      have cLHS := timesC.comp
        (powPC.comp cpD' (Primrec.nat_add.to_comp.comp (degC.comp cq') (const (1 : ℕ))))
        (substSelfC cg cpN0' cpN1' cpD')
      have cRHS := timesC.comp
        (timesC.comp (toPC.comp cuM) (powPC.comp cpD' (degC.comp cg)))
        (substSelfC cq' cpN0' cpN1' cpD')
      exact (eqZC cz (cl.comp pfst) cLHS cRHS).to₂
    exact allC (Primrec.list_range.to_comp.comp (list_length.comp cgs)) cstep
  have c5 := eqZC cz cl (timesC.comp (substSelfC cpB cpN0 cpN1 cpD) cpSb) (powPC.comp cpD ckb)
  have c6 := eqZC cz cl
    (timesC.comp (powPC.comp cpD (degC.comp cpB)) (substSelfC cpA cpN0 cpN1 cpD))
    (timesC.comp (timesC.comp (const varX) (powPC.comp cpD (degC.comp cpA)))
      (substSelfC cpB cpN0 cpN1 cpD))
  have c7 := eqZC cz cl
    (subPC.comp
      (timesC.comp (powPC.comp cpB (degC.comp cpD)) chN0)
      (timesC.comp (timesC.comp (const varX) (powPC.comp cpB (degC.comp cpN0))) chD))
    (timesC.comp cpQ1 cf)
  have c8 := eqZC cz cl
    (subPC.comp
      (timesC.comp (powPC.comp cpB (degC.comp cpD)) chN1)
      (timesC.comp (timesC.comp (const varY) (powPC.comp cpB (degC.comp cpN1))) chD))
    (timesC.comp cpQ2 cf)
  have c9 := RootC.nzP.to_comp.comp cex
  have c10 := RootC.nzP.to_comp.comp cey
  have c11 := eqZC cz cl
    (list_append.comp (timesC.comp cu0 cf) (timesC.comp cv0 cbad))
    (SplitBound.uxC.comp cex)
  have c12 := eqZC cz cl
    (list_append.comp (timesC.comp cu1 cf) (timesC.comp cv1 cbad))
    (SplitBound.uyC.comp cey)
  exact (andC (andC (andC (andC (andC (andC (andC (andC (andC (andC (andC
    c1 c2) c3) cpull) c5) c6) c7) c8) c9) c10) c11) c12).to₂

private lemma squareP : Primrec (fun l : List A => l ×ˢ l) := by
  open Primrec in
    exact list_flatMap Primrec.id
      (list_map Primrec.fst ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

def buildOut (gs : List P) (us : List UPol) (w : List A) : Out :=
  (toP (us.getD 0 []), toP (us.getD 1 []), toP (us.getD 2 []),
    (List.range gs.length).map (fun i => toP (us.getD (3 + i) [])), w ×ˢ w)

def branchSing (table : A × ℕ →. List A) (seekSing : A × P →. SplitCert.W)
    (inp : A × Chart) : Part Out :=
  ((seekSing (inp.1, inp.2.1)).bind fun s => table (inp.1, SplitCert.budget s)).map
    fun w => ([], [], [], [], w ×ˢ w)

def branchSmooth (table : A × ℕ →. List A) (seekSmooth : A × Chart →. Cert)
    (inp : A × Chart) : Part Out :=
  (seekSmooth inp).bind fun s =>
    (table (inp.1, SplitBound.bound s.1.1 + SplitBound.bound s.1.2)).map
      fun w => buildOut inp.2.2.2 s.2.1.1 w

def prog (hSmooth : A × P →. Option (A × A)) (table : A × ℕ →. List A)
    (seekSing : A × P →. SplitCert.W) (seekSmooth : A × Chart →. Cert)
    (inp : A × Chart) : Part Out :=
  (hSmooth (inp.1, inp.2.1)).bind fun opt =>
    cond opt.isSome (branchSmooth table seekSmooth inp) (branchSing table seekSing inp)

lemma branchSingP {table : A × ℕ →. List A} {seekSing : A × P →. SplitCert.W}
    (ct : Partrec table) (cs : Partrec seekSing) : Partrec (branchSing table seekSing) := by
  have h1 : Partrec (fun inp : A × Chart => seekSing (inp.1, inp.2.1)) :=
    cs.comp (fst.pair (fst.comp snd))
  have h2 : Partrec (fun inp : A × Chart =>
      (seekSing (inp.1, inp.2.1)).bind fun s => table (inp.1, SplitCert.budget s)) :=
    h1.bind (ct.comp ((fst.comp fst).pair (SplitCert.budgetC.comp snd))).to₂
  have hout : Computable (fun w : List A => (([] : P), ([] : P), ([] : P), ([] : List P), w ×ˢ w)) :=
    (const []).pair ((const []).pair ((const []).pair ((const []).pair squareP.to_comp)))
  exact h2.map (hout.comp snd).to₂

set_option maxHeartbeats 800000 in
lemma branchSmoothP {table : A × ℕ →. List A} {seekSmooth : A × Chart →. Cert}
    (ct : Partrec table) (cs : Partrec seekSmooth) : Partrec (branchSmooth table seekSmooth) := by
  have htab : Partrec₂ (fun (inp : A × Chart) (s : Cert) =>
      table (inp.1, SplitBound.bound s.1.1 + SplitBound.bound s.1.2)) :=
    (ct.comp ((fst.comp fst).pair
      (Primrec.nat_add.to_comp.comp
        (SplitBound.boundC.comp (fst.comp (fst.comp snd)))
        (SplitBound.boundC.comp (snd.comp (fst.comp snd)))))).to₂
  have hmap : Computable₂ (fun (p : (A × Chart) × Cert) (w : List A) =>
      buildOut p.1.2.2.2 p.2.2.1.1 w) := by
    let Q := ((A × Chart) × Cert) × List A
    have cgs : Computable (fun q : Q => q.1.1.2.2.2) :=
      snd.comp (snd.comp (snd.comp (fst.comp fst)))
    have cus : Computable (fun q : Q => q.1.2.2.1.1) :=
      fst.comp (fst.comp (snd.comp (snd.comp fst)))
    have getU (k : ℕ) : Computable (fun q : Q => q.1.2.2.1.1.getD k []) :=
      (Primrec.list_getD ([] : UPol)).to_comp.comp cus (const k)
    have cD := toPC.comp (getU 0)
    have cN0 := toPC.comp (getU 1)
    have cN1 := toPC.comp (getU 2)
    have cMs : Computable (fun q : Q =>
        (List.range q.1.1.2.2.2.length).map (fun i => toP (q.1.2.2.1.1.getD (3 + i) []))) :=
      mapC (Primrec.list_range.to_comp.comp (list_length.comp cgs))
        (toPC.comp ((Primrec.list_getD ([] : UPol)).to_comp.comp
          (cus.comp fst) (Primrec.nat_add.to_comp.comp (const (3 : ℕ)) snd))).to₂
    have csq : Computable (fun q : Q => q.2 ×ˢ q.2) := squareP.to_comp.comp snd
    exact (cD.pair (cN0.pair (cN1.pair (cMs.pair csq)))).to₂
  exact cs.bind (htab.map hmap).to₂

lemma progP {hSmooth : A × P →. Option (A × A)} {table : A × ℕ →. List A}
    {seekSing : A × P →. SplitCert.W} {seekSmooth : A × Chart →. Cert}
    (ch : Partrec hSmooth) (ct : Partrec table)
    (cs1 : Partrec seekSing) (cs2 : Partrec seekSmooth) :
    Partrec (prog hSmooth table seekSing seekSmooth) := by
  have hcall : Partrec (fun inp : A × Chart => hSmooth (inp.1, inp.2.1)) :=
    ch.comp (fst.pair (fst.comp snd))
  have hbody : Partrec₂ (fun (inp : A × Chart) (opt : Option (A × A)) =>
      cond opt.isSome (branchSmooth table seekSmooth inp) (branchSing table seekSing inp)) :=
    (Partrec.cond (Primrec.option_isSome.to_comp.comp snd)
      ((branchSmoothP ct cs2).comp fst)
      ((branchSingP ct cs1).comp fst)).to₂
  exact hcall.bind hbody

end ProgramComputability

section Correctness

noncomputable section

private lemma pull_poly_id {K : Type} [Field K] {d q_num b_num g_num : Polynomial K} {M dq dg : ℕ}
    (hM : dg ≤ M) :
    let W := d ^ M * q_num * b_num
    (d * W) ^ (dq + 1) * (W ^ dg * g_num) =
      (d ^ (dq + 1) * d ^ (M - dg) * b_num * g_num) * (d * W) ^ dg * (W ^ dq * q_num) := by
  intro W
  have hpowM : d ^ (M - dg) * d ^ dg = d ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  calc (d * W) ^ (dq + 1) * (W ^ dg * g_num)
      = d ^ (dq + 1) * W * W ^ dq * W ^ dg * g_num := by ring
    _ = d ^ (dq + 1) * (d ^ M * q_num * b_num) * W ^ dq * W ^ dg * g_num := rfl
    _ = d ^ (dq + 1) * (d ^ (M - dg) * d ^ dg * q_num * b_num) * W ^ dq * W ^ dg * g_num := by
        rw [hpowM]
    _ = (d ^ (dq + 1) * d ^ (M - dg) * b_num * g_num) * (d * W) ^ dg * (W ^ dq * q_num) := by
        ring

variable {K : Type} [Field K] [NumberField K] (a : K)

private lemma eqZ_iff (z : A × P → Bool) (l : A)
    (test : ∀ p, z (l, p) = true ↔ SplitCert.H a p = 0) (p q : P) :
    eqZ z l p q = true ↔ SplitCert.H a p = SplitCert.H a q := by
  rw [eqZ, test, H_subP, sub_eq_zero]

private lemma ev_eq_aeval (u1 u2 : K) (p : P) :
    (p.map (fun t => SplitCert.val a t.1 * u1 ^ t.2.1 * u2 ^ t.2.2)).sum =
      MvPolynomial.aeval ![u1, u2] (SplitCert.H a p) :=
  (SplitCert.Hval a p (u1, u2)).symm

set_option maxHeartbeats 1000000 in
theorem completeSmooth (z : A × P → Bool) (l : A)
    (test : ∀ p, z (l, p) = true ↔ SplitCert.H a p = 0)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (c : Chart)
    (hfin : ({u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) = 0} ∩
      {u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.2.1) = 0}).Finite)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a c.1)))
    (hPar : ∃ x y : RatFunc (AlgebraicClosure K),
      MvPolynomial.aeval ![x, y]
        (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a c.1)) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y))
    (u : Fin 2 → K) (hu : MvPolynomial.aeval u (SplitCert.H a c.1) = 0)
    (i : Fin 2) (hi : MvPolynomial.aeval u (MvPolynomial.pderiv i (SplitCert.H a c.1)) ≠ 0) :
    ∃ s : Cert, checkSmooth z (l, c) s = true := by
  classical
  let f := c.1
  let q := c.2.1
  let gs := c.2.2
  have hIrred : Irreducible (SplitCert.H a f) := RatCoverGeom.irred_of_map _ hAbs
  obtain ⟨ζ, hζf, hζgen, hζtr⟩ := RatCoverGeom.birational_param _ hAbs hPar u hu i hi
  let d : Polynomial K := (ζ 0).denom * (ζ 1).denom
  let n₀ : Polynomial K := (ζ 0).num * (ζ 1).denom
  let n₁ : Polynomial K := (ζ 1).num * (ζ 0).denom
  have hd_ne : d ≠ 0 := mul_ne_zero (ζ 0).denom_ne_zero (ζ 1).denom_ne_zero
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hιd : ι d ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
  have hζ0 : ζ 0 = ι n₀ / ι d := by
    have h0 := (ζ 0).num_div_denom
    have hd1 : ι (ζ 1).denom ≠ 0 := RatFunc.algebraMap_ne_zero (ζ 1).denom_ne_zero
    simp only [n₀, d, ι, map_mul]
    rw [mul_div_mul_right _ _ hd1, h0]
  have hζ1 : ζ 1 = ι n₁ / ι d := by
    have h1 := (ζ 1).num_div_denom
    have hd0 : ι (ζ 0).denom ≠ 0 := RatFunc.algebraMap_ne_zero (ζ 0).denom_ne_zero
    simp only [n₁, d, ι, map_mul]
    rw [mul_comm (algebraMap _ _ (ζ 0).denom), mul_div_mul_right _ _ hd0, h1]
  have hζq : MvPolynomial.aeval ζ (SplitCert.H a q) ≠ 0 := by
    intro hq0
    have hdvd : SplitCert.H a f ∣ SplitCert.H a q :=
      RatCoverGeom.plane_kernel _ hIrred ζ hζf hζtr _ hq0
    have hinf := Conjectures.CenterManuscripts.FieldParamInfinite K (SplitCert.H a f) ⟨ζ, hζf, hζtr⟩
    apply hinf
    refine hfin.subset ?_
    intro pt hpt
    refine ⟨hpt, ?_⟩
    obtain ⟨r, hr⟩ := hdvd
    change MvPolynomial.aeval ![pt.1, pt.2] (SplitCert.H a q) = 0
    rw [hr, map_mul, hpt, zero_mul]
  have hxmem : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin K (Set.range ζ) := by
    rw [hζgen]; trivial
  obtain ⟨polyA, polyB, hAB⟩ := (IntermediateField.mem_adjoin_range_iff K ζ RatFunc.X).mp hxmem
  have hζB : MvPolynomial.aeval ζ polyB ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hAB
    exact RatFunc.X_ne_zero hAB
  have hζA_eq : MvPolynomial.aeval ζ polyA = RatFunc.X * MvPolynomial.aeval ζ polyB :=
    ((eq_div_iff hζB).mp hAB).symm
  obtain ⟨pA, hpA⟩ := SplitCert.ontoH a ha polyA
  obtain ⟨pB, hpB⟩ := SplitCert.ontoH a ha polyB
  obtain ⟨un0, hun0⟩ := onto_unipol a ha n₀
  obtain ⟨un1, hun1⟩ := onto_unipol a ha n₁
  obtain ⟨ud, hud⟩ := onto_unipol a ha d
  let pn0 := toP un0
  let pn1 := toP un1
  let pd := toP ud
  have hH_pn0 : SplitCert.H a pn0 = Polynomial.aeval (X 0) n₀ := by rw [H_toP, hun0]
  have hH_pn1 : SplitCert.H a pn1 = Polynomial.aeval (X 0) n₁ := by rw [H_toP, hun1]
  have hH_pd : SplitCert.H a pd = Polynomial.aeval (X 0) d := by rw [H_toP, hud]
  let ΦT : MvPolynomial (Fin 2) K →ₐ[K] RatFunc K := MvPolynomial.aeval ![RatFunc.X, 0]
  have hΦT_pd : ΦT (SplitCert.H a pd) = ι d := by rw [hH_pd]; exact aeval_ratFunc_aeval_X0 d
  have hΦT_pn0 : ΦT (SplitCert.H a pn0) = ι n₀ := by rw [hH_pn0]; exact aeval_ratFunc_aeval_X0 n₀
  have hΦT_pn1 : ΦT (SplitCert.H a pn1) = ι n₁ := by rw [hH_pn1]; exact aeval_ratFunc_aeval_X0 n₁
  have hvec : ![ΦT (SplitCert.H a pn0) / ΦT (SplitCert.H a pd),
      ΦT (SplitCert.H a pn1) / ΦT (SplitCert.H a pd)] = ζ := by
    funext k
    fin_cases k
    · simp [hΦT_pn0, hΦT_pd, hζ0]
    · simp [hΦT_pn1, hΦT_pd, hζ1]
  let q_num : Polynomial K := proj0 (SplitCert.H a (substHom q pn0 pn1 pd (deg q)))
  let b_num : Polynomial K := proj0 (SplitCert.H a (substHom pB pn0 pn1 pd (deg pB)))
  have hq_onlyX : onlyX (substHom q pn0 pn1 pd (deg q)) :=
    onlyX_substHom q (onlyX_toP un0) (onlyX_toP un1) (onlyX_toP ud) (deg q)
  have hb_onlyX : onlyX (substHom pB pn0 pn1 pd (deg pB)) :=
    onlyX_substHom pB (onlyX_toP un0) (onlyX_toP un1) (onlyX_toP ud) (deg pB)
  have hq_num_H : SplitCert.H a (substHom q pn0 pn1 pd (deg q)) = Polynomial.aeval (X 0) q_num :=
    H_eq_aeval_proj0 a hq_onlyX
  have hb_num_H : SplitCert.H a (substHom pB pn0 pn1 pd (deg pB)) = Polynomial.aeval (X 0) b_num :=
    H_eq_aeval_proj0 a hb_onlyX
  have hq_ne : q_num ≠ 0 := by
    intro h0
    have h1 := aeval_substHom a ΦT q pn0 pn1 pd le_rfl (hΦT_pd ▸ hιd)
    rw [hq_num_H, h0, map_zero, map_zero, hvec, hΦT_pd] at h1
    exact mul_ne_zero (pow_ne_zero _ hιd) hζq h1.symm
  have hb_ne : b_num ≠ 0 := by
    intro h0
    have h1 := aeval_substHom a ΦT pB pn0 pn1 pd le_rfl (hΦT_pd ▸ hιd)
    rw [hb_num_H, h0, map_zero, map_zero, hvec, hΦT_pd, hpB] at h1
    exact mul_ne_zero (pow_ne_zero _ hιd) hζB h1.symm
  let M : ℕ := gs.foldr (fun g r => max (deg g) r) 0
  let W : Polynomial K := d ^ M * q_num * b_num
  have hW_ne : W ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero M hd_ne) hq_ne) hb_ne
  have hdW_ne : d * W ≠ 0 := mul_ne_zero hd_ne hW_ne
  obtain ⟨uD, huD⟩ := onto_unipol a ha (d * W)
  obtain ⟨uN0, huN0⟩ := onto_unipol a ha (n₀ * W)
  obtain ⟨uN1, huN1⟩ := onto_unipol a ha (n₁ * W)
  let pD := toP uD
  let pN0 := toP uN0
  let pN1 := toP uN1
  let wM : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0) W
  have hH_pD : SplitCert.H a pD = Polynomial.aeval (X 0) (d * W) := by rw [H_toP, huD]
  have hH_pN0 : SplitCert.H a pN0 = Polynomial.aeval (X 0) (n₀ * W) := by rw [H_toP, huN0]
  have hH_pN1 : SplitCert.H a pN1 = Polynomial.aeval (X 0) (n₁ * W) := by rw [H_toP, huN1]
  have hH_pD_mul : SplitCert.H a pD = SplitCert.H a pd * wM := by
    rw [hH_pD, hH_pd, map_mul]
  have hH_pN0_mul : SplitCert.H a pN0 = SplitCert.H a pn0 * wM := by
    rw [hH_pN0, hH_pn0, map_mul]
  have hH_pN1_mul : SplitCert.H a pN1 = SplitCert.H a pn1 * wM := by
    rw [hH_pN1, hH_pn1, map_mul]
  have hΦT_pD : ΦT (SplitCert.H a pD) = ι (d * W) := by rw [hH_pD]; exact aeval_ratFunc_aeval_X0 _
  have hΦT_pN0 : ΦT (SplitCert.H a pN0) = ι (n₀ * W) := by rw [hH_pN0]; exact aeval_ratFunc_aeval_X0 _
  have hΦT_pN1 : ΦT (SplitCert.H a pN1) = ι (n₁ * W) := by rw [hH_pN1]; exact aeval_ratFunc_aeval_X0 _
  have hιdW : ι (d * W) ≠ 0 := RatFunc.algebraMap_ne_zero hdW_ne
  have hιW : ι W ≠ 0 := RatFunc.algebraMap_ne_zero hW_ne
  have hvecW : ![ΦT (SplitCert.H a pN0) / ΦT (SplitCert.H a pD),
      ΦT (SplitCert.H a pN1) / ΦT (SplitCert.H a pD)] = ζ := by
    funext k
    fin_cases k
    · simp only [hΦT_pN0, hΦT_pD, ι, map_mul, mul_div_mul_right _ _ hιW]
      exact hζ0.symm
    · simp only [hΦT_pN1, hΦT_pD, ι, map_mul, mul_div_mul_right _ _ hιW]
      exact hζ1.symm
  have hc1 : SplitCert.H a pD ≠ 0 := by
    intro h0
    apply hdW_ne
    have := congrArg proj0 h0
    rwa [hH_pD, proj0_aeval_X0, map_zero] at this
  have hc2 : SplitCert.H a (substHom f pN0 pN1 pD (deg f)) = 0 := by
    apply H_eq_zero_of_aeval_ratFunc a
      (onlyX_substHom f (onlyX_toP uN0) (onlyX_toP uN1) (onlyX_toP uD) _)
    change ΦT (SplitCert.H a (substHom f pN0 pN1 pD (deg f))) = 0
    rw [aeval_substHom a ΦT f pN0 pN1 pD le_rfl (hΦT_pD ▸ hιdW), hvecW, hζf, mul_zero]
  obtain ⟨uSq, huSq⟩ := onto_unipol a ha (d ^ (deg q + 1) * (d ^ M * b_num))
  let pSq := toP uSq
  have hc3 : SplitCert.H a (times (substHom q pN0 pN1 pD (deg q)) pSq) =
      SplitCert.H a (powP pD (deg q + 1)) := by
    rw [SplitCert.H_times, H_powP, H_substHom_mul a q pn0 pn1 pd pN0 pN1 pD wM le_rfl
      hH_pN0_mul hH_pN1_mul hH_pD_mul, hq_num_H, H_toP, huSq, hH_pD]
    change Polynomial.aeval (X 0) W ^ deg q * Polynomial.aeval (X 0) q_num *
        Polynomial.aeval (X 0) (d ^ (deg q + 1) * (d ^ M * b_num)) =
      Polynomial.aeval (X 0) (d * W) ^ (deg q + 1)
    rw [← map_pow, ← map_mul, ← map_mul, ← map_pow]
    exact congrArg (Polynomial.aeval (X 0)) (by dsimp only [W]; ring)
  let mkM (g : P) : UPol :=
    Classical.choose (onto_unipol a ha
      (d ^ (deg q + 1) * d ^ (M - deg g) * b_num *
        proj0 (SplitCert.H a (substHom g pn0 pn1 pd (deg g)))))
  let us : List UPol := uD :: uN0 :: uN1 :: gs.map mkM
  have hc4_pull : ∀ i < gs.length,
      SplitCert.H a (times (powP pD (deg q + 1))
        (substHom (gs.getD i []) pN0 pN1 pD (deg (gs.getD i [])))) =
      SplitCert.H a (times (times (toP (us.getD (3 + i) [])) (powP pD (deg (gs.getD i []))))
        (substHom q pN0 pN1 pD (deg q))) := by
    intro i hi
    have hgi : gs.getD i [] = gs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hMi : us.getD (3 + i) [] = mkM gs[i] := by
      have h3 : 3 + i = i + 3 := Nat.add_comm 3 i
      rw [h3]
      simp [us, List.getD_eq_getElem?_getD, hi]
    rw [hgi, hMi]
    set g := gs[i]
    have hgM : deg g ≤ M := le_maxDeg gs (List.getElem_mem hi)
    let g_num := proj0 (SplitCert.H a (substHom g pn0 pn1 pd (deg g)))
    have hg_onlyX : onlyX (substHom g pn0 pn1 pd (deg g)) :=
      onlyX_substHom g (onlyX_toP un0) (onlyX_toP un1) (onlyX_toP ud) (deg g)
    have hg_num_H : SplitCert.H a (substHom g pn0 pn1 pd (deg g)) = Polynomial.aeval (X 0) g_num :=
      H_eq_aeval_proj0 a hg_onlyX
    have hmk : unipol a (mkM g) = d ^ (deg q + 1) * d ^ (M - deg g) * b_num * g_num :=
      Classical.choose_spec (onto_unipol a ha _)
    rw [SplitCert.H_times, SplitCert.H_times, SplitCert.H_times, H_powP, H_powP,
      H_substHom_mul a g pn0 pn1 pd pN0 pN1 pD wM le_rfl hH_pN0_mul hH_pN1_mul hH_pD_mul,
      H_substHom_mul a q pn0 pn1 pd pN0 pN1 pD wM le_rfl hH_pN0_mul hH_pN1_mul hH_pD_mul,
      hg_num_H, hq_num_H, H_toP a (mkM g), hmk, hH_pD]
    change Polynomial.aeval (X 0) (d * W) ^ (deg q + 1) *
        (Polynomial.aeval (X 0) W ^ deg g * Polynomial.aeval (X 0) g_num) =
      Polynomial.aeval (X 0) (d ^ (deg q + 1) * d ^ (M - deg g) * b_num * g_num) *
        Polynomial.aeval (X 0) (d * W) ^ deg g *
        (Polynomial.aeval (X 0) W ^ deg q * Polynomial.aeval (X 0) q_num)
    simp only [← map_pow, ← map_mul]
    exact congrArg (Polynomial.aeval (X 0)) (pull_poly_id hgM)
  obtain ⟨uSb, huSb⟩ := onto_unipol a ha (d ^ (deg pB + 1) * (d ^ M * q_num))
  let pSb := toP uSb
  have hc5 : SplitCert.H a (times (substHom pB pN0 pN1 pD (deg pB)) pSb) =
      SplitCert.H a (powP pD (deg pB + 1)) := by
    rw [SplitCert.H_times, H_powP, H_substHom_mul a pB pn0 pn1 pd pN0 pN1 pD wM le_rfl
      hH_pN0_mul hH_pN1_mul hH_pD_mul, hb_num_H, H_toP, huSb, hH_pD]
    change Polynomial.aeval (X 0) W ^ deg pB * Polynomial.aeval (X 0) b_num *
        Polynomial.aeval (X 0) (d ^ (deg pB + 1) * (d ^ M * q_num)) =
      Polynomial.aeval (X 0) (d * W) ^ (deg pB + 1)
    rw [← map_pow, ← map_mul, ← map_mul, ← map_pow]
    exact congrArg (Polynomial.aeval (X 0)) (by dsimp only [W]; ring)
  have hc6 : SplitCert.H a (times (powP pD (deg pB)) (substHom pA pN0 pN1 pD (deg pA))) =
      SplitCert.H a (times (times varX (powP pD (deg pA))) (substHom pB pN0 pN1 pD (deg pB))) := by
    rw [← sub_eq_zero, ← H_subP]
    apply H_eq_zero_of_aeval_ratFunc a
      (onlyX_subP
        (onlyX_times (onlyX_powP (onlyX_toP uD) _)
          (onlyX_substHom pA (onlyX_toP uN0) (onlyX_toP uN1) (onlyX_toP uD) _))
        (onlyX_times (onlyX_times onlyX_varX (onlyX_powP (onlyX_toP uD) _))
          (onlyX_substHom pB (onlyX_toP uN0) (onlyX_toP uN1) (onlyX_toP uD) _)))
    change ΦT (SplitCert.H a _) = 0
    rw [H_subP, map_sub, SplitCert.H_times, SplitCert.H_times, SplitCert.H_times,
      H_powP, H_powP, H_varX, map_mul, map_mul, map_mul, map_pow, map_pow,
      aeval_substHom a ΦT pA pN0 pN1 pD le_rfl (hΦT_pD ▸ hιdW),
      aeval_substHom a ΦT pB pN0 pN1 pD le_rfl (hΦT_pD ▸ hιdW),
      hvecW, hpA, hpB, hζA_eq]
    have hX : ΦT (X 0) = RatFunc.X := by simp [ΦT]
    rw [hX]
    ring
  let Φζ : MvPolynomial (Fin 2) K →ₐ[K] RatFunc K := MvPolynomial.aeval ζ
  have hΦζ_B : Φζ (SplitCert.H a pB) ≠ 0 := by simpa [Φζ, hpB] using hζB
  have hΦζ_AB : Φζ (SplitCert.H a pA) / Φζ (SplitCert.H a pB) = RatFunc.X := by
    simpa [Φζ, hpA, hpB] using hAB.symm
  have hR0_zero : Φζ (SplitCert.H a (subP (times (powP pB (deg pD)) (hom1 pN0 pA pB))
      (times (times varX (powP pB (deg pN0))) (hom1 pD pA pB)))) = 0 := by
    rw [H_subP, map_sub, SplitCert.H_times, SplitCert.H_times, SplitCert.H_times,
      H_powP, H_powP, H_varX, map_mul, map_mul, map_mul, map_pow, map_pow,
      aeval_hom1 a Φζ pN0 pA pB hΦζ_B, aeval_hom1 a Φζ pD pA pB hΦζ_B, hΦζ_AB]
    have hX0 : Φζ (X 0) = ζ 0 := by simp [Φζ]
    change Φζ (SplitCert.H a pB) ^ deg pD * (Φζ (SplitCert.H a pB) ^ deg pN0 * ΦT (SplitCert.H a pN0)) -
      Φζ (X 0) * Φζ (SplitCert.H a pB) ^ deg pN0 *
        (Φζ (SplitCert.H a pB) ^ deg pD * ΦT (SplitCert.H a pD)) = 0
    rw [hX0, hΦT_pN0, hΦT_pD, hζ0]
    have hmul : ι (n₀ * W) = (ι n₀ / ι d) * ι (d * W) := by
      rw [map_mul ι n₀ W, map_mul ι d W, ← mul_assoc, div_mul_cancel₀ _ hιd]
    rw [hmul]
    ring
  have hR1_zero : Φζ (SplitCert.H a (subP (times (powP pB (deg pD)) (hom1 pN1 pA pB))
      (times (times varY (powP pB (deg pN1))) (hom1 pD pA pB)))) = 0 := by
    rw [H_subP, map_sub, SplitCert.H_times, SplitCert.H_times, SplitCert.H_times,
      H_powP, H_powP, H_varY, map_mul, map_mul, map_mul, map_pow, map_pow,
      aeval_hom1 a Φζ pN1 pA pB hΦζ_B, aeval_hom1 a Φζ pD pA pB hΦζ_B, hΦζ_AB]
    have hX1 : Φζ (X 1) = ζ 1 := by simp [Φζ]
    change Φζ (SplitCert.H a pB) ^ deg pD * (Φζ (SplitCert.H a pB) ^ deg pN1 * ΦT (SplitCert.H a pN1)) -
      Φζ (X 1) * Φζ (SplitCert.H a pB) ^ deg pN1 *
        (Φζ (SplitCert.H a pB) ^ deg pD * ΦT (SplitCert.H a pD)) = 0
    rw [hX1, hΦT_pN1, hΦT_pD, hζ1]
    have hmul : ι (n₁ * W) = (ι n₁ / ι d) * ι (d * W) := by
      rw [map_mul ι n₁ W, map_mul ι d W, ← mul_assoc, div_mul_cancel₀ _ hιd]
    rw [hmul]
    ring
  obtain ⟨Q1, hQ1⟩ := RatCoverGeom.plane_kernel _ hIrred ζ hζf hζtr _ hR0_zero
  obtain ⟨Q2, hQ2⟩ := RatCoverGeom.plane_kernel _ hIrred ζ hζf hζtr _ hR1_zero
  obtain ⟨pQ1, hpQ1⟩ := SplitCert.ontoH a ha Q1
  obtain ⟨pQ2, hpQ2⟩ := SplitCert.ontoH a ha Q2
  let bad := times pB (hom1 pD pA pB)
  have hbad_not_dvd : ¬ SplitCert.H a f ∣ SplitCert.H a bad := by
    rintro ⟨r, hr⟩
    have hzero : Φζ (SplitCert.H a bad) = 0 := by
      rw [hr, map_mul]
      change MvPolynomial.aeval ζ (SplitCert.H a f) * _ = 0
      rw [hζf, zero_mul]
    rw [show SplitCert.H a bad = SplitCert.H a pB * SplitCert.H a (hom1 pD pA pB) from
      SplitCert.H_times a pB _, map_mul, aeval_hom1 a Φζ pD pA pB hΦζ_B, hΦζ_AB] at hzero
    change Φζ (SplitCert.H a pB) * (Φζ (SplitCert.H a pB) ^ deg pD * ΦT (SplitCert.H a pD)) = 0 at hzero
    rw [hΦT_pD] at hzero
    exact mul_ne_zero hΦζ_B (mul_ne_zero (pow_ne_zero _ hΦζ_B) hιdW) hzero
  obtain ⟨gx, hgx, U0, V0, hUV0⟩ := RatCoverGeom.eliminants_pair _ _ hIrred hbad_not_dvd 0
  obtain ⟨gy, hgy, U1, V1, hUV1⟩ := RatCoverGeom.eliminants_pair _ _ hIrred hbad_not_dvd 1
  obtain ⟨ex, hex⟩ := SplitBound.onto gx
  obtain ⟨ey, hey⟩ := SplitBound.onto gy
  obtain ⟨u0, hu0⟩ := SplitCert.ontoH a ha U0
  obtain ⟨v0, hv0⟩ := SplitCert.ontoH a ha V0
  obtain ⟨u1, hu1⟩ := SplitCert.ontoH a ha U1
  obtain ⟨v1, hv1⟩ := SplitCert.ontoH a ha V1
  let ps : List P := [pA, pB, pSq, pSb, pQ1, pQ2, u0, v0, u1, v1]
  refine ⟨((ex, ey), (us, ps), (deg q + 1, deg pB + 1)), ?_⟩
  simp only [checkSmooth, checkPull, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, test, eqZ_iff a z l test, List.all_eq_true, List.mem_range, RootC.nz_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4_pull⟩, hc5⟩, hc6⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change SplitCert.H a (subP (times (powP pB (deg pD)) (hom1 pN0 pA pB))
      (times (times varX (powP pB (deg pN0))) (hom1 pD pA pB))) = SplitCert.H a (times pQ1 f)
    rw [SplitCert.H_times, hpQ1, mul_comm, ← hQ1]
  · change SplitCert.H a (subP (times (powP pB (deg pD)) (hom1 pN1 pA pB))
      (times (times varY (powP pB (deg pN1))) (hom1 pD pA pB))) = SplitCert.H a (times pQ2 f)
    rw [SplitCert.H_times, hpQ2, mul_comm, ← hQ2]
  · change SplitBound.poly ex ≠ 0; rwa [hex]
  · change SplitBound.poly ey ≠ 0; rwa [hey]
  · change SplitCert.H a (times u0 f ++ times v0 bad) = SplitCert.H a (SplitBound.ux ex)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, hu0, hv0, H_ux a ex, hex]
    exact hUV0
  · change SplitCert.H a (times u1 f ++ times v1 bad) = SplitCert.H a (SplitBound.uy ey)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, hu1, hv1, H_uy a ey, hey]
    exact hUV1

set_option maxHeartbeats 800000 in
theorem soundSmooth (z : A × P → Bool) (l : A)
    (test : ∀ p, z (l, p) = true ↔ SplitCert.H a p = 0)
    (c : Chart) (s : Cert) (hs : checkSmooth z (l, c) s = true)
    (w : List A)
    (htab : ∀ x : K, x ∈ w.map (SplitCert.val a) ↔
      ∃ g : Polynomial ℤ, g ≠ 0 ∧ g.natDegree ≤ SplitBound.bound s.1.1 + SplitBound.bound s.1.2 ∧
        (∀ j, (g.coeff j).natAbs ≤ SplitBound.bound s.1.1 + SplitBound.bound s.1.2) ∧
        Polynomial.aeval x g = 0) :
    let r : Out := buildOut c.2.2 s.2.1.1 w
    let ev := fun (u : K × K) (p : P) =>
      (p.map (fun t => SplitCert.val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum
    let D := fun x : K => ev (x, 0) r.1
    let V := {x : K | D x ≠ 0}
    let ψ := fun x : K => (ev (x, 0) r.2.1 / D x, ev (x, 0) r.2.2.1 / D x)
    let U := {u : K × K | ev u c.1 = 0} \ {u : K × K | ev u c.2.1 = 0}
    let φ := fun (u : K × K) => c.2.2.map (fun g => ev u g / ev u c.2.1)
    Set.InjOn ψ V ∧
    (∀ x ∈ V, ψ x ∈ U ∧ φ (ψ x) = r.2.2.2.1.map (fun p => ev (x, 0) p / D x)) ∧
    ∀ u ∈ U, u ∈ ψ '' V ∨ u ∈ r.2.2.2.2.map (fun t => (SplitCert.val a t.1, SplitCert.val a t.2)) := by
  intro r ev D V ψ U φ
  simp only [checkSmooth, checkPull, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, test, eqZ_iff a z l test, List.all_eq_true, List.mem_range, RootC.nz_iff] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hcurve⟩, hq_nz⟩, hpull⟩, hB_nz⟩, hlinv⟩,
    hrinv0⟩, hrinv1⟩, hex_nz⟩, hey_nz⟩, helim0⟩, helim1⟩
  set us := s.2.1.1
  set ps := s.2.1.2
  set pD := toP (us.getD 0 [])
  set pN0 := toP (us.getD 1 [])
  set pN1 := toP (us.getD 2 [])
  set pA := ps.getD 0 []
  set pB := ps.getD 1 []
  set bad := times pB (hom1 pD pA pB)
  have hev (u : K × K) (p : P) : ev u p = MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a p) :=
    ev_eq_aeval a u.1 u.2 p
  have hev0 (x : K) (p : P) : ev (x, 0) p = MvPolynomial.aeval ![x, 0] (SplitCert.H a p) :=
    ev_eq_aeval a x 0 p
  have hD_def (x : K) : ev (x, 0) pD = D x := rfl
  have hsubst (x : K) (hx : D x ≠ 0) (g : P) :
      MvPolynomial.aeval ![x, 0] (SplitCert.H a (substHom g pN0 pN1 pD (deg g))) =
        (D x) ^ deg g * ev (ψ x) g := by
    have hd : MvPolynomial.aeval ![x, 0] (SplitCert.H a pD) ≠ 0 := by
      rw [← hev0 x pD]; exact hx
    rw [aeval_substHom a (MvPolynomial.aeval ![x, 0]) g pN0 pN1 pD le_rfl hd,
      ← hev0 x pD, ← hev0 x pN0, ← hev0 x pN1, hD_def x]
    exact congrArg ((D x) ^ deg g * ·) (hev (ψ x) g).symm
  have hlinv_at (x : K) (hx : x ∈ V) : ev (ψ x) pB ≠ 0 ∧ ev (ψ x) pA / ev (ψ x) pB = x := by
    have hd : D x ≠ 0 := hx
    have hB0 : ev (ψ x) pB ≠ 0 := by
      have h1 := congrArg (MvPolynomial.aeval ![x, 0]) hB_nz
      rw [SplitCert.H_times, H_powP, map_mul, map_pow, hsubst x hd pB, ← hev0 x pD, hD_def x] at h1
      intro hz
      rw [hz, mul_zero, zero_mul] at h1
      exact pow_ne_zero _ hd h1.symm
    refine ⟨hB0, ?_⟩
    have h1 := congrArg (MvPolynomial.aeval ![x, 0]) hlinv
    rw [SplitCert.H_times, SplitCert.H_times, SplitCert.H_times, H_powP, H_powP, H_varX,
      map_mul, map_mul, map_mul, map_pow, map_pow, hsubst x hd pA, hsubst x hd pB,
      ← hev0 x pD, hD_def x] at h1
    simp only [aeval_X, Matrix.cons_val_zero] at h1
    have h2 : (D x) ^ (deg pB + deg pA) * ev (ψ x) pA =
        (D x) ^ (deg pB + deg pA) * (x * ev (ψ x) pB) := by
      rw [pow_add]
      linear_combination h1
    have h3 : ev (ψ x) pA = x * ev (ψ x) pB :=
      mul_left_cancel₀ (pow_ne_zero _ hd) h2
    exact (div_eq_iff hB0).mpr h3
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hψ
    have h1 := (hlinv_at x₁ hx₁).2
    have h2 := (hlinv_at x₂ hx₂).2
    rw [← h1, hψ, h2]
  · intro x hx
    have hd : D x ≠ 0 := hx
    have hfx : ev (ψ x) c.1 = 0 := by
      have h1 := congrArg (MvPolynomial.aeval ![x, 0]) hcurve
      rw [hsubst x hd c.1, map_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hd)
    have hqx : ev (ψ x) c.2.1 ≠ 0 := by
      have h1 := congrArg (MvPolynomial.aeval ![x, 0]) hq_nz
      rw [SplitCert.H_times, H_powP, map_mul, map_pow, hsubst x hd c.2.1, ← hev0 x pD, hD_def x] at h1
      intro hz
      rw [hz, mul_zero, zero_mul] at h1
      exact pow_ne_zero _ hd h1.symm
    refine ⟨⟨hfx, hqx⟩, ?_⟩
    apply List.ext_getElem
    · simp [φ, r, buildOut]
    · intro i hi1 hi2
      have hi : i < c.2.2.length := by simpa [φ] using hi1
      have hpi := hpull i hi
      have hgi : c.2.2.getD i [] = c.2.2[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hgi] at hpi
      have h1 := congrArg (MvPolynomial.aeval ![x, 0]) hpi
      rw [SplitCert.H_times, SplitCert.H_times, SplitCert.H_times, H_powP, H_powP,
        map_mul, map_mul, map_mul, map_pow, map_pow,
        hsubst x hd c.2.2[i], hsubst x hd c.2.1, ← hev0 x pD, hD_def x,
        ← hev0 x (toP (us.getD (3 + i) []))] at h1
      have h2 : (D x) ^ (deg c.2.1 + deg c.2.2[i]) * (D x * ev (ψ x) c.2.2[i]) =
          (D x) ^ (deg c.2.1 + deg c.2.2[i]) *
            (ev (x, 0) (toP (us.getD (3 + i) [])) * ev (ψ x) c.2.1) := by
        rw [pow_add]
        linear_combination h1
      have h3 : D x * ev (ψ x) c.2.2[i] =
          ev (x, 0) (toP (us.getD (3 + i) [])) * ev (ψ x) c.2.1 :=
        mul_left_cancel₀ (pow_ne_zero _ hd) h2
      simp only [φ, r, buildOut, List.getElem_map, List.getElem_range]
      rw [div_eq_div_iff hqx hd]
      linear_combination h3
  · intro u hu
    by_cases hbad : ev u bad = 0
    · right
      let N := SplitBound.bound s.1.1 + SplitBound.bound s.1.2
      obtain ⟨bx, cx⟩ := SplitBound.bound_spec s.1.1
      obtain ⟨by', cy⟩ := SplitBound.bound_spec s.1.2
      have le1 : SplitBound.bound s.1.1 ≤ N := Nat.le_add_right _ _
      have le2 : SplitBound.bound s.1.2 ≤ N := Nat.le_add_left _ _
      let evZ := (MvPolynomial.aeval ![u.1, u.2] : MvPolynomial (Fin 2) K →ₐ[K] K).restrictScalars ℤ
      have hf0 : evZ (SplitCert.H a c.1) = 0 := by simpa [evZ, ← hev] using hu.1
      have hb0 : evZ (SplitCert.H a bad) = 0 := by simpa [evZ, ← hev] using hbad
      have hroot0 : Polynomial.aeval u.1 (SplitBound.poly s.1.1) = 0 := by
        have h1 := congrArg evZ helim0
        rw [H_ux a s.1.1, SplitCert.H_append, SplitCert.H_times, SplitCert.H_times,
          map_add, map_mul, map_mul, hf0, hb0, mul_zero, mul_zero, add_zero,
          ← Polynomial.aeval_algHom_apply] at h1
        simpa [evZ] using h1.symm
      have hroot1 : Polynomial.aeval u.2 (SplitBound.poly s.1.2) = 0 := by
        have h1 := congrArg evZ helim1
        rw [H_uy a s.1.2, SplitCert.H_append, SplitCert.H_times, SplitCert.H_times,
          map_add, map_mul, map_mul, hf0, hb0, mul_zero, mul_zero, add_zero,
          ← Polynomial.aeval_algHom_apply] at h1
        simpa [evZ] using h1.symm
      obtain ⟨t1, ht1, et1⟩ := List.mem_map.mp ((htab u.1).mpr
        ⟨SplitBound.poly s.1.1, hex_nz, bx.trans le1, fun j => (cx j).trans le1, hroot0⟩)
      obtain ⟨t2, ht2, et2⟩ := List.mem_map.mp ((htab u.2).mpr
        ⟨SplitBound.poly s.1.2, hey_nz, by'.trans le2, fun j => (cy j).trans le2, hroot1⟩)
      exact List.mem_map.mpr ⟨(t1, t2), List.mem_product.mpr ⟨ht1, ht2⟩, Prod.ext et1 et2⟩
    · left
      have hbad_eq : ev u bad = ev u pB * ev u (hom1 pD pA pB) := by
        rw [hev u bad, SplitCert.H_times, map_mul, ← hev u pB, ← hev u _]
      rw [hbad_eq] at hbad
      have hBu : ev u pB ≠ 0 := left_ne_zero_of_mul hbad
      have hDu_hom : ev u (hom1 pD pA pB) ≠ 0 := right_ne_zero_of_mul hbad
      let x := ev u pA / ev u pB
      have hhom (p : P) : ev u (hom1 p pA pB) = (ev u pB) ^ deg p * ev (x, 0) p := by
        have h1 := aeval_hom1 a (MvPolynomial.aeval ![u.1, u.2]) p pA pB
          (by rw [← hev u pB]; exact hBu)
        rw [← hev u (hom1 p pA pB), ← hev u pB, ← hev u pA] at h1
        exact h1.trans (congrArg ((ev u pB) ^ deg p * ·) (hev0 x p).symm)
      have hxV : x ∈ V := by
        change D x ≠ 0
        intro h0
        apply hDu_hom
        rw [hhom pD, hD_def x, h0, mul_zero]
      refine ⟨x, hxV, Prod.ext ?_ ?_⟩
      · have h1 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hrinv0
        rw [H_subP, map_sub, SplitCert.H_times, SplitCert.H_times, SplitCert.H_times,
          SplitCert.H_times, H_powP, H_powP, H_varX, map_mul, map_mul, map_mul, map_mul,
          map_pow, map_pow, ← hev u pB, ← hev u (hom1 pN0 pA pB),
          ← hev u (hom1 pD pA pB), ← hev u c.1, hu.1, mul_zero,
          hhom pN0, hhom pD, hD_def x] at h1
        simp only [aeval_X, Matrix.cons_val_zero] at h1
        have h2 : (ev u pB) ^ (deg pD + deg pN0) * (ev (x, 0) pN0 - u.1 * D x) = 0 := by
          rw [pow_add]
          linear_combination h1
        have h3 : ev (x, 0) pN0 = u.1 * D x :=
          sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hBu))
        exact (div_eq_iff hxV).mpr h3
      · have h1 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hrinv1
        rw [H_subP, map_sub, SplitCert.H_times, SplitCert.H_times, SplitCert.H_times,
          SplitCert.H_times, H_powP, H_powP, H_varY, map_mul, map_mul, map_mul, map_mul,
          map_pow, map_pow, ← hev u pB, ← hev u (hom1 pN1 pA pB),
          ← hev u (hom1 pD pA pB), ← hev u c.1, hu.1, mul_zero,
          hhom pN1, hhom pD, hD_def x] at h1
        simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        have h2 : (ev u pB) ^ (deg pD + deg pN1) * (ev (x, 0) pN1 - u.2 * D x) = 0 := by
          rw [pow_add]
          linear_combination h1
        have h3 : ev (x, 0) pN1 = u.2 * D x :=
          sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hBu))
        exact (div_eq_iff hxV).mpr h3

end

end Correctness

end RatCoverCert

set_option maxHeartbeats 800000 in
theorem Conjectures.CenterManuscripts.FieldRationalOpenCover : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let C :=  P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let H :=  fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); (∃ f : A × P →. Option (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Par a p → ∃ r ∈ f (l,p), let Y := {u ∈ Z a p | ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0}; (r = none ↔ Y = ∅) ∧ ∀ t ∈ r, (val a t.1,val a t.2) ∈ Y) → (∃ f : A × C →. (P × P × P × List P × List (A × A)), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → Par a c.1 → ∃ r ∈ f (l,c), let D := fun x : K => ev a (x,0) r.1; let V := {x : K | D x ≠ 0}; let ψ := fun x : K => (ev a (x,0) r.2.1 / D x,ev a (x,0) r.2.2.1 / D x); Set.InjOn ψ V ∧ (∀ x ∈ V, ψ x ∈ U a c ∧ φ a c (ψ x) = r.2.2.2.1.map (fun p => ev a (x,0) p / D x)) ∧ ∀ u ∈ U a c, u ∈ ψ '' V ∨ u ∈ r.2.2.2.2.map (fun t => (val a t.1,val a t.2)))) := by
  classical
  intro A P pol valid val Z C ev U φ good H Abs Par hOracle
  obtain ⟨hSmooth, chSmooth, specSmooth⟩ := hOracle
  obtain ⟨table, ctable, specTable⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  obtain ⟨z, cz, tz⟩ := SplitCert.identTest
  obtain ⟨seekSing, cSing, sSing⟩ := FieldSysCommon.search (SplitCert.checkC cz)
  obtain ⟨seekSmooth, cSmooth, sSmooth⟩ := FieldSysCommon.search (RatCoverCert.checkSmoothC cz)
  refine ⟨RatCoverCert.prog hSmooth table seekSing seekSmooth,
    RatCoverCert.progP chSmooth ctable cSing cSmooth, ?_⟩
  intro K _ _ a l hl c hc _ hAbs hPar
  have test : ∀ p : P, z (l, p) = true ↔ SplitCert.H a p = 0 := tz K a l hl
  obtain ⟨opt, hopt_mem, hopt_none, hopt_some⟩ := specSmooth K a l hl c.1 hAbs hPar
  cases opt with
  | none =>
    have hYempty : {u ∈ Z a c.1 | ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (H a c.1)) ≠ 0} = ∅ :=
      hopt_none.mp rfl
    have hIrred : Irreducible (SplitCert.H a c.1) := RatCoverGeom.irred_of_map _ hAbs
    obtain ⟨s, hs_mem, hs_ok⟩ := sSing (l, c.1) (SplitCert.exists_check a z l test hl.2 c.1 hIrred)
    obtain ⟨w, hw_mem, _, hw_spec⟩ := specTable K a l hl (SplitCert.budget s)
    have hmem_prog : (([], [], [], [], w ×ˢ w) : RatCoverCert.Out) ∈
        RatCoverCert.prog hSmooth table seekSing seekSmooth (l, c) := by
      refine Part.mem_bind hopt_mem ?_
      change _ ∈ RatCoverCert.branchSing table seekSing (l, c)
      exact Part.mem_map _ (Part.mem_bind hs_mem hw_mem)
    refine ⟨([], [], [], [], w ×ˢ w), hmem_prog, ?_, ?_, ?_⟩
    · intro x hx
      exfalso
      exact hx (by simp [ev])
    · intro x hx
      exfalso
      exact hx (by simp [ev])
    · intro u hu
      right
      simp only [SplitCert.checkElim, Bool.and_eq_true, RootC.nz_iff, test] at hs_ok
      rcases hs_ok with ⟨hex_nz, hey_nz, hrel0, hrel1⟩
      have hrel_eq (q u0 u1 u2 : P) (hr : SplitCert.H a (SplitCert.relation q c.1 u0 u1 u2) = 0) :
          SplitCert.H a u0 * SplitCert.H a c.1 +
            SplitCert.H a u1 * MvPolynomial.pderiv 0 (SplitCert.H a c.1) +
            SplitCert.H a u2 * MvPolynomial.pderiv 1 (SplitCert.H a c.1) = SplitCert.H a q := by
        rw [SplitCert.relation, SplitCert.H_append, SplitCert.H_append, SplitCert.H_append,
          SplitCert.H_times, SplitCert.H_times, SplitCert.H_times, SplitCert.H_scale,
          SplitCert.H_dx, SplitCert.H_dy, ← sub_eq_add_neg, sub_eq_zero] at hr
        exact hr
      have hr0 := hrel_eq _ _ _ _ hrel0
      have hr1 := hrel_eq _ _ _ _ hrel1
      have hsing (j : Fin 2) : MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv j (SplitCert.H a c.1)) = 0 := by
        by_contra hne
        have hmemY : u ∈ {v ∈ Z a c.1 | ∃ i : Fin 2, MvPolynomial.aeval ![v.1, v.2] (MvPolynomial.pderiv i (H a c.1)) ≠ 0} :=
          ⟨hu.1, j, hne⟩
        rw [hYempty] at hmemY
        exact hmemY
      have hu0 : MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) = 0 :=
        (SplitCert.Hval a c.1 u).trans hu.1
      let evZ := (MvPolynomial.aeval ![u.1, u.2] : MvPolynomial (Fin 2) K →ₐ[K] K).restrictScalars ℤ
      have hroot0 : Polynomial.aeval u.1 (SplitBound.poly s.1.1) = 0 := by
        have h1 := congrArg evZ hr0
        rw [RatCoverPoly.H_ux a s.1.1, map_add, map_add, map_mul, map_mul, map_mul,
          ← Polynomial.aeval_algHom_apply] at h1
        change _ * MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) +
          _ * MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv 0 (SplitCert.H a c.1)) +
          _ * MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv 1 (SplitCert.H a c.1)) = _ at h1
        rw [hu0, hsing 0, hsing 1] at h1
        simpa [evZ] using h1.symm
      have hroot1 : Polynomial.aeval u.2 (SplitBound.poly s.1.2) = 0 := by
        have h1 := congrArg evZ hr1
        rw [RatCoverPoly.H_uy a s.1.2, map_add, map_add, map_mul, map_mul, map_mul,
          ← Polynomial.aeval_algHom_apply] at h1
        change _ * MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) +
          _ * MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv 0 (SplitCert.H a c.1)) +
          _ * MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv 1 (SplitCert.H a c.1)) = _ at h1
        rw [hu0, hsing 0, hsing 1] at h1
        simpa [evZ] using h1.symm
      obtain ⟨bx, cx⟩ := SplitBound.bound_spec s.1.1
      obtain ⟨by', cy⟩ := SplitBound.bound_spec s.1.2
      have le1 : SplitBound.bound s.1.1 ≤ SplitCert.budget s := Nat.le_add_right _ _
      have le2 : SplitBound.bound s.1.2 ≤ SplitCert.budget s := Nat.le_add_left _ _
      obtain ⟨t1, ht1, et1⟩ := List.mem_map.mp ((hw_spec u.1).mpr
        ⟨SplitBound.poly s.1.1, hex_nz, bx.trans le1, fun j => (cx j).trans le1, hroot0⟩)
      obtain ⟨t2, ht2, et2⟩ := List.mem_map.mp ((hw_spec u.2).mpr
        ⟨SplitBound.poly s.1.2, hey_nz, by'.trans le2, fun j => (cy j).trans le2, hroot1⟩)
      exact List.mem_map.mpr ⟨(t1, t2), List.mem_product.mpr ⟨ht1, ht2⟩, Prod.ext et1 et2⟩
  | some pt =>
    have hpt := hopt_some pt rfl
    have hpt_Z : MvPolynomial.aeval ![val a pt.1, val a pt.2] (SplitCert.H a c.1) = 0 :=
      (SplitCert.Hval a c.1 (val a pt.1, val a pt.2)).trans hpt.1
    obtain ⟨i, hi⟩ := hpt.2
    have hfin' : ({u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) = 0} ∩
        {u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.2.1) = 0}).Finite := by
      have hset : {u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.1) = 0} ∩
          {u : K × K | MvPolynomial.aeval ![u.1, u.2] (SplitCert.H a c.2.1) = 0} =
          Z a c.1 ∩ Z a c.2.1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Z, SplitCert.Hval]
        rfl
      rw [hset]
      exact hc.1
    obtain ⟨s, hs_mem, hs_ok⟩ := sSmooth (l, c)
      (RatCoverCert.completeSmooth a z l test hl.2 c hfin' hAbs hPar
        ![val a pt.1, val a pt.2] hpt_Z i hi)
    obtain ⟨w, hw_mem, _, hw_spec⟩ := specTable K a l hl
      (SplitBound.bound s.1.1 + SplitBound.bound s.1.2)
    let out : RatCoverCert.Out := RatCoverCert.buildOut c.2.2 s.2.1.1 w
    have hmem_prog : out ∈ RatCoverCert.prog hSmooth table seekSing seekSmooth (l, c) := by
      refine Part.mem_bind hopt_mem ?_
      change out ∈ RatCoverCert.branchSmooth table seekSmooth (l, c)
      exact Part.mem_bind hs_mem (Part.mem_map _ hw_mem)
    exact ⟨out, hmem_prog, RatCoverCert.soundSmooth a z l test c s hs_ok w hw_spec⟩
