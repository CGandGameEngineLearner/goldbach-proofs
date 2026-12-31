import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V037
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/- We use the coefficient-height root bound in MerelAllDimensions.M026
(Alpöge et al., lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache-2.0) and the rational coding interface in FieldSystemVerification.
Goldbach dependency closure 0063ed482d5c. -/
open FieldSysCommon NumberField
namespace CodedHeight

def raw (q : ℚ) := (q.num, q.den)

open Primrec in
theorem rawC : Computable raw := by
  classical
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have test : PrimrecRel (fun q : ℚ => fun r : Raw => mkRatSafe r = q ∧ good r) :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp .snd) .fst).and (cg.comp .snd)
  obtain ⟨s,cs,hs⟩ := search test.decide.to_comp
  apply cs.of_eq_tot
  intro q
  have pos : good (raw q) := ⟨q.pos, q.reduced⟩
  obtain ⟨p,hp,ht⟩ := hs q ⟨raw q, decide_eq_true (And.intro (mkRatSafe_rat q) pos)⟩
  obtain ⟨h,gd⟩ := of_decide_eq_true ht
  have e : raw q = p := by rw [← h]; exact Prod.ext (mkRatSafe_num gd) (mkRatSafe_den gd)
  exact e.symm ▸ hp

def cost (q : ℚ) := max q.num.natAbs q.den
def weight (v : A) := (v.map cost).sum
def base (l : A) := (l.length + 1) * weight l + l.length
def bill (n : ℕ) (v : A) := weight v + v.length * (n + 1)

open Computable in
theorem weightC : Computable weight := by
  have c : Computable cost := Primrec.nat_max.to_comp.comp
    (primrec_int_natAbs.to_comp.comp (fst.comp rawC)) (snd.comp rawC)
  exact (Primrec.list_sum Primrec.id).to_comp.comp (mapC Computable.id (c.comp snd).to₂)

variable {K : Type} [Field K] [NumberField K]

theorem rat_le (q : ℚ) : absLogHeight₁ (q : K) ≤ (cost q : ℝ) := by
  rw [absLogHeight₁_ratCast]
  simp only [cost, Nat.cast_max]
  exact Real.log_le_self (by positivity)

theorem coeff_le (v : A) (i : ℕ) :
    absLogHeight₁ ((pol v).coeff i : K) ≤ (weight v : ℝ) := by
  rw [pol_coeff]
  by_cases h : i < v.length
  · rw [List.getD_eq_getElem _ _ h]
    apply (rat_le _).trans
    exact_mod_cast List.single_le_sum (l := v.map cost) (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨_,List.getElem_mem h,rfl⟩)
  simp [List.getD, List.getElem?_eq_none (by omega : v.length ≤ i)]

theorem generator (a : K) {l : A} (hm : minpoly ℚ a = pol l) :
    absLogHeight₁ a ≤ (base l : ℝ) := by
  have hne : pol l ≠ 0 := hm ▸ minpoly.ne_zero_of_finite ℚ a
  have hd := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (pol_degree_lt l)
  let f := (pol l).map (algebraMap ℚ K)
  have hr : f.IsRoot a := by
    rw [Polynomial.IsRoot, show f = _ from rfl, Polynomial.eval_map, ← hm]
    exact minpoly.aeval ℚ a
  have hf : f ≠ 0 := Polynomial.map_ne_zero hne
  have h := Polynomial.absLogHeight₁_le_of_isRoot hf hr
    (Polynomial.natDegree_map_le.trans hd.le)
  refine h.trans ?_
  unfold base
  rw [Nat.cast_add, Nat.cast_mul]
  apply add_le_add _ (Real.log_le_self (by positivity))
  apply affineAbsLogHeight_le_mul (by simp)
  intro i
  simpa [f] using coeff_le (K := K) l i


theorem val_le (a : K) {n : ℕ} (ha : absLogHeight₁ a ≤ n) (v : A) :
    absLogHeight₁ (val a v) ≤ (bill n v : ℝ) := by
  induction v with
  | nil => simp [FieldSysCommon.val,pol,bill,weight]
  | cons q v ih =>
    rw [val_cons, eq_ratCast]
    apply (absLogHeight₁_add_le _ _).trans
    have h := (absLogHeight₁_mul_le _ _).trans (add_le_add ih ha)
    simp only [bill,weight,List.length_cons,List.map_cons,List.sum_cons] at *
    push_cast at *
    linarith [rat_le (K := K) q,Real.log_two_le_one]

abbrev Term := A × ℕ × ℕ
def price (n : ℕ) (t : Term) := bill n t.1 + t.2.1 + t.2.2 + 1
def total (z : A × P) := (z.2.map (price (base z.1))).sum

open Computable in
theorem totalC : Computable total := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have len : Computable (fun v : A => v.length) := Primrec.list_length.to_comp
  have cb : Computable base :=
    add.comp (mul.comp (add.comp len (const 1)) weightC) len
  have c : Computable₂ (fun (z : A × P) (t : Term) => price (base z.1) t) := by
    have e : Computable (fun r : (A × P) × Term => bill (base r.1.1) r.2.1) :=
      add.comp (weightC.comp (fst.comp snd)) (mul.comp (len.comp (fst.comp snd))
        (add.comp (cb.comp (fst.comp fst)) (const 1)))
    exact (add.comp (add.comp (add.comp e (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd)))
      (const 1)).to₂
  exact (Primrec.list_sum Primrec.id).to_comp.comp (mapC snd c)

open MvPolynomial

noncomputable def mono (a : K) (t : Term) : MvPolynomial (Fin 2) K :=
  C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2

theorem bounds (a : K) {n : ℕ} (ha : absLogHeight₁ a ≤ n) (p : P) :
    let H := (p.map (mono a)).sum
    let B := (p.map (price n)).sum
    H.totalDegree ≤ B ∧ ∀ e, absLogHeight₁ (H.coeff e) ≤ (B : ℝ) := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons,List.sum_cons] at *
    constructor
    · apply (totalDegree_add _ _).trans
      refine max_le ((show (mono a t).totalDegree ≤ price n t from ?_).trans
        (Nat.le_add_right _ _)) (ih.1.trans (Nat.le_add_left _ _))
      unfold mono price
      grw [totalDegree_mul,totalDegree_mul,totalDegree_pow,totalDegree_pow]
      simp
      omega
    · intro e
      have he : absLogHeight₁ ((mono a t).coeff e) ≤ (bill n t.1 : ℝ) := by
        rw [mono,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,
          mul_one,coeff_monomial]
        split
        · exact val_le a ha _
        · simp
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      apply (absLogHeight₁_add_le _ _).trans
      rw [Nat.cast_add]
      have h : (bill n t.1 : ℝ) + 1 ≤ price n t := by
        exact_mod_cast (show bill n t.1 + 1 ≤ price n t by unfold price; omega)
      linarith [ih.2 e,Real.log_two_le_one]

end CodedHeight

theorem Conjectures.CenterManuscripts.HighHeightCoefficients : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; ∃ f : A × P → ℕ, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (H a p).totalDegree ≤ f (l,p) ∧ ∀ e, NumberField.absLogHeight₁ ((H a p).coeff e) ≤ (f (l,p) : ℝ)) := by
  intro A P pol valid val Z H
  refine ⟨CodedHeight.total,CodedHeight.totalC,?_⟩
  intro K _ _ a l hl p
  exact CodedHeight.bounds a (CodedHeight.generator a hl.1) p
