import Mathlib
import Conjectures.CenterManuscripts.HighHeightCoefficients

namespace FieldPositiveListProtocolAux

open Computable FieldSysCommon CodedHeight

abbrev L := List (A × A)
abbrev Out := P ⊕ (L × ℕ)
abbrev St := (A × P) × List A × List Bool
abbrev T := P × List A × A × L

noncomputable def ev {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : K) : K :=
  (b.zipIdx.map (fun t => FieldSysCommon.val a t.1 * x ^ t.2)).sum

lemma ev_cons {K : Type} [Field K] [NumberField K] (a : K) (c : A) (b : List A) (x : K) :
    ev a (c :: b) x = FieldSysCommon.val a c + ev a b x * x := by
  unfold ev
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

def evalListA (b : List A) (x : A) : A :=
  b.foldr (fun c r => addA c (mulA r x)) []

lemma val_evalListA {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : A) :
    FieldSysCommon.val a (evalListA b x) = ev a b (FieldSysCommon.val a x) := by
  induction b with
  | nil => simp [evalListA, ev, FieldSysCommon.val, pol]
  | cons c b ih =>
    unfold evalListA
    rw [List.foldr_cons]
    change FieldSysCommon.val a (addA c (mulA (evalListA b x) x)) = _
    rw [val_addA, val_mulA, ih, ev_cons]

lemma evalListAC : Computable₂ evalListA := by
  have ch : Computable₂ (fun (bx : List A × A) (cr : A × A) =>
      addA cr.1 (mulA cr.2 bx.2)) :=
    (addAC.comp (fst.comp snd) (mulAC.comp (snd.comp snd) (snd.comp fst))).to₂
  exact (foldC fst (const []) ch).to₂

def freshTest (u : A × P × List A) (xy : A × A) : Bool :=
  evalZero u.1 u.2.1 xy.1 xy.2 && !(isZeroA u.1 (evalListA u.2.2 xy.1))

private lemma freshTest_h1 :
    Computable (fun p : (A × P × List A) × (A × A) => evalZero p.1.1 p.1.2.1 p.2.1 p.2.2) :=
  isZeroAC.comp (Primrec.fst.comp Primrec.fst).to_comp
    (evalPolyAC.comp Computable.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp)

private lemma freshTest_h2 :
    Computable (fun p : (A × P × List A) × (A × A) =>
      isZeroA p.1.1 (evalListA p.1.2.2 p.2.1)) :=
  isZeroAC.comp (Primrec.fst.comp Primrec.fst).to_comp
    (evalListAC.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).to_comp
      (Primrec.fst.comp Primrec.snd).to_comp)

lemma freshTestC : Computable₂ freshTest :=
  (Primrec.and.to_comp.comp freshTest_h1 (Primrec.not.to_comp.comp freshTest_h2)).to₂

def heightBound (l : A) (w : L) : ℕ :=
  (w.map (fun xy => max (bill (base l) xy.1) (bill (base l) xy.2))).sum

private lemma baseC : Computable base := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have len : Computable (fun v : A => v.length) := Primrec.list_length.to_comp
  exact add.comp (mul.comp (add.comp len (const 1)) weightC) len

private lemma billBaseC : Computable₂ (fun (l : A) (v : A) => bill (base l) v) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have len : Computable (fun v : A => v.length) := Primrec.list_length.to_comp
  exact (add.comp (weightC.comp snd) (mul.comp (len.comp snd) (add.comp (baseC.comp fst) (const 1)))).to₂

lemma heightBoundC : Computable₂ heightBound := by
  have cmax : Computable₂ (fun (lw : A × L) (xy : A × A) =>
      max (bill (base lw.1) xy.1) (bill (base lw.1) xy.2)) :=
    (Primrec.nat_max.to_comp.comp
      (billBaseC.comp (fst.comp fst) (fst.comp snd))
      (billBaseC.comp (fst.comp fst) (snd.comp snd))).to₂
  exact ((Primrec.list_sum Primrec.id).to_comp.comp (mapC snd cmax)).to₂

lemma heightBound_spec {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (w : L) {xy : A × A} (hxy : xy ∈ w) :
    max (NumberField.absLogHeight₁ (FieldSysCommon.val a xy.1))
        (NumberField.absLogHeight₁ (FieldSysCommon.val a xy.2)) ≤
      (heightBound l w : ℝ) := by
  have hgen := generator a hl
  have h1 : NumberField.absLogHeight₁ (FieldSysCommon.val a xy.1) ≤ (bill (base l) xy.1 : ℝ) :=
    val_le a hgen xy.1
  have h2 : NumberField.absLogHeight₁ (FieldSysCommon.val a xy.2) ≤ (bill (base l) xy.2 : ℝ) :=
    val_le a hgen xy.2
  have hle : max (bill (base l) xy.1) (bill (base l) xy.2) ≤ heightBound l w :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨xy, hxy, rfl⟩)
  have hleR : max (bill (base l) xy.1 : ℝ) (bill (base l) xy.2 : ℝ) ≤ (heightBound l w : ℝ) := by
    exact_mod_cast hle
  exact (max_le_max h1 h2).trans hleR

lemma pol_onto (p : Polynomial ℚ) : ∃ v : A, pol v = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol, h]⟩
  obtain ⟨v, hv⟩ := pol_onto p.divX
  exact ⟨p.coeff 0 :: v, by rw [pol_cons, hv, add_comm, Polynomial.divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt h

lemma val_onto {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (FieldSysCommon.val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  obtain ⟨v, rfl⟩ := pol_onto p
  exact ⟨v, rfl⟩

def branch (findFresh : A × P × List A →. A × A) (st : St × T) (b : Bool) : Part (Out ⊕ St) :=
  cond b
    ((findFresh (st.1.1.1, st.1.1.2, st.2.2.1)).map fun xy =>
      Sum.inr (st.1.1, xy.1 :: st.1.2.1, st.1.2.2.tail))
    (Part.some (Sum.inl (Sum.inr (st.2.2.2.2, heightBound st.1.1.1 st.2.2.2.2))))

private lemma branch_true_arg :
    Primrec (fun p : (St × T) × Bool => (p.1.1.1.1, p.1.1.1.2, p.1.2.2.1)) :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

private lemma branch_true_map :
    Primrec₂ (fun (p : (St × T) × Bool) (xy : A × A) =>
      Sum.inr (α := Out) (β := St) (p.1.1.1, xy.1 :: p.1.1.2.1, p.1.1.2.2.tail)) := by
  have hst : Primrec (fun q : ((St × T) × Bool) × (A × A) => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.sumInr.comp ((Primrec.fst.comp hst).pair
    ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp hst))).pair
      (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.snd.comp hst)))))

private lemma branch_true_rec {findFresh : A × P × List A →. A × A} (hf : Partrec findFresh) :
    Partrec (fun p : (St × T) × Bool =>
      (findFresh (p.1.1.1.1, p.1.1.1.2, p.1.2.2.1)).map fun xy =>
        Sum.inr (α := Out) (β := St) (p.1.1.1, xy.1 :: p.1.1.2.1, p.1.1.2.2.tail)) :=
  Partrec.map (hf.comp branch_true_arg.to_comp) branch_true_map.to_comp

private lemma branch_false_rec :
    Computable (fun p : (St × T) × Bool =>
      Sum.inl (α := Out) (β := St) (Sum.inr (p.1.2.2.2.2, heightBound p.1.1.1.1 p.1.2.2.2.2))) := by
  have hw : Primrec (fun p : (St × T) × Bool => p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hl : Primrec (fun p : (St × T) × Bool => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hpair : Computable (fun p : (St × T) × Bool =>
      (p.1.2.2.2.2, heightBound p.1.1.1.1 p.1.2.2.2.2)) :=
    hw.to_comp.pair (heightBoundC.comp hl.to_comp hw.to_comp)
  exact (Primrec.sumInl.comp Primrec.sumInr).to_comp.comp hpair

lemma branch_rec {findFresh : A × P × List A →. A × A} (hf : Partrec findFresh) :
    Partrec₂ (branch findFresh) :=
  Partrec.cond Computable.snd (branch_true_rec hf) branch_false_rec.partrec

def stepF (cut : A × P × List A →. T) (findFresh : A × P × List A →. A × A)
    (s : St) : Part (Out ⊕ St) :=
  (cut (s.1.1, s.1.2, s.2.1)).bind fun t =>
    Option.casesOn (motive := fun _ => Part (Out ⊕ St)) s.2.2.head?
      (Part.some (Sum.inl (Sum.inl t.1)))
      (branch findFresh (s, t))

private lemma stepF_arg : Primrec (fun s : St => (s.1.1, s.1.2, s.2.1)) :=
  (Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))

private lemma stepF_head : Primrec (fun st : St × T => st.1.2.2.head?) :=
  Primrec.list_head?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))

private lemma stepF_none :
    Primrec (fun st : St × T => Sum.inl (α := Out) (β := St) (Sum.inl st.2.1)) :=
  (Primrec.sumInl.comp Primrec.sumInl).comp (Primrec.fst.comp Primrec.snd)

lemma stepF_rec {cut : A × P × List A →. T} {findFresh : A × P × List A →. A × A}
    (hcut : Partrec cut) (hf : Partrec findFresh) :
    Partrec (stepF cut findFresh) :=
  Partrec.bind (hcut.comp stepF_arg.to_comp)
    (Partrec.optionCasesOn_right stepF_head.to_comp stepF_none.to_comp (branch_rec hf))

lemma step_rec {cut : A × P × List A →. T} {findFresh : A × P × List A →. A × A}
    (hcut : Partrec cut) (hf : Partrec findFresh) :
    Partrec (fun x : (A × P) × List Bool => PFun.fix (stepF cut findFresh) (x.1, [], x.2)) :=
  (stepF_rec hcut hf).fix.comp
    (Primrec.fst.pair ((Primrec.const []).pair Primrec.snd)).to_comp

end FieldPositiveListProtocolAux

theorem Conjectures.CenterManuscripts.FieldPositiveListProtocol : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let L := List (A × A); let pts := fun {K : Type} [Field K] [NumberField K] (a : K) (w : L) => w.map (fun x => (val a x.1,val a x.2)); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : K) => (b.zipIdx.map (fun t => val a t.1 * x^t.2)).sum; let legal := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) => Abs a q ∧ ¬ Par a q ∧ Sm a q ∧ ∀ u : Fin 2 → AlgebraicClosure K, MvPolynomial.aeval u (H a q) = 0 → ∃ i : Fin 2, MvPolynomial.aeval u (MvPolynomial.pderiv i (H a q)) ≠ 0; ∀ cut : A × P × List A →. P × List A × A × L, (Partrec cut ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → (Hi a p ∨ ¬ Par a p) → ∀ B : List A, ∃ t ∈ cut (l,p,B), let q := t.1; let h := ev a t.2.1; let c := val a t.2.2.1; let w := pts a t.2.2.2; legal a q ∧ (Hi a p → Hi a q) ∧ (∀ b ∈ B, h (val a b) = 0) ∧ w.Nodup ∧ (∀ u, u ∈ w ↔ u ∈ Z a p ∧ h u.1 = 0) ∧ Set.BijOn (fun u : K × K => (u.1,c+h u.1*u.2)) (Z a q) {u | u ∈ Z a p ∧ h u.1 ≠ 0} ∧ (∀ x y : K, MvPolynomial.aeval ![x,y] (H a q) = MvPolynomial.aeval ![x,c+h x*y] (H a p))) → ∃ step : (A × P) × List Bool →. P ⊕ (L × ℕ), Partrec step ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → (Hi a p ∨ ¬ Par a p) → (Z a p).Finite → ∀ o : P → Bool, (∀ q, legal a q → (o q = true ↔ (Z a q).Nonempty)) → ∃ (n : ℕ) (B : ℕ → List A) (w : L) (m : ℕ), B 0 = [] ∧ Sum.inr (w,m) ∈ step ((l,p),List.replicate n true ++ [false]) ∧ (pts a w).Nodup ∧ (∀ u, u ∈ pts a w ↔ u ∈ Z a p) ∧ (∀ u ∈ Z a p, max (NumberField.absLogHeight₁ u.1) (NumberField.absLogHeight₁ u.2) ≤ (m : ℝ)) ∧ ∀ i ≤ n, ∃ t ∈ cut (l,p,B i), Sum.inl t.1 ∈ step ((l,p),List.replicate i true) ∧ legal a t.1 ∧ (o t.1 = true ↔ i < n) ∧ (i < n → ∃ x y : A, (val a x,val a y) ∈ Z a p ∧ ev a t.2.1 (val a x) ≠ 0 ∧ B (i+1) = x :: B i)) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi L pts ev legal cut ⟨hcut_rec, hcut_spec⟩
  obtain ⟨findFresh, hfresh_rec, hfresh_spec⟩ :=
    FieldSysCommon.search FieldPositiveListProtocolAux.freshTestC
  let F := FieldPositiveListProtocolAux.stepF cut findFresh
  let step : (A × P) × List Bool →. P ⊕ (L × ℕ) := fun x => PFun.fix F (x.1, [], x.2)
  refine ⟨step, FieldPositiveListProtocolAux.step_rec hcut_rec hfresh_rec, ?_⟩
  intro K _ _ a l hvalid p habs hpos hfin o ho
  have hcut_all : ∀ B : List A, ∃ t ∈ cut (l, p, B),
      legal a t.1 ∧
      (∀ b ∈ B, ev a t.2.1 (val a b) = 0) ∧
      (pts a t.2.2.2).Nodup ∧
      (∀ u, u ∈ pts a t.2.2.2 ↔ u ∈ Z a p ∧ ev a t.2.1 u.1 = 0) ∧
      Set.BijOn (fun u : K × K => (u.1, val a t.2.2.1 + ev a t.2.1 u.1 * u.2))
        (Z a t.1) {u | u ∈ Z a p ∧ ev a t.2.1 u.1 ≠ 0} := by
    intro B
    obtain ⟨t, ht, h1, _, h3, h4, h5, h6, _⟩ := hcut_spec K a l hvalid p habs hpos B
    exact ⟨t, ht, h1, h3, h4, h5, h6⟩
  choose cutT hcutT_mem hcutT_legal hcutT_zero hcutT_nodup hcutT_pts hcutT_bij using hcut_all
  have hfresh_of_yes : ∀ B : List A, o (cutT B).1 = true →
      ∃ xy ∈ findFresh (l, p, (cutT B).2.1),
        (val a xy.1, val a xy.2) ∈ Z a p ∧ ev a (cutT B).2.1 (val a xy.1) ≠ 0 := by
    intro B hyes
    have hne : (Z a (cutT B).1).Nonempty := (ho _ (hcutT_legal B)).mp hyes
    obtain ⟨u0, hu0⟩ := hne
    have him := (hcutT_bij B).mapsTo hu0
    obtain ⟨hx, hy⟩ := him
    obtain ⟨x0, hx0⟩ := FieldPositiveListProtocolAux.val_onto a hvalid.2 u0.1
    obtain ⟨y0, hy0⟩ := FieldPositiveListProtocolAux.val_onto a hvalid.2
      (val a (cutT B).2.2.1 + ev a (cutT B).2.1 u0.1 * u0.2)
    have htest : FieldPositiveListProtocolAux.freshTest (l, p, (cutT B).2.1) (x0, y0) = true := by
      simp only [FieldPositiveListProtocolAux.freshTest, Bool.and_eq_true, Bool.not_eq_true',
        ← Bool.not_eq_true]
      refine ⟨(FieldSysCommon.evalZero_iff a hvalid.1 p x0 y0).mpr ?_, ?_⟩
      · change (FieldSysCommon.val a x0, FieldSysCommon.val a y0) ∈ Z a p
        rwa [hx0, hy0]
      · rw [FieldSysCommon.isZeroA_iff a hvalid.1, FieldPositiveListProtocolAux.val_evalListA, hx0]
        exact hy
    obtain ⟨xy, hxy_mem, hxy_test⟩ := hfresh_spec (l, p, (cutT B).2.1) ⟨(x0, y0), htest⟩
    simp only [FieldPositiveListProtocolAux.freshTest, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true] at hxy_test
    refine ⟨xy, hxy_mem, (FieldSysCommon.evalZero_iff a hvalid.1 p xy.1 xy.2).mp hxy_test.1, ?_⟩
    intro h0
    apply hxy_test.2
    rw [FieldSysCommon.isZeroA_iff a hvalid.1, FieldPositiveListProtocolAux.val_evalListA]
    exact h0
  let nextB : List A → List A := fun B =>
    if h : o (cutT B).1 = true then
      (Classical.choose (hfresh_of_yes B h)).1 :: B
    else B
  let B : ℕ → List A := fun k => Nat.rec [] (fun _ cur => nextB cur) k
  have hB0 : B 0 = [] := rfl
  have hB_succ : ∀ k, B (k + 1) = nextB (B k) := fun _ => rfl
  have hB_in_X : ∀ k, (∀ i < k, o (cutT (B i)).1 = true) →
      ((B k).map (val a)).Nodup ∧ ∀ x ∈ (B k).map (val a), x ∈ Prod.fst '' Z a p := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [B]
    | succ k ih =>
      intro hall
      obtain ⟨hnd, hsub⟩ := ih (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have hk : o (cutT (B k)).1 = true := hall k (Nat.lt_succ_self k)
      have hBk1 : B (k + 1) = (Classical.choose (hfresh_of_yes (B k) hk)).1 :: B k := by
        simp only [hB_succ, nextB, dite_eq_left hk]
      have hspec := Classical.choose_spec (hfresh_of_yes (B k) hk)
      rw [hBk1, List.map_cons, List.nodup_cons]
      refine ⟨⟨?_, hnd⟩, ?_⟩
      · intro hmem
        obtain ⟨b, hb_mem, hb_eq⟩ := List.mem_map.mp hmem
        have hz := hcutT_zero (B k) b hb_mem
        rw [hb_eq] at hz
        exact hspec.2.2 hz
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨_, hspec.2.1, rfl⟩
        · exact hsub x hx'
  have hSfin : (Prod.fst '' Z a p).Finite := hfin.image Prod.fst
  have hex_stop : ∃ k, o (cutT (B k)).1 = false := by
    by_contra hno
    push Not at hno
    have hall : ∀ i, o (cutT (B i)).1 = true := fun i =>
      Bool.eq_true_of_not_eq_false (hno i)
    set N := (Prod.fst '' Z a p).ncard + 1
    obtain ⟨hnd, hsub⟩ := hB_in_X N (fun i _ => hall i)
    have hlen : (B N).length = N := by
      clear hnd hsub
      induction N with
      | zero => rfl
      | succ k ih =>
        have hk : o (cutT (B k)).1 = true := hall k
        simp only [hB_succ, nextB, dite_eq_left hk, List.length_cons, ih]
    have hcard_le : ((B N).map (val a)).length ≤ (Prod.fst '' Z a p).ncard := by
      rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ hSfin
      intro x hx
      exact hsub x (List.mem_toFinset.mp hx)
    rw [List.length_map, hlen] at hcard_le
    omega
  let n := Nat.find hex_stop
  have hn_false : o (cutT (B n)).1 = false := Nat.find_spec hex_stop
  have hn_lt : ∀ i < n, o (cutT (B i)).1 = true := fun i hi =>
    Bool.eq_true_of_not_eq_false (Nat.find_min hex_stop hi)
  have hreach : ∀ i ≤ n, ∀ rest : List Bool,
      step ((l, p), List.replicate i true ++ rest) = PFun.fix F ((l, p), B i, rest) := by
    intro i
    induction i with
    | zero =>
      intro _ rest
      rfl
    | succ i ih =>
      intro hi rest
      have hilt : i < n := hi
      have hiyes : o (cutT (B i)).1 = true := hn_lt i hilt
      have hspec := Classical.choose_spec (hfresh_of_yes (B i) hiyes)
      have hBi1 : B (i + 1) = (Classical.choose (hfresh_of_yes (B i) hiyes)).1 :: B i := by
        simp only [hB_succ, nextB, dite_eq_left hiyes]
      have hrep : List.replicate (i + 1) true ++ rest = List.replicate i true ++ (true :: rest) := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hrep, ih (Nat.le_of_lt hilt) (true :: rest)]
      apply PFun.fix_fwd_eq
      change Sum.inr ((l, p), B (i + 1), rest) ∈ F ((l, p), B i, true :: rest)
      rw [hBi1]
      dsimp only [F, FieldPositiveListProtocolAux.stepF]
      refine Part.mem_bind (hcutT_mem (B i)) ?_
      simp only [List.head?_cons, FieldPositiveListProtocolAux.branch, Bool.cond_true, List.tail_cons]
      exact Part.mem_map _ hspec.1
  let w := (cutT (B n)).2.2.2
  let m := FieldPositiveListProtocolAux.heightBound l w
  have hw_all : ∀ u, u ∈ pts a w ↔ u ∈ Z a p := by
    intro u
    rw [hcutT_pts (B n)]
    refine ⟨And.left, fun hu => ⟨hu, ?_⟩⟩
    by_contra hne
    have hnonempty : (Z a (cutT (B n)).1).Nonempty := by
      obtain ⟨v, hv, _⟩ := (hcutT_bij (B n)).surjOn ⟨hu, hne⟩
      exact ⟨v, hv⟩
    have htrue := (ho _ (hcutT_legal (B n))).mpr hnonempty
    rw [hn_false] at htrue
    exact Bool.false_ne_true htrue
  refine ⟨n, B, w, m, hB0, ?_, hcutT_nodup (B n), hw_all, ?_, ?_⟩
  · rw [hreach n le_rfl [false]]
    apply PFun.fix_stop
    dsimp only [F, FieldPositiveListProtocolAux.stepF]
    refine Part.mem_bind (hcutT_mem (B n)) ?_
    simp only [List.head?_cons, FieldPositiveListProtocolAux.branch, Bool.cond_false]
    exact Part.mem_some _
  · intro u hu
    obtain ⟨xy, hxy_mem, hxy_eq⟩ := List.mem_map.mp ((hw_all u).mpr hu)
    rw [← hxy_eq]
    exact FieldPositiveListProtocolAux.heightBound_spec a hvalid.1 w hxy_mem
  · intro i hi
    refine ⟨cutT (B i), hcutT_mem (B i), ?_, hcutT_legal (B i), ?_, ?_⟩
    · have hstep_eq := hreach i hi []
      rw [List.append_nil] at hstep_eq
      rw [hstep_eq]
      apply PFun.fix_stop
      dsimp only [F, FieldPositiveListProtocolAux.stepF]
      refine Part.mem_bind (hcutT_mem (B i)) ?_
      simp only [List.head?_nil]
      exact Part.mem_some _
    · constructor
      · intro htrue
        by_contra hge
        have heq : i = n := le_antisymm hi (Nat.le_of_not_lt hge)
        subst heq
        rw [hn_false] at htrue
        exact Bool.false_ne_true htrue
      · exact hn_lt i
    · intro hilt
      have hiyes : o (cutT (B i)).1 = true := hn_lt i hilt
      have hspec := Classical.choose_spec (hfresh_of_yes (B i) hiyes)
      refine ⟨(Classical.choose (hfresh_of_yes (B i) hiyes)).1,
        (Classical.choose (hfresh_of_yes (B i) hiyes)).2,
        hspec.2.1, hspec.2.2, ?_⟩
      simp only [hB_succ, nextB, dite_eq_left hiyes]
