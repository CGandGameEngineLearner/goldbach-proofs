import Mathlib
import Conjectures.CenterManuscripts.FieldRankFromPlane
import Conjectures.CenterManuscripts.FieldSystemWitness

/-!
Search for a primitive generator in the subalgebra itself, carrying two
independent checks. RankPlane.legal_algorithm tests the proposed minimal
polynomial, and canonical ambient codes test the recovery of every input.
The sum/product and Horner routines are adapted from my LaurentCertificateEnumeration.
-/

noncomputable section
namespace SubPresentation
open FieldSysCommon
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (a : K)
abbrev B := List A
abbrev D := List B
def plus (v : B) := v.foldr addA []
def times (v : B) := v.foldr mulA [1]
def expr (d : D) := plus (d.map times)

def permitted (s : B) (v : A) : Bool := (v.length == 1) || s.any (fun u => decide (u = v))
def allowed (s : B) (d : D) := ∀ m ∈ d, ∀ v ∈ m, permitted s v = true
def span (a : K) (s : B) := Algebra.adjoin ℚ (↑(s.map (val a)).toFinset : Set K)
lemma val_nil : val a [] = 0 := by simp [val, pol]
lemma val_one : val a [1] = 1 := by rw [val_cons, val_nil]; simp

lemma val_plus (v : B) : val a (plus v) = (v.map (val a)).sum := by
  induction v with
  | nil => exact val_nil a
  | cons x v ih => simp only [plus, List.foldr_cons, val_addA, List.map_cons, List.sum_cons] at *; rw [ih]

lemma val_times (v : B) : val a (times v) = (v.map (val a)).prod := by
  induction v with
  | nil => exact val_one a
  | cons x v ih => simp only [times, List.foldr_cons, val_mulA, List.map_cons, List.prod_cons] at *; rw [ih]

lemma val_expr (d : D) :
    val a (expr d) = (d.map fun m => (m.map (val a)).prod).sum := by
  simp [expr, val_plus, Function.comp_def, val_times]

lemma expr_sound {s : B} {d : D} (h : allowed s d) : val a (expr d) ∈ span a s := by
  rw [val_expr]
  refine Subalgebra.list_sum_mem _ fun z hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hz
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have hv' := h m hm v hv
  simp [permitted] at hv'
  rcases hv' with h|h
  · obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp h
    rw [val_cons, val_nil, zero_mul, add_zero]
    exact (span a s).algebraMap_mem q
  exact Algebra.subset_adjoin (by simp only [List.mem_toFinset, Finset.mem_coe]; exact List.mem_map.mpr ⟨v,h,rfl⟩)
lemma expr_mul (d e : D) :
    val a (expr (d.flatMap fun m => e.map (m ++ ·))) = val a (expr d) * val a (expr e) := by
  simp only [val_expr]
  induction d with
  | nil => simp
  | cons m d ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, add_mul]
    congr 1
    simp only [List.map_map, Function.comp_def, List.map_append, List.prod_append]
    exact List.sum_map_mul_left e (fun v => (v.map (val a)).prod) _


lemma complete (s : B) {x : K} (hx : x ∈ span a s) :
    ∃ d : D, allowed s d ∧ val a (expr d) = x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨[[v]], by simp [allowed,permitted,hv], by simp [val_expr]⟩
  | algebraMap q =>
    exact ⟨[[[q]]], by simp [allowed,permitted], by simp [val_expr,val_cons,val_nil]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u ++ v, ?_, by simp [val_expr]⟩
    intro m hm
    exact (List.mem_append.mp hm).elim (hu m) (hv m)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u.flatMap (fun m => v.map (m ++ ·)), ?_, expr_mul a u v⟩
    intro m hm z hz
    obtain ⟨f, hf, hfm⟩ := List.mem_flatMap.mp hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfm
    exact (List.mem_append.mp hz).elim (hu f hf z) (hv g hg z)
def substA (t x : A) := x.foldr (fun q z => addA [q] (mulA z t)) []

lemma subst_eq (t x : A) : val a (substA t x) = val (val a t) x := by
  induction x with
  | nil => simp [substA, val_nil]
  | cons q x ih =>
    change val a (addA [q] (mulA (substA t x) t)) = _
    rw [val_addA, val_mulA, ih, val_cons, val_nil, zero_mul, add_zero, val_cons]

lemma primitive (s : B) : ∃ b : K, Algebra.adjoin ℚ ({b} : Set K) = span a s := by
  let S : Set K := ↑(s.map (val a)).toFinset
  let _ : Finite (IntermediateField ℚ K) := Field.finite_intermediateField_of_exists_primitive_element ℚ K (Field.exists_primitive_element ℚ K)
  obtain ⟨b,hb⟩ := Field.exists_primitive_element_of_finite_intermediateField ℚ K
    (IntermediateField.adjoin ℚ S)
  refine ⟨b, ?_⟩
  unfold span
  simpa only [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)] using
    congrArg IntermediateField.toSubalgebra hb

lemma recover (b : K) (v : List K) (h : ∀ x ∈ v, x ∈ Algebra.adjoin ℚ ({b} : Set K)) :
    ∃ c : B, c.map (val b) = v := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons x v ih =>
    have he := h x (by simp)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at he
    obtain ⟨p,rfl⟩ := he
    obtain ⟨t,rfl⟩ := pol_onto p
    obtain ⟨c,hc⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨t::c, by rw [List.map_cons, hc]; rfl⟩

abbrev Input := A × B
abbrev W := D × A × B
def canonList (l : A) (s : B) := s.map (fun t => canon (l,t))
def check (f : A → Bool) (x : Input) (w : W) : Bool :=
  (w.1.all (fun m => m.all (permitted x.2))) &&
    (f w.2.1 && (eqA x.1 (substA (expr w.1) w.2.1) [] &&
      decide (canonList x.1 (w.2.2.map (substA (expr w.1))) = canonList x.1 x.2)))

def emit (w : W) : A × A × B := (expr w.1,w.2)

lemma canonList_eq {l : A} (hl : minpoly ℚ a = pol l) (v w : B) :
    canonList l v = canonList l w ↔ v.map (val a) = w.map (val a) := by
  induction v generalizing w with
  | nil => cases w <;> simp [canonList]
  | cons t v ih =>
    cases w with
    | nil => simp [canonList]
    | cons y w =>
      simp only [canonList,List.map_cons,List.cons.injEq,canon_eq_iff a hl]
      exact and_congr_right fun _ => ih w

variable {f : A → Bool}
lemma check_spec (hf : ∀ l, f l = true ↔ RankPlane.Legal l)
    {l : A} (hl : minpoly ℚ a = pol l) (s : B) (w : W) :
    check f (l,s) w = true ↔ allowed s w.1 ∧ RankPlane.Legal w.2.1 ∧
      val (val a (expr w.1)) w.2.1 = 0 ∧
      w.2.2.map (val (val a (expr w.1))) = s.map (val a) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, hf, eqA_iff a hl, decide_eq_true_eq,
    canonList_eq a hl, List.map_map, Function.comp_def, subst_eq, val_nil, allowed]

lemma exists_check (hf : ∀ l, f l = true ↔ RankPlane.Legal l)
    {l : A} (hl : minpoly ℚ a = pol l) (s : B) : ∃ w, check f (l,s) w := by
  obtain ⟨b,hb⟩ := primitive a s
  obtain ⟨d,hd,rfl⟩ := complete a s (show b ∈ span a s by
    rw [← hb]; exact Algebra.subset_adjoin (Set.mem_singleton _))
  obtain ⟨p,hp⟩ := pol_onto (minpoly ℚ (val a (expr d)))
  obtain ⟨c,hc⟩ := recover (val a (expr d)) (s.map (val a)) (by
    rw [hb]
    exact fun x hx => Algebra.subset_adjoin (show x ∈ (↑(s.map (val a)).toFinset : Set K)
      from List.mem_toFinset.mpr hx))
  refine ⟨(d,p,c),(check_spec a hf hl s _).mpr ⟨hd,?_,?_,hc⟩⟩
  · change (pol p).Monic ∧ Irreducible (pol p)
    rw [hp]
    exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral _),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral _)⟩
  · change Polynomial.aeval _ (pol p) = 0
    rw [hp, minpoly.aeval]

lemma sound (hf : ∀ l, f l = true ↔ RankPlane.Legal l)
    {l : A} (hl : minpoly ℚ a = pol l) {s : B} {w : W} (h : check f (l,s) w) :
    let b := val a (expr w.1)
    minpoly ℚ b = pol w.2.1 ∧ Algebra.adjoin ℚ ({b} : Set K) = span a s ∧
      w.2.2.map (val b) = s.map (val a) := by
  obtain ⟨hd,hp,hz,he⟩ := (check_spec a hf hl s w).mp h
  refine ⟨(minpoly.eq_of_irreducible_of_monic hp.2 hz hp.1).symm,le_antisymm ?_ ?_,he⟩
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (expr_sound a hd))
  · apply Algebra.adjoin_le
    intro y hy
    have hy' := List.mem_toFinset.mp hy
    rw [← he] at hy'
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy'
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨pol q,rfl⟩

open Computable
variable {X : Type} [Primcodable X]

lemma eqC {l x y : X → A} (cl : Computable l) (cx : Computable x) (cy : Computable y) :
    Computable (fun v => eqA (l v) (x v) (y v)) :=
  eqAC.comp (g := fun v => (l v,x v,y v)) (cl.pair (cx.pair cy))

lemma andC {f g : X → Bool} (cf : Computable f) (cg : Computable g) :
    Computable (fun v => f v && g v) := Primrec.and.to_comp.comp cf cg

lemma plusC : Computable plus :=
  foldC Computable.id (const []) (addAC.comp (fst.comp snd) (snd.comp snd)).to₂

lemma timesC : Computable times :=
  foldC Computable.id (const [1]) (mulAC.comp (fst.comp snd) (snd.comp snd)).to₂

lemma exprC : Computable expr :=
  plusC.comp (mapC Computable.id (timesC.comp snd).to₂)
lemma substC {t x : X → A} (ct : Computable t) (cx : Computable x) :
    Computable (fun v => substA (t v) (x v)) := by
  unfold substA
  refine foldC (b := fun v q => addA [q.1] (mulA q.2 (t v))) cx (const ([] : A)) (Computable₂.mk ?_)
  exact addAC.comp (list_cons.comp (fst.comp snd) (const []))
    (mulAC.comp (snd.comp snd) (ct.comp fst))

lemma permittedC {s : X → B} {t : X → A} (cs : Computable s) (ct : Computable t) :
    Computable (fun x => permitted (s x) (t x)) :=
  Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp (list_length.comp ct) (const 1))
    (anyC cs (Primrec.eq.decide.to_comp.comp snd (ct.comp fst)).to₂)

lemma canonListC {l : X → A} {s : X → B} (cl : Computable l) (cs : Computable s) :
    Computable (fun x => canonList (l x) (s x)) :=
  mapC cs (canonC.comp ((cl.comp fst).pair snd)).to₂

lemma checkC (cf : Computable f) : Computable₂ (check f) := by
  apply Computable₂.mk
  have cl : Computable (fun z : Input × W => z.1.1) := fst.comp fst
  have cy : Computable (fun z : Input × W => z.1.2) := snd.comp fst
  have cd : Computable (fun z : Input × W => z.2.1) := fst.comp snd
  have cp : Computable (fun z : Input × W => z.2.2.1) := fst.comp (snd.comp snd)
  have cv : Computable (fun z : Input × W => z.2.2.2) := snd.comp (snd.comp snd)
  have ce := exprC.comp cd
  unfold check
  refine andC ?_ ?_
  · refine allC cd (Computable₂.mk ?_)
    exact allC snd (permittedC (cy.comp (fst.comp fst)) snd).to₂
  exact
    (andC (cf.comp cp) (andC (eqC cl (substC ce cp) (const []))
      (Primrec.eq.decide.to_comp.comp
        (canonListC cl (mapC cv (substC (ce.comp fst) snd).to₂)) (canonListC cl cy))))

lemma emitC : Computable emit := (exprC.comp fst).pair snd

end SubPresentation
end

theorem Conjectures.CenterManuscripts.SubringPrimitivePresentation : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); ∃ f : A × List A →. (A × A × List A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ g : List A, ∃ r ∈ f (l,g), let b := val a r.1; minpoly ℚ b = pol r.2.1 ∧ Algebra.adjoin ℚ ({b} : Set K) = Algebra.adjoin ℚ (↑(g.map (val a)).toFinset : Set K) ∧ r.2.2.map (val b) = g.map (val a)) := by
  intro A P pol valid val
  obtain ⟨f,cf,hf⟩ := RankPlane.legal_algorithm
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (SubPresentation.checkC cf)
  refine ⟨fun x => (g x).map SubPresentation.emit,
    cg.map (SubPresentation.emitC.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hl s
  obtain ⟨w,hw,h⟩ := hg (l,s) (SubPresentation.exists_check a hf hl.1 s)
  exact ⟨_, Part.mem_map SubPresentation.emit hw, SubPresentation.sound a hf hl.1 h⟩
