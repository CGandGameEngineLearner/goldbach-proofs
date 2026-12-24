import Mathlib
import Conjectures.CenterManuscripts.SubringIntegralMultiplier
import Conjectures.CenterManuscripts.SubringExtendMultiplier
import Conjectures.CenterManuscripts.SubringExpressionRecovery

/- We compute separated coordinate multiples independently, then take
a common multiple of their products with the projected conductors.
The word presentation is shared with my ReducedRingEnumeration proof.
Goldbach dependency closure e3610fef004f supplies SubringExtendMultiplier,
SubringIntegralMultiplier and the FieldWords evaluator. -/
namespace JointConductor
open scoped Classical
open FieldSysCommon MvPolynomial
abbrev T := FieldWords.T
abbrev B := FieldWords.B
abbrev Cell := A × B
abbrev W := List Cell
abbrev Ix (d : W) := Fin d.length
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
def legal (n : ℕ) (t : T) : Prop := ∀ m ∈ t, ∀ i ∈ m.2, i < n

noncomputable section

def sym (n i : ℕ) : Poly n := if h : i < n then X ⟨i,h⟩ else 0
def word (n : ℕ) (t : T) : Poly n :=
  (t.map fun u => (u.1 : Poly n) * (u.2.map (sym n)).prod).sum

def rel (n : ℕ) (s : List T) := Ideal.span (word n '' (↑s.toFinset : Set T))
abbrev R (n : ℕ) (s : List T) := Poly n ⧸ rel n s
def elem (n : ℕ) (s : List T) (t : T) := Ideal.Quotient.mk (rel n s) (word n t)


lemma represent (n : ℕ) (f : Poly n) : ∃ t, legal n t ∧ word n t = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨[(a,[])],by simp [legal],by simp [word]⟩
  | add f g h k =>
    obtain ⟨t,th,rfl⟩ := h
    obtain ⟨u,uh,rfl⟩ := k
    exact ⟨t ++ u,fun m h => (List.mem_append.mp h).elim (th m) (uh m),by simp [word]⟩
  | mul_X f i h =>
    obtain ⟨t,th,rfl⟩ := h
    refine ⟨t.map (fun m => (m.1,m.2 ++ [i.val])),?_,?_⟩
    · intro m hm j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hj with h | h
      · exact th _ hu j h
      · rw [List.mem_singleton.mp h]
        exact i.isLt
    · induction t with
      | nil => simp [word]
      | cons m t ih =>
        simp only [word,List.map_cons,List.sum_cons,List.map_append,List.prod_append,
          List.map_nil,List.prod_cons,List.prod_nil,mul_one] at *
        rw [add_mul, mul_assoc, ih (fun a h => th a (List.mem_cons_of_mem _ h))]
        simp [sym]

def gens {K : Type} [Field K] [NumberField K] (a : K) (g : B) :=
  (↑(g.map (val a)).toFinset : Set K)
def order {K : Type} [Field K] [NumberField K] (a : K) (g : B) :=
  Algebra.adjoin ℤ (gens a g)
def normRing {K : Type} [Field K] [NumberField K] (a : K) (g : B) :=
  Algebra.adjoin ℤ (gens a g ∪ {x : K | IsIntegral ℤ x})

variable {n : ℕ} {s : List T} {d : W} {K : Ix d → Type}
  [∀ i, Field (K i)] [∀ i, NumberField (K i)]

structure Frame (a : ∀ i, K i) (j : R n s →+* ∀ i, K i) : Prop where
  minp : ∀ i, minpoly ℚ (a i) = pol (d.get i).1
  size : ∀ i, (d.get i).2.length = n
  var : ∀ (i : Ix d) (u : Fin n), j (Ideal.Quotient.mk (rel n s) (X u)) i =
    val (a i) ((d.get i).2.getD u.val [])
  span : ∀ z : ∀ i, K i, ∃ b : ℕ, 0 < b ∧ ∃ x, j x = b • z

variable {a : ∀ i, K i} {j : R n s →+* ∀ i, K i} (H : Frame a j)

include H in
lemma project (i : Ix d) (t : T) :
    j (elem n s t) i = FieldWords.ev (a i) (d.get i).2 t := by
  let π := ((Pi.evalRingHom K i).comp j).comp (Ideal.Quotient.mk (rel n s))
  have h (k : ℕ) :
      π (sym n k) = (((d.get i).2.map (val (a i))).getD k 0) := by
    have e := List.getD_map (d.get i).2 [] (n := k) (val (a i))
    rw [FieldWords.zero] at e
    rw [e]
    unfold sym
    split
    · exact H.var i _
    · rw [map_zero,List.getD_eq_default _ _ (by rw [H.size]; omega),FieldWords.zero]
  change π (word n t) = _
  simp only [word,FieldWords.ev,map_list_sum,List.map_map,Function.comp_def,map_mul,
    map_intCast,map_list_prod,h]
  rfl


abbrev Ticket := ℕ × T
def aim (v : ℕ × ℕ) (r : ℕ) : A :=
  cond (decide (r = v.1)) [(v.2 : ℚ)] []
def job (z : (W × ℕ) × Ticket) (r : ℕ) : Bool :=
  let c := z.1.1.getD r ([],[])
  eqA c.1 (FieldWords.run c.2 z.2.2) (aim (z.1.2,z.2.1) r)
def test (i : W × ℕ) (t : Ticket) :=
  decide (0 < t.1) && (List.range i.1.length).all (job (i,t))

section
open Computable
theorem aimC : Computable₂ aim := by
  have c : Computable (fun n : ℕ => (n : ℚ)) :=
    (FieldWords.intC.comp primrec_int_ofNat.to_comp).of_eq (by intro n; simp)
  exact (Computable.cond (Primrec.eq.decide.to_comp.comp snd (fst.comp fst))
    (list_cons.comp (c.comp (snd.comp fst)) (const [])) (const [])).to₂

theorem jobC : Computable₂ job := by
  have c : Computable (fun z : ((W × ℕ) × Ticket) × ℕ =>
      z.1.1.1.getD z.2 ([],[])) :=
    (Primrec.list_getD ([],[])).to_comp.comp (fst.comp (fst.comp fst)) snd
  exact (eqAC.comp ((fst.comp c).pair
    ((FieldWords.runC.comp (snd.comp c) (snd.comp (snd.comp fst))).pair
      (aimC.comp ((snd.comp (fst.comp fst)).pair (fst.comp (snd.comp fst))) snd)))).to₂

theorem testC : Computable₂ test :=
  (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (const 0) (fst.comp snd))
    (FieldSysCommon.allC (Primrec.list_range.to_comp.comp
      (Primrec.list_length.to_comp.comp (fst.comp fst))) jobC)).to₂
end

def isolated (j : R n s →+* ∀ k, K k) (i : Ix d) (m : ℕ) : Prop :=
  ∃ x, ∀ k, j x k = if k = i then (m : K k) else 0

include H in
lemma tested (i : Ix d) (t : Ticket) :
    test (d,i.val) t = true ↔ 0 < t.1 ∧
      ∀ k : Ix d, j (elem n s t.2) k = if k = i then (t.1 : K k) else 0 := by
  have e (k : Ix d) : job ((d,i.val),t) k.val = true ↔
      j (elem n s t.2) k = if k = i then (t.1 : K k) else 0 := by
    simp only [job,List.getD_eq_getElem _ _ k.isLt]
    change eqA (d.get k).1 (FieldWords.run (d.get k).2 t.2) _ = true ↔ _
    rw [eqA_iff _ (H.minp k),FieldWords.run_ok,project H]
    by_cases h : k = i
    · simp [aim,h,val_cons,FieldWords.zero]
    · have h' : k.val ≠ i.val := fun e => h (Fin.ext e)
      simp [aim,h,h',FieldWords.zero]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact and_congr_right fun _ => ⟨fun h k => (e k).mp (h _ k.isLt),
    fun h k hk => (e ⟨k,hk⟩).mpr (h _)⟩

include H in
lemma possible (i : Ix d) : ∃ t, test (d,i.val) t = true := by
  let z (k : Ix d) : K k := if k = i then 1 else 0
  obtain ⟨b,hb,x,hx⟩ := H.span z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t,-,rfl⟩ := represent n p
  refine ⟨(b,t),(tested H i _).mpr ⟨hb,?_⟩⟩
  intro k
  unfold elem
  rw [hx,Pi.smul_apply,nsmul_eq_mul]
  by_cases e : k = i <;> simp [z,e]


/- A finite family of searches with positive answers can be combined
into a search for a positive common multiple, on the joint domain. -/
section
open Computable
variable {U : Type} [Primcodable U]
def gather (f : U → ℕ →. ℕ) (u : U) (m : ℕ) : Part ℕ :=
  Nat.rec (Part.some 1) (fun i r => r.bind fun v => (f u i).map (v * ·)) m

theorem gatherP {f : U → ℕ →. ℕ} (cf : Partrec₂ f) {len : U → ℕ} (cl : Computable len) :
    Partrec (fun u => gather f u (len u)) := by
  have h : Partrec₂ (fun (u : U) (z : ℕ × ℕ) => (f u z.1).map (z.2 * ·)) :=
    ((cf.comp fst (fst.comp snd)).map
      (Primrec.nat_mul.to_comp.comp (snd.comp (snd.comp fst)) snd).to₂).to₂
  exact Partrec.nat_rec cl (Partrec.const' (Part.some 1)) h

omit [Primcodable U] in
theorem gather_ok {f : U → ℕ →. ℕ} {u : U} (m : ℕ)
    (h : ∀ i < m, ∃ c ∈ f u i, 0 < c) :
    ∃ c ∈ gather f u m, 0 < c ∧ ∀ i < m, ∀ b ∈ f u i, b ∣ c := by
  induction m with
  | zero => exact ⟨1,Part.mem_some _,by simp⟩
  | succ m ih =>
    obtain ⟨v,hv,pv,dv⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b,hb,pb⟩ := h m (by omega)
    refine ⟨v*b,Part.mem_bind_iff.mpr ⟨v,hv,Part.mem_map (v * ·) hb⟩,mul_pos pv pb,?_⟩
    intro i hi k hk
    by_cases e : i = m
    · subst i
      rw [Part.mem_unique hk hb]
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (dv i (by omega) k hk) _

def sizes (f : Cell →. ℕ) (t : W × ℕ →. Ticket) (d : W) (i : ℕ) : Part ℕ :=
  (f (d.getD i ([],[]))).bind fun b => (t (d,i)).map fun w => b*w.1

theorem sizesP {f : Cell →. ℕ} (cf : Partrec f) {t : W × ℕ →. Ticket} (ct : Partrec t) :
    Partrec₂ (sizes f t) := by
  have h : Partrec₂ (fun (z : W × ℕ) (b : ℕ) => (t z).map fun w => b*w.1) :=
    ((ct.comp fst).map (Primrec.nat_mul.to_comp.comp (snd.comp fst) (fst.comp snd)).to₂).to₂
  exact ((cf.comp ((Primrec.list_getD ([],[])).to_comp.comp fst snd)).bind h).to₂
end

def Local (a : ∀ i, K i) (j : R n s →+* ∀ i, K i) (i : Ix d) (c : ℕ) : Prop :=
  ∃ b m : ℕ, c = b*m ∧ isolated j i m ∧
    ∀ z ∈ normRing (a i) (d.get i).2, (b : K i)*z ∈ order (a i) (d.get i).2

include H in
theorem liftOne (i : Ix d) {c : ℕ} (hc : Local a j i c) (z : K i)
    (hz : z ∈ normRing (a i) (d.get i).2) :
    ∃ x, j x i = (c : K i) * z ∧ ∀ k, k ≠ i → j x k = 0 := by
  obtain ⟨b,m,rfl,⟨x,hx⟩,hb⟩ := hc
  obtain ⟨w,-,hw⟩ := FieldWords.represent _ _ _ (hb z hz)
  refine ⟨x * elem n s w,?_,?_⟩
  · rw [map_mul,Pi.mul_apply,hx,ite_eq_left rfl,project H,hw,Nat.cast_mul]
    ring
  intro k hk
  rw [map_mul,Pi.mul_apply,hx,ite_eq_right hk,zero_mul]


lemma assemble {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    {L : I → Type} [∀ i, Field (L i)] (φ : S →+* ∀ i, L i)
    (z : ∀ i, L i) (c : ℕ)
    (hr : ∀ i, ∃ (b q : ℕ) (x : S), c = b*q ∧ φ x i = (b : L i)*z i ∧
      ∀ k, k ≠ i → φ x k = 0) :
    ∃ x, φ x = c • z := by
  choose b q y e h w using hr
  refine ⟨∑ i, q i • y i,?_⟩
  ext k
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single k]
  · rw [map_nsmul,Pi.smul_apply,Pi.smul_apply,h,nsmul_eq_mul,nsmul_eq_mul,e k,Nat.cast_mul]
    ring
  · intro i _ hi
    rw [map_nsmul,Pi.smul_apply,w i k (Ne.symm hi),smul_zero]
  · simp

include H in
lemma combine {c : ℕ} (hc : ∀ i, ∃ b, Local a j i b ∧ b ∣ c) (z : ∀ i, K i)
    (hz : ∀ i, z i ∈ normRing (a i) (d.get i).2) : ∃ x, j x = c • z := by
  apply assemble j z c
  intro i
  obtain ⟨b,hb,q,hq⟩ := hc i
  obtain ⟨x,hx,xx⟩ := liftOne H i hb _ (hz i)
  exact ⟨b,q,x,hq,hx,xx⟩

end
end JointConductor

open JointConductor Conjectures.CenterManuscripts in
theorem Conjectures.CenterManuscripts.ReducedRingConductor : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let T := List (ℤ × List ℕ); let legal := fun (n : ℕ) (u : T) => ∀ t ∈ u, ∀ i ∈ t.2, i < n; let word := fun (n : ℕ) (u : T) => (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum; let rel := fun n (s : List T) => Ideal.span (word n '' (↑s.toFinset : Set T)); let Q := fun n s => MvPolynomial (Fin n) ℤ ⧸ rel n s; let elem := fun n s u => Ideal.Quotient.mk (rel n s) (word n u); let ok := fun n s => (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)); let W := List (A × B); let view := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) => d ≠ [] ∧ Function.Injective j ∧ (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤ ∧ ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val (a i) ((d.get i).2.getD u.val [])) ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z; let cond := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) => 0 < c ∧ ∀ z : (∀ i, K i), (∀ i, z i ∈ O (a i) (d.get i).2) → ∃ x : Q n s, j x = c • z; ∃ g : ℕ × List T × W →. ℕ, Partrec g ∧ ∀ (n : ℕ) (s : List T), ok n s → ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)), view n s d K a j → ∃ c ∈ g (n,s,d), cond n s d K a j c) := by
  classical
  intro A P pol valid val Z B S R O T legal word rel Q elem ok W view cond
  obtain ⟨f,cf,hf⟩ := SubringExtendMultiplier SubringIntegralMultiplier
  obtain ⟨t,ct,ht⟩ := FieldSysCommon.search testC
  have cg := gatherP (sizesP cf ct) (Primrec.list_length (α := Cell)).to_comp
  refine ⟨fun z => gather (sizes f t) z.2.2 z.2.2.length,
    cg.comp (Computable.snd.comp Computable.snd),?_⟩
  intro n s _ d K _ _ a j h
  obtain ⟨-,_,h,span⟩ := h
  have H : Frame a j := ⟨fun i => (h i).1.1,fun i => (h i).2.1,
    fun i => (h i).2.2.2,span⟩
  have each (i : Ix d) : ∃ b ∈ sizes f t d i.val, 0 < b ∧ Local a j i b := by
    obtain ⟨b,hb,hb0,hl⟩ := hf (K i) (a i) _ (h i).1 _ (h i).2.2.1
    obtain ⟨w,hw,hw'⟩ := ht (d,i.val) (possible H i)
    obtain ⟨hpos,hsep⟩ := (tested H i w).mp hw'
    refine ⟨b*w.1,?_,mul_pos hb0 hpos,b,w.1,rfl,⟨elem n s w.2,hsep⟩,hl⟩
    unfold sizes
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map (fun w => b*w.1) hw⟩
  obtain ⟨c,hm,hp,hdiv⟩ := gather_ok (f := sizes f t) (u := d) d.length
    (fun i hi => by obtain ⟨b,hb,hb0,-⟩ := each ⟨i,hi⟩; exact ⟨b,hb,hb0⟩)
  refine ⟨c,hm,hp,combine H ?_⟩
  intro i
  obtain ⟨b,hb,-,hl⟩ := each i
  exact ⟨b,hl,hdiv i.val i.isLt b hb⟩
