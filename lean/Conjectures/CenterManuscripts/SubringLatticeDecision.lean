import Mathlib
import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.SubringExpressionRecovery

namespace IntegralSpans
open FieldSysCommon NumberField Computable
noncomputable section
abbrev B := List A
abbrev Input := A × B × A
abbrev Witness := Bool × List (A × A) × A

def lin (p : List (A × A)) := p.foldr (fun q a => addA (mulA q.1 q.2) a) []
def good (f : A × A → Bool) (l : A) (s : B) (w : A × A) :=
  f (l,w.1) && s.any fun t => decide (t = w.2)
def yes (f : A × A → Bool) (p : Input) (w : List (A × A)) :=
  w.all (good f p.1 p.2.1) && eqA p.1 (lin w) p.2.2
def no (f : A × A → Bool) (p : Input) (y : A) :=
  p.2.1.all (fun t => f (p.1,mulA y t)) && !f (p.1,mulA y p.2.2)
def check (f : A × A → Bool) (p : Input) (w : Witness) :=
  (w.1 && yes f p w.2.1) || (!w.1 && no f p w.2.2)

set_option maxHeartbeats 760000 in
lemma linC : Computable lin := by
  refine foldC (b := fun (_ : List (A × A)) (r : (A × A) × A) => addA (mulA r.1.1 r.1.2) r.2) Computable.id (const []) ?_
  exact .mk (addAC.comp (mulAC.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)))
    (snd.comp snd))

variable {f : A × A → Bool}

set_option maxHeartbeats 760000 in
lemma yesC (cf : Computable f) : Computable₂ (yes f) := by
  have v : Computable (fun p : Input × List (A × A) => (p.1.1,lin p.2,p.1.2.2)) :=
    (fst.comp fst).pair ((linC.comp snd).pair (snd.comp (snd.comp fst)))
  have e : Computable (fun p : Input × List (A × A) => eqA p.1.1 (lin p.2) p.1.2.2) :=
    (eqAC.comp v).of_eq (fun _ => rfl)
  refine .mk (Primrec.and.to_comp.comp ?_ e)
  refine allC (g := fun (p : Input × List (A × A)) (x : A × A) => good f p.1.1 p.1.2.1 x) snd (.mk ?_)
  refine Primrec.and.to_comp.comp (cf.comp
    ((fst.comp (fst.comp fst)).pair (fst.comp snd))) ?_
  exact anyC (g := fun (z : (Input × List (A × A)) × (A × A)) (t : A) => decide (t = z.2.2)) (fst.comp (snd.comp (fst.comp fst)))
    (.mk (Primrec.eq.decide.to_comp.comp snd (snd.comp (snd.comp fst))))

set_option maxHeartbeats 760000 in
lemma noC (cf : Computable f) : Computable₂ (no f) := by
  refine .mk (Primrec.and.to_comp.comp ?_ (Primrec.not.to_comp.comp
    (cf.comp ((fst.comp fst).pair (mulAC.comp snd (snd.comp (snd.comp fst)))))))
  exact allC (g := fun (p : Input × A) (t : A) => f (p.1.1,mulA p.2 t)) (fst.comp (snd.comp fst))
    (.mk (cf.comp ((fst.comp (fst.comp fst)).pair (mulAC.comp (snd.comp fst) snd))))

set_option maxHeartbeats 760000 in
lemma checkC (cf : Computable f) : Computable₂ (check f) := by
  exact .mk (Primrec.or.to_comp.comp (Primrec.and.to_comp.comp (fst.comp snd)
    ((yesC cf).comp fst (fst.comp (snd.comp snd)))) (Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (fst.comp snd)) ((noC cf).comp fst (snd.comp (snd.comp snd)))))

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A} {s : B}
lemma onto (top : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := by
  intro z
  have mem : z ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [top];trivial
  induction mem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = a := hx
    exact ⟨[0,1],by simp [val_cons,FieldWords.zero]⟩
  | algebraMap q => exact ⟨[q],by simp [val_cons,FieldWords.zero]⟩
  | add _ _ _ _ p q =>
    obtain ⟨u,rfl⟩ := p
    obtain ⟨v,rfl⟩ := q
    exact ⟨addA u v,val_addA ..⟩
  | mul _ _ _ _ p q =>
    obtain ⟨u,rfl⟩ := p
    obtain ⟨v,rfl⟩ := q
    exact ⟨mulA u v,val_mulA ..⟩

def hull (a : K) (s : B) := Submodule.span (RingOfIntegers K) (val a '' (↑s.toFinset : Set A))

def Rep (a : K) (s : B) (x : K) :=
  ∃ w : List (A × A), (∀ t ∈ w, IsIntegral ℤ (val a t.1) ∧ t.2 ∈ s) ∧
    (w.map (fun t => val a t.1 * val a t.2)).sum = x

lemma rep_iff (top : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (x : K) :
    Rep a s x ↔ x ∈ hull a s := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply list_sum_mem
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have k := hw t ht
    have h : val a t.2 ∈ hull a s :=
      Submodule.subset_span ⟨t.2,List.mem_toFinset.mpr k.2,rfl⟩
    exact (hull a s).smul_mem (⟨val a t.1,k.1⟩ : RingOfIntegers K) h
  intro hx
  unfold hull at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t,ht,rfl⟩ := hz
    have one : val a [1] = 1 := by simp [val_cons,FieldWords.zero]
    refine ⟨[([1],t)],?_,by simp [one]⟩
    simpa only [List.forall_mem_singleton,one] using
      And.intro (isIntegral_one (R:=ℤ) (B:=K)) (List.mem_toFinset.mp ht)
  | zero => exact ⟨[],by simp,by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨u,hu,rfl⟩ := p
    obtain ⟨v,hv,rfl⟩ := q
    refine ⟨u++v,?_,by simp⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hv t)
  | smul r _ _ p =>
    obtain ⟨w,hw,rfl⟩ := p
    obtain ⟨q,hq⟩ := onto top r.val
    have iq : IsIntegral ℤ (val a q) := by rw [hq];exact r.property
    refine ⟨w.map (fun t => (mulA q t.1,t.2)),?_,?_⟩
    · intro t ht
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact ⟨by rw [val_mulA];exact iq.mul (hw b hb).1,(hw b hb).2⟩
    rw [Algebra.smul_def,← List.sum_map_mul_left,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,val_mulA,hq,mul_assoc]

lemma lin_val (a : K) (w : List (A × A)) :
    val a (lin w) = (w.map (fun t => val a t.1 * val a t.2)).sum := by
  unfold lin
  induction w <;> simp [*,val_addA,val_mulA,FieldWords.zero]


lemma answer (mn : minpoly ℚ a = pol l) (top : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (accept : ∀ x, f (l,x) = true ↔ IsIntegral ℤ (val a x)) (x : A)
    (dual : val a x ∈ hull a s ↔
      ∀ y : K, (∀ t ∈ s, IsIntegral ℤ (y * val a t)) → IsIntegral ℤ (y * val a x)) :
    (∃ w, check f (l,s,x) w = true) ∧
      (∀ w, check f (l,s,x) w = true → (w.1 = true ↔ val a x ∈ hull a s)) := by
  have positive : (∃ w, yes f (l,s,x) w = true) ↔ val a x ∈ hull a s := by
    rw [← rep_iff top]
    simp [yes,good,eqA_iff a mn,lin_val,accept,Rep]
  have negative : (∃ y, no f (l,s,x) y = true) ↔ val a x ∉ hull a s := by
    rw [dual]
    push Not
    simp only [no,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,accept,val_mulA]
    constructor
    · rintro ⟨y,h,g⟩
      exact ⟨val a y,h,g⟩
    rintro ⟨y,h,g⟩
    obtain ⟨v,rfl⟩ := onto top y
    exact ⟨v,h,g⟩
  constructor
  · by_cases h : val a x ∈ hull a s
    · obtain ⟨w,t⟩ := positive.mpr h
      exact ⟨(true,w,[]),by simp [check,t]⟩
    obtain ⟨y,t⟩ := negative.mpr h
    exact ⟨(false,[],y),by simp [check,t]⟩
  rintro ⟨b,w,y⟩ h
  cases b
  · have bad := negative.mp ⟨y,by simpa [check] using h⟩
    simp [bad]
  have ok := positive.mp ⟨w,by simpa [check] using h⟩
  simp [ok]

end
end IntegralSpans

open IntegralSpans

set_option maxHeartbeats 880000 in

theorem Conjectures.CenterManuscripts.SubringLatticeDecision : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let L := fun {K : Type} [Field K] [NumberField K] (s : Set K) => Submodule.span (NumberField.RingOfIntegers K) s; (∀ (K : Type) [Field K] [NumberField K], ∀ (s : Finset K) (x : K), (x ∈ L (↑s : Set K) ↔ (∀ y : K, (∀ t ∈ s, IsIntegral ℤ (y*t)) → IsIntegral ℤ (y*x)))) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (x : A), ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ L (S a s)))) := by
  classical
  intro A P pol valid val Z B T S R O L h
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨search,cs,hs⟩ := FieldSysCommon.search (checkC cf)
  refine ⟨fun p => (search p).map Prod.fst,cs.map (Computable.fst.comp Computable.snd).to₂,?_⟩
  intro K _ _ a l hl s x
  have e : S a s = FieldSysCommon.val a '' (↑s.toFinset : Set FieldSysCommon.A) := by
    ext z
    simp [S,val,pol,FieldSysCommon.val,FieldSysCommon.pol]
    rfl
  have test := h K (s.map (val a)).toFinset (val a x)
  have d : FieldSysCommon.val a x ∈ hull a s ↔ ∀ y : K,
      (∀ t ∈ s, IsIntegral ℤ (y * FieldSysCommon.val a t)) →
      IsIntegral ℤ (y * FieldSysCommon.val a x) := by
    unfold hull
    rw [← e]
    refine test.trans ?_
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · intro a' y hy
      apply a' y
      rintro t ⟨b,hb,rfl⟩
      exact hy b hb
    intro a' y hy
    exact a' y (fun t ht => hy _ ⟨t,ht,rfl⟩)
  obtain ⟨ex,out⟩ := answer hl.1 hl.2 (hf K a l hl) x d
  obtain ⟨w,hw,ok⟩ := hs (l,s,x) ex
  refine ⟨w.1,Part.mem_map _ hw,?_⟩
  rw [e]
  exact out w ok
