import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

namespace FieldWords
open FieldSysCommon
noncomputable section
abbrev B := List A
abbrev M := ℤ × List ℕ
abbrev T := List M
def legal (s : B) (w : T) : Prop := ∀ t ∈ w, ∀ i ∈ t.2, i < s.length
def check (s : B) (w : T) := w.all (fun t => t.2.all (fun i => decide (i < s.length)))
def mono (s : B) (t : M) := t.2.foldr (fun i z => mulA (s.getD i []) z) [t.1]
def run (s : B) (w : T) := w.foldr (fun t z => addA (mono s t) z) []

open Computable
theorem intC : Computable (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.to_comp.comp (Computable.id.pair (const 1))).of_eq
  intro z
  rw [mkRatSafe_eq_div (by simp)]
  simp

theorem checkC : Computable₂ check := by
  refine .mk (allC (g := fun (p : B × T) (t : M) =>
    t.2.all (fun i => decide (i < p.1.length))) snd (.mk ?_))
  exact allC (g := fun (p : (B × T) × M) (i : ℕ) => decide (i < p.1.1.length))
    (snd.comp snd) (.mk (Primrec.nat_lt.decide.to_comp.comp snd
      (Primrec.list_length.to_comp.comp (fst.comp (fst.comp fst)))))

theorem monoC : Computable₂ mono := by
  have c : Computable (fun p : B × M => [(p.2.1:ℚ)]) :=
    Primrec.list_cons.to_comp.comp (intC.comp (fst.comp snd)) (const [])
  refine .mk (foldC (b := fun (p : B × M) (r : ℕ × A) => mulA (p.1.getD r.1 []) r.2)
    (snd.comp snd) c ?_)
  exact .mk (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst)
    (fst.comp snd)) (snd.comp snd))

theorem runC : Computable₂ run := by
  refine .mk (foldC (b := fun (p : B × T) (r : M × A) => addA (mono p.1 r.1) r.2)
    snd (const []) ?_)
  exact .mk (addAC.comp (monoC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd))

variable {K : Type} [Field K] [NumberField K] (a : K) (s : B)
def term (t : M) := (t.1:K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod
def ev (w : T) := (w.map (term a s)).sum
lemma zero : val a [] = 0 := by simp [val,pol]
lemma mono_ok (t : M) : val a (mono s t) = term a s t := by
  obtain ⟨n,l⟩ := t
  unfold mono term
  dsimp only
  induction l with
  | nil => simp [val_cons,zero]
  | cons i l ih =>
    simp only [List.foldr_cons, val_mulA, ih, List.map_cons, List.prod_cons]
    have eq : (s.map (val a)).getD i 0 = val a (s.getD i []) := by
      simpa only [zero] using List.getD_map s [] (n := i) (val a)
    rw [eq, mul_left_comm]
lemma run_ok (w : T) : val a (run s w) = ev a s w := by
  unfold run ev
  induction w <;> simp [*,zero,val_addA,mono_ok]


def Rep (x : K) := ∃ w, legal s w ∧ ev a s w = x
lemma join {x y : K} (hx : Rep a s x) (hy : Rep a s y) : Rep a s (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u++v, fun t ht => (List.mem_append.mp ht).elim (hu t) (hv t),
    by simp [ev]⟩

def times (u v : M) : M := (u.1*v.1,u.2++v.2)
lemma times_ok (u v : M) : term a s (times u v) = term a s u * term a s v := by
  simp only [term,times,Int.cast_mul,List.map_append,List.prod_append]
  ring

lemma distrib (u : M) (hu : ∀ i ∈ u.2, i < s.length) (v : T) (hv : legal s v) :
    Rep a s (term a s u * ev a s v) := by
  refine ⟨v.map (times u),?_,?_⟩
  · intro t ht i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact (List.mem_append.mp hi).elim (hu i) (hv w hw i)
  · simp only [ev,List.map_map,Function.comp_def,times_ok,List.sum_map_mul_left]

lemma mult {x y : K} (hx : Rep a s x) (hy : Rep a s y) : Rep a s (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  induction u with
  | nil => exact ⟨[],by simp [legal],by simp [ev]⟩
  | cons t u ih =>
    rw [show ev a s (t::u) = term a s t + ev a s u by simp [ev],add_mul]
    exact join a s (distrib a s t (hu t (by simp)) v hv)
      (ih (fun t ht => hu t (List.mem_cons_of_mem _ ht)))

open scoped Classical in
lemma represent (x : K) (hx : x ∈ Algebra.adjoin ℤ (↑(s.map (val a)).toFinset : Set K)) :
    Rep a s x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    have h : i < s.length := by simpa using hi
    exact ⟨[(1,[i])], by simpa [legal] using h, by simp [ev,term,List.getD,h]⟩
  | algebraMap z => exact ⟨[(z,[])],by simp [legal],by simp [ev,term]⟩
  | add _ _ _ _ h g => exact join a s h g
  | mul _ _ _ _ h g => exact mult a s h g

def same (p : A × B × A) (w : T) :=
  check p.2.1 w && eqA p.1 (run p.2.1 w) p.2.2
set_option maxHeartbeats 1000000 in
lemma sameC : Computable₂ same := by
  have cs : Computable (fun t : (A × B × A) × T => t.1.2.1) := fst.comp (snd.comp fst)
  have co : Computable (fun t : (A × B × A) × T => (t.1.1,run t.1.2.1 t.2,t.1.2.2)) :=
    (fst.comp fst).pair ((runC.comp cs snd).pair (snd.comp (snd.comp fst)))
  have cl := checkC.comp cs (Computable.snd (α := A × B × A) (β := T))
  have ce := eqAC.comp co
  exact .mk (Primrec.and.to_comp.comp cl ce)
lemma same_ok {l : A} (hl : minpoly ℚ a = pol l) (x : A) (w : T) :
    same (l,s,x) w = true ↔ legal s w ∧ ev a s w = val a x := by
  simp [same,check,eqA_iff a hl,run_ok,legal]
end
end FieldWords

theorem Conjectures.CenterManuscripts.SubringExpressionRecovery : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; ∃ f : A × B × A →. T, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (x : A), val a x ∈ R a s → ∃ t ∈ f (l,s,x), legal s t ∧ evalT a s t = val a x) := by
  intro A P pol valid val Z B T S R O evalT legal
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search FieldWords.sameC
  refine ⟨f,cf,?_⟩
  intro K _ _ a l hl s x hx
  obtain ⟨w,hw⟩ := FieldWords.represent a s (val a x) hx
  have e := FieldWords.same_ok a s hl.1 x
  obtain ⟨t,ht,he⟩ := hf (l,s,x) ⟨w,(e w).mpr hw⟩
  exact ⟨t,ht,(e t).mp he⟩
