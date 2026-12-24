import Mathlib
import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §6, v7.2, 6a1c1f1dbf, tex/linear.tex. ModelExceptionalTable.

   We specialize our FieldZeroDimensionalList (@rrnadesuwa, submission
   73a25372b3db2c72c609471f2757c1a8c4ed6f50) to the primitive element 0
   of ℚ. We use its ZeroCode.poly, and the generic coefficient encoding
   from @wuumark's FieldSystemVerification, sub_d6827759bd965a1de235ddab346b3a9d,
   imported via @h1tz1yang's FieldBoundedRootTable, sub_dc824920f3f654199dd692b78fc8a453.
   As in our plane dimension argument, every prime over the intersection
   contains the principal prime strictly. Hence its height is already two. -/

namespace Exceptional
open MvPolynomial
open FieldSysCommon (A pol val val_cons mkRatSafe primrec_mkRatSafe mkRatSafe_eq_div)
open scoped ENat
noncomputable section

abbrev Terms := List (ℤ × ℕ × ℕ)
abbrev MapData := Terms × Terms × Terms
abbrev Pt := ℚ × ℚ
abbrev Bar := AlgebraicClosure ℚ
abbrev N := ZeroCode.N
abbrev Input := A × ℕ × List N

lemma dim (p d : MvPolynomial (Fin 2) Bar) (hp : Irreducible p) (nd : ¬p ∣ d) :
    ringKrullDim (MvPolynomial (Fin 2) Bar ⧸ Ideal.span {p,d}) ≤ 0 := by
  suffices h : Ring.KrullDimLE 0 (MvPolynomial (Fin 2) Bar ⧸ Ideal.span {p,d}) by
    simpa only [Nat.cast_zero] using Ring.krullDimLE_iff.mp h
  apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
  intro J hJ
  have : J.IsPrime := hJ.1.1
  let P := Ideal.span ({p} : Set (MvPolynomial (Fin 2) Bar))
  have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have strict : P < J := by
    refine lt_of_le_not_ge (J.span_singleton_le_iff_mem.mpr
      (hJ.1.2 (Ideal.subset_span (by simp)))) ?_
    intro h
    exact nd (Ideal.mem_span_singleton.mp (h (hJ.1.2 (Ideal.subset_span (by simp)))))
  have first : ⊥ < P := bot_lt_iff_ne_bot.mpr (by simpa [P] using hp.ne_zero)
  have one : 1 ≤ P.height :=
    le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime first)
  have two : 2 ≤ J.height := by
    rw [show (2 : ℕ∞) = 1 + 1 by norm_num]
    exact (add_le_add one le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)
  have : FiniteRingKrullDim (MvPolynomial (Fin 2) Bar) := by
    apply finiteRingKrullDim_iff_ne_bot_and_top.mpr
    simp [ringKrullDim_eq_zero_of_field]
    change (↑(2 : ℕ∞) : WithBot ℕ∞) ≠ ↑(⊤ : ℕ∞)
    exact fun h => ENat.ofNat_ne_top 2 (WithBot.coe_injective h)
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  refine le_antisymm J.height_le_ringKrullDim_of_isPrime ?_
  have lower : (2 : WithBot ℕ∞) ≤ J.height := WithBot.coe_le_coe.mpr two
  simpa [ringKrullDim_eq_zero_of_field] using lower

def poly (l : Terms) : MvPolynomial (Fin 2) ℤ :=
  (l.map fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2).sum

def letters (i n : ℕ) := (List.range n).map fun _ => i

def code (l : Terms) : N :=
  l.map fun t => ([(t.1 : ℚ)],letters 0 t.2.1 ++ letters 1 t.2.2)

def system (l d : Terms) : List N := [code l,code d]

def read (w : List ℚ) : Pt := (w.getD 0 0,w.getD 1 0)

def answer (z : List (List A)) : List Pt :=
  (z.map (List.map (val (0 : ℚ)))).map read

def run (f : Input →. List (List A)) (d : Terms × MapData) :=
  (f ([0,1],2,system d.1 d.2.1)).map answer

lemma val_zero (x : A) : val (0 : ℚ) x = x.getD 0 0 := by
  cases x with
  | nil => simp [val,pol]
  | cons q x => simp [val_cons]

open Primrec in
lemma codeP : Primrec code := by
  have cast : Primrec (fun z : ℤ => (z : ℚ)) := by
    refine (primrec_mkRatSafe.comp (Primrec.id.pair (const 1))).of_eq ?_
    intro z
    change mkRatSafe (z,1) = (z : ℚ)
    rw [mkRatSafe_eq_div (p := (z,1)) (by simp)]
    simp
  have rep (i : ℕ) : Primrec (letters i) := list_map list_range (const i).to₂
  have term : Primrec (fun t : ℤ × ℕ × ℕ =>
      ([(t.1 : ℚ)],letters 0 t.2.1 ++ letters 1 t.2.2)) :=
    (list_cons.comp (cast.comp fst) (const [])).pair
      (list_append.comp ((rep 0).comp (fst.comp snd)) ((rep 1).comp (snd.comp snd)))
  exact list_map Primrec.id (term.comp snd).to₂

open Primrec in
lemma answerP : Primrec answer := by
  have valueP : Primrec (val (0 : ℚ)) :=
    ((list_getD 0).comp Primrec.id (const 0)).of_eq fun x => (val_zero x).symm
  have row : Primrec (List.map (val (0 : ℚ))) :=
    list_map Primrec.id (valueP.comp snd).to₂
  have get : Primrec read :=
    ((list_getD 0).comp Primrec.id (const 0)).pair ((list_getD 0).comp Primrec.id (const 1))
  exact list_map (list_map Primrec.id (row.comp snd).to₂) (get.comp snd).to₂

open Computable in
lemma runP {f : Input →. List (List A)} (cf : Partrec f) : Partrec (run f) := by
  have input : Computable (fun d : Terms × MapData => (([0,1] : A), (2 : ℕ),system d.1 d.2.1)) :=
    (const [0,1]).pair ((const 2).pair (list_cons.comp (codeP.to_comp.comp fst)
      (list_cons.comp (codeP.to_comp.comp (fst.comp snd)) (const []))))
  exact (cf.comp input).map (answerP.to_comp.comp snd).to₂

lemma indices (l : Terms) : ∀ t ∈ code l, ∀ i ∈ t.2, i < 2 := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    decide
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    decide

lemma valid : minpoly ℚ (0 : ℚ) = pol [0,1] ∧ Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ) = ⊤ := by
  constructor
  · simp [pol]
  · apply top_unique
    exact fun x _ => (Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ)).algebraMap_mem x

lemma translated (l : Terms) :
    ZeroCode.poly (0 : ℚ) 2 (code l) = MvPolynomial.map (Int.castRingHom ℚ) (poly l) := by
  have val1 (z : ℤ) : ZeroCode.val (0 : ℚ) [(z:ℚ)] = (z:ℚ) := val_zero [(z:ℚ)]
  unfold ZeroCode.poly code poly
  rw [map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨z,i,j⟩ _
  simp only [Function.comp_apply,val1,letters,List.map_append,List.prod_append,
    List.map_const',List.length_range,List.map_replicate,List.prod_replicate]
  simp [mul_assoc]

lemma translateBar (l : Terms) :
    MvPolynomial.map (algebraMap ℚ Bar) (ZeroCode.poly (0:ℚ) 2 (code l)) =
      MvPolynomial.map (Int.castRingHom Bar) (poly l) := by
  rw [translated,MvPolynomial.map_map]
  rw [show (algebraMap ℚ Bar).comp (Int.castRingHom ℚ) = Int.castRingHom Bar
    from Subsingleton.elim _ _]

lemma atPoint (l : Terms) (x : Fin 2 → ℚ) :
    MvPolynomial.eval x (ZeroCode.poly (0:ℚ) 2 (code l)) = aeval x (poly l) := by
  rw [translated,MvPolynomial.eval_map]
  rfl

lemma small (l d : Terms)
    (hp : Irreducible (MvPolynomial.map (Int.castRingHom Bar) (poly l)))
    (u : Bar × Bar) (h : aeval ![u.1,u.2] (poly l) = 0) (hne : aeval ![u.1,u.2] (poly d) ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) Bar ⧸ Ideal.span
      ((MvPolynomial.map (algebraMap ℚ Bar) ∘ ZeroCode.poly (0:ℚ) 2) ''
        ((system l d).toFinset : Set N))) ≤ 0 := by
  have image : ((MvPolynomial.map (algebraMap ℚ Bar) ∘ ZeroCode.poly (0:ℚ) 2) ''
      ((system l d).toFinset : Set N)) =
      {MvPolynomial.map (Int.castRingHom Bar) (poly l),MvPolynomial.map (Int.castRingHom Bar) (poly d)} := by
    simp [system,Set.image_insert_eq,translateBar]
  rw [image]
  apply dim _ _ hp
  rintro ⟨q,hq⟩
  apply hne
  change MvPolynomial.eval₂ (Int.castRingHom Bar) ![u.1,u.2] (poly d) = 0
  rw [← MvPolynomial.eval_map,hq,map_mul,MvPolynomial.eval_map]
  change aeval ![u.1,u.2] (poly l) * _ = 0
  rw [h,zero_mul]


lemma decode (l d : Terms) (z : List (List A))
    (nd : (z.map (List.map (val (0:ℚ)))).Nodup)
    (mem : ∀ w, w ∈ z.map (List.map (val (0:ℚ))) ↔ ∃ u : Fin 2 → ℚ, w = List.ofFn u ∧ ∀ f ∈ system l d,
        MvPolynomial.eval u (ZeroCode.poly (0:ℚ) 2 f) = 0) :
    (answer z).Nodup ∧ ∀ u : Pt, u ∈ answer z ↔
      aeval ![u.1,u.2] (poly l) = 0 ∧ aeval ![u.1,u.2] (poly d) = 0 := by
  let v := z.map (List.map (val (0:ℚ)))
  have encode (u : Fin 2 → ℚ) : List.ofFn u = [u 0,u 1] := by
    simp [List.ofFn_succ]
  have ident (w : List ℚ) (hw : w ∈ v) : w = [(read w).1,(read w).2] := by
    obtain ⟨u,rfl,_⟩ := (mem w).mp hw
    rw [encode]
    rfl
  have solve (u : Fin 2 → ℚ) :
      (∀ f ∈ system l d, MvPolynomial.eval u (ZeroCode.poly (0:ℚ) 2 f)=0) ↔
      aeval u (poly l)=0 ∧ aeval u (poly d)=0 := by
    simp [system,atPoint]
  change (v.map read).Nodup ∧ _
  constructor
  · refine List.Nodup.map_on ?_ nd
    intro x hx y hy he
    exact (ident x hx).trans (by rw [he]; exact (ident y hy).symm)
  · intro u
    change u ∈ v.map read ↔ _
    constructor
    · intro hu
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      obtain ⟨t,rfl,h⟩ := (mem w).mp hw
      have et : ![(read (List.ofFn t)).1,(read (List.ofFn t)).2] = t := by
        rw [encode]
        funext i
        fin_cases i <;> rfl
      rw [et]
      exact (solve t).mp h
    · intro h
      exact List.mem_map.mpr ⟨List.ofFn ![u.1,u.2],
        (mem _).mpr ⟨_,rfl,(solve _).mpr h⟩,by rw [encode];rfl⟩

end
end Exceptional

open Exceptional in
theorem Conjectures.CenterManuscripts.ModelExceptionalTable : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; ∃ f : List (ℤ × ℕ × ℕ) × M →. List (ℚ × ℚ), Partrec f ∧ ∀ l p, absq l → (U l p).Nonempty → ∃ t ∈ f (l,p), t.Nodup ∧ ∀ u, (u ∈ t ↔ u ∈ X l p)) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso X balanced
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  refine ⟨run f,runP cf,?_⟩
  intro l p hl hu
  obtain ⟨u,h,hn⟩ := hu
  have ok : ∀ g ∈ system l p.1, ∀ t ∈ g, ∀ i ∈ t.2, i < 2 := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact indices l
    · obtain rfl := List.mem_singleton.mp hg
      exact indices p.1
  obtain ⟨z,hz,nd,eq⟩ := hf ℚ 0 [0,1] valid 2 (system l p.1) ok (small l p.1 hl u h hn)
  refine ⟨answer z,Part.mem_map answer hz,Exceptional.decode l p.1 z nd ?_⟩
  intro w
  have hmem := Set.ext_iff.mp eq w
  simp only [Finset.mem_coe,List.mem_toFinset,Set.mem_ofPred_eq] at hmem
  exact hmem
