import Mathlib
import Conjectures.CenterManuscripts.FieldDoubleCosetTest
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex

namespace GrowingIndex
open scoped Classical
open FieldSysCommon DoubleCoset Computable WeierstrassCurve.Affine
abbrev Ctx := A × CurveCode
abbrev Test := DoubleCoset.Input →. Bool
abbrev Solver := A × ℕ × List ZSearch.N →. List (List A)
variable {K : Type} [Field K] [NumberField K]
abbrev Judge := Ctx × ℕ × ℕ →. Bool

def scan (f : Judge) (c : Ctx) (i n : ℕ) : Part Bool :=
  Nat.rec (motive := fun _ => Part Bool) (Part.some true)
    (fun j w => w.bind fun b => (f (c,i,j)).map fun y => b && !y) n

def count (f : Judge) (c : Ctx) (n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
    (fun i w => w.bind fun z => (scan f c i i).map fun b => bif b then z+1 else z) n

private lemma scanP {f : Judge} (hf : Partrec f) :
    Partrec (fun t : Ctx × ℕ => scan f t.1 t.2 t.2) := by
  let body (p : (Ctx × ℕ) × ℕ × Bool) :=
    (f (p.1.1,p.1.2,p.2.1)).map fun y => p.2.2 && !y
  have hb : Partrec body :=
    (hf.comp ((fst.comp fst).pair ((snd.comp fst).pair (fst.comp snd)))).map
      (Primrec.and.to_comp.comp (snd.comp (snd.comp fst)) (Primrec.not.to_comp.comp snd)).to₂
  exact Partrec.nat_rec snd (Partrec.const' (Part.some true)) hb.to₂

private lemma countP {f : Judge} (hf : Partrec f) :
    Partrec (fun t : Ctx × ℕ => count f t.1 t.2) := by
  let body (p : (Ctx × ℕ) × ℕ × ℕ) :=
    (scan f p.1.1 p.2.1 p.2.1).map fun b => bif b then p.2.2 + 1 else p.2.2
  have hb : Partrec body :=
    ((scanP hf).comp ((fst.comp fst).pair (fst.comp snd))).map
      (Computable.cond snd (Primrec.succ.to_comp.comp (snd.comp (snd.comp fst)))
        (snd.comp (snd.comp fst))).to₂
  exact Partrec.nat_rec snd (Partrec.const' (Part.some 0)) hb.to₂

variable {S : Type} (p : ℕ → S) {f : Judge} {c : Ctx}
private lemma scan_ok
    (h : ∀ i j, ∃ b ∈ f (c,i,j), b = true ↔ p i = p j) (i n : ℕ) :
    ∃ b ∈ scan f c i n, b = true ↔ ∀ j < n, p i ≠ p j := by
  induction n with
  | zero => exact ⟨true,Part.mem_some_iff.mpr rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,be⟩ := ih
    obtain ⟨z,hz,ze⟩ := h i n
    refine ⟨b && !z,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map (fun y => b && !y) hz⟩,?_⟩
    rw [Bool.and_eq_true,be,Bool.not_eq_true',← Bool.not_eq_true,ze,Nat.forall_lt_succ_right]

noncomputable def seen (n : ℕ) := (Finset.range n).image p

private lemma count_ok
    (h : ∀ i j, ∃ b ∈ f (c,i,j), b = true ↔ p i = p j) (n : ℕ) :
    (seen p n).card ∈ count f c n := by
  induction n with
  | zero => simp [seen,count]
  | succ n ih =>
    obtain ⟨b,hb,hiff⟩ := scan_ok p h n n
    have hn : b = true ↔ p n ∉ seen p n := by
      rw [hiff]
      simp [seen,eq_comm]
    refine Part.mem_bind_iff.mpr ⟨_,ih,?_⟩
    have z := Part.mem_map (fun y => bif y then (seen p n).card+1 else (seen p n).card) hb
    have hseen : seen p (n+1) = insert (p n) (seen p n) := by
      rw [seen,Finset.range_add_one,Finset.image_insert]; rfl
    rw [hseen]
    cases b with
    | false =>
      have hm : p n ∈ seen p n := by by_contra hh;exact Bool.false_ne_true (hn.mpr hh)
      rw [Finset.insert_eq_of_mem hm]
      exact z
    | true =>
      rw [Finset.card_insert_of_notMem (hn.mp rfl)]
      exact z

def grade (t : ℕ × ℕ × ℕ) :=
  Nat.findGreatest (fun m => 2^m * t.2.1 ≤ t.2.2) t.1

private lemma gradeP : Primrec grade := by
  have hp : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
    let g (_ : ℕ) (p : ℕ × ℕ) := p.2 * 2
    have hg : Primrec₂ g :=
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)).to₂
    exact ((Primrec.nat_rec (Primrec.const 1) hg).comp (Primrec.const 0) Primrec.id).of_eq
      fun n => by induction n <;> simp_all [g,pow_succ]
  exact Primrec.nat_findGreatest Primrec.fst
    (Primrec.nat_le.comp (Primrec.nat_mul.comp (hp.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

private lemma converge [Finite S] (sur : Function.Surjective p)
    (k r : ℕ) (hk : 0 < k) (card : Nat.card S = 2^r * k) :
    let a := fun t => grade (t,k,(seen p t).card)
    Monotone a ∧ (∀ t, a t ≤ r) ∧ ∃ N, ∀ t ≥ N, a t = r := by
  letI := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at card
  intro a
  have hm : Monotone a := by
    intro i j ij
    have e : seen p i ⊆ seen p j := Finset.image_mono p (Finset.range_mono ij)
    exact Nat.findGreatest_mono (fun n h => h.trans (Finset.card_le_card e)) ij
  have hb (t : ℕ) : a t ≤ r := by
    by_contra! h
    have hh : 2^(a t) * k ≤ (seen p t).card :=
      (Nat.findGreatest_eq_iff.mp (show grade (t,k,(seen p t).card) = a t from rfl)).2.1
        (by omega)
    have hle := hh.trans ((Finset.card_le_univ _).trans card.le)
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) h) hk)) hle
  refine ⟨hm,hb,?_⟩
  choose j hj using sur
  refine ⟨max r (Finset.univ.sup j + 1), fun t ht => (hb t).antisymm ?_⟩
  have hu : seen p t = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    have le : j y ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ y)
    exact Finset.mem_image.mpr ⟨j y,Finset.mem_range.mpr (by omega),hj y⟩
  exact Nat.le_findGreatest (m := r) (n := t) (by omega) (by rw [hu,Finset.card_univ,card])

def enumerate (X : Type) [Primcodable X] [Inhabited X] (n : ℕ) : X :=
  (Encodable.decode n).getD default
private lemma enumerates (X : Type) [Primcodable X] [Inhabited X] :
    Function.Surjective (enumerate X) := fun x =>
  ⟨Encodable.encode x, by simp [enumerate,Encodable.encodek]⟩
private lemma enumP (X : Type) [Primcodable X] [Inhabited X] :
    Computable (enumerate X) := (Primrec.option_getD_default.comp Primrec.decode).to_comp
def raw := enumerate U
def onCode (r : CurveCode) : P :=
  [([1],0,2),(r.1,1,1),(r.2.2.1,0,1),([-1],3,0),
    (mulA [-1] r.2.1,2,0),(mulA [-1] r.2.2.2.1,1,0),(mulA [-1] r.2.2.2.2,0,0)]
def pointAt (t : Ctx × ℕ) :=
  let u := raw t.2
  let p := u.getD ([],[])
  bif evalZero t.1.1 (onCode t.1.2) p.1 p.2 then u else none

private lemma onCodeC : Computable onCode := by
  have b : Computable (fun r : CurveCode => r.1) := fst
  have c : Computable (fun r : CurveCode => r.2.1) := fst.comp snd
  have d : Computable (fun r : CurveCode => r.2.2.1) := fst.comp (snd.comp snd)
  have e : Computable (fun r : CurveCode => r.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have g : Computable (fun r : CurveCode => r.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  let unit : A × ℕ × ℕ := ([1],0,2)
  let negU : A × ℕ × ℕ := ([-1],3,0)
  exact list_cons.comp (const unit)
    (list_cons.comp (b.pair (const (1,1))) (list_cons.comp (d.pair (const (0,1)))
      (list_cons.comp (const negU)
        (list_cons.comp ((mulAC.comp (const [-1]) c).pair (const (2,0)))
          (list_cons.comp ((mulAC.comp (const [-1]) e).pair (const (1,0)))
            (list_cons.comp ((mulAC.comp (const [-1]) g).pair (const (0,0))) (const [])))))))
private lemma pointAtC : Computable pointAt := by
  have rawP : Computable raw := enumP U
  have u : Computable (fun t : Ctx × ℕ => raw t.2) := rawP.comp snd
  have w := u.option_getD (const (([],[]) : A × A))
  have z := evalZeroC.comp ((fst.comp fst).pair ((onCodeC.comp (snd.comp fst)).pair
    ((fst.comp w).pair (snd.comp w))))
  exact (Computable.cond z u (const none)).of_eq (g:=pointAt) fun t => rfl

def judge (d : Test) (t : Ctx × ℕ × ℕ) :=
  d (t.1,pointAt (t.1,t.2.1),pointAt (t.1,t.2.2))
private lemma judgeP {d : Test} (hd : Partrec d) : Partrec (judge d) :=
  hd.comp (fst.pair ((pointAtC.comp (fst.pair (fst.comp snd))).pair
    (pointAtC.comp (fst.pair (snd.comp snd)))))

private lemma vals (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (x : K) :
    ∃ v : A, val a v = x := by
  have h : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [ha];trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨q,rfl⟩ := h
  let v := (List.range (q.natDegree+1)).map q.coeff
  refine ⟨v,congrArg (Polynomial.aeval a) ?_⟩
  ext i
  rw [pol_coeff,List.getD_eq_getElem?_getD]
  by_cases hi : i < q.natDegree+1
  · simp [v,hi]
  · have e := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=q) (n:=i) (by omega)
    simp [v,List.getElem?_eq_none,show q.natDegree+1 ≤ i by omega,e]

variable (a : K) (c₀ : CurveCode) [(curve a c₀).IsElliptic]
private lemma on_ok {l : A} (hl : minpoly ℚ a = pol l) (x y : A) :
    evalZero l (onCode c₀) x y = true ↔ (curve a c₀).Nonsingular (val a x) (val a y) := by
  rw [evalZero_iff a hl,← equation_iff_nonsingular,equation_iff']
  simp only [onCode,curve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    val_mulA,constantVal,map_one,map_neg]
  ring_nf

private lemma point_exists {l : A} (hl : minpoly ℚ a = pol l) (i : ℕ) :
    ∃ P, represents a c₀ (pointAt ((l,c₀),i)) P := by
  simp only [pointAt]
  cases raw i with
  | none => exact ⟨0,Or.inl ⟨by simp,rfl⟩⟩
  | some w =>
    rcases w with ⟨x,y⟩
    simp only [Option.getD_some]
    cases e : evalZero l (onCode c₀) x y with
    | false => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | true =>
      have h := (on_ok a c₀ hl x y).mp e
      exact ⟨Point.some _ _ h,Or.inr ⟨x,y,rfl,h,rfl⟩⟩

private lemma covers {l : A} (hl : minpoly ℚ a = pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (u : ℕ → (curve a c₀).Point)
    (hu : ∀ i, represents a c₀ (pointAt ((l,c₀),i)) (u i)) : Function.Surjective u := by
  intro t
  cases t with
  | zero =>
    obtain ⟨i,hi0⟩ : ∃ i, raw i = none := enumerates U none
    have ht : pointAt ((l,c₀),i) = none := by simp only [pointAt,hi0];simp
    have hi := hu i
    rw [ht] at hi
    exact ⟨i, hi.elim And.right (by simp)⟩
  | some x y H =>
    obtain ⟨w,rfl⟩ := vals a ha x
    obtain ⟨z,rfl⟩ := vals a ha y
    obtain ⟨i,hi0⟩ : ∃ i, raw i = some (w,z) := enumerates U (some (w,z))
    have ht : pointAt ((l,c₀),i) = some (w,z) := by
      simp only [pointAt,hi0];simp [(on_ok a c₀ hl _ _).mpr H]
    have hi := hu i
    rw [ht] at hi
    rcases hi with ⟨e,_⟩|⟨b,d,he,h,hp⟩
    · cases e
    · cases he;exact ⟨i,hp⟩

def tc (c : CurveCode) : Coeff :=
  let b := (coefficients (c,false,[],[])).2
  (([4],b.1,b.2.1,b.2.2,[]),b)
def extra : ZSearch.N := [([1],[1])]
def ts (c : CurveCode) := extra :: system (tc c)
def prepare (t : Ctx) := (t.1, (2:ℕ),ts t.2)

private lemma prepC : Computable prepare := by
  have b : Computable (fun c : CurveCode => (coefficients (c,false,[],[])).2) :=
    snd.comp (coefficientsC.comp (Computable.id.pair (const (false,[],[]))))
  have ct : Computable tc :=
    ((const [4]).pair ((fst.comp b).pair ((fst.comp (snd.comp b)).pair
      ((snd.comp (snd.comp b)).pair (const []))))).pair b
  exact fst.pair ((const 2).pair (list_cons.comp (const extra) (systemC.comp (ct.comp snd))))

private lemma ts_ok (r : CurveCode) :
    ∀ g ∈ ts r, ∀ t ∈ g, ∀ i ∈ t.2, i < 2 := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|h
  · simp [extra]
  · exact validSystem _ _ h

private lemma ts_dim (r : CurveCode) :
    let L := AlgebraicClosure K
    let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ ZSearch.poly a 2) ''
       (↑(ts r).toFinset : Set ZSearch.N))
    ringKrullDim (MvPolynomial (Fin 2) L ⧸ J) ≤ 0 := by
  intro L J
  let I := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ ZSearch.poly a 2) ''
       (↑(system (tc r)).toFinset : Set ZSearch.N))
  have hi : I ≤ J := Ideal.span_mono (Set.image_mono (by
    intro g hg
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hg))))
  apply (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hi)).trans
  exact dimension a (tc r) (by change val a [4] ≠ 0;rw [constantVal];norm_num)

private lemma keys (r : CurveCode) (x w : K) :
    satisfies (val a) (tc r) x w ∧ w = 0 ↔ denominator (curve a r) x = 0 ∧ w = 0 := by
  let D := denominator (curve a r) x
  have h : satisfies (val a) (tc r) x w ↔ x*D = 0 ∧ -(w^2)+D = 0 := by
    unfold satisfies tc
    dsimp only [coefficients]
    have e : val a [] = 0 := by simp [val,pol]
    rw [show val a [] = 0 from e]
    simp only [constantVal,val_mulA,val_addA,D,denominator,curve,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,map_ofNat]
    ring_nf
  rw [h]
  change _ ↔ D = 0 ∧ w = 0
  constructor
  · rintro ⟨⟨_,hh⟩,rfl⟩
    exact ⟨by simpa using hh,rfl⟩
  · rintro ⟨hd,rfl⟩
    simp [hd]

private lemma shape (r : CurveCode) (u : Fin 2 → K) :
    (∀ g ∈ ts r, MvPolynomial.eval u (ZSearch.poly a 2 g) = 0) ↔
    denominator (curve a r) (u 0) = 0 ∧ u 1 = 0 := by
  have ev : (∀ g ∈ system (tc r), MvPolynomial.eval u (ZSearch.poly a 2 g) = 0) ↔
      satisfies (val a) (tc r) (u 0) (u 1) := by
    simpa only [MvPolynomial.eval_C,MvPolynomial.eval_X] using
      interpret a (MvPolynomial.eval u) (tc r)
  have he : MvPolynomial.eval u (ZSearch.poly a 2 extra) = u 1 := by
    norm_num [ZSearch.poly,extra,constantVal]
  rw [ts,List.forall_mem_cons,he,ev,and_comm,keys]

private lemma reprSet (w : List (List A))
    (hw : (↑(w.map (List.map (val a))).toFinset : Set (List K)) =
      {s | ∃ u : Fin 2 → K, s = List.ofFn u ∧
        ∀ f ∈ ts c₀, MvPolynomial.eval u (ZSearch.poly a 2 f) = 0}) (t : List K) :
    t ∈ (w.map (List.map (val a))).toFinset ↔
      ∃ x : K, t = [x,0] ∧ denominator (curve a c₀) x = 0 := by
  change t ∈ (↑(w.map (List.map (val a))).toFinset : Set (List K)) ↔ _
  rw [hw]
  constructor
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨h,h'⟩ := (shape a c₀ u).mp hu
    exact ⟨u 0,by simp [List.ofFn_succ,h'],h⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨![x,0],by simp [List.ofFn_succ], (shape a c₀ _).mpr ⟨hx,rfl⟩⟩

variable {W : WeierstrassCurve.Affine K} [W.IsElliptic]

private lemma tors {x y : K} (h : W.Nonsingular x y) :
    (2:ℕ) • Point.some x y h = 0 ↔ denominator W x = 0 := by
  rw [two_smul,denominator,den_duplication_eq_zero_iff h.left]
  constructor
  · intro he
    by_contra hn
    rw [Point.add_self_of_Y_ne hn] at he
    cases he
  · exact Point.add_self_of_Y_eq

private lemma cardK (s : Finset (List K))
    (hs : ∀ t, t ∈ s ↔ ∃ x : K, t = [x,0] ∧ denominator W x = 0) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = s.card + 1 := by
  let m := nsmulAddMonoidHom (α := W.Point) 2
  let key : W.Point → Option (List K)
    | .zero => none
    | .some x _ _ => some [x,0]
  have spec (u : W.Point) (hu : u ∈ m.ker) :
      ∃ v : Option ↥s, Option.map Subtype.val v = key u := by
    cases u with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      have hx := (tors h).mp (AddMonoidHom.mem_ker.mp hu)
      exact ⟨some ⟨[x,0],(hs _).mpr ⟨x,rfl,hx⟩⟩,rfl⟩
  choose g hg using fun u : m.ker => spec u.1 u.2
  have hin : Function.Injective g := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    have eq : key u = key v := (hg ⟨u,hu⟩).symm.trans ((congrArg _ he).trans (hg ⟨v,hv⟩))
    apply Subtype.ext
    cases u with
    | zero => cases v <;> first | rfl | cases eq
    | some x y h =>
      cases v with
      | zero => cases eq
      | some X Y H =>
        simp only [key,Option.some.injEq,List.cons.injEq,and_true] at eq
        subst X
        have hneg := (den_duplication_eq_zero_iff H.left).mp
          ((tors H).mp (AddMonoidHom.mem_ker.mp hv))
        have ey : y = Y := (Y_eq_of_X_eq h.left H.left rfl).elim id (fun h => h.trans hneg.symm)
        subst Y;rfl
  have sur : Function.Surjective g := by
    intro v
    have ih : Function.Injective (Option.map (Subtype.val : ↥s → List K)) :=
      Option.map_injective Subtype.val_injective
    cases v with
    | none =>
      refine ⟨0,ih ?_⟩
      rw [hg];rfl
    | some v =>
      obtain ⟨x,hx,hd⟩ := (hs _).mp v.2
      obtain ⟨y,h⟩ := squarePoint (x:=x) (W:=W) (z:=0) (by rw [hd];ring)
      let u : m.ker := ⟨Point.some x y h,AddMonoidHom.mem_ker.mpr ((tors h).mpr hd)⟩
      refine ⟨u,ih ?_⟩
      rw [hg]
      exact congrArg some hx.symm
  rw [Nat.card_congr (Equiv.ofBijective g ⟨hin,sur⟩),Nat.card_eq_fintype_card,
    Fintype.card_option,Fintype.card_coe]
def program (d : Test) (s : Solver) (u : Ctx × ℕ) : Part ℕ :=
  (s (prepare u.1)).bind fun z =>
    (count (judge d) u.1 u.2).map fun n => grade (u.2,z.length+1,n)

private lemma prog {d : Test} {s : Solver} (hd : Partrec d) (hs : Partrec s) :
    Partrec (program d s) := by
  let V := (Ctx × ℕ) × List (List A)
  have cg : Computable₂ (fun v : V => fun n : ℕ => grade (v.1.2,v.2.length+1,n)) :=
    (gradeP.to_comp.comp ((snd.comp (fst.comp fst)).pair
      ((Primrec.succ.to_comp.comp (list_length.comp (snd.comp fst))).pair snd))).to₂
  exact (hs.comp (prepC.comp fst)).bind
    ((((countP (judgeP hd)).comp fst).map cg).to₂)

private lemma finish {d : Test} {s : Solver} {l : A}
    (hl : minpoly ℚ a = pol l) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (hd : ∀ u v P Q, represents a c₀ u P → represents a c₀ v Q →
       ∃ b ∈ d ((l,c₀),u,v), b = true ↔ ∃ T, P-Q = (2:ℕ) • T)
    (z : List (List A)) (hz : z ∈ s (prepare (l,c₀)))
    (hn : (z.map (List.map (val a))).Nodup)
    (hw : (↑(z.map (List.map (val a))).toFinset : Set (List K)) =
      {w | ∃ u : Fin 2 → K, w = List.ofFn u ∧
        ∀ f ∈ ts c₀, MvPolynomial.eval u (ZSearch.poly a 2 f) = 0}) :
    let r := Module.finrank ℤ (curve a c₀).Point
    ∃ a : ℕ → ℕ, Monotone a ∧
      (∀ t, a t ∈ program d s ((l,c₀),t) ∧ a t ≤ r) ∧ ∃ N, ∀ t ≥ N, a t = r := by
  intro r
  let G := (curve a c₀).Point
  let m := nsmulAddMonoidHom (α := G) 2
  have : Module.Finite ℤ G := Conjectures.CenterManuscripts.FieldMordellWeil K (curve a c₀)
  obtain ⟨fin,card⟩ := Conjectures.CenterManuscripts.MordellWeilIndex G 2 (by decide)
  have hk : Nat.card m.ker = z.length+1 := by
    have he := cardK _ (reprSet a c₀ z hw)
    rw [List.toFinset_card_of_nodup hn,List.length_map] at he
    exact he
  change Nat.card (G ⧸ m.range) = 2^r * Nat.card m.ker at card
  rw [hk] at card
  choose u hu using point_exists a c₀ hl
  let p : ℕ → G ⧸ m.range := fun i => QuotientAddGroup.mk (u i)
  have hp : Function.Surjective p :=
    QuotientAddGroup.mk_surjective.comp (covers a c₀ hl ha u hu)
  have test (i j : ℕ) : ∃ b ∈ judge d ((l,c₀),i,j), b = true ↔ p i = p j := by
    obtain ⟨b,hb,e⟩ := hd _ _ _ _ (hu i) (hu j)
    refine ⟨b,hb,e.trans ?_⟩
    unfold p
    rw [QuotientAddGroup.eq_iff_sub_mem,AddMonoidHom.mem_range]
    exact exists_congr (fun T => eq_comm)
  haveI : Finite (G ⧸ m.range) := fin
  obtain ⟨hm,hb,he⟩ := converge p hp (z.length+1) r (by omega) card
  refine ⟨_,hm,fun t => ⟨?_,hb t⟩,he⟩
  exact Part.mem_bind_iff.mpr ⟨_,hz,
    Part.mem_map (fun n => grade (t,z.length+1,n)) (count_ok p test t)⟩
end GrowingIndex

theorem Conjectures.CenterManuscripts.FieldRankLowerSearch : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); ∃ F : (A × A × A × A × A × A) × ℕ →. ℕ, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c d e f : A, let E : WeierstrassCurve K := ⟨val a b,val a c,val a d,val a e,val a f⟩; ∀ [E.IsElliptic], let r := Module.finrank ℤ E.toAffine.Point; ∃ a : ℕ → ℕ, Monotone a ∧ (∀ t, a t ∈ F ((l,b,c,d,e,f),t) ∧ a t ≤ r) ∧ ∃ N, ∀ t ≥ N, a t = r) := by
  classical
  obtain ⟨s,hs,es⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  obtain ⟨d,hd,ed⟩ := Conjectures.CenterManuscripts.FieldDoubleCosetTest
  refine ⟨GrowingIndex.program d s, GrowingIndex.prog hd hs,?_⟩
  intro K _ _ a l hv b c u e f E hE
  let r : DoubleCoset.CurveCode := (b,c,u,e,f)
  haveI : (DoubleCoset.curve a r).IsElliptic := hE
  obtain ⟨z,hz,hw⟩ := es K a l hv 2 (GrowingIndex.ts r)
    (GrowingIndex.ts_ok r) (GrowingIndex.ts_dim a r)
  exact GrowingIndex.finish a r (d:=d) (s:=s) hv.1 hv.2
    (ed K a l hv b c u e f) z hz hw.1 hw.2
