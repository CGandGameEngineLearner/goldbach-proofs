import Mathlib
import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.FieldPowerCanonical

-- Rational literal conversion adapted from FieldGenusTests (d7abe4ee1d).
-- We encode the chosen field generator in coordinate 6 of every system.
namespace ChartSystems
open FieldPowerCanonicalAux Computable SystemOps
noncomputable section
abbrev Row := List (FieldPowerCanonicalAux.A × ℕ × ℕ)
abbrev Coeff := FieldPowerCanonicalAux.A
abbrev Five := Coeff × Coeff × Coeff × Coeff × Coeff
abbrev Triple := Row × Row × Row
abbrev Data := Five × Triple × Triple
abbrev I := Coeff × Row × Data
def ofRat (q : ℚ) : ℤ × ℕ := (q.num, q.den - 1)

lemma val_ofRat (q : ℚ) : SystemOps.val (ofRat q) = q := by
  unfold SystemOps.val ofRat
  have hpos : 0 < q.den := q.pos
  have hden : ((q.den - 1 : ℕ) : ℚ) + 1 = (q.den : ℚ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
  rw [hden]
  exact Rat.num_div_den q

def ratPairTest (q : ℚ) (p : ℤ × ℕ) : Prop :=
  0 < p.2 ∧ p.1.natAbs.Coprime p.2 ∧ FieldPowerCanonicalAux.mkRatSafe p = q

lemma ratPairTest_primrec : PrimrecRel ratPairTest := by
  have h1 : PrimrecRel (fun (_ : ℚ) (p : ℤ × ℕ) => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
    FieldPowerCanonicalAux.primrec_pos_coprime.comp
      (FieldPowerCanonicalAux.primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h2 : PrimrecRel (fun (q : ℚ) (p : ℤ × ℕ) => FieldPowerCanonicalAux.mkRatSafe p = q) :=
    Primrec.eq.comp (FieldPowerCanonicalAux.primrec_mkRatSafe.comp Primrec.snd) Primrec.fst
  exact (h1.and h2).of_eq fun ⟨q, p⟩ => by simp [ratPairTest, and_assoc]

lemma computable_ofRat : Computable ofRat := by
  classical
  obtain ⟨s, hs, hspec⟩ := FieldPowerCanonicalAux.search ratPairTest_primrec.decide.to_comp
  have hproj : Computable (fun p : ℤ × ℕ => (p.1, p.2 - 1)) :=
    (Primrec.fst.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp
  refine (hs.map (hproj.comp Computable.snd).to₂).of_eq_tot ?_
  intro q
  have hex : ∃ p : ℤ × ℕ, decide (ratPairTest q p) = true :=
    ⟨(q.num, q.den), decide_eq_true ⟨q.pos, q.reduced, FieldPowerCanonicalAux.mkRatSafe_rat q⟩⟩
  obtain ⟨p, hmem, hp⟩ := hspec q hex
  obtain ⟨hpos, hcop, hmk⟩ := of_decide_eq_true hp
  have hnum : p.1 = q.num := by
    rw [← hmk]
    exact (FieldPowerCanonicalAux.mkRatSafe_num ⟨hpos, hcop⟩).symm
  have hden : p.2 = q.den := by
    rw [← hmk]
    exact (FieldPowerCanonicalAux.mkRatSafe_den ⟨hpos, hcop⟩).symm
  change ofRat q ∈ (s q).map (fun t => (t.1, t.2 - 1))
  have heq : (p.1, p.2 - 1) = ofRat q := by
    unfold ofRat
    rw [hnum, hden]
  rw [← heq]
  exact Part.mem_map _ hmem

def ratLit (q : ℚ) : SystemOps.L := [(ofRat q, [])]

lemma ratLitC : Computable ratLit :=
  Computable.list_cons.comp (computable_ofRat.pair (Computable.const [])) (Computable.const [])

def vr (j : ℕ) : L := [((1,0),[j])]
def pl (l : Coeff) : L := l.foldr (fun q r => ratLit q ++ mul r (vr 6)) []
lemma plC : Computable pl :=
  foldC Computable.id (const []) (b := fun (_ : Coeff) (p : ℚ × L) =>
    ratLit p.1 ++ mul p.2 (vr 6)) (list_append.comp (ratLitC.comp (fst.comp snd))
      (mulP.to_comp.comp (snd.comp snd) (const _))).to₂
def pw (i n : ℕ) := Nat.rec (motive := fun _ => L) (ratLit 1) (fun _ r => mul r (vr i)) n
lemma pwC (i : ℕ) : Computable (pw i) :=
  Computable.nat_rec Computable.id (const _) (mulP.to_comp.comp (snd.comp snd) (const _)).to₂
def row (i j : ℕ) (p : Row) :=
  p.foldr (fun t r => mul (mul (pl t.1) (pw i t.2.1)) (pw j t.2.2) ++ r) []
lemma rowC (i j : ℕ) : Computable (row i j) := by
  have ct : Computable (fun t : Coeff × ℕ × ℕ =>
      mul (mul (pl t.1) (pw i t.2.1)) (pw j t.2.2)) :=
    mulP.to_comp.comp (mulP.to_comp.comp (plC.comp fst) ((pwC i).comp (fst.comp snd)))
      ((pwC j).comp (snd.comp snd))
  exact foldC Computable.id (const []) (b := fun (_ : Row) (p : (Coeff × ℕ × ℕ) × L) =>
    mul (mul (pl p.1.1) (pw i p.1.2.1)) (pw j p.1.2.2) ++ p.2)
    (list_append.comp (ct.comp (fst.comp snd)) (snd.comp snd)).to₂

section Eval
variable {F : Type} [Field F] [Algebra ℚ F]
def E (x : ℕ → F) (q : L) := MvPolynomial.aeval x (P q)
lemma litE (x : ℕ → F) (q : ℚ) : E x (ratLit q) = algebraMap ℚ F q := by
  simp only [E,ratLit,constP,MvPolynomial.aeval_C,val_ofRat]
lemma vrE (x : ℕ → F) (i) : E x (vr i) = x i := by
  simp [E,vr,SystemOps.split,constP,SystemOps.val]
lemma plusE (x : ℕ → F) (p q : L) : E x (p ++ q) = E x p + E x q := by simp [E,app]
lemma timesE (x : ℕ → F) (p q : L) : E x (mul p q) = E x p * E x q := by simp [E,valmul]
lemma plE (x : ℕ → F) (l : Coeff) : E x (pl l) = Polynomial.aeval (x 6) (pol l) := by
  induction l with
  | nil => simp [E,pl,SystemOps.nil,pol]
  | cons q l ih =>
    change E x (ratLit q ++ mul (pl l) (vr 6)) = _
    rw [plusE, timesE, litE, ih, vrE, pol_cons,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
lemma pwE (x : ℕ → F) (i n) : E x (pw i n) = x i ^ n := by
  induction n with
  | zero => simp [pw,litE]
  | succ n ih =>
    change E x (mul (pw i n) (vr i)) = _
    rw [timesE,vrE,ih,pow_succ]
end Eval

structure State where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  a : K
  i : I
  valid : minpoly ℚ a = pol i.1
instance stateField (s : State) : Field s.K := s.field
instance stateNF (s : State) : NumberField s.K := s.nf
abbrev Ω (s : State) := AlgebraicClosure s.K
def α (s : State) : Ω s := algebraMap s.K (Ω s) s.a
def Sol (s : State) (l : List L) :=
  ∃ x : ℕ → Ω s, x 6 = α s ∧ ∀ t ∈ l, E x t = 0
lemma sol (s : State) (l : List L) :
    (∃ y : ℕ → AlgebraicClosure ℚ, ∀ t ∈ pl s.i.1 :: l, E y t = 0) ↔ Sol s l := by
  have : IsAlgClosure ℚ (Ω s) := IsAlgClosure.ofAlgebraic ℚ s.K (Ω s)
  let e := IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (Ω s)
  have hm : minpoly ℚ (α s) = pol s.i.1 := by
    unfold α
    rw [minpoly.algebraMap_eq (algebraMap s.K (Ω s)).injective,s.valid]
  have transfer {F G : Type} [Field F] [Field G] [Algebra ℚ F] [Algebra ℚ G]
      (σ : F ≃ₐ[ℚ] G) (x : ℕ → F) (q : L) : E (fun i => σ (x i)) q = σ (E x q) := by
    have he : MvPolynomial.aeval (R := ℚ) (fun i => σ (x i)) =
        σ.toAlgHom.comp (MvPolynomial.aeval x) := by ext; simp
    unfold E
    rw [he]
    rfl
  constructor
  · rintro ⟨y,hy⟩
    have h := transfer e y (pl s.i.1)
    rw [hy _ (by simp),map_zero,plE,← hm] at h
    obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
      (Algebra.IsAlgebraic.isAlgebraic (α s)) h
    refine ⟨fun i => σ.symm (e (y i)),σ.symm_apply_eq.mpr hσ.symm,?_⟩
    intro t ht
    rw [transfer,transfer,hy t (by simp [ht]),map_zero,map_zero]
  · rintro ⟨x,hx,h⟩
    refine ⟨fun i => e.symm (x i),?_⟩
    intro t ht
    rw [transfer]
    rcases List.mem_cons.mp ht with rfl|ht
    · rw [plE,hx,← hm,minpoly.aeval,map_zero]
    · rw [h t ht,map_zero]
abbrev Pt (s : State) := Ω s × Ω s
abbrev Fn := (s : State) → Pt s → Pt s → Ω s → Ω s → Ω s
abbrev Pr := (s : State) → Pt s → Pt s → Ω s → Ω s → Prop
def Test (p : State → Prop) := ∃ f : I → Bool, Computable f ∧ ∀ s, f s.i = true ↔ p s
lemma Test.conj {p q} (hp : Test p) (hq : Test q) : Test (fun s => p s ∧ q s) := by
  obtain ⟨f,hf,sf⟩ := hp
  obtain ⟨g,hg,sg⟩ := hq
  exact ⟨_,Primrec.and.to_comp.comp hf hg,fun s => by simp [sf,sg]⟩
lemma Test.neg {p} (hp : Test p) : Test (fun s => ¬p s) := by
  obtain ⟨f,hf,sf⟩ := hp
  exact ⟨_,Primrec.not.to_comp.comp hf,fun s => by simp [← sf]⟩
lemma Test.equiv {p q} (hp : Test p) (he : ∀ s, p s ↔ q s) : Test q := by
  obtain ⟨f,hf,sf⟩ := hp
  exact ⟨f,hf,fun s => (sf s).trans (he s)⟩

def Sys (p : Pr) := ∃ f : I → List L, Computable f ∧ ∀ (s : State) (x : ℕ → Ω s), x 6 = α s →
   ((∀ t ∈ f s.i, E x t = 0) ↔ p s (x 0,x 1) (x 2,x 3) (x 4) (x 5))
lemma Sys.conj {p q} (hp : Sys p) (hq : Sys q) :
    Sys (fun s u v a b => p s u v a b ∧ q s u v a b) := by
  obtain ⟨f,hf,sf⟩ := hp
  obtain ⟨g,hg,sg⟩ := hq
  exact ⟨_,list_append.comp hf hg, fun s x h => by
    rw [List.forall_mem_append,sf s x h,sg s x h]⟩
lemma Sys.test {p} (hp : Sys p) : Test (fun s => ∃ u v a b, p s u v a b) := by
  obtain ⟨f,hf,sf⟩ := hp
  obtain ⟨g,hg,sg⟩ := Conjectures.CenterManuscripts.SystemAlgebraicDecision
  refine ⟨_,hg.comp (list_cons.comp (plC.comp fst) hf),fun s => (sg _).trans ((sol s _).trans ?_)⟩
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨_,_,_,_,(sf s x hx).mp h⟩
  · rintro ⟨u,v,a,b,h⟩
    let x : ℕ → Ω s := fun n => match n with
      | 0 => u.1
      | 1 => u.2
      | 2 => v.1
      | 3 => v.2
      | 4 => a
      | 5 => b
      | _ => α s
    exact ⟨x,rfl,(sf s x rfl).mpr h⟩

def D (p : Fn) := ∃ f : I → L, Computable f ∧ ∀ (s : State) (x : ℕ → Ω s), x 6 = α s →
   E x (f s.i) = p s (x 0,x 1) (x 2,x 3) (x 4) (x 5)
lemma D.plus {p q} (hp : D p) (hq : D q) :
    D (fun s u v a b => p s u v a b + q s u v a b) := by
  obtain ⟨f,hf,sf⟩ := hp
  obtain ⟨g,hg,sg⟩ := hq
  exact ⟨_,list_append.comp hf hg,fun s x h => by rw [plusE,sf s x h,sg s x h]⟩
lemma D.times {p q} (hp : D p) (hq : D q) :
    D (fun s u v a b => p s u v a b * q s u v a b) := by
  obtain ⟨f,hf,sf⟩ := hp
  obtain ⟨g,hg,sg⟩ := hq
  exact ⟨_,mulP.to_comp.comp hf hg,fun s x h => by rw [timesE,sf s x h,sg s x h]⟩
lemma num (n : ℕ) : D (fun s _ _ _ _ => (n : Ω s)) :=
  ⟨_,const (ratLit n),fun s x _ => by rw [litE]; simp⟩
lemma D.opp {p} (hp : D p) : D (fun s u v a b => -p s u v a b) := by
  have hn : D (fun s _ _ _ _ => (-1 : Ω s)) :=
    ⟨_,const (ratLit (-1)),fun s x _ => by simp [litE]⟩
  simpa using hn.times hp
lemma D.minus {p q} (hp : D p) (hq : D q) :
    D (fun s u v a b => p s u v a b - q s u v a b) := by
  simpa only [sub_eq_add_neg] using hp.plus hq.opp
lemma D.sq {p} (hp : D p) : D (fun s u v a b => (p s u v a b)^2) := by
  simpa only [pow_two] using hp.times hp
lemma D.cube {p} (hp : D p) : D (fun s u v a b => (p s u v a b)^3) := by
  simpa only [pow_succ] using hp.sq.times hp
lemma D.eqz {p} (hp : D p) : Sys (fun s u v a b => p s u v a b = 0) := by
  obtain ⟨f,hf,sf⟩ := hp
  exact ⟨_,list_cons.comp hf (const []),fun s x h => by simp [sf s x h]⟩
lemma D.eq {p q} (hp : D p) (hq : D q) :
    Sys (fun s u v a b => p s u v a b = q s u v a b) := by
  simpa only [sub_eq_zero] using (hp.minus hq).eqz
lemma oneD : D (fun _ _ _ _ _ => 1) := by simpa using num 1
lemma u1 : D (fun _ u _ _ _ => u.1) := ⟨_,const (vr 0),fun _ x _ => vrE x _⟩
lemma u2 : D (fun _ u _ _ _ => u.2) := ⟨_,const (vr 1),fun _ x _ => vrE x _⟩
lemma v1 : D (fun _ _ v _ _ => v.1) := ⟨_,const (vr 2),fun _ x _ => vrE x _⟩
lemma v2 : D (fun _ _ v _ _ => v.2) := ⟨_,const (vr 3),fun _ x _ => vrE x _⟩
lemma auxA : D (fun _ _ _ a _ => a) := ⟨_,const (vr 4),fun _ x _ => vrE x _⟩
lemma auxB : D (fun _ _ _ _ b => b) := ⟨_,const (vr 5),fun _ x _ => vrE x _⟩
def vK (s : State) (t : Coeff) := Polynomial.aeval s.a (pol t)
def cur (s : State) : WeierstrassCurve s.K :=
  let t := s.i.2.2.1
  ⟨vK s t.1,vK s t.2.1,vK s t.2.2.1,vK s t.2.2.2.1,vK s t.2.2.2.2⟩
def extC (s : State) := (cur s).map (algebraMap s.K (Ω s))
def ev (s : State) (p : Row) (u : Pt s) :=
  MvPolynomial.eval ![u.1,u.2] (MvPolynomial.map (algebraMap s.K (Ω s))
    ((p.map (fun t => MvPolynomial.C (vK s t.1) * MvPolynomial.X 0 ^ t.2.1 *
       MvPolynomial.X 1 ^ t.2.2 : Coeff × ℕ × ℕ → MvPolynomial (Fin 2) s.K)).sum))
lemma vKD {t : I → Coeff} (ht : Computable t) :
    D (fun s _ _ _ _ => algebraMap s.K (Ω s) (vK s (t s.i))) :=
  ⟨_,plC.comp ht,fun s x h => by rw [plE,h,α,Polynomial.aeval_algebraMap_apply]; rfl⟩
lemma evalRow (s : State) (x : ℕ → Ω s) (hx : x 6 = α s) (i j : ℕ) (p : Row) :
    E x (row i j p) = ev s p (x i,x j) := by
  induction p with
  | nil => simp [E,row,SystemOps.nil,ev]
  | cons t p ih =>
    unfold row at ih ⊢
    rw [List.foldr_cons,plusE,timesE,timesE,pwE,pwE,plE,ih,hx,α,Polynomial.aeval_algebraMap_apply]
    simp [ev,vK]
lemma uev {t : I → Row} (ht : Computable t) :
    D (fun s u _ _ _ => ev s (t s.i) u) :=
  ⟨_,(rowC 0 1).comp ht,fun s x h => evalRow s x h _ _ _⟩
lemma vev {t : I → Row} (ht : Computable t) :
    D (fun s _ v _ _ => ev s (t s.i) v) :=
  ⟨_,(rowC 2 3).comp ht,fun s x h => evalRow s x h _ _ _⟩
lemma a1 : D (fun s _ _ _ _ => (extC s).a₁) :=
  vKD (t := fun i => i.2.2.1.1) (fst.comp (fst.comp (snd.comp snd)))
lemma a2 : D (fun s _ _ _ _ => (extC s).a₂) :=
  vKD (t := fun i => i.2.2.1.2.1) (fst.comp (snd.comp (fst.comp (snd.comp snd))))
lemma a3 : D (fun s _ _ _ _ => (extC s).a₃) :=
  vKD (t := fun i => i.2.2.1.2.2.1) (fst.comp (snd.comp (snd.comp (fst.comp (snd.comp snd)))))
lemma a4 : D (fun s _ _ _ _ => (extC s).a₄) :=
  vKD (t := fun i => i.2.2.1.2.2.2.1) (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp (snd.comp snd))))))
lemma a6 : D (fun s _ _ _ _ => (extC s).a₆) :=
  vKD (t := fun i => i.2.2.1.2.2.2.2) (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (snd.comp snd))))))
lemma deltaD : D (fun s _ _ _ _ => (extC s).Δ) := by
  have h2 : D (fun s _ _ _ _ => (extC s).b₂) :=
    a1.sq.plus (by simpa using (num 4).times a2)
  have h4 : D (fun s _ _ _ _ => (extC s).b₄) :=
    D.plus (by simpa using (num 2).times a4) (a1.times a3)
  have h6 : D (fun s _ _ _ _ => (extC s).b₆) :=
    a3.sq.plus (by simpa using (num 4).times a6)
  have h8 : D (fun s _ _ _ _ => (extC s).b₈) := by
    have hn : D (fun s _ _ _ _ => (4 : Ω s)) := by simpa using num 4
    exact ((((a1.sq.times a6).plus ((hn.times a2).times a6)).minus
      ((a1.times a3).times a4)).plus (a2.times a3.sq)).minus a4.sq
  have hn : D (fun s _ _ _ _ => (8 : Ω s)) := by simpa using num 8
  have hj : D (fun s _ _ _ _ => (27 : Ω s)) := by simpa using num 27
  have hk : D (fun s _ _ _ _ => (9 : Ω s)) := by simpa using num 9
  exact (((h2.sq.opp.times h8).minus (hn.times h4.cube)).minus
    (hj.times h6.sq)).plus (((hk.times h2).times h4).times h6)
lemma elliptic : Test (fun s => (cur s).IsElliptic) := by
  apply deltaD.eqz.test.neg.equiv
  intro s
  simp [extC,WeierstrassCurve.map_Δ,WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,
    map_eq_zero_iff _ (algebraMap s.K (Ω s)).injective]

abbrev Rule := (s : State) → Pt s → Ω s
def plane : Rule := fun s => ev s s.i.2.1
def ell : Rule := fun s u =>
  let e := extC s
  u.2^2 + e.a₁*u.1*u.2 + e.a₃*u.2 - (u.1^3 + e.a₂*u.1^2 + e.a₄*u.1 + e.a₆)
lemma ep {x y : Fn} (hx : D x) (hy : D y) :
    D (fun s u v a b => ell s (x s u v a b,y s u v a b)) :=
  ((hy.sq.plus ((a1.times hx).times hy)).plus (a3.times hy)).minus
    (((hx.cube.plus (a2.times hx.sq)).plus (a4.times hx)).plus a6)
def op (r : Rule) (p : I → Triple) (s : State) :=
  {u : Pt s | r s u = 0 ∧ ev s (p s.i).2.2 u ≠ 0}
def act (p : I → Triple) (s : State) (u : Pt s) :=
  (ev s (p s.i).1 u / ev s (p s.i).2.2 u,ev s (p s.i).2.1 u / ev s (p s.i).2.2 u)
def good (r t : Rule) (p q : I → Triple) (s : State) :=
  ∀ u ∈ op r p s, act p s u ∈ op t q s ∧ act q s (act p s u) = u
lemma nonempty {r : Rule} {p : I → Triple}
    (h : D (fun s u _ _ _ => r s u)) (hp : Computable p) :
    Test (fun s => (op r p s).Nonempty) := by
  apply (h.eqz.conj (((uev (snd.comp (snd.comp hp))).times auxA).eq oneD)).test.equiv
  intro s
  constructor
  · rintro ⟨u,_,a,_,hu,ha⟩
    exact ⟨u,hu,left_ne_zero_of_mul_eq_one ha⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,(0,0),_,0,hu,mul_inv_cancel₀ he⟩

set_option maxHeartbeats 1000000 in
lemma checkDir {r t : Rule} {p q : I → Triple}
    (h : D (fun s u _ _ _ => r s u)) (ht : D (fun s _ v _ _ => t s v))
    (hp : Computable p) (hq : Computable q) : Test (good r t p q) := by
  have d := uev (snd.comp (snd.comp hp))
  have e := vev (snd.comp (snd.comp hq))
  have base := h.eqz.conj (((d.times auxA).eq oneD).conj
    (((uev (fst.comp hp)).eq (v1.times d)).conj
      ((uev (fst.comp (snd.comp hp))).eq (v2.times d))))
  have forward (f : Rule) (hf : D (fun s _ v _ _ => f s v)) :
      Test (fun s => ∀ u ∈ op r p s, f s (act p s u) = 0) := by
    apply (base.conj ((hf.times auxB).eq oneD)).test.neg.equiv
    intro s
    constructor
    · intro nh u hu
      by_contra hn
      exact nh ⟨u,act p s u,_,_,⟨hu.1,mul_inv_cancel₀ hu.2,
        (div_mul_cancel₀ _ hu.2).symm,(div_mul_cancel₀ _ hu.2).symm⟩,mul_inv_cancel₀ hn⟩
    · rintro hh ⟨u,v,a,b,⟨hu,ha,hx,hy⟩,hb⟩
      have hd := left_ne_zero_of_mul_eq_one ha
      have hv : act p s u = v := Prod.ext ((div_eq_iff hd).mpr hx) ((div_eq_iff hd).mpr hy)
      exact left_ne_zero_of_mul_eq_one hb (hv ▸ hh u ⟨hu,hd⟩)
  have nz : Test (fun s => ∀ u ∈ op r p s, ev s (q s.i).2.2 (act p s u) ≠ 0) := by
    apply (base.conj e.eqz).test.neg.equiv
    intro s
    constructor
    · intro nh u hu hn
      exact nh ⟨u,act p s u,_,0,⟨hu.1,mul_inv_cancel₀ hu.2,
        (div_mul_cancel₀ _ hu.2).symm,(div_mul_cancel₀ _ hu.2).symm⟩,hn⟩
    · rintro hh ⟨u,v,a,b,⟨hu,ha,hx,hy⟩,hb⟩
      have hd := left_ne_zero_of_mul_eq_one ha
      have hv : act p s u = v := Prod.ext ((div_eq_iff hd).mpr hx) ((div_eq_iff hd).mpr hy)
      exact hh u ⟨hu,hd⟩ (by rw [hv]; exact hb)
  have coord (w : I → Row) (hw : Computable w) (j : ∀ s : State, Pt s → Ω s)
      (hj : D (fun s u _ _ _ => j s u)) :
      Test (fun s => ∀ u ∈ op r p s, ev s (w s.i) (act p s u) =
        j s u * ev s (q s.i).2.2 (act p s u)) := by
    apply (base.conj ((((vev hw).minus (hj.times e)).times auxB).eq oneD)).test.neg.equiv
    intro s
    constructor
    · intro nh u hu
      by_contra hn
      exact nh ⟨u,act p s u,_,_,⟨hu.1,mul_inv_cancel₀ hu.2,
        (div_mul_cancel₀ _ hu.2).symm,(div_mul_cancel₀ _ hu.2).symm⟩,
        mul_inv_cancel₀ (sub_ne_zero.mpr hn)⟩
    · rintro hh ⟨u,v,a,b,⟨hu,ha,hx,hy⟩,hb⟩
      have hd := left_ne_zero_of_mul_eq_one ha
      have hv : act p s u = v := Prod.ext ((div_eq_iff hd).mpr hx) ((div_eq_iff hd).mpr hy)
      exact left_ne_zero_of_mul_eq_one hb (sub_eq_zero.mpr (by rw [← hv]; exact hh u ⟨hu,hd⟩))
  apply ((forward t ht).conj (nz.conj ((coord _ (fst.comp hq) (fun _ u => u.1) u1).conj
    (coord _ (fst.comp (snd.comp hq)) (fun _ u => u.2) u2)))).equiv
  intro s
  constructor
  · rintro ⟨hf,hn,hx,hy⟩ u hu
    exact ⟨⟨hf u hu,hn u hu⟩,Prod.ext ((div_eq_iff (hn u hu)).mpr (hx u hu))
      ((div_eq_iff (hn u hu)).mpr (hy u hu))⟩
  · intro hh
    exact ⟨fun u hu => (hh u hu).1.1,fun u hu => (hh u hu).1.2,
      fun u hu => (div_eq_iff (hh u hu).1.2).mp (congrArg Prod.fst (hh u hu).2),
      fun u hu => (div_eq_iff (hh u hu).1.2).mp (congrArg Prod.snd (hh u hu).2)⟩
def fw (i : I) := i.2.2.2.1
def bw (i : I) := i.2.2.2.2
def Dom (s : State) := {v : Pt s | (extC s).toAffine.Equation v.1 v.2 ∧
  ev s (bw s.i).2.2 v ≠ 0}
def target (s : State) := (cur s).IsElliptic ∧ (op plane fw s).Nonempty ∧ (Dom s).Nonempty ∧
  (∀ u ∈ op plane fw s, act fw s u ∈ Dom s ∧ act bw s (act fw s u) = u) ∧
  (∀ u ∈ Dom s, act bw s u ∈ op plane fw s ∧ act fw s (act bw s u) = u)

set_option maxHeartbeats 950000 in
lemma full : Test target := by
  have cf : Computable fw := fst.comp (snd.comp (snd.comp snd))
  have cg : Computable bw := snd.comp (snd.comp (snd.comp snd))
  have hpu : D (fun s u _ _ _ => plane s u) := uev (t:=fun i => i.2.1) (fst.comp snd)
  have hpv : D (fun s _ v _ _ => plane s v) := vev (t:=fun i => i.2.1) (fst.comp snd)
  have heu : D (fun s u _ _ _ => ell s u) := ep u1 u2
  have hev : D (fun s _ v _ _ => ell s v) := ep v1 v2
  apply (elliptic.conj ((nonempty (r:=plane) hpu cf).conj ((nonempty (r:=ell) heu cg).conj
    ((checkDir (r:=plane) (t:=ell) hpu hev cf cg).conj (checkDir (r:=ell) (t:=plane) heu hpv cg cf))))).equiv
  intro s
  have hd : Dom s = op ell bw s := by
    ext v
    simp only [Dom,op,Set.mem_ofPred_eq,ell,WeierstrassCurve.Affine.equation_iff']
  unfold target good
  rw [hd]
end
end ChartSystems

open ChartSystems
set_option maxHeartbeats 1300000 in


theorem Conjectures.CenterManuscripts.PointedChartVerifier : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let T := A × A × A × A × A; let B := P × P × P; let W := T × B × B; let curve := fun {K : Type} [Field K] [NumberField K] (a : K) (t : T) => (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K); let ok := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (w : W) => let L := AlgebraicClosure K; let e := curve a w.1; let ev := fun (q : P) (z : L × L) => MvPolynomial.eval ![z.1,z.2] (MvPolynomial.map (algebraMap K L) (H a q)); let loc := fun (r : B) (z : L × L) => ev r.2.2 z ≠ 0; let act := fun (r : B) (z : L × L) => (ev r.1 z / ev r.2.2 z,ev r.2.1 z / ev r.2.2 z); let U := {z : L × L | ev p z = 0 ∧ loc w.2.1 z}; let V := {z : L × L | (e.map (algebraMap K L)).toAffine.Equation z.1 z.2 ∧ loc w.2.2 z}; e.IsElliptic ∧ U.Nonempty ∧ V.Nonempty ∧ (∀ z ∈ U, act w.2.1 z ∈ V ∧ act w.2.2 (act w.2.1 z) = z) ∧ (∀ z ∈ V, act w.2.2 z ∈ U ∧ act w.2.1 (act w.2.2 z) = z); ∃ v : A × P × W →. Bool, Partrec v ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (p : P) (w : W), ∃ b ∈ v (l,p,w), (b = true ↔ ok a p w)) := by
  classical
  intro A P pol valid val Z H Abs T B W curve ok
  obtain ⟨f,hf,h⟩ := full
  refine ⟨_,hf,?_⟩
  intro K _ _ a l hl p w
  let s : State := { K := K, a := a, i := (l,p,w), valid := hl.1 }
  exact ⟨f (l,p,w),Part.mem_some _,h s⟩
