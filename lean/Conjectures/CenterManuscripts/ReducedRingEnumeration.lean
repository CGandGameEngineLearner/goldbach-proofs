import Mathlib
import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.FieldInfiniteStream

/- The generic fibre need not be finite dimensional. A prime chosen away
from all nonzero natural multiples of powers of a nonzero element separates
it in characteristic zero. Transfer to algebraic points is then needed only
for a finite polynomial system. We enumerate first representatives in code
order. Goldbach dependency closure bfd97806bbc0 supplies the finite-system
decision, sparse operations and coding primitives. -/
namespace ReducedStream

lemma separate {R : Type} [CommRing R] [IsReduced R] [IsAddTorsionFree R]
    {a : R} (ha : a ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : R →+* K), φ a ≠ 0 := by
  let S : Submonoid R :=
    { carrier := {x | ∃ n e : ℕ, n ≠ 0 ∧ (n : R) * a^e = x}
      one_mem' := ⟨1,0,by decide,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n,e,hn,rfl⟩ ⟨m,d,hm,rfl⟩
        exact ⟨n*m,e+d,mul_ne_zero hn hm,by rw [Nat.cast_mul,pow_add]; ring⟩ }
  have dis : Disjoint (↑(⊥ : Ideal R) : Set R) (S : Set R) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨n,e,hn,rfl⟩
    have he : (n : R) * a ^ e = 0 := Ideal.mem_bot.mp h
    have hz : a ^ e = 0 := by
      apply (nsmul_eq_zero_iff_right hn).mp
      rw [nsmul_eq_mul,he]
    exact ha (IsReduced.eq_zero a ⟨e,hz⟩)
  obtain ⟨p,hp,-,hs⟩ := Ideal.exists_le_prime_disjoint ⊥ S dis
  have avoid := Set.disjoint_left.mp hs
  have : CharZero (R ⧸ p) := by
    apply charZero_of_inj_zero
    intro n h
    by_contra hn
    exact avoid (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast,h] :
      Ideal.Quotient.mk p (n : R) = 0)) ⟨n,0,hn,by simp⟩
  let K := FractionRing (R ⧸ p)
  refine ⟨K,inferInstance,inferInstance,
    (algebraMap (R ⧸ p) K).comp (Ideal.Quotient.mk p),fun h => ?_⟩
  have he : Ideal.Quotient.mk p a = 0 :=
    IsFractionRing.injective _ K (h.trans (map_zero _).symm)
  exact avoid (Ideal.Quotient.eq_zero_iff_mem.mp he) ⟨1,1,one_ne_zero,by simp⟩

open MvPolynomial Conjectures.CenterManuscripts
abbrev T := List (ℤ × List ℕ)
abbrev E := List (List (T × ℕ × ℕ))
abbrev Input := ℕ × List T × E
abbrev Pair := T × T
abbrev L := SystemOps.L
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
def legal (n : ℕ) (t : T) : Prop := ∀ m ∈ t, ∀ i ∈ m.2, i < n

noncomputable section

def sym (n i : ℕ) : Poly n := if h : i < n then X ⟨i,h⟩ else 0
def word (n : ℕ) (t : T) : Poly n :=
  (t.map fun u => (u.1 : Poly n) * (u.2.map (sym n)).prod).sum

def rel (n : ℕ) (s : List T) := Ideal.span (word n '' (↑s.toFinset : Set T))
abbrev R (n : ℕ) (s : List T) := Poly n ⧸ rel n s
def elem (n : ℕ) (s : List T) (t : T) := Ideal.Quotient.mk (rel n s) (word n t)
def out (n : ℕ) (s : List T) (v : Pair) := (elem n s v.1,elem n s v.2)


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

def raw (t : T) : L := t.map fun m => ((m.1,0),m.2)
def sub (u v : L) := u ++ SystemOps.mul [((-1,0),[])] v
def xp (i : ℕ) : L := [((1,0),[i])]
def probe (n : ℕ) (s : List T) (u : L) :=
  sub (SystemOps.mul (xp n) u) SystemOps.one :: s.map raw

variable {n : ℕ} {s : List T} {K : Type} [Field K] [CharZero K]
def ev (x : ℕ → K) (u : L) := aeval x (SystemOps.P u)
def atX (n : ℕ) (x : ℕ → K) : Poly n →+* K :=
  eval₂Hom (Int.castRingHom K) (fun i => x i.val)

lemma ev_sub (x : ℕ → K) (u v : L) : ev x (sub u v) = ev x u - ev x v := by
  simp [ev,sub,SystemOps.app,SystemOps.valmul,SystemOps.constP,SystemOps.val,sub_eq_add_neg]

lemma ev_xp (x : ℕ → K) (i : ℕ) : ev x (xp i) = x i := by
  rw [ev,xp,SystemOps.split,SystemOps.constP]
  simp [SystemOps.val]

lemma rawTerm (x : ℕ → K) (a : ℤ) (l : List ℕ) :
    ev x [((a,0),l)] = (a:K) * (l.map x).prod := by
  induction l with
  | nil => simp [ev,SystemOps.constP,SystemOps.val]
  | cons i l ih =>
    unfold ev at *
    rw [SystemOps.split,map_mul,aeval_X,ih,List.map_cons,List.prod_cons]
    ring

lemma raw_ok (x : ℕ → K) (t : T) (ht : legal n t) :
    ev x (raw t) = atX n x (word n t) := by
  induction t with
  | nil => simp [word,raw,ev,SystemOps.nil]
  | cons m t ih =>
    have em : (m.2.map (sym n)).map (atX n x) = m.2.map x := by
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp [sym,ht m (by simp) i hi,atX]
    have e : ev x (raw (m::t)) = ev x [((m.1,0),m.2)] + ev x (raw t) := by
      unfold raw ev
      rw [List.map_cons,SystemOps.cons,map_add]
    rw [e,rawTerm,ih (fun a h => ht a (List.mem_cons_of_mem _ h))]
    simp only [word,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast,map_list_prod,em]


lemma probe_ok (x : ℕ → K) (hs : ∀ t ∈ s, legal n t) (u : L) :
    (∀ l ∈ probe n s u, ev x l = 0) ↔
      x n * ev x u = 1 ∧ rel n s ≤ RingHom.ker (atX n x) := by
  have h : ev x (SystemOps.mul (xp n) u) = x n * ev x u := by
    rw [← ev_xp x n]
    simp only [ev,SystemOps.valmul,map_mul]
  rw [probe,List.forall_mem_cons,ev_sub,h,sub_eq_zero,show ev x SystemOps.one = 1 by
    simp [ev,SystemOps.oneP],rel,Ideal.span_le]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro hh _ ⟨t,ht,rfl⟩
    have hmem : t ∈ s := List.mem_toFinset.mp ht
    rw [SetLike.mem_coe,RingHom.mem_ker,← raw_ok x t (hs _ hmem)]
    exact hh _ (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  · rintro hg _ hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    rw [raw_ok x t (hs _ ht)]
    exact RingHom.mem_ker.mp (hg (Set.mem_image_of_mem _ (List.mem_toFinset.mpr ht)))

lemma transfer (v : List L) (x : ℕ → K) (hx : ∀ t ∈ v, ev x t = 0) :
    ∃ y : ℕ → AlgebraicClosure ℚ, ∀ t ∈ v, ev y t = 0 := by
  classical
  let U := (v.map SystemOps.P).toFinset
  have h : Ideal.span (U : Set SystemOps.A) ≤
      RingHom.ker (aeval x : SystemOps.A →ₐ[ℚ] K) := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact RingHom.mem_ker.mpr (hx a ha)
  have ne : Ideal.span (U : Set SystemOps.A) ≠ ⊤ := by
    intro e
    apply one_ne_zero (α := K)
    simpa using RingHom.mem_ker.mp
      (h (show 1 ∈ Ideal.span (U : Set SystemOps.A) from e.symm ▸ Submodule.mem_top))
  obtain ⟨y,hy⟩ := (GeometricFiniteSystem ℕ U).mp ne
  exact ⟨y,fun t ht => hy _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))⟩

def Interprets (n : ℕ) (u : L) (p : Poly n) :=
  ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K), ev x u = atX n x p

lemma witness_iff [IsReduced (R n s)] [IsAddTorsionFree (R n s)]
    (hs : ∀ t ∈ s, legal n t) {u : L} {p : Poly n} (hp : Interprets n u p) :
    (∃ x : ℕ → AlgebraicClosure ℚ, ∀ l ∈ probe n s u, ev x l = 0) ↔
    Ideal.Quotient.mk (rel n s) p ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩ he
    obtain ⟨h,hg⟩ := (probe_ok x hs u).mp hx
    have z := RingHom.mem_ker.mp (hg (Ideal.Quotient.eq_zero_iff_mem.mp he))
    rw [hp _ x,z,mul_zero] at h
    exact zero_ne_one h
  · intro he
    obtain ⟨M,inst,cz,φ,hn⟩ := separate he
    let ρ := φ.comp (Ideal.Quotient.mk (rel n s))
    let y (i : ℕ) : M := if h : i < n then ρ (X ⟨i,h⟩) else (ρ p)⁻¹
    have ey : atX n y = ρ := by
      ext i
      · simp [atX,y]
      · unfold atX
        rw [eval₂Hom_X']
        simp [y]
    apply transfer _ y
    rw [probe_ok y hs,hp M y,ey]
    refine ⟨?_,?_⟩
    · simpa [y] using inv_mul_cancel₀ (show ρ p ≠ 0 from hn)
    · intro q hq
      rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]


def power (u : L) (e : ℕ) : L := Nat.rec SystemOps.one (fun _ v => SystemOps.mul v u) e

lemma power_ok (x : ℕ → K) (u : L) (e : ℕ) : ev x (power u e) = ev x u ^ e := by
  induction e with
  | zero => simp [power,ev,SystemOps.oneP]
  | succ e ih =>
    change ev x (SystemOps.mul (power u e) u) = _
    rw [pow_succ,← ih]
    simp only [ev,SystemOps.valmul,map_mul]

abbrev M := T × ℕ × ℕ
def term (v : Pair) (t : M) :=
  SystemOps.mul (SystemOps.mul (raw t.1) (power (raw v.1) t.2.1)) (power (raw v.2) t.2.2)
def formula (v : Pair) (p : List M) := p.flatMap (term v)
def value (n : ℕ) (v : Pair) (p : List M) : Poly n :=
  (p.map fun t => word n t.1 * word n v.1 ^ t.2.1 * word n v.2 ^ t.2.2).sum
def proper (n : ℕ) (v : Pair) := legal n v.1 ∧ legal n v.2

lemma formula_ok (v : Pair) (hv : proper n v) (p : List M) (hp : ∀ t ∈ p, legal n t.1) :
    Interprets n (formula v p) (value n v p) := by
  intro K _ _ x
  have times (a b : L) : ev x (SystemOps.mul a b) = ev x a * ev x b := by
    simp only [ev,SystemOps.valmul,map_mul]
  have add (a b : L) : ev x (a ++ b) = ev x a + ev x b := by
    simp only [ev,SystemOps.app,map_add]
  induction p with
  | nil => simp [ev,SystemOps.nil,value,formula]
  | cons t p ih =>
    rw [show formula v (t::p) = term v t ++ formula v p from rfl,add,
      ih (fun u hu => hp _ (List.mem_cons_of_mem _ hu)),term,times,times,power_ok,power_ok,
      raw_ok x t.1 (hp _ (by simp)),raw_ok x _ hv.1,raw_ok x _ hv.2]
    simp only [value,List.map_cons,List.sum_cons,map_add,map_mul,map_pow]

def Y (n : ℕ) (s : List T) (e : E) :=
  {u : R n s × R n s | ∀ p ∈ e,
    (p.map fun t => elem n s t.1 * u.1^t.2.1 * u.2^t.2.2).sum = 0}

def valid (d : List L → Bool) (i : Input) (v : Pair) : Bool :=
  i.2.2.all fun p => !(d (probe i.1 i.2.1 (formula v p)))

def same (d : List L → Bool) (i : Input) (v w : Pair) : Bool :=
  !(d (probe i.1 i.2.1 (sub (raw v.1) (raw w.1)))) &&
  !(d (probe i.1 i.2.1 (sub (raw v.2) (raw w.2))))

def Decides (d : List L → Bool) := ∀ v, d v = true ↔
  ∃ x : ℕ → AlgebraicClosure ℚ, ∀ l ∈ v, ev x l = 0

section Tests
variable [IsReduced (R n s)] [IsAddTorsionFree (R n s)]
variable {d : List L → Bool} (hd : Decides d) (hs : ∀ t ∈ s, legal n t)
include hd hs

theorem valid_iff (e : E) (he : ∀ p ∈ e, ∀ t ∈ p, legal n t.1) (v : Pair) (hv : proper n v) :
    valid d (n,s,e) v = true ↔ out n s v ∈ Y n s e := by
  unfold valid
  rw [List.all_eq_true]
  apply forall_congr' fun p => forall_congr' fun hp => ?_
  have h := (hd _).trans (witness_iff hs (formula_ok v hv p (he p hp)))
  simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h,not_not]
  simp only [value,out,elem,map_list_sum,List.map_map,Function.comp_def,map_mul,map_pow]

theorem same_iff (e : E) {v w : Pair} (hv : proper n v) (hw : proper n w) :
    same d (n,s,e) v w = true ↔ out n s v = out n s w := by
  have subtest (a b : T) (ha : legal n a) (hb : legal n b) :
      d (probe n s (sub (raw a) (raw b))) = true ↔ elem n s a ≠ elem n s b := by
    have h : Interprets n (sub (raw a) (raw b)) (word n a - word n b) := by
      intro K _ _ x
      rw [ev_sub,raw_ok x _ ha,raw_ok x _ hb,map_sub]
    rw [hd,witness_iff hs h,map_sub,sub_ne_zero]
    rfl
  simp only [same,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,subtest _ _ hv.1 hw.1,
    subtest _ _ hv.2 hw.2,not_not,out,Prod.mk.injEq]

end Tests


def check (n : ℕ) (t : T) := t.all fun m => m.2.all fun i => decide (i < n)

lemma check_iff (n : ℕ) (t : T) : check n t = true ↔ legal n t := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,legal]

def trim (n : ℕ) (t : T) : T := cond (check n t) t []
def read (n k : ℕ) : Pair := let v := CMStream.decV Pair k; (trim n v.1,trim n v.2)

lemma proper_read (n k : ℕ) : proper n (read n k) := by
  have e (t : T) : legal n (trim n t) := by
    unfold trim
    cases h : check n t
    · simp [legal]
    · exact (check_iff _ _).mp h
  exact ⟨e _,e _⟩

lemma onto (n : ℕ) (s : List T) (z : R n s × R n s) :
    ∃ k : ℕ, out n s (read n k) = z := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective z.1
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective z.2
  obtain ⟨u,hu,rfl⟩ := represent n a
  obtain ⟨v,hv,rfl⟩ := represent n b
  refine ⟨CMStream.encV (u,v),?_⟩
  simp only [read,CMStream.de,trim,(check_iff _ _).mpr hu,(check_iff _ _).mpr hv,
    Bool.cond_true,out,elem,ha,hb]

section Codes
open Primrec

lemma rawP : Primrec raw :=
  list_map Primrec.id ((((fst.comp snd).pair (const 0)).pair (snd.comp snd)).to₂)

lemma subP : Primrec₂ sub :=
  (list_append.comp fst (SystemOps.mulP.comp (const [((-1,0),[])]) snd)).to₂

lemma xpP : Primrec xp :=
  list_cons.comp ((const (1,0)).pair (list_cons.comp Primrec.id (const []))) (const [])

lemma probeP : Primrec₂ (fun (i : Input) (u : L) => probe i.1 i.2.1 u) := by
  exact (list_cons.comp (subP.comp (SystemOps.mulP.comp (xpP.comp (fst.comp fst)) snd)
    (const SystemOps.one)) (list_map (fst.comp (snd.comp fst)) (rawP.comp snd).to₂)).to₂

lemma powerP : Primrec₂ power :=
  nat_rec (const SystemOps.one) (SystemOps.mulP.comp (snd.comp snd) fst).to₂

lemma termP : Primrec₂ term :=
  (SystemOps.mulP.comp
    (SystemOps.mulP.comp (rawP.comp (fst.comp snd))
      (powerP.comp (rawP.comp (fst.comp fst)) (fst.comp (snd.comp snd))))
    (powerP.comp (rawP.comp (snd.comp fst)) (snd.comp (snd.comp snd)))).to₂

lemma formulaP : Primrec₂ formula :=
  (list_flatMap snd (termP.comp (fst.comp fst) snd).to₂).to₂

lemma checkP : Primrec₂ check := by
  have c : Primrec₂ (fun (a : ℕ × T) (m : ℤ × List ℕ) =>
      m.2.all fun i => decide (i < a.1)) := by
    exact (list_all (snd.comp snd) (nat_lt.decide.comp snd (fst.comp (fst.comp fst))).to₂).to₂
  exact (list_all snd c).to₂

lemma trimP : Primrec₂ trim :=
  (Primrec.cond (checkP.comp fst snd) snd (const [])).to₂

end Codes

section Algorithms
open Computable

lemma readC : Computable₂ read := by
  have c : Computable (fun z : ℕ × ℕ => CMStream.decV Pair z.2) := (CMStream.decC _).comp snd
  exact ((trimP.to_comp.comp fst (fst.comp c)).pair (trimP.to_comp.comp fst (snd.comp c))).to₂

lemma negC : Computable (!·) :=
  (Computable.cond Computable.id (const false) (const true)).of_eq (by rintro (_|_) <;> rfl)

lemma andC : Computable₂ (· && ·) :=
  (Computable.cond fst snd (const false)).to₂.of_eq (by rintro ⟨(_|_),_⟩ <;> rfl)

variable {d : List L → Bool} (cd : Computable d)
include cd

lemma validC : Computable₂ (valid d) := by
  have c : Computable₂ (fun (z : Input × Pair) (p : List M) =>
      !(d (probe z.1.1 z.1.2.1 (formula z.2 p)))) :=
    (negC.comp (cd.comp (probeP.to_comp.comp (fst.comp fst)
      (formulaP.to_comp.comp (snd.comp fst) snd)))).to₂
  exact (FieldSysCommon.allC (snd.comp (snd.comp fst)) c).to₂

lemma sameC : Computable₂ (fun (z : Input × Pair) (w : Pair) => same d z.1 z.2 w) := by
  let C := (Input × Pair) × Pair
  have c {a b : C → T} (ca : Computable a) (cb : Computable b) :
      Computable (fun z : C => !(d (probe z.1.1.1 z.1.1.2.1 (sub (raw (a z)) (raw (b z)))))) :=
    negC.comp (cd.comp (probeP.to_comp.comp (fst.comp fst)
      (subP.to_comp.comp (rawP.to_comp.comp ca) (rawP.to_comp.comp cb))))
  exact (andC.comp (c (fst.comp (snd.comp fst)) (fst.comp snd))
    (c (snd.comp (snd.comp fst)) (snd.comp snd))).to₂

end Algorithms


def fresh (d : List L → Bool) (i : Input) (k : ℕ) :=
  valid d i (read i.1 k) &&
    (List.range k).all fun r => !(same d i (read i.1 k) (read i.1 r))

open Computable in
lemma freshC {d : List L → Bool} (cd : Computable d) : Computable₂ (fresh d) := by
  have v : Computable (fun z : Input × ℕ => read z.1.1 z.2) := readC.comp (fst.comp fst) snd
  have c : Computable₂ (fun (z : Input × ℕ) (r : ℕ) =>
      !(same d z.1 (read z.1.1 z.2) (read z.1.1 r))) :=
    (negC.comp ((sameC cd).comp ((fst.comp fst).pair (v.comp fst))
      (readC.comp (fst.comp (fst.comp fst)) snd))).to₂
  exact (andC.comp ((validC cd).comp fst v)
    (FieldSysCommon.allC (Primrec.list_range.to_comp.comp snd) c)).to₂

section Nth
open Computable
variable {U : Type} [Primcodable U] {b : U → ℕ → Bool}

def hits (b : U → ℕ → Bool) (u : U) (k : ℕ) :=
  ((List.range k).map fun r => cond (b u r) 1 0).sum

omit [Primcodable U] in
lemma hits_eq (u : U) (k : ℕ) :
    hits b u k = Nat.count (fun r => b u r = true) k := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    unfold hits at *
    rw [List.range_succ,List.map_append,List.sum_append,ih,Nat.count_succ]
    cases h : b u k <;> simp [h]

lemma select (cb : Computable₂ b) :
    ∃ q : U × ℕ →. ℕ, Partrec q ∧ ∀ u, (Set.ofPred (fun k => b u k = true)).Infinite →
      ∀ j, Nat.nth (fun k => b u k = true) j ∈ q (u,j) := by
  have h : Computable₂ (hits b) := by
    have c : Computable₂ (fun (z : U × ℕ) (r : ℕ) => cond (b z.1 r) 1 0) :=
      (Computable.cond (cb.comp (fst.comp fst) snd) (const 1) (const 0)).to₂
    exact ((Primrec.list_sum Primrec.id).to_comp.comp
      (FieldSysCommon.mapC (Primrec.list_range.to_comp.comp snd) c)).to₂
  let chk (z : U × ℕ) (k : ℕ) := b z.1 k && decide (hits b z.1 k = z.2)
  have cc : Computable₂ chk :=
    (andC.comp (cb.comp (fst.comp fst) snd)
      (Primrec.eq.decide.to_comp.comp (h.comp (fst.comp fst) snd) (snd.comp fst))).to₂
  obtain ⟨q,cq,spec⟩ := FieldSysCommon.search cc
  refine ⟨q,cq,?_⟩
  intro u hi j
  let p (r : ℕ) := b u r = true
  have h₁ := Nat.nth_mem_of_infinite hi j
  have h₂ := Nat.count_nth_of_infinite hi j
  have hh : chk (u,j) (Nat.nth p j) = true := by
    simp only [chk,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h₁,(hits_eq u _).trans h₂⟩
  obtain ⟨k,hk,hc⟩ := spec (u,j) ⟨_,hh⟩
  simp only [chk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨a,c⟩ := hc
  have hk' : k = Nat.nth p j := Nat.count_injective a h₁
    ((hits_eq u k).symm.trans (c.trans h₂.symm))
  exact hk' ▸ hk
end Nth


/-- Enumeration by the least index in each fibre, for any surjective coding. -/
lemma first_codes {D : Type} {f : ℕ → D} (hf : Function.Surjective f) {Y : Set D}
    (hi : Y.Infinite) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ k, p k ↔ f k ∈ Y ∧ ∀ j < k, f k ≠ f j) :
    (Set.ofPred p).Infinite ∧ Function.Injective (f ∘ Nat.nth p) ∧
      Set.range (f ∘ Nat.nth p) = Y := by
  classical
  have full (z : D) (hz : z ∈ Y) : ∃ k, p k ∧ f k = z := by
    have e : ∃ k, f k = z := hf z
    refine ⟨Nat.find e,(hp _).mpr ⟨(Nat.find_spec e).symm ▸ hz,?_⟩,Nat.find_spec e⟩
    exact fun j hj h => Nat.find_min e hj (h.symm.trans (Nat.find_spec e))
  have inf : (Set.ofPred p).Infinite := fun h =>
    hi ((h.image f).subset (fun z hz => full z hz))
  have ok (i : ℕ) := (hp _).mp (Nat.nth_mem_of_infinite inf i)
  refine ⟨inf,?_,?_⟩
  · intro i j e
    change f (Nat.nth p i) = f (Nat.nth p j) at e
    apply Nat.nth_injective inf
    exact le_antisymm (le_of_not_gt fun h => (ok i).2 _ h e)
      (le_of_not_gt fun h => (ok j).2 _ h e.symm)
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (ok i).1
    · intro hz
      obtain ⟨k,hk,e⟩ := full z hz
      exact ⟨Nat.count p k, by rw [Function.comp_apply,Nat.nth_count hk,e]⟩

end
end ReducedStream

open ReducedStream in
theorem Conjectures.CenterManuscripts.ReducedRingEnumeration : (by
  classical
  exact let T := List (ℤ × List ℕ); let legal := fun (n : ℕ) (u : T) => ∀ t ∈ u, ∀ i ∈ t.2, i < n; let word := fun (n : ℕ) (u : T) => (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum; let rel := fun n (s : List T) => Ideal.span (word n '' (↑s.toFinset : Set T)); let Q := fun n s => MvPolynomial (Fin n) ℤ ⧸ rel n s; let elem := fun n s u => Ideal.Quotient.mk (rel n s) (word n u); let ok := fun n s => (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)); let E := List (List (T × ℕ × ℕ)); let input := ℕ × List T × E; let Y := fun (n : ℕ) (s : List T) (e : E) => {u : Q n s × Q n s | ∀ p ∈ e, (p.map (fun t => elem n s t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let out := fun n s (v : T × T) => (elem n s v.1, elem n s v.2); let allowed := fun n (v : T × T) => legal n v.1 ∧ legal n v.2; ∃ f : input × ℕ →. (T × T), Partrec f ∧ ∀ (n : ℕ) (s : List T), ok n s → ∀ e : E, (∀ p ∈ e, ∀ t ∈ p, legal n t.1) → (Y n s e).Infinite → ∃ g : ℕ → T × T, (∀ i, g i ∈ f ((n,s,e),i) ∧ allowed n (g i)) ∧ Function.Injective (out n s ∘ g) ∧ Set.range (out n s ∘ g) = Y n s e) := by
  classical
  intro T legal word rel Q elem ok E input Y out allowed
  obtain ⟨d,cd,hd⟩ := Conjectures.CenterManuscripts.SystemAlgebraicDecision
  obtain ⟨q,cq,hq⟩ := ReducedStream.select (freshC cd)
  let decode (z : input × ℕ) (k : ℕ) := read z.1.1 k
  have cc : Computable₂ decode :=
    (readC.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  refine ⟨fun z => (q z).map (decode z),cq.map cc,?_⟩
  intro n s h e he hi
  have red : IsReduced (R n s) := h.2.2.1
  have tor : IsAddTorsionFree (R n s) := h.2.2.2.1
  let p := fun k => fresh d (n,s,e) k = true
  let f := fun k => out n s (read n k)
  have hp (k : ℕ) : p k ↔ f k ∈ Y n s e ∧ ∀ j < k, f k ≠ f j := by
    simp only [p,fresh,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq]
    refine and_congr (valid_iff (d := d) hd h.1 e he _ (proper_read n k)) ?_
    exact forall_congr' fun j => forall_congr' fun _ =>
      not_congr (same_iff (d := d) hd h.1 e (proper_read n k) (proper_read n j))
  obtain ⟨inf,inj,cover⟩ := first_codes (f := f) (onto n s) hi p hp
  refine ⟨fun j => read n (Nat.nth p j),?_,inj,cover⟩
  exact fun j => ⟨Part.mem_map _ (hq (n,s,e) inf j),proper_read _ _⟩
