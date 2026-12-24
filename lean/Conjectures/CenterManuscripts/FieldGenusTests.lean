import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.Equations
import Conjectures.CenterManuscripts.PlaneRationalityDecision.Bridge
import Conjectures.CenterManuscripts.FieldPowerCanonical

namespace FieldGenusTestsAux

open Polynomial IntermediateField WeierstrassCurve
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneHighAux.Code
open scoped Polynomial.Bivariate

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)

section Computability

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

lemma val_ratLit (ρ : Code.Env) (q : ℚ) :
    Code.val ρ (ratLit q) = algebraMap ℚ Ground q := by
  rw [Code.val, ratLit, SystemOps.constP, MvPolynomial.aeval_C, val_ofRat]

def evalPolL (v : A) : SystemOps.L :=
  v.foldr (fun q acc => ratLit q ++ SystemOps.mul acc (Code.parVar 8)) []

lemma evalPolLC : Computable evalPolL := by
  have hstep : Computable₂ (fun (_ : A) (t : ℚ × SystemOps.L) =>
      ratLit t.1 ++ SystemOps.mul t.2 (Code.parVar 8)) :=
    (Computable.list_append.comp
      (ratLitC.comp (Computable.fst.comp Computable.snd))
      (SystemOps.mulP.to_comp.to₂.comp (Computable.snd.comp Computable.snd)
        (Computable.const (Code.parVar 8)))).to₂
  exact FieldPowerCanonicalAux.foldC Computable.id (Computable.const []) hstep

lemma val_evalPolL (ρ : Code.Env) (v : A) :
    Code.val ρ (evalPolL v) = Polynomial.aeval (Code.param ρ 8) (FieldPowerCanonicalAux.pol v) := by
  induction v with
  | nil =>
    simp [evalPolL, FieldPowerCanonicalAux.pol, Code.val_nil]
  | cons q v ih =>
    rw [evalPolL, List.foldr_cons]
    change Code.val ρ (ratLit q ++ SystemOps.mul (evalPolL v) (Code.parVar 8)) = _
    rw [Code.val_app, Code.val_mul, val_ratLit, ih, Code.parVar, Code.val_sym,
      FieldPowerCanonicalAux.pol_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

def scalarL (c : SystemOps.L) : Code.T := ((Code.sc c, []), Code.sc (Code.lit 1))

lemma scalarLP : Primrec scalarL :=
  ((Code.scP.pair (Primrec.const [])).pair (Primrec.const (Code.sc (Code.lit 1))))

lemma scalarL_ok (ρ : Code.Env) (c : SystemOps.L) :
    Code.realize ρ (scalarL c) (algebraMap Ground (Code.model ρ).FunctionField (Code.val ρ c)) := by
  simp [Code.realize, scalarL, Code.act, Code.topVal]

def monoF (x y : Code.T) (t : A × ℕ × ℕ) : Code.T :=
  Code.prod (Code.prod (scalarL (evalPolL t.1)) (Code.power x t.2.1)) (Code.power y t.2.2)

def totalF (x y : Code.T) (p : P) : Code.T :=
  p.foldr (fun t z => Code.plus (monoF x y t) z) (Code.scalar 0)

abbrev PL := List (SystemOps.L × ℕ × ℕ)

def evalP (p : P) : PL :=
  p.map fun t => (evalPolL t.1, t.2)

lemma evalPC : Computable evalP := by
  have h : Computable₂ (fun (_ : P) (t : A × ℕ × ℕ) => (evalPolL t.1, t.2)) :=
    ((evalPolLC.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)).to₂
  exact FieldPowerCanonicalAux.mapC Computable.id h

def evalInput (inp : A × P) : SystemOps.L × PL :=
  (evalPolL inp.1, evalP inp.2)

lemma evalInputC : Computable evalInput :=
  (evalPolLC.comp Computable.fst).pair (evalPC.comp Computable.snd)

def monoL (x y : Code.T) (t : SystemOps.L × ℕ × ℕ) : Code.T :=
  Code.prod (Code.prod (scalarL t.1) (Code.power x t.2.1)) (Code.power y t.2.2)

def totalL (x y : Code.T) (p : PL) : Code.T :=
  p.foldr (fun t z => Code.plus (monoL x y t) z) (Code.scalar 0)

def weightL (p : PL) : ℕ :=
  p.foldr (fun t n => t.2.1 + t.2.2 + n) 0

def boundL (p : PL) : ℕ := 2 * weightL p + 3

def weightF (p : P) : ℕ :=
  p.foldr (fun t n => t.2.1 + t.2.2 + n) 0

def boundF (p : P) : ℕ := 2 * weightF p + 3

lemma weightL_evalP (p : P) : weightL (evalP p) = weightF p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change t.2.1 + t.2.2 + weightL (evalP p) = t.2.1 + t.2.2 + weightF p
    rw [ih]

lemma boundL_evalP (p : P) : boundL (evalP p) = boundF p := by
  simp [boundL, boundF, weightL_evalP]

lemma totalL_evalP (x y : Code.T) (p : P) : totalL x y (evalP p) = totalF x y p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change Code.plus (monoL x y (evalPolL t.1, t.2)) (totalL x y (evalP p)) =
      Code.plus (monoF x y t) (totalF x y p)
    rw [ih]
    rfl

lemma weightLP : Primrec weightL :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

lemma boundLP : Primrec boundL :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) weightLP) (Primrec.const 3)

lemma totalLP {α : Type} [Primcodable α] {f g : α → Code.T} {l : α → PL}
    (hf : Primrec f) (hg : Primrec g) (hl : Primrec l) :
    Primrec (fun x => totalL (f x) (g x) (l x)) := by
  have t : Primrec (fun x : α × (SystemOps.L × ℕ × ℕ) × Code.T => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have m : Primrec (fun x : α × (SystemOps.L × ℕ × ℕ) × Code.T =>
      monoL (f x.1) (g x.1) x.2.1) :=
    Code.prodP.comp (Code.prodP.comp (scalarLP.comp (Primrec.fst.comp t))
      (Code.powerP.comp (hf.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp t))))
      (Code.powerP.comp (hg.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp t)))
  exact Primrec.list_foldr hl (Primrec.const (Code.scalar 0))
    (Code.plusP.comp m (Primrec.snd.comp Primrec.snd)).to₂

def sysEllL (inp : SystemOps.L × PL) : List SystemOps.L :=
  let x := Code.block (boundL inp.2) 1
  let y := Code.block (boundL inp.2) 4
  inp.1 :: Code.condition x y :: Code.zeros (totalL x y inp.2)

def sysRatL (inp : SystemOps.L × PL) : List SystemOps.L :=
  let x := Code.block (boundL inp.2) 1
  let y := Code.block (boundL inp.2) 4
  Code.equations x.1.2 ++ Code.equations y.1.2 ++ sysEllL inp

lemma sysEllLP : Primrec sysEllL := by
  have x : Primrec (fun inp : SystemOps.L × PL => Code.block (boundL inp.2) 1) :=
    Code.blockP.comp (boundLP.comp Primrec.snd) (Primrec.const 1)
  have y : Primrec (fun inp : SystemOps.L × PL => Code.block (boundL inp.2) 4) :=
    Code.blockP.comp (boundLP.comp Primrec.snd) (Primrec.const 4)
  exact Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp (Code.conditionP.comp x y)
      (Code.zerosP.comp (totalLP x y Primrec.snd)))

lemma sysRatLP : Primrec sysRatL := by
  have x : Primrec (fun inp : SystemOps.L × PL => Code.block (boundL inp.2) 1) :=
    Code.blockP.comp (boundLP.comp Primrec.snd) (Primrec.const 1)
  have y : Primrec (fun inp : SystemOps.L × PL => Code.block (boundL inp.2) 4) :=
    Code.blockP.comp (boundLP.comp Primrec.snd) (Primrec.const 4)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Code.equationsP.comp (Primrec.snd.comp (Primrec.fst.comp x)))
      (Code.equationsP.comp (Primrec.snd.comp (Primrec.fst.comp y))))
    sysEllLP

def sysEll (inp : A × P) : List SystemOps.L :=
  let x := Code.block (boundF inp.2) 1
  let y := Code.block (boundF inp.2) 4
  evalPolL inp.1 :: Code.condition x y :: Code.zeros (totalF x y inp.2)

def sysRat (inp : A × P) : List SystemOps.L :=
  let x := Code.block (boundF inp.2) 1
  let y := Code.block (boundF inp.2) 4
  Code.equations x.1.2 ++ Code.equations y.1.2 ++ sysEll inp

lemma sysEllC : Computable sysEll :=
  (sysEllLP.to_comp.comp evalInputC).of_eq fun ⟨l, p⟩ => by
    unfold sysEll sysEllL evalInput
    simp only [boundL_evalP, totalL_evalP]

lemma sysRatC : Computable sysRat :=
  (sysRatLP.to_comp.comp evalInputC).of_eq fun ⟨l, p⟩ => by
    unfold sysRat sysRatL sysEll sysEllL evalInput
    simp only [boundL_evalP, totalL_evalP]

end Computability

section Semantics

noncomputable section

def polyAt (α : Ground) (p : P) : PlaneRing Ground :=
  (p.map fun t =>
    MvPolynomial.C (Polynomial.aeval α (FieldPowerCanonicalAux.pol t.1)) *
      MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).sum

def biF (α : Ground) (p : P) : Ground[X][Y] :=
  (p.map fun t =>
    Polynomial.C (Polynomial.C (Polynomial.aeval α (FieldPowerCanonicalAux.pol t.1)) *
      Polynomial.X ^ t.2.1) * Polynomial.X ^ t.2.2).sum

lemma biF_image (α : Ground) (p : P) :
    Bivariate.equivMvPolynomial Ground (biF α p) = polyAt α p := by
  induction p with
  | nil => simp [biF, polyAt]
  | cons t p ih =>
    simp only [biF, polyAt, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      Bivariate.equivMvPolynomial_C_X, Bivariate.equivMvPolynomial_X,
      Bivariate.equivMvPolynomial_C_C] at ih ⊢
    rw [ih]

lemma biF_at {M : Type*} [Field M] [Algebra Ground M] (α : Ground) (p : P) (x y : M) :
    aevalAeval x y (biF α p) = MvPolynomial.aeval ![x, y] (polyAt α p) := by
  induction p with
  | nil => simp [biF, polyAt]
  | cons t p ih =>
    simp only [biF, polyAt, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at ih ⊢
    rw [ih]

lemma biF_deg (α : Ground) (p : P) :
    (biF α p).natDegree ≤ weightF p ∧ (Bivariate.swap (biF α p)).natDegree ≤ weightF p := by
  induction p with
  | nil => simp [biF, weightF]
  | cons t p ih =>
    simp only [biF, weightF, List.map_cons, List.sum_cons, List.foldr_cons] at ih ⊢
    constructor
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [map_add]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      rw [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow,
        Bivariate.swap_C_C, Bivariate.swap_X, Bivariate.swap_Y, mul_assoc,
        mul_comm (Polynomial.X ^ t.2.1), ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul]
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma totalF_ok (ρ : Code.Env) {x y : Code.T} {u v : (Code.model ρ).FunctionField}
    (hx : Code.realize ρ x u) (hy : Code.realize ρ y v) (p : P) :
    Code.realize ρ (totalF x y p) (MvPolynomial.aeval ![u, v] (polyAt (Code.param ρ 8) p)) := by
  induction p with
  | nil =>
    simpa [totalF, polyAt] using Code.scalar_ok ρ 0
  | cons t p ih =>
    have hpoly : polyAt (Code.param ρ 8) (t :: p) =
        MvPolynomial.C (Polynomial.aeval (Code.param ρ 8) (FieldPowerCanonicalAux.pol t.1)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + polyAt (Code.param ρ 8) p := by
      simp [polyAt]
    rw [hpoly, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := scalarL_ok ρ (evalPolL t.1)
    rw [val_evalPolL] at hsc
    exact Code.plus_ok (Code.prod_ok (Code.prod_ok hsc (Code.power_ok hx _))
      (Code.power_ok hy _)) ih

def boundedF (α : Ground) (p : P) : Prop :=
  ∃ (a b : Ground) (r s : FracData Ground),
    small (boundF p) r ∧ small (boundF p) s ∧ Code.regular a b r s ∧
    MvPolynomial.aeval ![r.value (curve a b), s.value (curve a b)] (polyAt α p) = 0

def narrowF (α : Ground) (p : P) : Prop :=
  ∃ (a b : Ground) (r s : FracData Ground),
    small (boundF p) r ∧ small (boundF p) s ∧ r.q = 0 ∧ s.q = 0 ∧ Code.regular a b r s ∧
    MvPolynomial.aeval ![r.value (curve a b), s.value (curve a b)] (polyAt α p) = 0

lemma sysEll_iff (l : A) (p : P) :
    (∃ ρ : Code.Env, ∀ c ∈ sysEll (l, p), Code.val ρ c = 0) ↔
      ∃ α : Ground, Polynomial.aeval α (FieldPowerCanonicalAux.pol l) = 0 ∧ boundedF α p := by
  constructor
  · rintro ⟨ρ, h⟩
    rw [sysEll, List.forall_mem_cons, List.forall_mem_cons, val_evalPolL, Code.condition_ok] at h
    obtain ⟨hα, hcond, hzeros⟩ := h
    have hreg := (Code.test_iff (Code.param ρ 0) (Code.param ρ 1)
      (Code.decode ρ (Code.block (boundF p) 1)) (Code.decode ρ (Code.block (boundF p) 4))).mpr
      ⟨_, _, _, _, _, left_ne_zero_of_mul_eq_one hcond⟩
    refine ⟨Code.param ρ 8, hα, Code.param ρ 0, Code.param ρ 1,
      Code.decode ρ (Code.block (boundF p) 1), Code.decode ρ (Code.block (boundF p) 4),
      Code.block_small ρ _ 1, Code.block_small ρ _ 4, hreg, ?_⟩
    exact (Code.zeros_ok (totalF_ok ρ (Code.start ρ _ hreg.2.1)
      (Code.start ρ _ hreg.2.2.1) p)).mp hzeros
  · rintro ⟨α, hα, a, b, r, s, hr, hs, hreg, hz⟩
    obtain ⟨u, v, w, t, z, ht⟩ := (Code.test_iff a b r s).mp hreg
    let f : ℕ → Ground
      | 0 => a
      | 1 => b
      | 2 => u
      | 3 => v
      | 4 => w
      | 5 => t
      | 6 => z
      | 7 => (Code.testVal r s a b u v w t z)⁻¹
      | _ => α
    obtain ⟨ρ, hf, hr', hs'⟩ := Code.assign (boundF p) r s hr hs f
    refine ⟨ρ, ?_⟩
    rw [sysEll, List.forall_mem_cons, List.forall_mem_cons, val_evalPolL, Code.condition_ok]
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]
      exact hα
    · rw [hr', hs', hf]
      exact mul_inv_cancel₀ ht
    · have h1 := Code.start ρ (Code.block (boundF p) 1) (by rw [hr']; exact hreg.2.1)
      have h2 := Code.start ρ (Code.block (boundF p) 4) (by rw [hs']; exact hreg.2.2.1)
      apply (Code.zeros_ok (totalF_ok ρ h1 h2 p)).mpr
      rw [hr', hs']
      unfold Code.model
      rw [hf]
      exact hz

lemma sysRat_iff (l : A) (p : P) :
    (∃ ρ : Code.Env, ∀ c ∈ sysRat (l, p), Code.val ρ c = 0) ↔
      ∃ α : Ground, Polynomial.aeval α (FieldPowerCanonicalAux.pol l) = 0 ∧ narrowF α p := by
  constructor
  · rintro ⟨ρ, h⟩
    rw [sysRat, List.forall_mem_append, List.forall_mem_append, Code.equations_ok,
      Code.equations_ok] at h
    obtain ⟨⟨hq1, hq2⟩, hell⟩ := h
    rw [sysEll, List.forall_mem_cons, List.forall_mem_cons, val_evalPolL, Code.condition_ok] at hell
    obtain ⟨hα, hcond, hzeros⟩ := hell
    have hreg := (Code.test_iff (Code.param ρ 0) (Code.param ρ 1)
      (Code.decode ρ (Code.block (boundF p) 1)) (Code.decode ρ (Code.block (boundF p) 4))).mpr
      ⟨_, _, _, _, _, left_ne_zero_of_mul_eq_one hcond⟩
    refine ⟨Code.param ρ 8, hα, Code.param ρ 0, Code.param ρ 1,
      Code.decode ρ (Code.block (boundF p) 1), Code.decode ρ (Code.block (boundF p) 4),
      Code.block_small ρ _ 1, Code.block_small ρ _ 4, hq1, hq2, hreg, ?_⟩
    exact (Code.zeros_ok (totalF_ok ρ (Code.start ρ _ hreg.2.1)
      (Code.start ρ _ hreg.2.2.1) p)).mp hzeros
  · rintro ⟨α, hα, a, b, r, s, hr, hs, hq1, hq2, hreg, hz⟩
    obtain ⟨u, v, w, t, z, ht⟩ := (Code.test_iff a b r s).mp hreg
    let f : ℕ → Ground
      | 0 => a
      | 1 => b
      | 2 => u
      | 3 => v
      | 4 => w
      | 5 => t
      | 6 => z
      | 7 => (Code.testVal r s a b u v w t z)⁻¹
      | _ => α
    obtain ⟨ρ, hf, hr', hs'⟩ := Code.assign (boundF p) r s hr hs f
    refine ⟨ρ, ?_⟩
    rw [sysRat, List.forall_mem_append, List.forall_mem_append, Code.equations_ok,
      Code.equations_ok]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (Code.decode ρ (Code.block (boundF p) 1)).q = 0
      rw [hr', hq1]
    · change (Code.decode ρ (Code.block (boundF p) 4)).q = 0
      rw [hs', hq2]
    · rw [sysEll, List.forall_mem_cons, List.forall_mem_cons, val_evalPolL, Code.condition_ok]
      refine ⟨by rw [hf]; exact hα, by rw [hr', hs', hf]; exact mul_inv_cancel₀ ht, ?_⟩
      have h1 := Code.start ρ (Code.block (boundF p) 1) (by rw [hr']; exact hreg.2.1)
      have h2 := Code.start ρ (Code.block (boundF p) 4) (by rw [hs']; exact hreg.2.2.1)
      apply (Code.zeros_ok (totalF_ok ρ h1 h2 p)).mpr
      rw [hr', hs']
      unfold Code.model
      rw [hf]
      exact hz

def ParG (F : Type*) [Field F] (f : MvPolynomial (Fin 2) F) : Prop :=
  ∃ x y : RatFunc F, MvPolynomial.aeval ![x, y] f = 0 ∧ ¬ (IsAlgebraic F x ∧ IsAlgebraic F y)

def HiG (F : Type*) [Field F] (f : MvPolynomial (Fin 2) F) : Prop :=
  ∀ E : WeierstrassCurve F, ∀ [E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x, y] f = 0 → IsAlgebraic F x ∧ IsAlgebraic F y

lemma boundedF_iff_not_hiG (α : Ground) (p : P) (hirr : Irreducible (polyAt α p)) :
    boundedF α p ↔ ¬ HiG Ground (polyAt α p) := by
  constructor
  · rintro ⟨a, b, r, s, _, _, ⟨hΔ, hrd, hsd, hv⟩, hz⟩ hhi
    let E := curve a b
    have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    have halg := hhi E (r.value E) (s.value E) hz
    rw [r.varying_iff E hrd, s.varying_iff E hsd] at hv
    exact hv.elim (fun h => h halg.1) (fun h => h halg.2)
  · intro hnhi
    have hex : ∃ (E : WeierstrassCurve Ground) (_ : E.IsElliptic)
        (x y : E.toAffine.FunctionField),
        MvPolynomial.aeval ![x, y] (polyAt α p) = 0 ∧
          ¬ (IsAlgebraic Ground x ∧ IsAlgebraic Ground y) := by
      by_contra hno
      apply hnhi
      intro E hE x y hxy
      by_contra hnt
      exact hno ⟨E, hE, x, y, hxy, hnt⟩
    obtain ⟨E, _, x, y, hxy, hnt⟩ := hex
    let f₀ := polyAt α p
    let I : Ideal (PlaneRing Ground) := Ideal.span {f₀}
    have hI : I.IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
    have hIne : I ≠ ⊥ := fun h => hirr.ne_zero (Ideal.span_singleton_eq_bot.mp h)
    let M := FractionRing (PlaneRing Ground ⧸ I)
    have hno : ¬ obstructionCert Ground M := by
      intro hc
      have hle : I ≤ RingHom.ker (MvPolynomial.aeval (R := Ground) ![x, y]) := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact hxy
      obtain ⟨e⟩ := plane_embedding I hIne x y hle hnt
      obtain ⟨t, z, w, ht, h1, h2, hi⟩ := hc
      exact exclude ht h1 h2 hi E e
    let g_quot : PlaneRing Ground →ₐ[Ground] M :=
      (IsScalarTower.toAlgHom Ground (PlaneRing Ground ⧸ I) M).comp (Ideal.Quotient.mkₐ Ground I)
    let v : Fin 2 → M := fun i => g_quot (MvPolynomial.X i)
    have hv_eq : MvPolynomial.aeval v = g_quot := by ext i; simp [v]
    have hker : RingHom.ker (MvPolynomial.aeval (R := Ground) v) = Ideal.span {f₀} := by
      rw [hv_eq]
      ext q
      rw [RingHom.mem_ker]
      change algebraMap (PlaneRing Ground ⧸ I) M (Ideal.Quotient.mk I q) = 0 ↔ q ∈ I
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    have hgen : ∀ L : IntermediateField Ground M, (∀ i, v i ∈ L) → L = ⊤ := by
      intro L hl
      have ha (q : PlaneRing Ground ⧸ I) : algebraMap (PlaneRing Ground ⧸ I) M q ∈ L := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change g_quot r ∈ L
        induction r using MvPolynomial.induction_on with
        | C c => rw [← hv_eq, MvPolynomial.aeval_C]; exact L.algebraMap_mem c
        | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
        | mul_X a i ha => rw [map_mul]; exact L.mul_mem ha (hl i)
      apply top_unique
      intro z _
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (PlaneRing Ground ⧸ I) z
      exact L.div_mem (ha a) (ha b)
    obtain ⟨i, hi⟩ := variable_transcendental f₀ hirr v hker
    have he : MvPolynomial.aeval v f₀ = 0 := by
      change f₀ ∈ RingHom.ker (MvPolynomial.aeval (R := Ground) v)
      rw [hker]
      exact Ideal.subset_span rfl
    have hdep : ¬ AlgebraicIndependent Ground v := fun h => hirr.ne_zero
      ((algebraicIndependent_iff_injective_aeval.mp h) (he.trans (map_zero _).symm))
    have hf := finite_of_generators v hdep hgen
    have := hf i hi
    have hd := dim_of_finite hi
    obtain ⟨Ppole⟩ := pole_exists hd hi
    obtain ⟨a, b, hell, g, u, hu⟩ := Ppole.low_cover hd hno
    have hgen2 (L : IntermediateField Ground M) (h0 : v 0 ∈ L) (h1 : v 1 ∈ L) : L = ⊤ := by
      apply hgen
      intro j
      fin_cases j <;> assumption
    have hbi : biF α p ≠ 0 := by
      intro h
      exact hirr.ne_zero (by rw [← biF_image α p, h, map_zero])
    have hbe : aevalAeval (v 0) (v 1) (biF α p) = 0 := by
      rw [biF_at]
      have hv2 : ![v 0, v 1] = v := by funext j; fin_cases j <;> rfl
      rw [hv2]
      exact he
    obtain ⟨r, hr, hrn, hrz⟩ := bound_coord a b g u hu (v 0) (v 1) hgen2 (hf 0)
      (biF α p) hbi hbe (weightF p) (biF_deg α p).1
    obtain ⟨s, hs, hsn, hsz⟩ := bound_coord a b g u hu (v 1) (v 0)
      (fun L h k => hgen2 L k h) (hf 1) (Bivariate.swap (biF α p))
      (mt (map_eq_zero_iff _ Bivariate.swap.injective).mp hbi)
      ((Bivariate.aevalAeval_swap _ _ _).trans hbe) (weightF p) (biF_deg α p).2
    let Ec := curve a b
    refine ⟨a, b, r, s, hr, hs, ⟨Ec.isUnit_Δ.ne_zero, hrn, hsn, ?_⟩, ?_⟩
    · rw [r.varying_iff Ec hrn, s.varying_iff Ec hsn, hrz, hsz]
      have ht : Transcendental Ground (g (v i)) :=
        fun ha => hi ((isAlgebraic_algHom_iff g g.injective).mp ha)
      fin_cases i
      · exact Or.inl ht
      · exact Or.inr ht
    · rw [hrz, hsz, ← biF_at, rel_move g, hbe, map_zero]

lemma narrowF_iff_parG (α : Ground) (p : P) (hirr : Irreducible (polyAt α p)) :
    narrowF α p ↔ ParG Ground (polyAt α p) := by
  constructor
  · rintro ⟨a, b, r, s, _, _, hr, hs, ⟨_, hrd, hsd, hv⟩, hz⟩
    rw [RatPlaneA.nonconst r hr hrd, RatPlaneA.nonconst s hs hsd] at hv
    refine ⟨RatPlaneA.func r, RatPlaneA.func s, ?_, fun h => hv.elim (· h.1) (· h.2)⟩
    rw [← biF_at]
    refine (RatPlaneA.embed (curve a b)).injective
      (show RatPlaneA.embed (curve a b) (aevalAeval (RatPlaneA.func r) (RatPlaneA.func s) (biF α p)) =
        RatPlaneA.embed (curve a b) 0 from ?_)
    rw [map_zero, ← rel_move, ← RatPlaneA.val_eq _ r hr, ← RatPlaneA.val_eq _ s hs, biF_at]
    exact hz
  · rintro ⟨x0, y0, hz0, hv0⟩
    let Esub := IntermediateField.adjoin Ground ({x0, y0} : Set (RatFunc Ground))
    have hx0 : x0 ∈ Esub := IntermediateField.subset_adjoin Ground _ (by simp)
    have hy0 : y0 ∈ Esub := IntermediateField.subset_adjoin Ground _ (by simp)
    have hne : Esub ≠ ⊥ := by
      intro he
      rw [he] at hx0 hy0
      obtain ⟨c1, hc1⟩ := IntermediateField.mem_bot.mp hx0
      obtain ⟨c2, hc2⟩ := IntermediateField.mem_bot.mp hy0
      exact hv0 ⟨hc1 ▸ isAlgebraic_algebraMap c1, hc2 ▸ isAlgebraic_algebraMap c2⟩
    let e := RatFunc.Luroth.algEquiv hne
    let g : RatFunc Ground →ₐ[Ground] RatFunc Ground := Esub.val.comp e.toAlgHom
    let x := e.symm ⟨x0, hx0⟩
    let y := e.symm ⟨y0, hy0⟩
    have hxg : g x = x0 := by
      change (e (e.symm ⟨x0, hx0⟩)).val = x0
      rw [e.apply_symm_apply]
    have hyg : g y = y0 := by
      change (e (e.symm ⟨y0, hy0⟩)).val = y0
      rw [e.apply_symm_apply]
    have hze : aevalAeval x y (biF α p) = 0 := by
      refine g.injective (show g (aevalAeval x y (biF α p)) = g 0 from ?_)
      rw [← rel_move, hxg, hyg, biF_at, map_zero]
      exact hz0
    have hve : ¬ (IsAlgebraic Ground x ∧ IsAlgebraic Ground y) := by
      intro ⟨u, v⟩
      apply hv0
      rw [← hxg, ← hyg, isAlgebraic_algHom_iff g g.injective, isAlgebraic_algHom_iff g g.injective]
      exact ⟨u, v⟩
    have hge : ∀ L : IntermediateField Ground (RatFunc Ground), x ∈ L → y ∈ L → L = ⊤ := by
      intro L h1 h2
      have le : Esub ≤ IntermediateField.map g L := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ (rfl | rfl)
        · exact L.mem_map.mpr ⟨x, h1, hxg⟩
        · exact L.mem_map.mpr ⟨y, h2, hyg⟩
      apply top_unique
      intro z _
      have hgz : g z ∈ Esub := (e z).property
      obtain ⟨w, hw, hew⟩ := L.mem_map.mp (le hgz)
      exact g.injective hew ▸ hw
    have hbi : biF α p ≠ 0 := by
      intro h
      exact hirr.ne_zero (by rw [← biF_image α p, h, map_zero])
    have hxdeg := (RatPlaneA.coord x y hge _ hbi hze).trans (biF_deg α p).1
    have hydeg := (RatPlaneA.coord y x (fun L h1 h2 => hge L h2 h1) _
      (mt (map_eq_zero_iff _ Bivariate.swap.injective).mp hbi)
      ((Bivariate.aevalAeval_swap _ _ _).trans hze)).trans (biF_deg α p).2
    have hszx : small (boundF p) (RatPlaneA.frac x) := by
      simp only [small, RatPlaneA.frac, boundF, Polynomial.natDegree_zero]
      omega
    have hszy : small (boundF p) (RatPlaneA.frac y) := by
      simp only [small, RatPlaneA.frac, boundF, Polynomial.natDegree_zero]
      omega
    refine ⟨1, 1, RatPlaneA.frac x, RatPlaneA.frac y, hszx, hszy, rfl, rfl,
      ⟨?_, RatFunc.denom_ne_zero x, RatFunc.denom_ne_zero y, ?_⟩, ?_⟩
    · rw [Code.delta_short]
      norm_num
    · rw [RatPlaneA.nonconst _ rfl (RatFunc.denom_ne_zero x),
        RatPlaneA.nonconst _ rfl (RatFunc.denom_ne_zero y),
        RatPlaneA.func_frac, RatPlaneA.func_frac]
      exact not_and_or.mp hve
    · rw [← biF_at, RatPlaneA.val_eq _ _ rfl, RatPlaneA.val_eq _ _ rfl,
        RatPlaneA.func_frac, RatPlaneA.func_frac, rel_move, hze, map_zero]

end
end Semantics

section Transport

noncomputable section

lemma ringEquiv_aeval_poly {F₁ F₂ M₁ M₂ : Type*} [Field F₁] [Field F₂] [Field M₁] [Field M₂]
    [Algebra F₁ M₁] [Algebra F₂ M₂] (e : F₁ ≃+* F₂) (g : M₁ ≃+* M₂)
    (hcomm : ∀ c : F₁, g (algebraMap F₁ M₁ c) = algebraMap F₂ M₂ (e c))
    (q : Polynomial F₁) (x : M₁) :
    g (Polynomial.aeval x q) = Polynomial.aeval (g x) (q.map e.toRingHom) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow, hcomm]
    rfl

lemma ringEquiv_isAlgebraic {F₁ F₂ M₁ M₂ : Type*} [Field F₁] [Field F₂] [Field M₁] [Field M₂]
    [Algebra F₁ M₁] [Algebra F₂ M₂] (e : F₁ ≃+* F₂) (g : M₁ ≃+* M₂)
    (hcomm : ∀ c : F₁, g (algebraMap F₁ M₁ c) = algebraMap F₂ M₂ (e c))
    {x : M₁} (hx : IsAlgebraic F₁ x) : IsAlgebraic F₂ (g x) := by
  obtain ⟨q, hq, hqx⟩ := hx
  refine ⟨q.map e.toRingHom, ?_, ?_⟩
  · intro h0
    apply hq
    exact (Polynomial.map_eq_zero_iff e.injective).mp h0
  · rw [← ringEquiv_aeval_poly e g hcomm q x, hqx, map_zero]

lemma ringEquiv_aeval_mv {F₁ F₂ M₁ M₂ : Type*} [Field F₁] [Field F₂] [Field M₁] [Field M₂]
    [Algebra F₁ M₁] [Algebra F₂ M₂] (e : F₁ ≃+* F₂) (g : M₁ ≃+* M₂)
    (hcomm : ∀ c : F₁, g (algebraMap F₁ M₁ c) = algebraMap F₂ M₂ (e c))
    (f : MvPolynomial (Fin 2) F₁) (x y : M₁) :
    g (MvPolynomial.aeval ![x, y] f) =
      MvPolynomial.aeval ![g x, g y] (MvPolynomial.map e.toRingHom f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.map_C, hcomm]
  | add a b ha hb =>
    simp [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ha]
    fin_cases i <;> simp

def ratFuncRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) :
    RatFunc F₁ ≃+* RatFunc F₂ :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)

lemma ratFuncRingEquiv_comm {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (c : F₁) :
    ratFuncRingEquiv e (algebraMap F₁ (RatFunc F₁) c) = algebraMap F₂ (RatFunc F₂) (e c) := by
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C]
  change IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
    (algebraMap F₁[X] (RatFunc F₁) (Polynomial.C c)) =
    algebraMap F₂[X] (RatFunc F₂) (Polynomial.C (e c))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

lemma transport_parG_fwd {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (f : MvPolynomial (Fin 2) F₁) (h : ParG F₁ f) : ParG F₂ (MvPolynomial.map e.toRingHom f) := by
  obtain ⟨x, y, hxy, hnt⟩ := h
  let g := ratFuncRingEquiv e
  refine ⟨g x, g y, ?_, ?_⟩
  · rw [← ringEquiv_aeval_mv e g (ratFuncRingEquiv_comm e) f x y, hxy, map_zero]
  · intro ⟨hx, hy⟩
    have hcomm_symm : ∀ c : F₂, g.symm (algebraMap F₂ (RatFunc F₂) c) =
        algebraMap F₁ (RatFunc F₁) (e.symm c) := by
      intro c
      apply g.injective
      rw [g.apply_symm_apply, ratFuncRingEquiv_comm, e.apply_symm_apply]
    have hx1 := ringEquiv_isAlgebraic e.symm g.symm hcomm_symm hx
    have hy1 := ringEquiv_isAlgebraic e.symm g.symm hcomm_symm hy
    rw [g.symm_apply_apply] at hx1 hy1
    exact hnt ⟨hx1, hy1⟩

lemma transport_parG {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (f : MvPolynomial (Fin 2) F₁) : ParG F₁ f ↔ ParG F₂ (MvPolynomial.map e.toRingHom f) := by
  constructor
  · exact transport_parG_fwd e f
  · intro h
    have hback := transport_parG_fwd e.symm (MvPolynomial.map e.toRingHom f) h
    rwa [MvPolynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, MvPolynomial.map_id] at hback

def coordRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (E : WeierstrassCurve F₁) :
    E.toAffine.CoordinateRing ≃+* (E.map e.toRingHom).toAffine.CoordinateRing :=
  RingEquiv.ofBijective (WeierstrassCurve.Affine.CoordinateRing.map E.toAffine e.toRingHom) ⟨
    WeierstrassCurve.Affine.CoordinateRing.map_injective e.injective,
    by
      intro z
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      refine ⟨AdjoinRoot.mk E.toAffine.polynomial (q.map (Polynomial.mapRingHom e.symm.toRingHom)), ?_⟩
      change WeierstrassCurve.Affine.CoordinateRing.map E.toAffine e.toRingHom
        (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine _) = _
      rw [WeierstrassCurve.Affine.CoordinateRing.map_mk, Polynomial.map_map]
      have hcomp : (Polynomial.mapRingHom e.toRingHom).comp (Polynomial.mapRingHom e.symm.toRingHom) =
          RingHom.id _ := by
        ext <;> simp
      rw [hcomp, Polynomial.map_id]⟩

def funcFieldRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (E : WeierstrassCurve F₁) :
    E.toAffine.FunctionField ≃+* (E.map e.toRingHom).toAffine.FunctionField :=
  IsFractionRing.ringEquivOfRingEquiv (coordRingEquiv e E)

lemma funcFieldRingEquiv_comm {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (E : WeierstrassCurve F₁) (c : F₁) :
    funcFieldRingEquiv e E (algebraMap F₁ E.toAffine.FunctionField c) =
      algebraMap F₂ (E.map e.toRingHom).toAffine.FunctionField (e c) := by
  rw [IsScalarTower.algebraMap_apply F₁ E.toAffine.CoordinateRing E.toAffine.FunctionField,
    IsScalarTower.algebraMap_apply F₂ (E.map e.toRingHom).toAffine.CoordinateRing
      (E.map e.toRingHom).toAffine.FunctionField]
  unfold funcFieldRingEquiv
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  rw [IsScalarTower.algebraMap_apply F₁ F₁[X] E.toAffine.CoordinateRing,
    IsScalarTower.algebraMap_apply F₂ F₂[X] (E.map e.toRingHom).toAffine.CoordinateRing]
  change WeierstrassCurve.Affine.CoordinateRing.map E.toAffine e.toRingHom
    (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine (Polynomial.C (Polynomial.C c))) = _
  rw [WeierstrassCurve.Affine.CoordinateRing.map_mk]
  simp
  rfl

lemma transport_hiG_fwd {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (f : MvPolynomial (Fin 2) F₁) (h : HiG F₁ f) : HiG F₂ (MvPolynomial.map e.toRingHom f) := by
  intro E' hE' x' y' hxy'
  let E := E'.map e.symm.toRingHom
  have : E.IsElliptic := ⟨by
    change IsUnit (E'.map e.symm.toRingHom).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E'.isUnit_Δ.map e.symm.toRingHom⟩
  let g := funcFieldRingEquiv e.symm E'
  have hxy : MvPolynomial.aeval ![g x', g y'] f = 0 := by
    have h1 := ringEquiv_aeval_mv e.symm g (funcFieldRingEquiv_comm e.symm E')
      (MvPolynomial.map e.toRingHom f) x' y'
    rw [hxy', map_zero, MvPolynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom,
      MvPolynomial.map_id] at h1
    exact h1.symm
  have halg := h E (g x') (g y') hxy
  have hcomm_symm : ∀ c : F₁, g.symm (algebraMap F₁ E.toAffine.FunctionField c) =
      algebraMap F₂ E'.toAffine.FunctionField (e c) := by
    intro c
    apply g.injective
    rw [g.apply_symm_apply, funcFieldRingEquiv_comm, e.symm_apply_apply]
  have hx := ringEquiv_isAlgebraic e g.symm hcomm_symm halg.1
  have hy := ringEquiv_isAlgebraic e g.symm hcomm_symm halg.2
  rw [g.symm_apply_apply] at hx hy
  exact ⟨hx, hy⟩

lemma transport_hiG {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (f : MvPolynomial (Fin 2) F₁) : HiG F₁ f ↔ HiG F₂ (MvPolynomial.map e.toRingHom f) := by
  constructor
  · exact transport_hiG_fwd e f
  · intro h
    have hback := transport_hiG_fwd e.symm (MvPolynomial.map e.toRingHom f) h
    rwa [MvPolynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, MvPolynomial.map_id] at hback

lemma exists_aut_of_minpoly {α₀ α : Ground} {q : Polynomial ℚ}
    (hq_irr : Irreducible q) (hq_mon : q.Monic)
    (h0 : Polynomial.aeval α₀ q = 0) (h1 : Polynomial.aeval α q = 0) :
    ∃ σ : Ground ≃ₐ[ℚ] Ground, σ α₀ = α := by
  have hmin0 : minpoly ℚ α₀ = q := (minpoly.eq_of_irreducible_of_monic hq_irr h0 hq_mon).symm
  exact minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic α₀) (hmin0 ▸ h1)

lemma map_polyAt_eq (σ : Ground ≃ₐ[ℚ] Ground) (α : Ground) (p : P) :
    MvPolynomial.map σ.toRingHom (polyAt α p) = polyAt (σ α) p := by
  induction p with
  | nil => simp [polyAt]
  | cons t p ih =>
    simp only [polyAt, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      MvPolynomial.map_C, MvPolynomial.map_X] at ih ⊢
    rw [ih, Polynomial.aeval_algHom_apply]
    rfl

end
end Transport

end FieldGenusTestsAux

theorem Conjectures.CenterManuscripts.FieldGenusTests : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∃ g : A × P →. (Bool × Bool), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ∃ v ∈ g (l,p), (v.1 = true ↔ Hi a p) ∧ (v.2 = true ↔ Par a p)) := by
  classical
  dsimp only
  obtain ⟨fsys, hfsys, hspec⟩ := Conjectures.CenterManuscripts.SystemAlgebraicDecision
  let gtot : FieldGenusTestsAux.A × FieldGenusTestsAux.P → Bool × Bool :=
    fun inp => (!(fsys (FieldGenusTestsAux.sysEll inp)), fsys (FieldGenusTestsAux.sysRat inp))
  have hgtot : Computable gtot :=
    (Primrec.not.to_comp.comp (hfsys.comp FieldGenusTestsAux.sysEllC)).pair
      (hfsys.comp FieldGenusTestsAux.sysRatC)
  refine ⟨fun inp => Part.some (gtot inp), hgtot.partrec, ?_⟩
  intro K _ _ a l hvalid p habs _
  refine ⟨gtot (l, p), Part.mem_some _, ?_⟩
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ K L
  let φ : L ≃ₐ[ℚ] Conjectures.CenterManuscripts.PlaneHighAux.Ground :=
    IsAlgClosure.equiv ℚ L Conjectures.CenterManuscripts.PlaneHighAux.Ground
  let α₀ := φ (algebraMap K L a)
  have hmin_pol : minpoly ℚ a = FieldPowerCanonicalAux.pol l := hvalid.1
  have hq_irr : Irreducible (FieldPowerCanonicalAux.pol l) := by
    rw [← hmin_pol]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  have hq_mon : (FieldPowerCanonicalAux.pol l).Monic := by
    rw [← hmin_pol]
    exact minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have hα₀_root : Polynomial.aeval α₀ (FieldPowerCanonicalAux.pol l) = 0 := by
    have h1 : Polynomial.aeval a (FieldPowerCanonicalAux.pol l) = 0 := by
      rw [← hmin_pol]
      exact minpoly.aeval ℚ a
    have h2 : Polynomial.aeval (algebraMap K L a) (FieldPowerCanonicalAux.pol l) = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, h1, map_zero]
    change Polynomial.aeval (φ (algebraMap K L a)) (FieldPowerCanonicalAux.pol l) = 0
    rw [Polynomial.aeval_algHom_apply, h2, map_zero]
  have hmap_f_all : ∀ p' : FieldGenusTestsAux.P, MvPolynomial.map φ.toRingHom
      (MvPolynomial.map (algebraMap K L)
        ((p'.map (fun t => MvPolynomial.C (Polynomial.aeval a (FieldPowerCanonicalAux.pol t.1)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum)) =
      FieldGenusTestsAux.polyAt α₀ p' := by
    intro p'
    induction p' with
    | nil => simp [FieldGenusTestsAux.polyAt]
    | cons t q ih =>
      simp only [FieldGenusTestsAux.polyAt, List.map_cons, List.sum_cons, map_add, map_mul,
        map_pow, MvPolynomial.map_C, MvPolynomial.map_X] at ih ⊢
      rw [ih]
      congr 1
      congr 1
      congr 1
      congr 1
      rw [← Polynomial.aeval_algebraMap_apply L a]
      exact (Polynomial.aeval_algHom_apply φ (algebraMap K L a) _).symm
  have hmap_f := hmap_f_all p
  have hirr₀ : Irreducible (FieldGenusTestsAux.polyAt α₀ p) := by
    rw [← hmap_f]
    exact habs.map (MvPolynomial.mapEquiv (Fin 2) φ.toRingEquiv)
  have hHi_eq : (∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y]
        (MvPolynomial.map (algebraMap K L)
          ((p.map (fun t => MvPolynomial.C (Polynomial.aeval a (FieldPowerCanonicalAux.pol t.1)) *
            MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum)) = 0 →
      IsAlgebraic L x ∧ IsAlgebraic L y) ↔
      FieldGenusTestsAux.HiG Conjectures.CenterManuscripts.PlaneHighAux.Ground
        (FieldGenusTestsAux.polyAt α₀ p) := by
    rw [← hmap_f]
    exact FieldGenusTestsAux.transport_hiG φ.toRingEquiv _
  have hPar_eq : (∃ x y : RatFunc L,
      MvPolynomial.aeval ![x, y]
        (MvPolynomial.map (algebraMap K L)
          ((p.map (fun t => MvPolynomial.C (Polynomial.aeval a (FieldPowerCanonicalAux.pol t.1)) *
            MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum)) = 0 ∧
      ¬ (IsAlgebraic L x ∧ IsAlgebraic L y)) ↔
      FieldGenusTestsAux.ParG Conjectures.CenterManuscripts.PlaneHighAux.Ground
        (FieldGenusTestsAux.polyAt α₀ p) := by
    rw [← hmap_f]
    exact FieldGenusTestsAux.transport_parG φ.toRingEquiv _
  have hsysE : (fsys (FieldGenusTestsAux.sysEll (l, p)) = true) ↔
      ∃ ρ : Conjectures.CenterManuscripts.PlaneHighAux.Code.Env,
        ∀ c ∈ FieldGenusTestsAux.sysEll (l, p),
          Conjectures.CenterManuscripts.PlaneHighAux.Code.val ρ c = 0 :=
    hspec (FieldGenusTestsAux.sysEll (l, p))
  have hsysR : (fsys (FieldGenusTestsAux.sysRat (l, p)) = true) ↔
      ∃ ρ : Conjectures.CenterManuscripts.PlaneHighAux.Code.Env,
        ∀ c ∈ FieldGenusTestsAux.sysRat (l, p),
          Conjectures.CenterManuscripts.PlaneHighAux.Code.val ρ c = 0 :=
    hspec (FieldGenusTestsAux.sysRat (l, p))
  constructor
  · change (!(fsys (FieldGenusTestsAux.sysEll (l, p))) = true) ↔ _
    refine (show (!(fsys (FieldGenusTestsAux.sysEll (l, p))) = true) ↔
        ¬ (∃ α : Conjectures.CenterManuscripts.PlaneHighAux.Ground,
          Polynomial.aeval α (FieldPowerCanonicalAux.pol l) = 0 ∧
            FieldGenusTestsAux.boundedF α p) by
      rw [← FieldGenusTestsAux.sysEll_iff, ← hsysE]
      cases fsys (FieldGenusTestsAux.sysEll (l, p)) <;> simp).trans ?_
    refine Iff.trans ?_ hHi_eq.symm
    constructor
    · intro hno
      by_contra hnhi
      exact hno ⟨α₀, hα₀_root,
        (FieldGenusTestsAux.boundedF_iff_not_hiG α₀ p hirr₀).mpr hnhi⟩
    · rintro hhi ⟨α, hα_root, hbd⟩
      obtain ⟨σ, hσα⟩ := FieldGenusTestsAux.exists_aut_of_minpoly hq_irr hq_mon hα₀_root hα_root
      have hmapσ : MvPolynomial.map σ.toRingHom (FieldGenusTestsAux.polyAt α₀ p) =
          FieldGenusTestsAux.polyAt α p := by
        rw [FieldGenusTestsAux.map_polyAt_eq, hσα]
      have hirrα : Irreducible (FieldGenusTestsAux.polyAt α p) := by
        rw [← hmapσ]
        exact hirr₀.map (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv)
      have hnhiα := (FieldGenusTestsAux.boundedF_iff_not_hiG α p hirrα).mp hbd
      have hhiα : FieldGenusTestsAux.HiG Conjectures.CenterManuscripts.PlaneHighAux.Ground
          (FieldGenusTestsAux.polyAt α p) := by
        rw [← hmapσ]
        exact (FieldGenusTestsAux.transport_hiG σ.toRingEquiv _).mp hhi
      exact hnhiα hhiα
  · change (fsys (FieldGenusTestsAux.sysRat (l, p)) = true) ↔ _
    refine (show (fsys (FieldGenusTestsAux.sysRat (l, p)) = true) ↔
        ∃ α : Conjectures.CenterManuscripts.PlaneHighAux.Ground,
          Polynomial.aeval α (FieldPowerCanonicalAux.pol l) = 0 ∧
            FieldGenusTestsAux.narrowF α p by
      rw [hsysR, FieldGenusTestsAux.sysRat_iff]).trans ?_
    refine Iff.trans ?_ hPar_eq.symm
    constructor
    · rintro ⟨α, hα_root, hnar⟩
      obtain ⟨σ, hσα⟩ := FieldGenusTestsAux.exists_aut_of_minpoly hq_irr hq_mon hα₀_root hα_root
      have hmapσ : MvPolynomial.map σ.toRingHom (FieldGenusTestsAux.polyAt α₀ p) =
          FieldGenusTestsAux.polyAt α p := by
        rw [FieldGenusTestsAux.map_polyAt_eq, hσα]
      have hirrα : Irreducible (FieldGenusTestsAux.polyAt α p) := by
        rw [← hmapσ]
        exact hirr₀.map (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv)
      have hparα := (FieldGenusTestsAux.narrowF_iff_parG α p hirrα).mp hnar
      rw [← hmapσ] at hparα
      exact (FieldGenusTestsAux.transport_parG σ.toRingEquiv _).mpr hparα
    · intro hpar
      exact ⟨α₀, hα₀_root, (FieldGenusTestsAux.narrowF_iff_parG α₀ p hirr₀).mpr hpar⟩
