import Mathlib
import Conjectures.CenterManuscripts.FieldCurveAtlas.Engine
import Conjectures.CenterManuscripts.FieldCurveAtlas.Soundness
import Conjectures.CenterManuscripts.FieldCurveAtlas.Completeness
/- We adapt the chart calculation and certificate interface from jaan1025,
FieldCurveAtlas (goldbach-proofs 03b00f2ddd), preserving its inverse
coordinate polynomials. Inverse coefficients may be unreduced, so we
convert all their fractions by their values. -/

namespace FAR
open FieldCurveAtlasAux

lemma fracValC : Computable fracVal := by
  let d : ℕ → Frac := fun n => (Encodable.decode (α := Frac) n).getD fracZero
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const fracZero)
  let test : Frac → ℕ → Bool := fun x n =>
    decide (fracIsRed (d n) = true ∧ fracIsZero (fracAdd (d n) (fracNeg x)) = true)
  have ht : Primrec₂ test := by
    have hp : Primrec (fun t : Frac × ℕ => d t.2) := hd.comp Primrec.snd
    exact primrec_decide (PrimrecPred.and
      (Primrec.eq.comp (primrec_fracIsRed.comp hp) (Primrec.const true))
      (Primrec.eq.comp (primrec_fracIsZero.comp
        (primrec_fracAdd.comp hp (primrec_fracNeg.comp Primrec.fst))) (Primrec.const true)))
  have spec (x : Frac) (n : ℕ) :
      test x n = true ↔ fracIsRed (d n) = true ∧ fracVal (d n) = fracVal x := by
    simp only [test, decide_eq_true_eq, fracIsZero_iff, fracVal_add, fracVal_neg,
      ← sub_eq_add_neg, sub_eq_zero]
  have hout : Primrec (fun t : Frac × ℕ => backFrac (d t.2)) :=
    primrec_backFrac.comp (hd.comp Primrec.snd)
  have hp : Partrec (fun x : Frac => (Nat.rfind (fun n => test x n)).map (fun n => backFrac (d n))) :=
    (Partrec.rfind ht.to_comp.partrec₂).map hout.to_comp.to₂
  change Partrec (fun x : Frac => Part.some (fracVal x))
  refine hp.of_eq fun x => ?_
  have hex : test x (Encodable.encode (ofRat (fracVal x))) = true := by
    rw [spec]
    simp only [d, Encodable.encodek, Option.getD_some, fracIsRed_ofRat, fracVal_ofRat, and_self]
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => test x n)
    (m := Encodable.encode (ofRat (fracVal x))) hex
  obtain ⟨hr, he⟩ := (spec x n).mp (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  have hm := Part.mem_map (fun n => backFrac (d n)) hn
  rw [backFrac_eq_fracVal hr, he] at hm
  exact Part.eq_some_iff.mpr hm

end FAR

namespace FAR
open FieldCurveAtlasAux

-- Adapted from the atlas search in FieldCurveAtlas.Engine by jaan1025,
-- commit 03b00f2dddc706138573ea52df90258b15faebdd.
def backN (f : NFType) : NType :=
  f.map (fun t => (t.1.map fracVal, t.2))

def pack (cc : ChartCert) : CType × NType × NType :=
  (backC cc.1.1, backN cc.2.1.1.1, backN cc.2.1.1.2)

def output (inp : InpFType) (c : Cert) : List (List AType) × List (CType × NType × NType) :=
  ((buildOutput inp c).1, c.1.2.map pack)

def solve (inp : InpType) : Part (List (List AType) × List (CType × NType × NType)) :=
  (searchCert (convInp inp)).map (fun n => output (convInp inp) (decCert n))

lemma computable_backN (fracValC : Computable fracVal) : Computable backN := by
  have hA : Computable (fun t : AFType => t.map fracVal) :=
    computable_list_map Computable.id (fracValC.comp Computable.snd).to₂
  exact computable_list_map Computable.id
    ((hA.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)).to₂

set_option synthInstance.maxSize 2048 in
lemma computable_pack (fracValC : Computable fracVal) : Computable pack := by
  have h : Computable (fun cc : ChartCert => cc.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  exact (primrec_backC.to_comp.comp (Computable.fst.comp Computable.fst)).pair
    (((computable_backN fracValC).comp (Computable.fst.comp h)).pair
      ((computable_backN fracValC).comp (Computable.snd.comp h)))

set_option synthInstance.maxSize 2048 in
lemma computable_output (fracValC : Computable fracVal) : Computable₂ output := by
  have hpts : Computable (fun x : InpFType × Cert => (buildOutput x.1 x.2).1) :=
    (Primrec.fst.comp primrec_buildOutput).to_comp
  have hcharts : Computable (fun x : InpFType × Cert => x.2.1.2.map pack) :=
    computable_list_map (Computable.snd.comp (Computable.fst.comp Computable.snd))
      ((computable_pack fracValC).comp Computable.snd).to₂
  exact (hpts.pair hcharts).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma partrec_solve (fracValC : Computable fracVal) : Partrec solve := by
  have hout : Computable₂ (fun (inp : InpFType) (n : ℕ) => output inp (decCert n)) :=
    ((computable_output fracValC).comp Computable.fst (primrec_decCert.to_comp.comp Computable.snd)).to₂
  exact ((partrec_searchCert.map hout).comp computable_convInp).of_eq fun _ => rfl

end FAR
namespace FAR
open scoped Classical
open FieldCurveAtlasAux FieldCurveAtlasSound
lemma pol_exact (v : AFType) : polQ (v.map fracVal) = polF v := by
  rw [polQ_eq_range]
  unfold polF
  simp only [List.length_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  simp [List.getD_eq_getElem?_getD, hk]

lemma ok_back {n : ℕ} {f : NFType} (h : okNF n f = true) :
    ∀ t ∈ backN f, ∀ i ∈ t.2, i < n := by
  unfold okNF at h
  intro t ht i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r hr) i hi)

noncomputable def backEval {K : Type} [Field K] [NumberField K] (a : K)
    (n : ℕ) (w : List K) (f : NType) :=
  MvPolynomial.eval (fun j : Fin n => w[j.val]?.getD 0) (polyA a n f)

lemma exact_eval {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)
    (w : List K) (f : NFType) (hf : okNF n f = true) :
    backEval a n w (backN f) =
      MvPolynomial.aeval (fun k => if k = 0 then a else w.getD (k - 1) 0)
        (toMvPoly (spOfNF f)) := by
  rw [aeval_toMvPoly_spOfNF]
  unfold backEval polyA backN
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map,
    valA, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pol_exact]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < n := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hf t ht) i hi)
  simp only [hlt, ↓reduceDIte, MvPolynomial.eval_X, List.getD_eq_getElem?_getD]

set_option maxHeartbeats 1600000 in
lemma extends_chart {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (cc : ChartCert) (hcc : checkChart (convInp (l, n, s)) cc = true) :
    let t := pack cc
    goodA a t.1 ∧ okA n [t.2.1,t.2.2] ∧ ∀ u ∈ UA a t.1,
      let v := phiA a t.1 u
      (backEval a n v t.2.1, backEval a n v t.2.2) = u := by
  have gd := (chart_sound a l hv n s hok cc hcc).1
  have hmin_a : Polynomial.aeval a (polF (convA l)) = 0 := by
    rw [polF_convA, ← hv.1, minpoly.aeval]
  unfold checkChart checkChart1 checkChart2 at hcc
  dsimp only [convInp] at hcc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
  rcases hcc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hred, hgs_len⟩, hok0⟩, hok1⟩, hokv⟩, hfx⟩, hfy⟩, hh0eq⟩, hh1eq⟩,
    ⟨⟨⟨hfcs_len, hfcs_all⟩, hbcs_len⟩, hbcs_all⟩⟩
  set cF := cc.1.1
  set pF := cF.1
  set qF := cF.2.1
  set gsF := cF.2.2
  set h0 := cc.2.1.1.1
  set h1 := cc.2.1.1.2
  have hredP : allRedPF pF = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true] at hred; exact hred.1.1
  have hredQ : allRedPF qF = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true] at hred; exact hred.1.2
  have hredG : ∀ g ∈ gsF, allRedPF g = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true, List.all_eq_true] at hred; exact hred.2
  have hphi_elem : ∀ (u : K × K) (i : ℕ) (hi : i < n),
      (phiA a (backC cF) u).getD i 0 = evPF a u (gsF.getD i []) / evPF a u qF := by
    intro u i hi
    unfold phiA backC
    have hlt : i < gsF.length := by omega
    have hget : gsF.getD i [] = gsF[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    have hmem : gsF[i] ∈ gsF := List.getElem_mem hlt
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      gsF, qF, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    rw [← evPF_eq_evA a u (hredG _ hmem), ← evPF_eq_evA a u hredQ]
  have hleft_inv : ∀ u ∈ UA a (backC cF),
      MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
        (toMvPoly (spOfNF h0)) = u.1 ∧
      MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
        (toMvPoly (spOfNF h1)) = u.2 := by
    intro u hu
    rcases hu with ⟨hup, huq⟩
    have hp0 : evPF a u pF = 0 := by rw [evPF_eq_evA a u hredP]; exact hup
    have hqne : evPF a u qF ≠ 0 := by rw [evPF_eq_evA a u hredQ]; exact huq
    let val : ℕ → K := fun k => match k with | 0 => a | 1 => u.1 | 2 => u.2 | _ => 0
    have haux : ∀ (h : NFType) (H Hl : SPoly) (vidx : ℕ),
        okNF n h = true →
        spEq (spAdd (spSubstNF h gsF qF) (spNeg (spMul (spVar vidx) (spPow (spOfPF qF) (maxTermLen h)))))
          (spAdd (spMul H (spOfPF pF)) (spMul Hl (spOfAF (convA l)))) = true →
        MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
          (toMvPoly (spOfNF h)) = val vidx := by
      intro h H Hl vidx hokh heq
      rw [spEq_iff, toMvPoly_add, toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_mul,
        toMvPoly_mul, toMvPoly_var, toMvPoly_pow] at heq
      have hev := congrArg (MvPolynomial.aeval val) heq
      simp only [map_add, map_neg, map_mul, map_pow, MvPolynomial.aeval_X,
        aeval_toMvPoly_spOfPF, aeval_toMvPoly_spOfAF, val] at hev
      rw [aeval_toMvPoly_spSubstNF h gsF qF val hqne, hp0, hmin_a, mul_zero, mul_zero, add_zero] at hev
      have hfactor : (evPF a u qF) ^ maxTermLen h *
          ((h.map (fun t => Polynomial.aeval a (polF t.1) *
            (t.2.map (fun i => evPF a u (gsF.getD i []) / evPF a u qF)).prod)).sum - val vidx) = 0 := by
        rw [mul_sub, sub_eq_add_neg]
        convert hev using 2
        ring
      have hzero : (h.map (fun t => Polynomial.aeval a (polF t.1) *
          (t.2.map (fun i => evPF a u (gsF.getD i []) / evPF a u qF)).prod)).sum = val vidx :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero _ hqne))
      rw [aeval_toMvPoly_spOfNF, ← hzero]
      congr 1
      apply List.map_congr_left
      intro t ht
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      congr 1
      congr 1
      apply List.map_congr_left
      intro i hi
      unfold okNF at hokh
      rw [List.all_eq_true] at hokh
      have hit := (List.all_eq_true.mp (hokh t ht)) i hi
      exact hphi_elem u i (decide_eq_true_eq.mp hit)
    exact ⟨haux h0 cc.2.1.2.1.1 cc.2.1.2.1.2 1 hok0 hh0eq,
           haux h1 cc.2.1.2.2.1 cc.2.1.2.2.2 2 hok1 hh1eq⟩
  refine ⟨gd, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ok_back hok0
    · rw [List.mem_singleton] at hf
      subst f
      exact ok_back hok1
  · intro u hu
    exact Prod.ext ((exact_eval a n _ h0 hok0).trans (hleft_inv u hu).1)
      ((exact_eval a n _ h1 hok1).trans (hleft_inv u hu).2)


set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2200000 in
lemma solve_spec {K : Type} [Field K] [NumberField K]
    [DecidableEq (List K)] [DecidableEq (CType × NType × NType)] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (hex : ∃ cert : Cert, checkCert (convInp (l, n, s)) cert = true) :
    ∃ z ∈ solve (l, n, s),
      (∀ t ∈ z.2, goodA a t.1 ∧ okA n [t.2.1,t.2.2] ∧ ∀ u ∈ UA a t.1,
        let v := phiA a t.1 u
        (backEval a n v t.2.1, backEval a n v t.2.2) = u) ∧
      XA a n s = (↑(z.1.map (List.map (valA a))).toFinset : Set (List K)) ∪
        ⋃ t ∈ z.2.toFinset, (phiA a t.1) '' (UA a t.1) := by
  rcases hex with ⟨cert, hcert⟩
  let m := Encodable.encode cert
  have hm : checkAt (convInp (l, n, s)) m = true := by
    unfold checkAt
    have hdec : decCert m = cert := by
      show (Encodable.decode (α := Cert) (Encodable.encode cert)).getD defaultCert = cert
      rw [Encodable.encodek]
      rfl
    rw [hdec]
    exact hcert
  obtain ⟨k, hk, _⟩ := Nat.rfind_min' (p := fun k => checkAt (convInp (l, n, s)) k) (m := m) hm
  have hspec : checkCert (convInp (l, n, s)) (decCert k) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
  refine ⟨output (convInp (l, n, s)) (decCert k), ?_, ?_⟩
  · exact Part.mem_map (fun j => output (convInp (l, n, s)) (decCert j)) hk

  · let c := decCert k
    have hold := (soundness_of_checkCert a l hv n s hok c hspec).2
    constructor
    · intro t ht
      obtain ⟨cc,hmcc,rfl⟩ := List.mem_map.mp ht
      apply extends_chart a l hv n s hok cc
      unfold checkCert at hspec
      simp only [Bool.and_eq_true, List.all_eq_true] at hspec
      exact hspec.1.1.1.1.2 cc hmcc
    · refine hold.trans ?_
      congr 1
      apply Set.ext
      intro w
      simp only [output, buildOutput, Set.mem_iUnion, List.mem_toFinset, List.mem_map, List.mem_dedup, c]
      constructor
      · rintro ⟨_,⟨cc,hcc,rfl⟩,hw⟩
        exact ⟨_,⟨cc,hcc,rfl⟩,hw⟩
      · rintro ⟨_,⟨cc,hcc,rfl⟩,hw⟩
        exact ⟨_,⟨cc,hcc,rfl⟩,hw⟩
end FAR

set_option maxHeartbeats 2200000 in


theorem Conjectures.CenterManuscripts.FieldAtlasRetraction : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let back := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (v : List K) (h : N) => MvPolynomial.eval (fun i : Fin n => v[i.val]?.getD 0) (poly a n h); ∃ f : Inp →. (List (List A) × List (C × N × N)), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,n,s), (∀ t ∈ z.2, good a t.1 ∧ ok n [t.2.1,t.2.2] ∧ ∀ u ∈ U a t.1, let v := φ a t.1 u; (back a n v t.2.1,back a n v t.2.2) = u) ∧ X a n s = (↑(z.1.map (List.map (val a))).toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, (φ a t.1) '' (U a t.1)) := by
  classical
  refine ⟨FAR.solve, FAR.partrec_solve FAR.fracValC, ?_⟩
  intro K _ _ a l hv n s hok hdim
  have hdim' : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘
        FieldCurveAtlasSound.polyA a n) '' (↑s.toFinset : Set FieldCurveAtlasAux.NType))) ≤ 1 := by
    have h1 := hdim
    dsimp only at h1
    rw [List.coe_toFinset] at h1 ⊢
    exact h1
  have hex := FieldCurveAtlasComplete.exists_cert_of_dim_le_one a l hv n s hok hdim'
  classical
  exact FAR.solve_spec a l hv n s hok hex
