import Mathlib
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.GenProof

open Polynomial QFE

namespace QuinticSolAlg

/-! ## Computable validity predicate and search-based inverse `g` -/

def intPow (z : ℤ) (e : ℕ) : ℤ :=
  Nat.rec (1 : ℤ) (fun _ acc => acc * z) e

lemma intPow_eq (z : ℤ) (e : ℕ) : intPow z e = z ^ e := by
  induction e with
  | zero => simp [intPow]
  | succ e ih => change intPow z e * z = z ^ (e + 1); rw [ih, pow_succ]

lemma primrec_intPow : Primrec₂ intPow := by
  have hstep : Primrec (fun p : (ℤ × ℕ) × (ℕ × ℤ) => p.2.2 * p.1.1) :=
    primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const (1 : ℤ)) hstep.to₂).of_eq fun p => by
    unfold intPow
    induction p.2 with
    | zero => rfl
    | succ n ih => exact congrArg (· * p.1) ih

def intProd (l : List ℤ) : ℤ :=
  l.foldl (· * ·) 1

lemma intProd_eq (l : List ℤ) : intProd l = l.prod := by
  unfold intProd
  have h : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl (· * ·) acc = acc * xs.prod := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  simpa using h l 1

lemma primrec_intProd : Primrec intProd :=
  (Primrec.list_foldl Primrec.id (Primrec.const (1 : ℤ))
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

def validBool (s : Sys) (n : List ℤ) : Bool :=
  decide (n.length = s.1) &&
  s.2.all fun g =>
    decide ((g.map fun a =>
      a.1 * intProd ((List.range s.1).map fun i =>
        intPow (n[i]?.getD 0) (a.2[i]?.getD 0))).sum = 0)

lemma primrec_validBool : Primrec₂ validBool := by
  have hlen : Primrec (fun p : Sys × List ℤ => decide (p.2.length = p.1.1)) :=
    primrec_decide_eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hterm : Primrec₂ (fun (p : Sys × List ℤ) (a : ℤ × List ℕ) =>
      a.1 * intProd ((List.range p.1.1).map fun i => intPow (p.2[i]?.getD 0) (a.2[i]?.getD 0))) := by
    have hpow : Primrec₂ (fun (q : (Sys × List ℤ) × (ℤ × List ℕ)) (i : ℕ) =>
        intPow (q.1.2[i]?.getD 0) (q.2.2[i]?.getD 0)) :=
      (primrec_intPow.comp
        (primrec_list_getElem?_getD (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd (Primrec.const (0 : ℤ)))
        (primrec_list_getElem?_getD (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd (Primrec.const 0))).to₂
    exact (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_intProd.comp
        (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          hpow))).to₂
  have hpoly : Primrec₂ (fun (p : Sys × List ℤ) (g : List (ℤ × List ℕ)) =>
      decide ((g.map fun a =>
        a.1 * intProd ((List.range p.1.1).map fun i =>
          intPow (p.2[i]?.getD 0) (a.2[i]?.getD 0))).sum = 0)) :=
    (primrec_decide_eq.comp
      (primrec_list_sum_int.comp
        (Primrec.list_map Primrec.snd
          (hterm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))
      (Primrec.const (0 : ℤ))).to₂
  have hall : Primrec (fun p : Sys × List ℤ =>
      p.1.2.all fun g =>
        decide ((g.map fun a =>
          a.1 * intProd ((List.range p.1.1).map fun i =>
            intPow (p.2[i]?.getD 0) (a.2[i]?.getD 0))).sum = 0)) := by
    have hstep : Primrec₂ (fun (p : Sys × List ℤ) (acc : Bool × List (ℤ × List ℕ)) =>
        acc.1 && decide ((acc.2.map fun a =>
          a.1 * intProd ((List.range p.1.1).map fun i =>
            intPow (p.2[i]?.getD 0) (a.2[i]?.getD 0))).sum = 0)) :=
      (primrec_bool_and.comp (Primrec.fst.comp Primrec.snd)
        (hpoly.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
    exact (Primrec.list_foldl (Primrec.snd.comp Primrec.fst) (Primrec.const true) hstep).of_eq fun p => by
      have hfold : ∀ (l : List (List (ℤ × List ℕ))) (f : List (ℤ × List ℕ) → Bool) (b : Bool),
          l.foldl (fun acc x => acc && f x) b = (b && l.all f) := by
        intro l f; induction l with
        | nil => intro b; simp
        | cons x xs ih => intro b; simp [List.foldl_cons, ih, Bool.and_assoc]
      simpa using hfold p.1.2 (fun g =>
        decide ((g.map fun a =>
          a.1 * intProd ((List.range p.1.1).map fun i =>
            intPow (p.2[i]?.getD 0) (a.2[i]?.getD 0))).sum = 0)) true
  exact (primrec_bool_and.comp hlen hall).of_eq fun _ => rfl

lemma validBool_eq_true_iff (s : Sys) (n : List ℤ) :
    validBool s n = true ↔ validSys s n := by
  unfold validBool validSys
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, intProd_eq, intPow_eq]

abbrev PairCode := (List ℤ × List ℤ) × (List ℤ × List ℤ)

def matchCand (p : Sys × PairCode) (k : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := List ℤ) k) false fun n =>
    validBool p.1 n && fracEq (fTotal (p.1, n)).1 p.2.1 && fracEq (fTotal (p.1, n)).2 p.2.2

lemma primrec_matchCand : Primrec₂ matchCand := by
  have hsome : Primrec₂ (fun (p : Sys × PairCode) (n : List ℤ) =>
      validBool p.1 n && fracEq (fTotal (p.1, n)).1 p.2.1 && fracEq (fTotal (p.1, n)).2 p.2.2) := by
    have hf : Primrec (fun q : (Sys × PairCode) × List ℤ => fTotal (q.1.1, q.2)) :=
      primrec_fTotal.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_validBool.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrec_fracEq.comp (Primrec.fst.comp hf)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (primrec_fracEq.comp (Primrec.snd.comp hf)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
    (hsome.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun _ => rfl

def fMap : (Sys × List ℤ) →. PairCode :=
  fun p => Part.some (fTotal p)

def gSearch : (Sys × PairCode) →. ℕ :=
  fun p => Nat.rfind fun k => Part.some (matchCand p k)

def gMap : (Sys × PairCode) →. List ℤ :=
  fun p => (gSearch p).bind fun k => Part.some ((Encodable.decode (α := List ℤ) k).getD [])

lemma partrec_fMap : Partrec fMap :=
  primrec_fTotal.to_comp.partrec

lemma partrec_gMap : Partrec gMap := by
  have hs : Partrec gSearch := Partrec.rfind primrec_matchCand.to_comp.partrec
  have hd : Computable (fun q : (Sys × PairCode) × ℕ => (Encodable.decode (α := List ℤ) q.2).getD []) :=
    (primrec_option_getD (Primrec.decode.comp Primrec.snd) (Primrec.const ([] : List ℤ))).to_comp
  exact hs.bind hd.partrec

lemma valid_pair_inj (s : Sys) {n1 n2 : List ℤ}
    (h1 : validSys s n1) (h2 : validSys s n2)
    (heq : pair (fTotal (s, n1)) = pair (fTotal (s, n2))) :
    n1 = n2 := by
  obtain ⟨hwf, _, _⟩ := compileSys_spec s
  rw [pair_fTotal, pair_fTotal] at heq
  have hx : Xn (compiledN s) (fun i => (evalRaw s n1)[i.val]?.getD 0) =
      Xn (compiledN s) (fun i => (evalRaw s n2)[i.val]?.getD 0) :=
    io_inj (compiledN s) (congrArg Prod.fst heq)
  have hv : (fun i : Fin (compiledN s) => (evalRaw s n1)[i.val]?.getD 0) =
      (fun i : Fin (compiledN s) => (evalRaw s n2)[i.val]?.getD 0) :=
    Xn_inj (compiledN s) _ _ hx
  have h1len : n1.length = s.1 := h1.1
  have h2len : n2.length = s.1 := h2.1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have him : i < s.1 := by omega
  have hiN : i < compiledN s := lt_of_lt_of_le him hwf.1
  have hvi := congrFun hv ⟨i, hiN⟩
  dsimp only at hvi
  have hp1 : (evalRaw s n1)[i]?.getD 0 = n1[i]?.getD 0 :=
    evalState_prefix s.1 (compileSys s).1 n1 hwf i him
  have hp2 : (evalRaw s n2)[i]?.getD 0 = n2[i]?.getD 0 :=
    evalState_prefix s.1 (compileSys s).1 n2 hwf i him
  rw [hp1, hp2, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hvi
  simpa using hvi

lemma rfind_some_exists (p : ℕ → Bool) (k0 : ℕ) (hk0 : p k0 = true) :
    ∃ k, k ∈ Nat.rfind (fun k => Part.some (p k)) ∧ p k = true := by
  have hdom : (Nat.rfind fun k => Part.some (p k)).Dom :=
    Nat.rfind_dom.mpr ⟨k0, Part.mem_some_iff.mpr hk0.symm, fun _ => trivial⟩
  refine ⟨(Nat.rfind fun k => Part.some (p k)).get hdom, Part.get_mem hdom, ?_⟩
  have hspec : true ∈ Part.some (p ((Nat.rfind fun k => Part.some (p k)).get hdom)) :=
    Nat.rfind_spec (Part.get_mem hdom)
  exact (Part.mem_some_iff.mp hspec).symm

lemma matchCand_eq_true_iff (s : Sys) (a : PairCode) (k : ℕ) :
    matchCand (s, a) k = true ↔
      ∃ n, Encodable.decode (α := List ℤ) k = some n ∧
        validSys s n ∧ pair (fTotal (s, n)) = pair a := by
  unfold matchCand
  cases hdec : Encodable.decode (α := List ℤ) k with
  | none =>
    simp
  | some n =>
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true, validBool_eq_true_iff,
      fracEq_eq_true_iff, fracEq_eq_true_iff]
    constructor
    · rintro ⟨⟨hv, h1⟩, h2⟩
      exact ⟨n, rfl, hv, Prod.ext h1 h2⟩
    · rintro ⟨n', h', hv, hp⟩
      injection h' with hn'
      subst hn'
      rw [pair, pair, Prod.mk.injEq] at hp
      exact ⟨⟨hv, hp.1⟩, hp.2⟩

lemma mem_gMap_of_valid (s : Sys) (a : PairCode) (n : List ℤ)
    (hval : validSys s n) (hp : pair (fTotal (s, n)) = pair a) :
    n ∈ gMap (s, a) := by
  have hmatch_n : matchCand (s, a) (Encodable.encode n) = true :=
    (matchCand_eq_true_iff s a (Encodable.encode n)).mpr ⟨n, Encodable.encodek n, hval, hp⟩
  obtain ⟨k, hk_mem, hk_true⟩ := rfind_some_exists (matchCand (s, a)) (Encodable.encode n) hmatch_n
  obtain ⟨n', hdec, hval', hp'⟩ := (matchCand_eq_true_iff s a k).mp hk_true
  have hnn' : n' = n := valid_pair_inj s hval' hval (hp'.trans hp.symm)
  subst hnn'
  unfold gMap
  rw [Part.mem_bind_iff]
  refine ⟨k, hk_mem, ?_⟩
  rw [Part.mem_some_iff, hdec]
  rfl

end QuinticSolAlg

/-- Main theorem matching the frozen statement for `L-center-manuscripts-quintic-solution-algorithms`. -/
theorem Conjectures.CenterManuscripts.QuinticSolutionAlgorithms : by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; let val := fun a : List ℤ => a.foldr (fun z t => (z : RatFunc ℚ) + RatFunc.X*t) 0; let frac := fun a : List ℤ × List ℤ => val a.1 / val a.2; let pair := fun a : (List ℤ × List ℤ) × (List ℤ × List ℤ) => (frac a.1, frac a.2); let valid := fun (s : ℕ × List (List (ℤ × List ℕ))) (n : List ℤ) => n.length = s.1 ∧ ∀ g ∈ s.2, (g.map (fun a => a.1 * ((List.range s.1).map (fun i => (n[i]?.getD 0)^(a.2[i]?.getD 0))).prod)).sum = 0; ∃ gen : (ℕ × List (List (ℤ × List ℕ))) → List (List ℤ × List ℤ), Computable gen ∧ ∃ (f : ((ℕ × List (List (ℤ × List ℕ))) × List ℤ) →. ((List ℤ × List ℤ) × (List ℤ × List ℤ))) (g : ((ℕ × List (List (ℤ × List ℕ))) × ((List ℤ × List ℤ) × (List ℤ × List ℤ))) →. List ℤ), Partrec f ∧ Partrec g ∧ ∀ s, let A := Algebra.adjoin ℤ (frac '' ((gen s).toFinset : Set (List ℤ × List ℤ))); let ok := fun p : RatFunc ℚ × RatFunc ℚ => p.1 ∈ A ∧ p.2 ∈ A ∧ q 0 p.1 p.2; (∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z) ∧ (∀ n, valid s n → ∃ a, a ∈ f (s,n) ∧ ok (pair a) ∧ n ∈ g (s,a)) ∧ (∀ a, ok (pair a) → ∃ n, n ∈ g (s,a) ∧ valid s n ∧ ∃ b, b ∈ f (s,n) ∧ pair b = pair a) := by
  classical
  refine ⟨QuinticSolAlg.gen, QuinticSolAlg.primrec_gen.to_comp,
    QuinticSolAlg.fMap, QuinticSolAlg.gMap, QuinticSolAlg.partrec_fMap, QuinticSolAlg.partrec_gMap,
    fun s => ?_⟩
  set N := QuinticSolAlg.compiledN s
  have hA : Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) =
      (QuinticSolAlg.ApSys s).map (QuinticSolAlg.ioZ N) :=
    QuinticSolAlg.adjoin_gen_eq_ApSys s
  have hq_iff : ∀ x y : RatFunc ℚ,
      (let U : Polynomial (RatFunc ℚ) := Polynomial.X
       Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * y) * U)
         ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * ((0 : ℕ) : RatFunc ℚ)) * (U - 1)) -
           Polynomial.C (7 + 17 * x) * U) = 0) ↔ QFE.qq x y := by
    intro x y
    simp only [Nat.cast_zero, mul_zero, Polynomial.C_0, zero_mul, add_zero, mul_one, QFE.qq]
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: constants of A are exactly ℤ
    intro t
    change algebraMap ℚ (RatFunc ℚ) t ∈
      Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) ↔
      ∃ z : ℤ, t = z
    rw [hA]
    constructor
    · rintro ⟨b, _, hb⟩
      exact QFE.const_int (QFE.FA N) (QFE.FA_prim N) b t hb
    · rintro ⟨z, rfl⟩
      refine ⟨(z : QFE.BB N), by simpa using (QuinticSolAlg.ApSys s).algebraMap_mem z, ?_⟩
      change QFE.io N (z : QFE.BB N) = algebraMap ℚ (RatFunc ℚ) (z : ℚ)
      simp
  · -- Conjunct 2: forward map on valid inputs
    intro n hn
    have hval : QuinticSolAlg.validSys s n := hn
    refine ⟨QuinticSolAlg.fTotal (s, n), Part.mem_some_iff.mpr rfl, ?_,
      QuinticSolAlg.mem_gMap_of_valid s (QuinticSolAlg.fTotal (s, n)) n hval rfl⟩
    have hok_iff : ∀ p : RatFunc ℚ × RatFunc ℚ,
        (p.1 ∈ Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) ∧
         p.2 ∈ Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) ∧
         QFE.qq p.1 p.2) →
        (p.1 ∈ Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) ∧
         p.2 ∈ Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) ∧
         (let U : Polynomial (RatFunc ℚ) := Polynomial.X
          Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * p.2) * U)
            ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * ((0 : ℕ) : RatFunc ℚ)) * (U - 1)) -
              Polynomial.C (7 + 17 * p.1) * U) = 0)) := by
      rintro p ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (hq_iff p.1 p.2).mpr h3⟩
    apply hok_iff (QuinticSolAlg.pair (QuinticSolAlg.fTotal (s, n)))
    rw [QuinticSolAlg.pair_fTotal, hA]
    set vn : Fin N → ℤ := fun i => (QuinticSolAlg.evalRaw s n)[i.val]?.getD 0
    obtain ⟨hwf, hws_lt, hcomp⟩ := QuinticSolAlg.compileSys_spec s
    have hn0_eq : (List.range s.1).map (fun i => if hi : i < N then vn ⟨i, hi⟩ else 0) = n := by
      apply List.ext_getElem (by simp [hval.1])
      intro i hi1 hi2
      have him : i < s.1 := by simpa using hi1
      have hiN : i < N := lt_of_lt_of_le him hwf.1
      simp only [List.getElem_map, List.getElem_range, hiN, ↓reduceDIte, vn]
      change (QuinticSolAlg.evalState s.1 (QuinticSolAlg.compileSys s).1 n)[i]?.getD 0 = n[i]
      rw [QuinticSolAlg.evalState_prefix s.1 (QuinticSolAlg.compileSys s).1 n hwf i him,
        List.getElem?_eq_getElem hi2, Option.getD_some]
    have hgates : ∀ g ∈ (QuinticSolAlg.compileSys s).1.2, QuinticSolAlg.rawGateHolds vn g := by
      rw [QuinticSolAlg.rawGates_holds_iff]
      intro k
      rw [hn0_eq]
    have hwires : ∀ w ∈ (QuinticSolAlg.compileSys s).2, ∀ hw : w < N, vn ⟨w, hw⟩ = 0 := by
      intro w hw hwlt
      exact ((hcomp n).mpr hval.2) w hw
    refine ⟨⟨QFE.Xn N vn, (QuinticSolAlg.Xn_mem_ApSys_iff s vn).mpr ⟨hgates, hwires⟩, rfl⟩,
      ⟨QFE.Yn N vn, QuinticSolAlg.Yn_mem_ApSys s vn, rfl⟩,
      QFE.qq_pt N vn⟩
  · -- Conjunct 3: backward map on valid ring points
    intro a ha
    rcases ha with ⟨hxA, hyA, hqA⟩
    change QuinticSolAlg.frac a.1 ∈
      Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) at hxA
    change QuinticSolAlg.frac a.2 ∈
      Algebra.adjoin ℤ (QuinticSolAlg.frac '' ((QuinticSolAlg.gen s).toFinset : Set (List ℤ × List ℤ))) at hyA
    rw [hA] at hxA hyA
    rw [hq_iff] at hqA
    obtain ⟨xb, hxb, exb⟩ := hxA
    obtain ⟨yb, hyb, eyb⟩ := hyA
    have exb' : QFE.io N xb = QuinticSolAlg.frac a.1 := exb
    have eyb' : QFE.io N yb = QuinticSolAlg.frac a.2 := eyb
    have hq_bb : QFE.qq (QFE.io N xb) (QFE.io N yb) := by
      rw [exb', eyb']
      exact hqA
    obtain ⟨v, rfl, rfl, hgates, hwires⟩ := QuinticSolAlg.back_ApSys s xb yb hxb hyb hq_bb
    obtain ⟨hwf, hws_lt, hcomp⟩ := QuinticSolAlg.compileSys_spec s
    let n : List ℤ := (List.range s.1).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0
    have hv_eq : ∀ k : Fin N, v k = (QuinticSolAlg.evalRaw s n)[k.val]?.getD 0 :=
      (QuinticSolAlg.rawGates_holds_iff s v).mp hgates
    have hval : QuinticSolAlg.validSys s n := by
      refine ⟨by simp [n], (hcomp n).mp fun w hw => ?_⟩
      have hwlt : w < N := hws_lt w hw
      rw [← hv_eq ⟨w, hwlt⟩]
      exact hwires w hw hwlt
    have hp_eq : QuinticSolAlg.pair (QuinticSolAlg.fTotal (s, n)) = QuinticSolAlg.pair a := by
      rw [QuinticSolAlg.pair_fTotal]
      have hfun : (fun i : Fin N => (QuinticSolAlg.evalRaw s n)[i.val]?.getD 0) = v := by
        ext i; exact (hv_eq i).symm
      rw [hfun]
      exact Prod.ext exb eyb
    exact ⟨n, QuinticSolAlg.mem_gMap_of_valid s a n hval hp_eq, hval,
      QuinticSolAlg.fTotal (s, n), Part.mem_some_iff.mpr rfl, hp_eq⟩
