import Mathlib
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.PolyCode

namespace QuinticSolAlg

/-! ## Primrec helpers for integer sign / exact division and list combinators -/

def intDivNat (z : ℤ) (d : ℕ) : ℤ :=
  bif decide (0 ≤ z) then ((Nat.div z.natAbs d : ℕ) : ℤ)
  else -((Nat.div z.natAbs d : ℕ) : ℤ)

lemma primrec_intDivNat : Primrec₂ intDivNat := by
  unfold intDivNat
  have hq : Primrec₂ (fun (z : ℤ) (d : ℕ) => ((Nat.div z.natAbs d : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd)
  exact Primrec.cond (primrec_int_nonneg.comp Primrec.fst) hq (primrec_int_neg.comp hq)

lemma intDivNat_mul_eq (z : ℤ) (d : ℕ) (hd : Nat.mod z.natAbs d = 0) :
    intDivNat z d * (d : ℤ) = z := by
  have hnat : Nat.div z.natAbs d * d = z.natAbs := by
    have h1 := Nat.div_add_mod z.natAbs d
    rw [mul_comm] at h1
    change Nat.div z.natAbs d * d + Nat.mod z.natAbs d = z.natAbs at h1
    omega
  unfold intDivNat
  by_cases hz : 0 ≤ z
  · simp only [decide_eq_true hz, Bool.cond_true]
    have h1 : ((Nat.div z.natAbs d : ℕ) : ℤ) * (d : ℤ) = (z.natAbs : ℤ) := by exact_mod_cast hnat
    rw [h1, Int.natAbs_of_nonneg hz]
  · simp only [decide_eq_false hz, Bool.cond_false, neg_mul]
    have h1 : ((Nat.div z.natAbs d : ℕ) : ℤ) * (d : ℤ) = (z.natAbs : ℤ) := by exact_mod_cast hnat
    rw [h1]
    have hlt : z < 0 := not_le.mp hz
    omega

def negNatDivInt (Δ : ℕ) (p : ℤ) : ℤ :=
  bif decide (0 ≤ p) then -((Nat.div Δ p.natAbs : ℕ) : ℤ)
  else ((Nat.div Δ p.natAbs : ℕ) : ℤ)

lemma primrec_negNatDivInt : Primrec₂ negNatDivInt := by
  unfold negNatDivInt
  have hq : Primrec₂ (fun (Δ : ℕ) (p : ℤ) => ((Nat.div Δ p.natAbs : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_div.comp Primrec.fst (primrec_int_natAbs.comp Primrec.snd))
  exact Primrec.cond (primrec_int_nonneg.comp Primrec.snd) (primrec_int_neg.comp hq) hq

lemma mul_negNatDivInt_eq (Δ : ℕ) (p : ℤ) (hd : p.natAbs ∣ Δ) :
    p * negNatDivInt Δ p = -(Δ : ℤ) := by
  have hnat : p.natAbs * Nat.div Δ p.natAbs = Δ := Nat.mul_div_cancel' hd
  unfold negNatDivInt
  by_cases hp : 0 ≤ p
  · simp only [decide_eq_true hp, Bool.cond_true, mul_neg]
    have h1 : (p.natAbs : ℤ) * ((Nat.div Δ p.natAbs : ℕ) : ℤ) = (Δ : ℤ) := by exact_mod_cast hnat
    conv_lhs => rw [← Int.natAbs_of_nonneg hp]
    simp only [Int.natAbs_natCast, h1]
  · simp only [decide_eq_false hp, Bool.cond_false]
    have h1 : (p.natAbs : ℤ) * ((Nat.div Δ p.natAbs : ℕ) : ℤ) = (Δ : ℤ) := by exact_mod_cast hnat
    have hlt : p < 0 := not_le.mp hp
    have hneg : p = -(p.natAbs : ℤ) := by omega
    conv_lhs => rw [hneg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, neg_mul, h1]

lemma primrec_list_prod_nat : Primrec (List.prod : List ℕ → ℕ) := by
  have h : Primrec (fun l : List ℕ => l.foldl (· * ·) 1) :=
    Primrec.list_foldl Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun l => ?_
  have hfold : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.prod_cons, ih]
      ring
  simpa using hfold l 1

lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have hstep : Primrec₂ (fun (a : α) (sb : List β × β) =>
      bif p a sb.2 then sb.2 :: sb.1 else sb.1) :=
    Primrec.cond (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  have h : Primrec (fun a =>
      ((f a).foldl (fun acc x => bif p a x then x :: acc else acc) []).reverse) :=
    Primrec.list_reverse.comp (Primrec.list_foldl hf (Primrec.const ([] : List β)) hstep)
  refine h.of_eq fun a => ?_
  have hfold : ∀ (l acc : List β),
      (l.foldl (fun acc x => bif p a x then x :: acc else acc) acc).reverse =
        acc.reverse ++ l.filter (p a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      cases hpax : p a x
      · simp only [Bool.cond_false]; exact ih acc
      · simp only [Bool.cond_true, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
          ↓reduceIte]
  simpa using hfold (f a) []

lemma primrec_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).flatMap (g a)) := by
  have h : Primrec (fun a => (f a).foldl (fun acc x => acc ++ g a x) []) :=
    Primrec.list_foldl hf (Primrec.const ([] : List γ))
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  have hfold : ∀ (l : List β) (acc : List γ),
      l.foldl (fun acc x => acc ++ g a x) acc = acc ++ l.flatMap (g a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
  simpa using hfold (f a) []

lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : Primrec (fun a => (f a).foldl (fun acc x => acc || p a x) false) :=
    Primrec.list_foldl hf (Primrec.const false)
      (primrec_bool_or.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  have hfold : ∀ (l : List β) (acc : Bool),
      l.foldl (fun acc x => acc || p a x) acc = (acc || l.any (p a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using hfold (f a) false

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : Primrec (fun a => (f a).foldl (fun acc x => acc && p a x) true) :=
    Primrec.list_foldl hf (Primrec.const true)
      (primrec_bool_and.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  have hfold : ∀ (l : List β) (acc : Bool),
      l.foldl (fun acc x => acc && p a x) acc = (acc && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simpa using hfold (f a) true

/-! ## Dot product and fraction-free integer Gaussian elimination -/

def dotInt (D : ℕ) (r v : List ℤ) : ℤ :=
  ((List.range D).map fun j => r[j]?.getD 0 * v[j]?.getD 0).sum

def firstNZ (D : ℕ) (r : List ℤ) : Option ℕ :=
  (List.range D).foldl
    (fun acc j => match acc with
      | some c => some c
      | none => bif decide (r[j]?.getD 0 = 0) then none else some j)
    none

def elimRow (D : ℕ) (piv : List ℤ) (c : ℕ) (r : List ℤ) : List ℤ :=
  let p := piv[c]?.getD 0
  let q := r[c]?.getD 0
  (List.range D).map fun j => p * r[j]?.getD 0 - q * piv[j]?.getD 0

def elimStep (D : ℕ) (pivs : List (ℕ × List ℤ)) (row : List ℤ) : List (ℕ × List ℤ) :=
  let row' := pivs.foldl (fun r cp => elimRow D cp.2 cp.1 r) row
  match firstNZ D row' with
  | none => pivs
  | some c => (pivs.map fun cp => (cp.1, elimRow D row' c cp.2)) ++ [(c, row')]

def elimMat (D : ℕ) (M : List (List ℤ)) : List (ℕ × List ℤ) :=
  M.foldl (elimStep D) []

lemma primrec_firstNZ : Primrec₂ firstNZ := by
  unfold firstNZ
  have hstep : Primrec₂ (fun (p : ℕ × List ℤ) (accj : Option ℕ × ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) accj.1
        (bif decide (p.2[accj.2]?.getD 0 = 0) then none else some accj.2)
        (fun c => some c)) := by
    refine Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) ?_
      (Primrec.option_some.comp Primrec.snd).to₂
    exact Primrec.cond
      (primrec_decide_eq.comp
        (primrec_list_getElem?_getD (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
          (Primrec.const (0 : ℤ)))
        (Primrec.const (0 : ℤ)))
      (Primrec.const (none : Option ℕ))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.fst)
    (Primrec.const (none : Option ℕ)) hstep).of_eq fun p => by
      congr 1; funext acc j; cases acc <;> rfl

lemma primrec_elimRow : Primrec (fun x : ((ℕ × List ℤ) × ℕ) × List ℤ =>
    elimRow x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  unfold elimRow
  have hD : Primrec (fun x : ((ℕ × List ℤ) × ℕ) × List ℤ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hpiv : Primrec (fun x : ((ℕ × List ℤ) × ℕ) × List ℤ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun x : ((ℕ × List ℤ) × ℕ) × List ℤ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun x : ((ℕ × List ℤ) × ℕ) × List ℤ => x.2) := Primrec.snd
  refine Primrec.list_map (Primrec.list_range.comp hD) ?_
  have hp : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × List ℤ) × ℕ => p.1.1.1.2[p.1.1.2]?.getD 0) :=
    primrec_list_getElem?_getD (hpiv.comp Primrec.fst) (hc.comp Primrec.fst) (Primrec.const (0 : ℤ))
  have hq : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × List ℤ) × ℕ => p.1.2[p.1.1.2]?.getD 0) :=
    primrec_list_getElem?_getD (hr.comp Primrec.fst) (hc.comp Primrec.fst) (Primrec.const (0 : ℤ))
  have hrj : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × List ℤ) × ℕ => p.1.2[p.2]?.getD 0) :=
    primrec_list_getElem?_getD (hr.comp Primrec.fst) Primrec.snd (Primrec.const (0 : ℤ))
  have hpj : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × List ℤ) × ℕ => p.1.1.1.2[p.2]?.getD 0) :=
    primrec_list_getElem?_getD (hpiv.comp Primrec.fst) Primrec.snd (Primrec.const (0 : ℤ))
  exact primrec_int_sub.comp (primrec_int_mul.comp hp hrj) (primrec_int_mul.comp hq hpj)

lemma primrec_elimStep : Primrec (fun x : (ℕ × List (ℕ × List ℤ)) × List ℤ =>
    elimStep x.1.1 x.1.2 x.2) := by
  have hD : Primrec (fun x : (ℕ × List (ℕ × List ℤ)) × List ℤ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hpivs : Primrec (fun x : (ℕ × List (ℕ × List ℤ)) × List ℤ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hrow : Primrec (fun x : (ℕ × List (ℕ × List ℤ)) × List ℤ => x.2) := Primrec.snd
  have hfold_step : Primrec₂ (fun (x : (ℕ × List (ℕ × List ℤ)) × List ℤ)
      (rcp : List ℤ × (ℕ × List ℤ)) => elimRow x.1.1 rcp.2.2 rcp.2.1 rcp.1) :=
    primrec_elimRow.comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (hD.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd))
  have hrow' : Primrec (fun x : (ℕ × List (ℕ × List ℤ)) × List ℤ =>
      x.1.2.foldl (fun r cp => elimRow x.1.1 cp.2 cp.1 r) x.2) :=
    Primrec.list_foldl hpivs hrow hfold_step
  have hsome : Primrec₂ (fun (x : (ℕ × List (ℕ × List ℤ)) × List ℤ) (c : ℕ) =>
      (x.1.2.map fun cp => (cp.1, elimRow x.1.1
        (x.1.2.foldl (fun r cp => elimRow x.1.1 cp.2 cp.1 r) x.2) c cp.2)) ++
      [(c, x.1.2.foldl (fun r cp => elimRow x.1.1 cp.2 cp.1 r) x.2)]) := by
    refine Primrec.list_append.comp ?_
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (hrow'.comp Primrec.fst))
        (Primrec.const ([] : List (ℕ × List ℤ))))
    refine Primrec.list_map (hpivs.comp Primrec.fst) ?_
    refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
    exact primrec_elimRow.comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (hD.comp (Primrec.fst.comp Primrec.fst))
            (hrow'.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  exact (Primrec.option_casesOn (primrec_firstNZ.comp hD hrow') hpivs hsome).of_eq fun x => by
    unfold elimStep
    dsimp only
    cases firstNZ x.1.1 (x.1.2.foldl (fun r cp => elimRow x.1.1 cp.2 cp.1 r) x.2) <;> rfl

lemma primrec_elimMat : Primrec₂ elimMat := by
  have hstep : Primrec₂ (fun (p : ℕ × List (List ℤ))
      (pr : List (ℕ × List ℤ) × List ℤ) => elimStep p.1 pr.1 pr.2) :=
    (primrec_elimStep.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const ([] : List (ℕ × List ℤ))) hstep).of_eq
    fun p => by unfold elimMat; rfl

/-! ## Extracting integer kernel generators from the reduced pivot system -/

def lookupPivot (pivs : List (ℕ × List ℤ)) (k : ℕ) : Option (List ℤ) :=
  pivs.foldl
    (fun acc cp => match acc with
      | some r => some r
      | none => bif decide (cp.1 = k) then some cp.2 else none)
    none

def basisVec (D : ℕ) (pivs : List (ℕ × List ℤ)) (Δ : ℕ) (j : ℕ) : List ℤ :=
  (List.range D).map fun k =>
    bif decide (k = j) then (Δ : ℤ)
    else match lookupPivot pivs k with
      | none => 0
      | some r => negNatDivInt Δ (r[k]?.getD 0) * r[j]?.getD 0

def allTuples (Δ : ℕ) (n : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun _ acc => acc.flatMap fun t => (List.range Δ).map fun r => r :: t) n

def linComb (D : ℕ) (coeffs : List ℕ) (vecs : List (List ℤ)) : List ℤ :=
  (List.range D).map fun k =>
    ((List.range vecs.length).map fun i =>
      ((coeffs[i]?.getD 0 : ℕ) : ℤ) * (vecs[i]?.getD [])[k]?.getD 0).sum

def intKernelGens (D : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  let pivs := elimMat D M
  let Δ := (pivs.map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod
  let freeCols := (List.range D).filter fun j => !(pivs.any fun cp => decide (cp.1 = j))
  let vs := freeCols.map (basisVec D pivs Δ)
  let rems := ((allTuples Δ vs.length).map (fun rs => linComb D rs vs)).filter
    (fun w => w.all fun z => decide (Nat.mod z.natAbs Δ = 0))
  let brem := rems.map fun w => w.map fun z => intDivNat z Δ
  vs ++ brem

lemma primrec_lookupPivot : Primrec₂ lookupPivot := by
  unfold lookupPivot
  have hstep : Primrec₂ (fun (pk : List (ℕ × List ℤ) × ℕ)
      (accp : Option (List ℤ) × (ℕ × List ℤ)) =>
      Option.casesOn (motive := fun _ => Option (List ℤ)) accp.1
        (bif decide (accp.2.1 = pk.2) then some accp.2.2 else none)
        (fun r => some r)) := by
    refine Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) ?_
      (Primrec.option_some.comp Primrec.snd).to₂
    exact Primrec.cond
      (primrec_decide_eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const (none : Option (List ℤ)))
  exact (Primrec.list_foldl Primrec.fst (Primrec.const (none : Option (List ℤ))) hstep).of_eq
    fun p => by congr 1; funext acc cp; cases acc <;> rfl

lemma primrec_basisVec : Primrec (fun x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ =>
    basisVec x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hD : Primrec (fun x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hpivs : Primrec (fun x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hΔ : Primrec (fun x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ => x.2) := Primrec.snd
  have hbody : Primrec₂ (fun (x : ((ℕ × List (ℕ × List ℤ)) × ℕ) × ℕ) (k : ℕ) =>
      bif decide (k = x.2) then (x.1.2 : ℤ)
      else Option.casesOn (lookupPivot x.1.1.2 k) (0 : ℤ)
        (fun r => negNatDivInt x.1.2 (r[k]?.getD 0) * r[x.2]?.getD 0)) := by
    refine Primrec.cond (primrec_decide_eq.comp Primrec.snd (hj.comp Primrec.fst))
      (primrec_int_ofNat.comp (hΔ.comp Primrec.fst)) ?_
    refine Primrec.option_casesOn
      (primrec_lookupPivot.comp (hpivs.comp Primrec.fst) Primrec.snd)
      (Primrec.const (0 : ℤ)) ?_
    exact (primrec_int_mul.comp
      (primrec_negNatDivInt.comp
        (hΔ.comp (Primrec.fst.comp Primrec.fst))
        (primrec_list_getElem?_getD Primrec.snd (Primrec.snd.comp Primrec.fst) (Primrec.const (0 : ℤ))))
      (primrec_list_getElem?_getD Primrec.snd (hj.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const (0 : ℤ)))).to₂
  exact (Primrec.list_map (Primrec.list_range.comp hD) hbody).of_eq fun x => by
    unfold basisVec; congr 1; funext k
    cases decide (k = x.2) <;> cases lookupPivot x.1.1.2 k <;> rfl

lemma primrec_allTuples : Primrec₂ allTuples := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (nacc : ℕ × List (List ℕ)) =>
      nacc.2.flatMap fun t => (List.range p.1).map fun r => r :: t) := by
    have hinner : Primrec₂ (fun (q : (ℕ × ℕ) × (ℕ × List (List ℕ))) (t : List ℕ) =>
        (List.range q.1.1).map fun r => r :: t) :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    exact primrec_list_flatMap (Primrec.snd.comp Primrec.snd) hinner
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const ([[]] : List (List ℕ))) hstep).of_eq
    fun _ => rfl

lemma primrec_linComb : Primrec (fun x : (ℕ × List ℕ) × List (List ℤ) =>
    linComb x.1.1 x.1.2 x.2) := by
  unfold linComb
  have hD : Primrec (fun x : (ℕ × List ℕ) × List (List ℤ) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hcs : Primrec (fun x : (ℕ × List ℕ) × List (List ℤ) => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hvs : Primrec (fun x : (ℕ × List ℕ) × List (List ℤ) => x.2) := Primrec.snd
  refine Primrec.list_map (Primrec.list_range.comp hD) ?_
  refine primrec_list_sum_int.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (hvs.comp Primrec.fst))) ?_)
  exact primrec_int_mul.comp
    (primrec_int_ofNat.comp
      (primrec_list_getElem?_getD (hcs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
        (Primrec.const 0)))
    (primrec_list_getElem?_getD
      (primrec_list_getElem?_getD (hvs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
        (Primrec.const ([] : List ℤ)))
      (Primrec.snd.comp Primrec.fst) (Primrec.const (0 : ℤ)))

lemma primrec_intKernelGens : Primrec₂ intKernelGens := by
  unfold intKernelGens
  have hpivs : Primrec (fun p : ℕ × List (List ℤ) => elimMat p.1 p.2) := primrec_elimMat
  have hΔ : Primrec (fun p : ℕ × List (List ℤ) =>
      ((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod) :=
    primrec_list_prod_nat.comp
      (Primrec.list_map hpivs
        (primrec_int_natAbs.comp
          (primrec_list_getElem?_getD (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
            (Primrec.const (0 : ℤ)))))
  have hfree : Primrec (fun p : ℕ × List (List ℤ) =>
      (List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))) := by
    refine primrec_list_filter (Primrec.list_range.comp Primrec.fst) ?_
    exact (primrec_bool_not.comp
      (primrec_list_any (hpivs.comp Primrec.fst)
        (primrec_decide_eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂)).to₂
  have hvs : Primrec (fun p : ℕ × List (List ℤ) =>
      ((List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))).map
        (basisVec p.1 (elimMat p.1 p.2)
          (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod))) :=
    Primrec.list_map hfree
      (primrec_basisVec.comp
        (Primrec.pair
          (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (hpivs.comp Primrec.fst))
            (hΔ.comp Primrec.fst))
          Primrec.snd))
  have hrems : Primrec (fun p : ℕ × List (List ℤ) =>
      ((allTuples (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod)
        (((List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))).map
          (basisVec p.1 (elimMat p.1 p.2)
            (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod))).length).map
        (fun rs => linComb p.1 rs
          (((List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))).map
            (basisVec p.1 (elimMat p.1 p.2)
              (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod))))).filter
      (fun w => w.all fun z => decide (Nat.mod z.natAbs
        (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod) = 0))) := by
    refine primrec_list_filter
      (Primrec.list_map (primrec_allTuples.comp hΔ (Primrec.list_length.comp hvs))
        (primrec_linComb.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
            (hvs.comp Primrec.fst)))) ?_
    exact (primrec_list_all Primrec.snd
      (primrec_decide_eq.comp
        (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.snd)
          (hΔ.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const 0)).to₂).to₂
  have hbrem : Primrec (fun p : ℕ × List (List ℤ) =>
      (((allTuples (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod)
        (((List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))).map
          (basisVec p.1 (elimMat p.1 p.2)
            (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod))).length).map
        (fun rs => linComb p.1 rs
          (((List.range p.1).filter fun j => !((elimMat p.1 p.2).any fun cp => decide (cp.1 = j))).map
            (basisVec p.1 (elimMat p.1 p.2)
              (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod))))).filter
        (fun w => w.all fun z => decide (Nat.mod z.natAbs
          (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod) = 0))).map
        fun w => w.map fun z => intDivNat z
          (((elimMat p.1 p.2).map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod)) :=
    Primrec.list_map hrems
      (Primrec.list_map Primrec.snd
        (primrec_intDivNat.comp Primrec.snd (hΔ.comp (Primrec.fst.comp Primrec.fst))))
  exact Primrec.list_append.comp hvs hbrem

/-! ## Semantic correctness of `intKernelGens` -/

lemma dotInt_eq_sum (D : ℕ) (r v : List ℤ) :
    dotInt D r v = ∑ j ∈ Finset.range D, r[j]?.getD 0 * v[j]?.getD 0 := by
  unfold dotInt
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma elimRow_getElem? (D : ℕ) (piv : List ℤ) (c : ℕ) (r : List ℤ) {j : ℕ} (hj : j < D) :
    (elimRow D piv c r)[j]?.getD 0 =
      piv[c]?.getD 0 * r[j]?.getD 0 - r[c]?.getD 0 * piv[j]?.getD 0 := by
  unfold elimRow
  rw [List.getElem?_map, List.getElem?_range hj]
  simp

lemma elimRow_self_zero (D : ℕ) (piv : List ℤ) (c : ℕ) (r : List ℤ) (hc : c < D) :
    (elimRow D piv c r)[c]?.getD 0 = 0 := by
  rw [elimRow_getElem? D piv c r hc]; ring

lemma dotInt_elimRow (D : ℕ) (piv : List ℤ) (c : ℕ) (r v : List ℤ) :
    dotInt D (elimRow D piv c r) v =
      piv[c]?.getD 0 * dotInt D r v - r[c]?.getD 0 * dotInt D piv v := by
  simp only [dotInt_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [elimRow_getElem? D piv c r (Finset.mem_range.mp hj)]
  ring

lemma firstNZ_none_iff (D : ℕ) (r : List ℤ) :
    firstNZ D r = none ↔ ∀ j < D, r[j]?.getD 0 = 0 := by
  unfold firstNZ
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ),
      l.foldl (fun acc j => match acc with
        | some c => some c
        | none => bif decide (r[j]?.getD 0 = 0) then none else some j) acc = none ↔
      (acc = none ∧ ∀ j ∈ l, r[j]?.getD 0 = 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      cases acc with
      | some c =>
        simp only [List.foldl_cons, ih, reduceCtorEq, false_and]
      | none =>
        simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, true_and]
        by_cases hx : r[x]?.getD 0 = 0
        · simp only [hx, decide_true, Bool.cond_true, ih, true_and]
        · simp only [hx, decide_false, Bool.cond_false, ih, reduceCtorEq, false_and, false_iff,
            not_false_eq_true]
  simpa [List.mem_range] using hfold (List.range D) none

lemma firstNZ_some_spec (D : ℕ) (r : List ℤ) (c : ℕ) (hc : firstNZ D r = some c) :
    c < D ∧ r[c]?.getD 0 ≠ 0 := by
  unfold firstNZ at hc
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ),
      l.foldl (fun acc j => match acc with
        | some c => some c
        | none => bif decide (r[j]?.getD 0 = 0) then none else some j) acc = some c →
      acc = some c ∨ (c ∈ l ∧ r[c]?.getD 0 ≠ 0) := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons x xs ih =>
      intro acc h
      cases acc with
      | some a =>
        rcases ih (some a) h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem x h2.1, h2.2⟩
      | none =>
        simp only [List.foldl_cons] at h
        by_cases hx : r[x]?.getD 0 = 0
        · simp only [decide_eq_true hx, Bool.cond_true] at h
          rcases ih none h with h1 | h2
          · exact nomatch h1
          · exact Or.inr ⟨List.mem_cons_of_mem x h2.1, h2.2⟩
        · simp only [decide_eq_false hx, Bool.cond_false] at h
          rcases ih (some x) h with h1 | h2
          · cases h1; exact Or.inr ⟨List.mem_cons_self, hx⟩
          · exact Or.inr ⟨List.mem_cons_of_mem x h2.1, h2.2⟩
  rcases hfold (List.range D) none hc with h1 | h2
  · exact nomatch h1
  · exact ⟨List.mem_range.mp h2.1, h2.2⟩

/-- Invariant of the reduced pivot list `pivs`. -/
def PivotInv (D : ℕ) (pivs : List (ℕ × List ℤ)) : Prop :=
  (∀ cp ∈ pivs, cp.1 < D ∧ cp.2[cp.1]?.getD 0 ≠ 0) ∧
  (pivs.map Prod.fst).Nodup ∧
  (∀ cp1 ∈ pivs, ∀ cp2 ∈ pivs, cp1.1 ≠ cp2.1 → cp1.2[cp2.1]?.getD 0 = 0)

lemma elimStep_inv (D : ℕ) (pivs : List (ℕ × List ℤ)) (row : List ℤ)
    (hinv : PivotInv D pivs) :
    PivotInv D (elimStep D pivs row) ∧
    (∀ v : List ℤ,
      ((∀ cp ∈ pivs, dotInt D cp.2 v = 0) ∧ dotInt D row v = 0) ↔
      (∀ cp ∈ elimStep D pivs row, dotInt D cp.2 v = 0)) := by
  rcases hinv with ⟨hdiag, hnodup, hoff⟩
  set row' := pivs.foldl (fun r cp => elimRow D cp.2 cp.1 r) row
  -- Reduction of `row` by `pivs` zeros all existing pivot columns and preserves ker
  have hred_cols : ∀ (ps : List (ℕ × List ℤ)) (r0 : List ℤ),
      (∀ cp ∈ ps, cp.1 < D ∧ cp.2[cp.1]?.getD 0 ≠ 0) →
      (∀ cp1 ∈ ps, ∀ cp2 ∈ ps, cp1.1 ≠ cp2.1 → cp1.2[cp2.1]?.getD 0 = 0) →
      (∀ cp ∈ ps, (ps.foldl (fun r cp => elimRow D cp.2 cp.1 r) r0)[cp.1]?.getD 0 = 0) ∧
      (∀ v : List ℤ, (∀ cp ∈ ps, dotInt D cp.2 v = 0) →
        (dotInt D (ps.foldl (fun r cp => elimRow D cp.2 cp.1 r) r0) v = 0 ↔ dotInt D r0 v = 0)) := by
    intro ps
    induction ps with
    | nil =>
      intro r0 _ _; exact ⟨(fun _ h => nomatch h), fun _ _ => Iff.rfl⟩
    | cons p ps ih =>
      intro r0 hd ho
      have hd_tail : ∀ cp ∈ ps, cp.1 < D ∧ cp.2[cp.1]?.getD 0 ≠ 0 :=
        fun cp hcp => hd cp (List.mem_cons_of_mem p hcp)
      have ho_tail : ∀ cp1 ∈ ps, ∀ cp2 ∈ ps, cp1.1 ≠ cp2.1 → cp1.2[cp2.1]?.getD 0 = 0 :=
        fun c1 h1 c2 h2 hne => ho c1 (List.mem_cons_of_mem p h1) c2 (List.mem_cons_of_mem p h2) hne
      have hp := hd p List.mem_cons_self
      obtain ⟨ih_cols, ih_ker⟩ := ih (elimRow D p.2 p.1 r0) hd_tail ho_tail
      have hpres_p : ∀ (qs : List (ℕ × List ℤ)) (r : List ℤ),
          (∀ cp ∈ qs, cp.2[p.1]?.getD 0 = 0) → r[p.1]?.getD 0 = 0 →
          (qs.foldl (fun r cp => elimRow D cp.2 cp.1 r) r)[p.1]?.getD 0 = 0 := by
        intro qs
        induction qs with
        | nil => intro r _ hr; exact hr
        | cons q qs ihq =>
          intro r hq hr
          simp only [List.foldl_cons]
          apply ihq _ (fun cp hcp => hq cp (List.mem_cons_of_mem q hcp))
          rw [elimRow_getElem? D q.2 q.1 r hp.1, hr, hq q List.mem_cons_self]
          ring
      constructor
      · intro cp hcp
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hcp with hEq | hcp'
        · rw [hEq]
          by_cases hmem : ∃ q ∈ ps, q.1 = p.1
          · obtain ⟨q, hq, hqp⟩ := hmem
            have h := ih_cols q hq
            rwa [hqp] at h
          · apply hpres_p ps (elimRow D p.2 p.1 r0)
            · intro q hq
              have hne : q.1 ≠ p.1 := fun h => hmem ⟨q, hq, h⟩
              exact ho q (List.mem_cons_of_mem p hq) p List.mem_cons_self hne
            · exact elimRow_self_zero D p.2 p.1 r0 hp.1
        · exact ih_cols cp hcp'
      · intro v hv
        simp only [List.foldl_cons]
        rw [ih_ker v (fun cp hcp => hv cp (List.mem_cons_of_mem p hcp)),
          dotInt_elimRow, hv p List.mem_cons_self, mul_zero, sub_zero,
          mul_eq_zero, or_iff_right hp.2]
  obtain ⟨hrow'_zeros, hrow'_ker⟩ := hred_cols pivs row hdiag hoff
  unfold elimStep
  dsimp only
  cases hfn : firstNZ D row' with
  | none =>
    have hzero : ∀ j < D, row'[j]?.getD 0 = 0 := (firstNZ_none_iff D row').mp hfn
    refine ⟨⟨hdiag, hnodup, hoff⟩, fun v => ?_⟩
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, (hrow'_ker v hp).mp ?_⟩
      rw [dotInt_eq_sum]
      exact Finset.sum_eq_zero fun j hj => by rw [hzero j (Finset.mem_range.mp hj), zero_mul]
  | some c =>
    obtain ⟨hc_lt, hc_nz⟩ := firstNZ_some_spec D row' c hfn
    have hc_not_mem : c ∉ pivs.map Prod.fst := by
      intro hmem
      obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hmem
      exact hc_nz (hrow'_zeros cp hcp)
    refine ⟨⟨?_, ?_, ?_⟩, fun v => ?_⟩
    · intro cp hcp
      rcases List.mem_append.mp hcp with h1 | h2
      · obtain ⟨cp0, hcp0, rfl⟩ := List.mem_map.mp h1
        have h0 := hdiag cp0 hcp0
        refine ⟨h0.1, ?_⟩
        rw [elimRow_getElem? D row' c cp0.2 h0.1, hrow'_zeros cp0 hcp0, mul_zero, sub_zero]
        exact mul_ne_zero hc_nz h0.2
      · rw [List.mem_singleton] at h2; subst h2
        exact ⟨hc_lt, hc_nz⟩
    · rw [List.map_append, List.map_map, List.map_singleton]
      have hmap : (List.map (Prod.fst ∘ fun cp : ℕ × List ℤ => (cp.1, elimRow D row' c cp.2)) pivs) =
          pivs.map Prod.fst := by
        induction pivs with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hmap, List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton c, fun a ha b hb => by
        have hb' : b = c := List.mem_singleton.mp hb
        subst hb'
        intro heq; subst heq; exact hc_not_mem ha⟩
    · intro cp1 hcp1 cp2 hcp2 hne
      rcases List.mem_append.mp hcp1 with h1a | h1b <;>
      rcases List.mem_append.mp hcp2 with h2a | h2b
      · obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp h1a
        obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp h2a
        rw [elimRow_getElem? D row' c p1.2 (hdiag p2 hp2).1, hoff p1 hp1 p2 hp2 hne,
          hrow'_zeros p2 hp2]; ring
      · obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp h1a
        rw [List.mem_singleton] at h2b; subst h2b
        exact elimRow_self_zero D row' c p1.2 hc_lt
      · rw [List.mem_singleton] at h1b; subst h1b
        obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp h2a
        exact hrow'_zeros p2 hp2
      · rw [List.mem_singleton] at h1b h2b; subst h1b; subst h2b
        exact absurd rfl hne
    · constructor
      · rintro ⟨hp, hrowv⟩ cp hcp
        have hrow'v : dotInt D row' v = 0 := (hrow'_ker v hp).mpr hrowv
        rcases List.mem_append.mp hcp with h1 | h2
        · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h1
          rw [dotInt_elimRow, hp p0 hp0, hrow'v]; ring
        · rw [List.mem_singleton] at h2; subst h2
          exact hrow'v
      · intro hall
        have hrow'v : dotInt D row' v = 0 := hall (c, row') (List.mem_append_right _ List.mem_cons_self)
        have hp : ∀ cp ∈ pivs, dotInt D cp.2 v = 0 := by
          intro cp hcp
          have h1 := hall (cp.1, elimRow D row' c cp.2)
            (List.mem_append_left _ (List.mem_map_of_mem hcp))
          rw [dotInt_elimRow, hrow'v, mul_zero, sub_zero, mul_eq_zero] at h1
          exact h1.resolve_left hc_nz
        exact ⟨hp, (hrow'_ker v hp).mp hrow'v⟩

lemma elimMat_spec (D : ℕ) (M : List (List ℤ)) :
    PivotInv D (elimMat D M) ∧
    (∀ v : List ℤ, (∀ r ∈ M, dotInt D r v = 0) ↔ (∀ cp ∈ elimMat D M, dotInt D cp.2 v = 0)) := by
  unfold elimMat
  have hfold : ∀ (rows : List (List ℤ)) (pivs : List (ℕ × List ℤ)),
      PivotInv D pivs →
      PivotInv D (rows.foldl (elimStep D) pivs) ∧
      (∀ v : List ℤ,
        ((∀ cp ∈ pivs, dotInt D cp.2 v = 0) ∧ (∀ r ∈ rows, dotInt D r v = 0)) ↔
        (∀ cp ∈ rows.foldl (elimStep D) pivs, dotInt D cp.2 v = 0)) := by
    intro rows
    induction rows with
    | nil =>
      intro pivs hinv
      exact ⟨hinv, fun v => by simp⟩
    | cons r rs ih =>
      intro pivs hinv
      obtain ⟨hinv1, hker1⟩ := elimStep_inv D pivs r hinv
      obtain ⟨hinv2, hker2⟩ := ih (elimStep D pivs r) hinv1
      refine ⟨hinv2, fun v => ?_⟩
      rw [List.foldl_cons, ← hker2 v, ← hker1 v]
      simp [and_assoc]
  have h0 : PivotInv D [] := ⟨(fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩
  obtain ⟨hinv, hker⟩ := hfold M [] h0
  refine ⟨hinv, fun v => ?_⟩
  simpa using hker v

lemma lookupPivot_spec (pivs : List (ℕ × List ℤ)) (hnodup : (pivs.map Prod.fst).Nodup) (k : ℕ) :
    (∀ r, lookupPivot pivs k = some r → (k, r) ∈ pivs) ∧
    (lookupPivot pivs k = none → k ∉ pivs.map Prod.fst) := by
  unfold lookupPivot
  have hfold : ∀ (ps : List (ℕ × List ℤ)) (acc : Option (List ℤ)),
      (∀ r, acc = some r → (k, r) ∈ pivs) →
      (∀ cp ∈ ps, cp ∈ pivs) →
      (∀ r, ps.foldl (fun acc cp => match acc with
        | some r => some r
        | none => bif decide (cp.1 = k) then some cp.2 else none) acc = some r → (k, r) ∈ pivs) ∧
      (ps.foldl (fun acc cp => match acc with
        | some r => some r
        | none => bif decide (cp.1 = k) then some cp.2 else none) acc = none →
        acc = none ∧ k ∉ ps.map Prod.fst) := by
    intro ps
    induction ps with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, fun h => ⟨h, by simp⟩⟩
    | cons p ps ih =>
      intro acc hacc hsub
      cases acc with
      | some r0 =>
        have hconst : ∀ (qs : List (ℕ × List ℤ)),
            qs.foldl (fun acc cp => match acc with
              | some r => some r
              | none => bif decide (cp.1 = k) then some cp.2 else none) (some r0) = some r0 := by
          intro qs; induction qs with
          | nil => rfl
          | cons _ _ ihq => exact ihq
        simp only [List.foldl_cons, hconst]
        exact ⟨fun r hr => by cases hr; exact hacc r0 rfl, fun h => nomatch h⟩
      | none =>
        simp only [List.foldl_cons]
        by_cases hpk : p.1 = k
        · simp only [decide_eq_true hpk, Bool.cond_true]
          have hsub' : ∀ cp ∈ ps, cp ∈ pivs := fun cp hcp => hsub cp (List.mem_cons_of_mem p hcp)
          have hacc' : ∀ r, some p.2 = some r → (k, r) ∈ pivs := fun r hr => by
            cases hr; rw [← hpk]; exact hsub p List.mem_cons_self
          obtain ⟨h1, h2⟩ := ih (some p.2) hacc' hsub'
          exact ⟨h1, fun h => nomatch (h2 h).1⟩
        · simp only [decide_eq_false hpk, Bool.cond_false]
          have hsub' : ∀ cp ∈ ps, cp ∈ pivs := fun cp hcp => hsub cp (List.mem_cons_of_mem p hcp)
          obtain ⟨h1, h2⟩ := ih none (fun _ h => nomatch h) hsub'
          refine ⟨h1, fun h => ⟨by trivial, ?_⟩⟩
          intro hmem
          rcases List.mem_cons.mp hmem with h1' | hm
          · exact hpk h1'.symm
          · exact (h2 h).2 hm
  obtain ⟨h1, h2⟩ := hfold pivs none (fun _ h => nomatch h) (fun _ h => h)
  exact ⟨h1, fun h => (h2 h).2⟩

lemma mem_allTuples_iff (Δ : ℕ) (n : ℕ) (t : List ℕ) :
    t ∈ allTuples Δ n ↔ t.length = n ∧ ∀ r ∈ t, r < Δ := by
  induction n generalizing t with
  | zero =>
    change t ∈ [[]] ↔ t.length = 0 ∧ ∀ r ∈ t, r < Δ
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      simp
    · rintro ⟨h, _⟩
      exact List.mem_singleton.mpr (List.length_eq_zero_iff.mp h)
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨ts, hts, r, hr, rfl⟩
      obtain ⟨hlen, hall⟩ := (ih ts).mp hts
      exact ⟨by simp [hlen], fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · exact hall x hx'⟩
    · rintro ⟨hlen, hall⟩
      cases t with
      | nil => simp at hlen
      | cons r ts =>
        refine ⟨ts, (ih ts).mpr ⟨by simpa using hlen, fun x hx => hall x (List.mem_cons_of_mem r hx)⟩,
          r, hall r List.mem_cons_self, rfl⟩

/-- Main semantic theorem for `intKernelGens`:
    (1) Every generator is in the integer kernel of `M`.
    (2) Every vector `a : List ℤ` in the integer kernel of `M` is a `ℤ`-linear combination of
        `intKernelGens D M` (on coordinates `0..D-1`). -/
theorem intKernelGens_sound (D : ℕ) (M : List (List ℤ)) :
    ∀ g ∈ intKernelGens D M, ∀ r ∈ M, dotInt D r g = 0 := by
  obtain ⟨hinv, hker⟩ := elimMat_spec D M
  set pivs := elimMat D M
  set Δ := (pivs.map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod
  have hΔ_pos : 0 < Δ := by
    apply List.prod_pos
    intro x hx
    obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hx
    exact Int.natAbs_pos.mpr (hinv.1 cp hcp).2
  have hΔ_dvd : ∀ cp ∈ pivs, (cp.2[cp.1]?.getD 0).natAbs ∣ Δ := fun cp hcp =>
    List.dvd_prod (List.mem_map_of_mem hcp)
  have hvs_ker : ∀ j < D, j ∉ pivs.map Prod.fst →
      ∀ cp ∈ pivs, dotInt D cp.2 (basisVec D pivs Δ j) = 0 := by
    intro j hj hjfree cp hcp
    rw [dotInt_eq_sum]
    have hsplit : ∀ k ∈ Finset.range D,
        cp.2[k]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0 =
        if k = j then cp.2[j]?.getD 0 * (Δ : ℤ)
        else if k = cp.1 then -(Δ : ℤ) * cp.2[j]?.getD 0
        else 0 := by
      intro k hk
      have hklt : k < D := Finset.mem_range.mp hk
      unfold basisVec
      rw [List.getElem?_map, List.getElem?_range hklt]
      simp only [Option.map_some, Option.getD_some]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp only [decide_eq_false hkj, Bool.cond_false, ite_eq_right_iff.mpr (fun h => absurd h hkj)]
        cases hlk : lookupPivot pivs k with
        | none =>
          have hne : k ≠ cp.1 := by
            intro h; subst h
            exact (lookupPivot_spec pivs hinv.2.1 cp.1).2 hlk (List.mem_map_of_mem hcp)
          simp [hne]
        | some r =>
          have hkr : (k, r) ∈ pivs := (lookupPivot_spec pivs hinv.2.1 k).1 r hlk
          by_cases hkcp : k = cp.1
          · subst hkcp
            have hreq : r = cp.2 := by
              have hnodup := hinv.2.1
              have hpair : ∀ (ps : List (ℕ × List ℤ)), (ps.map Prod.fst).Nodup →
                  (cp.1, r) ∈ ps → (cp.1, cp.2) ∈ ps → r = cp.2 := by
                intro ps
                induction ps with
                | nil => intro _ h; exact nomatch h
                | cons p ps ih =>
                  intro hn h1 h2
                  rw [List.map_cons, List.nodup_cons] at hn
                  rcases List.mem_cons.mp h1 with h1' | h1' <;>
                  rcases List.mem_cons.mp h2 with h2' | h2'
                  · exact congrArg Prod.snd (h1'.trans h2'.symm)
                  · exfalso
                    have hm : cp.1 ∈ ps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h2'
                    rw [← h1'] at hn
                    exact hn.1 hm
                  · exfalso
                    have hm : cp.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨(cp.1, r), h1', rfl⟩
                    rw [← h2'] at hn
                    exact hn.1 hm
                  · exact ih hn.2 h1' h2'
              exact hpair pivs hnodup hkr hcp
            subst hreq
            simp only [↓reduceIte]
            rw [← mul_assoc, mul_negNatDivInt_eq Δ (cp.2[cp.1]?.getD 0) (hΔ_dvd cp hcp)]
          · simp only [ite_eq_right_iff.mpr (fun h => absurd h hkcp)]
            rw [hinv.2.2 cp hcp (k, r) hkr (Ne.symm hkcp), zero_mul]
    rw [Finset.sum_congr rfl hsplit]
    have hcp_lt : cp.1 < D := (hinv.1 cp hcp).1
    have hne_jcp : j ≠ cp.1 := fun h => hjfree (h ▸ List.mem_map_of_mem hcp)
    have hsum1 : ∑ k ∈ Finset.range D, (if k = j then cp.2[j]?.getD 0 * (Δ : ℤ)
        else if k = cp.1 then -(Δ : ℤ) * cp.2[j]?.getD 0 else 0) =
        cp.2[j]?.getD 0 * (Δ : ℤ) + -(Δ : ℤ) * cp.2[j]?.getD 0 := by
      have hrewrite : ∀ k ∈ Finset.range D,
          (if k = j then cp.2[j]?.getD 0 * (Δ : ℤ)
            else if k = cp.1 then -(Δ : ℤ) * cp.2[j]?.getD 0 else 0) =
          (if k = j then cp.2[j]?.getD 0 * (Δ : ℤ) else 0) +
          (if k = cp.1 then -(Δ : ℤ) * cp.2[j]?.getD 0 else 0) := by
        intro k _
        by_cases h1 : k = j
        · subst h1; simp [hne_jcp]
        · by_cases h2 : k = cp.1 <;> simp [h1, h2, hne_jcp.symm]
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr hj), if_pos (Finset.mem_range.mpr hcp_lt)]
    rw [hsum1]; ring
  intro g hg
  rw [hker g]
  unfold intKernelGens at hg
  dsimp only at hg
  rcases List.mem_append.mp hg with h1 | h2
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
    rw [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false] at hj
    refine hvs_ker j hj.1 (fun hm => ?_)
    obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hm
    exact (by simpa using hj.2 cp hcp : cp.1 ≠ cp.1) rfl
  · set vs := ((List.range D).filter fun j => !(pivs.any fun cp => decide (cp.1 = j))).map
      (basisVec D pivs Δ)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
    rw [List.mem_filter] at hw
    obtain ⟨rs, _, rfl⟩ := List.mem_map.mp hw.1
    have hdiv : ∀ k < D, Nat.mod ((linComb D rs vs)[k]?.getD 0).natAbs Δ = 0 := by
      intro k hk
      have hall := List.all_eq_true.mp hw.2
      have hlen : (linComb D rs vs).length = D := by simp [linComb]
      have hmem : (linComb D rs vs)[k]?.getD 0 ∈ linComb D rs vs := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      exact decide_eq_true_eq.mp (hall _ hmem)
    intro cp hcp
    have hΔ_ne : (Δ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
    apply mul_right_cancel₀ hΔ_ne
    rw [zero_mul, dotInt_eq_sum, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range D,
        cp.2[k]?.getD 0 * (List.map (fun z => intDivNat z Δ) (linComb D rs vs))[k]?.getD 0 * (Δ : ℤ) =
        cp.2[k]?.getD 0 * (linComb D rs vs)[k]?.getD 0 := by
      intro k hk
      have hklt : k < D := Finset.mem_range.mp hk
      have hlen : (linComb D rs vs).length = D := by simp [linComb]
      have hklen : k < (linComb D rs vs).length := by omega
      have hdiv' : Nat.mod ((linComb D rs vs)[k]).natAbs Δ = 0 := by
        have := hdiv k hklt
        rwa [List.getElem?_eq_getElem hklen, Option.getD_some] at this
      rw [List.getElem?_map, List.getElem?_eq_getElem hklen,
        Option.map_some, Option.getD_some, mul_assoc,
        intDivNat_mul_eq _ Δ hdiv', Option.getD_some]
    rw [Finset.sum_congr rfl hterm, ← dotInt_eq_sum]
    rw [dotInt_eq_sum]
    have hlin_k : ∀ k ∈ Finset.range D,
        cp.2[k]?.getD 0 * (linComb D rs vs)[k]?.getD 0 =
        ∑ i ∈ Finset.range vs.length,
          ((rs[i]?.getD 0 : ℕ) : ℤ) * (cp.2[k]?.getD 0 * (vs[i]?.getD [])[k]?.getD 0) := by
      intro k hk
      unfold linComb
      rw [List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hk), Option.map_some,
        Option.getD_some]
      have hsum_i : ∀ n : ℕ,
          ((List.range n).map fun i =>
            ((rs[i]?.getD 0 : ℕ) : ℤ) * (vs[i]?.getD [])[k]?.getD 0).sum =
          ∑ i ∈ Finset.range n, ((rs[i]?.getD 0 : ℕ) : ℤ) * (vs[i]?.getD [])[k]?.getD 0 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hsum_i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl hlin_k, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum, ← dotInt_eq_sum]
    have hilt : i < vs.length := Finset.mem_range.mp hi
    rw [List.getElem?_eq_getElem hilt, Option.getD_some]
    have hmem_vs : vs[i] ∈ vs := List.getElem_mem hilt
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem_vs
    rw [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false] at hj
    rw [← hjeq, hvs_ker j hj.1 (fun hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact (by simpa using hj.2 q hq : q.1 ≠ q.1) rfl) cp hcp, mul_zero]

/-- Completeness of `intKernelGens`: every `a : List ℤ` in the integer kernel of `M` is a
    `ℤ`-linear combination of `intKernelGens D M` on coordinates `0..D-1`. -/
theorem intKernelGens_complete (D : ℕ) (M : List (List ℤ)) (a : List ℤ)
    (ha : ∀ r ∈ M, dotInt D r a = 0) :
    ∃ cs : List (ℤ × List ℤ),
      (∀ p ∈ cs, p.2 ∈ intKernelGens D M) ∧
      ∀ k < D, a[k]?.getD 0 = (cs.map fun p => p.1 * p.2[k]?.getD 0).sum := by
  obtain ⟨hinv, hker⟩ := elimMat_spec D M
  have ha_piv : ∀ cp ∈ elimMat D M, dotInt D cp.2 a = 0 := (hker a).mp ha
  set pivs := elimMat D M
  set Δ := (pivs.map fun cp => (cp.2[cp.1]?.getD 0).natAbs).prod
  have hΔ_pos : 0 < Δ := by
    apply List.prod_pos
    intro x hx
    obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hx
    exact Int.natAbs_pos.mpr (hinv.1 cp hcp).2
  have hΔ_dvd : ∀ cp ∈ pivs, (cp.2[cp.1]?.getD 0).natAbs ∣ Δ := fun cp hcp =>
    List.dvd_prod (List.mem_map_of_mem hcp)
  set freeCols := (List.range D).filter fun j => !(pivs.any fun cp => decide (cp.1 = j))
  set vs := freeCols.map (basisVec D pivs Δ)
  have hfree_mem : ∀ j, j ∈ freeCols ↔ j < D ∧ j ∉ pivs.map Prod.fst := by
    intro j
    simp only [freeCols, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨cp, hcp, heq⟩ => h2 cp hcp heq⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun cp hcp heq => h2 ⟨cp, hcp, heq⟩⟩
  have hfree_nodup : freeCols.Nodup := List.Nodup.filter _ List.nodup_range
  -- Fundamental identity: Δ * a[k] = ∑ j ∈ freeCols, a[j] * (basisVec D pivs Δ j)[k]
  have hscale : ∀ k < D,
      (Δ : ℤ) * a[k]?.getD 0 =
        (freeCols.map fun j => a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0).sum := by
    intro k hk
    by_cases hkfree : k ∈ freeCols
    · have hsum_free : ∀ (l : List ℕ), l.Nodup → k ∈ l →
          (l.map fun j => a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0).sum =
            (Δ : ℤ) * a[k]?.getD 0 := by
        intro l
        induction l with
        | nil => intro _ h; exact nomatch h
        | cons x xs ih =>
          intro hn hmem
          rw [List.nodup_cons] at hn
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hm
          · have hzero : ∀ j ∈ xs, (basisVec D pivs Δ j)[k]?.getD 0 = 0 := by
              intro j hj
              have hne : k ≠ j := fun h => hn.1 (h ▸ hj)
              unfold basisVec
              rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
                decide_eq_false hne, Bool.cond_false]
              cases hlk : lookupPivot pivs k with
              | none => rfl
              | some r =>
                exfalso
                exact ((hfree_mem k).mp hkfree).2
                  (List.mem_map_of_mem ((lookupPivot_spec pivs hinv.2.1 k).1 r hlk))
            have hxs0 : (xs.map fun j => a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0).sum = 0 := by
              have : xs.map (fun j => a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0) =
                  xs.map (fun _ => (0 : ℤ)) :=
                List.map_congr_left fun j hj => by rw [hzero j hj, mul_zero]
              rw [this]; simp
            rw [hxs0, add_zero]
            unfold basisVec
            rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
              decide_eq_true rfl, Bool.cond_true, mul_comm]
          · have hne : k ≠ x := fun h => hn.1 (h ▸ hm)
            have hx0 : (basisVec D pivs Δ x)[k]?.getD 0 = 0 := by
              unfold basisVec
              rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
                decide_eq_false hne, Bool.cond_false]
              cases hlk : lookupPivot pivs k with
              | none => rfl
              | some r =>
                exfalso
                exact ((hfree_mem k).mp hkfree).2
                  (List.mem_map_of_mem ((lookupPivot_spec pivs hinv.2.1 k).1 r hlk))
            rw [hx0, mul_zero, zero_add, ih hn.2 hm]
      exact (hsum_free freeCols hfree_nodup hkfree).symm
    · -- k is a pivot column
      have hkpiv : k ∈ pivs.map Prod.fst := by
        by_contra hnot; exact hkfree ((hfree_mem k).mpr ⟨hk, hnot⟩)
      obtain ⟨cp, hcp, hcpk⟩ := List.mem_map.mp hkpiv
      have hlk : lookupPivot pivs k = some cp.2 := by
        cases h : lookupPivot pivs k with
        | none =>
          exfalso; exact (lookupPivot_spec pivs hinv.2.1 k).2 h (hcpk ▸ List.mem_map_of_mem hcp)
        | some r =>
          have hkr : (k, r) ∈ pivs := (lookupPivot_spec pivs hinv.2.1 k).1 r h
          have hpair : ∀ (ps : List (ℕ × List ℤ)), (ps.map Prod.fst).Nodup →
              (k, r) ∈ ps → (k, cp.2) ∈ ps → r = cp.2 := by
            intro ps; induction ps with
            | nil => intro _ h1; exact nomatch h1
            | cons p ps ih =>
              intro hn h1 h2
              rw [List.map_cons, List.nodup_cons] at hn
              rcases List.mem_cons.mp h1 with h1' | h1' <;>
              rcases List.mem_cons.mp h2 with h2' | h2'
              · exact congrArg Prod.snd (h1'.trans h2'.symm)
              · exfalso
                have hm : k ∈ ps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h2'
                have hp1 : k = p.1 := congrArg Prod.fst h1'
                rw [hp1] at hm
                exact hn.1 hm
              · exfalso
                have hm : k ∈ ps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h1'
                have hp1 : k = p.1 := congrArg Prod.fst h2'
                rw [hp1] at hm
                exact hn.1 hm
              · exact ih hn.2 h1' h2'
          rw [hpair pivs hinv.2.1 hkr (hcpk ▸ hcp)]
      have hdot := ha_piv cp hcp
      rw [dotInt_eq_sum] at hdot
      -- Multiply dotInt D cp.2 a = 0 by negNatDivInt Δ cp.2[k]
      have hmul := congrArg (fun z => negNatDivInt Δ (cp.2[k]?.getD 0) * z) hdot
      rw [mul_zero, Finset.mul_sum] at hmul
      -- Split Finset.range D into {k}, other pivots (0), and freeCols
      have hterm_k : ∀ j ∈ Finset.range D,
          negNatDivInt Δ (cp.2[k]?.getD 0) * (cp.2[j]?.getD 0 * a[j]?.getD 0) =
          if j = k then -(Δ : ℤ) * a[k]?.getD 0
          else if j ∈ freeCols then a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0
          else 0 := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          have hdvd := hcpk ▸ hΔ_dvd cp hcp
          calc
            negNatDivInt Δ (cp.2[j]?.getD 0) * (cp.2[j]?.getD 0 * a[j]?.getD 0)
              = (cp.2[j]?.getD 0 * negNatDivInt Δ (cp.2[j]?.getD 0)) * a[j]?.getD 0 := by ring
            _ = -(Δ : ℤ) * a[j]?.getD 0 := by rw [mul_negNatDivInt_eq Δ _ hdvd]
        · simp only [ite_eq_right_iff.mpr (fun h => absurd h hjk)]
          by_cases hjf : j ∈ freeCols
          · simp only [if_pos hjf]
            unfold basisVec
            rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
              decide_eq_false (Ne.symm hjk), Bool.cond_false, hlk]
            ring
          · simp only [if_neg hjf]
            have hjpiv : j ∈ pivs.map Prod.fst := by
              by_contra hnot; exact hjf ((hfree_mem j).mpr ⟨Finset.mem_range.mp hj, hnot⟩)
            obtain ⟨cp2, hcp2, hcp2j⟩ := List.mem_map.mp hjpiv
            have hne_cp : cp.1 ≠ cp2.1 := by omega
            rw [← hcp2j, hinv.2.2 cp hcp cp2 hcp2 hne_cp, zero_mul, mul_zero]
      rw [Finset.sum_congr rfl hterm_k] at hmul
      have hsplit2 : ∀ j ∈ Finset.range D,
          (if j = k then -(Δ : ℤ) * a[k]?.getD 0
            else if j ∈ freeCols then a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0 else 0) =
          (if j = k then -(Δ : ℤ) * a[k]?.getD 0 else 0) +
          (if j ∈ freeCols then a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0 else 0) := by
        intro j _
        by_cases hjk : j = k
        · subst hjk; simp [hkfree]
        · simp [hjk]
      rw [Finset.sum_congr rfl hsplit2, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr hk)] at hmul
      have hfree_sum : ∑ j ∈ Finset.range D,
          (if j ∈ freeCols then a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0 else 0) =
          (freeCols.map fun j => a[j]?.getD 0 * (basisVec D pivs Δ j)[k]?.getD 0).sum := by
        rw [← Finset.sum_filter]
        have hfs : Finset.filter (fun j => j ∈ freeCols) (Finset.range D) = freeCols.toFinset := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
          exact ⟨fun h => h.2, fun h => ⟨((hfree_mem j).mp h).1, h⟩⟩
        rw [hfs, List.sum_toFinset _ hfree_nodup]
      rw [hfree_sum] at hmul
      linarith
  -- Now split each free coordinate a[j] = Δ * q_j + r_j with 0 ≤ r_j < Δ
  let qList : List (ℤ × List ℤ) :=
    freeCols.map fun j => (Int.ediv (a[j]?.getD 0) (Δ : ℤ), basisVec D pivs Δ j)
  let rNat : List ℕ :=
    freeCols.map fun j => (Int.emod (a[j]?.getD 0) (Δ : ℤ)).toNat
  let w : List ℤ := linComb D rNat vs
  have hw_eq : ∀ k < D,
      w[k]?.getD 0 = (Δ : ℤ) * (a[k]?.getD 0 - (qList.map fun p => p.1 * p.2[k]?.getD 0).sum) := by
    intro k hk
    have hΔ_ne : (Δ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
    have hfree_len : vs.length = freeCols.length := by simp [vs]
    have hw_k : w[k]?.getD 0 =
        (freeCols.map fun j => Int.emod (a[j]?.getD 0) (Δ : ℤ) * (basisVec D pivs Δ j)[k]?.getD 0).sum := by
      unfold w linComb
      rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some, hfree_len]
      have hidx : ∀ (l : List ℕ) (f : ℕ → ℤ),
          ((List.range l.length).map fun i => f (l[i]?.getD 0)).sum = (l.map f).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
            List.sum_cons, List.map_cons, List.sum_cons]
          simp only [List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
            List.getElem?_cons_succ, ih]
      have hcongr : (List.range freeCols.length).map (fun i =>
          ((rNat[i]?.getD 0 : ℕ) : ℤ) * (vs[i]?.getD [])[k]?.getD 0) =
          (List.range freeCols.length).map (fun i =>
            Int.emod (a[freeCols[i]?.getD 0]?.getD 0) (Δ : ℤ) *
              (basisVec D pivs Δ (freeCols[i]?.getD 0))[k]?.getD 0) := by
        refine List.map_congr_left fun i hi => ?_
        have hilt : i < freeCols.length := List.mem_range.mp hi
        simp only [rNat, vs, List.getElem?_map, List.getElem?_eq_getElem hilt, Option.map_some,
          Option.getD_some]
        have hnonneg : 0 ≤ Int.emod (a[freeCols[i]]?.getD 0) (Δ : ℤ) :=
          Int.emod_nonneg _ hΔ_ne
        rw [Int.toNat_of_nonneg hnonneg]
      rw [hcongr]
      exact hidx freeCols (fun j => Int.emod (a[j]?.getD 0) (Δ : ℤ) * (basisVec D pivs Δ j)[k]?.getD 0)
    rw [hw_k, mul_sub, hscale k hk]
    have hq_sum : (Δ : ℤ) * (qList.map fun p => p.1 * p.2[k]?.getD 0).sum =
        (freeCols.map fun j => (Δ : ℤ) * Int.ediv (a[j]?.getD 0) (Δ : ℤ) *
          (basisVec D pivs Δ j)[k]?.getD 0).sum := by
      simp only [qList, List.map_map]
      have hmul_sum : ∀ (l : List ℤ), (Δ : ℤ) * l.sum = (l.map (fun z => (Δ : ℤ) * z)).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [mul_add, ih]
      rw [hmul_sum, List.map_map]
      congr 1; refine List.map_congr_left fun j _ => ?_; simp [mul_assoc]
    rw [hq_sum]
    have hsub_sum : ∀ (l : List ℕ) (f g : ℕ → ℤ),
        (l.map f).sum - (l.map g).sum = (l.map fun j => f j - g j).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith
    rw [hsub_sum]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have hdm := Int.mul_ediv_add_emod (a[j]?.getD 0) (Δ : ℤ)
    linear_combination (basisVec D pivs Δ j)[k]?.getD 0 * hdm
  let b : List ℤ := w.map fun z => intDivNat z Δ
  have hb_mem : b ∈ intKernelGens D M := by
    unfold intKernelGens
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨rNat, (mem_allTuples_iff Δ vs.length rNat).mpr ⟨by simp [rNat, vs], ?_⟩, rfl⟩, ?_⟩
    · intro r hr
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      have hlt : Int.emod (a[j]?.getD 0) (Δ : ℤ) < (Δ : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hΔ_pos)
      omega
    · rw [List.all_eq_true]
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have hlen : w.length = D := by simp [w, linComb]
      have hklt : k < D := hlen ▸ hk
      have hwk := hw_eq k hklt
      rw [List.getElem?_eq_getElem hk, Option.getD_some] at hwk
      rw [decide_eq_true_eq, hwk, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_mod_right Δ _
  refine ⟨(1, b) :: qList, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hq
    · exact hb_mem
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      unfold intKernelGens
      exact List.mem_append_left _ (List.mem_map_of_mem hj)
  · intro k hk
    rw [List.map_cons, List.sum_cons, one_mul]
    have hlen : w.length = D := by simp [w, linComb]
    have hbk : b[k]?.getD 0 = a[k]?.getD 0 - (qList.map fun p => p.1 * p.2[k]?.getD 0).sum := by
      unfold b
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
      have hwk := hw_eq k hk
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hwk
      have hΔ_ne : (Δ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
      apply mul_right_cancel₀ hΔ_ne
      rw [intDivNat_mul_eq _ Δ (by rw [hwk, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_mod_right Δ _),
        hwk, mul_comm]
    rw [hbk]
    ring

end QuinticSolAlg
