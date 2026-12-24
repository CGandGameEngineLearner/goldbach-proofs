import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex
import Conjectures.CenterManuscripts.EliminationRationalBox
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration_Poly

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

open HilbertExactEvaluation HilbertRationalCodec

def outcomeQ (k : ℕ) : ℚ :=
  Denumerable.ofNat ℚ (denseIndex k)

lemma prim_outcomeQ : Primrec outcomeQ :=
  (Primrec.ofNat ℚ).comp denseIndex_computable

lemma outcomeQ_rawCode (q : ℚ) : outcomeQ (rawCode q) = q := by
  unfold outcomeQ
  rw [← denseIndex_encode, Denumerable.ofNat_encode]

lemma value_fromCode_rawCode (q : ℚ) : value (fromCode (rawCode q)) = q := by
  simp only [value, fromCode, rawCode, Nat.unpair_pair, signedValue_encode, Rat.num_div_den]

lemma fromCode_den_ne_zero {k : ℕ} (hk : valid k) : (fromCode k).2 ≠ 0 := by
  obtain ⟨q, rfl⟩ := (valid_range k).mp hk
  simp [fromCode, rawCode]

lemma value_fromCode_eq_outcomeQ {k : ℕ} (hk : valid k) :
    value (fromCode k) = outcomeQ k := by
  obtain ⟨q, rfl⟩ := (valid_range k).mp hk
  rw [value_fromCode_rawCode, outcomeQ_rawCode]

lemma denseIndex_lt_of_lt {k₁ k₂ : ℕ} (h₁ : valid k₁) (hlt : k₁ < k₂) :
    denseIndex k₁ < denseIndex k₂ := by
  have hadd : k₂ = k₁ + (k₂ - k₁) := by omega
  have hpos : 0 < k₂ - k₁ := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  unfold denseIndex
  rw [hadd, List.range_add, List.filter_append, List.length_append, hd, List.range_succ_eq_map,
    List.map_cons, add_zero, List.filter_cons]
  simp only [decide_eq_true h₁, ↓reduceIte, List.length_cons]
  omega

lemma denseIndex_inj_on_valid {k₁ k₂ : ℕ} (h₁ : valid k₁) (h₂ : valid k₂)
    (heq : denseIndex k₁ = denseIndex k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (denseIndex_lt_of_lt h₁ hlt).ne
  · rfl
  · exact absurd heq.symm (denseIndex_lt_of_lt h₂ hgt).ne

lemma outcomeQ_inj_on_valid {k₁ k₂ : ℕ} (h₁ : valid k₁) (h₂ : valid k₂)
    (heq : outcomeQ k₁ = outcomeQ k₂) : k₁ = k₂ := by
  apply denseIndex_inj_on_valid h₁ h₂
  have hinj : Function.Injective (Denumerable.ofNat ℚ) :=
    (Denumerable.eqv ℚ).symm.injective
  exact hinj heq

lemma rawCode_le_box (q : ℚ) (b : ℕ) (ha : q.num.natAbs ≤ b) (hd : q.den ≤ b) :
    rawCode q ≤ Nat.pair (2 * b + 1) b := by
  have h1 : Equiv.intEquivNat q.num ≤ 2 * b + 1 := by
    generalize h : q.num = z at ha ⊢
    cases z with
    | ofNat t => change 2 * t ≤ 2 * b + 1; change t ≤ b at ha; omega
    | negSucc t => change 2 * t + 1 ≤ 2 * b + 1; change t + 1 ≤ b at ha; omega
  exact ((show StrictMono (fun i => Nat.pair i q.den) from fun _ _ h =>
      Nat.pair_lt_pair_left _ h).monotone h1).trans
    ((show StrictMono (Nat.pair (2 * b + 1)) from fun _ _ h =>
      Nat.pair_lt_pair_right _ h).monotone hd)

lemma computable_rawCode : Computable rawCode := by
  let encQ : ℚ → ℕ := @Encodable.encode ℚ Primcodable.toEncodable
  have hencQ : ∀ q : ℚ, encQ q = denseIndex (rawCode q) := fun q => denseIndex_encode q
  have hpred : PrimrecPred (fun t : ℚ × ℕ => valid t.2 ∧ denseIndex t.2 = encQ t.1) :=
    (valid_computable.comp Primrec.snd).and
      (Primrec.eq.comp (denseIndex_computable.comp Primrec.snd)
        (Primrec.encode.comp Primrec.fst))
  let p : ℚ → ℕ →. Bool := fun q k =>
    Part.some (decide (valid k ∧ denseIndex k = encQ q))
  have hp : Partrec₂ p := hpred.decide.to_comp.partrec.to₂
  refine (Partrec.rfind hp).of_eq_tot ?_
  intro q
  rw [Nat.mem_rfind]
  refine ⟨?_, ?_⟩
  · simp [p, rawCode_valid q, hencQ q]
  · intro m hm
    simp only [p, Part.mem_some_iff]
    rw [eq_comm, decide_eq_false_iff_not, not_and]
    intro hvm hdm
    have heq := denseIndex_inj_on_valid hvm (rawCode_valid q) (hdm.trans (hencQ q))
    omega

def fromRatF (q : ℚ) : Fraction :=
  fromCode (rawCode q)

lemma computable_fromRatF : Computable fromRatF :=
  prim_fromCode.to_comp.comp computable_rawCode

lemma fromRatF_den_ne_zero (q : ℚ) : (fromRatF q).2 ≠ 0 :=
  fromCode_den_ne_zero (rawCode_valid q)

lemma value_fromRatF (q : ℚ) : value (fromRatF q) = q :=
  value_fromCode_rawCode q

def fromOptRatF (p : Option (ℚ × ℚ)) : Option (Fraction × Fraction) :=
  p.map (fun u => (fromRatF u.1, fromRatF u.2))

lemma computable_fromOptRatF : Computable fromOptRatF := by
  have hf : Computable (fun u : ℚ × ℚ => (fromRatF u.1, fromRatF u.2)) :=
    (computable_fromRatF.comp Computable.fst).pair (computable_fromRatF.comp Computable.snd)
  have hcond : Primrec (fun t : Bool × Option (Fraction × Fraction) =>
      if t.1 = true then t.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const none)
  have hget : Computable (fun p : Option (ℚ × ℚ) =>
      some (fromRatF (p.getD (0, 0)).1, fromRatF (p.getD (0, 0)).2)) :=
    Computable.option_some.comp
      (hf.comp ((Primrec.option_getD.comp Primrec.id (Primrec.const ((0 : ℚ), (0 : ℚ)))).to_comp))
  refine (hcond.to_comp.comp (Primrec.option_isSome.to_comp.pair hget)).of_eq ?_
  intro p
  cases p <;> rfl

def negF (f : Fraction) : Fraction :=
  ((f.1.2, f.1.1), f.2)

def subF (x y : Fraction) : Fraction :=
  add x (negF y)

def invF (f : Fraction) : Fraction :=
  if f.1.1 = f.1.2 then zero
  else if f.1.2 < f.1.1 then ((f.2, 0), f.1.1 - f.1.2)
  else ((0, f.2), f.1.2 - f.1.1)

def divF (x y : Fraction) : Fraction :=
  mul x (invF y)

def fromNatF (n : ℕ) : Fraction :=
  ((n, 0), 1)

def fracEq (x y : Fraction) : Prop :=
  x.1.1 * y.2 + y.1.2 * x.2 = x.1.2 * y.2 + y.1.1 * x.2

instance (x y : Fraction) : Decidable (fracEq x y) := by
  unfold fracEq
  infer_instance

def fracZero (x : Fraction) : Prop :=
  x.1.1 = x.1.2

instance (x : Fraction) : Decidable (fracZero x) := by
  unfold fracZero
  infer_instance

lemma prim_negF : Primrec negF :=
  ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd

lemma prim_subF : Primrec₂ subF :=
  prim_add.comp₂ Primrec₂.left (prim_negF.comp₂ Primrec₂.right)

lemma prim_invF : Primrec invF :=
  Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.const zero)
    (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.pair (Primrec.const 0)).pair
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
      (((Primrec.const 0).pair Primrec.snd).pair
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))))

lemma prim_divF : Primrec₂ divF :=
  prim_mul.comp₂ Primrec₂.left (prim_invF.comp₂ Primrec₂.right)

lemma prim_fromNatF : Primrec fromNatF :=
  (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const 1)

lemma prim_fracEq : PrimrecRel fracEq :=
  Primrec.eq.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)))

lemma prim_fracZero : PrimrecPred fracZero :=
  Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)

lemma negF_den (f : Fraction) : (negF f).2 = f.2 := rfl

lemma value_negF (f : Fraction) : value (negF f) = -value f := by
  simp only [value, signedValue, negF]
  ring

lemma subF_den (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    (subF x y).2 ≠ 0 :=
  Nat.mul_ne_zero hx hy

lemma value_subF (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    value (subF x y) = value x - value y := by
  rw [subF, value_add x (negF y) hx hy, value_negF, sub_eq_add_neg]

lemma invF_den (f : Fraction) : (invF f).2 ≠ 0 := by
  unfold invF
  split_ifs with h1 h2
  · simp [zero]
  · omega
  · omega

lemma value_invF (f : Fraction) (hf : f.2 ≠ 0) :
    value (invF f) = (value f)⁻¹ := by
  have hf' : (f.2 : ℚ) ≠ 0 := by exact_mod_cast hf
  unfold invF
  split_ifs with h1 h2
  · simp only [value, signedValue, zero, h1, sub_self, zero_div, inv_zero]
  · have hsub : ((f.1.1 - f.1.2 : ℕ) : ℚ) = (f.1.1 : ℚ) - (f.1.2 : ℚ) := by
      rw [Nat.cast_sub (le_of_lt h2)]
    have hne : (f.1.1 : ℚ) - (f.1.2 : ℚ) ≠ 0 := by
      have : (f.1.2 : ℚ) < (f.1.1 : ℚ) := by exact_mod_cast h2
      linarith
    simp only [value, signedValue, Nat.cast_zero, sub_zero, hsub]
    field_simp
  · have hlt : f.1.1 < f.1.2 := by omega
    have hsub : ((f.1.2 - f.1.1 : ℕ) : ℚ) = (f.1.2 : ℚ) - (f.1.1 : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    have hne : (f.1.2 : ℚ) - (f.1.1 : ℚ) ≠ 0 := by
      have : (f.1.1 : ℚ) < (f.1.2 : ℚ) := by exact_mod_cast hlt
      linarith
    have hne' : (f.1.1 : ℚ) - (f.1.2 : ℚ) ≠ 0 := fun h => hne (by linarith)
    simp only [value, signedValue, Nat.cast_zero, zero_sub, hsub]
    field_simp
    ring

lemma divF_den (x y : Fraction) (hx : x.2 ≠ 0) : (divF x y).2 ≠ 0 :=
  Nat.mul_ne_zero hx (invF_den y)

lemma value_divF (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    value (divF x y) = value x / value y := by
  rw [divF, value_mul x (invF y) hx (invF_den y), value_invF y hy, div_eq_mul_inv]

lemma fromNatF_den (n : ℕ) : (fromNatF n).2 ≠ 0 := by simp [fromNatF]

lemma value_fromNatF (n : ℕ) : value (fromNatF n) = (n : ℚ) := by
  simp [value, signedValue, fromNatF]

lemma fracEq_iff (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    fracEq x y ↔ value x = value y := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy
  unfold fracEq value signedValue
  rw [div_eq_div_iff hx' hy']
  constructor
  · intro h
    have hq : ((x.1.1 * y.2 + y.1.2 * x.2 : ℕ) : ℚ) = ((x.1.2 * y.2 + y.1.1 * x.2 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  · intro h
    have hq : ((x.1.1 * y.2 + y.1.2 * x.2 : ℕ) : ℚ) = ((x.1.2 * y.2 + y.1.1 * x.2 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq

lemma fracZero_iff (x : Fraction) (hx : x.2 ≠ 0) :
    fracZero x ↔ value x = 0 := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  unfold fracZero value signedValue
  rw [div_eq_zero_iff]
  simp only [hx', or_false, sub_eq_zero]
  norm_cast

lemma prim_bitStep : Primrec bitStep :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    ((Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair
      (Primrec.list_cons.comp
        (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)).decide
        Primrec.snd))

lemma prim_bits : Primrec bits :=
  Primrec.snd.comp
    (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const ([] : List Bool)))
      (prim_bitStep.comp Primrec.snd).to₂)

lemma prim_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq fun p => by
    simp only [max_def]

def AllDenNZ (l : List Fraction) : Prop :=
  ∀ f ∈ l, f.2 ≠ 0

noncomputable def toPolyF (l : List Fraction) : ℚ[X] :=
  l.foldr (fun f p => C (value f) + X * p) 0

lemma coeff_toPolyF (l : List Fraction) (i : ℕ) :
    (toPolyF l).coeff i = value (l.getD i zero) := by
  induction l generalizing i with
  | nil => simp [toPolyF]
  | cons a r ih =>
    change (C (value a) + X * toPolyF r).coeff i = value ((a :: r).getD i zero)
    cases i with
    | zero =>
      simp [Polynomial.coeff_C_zero]
    | succ n =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul, ih n]
      rfl

def polyAddF (p q : List Fraction) : List Fraction :=
  (List.range (max p.length q.length)).map (fun i => add (p.getD i zero) (q.getD i zero))

def polyNegF (p : List Fraction) : List Fraction :=
  p.map negF

def polySubF (p q : List Fraction) : List Fraction :=
  polyAddF p (polyNegF q)

def polyScaleF (a : Fraction) (p : List Fraction) : List Fraction :=
  p.map (mul a)

def polyMulXF (p : List Fraction) : List Fraction :=
  zero :: p

def polyMulF (p q : List Fraction) : List Fraction :=
  p.foldr (fun a acc => polyAddF (polyScaleF a q) (polyMulXF acc)) []

def polyEvalF (p : List Fraction) (x : Fraction) : Fraction :=
  p.foldr (fun a acc => add a (mul x acc)) zero

lemma prim_polyAddF : Primrec₂ polyAddF :=
  (Primrec.list_map
    (Primrec.list_range.comp
      (prim_nat_max.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)))
    (prim_add.comp
      ((Primrec.list_getD zero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD zero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

lemma prim_polyNegF : Primrec polyNegF :=
  Primrec.list_map Primrec.id (prim_negF.comp Primrec.snd).to₂

lemma prim_polySubF : Primrec₂ polySubF :=
  prim_polyAddF.comp₂ Primrec₂.left (prim_polyNegF.comp₂ Primrec₂.right)

lemma prim_polyScaleF : Primrec₂ polyScaleF :=
  (Primrec.list_map Primrec.snd
    (prim_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma prim_polyMulXF : Primrec polyMulXF :=
  Primrec.list_cons.comp (Primrec.const zero) Primrec.id

lemma prim_polyMulF : Primrec₂ polyMulF :=
  (Primrec.list_foldr Primrec.fst (Primrec.const ([] : List Fraction))
    (prim_polyAddF.comp
      (prim_polyScaleF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (prim_polyMulXF.comp (Primrec.snd.comp Primrec.snd))).to₂).to₂

lemma prim_polyEvalF : Primrec₂ polyEvalF :=
  (Primrec.list_foldr Primrec.fst (Primrec.const zero)
    (prim_add.comp (Primrec.fst.comp Primrec.snd)
      (prim_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂).to₂

lemma getD_den_ne_zero {l : List Fraction} (hl : AllDenNZ l) (i : ℕ) :
    (l.getD i zero).2 ≠ 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    simp [zero]

lemma allDenNZ_polyAddF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    AllDenNZ (polyAddF p q) := by
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact Nat.mul_ne_zero (getD_den_ne_zero hp i) (getD_den_ne_zero hq i)

lemma toPolyF_polyAddF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    toPolyF (polyAddF p q) = toPolyF p + toPolyF q := by
  ext i
  rw [Polynomial.coeff_add, coeff_toPolyF, coeff_toPolyF, coeff_toPolyF]
  by_cases hi : i < max p.length q.length
  · have hlen : i < (polyAddF p q).length := by simp [polyAddF, hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [polyAddF, List.getElem_map, List.getElem_range]
    exact value_add _ _ (getD_den_ne_zero hp i) (getD_den_ne_zero hq i)
  · have hge : (polyAddF p q).length ≤ i := by simp [polyAddF]; omega
    have hgep : p.length ≤ i := by omega
    have hgeq : q.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hge, List.getD_eq_default _ _ hgep,
      List.getD_eq_default _ _ hgeq]
    simp

lemma allDenNZ_polyNegF {p : List Fraction} (hp : AllDenNZ p) :
    AllDenNZ (polyNegF p) := by
  intro f hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
  exact hp a ha

lemma toPolyF_polyNegF (p : List Fraction) :
    toPolyF (polyNegF p) = -toPolyF p := by
  induction p with
  | nil => simp [polyNegF, toPolyF]
  | cons a r ih =>
    simp only [polyNegF, List.map_cons, toPolyF, List.foldr_cons] at ih ⊢
    rw [ih, value_negF, map_neg]
    ring

lemma allDenNZ_polySubF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    AllDenNZ (polySubF p q) :=
  allDenNZ_polyAddF hp (allDenNZ_polyNegF hq)

lemma toPolyF_polySubF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    toPolyF (polySubF p q) = toPolyF p - toPolyF q := by
  rw [polySubF, toPolyF_polyAddF hp (allDenNZ_polyNegF hq), toPolyF_polyNegF, sub_eq_add_neg]

lemma allDenNZ_polyScaleF {a : Fraction} {p : List Fraction} (ha : a.2 ≠ 0)
    (hp : AllDenNZ p) : AllDenNZ (polyScaleF a p) := by
  intro f hf
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
  exact Nat.mul_ne_zero ha (hp b hb)

lemma toPolyF_polyScaleF {a : Fraction} {p : List Fraction} (ha : a.2 ≠ 0)
    (hp : AllDenNZ p) : toPolyF (polyScaleF a p) = C (value a) * toPolyF p := by
  induction p with
  | nil => simp [polyScaleF, toPolyF]
  | cons b r ih =>
    have hb : b.2 ≠ 0 := hp b List.mem_cons_self
    have hr : AllDenNZ r := fun f hf => hp f (List.mem_cons_of_mem b hf)
    simp only [polyScaleF, List.map_cons, toPolyF, List.foldr_cons] at ih ⊢
    rw [ih hr, value_mul a b ha hb, map_mul]
    ring

lemma allDenNZ_polyMulXF {p : List Fraction} (hp : AllDenNZ p) :
    AllDenNZ (polyMulXF p) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf'
  · simp [zero]
  · exact hp f hf'

lemma toPolyF_polyMulXF (p : List Fraction) :
    toPolyF (polyMulXF p) = X * toPolyF p := by
  simp [polyMulXF, toPolyF]

lemma allDenNZ_polyMulF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    AllDenNZ (polyMulF p q) := by
  induction p with
  | nil => intro f hf; cases hf
  | cons a r ih =>
    have ha : a.2 ≠ 0 := hp a List.mem_cons_self
    have hr : AllDenNZ r := fun f hf => hp f (List.mem_cons_of_mem a hf)
    exact allDenNZ_polyAddF (allDenNZ_polyScaleF ha hq) (allDenNZ_polyMulXF (ih hr))

lemma toPolyF_polyMulF {p q : List Fraction} (hp : AllDenNZ p) (hq : AllDenNZ q) :
    toPolyF (polyMulF p q) = toPolyF p * toPolyF q := by
  induction p with
  | nil => simp [polyMulF, toPolyF]
  | cons a r ih =>
    have ha : a.2 ≠ 0 := hp a List.mem_cons_self
    have hr : AllDenNZ r := fun f hf => hp f (List.mem_cons_of_mem a hf)
    change toPolyF (polyAddF (polyScaleF a q) (polyMulXF (polyMulF r q))) =
      (C (value a) + X * toPolyF r) * toPolyF q
    rw [toPolyF_polyAddF (allDenNZ_polyScaleF ha hq) (allDenNZ_polyMulXF (allDenNZ_polyMulF hr hq)),
      toPolyF_polyScaleF ha hq, toPolyF_polyMulXF, ih hr]
    ring

lemma polyEvalF_spec {p : List Fraction} {x : Fraction} (hp : AllDenNZ p) (hx : x.2 ≠ 0) :
    (polyEvalF p x).2 ≠ 0 ∧ value (polyEvalF p x) = (toPolyF p).eval (value x) := by
  induction p with
  | nil =>
    refine ⟨by simp [polyEvalF, zero], ?_⟩
    simp [polyEvalF, toPolyF]
  | cons a r ih =>
    have ha : a.2 ≠ 0 := hp a List.mem_cons_self
    have hr : AllDenNZ r := fun f hf => hp f (List.mem_cons_of_mem a hf)
    obtain ⟨hden, hval⟩ := ih hr
    have hmul_den : (mul x (polyEvalF r x)).2 ≠ 0 := Nat.mul_ne_zero hx hden
    refine ⟨Nat.mul_ne_zero ha hmul_den, ?_⟩
    change value (add a (mul x (polyEvalF r x))) = (C (value a) + X * toPolyF r).eval (value x)
    simp only [eval_add, eval_C, eval_mul, eval_X]
    rw [value_add a _ ha hmul_den, value_mul x _ hx hden, hval]

def doublePairF (fA fB : Fraction) (p : List Fraction × List Fraction) :
    List Fraction × List Fraction :=
  let f := p.1
  let g := p.2
  let f2 := polyMulF f f
  let g2 := polyMulF g g
  let fg := polyMulF f g
  let b4 := mul (fromNatF 2) fA
  let b6 := mul (fromNatF 4) fB
  let b8 := negF (mul fA fA)
  (polySubF
      (polySubF
        (polySubF (polyMulF f2 f2) (polyScaleF b4 (polyMulF f2 g2)))
        (polyScaleF (mul (fromNatF 2) b6) (polyMulF fg g2)))
      (polyScaleF b8 (polyMulF g2 g2)),
   polyAddF
      (polyAddF
        (polyScaleF (fromNatF 4) (polyMulF f2 fg))
        (polyScaleF (mul (fromNatF 2) b4) (polyMulF fg g2)))
      (polyScaleF b6 (polyMulF g2 g2)))

def addOnePairF (fA fB : Fraction) (p q : List Fraction × List Fraction) :
    List Fraction × List Fraction :=
  let s := polyMulF p.1 q.1
  let t := polyAddF (polyMulF p.1 q.2) (polyMulF p.2 q.1)
  let u := polyMulF p.2 q.2
  let b4 := mul (fromNatF 2) fA
  let b6 := mul (fromNatF 4) fB
  let T := polyAddF
    (polyAddF (polyScaleF (fromNatF 2) (polyMulF t s)) (polyScaleF b4 (polyMulF t u)))
    (polyScaleF b6 (polyMulF u u))
  let U := polySubF (polyMulF t t) (polyScaleF (fromNatF 4) (polyMulF s u))
  (polySubF T (polyMulXF U), U)

def ladderStepF (fA fB : Fraction)
    (st : (List Fraction × List Fraction) × (List Fraction × List Fraction)) (b : Bool) :
    (List Fraction × List Fraction) × (List Fraction × List Fraction) :=
  if b then
    (addOnePairF fA fB st.2 st.1, doublePairF fA fB st.2)
  else
    (doublePairF fA fB st.1, addOnePairF fA fB st.2 st.1)

def mulPolyListF (fA fB : Fraction) (m : ℕ) : List Fraction × List Fraction :=
  ((bits m).foldl (ladderStepF fA fB) (([one], []), ([zero, one], [one]))).1

lemma prim_doublePairF :
    Primrec (fun t : (Fraction × Fraction) × (List Fraction × List Fraction) =>
      doublePairF t.1.1 t.1.2 t.2) := by
  have hA : Primrec (fun t : (Fraction × Fraction) × (List Fraction × List Fraction) => t.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hB : Primrec (fun t : (Fraction × Fraction) × (List Fraction × List Fraction) => t.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hf : Primrec (fun t : (Fraction × Fraction) × (List Fraction × List Fraction) => t.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hg : Primrec (fun t : (Fraction × Fraction) × (List Fraction × List Fraction) => t.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hf2 := prim_polyMulF.comp hf hf
  have hg2 := prim_polyMulF.comp hg hg
  have hfg := prim_polyMulF.comp hf hg
  have hb4 := prim_mul.comp (Primrec.const (fromNatF 2)) hA
  have hb6 := prim_mul.comp (Primrec.const (fromNatF 4)) hB
  have hb8 := prim_negF.comp (prim_mul.comp hA hA)
  have hf2g2 := prim_polyMulF.comp hf2 hg2
  have hfgg2 := prim_polyMulF.comp hfg hg2
  have hg4 := prim_polyMulF.comp hg2 hg2
  have h1 := prim_polySubF.comp
    (prim_polySubF.comp
      (prim_polySubF.comp (prim_polyMulF.comp hf2 hf2) (prim_polyScaleF.comp hb4 hf2g2))
      (prim_polyScaleF.comp (prim_mul.comp (Primrec.const (fromNatF 2)) hb6) hfgg2))
    (prim_polyScaleF.comp hb8 hg4)
  have h2 := prim_polyAddF.comp
    (prim_polyAddF.comp
      (prim_polyScaleF.comp (Primrec.const (fromNatF 4)) (prim_polyMulF.comp hf2 hfg))
      (prim_polyScaleF.comp (prim_mul.comp (Primrec.const (fromNatF 2)) hb4) hfgg2))
    (prim_polyScaleF.comp hb6 hg4)
  exact h1.pair h2

lemma prim_addOnePairF :
    Primrec (fun t : (Fraction × Fraction) ×
        ((List Fraction × List Fraction) × (List Fraction × List Fraction)) =>
      addOnePairF t.1.1 t.1.2 t.2.1 t.2.2) := by
  let α := (Fraction × Fraction) ×
    ((List Fraction × List Fraction) × (List Fraction × List Fraction))
  have hA : Primrec (fun t : α => t.1.1) := Primrec.fst.comp Primrec.fst
  have hB : Primrec (fun t : α => t.1.2) := Primrec.snd.comp Primrec.fst
  have hp1 : Primrec (fun t : α => t.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hp2 : Primrec (fun t : α => t.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hq1 : Primrec (fun t : α => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq2 : Primrec (fun t : α => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hs := prim_polyMulF.comp hp1 hq1
  have ht := prim_polyAddF.comp (prim_polyMulF.comp hp1 hq2) (prim_polyMulF.comp hp2 hq1)
  have hu := prim_polyMulF.comp hp2 hq2
  have hb4 := prim_mul.comp (Primrec.const (fromNatF 2)) hA
  have hb6 := prim_mul.comp (Primrec.const (fromNatF 4)) hB
  have hT := prim_polyAddF.comp
    (prim_polyAddF.comp
      (prim_polyScaleF.comp (Primrec.const (fromNatF 2)) (prim_polyMulF.comp ht hs))
      (prim_polyScaleF.comp hb4 (prim_polyMulF.comp ht hu)))
    (prim_polyScaleF.comp hb6 (prim_polyMulF.comp hu hu))
  have hU := prim_polySubF.comp (prim_polyMulF.comp ht ht)
    (prim_polyScaleF.comp (Primrec.const (fromNatF 4)) (prim_polyMulF.comp hs hu))
  exact (prim_polySubF.comp hT (prim_polyMulXF.comp hU)).pair hU

lemma prim_mulPolyListF :
    Primrec (fun t : (Fraction × Fraction) × ℕ => mulPolyListF t.1.1 t.1.2 t.2) := by
  let St := (List Fraction × List Fraction) × (List Fraction × List Fraction)
  have hstep : Primrec₂ (fun (a : (Fraction × Fraction) × ℕ) (sb : St × Bool) =>
      ladderStepF a.1.1 a.1.2 sb.1 sb.2) := by
    have hAB : Primrec (fun t : ((Fraction × Fraction) × ℕ) × (St × Bool) => t.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hst1 : Primrec (fun t : ((Fraction × Fraction) × ℕ) × (St × Bool) => t.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hst2 : Primrec (fun t : ((Fraction × Fraction) × ℕ) × (St × Bool) => t.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hb : Primrec (fun t : ((Fraction × Fraction) × ℕ) × (St × Bool) => t.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hadd := prim_addOnePairF.comp (hAB.pair (hst2.pair hst1))
    have hd1 := prim_doublePairF.comp (hAB.pair hst1)
    have hd2 := prim_doublePairF.comp (hAB.pair hst2)
    exact (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
      (hadd.pair hd2) (hd1.pair hadd)).to₂
  exact Primrec.fst.comp
    (Primrec.list_foldl (prim_bits.comp Primrec.snd)
      (Primrec.const (([one], []), ([zero, one], [one]))) hstep)

lemma doublePairF_spec {fA fB : Fraction} (hA : fA.2 ≠ 0) (hB : fB.2 ≠ 0)
    {p : List Fraction × List Fraction} (hp1 : AllDenNZ p.1) (hp2 : AllDenNZ p.2) :
    AllDenNZ (doublePairF fA fB p).1 ∧ AllDenNZ (doublePairF fA fB p).2 ∧
    (toPolyF (doublePairF fA fB p).1, toPolyF (doublePairF fA fB p).2) =
      doublePair (shortE (value fA) (value fB)) (toPolyF p.1, toPolyF p.2) := by
  have hf2 := allDenNZ_polyMulF hp1 hp1
  have hg2 := allDenNZ_polyMulF hp2 hp2
  have hfg := allDenNZ_polyMulF hp1 hp2
  have hb4 : (mul (fromNatF 2) fA).2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 2) hA
  have hb6 : (mul (fromNatF 4) fB).2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 4) hB
  have hb8 : (negF (mul fA fA)).2 ≠ 0 := Nat.mul_ne_zero hA hA
  have h2b4 : (mul (fromNatF 2) (mul (fromNatF 2) fA)).2 ≠ 0 :=
    Nat.mul_ne_zero (fromNatF_den 2) hb4
  have h2b6 : (mul (fromNatF 2) (mul (fromNatF 4) fB)).2 ≠ 0 :=
    Nat.mul_ne_zero (fromNatF_den 2) hb6
  have hf2g2 := allDenNZ_polyMulF hf2 hg2
  have hfgg2 := allDenNZ_polyMulF hfg hg2
  have hg4 := allDenNZ_polyMulF hg2 hg2
  have ef2 : toPolyF (polyMulF p.1 p.1) = toPolyF p.1 ^ 2 := by
    rw [toPolyF_polyMulF hp1 hp1, sq]
  have eg2 : toPolyF (polyMulF p.2 p.2) = toPolyF p.2 ^ 2 := by
    rw [toPolyF_polyMulF hp2 hp2, sq]
  have efg : toPolyF (polyMulF p.1 p.2) = toPolyF p.1 * toPolyF p.2 :=
    toPolyF_polyMulF hp1 hp2
  have eb4 : value (mul (fromNatF 2) fA) = 2 * value fA := by
    rw [value_mul _ _ (fromNatF_den 2) hA, value_fromNatF]; norm_num
  have eb6 : value (mul (fromNatF 4) fB) = 4 * value fB := by
    rw [value_mul _ _ (fromNatF_den 4) hB, value_fromNatF]; norm_num
  have eb8 : value (negF (mul fA fA)) = -(value fA ^ 2) := by
    rw [value_negF, value_mul _ _ hA hA, sq]
  have e2b4 : value (mul (fromNatF 2) (mul (fromNatF 2) fA)) = 4 * value fA := by
    rw [value_mul _ _ (fromNatF_den 2) hb4, value_fromNatF, eb4]; ring
  have e2b6 : value (mul (fromNatF 2) (mul (fromNatF 4) fB)) = 8 * value fB := by
    rw [value_mul _ _ (fromNatF_den 2) hb6, value_fromNatF, eb6]; ring
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
  · exact allDenNZ_polySubF
      (allDenNZ_polySubF
        (allDenNZ_polySubF (allDenNZ_polyMulF hf2 hf2) (allDenNZ_polyScaleF hb4 hf2g2))
        (allDenNZ_polyScaleF h2b6 hfgg2))
      (allDenNZ_polyScaleF hb8 hg4)
  · exact allDenNZ_polyAddF
      (allDenNZ_polyAddF
        (allDenNZ_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hf2 hfg))
        (allDenNZ_polyScaleF h2b4 hfgg2))
      (allDenNZ_polyScaleF hb6 hg4)
  · dsimp only [doublePairF, doublePair]
    rw [toPolyF_polySubF
          (allDenNZ_polySubF
            (allDenNZ_polySubF (allDenNZ_polyMulF hf2 hf2) (allDenNZ_polyScaleF hb4 hf2g2))
            (allDenNZ_polyScaleF h2b6 hfgg2))
          (allDenNZ_polyScaleF hb8 hg4),
        toPolyF_polySubF
          (allDenNZ_polySubF (allDenNZ_polyMulF hf2 hf2) (allDenNZ_polyScaleF hb4 hf2g2))
          (allDenNZ_polyScaleF h2b6 hfgg2),
        toPolyF_polySubF (allDenNZ_polyMulF hf2 hf2) (allDenNZ_polyScaleF hb4 hf2g2),
        toPolyF_polyScaleF hb4 hf2g2, toPolyF_polyScaleF h2b6 hfgg2, toPolyF_polyScaleF hb8 hg4,
        toPolyF_polyMulF hf2 hf2, toPolyF_polyMulF hf2 hg2, toPolyF_polyMulF hfg hg2,
        toPolyF_polyMulF hg2 hg2, ef2, eg2, efg, eb4, eb8, e2b6]
    have hb4s : (shortE (value fA) (value fB)).b₄ = 2 * value fA := by
      simp [shortE, WeierstrassCurve.b₄]
    have hb6s : (shortE (value fA) (value fB)).b₆ = 4 * value fB := by
      simp [shortE, WeierstrassCurve.b₆]
    have hb8s : (shortE (value fA) (value fB)).b₈ = -(value fA ^ 2) := by
      simp [shortE, WeierstrassCurve.b₈]
    rw [hb4s, hb6s, hb8s]
    have h8 : C (2 * (4 * value fB)) = C (8 * value fB) := by congr 1; ring
    rw [h8]
    ring
  · dsimp only [doublePairF, doublePair]
    rw [toPolyF_polyAddF
          (allDenNZ_polyAddF
            (allDenNZ_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hf2 hfg))
            (allDenNZ_polyScaleF h2b4 hfgg2))
          (allDenNZ_polyScaleF hb6 hg4),
        toPolyF_polyAddF
          (allDenNZ_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hf2 hfg))
          (allDenNZ_polyScaleF h2b4 hfgg2),
        toPolyF_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hf2 hfg),
        toPolyF_polyScaleF h2b4 hfgg2, toPolyF_polyScaleF hb6 hg4,
        toPolyF_polyMulF hf2 hfg, toPolyF_polyMulF hfg hg2, toPolyF_polyMulF hg2 hg2,
        ef2, eg2, efg, e2b4, eb6, value_fromNatF]
    have hb2s : (shortE (value fA) (value fB)).b₂ = 0 := by
      simp [shortE, WeierstrassCurve.b₂]
    have hb4s : (shortE (value fA) (value fB)).b₄ = 2 * value fA := by
      simp [shortE, WeierstrassCurve.b₄]
    have hb6s : (shortE (value fA) (value fB)).b₆ = 4 * value fB := by
      simp [shortE, WeierstrassCurve.b₆]
    rw [hb2s, hb4s, hb6s]
    have h4a : C (2 * (2 * value fA)) = C (4 * value fA) := by congr 1; ring
    rw [h4a, map_zero, Nat.cast_ofNat]
    ring

lemma addOnePairF_spec {fA fB : Fraction} (hA : fA.2 ≠ 0) (hB : fB.2 ≠ 0)
    {p q : List Fraction × List Fraction}
    (hp1 : AllDenNZ p.1) (hp2 : AllDenNZ p.2) (hq1 : AllDenNZ q.1) (hq2 : AllDenNZ q.2) :
    AllDenNZ (addOnePairF fA fB p q).1 ∧ AllDenNZ (addOnePairF fA fB p q).2 ∧
    (toPolyF (addOnePairF fA fB p q).1, toPolyF (addOnePairF fA fB p q).2) =
      addOnePair (shortE (value fA) (value fB)) (toPolyF p.1, toPolyF p.2)
        (toPolyF q.1, toPolyF q.2) := by
  dsimp only [addOnePairF]
  set sF := polyMulF p.1 q.1
  set tF := polyAddF (polyMulF p.1 q.2) (polyMulF p.2 q.1)
  set uF := polyMulF p.2 q.2
  set b4F := mul (fromNatF 2) fA
  set b6F := mul (fromNatF 4) fB
  have hs : AllDenNZ sF := allDenNZ_polyMulF hp1 hq1
  have ht : AllDenNZ tF := allDenNZ_polyAddF (allDenNZ_polyMulF hp1 hq2) (allDenNZ_polyMulF hp2 hq1)
  have hu : AllDenNZ uF := allDenNZ_polyMulF hp2 hq2
  have hb4 : b4F.2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 2) hA
  have hb6 : b6F.2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 4) hB
  set TF := polyAddF
    (polyAddF (polyScaleF (fromNatF 2) (polyMulF tF sF)) (polyScaleF b4F (polyMulF tF uF)))
    (polyScaleF b6F (polyMulF uF uF))
  set UF := polySubF (polyMulF tF tF) (polyScaleF (fromNatF 4) (polyMulF sF uF))
  have hT : AllDenNZ TF := allDenNZ_polyAddF
    (allDenNZ_polyAddF
      (allDenNZ_polyScaleF (fromNatF_den 2) (allDenNZ_polyMulF ht hs))
      (allDenNZ_polyScaleF hb4 (allDenNZ_polyMulF ht hu)))
    (allDenNZ_polyScaleF hb6 (allDenNZ_polyMulF hu hu))
  have hU : AllDenNZ UF := allDenNZ_polySubF (allDenNZ_polyMulF ht ht)
    (allDenNZ_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hs hu))
  have es : toPolyF sF = toPolyF p.1 * toPolyF q.1 := toPolyF_polyMulF hp1 hq1
  have et : toPolyF tF = toPolyF p.1 * toPolyF q.2 + toPolyF p.2 * toPolyF q.1 := by
    rw [toPolyF_polyAddF (allDenNZ_polyMulF hp1 hq2) (allDenNZ_polyMulF hp2 hq1),
      toPolyF_polyMulF hp1 hq2, toPolyF_polyMulF hp2 hq1]
  have eu : toPolyF uF = toPolyF p.2 * toPolyF q.2 := toPolyF_polyMulF hp2 hq2
  have eb4 : value b4F = 2 * value fA := by
    rw [value_mul _ _ (fromNatF_den 2) hA, value_fromNatF]; norm_num
  have eb6 : value b6F = 4 * value fB := by
    rw [value_mul _ _ (fromNatF_den 4) hB, value_fromNatF]; norm_num
  have hUeq : toPolyF UF =
      (toPolyF p.1 * toPolyF q.2 + toPolyF p.2 * toPolyF q.1) ^ 2 -
        C 4 * (toPolyF p.1 * toPolyF q.1) * (toPolyF p.2 * toPolyF q.2) := by
    rw [toPolyF_polySubF (allDenNZ_polyMulF ht ht)
          (allDenNZ_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hs hu)),
        toPolyF_polyScaleF (fromNatF_den 4) (allDenNZ_polyMulF hs hu),
        toPolyF_polyMulF ht ht, toPolyF_polyMulF hs hu, es, et, eu, value_fromNatF, Nat.cast_ofNat]
    ring
  have hTeq : toPolyF TF =
      C 2 * (toPolyF p.1 * toPolyF q.2 + toPolyF p.2 * toPolyF q.1) * (toPolyF p.1 * toPolyF q.1) +
      C (shortE (value fA) (value fB)).b₂ * (toPolyF p.1 * toPolyF q.1) * (toPolyF p.2 * toPolyF q.2) +
      C (shortE (value fA) (value fB)).b₄ * (toPolyF p.1 * toPolyF q.2 + toPolyF p.2 * toPolyF q.1) *
        (toPolyF p.2 * toPolyF q.2) +
      C (shortE (value fA) (value fB)).b₆ * (toPolyF p.2 * toPolyF q.2) ^ 2 := by
    rw [toPolyF_polyAddF
          (allDenNZ_polyAddF
            (allDenNZ_polyScaleF (fromNatF_den 2) (allDenNZ_polyMulF ht hs))
            (allDenNZ_polyScaleF hb4 (allDenNZ_polyMulF ht hu)))
          (allDenNZ_polyScaleF hb6 (allDenNZ_polyMulF hu hu)),
        toPolyF_polyAddF
          (allDenNZ_polyScaleF (fromNatF_den 2) (allDenNZ_polyMulF ht hs))
          (allDenNZ_polyScaleF hb4 (allDenNZ_polyMulF ht hu)),
        toPolyF_polyScaleF (fromNatF_den 2) (allDenNZ_polyMulF ht hs),
        toPolyF_polyScaleF hb4 (allDenNZ_polyMulF ht hu),
        toPolyF_polyScaleF hb6 (allDenNZ_polyMulF hu hu),
        toPolyF_polyMulF ht hs, toPolyF_polyMulF ht hu, toPolyF_polyMulF hu hu,
        es, et, eu, eb4, eb6, value_fromNatF, Nat.cast_ofNat]
    have hb2s : (shortE (value fA) (value fB)).b₂ = 0 := by simp [shortE, WeierstrassCurve.b₂]
    have hb4s : (shortE (value fA) (value fB)).b₄ = 2 * value fA := by
      simp [shortE, WeierstrassCurve.b₄]
    have hb6s : (shortE (value fA) (value fB)).b₆ = 4 * value fB := by
      simp [shortE, WeierstrassCurve.b₆]
    rw [hb2s, hb4s, hb6s, map_zero]
    ring
  refine ⟨allDenNZ_polySubF hT (allDenNZ_polyMulXF hU), hU, Prod.ext ?_ ?_⟩
  · dsimp only [addOnePair]
    rw [toPolyF_polySubF hT (allDenNZ_polyMulXF hU), toPolyF_polyMulXF, hTeq, hUeq]
  · dsimp only [addOnePair]
    exact hUeq

lemma mulPolyListF_spec {fA fB : Fraction} (hA : fA.2 ≠ 0) (hB : fB.2 ≠ 0) (m : ℕ) :
    AllDenNZ (mulPolyListF fA fB m).1 ∧ AllDenNZ (mulPolyListF fA fB m).2 ∧
    toPolyF (mulPolyListF fA fB m).1 = phiPoly (value fA) (value fB) m ∧
    toPolyF (mulPolyListF fA fB m).2 = psiSq (value fA) (value fB) m := by
  let W := shortE (value fA) (value fB)
  have hfold : ∀ (bs : List Bool)
      (stF : (List Fraction × List Fraction) × (List Fraction × List Fraction))
      (stQ : (ℚ[X] × ℚ[X]) × (ℚ[X] × ℚ[X])),
      AllDenNZ stF.1.1 → AllDenNZ stF.1.2 → AllDenNZ stF.2.1 → AllDenNZ stF.2.2 →
      (toPolyF stF.1.1, toPolyF stF.1.2) = stQ.1 →
      (toPolyF stF.2.1, toPolyF stF.2.2) = stQ.2 →
      let rF := bs.foldl (ladderStepF fA fB) stF
      let rQ := bs.foldl (ladderStep W) stQ
      AllDenNZ rF.1.1 ∧ AllDenNZ rF.1.2 ∧
      (toPolyF rF.1.1, toPolyF rF.1.2) = rQ.1 := by
    intro bs
    induction bs with
    | nil =>
      intro stF stQ h1 h2 _ _ he1 _
      exact ⟨h1, h2, he1⟩
    | cons b bs ih =>
      intro stF stQ h1 h2 h3 h4 he1 he2
      simp only [List.foldl_cons]
      have hd1 := doublePairF_spec hA hB h1 h2
      have hd2 := doublePairF_spec hA hB h3 h4
      have hadd := addOnePairF_spec hA hB h3 h4 h1 h2
      cases b with
      | false =>
        simp only [ladderStepF, ladderStep, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ hd1.1 hd1.2.1 hadd.1 hadd.2.1
          (by rw [hd1.2.2, he1]) (by rw [hadd.2.2, he1, he2])
      | true =>
        simp only [ladderStepF, ladderStep, ↓reduceIte]
        exact ih _ _ hadd.1 hadd.2.1 hd2.1 hd2.2.1
          (by rw [hadd.2.2, he1, he2]) (by rw [hd2.2.2, he2])
  have hinit1 : AllDenNZ ([one] : List Fraction) := by
    intro f hf; simp only [List.mem_singleton] at hf; rw [hf]; simp [one]
  have hinit2 : AllDenNZ ([] : List Fraction) := by intro f hf; cases hf
  have hinit3 : AllDenNZ ([zero, one] : List Fraction) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · simp [zero]
    · rw [List.mem_singleton.mp hf']
      simp [one]
  have he1 : (toPolyF [one], toPolyF []) = (1, 0) := by simp [toPolyF]
  have he2 : (toPolyF [zero, one], toPolyF [one]) = (X, 1) := by simp [toPolyF]
  have hres := hfold (bits m) (([one], []), ([zero, one], [one])) ((1, 0), (X, 1))
    hinit1 hinit2 hinit3 hinit1 he1 he2
  exact ⟨hres.1, hres.2.1, congrArg Prod.fst hres.2.2, congrArg Prod.snd hres.2.2⟩

def denProdF (l : List Fraction) : ℕ :=
  l.foldr (fun f d => f.2 * d) 1

def polyBoxBoundF (l : List Fraction) : ℕ :=
  let D := denProdF l
  l.foldr (fun f s => (f.1.1 + f.1.2) * (D / f.2) + s) 0

lemma prim_denProdF : Primrec denProdF :=
  Primrec.list_foldr Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

lemma prim_polyBoxBoundF : Primrec polyBoxBoundF :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.nat_div.comp (prim_denProdF.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

lemma denProdF_pos {l : List Fraction} (hl : AllDenNZ l) : 0 < denProdF l := by
  induction l with
  | nil => simp [denProdF]
  | cons a r ih =>
    have ha : 0 < a.2 := Nat.pos_of_ne_zero (hl a List.mem_cons_self)
    have hr : 0 < denProdF r := ih (fun f hf => hl f (List.mem_cons_of_mem a hf))
    exact Nat.mul_pos ha hr

lemma dvd_denProdF {l : List Fraction} {f : Fraction} (hf : f ∈ l) :
    f.2 ∣ denProdF l := by
  induction l with
  | nil => cases hf
  | cons a r ih =>
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hf') _

private noncomputable def clearPolyAux (D : ℕ) (l : List Fraction) : ℤ[X] :=
  l.foldr (fun f p => C (((f.1.1 : ℤ) - (f.1.2 : ℤ)) * ((D / f.2 : ℕ) : ℤ)) + X * p) 0

lemma clearPolyAux_map (D : ℕ) (l : List Fraction)
    (hl : AllDenNZ l) (hdvd : ∀ f ∈ l, f.2 ∣ D) :
    (clearPolyAux D l).map (Int.castRingHom ℚ) = C (D : ℚ) * toPolyF l := by
  induction l with
  | nil => simp [clearPolyAux, toPolyF]
  | cons a r ih =>
    have ha : a.2 ≠ 0 := hl a List.mem_cons_self
    have ha' : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha
    have hr : AllDenNZ r := fun f hf => hl f (List.mem_cons_of_mem a hf)
    have hda : a.2 ∣ D := hdvd a List.mem_cons_self
    have hdr : ∀ f ∈ r, f.2 ∣ D := fun f hf => hdvd f (List.mem_cons_of_mem a hf)
    simp only [clearPolyAux, toPolyF, List.foldr_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X] at ih ⊢
    rw [ih hr hdr]
    have hmul : (D / a.2 : ℕ) * a.2 = D := Nat.div_mul_cancel hda
    have hcoeff : (((((a.1.1 : ℤ) - (a.1.2 : ℤ)) * ((D / a.2 : ℕ) : ℤ)) : ℤ) : ℚ) =
        (D : ℚ) * value a := by
      unfold value signedValue
      have hmulQ : ((D / a.2 : ℕ) : ℚ) * (a.2 : ℚ) = (D : ℚ) := by exact_mod_cast hmul
      rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      field_simp
      rw [mul_assoc, hmulQ]
    simp only [Int.coe_castRingHom]
    rw [hcoeff, map_mul]
    ring

lemma coeff_clearPolyAux_le (D : ℕ) (l : List Fraction) (n : ℕ) :
    ((clearPolyAux D l).coeff n).natAbs ≤
      l.foldr (fun f s => (f.1.1 + f.1.2) * (D / f.2) + s) 0 := by
  induction l generalizing n with
  | nil => simp [clearPolyAux]
  | cons a r ih =>
    simp only [clearPolyAux, List.foldr_cons]
    cases n with
    | zero =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero,
        Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : ((a.1.1 : ℤ) - (a.1.2 : ℤ)).natAbs ≤ a.1.1 + a.1.2 := by omega
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
    | succ k =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
      exact (ih k).trans (Nat.le_add_left _ _)

lemma root_bound_polyBoxBoundF {l : List Fraction} {x : ℚ}
    (hl : AllDenNZ l) (hne : toPolyF l ≠ 0) (hx : (toPolyF l).eval x = 0) :
    x.num.natAbs ≤ polyBoxBoundF l ∧ x.den ≤ polyBoxBoundF l := by
  set D := denProdF l
  set g := clearPolyAux D l
  have hDpos : 0 < D := denProdF_pos hl
  have hmap : g.map (Int.castRingHom ℚ) = C (D : ℚ) * toPolyF l :=
    clearPolyAux_map D l hl (fun _ hf => dvd_denProdF hf)
  have hgne : g ≠ 0 := by
    intro hg0
    have h0 : C (D : ℚ) * toPolyF l = 0 := by
      rw [← hmap, hg0, Polynomial.map_zero]
    rcases mul_eq_zero.mp h0 with hc | hp
    · have hD0 : (D : ℚ) = 0 := C_eq_zero.mp hc
      exact hDpos.ne' (by exact_mod_cast hD0)
    · exact hne hp
  have hgx : Polynomial.aeval x g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change (g.map (Int.castRingHom ℚ)).eval x = 0
    rw [hmap, eval_mul, eval_C, hx, mul_zero]
  obtain ⟨hnum, hden⟩ := Conjectures.CenterManuscripts.EliminationRationalBox g x hgne hgx
  exact ⟨hnum.trans (coeff_clearPolyAux_le D l g.natTrailingDegree),
    hden.trans (coeff_clearPolyAux_le D l g.natDegree)⟩

def xRootCodesF (p : List Fraction) : List ℕ :=
  let b := polyBoxBoundF p
  (List.range (Nat.pair (2 * b + 1) b + 1)).filter
    (fun k => decide (valid k ∧ fracZero (polyEvalF p (fromCode k))))

def yRootCodesF (v : Fraction) : List ℕ :=
  let b := max (v.1.1 + v.1.2) v.2
  (List.range (Nat.pair (2 * b + 1) b + 1)).filter
    (fun k => decide (valid k ∧ fracEq (mul (fromCode k) (fromCode k)) v))

def pointsFromXPolyF (fA fB : Fraction) (p : List Fraction) : List (ℕ × ℕ) :=
  (xRootCodesF p).flatMap (fun kx =>
    let fx := fromCode kx
    let v := add (add (pow fx 3) (mul fA fx)) fB
    (yRootCodesF v).map (fun ky => (kx, ky)))

lemma prim_boxLimit : Primrec (fun b : ℕ => Nat.pair (2 * b + 1) b + 1) :=
  Primrec.succ.comp
    (Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
      Primrec.id)

lemma prim_xRootCodesF : Primrec xRootCodesF := by
  have hrel : PrimrecRel (fun (k : ℕ) (p : List Fraction) =>
      valid k ∧ fracZero (polyEvalF p (fromCode k))) :=
    (valid_computable.comp Primrec.fst).and
      (prim_fracZero.comp (prim_polyEvalF.comp Primrec.snd (prim_fromCode.comp Primrec.fst)))
  exact (PrimrecRel.listFilter hrel).comp
    (Primrec.list_range.comp (prim_boxLimit.comp prim_polyBoxBoundF)) Primrec.id

lemma prim_yRootCodesF : Primrec yRootCodesF := by
  have hb : Primrec (fun v : Fraction => max (v.1.1 + v.1.2) v.2) :=
    prim_nat_max.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hrel : PrimrecRel (fun (k : ℕ) (v : Fraction) =>
      valid k ∧ fracEq (mul (fromCode k) (fromCode k)) v) :=
    (valid_computable.comp Primrec.fst).and
      (prim_fracEq.comp
        (prim_mul.comp (prim_fromCode.comp Primrec.fst) (prim_fromCode.comp Primrec.fst))
        Primrec.snd)
  exact (PrimrecRel.listFilter hrel).comp
    (Primrec.list_range.comp (prim_boxLimit.comp hb)) Primrec.id

lemma prim_pointsFromXPolyF :
    Primrec (fun t : (Fraction × Fraction) × List Fraction =>
      pointsFromXPolyF t.1.1 t.1.2 t.2) := by
  let α := (Fraction × Fraction) × List Fraction
  have hfx : Primrec (fun s : α × ℕ => fromCode s.2) := prim_fromCode.comp Primrec.snd
  have hv : Primrec (fun s : α × ℕ =>
      add (add (pow (fromCode s.2) 3) (mul s.1.1.1 (fromCode s.2))) s.1.1.2) :=
    prim_add.comp
      (prim_add.comp (prim_pow.comp hfx (Primrec.const 3))
        (prim_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hfx))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hinner : Primrec₂ (fun (a : α) (kx : ℕ) =>
      (yRootCodesF (add (add (pow (fromCode kx) 3) (mul a.1.1 (fromCode kx))) a.1.2)).map
        (fun ky => (kx, ky))) :=
    (Primrec.list_map (prim_yRootCodesF.comp hv)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  exact Primrec.list_flatMap (prim_xRootCodesF.comp Primrec.snd) hinner

lemma xRootCodesF_nodup (p : List Fraction) : (xRootCodesF p).Nodup :=
  List.nodup_range.filter _

lemma yRootCodesF_nodup (v : Fraction) : (yRootCodesF v).Nodup :=
  List.nodup_range.filter _

lemma mem_xRootCodesF_iff {p : List Fraction} (hp : AllDenNZ p) (hne : toPolyF p ≠ 0)
    (k : ℕ) : k ∈ xRootCodesF p ↔ valid k ∧ (toPolyF p).eval (outcomeQ k) = 0 := by
  unfold xRootCodesF
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hvk, hfz⟩
    refine ⟨hvk, ?_⟩
    have hden := fromCode_den_ne_zero hvk
    obtain ⟨hed, hev⟩ := polyEvalF_spec hp hden
    rw [← value_fromCode_eq_outcomeQ hvk, ← hev]
    exact (fracZero_iff _ hed).mp hfz
  · rintro ⟨hvk, heval⟩
    have hden := fromCode_den_ne_zero hvk
    obtain ⟨hed, hev⟩ := polyEvalF_spec hp hden
    have hfz : fracZero (polyEvalF p (fromCode k)) := by
      rw [fracZero_iff _ hed, hev, value_fromCode_eq_outcomeQ hvk]
      exact heval
    obtain ⟨q, rfl⟩ := (valid_range k).mp hvk
    rw [outcomeQ_rawCode] at heval
    obtain ⟨hn, hd⟩ := root_bound_polyBoxBoundF hp hne heval
    have hle := rawCode_le_box q (polyBoxBoundF p) hn hd
    exact ⟨by omega, rawCode_valid q, hfz⟩

lemma y_root_bound {v : Fraction} {y : ℚ} (hv : v.2 ≠ 0) (hy : y ^ 2 = value v) :
    y.num.natAbs ≤ max (v.1.1 + v.1.2) v.2 ∧ y.den ≤ max (v.1.1 + v.1.2) v.2 := by
  set b := max (v.1.1 + v.1.2) v.2
  set numZ : ℤ := (v.1.1 : ℤ) - (v.1.2 : ℤ)
  set g : ℤ[X] := C (v.2 : ℤ) * X ^ 2 - C numZ
  have hv' : (v.2 : ℤ) ≠ 0 := by exact_mod_cast hv
  have hvQ : (v.2 : ℚ) ≠ 0 := by exact_mod_cast hv
  have hg2 : g.coeff 2 = (v.2 : ℤ) := by
    dsimp only [g]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl,
      mul_one, Polynomial.coeff_C, ite_eq_right (by decide), sub_zero]
  have hgd : g.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le_of_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      ((Polynomial.natDegree_C _).le.trans (by omega))).trans (max_le le_rfl le_rfl)
  have hgnat : g.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hgd (by rw [hg2]; exact hv')
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hg2
    exact hv' hg2.symm
  have hglc : g.leadingCoeff = (v.2 : ℤ) := by
    rw [Polynomial.leadingCoeff, hgnat, hg2]
  have hgy : Polynomial.aeval y g = 0 := by
    simp only [g, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hy]
    unfold value signedValue
    simp only [numZ]
    push_cast
    field_simp
    ring
  obtain ⟨hnum, hden⟩ := Conjectures.CenterManuscripts.EliminationRationalBox g y hgne hgy
  have hden_le : y.den ≤ b := by
    rw [hglc, Int.natAbs_natCast] at hden
    exact hden.trans (le_max_right _ _)
  refine ⟨?_, hden_le⟩
  by_cases hnum0 : numZ = 0
  · have hveq : v.1.1 = v.1.2 := by
      have h1 : (v.1.1 : ℤ) = (v.1.2 : ℤ) := sub_eq_zero.mp hnum0
      exact Int.ofNat.inj h1
    have hv0 : value v = 0 := by
      unfold value signedValue
      simp [hveq]
    rw [hv0] at hy
    have hy0 : y = 0 := sq_eq_zero_iff.mp hy
    simp [hy0]
  · have hg0 : g.coeff 0 = -numZ := by
      dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (by decide), mul_zero, Polynomial.coeff_C, ite_eq_left rfl, zero_sub]
    have htr0 : g.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hg0]; exact neg_ne_zero.mpr hnum0))
    have htrc : g.trailingCoeff.natAbs = numZ.natAbs := by
      rw [Polynomial.trailingCoeff, htr0, hg0, Int.natAbs_neg]
    rw [htrc] at hnum
    have hna : numZ.natAbs ≤ v.1.1 + v.1.2 := by dsimp [numZ]; omega
    exact hnum.trans (hna.trans (le_max_left _ _))

lemma mem_yRootCodesF_iff {v : Fraction} (hv : v.2 ≠ 0) (k : ℕ) :
    k ∈ yRootCodesF v ↔ valid k ∧ (outcomeQ k) ^ 2 = value v := by
  unfold yRootCodesF
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hvk, hfe⟩
    refine ⟨hvk, ?_⟩
    have hden := fromCode_den_ne_zero hvk
    have hsq := (fracEq_iff _ v (Nat.mul_ne_zero hden hden) hv).mp hfe
    rw [value_mul _ _ hden hden, value_fromCode_eq_outcomeQ hvk, ← sq] at hsq
    exact hsq
  · rintro ⟨hvk, hsq⟩
    have hden := fromCode_den_ne_zero hvk
    have hfe : fracEq (mul (fromCode k) (fromCode k)) v := by
      rw [fracEq_iff _ v (Nat.mul_ne_zero hden hden) hv, value_mul _ _ hden hden,
        value_fromCode_eq_outcomeQ hvk, ← sq]
      exact hsq
    obtain ⟨y, rfl⟩ := (valid_range k).mp hvk
    rw [outcomeQ_rawCode] at hsq
    obtain ⟨hn, hd⟩ := y_root_bound hv hsq
    have hle := rawCode_le_box y (max (v.1.1 + v.1.2) v.2) hn hd
    exact ⟨by omega, rawCode_valid y, hfe⟩

lemma pointsFromXPolyF_valid (fA fB : Fraction) (p : List Fraction)
    {u : ℕ × ℕ} (hu : u ∈ pointsFromXPolyF fA fB p) : valid u.1 ∧ valid u.2 := by
  unfold pointsFromXPolyF at hu
  rw [List.mem_flatMap] at hu
  obtain ⟨kx, hkx, hky⟩ := hu
  rw [List.mem_map] at hky
  obtain ⟨ky, hky', heq⟩ := hky
  subst heq
  unfold xRootCodesF at hkx
  unfold yRootCodesF at hky'
  exact ⟨(of_decide_eq_true (List.mem_filter.mp hkx).2).1,
    (of_decide_eq_true (List.mem_filter.mp hky').2).1⟩

lemma pointsFromXPolyF_nodup (fA fB : Fraction) (p : List Fraction) :
    (pointsFromXPolyF fA fB p).Nodup := by
  unfold pointsFromXPolyF
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro kx _
    exact (yRootCodesF_nodup _).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine (xRootCodesF_nodup p).pairwise_of_forall_ne ?_
    intro kx₁ _ kx₂ _ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hu₂
    exact hne (Prod.mk.inj heq).1.symm

lemma pointsFromXPolyF_map_nodup (fA fB : Fraction) (p : List Fraction) :
    ((pointsFromXPolyF fA fB p).map (fun u => (outcomeQ u.1, outcomeQ u.2))).Nodup := by
  refine (pointsFromXPolyF_nodup fA fB p).map_on ?_
  intro u₁ hu₁ u₂ hu₂ heq
  have hv₁ := pointsFromXPolyF_valid fA fB p hu₁
  have hv₂ := pointsFromXPolyF_valid fA fB p hu₂
  exact Prod.ext
    (outcomeQ_inj_on_valid hv₁.1 hv₂.1 (Prod.mk.inj heq).1)
    (outcomeQ_inj_on_valid hv₁.2 hv₂.2 (Prod.mk.inj heq).2)

lemma mem_pointsFromXPolyF_iff {fA fB : Fraction} {p : List Fraction}
    (hA : fA.2 ≠ 0) (hB : fB.2 ≠ 0) (hp : AllDenNZ p) (hne : toPolyF p ≠ 0)
    (u : ℕ × ℕ) :
    u ∈ pointsFromXPolyF fA fB p ↔
      valid u.1 ∧ valid u.2 ∧
      (toPolyF p).eval (outcomeQ u.1) = 0 ∧
      (outcomeQ u.2) ^ 2 = (outcomeQ u.1) ^ 3 + value fA * outcomeQ u.1 + value fB := by
  unfold pointsFromXPolyF
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨kx, hkx, hky⟩
    rw [List.mem_map] at hky
    obtain ⟨ky, hky', rfl⟩ := hky
    obtain ⟨hvkx, hpe⟩ := (mem_xRootCodesF_iff hp hne kx).mp hkx
    have hfx_den := fromCode_den_ne_zero hvkx
    obtain ⟨hp3d, hp3v⟩ := pow_spec (fromCode kx) hfx_den 3
    have hmd : (mul fA (fromCode kx)).2 ≠ 0 := Nat.mul_ne_zero hA hfx_den
    have had : (add (pow (fromCode kx) 3) (mul fA (fromCode kx))).2 ≠ 0 :=
      Nat.mul_ne_zero hp3d hmd
    have hvd : (add (add (pow (fromCode kx) 3) (mul fA (fromCode kx))) fB).2 ≠ 0 :=
      Nat.mul_ne_zero had hB
    obtain ⟨hvky, hye⟩ := (mem_yRootCodesF_iff hvd ky).mp hky'
    rw [value_add _ _ had hB, value_add _ _ hp3d hmd, hp3v, value_mul _ _ hA hfx_den,
      value_fromCode_eq_outcomeQ hvkx] at hye
    exact ⟨hvkx, hvky, hpe, hye⟩
  · rintro ⟨hvkx, hvky, hpe, hye⟩
    have hfx_den := fromCode_den_ne_zero hvkx
    obtain ⟨hp3d, hp3v⟩ := pow_spec (fromCode u.1) hfx_den 3
    have hmd : (mul fA (fromCode u.1)).2 ≠ 0 := Nat.mul_ne_zero hA hfx_den
    have had : (add (pow (fromCode u.1) 3) (mul fA (fromCode u.1))).2 ≠ 0 :=
      Nat.mul_ne_zero hp3d hmd
    have hvd : (add (add (pow (fromCode u.1) 3) (mul fA (fromCode u.1))) fB).2 ≠ 0 :=
      Nat.mul_ne_zero had hB
    refine ⟨u.1, (mem_xRootCodesF_iff hp hne u.1).mpr ⟨hvkx, hpe⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨u.2, (mem_yRootCodesF_iff hvd u.2).mpr ⟨hvky, ?_⟩, rfl⟩
    rw [value_add _ _ had hB, value_add _ _ hp3d hmd, hp3v, value_mul _ _ hA hfx_den,
      value_fromCode_eq_outcomeQ hvkx]
    exact hye

def negPtF : Option (Fraction × Fraction) → Option (Fraction × Fraction)
  | none => none
  | some (x, y) => some (x, negF y)

def addPtF (fA : Fraction) :
    Option (Fraction × Fraction) → Option (Fraction × Fraction) → Option (Fraction × Fraction)
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if decide (fracEq x₁ x₂ ∧ fracEq y₁ (negF y₂)) then
      none
    else
      let ℓ :=
        if decide (fracEq x₁ x₂) then
          divF (add (mul (fromNatF 3) (mul x₁ x₁)) fA) (mul (fromNatF 2) y₁)
        else
          divF (subF y₁ y₂) (subF x₁ x₂)
      let x₃ := subF (subF (mul ℓ ℓ) x₁) x₂
      let y₃ := negF (add (mul ℓ (subF x₃ x₁)) y₁)
      some (x₃, y₃)

def subPtF (fA : Fraction) (P Q : Option (Fraction × Fraction)) : Option (Fraction × Fraction) :=
  addPtF fA P (negPtF Q)

def nsmulPtF (fA : Fraction) (m : ℕ) (P : Option (Fraction × Fraction)) :
    Option (Fraction × Fraction) :=
  (addPtF fA P)^[m] none

def ptFValid : Option (Fraction × Fraction) → Prop
  | none => True
  | some (x, y) => x.2 ≠ 0 ∧ y.2 ≠ 0

def ptFValue : Option (Fraction × Fraction) → Option (ℚ × ℚ)
  | none => none
  | some (x, y) => some (value x, value y)

lemma prim_negPtF : Primrec negPtF :=
  (Primrec.option_map₁ (Primrec.fst.pair (prim_negF.comp Primrec.snd))).of_eq fun p => by
    cases p with
    | none => rfl
    | some u => rfl

lemma prim_addPtF :
    Primrec (fun t : Fraction × Option (Fraction × Fraction) × Option (Fraction × Fraction) =>
      addPtF t.1 t.2.1 t.2.2) := by
  let α := Fraction × Option (Fraction × Fraction) × Option (Fraction × Fraction)
  have hsome : Primrec (fun s : (Fraction × (Fraction × Fraction)) × (Fraction × Fraction) =>
      let fA := s.1.1
      let x₁ := s.1.2.1
      let y₁ := s.1.2.2
      let x₂ := s.2.1
      let y₂ := s.2.2
      if decide (fracEq x₁ x₂ ∧ fracEq y₁ (negF y₂)) then
        (none : Option (Fraction × Fraction))
      else
        let ℓ :=
          if decide (fracEq x₁ x₂) then
            divF (add (mul (fromNatF 3) (mul x₁ x₁)) fA) (mul (fromNatF 2) y₁)
          else
            divF (subF y₁ y₂) (subF x₁ x₂)
        let x₃ := subF (subF (mul ℓ ℓ) x₁) x₂
        let y₃ := negF (add (mul ℓ (subF x₃ x₁)) y₁)
        some (x₃, y₃)) := by
    let β := (Fraction × (Fraction × Fraction)) × (Fraction × Fraction)
    have hfA : Primrec (fun s : β => s.1.1) := Primrec.fst.comp Primrec.fst
    have hx₁ : Primrec (fun s : β => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hy₁ : Primrec (fun s : β => s.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hx₂ : Primrec (fun s : β => s.2.1) := Primrec.fst.comp Primrec.snd
    have hy₂ : Primrec (fun s : β => s.2.2) := Primrec.snd.comp Primrec.snd
    have hxeq : PrimrecPred (fun s : β => fracEq s.1.2.1 s.2.1) := prim_fracEq.comp hx₁ hx₂
    have hcond : PrimrecPred (fun s : β => fracEq s.1.2.1 s.2.1 ∧ fracEq s.1.2.2 (negF s.2.2)) :=
      hxeq.and (prim_fracEq.comp hy₁ (prim_negF.comp hy₂))
    have htan := prim_divF.comp
      (prim_add.comp (prim_mul.comp (Primrec.const (fromNatF 3)) (prim_mul.comp hx₁ hx₁)) hfA)
      (prim_mul.comp (Primrec.const (fromNatF 2)) hy₁)
    have hsec := prim_divF.comp (prim_subF.comp hy₁ hy₂) (prim_subF.comp hx₁ hx₂)
    have hslope := Primrec.ite hxeq htan hsec
    have hx₃ := prim_subF.comp (prim_subF.comp (prim_mul.comp hslope hslope) hx₁) hx₂
    have hy₃ := prim_negF.comp (prim_add.comp (prim_mul.comp hslope (prim_subF.comp hx₃ hx₁)) hy₁)
    exact (Primrec.ite hcond (Primrec.const none) (Primrec.option_some.comp (hx₃.pair hy₃))).of_eq
      fun s => by simp only [decide_eq_true_eq]
  have hinner : Primrec₂ (fun (t : α) (u₁ : Fraction × Fraction) =>
      Option.casesOn (motive := fun _ => Option (Fraction × Fraction)) t.2.2 (some u₁)
        (fun u₂ => addPtF t.1 (some u₁) (some u₂))) := by
    have hstep : Primrec (fun p : α × (Fraction × Fraction) =>
        Option.casesOn (motive := fun _ => Option (Fraction × Fraction)) p.1.2.2 (some p.2)
          (fun u₂ => addPtF p.1.1 (some p.2) (some u₂))) :=
      Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd)
        (hsome.comp
          (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
    exact hstep.to₂
  have h1 : Primrec (fun t : α =>
      Option.casesOn (motive := fun _ => Option (Fraction × Fraction)) t.2.1 t.2.2
        (fun u₁ => Option.casesOn (motive := fun _ => Option (Fraction × Fraction)) t.2.2 (some u₁)
          (fun u₂ => addPtF t.1 (some u₁) (some u₂)))) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) hinner
  exact h1.of_eq fun t => by
    rcases t with ⟨fA, P, Q⟩
    cases P <;> cases Q <;> rfl

lemma prim_subPtF :
    Primrec (fun t : Fraction × Option (Fraction × Fraction) × Option (Fraction × Fraction) =>
      subPtF t.1 t.2.1 t.2.2) :=
  prim_addPtF.comp
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (prim_negPtF.comp (Primrec.snd.comp Primrec.snd))))

lemma prim_nsmulPtF :
    Primrec (fun t : Fraction × ℕ × Option (Fraction × Fraction) => nsmulPtF t.1 t.2.1 t.2.2) :=
  Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) (Primrec.const none)
    (prim_addPtF.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂

lemma negPtF_spec {A B : ℚ} {P : (shortE A B).toAffine.Point}
    {pF : Option (Fraction × Fraction)} (hv : ptFValid pF) (hval : ptFValue pF = toOpt P) :
    ptFValid (negPtF pF) ∧ ptFValue (negPtF pF) = toOpt (-P) := by
  cases pF with
  | none =>
    cases P with
    | zero => exact ⟨trivial, rfl⟩
    | some _ _ _ => simp [ptFValue, toOpt] at hval
  | some u =>
    rcases u with ⟨x, y⟩
    cases P with
    | zero => simp [ptFValue, toOpt] at hval
    | some x' y' h' =>
      simp only [ptFValue, toOpt, Option.some.injEq, Prod.mk.injEq] at hval
      rcases hval with ⟨rfl, rfl⟩
      refine ⟨hv, ?_⟩
      rw [Point.neg_some]
      simp [negPtF, ptFValue, toOpt, shortE, value_negF]

lemma addPtF_spec {A B : ℚ} {fA : Fraction} (hfA : fA.2 ≠ 0) (hvA : value fA = A)
    {P Q : (shortE A B).toAffine.Point} {pF qF : Option (Fraction × Fraction)}
    (hpv : ptFValid pF) (hqv : ptFValid qF)
    (hpval : ptFValue pF = toOpt P) (hqval : ptFValue qF = toOpt Q) :
    ptFValid (addPtF fA pF qF) ∧ ptFValue (addPtF fA pF qF) = toOpt (P + Q) := by
  cases pF with
  | none =>
    cases P with
    | zero => simpa [addPtF, ← Point.zero_def] using ⟨hqv, hqval⟩
    | some _ _ _ => simp [ptFValue, toOpt] at hpval
  | some u₁ =>
    cases qF with
    | none =>
      cases Q with
      | zero => simpa [addPtF, ← Point.zero_def] using ⟨hpv, hpval⟩
      | some _ _ _ => simp [ptFValue, toOpt] at hqval
    | some u₂ =>
      rcases u₁ with ⟨x₁, y₁⟩
      rcases u₂ with ⟨x₂, y₂⟩
      rcases hpv with ⟨hx₁, hy₁⟩
      rcases hqv with ⟨hx₂, hy₂⟩
      cases P with
      | zero => simp [ptFValue, toOpt] at hpval
      | some xp yp hp =>
        cases Q with
        | zero => simp [ptFValue, toOpt] at hqval
        | some xq yq hq =>
          simp only [ptFValue, toOpt, Option.some.injEq, Prod.mk.injEq] at hpval hqval
          rcases hpval with ⟨hvx₁, hvy₁⟩
          rcases hqval with ⟨hvx₂, hvy₂⟩
          subst hvx₁ hvy₁ hvx₂ hvy₂
          have hneg : (shortE A B).toAffine.negY (value x₂) (value y₂) = -value y₂ := by
            simp [shortE]
          have hcond : (fracEq x₁ x₂ ∧ fracEq y₁ (negF y₂)) ↔
              (value x₁ = value x₂ ∧ value y₁ = (shortE A B).toAffine.negY (value x₂) (value y₂)) := by
            rw [fracEq_iff x₁ x₂ hx₁ hx₂, fracEq_iff y₁ (negF y₂) hy₁ hy₂, value_negF, hneg]
          dsimp only [addPtF]
          by_cases hxy : fracEq x₁ x₂ ∧ fracEq y₁ (negF y₂)
          · have hxy' := hcond.mp hxy
            simp only [decide_eq_true hxy, ↓reduceIte]
            rw [Point.add_of_Y_eq hxy'.1 hxy'.2]
            exact ⟨trivial, rfl⟩
          · have hxy' : ¬(value x₁ = value x₂ ∧
                value y₁ = (shortE A B).toAffine.negY (value x₂) (value y₂)) :=
              fun h => hxy (hcond.mpr h)
            simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte]
            set ℓF := if decide (fracEq x₁ x₂) then
                divF (add (mul (fromNatF 3) (mul x₁ x₁)) fA) (mul (fromNatF 2) y₁)
              else
                divF (subF y₁ y₂) (subF x₁ x₂)
            have hℓd : ℓF.2 ≠ 0 := by
              dsimp only [ℓF]
              split_ifs
              · exact divF_den _ _ (Nat.mul_ne_zero (Nat.mul_ne_zero (fromNatF_den 3)
                  (Nat.mul_ne_zero hx₁ hx₁)) hfA)
              · exact divF_den _ _ (subF_den y₁ y₂ hy₁ hy₂)
            have hℓv : value ℓF = (shortE A B).toAffine.slope (value x₁) (value x₂)
                (value y₁) (value y₂) := by
              dsimp only [ℓF]
              by_cases hxeq : fracEq x₁ x₂
              · have hx' : value x₁ = value x₂ := (fracEq_iff x₁ x₂ hx₁ hx₂).mp hxeq
                have hy' : value y₁ ≠ (shortE A B).toAffine.negY (value x₂) (value y₂) :=
                  fun hy => hxy' ⟨hx', hy⟩
                simp only [decide_eq_true hxeq, ↓reduceIte]
                rw [WeierstrassCurve.Affine.slope_of_Y_ne hx' hy',
                  value_divF _ _
                    (Nat.mul_ne_zero (Nat.mul_ne_zero (fromNatF_den 3) (Nat.mul_ne_zero hx₁ hx₁)) hfA)
                    (Nat.mul_ne_zero (fromNatF_den 2) hy₁),
                  value_add _ _ (Nat.mul_ne_zero (fromNatF_den 3) (Nat.mul_ne_zero hx₁ hx₁)) hfA,
                  value_mul _ _ (fromNatF_den 3) (Nat.mul_ne_zero hx₁ hx₁),
                  value_mul _ _ hx₁ hx₁, value_mul _ _ (fromNatF_den 2) hy₁,
                  value_fromNatF, value_fromNatF, hvA]
                simp only [shortE, WeierstrassCurve.Affine.negY, zero_mul, mul_zero, add_zero,
                  sub_zero]
                ring
              · have hx' : value x₁ ≠ value x₂ :=
                  fun hx => hxeq ((fracEq_iff x₁ x₂ hx₁ hx₂).mpr hx)
                simp only [decide_eq_false hxeq, Bool.false_eq_true, ↓reduceIte]
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx',
                  value_divF _ _ (subF_den y₁ y₂ hy₁ hy₂) (subF_den x₁ x₂ hx₁ hx₂),
                  value_subF y₁ y₂ hy₁ hy₂, value_subF x₁ x₂ hx₁ hx₂]
            have hx₃d : (subF (subF (mul ℓF ℓF) x₁) x₂).2 ≠ 0 :=
              subF_den _ _ (subF_den _ _ (Nat.mul_ne_zero hℓd hℓd) hx₁) hx₂
            have hy₃d : (negF (add (mul ℓF (subF (subF (subF (mul ℓF ℓF) x₁) x₂) x₁)) y₁)).2 ≠ 0 :=
              Nat.mul_ne_zero (Nat.mul_ne_zero hℓd (subF_den _ _ hx₃d hx₁)) hy₁
            refine ⟨⟨hx₃d, hy₃d⟩, ?_⟩
            rw [Point.add_some hxy']
            simp only [ptFValue, toOpt, Option.some.injEq, Prod.mk.injEq]
            have hx₃v : value (subF (subF (mul ℓF ℓF) x₁) x₂) =
                (shortE A B).toAffine.addX (value x₁) (value x₂)
                  ((shortE A B).toAffine.slope (value x₁) (value x₂) (value y₁) (value y₂)) := by
              rw [value_subF _ _ (subF_den _ _ (Nat.mul_ne_zero hℓd hℓd) hx₁) hx₂,
                value_subF _ _ (Nat.mul_ne_zero hℓd hℓd) hx₁,
                value_mul _ _ hℓd hℓd, hℓv]
              simp only [WeierstrassCurve.Affine.addX, shortE, zero_mul, add_zero, sub_zero]
              ring
            refine ⟨hx₃v, ?_⟩
            rw [value_negF,
              value_add _ _ (Nat.mul_ne_zero hℓd (subF_den _ _ hx₃d hx₁)) hy₁,
              value_mul _ _ hℓd (subF_den _ _ hx₃d hx₁),
              value_subF _ _ hx₃d hx₁, hℓv, hx₃v]
            simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, shortE, zero_mul, sub_zero]

lemma subPtF_spec {A B : ℚ} {fA : Fraction} (hfA : fA.2 ≠ 0) (hvA : value fA = A)
    {P Q : (shortE A B).toAffine.Point} {pF qF : Option (Fraction × Fraction)}
    (hpv : ptFValid pF) (hqv : ptFValid qF)
    (hpval : ptFValue pF = toOpt P) (hqval : ptFValue qF = toOpt Q) :
    ptFValid (subPtF fA pF qF) ∧ ptFValue (subPtF fA pF qF) = toOpt (P - Q) := by
  obtain ⟨hnv, hnval⟩ := negPtF_spec hqv hqval
  rw [sub_eq_add_neg]
  exact addPtF_spec hfA hvA hpv hnv hpval hnval

lemma nsmulPtF_spec {A B : ℚ} {fA : Fraction} (hfA : fA.2 ≠ 0) (hvA : value fA = A)
    (m : ℕ) {P : (shortE A B).toAffine.Point} {pF : Option (Fraction × Fraction)}
    (hpv : ptFValid pF) (hpval : ptFValue pF = toOpt P) :
    ptFValid (nsmulPtF fA m pF) ∧ ptFValue (nsmulPtF fA m pF) = toOpt (m • P) := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    unfold nsmulPtF at ih ⊢
    rw [Function.iterate_succ_apply', succ_nsmul']
    exact addPtF_spec hfA hvA hpv ih.1 hpval ih.2


end Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
