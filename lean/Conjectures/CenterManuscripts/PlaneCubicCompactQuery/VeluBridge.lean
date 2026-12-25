import Mathlib
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.VeluStrip
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.VeluWitnesses
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

/-!
# VeluBridge

Computable rational Vélu isogeny bridge connecting `VeluStrip` / `VeluWitnesses`
to `WeierstrassCurve ℚ`, `NagellLutz.shortTorsionList`, and the `HilbertOneQueryList`
degree-`≤ 51` existence query emitter.
-/

namespace VeluBridge

open VeluStrip
open WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneCandidateTables

/-! ## Section 1: Basic `shortCurve` / `NagellLutz` Compatibility -/

lemma velu_curve_eq_def (A B : ℚ) :
    VeluStrip.shortCurve A B = (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ) := rfl

lemma velu_curve_eq_nagellLutz (A B : ℚ) :
    VeluStrip.shortCurve A B = NagellLutz.shortCurve A B := rfl

lemma shortDisc_ne_zero_iff_isElliptic (A B : ℚ) :
    VeluStrip.shortDisc A B ≠ 0 ↔ (VeluStrip.shortCurve A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, VeluStrip.shortCurve_Δ]

lemma shortDisc_ne_zero_iff_poly (A B : ℚ) :
    VeluStrip.shortDisc A B ≠ 0 ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  rw [shortDisc_ne_zero_iff_isElliptic, velu_curve_eq_nagellLutz,
    NagellLutz.shortCurve_isElliptic_iff]

lemma velu_quotient_isElliptic {A B : ℚ} (G : VeluKernel A B)
    (hE : (VeluStrip.shortCurve A B).IsElliptic) :
    (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).IsElliptic :=
  (shortDisc_ne_zero_iff_isElliptic _ _).mp
    (velu_disc_ne_zero G ((shortDisc_ne_zero_iff_isElliptic A B).mpr hE))

lemma velu_strip_odd_torsion_isElliptic {A B : ℚ}
    (hE : (VeluStrip.shortCurve A B).IsElliptic)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) (p : ℕ) (hp : Odd p) (hpP : p • P = 0) :
    ∃ G : VeluKernel A B,
      (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).IsElliptic ∧
      (G.pos.image Prod.fst).card ≤ p - 1 ∧
      ∀ x y : ℚ, shortEq A B x y → (∀ Q ∈ G.pos, x ≠ Q.1) →
        shortEq (veluA A G.pos) (veluB A B G.pos) (veluX A G.pos x) (veluY A G.pos x y) := by
  obtain ⟨G, hΔ', hcard, hon⟩ :=
    velu_strip_odd_torsion ((shortDisc_ne_zero_iff_isElliptic A B).mpr hE) P p hp hpP
  exact ⟨G, (shortDisc_ne_zero_iff_isElliptic _ _).mp hΔ', hcard, hon⟩

/-! ## Section 2: Computable Rational Field Arithmetic & List Combinators -/

section RatComputable

lemma pRatOfInt : Primrec (fun z : ℤ => (z : ℚ)) := by
  refine (NagellLutz.pMkRatDiv.comp Primrec.id (Primrec.const 1)).of_eq fun z => ?_
  dsimp only [id]
  rw [NagellLutz.mkRatDiv_eq_div z (by decide : 0 < 1)]
  simp

lemma pRatOfNat : Primrec (fun n : ℕ => (n : ℚ)) :=
  (pRatOfInt.comp NagellLutz.pIntOfNat).of_eq fun n => by simp

lemma cRatNeg : Computable (Neg.neg : ℚ → ℚ) := by
  refine (NagellLutz.pMkRatDiv.to_comp.comp
    (NagellLutz.pIntNeg.to_comp.comp NagellLutz.cRatNum)
    NagellLutz.cRatDen).of_eq fun a => ?_
  rw [NagellLutz.mkRatDiv_eq_div _ a.pos]; push_cast
  rw [neg_div, Rat.num_div_den]

lemma cRatAdd : Computable₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  have han : Computable (fun p : ℚ × ℚ => p.1.num) := NagellLutz.cRatNum.comp Computable.fst
  have hbn : Computable (fun p : ℚ × ℚ => p.2.num) := NagellLutz.cRatNum.comp Computable.snd
  have had : Computable (fun p : ℚ × ℚ => p.1.den) := NagellLutz.cRatDen.comp Computable.fst
  have hbd : Computable (fun p : ℚ × ℚ => p.2.den) := NagellLutz.cRatDen.comp Computable.snd
  have h1 : Computable (fun p : ℚ × ℚ => p.1.num * Int.ofNat p.2.den) :=
    NagellLutz.pIntMul.to_comp.comp han (NagellLutz.pIntOfNat.to_comp.comp hbd)
  have h2 : Computable (fun p : ℚ × ℚ => p.2.num * Int.ofNat p.1.den) :=
    NagellLutz.pIntMul.to_comp.comp hbn (NagellLutz.pIntOfNat.to_comp.comp had)
  have hnum : Computable (fun p : ℚ × ℚ =>
      p.1.num * Int.ofNat p.2.den + p.2.num * Int.ofNat p.1.den) :=
    NagellLutz.pIntAdd.to_comp.comp h1 h2
  have hden : Computable (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    Primrec.nat_mul.to_comp.comp had hbd
  refine (NagellLutz.pMkRatDiv.to_comp.comp hnum hden).of_eq fun p => ?_
  rw [NagellLutz.mkRatDiv_eq_div _ (Nat.mul_pos p.1.pos p.2.pos)]
  have ha : (p.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.den_nz
  have hb : (p.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.den_nz
  conv_rhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den p.2]
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [ha, hb]

lemma cRatSub : Computable₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (cRatAdd.comp Computable.fst (cRatNeg.comp Computable.snd)).of_eq fun p =>
    (sub_eq_add_neg p.1 p.2).symm

lemma cRatMul : Computable₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  have han : Computable (fun p : ℚ × ℚ => p.1.num) := NagellLutz.cRatNum.comp Computable.fst
  have hbn : Computable (fun p : ℚ × ℚ => p.2.num) := NagellLutz.cRatNum.comp Computable.snd
  have had : Computable (fun p : ℚ × ℚ => p.1.den) := NagellLutz.cRatDen.comp Computable.fst
  have hbd : Computable (fun p : ℚ × ℚ => p.2.den) := NagellLutz.cRatDen.comp Computable.snd
  have hnum : Computable (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    NagellLutz.pIntMul.to_comp.comp han hbn
  have hden : Computable (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    Primrec.nat_mul.to_comp.comp had hbd
  refine (NagellLutz.pMkRatDiv.to_comp.comp hnum hden).of_eq fun p => ?_
  rw [NagellLutz.mkRatDiv_eq_div _ (Nat.mul_pos p.1.pos p.2.pos)]
  conv_rhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den p.2]
  push_cast; rw [div_mul_div_comm]

lemma cRatDiv : Computable₂ ((· / ·) : ℚ → ℚ → ℚ) := by
  have han : Computable (fun p : ℚ × ℚ => p.1.num) := NagellLutz.cRatNum.comp Computable.fst
  have hbn : Computable (fun p : ℚ × ℚ => p.2.num) := NagellLutz.cRatNum.comp Computable.snd
  have had : Computable (fun p : ℚ × ℚ => p.1.den) := NagellLutz.cRatDen.comp Computable.fst
  have hbd : Computable (fun p : ℚ × ℚ => p.2.den) := NagellLutz.cRatDen.comp Computable.snd
  have hneg : Computable (fun p : ℚ × ℚ => decide (Encodable.encode p.2.num % 2 = 1)) :=
    NagellLutz.pIntIsNeg.decide.to_comp.comp hbn
  have hraw : Computable (fun p : ℚ × ℚ => p.1.num * Int.ofNat p.2.den) :=
    NagellLutz.pIntMul.to_comp.comp han (NagellLutz.pIntOfNat.to_comp.comp hbd)
  have hnum : Computable (fun p : ℚ × ℚ =>
      cond (decide (Encodable.encode p.2.num % 2 = 1))
        (-(p.1.num * Int.ofNat p.2.den)) (p.1.num * Int.ofNat p.2.den)) :=
    Computable.cond hneg (NagellLutz.pIntNeg.to_comp.comp hraw) hraw
  have hden : Computable (fun p : ℚ × ℚ => p.1.den * p.2.num.natAbs) :=
    Primrec.nat_mul.to_comp.comp had (NagellLutz.pIntNatAbs.to_comp.comp hbn)
  refine (NagellLutz.pMkRatDiv.to_comp.comp hnum hden).of_eq fun p => ?_
  by_cases hbz : p.2.num = 0
  · have hb0 : p.2 = 0 := Rat.num_eq_zero.mp hbz
    simp [hb0, NagellLutz.mkRatDiv]
  · have hpos : 0 < p.1.den * p.2.num.natAbs :=
      Nat.mul_pos p.1.pos (Int.natAbs_pos.mpr hbz)
    rw [NagellLutz.mkRatDiv_eq_div _ hpos]
    have ha : (p.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.den_nz
    have hbdq : (p.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.den_nz
    conv_rhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den p.2]
    cases h : p.2.num with
    | ofNat k =>
      have hk : decide (Encodable.encode (Int.ofNat k) % 2 = 1) = false := by
        rw [NagellLutz.int_encode_ofNat]; exact decide_eq_false (by omega)
      simp only [h] at hbz ⊢
      rw [hk]; simp only [Bool.cond_false, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      push_cast; field_simp [ha, hbdq, show (k : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (by intro h0; exact hbz (by rw [h0]; rfl))]
    | negSucc k =>
      have hk : decide (Encodable.encode (Int.negSucc k) % 2 = 1) = true := by
        rw [NagellLutz.int_encode_negSucc]; exact decide_eq_true (by omega)
      simp only [h] at hbz ⊢
      rw [hk]; simp only [Bool.cond_true, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      push_cast
      have hkq : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp [ha, hbdq, hkq]

private def ratEqB (a b : ℚ) : Bool := a == b

private lemma cRatEqB : Computable₂ ratEqB := Primrec.beq.to_comp

private def optRatPairIsNone : Option (ℚ × ℚ) → Bool
  | none => true
  | some _ => false

lemma cDedup {α : Type*} [Primcodable α] [DecidableEq α] [LawfulBEq α] :
    Computable (@List.dedup α _) := by
  let ins : α × List α → List α := fun t =>
    cond (t.2.any (fun y => t.1 == y)) t.2 (t.1 :: t.2)
  have pi : Primrec ins := by
    have pa : Primrec (fun t : α × List α => t.2.any (fun y => t.1 == y)) :=
      Primrec.list_any Primrec.snd (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact Primrec.cond pa Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have pf : Primrec (fun l : List α => l.foldr (fun x z => ins (x, z)) []) :=
    Primrec.list_foldr Primrec.id (Primrec.const []) (pi.comp Primrec.snd).to₂
  refine pf.to_comp.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.dedup_cons']
    simp [ins, Bool.cond_eq_ite]

lemma cListFoldr {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → γ} {h : α → β × γ → γ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a => (f a).foldr (fun b c => h a (b, c)) (g a)) := by
  let step : α → ℕ × γ → γ := fun a p =>
    match (f a).reverse[p.1]? with
    | none => p.2
    | some b => h a (b, p.2)
  have hstep : Computable₂ step := by
    have hidx : Computable (fun q : α × (ℕ × γ) => (f q.1).reverse[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp
        (Primrec.list_reverse.to_comp.comp (hf.comp Computable.fst))
        (Computable.fst.comp Computable.snd)
    have hg' : Computable₂ (fun (q : α × (ℕ × γ)) (b : β) => h q.1 (b, q.2.2)) :=
      hh.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    refine (Computable.option_casesOn hidx (Computable.snd.comp Computable.snd) hg').of_eq
      fun q => ?_
    dsimp only [step]
    cases (f q.1).reverse[q.2.1]? <;> rfl
  have hrun : Computable (fun a =>
      Nat.rec (motive := fun _ => γ) (g a) (fun k acc => step a (k, acc)) (f a).length) :=
    Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep
  refine hrun.of_eq fun a => ?_
  have haux : ∀ (l : List β) (k : ℕ), k ≤ l.length →
      Nat.rec (motive := fun _ => γ) (g a)
        (fun i acc => match l.reverse[i]? with | none => acc | some b => h a (b, acc)) k =
      (l.drop (l.length - k)).foldr (fun b c => h a (b, c)) (g a) := by
    intro l k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      change (match l.reverse[k]? with
        | none => Nat.rec (motive := fun _ => γ) (g a)
            (fun i acc => match l.reverse[i]? with | none => acc | some b => h a (b, acc)) k
        | some b => h a (b, Nat.rec (motive := fun _ => γ) (g a)
            (fun i acc => match l.reverse[i]? with | none => acc | some b => h a (b, acc)) k)) = _
      rw [ih (by omega)]
      have hlen : l.length - (k + 1) < l.length := by omega
      have hr : k < l.reverse.length := by rw [List.length_reverse]; omega
      have hget : l.reverse[k]? = some l[l.length - (k + 1)] := by
        rw [List.getElem?_eq_getElem hr, List.getElem_reverse]
        exact congrArg some (congrArg l.get (Fin.ext (by
          show l.length - 1 - k = l.length - (k + 1); omega)))
      rw [hget]
      have hdrop : l.drop (l.length - (k + 1)) =
          l[l.length - (k + 1)] :: l.drop (l.length - k) := by
        rw [show l.length - k = l.length - (k + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hlen
      rw [hdrop, List.foldr_cons]
  simpa using haux (f a) (f a).length le_rfl

lemma cOptionCasesOn {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {o : α → Option β} {f : α → γ} {g : α → β → γ}
    (ho : Computable o) (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => Option.casesOn (motive := fun _ => γ) (o a) (f a) (g a)) :=
  Computable.option_casesOn ho hf hg

private lemma cOptRatPairIsNone : Computable optRatPairIsNone :=
  (cOptionCasesOn (o := id) (f := fun _ => true) (g := fun _ _ => false)
    Computable.id (Computable.const true) (Computable.const false)).of_eq fun o => by
      cases o <;> rfl

lemma cBoolAnd : Computable₂ ((· && ·) : Bool → Bool → Bool) := Primrec.and.to_comp
lemma cBoolNot : Computable (Bool.not) := Primrec.not.to_comp
lemma cNatLe : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := Primrec.nat_le.decide.to_comp
lemma cNatDiv : Computable₂ ((· / ·) : ℕ → ℕ → ℕ) := Primrec.nat_div.to_comp
lemma cNatAdd : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
lemma cNatSucc : Computable Nat.succ := Primrec.succ.to_comp
lemma cListRange : Computable List.range := Primrec.list_range.to_comp
lemma cListLen {α : Type*} [Primcodable α] : Computable (@List.length α) :=
  Primrec.list_length.to_comp
lemma cListHead? {α : Type*} [Primcodable α] : Computable (@List.head? α) :=
  Primrec.list_head?.to_comp
lemma cOptionSome {α : Type*} [Primcodable α] : Computable (@Option.some α) :=
  Primrec.option_some.to_comp

lemma cListFilterMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => (f a).filterMap (g a)) := by
  let step : α → β × List γ → List γ := fun a p =>
    match g a p.1 with
    | none => p.2
    | some c => c :: p.2
  have hstep : Computable₂ step := by
    have hgo : Computable (fun q : α × (β × List γ) => g q.1 q.2.1) :=
      hg.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hsome : Computable₂ (fun (q : α × (β × List γ)) (c : γ) => c :: q.2.2) :=
      Computable.list_cons.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
    refine (cOptionCasesOn hgo (Computable.snd.comp Computable.snd) hsome).of_eq fun q => ?_
    dsimp only [step]; cases g q.1 q.2.1 <;> rfl
  refine (cListFoldr hf (Computable.const []) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldr_cons, List.filterMap_cons, step]
    rw [ih]; cases g a b <;> rfl

end RatComputable

/-! ## Section 3: Computable One-Step Vélu Quotient -/

def veluVq (A : ℚ) (Q : ℚ × ℚ) : ℚ := 2 * (3 * Q.1 * Q.1 + A)
def veluUq (Q : ℚ × ℚ) : ℚ := 4 * Q.2 * Q.2
def veluWq (A : ℚ) (Q : ℚ × ℚ) : ℚ := veluUq Q + Q.1 * veluVq A Q
def veluAq (A : ℚ) (pos : List (ℚ × ℚ)) : ℚ := A - 5 * (pos.map (veluVq A)).sum
def veluBq (A B : ℚ) (pos : List (ℚ × ℚ)) : ℚ := B - 7 * (pos.map (veluWq A)).sum

lemma veluAq_eq_veluA (A : ℚ) {pos : List (ℚ × ℚ)} (hnd : pos.Nodup) :
    veluAq A pos = veluA A pos.toFinset := by
  unfold veluAq veluA
  congr 2
  rw [← List.sum_toFinset _ hnd]
  exact Finset.sum_congr rfl fun Q _ => by simp [veluVq, veluV, veluGx]; ring

lemma veluBq_eq_veluB (A B : ℚ) {pos : List (ℚ × ℚ)} (hnd : pos.Nodup) :
    veluBq A B pos = veluB A B pos.toFinset := by
  unfold veluBq veluB
  congr 2
  rw [← List.sum_toFinset _ hnd]
  exact Finset.sum_congr rfl fun Q _ => by
    simp [veluWq, veluUq, veluVq, veluW, veluU, veluGy, veluV, veluGx]; ring

private def ratCurveSlope (A : ℚ) (p q : ℚ × ℚ) : ℚ :=
  cond (ratEqB p.1 q.1) ((3 * p.1 * p.1 + A) / (2 * p.2)) ((p.2 - q.2) / (p.1 - q.1))

private def ratCurveX3 (A : ℚ) (p q : ℚ × ℚ) : ℚ :=
  ratCurveSlope A p q * ratCurveSlope A p q - p.1 - q.1

private def ratCurveY3 (A : ℚ) (p q : ℚ × ℚ) : ℚ :=
  -(ratCurveSlope A p q * (ratCurveX3 A p q - p.1) + p.2)

/-- Affine point addition on `y^2 = x^3 + A * x + B` over `ℚ` (`none` represents `0`). -/
def ratCurveOptAdd (A : ℚ) (P Q : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  match P, Q with
  | none, Q => Q
  | P, none => P
  | some p, some q =>
    cond (ratEqB p.1 q.1 && ratEqB p.2 (-q.2)) none (some (ratCurveX3 A p q, ratCurveY3 A p q))

/-- Convert a point on `shortCurve A B` to `Option (ℚ × ℚ)`. -/
def ptToOpt {A B : ℚ} : (VeluStrip.shortCurve A B).toAffine.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x, y)

lemma ratCurveOptAdd_sound {A B : ℚ} (P Q : (VeluStrip.shortCurve A B).toAffine.Point) :
    ratCurveOptAdd A (ptToOpt P) (ptToOpt Q) = ptToOpt (P + Q) := by
  cases P with
  | zero =>
    rw [show (Point.zero : (VeluStrip.shortCurve A B).toAffine.Point) = 0 from rfl, zero_add]
    cases Q <;> rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [show (Point.zero : (VeluStrip.shortCurve A B).toAffine.Point) = 0 from rfl, add_zero]
      rfl
    | some x₂ y₂ h₂ =>
      simp only [ptToOpt, ratCurveOptAdd]
      by_cases hneg : x₁ = x₂ ∧ y₁ = -y₂
      · have hneg' : x₁ = x₂ ∧ y₁ = (VeluStrip.shortCurve A B).toAffine.negY x₂ y₂ :=
          ⟨hneg.1, by rw [shortCurve_negY]; exact hneg.2⟩
        have hb : (ratEqB x₁ x₂ && ratEqB y₁ (-y₂)) = true := by simp [ratEqB, hneg]
        rw [hb, Bool.cond_true, Point.add_of_Y_eq hneg'.1 hneg'.2]
      · have hneg' : ¬(x₁ = x₂ ∧ y₁ = (VeluStrip.shortCurve A B).toAffine.negY x₂ y₂) :=
          fun ⟨hx, hy⟩ => hneg ⟨hx, by rw [shortCurve_negY] at hy; exact hy⟩
        have hb : (ratEqB x₁ x₂ && ratEqB y₁ (-y₂)) = false := by simp [ratEqB]; tauto
        rw [hb, Bool.cond_false, Point.add_some hneg']
        simp only [Option.some.injEq, ratCurveX3, ratCurveY3, ratCurveSlope]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ (VeluStrip.shortCurve A B).toAffine.negY x₂ y₂ :=
            fun h => hneg' ⟨hx, h⟩
          have hbx : ratEqB x₁ x₂ = true := by simp [ratEqB, hx]
          rw [hbx, Bool.cond_true, slope_of_Y_ne hx hy]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
            VeluStrip.shortCurve]
          apply Prod.ext <;> ring
        · have hbx : ratEqB x₁ x₂ = false := by simp [ratEqB, hx]
          rw [hbx, Bool.cond_false, slope_of_X_ne hx]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
            VeluStrip.shortCurve]
          apply Prod.ext <;> ring

def ratCurveNsmul (A : ℚ) (p : ℚ × ℚ) (n : ℕ) : Option (ℚ × ℚ) :=
  Nat.rec (motive := fun _ => Option (ℚ × ℚ)) none
    (fun _ acc => ratCurveOptAdd A acc (some p)) n

lemma ratCurveNsmul_sound {A B x y : ℚ}
    (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x y) (n : ℕ) :
    ratCurveNsmul A (x, y) n = ptToOpt (n • (Point.some x y hns :
      (VeluStrip.shortCurve A B).toAffine.Point)) := by
  induction n with
  | zero => simp [ratCurveNsmul, ptToOpt]
  | succ n ih =>
    change ratCurveOptAdd A (ratCurveNsmul A (x, y) n) (some (x, y)) = _
    rw [ih, succ_nsmul]
    exact ratCurveOptAdd_sound _ (Point.some x y hns)

def posOrbitList (A : ℚ) (p : ℚ × ℚ) (m : ℕ) : List (ℚ × ℚ) :=
  (List.range m).filterMap (fun k => ratCurveNsmul A p (k + 1))

/-- Computable one-step Vélu quotient matching `VeluKernel.ofCyclic` for order `p`. -/
def veluStep (A B x₀ y₀ : ℚ) (p : ℕ) : ℚ × ℚ :=
  let pos := posOrbitList A (x₀, y₀) (p / 2)
  (veluAq A pos, veluBq A B pos)

private def ratSlope (u : (ℚ × (ℚ × ℚ)) × (ℚ × ℚ)) : ℚ :=
  if u.1.2.1 = u.2.1 then ((3 : ℚ) * u.1.2.1 * u.1.2.1 + u.1.1) / ((2 : ℚ) * u.1.2.2)
  else (u.1.2.2 - u.2.2) / (u.1.2.1 - u.2.1)

private def ratAddX3 (u : (ℚ × (ℚ × ℚ)) × (ℚ × ℚ)) : ℚ :=
  ratSlope u * ratSlope u - u.1.2.1 - u.2.1

private def ratAddY3 (u : (ℚ × (ℚ × ℚ)) × (ℚ × ℚ)) : ℚ :=
  -(ratSlope u * (ratAddX3 u - u.1.2.1) + u.1.2.2)

private def ratCurveSomeAdd (u : (ℚ × (ℚ × ℚ)) × (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  ratCurveOptAdd u.1.1 (some u.1.2) (some u.2)

private lemma cRatCurveSomeAdd : Computable ratCurveSomeAdd := by
  let S := (ℚ × (ℚ × ℚ)) × (ℚ × ℚ)
  have hA : Computable (fun u : S => u.1.1) := Computable.fst.comp Computable.fst
  have hx₁ : Computable (fun u : S => u.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hy₁ : Computable (fun u : S => u.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hx₂ : Computable (fun u : S => u.2.1) := Computable.fst.comp Computable.snd
  have hy₂ : Computable (fun u : S => u.2.2) := Computable.snd.comp Computable.snd
  have hxeq : Computable (fun u : S => ratEqB u.1.2.1 u.2.1) := cRatEqB.comp hx₁ hx₂
  have hny₂ : Computable (fun u : S => -u.2.2) := cRatNeg.comp hy₂
  have hyeq : Computable (fun u : S => ratEqB u.1.2.2 (-u.2.2)) := cRatEqB.comp hy₁ hny₂
  have h3x : Computable (fun u : S => (3 : ℚ) * u.1.2.1) :=
    cRatMul.comp (Computable.const (3 : ℚ)) hx₁
  have h3x2 : Computable (fun u : S => (3 : ℚ) * u.1.2.1 * u.1.2.1) := cRatMul.comp h3x hx₁
  have hnum_dup : Computable (fun u : S => (3 : ℚ) * u.1.2.1 * u.1.2.1 + u.1.1) :=
    cRatAdd.comp h3x2 hA
  have h2y : Computable (fun u : S => (2 : ℚ) * u.1.2.2) :=
    cRatMul.comp (Computable.const (2 : ℚ)) hy₁
  have hm_dup : Computable (fun u : S =>
      ((3 : ℚ) * u.1.2.1 * u.1.2.1 + u.1.1) / ((2 : ℚ) * u.1.2.2)) := cRatDiv.comp hnum_dup h2y
  have hdy : Computable (fun u : S => u.1.2.2 - u.2.2) := cRatSub.comp hy₁ hy₂
  have hdx : Computable (fun u : S => u.1.2.1 - u.2.1) := cRatSub.comp hx₁ hx₂
  have hm_add : Computable (fun u : S => (u.1.2.2 - u.2.2) / (u.1.2.1 - u.2.1)) :=
    cRatDiv.comp hdy hdx
  have hslope : Computable ratSlope :=
    (Computable.cond hxeq hm_dup hm_add).of_eq fun u => by
      dsimp only [ratSlope]; by_cases h : u.1.2.1 = u.2.1 <;> simp [ratEqB, h]
  have hm2 : Computable (fun u : S => ratSlope u * ratSlope u) := cRatMul.comp hslope hslope
  have hm2x : Computable (fun u : S => ratSlope u * ratSlope u - u.1.2.1) := cRatSub.comp hm2 hx₁
  have hx₃ : Computable ratAddX3 := cRatSub.comp hm2x hx₂
  have hdx3 : Computable (fun u : S => ratAddX3 u - u.1.2.1) := cRatSub.comp hx₃ hx₁
  have hmd : Computable (fun u : S => ratSlope u * (ratAddX3 u - u.1.2.1)) := cRatMul.comp hslope hdx3
  have hmdy : Computable (fun u : S => ratSlope u * (ratAddX3 u - u.1.2.1) + u.1.2.2) :=
    cRatAdd.comp hmd hy₁
  have hy₃ : Computable ratAddY3 := cRatNeg.comp hmdy
  have hcond : Computable (fun u : S => ratEqB u.1.2.1 u.2.1 && ratEqB u.1.2.2 (-u.2.2)) :=
    cBoolAnd.comp hxeq hyeq
  have hsome : Computable (fun u : S => some (ratAddX3 u, ratAddY3 u)) :=
    cOptionSome.comp (hx₃.pair hy₃)
  refine (Computable.cond hcond (Computable.const (none : Option (ℚ × ℚ))) hsome).of_eq fun u => ?_
  dsimp only [ratCurveSomeAdd, ratCurveOptAdd, ratCurveX3, ratCurveY3, ratCurveSlope,
    ratAddX3, ratAddY3, ratSlope]
  by_cases h1 : u.1.2.1 = u.2.1 <;> by_cases h2 : u.1.2.2 = -u.2.2 <;> simp [ratEqB, h1, h2]

private abbrev OptAddT := ℚ × Option (ℚ × ℚ) × Option (ℚ × ℚ)

private def ratOptAddInner (t : OptAddT) (p : ℚ × ℚ) : Option (ℚ × ℚ) :=
  Option.casesOn (motive := fun _ => Option (ℚ × ℚ)) t.2.2 (some p)
    (fun q => ratCurveSomeAdd ((t.1, p), q))

lemma cRatCurveOptAdd :
    Computable (fun t : OptAddT => ratCurveOptAdd t.1 t.2.1 t.2.2) := by
  have harg2 : Computable (fun x : (OptAddT × (ℚ × ℚ)) × (ℚ × ℚ) =>
      ((x.1.1.1, x.1.2), x.2)) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hg2 : Computable₂ (fun (tp : OptAddT × (ℚ × ℚ)) (q : ℚ × ℚ) =>
      ratCurveSomeAdd ((tp.1.1, tp.2), q)) :=
    cRatCurveSomeAdd.comp harg2
  have ho2 : Computable (fun tp : OptAddT × (ℚ × ℚ) => tp.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hf2 : Computable (fun tp : OptAddT × (ℚ × ℚ) => some tp.2) :=
    cOptionSome.comp Computable.snd
  have hinner : Computable₂ ratOptAddInner :=
    (cOptionCasesOn ho2 hf2 hg2).of_eq fun _ => rfl
  have ho1 : Computable (fun t : OptAddT => t.2.1) := Computable.fst.comp Computable.snd
  have hf1 : Computable (fun t : OptAddT => t.2.2) := Computable.snd.comp Computable.snd
  refine (cOptionCasesOn ho1 hf1 hinner).of_eq fun t => ?_
  rcases t with ⟨A, p, q⟩
  cases p <;> cases q <;> simp [ratOptAddInner, ratCurveSomeAdd, ratCurveOptAdd]

private abbrev NsmulT := (ℚ × (ℚ × ℚ)) × ℕ

private def nsmulStepFn (t : NsmulT) (p : ℕ × Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  ratCurveOptAdd t.1.1 p.2 (some t.1.2)

lemma cRatCurveNsmul :
    Computable (fun t : NsmulT => ratCurveNsmul t.1.1 t.1.2 t.2) := by
  have hA : Computable (fun s : NsmulT × (ℕ × Option (ℚ × ℚ)) => s.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hacc : Computable (fun s : NsmulT × (ℕ × Option (ℚ × ℚ)) => s.2.2) :=
    Computable.snd.comp Computable.snd
  have hp : Computable (fun s : NsmulT × (ℕ × Option (ℚ × ℚ)) => some s.1.1.2) :=
    cOptionSome.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have harg : Computable (fun s : NsmulT × (ℕ × Option (ℚ × ℚ)) =>
      (s.1.1.1, (s.2.2, some s.1.1.2))) := hA.pair (hacc.pair hp)
  have hstep : Computable₂ nsmulStepFn := by
    refine (Computable.comp
      (f := fun t : OptAddT => ratCurveOptAdd t.1 t.2.1 t.2.2)
      (g := fun s : NsmulT × (ℕ × Option (ℚ × ℚ)) => (s.1.1.1, (s.2.2, some s.1.1.2)))
      cRatCurveOptAdd harg).of_eq fun s => rfl
  have hrun : Computable (fun t : NsmulT =>
      Nat.rec (motive := fun _ => Option (ℚ × ℚ)) (none : Option (ℚ × ℚ))
        (fun y acc => nsmulStepFn t (y, acc)) t.2) :=
    Computable.nat_rec (f := Prod.snd) (g := fun _ : NsmulT => (none : Option (ℚ × ℚ)))
      (h := nsmulStepFn) Computable.snd (Computable.const (none : Option (ℚ × ℚ))) hstep
  refine hrun.of_eq ?_
  rintro ⟨⟨A, p⟩, n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => ratCurveOptAdd A x (some p)) ih

private def orbitFilterFn (t : NsmulT) (k : ℕ) : Option (ℚ × ℚ) :=
  ratCurveNsmul t.1.1 t.1.2 (k + 1)

lemma cPosOrbitList :
    Computable (fun t : NsmulT => posOrbitList t.1.1 t.1.2 t.2) := by
  have harg : Computable (fun s : NsmulT × ℕ => (s.1.1, s.2 + 1)) :=
    (Computable.fst.comp Computable.fst).pair (cNatSucc.comp Computable.snd)
  have hg : Computable₂ orbitFilterFn := by
    refine (Computable.comp
      (f := fun t : NsmulT => ratCurveNsmul t.1.1 t.1.2 t.2)
      (g := fun s : NsmulT × ℕ => (s.1.1, s.2 + 1))
      cRatCurveNsmul harg).of_eq fun s => rfl
  have hf : Computable (fun t : NsmulT => List.range t.2) := cListRange.comp Computable.snd
  exact cListFilterMap hf hg

lemma cVeluVq : Computable₂ veluVq := by
  have hA : Computable (fun t : ℚ × (ℚ × ℚ) => t.1) := Computable.fst
  have hx : Computable (fun t : ℚ × (ℚ × ℚ) => t.2.1) := Computable.fst.comp Computable.snd
  have h3x : Computable (fun t : ℚ × (ℚ × ℚ) => (3 : ℚ) * t.2.1) :=
    cRatMul.comp (Computable.const (3 : ℚ)) hx
  have h3x2 : Computable (fun t : ℚ × (ℚ × ℚ) => (3 : ℚ) * t.2.1 * t.2.1) :=
    cRatMul.comp h3x hx
  have hsum : Computable (fun t : ℚ × (ℚ × ℚ) => (3 : ℚ) * t.2.1 * t.2.1 + t.1) :=
    cRatAdd.comp h3x2 hA
  exact cRatMul.comp (Computable.const (2 : ℚ)) hsum

lemma cVeluWq : Computable₂ veluWq := by
  have hx : Computable (fun t : ℚ × (ℚ × ℚ) => t.2.1) := Computable.fst.comp Computable.snd
  have hy : Computable (fun t : ℚ × (ℚ × ℚ) => t.2.2) := Computable.snd.comp Computable.snd
  have h4y : Computable (fun t : ℚ × (ℚ × ℚ) => (4 : ℚ) * t.2.2) :=
    cRatMul.comp (Computable.const (4 : ℚ)) hy
  have h4y2 : Computable (fun t : ℚ × (ℚ × ℚ) => (4 : ℚ) * t.2.2 * t.2.2) :=
    cRatMul.comp h4y hy
  have hxV : Computable (fun t : ℚ × (ℚ × ℚ) => t.2.1 * veluVq t.1 t.2) :=
    cRatMul.comp hx cVeluVq
  exact cRatAdd.comp h4y2 hxV

lemma cVeluAq : Computable₂ veluAq := by
  let T := ℚ × List (ℚ × ℚ)
  let S := T × ((ℚ × ℚ) × ℚ)
  have hA : Computable (fun s : S => s.1.1) := Computable.fst.comp Computable.fst
  have hQ : Computable (fun s : S => s.2.1) := Computable.fst.comp Computable.snd
  have hacc : Computable (fun s : S => s.2.2) := Computable.snd.comp Computable.snd
  have hv : Computable (fun s : S => veluVq s.1.1 s.2.1) := cVeluVq.comp hA hQ
  have hh : Computable₂ (fun (t : T) (p : (ℚ × ℚ) × ℚ) => veluVq t.1 p.1 + p.2) :=
    cRatAdd.comp hv hacc
  have hsum : Computable (fun t : T => (t.2.map (veluVq t.1)).sum) := by
    refine (cListFoldr (f := Prod.snd) (g := fun _ : T => (0 : ℚ))
      (h := fun (t : T) (p : (ℚ × ℚ) × ℚ) => veluVq t.1 p.1 + p.2)
      Computable.snd (Computable.const (0 : ℚ)) hh).of_eq fun t => ?_
    induction t.2 with
    | nil => rfl
    | cons q qs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
  have h5s : Computable (fun t : T => (5 : ℚ) * (t.2.map (veluVq t.1)).sum) :=
    cRatMul.comp (Computable.const (5 : ℚ)) hsum
  exact cRatSub.comp Computable.fst h5s

lemma cVeluBq : Computable (fun t : (ℚ × ℚ) × List (ℚ × ℚ) => veluBq t.1.1 t.1.2 t.2) := by
  let T := (ℚ × ℚ) × List (ℚ × ℚ)
  let S := T × ((ℚ × ℚ) × ℚ)
  have hA : Computable (fun s : S => s.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hQ : Computable (fun s : S => s.2.1) := Computable.fst.comp Computable.snd
  have hacc : Computable (fun s : S => s.2.2) := Computable.snd.comp Computable.snd
  have hw : Computable (fun s : S => veluWq s.1.1.1 s.2.1) := cVeluWq.comp hA hQ
  have hh : Computable₂ (fun (t : T) (p : (ℚ × ℚ) × ℚ) => veluWq t.1.1 p.1 + p.2) :=
    cRatAdd.comp hw hacc
  have hsum : Computable (fun t : T => (t.2.map (veluWq t.1.1)).sum) := by
    refine (cListFoldr (f := Prod.snd) (g := fun _ : T => (0 : ℚ))
      (h := fun (t : T) (p : (ℚ × ℚ) × ℚ) => veluWq t.1.1 p.1 + p.2)
      Computable.snd (Computable.const (0 : ℚ)) hh).of_eq fun t => ?_
    induction t.2 with
    | nil => rfl
    | cons q qs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
  have hB : Computable (fun t : T => t.1.2) := Computable.snd.comp Computable.fst
  have h7s : Computable (fun t : T => (7 : ℚ) * (t.2.map (veluWq t.1.1)).sum) :=
    cRatMul.comp (Computable.const (7 : ℚ)) hsum
  exact cRatSub.comp hB h7s

theorem veluStep_computable :
    Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) × ℕ => veluStep t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2) := by
  let T := (ℚ × ℚ) × (ℚ × ℚ) × ℕ
  have hA : Computable (fun t : T => t.1.1) := Computable.fst.comp Computable.fst
  have hP : Computable (fun t : T => t.2.1) := Computable.fst.comp Computable.snd
  have hp : Computable (fun t : T => t.2.2) := Computable.snd.comp Computable.snd
  have hm : Computable (fun t : T => t.2.2 / 2) := cNatDiv.comp hp (Computable.const (2 : ℕ))
  have hposArg : Computable (fun t : T => ((t.1.1, t.2.1), t.2.2 / 2)) := (hA.pair hP).pair hm
  have hpos : Computable (fun t : T => posOrbitList t.1.1 t.2.1 (t.2.2 / 2)) :=
    (Computable.comp
      (f := fun s : NsmulT => posOrbitList s.1.1 s.1.2 s.2)
      (g := fun t : T => ((t.1.1, t.2.1), t.2.2 / 2))
      cPosOrbitList hposArg).of_eq fun _ => rfl
  have hA' : Computable (fun t : T => veluAq t.1.1 (posOrbitList t.1.1 t.2.1 (t.2.2 / 2))) :=
    (Computable.comp
      (f := fun p : ℚ × List (ℚ × ℚ) => veluAq p.1 p.2)
      (g := fun t : T => (t.1.1, posOrbitList t.1.1 t.2.1 (t.2.2 / 2)))
      cVeluAq (hA.pair hpos)).of_eq fun _ => rfl
  have hB' : Computable (fun t : T => veluBq t.1.1 t.1.2 (posOrbitList t.1.1 t.2.1 (t.2.2 / 2))) :=
    (Computable.comp
      (f := fun p : (ℚ × ℚ) × List (ℚ × ℚ) => veluBq p.1.1 p.1.2 p.2)
      (g := fun t : T => (t.1, posOrbitList t.1.1 t.2.1 (t.2.2 / 2)))
      cVeluBq (Computable.fst.pair hpos)).of_eq fun _ => rfl
  exact (hA'.pair hB').of_eq fun _ => rfl

lemma veluKernel_pos_fst_eq_local {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    G₁.pos.image Prod.fst = G₂.pos.image Prod.fst := by
  ext x; simp only [Finset.mem_image]; constructor
  · rintro ⟨Q₁, hQ₁, rfl⟩
    have hmem : Point.some Q₁.1 Q₁.2 (G₁.pos_ns Q₁ hQ₁) ∈ G₂.grp := h ▸ G₁.pos_mem_grp Q₁ hQ₁
    rcases G₂.grp_cover _ hmem with h0 | ⟨Q₂, hQ₂, _, heq | heq⟩
    · exact False.elim (Point.some_ne_zero _ h0)
    · exact ⟨Q₂, hQ₂, ((Point.some.injEq ..).mp heq).1.symm⟩
    · rw [Point.neg_some] at heq
      exact ⟨Q₂, hQ₂, ((Point.some.injEq ..).mp heq).1.symm⟩
  · rintro ⟨Q₂, hQ₂, rfl⟩
    have hmem : Point.some Q₂.1 Q₂.2 (G₂.pos_ns Q₂ hQ₂) ∈ G₁.grp := h.symm ▸ G₂.pos_mem_grp Q₂ hQ₂
    rcases G₁.grp_cover _ hmem with h0 | ⟨Q₁, hQ₁, _, heq | heq⟩
    · exact False.elim (Point.some_ne_zero _ h0)
    · exact ⟨Q₁, hQ₁, ((Point.some.injEq ..).mp heq).1.symm⟩
    · rw [Point.neg_some] at heq
      exact ⟨Q₁, hQ₁, ((Point.some.injEq ..).mp heq).1.symm⟩

lemma veluA_eq_of_grp_eq_local {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    veluA A G₁.pos = veluA A G₂.pos := by
  unfold veluA; congr 2
  have h1 : (G₁.pos.image Prod.fst).sum (fun x => 2 * veluGx A x) = G₁.pos.sum (veluV A) := by
    rw [Finset.sum_image (fun Q₁ hQ₁ Q₂ hQ₂ hx => G₁.pos_x_inj Q₁ hQ₁ Q₂ hQ₂ hx)]; rfl
  have h2 : (G₂.pos.image Prod.fst).sum (fun x => 2 * veluGx A x) = G₂.pos.sum (veluV A) := by
    rw [Finset.sum_image (fun Q₁ hQ₁ Q₂ hQ₂ hx => G₂.pos_x_inj Q₁ hQ₁ Q₂ hQ₂ hx)]; rfl
  rw [← h1, ← h2, veluKernel_pos_fst_eq_local G₁ G₂ h]

lemma veluB_eq_of_grp_eq_local {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    veluB A B G₁.pos = veluB A B G₂.pos := by
  unfold veluB; congr 2
  have h1 : (G₁.pos.image Prod.fst).sum
      (fun x => 4 * (x ^ 3 + A * x + B) + x * (2 * veluGx A x)) = G₁.pos.sum (veluW A) := by
    rw [Finset.sum_image (fun Q₁ hQ₁ Q₂ hQ₂ hx => G₁.pos_x_inj Q₁ hQ₁ Q₂ hQ₂ hx)]
    exact Finset.sum_congr rfl fun Q hQ => by simp [veluW, veluU_eq_cubic (G₁.pos_on hQ), veluV]
  have h2 : (G₂.pos.image Prod.fst).sum
      (fun x => 4 * (x ^ 3 + A * x + B) + x * (2 * veluGx A x)) = G₂.pos.sum (veluW A) := by
    rw [Finset.sum_image (fun Q₁ hQ₁ Q₂ hQ₂ hx => G₂.pos_x_inj Q₁ hQ₁ Q₂ hQ₂ hx)]
    exact Finset.sum_congr rfl fun Q hQ => by simp [veluW, veluU_eq_cubic (G₂.pos_on hQ), veluV]
  rw [← h1, ← h2, veluKernel_pos_fst_eq_local G₁ G₂ h]

private lemma cyclic_nsmul_ne_zero {A B : ℚ} {P : (VeluStrip.shortCurve A B).toAffine.Point}
    {p : ℕ} (hord : addOrderOf P = p) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    k • P ≠ 0 := fun hz => by
  have hd : p ∣ k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hz
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

private lemma cyclic_nsmul_eq_imp_eq {A B : ℚ} {P : (VeluStrip.shortCurve A B).toAffine.Point}
    {p k₁ k₂ : ℕ} (hord : addOrderOf P = p) (hk₁ : 1 ≤ k₁) (hk₁p : k₁ < p)
    (hk₂ : 1 ≤ k₂) (hk₂p : k₂ < p) (he : k₁ • P = k₂ • P) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : (k₂ - k₁) • P = 0 := by
      refine add_left_cancel (show k₁ • P + (k₂ - k₁) • P = k₁ • P + 0 by
        rw [← add_nsmul, show k₁ + (k₂ - k₁) = k₂ by omega, add_zero]; exact he.symm)
    exact cyclic_nsmul_ne_zero hord (by omega) (by omega) hz
  · have hz : (k₁ - k₂) • P = 0 := by
      refine add_left_cancel (show k₂ • P + (k₁ - k₂) • P = k₂ • P + 0 by
        rw [← add_nsmul, show k₂ + (k₁ - k₂) = k₁ by omega, add_zero]; exact he)
    exact cyclic_nsmul_ne_zero hord (by omega) (by omega) hz

theorem veluStep_spec {A B x₀ y₀ : ℚ} {p : ℕ}
    (_hΔ : VeluStrip.shortDisc A B ≠ 0) (hp : p.Prime) (hp17 : 17 ≤ p)
    (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₀ y₀)
    (hord : addOrderOf (Point.some x₀ y₀ hns :
      (VeluStrip.shortCurve A B).toAffine.Point) = p) :
    let G := VeluKernel.ofCyclic
      (Point.some x₀ y₀ hns) p
      (hp.odd_of_ne_two (by omega)) (hord ▸ addOrderOf_nsmul_eq_zero _)
    veluStep A B x₀ y₀ p = (veluA A G.pos, veluB A B G.pos) := by
  intro G
  let P : (VeluStrip.shortCurve A B).toAffine.Point := Point.some x₀ y₀ hns
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := p / 2
  have hp_eq : p = 2 * m + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hpos_mem : ∀ k : ℕ, k < m → ∃ Q : ℚ × ℚ, ratCurveNsmul A (x₀, y₀) (k + 1) = some Q ∧
      ∃ h : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 Q.2,
        (k + 1) • P = Point.some Q.1 Q.2 h := by
    intro k hk
    rw [ratCurveNsmul_sound hns (k + 1)]
    cases heq : (k + 1) • P with
    | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) heq)
    | some x y h => exact ⟨(x, y), rfl, h, rfl⟩
  have hx_inj_k : ∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m →
      ptX ((k₁ + 1) • P) = ptX ((k₂ + 1) • P) → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hxeq
    cases he₁ : (k₁ + 1) • P with
    | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) he₁)
    | some x₁ y₁ h₁ =>
      cases he₂ : (k₂ + 1) • P with
      | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) he₂)
      | some x₂ y₂ h₂ =>
        rw [he₁, he₂] at hxeq; dsimp [ptX] at hxeq
        rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := Point.some x₁ y₁ h₁)
            (Q := Point.some x₂ y₂ h₂) (by simp [Point.xRep_some, hxeq]) with he | he
        · rw [← he₁, ← he₂] at he
          have := cyclic_nsmul_eq_imp_eq hord (by omega) (by omega) (by omega) (by omega) he
          omega
        · rw [← he₁, ← he₂] at he
          have hz : (k₁ + k₂ + 2) • P = 0 := by
            rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, add_nsmul, he, neg_add_cancel]
          exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) hz)
  have hnd : (posOrbitList A (x₀, y₀) m).Nodup := by
    unfold posOrbitList
    have haux : ∀ (l : List ℕ), l.Nodup → (∀ k ∈ l, k < m) →
        (l.filterMap (fun k => ratCurveNsmul A (x₀, y₀) (k + 1))).Nodup := by
      intro l hl hlt
      induction l with
      | nil => simp
      | cons k ks ih =>
        rw [List.nodup_cons] at hl
        have hks := ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem k hj))
        simp only [List.filterMap_cons]
        obtain ⟨Qk, hQk, _, hkpk⟩ := hpos_mem k (hlt k (List.mem_cons_self ..))
        rw [hQk]; dsimp only
        rw [List.nodup_cons]; refine ⟨?_, hks⟩
        rw [List.mem_filterMap]; rintro ⟨j, hj, hQj⟩
        obtain ⟨Qj, hQj', _, hkpj⟩ := hpos_mem j (hlt j (List.mem_cons_of_mem k hj))
        rw [hQj'] at hQj
        have heqQ : Qj = Qk := Option.some.inj hQj
        have hkj := hx_inj_k j k (hlt j (List.mem_cons_of_mem k hj))
          (hlt k (List.mem_cons_self ..)) (by rw [hkpj, hkpk]; dsimp [ptX]; rw [heqQ])
        subst hkj; exact hl.1 hj
    exact haux (List.range m) List.nodup_range (fun k hk => List.mem_range.mp hk)
  have hpP : p • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  let G' : VeluKernel A B :=
    { grp := AddSubgroup.zmultiples P
      pts := (Finset.range p).image (fun k : ℕ => k • P)
      mem_pts := G.mem_pts
      pos := (posOrbitList A (x₀, y₀) m).toFinset
      pos_ns := fun Q hQ => by
        rw [List.mem_toFinset, posOrbitList, List.mem_filterMap] at hQ
        rcases hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', hns', _⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; have heq : Q' = Q := Option.some.inj hopt; subst heq; exact hns'
      pos_y_ne := fun Q hQ hy => by
        rw [List.mem_toFinset, posOrbitList, List.mem_filterMap] at hQ
        rcases hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', _, hkp⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; have heq : Q' = Q := Option.some.inj hopt; subst heq
        have h2 : (2 * (k + 1)) • P = 0 := by
          rw [mul_comm, mul_nsmul, hkp, two_nsmul]
          exact Point.add_self_of_Y_eq (by rw [shortCurve_negY, hy, neg_zero])
        have hkm : k < m := List.mem_range.mp hk
        exact cyclic_nsmul_ne_zero hord (by omega) (by omega) h2
      pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ hx => by
        rw [List.mem_toFinset, posOrbitList, List.mem_filterMap] at hQ₁ hQ₂
        rcases hQ₁ with ⟨k₁, hk₁, ho₁⟩
        rcases hQ₂ with ⟨k₂, hk₂, ho₂⟩
        obtain ⟨Q₁', hQ₁', _, hkp₁⟩ := hpos_mem k₁ (List.mem_range.mp hk₁)
        obtain ⟨Q₂', hQ₂', _, hkp₂⟩ := hpos_mem k₂ (List.mem_range.mp hk₂)
        rw [hQ₁'] at ho₁; have e₁ : Q₁' = Q₁ := Option.some.inj ho₁; subst e₁
        rw [hQ₂'] at ho₂; have e₂ : Q₂' = Q₂ := Option.some.inj ho₂; subst e₂
        have hk := hx_inj_k k₁ k₂ (List.mem_range.mp hk₁) (List.mem_range.mp hk₂)
          (by rw [hkp₁, hkp₂]; exact hx)
        subst hk; rw [hQ₁'] at hQ₂'; exact Option.some.inj hQ₂'
      pos_mem_grp := fun Q hQ => by
        rw [List.mem_toFinset, posOrbitList, List.mem_filterMap] at hQ
        rcases hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', _, hkp⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; have heq : Q' = Q := Option.some.inj hopt; subst heq
        exact ⟨((k + 1 : ℕ) : ℤ), by dsimp only; rw [natCast_zsmul, hkp]⟩
      grp_cover := fun R hR => by
        have hmem := (G.mem_pts R).mpr hR
        rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
        have hkp : k < p := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · exact Or.inl (by simp [hk0])
        · right
          by_cases hkm : k ≤ m
          · obtain ⟨Q, hQ, hnsQ, hq⟩ := hpos_mem (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hq hQ
            refine ⟨Q, List.mem_toFinset.mpr (by
              rw [posOrbitList, List.mem_filterMap]
              exact ⟨k - 1, List.mem_range.mpr (by omega), by
                rw [show k - 1 + 1 = k by omega]; exact hQ⟩), hnsQ, Or.inl hq⟩
          · let j := p - k
            obtain ⟨Q, hQ, hnsQ, hq⟩ := hpos_mem (j - 1) (by omega)
            rw [show j - 1 + 1 = j by omega] at hq hQ
            refine ⟨Q, List.mem_toFinset.mpr (by
              rw [posOrbitList, List.mem_filterMap]
              exact ⟨j - 1, List.mem_range.mpr (by omega), by
                rw [show j - 1 + 1 = j by omega]; exact hQ⟩), hnsQ, Or.inr ?_⟩
            rw [← hq]; exact eq_neg_of_add_eq_zero_left (by
              rw [← add_nsmul, show k + j = p by omega, hpP]) }
  change (veluAq A (posOrbitList A (x₀, y₀) m), veluBq A B (posOrbitList A (x₀, y₀) m)) = _
  rw [veluAq_eq_veluA A hnd, veluBq_eq_veluB A B hnd]
  have hGeq : G'.grp = G.grp := by
    simp [G', G, VeluKernel.ofCyclic, VeluKernel.ofNoTwoTorsion, P]
  exact Prod.ext (veluA_eq_of_grp_eq_local G' G hGeq) (veluB_eq_of_grp_eq_local G' G hGeq)

/-! ## Section 4: Finite Fibers, Function-Field Pullback & Finiteness Equivalence -/

section IsogenyBridge

private lemma veluPoly_sub_ne_zero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (A : K) (Fpos : Finset (K × K)) (x' : K) :
    (veluP A Fpos - Polynomial.C x' * veluQ Fpos ^ 2 : Polynomial K).natDegree =
      2 * Fpos.card + 1 ∧
    veluP A Fpos - Polynomial.C x' * veluQ Fpos ^ 2 ≠ 0 := by
  obtain ⟨hpdeg, hpmonic⟩ := veluP_natDegree_eq A Fpos
  have hlt : (-Polynomial.C x' * veluQ Fpos ^ 2 : Polynomial K).degree < (veluP A Fpos).degree := by
    have hd : (-Polynomial.C x' * veluQ Fpos ^ 2 : Polynomial K).natDegree ≤ 2 * Fpos.card :=
      Polynomial.natDegree_mul_le.trans (by
        simp only [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_pow,
          zero_add, veluQ_natDegree]; omega)
    exact (Polynomial.natDegree_le_iff_degree_le.mp hd).trans_lt (by
      rw [Polynomial.degree_eq_natDegree hpmonic.ne_zero, hpdeg]
      exact_mod_cast Nat.lt_succ_self _)
  have hdeg : (veluP A Fpos - Polynomial.C x' * veluQ Fpos ^ 2 : Polynomial K).natDegree =
      2 * Fpos.card + 1 := by
    rw [show veluP A Fpos - Polynomial.C x' * veluQ Fpos ^ 2 =
        veluP A Fpos + (-Polynomial.C x' * veluQ Fpos ^ 2) by ring,
      Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hpdeg]
  exact ⟨hdeg, fun h0 => by simp [h0] at hdeg⟩

lemma veluX_fiber_finite {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (A : K) (Fpos : Finset (K × K)) (x' : K) :
    {x : K | (∀ Q ∈ Fpos, x ≠ Q.1) ∧ veluX A Fpos x = x'}.Finite := by
  have hne := (veluPoly_sub_ne_zero A Fpos x').2
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun x ⟨hx, hv⟩ => ?_
  have hq : (veluQ Fpos).eval x ≠ 0 := by
    simpa [Polynomial.eval₂_id] using veluQ_eval₂_ne_zero (RingHom.id K) Fpos hx
  have hp : (veluP A Fpos).eval x / ((veluQ Fpos).eval x) ^ 2 = x' := by
    have := veluP_eval₂ (RingHom.id K) A Fpos hx
    simpa [Polynomial.eval₂_id, veluX, veluV, veluU, veluGx, veluGy] using this.trans hv
  have heq : (veluP A Fpos).eval x = x' * ((veluQ Fpos).eval x) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hq)).mp hp
  show Polynomial.eval x (veluP A Fpos - Polynomial.C x' * veluQ Fpos ^ 2) = 0
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, heq]

theorem velu_finite_of_finite_quotient {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A B : K} (hΔ : VeluStrip.shortDisc A B ≠ 0) (G : VeluKernel A B)
    (hfin' : Finite (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).toAffine.Point) :
    Finite (VeluStrip.shortCurve A B).toAffine.Point := by
  let E := (VeluStrip.shortCurve A B).toAffine
  let E' := (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).toAffine
  let xs' : Set K := Set.range (fun P' : E'.Point => P'.xRep 0)
  have hxs'_fin : xs'.Finite := Set.finite_range _
  let badX : Set K := (G.pos.image Prod.fst : Set K)
  let goodX : Set K := ⋃ x' ∈ xs', {x : K | (∀ Q ∈ G.pos, x ≠ Q.1) ∧ veluX A G.pos x = x'}
  have hallX_fin : (badX ∪ goodX).Finite :=
    ((G.pos.image Prod.fst).finite_toSet).union
      (hxs'_fin.biUnion fun x' _ => veluX_fiber_finite A G.pos x')
  have hpts_fin : (⋃ x ∈ badX ∪ goodX, {P : E.Point | P.xRep 0 = x}).Finite :=
    hallX_fin.biUnion fun x _ => WeierstrassCurve.Affine.finite_preimage_xRep0 x
  have hΔ' : E'.Δ ≠ 0 := by
    change (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).Δ ≠ 0
    rw [shortCurve_Δ]; exact velu_disc_ne_zero G hΔ
  have huniv : (Set.univ : Set E.Point) ⊆
      {0} ∪ ⋃ x ∈ badX ∪ goodX, {P : E.Point | P.xRep 0 = x} := by
    intro P _
    cases P with
    | zero => exact Or.inl rfl
    | some x y hns =>
      right
      have hxrep : (Point.some x y hns : E.Point).xRep 0 = x := by
        simp [Point.xRep_some]
      refine Set.mem_biUnion ?_ hxrep
      by_cases hbad : ∃ Q ∈ G.pos, x = Q.1
      · left
        rcases hbad with ⟨Q, hQ, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hQ)
      · right
        push Not at hbad
        have hxy := (shortCurve_equation_iff A B x y).mp hns.left
        have hxy' := velu_on_curve G hxy hbad
        have hns' : E'.Nonsingular (veluX A G.pos x) (veluY A G.pos x y) :=
          (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
            ((shortCurve_equation_iff _ _ _ _).mpr hxy')
        let P' : E'.Point := Point.some (veluX A G.pos x) (veluY A G.pos x y) hns'
        exact Set.mem_biUnion ⟨P', by simp [P', Point.xRep_some]⟩ ⟨hbad, rfl⟩
  exact Set.finite_univ_iff.mp (((Set.finite_singleton 0).union hpts_fin).subset huniv)

end IsogenyBridge

section FunctionFieldHom

private lemma velu_eval_rat_transcendental {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (A : K) (Fpos : Finset (K × K)) {L : Type*} [Field L] [Algebra K L]
    {x : L} (hx : Transcendental K x) :
    Transcendental K ((veluP A Fpos).eval₂ (algebraMap K L) x /
      ((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) := by
  have hx_ne : ∀ Q ∈ Fpos, x ≠ algebraMap K L Q.1 := fun Q _ h =>
    hx (h ▸ isAlgebraic_algebraMap Q.1)
  have hq_ne := veluQ_eval₂_ne_zero (algebraMap K L) Fpos hx_ne
  intro ⟨r, hr0, hrev⟩
  let d := r.natDegree
  let P : Polynomial K := (Finset.range (d + 1)).sum fun i =>
    Polynomial.C (r.coeff i) * (veluP A Fpos) ^ i * (veluQ Fpos ^ 2) ^ (d - i)
  have hP_eval : Polynomial.aeval x P = 0 := by
    have hmul : (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ d *
        Polynomial.aeval ((veluP A Fpos).eval₂ (algebraMap K L) x /
          ((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) r = 0 := by
      rw [hrev, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul
    rw [show P = (Finset.range (d + 1)).sum fun i =>
        Polynomial.C (r.coeff i) * (veluP A Fpos) ^ i * (veluQ Fpos ^ 2) ^ (d - i) from rfl,
      map_sum]
    convert hmul using 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq2 : ((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
    simp only [map_mul, map_pow, Polynomial.aeval_def, Polynomial.eval₂_C]
    rw [div_pow, Algebra.smul_def]
    have hpow : (veluP A Fpos).eval₂ (algebraMap K L) x ^ i *
        (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ (d - i) =
        (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ d *
          ((veluP A Fpos).eval₂ (algebraMap K L) x ^ i /
          (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ i) := by
      have hd_eq : d = i + (d - i) := by omega
      conv_rhs => rw [hd_eq, pow_add]
      field_simp [hq2]
    calc (algebraMap K L) (r.coeff i) * (veluP A Fpos).eval₂ (algebraMap K L) x ^ i *
            (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ (d - i)
        = (algebraMap K L) (r.coeff i) *
            ((veluP A Fpos).eval₂ (algebraMap K L) x ^ i *
            (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ (d - i)) := by ring
      _ = (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ d *
            ((algebraMap K L) (r.coeff i) *
            ((veluP A Fpos).eval₂ (algebraMap K L) x ^ i /
            (((veluQ Fpos).eval₂ (algebraMap K L) x) ^ 2) ^ i)) := by rw [hpow]; ring
  have hP0 : P = 0 := by by_contra hne; exact hx ⟨P, hne, hP_eval⟩
  obtain ⟨hpdeg, hpmonic⟩ := veluP_natDegree_eq A Fpos
  have hqdeg := veluQ_natDegree Fpos
  have hcd : r.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
  have hlead_ne : Polynomial.C (r.coeff d) * (veluP A Fpos) ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hcd) (pow_ne_zero d hpmonic.ne_zero)
  have hlead_deg : (Polynomial.C (r.coeff d) * (veluP A Fpos) ^ d).natDegree =
      d * (2 * Fpos.card + 1) := by
    rw [Polynomial.natDegree_C_mul hcd, Polynomial.natDegree_pow, hpdeg]
  have hdeg_term : ∀ i : ℕ, i < d →
      (Polynomial.C (r.coeff i) * (veluP A Fpos) ^ i * (veluQ Fpos ^ 2) ^ (d - i)).degree <
      (Polynomial.C (r.coeff d) * (veluP A Fpos) ^ d).degree := by
    intro i hi
    have hlow_deg :
        (Polynomial.C (r.coeff i) * (veluP A Fpos) ^ i * (veluQ Fpos ^ 2) ^ (d - i)).natDegree ≤
        i * (2 * Fpos.card + 1) + (d - i) * (2 * Fpos.card) := by
      refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, hpdeg])
      · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hqdeg]
    have hlt : i * (2 * Fpos.card + 1) + (d - i) * (2 * Fpos.card) <
        d * (2 * Fpos.card + 1) := by
      have : d = i + (d - i) := by omega
      have hpos : 0 < d - i := by omega
      nlinarith
    exact (Polynomial.natDegree_le_iff_degree_le.mp hlow_deg).trans_lt (by
      rw [Polynomial.degree_eq_natDegree hlead_ne, hlead_deg]
      exact WithBot.coe_lt_coe.mpr hlt)
  have hP_deg : P.degree = (Polynomial.C (r.coeff d) * (veluP A Fpos) ^ d).degree := by
    change ((Finset.range (d + 1)).sum fun i =>
      Polynomial.C (r.coeff i) * (veluP A Fpos) ^ i * (veluQ Fpos ^ 2) ^ (d - i)).degree = _
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    exact Polynomial.degree_add_eq_right_of_degree_lt
      ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr
        (Polynomial.degree_ne_bot.mpr hlead_ne))).mpr
        fun i hi => hdeg_term i (Finset.mem_range.mp hi)))
  rw [hP0, Polynomial.degree_zero] at hP_deg
  exact hlead_ne (Polynomial.degree_eq_bot.mp hP_deg.symm)

private lemma poly_cubic_natDegree (a b : ℚ) :
    (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℚ).natDegree = 3 := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ).degree <
      (Polynomial.X ^ 3 : Polynomial ℚ).degree := by
    have hd : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]))
        (by rw [Polynomial.natDegree_C]; omega))
    exact (Polynomial.natDegree_le_iff_degree_le.mp hd).trans_lt (by
      rw [Polynomial.degree_X_pow]; norm_num)
  rw [show (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ) =
      Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X + Polynomial.C b) by ring,
    Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

/-- Construct the rational function-field pullback `E'.FunctionField →ₐ[ℚ] E.FunctionField`
from a `VeluKernel A B` over `ℚ`. -/
noncomputable def veluFuncFieldHom {A B : ℚ} (G : VeluKernel A B) :
    (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).toAffine.FunctionField →ₐ[ℚ]
    (VeluStrip.shortCurve A B).toAffine.FunctionField := by
  let E := (VeluStrip.shortCurve A B).toAffine
  let E' := (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).toAffine
  let f : ℚ →+* E.FunctionField := algebraMap ℚ E.FunctionField
  let xE : E.FunctionField :=
    algebraMap E.CoordinateRing E.FunctionField (algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X)
  let yE : E.FunctionField :=
    algebraMap E.CoordinateRing E.FunctionField (AdjoinRoot.root E.polynomial)
  have hxE_tr : Transcendental ℚ xE := by
    intro ⟨r, hr0, hrev⟩
    have hmap_poly : ∀ p : Polynomial ℚ,
        algebraMap E.CoordinateRing E.FunctionField
          (algebraMap (Polynomial ℚ) E.CoordinateRing p) = Polynomial.aeval xE p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, h₁, h₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          Polynomial.aeval_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        rfl
    have h0 : algebraMap (Polynomial ℚ) E.CoordinateRing r = 0 := by
      apply IsFractionRing.injective E.CoordinateRing E.FunctionField
      rw [map_zero, hmap_poly]; exact hrev
    have hr_inj : Function.Injective (algebraMap (Polynomial ℚ) E.CoordinateRing) := by
      intro p₁ p₂ hp
      have hsub : E.polynomial ∣ Polynomial.C (p₁ - p₂) := by
        rw [← AdjoinRoot.mk_eq_zero]
        change algebraMap (Polynomial ℚ) E.CoordinateRing (p₁ - p₂) = 0
        rw [map_sub, hp, sub_self]
      by_contra hne
      have hd := Polynomial.natDegree_le_of_dvd hsub
        (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hne))
      have h2 : E.polynomial.natDegree = 2 := by
        have hpoly : E.polynomial = Polynomial.X ^ 2 -
            Polynomial.C (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
          simp [WeierstrassCurve.Affine.polynomial, E, VeluStrip.shortCurve]
        rw [hpoly, Polynomial.natDegree_X_pow_sub_C]
      rw [Polynomial.natDegree_C, h2] at hd; omega
    exact hr0 (hr_inj (h0.trans (map_zero _).symm))
  have hxE_ne : ∀ Q ∈ G.pos, xE ≠ f Q.1 := fun Q _ h =>
    hxE_tr (h ▸ isAlgebraic_algebraMap Q.1)
  let u : E.FunctionField := (veluP A G.pos).eval₂ f xE / ((veluQ G.pos).eval₂ f xE) ^ 2
  let ry : E.FunctionField := (veluRyNum A G.pos).eval₂ f xE / ((veluQ G.pos).eval₂ f xE) ^ 3
  let v : E.FunctionField := yE * ry
  have hE_eq : yE ^ 2 = xE ^ 3 + f A * xE + f B := by
    have h0 : AdjoinRoot.root E.polynomial ^ 2 =
        AdjoinRoot.of E.polynomial
          (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      have h1 := AdjoinRoot.eval₂_root E.polynomial
      have hpoly : E.polynomial = Polynomial.X ^ 2 -
          Polynomial.C (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
        simp [WeierstrassCurve.Affine.polynomial, E, VeluStrip.shortCurve]
      rw [hpoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_eq_zero] at h1
      rw [← hpoly] at h1
      exact h1
    have h2 := congrArg (algebraMap E.CoordinateRing E.FunctionField) h0
    have hC : ∀ q : ℚ, algebraMap E.CoordinateRing E.FunctionField
        (AdjoinRoot.of E.polynomial (Polynomial.C q)) = f q := fun _ => rfl
    have hX : AdjoinRoot.of E.polynomial Polynomial.X =
        algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X := rfl
    simpa only [xE, yE, map_pow, map_add, map_mul, hC, hX] using h2
  have huv_eq : v ^ 2 = u ^ 3 + f (veluA A G.pos) * u + f (veluB A B G.pos) := by
    have h0 := veluDiffPoly_eval₂ f A B G.pos hxE_ne
    rw [veluDiffPoly_eq_zero G, Polynomial.eval₂_zero, zero_div] at h0
    have hu_eq : u = xE + G.pos.sum (fun Q =>
        f (veluV A Q) / (xE - f Q.1) + f (veluU Q) / (xE - f Q.1) ^ 2) :=
      veluP_eval₂ f A G.pos hxE_ne
    have hry_eq : ry = 1 - G.pos.sum (fun Q =>
        f (veluV A Q) / (xE - f Q.1) ^ 2 + 2 * f (veluU Q) / (xE - f Q.1) ^ 3) :=
      veluRyNum_eval₂ f A G.pos hxE_ne
    rw [show v = yE * ry from rfl, mul_pow, hE_eq, hry_eq, hu_eq]
    linear_combination -h0
  let mapP : Polynomial ℚ →+* E.FunctionField := Polynomial.eval₂RingHom f u
  have hev : E'.polynomial.eval₂ mapP v = 0 := by
    have hpoly : E'.polynomial = Polynomial.X ^ 2 -
        Polynomial.C (Polynomial.X ^ 3 + Polynomial.C (veluA A G.pos) * Polynomial.X +
          Polynomial.C (veluB A B G.pos)) := by
      simp [WeierstrassCurve.Affine.polynomial, E', VeluStrip.shortCurve]
    rw [hpoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero]
    simpa [mapP] using huv_eq
  let ψ : E'.CoordinateRing →+* E.FunctionField := AdjoinRoot.lift mapP v hev
  have hψ_inj : Function.Injective ψ := by
    have hu_tr : Transcendental ℚ u := velu_eval_rat_transcendental A G.pos hxE_tr
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨a, b, hab⟩ : ∃ a b : Polynomial ℚ,
        AdjoinRoot.mk E'.polynomial r =
          AdjoinRoot.mk E'.polynomial (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
      have hpoly : E'.polynomial = Polynomial.X ^ 2 -
          Polynomial.C (Polynomial.X ^ 3 + Polynomial.C (veluA A G.pos) * Polynomial.X +
            Polynomial.C (veluB A B G.pos)) := by
        simp [WeierstrassCurve.Affine.polynomial, E', VeluStrip.shortCurve]
      have hmon : E'.polynomial.Monic := by
        rw [hpoly]; exact Polynomial.monic_X_pow_sub_C _ (by decide)
      have hdeg2 : E'.polynomial.natDegree = 2 := by
        rw [hpoly, Polynomial.natDegree_X_pow_sub_C]
      refine ⟨(r %ₘ E'.polynomial).coeff 0, (r %ₘ E'.polynomial).coeff 1, ?_⟩
      have hmod : AdjoinRoot.mk E'.polynomial r =
          AdjoinRoot.mk E'.polynomial (r %ₘ E'.polynomial) := by
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        exact ⟨r /ₘ E'.polynomial, by
          linear_combination (Polynomial.modByMonic_add_div r E'.polynomial).symm⟩
      rw [hmod]; congr 1
      have hlt : (r %ₘ E'.polynomial).natDegree ≤ 1 := by
        have hne1 : E'.polynomial ≠ 1 := fun h1 => by
          rw [h1, Polynomial.natDegree_one] at hdeg2; omega
        have := Polynomial.natDegree_modByMonic_lt r hmon hne1
        omega
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hlt]
      ring
    rw [hab] at hz ⊢
    change ψ (AdjoinRoot.of E'.polynomial a + AdjoinRoot.of E'.polynomial b *
      AdjoinRoot.root E'.polynomial) = 0 at hz
    have hψeq : Polynomial.aeval u a + Polynomial.aeval u b * v = 0 := by
      have hz' : mapP a + mapP b * v = 0 := by
        simpa only [ψ, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root] using hz
      simpa only [mapP, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def] using hz'
    have hab0 : a = 0 ∧ b = 0 := by
      by_cases hb : b = 0
      · subst hb; simp at hψeq
        exact ⟨by by_contra ha; exact hu_tr ⟨a, ha, hψeq⟩, rfl⟩
      · exfalso
        have hbu : Polynomial.aeval u b ≠ 0 :=
          fun h0 => hb (by by_contra h; exact hu_tr ⟨b, h, h0⟩)
        have hsq : Polynomial.aeval u (a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 +
            Polynomial.C (veluA A G.pos) * Polynomial.X +
            Polynomial.C (veluB A B G.pos))) = 0 := by
          simp only [map_sub, map_pow, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
            show algebraMap ℚ E.FunctionField = f from rfl]
          have hv_eq : v = -(Polynomial.aeval u a) / Polynomial.aeval u b := by
            rw [eq_div_iff hbu]; linear_combination hψeq
          have hv2 := huv_eq
          rw [hv_eq, div_pow, div_eq_iff (pow_ne_zero 2 hbu)] at hv2
          calc Polynomial.aeval u a ^ 2 - Polynomial.aeval u b ^ 2 *
                (u ^ 3 + f (veluA A G.pos) * u + f (veluB A B G.pos))
              = (-(Polynomial.aeval u a)) ^ 2 -
                (u ^ 3 + f (veluA A G.pos) * u + f (veluB A B G.pos)) * Polynomial.aeval u b ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hv2
        have hpoly0 : a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 +
            Polynomial.C (veluA A G.pos) * Polynomial.X +
            Polynomial.C (veluB A B G.pos)) = 0 := by
          by_contra hne; exact hu_tr ⟨_, hne, hsq⟩
        have hcd := poly_cubic_natDegree (veluA A G.pos) (veluB A B G.pos)
        have hdeg_lhs := congrArg Polynomial.natDegree (sub_eq_zero.mp hpoly0)
        rw [Polynomial.natDegree_pow,
          Polynomial.natDegree_mul (pow_ne_zero 2 hb) (fun h => by simp [h] at hcd),
          Polynomial.natDegree_pow, hcd] at hdeg_lhs
        omega
    simp [hab0.1, hab0.2]
  exact
    { toRingHom := IsFractionRing.lift hψ_inj
      commutes' := fun q => by
        change IsFractionRing.lift hψ_inj (algebraMap E'.CoordinateRing E'.FunctionField
          (algebraMap ℚ E'.CoordinateRing q)) = algebraMap ℚ E.FunctionField q
        rw [IsFractionRing.lift_algebraMap]
        change ψ (AdjoinRoot.of E'.polynomial (Polynomial.C q)) = f q
        simp [ψ, mapP] }

theorem velu_finite_iff_of_algHom_finite
    (hAlgHomFin : ∀ {A₁ B₁ A₂ B₂ : ℚ}
      [(VeluStrip.shortCurve A₁ B₁).IsElliptic] [(VeluStrip.shortCurve A₂ B₂).IsElliptic],
      ((VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
        (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField) →
      Finite (VeluStrip.shortCurve A₂ B₂).toAffine.Point →
      Finite (VeluStrip.shortCurve A₁ B₁).toAffine.Point)
    {A B : ℚ} (hΔ : VeluStrip.shortDisc A B ≠ 0) (G : VeluKernel A B) :
    Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
    Finite (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).toAffine.Point := by
  have hE : (VeluStrip.shortCurve A B).IsElliptic := (shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
  have hE' : (VeluStrip.shortCurve (veluA A G.pos) (veluB A B G.pos)).IsElliptic :=
    velu_quotient_isElliptic G hE
  exact ⟨@hAlgHomFin _ _ _ _ hE' hE (veluFuncFieldHom G), velu_finite_of_finite_quotient hΔ G⟩

end FunctionFieldHom

/-! ## Section 5: Computable Vélu Stripping Loop (`|T| ≤ 15`) -/

section StripLoop

/-- Rational `j`-invariant of `y^2 = x^3 + A * x + B`, matching `WeierstrassCurve.j`. -/
def shortJ (A B : ℚ) : ℚ := 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)

lemma shortCurve_j_eq_shortJ (A B : ℚ) [(VeluStrip.shortCurve A B).IsElliptic] :
    (VeluStrip.shortCurve A B).j = shortJ A B := by
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hunit : (VeluStrip.shortCurve A B).Δ ≠ 0 :=
      (WeierstrassCurve.isElliptic_iff _).mp inferInstance |>.ne_zero
    rw [VeluStrip.shortCurve_Δ, VeluStrip.shortDisc, h0, mul_zero] at hunit
    exact hunit rfl
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    VeluStrip.shortCurve_Δ, VeluStrip.shortDisc, shortJ]
  simp only [VeluStrip.shortCurve]
  field_simp [hΔ]; ring

private def isPrime17Bool (p : ℕ) : Bool :=
  decide (17 ≤ p ∧ ∀ d ∈ List.range p, 2 ≤ d → p % d ≠ 0)

private lemma isPrime17Bool_eq_true_iff (p : ℕ) :
    isPrime17Bool p = true ↔ 17 ≤ p ∧ Nat.Prime p := by
  unfold isPrime17Bool; rw [decide_eq_true_eq]
  refine and_congr_right fun hp17 => ?_
  constructor
  · intro hall
    refine Nat.prime_def_lt.mpr ⟨by omega, fun m hmlt hmd => ?_⟩
    by_contra hm1
    have hm0 : m ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hmd; omega
    exact hall m (List.mem_range.mpr hmlt) (by omega) (Nat.mod_eq_zero_of_dvd hmd)
  · intro hp d hd hd2 hmod
    have hlt := List.mem_range.mp hd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private lemma cIsPrime17Bool : Computable isPrime17Bool := by
  have hdiv : PrimrecRel (fun (d : ℕ) (p : ℕ) => ¬ 2 ≤ d ∨ p % d ≠ 0) :=
    PrimrecPred.or
      (PrimrecPred.not (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst))
      (PrimrecPred.not (Primrec.eq.comp
        (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)))
  have hpred : PrimrecPred (fun p : ℕ =>
      17 ≤ p ∧ ∀ d ∈ List.range p, ¬ 2 ≤ d ∨ p % d ≠ 0) :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 17) Primrec.id)
      (PrimrecRel.comp (PrimrecRel.forall_mem_list hdiv) Primrec.list_range Primrec.id)
  exact hpred.decide.to_comp.of_eq fun p => by
    unfold isPrime17Bool; apply decide_eq_decide.mpr
    refine and_congr_right fun _ => forall₂_congr fun d _ => ?_
    tauto

private def candList (A : ℚ) (T : List (ℚ × ℚ)) : List ((ℚ × ℚ) × ℕ) :=
  T.flatMap fun Q =>
    (List.range (T.length + 2)).filterMap fun p =>
      if isPrime17Bool p && decide (ratCurveNsmul A Q p = none) then some (Q, p) else none

private def findPrimeTors (A : ℚ) (T : List (ℚ × ℚ)) : Option ((ℚ × ℚ) × ℕ) :=
  (candList A T).head?

private abbrev CandS := ℚ × List (ℚ × ℚ)

private def candTestFn (q : CandS × (ℚ × ℚ)) (p : ℕ) : Option ((ℚ × ℚ) × ℕ) :=
  if isPrime17Bool p && optRatPairIsNone (ratCurveNsmul q.1.1 q.2 p) then some (q.2, p)
  else none

private def candInnerFn (t : CandS) (Q : ℚ × ℚ) : List ((ℚ × ℚ) × ℕ) :=
  (List.range (t.2.length + 2)).filterMap (candTestFn (t, Q))

private def candOuterFn (t : CandS) (p : (ℚ × ℚ) × List ((ℚ × ℚ) × ℕ)) :
    List ((ℚ × ℚ) × ℕ) :=
  candInnerFn t p.1 ++ p.2

private lemma cCandList : Computable (fun t : CandS => candList t.1 t.2) := by
  let X := (CandS × (ℚ × ℚ)) × ℕ
  have hA : Computable (fun x : X => x.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hQ : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
  have hp : Computable (fun x : X => x.2) := Computable.snd
  have hb1 : Computable (fun x : X => isPrime17Bool x.2) := cIsPrime17Bool.comp hp
  have hnsArg : Computable (fun x : X => ((x.1.1.1, x.1.2), x.2)) := (hA.pair hQ).pair hp
  have hns : Computable (fun x : X => ratCurveNsmul x.1.1.1 x.1.2 x.2) :=
    (Computable.comp
      (f := fun t : NsmulT => ratCurveNsmul t.1.1 t.1.2 t.2)
      (g := fun x : X => ((x.1.1.1, x.1.2), x.2))
      cRatCurveNsmul hnsArg).of_eq fun _ => rfl
  have hb2 : Computable (fun x : X => optRatPairIsNone (ratCurveNsmul x.1.1.1 x.1.2 x.2)) :=
    cOptRatPairIsNone.comp hns
  have hcond : Computable (fun x : X =>
      isPrime17Bool x.2 && optRatPairIsNone (ratCurveNsmul x.1.1.1 x.1.2 x.2)) :=
    cBoolAnd.comp hb1 hb2
  have hsome : Computable (fun x : X => some (x.1.2, x.2)) := cOptionSome.comp (hQ.pair hp)
  have htest : Computable₂ candTestFn :=
    (Computable.cond hcond hsome (Computable.const (none : Option ((ℚ × ℚ) × ℕ)))).of_eq
      fun x => by
        dsimp only [candTestFn]
        cases isPrime17Bool x.2 && optRatPairIsNone (ratCurveNsmul x.1.1.1 x.1.2 x.2) <;> rfl
  have hrng : Computable (fun q : CandS × (ℚ × ℚ) => List.range (q.1.2.length + 2)) :=
    cListRange.comp (cNatSucc.comp (cNatSucc.comp (cListLen.comp
      (Computable.snd.comp Computable.fst))))
  have hinner : Computable₂ candInnerFn := cListFilterMap hrng htest
  have houter : Computable₂ candOuterFn :=
    Primrec.list_append.to_comp.comp
      (hinner.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  refine (cListFoldr (f := Prod.snd) (g := fun _ : CandS => ([] : List ((ℚ × ℚ) × ℕ)))
    (h := candOuterFn)
    Computable.snd (Computable.const ([] : List ((ℚ × ℚ) × ℕ))) houter).of_eq fun t => ?_
  have haux : ∀ (l : List (ℚ × ℚ)),
      l.foldr (fun Q acc => candOuterFn t (Q, acc)) [] =
      l.flatMap fun Q => (List.range (t.2.length + 2)).filterMap fun p =>
        if isPrime17Bool p && decide (ratCurveNsmul t.1 Q p = none) then some (Q, p) else none := by
    intro l; induction l with
    | nil => rfl
    | cons Q Qs ih =>
      rw [List.foldr_cons, List.flatMap_cons, ih, candOuterFn, candInnerFn]
      congr 1; refine List.filterMap_congr fun p _ => ?_
      dsimp only [candTestFn]; cases ratCurveNsmul t.1 Q p <;> simp [optRatPairIsNone]
  exact haux t.2

private def stripOneStep (ab : ℚ × ℚ) : ℚ × ℚ :=
  let T := (NagellLutz.shortTorsionList ab.1 ab.2).dedup
  if T.length ≤ 15 then ab
  else
    match findPrimeTors ab.1 T with
    | none => ab
    | some (Q, p) => veluStep ab.1 ab.2 Q.1 Q.2 p

private def stripStepG (ab : ℚ × ℚ) (qp : (ℚ × ℚ) × ℕ) : ℚ × ℚ :=
  veluStep ab.1 ab.2 qp.1.1 qp.1.2 qp.2

private def stripTors (ab : ℚ × ℚ) : List (ℚ × ℚ) :=
  (NagellLutz.shortTorsionList ab.1 ab.2).dedup

private def stripCand (ab : ℚ × ℚ) : List ((ℚ × ℚ) × ℕ) :=
  candList ab.1 (stripTors ab)

private def stripFp (ab : ℚ × ℚ) : Option ((ℚ × ℚ) × ℕ) :=
  (stripCand ab).head?

private def stripMatchFn (ab : ℚ × ℚ) : ℚ × ℚ :=
  Option.casesOn (motive := fun _ => ℚ × ℚ) (stripFp ab) ab (stripStepG ab)

private lemma cStripDone : Computable (fun ab : ℚ × ℚ => decide ((stripTors ab).length ≤ 15)) := by
  have hT : Computable stripTors :=
    (cDedup.comp NagellLutz.computable_shortTorsionList).of_eq fun _ => rfl
  have hlen : Computable (fun ab : ℚ × ℚ => (stripTors ab).length) :=
    (cListLen.comp hT).of_eq fun _ => rfl
  exact (Computable.comp (f := fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (g := fun ab : ℚ × ℚ => ((stripTors ab).length, 15))
    cNatLe (hlen.pair (Computable.const (15 : ℕ)))).of_eq fun _ => rfl

private lemma cStripOneStep : Computable stripOneStep := by
  have hT : Computable stripTors :=
    (cDedup.comp NagellLutz.computable_shortTorsionList).of_eq fun _ => rfl
  have hcond : Computable (fun ab : ℚ × ℚ => decide ((stripTors ab).length ≤ 15)) := cStripDone
  have hcand : Computable stripCand :=
    (Computable.comp
      (f := fun t : CandS => candList t.1 t.2)
      (g := fun ab : ℚ × ℚ => (ab.1, stripTors ab))
      cCandList (Computable.fst.pair hT)).of_eq fun _ => rfl
  have hfp : Computable stripFp := (cListHead?.comp hcand).of_eq fun _ => rfl
  have hstepG : Computable₂ stripStepG :=
    (Computable.comp
      (f := fun t : (ℚ × ℚ) × (ℚ × ℚ) × ℕ => veluStep t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2)
      (g := fun x : (ℚ × ℚ) × ((ℚ × ℚ) × ℕ) => (x.1, x.2))
      veluStep_computable (Computable.fst.pair Computable.snd)).of_eq fun _ => rfl
  have hmatch : Computable stripMatchFn :=
    (cOptionCasesOn (o := stripFp) (f := id) (g := stripStepG)
      hfp Computable.id hstepG).of_eq fun _ => rfl
  have hres : Computable (fun ab : ℚ × ℚ =>
      cond (decide ((stripTors ab).length ≤ 15)) ab (stripMatchFn ab)) :=
    Computable.cond hcond Computable.id hmatch
  refine hres.of_eq fun ab => ?_
  have heq : stripOneStep ab = if (stripTors ab).length ≤ 15 then ab
      else match stripFp ab with | none => ab | some (Q, p) => stripStepG ab (Q, p) := rfl
  rw [heq]
  by_cases h15 : (stripTors ab).length ≤ 15
  · rw [decide_eq_true h15, Bool.cond_true, ite_eq_left h15]
  · rw [decide_eq_false h15, Bool.cond_false, ite_eq_right h15]
    dsimp only [stripMatchFn]
    cases stripFp ab with
    | none => rfl
    | some qp => rcases qp with ⟨Q, p⟩; rfl

private lemma card_le_torsion_length {A B x y : ℚ} {p : ℕ}
    [(VeluStrip.shortCurve A B).IsElliptic]
    (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x y)
    (hp : p.Prime)
    (hord : addOrderOf (Point.some x y hns : (VeluStrip.shortCurve A B).toAffine.Point) = p) :
    p ≤ (NagellLutz.shortTorsionList A B).dedup.length + 1 := by
  let P : (VeluStrip.shortCurve A B).toAffine.Point := Point.some x y hns
  let T := (NagellLutz.shortTorsionList A B).dedup
  let f : Fin (p - 1) → ℚ × ℚ := fun k =>
    match (k.val + 1) • P with
    | .zero => (0, 0)
    | .some u v _ => (u, v)
  have hinj : Function.Injective f := by
    intro k₁ k₂ hk
    cases e₁ : (k₁.val + 1) • P with
    | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) e₁)
    | some x₁ y₁ h₁ =>
      cases e₂ : (k₂.val + 1) • P with
      | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) e₂)
      | some x₂ y₂ h₂ =>
        dsimp only [f] at hk; rw [e₁, e₂] at hk
        have hxy : x₁ = x₂ ∧ y₁ = y₂ := Prod.mk.inj hk
        have hpt : (k₁.val + 1) • P = (k₂.val + 1) • P := by
          rw [e₁, e₂]; rcases hxy with ⟨rfl, rfl⟩; rfl
        have := cyclic_nsmul_eq_imp_eq hord (by omega) (by omega) (by omega) (by omega) hpt
        exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ T.toFinset := by
    have : (NagellLutz.shortCurve A B).IsElliptic := ‹(VeluStrip.shortCurve A B).IsElliptic›
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    cases e : (k.val + 1) • P with
    | zero => exact False.elim (cyclic_nsmul_ne_zero hord (by omega) (by omega) e)
    | some u v huv =>
      dsimp only [f]; rw [e, List.mem_toFinset, List.mem_dedup]
      refine (NagellLutz.mem_shortTorsionList_iff A B u v).mpr ⟨huv, p, hp.pos, ?_⟩
      change p • (Point.some u v huv : (VeluStrip.shortCurve A B).toAffine.Point) = 0
      rw [show (Point.some u v huv : (VeluStrip.shortCurve A B).toAffine.Point) = (k.val + 1) • P
        from e.symm, ← mul_nsmul, mul_comm, mul_nsmul,
        show p • P = 0 by rw [← hord]; exact addOrderOf_nsmul_eq_zero P, nsmul_zero]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
    List.toFinset_card_of_nodup (List.nodup_dedup _)] at hcard
  omega

/-- Parametrized Vélu stripping loop terminating via A1's 5-adic `j`-valuation descent. -/
theorem velu_strip_to_16
    (hAlgHomFin : ∀ {A₁ B₁ A₂ B₂ : ℚ}
      [(VeluStrip.shortCurve A₁ B₁).IsElliptic] [(VeluStrip.shortCurve A₂ B₂).IsElliptic],
      ((VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
        (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField) →
      Finite (VeluStrip.shortCurve A₂ B₂).toAffine.Point →
      Finite (VeluStrip.shortCurve A₁ B₁).toAffine.Point)
    (hMazur : ∀ (A B : ℚ), VeluStrip.shortDisc A B ≠ 0 →
      16 ≤ (NagellLutz.shortTorsionList A B).dedup.length →
      ∃ (x y : ℚ) (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x y) (p : ℕ),
        (x, y) ∈ NagellLutz.shortTorsionList A B ∧
        p.Prime ∧ 17 ≤ p ∧
        addOrderOf (Point.some x y hns : (VeluStrip.shortCurve A B).toAffine.Point) = p)
    (hDescent : ∀ (A B : ℚ) (hΔ : VeluStrip.shortDisc A B ≠ 0)
      (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p)
      (P : (VeluStrip.shortCurve A B).toAffine.Point) (hord : addOrderOf P = p),
      let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega))
        (hord ▸ addOrderOf_nsmul_eq_zero P)
      let A' := veluA A G.pos
      let B' := veluB A B G.pos
      padicValRat 5 (shortJ A B) < 0 ∧
      padicValRat 5 (shortJ A' B') < 0 ∧
      (p : ℤ) * padicValRat 5 (shortJ A' B') = padicValRat 5 (shortJ A B)) :
    ∃ strip : ℚ × ℚ → ℚ × ℚ × List ℚ,
      Computable strip ∧
      ∀ (A B : ℚ), VeluStrip.shortDisc A B ≠ 0 →
        let (A', B', xs) := strip (A, B)
        VeluStrip.shortDisc A' B' ≠ 0 ∧
        (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
          Finite (VeluStrip.shortCurve A' B').toAffine.Point) ∧
        xs.Nodup ∧ xs.length ≤ 15 ∧
        (NagellLutz.shortTorsionList A' B').dedup.length ≤ 15 ∧
        ∀ (x y : ℚ) (hns : (VeluStrip.shortCurve A' B').toAffine.Nonsingular x y),
          (∃ n : ℕ, 0 < n ∧ n • (Point.some x y hns :
            (VeluStrip.shortCurve A' B').toAffine.Point) = 0) → x ∈ xs := by
  have hstep_spec : ∀ (A B : ℚ) (hΔ : VeluStrip.shortDisc A B ≠ 0),
      16 ≤ (NagellLutz.shortTorsionList A B).dedup.length →
      VeluStrip.shortDisc (stripOneStep (A, B)).1 (stripOneStep (A, B)).2 ≠ 0 ∧
      (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
        Finite (VeluStrip.shortCurve (stripOneStep (A, B)).1 (stripOneStep (A, B)).2).toAffine.Point) ∧
      (-padicValRat 5 (shortJ (stripOneStep (A, B)).1 (stripOneStep (A, B)).2)).toNat <
        (-padicValRat 5 (shortJ A B)).toNat := by
    intro A B hΔ hlen
    have : (VeluStrip.shortCurve A B).IsElliptic := (shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
    have : (NagellLutz.shortCurve A B).IsElliptic := (shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
    let T := (NagellLutz.shortTorsionList A B).dedup
    have hfind_ne : findPrimeTors A T ≠ none := by
      obtain ⟨x, y, hns, p, hmem, hp, hp17, hord⟩ := hMazur A B hΔ hlen
      have hp_le : p ≤ T.length + 1 := card_le_torsion_length hns hp hord
      have hin : ((x, y), p) ∈ candList A T := by
        unfold candList; rw [List.mem_flatMap]
        refine ⟨(x, y), List.mem_dedup.mpr hmem, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp_le), ?_⟩
        have hz : ratCurveNsmul A (x, y) p = none := by
          rw [ratCurveNsmul_sound hns p, ← hord, addOrderOf_nsmul_eq_zero]; rfl
        have hbp : isPrime17Bool p = true := (isPrime17Bool_eq_true_iff p).mpr ⟨hp17, hp⟩
        simp [hbp, hz]
      intro hnone; unfold findPrimeTors at hnone
      cases hc : candList A T with
      | nil => rw [hc] at hin; simp at hin
      | cons _ _ => rw [hc] at hnone; simp at hnone
    cases hfp : findPrimeTors A T with
    | none => exact False.elim (hfind_ne hfp)
    | some qp =>
      rcases qp with ⟨⟨x₀, y₀⟩, p⟩
      have hmem_c : ((x₀, y₀), p) ∈ candList A T := List.mem_of_mem_head? hfp
      unfold candList at hmem_c; rw [List.mem_flatMap] at hmem_c
      rcases hmem_c with ⟨Q', hQ'T, hQ'f⟩
      rw [List.mem_filterMap] at hQ'f
      rcases hQ'f with ⟨p', _, hp'opt⟩
      by_cases hb : (isPrime17Bool p' && decide (ratCurveNsmul A Q' p' = none)) = true
      · rw [ite_eq_left hb] at hp'opt
        have hpair : (Q', p') = ((x₀, y₀), p) := Option.some.inj hp'opt
        have hQeq : Q' = (x₀, y₀) := congrArg Prod.fst hpair
        have hpeq : p' = p := congrArg Prod.snd hpair
        subst Q' p'
        obtain ⟨hbp, hzd⟩ := Bool.and_eq_true_iff.mp hb
        obtain ⟨hp17, hp⟩ := (isPrime17Bool_eq_true_iff p).mp hbp
        have hz : ratCurveNsmul A (x₀, y₀) p = none := of_decide_eq_true hzd
        have hmem_t : (x₀, y₀) ∈ NagellLutz.shortTorsionList A B := List.mem_dedup.mp hQ'T
        obtain ⟨hns, _, _, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B x₀ y₀).mp hmem_t
        have hpP : p • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
          rw [ratCurveNsmul_sound hns p] at hz
          cases he : p • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) with
          | zero => rfl
          | some _ _ _ => rw [he] at hz; simp [ptToOpt] at hz
        have hord : addOrderOf (Point.some x₀ y₀ hns :
            (VeluStrip.shortCurve A B).toAffine.Point) = p :=
          (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hpP)).resolve_left fun h1 => by
            have h1P : (1 : ℕ) • (Point.some x₀ y₀ hns :
                (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
              rw [← h1]; exact addOrderOf_nsmul_eq_zero _
            rw [one_nsmul] at h1P
            exact Point.some_ne_zero hns h1P
        let G := VeluKernel.ofCyclic (Point.some x₀ y₀ hns) p
          (hp.odd_of_ne_two (by omega)) hpP
        have hstep_eq : stripOneStep (A, B) = (veluA A G.pos, veluB A B G.pos) := by
          unfold stripOneStep
          change (if T.length ≤ 15 then (A, B) else match findPrimeTors A T with
            | none => (A, B) | some (Q, q) => veluStep A B Q.1 Q.2 q) = _
          have hnotle : ¬ T.length ≤ 15 :=
            Nat.not_le_of_gt (lt_of_lt_of_le (by decide : 15 < 16) hlen)
          rw [ite_eq_right hnotle, hfp]
          exact veluStep_spec hΔ hp hp17 hns hord
        rw [hstep_eq]
        obtain ⟨hv0, hv1, hmul⟩ := hDescent A B hΔ p hp hp17 (Point.some x₀ y₀ hns) hord
        dsimp only at hv0 hv1 hmul ⊢
        refine ⟨velu_disc_ne_zero G hΔ, velu_finite_iff_of_algHom_finite hAlgHomFin hΔ G, ?_⟩
        have hp17' : (17 : ℤ) ≤ p := by exact_mod_cast hp17
        have hlt : -padicValRat 5 (shortJ (veluA A G.pos) (veluB A B G.pos)) <
            -padicValRat 5 (shortJ A B) := by
          have h1 : padicValRat 5 (shortJ (veluA A G.pos) (veluB A B G.pos)) < 0 := hv1
          have h2 : (p : ℤ) * padicValRat 5 (shortJ (veluA A G.pos) (veluB A B G.pos)) =
              padicValRat 5 (shortJ A B) := hmul
          nlinarith
        have h1 : padicValRat 5 (shortJ (veluA A G.pos) (veluB A B G.pos)) < 0 := hv1
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith [h1]),
          Int.toNat_of_nonneg (by linarith [hv0])]
        exact hlt
      · rw [ite_eq_right hb] at hp'opt; cases hp'opt
  let doneBool : ℚ × ℚ → Bool := fun ab =>
    decide ((NagellLutz.shortTorsionList ab.1 ab.2).dedup.length ≤ 15)
  have cDone : Computable doneBool := cStripDone.of_eq fun _ => rfl
  let iterStep : ℚ × ℚ → ℕ → ℚ × ℚ := fun ab n => stripOneStep^[n] ab
  have cIter : Computable₂ iterStep := by
    have hst : Computable₂ (fun (_t : (ℚ × ℚ) × ℕ) (p : ℕ × (ℚ × ℚ)) => stripOneStep p.2) :=
      (Computable.comp (f := stripOneStep)
        (g := fun x : ((ℚ × ℚ) × ℕ) × (ℕ × (ℚ × ℚ)) => x.2.2)
        cStripOneStep (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
    have hrun : Computable (fun t : (ℚ × ℚ) × ℕ =>
        Nat.rec (motive := fun _ => ℚ × ℚ) t.1 (fun _ acc => stripOneStep acc) t.2) :=
      Computable.nat_rec (f := Prod.snd) (g := Prod.fst)
        (h := fun (_t : (ℚ × ℚ) × ℕ) (p : ℕ × (ℚ × ℚ)) => stripOneStep p.2)
        Computable.snd Computable.fst hst
    refine hrun.of_eq fun ⟨ab, n⟩ => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      change stripOneStep (Nat.rec ab (fun _ acc => stripOneStep acc) n) = _
      rw [ih]; exact (Function.iterate_succ_apply' stripOneStep n ab).symm
  let findN : ℚ × ℚ →. ℕ := fun ab => Nat.rfind fun n => Part.some (doneBool (iterStep ab n))
  have pFindN : Partrec findN := by
    have hc : Computable (fun t : (ℚ × ℚ) × ℕ => doneBool (iterStep t.1 t.2)) :=
      (Computable.comp (f := doneBool) (g := fun t : (ℚ × ℚ) × ℕ => iterStep t.1 t.2)
        cDone cIter).of_eq fun _ => rfl
    exact Partrec.rfind hc.partrec
  have hterm : ∀ (A B : ℚ), VeluStrip.shortDisc A B ≠ 0 →
      ∃ n : ℕ, doneBool (iterStep (A, B) n) = true := by
    suffices ∀ m : ℕ, ∀ A B : ℚ, VeluStrip.shortDisc A B ≠ 0 →
        (-padicValRat 5 (shortJ A B)).toNat ≤ m →
        ∃ n : ℕ, doneBool (iterStep (A, B) n) = true by
      exact fun A B hΔ => this _ A B hΔ le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A B hΔ hm
      by_cases h15 : (NagellLutz.shortTorsionList A B).dedup.length ≤ 15
      · exact ⟨0, by simp [doneBool, iterStep, h15]⟩
      · obtain ⟨hΔ', _, hlt⟩ := hstep_spec A B hΔ (by omega)
        obtain ⟨n', hn'⟩ := ih _ (lt_of_lt_of_le hlt hm) _ _ hΔ' le_rfl
        exact ⟨n' + 1, by simpa [iterStep, Function.iterate_succ_apply] using hn'⟩
  let isBadDisc : ℚ × ℚ → Bool := fun ab =>
    decide (4 * ab.1 * ab.1 * ab.1 + 27 * ab.2 * ab.2 = 0)
  have cBadDisc : Computable isBadDisc := by
    have hA : Computable (fun ab : ℚ × ℚ => ab.1) := Computable.fst
    have hB : Computable (fun ab : ℚ × ℚ => ab.2) := Computable.snd
    have h4A : Computable (fun ab : ℚ × ℚ => (4 : ℚ) * ab.1) :=
      cRatMul.comp (Computable.const (4 : ℚ)) hA
    have h4A2 : Computable (fun ab : ℚ × ℚ => (4 : ℚ) * ab.1 * ab.1) := cRatMul.comp h4A hA
    have h4A3 : Computable (fun ab : ℚ × ℚ => (4 : ℚ) * ab.1 * ab.1 * ab.1) := cRatMul.comp h4A2 hA
    have h27B : Computable (fun ab : ℚ × ℚ => (27 : ℚ) * ab.2) :=
      cRatMul.comp (Computable.const (27 : ℚ)) hB
    have h27B2 : Computable (fun ab : ℚ × ℚ => (27 : ℚ) * ab.2 * ab.2) := cRatMul.comp h27B hB
    have hsum : Computable (fun ab : ℚ × ℚ =>
        (4 : ℚ) * ab.1 * ab.1 * ab.1 + (27 : ℚ) * ab.2 * ab.2) := cRatAdd.comp h4A3 h27B2
    exact (cRatEqB.comp hsum (Computable.const (0 : ℚ))).of_eq fun ab => by
      dsimp only [isBadDisc, ratEqB]; by_cases h : 4 * ab.1 * ab.1 * ab.1 + 27 * ab.2 * ab.2 = 0 <;>
        simp [h]
  let go : ℚ × ℚ →. ℚ × ℚ × List ℚ := fun ab =>
    cond (isBadDisc ab) (Part.some (0, 0, []))
      ((findN ab).map fun n =>
        let ab' := iterStep ab n
        (ab'.1, ab'.2, ((NagellLutz.shortTorsionList ab'.1 ab'.2).dedup.map Prod.fst).dedup))
  have pGo : Partrec go := by
    have hfstMap : Primrec (fun l : List (ℚ × ℚ) => l.map Prod.fst) :=
      Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
    have hT0 : Computable stripTors :=
      (cDedup.comp NagellLutz.computable_shortTorsionList).of_eq fun _ => rfl
    have hT' : Computable (fun t : (ℚ × ℚ) × ℕ => stripTors (iterStep t.1 t.2)) :=
      (Computable.comp (f := stripTors) (g := fun t : (ℚ × ℚ) × ℕ => iterStep t.1 t.2)
        hT0 cIter).of_eq fun _ => rfl
    have hmapL : Computable (fun t : (ℚ × ℚ) × ℕ => (stripTors (iterStep t.1 t.2)).map Prod.fst) :=
      (Computable.comp (f := fun l : List (ℚ × ℚ) => l.map Prod.fst)
        (g := fun t : (ℚ × ℚ) × ℕ => stripTors (iterStep t.1 t.2))
        hfstMap.to_comp hT').of_eq fun _ => rfl
    have hxs : Computable (fun t : (ℚ × ℚ) × ℕ =>
        ((stripTors (iterStep t.1 t.2)).map Prod.fst).dedup) :=
      (Computable.comp (f := @List.dedup ℚ _)
        (g := fun t : (ℚ × ℚ) × ℕ => (stripTors (iterStep t.1 t.2)).map Prod.fst)
        cDedup hmapL).of_eq fun _ => rfl
    have hfstI : Computable (fun t : (ℚ × ℚ) × ℕ => (iterStep t.1 t.2).1) :=
      (Computable.comp (f := Prod.fst) (g := fun t : (ℚ × ℚ) × ℕ => iterStep t.1 t.2)
        Computable.fst cIter).of_eq fun _ => rfl
    have hsndI : Computable (fun t : (ℚ × ℚ) × ℕ => (iterStep t.1 t.2).2) :=
      (Computable.comp (f := Prod.snd) (g := fun t : (ℚ × ℚ) × ℕ => iterStep t.1 t.2)
        Computable.snd cIter).of_eq fun _ => rfl
    have hmapFn : Computable₂ (fun (ab : ℚ × ℚ) (n : ℕ) =>
        let ab' := iterStep ab n
        (ab'.1, ab'.2, ((NagellLutz.shortTorsionList ab'.1 ab'.2).dedup.map Prod.fst).dedup)) :=
      (hfstI.pair (hsndI.pair hxs)).of_eq fun _ => rfl
    exact Partrec.cond cBadDisc (Computable.const ((0 : ℚ), (0 : ℚ), ([] : List ℚ))).partrec
      (pFindN.map hmapFn)
  have hspec : ∀ ab : ℚ × ℚ, ∃ res ∈ go ab,
      VeluStrip.shortDisc ab.1 ab.2 ≠ 0 →
      VeluStrip.shortDisc res.1 res.2.1 ≠ 0 ∧
      (Finite (VeluStrip.shortCurve ab.1 ab.2).toAffine.Point ↔
        Finite (VeluStrip.shortCurve res.1 res.2.1).toAffine.Point) ∧
      res.2.2.Nodup ∧ res.2.2.length ≤ 15 ∧
      (NagellLutz.shortTorsionList res.1 res.2.1).dedup.length ≤ 15 ∧
      ∀ (x y : ℚ) (hns : (VeluStrip.shortCurve res.1 res.2.1).toAffine.Nonsingular x y),
        (∃ k : ℕ, 0 < k ∧ k • (Point.some x y hns :
          (VeluStrip.shortCurve res.1 res.2.1).toAffine.Point) = 0) → x ∈ res.2.2 := by
    intro ⟨A, B⟩
    by_cases h0 : 4 * A * A * A + 27 * B * B = 0
    · refine ⟨(0, 0, []), by simp [go, isBadDisc, h0], fun hΔ => ?_⟩
      exact False.elim ((shortDisc_ne_zero_iff_poly A B).mp hΔ (by linear_combination h0))
    · have hΔ : VeluStrip.shortDisc A B ≠ 0 :=
        (shortDisc_ne_zero_iff_poly A B).mpr fun he => h0 (by linear_combination he)
      have hdom : (findN (A, B)).Dom :=
        Nat.rfind_dom.mpr (let ⟨n, hn⟩ := hterm A B hΔ; ⟨n, by simp [hn]⟩)
      let n := (findN (A, B)).get hdom
      have hn_mem : n ∈ findN (A, B) := Part.get_mem hdom
      have hn_done : doneBool (iterStep (A, B) n) = true := by
        simpa using Nat.rfind_spec hn_mem
      have hinv : ∀ k : ℕ,
          VeluStrip.shortDisc (iterStep (A, B) k).1 (iterStep (A, B) k).2 ≠ 0 ∧
          (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
            Finite (VeluStrip.shortCurve (iterStep (A, B) k).1
              (iterStep (A, B) k).2).toAffine.Point) := by
        intro k
        induction k with
        | zero => exact ⟨hΔ, Iff.rfl⟩
        | succ k ih =>
          have hiter : iterStep (A, B) (k + 1) = stripOneStep (iterStep (A, B) k) :=
            Function.iterate_succ_apply' stripOneStep k (A, B)
          rw [hiter]
          by_cases h15 : (NagellLutz.shortTorsionList (iterStep (A, B) k).1
              (iterStep (A, B) k).2).dedup.length ≤ 15
          · have heq : stripOneStep (iterStep (A, B) k) = iterStep (A, B) k := by
              unfold stripOneStep; rw [ite_eq_left h15]
            rw [heq]; exact ih
          · obtain ⟨hΔ', hiff', _⟩ := hstep_spec _ _ ih.1 (by omega)
            exact ⟨hΔ', ih.2.trans hiff'⟩
      let ab' := iterStep (A, B) n
      let xs := ((NagellLutz.shortTorsionList ab'.1 ab'.2).dedup.map Prod.fst).dedup
      have hle15 : (NagellLutz.shortTorsionList ab'.1 ab'.2).dedup.length ≤ 15 :=
        of_decide_eq_true hn_done
      refine ⟨(ab'.1, ab'.2, xs), ?_, fun _ => ⟨(hinv n).1, (hinv n).2, List.nodup_dedup _, ?_, hle15, ?_⟩⟩
      · have hf : isBadDisc (A, B) = false := decide_eq_false h0
        simp only [go, hf, Bool.cond_false, Part.mem_map_iff]
        exact ⟨n, hn_mem, rfl⟩
      · exact ((List.dedup_sublist _).length_le).trans (by rw [List.length_map]; exact hle15)
      · intro x y hns htors
        rw [List.mem_dedup, List.mem_map]
        refine ⟨(x, y), List.mem_dedup.mpr ?_, rfl⟩
        have : (NagellLutz.shortCurve ab'.1 ab'.2).IsElliptic :=
          (shortDisc_ne_zero_iff_isElliptic ab'.1 ab'.2).mp (hinv n).1
        exact (NagellLutz.mem_shortTorsionList_iff ab'.1 ab'.2 x y).mpr
          (let ⟨k, hk, hkz⟩ := htors; ⟨hns, k, hk, hkz⟩)
  exact ⟨fun ab => Classical.choose (hspec ab),
    pGo.of_eq_tot fun ab => (Classical.choose_spec (hspec ab)).1,
    fun A B hΔ => (Classical.choose_spec (hspec (A, B))).2 hΔ⟩

end StripLoop

/-! ## Section 6: Degree-`≤ 51` Short Weierstrass Abscissa-Deletion Emitter -/

section CurveDeleteXs

private abbrev Code := List (ℤ × ℕ × ℕ)

private noncomputable def codePoly (l : Code) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

private def codeMul (l₁ l₂ : Code) : Code :=
  l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)

private lemma codePoly_append (l₁ l₂ : Code) :
    codePoly (l₁ ++ l₂) = codePoly l₁ + codePoly l₂ := by
  simp [codePoly]

private lemma codePoly_cons (t : ℤ × ℕ × ℕ) (l : Code) :
    codePoly (t :: l) =
      MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + codePoly l := by
  simp [codePoly]

private lemma codePoly_mul (l₁ l₂ : Code) :
    codePoly (codeMul l₁ l₂) = codePoly l₁ * codePoly l₂ := by
  have hsingle : ∀ (t₁ : ℤ × ℕ × ℕ) (l : Code),
      codePoly (l.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)) =
      MvPolynomial.C t₁.1 * MvPolynomial.X 0 ^ t₁.2.1 * MvPolynomial.X 1 ^ t₁.2.2 *
        codePoly l := by
    intro t₁ l
    induction l with
    | nil => simp [codePoly]
    | cons t₂ l ih =>
      rw [List.map_cons, codePoly_cons, codePoly_cons, ih, mul_add]
      congr 1; simp only [map_mul, pow_add]; ring
  induction l₁ with
  | nil => simp [codeMul, codePoly]
  | cons t₁ l₁ ih =>
    change codePoly ((l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)) ++
      codeMul l₁ l₂) = _
    rw [codePoly_append, hsingle, ih, codePoly_cons, add_mul]

private lemma cCodeMul : Computable₂ codeMul := by
  have hterm : Primrec₂ (fun (t₁ : ℤ × ℕ × ℕ) (t₂ : ℤ × ℕ × ℕ) =>
      (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)) :=
    (NagellLutz.pIntMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hinner : Primrec₂ (fun (t₁ : ℤ × ℕ × ℕ) (l₂ : Code) =>
      l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)) :=
    Primrec.list_map Primrec.snd (hterm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.list_flatMap Primrec.fst
    (hinner.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to_comp

private def linFactor (a : ℚ) : Code := [((a.den : ℤ), 1, 0), (-a.num, 0, 0)]

private lemma cLinFactor : Computable linFactor :=
  Computable.list_cons.comp
    ((NagellLutz.pIntOfNat.to_comp.comp NagellLutz.cRatDen).pair (Computable.const ((1 : ℕ), (0 : ℕ))))
    (Computable.list_cons.comp
      ((NagellLutz.pIntNeg.to_comp.comp NagellLutz.cRatNum).pair (Computable.const ((0 : ℕ), (0 : ℕ))))
      (Computable.const ([] : Code)))

private def maskCode (xs : List ℚ) : Code :=
  xs.foldr (fun a r => codeMul (linFactor a) r) [(1, 0, 0)]

private lemma cMaskCode : Computable maskCode :=
  cListFoldr (h := fun (_ : List ℚ) (p : ℚ × Code) => codeMul (linFactor p.1) p.2)
    Computable.id (Computable.const ([(1, 0, 0)] : Code))
    (cCodeMul.comp (cLinFactor.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))

private lemma codePoly_maskCode (xs : List ℚ) :
    codePoly (maskCode xs) =
      (xs.map fun a => MvPolynomial.C (a.den : ℤ) * MvPolynomial.X 0 - MvPolynomial.C a.num).prod := by
  induction xs with
  | nil => simp [maskCode, codePoly]
  | cons a xs ih =>
    change codePoly (codeMul (linFactor a) (maskCode xs)) = _
    rw [codePoly_mul, ih, List.map_cons, List.prod_cons]
    have ha : codePoly (linFactor a) =
        MvPolynomial.C (a.den : ℤ) * MvPolynomial.X 0 - MvPolynomial.C a.num := by
      simp [linFactor, codePoly, sub_eq_add_neg]
    rw [ha]

private lemma aeval_maskCode_eq_zero_iff (xs : List ℚ) (u : ℚ × ℚ) :
    MvPolynomial.aeval ![u.1, u.2] (codePoly (maskCode xs)) = 0 ↔ u.1 ∈ xs := by
  rw [codePoly_maskCode, map_list_prod, List.map_map, List.prod_eq_zero_iff]
  simp only [List.mem_map, Function.comp_apply, map_sub, map_mul, eq_intCast,
    map_intCast, map_natCast, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hu : u.1 = a := by
      rw [← Rat.num_div_den a, eq_div_iff hden]; linarith
    exact hu ▸ ha
  · intro hmem
    refine ⟨u.1, hmem, ?_⟩
    have hden : (u.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.1.den_nz
    have := Rat.num_div_den u.1
    calc (u.1.den : ℚ) * u.1 - (u.1.num : ℚ)
        = (u.1.den : ℚ) * ((u.1.num : ℚ) / (u.1.den : ℚ)) - (u.1.num : ℚ) := by rw [this]
      _ = 0 := by rw [mul_div_cancel₀ _ hden, sub_self]

private lemma totalDegree_maskCode_le (xs : List ℚ) :
    (codePoly (maskCode xs)).totalDegree ≤ xs.length := by
  rw [codePoly_maskCode]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (a.den : ℤ) * MvPolynomial.X 0 - MvPolynomial.C a.num :
        MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_C]; omega
    omega

private def pickShiftOk (A B : ℚ) (xs : List ℚ) (c : ℕ) : Bool :=
  xs.all fun a => decide ((c : ℚ) * (c : ℚ) ≠ a * a * a + A * a + B)

private def pickShiftC (A B : ℚ) (xs : List ℚ) : ℕ :=
  ((List.range (xs.length + 1)).find? (pickShiftOk A B xs)).getD 0

private lemma pickShiftC_spec (A B : ℚ) (xs : List ℚ) :
    ∀ a ∈ xs, ((pickShiftC A B xs : ℕ) : ℚ) ^ 2 ≠ a ^ 3 + A * a + B := by
  have hex : ∃ c ∈ List.range (xs.length + 1), pickShiftOk A B xs c = true := by
    by_contra hnot; push Not at hnot
    let f : ℕ → ℚ := fun c => (c : ℚ) ^ 2
    let g : ℚ → ℚ := fun a => a ^ 3 + A * a + B
    have hf_inj : Set.InjOn f (Set.univ : Set ℕ) := fun c₁ _ c₂ _ h => by
      have hsq : (c₁ : ℝ) ^ 2 = (c₂ : ℝ) ^ 2 := by
        have : ((c₁ : ℚ) ^ 2 : ℚ) = ((c₂ : ℚ) ^ 2 : ℚ) := h
        exact_mod_cast this
      have : (c₁ : ℝ) = (c₂ : ℝ) := by nlinarith
      exact_mod_cast this
    have hsub : (Finset.range (xs.length + 1)).image f ⊆ xs.toFinset.image g := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
      have hfail : pickShiftOk A B xs c ≠ true := hnot c (List.mem_range.mpr (Finset.mem_range.mp hc))
      unfold pickShiftOk at hfail
      change ¬ (xs.all fun a => decide ((c : ℚ) * (c : ℚ) ≠ a * a * a + A * a + B)) = true at hfail
      simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_not] at hfail
      rcases hfail with ⟨a, ha, heq⟩
      exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, by dsimp [f, g]; linear_combination -heq⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hf_inj.mono (Set.subset_univ _)), Finset.card_range] at hcard
    have hle : (xs.toFinset.image g).card ≤ xs.length :=
      (Finset.card_image_le).trans (List.toFinset_card_le xs)
    omega
  obtain ⟨c₀, hc₀, hok⟩ := hex
  have hfind : ∃ c, (List.range (xs.length + 1)).find? (pickShiftOk A B xs) = some c := by
    by_contra hnone; push Not at hnone
    have : (List.range (xs.length + 1)).find? (pickShiftOk A B xs) = none := by
      cases hf : (List.range (xs.length + 1)).find? (pickShiftOk A B xs) with
      | none => rfl
      | some c => exact False.elim (hnone c hf)
    have hall := List.find?_eq_none.mp this c₀ hc₀
    rw [hok] at hall; simp at hall
  obtain ⟨c, hc⟩ := hfind
  have hsat : pickShiftOk A B xs c = true := List.find?_some hc
  unfold pickShiftOk at hsat
  simp only [List.all_eq_true, decide_eq_true_eq] at hsat
  intro a ha heq
  have hpc : pickShiftC A B xs = c := by unfold pickShiftC; rw [hc]; rfl
  rw [hpc] at heq
  exact hsat a ha (by linear_combination heq)

private abbrev PickS := (ℚ × ℚ) × List ℚ
private abbrev PickQ := (PickS × ℕ) × ℚ
private abbrev PickX := (PickS × ℕ) × (ℚ × Bool)

private def pickPredFn (q : PickQ) : Bool :=
  !ratEqB ((q.1.2 : ℚ) * (q.1.2 : ℚ)) (q.2 * q.2 * q.2 + q.1.1.1.1 * q.2 + q.1.1.1.2)

private def pickStepB (tc : PickS × ℕ) (p : ℚ × Bool) : Bool :=
  pickPredFn (tc, p.1) && p.2

private def pickFindStep (t : PickS) (p : ℕ × Option ℕ) : Option ℕ :=
  cond (pickShiftOk t.1.1 t.1.2 t.2 p.1) (some p.1) p.2

private lemma cPickShiftC : Computable (fun t : PickS => pickShiftC t.1.1 t.1.2 t.2) := by
  have hc : Computable (fun q : PickQ => (q.1.2 : ℚ)) :=
    pRatOfNat.to_comp.comp (Computable.snd.comp Computable.fst)
  have ha : Computable (fun q : PickQ => q.2) := Computable.snd
  have hA' : Computable (fun q : PickQ => q.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hB' : Computable (fun q : PickQ => q.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hc2 := cRatMul.comp hc hc
  have ha2 := cRatMul.comp ha ha
  have ha3 := cRatMul.comp ha2 ha
  have hAa := cRatMul.comp hA' ha
  have hrhs1 := cRatAdd.comp ha3 hAa
  have hrhs := cRatAdd.comp hrhs1 hB'
  have hpred : Computable pickPredFn := cBoolNot.comp (cRatEqB.comp hc2 hrhs)
  have harg : Computable (fun x : PickX => (x.1, x.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hstepOk : Computable₂ pickStepB :=
    cBoolAnd.comp (hpred.comp harg) (Computable.snd.comp Computable.snd)
  have hxsOk : Computable (fun tc : PickS × ℕ => tc.1.2) := Computable.snd.comp Computable.fst
  have hok : Computable₂ (fun (t : PickS) (c : ℕ) => pickShiftOk t.1.1 t.1.2 t.2 c) := by
    refine (cListFoldr (f := fun tc : PickS × ℕ => tc.1.2) (g := fun _ : PickS × ℕ => true)
      (h := pickStepB) hxsOk (Computable.const true) hstepOk).of_eq fun ⟨t, c⟩ => ?_
    have haux : ∀ (xs : List ℚ),
        xs.foldr (fun b acc => pickStepB (t, c) (b, acc)) true =
        xs.all fun a => decide ((c : ℚ) * (c : ℚ) ≠ a * a * a + t.1.1 * a + t.1.2) := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih =>
        rw [List.foldr_cons, List.all_cons, ih, pickStepB, pickPredFn]
        congr 1
    exact haux t.2
  have hcondF : Computable (fun p : PickS × (ℕ × Option ℕ) =>
      pickShiftOk p.1.1.1 p.1.1.2 p.1.2 p.2.1) :=
    hok.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hsomeF : Computable (fun p : PickS × (ℕ × Option ℕ) => some p.2.1) :=
    cOptionSome.comp (Computable.fst.comp Computable.snd)
  have haccF : Computable (fun p : PickS × (ℕ × Option ℕ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hstepFind : Computable₂ pickFindStep := Computable.cond hcondF hsomeF haccF
  have hrng : Computable (fun t : PickS => List.range (t.2.length + 1)) :=
    cListRange.comp (cNatSucc.comp (cListLen.comp Computable.snd))
  have hfind : Computable (fun t : PickS =>
      (List.range (t.2.length + 1)).find? (pickShiftOk t.1.1 t.1.2 t.2)) := by
    refine (cListFoldr (f := fun t : PickS => List.range (t.2.length + 1))
      (g := fun _ : PickS => (none : Option ℕ)) (h := pickFindStep)
      hrng (Computable.const (none : Option ℕ)) hstepFind).of_eq fun t => ?_
    have haux : ∀ (l : List ℕ),
        l.foldr (fun b acc => pickFindStep t (b, acc)) none =
        l.find? (pickShiftOk t.1.1 t.1.2 t.2) := by
      intro l; induction l with
      | nil => rfl
      | cons c cs ih =>
        rw [List.foldr_cons, List.find?_cons, ih, pickFindStep]
        cases pickShiftOk t.1.1 t.1.2 t.2 c <;> rfl
    exact haux (List.range (t.2.length + 1))
  refine (cOptionCasesOn
    (o := fun t : PickS => (List.range (t.2.length + 1)).find? (pickShiftOk t.1.1 t.1.2 t.2))
    (f := fun _ : PickS => (0 : ℕ)) (g := fun (_t : PickS) (c : ℕ) => c)
    hfind (Computable.const (0 : ℕ)) Computable.snd).of_eq fun t => ?_
  unfold pickShiftC
  cases (List.range (t.2.length + 1)).find? (pickShiftOk t.1.1 t.1.2 t.2) <;> rfl

private def emitCurve (t : ℚ × ℚ × List ℚ) : Code :=
  let A := t.1
  let B := t.2.1
  let xs := t.2.2
  let dA : ℤ := A.den
  let dB : ℤ := B.den
  let M : ℤ := dA * dB
  let a : ℤ := A.num * dB
  let b : ℤ := B.num * dA
  let c₀ : ℤ := pickShiftC A B xs
  let m := maskCode xs
  let ysub : Code := (c₀, 0, 0) :: codeMul m [(1, 0, 1)]
  codeMul [(M, 0, 0)] (codeMul ysub ysub) ++ [(-M, 3, 0), (-a, 1, 0), (-b, 0, 0)]

/-- Computably emit a polynomial deleting `xs` from `shortCurve A' B'`. -/
theorem curve_delete_xs :
    ∃ emit : ℚ × ℚ × List ℚ → List (ℤ × ℕ × ℕ),
      Computable emit ∧
      ∀ (A' B' : ℚ) (xs : List ℚ),
        VeluStrip.shortDisc A' B' ≠ 0 → xs.Nodup → xs.length ≤ 15 →
        let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum
        let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}
        let w := emit (A', B', xs)
        (∀ (x y : ℚ) (hns : (VeluStrip.shortCurve A' B').toAffine.Nonsingular x y),
          (∃ n : ℕ, 0 < n ∧ n • (Point.some x y hns :
            (VeluStrip.shortCurve A' B').toAffine.Point) = 0) → x ∈ xs) →
        (poly w).totalDegree ≤ 51 ∧
        ((Z w).Nonempty ↔ Infinite (VeluStrip.shortCurve A' B').toAffine.Point) ∧
        ((Z w).Nonempty ↔ (Z w).Infinite) := by
  have cEmit : Computable emitCurve := by
    let T := ℚ × ℚ × List ℚ
    have hA : Computable (fun t : T => t.1) := Computable.fst
    have hB : Computable (fun t : T => t.2.1) := Computable.fst.comp Computable.snd
    have hxs : Computable (fun t : T => t.2.2) := Computable.snd.comp Computable.snd
    have hdA : Computable (fun t : T => Int.ofNat t.1.den) :=
      NagellLutz.pIntOfNat.to_comp.comp (NagellLutz.cRatDen.comp hA)
    have hdB : Computable (fun t : T => Int.ofNat t.2.1.den) :=
      NagellLutz.pIntOfNat.to_comp.comp (NagellLutz.cRatDen.comp hB)
    have hM := NagellLutz.pIntMul.to_comp.comp hdA hdB
    have ha := NagellLutz.pIntMul.to_comp.comp (NagellLutz.cRatNum.comp hA) hdB
    have hb := NagellLutz.pIntMul.to_comp.comp (NagellLutz.cRatNum.comp hB) hdA
    have hc₀ := NagellLutz.pIntOfNat.to_comp.comp (cPickShiftC.comp ((hA.pair hB).pair hxs))
    have hm := cMaskCode.comp hxs
    have hysub := Computable.list_cons.comp (hc₀.pair (Computable.const ((0 : ℕ), (0 : ℕ))))
      (cCodeMul.comp hm (Computable.const ([(1, 0, 1)] : Code)))
    have hlhs := cCodeMul.comp
      (Computable.list_cons.comp (hM.pair (Computable.const ((0 : ℕ), (0 : ℕ))))
        (Computable.const ([] : Code)))
      (cCodeMul.comp hysub hysub)
    have hrhs := Computable.list_cons.comp
      ((NagellLutz.pIntNeg.to_comp.comp hM).pair (Computable.const ((3 : ℕ), (0 : ℕ))))
      (Computable.list_cons.comp
        ((NagellLutz.pIntNeg.to_comp.comp ha).pair (Computable.const ((1 : ℕ), (0 : ℕ))))
        (Computable.list_cons.comp
          ((NagellLutz.pIntNeg.to_comp.comp hb).pair (Computable.const ((0 : ℕ), (0 : ℕ))))
          (Computable.const ([] : Code))))
    exact Computable.list_append.comp hlhs hrhs
  refine ⟨emitCurve, cEmit, ?_⟩
  intro A' B' xs hΔ _ hlen poly Z w htors
  have hpoly_eq : poly w = codePoly (emitCurve (A', B', xs)) := rfl
  let M : ℤ := (A'.den : ℤ) * (B'.den : ℤ)
  let a : ℤ := A'.num * (B'.den : ℤ)
  let b : ℤ := B'.num * (A'.den : ℤ)
  let c₀ : ℕ := pickShiftC A' B' xs
  let mk : MvPolynomial (Fin 2) ℤ := codePoly (maskCode xs)
  let ys : MvPolynomial (Fin 2) ℤ := MvPolynomial.C (c₀ : ℤ) + mk * MvPolynomial.X 1
  have hdA_ne : (A'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A'.den_nz
  have hdB_ne : (B'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B'.den_nz
  have hM_ne : (M : ℚ) ≠ 0 := by
    dsimp [M]; push_cast; exact mul_ne_zero hdA_ne hdB_ne
  have hA'_eq : (a : ℚ) / (M : ℚ) = A' := by
    dsimp [a, M]; push_cast
    conv_rhs => rw [← Rat.num_div_den A']
    field_simp [hdA_ne, hdB_ne]
  have hB'_eq : (b : ℚ) / (M : ℚ) = B' := by
    dsimp [b, M]; push_cast
    conv_rhs => rw [← Rat.num_div_den B']
    field_simp [hdA_ne, hdB_ne]
  have hpw : codePoly (emitCurve (A', B', xs)) =
      MvPolynomial.C M * (ys * ys) - MvPolynomial.C M * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C b := by
    unfold emitCurve; dsimp only
    rw [codePoly_append, codePoly_mul, codePoly_mul]
    rw [show codePoly ((c₀, 0, 0) :: codeMul (maskCode xs) [(1, 0, 1)]) = ys by
      rw [codePoly_cons, codePoly_mul]
      simp only [codePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pow_zero, pow_one, mul_one, one_mul, map_one, ys, mk, c₀]]
    simp only [codePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, pow_one, mul_one, map_neg, M, a, b]
    ring
  have hmem_iff : ∀ u : ℚ × ℚ, u ∈ Z w ↔
      shortEq A' B' u.1 ((c₀ : ℚ) + MvPolynomial.aeval ![u.1, u.2] mk * u.2) := by
    intro u
    change MvPolynomial.aeval ![u.1, u.2] (codePoly (emitCurve (A', B', xs))) = 0 ↔ _
    rw [hpw]
    simp only [ys, map_sub, map_add, map_mul, map_pow, eq_intCast, map_intCast,
      map_natCast, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, shortEq]
    constructor
    · intro h
      have h1 : (M : ℚ) * (((c₀ : ℚ) + MvPolynomial.aeval ![u.1, u.2] mk * u.2) ^ 2 -
          (u.1 ^ 3 + A' * u.1 + B')) = 0 := by
        rw [← hA'_eq, ← hB'_eq]; field_simp [hM_ne]; linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hM_ne)
    · intro h
      rw [← hA'_eq, ← hB'_eq] at h
      field_simp [hM_ne] at h; linear_combination h
  have hdeg : (poly w).totalDegree ≤ 51 := by
    rw [hpoly_eq, hpw]
    have hmk : mk.totalDegree ≤ 15 := (totalDegree_maskCode_le xs).trans hlen
    have hys : ys.totalDegree ≤ 16 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; omega
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]; omega
    · rw [MvPolynomial.totalDegree_C]; omega
  have hnot_in_xs : ∀ u ∈ Z w, u.1 ∉ xs := by
    intro u hu hmem
    have hmk0 : MvPolynomial.aeval ![u.1, u.2] mk = 0 :=
      (aeval_maskCode_eq_zero_iff xs u).mpr hmem
    have heq := (hmem_iff u).mp hu
    rw [hmk0, zero_mul, add_zero] at heq
    exact pickShiftC_spec A' B' xs u.1 hmem heq
  have hfin_imp_empty : Finite (VeluStrip.shortCurve A' B').toAffine.Point → Z w = ∅ := by
    intro hfin
    ext u; simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hns := shortCurve_nonsingular_of_disc_ne hΔ ((hmem_iff u).mp hu)
    let P : (VeluStrip.shortCurve A' B').toAffine.Point := Point.some _ _ hns
    exact hnot_in_xs u hu (htors u.1 _ hns
      ⟨addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩)
  have hinf_imp_inf : Infinite (VeluStrip.shortCurve A' B').toAffine.Point → (Z w).Infinite := by
    intro hinf
    let badPts : Set (VeluStrip.shortCurve A' B').toAffine.Point :=
      {0} ∪ ⋃ x ∈ xs.toFinset,
        {P : (VeluStrip.shortCurve A' B').toAffine.Point | P.xRep 0 = x}
    have hbad_fin : badPts.Finite :=
      (Set.finite_singleton 0).union
        (xs.toFinset.finite_toSet.biUnion fun x _ => WeierstrassCurve.Affine.finite_preimage_xRep0 x)
    have hgood_inf : badPtsᶜ.Infinite := hbad_fin.infinite_compl
    let f : (VeluStrip.shortCurve A' B').toAffine.Point → ℚ × ℚ := fun P =>
      match P with
      | .zero => (0, 0)
      | .some x y _ => (x, (y - (c₀ : ℚ)) / MvPolynomial.aeval ![x, 0] mk)
    have hmk_indep : ∀ x y₁ y₂ : ℚ,
        MvPolynomial.aeval ![x, y₁] mk = MvPolynomial.aeval ![x, y₂] mk := fun x y₁ y₂ => by
      simp only [mk, codePoly_maskCode, map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun a _ => by simp
    have hmaps : Set.MapsTo f badPtsᶜ (Z w) := by
      intro P hP
      cases P with
      | zero => exact False.elim (hP (Or.inl rfl))
      | some x y hns =>
        have hx_not : x ∉ xs := fun hmem =>
          hP (Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr hmem) (by simp [Point.xRep_some])))
        have hmk_ne : MvPolynomial.aeval ![x, 0] mk ≠ 0 :=
          fun h0 => hx_not ((aeval_maskCode_eq_zero_iff xs (x, 0)).mp h0)
        apply (hmem_iff (x, (y - (c₀ : ℚ)) / MvPolynomial.aeval ![x, 0] mk)).mpr
        dsimp only
        rw [hmk_indep x _ 0, mul_div_cancel₀ _ hmk_ne, add_sub_cancel]
        exact (shortCurve_equation_iff A' B' x y).mp hns.left
    have hinj : Set.InjOn f badPtsᶜ := by
      intro P₁ hP₁ P₂ hP₂ heq
      cases P₁ with
      | zero => exact False.elim (hP₁ (Or.inl rfl))
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => exact False.elim (hP₂ (Or.inl rfl))
        | some x₂ y₂ h₂ =>
          have hx : x₁ = x₂ := congrArg Prod.fst heq
          subst hx
          have hx_not : x₁ ∉ xs := fun hmem =>
            hP₁ (Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr hmem) (by simp [Point.xRep_some])))
          have hmk_ne : MvPolynomial.aeval ![x₁, 0] mk ≠ 0 :=
            fun h0 => hx_not ((aeval_maskCode_eq_zero_iff xs (x₁, 0)).mp h0)
          have hy : (y₁ - (c₀ : ℚ)) / MvPolynomial.aeval ![x₁, 0] mk =
              (y₂ - (c₀ : ℚ)) / MvPolynomial.aeval ![x₁, 0] mk := congrArg Prod.snd heq
          have hy' : y₁ = y₂ := by
            have := congrArg (· * MvPolynomial.aeval ![x₁, 0] mk) hy
            rw [div_mul_cancel₀ _ hmk_ne, div_mul_cancel₀ _ hmk_ne] at this; linarith
          subst hy'; rfl
    exact (hgood_inf.image hinj).mono (Set.image_subset_iff.mpr hmaps)
  refine ⟨hdeg, ?_, ?_⟩
  · constructor
    · intro hne
      by_contra hnot
      have : Finite (VeluStrip.shortCurve A' B').toAffine.Point := not_infinite_iff_finite.mp hnot
      rw [hfin_imp_empty this] at hne; exact Set.not_nonempty_empty hne
    · intro hinf; exact (hinf_imp_inf hinf).nonempty
  · constructor
    · intro hne
      by_contra hfin
      have : Finite (VeluStrip.shortCurve A' B').toAffine.Point := by
        by_contra hnot
        have : Infinite (VeluStrip.shortCurve A' B').toAffine.Point :=
          not_finite_iff_infinite.mp hnot
        exact hfin (hinf_imp_inf this)
      rw [hfin_imp_empty this] at hne; exact Set.not_nonempty_empty hne
    · exact Set.Infinite.nonempty

end CurveDeleteXs

/-! ## Section 7: Verified `p = 3` and `p = 7` Witness Bridges -/

section WitnessesBridge

theorem witness_p3_step_eq :
    veluStep 0 1 0 1 3 = (0, -27) ∧ (VeluStrip.shortCurve (0 : ℚ) (-27)).IsElliptic := by
  refine ⟨?_, (shortDisc_ne_zero_iff_isElliptic 0 (-27)).mp (by norm_num [VeluStrip.shortDisc])⟩
  have horb : posOrbitList (0 : ℚ) (0, 1) 1 = [(0, 1)] := by
    simp [posOrbitList, ratCurveNsmul, ratCurveOptAdd]
  simp only [veluStep, show (3 : ℕ) / 2 = 1 by decide, horb,
    veluAq, veluBq, veluVq, veluUq, veluWq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem witness_p7_step_eq :
    veluStep (-43) 166 (-5) (-16) 7 = (-3403, -83834) ∧
    (VeluStrip.shortCurve (-3403 : ℚ) (-83834)).IsElliptic := by
  refine ⟨?_, (shortDisc_ne_zero_iff_isElliptic (-3403) (-83834)).mp
    (by norm_num [VeluStrip.shortDisc])⟩
  have h1 : ratCurveNsmul (-43 : ℚ) (-5, -16) 1 = some (-5, -16) := by
    simp [ratCurveNsmul, ratCurveOptAdd]
  have h2 : ratCurveNsmul (-43 : ℚ) (-5, -16) 2 = some (11, 32) := by
    change ratCurveOptAdd (-43 : ℚ) (ratCurveNsmul (-43 : ℚ) (-5, -16) 1) (some (-5, -16)) = _
    rw [h1]; norm_num [ratCurveOptAdd, ratCurveX3, ratCurveY3, ratCurveSlope, ratEqB]
  have h3 : ratCurveNsmul (-43 : ℚ) (-5, -16) 3 = some (3, -8) := by
    change ratCurveOptAdd (-43 : ℚ) (ratCurveNsmul (-43 : ℚ) (-5, -16) 2) (some (-5, -16)) = _
    rw [h2]; norm_num [ratCurveOptAdd, ratCurveX3, ratCurveY3, ratCurveSlope, ratEqB]
  have horb : posOrbitList (-43 : ℚ) (-5, -16) 3 = [(-5, -16), (11, 32), (3, -8)] := by
    change [0, 1, 2].filterMap (fun k => ratCurveNsmul (-43 : ℚ) (-5, -16) (k + 1)) = _
    simp [h1, h2, h3]
  simp only [veluStep, show (7 : ℕ) / 2 = 3 by decide, horb,
    veluAq, veluBq, veluVq, veluUq, veluWq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem witness_p3_mordell_bridge :
    ∃ G : VeluKernel (0 : ℚ) 1,
      (VeluStrip.shortCurve (veluA (0 : ℚ) G.pos) (veluB (0 : ℚ) 1 G.pos)).IsElliptic ∧
      veluA (0 : ℚ) G.pos = 0 ∧
      veluB (0 : ℚ) 1 G.pos = -27 ∧
      shortEq (veluA (0 : ℚ) G.pos) (veluB (0 : ℚ) 1 G.pos)
        (veluX (0 : ℚ) G.pos 2) (veluY (0 : ℚ) G.pos 2 3) := by
  obtain ⟨G, _, hA, hB, hΔ, hon⟩ := VeluStrip.witness_p3_mordell
  exact ⟨G, (shortDisc_ne_zero_iff_isElliptic _ _).mp hΔ, hA, hB, hon⟩

theorem witness_p7_tate_bridge :
    ∃ G : VeluKernel (-43 : ℚ) 166,
      (VeluStrip.shortCurve (veluA (-43 : ℚ) G.pos) (veluB (-43 : ℚ) 166 G.pos)).IsElliptic ∧
      veluA (-43 : ℚ) G.pos = -3403 ∧
      veluB (-43 : ℚ) 166 G.pos = -83834 := by
  obtain ⟨G, _, hA, hB, hΔ⟩ := VeluStrip.witness_p7_tate
  exact ⟨G, (shortDisc_ne_zero_iff_isElliptic _ _).mp hΔ, hA, hB⟩

end WitnessesBridge

end VeluBridge
