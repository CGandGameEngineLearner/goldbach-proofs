import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex
import Conjectures.CenterManuscripts.EliminationRationalBox
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration_Poly
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration_Frac

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open HilbertExactEvaluation HilbertRationalCodec

def mTorsionListF (fA fB : Fraction) (m : ℕ) : List (Option (ℚ × ℚ)) :=
  none :: ((pointsFromXPolyF fA fB (mulPolyListF fA fB m).2).map
    (fun u => some (outcomeQ u.1, outcomeQ u.2)))

def mTorsionList (A B : ℚ) (m : ℕ) : List (Option (ℚ × ℚ)) :=
  mTorsionListF (fromRatF A) (fromRatF B) m

private lemma prim_mTorsionListF :
    Primrec (fun t : (Fraction × Fraction) × ℕ => mTorsionListF t.1.1 t.1.2 t.2) := by
  have h1 : Primrec (fun t : (Fraction × Fraction) × ℕ => t.1) := Primrec.fst
  have h2 : Primrec (fun t : (Fraction × Fraction) × ℕ => (mulPolyListF t.1.1 t.1.2 t.2).2) :=
    Primrec.snd.comp prim_mulPolyListF
  have hpts : Primrec (fun t : (Fraction × Fraction) × ℕ =>
      pointsFromXPolyF t.1.1 t.1.2 (mulPolyListF t.1.1 t.1.2 t.2).2) :=
    (prim_pointsFromXPolyF.comp (h1.pair h2)).of_eq fun _ => rfl
  have hmap : Primrec (fun t : (Fraction × Fraction) × ℕ =>
      (pointsFromXPolyF t.1.1 t.1.2 (mulPolyListF t.1.1 t.1.2 t.2).2).map
        (fun u => some (outcomeQ u.1, outcomeQ u.2))) :=
    Primrec.list_map hpts
      (Primrec.option_some.comp
        ((prim_outcomeQ.comp (Primrec.fst.comp Primrec.snd)).pair
          (prim_outcomeQ.comp (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_cons.comp (Primrec.const (none : Option (ℚ × ℚ))) hmap).of_eq fun _ => rfl

theorem computable_mTorsionList :
    Computable (fun t : ℚ × ℚ × ℕ => mTorsionList t.1 t.2.1 t.2.2) := by
  have hin : Computable (fun t : ℚ × ℚ × ℕ => ((fromRatF t.1, fromRatF t.2.1), t.2.2)) :=
    ((computable_fromRatF.comp Computable.fst).pair
      (computable_fromRatF.comp (Computable.fst.comp Computable.snd))).pair
      (Computable.snd.comp Computable.snd)
  exact (prim_mTorsionListF.to_comp.comp hin).of_eq fun _ => rfl

theorem mTorsionList_nodup (A B : ℚ) (m : ℕ) : (mTorsionList A B m).Nodup := by
  unfold mTorsionList mTorsionListF
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨u, _, hu⟩ := List.mem_map.mp h
    cases hu
  · have hnd := pointsFromXPolyF_map_nodup (fromRatF A) (fromRatF B)
      (mulPolyListF (fromRatF A) (fromRatF B) m).2
    have hmap : ((pointsFromXPolyF (fromRatF A) (fromRatF B)
        (mulPolyListF (fromRatF A) (fromRatF B) m).2).map
        (fun u => some (outcomeQ u.1, outcomeQ u.2))) =
      ((pointsFromXPolyF (fromRatF A) (fromRatF B)
        (mulPolyListF (fromRatF A) (fromRatF B) m).2).map
        (fun u => (outcomeQ u.1, outcomeQ u.2))).map Option.some := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact hnd.map (fun _ _ h => Option.some.inj h)

theorem mem_mTorsionList_iff (A B : ℚ) [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    (p : Option (ℚ × ℚ)) :
    p ∈ mTorsionList A B m ↔
      ∃ P : (shortE A B).toAffine.Point, toOpt P = p ∧
        P ∈ (nsmulAddMonoidHom (α := (shortE A B).toAffine.Point) m).ker := by
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  obtain ⟨_, hp2, _, hpsi⟩ := mulPolyListF_spec hA hB m
  rw [value_fromRatF, value_fromRatF] at hpsi
  have hne : toPolyF (mulPolyListF (fromRatF A) (fromRatF B) m).2 ≠ 0 := by
    rw [hpsi]
    exact psiSq_ne_zero A B hm
  cases p with
  | none =>
    simp only [mTorsionList, mTorsionListF, List.mem_cons, true_or, true_iff]
    exact ⟨0, rfl, by simp⟩
  | some xy =>
    rcases xy with ⟨x, y⟩
    simp only [mTorsionList, mTorsionListF, List.mem_cons, reduceCtorEq, false_or, List.mem_map,
      Option.some.injEq]
    constructor
    · rintro ⟨u, hu, heq⟩
      obtain ⟨hvx, hvy, hpe, hye⟩ :=
        (mem_pointsFromXPolyF_iff hA hB hp2 hne u).mp hu
      rw [value_fromRatF, value_fromRatF] at hye
      rw [hpsi] at hpe
      have hx : outcomeQ u.1 = x := (Prod.mk.inj heq).1
      have hy : outcomeQ u.2 = y := (Prod.mk.inj heq).2
      rw [hx] at hpe hye
      rw [hy] at hye
      have hns : (shortE A B).toAffine.Nonsingular x y :=
        (shortE_nonsingular_iff A B x y).mpr hye
      refine ⟨.some x y hns, rfl, ?_⟩
      rw [AddMonoidHom.mem_ker]
      exact (nsmul_eq_zero_iff_eval_psiSq A B m hns).mpr hpe
    · rintro ⟨P, hP, hker⟩
      cases P with
      | zero => simp [toOpt] at hP
      | some x' y' hns =>
        simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at hP
        rcases hP with ⟨rfl, rfl⟩
        rw [AddMonoidHom.mem_ker] at hker
        have hpe : (psiSq A B m).eval x' = 0 :=
          (nsmul_eq_zero_iff_eval_psiSq A B m hns).mp hker
        have hye : y' ^ 2 = x' ^ 3 + A * x' + B :=
          (shortE_nonsingular_iff A B x' y').mp hns
        refine ⟨(rawCode x', rawCode y'), ?_, ?_⟩
        · refine (mem_pointsFromXPolyF_iff hA hB hp2 hne (rawCode x', rawCode y')).mpr ?_
          rw [outcomeQ_rawCode, outcomeQ_rawCode, hpsi, value_fromRatF, value_fromRatF]
          exact ⟨rawCode_valid x', rawCode_valid y', hpe, hye⟩
        · rw [outcomeQ_rawCode, outcomeQ_rawCode]

theorem card_mTorsion_eq_length (A B : ℚ) [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (nsmulAddMonoidHom (α := (shortE A B).toAffine.Point) m).ker =
      (mTorsionList A B m).length := by
  let K := (nsmulAddMonoidHom (α := (shortE A B).toAffine.Point) m).ker
  let L := mTorsionList A B m
  let e : K ≃ {p : Option (ℚ × ℚ) // p ∈ L.toFinset} :=
    Equiv.ofBijective
      (fun x => ⟨toOpt x.1, List.mem_toFinset.mpr
        ((mem_mTorsionList_iff A B hm (toOpt x.1)).mpr ⟨x.1, rfl, x.2⟩)⟩)
      ⟨fun x y h => Subtype.ext (toOpt_injective (congrArg Subtype.val h)),
       fun ⟨p, hp⟩ => by
         obtain ⟨P, hP, hker⟩ := (mem_mTorsionList_iff A B hm p).mp (List.mem_toFinset.mp hp)
         exact ⟨⟨P, hker⟩, Subtype.ext hP⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_of_nodup (mTorsionList_nodup A B m)

def ptFEq : Option (Fraction × Fraction) → Option (Fraction × Fraction) → Prop
  | none, none => True
  | some u, some v => fracEq u.1 v.1 ∧ fracEq u.2 v.2
  | _, _ => False

instance (p q : Option (Fraction × Fraction)) : Decidable (ptFEq p q) := by
  cases p <;> cases q <;> unfold ptFEq <;> infer_instance

private lemma prim_ptFEq : PrimrecRel ptFEq := by
  have h : Primrec (fun s : Option (Fraction × Fraction) × Option (Fraction × Fraction) =>
      Option.casesOn (motive := fun _ => Bool) s.1
        (Option.casesOn (motive := fun _ => Bool) s.2 true (fun _ => false))
        (fun u => Option.casesOn (motive := fun _ => Bool) s.2 false
          (fun v => decide (fracEq u.1 v.1 ∧ fracEq u.2 v.2)))) := by
    have hnone : Primrec (fun s : Option (Fraction × Fraction) × Option (Fraction × Fraction) =>
        Option.casesOn (motive := fun _ => Bool) s.2 true (fun _ => false)) :=
      Primrec.option_casesOn Primrec.snd (Primrec.const true) (Primrec.const false).to₂
    have hsome : Primrec₂
        (fun (s : Option (Fraction × Fraction) × Option (Fraction × Fraction))
             (u : Fraction × Fraction) =>
          Option.casesOn (motive := fun _ => Bool) s.2 false
            (fun v => decide (fracEq u.1 v.1 ∧ fracEq u.2 v.2))) := by
      have hpred : PrimrecPred
          (fun z : ((Option (Fraction × Fraction) × Option (Fraction × Fraction)) ×
              (Fraction × Fraction)) × (Fraction × Fraction) =>
            fracEq z.1.2.1 z.2.1 ∧ fracEq z.1.2.2 z.2.2) :=
        (prim_fracEq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)).and
          (prim_fracEq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))
      have hstep : Primrec
          (fun p : (Option (Fraction × Fraction) × Option (Fraction × Fraction)) ×
              (Fraction × Fraction) =>
            Option.casesOn (motive := fun _ => Bool) p.1.2 false
              (fun v => decide (fracEq p.2.1 v.1 ∧ fracEq p.2.2 v.2))) :=
        Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
          hpred.decide.to₂
      exact hstep.to₂
    exact Primrec.option_casesOn Primrec.fst hnone hsome
  refine (Primrec.eq.comp h (Primrec.const true)).of_eq ?_
  rintro ⟨p, q⟩
  cases p <;> cases q <;> simp [ptFEq]

private lemma ptFEq_iff {p q : Option (Fraction × Fraction)} (hp : ptFValid p) (hq : ptFValid q) :
    ptFEq p q ↔ ptFValue p = ptFValue q := by
  cases p with
  | none =>
    cases q with
    | none => simp [ptFEq, ptFValue]
    | some _ => simp [ptFEq, ptFValue]
  | some u =>
    cases q with
    | none => simp [ptFEq, ptFValue]
    | some v =>
      rcases u with ⟨x₁, y₁⟩
      rcases v with ⟨x₂, y₂⟩
      rcases hp with ⟨hx₁, hy₁⟩
      rcases hq with ⟨hx₂, hy₂⟩
      simp only [ptFEq, ptFValue, Option.some.injEq, Prod.mk.injEq]
      rw [fracEq_iff x₁ x₂ hx₁ hx₂, fracEq_iff y₁ y₂ hy₁ hy₂]

def sameCosetAuxF (fA fB : Fraction) (m : ℕ) (R : Option (Fraction × Fraction)) : Bool :=
  match R with
  | none => true
  | some u =>
    let pq := mulPolyListF fA fB m
    let hpoly := polySubF pq.1 (polyScaleF u.1 pq.2)
    let cands := pointsFromXPolyF fA fB hpoly
    cands.foldr
      (fun c b => decide (ptFEq (nsmulPtF fA m (some (fromCode c.1, fromCode c.2))) (some u)) || b)
      false

def sameCosetBoolF (fA fB : Fraction) (m : ℕ) (P Q : Option (Fraction × Fraction)) : Bool :=
  sameCosetAuxF fA fB m (subPtF fA P Q)

def sameCosetBool (A B : ℚ) (m : ℕ) (P Q : Option (ℚ × ℚ)) : Bool :=
  sameCosetBoolF (fromRatF A) (fromRatF B) m (fromOptRatF P) (fromOptRatF Q)

private lemma prim_bool_or : Primrec₂ (· || ·) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

private lemma prim_bool_and : Primrec₂ (· && ·) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

private lemma prim_bool_not : Primrec Bool.not :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun a => by
    cases a <;> rfl

private lemma prim_sameCosetAuxF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) × Option (Fraction × Fraction) =>
      sameCosetAuxF t.1.1.1 t.1.1.2 t.1.2 t.2) := by
  let α := ((Fraction × Fraction) × ℕ) × Option (Fraction × Fraction)
  have hsome : Primrec (fun s : α × (Fraction × Fraction) =>
      let fA := s.1.1.1.1
      let fB := s.1.1.1.2
      let m := s.1.1.2
      let u := s.2
      let pq := mulPolyListF fA fB m
      let hpoly := polySubF pq.1 (polyScaleF u.1 pq.2)
      let cands := pointsFromXPolyF fA fB hpoly
      cands.foldr
        (fun c b => decide (ptFEq (nsmulPtF fA m (some (fromCode c.1, fromCode c.2))) (some u)) || b)
        false) := by
    let β := α × (Fraction × Fraction)
    have hABm : Primrec (fun s : β => s.1.1) := Primrec.fst.comp Primrec.fst
    have hAB : Primrec (fun s : β => s.1.1.1) := Primrec.fst.comp hABm
    have hpq : Primrec (fun s : β => mulPolyListF s.1.1.1.1 s.1.1.1.2 s.1.1.2) :=
      (prim_mulPolyListF.comp hABm).of_eq fun _ => rfl
    have hhpoly : Primrec (fun s : β =>
        polySubF (mulPolyListF s.1.1.1.1 s.1.1.1.2 s.1.1.2).1
          (polyScaleF s.2.1 (mulPolyListF s.1.1.1.1 s.1.1.1.2 s.1.1.2).2)) :=
      (prim_polySubF.comp (Primrec.fst.comp hpq)
        (prim_polyScaleF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp hpq))).of_eq
        fun _ => rfl
    have hcands : Primrec (fun s : β =>
        pointsFromXPolyF s.1.1.1.1 s.1.1.1.2
          (polySubF (mulPolyListF s.1.1.1.1 s.1.1.1.2 s.1.1.2).1
            (polyScaleF s.2.1 (mulPolyListF s.1.1.1.1 s.1.1.1.2 s.1.1.2).2))) :=
      (prim_pointsFromXPolyF.comp (hAB.pair hhpoly)).of_eq fun _ => rfl
    have hbody : Primrec₂ (fun (s : β) (cb : (ℕ × ℕ) × Bool) =>
        decide (ptFEq (nsmulPtF s.1.1.1.1 s.1.1.2
          (some (fromCode cb.1.1, fromCode cb.1.2))) (some s.2)) || cb.2) := by
      have hfA : Primrec (fun z : β × ((ℕ × ℕ) × Bool) => z.1.1.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hm : Primrec (fun z : β × ((ℕ × ℕ) × Bool) => z.1.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hu : Primrec (fun z : β × ((ℕ × ℕ) × Bool) => some z.1.2) :=
        Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)
      have hc : Primrec (fun z : β × ((ℕ × ℕ) × Bool) =>
          some (fromCode z.2.1.1, fromCode z.2.1.2)) :=
        Primrec.option_some.comp
          ((prim_fromCode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
            (prim_fromCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      have hmul : Primrec (fun z : β × ((ℕ × ℕ) × Bool) =>
          nsmulPtF z.1.1.1.1.1 z.1.1.1.2 (some (fromCode z.2.1.1, fromCode z.2.1.2))) :=
        (prim_nsmulPtF.comp (hfA.pair (hm.pair hc))).of_eq fun _ => rfl
      have hdec := (prim_ptFEq.comp hmul hu).decide
      exact (prim_bool_or.comp hdec (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.list_foldr hcands (Primrec.const false) hbody).of_eq fun _ => rfl
  have h1 : Primrec (fun t : α =>
      Option.casesOn (motive := fun _ => Bool) t.2 true (fun u =>
        let pq := mulPolyListF t.1.1.1 t.1.1.2 t.1.2
        let hpoly := polySubF pq.1 (polyScaleF u.1 pq.2)
        let cands := pointsFromXPolyF t.1.1.1 t.1.1.2 hpoly
        cands.foldr
          (fun c b => decide (ptFEq (nsmulPtF t.1.1.1 t.1.2 (some (fromCode c.1, fromCode c.2))) (some u)) || b)
          false)) :=
    Primrec.option_casesOn Primrec.snd (Primrec.const true) hsome.to₂
  exact h1.of_eq fun t => by
    rcases t with ⟨⟨⟨fA, fB⟩, m⟩, R⟩
    cases R <;> rfl

private lemma prim_sameCosetBoolF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) ×
        (Option (Fraction × Fraction) × Option (Fraction × Fraction)) =>
      sameCosetBoolF t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2) :=
  (prim_sameCosetAuxF.comp
    (Primrec.fst.pair
      (prim_subPtF.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)))).of_eq fun _ => rfl

theorem computable_sameCosetBool :
    Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) =>
      sameCosetBool t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  have hA : Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) => fromRatF t.1) :=
    computable_fromRatF.comp Computable.fst
  have hB : Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) => fromRatF t.2.1) :=
    computable_fromRatF.comp (Computable.fst.comp Computable.snd)
  have hm : Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) => t.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hP : Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) =>
      fromOptRatF t.2.2.2.1) :=
    computable_fromOptRatF.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hQ : Computable (fun t : ℚ × ℚ × ℕ × Option (ℚ × ℚ) × Option (ℚ × ℚ) =>
      fromOptRatF t.2.2.2.2) :=
    computable_fromOptRatF.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact (prim_sameCosetBoolF.to_comp.comp (((hA.pair hB).pair hm).pair (hP.pair hQ))).of_eq
    fun _ => rfl

private lemma foldr_or_eq_true_iff {α : Type*} (l : List α) (f : α → Bool) :
    l.foldr (fun a b => f a || b) false = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldr_cons, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

private lemma sameCosetBoolF_iff {A B : ℚ} [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (hvA : value fA = A) (hvB : value fB = B)
    {P Q : (shortE A B).toAffine.Point} {pF qF : Option (Fraction × Fraction)}
    (hpv : ptFValid pF) (hqv : ptFValid qF)
    (hpval : ptFValue pF = toOpt P) (hqval : ptFValue qF = toOpt Q) :
    sameCosetBoolF fA fB m pF qF = true ↔
      ∃ X : (shortE A B).toAffine.Point, m • X = P - Q := by
  obtain ⟨hrv, hrval⟩ := subPtF_spec hfA hvA hpv hqv hpval hqval
  unfold sameCosetBoolF sameCosetAuxF
  cases hR : subPtF fA pF qF with
  | none =>
    rw [hR] at hrval
    have hdiff : P - Q = 0 := toOpt_injective hrval.symm
    simp only [true_iff]
    exact ⟨0, by rw [nsmul_zero, hdiff]⟩
  | some u =>
    rcases u with ⟨x₀, y₀⟩
    rw [hR] at hrv hrval
    rcases hrv with ⟨hx₀, hy₀⟩
    obtain ⟨hp1, hp2, hphi, hpsi⟩ := mulPolyListF_spec hfA hfB m
    rw [hvA, hvB] at hphi hpsi
    set hpoly := polySubF (mulPolyListF fA fB m).1 (polyScaleF x₀ (mulPolyListF fA fB m).2)
    have hpd : AllDenNZ hpoly := allDenNZ_polySubF hp1 (allDenNZ_polyScaleF hx₀ hp2)
    have hpeq : toPolyF hpoly = phiPoly A B m - C (value x₀) * psiSq A B m := by
      rw [toPolyF_polySubF hp1 (allDenNZ_polyScaleF hx₀ hp2), toPolyF_polyScaleF hx₀ hp2, hphi, hpsi]
    have hpne : toPolyF hpoly ≠ 0 := by
      rw [hpeq]
      exact phiPoly_sub_C_mul_psiSq_ne_zero A B hm (value x₀)
    rw [foldr_or_eq_true_iff]
    constructor
    · rintro ⟨c, hc, hdec⟩
      obtain ⟨hvc1, hvc2, _, hye⟩ := (mem_pointsFromXPolyF_iff hfA hfB hpd hpne c).mp hc
      rw [hvA, hvB] at hye
      have hns : (shortE A B).toAffine.Nonsingular (outcomeQ c.1) (outcomeQ c.2) :=
        (shortE_nonsingular_iff A B _ _).mpr hye
      set X : (shortE A B).toAffine.Point := .some (outcomeQ c.1) (outcomeQ c.2) hns
      have hXv : ptFValid (some (fromCode c.1, fromCode c.2)) :=
        ⟨fromCode_den_ne_zero hvc1, fromCode_den_ne_zero hvc2⟩
      have hXval : ptFValue (some (fromCode c.1, fromCode c.2)) = toOpt X := by
        simp [ptFValue, toOpt, X, value_fromCode_eq_outcomeQ hvc1, value_fromCode_eq_outcomeQ hvc2]
      obtain ⟨hmv, hmval⟩ := nsmulPtF_spec hfA hvA m hXv hXval
      have hqv' : ptFValid (some (x₀, y₀)) := ⟨hx₀, hy₀⟩
      have heq := (ptFEq_iff hmv hqv').mp (of_decide_eq_true hdec)
      rw [hmval, hrval] at heq
      exact ⟨X, toOpt_injective heq⟩
    · rintro ⟨X, hX⟩
      cases hPQ : P - Q with
      | zero =>
        rw [hPQ] at hrval
        simp [ptFValue, toOpt] at hrval
      | some x' y' hns' =>
        rw [hPQ] at hrval hX
        simp only [ptFValue, toOpt, Option.some.injEq, Prod.mk.injEq] at hrval
        rcases hrval with ⟨hvx', hvy'⟩
        cases X with
        | zero =>
          rw [← Point.zero_def, nsmul_zero] at hX
          exact (Point.some_ne_zero hns' hX.symm).elim
        | some x y hns =>
          obtain ⟨_, hxmul⟩ := nsmul_some_x_eq A B m hns hns' hX
          have heval0 : (toPolyF hpoly).eval x = 0 := by
            rw [hpeq, eval_sub, eval_mul, eval_C, hvx', hxmul, sub_self]
          have hye : y ^ 2 = x ^ 3 + A * x + B :=
            (shortE_nonsingular_iff A B x y).mp hns
          refine ⟨(rawCode x, rawCode y), ?_, ?_⟩
          · refine (mem_pointsFromXPolyF_iff hfA hfB hpd hpne (rawCode x, rawCode y)).mpr ?_
            rw [outcomeQ_rawCode, outcomeQ_rawCode, hvA, hvB]
            exact ⟨rawCode_valid x, rawCode_valid y, heval0, hye⟩
          · have hXv : ptFValid (some (fromCode (rawCode x), fromCode (rawCode y))) :=
              ⟨fromCode_den_ne_zero (rawCode_valid x), fromCode_den_ne_zero (rawCode_valid y)⟩
            have hXval : ptFValue (some (fromCode (rawCode x), fromCode (rawCode y))) =
                toOpt (Point.some x y hns) := by
              simp [ptFValue, toOpt, value_fromCode_rawCode]
            obtain ⟨hmv, hmval⟩ := nsmulPtF_spec hfA hvA m hXv hXval
            have hqv' : ptFValid (some (x₀, y₀)) := ⟨hx₀, hy₀⟩
            rw [decide_eq_true_eq, ptFEq_iff hmv hqv', hmval, hX]
            simp [ptFValue, toOpt, hvx', hvy']

theorem sameCosetBool_iff (A B : ℚ) [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    (P Q : (shortE A B).toAffine.Point) :
    sameCosetBool A B m (toOpt P) (toOpt Q) = true ↔
      ∃ X : (shortE A B).toAffine.Point, m • X = P - Q := by
  have hpv : ptFValid (fromOptRatF (toOpt P)) := by
    cases P with
    | zero => trivial
    | some x y _ => exact ⟨fromRatF_den_ne_zero x, fromRatF_den_ne_zero y⟩
  have hqv : ptFValid (fromOptRatF (toOpt Q)) := by
    cases Q with
    | zero => trivial
    | some x y _ => exact ⟨fromRatF_den_ne_zero x, fromRatF_den_ne_zero y⟩
  have hpval : ptFValue (fromOptRatF (toOpt P)) = toOpt P := by
    cases P with
    | zero => rfl
    | some x y _ => simp [toOpt, fromOptRatF, ptFValue, value_fromRatF]
  have hqval : ptFValue (fromOptRatF (toOpt Q)) = toOpt Q := by
    cases Q with
    | zero => rfl
    | some x y _ => simp [toOpt, fromOptRatF, ptFValue, value_fromRatF]
  exact sameCosetBoolF_iff hm (fromRatF_den_ne_zero A) (fromRatF_den_ne_zero B)
    (value_fromRatF A) (value_fromRatF B) hpv hqv hpval hqval

def candCode (n : ℕ) : Option (ℕ × ℕ) :=
  if n = 0 then none
  else
    let k := n - 1
    if decide (valid k.unpair.1 ∧ valid k.unpair.2) then some k.unpair else none

def codeToPtF (c : Option (ℕ × ℕ)) : Option (Fraction × Fraction) :=
  c.map (fun u => (fromCode u.1, fromCode u.2))

def codeToOptQ (c : Option (ℕ × ℕ)) : Option (ℚ × ℚ) :=
  c.map (fun u => (outcomeQ u.1, outcomeQ u.2))

def onCurveCodeF (fA fB : Fraction) : Option (ℕ × ℕ) → Bool
  | none => true
  | some u =>
    decide (valid u.1 ∧ valid u.2 ∧
      fracEq (mul (fromCode u.2) (fromCode u.2))
        (add (add (pow (fromCode u.1) 3) (mul fA (fromCode u.1))) fB))

def notInCosetsF (fA fB : Fraction) (m : ℕ) (acc : List (Option (ℕ × ℕ)))
    (c : Option (ℕ × ℕ)) : Bool :=
  acc.foldr
    (fun d b => (!sameCosetBoolF fA fB m (codeToPtF c) (codeToPtF d)) && b)
    true

def addIfNewF (fA fB : Fraction) (m : ℕ) (acc : List (Option (ℕ × ℕ)))
    (c : Option (ℕ × ℕ)) : List (Option (ℕ × ℕ)) :=
  if onCurveCodeF fA fB c && notInCosetsF fA fB m acc c then c :: acc else acc

def collectCodesF (fA fB : Fraction) (m N : ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range N).foldl (fun acc n => addIfNewF fA fB m acc (candCode n)) []

def collectUpToF (fA fB : Fraction) (m N : ℕ) : List (Option (ℚ × ℚ)) :=
  (collectCodesF fA fB m N).map codeToOptQ

def targetCosetsF (fA fB : Fraction) (m r : ℕ) : ℕ :=
  m ^ r * (mTorsionListF fA fB m).length

def findCosetReps (t : ℚ × ℚ × ℕ × ℕ) : Part (List (Option (ℚ × ℚ))) :=
  let fA := fromRatF t.1
  let fB := fromRatF t.2.1
  let m := t.2.2.1
  let r := t.2.2.2
  (Nat.rfind (fun N =>
    Part.some (decide ((collectCodesF fA fB m N).length = targetCosetsF fA fB m r)))).map
    (fun N => collectUpToF fA fB m N)

private lemma prim_candCode : Primrec candCode := by
  have hk : Primrec (fun n : ℕ => (n - 1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hpred : PrimrecPred (fun n : ℕ => valid (n - 1).unpair.1 ∧ valid (n - 1).unpair.2) :=
    (valid_computable.comp (Primrec.fst.comp hk)).and
      (valid_computable.comp (Primrec.snd.comp hk))
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none)
    (Primrec.ite hpred (Primrec.option_some.comp hk) (Primrec.const none))).of_eq fun n => by
    unfold candCode
    split_ifs <;> simp_all

private lemma prim_codeToPtF : Primrec codeToPtF :=
  Primrec.option_map₁
    ((prim_fromCode.comp Primrec.fst).pair (prim_fromCode.comp Primrec.snd))

private lemma prim_codeToOptQ : Primrec codeToOptQ :=
  Primrec.option_map₁
    ((prim_outcomeQ.comp Primrec.fst).pair (prim_outcomeQ.comp Primrec.snd))

private lemma prim_onCurveCodeF :
    Primrec (fun t : (Fraction × Fraction) × Option (ℕ × ℕ) =>
      onCurveCodeF t.1.1 t.1.2 t.2) := by
  have hsome : Primrec₂ (fun (t : (Fraction × Fraction) × Option (ℕ × ℕ)) (u : ℕ × ℕ) =>
      decide (valid u.1 ∧ valid u.2 ∧
        fracEq (mul (fromCode u.2) (fromCode u.2))
          (add (add (pow (fromCode u.1) 3) (mul t.1.1 (fromCode u.1))) t.1.2))) := by
    let α := ((Fraction × Fraction) × Option (ℕ × ℕ)) × (ℕ × ℕ)
    have hu1 : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
    have hu2 : Primrec (fun s : α => s.2.2) := Primrec.snd.comp Primrec.snd
    have hfx := prim_fromCode.comp hu1
    have hfy := prim_fromCode.comp hu2
    have hA : Primrec (fun s : α => s.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hB : Primrec (fun s : α => s.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hpred : PrimrecPred (fun s : α =>
        valid s.2.1 ∧ valid s.2.2 ∧
        fracEq (mul (fromCode s.2.2) (fromCode s.2.2))
          (add (add (pow (fromCode s.2.1) 3) (mul s.1.1.1 (fromCode s.2.1))) s.1.1.2)) :=
      (valid_computable.comp hu1).and
        ((valid_computable.comp hu2).and
          (prim_fracEq.comp (prim_mul.comp hfy hfy)
            (prim_add.comp (prim_add.comp (prim_pow.comp hfx (Primrec.const 3))
              (prim_mul.comp hA hfx)) hB)))
    exact hpred.decide.to₂
  have h1 : Primrec (fun t : (Fraction × Fraction) × Option (ℕ × ℕ) =>
      Option.casesOn (motive := fun _ => Bool) t.2 true (fun u =>
        onCurveCodeF t.1.1 t.1.2 (some u))) :=
    Primrec.option_casesOn Primrec.snd (Primrec.const true) hsome
  exact h1.of_eq fun t => by
    rcases t with ⟨⟨fA, fB⟩, c⟩
    cases c <;> rfl

private lemma prim_notInCosetsF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) ×
        (List (Option (ℕ × ℕ)) × Option (ℕ × ℕ)) =>
      notInCosetsF t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2) := by
  let α := ((Fraction × Fraction) × ℕ) × (List (Option (ℕ × ℕ)) × Option (ℕ × ℕ))
  let β := α × (Option (ℕ × ℕ) × Bool)
  have hbody : Primrec₂ (fun (t : α) (db : Option (ℕ × ℕ) × Bool) =>
      (!sameCosetBoolF t.1.1.1 t.1.1.2 t.1.2 (codeToPtF t.2.2) (codeToPtF db.1)) && db.2) := by
    have hABm : Primrec (fun s : β => s.1.1) := Primrec.fst.comp Primrec.fst
    have hc : Primrec (fun s : β => codeToPtF s.1.2.2) :=
      prim_codeToPtF.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hd : Primrec (fun s : β => codeToPtF s.2.1) :=
      prim_codeToPtF.comp (Primrec.fst.comp Primrec.snd)
    have hb : Primrec (fun s : β => s.2.2) := Primrec.snd.comp Primrec.snd
    have hsc := prim_sameCosetBoolF.comp (hABm.pair (hc.pair hd))
    exact (prim_bool_and.comp (prim_bool_not.comp hsc) hb).to₂
  exact (Primrec.list_foldr (Primrec.fst.comp Primrec.snd) (Primrec.const true) hbody).of_eq
    fun _ => rfl

private lemma prim_addIfNewF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) ×
        (List (Option (ℕ × ℕ)) × Option (ℕ × ℕ)) =>
      addIfNewF t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2) := by
  have hcond := prim_bool_and.comp
    (prim_onCurveCodeF.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))
    prim_notInCosetsF
  exact (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp Primrec.snd)).of_eq fun t => by
    unfold addIfNewF
    rfl

private lemma prim_collectCodesF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) × ℕ =>
      collectCodesF t.1.1.1 t.1.1.2 t.1.2 t.2) := by
  let α := ((Fraction × Fraction) × ℕ) × ℕ
  have hstep : Primrec₂ (fun (t : α) (an : List (Option (ℕ × ℕ)) × ℕ) =>
      addIfNewF t.1.1.1 t.1.1.2 t.1.2 an.1 (candCode an.2)) :=
    (prim_addIfNewF.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp Primrec.snd).pair
          (prim_candCode.comp (Primrec.snd.comp Primrec.snd))))).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const []) hstep

private lemma prim_collectUpToF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) × ℕ =>
      collectUpToF t.1.1.1 t.1.1.2 t.1.2 t.2) :=
  Primrec.list_map prim_collectCodesF (prim_codeToOptQ.comp Primrec.snd).to₂

private lemma prim_targetCosetsF :
    Primrec (fun t : ((Fraction × Fraction) × ℕ) × ℕ =>
      targetCosetsF t.1.1.1 t.1.1.2 t.1.2 t.2) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact Primrec.nat_mul.comp
    (hpow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.list_length.comp (prim_mTorsionListF.comp Primrec.fst))

theorem partrec_findCosetReps : Partrec findCosetReps := by
  let enc : (ℚ × ℚ × ℕ × ℕ) → ((Fraction × Fraction) × ℕ) × ℕ :=
    fun t => (((fromRatF t.1, fromRatF t.2.1), t.2.2.1), t.2.2.2)
  have henc : Computable enc :=
    (((computable_fromRatF.comp Computable.fst).pair
      (computable_fromRatF.comp (Computable.fst.comp Computable.snd))).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hp : PrimrecPred (fun s : (((Fraction × Fraction) × ℕ) × ℕ) × ℕ =>
      (collectCodesF s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2).length =
        targetCosetsF s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2) :=
    Primrec.eq.comp
      (Primrec.list_length.comp (prim_collectCodesF.comp
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
      (prim_targetCosetsF.comp Primrec.fst)
  have hr : Partrec (fun s : ((Fraction × Fraction) × ℕ) × ℕ =>
      Nat.rfind (fun N =>
        Part.some (decide ((collectCodesF s.1.1.1 s.1.1.2 s.1.2 N).length =
          targetCosetsF s.1.1.1 s.1.1.2 s.1.2 s.2)))) :=
    Partrec.rfind hp.decide.to_comp.partrec.to₂
  have hmap : Partrec (fun s : ((Fraction × Fraction) × ℕ) × ℕ =>
      (Nat.rfind (fun N =>
        Part.some (decide ((collectCodesF s.1.1.1 s.1.1.2 s.1.2 N).length =
          targetCosetsF s.1.1.1 s.1.1.2 s.1.2 s.2)))).map
        (fun N => collectUpToF s.1.1.1 s.1.1.2 s.1.2 N)) :=
    hr.map (prim_collectUpToF.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂.to_comp
  exact (hmap.comp henc).of_eq fun _ => rfl

private lemma foldr_and_eq_true_iff {α : Type*} (l : List α) (f : α → Bool) :
    l.foldr (fun a b => f a && b) true = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private lemma onCurveCodeF_iff {A B : ℚ} [(shortE A B).IsElliptic] (c : Option (ℕ × ℕ)) :
    onCurveCodeF (fromRatF A) (fromRatF B) c = true ↔
      (∀ u, c = some u → valid u.1 ∧ valid u.2) ∧
      ∃ P : (shortE A B).toAffine.Point, toOpt P = codeToOptQ c := by
  cases c with
  | none =>
    simp only [onCurveCodeF, codeToOptQ, Option.map_none, reduceCtorEq, false_implies,
      forall_const, true_and, true_iff]
    exact ⟨0, rfl⟩
  | some u =>
    rcases u with ⟨kx, ky⟩
    simp only [onCurveCodeF, codeToOptQ, Option.map_some, decide_eq_true_eq, Option.some.injEq,
      forall_eq']
    have hA := fromRatF_den_ne_zero A
    have hB := fromRatF_den_ne_zero B
    constructor
    · rintro ⟨hvx, hvy, hfe⟩
      refine ⟨⟨hvx, hvy⟩, ?_⟩
      have hfx := fromCode_den_ne_zero hvx
      have hfy := fromCode_den_ne_zero hvy
      obtain ⟨hp3d, hp3v⟩ := pow_spec (fromCode kx) hfx 3
      have hmd : (mul (fromRatF A) (fromCode kx)).2 ≠ 0 := Nat.mul_ne_zero hA hfx
      have had : (add (pow (fromCode kx) 3) (mul (fromRatF A) (fromCode kx))).2 ≠ 0 :=
        Nat.mul_ne_zero hp3d hmd
      have hvd : (add (add (pow (fromCode kx) 3) (mul (fromRatF A) (fromCode kx)))
          (fromRatF B)).2 ≠ 0 := Nat.mul_ne_zero had hB
      have heq := (fracEq_iff _ _ (Nat.mul_ne_zero hfy hfy) hvd).mp hfe
      rw [value_mul _ _ hfy hfy, value_add _ _ had hB, value_add _ _ hp3d hmd, hp3v,
        value_mul _ _ hA hfx, value_fromRatF, value_fromRatF, value_fromCode_eq_outcomeQ hvx,
        value_fromCode_eq_outcomeQ hvy, ← sq] at heq
      exact ⟨.some (outcomeQ kx) (outcomeQ ky) ((shortE_nonsingular_iff A B _ _).mpr heq), rfl⟩
    · rintro ⟨⟨hvx, hvy⟩, P, hP⟩
      cases P with
      | zero => simp [toOpt] at hP
      | some x y hns =>
        simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at hP
        rcases hP with ⟨rfl, rfl⟩
        have heq := (shortE_nonsingular_iff A B _ _).mp hns
        have hfx := fromCode_den_ne_zero hvx
        have hfy := fromCode_den_ne_zero hvy
        obtain ⟨hp3d, hp3v⟩ := pow_spec (fromCode kx) hfx 3
        have hmd : (mul (fromRatF A) (fromCode kx)).2 ≠ 0 := Nat.mul_ne_zero hA hfx
        have had : (add (pow (fromCode kx) 3) (mul (fromRatF A) (fromCode kx))).2 ≠ 0 :=
          Nat.mul_ne_zero hp3d hmd
        have hvd : (add (add (pow (fromCode kx) 3) (mul (fromRatF A) (fromCode kx)))
            (fromRatF B)).2 ≠ 0 := Nat.mul_ne_zero had hB
        refine ⟨hvx, hvy, (fracEq_iff _ _ (Nat.mul_ne_zero hfy hfy) hvd).mpr ?_⟩
        rw [value_mul _ _ hfy hfy, value_add _ _ had hB, value_add _ _ hp3d hmd, hp3v,
          value_mul _ _ hA hfx, value_fromRatF, value_fromRatF, value_fromCode_eq_outcomeQ hvx,
          value_fromCode_eq_outcomeQ hvy, ← sq]
        exact heq

private lemma codeToPtF_spec {A B : ℚ} {c : Option (ℕ × ℕ)} {P : (shortE A B).toAffine.Point}
    (hv : ∀ u, c = some u → valid u.1 ∧ valid u.2) (hP : toOpt P = codeToOptQ c) :
    ptFValid (codeToPtF c) ∧ ptFValue (codeToPtF c) = toOpt P := by
  cases c with
  | none =>
    rw [hP]
    exact ⟨trivial, rfl⟩
  | some u =>
    obtain ⟨h1, h2⟩ := hv u rfl
    refine ⟨⟨fromCode_den_ne_zero h1, fromCode_den_ne_zero h2⟩, ?_⟩
    rw [hP]
    simp [codeToPtF, codeToOptQ, ptFValue, value_fromCode_eq_outcomeQ h1,
      value_fromCode_eq_outcomeQ h2]

private lemma sameCoset_code_iff {A B : ℚ} [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ : Option (ℕ × ℕ)} {P₁ P₂ : (shortE A B).toAffine.Point}
    (hc₁ : onCurveCodeF (fromRatF A) (fromRatF B) c₁ = true)
    (hc₂ : onCurveCodeF (fromRatF A) (fromRatF B) c₂ = true)
    (hP₁ : toOpt P₁ = codeToOptQ c₁) (hP₂ : toOpt P₂ = codeToOptQ c₂) :
    sameCosetBoolF (fromRatF A) (fromRatF B) m (codeToPtF c₁) (codeToPtF c₂) = true ↔
      (QuotientAddGroup.mk P₁ :
        (shortE A B).toAffine.Point ⧸
          (nsmulAddMonoidHom (α := (shortE A B).toAffine.Point) m).range) =
      QuotientAddGroup.mk P₂ := by
  have hv₁ := ((onCurveCodeF_iff c₁).mp hc₁).1
  have hv₂ := ((onCurveCodeF_iff c₂).mp hc₂).1
  obtain ⟨hpv₁, hval₁⟩ := codeToPtF_spec hv₁ hP₁
  obtain ⟨hpv₂, hval₂⟩ := codeToPtF_spec hv₂ hP₂
  rw [sameCosetBoolF_iff hm (fromRatF_den_ne_zero A) (fromRatF_den_ne_zero B)
    (value_fromRatF A) (value_fromRatF B) hpv₁ hpv₂ hval₁ hval₂,
    QuotientAddGroup.eq, AddMonoidHom.mem_range]
  have hneg_smul : ∀ X : (shortE A B).toAffine.Point, m • (-X) = -(m • X) :=
    fun X => map_neg (nsmulAddMonoidHom (α := (shortE A B).toAffine.Point) m) X
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨-X, ?_⟩
    rw [nsmulAddMonoidHom_apply, hneg_smul, hX]
    abel
  · rintro ⟨X, hX⟩
    refine ⟨-X, ?_⟩
    rw [nsmulAddMonoidHom_apply] at hX
    rw [hneg_smul, hX]
    abel

private lemma collectCodesF_invariants (A B : ℚ) [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    (N : ℕ) :
    (∀ c ∈ collectCodesF (fromRatF A) (fromRatF B) m N,
      onCurveCodeF (fromRatF A) (fromRatF B) c = true) ∧
    (collectCodesF (fromRatF A) (fromRatF B) m N).Pairwise
      (fun c₁ c₂ =>
        sameCosetBoolF (fromRatF A) (fromRatF B) m (codeToPtF c₁) (codeToPtF c₂) = false) ∧
    (∀ n < N, onCurveCodeF (fromRatF A) (fromRatF B) (candCode n) = true →
      ∃ d ∈ collectCodesF (fromRatF A) (fromRatF B) m N,
        sameCosetBoolF (fromRatF A) (fromRatF B) m (codeToPtF (candCode n)) (codeToPtF d) = true) := by
  induction N with
  | zero =>
    simp [collectCodesF]
  | succ N ih =>
    rcases ih with ⟨hvalid, hpair, hcov⟩
    have hfold : collectCodesF (fromRatF A) (fromRatF B) m (N + 1) =
        addIfNewF (fromRatF A) (fromRatF B) m (collectCodesF (fromRatF A) (fromRatF B) m N)
          (candCode N) := by
      unfold collectCodesF
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    set acc := collectCodesF (fromRatF A) (fromRatF B) m N
    set c := candCode N
    unfold addIfNewF
    by_cases hcond : (onCurveCodeF (fromRatF A) (fromRatF B) c &&
        notInCosetsF (fromRatF A) (fromRatF B) m acc c) = true
    · rw [ite_eq_left hcond]
      rw [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hc_on, hnot⟩
      rw [notInCosetsF, foldr_and_eq_true_iff] at hnot
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc_on
        · exact hvalid x hx'
      · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
        intro d hd
        have hb := hnot d hd
        simpa using hb
      · intro n hn hnc
        by_cases hlt : n < N
        · obtain ⟨d, hd, hsc⟩ := hcov n hlt hnc
          exact ⟨d, List.mem_cons_of_mem c hd, hsc⟩
        · have heq : n = N := by omega
          subst heq
          refine ⟨c, List.mem_cons_self, ?_⟩
          obtain ⟨_, P, hP⟩ := (onCurveCodeF_iff c).mp hc_on
          exact (sameCoset_code_iff hm hc_on hc_on hP hP).mpr rfl
    · rw [ite_eq_right hcond]
      refine ⟨hvalid, hpair, ?_⟩
      intro n hn hnc
      by_cases hlt : n < N
      · exact hcov n hlt hnc
      · have heq : n = N := by omega
        subst heq
        have hnc' : onCurveCodeF (fromRatF A) (fromRatF B) c = true := hnc
        have hnotf : notInCosetsF (fromRatF A) (fromRatF B) m acc c = false := by
          cases h : notInCosetsF (fromRatF A) (fromRatF B) m acc c
          · rfl
          · exfalso
            exact hcond (by simp [hnc', h])
        by_contra hnone
        push Not at hnone
        have hall : notInCosetsF (fromRatF A) (fromRatF B) m acc c = true := by
          rw [notInCosetsF, foldr_and_eq_true_iff]
          intro d hd
          have hne := hnone d hd
          cases hs : sameCosetBoolF (fromRatF A) (fromRatF B) m (codeToPtF c) (codeToPtF d)
          · rfl
          · exact (hne hs).elim
        rw [hall] at hnotf
        cases hnotf

private noncomputable def codeToPoint (A B : ℚ) [(shortE A B).IsElliptic] (c : Option (ℕ × ℕ)) :
    (shortE A B).toAffine.Point :=
  if h : onCurve A B (codeToOptQ c) = true then ofOpt A B (codeToOptQ c) h else 0

private lemma toOpt_codeToPoint {A B : ℚ} [(shortE A B).IsElliptic] {c : Option (ℕ × ℕ)}
    (hc : onCurveCodeF (fromRatF A) (fromRatF B) c = true) :
    toOpt (codeToPoint A B c) = codeToOptQ c := by
  obtain ⟨_, P, hP⟩ := (onCurveCodeF_iff c).mp hc
  have hon : onCurve A B (codeToOptQ c) = true := (onCurve_iff _).mpr ⟨P, hP⟩
  simp only [codeToPoint, dite_eq_left hon]
  exact toOpt_ofOpt A B _ hon

private lemma candCode_surj (p : Option (ℚ × ℚ)) : ∃ n : ℕ, codeToOptQ (candCode n) = p := by
  cases p with
  | none =>
    exact ⟨0, rfl⟩
  | some xy =>
    rcases xy with ⟨x, y⟩
    refine ⟨Nat.pair (rawCode x) (rawCode y) + 1, ?_⟩
    simp only [candCode, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.unpair_pair, rawCode_valid x, rawCode_valid y, and_self,
      decide_true, codeToOptQ, Option.map_some, outcomeQ_rawCode]

theorem findCosetReps_spec (A B : ℚ) [(shortE A B).IsElliptic] {m : ℕ} (hm : 1 ≤ m)
    {r : ℕ} (hr : r = Module.finrank ℤ (shortE A B).toAffine.Point) :
    ∃ R ∈ findCosetReps (A, B, m, r),
      R.Nodup ∧
      (∀ p ∈ R, onCurve A B p = true) ∧
      R.length = m ^ r * (mTorsionList A B m).length ∧
      ∃ S : Finset (shortE A B).toAffine.Point,
        (∀ P : (shortE A B).toAffine.Point, P ∈ S ↔ toOpt P ∈ R) ∧
        ∀ y : (shortE A B).toAffine.Point, ∃ t ∈ S, ∃ z : (shortE A B).toAffine.Point,
          y - t = m • z := by
  classical
  have hm_fin : Module.Finite ℤ (shortE A B).toAffine.Point := fieldMordellWeil_rat (shortE A B)
  have hm_pos : 0 < m := by omega
  let G := (shortE A B).toAffine.Point
  let mh := nsmulAddMonoidHom (α := G) m
  obtain ⟨hfinQ, hcardQ⟩ := Conjectures.CenterManuscripts.MordellWeilIndex G m hm_pos
  let _ : Fintype (G ⧸ mh.range) := Fintype.ofFinite (G ⧸ mh.range)
  have htarget : targetCosetsF (fromRatF A) (fromRatF B) m r = Fintype.card (G ⧸ mh.range) := by
    rw [← Nat.card_eq_fintype_card, hcardQ, ← hr, card_mTorsion_eq_length A B hm]
    rfl
  let qMap : Option (ℕ × ℕ) → G ⧸ mh.range := fun c => QuotientAddGroup.mk (codeToPoint A B c)
  have hnodup_q : ∀ N, ((collectCodesF (fromRatF A) (fromRatF B) m N).map qMap).Nodup := by
    intro N
    obtain ⟨hv, hp, _⟩ := collectCodesF_invariants A B hm N
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hp
    intro c₁ c₂ hc₁ hc₂ hfalse hq
    have htrue := (sameCoset_code_iff hm (hv c₁ hc₁) (hv c₂ hc₂)
      (toOpt_codeToPoint (hv c₁ hc₁)) (toOpt_codeToPoint (hv c₂ hc₂))).mpr hq
    rw [htrue] at hfalse
    cases hfalse
  have hexN : ∃ N, (collectCodesF (fromRatF A) (fromRatF B) m N).length =
      targetCosetsF (fromRatF A) (fromRatF B) m r := by
    have hidx : ∀ q : G ⧸ mh.range, ∃ n : ℕ, codeToOptQ (candCode n) = toOpt (Quotient.out q) :=
      fun q => candCode_surj (toOpt (Quotient.out q))
    choose idx hidx using hidx
    set N₀ := (Finset.univ.sup idx) + 1
    refine ⟨N₀, ?_⟩
    obtain ⟨hv, _, hcov⟩ := collectCodesF_invariants A B hm N₀
    have hsurj : ((collectCodesF (fromRatF A) (fromRatF B) m N₀).map qMap).toFinset =
        Finset.univ := by
      ext q
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
      have hlt : idx q < N₀ := Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ q))
      have hcand_valid : ∀ u, candCode (idx q) = some u → valid u.1 ∧ valid u.2 := by
        intro u hu
        unfold candCode at hu
        by_cases h0 : idx q = 0
        · simp [h0] at hu
        · simp only [h0, ↓reduceIte] at hu
          by_cases hv_u : valid (idx q - 1).unpair.1 ∧ valid (idx q - 1).unpair.2
          · simp only [decide_eq_true hv_u, ↓reduceIte, Option.some.injEq] at hu
            subst hu
            exact hv_u
          · simp [decide_eq_false hv_u] at hu
      have hon : onCurveCodeF (fromRatF A) (fromRatF B) (candCode (idx q)) = true :=
        (onCurveCodeF_iff _).mpr ⟨hcand_valid, Quotient.out q, (hidx q).symm⟩
      obtain ⟨d, hd, hsc⟩ := hcov (idx q) hlt hon
      refine ⟨d, hd, ?_⟩
      have hqeq := (sameCoset_code_iff hm hon (hv d hd) (hidx q).symm (toOpt_codeToPoint (hv d hd))).mp hsc
      dsimp only [qMap]
      rw [← hqeq]
      exact Quotient.out_eq q
    rw [htarget]
    have hcard := congrArg Finset.card hsurj
    rw [List.toFinset_card_of_nodup (hnodup_q N₀), List.length_map, Finset.card_univ] at hcard
    exact hcard
  obtain ⟨N₀, hN₀⟩ := hexN
  have hrfind : ∃ N ∈ Nat.rfind (fun N =>
      Part.some (decide ((collectCodesF (fromRatF A) (fromRatF B) m N).length =
        targetCosetsF (fromRatF A) (fromRatF B) m r))), N ≤ N₀ :=
    Nat.rfind_min' (p := fun N =>
      decide ((collectCodesF (fromRatF A) (fromRatF B) m N).length =
        targetCosetsF (fromRatF A) (fromRatF B) m r)) (decide_eq_true hN₀)
  obtain ⟨N, hNmem, _⟩ := hrfind
  have hNlen : (collectCodesF (fromRatF A) (fromRatF B) m N).length =
      targetCosetsF (fromRatF A) (fromRatF B) m r := by
    have hspec := Nat.rfind_spec hNmem
    simpa using hspec
  obtain ⟨hv, _, _⟩ := collectCodesF_invariants A B hm N
  refine ⟨collectUpToF (fromRatF A) (fromRatF B) m N, Part.mem_map _ hNmem, ?_, ?_, ?_, ?_⟩
  · unfold collectUpToF
    have hnd := hnodup_q N
    have hcomp : (collectCodesF (fromRatF A) (fromRatF B) m N).map qMap =
        ((collectCodesF (fromRatF A) (fromRatF B) m N).map codeToOptQ).map
          (fun p => QuotientAddGroup.mk
            (if h : onCurve A B p = true then ofOpt A B p h else 0)) := by
      rw [List.map_map]
      rfl
    rw [hcomp] at hnd
    exact List.Nodup.of_map _ hnd
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, P, hP⟩ := (onCurveCodeF_iff c).mp (hv c hc)
    exact (onCurve_iff _).mpr ⟨P, hP⟩
  · unfold collectUpToF
    rw [List.length_map, hNlen]
    rfl
  · let S : Finset G := ((collectCodesF (fromRatF A) (fromRatF B) m N).map (codeToPoint A B)).toFinset
    refine ⟨S, ?_, ?_⟩
    · intro P
      simp only [S, List.mem_toFinset, List.mem_map, collectUpToF]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, (toOpt_codeToPoint (hv c hc)).symm⟩
      · rintro ⟨c, hc, heq⟩
        refine ⟨c, hc, toOpt_injective ?_⟩
        rw [toOpt_codeToPoint (hv c hc), heq]
    · have huniv : ((collectCodesF (fromRatF A) (fromRatF B) m N).map qMap).toFinset =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup (hnodup_q N), List.length_map, hNlen, htarget]
      intro y
      have hmem : QuotientAddGroup.mk y ∈
          ((collectCodesF (fromRatF A) (fromRatF B) m N).map qMap).toFinset := by
        rw [huniv]
        exact Finset.mem_univ _
      rw [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨c, hc, hqeq⟩ := hmem
      refine ⟨codeToPoint A B c, ?_, ?_⟩
      · simp only [S, List.mem_toFinset, List.mem_map]
        exact ⟨c, hc, rfl⟩
      · have hrel : -(codeToPoint A B c) + y ∈ mh.range := QuotientAddGroup.eq.mp hqeq
        obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hrel
        refine ⟨z, ?_⟩
        simp only [mh, nsmulAddMonoidHom_apply] at hz
        rw [hz]
        abel

end Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
