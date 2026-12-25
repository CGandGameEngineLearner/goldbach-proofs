import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.OrbitPR
import Conjectures.CenterManuscripts.SurfaceFilterTrichotomy.TailStability

namespace SurfaceFilterTrichotomy
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB Polynomial

abbrev TInput := ℕ × ℕ × ℤ × Tests

/-- Decidable filter-map over a list of words, built from `List.foldr` for easy `Primrec`. -/
def filterMapWords {α : Type*} (P : α → Word → Prop) [∀ a w, Decidable (P a w)]
    (g : α → Word → Pt) (l : α → List Word) (a : α) : List Pt :=
  (l a).foldr (fun w acc => if P a w then g a w :: acc else acc) []

lemma mem_filterMapWords {α : Type*} (P : α → Word → Prop) [∀ a w, Decidable (P a w)]
    (g : α → Word → Pt) (l : α → List Word) (a : α) (p : Pt) :
    p ∈ filterMapWords P g l a ↔ ∃ w ∈ l a, P a w ∧ g a w = p := by
  unfold filterMapWords
  induction l a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hP : P a w
    · simp only [if_pos hP, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨w', hw', hPw', rfl⟩)
        · exact ⟨w, Or.inl rfl, hP, rfl⟩
        · exact ⟨w', Or.inr hw', hPw', rfl⟩
      · rintro ⟨w', rfl | hw', hPw', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w', hw', hPw', rfl⟩
    · simp only [if_neg hP, ih]
      constructor
      · rintro ⟨w', hw', hPw', rfl⟩
        exact ⟨w', Or.inr hw', hPw', rfl⟩
      · rintro ⟨w', rfl | hw', hPw', rfl⟩
        · exact (hP hPw').elim
        · exact ⟨w', hw', hPw', rfl⟩

/-- Finite list of accepted points for `(e, b, t, L)` from words of length `≤ finBound`. -/
def finList {W : ℕ → Prop} (S : SFB.Setup W) (a : TInput) : List Pt :=
  letI := Classical.propDecidable
  filterMapWords
    (fun r w => Reduced w ∧ S.valid r.1 (S.T r.2.1 r.1 r.2.2.1) w ∧
      test r.2.2.2 (extend r.2.2.1 (point S.X (S.T r.2.1 r.1 r.2.2.1) r.1 w)))
    (fun r w => point S.X (S.T r.2.1 r.1 r.2.2.1) r.1 w)
    (fun r => PR.words (finBound S r.2.1 r.1 r.2.2.1 r.2.2.2))
    a

/-- Main trichotomy decision function `h : (ℕ × ℕ × ℤ × Tests) → (List Pt ⊕ Bool)`. -/
def trichFun {W : ℕ → Prop} (S : SFB.Setup W) (a : TInput) : List Pt ⊕ Bool :=
  letI := Classical.propDecidable
  if case1At S a.2.1 a.1 a.2.2.1 a.2.2.2 then Sum.inr true
  else if case2At S a.2.1 a.1 a.2.2.1 a.2.2.2 then Sum.inr false
  else Sum.inl (finList S a)

namespace PRHelpers

open Primrec SFB.PR

variable {α : Type} [Primcodable α]
variable {W : ℕ → Prop} (S : SFB.Setup W)

lemma pr_T {hb : α → ℕ} {he : α → ℕ} {ht : α → ℤ}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) :
    Primrec fun a => S.T (hb a) (he a) (ht a) :=
  plus (cast h1) (times (const (S.C : ℤ))
    (ipow (plus (plus (const 1) (cast h2)) (ipow h3 (const 2))) (const S.A)))

lemma pr_cap {x : α → ℕ} (hx : Primrec x) : Primrec fun a => cap (x a) :=
  pow (const 2) (pow (const 2) hx)

lemma pr_constSum {f : α → ℤ} {he : α → ℕ} {ht : α → ℤ}
    (hf : Primrec f) (h2 : Primrec he) (h3 : Primrec ht) :
    Primrec fun a => constSum S.X (f a) (he a) (ht a) := by
  have p := fun q => abs (poly hf q)
  unfold constSum
  exact add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add
    (p S.D.K) (p S.D.a)) (p S.D.b)) (p S.D.c)) (p S.D.κ)) (p S.D.α)) (p S.D.β))
    (p S.D.cX)) (p S.D.cY)) (p S.X.W0)) (p S.X.We)) (p S.X.Wx)) (p S.X.Wy)) (p S.X.Wz))
    (abs (ipow hf (const S.X.d)))) (const S.X.M)) h2) (abs h3)

lemma pr_JAt {hb he : α → ℕ} {ht : α → ℤ}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) :
    Primrec fun a => JAt S (hb a) (he a) (ht a) :=
  abs (times (const 2) (poly (pr_T S h1 h2 h3) S.D.K))

lemma pr_mAt {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => mAt S (hb a) (he a) (ht a) (hL a) :=
  pr_cap (add (add (add (add (pr_constSum S (pr_T S h1 h2 h3) h2 h3) (const 6)) (const 24))
    (measure h4)) (const 4))

lemma pr_hAt {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => hAt S (hb a) (he a) (ht a) (hL a) :=
  add (mul (const 2) (pr_mAt S h1 h2 h3 h4)) (const 1)

lemma pr_BAt {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => BAt S (hb a) (he a) (ht a) (hL a) := by
  have hm := pr_mAt S h1 h2 h3 h4
  have h2m := mul (const 2) hm
  exact add (mul (add hm (const 1)) (add hm (const 1)))
    (mul (mul h2m h2m) (pr_JAt S h1 h2 h3))

lemma pr_MAt {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => MAt S (hb a) (he a) (ht a) (hL a) := by
  have hT := pr_T S h1 h2 h3
  exact mul (mul (mul (mod h4) (abs (poly hT S.D.cX))) (abs (poly hT S.D.cY)))
    (abs (poly hT S.X.Wz))

lemma pr_stepBound {hb he : α → ℕ} {ht : α → ℤ}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) :
    Primrec fun a => stepBound S (hb a) (he a) (ht a) := by
  have hT := pr_T S h1 h2 h3
  have hs : Primrec fun a => seedAt S.D (S.T (hb a) (he a) (ht a)) := by
    simp only [seedAt_val]
    exact triple (poly hT S.D.α) (poly hT S.D.β) (poly hT (S.D.γ + S.D.S))
  exact mul (const 2) (add (add (add (add (add (add (add
    (abs (times (const 2) (poly hT S.D.K)))
    (abs (poly hT S.D.a))) (abs (poly hT S.D.b))) (abs (poly hT S.D.c)))
    (abs (atFin hs 0))) (abs (atFin hs 1))) (abs (atFin hs 2))) (const 2))

lemma pr_Q0At {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => Q0At S (hb a) (he a) (ht a) (hL a) := by
  have hT := pr_T S h1 h2 h3
  have hnb := add (add (add (pr_constSum S hT h2 h3) (pr_stepBound S h1 h2 h3))
    (pr_BAt S h1 h2 h3 h4)) (const 2)
  have hNt := add (add (add hnb (const 8)) (mul (const 14) (pr_hAt S h1 h2 h3 h4))) (const 24)
  exact add (pr_cap (add (add hNt (measure h4)) (const 4))) (const 2)

lemma pr_finBound {hb he : α → ℕ} {ht : α → ℤ} {hL : α → Tests}
    (h1 : Primrec hb) (h2 : Primrec he) (h3 : Primrec ht) (h4 : Primrec hL) :
    Primrec fun a => finBound S (hb a) (he a) (ht a) (hL a) :=
  add (add (add (pr_hAt S h1 h2 h3 h4) (mul (const 2) (pr_Q0At S h1 h2 h3 h4)))
    (pr_BAt S h1 h2 h3 h4)) (const 1)

lemma pr_alt {hi hj : α → I} {hq : α → ℕ}
    (h1 : Primrec hi) (h2 : Primrec hj) (h3 : Primrec hq) :
    Primrec fun a => alt (hi a) (hj a) (hq a) := by
  have hrec := Primrec.nat_rec'
    (f := hq) (g := fun _ : α => ([] : Word))
    (h := fun a (r : ℕ × Word) => hi a :: hj a :: r.2)
    h3 (const ([] : Word))
    (to₂ (list_cons.comp (h1.comp fst) (list_cons.comp (h2.comp fst) (snd.comp snd))))
  refine hrec.of_eq fun a => ?_
  generalize hq a = q
  induction q with
  | zero => rfl
  | succ q ih => simp [alt, ih]

lemma pr_span {hB hM : α → ℕ} (h1 : Primrec hB) (h2 : Primrec hM) :
    Primrec fun a => span (hB a) (hM a) := by
  have hM3 : Primrec fun a => (hM a) ^ 3 := pow h2 (const 3)
  unfold span
  exact add (mul (const 6) (mul hM3 (add h1 (const 1)))) hM3

lemma pr_lim : Primrec fun a : TInput =>
    hAt S a.2.1 a.1 a.2.2.1 a.2.2.2 + span (BAt S a.2.1 a.1 a.2.2.1 a.2.2.2) (MAt S a.2.1 a.1 a.2.2.1 a.2.2.2) := by
  have he : Primrec fun a : TInput => a.1 := fst
  have hb : Primrec fun a : TInput => a.2.1 := fst.comp snd
  have ht : Primrec fun a : TInput => a.2.2.1 := fst.comp (snd.comp snd)
  have hL : Primrec fun a : TInput => a.2.2.2 := snd.comp (snd.comp snd)
  exact add (pr_hAt S hb he ht hL) (pr_span (pr_BAt S hb he ht hL) (pr_MAt S hb he ht hL))

lemma pr_passAt : PrimrecPred fun r : TInput × Word => passAt S r.1.2.1 r.1.1 r.1.2.2.1 r.1.2.2.2 r.2 := by
  have he' : Primrec fun r : TInput × Word => r.1.1 := fst.comp fst
  have hb' : Primrec fun r : TInput × Word => r.1.2.1 := (fst.comp snd).comp fst
  have ht' : Primrec fun r : TInput × Word => r.1.2.2.1 := (fst.comp (snd.comp snd)).comp fst
  have hL' : Primrec fun r : TInput × Word => r.1.2.2.2 := (snd.comp (snd.comp snd)).comp fst
  have hT' := pr_T S hb' he' ht'
  have hw : Primrec fun r : TInput × Word => r.2 := snd
  have h1 : PrimrecPred fun r : TInput × Word => Reduced r.2 := reduced hw
  have h2 : PrimrecPred fun r : TInput × Word =>
      Tall (BAt S r.1.2.1 r.1.1 r.1.2.2.1 r.1.2.2.2) (r.2.drop (hAt S r.1.2.1 r.1.1 r.1.2.2.1 r.1.2.2.2)) :=
    tall (list_drop.comp (pr_hAt S hb' he' ht' hL') hw) (pr_BAt S hb' he' ht' hL')
  have h3 : PrimrecPred fun r : TInput × Word =>
      S.valid r.1.1 (S.T r.1.2.1 r.1.1 r.1.2.2.1) r.2 :=
    linked S.X hT' he' hw (toPoint S.X hT' he' hw)
  have h4 : PrimrecPred fun r : TInput × Word =>
      test r.1.2.2.2 (extend r.1.2.2.1 (point S.X (S.T r.1.2.1 r.1.1 r.1.2.2.1) r.1.1 r.2)) :=
    filterPR hL' (ext ht' (toPoint S.X hT' he' hw))
  refine (h1.and (h2.and (h3.and h4))).of_eq fun r => ?_
  rfl

lemma pr_case1At : PrimrecPred fun a : TInput => case1At S a.2.1 a.1 a.2.2.1 a.2.2.2 := by
  have h : PrimrecPred fun a : TInput =>
      ∃ w : Word, w.length ≤ hAt S a.2.1 a.1 a.2.2.1 a.2.2.2 +
        span (BAt S a.2.1 a.1 a.2.2.1 a.2.2.2) (MAt S a.2.1 a.1 a.2.2.1 a.2.2.2) ∧
        passAt S a.2.1 a.1 a.2.2.1 a.2.2.2 w :=
    anyW (p := fun (a : TInput) (w : Word) => passAt S a.2.1 a.1 a.2.2.1 a.2.2.2 w) (pr_lim S) (pr_passAt S)
  exact h.of_eq fun _ => Iff.rfl

lemma pr_case2At : PrimrecPred fun a : TInput => case2At S a.2.1 a.1 a.2.2.1 a.2.2.2 := by
  have he : Primrec fun a : TInput => a.1 := fst
  have hb : Primrec fun a : TInput => a.2.1 := fst.comp snd
  have ht : Primrec fun a : TInput => a.2.2.1 := fst.comp (snd.comp snd)
  have hL : Primrec fun a : TInput => a.2.2.2 := snd.comp (snd.comp snd)
  have hpred : PrimrecPred fun a : TInput =>
      ∃ a0 : Word, a0.length ≤ hAt S a.2.1 a.1 a.2.2.1 a.2.2.2 ∧
      ∃ i0 ∈ ([0, 1, 2] : List I),
      ∃ j0 ∈ ([0, 1, 2] : List I),
      ∃ b0 : Word, b0.length ≤ BAt S a.2.1 a.1 a.2.2.1 a.2.2.2 + 1 ∧
      ∃ q0 ∈ List.range (Q0At S a.2.1 a.1 a.2.2.1 a.2.2.2 + MAt S a.2.1 a.1 a.2.2.1 a.2.2.2 ^ 3 + 1),
        i0 ≠ j0 ∧
        Q0At S a.2.1 a.1 a.2.2.1 a.2.2.2 ≤ q0 ∧
        Reduced (tailWord a0 i0 j0 q0 b0) ∧
        S.valid a.1 (S.T a.2.1 a.1 a.2.2.1) (tailWord a0 i0 j0 q0 b0) ∧
        test a.2.2.2 (extend a.2.2.1 (point S.X (S.T a.2.1 a.1 a.2.2.1) a.1 (tailWord a0 i0 j0 q0 b0))) := by
    refine anyW (pr_hAt S hb he ht hL) ?_
    refine anyL (const ([0, 1, 2] : List I)) ?_
    refine anyL (const ([0, 1, 2] : List I)) ?_
    have pIn : Primrec fun r : ((TInput × Word) × I) × I => r.1.1.1 := fst.comp (fst.comp fst)
    refine anyW (add (pr_BAt S (hb.comp pIn) (he.comp pIn) (ht.comp pIn) (hL.comp pIn)) (const 1)) ?_
    have pIn2 : Primrec fun r : (((TInput × Word) × I) × I) × Word => r.1.1.1.1 :=
      pIn.comp fst
    have hRange : Primrec fun r : (((TInput × Word) × I) × I) × Word =>
        List.range (Q0At S r.1.1.1.1.2.1 r.1.1.1.1.1 r.1.1.1.1.2.2.1 r.1.1.1.1.2.2.2 +
          MAt S r.1.1.1.1.2.1 r.1.1.1.1.1 r.1.1.1.1.2.2.1 r.1.1.1.1.2.2.2 ^ 3 + 1) :=
      list_range.comp (add (add
        (pr_Q0At S (hb.comp pIn2) (he.comp pIn2) (ht.comp pIn2) (hL.comp pIn2))
        (pow (pr_MAt S (hb.comp pIn2) (he.comp pIn2) (ht.comp pIn2) (hL.comp pIn2)) (const 3)))
        (const 1))
    refine anyL hRange ?_
    -- Unpack coordinates of `((((a, a0), i0), j0), b0), q0`
    let gIn : (((((TInput × Word) × I) × I) × Word) × ℕ) → TInput := fun r => r.1.1.1.1.1
    let ga0 : (((((TInput × Word) × I) × I) × Word) × ℕ) → Word := fun r => r.1.1.1.1.2
    let gi0 : (((((TInput × Word) × I) × I) × Word) × ℕ) → I := fun r => r.1.1.1.2
    let gj0 : (((((TInput × Word) × I) × I) × Word) × ℕ) → I := fun r => r.1.1.2
    let gb0 : (((((TInput × Word) × I) × I) × Word) × ℕ) → Word := fun r => r.1.2
    let gq0 : (((((TInput × Word) × I) × I) × Word) × ℕ) → ℕ := fun r => r.2
    have hIn : Primrec gIn := pIn2.comp fst
    have ha0 : Primrec ga0 := snd.comp (fst.comp (fst.comp (fst.comp fst)))
    have hi0 : Primrec gi0 := snd.comp (fst.comp (fst.comp fst))
    have hj0 : Primrec gj0 := snd.comp (fst.comp fst)
    have hb0 : Primrec gb0 := snd.comp fst
    have hq0 : Primrec gq0 := snd
    have he' := he.comp hIn
    have hb' := hb.comp hIn
    have ht' := ht.comp hIn
    have hL' := hL.comp hIn
    have hT' := pr_T S hb' he' ht'
    have htw : Primrec fun r => tailWord (ga0 r) (gi0 r) (gj0 r) (gq0 r) (gb0 r) :=
      list_append.comp (list_append.comp ha0 (pr_alt hi0 hj0 hq0)) hb0
    exact ((Primrec.eq.comp hi0 hj0).not).and
      ((nat_le.comp (pr_Q0At S hb' he' ht' hL') hq0).and
        ((reduced htw).and
          ((linked S.X hT' he' htw (toPoint S.X hT' he' htw)).and
            (filterPR hL' (ext ht' (toPoint S.X hT' he' htw))))))
  refine hpred.of_eq fun a => ?_
  simp only [case2At, List.mem_range]
  constructor
  · rintro ⟨a0, ha0, i0, -, j0, -, b0, hb0, q0, hqlt, hij, hqge, hred, hval, htest⟩
    exact ⟨a0, i0, j0, b0, q0, ha0, hij, hb0, hqge, by omega, hred, hval, htest⟩
  · rintro ⟨a0, i0, j0, b0, q0, ha0, hij, hb0, hqge, hqle, hred, hval, htest⟩
    exact ⟨a0, ha0, i0, by fin_cases i0 <;> simp, j0, by fin_cases j0 <;> simp,
      b0, hb0, q0, by omega, hij, hqge, hred, hval, htest⟩

lemma pr_finList : Primrec (finList S) := by
  have he : Primrec fun a : TInput => a.1 := fst
  have hb : Primrec fun a : TInput => a.2.1 := fst.comp snd
  have ht : Primrec fun a : TInput => a.2.2.1 := fst.comp (snd.comp snd)
  have hL : Primrec fun a : TInput => a.2.2.2 := snd.comp (snd.comp snd)
  have hW : Primrec fun a : TInput => PR.words (finBound S a.2.1 a.1 a.2.2.1 a.2.2.2) :=
    list_words.comp (pr_finBound S hb he ht hL)
  have hP : PrimrecPred fun r : TInput × Word =>
      Reduced r.2 ∧ S.valid r.1.1 (S.T r.1.2.1 r.1.1 r.1.2.2.1) r.2 ∧
      test r.1.2.2.2 (extend r.1.2.2.1 (point S.X (S.T r.1.2.1 r.1.1 r.1.2.2.1) r.1.1 r.2)) := by
    have he' : Primrec fun r : TInput × Word => r.1.1 := he.comp fst
    have hb' : Primrec fun r : TInput × Word => r.1.2.1 := hb.comp fst
    have ht' : Primrec fun r : TInput × Word => r.1.2.2.1 := ht.comp fst
    have hL' : Primrec fun r : TInput × Word => r.1.2.2.2 := hL.comp fst
    have hT' := pr_T S hb' he' ht'
    exact (reduced snd).and
      ((linked S.X hT' he' snd (toPoint S.X hT' he' snd)).and
        (filterPR hL' (ext ht' (toPoint S.X hT' he' snd))))
  have hG : Primrec fun r : TInput × Word =>
      point S.X (S.T r.1.2.1 r.1.1 r.1.2.2.1) r.1.1 r.2 :=
    toPoint S.X (pr_T S (hb.comp fst) (he.comp fst) (ht.comp fst)) (he.comp fst) snd
  unfold finList filterMapWords
  letI := Classical.propDecidable
  exact list_foldr
    (h := fun (a : TInput) (r : Word × List Pt) =>
      if Reduced r.1 ∧ S.valid a.1 (S.T a.2.1 a.1 a.2.2.1) r.1 ∧
          test a.2.2.2 (extend a.2.2.1 (point S.X (S.T a.2.1 a.1 a.2.2.1) a.1 r.1))
      then point S.X (S.T a.2.1 a.1 a.2.2.1) a.1 r.1 :: r.2 else r.2)
    hW (const [])
    (to₂ (Primrec.ite (hP.comp (Primrec.pair fst (fst.comp snd)))
      (list_cons.comp (hG.comp (Primrec.pair fst (fst.comp snd))) (snd.comp snd))
      (snd.comp snd)))

lemma computable_trichFun : Computable (trichFun S) := by
  letI := Classical.propDecidable
  have hpr : Primrec (trichFun S) :=
    Primrec.ite (pr_case1At S) (const (Sum.inr true))
      (Primrec.ite (pr_case2At S) (const (Sum.inr false))
        (Primrec.sumInl.comp (pr_finList S)))
  exact hpr.to_comp

end PRHelpers

lemma trichFun_spec {W : ℕ → Prop} (S : SFB.Setup W) (e b : ℕ) (t : ℤ) (L : Tests) :
    (∀ l, trichFun S (e, b, t, L) = Sum.inl l → ∀ p, (S.ok b e L t p ↔ p ∈ l)) ∧
    (∀ j, trichFun S (e, b, t, L) = Sum.inr j →
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N,
        let M := (Real.log H) ^ (if j then 2 else 1 : ℕ)
        a * M ≤ (Nat.card (Slice (S.ok b e L t) H) : ℝ) ∧
        (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤ c * M) := by
  letI := Classical.propDecidable
  unfold trichFun
  by_cases h1 : case1At S b e t L
  · simp only [if_pos h1]
    refine ⟨(fun l hl => by cases hl), fun j hj => ?_⟩
    cases hj
    obtain ⟨w, -, hw⟩ := h1
    simpa using branch_bounds S hw
  · simp only [if_neg h1]
    by_cases h2 : case2At S b e t L
    · simp only [if_pos h2]
      refine ⟨(fun l hl => by cases hl), fun j hj => ?_⟩
      cases hj
      simpa using tail_bounds S h1 h2
    · simp only [if_neg h2]
      refine ⟨fun l hl => ?_, (fun j hj => by cases hj)⟩
      cases hl
      intro p
      rw [finList, mem_filterMapWords]
      constructor
      · intro hp
        obtain ⟨w, hlen, hred, hval, htest, hpeq⟩ := finite_word_bound S h1 h2 hp
        exact ⟨w, (PR.words_iff w _).mpr hlen, ⟨hred, hval, htest⟩, hpeq⟩
      · rintro ⟨w, -, ⟨-, hval, htest⟩, rfl⟩
        exact ⟨link.ev hval, htest⟩

end
end SurfaceFilterTrichotomy
