import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.HilbertHeightEnumeration

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

open Polynomial MvPolynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open HilbertExactEvaluation HilbertRationalCodec

abbrev T := List (ℤ × ℕ × ℕ)

noncomputable abbrev poly (l : T) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable abbrev Z (l : T) : Set (ℚ × ℚ) :=
  {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

noncomputable abbrev q (l : T) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

noncomputable abbrev absq (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))

noncomputable abbrev W (a : ℚ × ℚ × ℚ × ℚ × ℚ) : WeierstrassCurve ℚ :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩

noncomputable abbrev R : Prop :=
  ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧
    ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point

noncomputable abbrev high (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧
  ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y

noncomputable abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev par (l : T) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

noncomputable abbrev one (l : T) : Prop :=
  absq l ∧ ¬ high l ∧ ¬ par l

noncomputable abbrev M : Prop :=
  ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧
    ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l)

abbrev Poly := SystemOps.L
abbrev TriplePoly := Poly × Poly × Poly
abbrev DenseIntPoly := List ℤ

lemma prim_bool_or : Primrec₂ (· || ·) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

lemma prim_bool_and : Primrec₂ (· && ·) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

lemma prim_bool_not : Primrec Bool.not :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun a => by
    cases a <;> rfl

lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => f a && g a) :=
  prim_bool_and.to_comp.comp hf hg

lemma computable_bool_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => f a || g a) :=
  prim_bool_or.to_comp.comp hf hg

lemma computable_bool_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable (fun a => !f a) :=
  prim_bool_not.to_comp.comp hf

lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t e : α → β}
    (hc : Computable c) (ht : Computable t) (he : Computable e) :
    Computable (fun a => if c a = true then t a else e a) := by
  have h1 : Primrec (fun s : Bool × β × β => if s.1 = true then s.2.1 else s.2.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (h1.to_comp.comp (hc.pair (ht.pair he))).of_eq fun _ => rfl

lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {L : α → List β} {p : α → β → Bool}
    (hL : Computable L) (hp : Computable₂ p) :
    Computable (fun a => (L a).all (p a)) := by
  let test : α → ℕ → Bool := fun a i =>
    if decide (i < (L a).length) = true then !p a ((L a).getD i default) else true
  have hlen : Computable (fun s : α × ℕ => (L s.1).length) :=
    Primrec.list_length.to_comp.comp (hL.comp Computable.fst)
  have hlt : Computable (fun s : α × ℕ => decide (s.2 < (L s.1).length)) :=
    Primrec.nat_lt.decide.to_comp.comp Computable.snd hlen
  have hget : Computable (fun s : α × ℕ => (L s.1).getD s.2 default) :=
    ((Primrec.list_getD (default : β)).to_comp.comp (hL.comp Computable.fst) Computable.snd)
  have htest : Computable₂ test :=
    (computable_ite hlt
      (computable_bool_not (hp.comp Computable.fst hget))
      (Computable.const true)).to₂
  have hr : Partrec (fun a => Nat.rfind (fun i => Part.some (test a i))) :=
    Partrec.rfind htest.partrec
  have htot : ∀ a, (Nat.rfind (fun i => Part.some (test a i))).Dom := by
    intro a
    refine Nat.rfind_dom.mpr ⟨(L a).length, ?_, fun _ => trivial⟩
    simp [test]
  have hidx : Computable (fun a => (Nat.rfind (fun i => Part.some (test a i))).get (htot a)) := by
    refine hr.of_eq_tot fun a => ?_
    exact Part.get_mem (htot a)
  have hcmp : Computable (fun a =>
      decide ((Nat.rfind (fun i => Part.some (test a i))).get (htot a) = (L a).length)) :=
    Primrec.eq.decide.to_comp.comp hidx (Primrec.list_length.to_comp.comp hL)
  refine hcmp.of_eq fun a => ?_
  set n := (Nat.rfind (fun i => Part.some (test a i))).get (htot a)
  have hmem : n ∈ Nat.rfind (fun i => Part.some (test a i)) := Part.get_mem (htot a)
  have hspec : test a n = true := by
    simpa using Nat.rfind_spec hmem
  have hmin : ∀ m < n, test a m = false := by
    intro m hm
    simpa using Nat.rfind_min hmem hm
  have hle : n ≤ (L a).length := by
    by_contra hgt
    have hlt' : (L a).length < n := by omega
    have hf := hmin (L a).length hlt'
    simp [test] at hf
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro heq x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlt_n : i < n := heq ▸ hi
    have hf := hmin i hlt_n
    simp only [test, decide_eq_true hi, ↓reduceIte, List.getD_eq_getElem _ _ hi,
      Bool.not_eq_false'] at hf
    exact hf
  · intro hall
    by_contra hne
    have hlt_l : n < (L a).length := by omega
    simp only [test, decide_eq_true hlt_l, ↓reduceIte, List.getD_eq_getElem _ _ hlt_l,
      Bool.not_eq_true'] at hspec
    have ht := hall (L a)[n] (List.getElem_mem hlt_l)
    rw [ht] at hspec
    cases hspec

lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {L : α → List β} {p : α → β → Bool}
    (hL : Computable L) (hp : Computable₂ p) :
    Computable (fun a => (L a).any (p a)) := by
  have hall := computable_list_all hL (computable_bool_not hp).to₂
  refine (computable_bool_not hall).of_eq fun a => ?_
  induction L a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not]
    rw [ih]

def pairwiseBool {β : Type*} [Inhabited β] (R : β → β → Bool) (l : List β) : Bool :=
  (List.range l.length).all fun i =>
    (List.range l.length).all fun j =>
      !(decide (i < j)) || R (l.getD i default) (l.getD j default)

lemma pairwiseBool_eq_true_iff {β : Type*} [Inhabited β] (R : β → β → Bool) (l : List β) :
    pairwiseBool R l = true ↔ l.Pairwise (fun x y => R x y = true) := by
  unfold pairwiseBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    rcases h i hi j hj with hle | hr
    · omega
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hr
      exact hr
  · intro h i hi j hj
    by_cases hij : i < j
    · right
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact h i j hi hj hij
    · left
      omega

lemma computable_pairwiseBool {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {L : α → List β} {R : α → β → β → Bool}
    (hL : Computable L)
    (hR : Computable (fun t : α × β × β => R t.1 t.2.1 t.2.2)) :
    Computable (fun a => pairwiseBool (R a) (L a)) := by
  have hrange : Computable (fun a => List.range (L a).length) :=
    Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hL)
  have hinner : Computable₂ (fun (ai : α × ℕ) (j : ℕ) =>
      !(decide (ai.2 < j)) || R ai.1 ((L ai.1).getD ai.2 default) ((L ai.1).getD j default)) := by
    have h1 : Computable (fun s : (α × ℕ) × ℕ => !(decide (s.1.2 < s.2))) :=
      computable_bool_not
        (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    have hLi : Computable (fun s : (α × ℕ) × ℕ => (L s.1.1).getD s.1.2 default) :=
      (Primrec.list_getD (default : β)).to_comp.comp
        (hL.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst)
    have hLj : Computable (fun s : (α × ℕ) × ℕ => (L s.1.1).getD s.2 default) :=
      (Primrec.list_getD (default : β)).to_comp.comp
        (hL.comp (Computable.fst.comp Computable.fst)) Computable.snd
    have h2 : Computable (fun s : (α × ℕ) × ℕ =>
        R s.1.1 ((L s.1.1).getD s.1.2 default) ((L s.1.1).getD s.2 default)) :=
      hR.comp ((Computable.fst.comp Computable.fst).pair (hLi.pair hLj))
    exact (computable_bool_or h1 h2).to₂
  have hmid : Computable₂ (fun (a : α) (i : ℕ) =>
      (List.range (L a).length).all fun j =>
        !(decide (i < j)) || R a ((L a).getD i default) ((L a).getD j default)) :=
    (computable_list_all (hrange.comp Computable.fst) hinner).to₂
  exact (computable_list_all hrange hmid).of_eq fun _ => rfl

theorem dovetail3 {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] [Inhabited β] [Inhabited γ] [Inhabited δ]
    {yes : α → β → Bool} {noA : α → γ → Bool} {noB : α → δ → Bool}
    (hy : Computable₂ yes) (hnA : Computable₂ noA) (hnB : Computable₂ noB) :
    ∃ f : α →. Bool, Partrec f ∧ ∀ a,
      ((∃ b, yes a b = true) ∨ (∃ c, noA a c = true) ∨ (∃ d, noB a d = true)) →
      ∃ v ∈ f a,
        (v = true → ∃ b, yes a b = true) ∧
        (v = false → (∃ c, noA a c = true) ∨ (∃ d, noB a d = true)) := by
  let test : α → β × γ × δ → Option Bool := fun a w =>
    if yes a w.1 = true then some true
    else if (noA a w.2.1 || noB a w.2.2) = true then some false
    else none
  let step : α → ℕ → Option Bool := fun a n =>
    (Encodable.decode (α := β × γ × δ) n).bind (test a)
  have htest : Computable₂ test := by
    have h1 : Computable (fun s : α × (β × γ × δ) => yes s.1 s.2.1) :=
      hy.comp Computable.fst (Computable.fst.comp Computable.snd)
    have h2 : Computable (fun s : α × (β × γ × δ) => noA s.1 s.2.2.1 || noB s.1 s.2.2.2) :=
      computable_bool_or
        (hnA.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (hnB.comp Computable.fst (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    exact (computable_ite h1 (Computable.const (some true))
      (computable_ite h2 (Computable.const (some false)) (Computable.const none))).to₂
  have hstep : Computable₂ step := by
    have hdec : Computable (fun s : α × ℕ => Encodable.decode (α := β × γ × δ) s.2) :=
      Primrec.decode.to_comp.comp Computable.snd
    have hdef : Computable (fun s : α × ℕ =>
        test s.1 ((Encodable.decode (α := β × γ × δ) s.2).getD default)) :=
      htest.comp Computable.fst
        ((Primrec.option_getD_default.to_comp.comp hdec))
    have his : Computable (fun s : α × ℕ => (Encodable.decode (α := β × γ × δ) s.2).isSome) :=
      Primrec.option_isSome.to_comp.comp hdec
    have hstep1 : Computable (fun s : α × ℕ => step s.1 s.2) :=
      (computable_ite his hdef (Computable.const none)).of_eq fun s => by
        dsimp only [step]
        cases Encodable.decode (α := β × γ × δ) s.2 <;> rfl
    exact hstep1.to₂
  refine ⟨fun a => Nat.rfindOpt (step a), Partrec.rfindOpt hstep, ?_⟩
  intro a ha
  have hdom : (Nat.rfindOpt (step a)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    rcases ha with ⟨b, hb⟩ | ⟨c, hc⟩ | ⟨d, hd⟩
    · exact ⟨Encodable.encode (b, (default : γ), (default : δ)), true, by
        simp [step, test, hb]⟩
    · by_cases hy0 : yes a default = true
      · exact ⟨Encodable.encode ((default : β), c, (default : δ)), true, by
          simp [step, test, hy0]⟩
      · exact ⟨Encodable.encode ((default : β), c, (default : δ)), false, by
          simp [step, test, hy0, hc]⟩
    · by_cases hy0 : yes a default = true
      · exact ⟨Encodable.encode ((default : β), (default : γ), d), true, by
          simp [step, test, hy0]⟩
      · exact ⟨Encodable.encode ((default : β), (default : γ), d), false, by
          simp [step, test, hy0, hd]⟩
  refine ⟨_, Part.get_mem hdom, ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨w, _, hw⟩ := Option.mem_bind_iff.mp hn
  unfold test at hw
  split_ifs at hw with h1 h2
  · exact ⟨fun _ => ⟨w.1, h1⟩, fun he => by simp [he] at hw⟩
  · refine ⟨fun he => by simp [he] at hw, fun _ => ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp h2 with hc | hd
    · exact Or.inl ⟨w.2.1, hc⟩
    · exact Or.inr ⟨w.2.2, hd⟩
  · simp at hw

lemma finrank_inst_eq (E : WeierstrassCurve ℚ) (d₁ d₂ : DecidableEq ℚ) :
    @Module.finrank ℤ E.toAffine.Point _
      (@AddCommGroup.toAddCommMonoid E.toAffine.Point
        (@Point.instAddCommGroup ℚ Rat.instField E.toAffine d₁))
      (@AddCommGroup.toIntModule E.toAffine.Point
        (@Point.instAddCommGroup ℚ Rat.instField E.toAffine d₁)) =
    @Module.finrank ℤ E.toAffine.Point _
      (@AddCommGroup.toAddCommMonoid E.toAffine.Point
        (@Point.instAddCommGroup ℚ Rat.instField E.toAffine d₂))
      (@AddCommGroup.toIntModule E.toAffine.Point
        (@Point.instAddCommGroup ℚ Rat.instField E.toAffine d₂)) := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

def qToSysQ (f : Fraction) : SystemOps.Q :=
  ((f.1.1 : ℤ) - (f.1.2 : ℤ), f.2 - 1)

lemma prim_qToSysQ : Primrec qToSysQ :=
  (SparseArithmetic.diffP.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).pair
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

lemma val_qToSysQ {f : Fraction} (hf : f.2 ≠ 0) :
    SystemOps.val (qToSysQ f) = value f := by
  unfold SystemOps.val qToSysQ value signedValue
  have h1 : ((f.2 - 1 : ℕ) : ℚ) + 1 = (f.2 : ℚ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)]
  rw [h1]
  push_cast
  rfl

def sysQToFrac (x : SystemOps.Q) : Fraction :=
  ((x.1.toNat, (-x.1).toNat), x.2 + 1)

lemma prim_sysQToFrac : Primrec sysQToFrac :=
  ((SparseArithmetic.toNatP.comp Primrec.fst).pair (SparseArithmetic.negP.comp Primrec.fst)).pair
    (Primrec.succ.comp Primrec.snd)

lemma sysQToFrac_den (x : SystemOps.Q) : (sysQToFrac x).2 ≠ 0 := by
  simp [sysQToFrac]

lemma value_sysQToFrac (x : SystemOps.Q) : value (sysQToFrac x) = SystemOps.val x := by
  unfold value signedValue sysQToFrac SystemOps.val
  have h1 : ((x.1.toNat : ℤ) - ((-x.1).toNat : ℤ)) = x.1 := by omega
  have h2 : ((x.1.toNat : ℚ) - ((-x.1).toNat : ℚ)) = (x.1 : ℚ) := by exact_mod_cast h1
  rw [h2]
  push_cast
  rfl

def evalTermF (xs : List Fraction) (t : SystemOps.T) : Fraction :=
  t.2.foldr (fun i acc => mul (xs.getD i zero) acc) (sysQToFrac t.1)

def evalSysF (xs : List Fraction) (p : Poly) : Fraction :=
  p.foldr (fun t acc => add (evalTermF xs t) acc) zero

lemma prim_evalTermF : Primrec₂ evalTermF :=
  (Primrec.list_foldr (Primrec.snd.comp Primrec.snd)
    (prim_sysQToFrac.comp (Primrec.fst.comp Primrec.snd))
    (prim_mul.comp
      ((Primrec.list_getD zero).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

lemma prim_evalSysF : Primrec₂ evalSysF :=
  (Primrec.list_foldr Primrec.snd (Primrec.const zero)
    (prim_add.comp
      (prim_evalTermF.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

lemma evalTermF_spec {xs : List Fraction} (hxs : AllDenNZ xs) (t : SystemOps.T) :
    (evalTermF xs t).2 ≠ 0 ∧
    value (evalTermF xs t) =
      MvPolynomial.aeval (fun i => value (xs.getD i zero)) (SystemOps.P [t]) := by
  rcases t with ⟨c, vs⟩
  induction vs with
  | nil =>
    refine ⟨sysQToFrac_den c, ?_⟩
    simp only [evalTermF, List.foldr_nil, value_sysQToFrac, SystemOps.constP, MvPolynomial.aeval_C]
    rfl
  | cons i vs ih =>
    have hxi : (xs.getD i zero).2 ≠ 0 := getD_den_ne_zero hxs i
    refine ⟨Nat.mul_ne_zero hxi ih.1, ?_⟩
    change value (mul (xs.getD i zero) (evalTermF xs (c, vs))) = _
    rw [value_mul _ _ hxi ih.1, ih.2, SystemOps.split, map_mul, MvPolynomial.aeval_X]

lemma evalSysF_spec {xs : List Fraction} (hxs : AllDenNZ xs) (p : Poly) :
    (evalSysF xs p).2 ≠ 0 ∧
    value (evalSysF xs p) =
      MvPolynomial.aeval (fun i => value (xs.getD i zero)) (SystemOps.P p) := by
  induction p with
  | nil =>
    refine ⟨by simp [evalSysF, zero], ?_⟩
    simp [evalSysF, SystemOps.nil]
  | cons t r ih =>
    have ht := evalTermF_spec hxs t
    refine ⟨Nat.mul_ne_zero ht.1 ih.1, ?_⟩
    change value (add (evalTermF xs t) (evalSysF xs r)) = _
    rw [value_add _ _ ht.1 ih.1, ht.2, ih.2, SystemOps.cons t r, map_add]

def constFrac (f : Fraction) : Poly := [(qToSysQ f, [])]
def constInt (z : ℤ) : Poly := [((z, 0), [])]
def varP (i : ℕ) : Poly := [((1, 0), [i])]
def negP (p : Poly) : Poly := SystemOps.mul [((-1, 0), [])] p
def addP (p r : Poly) : Poly := p ++ r
def subP (p r : Poly) : Poly := p ++ negP r
def mulP (p r : Poly) : Poly := SystemOps.mul p r
def powP (p : Poly) (n : ℕ) : Poly := (mulP p)^[n] SystemOps.one

lemma prim_constFrac : Primrec constFrac :=
  Primrec.list_cons.comp (prim_qToSysQ.pair (Primrec.const [])) (Primrec.const [])

lemma prim_constInt : Primrec constInt :=
  Primrec.list_cons.comp ((Primrec.id.pair (Primrec.const 0)).pair (Primrec.const []))
    (Primrec.const [])

lemma prim_varP : Primrec varP :=
  Primrec.list_cons.comp
    ((Primrec.const ((1 : ℤ), (0 : ℕ))).pair (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
    (Primrec.const [])

lemma prim_negP : Primrec negP :=
  SystemOps.mulP.comp (Primrec.const [((-1, 0), [])]) Primrec.id

lemma prim_addP : Primrec₂ addP := Primrec.list_append
lemma prim_subP : Primrec₂ subP :=
  Primrec.list_append.comp₂ Primrec₂.left (prim_negP.comp₂ Primrec₂.right)
lemma prim_mulP : Primrec₂ mulP := SystemOps.mulP

lemma prim_powP : Primrec₂ powP :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const SystemOps.one)
    (prim_mulP.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma P_constFrac {f : Fraction} (hf : f.2 ≠ 0) :
    SystemOps.P (constFrac f) = MvPolynomial.C (value f) := by
  rw [constFrac, SystemOps.constP, val_qToSysQ hf]

lemma P_constInt (z : ℤ) : SystemOps.P (constInt z) = MvPolynomial.C (z : ℚ) := by
  rw [constInt, SystemOps.constP]
  simp [SystemOps.val]

lemma P_varP (i : ℕ) : SystemOps.P (varP i) = MvPolynomial.X i := by
  rw [varP, SystemOps.split, SystemOps.constP]
  simp [SystemOps.val]

lemma P_negP (p : Poly) : SystemOps.P (negP p) = -SystemOps.P p := by
  rw [negP, SystemOps.valmul, SystemOps.constP]
  simp [SystemOps.val]

lemma P_addP (p r : Poly) : SystemOps.P (addP p r) = SystemOps.P p + SystemOps.P r :=
  SystemOps.app p r

lemma P_subP (p r : Poly) : SystemOps.P (subP p r) = SystemOps.P p - SystemOps.P r := by
  rw [subP, SystemOps.app, P_negP, sub_eq_add_neg]

lemma P_mulP (p r : Poly) : SystemOps.P (mulP p r) = SystemOps.P p * SystemOps.P r :=
  SystemOps.valmul p r

lemma P_powP (p : Poly) (n : ℕ) : SystemOps.P (powP p n) = (SystemOps.P p) ^ n := by
  induction n with
  | zero => exact SystemOps.oneP
  | succ k ih =>
    unfold powP at ih ⊢
    rw [Function.iterate_succ_apply', P_mulP, ih, pow_succ']

def restrictN (n : ℕ) (p : Poly) : Poly :=
  SystemOps.subAll ((List.range n).map varP) p

def shiftN (k n : ℕ) (p : Poly) : Poly :=
  SystemOps.subAll ((List.range n).map (fun i => varP (k + i))) p

def scaleVars (tVar n : ℕ) (p : Poly) : Poly :=
  SystemOps.subAll ((List.range n).map (fun i => mulP (varP tVar) (varP i))) p

lemma prim_restrictN : Primrec₂ restrictN :=
  SystemOps.subAllP.comp₂
    ((Primrec.list_map (Primrec.list_range.comp Primrec.id) (prim_varP.comp Primrec.snd).to₂).comp₂
      Primrec₂.left)
    Primrec₂.right

lemma prim_shiftN : Primrec (fun s : (ℕ × ℕ) × Poly => shiftN s.1.1 s.1.2 s.2) :=
  SystemOps.subAllP.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
      (prim_varP.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd)).to₂)
    Primrec.snd

lemma prim_scaleVars : Primrec (fun s : (ℕ × ℕ) × Poly => scaleVars s.1.1 s.1.2 s.2) :=
  SystemOps.subAllP.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
      (prim_mulP.comp (prim_varP.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (prim_varP.comp Primrec.snd)).to₂)
    Primrec.snd

lemma aeval_restrictN {F : Type*} [CommSemiring F] [Algebra ℚ F]
    (x : ℕ → F) (n : ℕ) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (restrictN n p)) =
      MvPolynomial.aeval (fun i => if i < n then x i else 0) (SystemOps.P p) := by
  unfold restrictN
  rw [SystemOps.substEq, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i < n
  · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      P_varP, MvPolynomial.aeval_X]
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega), SystemOps.nil, map_zero]

lemma aeval_shiftN {F : Type*} [CommSemiring F] [Algebra ℚ F]
    (x : ℕ → F) (k n : ℕ) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (shiftN k n p)) =
      MvPolynomial.aeval (fun i => if i < n then x (k + i) else 0) (SystemOps.P p) := by
  unfold shiftN
  rw [SystemOps.substEq, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i < n
  · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      P_varP, MvPolynomial.aeval_X]
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega), SystemOps.nil, map_zero]

lemma aeval_scaleVars {F : Type*} [CommSemiring F] [Algebra ℚ F]
    (x : ℕ → F) (tVar n : ℕ) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (scaleVars tVar n p)) =
      MvPolynomial.aeval (fun i => if i < n then x tVar * x i else 0) (SystemOps.P p) := by
  unfold scaleVars
  rw [SystemOps.substEq, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i < n
  · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      P_mulP, P_varP, P_varP, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega), SystemOps.nil, map_zero]

def nonzeroEq (startVar : ℕ) (ps : List Poly) : Poly :=
  let sumP := (List.range ps.length).foldr
    (fun i acc => addP (mulP (varP (startVar + i)) (ps.getD i [])) acc) []
  subP sumP SystemOps.one

lemma prim_nonzeroEq : Primrec₂ nonzeroEq := by
  have hsum : Primrec₂ (fun (startVar : ℕ) (ps : List Poly) =>
      (List.range ps.length).foldr
        (fun i acc => addP (mulP (varP (startVar + i)) (ps.getD i [])) acc) []) :=
    (Primrec.list_foldr (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.const ([] : Poly))
      (prim_addP.comp
        (prim_mulP.comp
          (prim_varP.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)))
          ((Primrec.list_getD ([] : Poly)).comp (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact prim_subP.comp₂ hsum (Primrec.const SystemOps.one).to₂

lemma aeval_nonzeroEq {F : Type*} [CommRing F] [Algebra ℚ F]
    (x : ℕ → F) (startVar : ℕ) (ps : List Poly) :
    MvPolynomial.aeval x (SystemOps.P (nonzeroEq startVar ps)) =
      (∑ i : Fin ps.length, x (startVar + i.1) * MvPolynomial.aeval x (SystemOps.P ps[i.1])) - 1 := by
  unfold nonzeroEq
  rw [P_subP, SystemOps.oneP, map_sub, map_one]
  congr 1
  have hgen : ∀ (k : ℕ) (hk : k ≤ ps.length),
      MvPolynomial.aeval x (SystemOps.P
        ((List.range k).foldr
          (fun i acc => addP (mulP (varP (startVar + i)) (ps.getD i [])) acc) [])) =
      ∑ i ∈ Finset.range k,
        x (startVar + i) * MvPolynomial.aeval x (SystemOps.P (ps.getD i [])) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [SystemOps.nil]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, Finset.sum_range_succ]
      have hshift : ∀ (L : List ℕ) (b : Poly),
          SystemOps.P (L.foldr
            (fun i acc => addP (mulP (varP (startVar + i)) (ps.getD i [])) acc) b) =
          SystemOps.P (L.foldr
            (fun i acc => addP (mulP (varP (startVar + i)) (ps.getD i [])) acc) []) +
          SystemOps.P b := by
        intro L b
        induction L with
        | nil => simp [SystemOps.nil]
        | cons a r ihr =>
          simp only [List.foldr_cons, P_addP]
          rw [ihr, add_assoc]
      rw [hshift, map_add, ih (Nat.le_of_succ_le hk), P_addP, P_mulP, P_varP,
        SystemOps.nil, add_zero, map_mul, MvPolynomial.aeval_X]
  rw [hgen ps.length le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]

lemma nonzeroEq_imp_exists_ne_zero {F : Type*} [CommRing F] [Nontrivial F] [Algebra ℚ F]
    {x : ℕ → F} {startVar : ℕ} {ps : List Poly}
    (h : MvPolynomial.aeval x (SystemOps.P (nonzeroEq startVar ps)) = 0) :
    ∃ (i : Fin ps.length), MvPolynomial.aeval x (SystemOps.P ps[i.1]) ≠ 0 := by
  rw [aeval_nonzeroEq, sub_eq_zero] at h
  by_contra hall
  push Not at hall
  have hz : (∑ i : Fin ps.length, x (startVar + i.1) * MvPolynomial.aeval x (SystemOps.P ps[i.1])) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
  rw [hz] at h
  exact zero_ne_one h

def repNat (n a : ℕ) : List ℕ :=
  (List.cons a)^[n] []

lemma prim_repNat : Primrec₂ repNat :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List ℕ))
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma repNat_eq_replicate (n a : ℕ) : repNat n a = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold repNat at ih ⊢
    rw [Function.iterate_succ_apply', ih, List.replicate_succ]

def tToSys (l : T) : Poly :=
  l.map (fun t => ((t.1, 0), repNat t.2.1 0 ++ repNat t.2.2 1))

lemma prim_tToSys : Primrec tToSys :=
  Primrec.list_map Primrec.id
    ((((Primrec.fst.comp Primrec.snd).pair (Primrec.const 0)).pair
      (Primrec.list_append.comp
        (prim_repNat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
        (prim_repNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))))).to₂

lemma key_repNat (n a : ℕ) : SystemOps.key (repNat n a) = Finsupp.single a n := by
  induction n with
  | zero => simp [repNat, SystemOps.key]
  | succ k ih =>
    unfold repNat at ih ⊢
    rw [Function.iterate_succ_apply', SystemOps.key_cons, ih, ← Finsupp.single_add, add_comm]

lemma P_tToSys (l : T) :
    SystemOps.P (tToSys l) =
      MvPolynomial.rename (fun i : Fin 2 => (i : ℕ)) (q l) := by
  induction l with
  | nil => simp [tToSys, SystemOps.nil, q, poly]
  | cons t r ih =>
    rw [tToSys, List.map_cons, SystemOps.cons _ _]
    change SystemOps.P [((t.1, 0), repNat t.2.1 0 ++ repNat t.2.2 1)] + SystemOps.P (tToSys r) = _
    rw [ih]
    have hq : q (t :: r) =
        MvPolynomial.C (t.1 : ℚ) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + q r := by
      simp [q, poly]
    rw [hq, map_add]
    congr 1
    rw [SystemOps.singleton]
    have hkey : SystemOps.key (repNat t.2.1 0 ++ repNat t.2.2 1) =
        Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2 := by
      change Multiset.toFinsupp ((repNat t.2.1 0 : Multiset ℕ) + (repNat t.2.2 1 : Multiset ℕ)) = _
      rw [Multiset.toFinsupp_add]
      exact congrArg₂ (· + ·) (key_repNat t.2.1 0) (key_repNat t.2.2 1)
    rw [hkey, show SystemOps.val (t.1, 0) = (t.1 : ℚ) by simp [SystemOps.val]]
    simp only [map_mul, map_pow, rename_C, rename_X, Fin.val_zero, Fin.val_one]
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]

lemma aeval_tToSys {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (l : T) :
    MvPolynomial.aeval x (SystemOps.P (tToSys l)) =
      MvPolynomial.aeval ![x 0, x 1] (poly l) := by
  rw [P_tToSys, MvPolynomial.aeval_rename]
  have h1 : (x ∘ fun i : Fin 2 => (i : ℕ)) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, q, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
    MvPolynomial.aeval_eq_eval₂Hom]
  rw [show (algebraMap ℚ F).comp (Int.castRingHom ℚ) = algebraMap ℤ F from Subsingleton.elim _ _]

def denseToSys (j : ℕ) (h : DenseIntPoly) : Poly :=
  h.foldr (fun c acc => addP (constInt c) (mulP (varP j) acc)) []

def denseToFracList (h : DenseIntPoly) : List Fraction :=
  h.map (fun z => ((z.toNat, (-z).toNat), 1))

def denseNonZero (h : DenseIntPoly) : Bool :=
  h.any (fun z => !decide (z = 0))

lemma prim_denseToSys : Primrec₂ denseToSys :=
  (Primrec.list_foldr Primrec.snd (Primrec.const ([] : Poly))
    (prim_addP.comp (prim_constInt.comp (Primrec.fst.comp Primrec.snd))
      (prim_mulP.comp (prim_varP.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂).to₂

lemma prim_denseToFracList : Primrec denseToFracList :=
  Primrec.list_map Primrec.id
    (((SparseArithmetic.toNatP.comp Primrec.snd).pair
      (SparseArithmetic.negP.comp Primrec.snd)).pair (Primrec.const 1)).to₂

lemma prim_denseNonZero : Primrec denseNonZero := by
  have h1 : Primrec (fun h : DenseIntPoly =>
      h.foldr (fun b s => !decide (b = 0) || s) false) :=
    Primrec.list_foldr Primrec.id (Primrec.const false)
      (prim_bool_or.comp
        (prim_bool_not.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ))))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h1.of_eq fun h => ?_
  induction h with
  | nil => rfl
  | cons a r ih =>
    simp only [List.foldr_cons, denseNonZero, List.any_cons] at ih ⊢
    rw [ih]

lemma allDenNZ_denseToFracList (h : DenseIntPoly) : AllDenNZ (denseToFracList h) := by
  intro f hf
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hf
  simp

lemma denseNonZero_iff (h : DenseIntPoly) :
    denseNonZero h = true ↔ toPolyF (denseToFracList h) ≠ 0 := by
  unfold denseNonZero
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hnz⟩
    have hz0 : z ≠ 0 := by simpa using hnz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    intro h0
    have hc := congrArg (fun p : ℚ[X] => p.coeff i) h0
    rw [coeff_toPolyF, Polynomial.coeff_zero] at hc
    have hlen : i < (denseToFracList h).length := by simp [denseToFracList, hi]
    rw [List.getD_eq_getElem _ _ hlen] at hc
    simp only [denseToFracList, List.getElem_map, value, signedValue, Nat.cast_one, div_one] at hc
    have hsub : ((h[i].toNat : ℤ) - ((-h[i]).toNat : ℤ)) = h[i] := by omega
    have hsubQ : ((h[i].toNat : ℚ) - ((-h[i]).toNat : ℚ)) = (h[i] : ℚ) := by exact_mod_cast hsub
    rw [hsubQ] at hc
    exact hz0 (by exact_mod_cast hc)
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext i
    rw [coeff_toPolyF, Polynomial.coeff_zero]
    by_cases hi : i < h.length
    · have hz : h[i] = 0 := by
        have := hall h[i] (List.getElem_mem hi)
        simpa using this
      have hlen : i < (denseToFracList h).length := by simp [denseToFracList, hi]
      rw [List.getD_eq_getElem _ _ hlen]
      simp [denseToFracList, hz, value, signedValue]
    · have hge : (denseToFracList h).length ≤ i := by simp [denseToFracList]; omega
      rw [List.getD_eq_default _ _ hge]
      simp

lemma aeval_denseToSys {F : Type*} [CommRing F] [Algebra ℚ F]
    (x : ℕ → F) (j : ℕ) (h : DenseIntPoly) :
    MvPolynomial.aeval x (SystemOps.P (denseToSys j h)) =
      Polynomial.aeval (x j) (toPolyF (denseToFracList h)) := by
  induction h with
  | nil => simp [denseToSys, denseToFracList, SystemOps.nil, toPolyF]
  | cons c r ih =>
    simp only [denseToSys, denseToFracList, List.foldr_cons, List.map_cons, toPolyF] at ih ⊢
    rw [P_addP, P_constInt, P_mulP, P_varP, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, ih, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hval : value (((c.toNat, (-c).toNat), 1) : Fraction) = (c : ℚ) := by
      unfold value signedValue
      have hsub : ((c.toNat : ℤ) - ((-c).toNat : ℤ)) = c := by omega
      have hsubQ : ((c.toNat : ℚ) - ((-c).toNat : ℚ)) = (c : ℚ) := by exact_mod_cast hsub
      rw [hsubQ]
      simp
    rw [hval]

def listProd (ls : List (List ℕ)) : List (List ℕ) :=
  ls.foldr (fun xs acc => xs.flatMap (fun x => acc.map (fun r => x :: r))) [[]]

lemma prim_listProd : Primrec listProd :=
  Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List (List ℕ)))
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂

lemma mem_listProd_iff (ls : List (List ℕ)) (v : List ℕ) :
    v ∈ listProd ls ↔
      ∃ hlen : v.length = ls.length,
        ∀ (i : ℕ) (hi : i < ls.length), v[i]'(hlen ▸ hi) ∈ ls[i] := by
  induction ls generalizing v with
  | nil =>
    simp only [listProd, List.foldr_nil, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨rfl, fun i hi => by omega⟩
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | cons xs xss ih =>
    simp only [listProd, List.foldr_cons, List.mem_flatMap, List.mem_map, List.length_cons]
    constructor
    · rintro ⟨x, hx, rest, hrest, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih rest).mp hrest
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact hx
      | succ k => exact hmem k (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hmem⟩
      cases v with
      | nil => simp at hlen
      | cons x rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨x, hmem 0 (Nat.zero_lt_succ _), rest, (ih rest).mpr ⟨hlen, fun k hk => ?_⟩, rfl⟩
        exact hmem (k + 1) (Nat.succ_lt_succ hk)

def shortEF (F : Type*) [CommRing F] [Algebra ℚ F] (A B : ℚ) : WeierstrassCurve F :=
  ⟨0, 0, 0, algebraMap ℚ F A, algebraMap ℚ F B⟩

lemma isElliptic_shortEF {F : Type*} [Field F] [Algebra ℚ F] (A B : ℚ)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (shortEF F A B).IsElliptic := by
  have hΔ : (shortEF F A B).Δ = algebraMap ℚ F (-16 * (4 * A ^ 3 + 27 * B ^ 2)) := by
    simp only [shortEF, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_add, map_pow, map_neg, map_ofNat]
    ring
  refine ⟨IsUnit.mk0 _ ?_⟩
  rw [hΔ]
  exact (map_ne_zero (algebraMap ℚ F)).mpr (mul_ne_zero (by norm_num) hdisc)

lemma shortEF_nonsingular_iff {F : Type*} [Field F] [Algebra ℚ F] (A B : ℚ)
    [(shortEF F A B).IsElliptic] (x y : F) :
    (shortEF F A B).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + algebraMap ℚ F A * x + algebraMap ℚ F B := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp [shortEF]

def OnE {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ) (P : Fin 3 → F) : Prop :=
  (P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0) ∧
  P 1 ^ 2 * P 2 = P 0 ^ 3 + algebraMap ℚ F A * P 0 * P 2 ^ 2 + algebraMap ℚ F B * P 2 ^ 3

def SameProj3 {F : Type*} [CommRing F] (P Q : Fin 3 → F) : Prop :=
  P 0 * Q 1 = P 1 * Q 0 ∧ P 0 * Q 2 = P 2 * Q 0 ∧ P 1 * Q 2 = P 2 * Q 1

lemma sameProj3_smul_left {F : Type*} [CommRing F] (c : F) (P Q : Fin 3 → F)
    (h : SameProj3 P Q) : SameProj3 (c • P) Q := by
  rcases h with ⟨h01, h02, h12⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination c * h01
  · linear_combination c * h02
  · linear_combination c * h12

lemma sameProj3_refl {F : Type*} [CommRing F] (P : Fin 3 → F) : SameProj3 P P :=
  ⟨mul_comm _ _, mul_comm _ _, mul_comm _ _⟩

lemma exists_smul_of_sameProj3 {F : Type*} [Field F] {P Q : Fin 3 → F}
    (hP : P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0) (hQ : Q 0 ≠ 0 ∨ Q 1 ≠ 0 ∨ Q 2 ≠ 0)
    (h : SameProj3 P Q) : ∃ c : F, c ≠ 0 ∧ Q = c • P := by
  rcases h with ⟨h01, h02, h12⟩
  rcases hP with h0 | h1 | h2
  · have hq0 : Q 0 ≠ 0 := by
      intro hz
      rcases hQ with hq | hq | hq
      · exact hq hz
      · rw [hz, mul_zero] at h01
        exact mul_ne_zero h0 hq h01
      · rw [hz, mul_zero] at h02
        exact mul_ne_zero h0 hq h02
    refine ⟨Q 0 / P 0, div_ne_zero hq0 h0, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul] <;> field_simp
    · linear_combination h01
    · linear_combination h02
  · have hq1 : Q 1 ≠ 0 := by
      intro hz
      rcases hQ with hq | hq | hq
      · rw [hz, mul_zero] at h01
        exact mul_ne_zero h1 hq h01.symm
      · exact hq hz
      · rw [hz, mul_zero] at h12
        exact mul_ne_zero h1 hq h12
    refine ⟨Q 1 / P 1, div_ne_zero hq1 h1, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul] <;> field_simp
    · linear_combination -h01
    · linear_combination h12
  · have hq2 : Q 2 ≠ 0 := by
      intro hz
      rcases hQ with hq | hq | hq
      · rw [hz, mul_zero] at h02
        exact mul_ne_zero h2 hq h02.symm
      · rw [hz, mul_zero] at h12
        exact mul_ne_zero h2 hq h12.symm
      · exact hq hz
    refine ⟨Q 2 / P 2, div_ne_zero hq2 h2, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul] <;> field_simp
    · linear_combination -h02
    · linear_combination -h12

def toProjE {F : Type*} [Field F] [Algebra ℚ F] {A B : ℚ} :
    (shortEF F A B).toAffine.Point → Fin 3 → F
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

lemma onE_toProjE {F : Type*} [Field F] [Algebra ℚ F] {A B : ℚ} [(shortEF F A B).IsElliptic]
    (p : (shortEF F A B).toAffine.Point) : OnE A B (toProjE p) := by
  cases p with
  | zero =>
    refine ⟨Or.inr (Or.inl one_ne_zero), ?_⟩
    simp [toProjE]
  | some x y hns =>
    have heq := (shortEF_nonsingular_iff A B x y).mp hns
    refine ⟨Or.inr (Or.inr one_ne_zero), ?_⟩
    simp only [toProjE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    exact heq

noncomputable def ofProjE {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic]
    (P : Fin 3 → F) (hP : OnE A B P) : (shortEF F A B).toAffine.Point :=
  if hZ : P 2 = 0 then 0
  else
    .some (P 0 / P 2) (P 1 / P 2) ((shortEF_nonsingular_iff A B _ _).mpr (by
      have heq := hP.2
      field_simp
      linear_combination heq))

lemma ofProjE_toProjE {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic]
    (p : (shortEF F A B).toAffine.Point) :
    ofProjE (toProjE p) (onE_toProjE p) = p := by
  cases p with
  | zero =>
    simp [ofProjE, toProjE, Point.zero_def]
  | some x y hns =>
    simp [ofProjE, toProjE]

lemma ofProjE_congr {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic]
    {P Q : Fin 3 → F} (hPQ : P = Q) (hP : OnE A B P) (hQ : OnE A B Q) :
    ofProjE P hP = ofProjE Q hQ := by
  subst hPQ
  rfl

lemma ofProjE_smul {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic]
    {P : Fin 3 → F} {c : F} (hc : c ≠ 0) (hP : OnE A B P) (hcP : OnE A B (c • P)) :
    ofProjE (c • P) hcP = ofProjE P hP := by
  unfold ofProjE
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with hZ
  · rfl
  · congr 1 <;> exact mul_div_mul_left _ _ hc

lemma exists_scale_toProjE {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic]
    (P : Fin 3 → F) (hP : OnE A B P) :
    ∃ c : F, c ≠ 0 ∧ P = c • toProjE (ofProjE P hP) := by
  unfold ofProjE
  by_cases hZ : P 2 = 0
  · simp only [dite_eq_left hZ]
    have hX : P 0 = 0 := by
      have heq := hP.2
      rw [hZ] at heq
      have h0 : P 0 ^ 3 = 0 := by linear_combination -heq
      exact eq_zero_of_pow_eq_zero h0
    have hY : P 1 ≠ 0 := by
      rcases hP.1 with h | h | h
      · exact absurd hX h
      · exact h
      · exact absurd hZ h
    refine ⟨P 1, hY, ?_⟩
    ext i
    fin_cases i <;> simp [toProjE, hX, hZ]
  · simp only [dite_eq_right hZ]
    refine ⟨P 2, hZ, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toProjE,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
    · exact (mul_div_cancel₀ (P 0) hZ).symm
    · exact (mul_div_cancel₀ (P 1) hZ).symm
    · ring

def AddLaw1 {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ) (P Q : Fin 3 → F) : Fin 3 → F :=
  let a := algebraMap ℚ F A
  let b := algebraMap ℚ F B
  let X1 := P 0
  let Y1 := P 1
  let Z1 := P 2
  let X2 := Q 0
  let Y2 := Q 1
  let Z2 := Q 2
  let t1 := X1 * Y2 + X2 * Y1
  let t2 := Y1 * Z2 + Y2 * Z1
  let t3 := X1 * Z2 + X2 * Z1
  let u1 := Y1 * Y2
  let u2 := X1 * X2
  let u3 := Z1 * Z2
  let v1 := u1 - a * t3 - 3 * b * u3
  let v2 := u1 + a * t3 + 3 * b * u3
  let v3 := a * u2 + 3 * b * t3 - a ^ 2 * u3
  let v4 := 3 * u2 + a * u3
  ![t1 * v1 - t2 * v3, v4 * v3 + v2 * v1, t2 * v2 + t1 * v4]

def AddLaw2 {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ) (P Q : Fin 3 → F) : Fin 3 → F :=
  let a := algebraMap ℚ F A
  let b := algebraMap ℚ F B
  let X1 := P 0
  let Y1 := P 1
  let Z1 := P 2
  let X2 := Q 0
  let Y2 := Q 1
  let Z2 := Q 2
  let u1 := Y1 * Y2
  let u2 := X1 * X2
  let u3 := Z1 * Z2
  let dX := X1 * Z2 - X2 * Z1
  let dY := Y1 * Z2 - Y2 * Z1
  let dXY := X1 * Y2 - X2 * Y1
  ![a * (X1 ^ 2 * Z2 ^ 2 - X2 ^ 2 * Z1 ^ 2) + 3 * b * u3 * dX - 2 * u1 * dX -
      (X1 * Y2 ^ 2 * Z1 - X2 * Y1 ^ 2 * Z2),
    -a * (X1 * Y1 * Z2 ^ 2 - X2 * Y2 * Z1 ^ 2) + 2 * a * u3 * dXY - 3 * b * u3 * dY +
      3 * u2 * dXY + u1 * dY,
    -a * u3 * dX - 3 * u2 * dX + (Y1 ^ 2 * Z2 ^ 2 - Y2 ^ 2 * Z1 ^ 2)]

lemma addLaw1_smul {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ)
    (c₁ c₂ : F) (P Q : Fin 3 → F) :
    AddLaw1 A B (c₁ • P) (c₂ • Q) = (c₁ ^ 2 * c₂ ^ 2) • AddLaw1 A B P Q := by
  ext i
  fin_cases i <;>
    simp only [AddLaw1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    ring

lemma addLaw2_smul {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ)
    (c₁ c₂ : F) (P Q : Fin 3 → F) :
    AddLaw2 A B (c₁ • P) (c₂ • Q) = (c₁ ^ 2 * c₂ ^ 2) • AddLaw2 A B P Q := by
  ext i
  fin_cases i <;>
    simp only [AddLaw2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    ring

private lemma addLaw_toProjE {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) [(shortEF F A B).IsElliptic]
    (p₁ p₂ : (shortEF F A B).toAffine.Point) :
    ∃ l₁ l₂ : F, (l₁ ≠ 0 ∨ l₂ ≠ 0) ∧
      AddLaw1 A B (toProjE p₁) (toProjE p₂) = l₁ • toProjE (p₁ + p₂) ∧
      AddLaw2 A B (toProjE p₁) (toProjE p₂) = l₂ • toProjE (p₁ + p₂) := by
  set a := algebraMap ℚ F A
  set b := algebraMap ℚ F B
  have hdiscF : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hmap : 4 * a ^ 3 + 27 * b ^ 2 = algebraMap ℚ F (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [a, b, map_add, map_mul, map_pow, map_ofNat]
    rw [hmap]
    exact (map_ne_zero (algebraMap ℚ F)).mpr hdisc
  cases p₁ with
  | zero =>
    cases p₂ with
    | zero =>
      refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [AddLaw1, toProjE, ← Point.zero_def]
      · ext i
        fin_cases i <;> simp [AddLaw2, toProjE, ← Point.zero_def]
    | some x y hns =>
      refine ⟨y, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [AddLaw1, toProjE, ← Point.zero_def, mul_comm]
      · ext i
        fin_cases i <;> simp [AddLaw2, toProjE, ← Point.zero_def]
  | some x₁ y₁ h₁ =>
    cases p₂ with
    | zero =>
      refine ⟨y₁, -1, Or.inr (neg_ne_zero.mpr one_ne_zero), ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [AddLaw1, toProjE, ← Point.zero_def, mul_comm]
      · ext i
        fin_cases i <;> simp [AddLaw2, toProjE, ← Point.zero_def]
    | some x₂ y₂ h₂ =>
      have he1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := (shortEF_nonsingular_iff A B x₁ y₁).mp h₁
      have he2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := (shortEF_nonsingular_iff A B x₂ y₂).mp h₂
      have hneg : (shortEF F A B).toAffine.negY x₂ y₂ = -y₂ := by simp [shortEF]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (shortEF F A B).toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, hy⟩
        rw [hneg] at hy
        rw [Point.add_of_Y_eq rfl (by rw [hneg]; exact hy)]
        set pY : F := -a ^ 3 - 5 * a ^ 2 * x₁ ^ 2 - 4 * a * b * x₁ + 5 * a * x₁ ^ 4 -
          8 * b ^ 2 + 20 * b * x₁ ^ 3 + x₁ ^ 6
        refine ⟨pY, -8 * y₁ ^ 3, ?_, ?_, ?_⟩
        · by_cases hy0 : y₁ = 0
          · left
            have hc : x₁ ^ 3 + a * x₁ + b = 0 := by rw [← he1, hy0]; ring
            intro hpY0
            have hbez : (-16 * a ^ 3 - 18 * a ^ 2 * x₁ ^ 2 + 27 * a * b * x₁ - 27 * b ^ 2) * pY +
                ((-162 * a ^ 4 * x₁ - 243 * a ^ 3 * b) -
                  (-16 * a ^ 3 - 18 * a ^ 2 * x₁ ^ 2 + 27 * a * b * x₁ - 27 * b ^ 2) *
                    (4 * a * x₁ + 19 * b + x₁ ^ 3)) * (x₁ ^ 3 + a * x₁ + b) =
                (4 * a ^ 3 + 27 * b ^ 2) ^ 2 := by
              dsimp only [pY]
              ring
            rw [hpY0, hc, mul_zero, mul_zero, add_zero] at hbez
            exact pow_ne_zero 2 hdiscF hbez.symm
          · right
            have h8 : (-8 : F) ≠ 0 := by
              have : (-8 : F) = algebraMap ℚ F (-8) := by simp
              rw [this]
              exact (map_ne_zero (algebraMap ℚ F)).mpr (by norm_num)
            exact mul_ne_zero h8 (pow_ne_zero 3 hy0)
        · ext i
          fin_cases i <;>
            simp only [AddLaw1, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, Pi.smul_apply, smul_eq_mul, hy]
          · ring
          · dsimp only [pY, a, b]
            have hy2 : y₂ ^ 2 = x₁ ^ 3 + a * x₁ + b := he2
            linear_combination (a * x₁ + b + x₁ ^ 3 + y₂ ^ 2) * hy2
          · ring
        · ext i
          fin_cases i <;>
            simp only [AddLaw2, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, Pi.smul_apply, smul_eq_mul, hy]
          · ring
          · have hy2 : y₂ ^ 2 = x₁ ^ 3 + a * x₁ + b := he2
            linear_combination -6 * y₂ * hy2
          · ring
      · rw [Point.add_some hxy]
        set ℓ := (shortEF F A B).toAffine.slope x₁ x₂ y₁ y₂
        have hx₃_eq : (shortEF F A B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
          simp only [WeierstrassCurve.Affine.addX, shortEF, zero_mul, add_zero, sub_zero]
        have hy₃_eq : (shortEF F A B).toAffine.addY x₁ x₂ y₁ ℓ =
            -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, hx₃_eq]
          simp [shortEF]
        by_cases hx12 : x₁ = x₂
        · subst hx12
          have hyne : y₁ ≠ -y₂ := fun hy => hxy ⟨rfl, by rw [hneg]; exact hy⟩
          have hy12 : y₁ = y₂ := by
            have hsq : y₁ ^ 2 = y₂ ^ 2 := he1.trans he2.symm
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · exact h
            · exact absurd h hyne
          subst hy12
          have hy0 : y₁ ≠ 0 := fun hz => hyne (by rw [hz, neg_zero])
          have h2 : (2 : F) ≠ 0 := by
            have : (2 : F) = algebraMap ℚ F 2 := by simp
            rw [this]
            exact (map_ne_zero (algebraMap ℚ F)).mpr (by norm_num)
          have h2y : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy0
          have hℓ : ℓ = (3 * x₁ ^ 2 + a) / (2 * y₁) := by
            dsimp only [ℓ]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [hneg]; exact hyne)]
            simp only [shortEF, WeierstrassCurve.Affine.negY, zero_mul, mul_zero, add_zero,
              sub_zero]
            ring
          have h8 : (8 : F) ≠ 0 := by
            have : (8 : F) = algebraMap ℚ F 8 := by simp
            rw [this]
            exact (map_ne_zero (algebraMap ℚ F)).mpr (by norm_num)
          refine ⟨8 * y₁ ^ 3, 0, Or.inl (mul_ne_zero h8 (pow_ne_zero 3 hy0)), ?_, ?_⟩
          · ext i
            fin_cases i <;>
              simp only [AddLaw1, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
                Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one]
            · change _ = 8 * y₁ ^ 3 * (shortEF F A B).toAffine.addX x₁ x₁ ℓ
              rw [hx₃_eq, hℓ]
              have hgoal : 8 * y₁ ^ 3 * (((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁) =
                  2 * y₁ * ((3 * x₁ ^ 2 + a) ^ 2 - 8 * x₁ * y₁ ^ 2) := by
                field_simp
                ring
              rw [hgoal]
              linear_combination 18 * x₁ * y₁ * he1
            · change _ = 8 * y₁ ^ 3 * (shortEF F A B).toAffine.addY x₁ x₁ y₁ ℓ
              rw [hy₃_eq, hℓ]
              have hgoal : 8 * y₁ ^ 3 * (-((3 * x₁ ^ 2 + a) / (2 * y₁) *
                  (((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁ - x₁) + y₁)) =
                  -(3 * x₁ ^ 2 + a) * ((3 * x₁ ^ 2 + a) ^ 2 - 12 * x₁ * y₁ ^ 2) - 8 * y₁ ^ 4 := by
                field_simp
                ring
              rw [hgoal]
              linear_combination (-3 * a * x₁ + 9 * b - 27 * x₁ ^ 3 + 9 * y₁ ^ 2) * he1
            · linear_combination -6 * y₁ * he1
          · ext i
            fin_cases i <;>
              simp only [AddLaw2, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
                Matrix.head_cons, Pi.smul_apply, smul_eq_mul, zero_mul] <;>
              ring
        · have hxne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
          have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := by
            dsimp only [ℓ]
            exact WeierstrassCurve.Affine.slope_of_X_ne hx12
          set z1 := AddLaw1 A B (toProjE (.some x₁ y₁ h₁)) (toProjE (.some x₂ y₂ h₂)) 2
          refine ⟨z1, (x₁ - x₂) ^ 3, Or.inr (pow_ne_zero 3 hxne), ?_, ?_⟩
          · ext i
            fin_cases i <;>
              simp only [AddLaw1, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
                Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one, z1]
            · change _ = _ * (shortEF F A B).toAffine.addX x₁ x₂ ℓ
              rw [hx₃_eq, hℓ]
              field_simp
              linear_combination
                (-a * x₁ * y₂ + 3 * a * x₂ * y₂ + 2 * b * y₂ - 3 * x₁ ^ 2 * x₂ * y₂ +
                  3 * x₁ * x₂ ^ 2 * y₂ + 2 * x₂ ^ 3 * y₂ - y₁ ^ 2 * y₂ +
                  y₁ * (-a * x₁ - 2 * a * x₂ - 3 * b - 3 * x₁ * x₂ ^ 2 + y₂ ^ 2) + y₂ ^ 3) * he1 +
                (4 * a * x₁ * y₁ - a * x₂ * y₁ + 3 * b * y₁ + 3 * x₁ ^ 3 * y₁ +
                  3 * x₁ ^ 2 * x₂ * y₁ - 3 * x₁ * x₂ ^ 2 * y₁ - y₁ * y₂ ^ 2 +
                  y₂ * (-a * x₁ - a * x₂ - 2 * b + x₁ ^ 3 - 3 * x₁ ^ 2 * x₂)) * he2
            · change _ = _ * (shortEF F A B).toAffine.addY x₁ x₂ y₁ ℓ
              rw [hy₃_eq, hℓ]
              field_simp
              linear_combination
                (a ^ 2 * x₁ ^ 2 + 2 * a ^ 2 * x₁ * x₂ + 4 * a * b * x₁ + 2 * a * b * x₂ +
                  6 * a * x₁ ^ 2 * x₂ ^ 2 + 4 * a * x₁ * x₂ ^ 3 - 5 * a * x₁ * y₂ ^ 2 -
                  4 * a * x₂ ^ 4 + 3 * a * x₂ * y₂ ^ 2 + 3 * b ^ 2 + 12 * b * x₁ * x₂ ^ 2 -
                  6 * b * x₂ ^ 3 - 2 * b * y₂ ^ 2 + 9 * x₁ ^ 2 * x₂ ^ 4 -
                  15 * x₁ ^ 2 * x₂ * y₂ ^ 2 - 6 * x₁ * x₂ ^ 5 + 15 * x₁ * x₂ ^ 2 * y₂ ^ 2 -
                  2 * x₂ ^ 3 * y₂ ^ 2 + y₁ ^ 3 * y₂ +
                  y₁ ^ 2 * (a * x₁ + 2 * a * x₂ + 3 * b + 3 * x₁ * x₂ ^ 2 - 2 * y₂ ^ 2) +
                  y₁ * (-5 * a * x₂ * y₂ - 5 * b * y₂ + 3 * x₁ ^ 2 * x₂ * y₂ -
                    6 * x₁ * x₂ ^ 2 * y₂ - 2 * x₂ ^ 3 * y₂) + 2 * y₂ ^ 4) * he1 +
                (-5 * a ^ 2 * x₁ ^ 2 + 3 * a ^ 2 * x₁ * x₂ - a ^ 2 * x₂ ^ 2 - 7 * a * b * x₁ +
                  a * b * x₂ - a * x₁ ^ 4 - 14 * a * x₁ ^ 3 * x₂ + 9 * a * x₁ ^ 2 * x₂ ^ 2 -
                  3 * b ^ 2 + 6 * b * x₁ ^ 3 - 27 * b * x₁ ^ 2 * x₂ + 15 * b * x₁ * x₂ ^ 2 -
                  9 * x₁ ^ 5 * x₂ + 6 * x₁ ^ 4 * x₂ ^ 2 - y₁ * y₂ ^ 3 +
                  y₂ ^ 2 * (-a * x₂ - b + 2 * x₁ ^ 3 - 3 * x₁ ^ 2 * x₂) +
                  y₂ * (5 * a * x₁ * y₁ + 5 * b * y₁ + 2 * x₁ ^ 3 * y₁ +
                    6 * x₁ ^ 2 * x₂ * y₁ - 3 * x₁ * x₂ ^ 2 * y₁)) * he2
          · ext i
            fin_cases i <;>
              simp only [AddLaw2, toProjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
                Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one]
            · change _ = (x₁ - x₂) ^ 3 * (shortEF F A B).toAffine.addX x₁ x₂ ℓ
              rw [hx₃_eq, hℓ]
              have hgoal : (x₁ - x₂) ^ 3 * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
                  (x₁ - x₂) * ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) := by
                field_simp
                ring
              rw [hgoal]
              linear_combination (-x₁ + 2 * x₂) * he1 + (-2 * x₁ + x₂) * he2
            · change _ = (x₁ - x₂) ^ 3 * (shortEF F A B).toAffine.addY x₁ x₂ y₁ ℓ
              rw [hy₃_eq, hℓ]
              have hgoal : (x₁ - x₂) ^ 3 * (-((y₁ - y₂) / (x₁ - x₂) *
                  (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - x₁) + y₁)) =
                  -(y₁ - y₂) * ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2) -
                    y₁ * (x₁ - x₂) ^ 3 := by
                field_simp
                ring
              rw [hgoal]
              linear_combination (y₁ - 2 * y₂) * he1 + (2 * y₁ - y₂) * he2
            · linear_combination he1 - he2

theorem addLaw_complete {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) [(shortEF F A B).IsElliptic]
    {P Q R : Fin 3 → F} (hP : OnE A B P) (hQ : OnE A B Q) (hR : OnE A B R) :
    (SameProj3 (AddLaw1 A B P Q) R ∧ SameProj3 (AddLaw2 A B P Q) R) ↔
      ofProjE P hP + ofProjE Q hQ = ofProjE R hR := by
  obtain ⟨c₁, hc₁, hPc⟩ := exists_scale_toProjE P hP
  obtain ⟨c₂, hc₂, hQc⟩ := exists_scale_toProjE Q hQ
  obtain ⟨c₃, hc₃, hRc⟩ := exists_scale_toProjE R hR
  obtain ⟨l₁, l₂, hnz, hL1, hL2⟩ := addLaw_toProjE hdisc (ofProjE P hP) (ofProjE Q hQ)
  have h1 : AddLaw1 A B P Q = (c₁ ^ 2 * c₂ ^ 2 * l₁) • toProjE (ofProjE P hP + ofProjE Q hQ) := by
    conv_lhs => rw [hPc, hQc]
    rw [addLaw1_smul, hL1, smul_smul]
  have h2 : AddLaw2 A B P Q = (c₁ ^ 2 * c₂ ^ 2 * l₂) • toProjE (ofProjE P hP + ofProjE Q hQ) := by
    conv_lhs => rw [hPc, hQc]
    rw [addLaw2_smul, hL2, smul_smul]
  constructor
  · rintro ⟨hs1, hs2⟩
    have hc12 : c₁ ^ 2 * c₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁) (pow_ne_zero 2 hc₂)
    have hsumOn := onE_toProjE (ofProjE P hP + ofProjE Q hQ)
    have hex : ∃ t : F, t ≠ 0 ∧ R = t • toProjE (ofProjE P hP + ofProjE Q hQ) := by
      rcases hnz with hl₁ | hl₂
      · have hne : c₁ ^ 2 * c₂ ^ 2 * l₁ ≠ 0 := mul_ne_zero hc12 hl₁
        have hnz1 : AddLaw1 A B P Q 0 ≠ 0 ∨ AddLaw1 A B P Q 1 ≠ 0 ∨ AddLaw1 A B P Q 2 ≠ 0 := by
          rw [h1]
          rcases hsumOn.1 with h | h | h
          · exact Or.inl (mul_ne_zero hne h)
          · exact Or.inr (Or.inl (mul_ne_zero hne h))
          · exact Or.inr (Or.inr (mul_ne_zero hne h))
        obtain ⟨u, hu, huR⟩ := exists_smul_of_sameProj3 hnz1 hR.1 hs1
        refine ⟨u * (c₁ ^ 2 * c₂ ^ 2 * l₁), mul_ne_zero hu hne, ?_⟩
        rw [huR, h1, smul_smul]
      · have hne : c₁ ^ 2 * c₂ ^ 2 * l₂ ≠ 0 := mul_ne_zero hc12 hl₂
        have hnz2 : AddLaw2 A B P Q 0 ≠ 0 ∨ AddLaw2 A B P Q 1 ≠ 0 ∨ AddLaw2 A B P Q 2 ≠ 0 := by
          rw [h2]
          rcases hsumOn.1 with h | h | h
          · exact Or.inl (mul_ne_zero hne h)
          · exact Or.inr (Or.inl (mul_ne_zero hne h))
          · exact Or.inr (Or.inr (mul_ne_zero hne h))
        obtain ⟨u, hu, huR⟩ := exists_smul_of_sameProj3 hnz2 hR.1 hs2
        refine ⟨u * (c₁ ^ 2 * c₂ ^ 2 * l₂), mul_ne_zero hu hne, ?_⟩
        rw [huR, h2, smul_smul]
    obtain ⟨t, ht, htR⟩ := hex
    have hEq := ofProjE_smul ht hsumOn (htR ▸ hR)
    rw [ofProjE_toProjE] at hEq
    exact ((ofProjE_congr htR hR (htR ▸ hR)).trans hEq).symm
  · intro heq
    have hRc' : R = c₃ • toProjE (ofProjE P hP + ofProjE Q hQ) := by
      rw [heq]
      exact hRc
    rw [h1, h2, hRc']
    constructor
    · refine sameProj3_smul_left _ _ _ ?_
      have hsym : ∀ (u : F) (V : Fin 3 → F), SameProj3 V (u • V) := fun u V => by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring
      exact hsym c₃ _
    · refine sameProj3_smul_left _ _ _ ?_
      have hsym : ∀ (u : F) (V : Fin 3 → F), SameProj3 V (u • V) := fun u V => by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring
      exact hsym c₃ _

noncomputable def evalTriple {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F)
    (P : TriplePoly) : Fin 3 → F :=
  ![MvPolynomial.aeval x (SystemOps.P P.1),
    MvPolynomial.aeval x (SystemOps.P P.2.1),
    MvPolynomial.aeval x (SystemOps.P P.2.2)]

lemma evalTriple_0 {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (P : TriplePoly) :
    evalTriple x P 0 = MvPolynomial.aeval x (SystemOps.P P.1) := rfl

lemma evalTriple_1 {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (P : TriplePoly) :
    evalTriple x P 1 = MvPolynomial.aeval x (SystemOps.P P.2.1) := rfl

lemma evalTriple_2 {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (P : TriplePoly) :
    evalTriple x P 2 = MvPolynomial.aeval x (SystemOps.P P.2.2) := rfl

def weierProjEq (fA fB : Fraction) (P : TriplePoly) : Poly :=
  subP (mulP (powP P.2.1 2) P.2.2)
    (addP (addP (powP P.1 3) (mulP (constFrac fA) (mulP P.1 (powP P.2.2 2))))
      (mulP (constFrac fB) (powP P.2.2 3)))

def addLaw1Poly (fA fB : Fraction) (P Q : TriplePoly) : TriplePoly :=
  let a := constFrac fA
  let b := constFrac fB
  let c3 := constInt 3
  let t1 := addP (mulP P.1 Q.2.1) (mulP Q.1 P.2.1)
  let t2 := addP (mulP P.2.1 Q.2.2) (mulP Q.2.1 P.2.2)
  let t3 := addP (mulP P.1 Q.2.2) (mulP Q.1 P.2.2)
  let u1 := mulP P.2.1 Q.2.1
  let u2 := mulP P.1 Q.1
  let u3 := mulP P.2.2 Q.2.2
  let v1 := subP (subP u1 (mulP a t3)) (mulP c3 (mulP b u3))
  let v2 := addP (addP u1 (mulP a t3)) (mulP c3 (mulP b u3))
  let v3 := subP (addP (mulP a u2) (mulP c3 (mulP b t3))) (mulP (powP a 2) u3)
  let v4 := addP (mulP c3 u2) (mulP a u3)
  (subP (mulP t1 v1) (mulP t2 v3),
   addP (mulP v4 v3) (mulP v2 v1),
   addP (mulP t2 v2) (mulP t1 v4))

def addLaw2Poly (fA fB : Fraction) (P Q : TriplePoly) : TriplePoly :=
  let a := constFrac fA
  let b := constFrac fB
  let c2 := constInt 2
  let c3 := constInt 3
  let u1 := mulP P.2.1 Q.2.1
  let u2 := mulP P.1 Q.1
  let u3 := mulP P.2.2 Q.2.2
  let dX := subP (mulP P.1 Q.2.2) (mulP Q.1 P.2.2)
  let dY := subP (mulP P.2.1 Q.2.2) (mulP Q.2.1 P.2.2)
  let dXY := subP (mulP P.1 Q.2.1) (mulP Q.1 P.2.1)
  let rx := subP (subP (addP
      (mulP a (subP (mulP (powP P.1 2) (powP Q.2.2 2)) (mulP (powP Q.1 2) (powP P.2.2 2))))
      (mulP c3 (mulP b (mulP u3 dX))))
      (mulP c2 (mulP u1 dX)))
      (subP (mulP P.1 (mulP (powP Q.2.1 2) P.2.2)) (mulP Q.1 (mulP (powP P.2.1 2) Q.2.2)))
  let ry := addP (addP (subP (addP
      (negP (mulP a (subP (mulP P.1 (mulP P.2.1 (powP Q.2.2 2)))
        (mulP Q.1 (mulP Q.2.1 (powP P.2.2 2))))))
      (mulP c2 (mulP a (mulP u3 dXY))))
      (mulP c3 (mulP b (mulP u3 dY))))
      (mulP c3 (mulP u2 dXY)))
      (mulP u1 dY)
  let rz := addP (subP (negP (mulP a (mulP u3 dX))) (mulP c3 (mulP u2 dX)))
      (subP (mulP (powP P.2.1 2) (powP Q.2.2 2)) (mulP (powP Q.2.1 2) (powP P.2.2 2)))
  (rx, ry, rz)

def sameProj3Polys (P Q : TriplePoly) : List Poly :=
  [subP (mulP P.1 Q.2.1) (mulP P.2.1 Q.1),
   subP (mulP P.1 Q.2.2) (mulP P.2.2 Q.1),
   subP (mulP P.2.1 Q.2.2) (mulP P.2.2 Q.2.1)]

lemma prim_weierProjEq :
    Primrec (fun s : (Fraction × Fraction) × TriplePoly => weierProjEq s.1.1 s.1.2 s.2) := by
  let α := (Fraction × Fraction) × TriplePoly
  have hA : Primrec (fun s : α => constFrac s.1.1) :=
    prim_constFrac.comp (Primrec.fst.comp Primrec.fst)
  have hB : Primrec (fun s : α => constFrac s.1.2) :=
    prim_constFrac.comp (Primrec.snd.comp Primrec.fst)
  have hX : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hY : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hZ : Primrec (fun s : α => s.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact prim_subP.comp
    (prim_mulP.comp (prim_powP.comp hY (Primrec.const 2)) hZ)
    (prim_addP.comp
      (prim_addP.comp (prim_powP.comp hX (Primrec.const 3))
        (prim_mulP.comp hA (prim_mulP.comp hX (prim_powP.comp hZ (Primrec.const 2)))))
      (prim_mulP.comp hB (prim_powP.comp hZ (Primrec.const 3))))

lemma prim_addLaw1Poly :
    Primrec (fun s : (Fraction × Fraction) × TriplePoly × TriplePoly =>
      addLaw1Poly s.1.1 s.1.2 s.2.1 s.2.2) := by
  let α := (Fraction × Fraction) × TriplePoly × TriplePoly
  have ha : Primrec (fun s : α => constFrac s.1.1) :=
    prim_constFrac.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun s : α => constFrac s.1.2) :=
    prim_constFrac.comp (Primrec.snd.comp Primrec.fst)
  have hc3 : Primrec (fun _ : α => constInt 3) := Primrec.const (constInt 3)
  have hP1 : Primrec (fun s : α => s.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hP2 : Primrec (fun s : α => s.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hP3 : Primrec (fun s : α => s.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hQ1 : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hQ2 : Primrec (fun s : α => s.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hQ3 : Primrec (fun s : α => s.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht1 := prim_addP.comp (prim_mulP.comp hP1 hQ2) (prim_mulP.comp hQ1 hP2)
  have ht2 := prim_addP.comp (prim_mulP.comp hP2 hQ3) (prim_mulP.comp hQ2 hP3)
  have ht3 := prim_addP.comp (prim_mulP.comp hP1 hQ3) (prim_mulP.comp hQ1 hP3)
  have hu1 := prim_mulP.comp hP2 hQ2
  have hu2 := prim_mulP.comp hP1 hQ1
  have hu3 := prim_mulP.comp hP3 hQ3
  have hv1 := prim_subP.comp (prim_subP.comp hu1 (prim_mulP.comp ha ht3))
    (prim_mulP.comp hc3 (prim_mulP.comp hb hu3))
  have hv2 := prim_addP.comp (prim_addP.comp hu1 (prim_mulP.comp ha ht3))
    (prim_mulP.comp hc3 (prim_mulP.comp hb hu3))
  have hv3 := prim_subP.comp
    (prim_addP.comp (prim_mulP.comp ha hu2) (prim_mulP.comp hc3 (prim_mulP.comp hb ht3)))
    (prim_mulP.comp (prim_powP.comp ha (Primrec.const 2)) hu3)
  have hv4 := prim_addP.comp (prim_mulP.comp hc3 hu2) (prim_mulP.comp ha hu3)
  exact (prim_subP.comp (prim_mulP.comp ht1 hv1) (prim_mulP.comp ht2 hv3)).pair
    ((prim_addP.comp (prim_mulP.comp hv4 hv3) (prim_mulP.comp hv2 hv1)).pair
      (prim_addP.comp (prim_mulP.comp ht2 hv2) (prim_mulP.comp ht1 hv4)))

lemma prim_addLaw2Poly :
    Primrec (fun s : (Fraction × Fraction) × TriplePoly × TriplePoly =>
      addLaw2Poly s.1.1 s.1.2 s.2.1 s.2.2) := by
  let α := (Fraction × Fraction) × TriplePoly × TriplePoly
  have ha : Primrec (fun s : α => constFrac s.1.1) :=
    prim_constFrac.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun s : α => constFrac s.1.2) :=
    prim_constFrac.comp (Primrec.snd.comp Primrec.fst)
  have hc2 : Primrec (fun _ : α => constInt 2) := Primrec.const (constInt 2)
  have hc3 : Primrec (fun _ : α => constInt 3) := Primrec.const (constInt 3)
  have hP1 : Primrec (fun s : α => s.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hP2 : Primrec (fun s : α => s.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hP3 : Primrec (fun s : α => s.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hQ1 : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hQ2 : Primrec (fun s : α => s.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hQ3 : Primrec (fun s : α => s.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hu1 := prim_mulP.comp hP2 hQ2
  have hu2 := prim_mulP.comp hP1 hQ1
  have hu3 := prim_mulP.comp hP3 hQ3
  have hdX := prim_subP.comp (prim_mulP.comp hP1 hQ3) (prim_mulP.comp hQ1 hP3)
  have hdY := prim_subP.comp (prim_mulP.comp hP2 hQ3) (prim_mulP.comp hQ2 hP3)
  have hdXY := prim_subP.comp (prim_mulP.comp hP1 hQ2) (prim_mulP.comp hQ1 hP2)
  have hrx := prim_subP.comp
    (prim_subP.comp
      (prim_addP.comp
        (prim_mulP.comp ha (prim_subP.comp
          (prim_mulP.comp (prim_powP.comp hP1 (Primrec.const 2)) (prim_powP.comp hQ3 (Primrec.const 2)))
          (prim_mulP.comp (prim_powP.comp hQ1 (Primrec.const 2)) (prim_powP.comp hP3 (Primrec.const 2)))))
        (prim_mulP.comp hc3 (prim_mulP.comp hb (prim_mulP.comp hu3 hdX))))
      (prim_mulP.comp hc2 (prim_mulP.comp hu1 hdX)))
    (prim_subP.comp
      (prim_mulP.comp hP1 (prim_mulP.comp (prim_powP.comp hQ2 (Primrec.const 2)) hP3))
      (prim_mulP.comp hQ1 (prim_mulP.comp (prim_powP.comp hP2 (Primrec.const 2)) hQ3)))
  have hry := prim_addP.comp
    (prim_addP.comp
      (prim_subP.comp
        (prim_addP.comp
          (prim_negP.comp (prim_mulP.comp ha (prim_subP.comp
            (prim_mulP.comp hP1 (prim_mulP.comp hP2 (prim_powP.comp hQ3 (Primrec.const 2))))
            (prim_mulP.comp hQ1 (prim_mulP.comp hQ2 (prim_powP.comp hP3 (Primrec.const 2)))))))
          (prim_mulP.comp hc2 (prim_mulP.comp ha (prim_mulP.comp hu3 hdXY))))
        (prim_mulP.comp hc3 (prim_mulP.comp hb (prim_mulP.comp hu3 hdY))))
      (prim_mulP.comp hc3 (prim_mulP.comp hu2 hdXY)))
    (prim_mulP.comp hu1 hdY)
  have hrz := prim_addP.comp
    (prim_subP.comp (prim_negP.comp (prim_mulP.comp ha (prim_mulP.comp hu3 hdX)))
      (prim_mulP.comp hc3 (prim_mulP.comp hu2 hdX)))
    (prim_subP.comp
      (prim_mulP.comp (prim_powP.comp hP2 (Primrec.const 2)) (prim_powP.comp hQ3 (Primrec.const 2)))
      (prim_mulP.comp (prim_powP.comp hQ2 (Primrec.const 2)) (prim_powP.comp hP3 (Primrec.const 2))))
  exact hrx.pair (hry.pair hrz)

lemma prim_sameProj3Polys : Primrec₂ sameProj3Polys := by
  let α := TriplePoly × TriplePoly
  have hP1 : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have hP2 : Primrec (fun s : α => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hP3 : Primrec (fun s : α => s.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hQ1 : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hQ2 : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hQ3 : Primrec (fun s : α => s.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have e1 := prim_subP.comp (prim_mulP.comp hP1 hQ2) (prim_mulP.comp hP2 hQ1)
  have e2 := prim_subP.comp (prim_mulP.comp hP1 hQ3) (prim_mulP.comp hP3 hQ1)
  have e3 := prim_subP.comp (prim_mulP.comp hP2 hQ3) (prim_mulP.comp hP3 hQ2)
  exact (Primrec.list_cons.comp e1 (Primrec.list_cons.comp e2
    (Primrec.list_cons.comp e3 (Primrec.const [])))).to₂

lemma aeval_weierProjEq {F : Type*} [CommRing F] [Algebra ℚ F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (x : ℕ → F) (P : TriplePoly) :
    MvPolynomial.aeval x (SystemOps.P (weierProjEq fA fB P)) =
      (evalTriple x P 1) ^ 2 * (evalTriple x P 2) -
        ((evalTriple x P 0) ^ 3 + algebraMap ℚ F (value fA) * (evalTriple x P 0) *
          (evalTriple x P 2) ^ 2 + algebraMap ℚ F (value fB) * (evalTriple x P 2) ^ 3) := by
  simp only [weierProjEq, evalTriple, P_subP, P_addP, P_mulP, P_powP, P_constFrac hfA,
    P_constFrac hfB, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

lemma evalTriple_addLaw1Poly {F : Type*} [CommRing F] [Algebra ℚ F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (x : ℕ → F) (P Q : TriplePoly) :
    evalTriple x (addLaw1Poly fA fB P Q) =
      AddLaw1 (value fA) (value fB) (evalTriple x P) (evalTriple x Q) := by
  ext i
  fin_cases i <;>
    simp only [evalTriple, addLaw1Poly, AddLaw1, P_subP, P_addP, P_mulP, P_powP, P_constFrac hfA,
      P_constFrac hfB, P_constInt, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.cast_ofNat, map_ofNat] <;>
    ring

lemma evalTriple_addLaw2Poly {F : Type*} [CommRing F] [Algebra ℚ F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (x : ℕ → F) (P Q : TriplePoly) :
    evalTriple x (addLaw2Poly fA fB P Q) =
      AddLaw2 (value fA) (value fB) (evalTriple x P) (evalTriple x Q) := by
  ext i
  fin_cases i <;>
    simp only [evalTriple, addLaw2Poly, AddLaw2, P_subP, P_addP, P_mulP, P_powP, P_negP,
      P_constFrac hfA, P_constFrac hfB, P_constInt, map_sub, map_add, map_mul, map_pow, map_neg,
      MvPolynomial.aeval_C, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.cast_ofNat, map_ofNat] <;>
    ring

lemma all_sameProj3Polys_iff {F : Type*} [CommRing F] [Algebra ℚ F]
    (x : ℕ → F) (P Q : TriplePoly) :
    (∀ e ∈ sameProj3Polys P Q, MvPolynomial.aeval x (SystemOps.P e) = 0) ↔
      SameProj3 (evalTriple x P) (evalTriple x Q) := by
  simp only [sameProj3Polys, SameProj3, evalTriple, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, P_subP, P_mulP, map_sub, map_mul, sub_eq_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]

def mulChainStep (fA fB : Fraction) (g : TriplePoly)
    (st : List Poly × TriplePoly × ℕ) : List Poly × TriplePoly × ℕ :=
  let v := st.2.2
  let G : TriplePoly := (varP v, varP (v + 1), varP (v + 2))
  let eqs :=
    weierProjEq fA fB G ::
    nonzeroEq (v + 3) [G.1, G.2.1, G.2.2] ::
    sameProj3Polys (addLaw1Poly fA fB st.2.1 g) G ++
    sameProj3Polys (addLaw2Poly fA fB st.2.1 g) G
  (st.1 ++ eqs, G, v + 6)

def mulChainSys (fA fB : Fraction) (m baseVar : ℕ) (g : TriplePoly) :
    List Poly × TriplePoly × ℕ :=
  (mulChainStep fA fB g)^[m - 1] ([], g, baseVar)

lemma prim_mulChainStep :
    Primrec (fun s : ((Fraction × Fraction) × TriplePoly) × (List Poly × TriplePoly × ℕ) =>
      mulChainStep s.1.1.1 s.1.1.2 s.1.2 s.2) := by
  let α := ((Fraction × Fraction) × TriplePoly) × (List Poly × TriplePoly × ℕ)
  have hAB : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have hg : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hprev : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun s : α => s.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hG0 := prim_varP.comp hv
  have hG1 := prim_varP.comp (Primrec.nat_add.comp hv (Primrec.const 1))
  have hG2 := prim_varP.comp (Primrec.nat_add.comp hv (Primrec.const 2))
  have hG : Primrec (fun s : α => (varP s.2.2.2, varP (s.2.2.2 + 1), varP (s.2.2.2 + 2))) :=
    hG0.pair (hG1.pair hG2)
  have hlistG := Primrec.list_cons.comp hG0 (Primrec.list_cons.comp hG1
    (Primrec.list_cons.comp hG2 (Primrec.const [])))
  have he1 := prim_weierProjEq.comp (hAB.pair hG)
  have he2 := prim_nonzeroEq.comp (Primrec.nat_add.comp hv (Primrec.const 3)) hlistG
  have hl1 := prim_sameProj3Polys.comp
    (prim_addLaw1Poly.comp (hAB.pair (hprev.pair hg))) hG
  have hl2 := prim_sameProj3Polys.comp
    (prim_addLaw2Poly.comp (hAB.pair (hprev.pair hg))) hG
  have heqs := Primrec.list_append.comp
    (Primrec.list_cons.comp he1 (Primrec.list_cons.comp he2 hl1)) hl2
  exact (Primrec.list_append.comp hacc heqs).pair
    (hG.pair (Primrec.nat_add.comp hv (Primrec.const 6)))

lemma prim_mulChainSys :
    Primrec (fun s : ((Fraction × Fraction) × ℕ × ℕ) × TriplePoly =>
      mulChainSys s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2) := by
  let α := ((Fraction × Fraction) × ℕ × ℕ) × TriplePoly
  have hstep : Primrec₂ (fun (s : α) (st : List Poly × TriplePoly × ℕ) =>
      mulChainStep s.1.1.1 s.1.1.2 s.2 st) :=
    (prim_mulChainStep.comp
      ((((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂
  exact Primrec.nat_iterate
    (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))
    ((Primrec.const ([] : List Poly)).pair
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    hstep

lemma mulChainSys_nextVar (fA fB : Fraction) (m baseVar : ℕ) (g : TriplePoly) :
    (mulChainSys fA fB m baseVar g).2.2 = baseVar + 6 * (m - 1) := by
  unfold mulChainSys
  generalize m - 1 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [mulChainStep]
    rw [ih]
    ring

lemma mulChainSys_sound {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (hdisc : 4 * value fA ^ 3 + 27 * value fB ^ 2 ≠ 0)
    [(shortEF F (value fA) (value fB)).IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) (baseVar : ℕ) (g : TriplePoly) (x : ℕ → F)
    (hg : OnE (value fA) (value fB) (evalTriple x g))
    (hsol : ∀ e ∈ (mulChainSys fA fB m baseVar g).1, MvPolynomial.aeval x (SystemOps.P e) = 0) :
    ∃ hGm : OnE (value fA) (value fB) (evalTriple x (mulChainSys fA fB m baseVar g).2.1),
      ofProjE (evalTriple x (mulChainSys fA fB m baseVar g).2.1) hGm =
        m • ofProjE (evalTriple x g) hg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  unfold mulChainSys at hsol ⊢
  rw [Nat.add_sub_cancel] at hsol ⊢
  induction k with
  | zero =>
    refine ⟨hg, ?_⟩
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hsol ⊢
    set prev := (mulChainStep fA fB g)^[k] ([], g, baseVar)
    have hprev_sol : ∀ e ∈ prev.1, MvPolynomial.aeval x (SystemOps.P e) = 0 :=
      fun e he => hsol e (List.mem_append_left _ he)
    obtain ⟨hGp, heqP⟩ := ih hprev_sol
    set v := prev.2.2
    set G : TriplePoly := (varP v, varP (v + 1), varP (v + 2))
    have hnew : ∀ e ∈ weierProjEq fA fB G ::
        nonzeroEq (v + 3) [G.1, G.2.1, G.2.2] ::
        sameProj3Polys (addLaw1Poly fA fB prev.2.1 g) G ++
        sameProj3Polys (addLaw2Poly fA fB prev.2.1 g) G,
        MvPolynomial.aeval x (SystemOps.P e) = 0 :=
      fun e he => hsol e (List.mem_append_right _ he)
    have hw : MvPolynomial.aeval x (SystemOps.P (weierProjEq fA fB G)) = 0 :=
      hnew _ (List.mem_append_left _ List.mem_cons_self)
    have hnz : MvPolynomial.aeval x (SystemOps.P (nonzeroEq (v + 3) [G.1, G.2.1, G.2.2])) = 0 :=
      hnew _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hs1 : ∀ e ∈ sameProj3Polys (addLaw1Poly fA fB prev.2.1 g) G,
        MvPolynomial.aeval x (SystemOps.P e) = 0 :=
      fun e he => hnew e (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    have hs2 : ∀ e ∈ sameProj3Polys (addLaw2Poly fA fB prev.2.1 g) G,
        MvPolynomial.aeval x (SystemOps.P e) = 0 :=
      fun e he => hnew e (List.mem_append_right _ he)
    have hGon : OnE (value fA) (value fB) (evalTriple x G) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, hi⟩ := nonzeroEq_imp_exists_ne_zero hnz
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      · rw [aeval_weierProjEq hfA hfB] at hw
        exact sub_eq_zero.mp hw
    have hsp1 : SameProj3 (AddLaw1 (value fA) (value fB) (evalTriple x prev.2.1) (evalTriple x g))
        (evalTriple x G) := by
      rw [← evalTriple_addLaw1Poly hfA hfB]
      exact (all_sameProj3Polys_iff x _ G).mp hs1
    have hsp2 : SameProj3 (AddLaw2 (value fA) (value fB) (evalTriple x prev.2.1) (evalTriple x g))
        (evalTriple x G) := by
      rw [← evalTriple_addLaw2Poly hfA hfB]
      exact (all_sameProj3Polys_iff x _ G).mp hs2
    have hadd := (addLaw_complete hdisc hGp hg hGon).mp ⟨hsp1, hsp2⟩
    refine ⟨hGon, ?_⟩
    change ofProjE (evalTriple x G) hGon = (k + 1 + 1) • ofProjE (evalTriple x g) hg
    rw [← hadd, heqP, ← succ_nsmul]

lemma nonzeroEq_exists_ext {F : Type*} [Field F] [Algebra ℚ F]
    (startVar : ℕ) (ps : List Poly) (x : ℕ → F)
    (hdep : ∀ p ∈ ps, ∀ y : ℕ → F, (∀ i < startVar, y i = x i) →
      MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval x (SystemOps.P p))
    (hne : ∃ (i : Fin ps.length), MvPolynomial.aeval x (SystemOps.P ps[i.1]) ≠ 0) :
    ∃ y : ℕ → F, (∀ i < startVar, y i = x i) ∧
      (∀ i, startVar + ps.length ≤ i → y i = x i) ∧
      MvPolynomial.aeval y (SystemOps.P (nonzeroEq startVar ps)) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  let y : ℕ → F := fun j =>
    if j = startVar + i₀.1 then (MvPolynomial.aeval x (SystemOps.P ps[i₀.1]))⁻¹
    else if startVar ≤ j ∧ j < startVar + ps.length then 0
    else x j
  have hlt : ∀ i < startVar, y i = x i := fun i hi => by
    dsimp only [y]
    have h1 : i ≠ startVar + i₀.1 := by omega
    have h2 : ¬ (startVar ≤ i ∧ i < startVar + ps.length) := by omega
    simp [h1, h2]
  have hge : ∀ i, startVar + ps.length ≤ i → y i = x i := fun i hi => by
    dsimp only [y]
    have h1 : i ≠ startVar + i₀.1 := by omega
    have h2 : ¬ (startVar ≤ i ∧ i < startVar + ps.length) := by omega
    simp [h1, h2]
  refine ⟨y, hlt, hge, ?_⟩
  rw [aeval_nonzeroEq, sub_eq_zero]
  have hsum : (∑ i : Fin ps.length, y (startVar + i.1) * MvPolynomial.aeval y (SystemOps.P ps[i.1])) =
      ∑ i : Fin ps.length, if i = i₀ then (1 : F) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdep ps[i.1] (List.getElem_mem i.2) y hlt]
    by_cases heq : i = i₀
    · subst heq
      simp only [y, ↓reduceIte, inv_mul_cancel₀ hi₀]
    · have hne' : startVar + i.1 ≠ startVar + i₀.1 := fun h => heq (Fin.ext (by omega))
      have hbd : startVar ≤ startVar + i.1 ∧ startVar + i.1 < startVar + ps.length := ⟨by omega, by omega⟩
      simp only [y, hne', ↓reduceIte, hbd, and_self, zero_mul, heq]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i₀]
  simp

lemma mulChainSys_vars_lt (fA fB : Fraction) (m baseVar : ℕ) (g : TriplePoly)
    {F : Type*} [CommRing F] [Algebra ℚ F] (x y : ℕ → F)
    (hg : evalTriple y g = evalTriple x g)
    (hxy : ∀ i < baseVar + 6 * (m - 1), y i = x i) :
    (∀ e ∈ (mulChainSys fA fB m baseVar g).1,
      MvPolynomial.aeval y (SystemOps.P e) = MvPolynomial.aeval x (SystemOps.P e)) ∧
    evalTriple y (mulChainSys fA fB m baseVar g).2.1 =
      evalTriple x (mulChainSys fA fB m baseVar g).2.1 := by
  unfold mulChainSys
  generalize m - 1 = k at hxy ⊢
  induction k with
  | zero =>
    exact ⟨(fun _ h => by cases h), hg⟩
  | succ k ih =>
    have hxy' : ∀ i < baseVar + 6 * k, y i = x i := fun i hi => hxy i (by omega)
    obtain ⟨ih1, ih2⟩ := ih hxy'
    rw [Function.iterate_succ_apply']
    set prev := (mulChainStep fA fB g)^[k] ([], g, baseVar)
    have hv : prev.2.2 = baseVar + 6 * k := by
      have h := mulChainSys_nextVar fA fB (k + 1) baseVar g
      unfold mulChainSys at h
      simpa using h
    set v := prev.2.2
    set G : TriplePoly := (varP v, varP (v + 1), varP (v + 2))
    have hG0 : MvPolynomial.aeval y (SystemOps.P G.1) = MvPolynomial.aeval x (SystemOps.P G.1) := by
      simp only [G, P_varP, MvPolynomial.aeval_X]; exact hxy v (by omega)
    have hG1 : MvPolynomial.aeval y (SystemOps.P G.2.1) = MvPolynomial.aeval x (SystemOps.P G.2.1) := by
      simp only [G, P_varP, MvPolynomial.aeval_X]; exact hxy (v + 1) (by omega)
    have hG2 : MvPolynomial.aeval y (SystemOps.P G.2.2) = MvPolynomial.aeval x (SystemOps.P G.2.2) := by
      simp only [G, P_varP, MvPolynomial.aeval_X]; exact hxy (v + 2) (by omega)
    have hGeq : evalTriple y G = evalTriple x G := by
      ext i
      fin_cases i
      · exact hG0
      · exact hG1
      · exact hG2
    have hp0 : MvPolynomial.aeval y (SystemOps.P prev.2.1.1) = MvPolynomial.aeval x (SystemOps.P prev.2.1.1) :=
      congrFun ih2 0
    have hp1 : MvPolynomial.aeval y (SystemOps.P prev.2.1.2.1) = MvPolynomial.aeval x (SystemOps.P prev.2.1.2.1) :=
      congrFun ih2 1
    have hp2 : MvPolynomial.aeval y (SystemOps.P prev.2.1.2.2) = MvPolynomial.aeval x (SystemOps.P prev.2.1.2.2) :=
      congrFun ih2 2
    have hg0 : MvPolynomial.aeval y (SystemOps.P g.1) = MvPolynomial.aeval x (SystemOps.P g.1) :=
      congrFun hg 0
    have hg1 : MvPolynomial.aeval y (SystemOps.P g.2.1) = MvPolynomial.aeval x (SystemOps.P g.2.1) :=
      congrFun hg 1
    have hg2 : MvPolynomial.aeval y (SystemOps.P g.2.2) = MvPolynomial.aeval x (SystemOps.P g.2.2) :=
      congrFun hg 2
    refine ⟨?_, hGeq⟩
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact ih1 e he1
    · rcases List.mem_append.mp he2 with he21 | he22
      · rcases List.mem_cons.mp he21 with rfl | he21'
        · change MvPolynomial.aeval y (SystemOps.P (weierProjEq fA fB G)) =
            MvPolynomial.aeval x (SystemOps.P (weierProjEq fA fB G))
          simp only [weierProjEq, constFrac, SystemOps.constP, P_subP, P_addP, P_mulP, P_powP,
            map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hG0, hG1, hG2]
        · rcases List.mem_cons.mp he21' with rfl | he21''
          · rw [aeval_nonzeroEq, aeval_nonzeroEq]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi3 : i.1 < 3 := by simp
            have hxi : y (v + 3 + i.1) = x (v + 3 + i.1) := hxy (v + 3 + i.1) (by omega)
            rw [hxi]
            congr 1
            fin_cases i
            · exact hG0
            · exact hG1
            · exact hG2
          · have hL10 : MvPolynomial.aeval y (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).1) =
                MvPolynomial.aeval x (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).1) := by
              simp only [addLaw1Poly, constFrac, SystemOps.constP, P_constInt, P_subP, P_addP,
                P_mulP, P_powP, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
                hp0, hp1, hp2, hg0, hg1, hg2]
            have hL11 : MvPolynomial.aeval y (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).2.1) =
                MvPolynomial.aeval x (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).2.1) := by
              simp only [addLaw1Poly, constFrac, SystemOps.constP, P_constInt, P_subP, P_addP,
                P_mulP, P_powP, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
                hp0, hp1, hp2, hg0, hg1, hg2]
            have hL12 : MvPolynomial.aeval y (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).2.2) =
                MvPolynomial.aeval x (SystemOps.P (addLaw1Poly fA fB prev.2.1 g).2.2) := by
              simp only [addLaw1Poly, constFrac, SystemOps.constP, P_constInt, P_addP,
                P_mulP, map_add, map_mul, MvPolynomial.aeval_C,
                hp0, hp1, hp2, hg0, hg1, hg2]
            simp only [sameProj3Polys, List.mem_cons, List.not_mem_nil, or_false] at he21''
            rcases he21'' with rfl | rfl | rfl
            · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw1Poly fA fB prev.2.1 g).1 G.2.1)
                (mulP (addLaw1Poly fA fB prev.2.1 g).2.1 G.1))) = _
              simp only [P_subP, P_mulP, map_sub, map_mul, hL10, hL11, hG0, hG1]; rfl
            · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw1Poly fA fB prev.2.1 g).1 G.2.2)
                (mulP (addLaw1Poly fA fB prev.2.1 g).2.2 G.1))) = _
              simp only [P_subP, P_mulP, map_sub, map_mul, hL10, hL12, hG0, hG2]; rfl
            · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw1Poly fA fB prev.2.1 g).2.1 G.2.2)
                (mulP (addLaw1Poly fA fB prev.2.1 g).2.2 G.2.1))) = _
              simp only [P_subP, P_mulP, map_sub, map_mul, hL11, hL12, hG1, hG2]; rfl
      · have hL20 : MvPolynomial.aeval y (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).1) =
            MvPolynomial.aeval x (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).1) := by
          simp only [addLaw2Poly, constFrac, SystemOps.constP, P_constInt, P_subP, P_addP,
            P_mulP, P_powP, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
            hp0, hp1, hp2, hg0, hg1, hg2]
        have hL21 : MvPolynomial.aeval y (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).2.1) =
            MvPolynomial.aeval x (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).2.1) := by
          simp only [addLaw2Poly, constFrac, SystemOps.constP, P_constInt, P_subP, P_addP,
            P_mulP, P_powP, P_negP, map_sub, map_add, map_mul, map_pow, map_neg,
            MvPolynomial.aeval_C, hp0, hp1, hp2, hg0, hg1, hg2]
        have hL22 : MvPolynomial.aeval y (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).2.2) =
            MvPolynomial.aeval x (SystemOps.P (addLaw2Poly fA fB prev.2.1 g).2.2) := by
          simp only [addLaw2Poly, constFrac, SystemOps.constP, P_constInt, P_subP, P_addP,
            P_mulP, P_powP, P_negP, map_sub, map_add, map_mul, map_pow, map_neg,
            MvPolynomial.aeval_C, hp0, hp1, hp2, hg0, hg1, hg2]
        simp only [sameProj3Polys, List.mem_cons, List.not_mem_nil, or_false] at he22
        rcases he22 with rfl | rfl | rfl
        · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw2Poly fA fB prev.2.1 g).1 G.2.1)
            (mulP (addLaw2Poly fA fB prev.2.1 g).2.1 G.1))) = _
          simp only [P_subP, P_mulP, map_sub, map_mul, hL20, hL21, hG0, hG1]; rfl
        · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw2Poly fA fB prev.2.1 g).1 G.2.2)
            (mulP (addLaw2Poly fA fB prev.2.1 g).2.2 G.1))) = _
          simp only [P_subP, P_mulP, map_sub, map_mul, hL20, hL22, hG0, hG2]; rfl
        · change MvPolynomial.aeval y (SystemOps.P (subP (mulP (addLaw2Poly fA fB prev.2.1 g).2.1 G.2.2)
            (mulP (addLaw2Poly fA fB prev.2.1 g).2.2 G.2.1))) = _
          simp only [P_subP, P_mulP, map_sub, map_mul, hL21, hL22, hG1, hG2]; rfl

lemma mulChainSys_complete {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (hdisc : 4 * value fA ^ 3 + 27 * value fB ^ 2 ≠ 0)
    [(shortEF F (value fA) (value fB)).IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) (baseVar : ℕ) (g : TriplePoly) (x : ℕ → F)
    (hdepG : ∀ y : ℕ → F, (∀ i < baseVar, y i = x i) → evalTriple y g = evalTriple x g)
    (hg : OnE (value fA) (value fB) (evalTriple x g)) :
    ∃ y : ℕ → F,
      (∀ i < baseVar, y i = x i) ∧
      (∀ e ∈ (mulChainSys fA fB m baseVar g).1, MvPolynomial.aeval y (SystemOps.P e) = 0) ∧
      ∃ hGm : OnE (value fA) (value fB) (evalTriple y (mulChainSys fA fB m baseVar g).2.1),
        ofProjE (evalTriple y (mulChainSys fA fB m baseVar g).2.1) hGm =
          m • ofProjE (evalTriple x g) hg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  unfold mulChainSys
  rw [Nat.add_sub_cancel]
  induction k with
  | zero =>
    exact ⟨x, fun _ _ => rfl, (fun _ h => by cases h), hg, by simp⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁_lt, hy₁_sol, hGp, heqP⟩ := ih
    rw [Function.iterate_succ_apply']
    set prev := (mulChainStep fA fB g)^[k] ([], g, baseVar)
    have hv : prev.2.2 = baseVar + 6 * k := by
      have h := mulChainSys_nextVar fA fB (k + 1) baseVar g
      unfold mulChainSys at h
      simpa using h
    set v := prev.2.2
    set G : TriplePoly := (varP v, varP (v + 1), varP (v + 2))
    set ptNext : (shortEF F (value fA) (value fB)).toAffine.Point :=
      (k + 1 + 1) • ofProjE (evalTriple x g) hg
    set vecNext : Fin 3 → F := toProjE ptNext
    have hvecOn : OnE (value fA) (value fB) vecNext := onE_toProjE ptNext
    let y₂ : ℕ → F := fun i =>
      if i = v then vecNext 0
      else if i = v + 1 then vecNext 1
      else if i = v + 2 then vecNext 2
      else y₁ i
    have hy₂_lt : ∀ i < v, y₂ i = y₁ i := fun i hi => by
      dsimp only [y₂]
      have h0 : i ≠ v := by omega
      have h1 : i ≠ v + 1 := by omega
      have h2 : i ≠ v + 2 := by omega
      simp [h0, h1, h2]
    have hy₂_base : ∀ i < baseVar, y₂ i = x i := fun i hi =>
      (hy₂_lt i (by omega)).trans (hy₁_lt i hi)
    have hGval : evalTriple y₂ G = vecNext := by
      ext i
      fin_cases i <;> simp only [evalTriple, G, y₂, P_varP, MvPolynomial.aeval_X,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · rfl
      · simp
      · simp
    have hnz_exists : ∃ i : Fin ([G.1, G.2.1, G.2.2] : List Poly).length,
        MvPolynomial.aeval y₂ (SystemOps.P ([G.1, G.2.1, G.2.2] : List Poly)[i.1]) ≠ 0 := by
      rcases hvecOn.1 with h | h | h
      · exact ⟨⟨0, by simp⟩, by simpa [← evalTriple_0, hGval] using h⟩
      · exact ⟨⟨1, by simp⟩, by simpa [← evalTriple_1, hGval] using h⟩
      · exact ⟨⟨2, by simp⟩, by simpa [← evalTriple_2, hGval] using h⟩
    have hdep_list : ∀ p ∈ ([G.1, G.2.1, G.2.2] : List Poly), ∀ y : ℕ → F,
        (∀ i < v + 3, y i = y₂ i) →
        MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval y₂ (SystemOps.P p) := by
      intro p hp y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [G, P_varP, MvPolynomial.aeval_X]
      · exact hy v (by omega)
      · exact hy (v + 1) (by omega)
      · exact hy (v + 2) (by omega)
    obtain ⟨y₃, hy₃_lt, _, hy₃_nz⟩ := nonzeroEq_exists_ext (v + 3) [G.1, G.2.1, G.2.2] y₂ hdep_list hnz_exists
    have hy₃_v : ∀ i < baseVar + 6 * k, y₃ i = y₁ i := fun i hi =>
      (hy₃_lt i (by omega)).trans (hy₂_lt i (by omega))
    have hy₃_base : ∀ i < baseVar, y₃ i = x i := fun i hi =>
      (hy₃_lt i (by omega)).trans (hy₂_base i hi)
    have hGy₃ : evalTriple y₃ G = vecNext := by
      rw [← hGval]
      ext i
      fin_cases i <;> simp only [evalTriple, G, P_varP, MvPolynomial.aeval_X,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · exact hy₃_lt v (by omega)
      · exact hy₃_lt (v + 1) (by omega)
      · exact hy₃_lt (v + 2) (by omega)
    have hgy₃ : evalTriple y₃ g = evalTriple x g := hdepG y₃ hy₃_base
    have hgy₁ : evalTriple y₁ g = evalTriple x g := hdepG y₁ hy₁_lt
    have hprev_eq := mulChainSys_vars_lt fA fB (k + 1) baseVar g y₁ y₃ (hgy₃.trans hgy₁.symm) hy₃_v
    have hprev_sol' : ∀ e ∈ prev.1, MvPolynomial.aeval y₃ (SystemOps.P e) = 0 := by
      intro e he
      have := hprev_eq.1 e (by simpa [mulChainSys] using he)
      rw [this]
      exact hy₁_sol e he
    have hprev_tr : evalTriple y₃ prev.2.1 = evalTriple y₁ prev.2.1 :=
      hprev_eq.2
    have hGon₃ : OnE (value fA) (value fB) (evalTriple y₃ G) := hGy₃.symm ▸ hvecOn
    have hadd_eq : ofProjE (evalTriple y₃ prev.2.1) (hprev_tr.symm ▸ hGp) +
        ofProjE (evalTriple y₃ g) (hgy₃.symm ▸ hg) = ofProjE (evalTriple y₃ G) hGon₃ := by
      have hp1 : ofProjE (evalTriple y₃ prev.2.1) (hprev_tr.symm ▸ hGp) =
          (k + 1) • ofProjE (evalTriple x g) hg :=
        (ofProjE_congr hprev_tr _ _).trans heqP
      have hp2 : ofProjE (evalTriple y₃ g) (hgy₃.symm ▸ hg) = ofProjE (evalTriple x g) hg :=
        ofProjE_congr hgy₃ _ _
      have hp3 : ofProjE (evalTriple y₃ G) hGon₃ = ptNext :=
        (ofProjE_congr hGy₃ _ _).trans (ofProjE_toProjE ptNext)
      rw [hp1, hp2, hp3]
      dsimp only [ptNext]
      rw [← succ_nsmul]
    obtain ⟨hsp1, hsp2⟩ := (addLaw_complete hdisc (hprev_tr.symm ▸ hGp) (hgy₃.symm ▸ hg) hGon₃).mpr hadd_eq
    refine ⟨y₃, hy₃_base, ?_, hGon₃, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact hprev_sol' e he1
      · rcases List.mem_append.mp he2 with he21 | he22
        · rcases List.mem_cons.mp he21 with rfl | he21'
          · rw [aeval_weierProjEq hfA hfB, sub_eq_zero]
            exact hGon₃.2
          · rcases List.mem_cons.mp he21' with rfl | he21''
            · exact hy₃_nz
            · rw [← evalTriple_addLaw1Poly hfA hfB] at hsp1
              exact (all_sameProj3Polys_iff y₃ _ G).mpr hsp1 e he21''
        · rw [← evalTriple_addLaw2Poly hfA hfB] at hsp2
          exact (all_sameProj3Polys_iff y₃ _ G).mpr hsp2 e he22
    · change ofProjE (evalTriple y₃ G) hGon₃ = ptNext
      exact (ofProjE_congr hGy₃ _ _).trans (ofProjE_toProjE ptNext)

end Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
