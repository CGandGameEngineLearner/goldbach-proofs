import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.CompHelpers

namespace PrimeQuadraticDecision

private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl
private lemma int_emod_eq (a b : ℤ) : a.emod b = HMod.hMod a b := rfl

lemma computable_nat_pow : Computable₂ (fun a b : ℕ => a ^ b) := by
  refine (Computable.nat_rec Computable.snd (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp
      (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  rintro ⟨a, b⟩
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp only at ih ⊢
    rw [ih, pow_succ, mul_comm]

lemma computable_nat_gcd : Computable₂ Nat.gcd := by
  let f : (ℕ × ℕ) → ℕ → Bool := fun p t =>
    let d := p.1 - t
    decide (0 < d) && decide (Nat.mod p.1 d = 0) && decide (Nat.mod p.2 d = 0)
  have hf : Computable₂ f := by
    have hd : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1 - q.2) :=
      Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
    exact (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hd)
        (Primrec.eq.decide.to_comp.comp
          (Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.fst) hd)
          (Computable.const 0)))
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp (Computable.snd.comp Computable.fst) hd)
        (Computable.const 0))).to₂
  have hfind : Computable (fun p : ℕ × ℕ => findBelow (f p) p.1) :=
    (computable_findBelow hf).comp Computable.id Computable.fst
  have hmain : Computable (fun p : ℕ × ℕ =>
      cond (decide (p.1 = 0)) p.2
        (Option.casesOn (motive := fun _ => ℕ) (findBelow (f p) p.1) 1 (fun t => p.1 - t))) :=
    Computable.cond
      (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 0))
      Computable.snd
      (Computable.option_casesOn hfind (Computable.const 1)
        (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
  refine hmain.to₂.of_eq ?_
  rintro ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, decide_false, Bool.cond_false]
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have hgdvd : Nat.gcd a b ≤ a := Nat.le_of_dvd hpos (Nat.gcd_dvd_left a b)
    have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b hpos
    have hfg : f (a, b) (a - Nat.gcd a b) = true := by
      dsimp [f]
      have hsub : a - (a - Nat.gcd a b) = Nat.gcd a b := by omega
      rw [hsub, nat_mod_eq, nat_mod_eq,
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)]
      simp [hgpos]
    cases hfb : findBelow (f (a, b)) a with
    | none =>
      have := (findBelow_eq_none_iff (f (a, b)) a).mp hfb (a - Nat.gcd a b) (by omega)
      rw [hfg] at this
      cases this
    | some t =>
      have ⟨ht_lt, hft⟩ := findBelow_eq_some_iff (f (a, b)) a t hfb
      have hleast : ∀ r < t, f (a, b) r = false := by
        have hgen : ∀ (g : ℕ → Bool) (k idx : ℕ), findBelow g k = some idx → ∀ r < idx, g r = false := by
          intro g k
          induction k with
          | zero => intro idx h; simp [findBelow] at h
          | succ k ih =>
            intro idx h
            unfold findBelow at h
            cases hp : findBelow g k with
            | some j =>
              rw [hp] at h
              have := Option.some.inj h; subst this
              exact ih j hp
            | none =>
              rw [hp] at h
              split_ifs at h with hgk
              · have := Option.some.inj h; subst this
                exact (findBelow_eq_none_iff g k).mp hp
        exact hgen _ _ _ hfb
      dsimp only
      dsimp [f] at hft
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hft
      have hd1 : a - t ∣ a := Nat.dvd_of_mod_eq_zero hft.1.2
      have hd2 : a - t ∣ b := Nat.dvd_of_mod_eq_zero hft.2
      have hdvd_g : a - t ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
      have hle1 : a - t ≤ Nat.gcd a b := Nat.le_of_dvd hgpos hdvd_g
      have hle2 : t ≤ a - Nat.gcd a b := by
        by_contra hlt
        have := hleast (a - Nat.gcd a b) (by omega)
        rw [hfg] at this
        cases this
      omega

lemma computable_int_isNeg : Computable (fun z : ℤ => decide (z < 0)) := by
  refine (Primrec.eq.decide.to_comp.comp
    (Primrec.nat_mod.to_comp.comp Primrec.encode.to_comp (Computable.const 2))
    (Computable.const 1)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change decide (Nat.mod (2 * n) 2 = 1) = decide ((n : ℤ) < 0)
    rw [nat_mod_eq]
    have h1 : HMod.hMod (2 * n) 2 = 0 := by omega
    have h2 : ¬ ((n : ℤ) < 0) := by omega
    simp [h1, h2]
  | negSucc n =>
    change decide (Nat.mod (2 * n + 1) 2 = 1) = decide ((Int.negSucc n) < 0)
    rw [nat_mod_eq]
    have h1 : HMod.hMod (2 * n + 1) 2 = 1 := by omega
    have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [h1, h2]

lemma computable_int_natAbs : Computable (fun z : ℤ => z.natAbs) := by
  refine (Computable.cond computable_int_isNeg
    (Primrec.succ.to_comp.comp (Primrec.nat_div.to_comp.comp Primrec.encode.to_comp (Computable.const 2)))
    (Primrec.nat_div.to_comp.comp Primrec.encode.to_comp (Computable.const 2))).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    have h1 : ¬ ((n : ℤ) < 0) := by omega
    change cond (decide ((n : ℤ) < 0)) _ _ = n
    simp only [h1, decide_false, Bool.cond_false]
    change (2 * n) / 2 = n
    omega
  | negSucc n =>
    have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [h1, decide_true, Bool.cond_true]
    change (2 * n + 1) / 2 + 1 = n + 1
    omega

def signNatToInt (s : Bool) (n : ℕ) : ℤ :=
  if s then -(n : ℤ) else (n : ℤ)

lemma computable_signNatToInt : Computable₂ signNatToInt := by
  rw [Computable₂]
  have henc : Computable (fun p : Bool × ℕ => Encodable.encode (signNatToInt p.1 p.2)) := by
    refine (Computable.cond
      (Primrec.and.to_comp.comp Computable.fst
        (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) Computable.snd))
      (Primrec.succ.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1))))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)).of_eq ?_
    rintro ⟨s, n⟩
    cases s with
    | false =>
      simp only [Bool.false_and, Bool.cond_false, signNatToInt, Bool.false_eq_true, ↓reduceIte]
      rfl
    | true =>
      cases n with
      | zero =>
        simp [signNatToInt]
        rfl
      | succ m =>
        simp only [Bool.true_and, Nat.zero_lt_succ, decide_true, Bool.cond_true, signNatToInt, ↓reduceIte]
        change 2 * (m + 1 - 1) + 1 = Encodable.encode (-(Int.ofNat (m + 1)))
        have : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
        rw [this]
        change 2 * (m + 1 - 1) + 1 = 2 * m + 1
        omega
  exact Computable.encode_iff.mp henc

lemma computable_int_neg : Computable (fun z : ℤ => -z) := by
  refine (computable_signNatToInt.comp
    (Primrec.not.to_comp.comp computable_int_isNeg)
    computable_int_natAbs).of_eq ?_
  intro z
  unfold signNatToInt
  cases z with
  | ofNat n =>
    have h1 : ¬ ((n : ℤ) < 0) := by omega
    change (if !(decide ((n : ℤ) < 0)) then -(n : ℤ) else (n : ℤ)) = -(n : ℤ)
    simp [h1]
  | negSucc n =>
    have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [h1]

lemma computable_int_add : Computable₂ (fun a b : ℤ => a + b) := by
  let sa : ℤ × ℤ → Bool := fun p => decide (p.1 < 0)
  let sb : ℤ × ℤ → Bool := fun p => decide (p.2 < 0)
  let na : ℤ × ℤ → ℕ := fun p => p.1.natAbs
  let nb : ℤ × ℤ → ℕ := fun p => p.2.natAbs
  have hsa : Computable sa := computable_int_isNeg.comp Computable.fst
  have hsb : Computable sb := computable_int_isNeg.comp Computable.snd
  have hna : Computable na := computable_int_natAbs.comp Computable.fst
  have hnb : Computable nb := computable_int_natAbs.comp Computable.snd
  have hsame : Computable (fun p : ℤ × ℤ => signNatToInt (sa p) (na p + nb p)) :=
    computable_signNatToInt.comp hsa (Primrec.nat_add.to_comp.comp hna hnb)
  have hdiff : Computable (fun p : ℤ × ℤ =>
      cond (decide (nb p ≤ na p))
        (signNatToInt (sa p) (na p - nb p))
        (signNatToInt (sb p) (nb p - na p))) :=
    Computable.cond
      (Primrec.nat_le.decide.to_comp.comp hnb hna)
      (computable_signNatToInt.comp hsa (Primrec.nat_sub.to_comp.comp hna hnb))
      (computable_signNatToInt.comp hsb (Primrec.nat_sub.to_comp.comp hnb hna))
  refine (Computable.cond (computable_eq_primcodable hsa hsb) hsame hdiff).to₂.of_eq ?_
  rintro ⟨a, b⟩
  dsimp [sa, sb, na, nb, signNatToInt]
  have hcode : ∀ x y : Bool, decide (Encodable.encode x = Encodable.encode y) = decide (x = y) := by
    intro x y; simp [Encodable.encode_inj]
  rw [hcode]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [ha, hb, abs_of_neg ha, abs_of_neg hb]; ring
  · simp [ha, hb]
    by_cases hle : b.natAbs ≤ a.natAbs <;> (simp [hle, abs_of_neg ha, abs_of_nonneg (by omega : 0 ≤ b)]; omega)
  · simp [ha, hb]
    by_cases hle : b.natAbs ≤ a.natAbs
    · simp [hle, abs_of_nonneg (by omega : 0 ≤ a), abs_of_neg hb]
    · simp [hle]; omega
  · simp [ha, hb, abs_of_nonneg (by omega : 0 ≤ a), abs_of_nonneg (by omega : 0 ≤ b)]

lemma computable_int_sub : Computable₂ (fun a b : ℤ => a - b) := by
  refine (computable_int_add.comp Computable.fst (computable_int_neg.comp Computable.snd)).to₂.of_eq ?_
  rintro ⟨a, b⟩
  exact Int.sub_eq_add_neg.symm

lemma computable_int_mul : Computable₂ (fun a b : ℤ => a * b) := by
  have hs : Computable (fun p : ℤ × ℤ => xor (decide (p.1 < 0)) (decide (p.2 < 0))) := by
    have h1 : Computable (fun p : ℤ × ℤ => decide (p.1 < 0)) := computable_int_isNeg.comp Computable.fst
    have h2 : Computable (fun p : ℤ × ℤ => decide (p.2 < 0)) := computable_int_isNeg.comp Computable.snd
    exact (Computable.cond h1 (Primrec.not.to_comp.comp h2) h2).of_eq (fun p => by cases decide (p.1 < 0) <;> cases decide (p.2 < 0) <;> rfl)
  refine (computable_signNatToInt.comp hs
    (Primrec.nat_mul.to_comp.comp
      (computable_int_natAbs.comp Computable.fst)
      (computable_int_natAbs.comp Computable.snd))).to₂.of_eq ?_
  rintro ⟨a, b⟩
  unfold signNatToInt
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [ha, hb, abs_of_neg ha, abs_of_neg hb]
  · simp [ha, hb, abs_of_neg ha, abs_of_nonneg (by omega : 0 ≤ b)]
  · simp [ha, hb, abs_of_nonneg (by omega : 0 ≤ a), abs_of_neg hb]
  · simp [ha, hb, abs_of_nonneg (by omega : 0 ≤ a), abs_of_nonneg (by omega : 0 ≤ b)]

lemma computable_int_lt : Computable₂ (fun a b : ℤ => decide (a < b)) := by
  refine (computable_int_isNeg.comp (computable_int_sub.comp Computable.fst Computable.snd)).to₂.of_eq ?_
  rintro ⟨a, b⟩
  simp

lemma computable_int_emod_nat : Computable₂ (fun (a : ℤ) (m : ℕ) => (a.emod (m : ℤ)).toNat) := by
  have hpos : Computable (fun p : ℤ × ℕ => Nat.mod p.1.natAbs p.2) :=
    Primrec.nat_mod.to_comp.comp (computable_int_natAbs.comp Computable.fst) Computable.snd
  have hneg : Computable (fun p : ℤ × ℕ =>
      let r := Nat.mod p.1.natAbs p.2
      cond (decide (r = 0)) 0 (p.2 - r)) :=
    Computable.cond
      (Primrec.eq.decide.to_comp.comp hpos (Computable.const 0))
      (Computable.const 0)
      (Primrec.nat_sub.to_comp.comp Computable.snd hpos)
  refine (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
    (Computable.cond (computable_int_isNeg.comp Computable.fst) (Computable.const 0)
      (computable_int_natAbs.comp Computable.fst))
    (Computable.cond (computable_int_isNeg.comp Computable.fst) hneg hpos)).to₂.of_eq ?_
  rintro ⟨a, m⟩
  dsimp only
  rw [int_emod_eq]
  by_cases hm : m = 0
  · subst hm
    simp only [decide_true, Bool.cond_true, Nat.cast_zero, Int.emod_zero]
    by_cases ha : a < 0
    · simp only [ha, decide_true, Bool.cond_true]; omega
    · simp only [ha, decide_false, Bool.cond_false]; omega
  · simp only [hm, decide_false, Bool.cond_false]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases ha : a < 0
    · simp only [ha, decide_true, Bool.cond_true]
      have ha' : a = -(a.natAbs : ℤ) := by omega
      by_cases hmod : Nat.mod a.natAbs m = 0
      · simp only [hmod, decide_true, Bool.cond_true]
        rw [ha']
        have hdvd : (m : ℤ) ∣ -(a.natAbs : ℤ) := by
          have : m ∣ a.natAbs := Nat.dvd_of_mod_eq_zero hmod
          exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr this)
        rw [Int.emod_eq_zero_of_dvd hdvd]
        rfl
      · simp only [hmod, decide_false, Bool.cond_false]
        rw [ha']
        have h1 : (a.natAbs : ℤ) = (m : ℤ) * ((a.natAbs / m : ℕ) : ℤ) + ((Nat.mod a.natAbs m : ℕ) : ℤ) := by
          rw [nat_mod_eq]
          exact_mod_cast (Nat.div_add_mod a.natAbs m).symm
        have hlt : Nat.mod a.natAbs m < m := Nat.mod_lt _ hmpos
        have hposr : 0 < Nat.mod a.natAbs m := Nat.pos_of_ne_zero hmod
        have heq : -(a.natAbs : ℤ) = (m : ℤ) * (-((a.natAbs / m : ℕ) : ℤ) - 1) + ((m - Nat.mod a.natAbs m : ℕ) : ℤ) := by
          have hsub : ((m - Nat.mod a.natAbs m : ℕ) : ℤ) = (m : ℤ) - ((Nat.mod a.natAbs m : ℕ) : ℤ) := by omega
          linarith
        have hrem : HMod.hMod (-(a.natAbs : ℤ)) (m : ℤ) = ((m - Nat.mod a.natAbs m : ℕ) : ℤ) := by
          rw [heq, Int.mul_add_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hrem, Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    · simp only [ha, decide_false, Bool.cond_false]
      have ha' : a = (a.natAbs : ℤ) := by omega
      rw [ha', Int.natAbs_natCast, ← Int.natCast_emod, Int.toNat_natCast]
      rfl

def quadMatNat (p : QuadInput) (i j : ℕ) : ℤ :=
  p.2.foldl (fun acc t =>
    acc + (if t.2.1 = i + 1 ∧ t.2.2 = j + 1 then t.1 else 0) +
          (if t.2.1 = j + 1 ∧ t.2.2 = i + 1 then t.1 else 0)) 0

def quadLinNat (p : QuadInput) (i : ℕ) : ℤ :=
  p.2.foldl (fun acc t =>
    acc + (if t.2.1 = 0 ∧ t.2.2 = i + 1 then t.1 else 0) +
          (if t.2.1 = i + 1 ∧ t.2.2 = 0 then t.1 else 0)) 0

def quadConstNat (p : QuadInput) : ℤ :=
  p.2.foldl (fun acc t => acc + if t.2.1 = 0 ∧ t.2.2 = 0 then t.1 else 0) 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc t => acc + f t) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma quadMatNat_eq (p : QuadInput) (i j : Fin p.1) :
    quadMatNat p i.1 j.1 = quadMat p i j := by
  unfold quadMatNat quadMat
  have h1 : ∀ (acc : ℤ) (t : ℤ × ℕ × ℕ),
      acc + (if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
      (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0) =
      acc + ((if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
             (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0)) := by
    intro acc t; ring
  simp_rw [h1]
  rw [foldl_add_eq_sum, zero_add]

lemma quadLinNat_eq (p : QuadInput) (i : Fin p.1) :
    quadLinNat p i.1 = quadLin p i := by
  unfold quadLinNat quadLin
  have h1 : ∀ (acc : ℤ) (t : ℤ × ℕ × ℕ),
      acc + (if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
      (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) =
      acc + ((if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
             (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0)) := by
    intro acc t; ring
  simp_rw [h1]
  rw [foldl_add_eq_sum, zero_add]

lemma quadConstNat_eq (p : QuadInput) : quadConstNat p = quadConst p := by
  unfold quadConstNat quadConst
  rw [foldl_add_eq_sum, zero_add]

private lemma computable_list_foldl_aux {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {fl : α → List β} {f0 : α → σ} {fstep : α → σ × β → σ}
    (hfl : Computable fl) (hf0 : Computable f0) (hstep : Computable₂ fstep) :
    Computable (fun a => (fl a).foldl (fun acc t => fstep a (acc, t)) (f0 a)) := by
  have hlen : Computable (fun a => (fl a).length) :=
    Primrec.list_length.to_comp.comp hfl
  have hget : Computable (fun p : α × ℕ × σ => (fl p.1)[p.2.1]?) :=
    Primrec.list_getElem?.to_comp.comp (hfl.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hrec_step : Computable₂ (fun (a : α) (st : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((fl a)[st.1]?) st.2 (fun t => fstep a (st.2, t))) := by
    have hnone : Computable (fun p : α × ℕ × σ => p.2.2) :=
      (Computable.snd : Computable (fun q : ℕ × σ => q.2)).comp
        (Computable.snd : Computable (fun p : α × ℕ × σ => p.2))
    have hsome : Computable₂ (fun (p : α × ℕ × σ) (t : β) => fstep p.1 (p.2.2, t)) :=
      (hstep.comp (Computable.fst.comp Computable.fst)
        (Computable.pair (hnone.comp Computable.fst) Computable.snd)).to₂
    exact (Computable.option_casesOn hget hnone hsome).to₂
  refine (Computable.nat_rec hlen hf0 hrec_step).of_eq ?_
  intro a
  have hinv : ∀ (l : List β) (init : σ),
      Nat.rec (motive := fun _ => σ) init
        (fun k acc => Option.casesOn (motive := fun _ => σ) l[k]? acc (fun t => fstep a (acc, t)))
        l.length = l.foldl (fun acc t => fstep a (acc, t)) init := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro init; rfl
    | append_singleton l x ih =>
      intro init
      rw [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hget_end : (l ++ [x])[l.length]? = some x := by simp
      rw [hget_end]
      dsimp only
      congr 1
      have hprefix : ∀ k ≤ l.length,
          Nat.rec (motive := fun _ => σ) init
            (fun r acc => Option.casesOn (motive := fun _ => σ) (l ++ [x])[r]? acc (fun t => fstep a (acc, t))) k =
          Nat.rec (motive := fun _ => σ) init
            (fun r acc => Option.casesOn (motive := fun _ => σ) l[r]? acc (fun t => fstep a (acc, t))) k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          dsimp only
          rw [ihk (by omega)]
          have hlt : k < l.length := by omega
          rw [List.getElem?_append_left hlt]
      rw [hprefix l.length (le_refl _), ih init]
  exact hinv (fl a) (f0 a)

lemma computable_quadMatNat : Computable (fun q : QuadInput × ℕ × ℕ => quadMatNat q.1 q.2.1 q.2.2) := by
  let fstep : (QuadInput × ℕ × ℕ) → ℤ × (ℤ × ℕ × ℕ) → ℤ := fun q p =>
    p.1 + cond (decide (p.2.2.1 = q.2.1 + 1) && decide (p.2.2.2 = q.2.2 + 1)) p.2.1 0 +
          cond (decide (p.2.2.1 = q.2.2 + 1) && decide (p.2.2.2 = q.2.1 + 1)) p.2.1 0
  have hstep : Computable₂ fstep := by
    have ht1 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have ht2 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hw : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hacc : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.1) :=
      Computable.fst.comp Computable.snd
    have hi1 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.1.2.1 + 1) :=
      Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have hj1 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.1.2.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have hc1 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) =>
        cond (decide (x.2.2.2.1 = x.1.2.1 + 1) && decide (x.2.2.2.2 = x.1.2.2 + 1)) x.2.2.1 0) :=
      Computable.cond
        (Primrec.and.to_comp.comp (computable_eq_bool ht1 hi1) (computable_eq_bool ht2 hj1))
        hw (Computable.const 0)
    have hc2 : Computable (fun x : (QuadInput × ℕ × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) =>
        cond (decide (x.2.2.2.1 = x.1.2.2 + 1) && decide (x.2.2.2.2 = x.1.2.1 + 1)) x.2.2.1 0) :=
      Computable.cond
        (Primrec.and.to_comp.comp (computable_eq_bool ht1 hj1) (computable_eq_bool ht2 hi1))
        hw (Computable.const 0)
    exact (computable_int_add.comp (computable_int_add.comp hacc hc1) hc2).to₂
  refine (computable_list_foldl_aux (Computable.snd.comp Computable.fst)
    (Computable.const (0 : ℤ)) hstep).of_eq ?_
  rintro ⟨p, i, j⟩
  unfold quadMatNat
  refine congrArg (fun f => p.2.foldl f 0) ?_
  funext acc t
  dsimp [fstep]
  by_cases h1 : t.2.1 = i + 1 ∧ t.2.2 = j + 1 <;>
    by_cases h2 : t.2.1 = j + 1 ∧ t.2.2 = i + 1 <;> simp [h1, h2]

lemma computable_quadLinNat : Computable₂ quadLinNat := by
  let fstep : (QuadInput × ℕ) → ℤ × (ℤ × ℕ × ℕ) → ℤ := fun q p =>
    p.1 + cond (decide (p.2.2.1 = 0) && decide (p.2.2.2 = q.2 + 1)) p.2.1 0 +
          cond (decide (p.2.2.1 = q.2 + 1) && decide (p.2.2.2 = 0)) p.2.1 0
  have hstep : Computable₂ fstep := by
    have ht1 : Computable (fun x : (QuadInput × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have ht2 : Computable (fun x : (QuadInput × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hw : Computable (fun x : (QuadInput × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hacc : Computable (fun x : (QuadInput × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.2.1) :=
      Computable.fst.comp Computable.snd
    have hi1 : Computable (fun x : (QuadInput × ℕ) × (ℤ × (ℤ × ℕ × ℕ)) => x.1.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst)
    have hc1 := Computable.cond
      (Primrec.and.to_comp.comp (computable_eq_bool ht1 (Computable.const 0)) (computable_eq_bool ht2 hi1))
      hw (Computable.const 0)
    have hc2 := Computable.cond
      (Primrec.and.to_comp.comp (computable_eq_bool ht1 hi1) (computable_eq_bool ht2 (Computable.const 0)))
      hw (Computable.const 0)
    exact (computable_int_add.comp (computable_int_add.comp hacc hc1) hc2).to₂
  refine (computable_list_foldl_aux (Computable.snd.comp Computable.fst)
    (Computable.const (0 : ℤ)) hstep).to₂.of_eq ?_
  rintro ⟨p, i⟩
  unfold quadLinNat
  refine congrArg (fun f => p.2.foldl f 0) ?_
  funext acc t
  dsimp [fstep]
  by_cases h1 : t.2.1 = 0 ∧ t.2.2 = i + 1 <;>
    by_cases h2 : t.2.1 = i + 1 ∧ t.2.2 = 0 <;> simp [h1, h2]

lemma computable_quadConstNat : Computable quadConstNat := by
  let fstep : QuadInput → ℤ × (ℤ × ℕ × ℕ) → ℤ := fun _ p =>
    p.1 + cond (decide (p.2.2.1 = 0) && decide (p.2.2.2 = 0)) p.2.1 0
  have hstep : Computable₂ fstep := by
    have ht1 : Computable (fun x : QuadInput × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have ht2 : Computable (fun x : QuadInput × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hw : Computable (fun x : QuadInput × (ℤ × (ℤ × ℕ × ℕ)) => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hacc : Computable (fun x : QuadInput × (ℤ × (ℤ × ℕ × ℕ)) => x.2.1) :=
      Computable.fst.comp Computable.snd
    have hc := Computable.cond
      (Primrec.and.to_comp.comp (computable_eq_bool ht1 (Computable.const 0))
        (computable_eq_bool ht2 (Computable.const 0)))
      hw (Computable.const 0)
    exact (computable_int_add.comp hacc hc).to₂
  refine (computable_list_foldl_aux Computable.snd (Computable.const (0 : ℤ)) hstep).of_eq ?_
  intro p
  unfold quadConstNat
  refine congrArg (fun f => p.2.foldl f 0) ?_
  funext acc t
  dsimp [fstep]
  by_cases h : t.2.1 = 0 ∧ t.2.2 = 0 <;> simp [h]

def splitWitnessNat (p : QuadInput) (i j k : ℕ) : ℤ × ℤ × ℤ :=
  let α := quadMatNat p i i
  let β := quadMatNat p i j
  let γ := quadMatNat p j j
  let Δ := β * β - α * γ
  let s : ℤ := (Nat.sqrt Δ.natAbs : ℤ)
  if α ≠ 0 then
    (-2 * α * s * s,
     (β + s) * quadMatNat p i k - α * quadMatNat p j k,
     (β - s) * quadMatNat p i k - α * quadMatNat p j k)
  else
    (β, quadMatNat p i k, quadMatNat p j k)

lemma splitWitnessNat_eq (p : QuadInput) (i j k : Fin p.1)
    (hΔ : 0 ≤ quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j) :
    splitWitnessNat p i.1 j.1 k.1 =
      ((splitWitness p i j).1, (splitWitness p i j).2.1 k, (splitWitness p i j).2.2 k) := by
  unfold splitWitnessNat splitWitness
  dsimp only
  rw [quadMatNat_eq p i i, quadMatNat_eq p i j, quadMatNat_eq p j j,
    quadMatNat_eq p i k, quadMatNat_eq p j k]
  have hto : (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).natAbs =
      (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).toNat := by omega
  rw [hto]
  split_ifs <;> rfl

def isSplitAtNat (p : QuadInput) (i j : ℕ) : Bool :=
  let α := quadMatNat p i i
  let β := quadMatNat p i j
  let γ := quadMatNat p j j
  let Δ := β * β - α * γ
  let s : ℤ := (Nat.sqrt Δ.natAbs : ℤ)
  let D := (splitWitnessNat p i j 0).1
  decide (0 < Δ) && decide (s * s = Δ) && (decide (α ≠ 0) || decide (γ = 0)) && decide (D ≠ 0) &&
    forallBelow (fun k =>
      forallBelow (fun l =>
        decide (D * quadMatNat p k l =
          (splitWitnessNat p i j k).2.1 * (splitWitnessNat p i j l).2.2 +
          (splitWitnessNat p i j l).2.1 * (splitWitnessNat p i j k).2.2)) p.1) p.1

lemma isSplitAtNat_eq (p : QuadInput) (i j : Fin p.1) :
    isSplitAtNat p i.1 j.1 = isSplitAt p i j := by
  apply Bool.eq_iff_iff.mpr
  unfold isSplitAtNat isSplitAt
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    forallBelow_eq_true_iff, List.all_eq_true, List.mem_finRange, forall_true_left]
  rw [quadMatNat_eq p i i, quadMatNat_eq p i j, quadMatNat_eq p j j]
  constructor
  · rintro ⟨⟨⟨⟨hΔ, hs⟩, hαγ⟩, hD⟩, hmat⟩
    have hto : (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).natAbs =
        (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).toNat := by omega
    rw [hto] at hs
    have hD_eq : (splitWitnessNat p i.1 j.1 0).1 = (splitWitness p i j).1 := by
      unfold splitWitnessNat splitWitness
      dsimp only
      rw [quadMatNat_eq p i i, quadMatNat_eq p i j, quadMatNat_eq p j j, hto]
      split_ifs <;> rfl
    rw [hD_eq] at hD
    refine ⟨⟨⟨⟨hΔ, hs⟩, hαγ⟩, hD⟩, fun k l => ?_⟩
    have hkl := hmat k.1 k.2 l.1 l.2
    rw [hD_eq, quadMatNat_eq p k l, splitWitnessNat_eq p i j k (le_of_lt hΔ),
      splitWitnessNat_eq p i j l (le_of_lt hΔ)] at hkl
    exact hkl
  · rintro ⟨⟨⟨⟨hΔ, hs⟩, hαγ⟩, hD⟩, hmat⟩
    have hto : (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).natAbs =
        (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).toNat := by omega
    have hD_eq : (splitWitnessNat p i.1 j.1 0).1 = (splitWitness p i j).1 := by
      unfold splitWitnessNat splitWitness
      dsimp only
      rw [quadMatNat_eq p i i, quadMatNat_eq p i j, quadMatNat_eq p j j, hto]
      split_ifs <;> rfl
    rw [hto]
    refine ⟨⟨⟨⟨hΔ, hs⟩, hαγ⟩, hD_eq.symm ▸ hD⟩, fun k hk l hl => ?_⟩
    rw [hD_eq]
    have hkl := hmat ⟨k, hk⟩ ⟨l, hl⟩
    rw [quadMatNat_eq p ⟨k, hk⟩ ⟨l, hl⟩,
      splitWitnessNat_eq p i j ⟨k, hk⟩ (le_of_lt hΔ),
      splitWitnessNat_eq p i j ⟨l, hl⟩ (le_of_lt hΔ)]
    exact hkl

def findSplitCode (p : QuadInput) : Option ℕ :=
  findBelow (fun code => isSplitAtNat p (code / p.1) (Nat.mod code p.1)) (p.1 * p.1)

lemma findSplitCode_some {p : QuadInput} {code : ℕ} (h : findSplitCode p = some code) :
    let i : Fin p.1 := ⟨code / p.1, by
      have ⟨hlt, _⟩ := findBelow_eq_some_iff _ _ _ h
      have _hp0 : 0 < p.1 := by
        by_contra h0
        have hpz : p.1 = 0 := by omega
        rw [hpz, Nat.zero_mul] at hlt
        exact Nat.not_lt_zero _ hlt
      exact Nat.div_lt_of_lt_mul hlt⟩
    let j : Fin p.1 := ⟨Nat.mod code p.1, by
      have ⟨hlt, _⟩ := findBelow_eq_some_iff _ _ _ h
      have hp0 : 0 < p.1 := by
        by_contra h0
        have hpz : p.1 = 0 := by omega
        rw [hpz, Nat.zero_mul] at hlt
        exact Nat.not_lt_zero _ hlt
      exact Nat.mod_lt code hp0⟩
    isSplitAt p i j = true := by
  intro i j
  have ⟨_, hok⟩ := findBelow_eq_some_iff _ _ _ h
  rw [← isSplitAtNat_eq p i j]
  exact hok

lemma findSplitCode_none_iff (p : QuadInput) :
    findSplitCode p = none ↔ ¬ quadSplit p := by
  rw [← decideSplit_iff]
  unfold findSplitCode decideSplit
  rw [findBelow_eq_none_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  push Not
  constructor
  · intro h i j
    have hlt : i.1 * p.1 + j.1 < p.1 * p.1 := by
      have : i.1 + 1 ≤ p.1 := i.2
      nlinarith [j.2]
    have hcode := h (i.1 * p.1 + j.1) hlt
    have hp0 : 0 < p.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hdiv : (i.1 * p.1 + j.1) / p.1 = i.1 := by
      rw [mul_comm i.1 p.1, Nat.mul_add_div hp0, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : Nat.mod (i.1 * p.1 + j.1) p.1 = j.1 := by
      rw [nat_mod_eq, mul_comm i.1 p.1, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    rw [hdiv, hmod, isSplitAtNat_eq p i j] at hcode
    rw [hcode]
    decide
  · intro h code hlt
    have hp0 : 0 < p.1 := by
      by_contra h0
      have hpz : p.1 = 0 := by omega
      rw [hpz, Nat.zero_mul] at hlt
      exact Nat.not_lt_zero _ hlt
    let i : Fin p.1 := ⟨code / p.1, Nat.div_lt_of_lt_mul hlt⟩
    let j : Fin p.1 := ⟨Nat.mod code p.1, Nat.mod_lt code hp0⟩
    have hne := h i j
    rw [← isSplitAtNat_eq p i j] at hne
    exact Bool.eq_false_iff.mpr hne

def evalDotNat (f : ℕ → ℤ) (n M code : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0
    (fun r acc => acc + f r * ((Nat.mod (code / M ^ r) M : ℕ) : ℤ)) n

lemma evalDotNat_eq_sum (f : ℕ → ℤ) (n M code : ℕ) :
    evalDotNat f n M code =
      ∑ r : Fin n, f r.1 * ((Nat.mod (code / M ^ r.1) M : ℕ) : ℤ) := by
  induction n with
  | zero => simp [evalDotNat]
  | succ n ih =>
    unfold evalDotNat
    dsimp only
    rw [Fin.sum_univ_castSucc]
    congr 1

lemma exists_code_iff_exists_zmod (n M : ℕ) (hM : 0 < M) (P : (Fin n → ZMod M) → Prop) :
    (∃ code < M ^ n, P (fun r : Fin n => ((Nat.mod (code / M ^ r.1) M : ℕ) : ZMod M))) ↔
      ∃ x : Fin n → ZMod M, P x := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  constructor
  · rintro ⟨code, _, hP⟩
    exact ⟨_, hP⟩
  · rintro ⟨x, hx⟩
    have hex : ∀ (k : ℕ) (y : Fin k → ZMod M),
        ∃ code < M ^ k, ∀ r : Fin k, Nat.mod (code / M ^ r.1) M = (y r).val := by
      intro k
      induction k with
      | zero =>
        intro y
        exact ⟨0, by simp, fun r => Fin.elim0 r⟩
      | succ k ih =>
        intro y
        obtain ⟨c, hc_lt, hc_dig⟩ := ih (fun r : Fin k => y r.castSucc)
        let d := (y (Fin.last k)).val
        have hd_lt : d < M := ZMod.val_lt _
        refine ⟨c + d * M ^ k, ?_, ?_⟩
        · have h1 : (d + 1) * M ^ k ≤ M * M ^ k := Nat.mul_le_mul_right _ hd_lt
          rw [pow_succ, mul_comm (M ^ k) M]
          nlinarith
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · have hpos : 0 < M ^ k := Nat.pow_pos hM
            have hdiv : (c + d * M ^ k) / M ^ k = d := by
              rw [Nat.add_mul_div_right c d hpos, Nat.div_eq_of_lt hc_lt, zero_add]
            simp only [Fin.val_last]
            rw [hdiv, nat_mod_eq, Nat.mod_eq_of_lt hd_lt]
          · intro s
            simp only [Fin.val_castSucc]
            have hpow : M ^ k = M ^ s.1 * M ^ (k - s.1) := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt s.2)]
            have hpos : 0 < M ^ s.1 := Nat.pow_pos hM
            have hdiv : (c + d * M ^ k) / M ^ s.1 = c / M ^ s.1 + d * M ^ (k - s.1) := by
              rw [hpow, ← mul_assoc, mul_comm d (M ^ s.1), mul_assoc,
                Nat.add_mul_div_left c _ hpos]
            have hge1 : 1 ≤ k - s.1 := by omega
            have hMdvd : M ∣ d * M ^ (k - s.1) := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - s.1 ≠ 0)
              rw [ht, pow_succ]
              exact ⟨d * M ^ t, by ring⟩
            rw [hdiv, nat_mod_eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hMdvd, add_zero, Nat.mod_mod]
            rw [← nat_mod_eq]
            exact hc_dig s
    obtain ⟨code, hlt, hdig⟩ := hex n x
    refine ⟨code, hlt, ?_⟩
    have hfun : (fun r : Fin n => ((Nat.mod (code / M ^ r.1) M : ℕ) : ZMod M)) = x := by
      funext r
      rw [hdig r, ZMod.natCast_zmod_val]
    rwa [hfun]

end PrimeQuadraticDecision
