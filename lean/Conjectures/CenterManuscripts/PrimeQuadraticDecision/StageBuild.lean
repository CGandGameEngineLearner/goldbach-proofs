import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.StageHelpers

/-!
# StageBuild

Unified computable stage construction `(S, inS, b)` for any `REPred W`:
- Even stages: Dirichlet primes for `hSupplyQ` (via `exists_dirichlet_prime_rat`).
- Odd stages: Prime lifts for non-split rank ≥ 2 quadratics (via `exists_prime_lift_cert`).
- End of every stage: Kummer prime `b_s` (via `PrimeResidueSupply.exists_kummer_prime`).
-/

namespace PrimeQuadraticDecision

section REApprox

lemma exists_re_approx {W : ℕ → Prop} (hW : REPred W) :
    ∃ W_at : ℕ → ℕ → Bool, Computable₂ W_at ∧
      (∀ s t i, s ≤ t → W_at s i = true → W_at t i = true) ∧
      (∀ i, W i ↔ ∃ s, W_at s i = true) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  let W_at : ℕ → ℕ → Bool := fun s i => (Nat.Partrec.Code.evaln s c i).isSome
  have hcomp : Computable₂ W_at := by
    have hev : Computable (fun p : ℕ × ℕ => Nat.Partrec.Code.evaln p.1 c p.2) :=
      Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (Computable.pair (Computable.pair (comp_fst Computable.id) (Computable.const c)) (comp_snd Computable.id))
    exact (Primrec.option_isSome.to_comp.comp hev).to₂
  have hmono : ∀ s t i, s ≤ t → W_at s i = true → W_at t i = true := by
    intro s t i hst hs
    dsimp [W_at] at hs ⊢
    cases h : Nat.Partrec.Code.evaln s c i with
    | none => rw [h] at hs; cases hs
    | some m =>
      have hmem : m ∈ Nat.Partrec.Code.evaln t c i := Nat.Partrec.Code.evaln_mono hst (by simp [h])
      rw [Option.mem_def] at hmem
      simp [hmem]
  have hiff : ∀ i, W i ↔ ∃ s, W_at s i = true := by
    intro i
    have hci : c.eval i = (Part.assert (W i) fun _ => Part.some ()).map Encodable.encode := by
      simpa using congrFun hc i
    constructor
    · intro hWi
      have hmem : 0 ∈ c.eval i := by
        rw [hci, Part.mem_map_iff]
        exact ⟨(), Part.mem_assert_iff.mpr ⟨hWi, Part.mem_some ()⟩, rfl⟩
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      rw [Option.mem_def] at hs
      exact ⟨s, by simp [W_at, hs]⟩
    · rintro ⟨s, hs⟩
      dsimp [W_at] at hs
      cases h : Nat.Partrec.Code.evaln s c i with
      | none => rw [h] at hs; cases hs
      | some m =>
        have hmem : m ∈ c.eval i := Nat.Partrec.Code.evaln_complete.mpr ⟨s, by simp [h]⟩
        rw [hci, Part.mem_map_iff] at hmem
        obtain ⟨_, ha, _⟩ := hmem
        exact (Part.mem_assert_iff.mp ha).1
  exact ⟨W_at, hcomp, hmono, hiff⟩

end REApprox

section TotalFinders

def listValidS (SList : List ℕ) : Bool :=
  forallBelow (fun i =>
    let q := SList[i]?.getD 0
    isPrimeBool q && decide (HMod.hMod q 2 = 1)) SList.length

lemma listValidS_iff (SList : List ℕ) :
    listValidS SList = true ↔ ∀ q ∈ SList, q.Prime ∧ Odd q := by
  unfold listValidS
  simp only [forallBelow_eq_true_iff, Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq]
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have h1 := h i hi
    simp only [List.getElem?_eq_getElem hi, Option.getD_some] at h1
    exact ⟨h1.1, Nat.odd_iff.mpr h1.2⟩
  · intro h i hi
    have h1 := h _ (List.getElem_mem hi)
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨h1.1, Nat.odd_iff.mp h1.2⟩

lemma computable_listValidS : Computable listValidS := by
  have hpred : Computable₂ (fun (SList : List ℕ) (i : ℕ) =>
      let q := SList[i]?.getD 0
      isPrimeBool q && decide (HMod.hMod q 2 = 1)) := by
    have hq := computable_list_getD_nat
    exact (comp_and (computable_isPrimeBool.comp hq)
      (comp_eq_nat (comp_nat_mod hq (Computable.const 2)) (Computable.const 1))).to₂
  exact (computable_forallBelow hpred).comp Computable.id Primrec.list_length.to_comp

def listValidF (F : List (ℕ × ℕ)) : Bool :=
  forallBelow (fun i =>
    let pr := F[i]?.getD (0, 0)
    isPrimeBool pr.1 && decide (HMod.hMod pr.2 2 = 1)) F.length

lemma listValidF_iff (F : List (ℕ × ℕ)) :
    listValidF F = true ↔ ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 := by
  unfold listValidF
  simp only [forallBelow_eq_true_iff, Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq]
  constructor
  · intro h pr hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
    have h1 := h i hi
    simp only [List.getElem?_eq_getElem hi, Option.getD_some] at h1
    exact ⟨h1.1, Nat.odd_iff.mpr h1.2⟩
  · intro h i hi
    have h1 := h _ (List.getElem_mem hi)
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨h1.1, Nat.odd_iff.mp h1.2⟩

lemma computable_listValidF : Computable listValidF := by
  have hpr : Computable (fun q : List (ℕ × ℕ) × ℕ => q.1[q.2]?.getD (0, 0)) :=
    (computable_option_getD (0, 0)).comp computable_list_getElem?_nat
  have hpred : Computable₂ (fun (F : List (ℕ × ℕ)) (i : ℕ) =>
      let pr := F[i]?.getD (0, 0)
      isPrimeBool pr.1 && decide (HMod.hMod pr.2 2 = 1)) :=
    (comp_and (computable_isPrimeBool.comp (comp_fst hpr))
      (comp_eq_nat (comp_nat_mod (comp_snd hpr) (Computable.const 2)) (Computable.const 1))).to₂
  exact (computable_forallBelow hpred).comp Computable.id Primrec.list_length.to_comp

def listDisjointFS (F : List (ℕ × ℕ)) (SList : List ℕ) : Bool :=
  forallBelow (fun i => !(SList.contains (F[i]?.getD (0, 0)).1)) F.length

lemma listDisjointFS_iff (F : List (ℕ × ℕ)) (SList : List ℕ) :
    listDisjointFS F SList = true ↔ ∀ pr ∈ F, pr.1 ∉ SList := by
  unfold listDisjointFS
  simp only [forallBelow_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem]
  constructor
  · intro h pr hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
    simpa [List.getElem?_eq_getElem hi] using h i hi
  · intro h i hi
    simpa [List.getElem?_eq_getElem hi] using h _ (List.getElem_mem hi)

lemma computable_listDisjointFS : Computable₂ listDisjointFS := by
  have hpred : Computable₂ (fun (q : List (ℕ × ℕ) × List ℕ) (i : ℕ) =>
      !(q.2.contains (q.1[i]?.getD (0, 0)).1)) := by
    let Inp := (List (ℕ × ℕ) × List ℕ) × ℕ
    have hx : Computable (fun x : Inp => x) := Computable.id
    have hpr : Computable (fun x : Inp => x.1.1[x.2]?.getD (0, 0)) :=
      (computable_option_getD (0, 0)).comp
        (computable_list_getElem?_nat.comp (Computable.pair (comp_fst (comp_fst hx)) (comp_snd hx)))
    exact (comp_not (computable_list_contains_nat.comp (comp_snd (comp_fst hx)) (comp_fst hpr))).to₂
  exact ((computable_forallBelow hpred).comp Computable.id
    (Primrec.list_length.to_comp.comp (comp_fst Computable.id))).to₂

/-- Generic total computable finder: if `cond a = true → ∃ n, pred a n = true`, then
`fun a => if cond a then Nat.find ... else 0` is `Computable`. -/
lemma computable_guarded_find {α : Type*} [Primcodable α]
    {cond : α → Bool} {pred : α → ℕ → Bool}
    (hcond : Computable cond) (hpred : Computable₂ pred)
    (hterm : ∀ a, cond a = true → ∃ n, pred a n = true) :
    ∃ f : α → ℕ, Computable f ∧
      ∀ a, cond a = true → pred a (f a) = true := by
  let g : α → ℕ → Bool := fun a n => !cond a || pred a n
  have hg : Computable₂ g :=
    (comp_or (comp_not (hcond.comp (comp_fst Computable.id))) hpred).to₂
  have hg_term : ∀ a, ∃ n, g a n = true := fun a => by
    by_cases hc : cond a = true
    · obtain ⟨n, hn⟩ := hterm a hc; exact ⟨n, by simp [g, hn]⟩
    · exact ⟨0, by simp [g, Bool.eq_false_iff.mpr hc]⟩
  let f : α → ℕ := fun a => Nat.find (hg_term a)
  have hf : Computable f := by
    have hpr : Partrec (fun a : α => Nat.rfind (PFun.lift (g a))) :=
      Partrec.rfind (p := fun a => PFun.lift (g a)) hg
    refine hpr.of_eq fun a => ?_
    change Nat.rfind (PFun.lift (g a)) = Part.some (f a)
    rw [Part.eq_some_iff]
    refine Nat.mem_rfind.mpr ⟨by simpa using Nat.find_spec (hg_term a), fun {m} hm => ?_⟩
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hg_term a) hm)).symm
  refine ⟨f, hf, fun a ha => ?_⟩
  have hs := Nat.find_spec (hg_term a)
  dsimp only [f]
  simpa [g, ha] using hs

def kummerPred (l : ℕ) (SList : List ℕ) (N : ℕ) (p : ℕ) : Bool :=
  isPrimeBool p && decide (N < p) && decide (HMod.hMod p l = 1) &&
  !existsBelow (fun x => decide (HMod.hMod (x ^ l) p = HMod.hMod 2 p)) p &&
  forallBelow (fun idx =>
    existsBelow (fun x => decide (HMod.hMod (x ^ l) p = HMod.hMod (SList[idx]?.getD 0) p)) p) SList.length

lemma computable_kummerPred :
    Computable₂ (fun (a : ℕ × List ℕ × ℕ) (p : ℕ) => kummerPred a.1 a.2.1 a.2.2 p) := by
  let Ctx := (ℕ × List ℕ × ℕ) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hl := comp_fst (comp_fst hid)
  have hS := comp_fst (comp_snd (comp_fst hid))
  have hN := comp_snd (comp_snd (comp_fst hid))
  have hp := comp_snd hid
  have b1 := computable_isPrimeBool.comp hp
  have b2 := comp_nat_lt hN hp
  have b3 := comp_eq_nat (comp_nat_mod hp hl) (Computable.const 1)
  have hpow2 : Computable₂ (fun (q : Ctx) (x : ℕ) => decide (HMod.hMod (x ^ q.1.1) q.2 = HMod.hMod 2 q.2)) := by
    let Inp := Ctx × ℕ
    have hx : Computable (fun y : Inp => y) := Computable.id
    have hq := comp_fst hx
    have hr := comp_snd hx
    exact (comp_eq_nat (comp_nat_mod (computable_nat_pow.comp hr (hl.comp hq)) (hp.comp hq))
      (comp_nat_mod (Computable.const 2) (hp.comp hq))).to₂
  have b4 := comp_not ((computable_existsBelow hpow2).comp hid hp)
  have hpowS : Computable₂ (fun (qi : Ctx × ℕ) (x : ℕ) =>
      decide (HMod.hMod (x ^ qi.1.1.1) qi.1.2 = HMod.hMod (qi.1.1.2.1[qi.2]?.getD 0) qi.1.2)) := by
    let Inp := (Ctx × ℕ) × ℕ
    have hx : Computable (fun y : Inp => y) := Computable.id
    have hq := comp_fst (comp_fst hx)
    have hidx := comp_snd (comp_fst hx)
    have hr := comp_snd hx
    have hqs := computable_list_getD_nat.comp (Computable.pair (hS.comp hq) hidx)
    exact (comp_eq_nat (comp_nat_mod (computable_nat_pow.comp hr (hl.comp hq)) (hp.comp hq))
      (comp_nat_mod hqs (hp.comp hq))).to₂
  have hmid := ((computable_existsBelow hpowS).comp Computable.id (hp.comp (comp_fst Computable.id))).to₂
  have b5 := (computable_forallBelow hmid).comp hid (Primrec.list_length.to_comp.comp hS)
  exact (comp_and (comp_and (comp_and (comp_and b1 b2) b3) b4) b5).to₂

lemma exists_kummerFinder :
    ∃ findK : (ℕ × List ℕ × ℕ) → ℕ, Computable findK ∧
      ∀ (l : ℕ) (SList : List ℕ) (N : ℕ), l.Prime → Odd l → (∀ q ∈ SList, q.Prime ∧ Odd q) →
        let p := findK (l, SList, N)
        p.Prime ∧ N < p ∧ HMod.hMod p l = 1 ∧
        (¬ ∃ x : ZMod p, x ^ l = 2) ∧
        (∀ q ∈ SList, ∃ x : ZMod p, x ^ l = (q : ZMod p)) := by
  let cond : ℕ × List ℕ × ℕ → Bool := fun a =>
    isPrimeBool a.1 && decide (HMod.hMod a.1 2 = 1) && listValidS a.2.1
  have hcond : Computable cond := by
    have hid : Computable (fun a : ℕ × List ℕ × ℕ => a) := Computable.id
    exact comp_and (comp_and (computable_isPrimeBool.comp (comp_fst hid))
      (comp_eq_nat (comp_nat_mod (comp_fst hid) (Computable.const 2)) (Computable.const 1)))
      (computable_listValidS.comp (comp_fst (comp_snd hid)))
  have hterm : ∀ a, cond a = true → ∃ p, kummerPred a.1 a.2.1 a.2.2 p = true := by
    rintro ⟨l, SList, N⟩ hc
    simp only [cond, Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, listValidS_iff] at hc
    rcases hc with ⟨⟨hl, hl_odd⟩, hS⟩
    obtain ⟨p, hp, hpN, hpmod, hno2, hpowS⟩ :=
      PrimeResidueSupply.exists_kummer_prime hl (Nat.odd_iff.mpr hl_odd) SList.toFinset
        (fun q hq => hS q (by simpa using hq)) N
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨p, ?_⟩
    unfold kummerPred
    simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, Bool.not_eq_true',
      Bool.eq_false_iff, Ne, forallBelow_eq_true_iff, existsBelow_eq_true_iff]
    refine ⟨⟨⟨⟨hp, hpN⟩, hpmod⟩, ?_⟩, ?_⟩
    · rintro ⟨x, _, hx⟩
      apply hno2
      refine ⟨(x : ZMod p), ?_⟩
      change (x : ZMod p) ^ l = ((2 : ℕ) : ZMod p)
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      exact hx
    · intro idx hidx
      obtain ⟨x, hx⟩ := hpowS SList[idx] (by simp [List.getElem_mem hidx])
      refine ⟨x.val, ZMod.val_lt x, ?_⟩
      simp only [List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val]
      exact hx
  obtain ⟨findK, hcomp, hspec⟩ := computable_guarded_find hcond computable_kummerPred hterm
  refine ⟨findK, hcomp, fun l SList N hl hl_odd hS => ?_⟩
  have hc : cond (l, SList, N) = true := by
    simp only [cond, Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, listValidS_iff]
    exact ⟨⟨hl, Nat.odd_iff.mp hl_odd⟩, hS⟩
  have hs := hspec (l, SList, N) hc
  unfold kummerPred at hs
  simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, forallBelow_eq_true_iff, existsBelow_eq_true_iff] at hs
  rcases hs with ⟨⟨⟨⟨hp, hpN⟩, hpmod⟩, hno2⟩, hpowS⟩
  have : NeZero (findK (l, SList, N)) := ⟨hp.ne_zero⟩
  refine ⟨hp, hpN, hpmod, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    apply hno2
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hx
  · intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨x, _, hx⟩ := hpowS idx hidx
    simp only [List.getElem?_eq_getElem hidx, Option.getD_some] at hx
    refine ⟨(x : ZMod _), ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact hx

def evenPred (F : List (ℕ × ℕ)) (m : ℕ) (a : ℤ) (N : ℕ) (q : ℕ) : Bool :=
  isPrimeBool q && decide (HMod.hMod q 2 = 1) && decide (N < q) &&
  intDvdNatBool ((q : ℤ) - a) m && checkPowList F q

lemma computable_evenPred :
    Computable₂ (fun (x : List (ℕ × ℕ) × ℕ × ℤ × ℕ) (q : ℕ) => evenPred x.1 x.2.1 x.2.2.1 x.2.2.2 q) := by
  let Ctx := (List (ℕ × ℕ) × ℕ × ℤ × ℕ) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hF := comp_fst (comp_fst hid)
  have hm := comp_fst (comp_snd (comp_fst hid))
  have ha := comp_fst (comp_snd (comp_snd (comp_fst hid)))
  have hN := comp_snd (comp_snd (comp_snd (comp_fst hid)))
  have hq := comp_snd hid
  have b1 := computable_isPrimeBool.comp hq
  have b2 := comp_eq_nat (comp_nat_mod hq (Computable.const 2)) (Computable.const 1)
  have b3 := comp_nat_lt hN hq
  have b4 := computable_intDvdNatBool.comp (computable_int_sub.comp (primrec_int_ofNat.to_comp.comp hq) ha) hm
  have b5 := computable_checkPowList.comp hF hq
  exact (comp_and (comp_and (comp_and (comp_and b1 b2) b3) b4) b5).to₂

lemma exists_evenFinder :
    ∃ findE : (List (ℕ × ℕ) × ℕ × ℤ × ℕ) → ℕ, Computable findE ∧
      ∀ (F : List (ℕ × ℕ)) (m : ℕ) (a : ℤ) (N : ℕ),
        (∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2) → evenCond F m a = true →
        let q := findE (F, m, a, N)
        q.Prime ∧ Odd q ∧ N < q ∧ ((m : ℤ) ∣ (q : ℤ) - a) ∧
        (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) := by
  let Inp := List (ℕ × ℕ) × ℕ × ℤ × ℕ
  let cond : Inp → Bool := fun x => listValidF x.1 && evenCond x.1 x.2.1 x.2.2.1
  have hcond : Computable cond := by
    have hid : Computable (fun x : Inp => x) := Computable.id
    have h1 := computable_listValidF.comp (comp_fst hid)
    have h2 := computable_evenCond.comp (Computable.pair (comp_fst hid)
      (Computable.pair (comp_fst (comp_snd hid)) (comp_fst (comp_snd (comp_snd hid)))))
    exact (comp_and h1 h2).of_eq fun _ => rfl
  have hterm : ∀ x, cond x = true → ∃ q, evenPred x.1 x.2.1 x.2.2.1 x.2.2.2 q = true := by
    rintro ⟨F, m, a, N⟩ hc
    simp only [cond, Bool.and_eq_true, listValidF_iff] at hc
    rcases hc with ⟨hF, hev⟩
    have hFpos : ∀ pr ∈ F, 0 < pr.1 := fun pr hpr => (hF pr hpr).1.pos
    obtain ⟨hm, hcop, hcompat⟩ := (evenCond_iff F hFpos m a).mp hev
    obtain ⟨q, hq, hq_odd, hqN, hqdvd, hqpow⟩ := exists_dirichlet_prime_rat m hm a hcop F hF hcompat N
    refine ⟨q, ?_⟩
    unfold evenPred
    simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, intDvdNatBool_iff,
      checkPowList_iff F hFpos]
    exact ⟨⟨⟨⟨hq, Nat.odd_iff.mp hq_odd⟩, hqN⟩, hqdvd⟩, hqpow⟩
  obtain ⟨findE, hcomp, hspec⟩ := computable_guarded_find hcond computable_evenPred hterm
  refine ⟨findE, hcomp, fun F m a N hF hev => ?_⟩
  have hFpos : ∀ pr ∈ F, 0 < pr.1 := fun pr hpr => (hF pr hpr).1.pos
  have hc : cond (F, m, a, N) = true := by
    simp only [cond, Bool.and_eq_true, listValidF_iff]
    exact ⟨hF, hev⟩
  have hs := hspec (F, m, a, N) hc
  unfold evenPred at hs
  simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, intDvdNatBool_iff,
    checkPowList_iff F hFpos] at hs
  rcases hs with ⟨⟨⟨⟨hq, hq_odd⟩, hqN⟩, hqdvd⟩, hqpow⟩
  exact ⟨hq, Nat.odd_iff.mpr hq_odd, hqN, hqdvd, hqpow⟩

abbrev OddCertData :=
  (QuadInput × List ℕ × ℤ × List (List ℤ)) × (Bool × ℕ × List ℤ × ℕ)

def oddPred (F : List (ℕ × ℕ)) (SList : List ℕ) (p : QuadInput) (N : ℕ) (code : ℕ) : Bool :=
  let q := code.unpair.1
  let solCode := code.unpair.2
  isPrimeBool q && decide (HMod.hMod q 2 = 1) && decide (N < q) &&
  checkPowList F q && checkSolInList (q :: SList) p solCode

lemma computable_oddPred :
    Computable₂ (fun (x : List (ℕ × ℕ) × List ℕ × QuadInput × ℕ) (code : ℕ) =>
      oddPred x.1 x.2.1 x.2.2.1 x.2.2.2 code) := by
  let Ctx := (List (ℕ × ℕ) × List ℕ × QuadInput × ℕ) × ℕ
  have hid : Computable (fun q : Ctx => q) := Computable.id
  have hF := comp_fst (comp_fst hid)
  have hS := comp_fst (comp_snd (comp_fst hid))
  have hp := comp_fst (comp_snd (comp_snd (comp_fst hid)))
  have hN := comp_snd (comp_snd (comp_snd (comp_fst hid)))
  have hunp := Primrec.unpair.to_comp.comp (comp_snd hid)
  have hq := comp_fst hunp
  have hsol := comp_snd hunp
  have b1 := computable_isPrimeBool.comp hq
  have b2 := comp_eq_nat (comp_nat_mod hq (Computable.const 2)) (Computable.const 1)
  have b3 := comp_nat_lt hN hq
  have b4 := computable_checkPowList.comp hF hq
  have hqS := Primrec.list_cons.to_comp.comp hq hS
  have b5 := computable_checkSolInList.comp (Computable.pair hqS (Computable.pair hp hsol))
  exact (comp_and (comp_and (comp_and (comp_and b1 b2) b3) b4) b5).to₂

lemma exists_oddFinder :
    ∃ findO : (List (ℕ × ℕ) × List ℕ × OddCertData × ℕ) → ℕ, Computable findO ∧
      ∀ (F : List (ℕ × ℕ)) (SList : List ℕ) (cd : OddCertData) (N : ℕ),
        (∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList) →
        (∀ r ∈ SList, r.Prime ∧ Odd r) →
        oddCertCheck SList cd.1.1 cd.1.2.1 cd.1.2.2.1 cd.1.2.2.2 cd.2.1 cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2 = true →
        let q := findO (F, SList, cd, N)
        q.Prime ∧ Odd q ∧ N < q ∧
        (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
        quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))) cd.1.1 := by
  let Inp := List (ℕ × ℕ) × List ℕ × OddCertData × ℕ
  let cond : Inp → Bool := fun x =>
    listValidF x.1 && listValidS x.2.1 && listDisjointFS x.1 x.2.1 &&
    oddCertCheck x.2.1 x.2.2.1.1.1 x.2.2.1.1.2.1 x.2.2.1.1.2.2.1 x.2.2.1.1.2.2.2
      x.2.2.1.2.1 x.2.2.1.2.2.1 x.2.2.1.2.2.2.1 x.2.2.1.2.2.2.2
  have hcond : Computable cond := by
    have hid : Computable (fun x : Inp => x) := Computable.id
    have hF := comp_fst hid
    have hS := comp_fst (comp_snd hid)
    have hcd := comp_fst (comp_snd (comp_snd hid))
    have h1 := comp_and (comp_and (computable_listValidF.comp hF) (computable_listValidS.comp hS))
      (computable_listDisjointFS.comp hF hS)
    have h2 := computable_oddCertCheck.comp (Computable.pair hS hcd)
    exact (comp_and h1 h2).of_eq fun _ => rfl
  let pred : Inp → ℕ → Bool := fun x code => oddPred x.1 x.2.1 x.2.2.1.1.1 x.2.2.2 code
  have hpred : Computable₂ pred := by
    have hid : Computable (fun q : Inp × ℕ => q) := Computable.id
    have hx := comp_fst hid
    have hF := comp_fst hx
    have hS := comp_fst (comp_snd hx)
    have hp := comp_fst (comp_fst (comp_fst (comp_snd (comp_snd hx))))
    have hN := comp_snd (comp_snd (comp_snd hx))
    exact (computable_oddPred.comp (Computable.pair hF (Computable.pair hS (Computable.pair hp hN))) (comp_snd hid)).to₂
  have hterm : ∀ x, cond x = true → ∃ code, pred x code = true := by
    rintro ⟨F, SList, ⟨⟨p, I_list, Δ, adj⟩, ⟨isCaseA, d_w, num_w, j_iso⟩⟩, N⟩ hc
    simp only [cond, Bool.and_eq_true, listValidF_iff, listValidS_iff, listDisjointFS_iff] at hc
    rcases hc with ⟨⟨⟨hF1, hS⟩, hdisj⟩, hok⟩
    have hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList := fun pr hpr =>
      ⟨(hF1 pr hpr).1, (hF1 pr hpr).2, hdisj pr hpr⟩
    have hFpos : ∀ pr ∈ F, 0 < pr.1 := fun pr hpr => (hF pr hpr).1.pos
    obtain ⟨q, hq, hq_odd, hqN, hqpow, hqsol⟩ :=
      oddCertCheck_sound SList hS F hF p I_list Δ adj isCaseA d_w num_w j_iso hok N
    have hqS_pr : ∀ r ∈ q :: SList, r.Prime := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hrS; exact hq; exact (hS r hrS).1
    have hset_eq : (((q :: SList).toFinset : Set ℕ)) = ({q} ∪ (SList.toFinset : Set ℕ)) := by
      ext r; simp
    rw [← hset_eq] at hqsol
    obtain ⟨solCode, hsol⟩ := (exists_checkSolInList_iff (q :: SList) hqS_pr p).mpr hqsol
    refine ⟨Nat.pair q solCode, ?_⟩
    dsimp [pred, oddPred]
    rw [Nat.unpair_pair]
    simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, checkPowList_iff F hFpos]
    exact ⟨⟨⟨⟨hq, Nat.odd_iff.mp hq_odd⟩, hqN⟩, hqpow⟩, hsol⟩
  obtain ⟨findCode, hcomp, hspec⟩ := computable_guarded_find hcond hpred hterm
  refine ⟨fun x => (findCode x).unpair.1,
    comp_fst (Primrec.unpair.to_comp.comp hcomp),
    fun F SList cd N hF hS hok => ?_⟩
  have hFpos : ∀ pr ∈ F, 0 < pr.1 := fun pr hpr => (hF pr hpr).1.pos
  have hc : cond (F, SList, cd, N) = true := by
    simp only [cond, Bool.and_eq_true, listValidF_iff, listValidS_iff, listDisjointFS_iff]
    exact ⟨⟨⟨fun pr hpr => ⟨(hF pr hpr).1, (hF pr hpr).2.1⟩, hS⟩, fun pr hpr => (hF pr hpr).2.2⟩, hok⟩
  have hs := hspec (F, SList, cd, N) hc
  dsimp [pred, oddPred] at hs
  simp only [Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, checkPowList_iff F hFpos] at hs
  rcases hs with ⟨⟨⟨⟨hq, hq_odd⟩, hqN⟩, hqpow⟩, hsol⟩
  have hqS_pr : ∀ r ∈ (findCode (F, SList, cd, N)).unpair.1 :: SList, r.Prime := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hrS; exact hq; exact (hS r hrS).1
  have hqsol := (exists_checkSolInList_iff _ hqS_pr cd.1.1).mp ⟨_, hsol⟩
  have hset_eq : ((((findCode (F, SList, cd, N)).unpair.1 :: SList).toFinset : Set ℕ)) =
      ({(findCode (F, SList, cd, N)).unpair.1} ∪ (SList.toFinset : Set ℕ)) := by ext r; simp
  rw [hset_eq] at hqsol
  exact ⟨hq, Nat.odd_iff.mpr hq_odd, hqN, hqpow, hqsol⟩

end TotalFinders

section StageConstruction

abbrev StageState := List ℕ × List ℕ × ℕ

noncomputable def buildF (W_at : ℕ → ℕ → Bool) (s : ℕ) (bList : List ℕ) : List (ℕ × ℕ) :=
  (List.range (s + 1)).filterMap (fun i =>
    if W_at s i then none else some (bList[i]?.getD 0, Nat.nth Nat.Prime (i + 1)))

lemma computable_buildF {W_at : ℕ → ℕ → Bool} (hW : Computable₂ W_at) :
    Computable₂ (buildF W_at) := by
  let recF : (ℕ × List ℕ) → ℕ → List (ℕ × ℕ) := fun sb n =>
    Nat.rec ([] : List (ℕ × ℕ)) (fun i acc =>
      if W_at sb.1 i then acc else acc ++ [(sb.2[i]?.getD 0, Nat.nth Nat.Prime (i + 1))]) n
  have hrec : Computable₂ recF := by
    have hstep : Computable₂ (fun (q : (ℕ × List ℕ) × ℕ) (p : ℕ × List (ℕ × ℕ)) =>
        if W_at q.1.1 p.1 then p.2 else p.2 ++ [(q.1.2[p.1]?.getD 0, Nat.nth Nat.Prime (p.1 + 1))]) := by
      let Inp := ((ℕ × List ℕ) × ℕ) × (ℕ × List (ℕ × ℕ))
      have hx : Computable (fun x : Inp => x) := Computable.id
      have hs := comp_fst (comp_fst (comp_fst hx))
      have hbL := comp_snd (comp_fst (comp_fst hx))
      have hi := comp_fst (comp_snd hx)
      have hacc := comp_snd (comp_snd hx)
      have hc := hW.comp hs hi
      have hb := computable_list_getD_nat.comp (Computable.pair hbL hi)
      have hl := computable_nthPrime.comp (comp_nat_add hi (Computable.const 1))
      have hsing := Primrec.list_cons.to_comp.comp (Computable.pair hb hl) (Computable.const ([] : List (ℕ × ℕ)))
      have happ := Primrec.list_append.to_comp.comp hacc hsing
      exact (Computable.cond hc hacc happ).to₂.of_eq fun ⟨⟨⟨s, bL⟩, _⟩, i, acc⟩ => by
        dsimp only; cases W_at s i <;> rfl
    refine (Computable.nat_rec Computable.snd (Computable.const ([] : List (ℕ × ℕ))) hstep).of_eq ?_
    rintro ⟨sb, n⟩
    induction n with
    | zero => rfl
    | succ k ih => dsimp [recF] at ih ⊢
  refine (hrec.comp Computable.id (comp_nat_add (comp_fst Computable.id) (Computable.const 1))).to₂.of_eq ?_
  rintro ⟨s, bList⟩
  have hgen : ∀ n : ℕ, recF (s, bList) n =
      (List.range n).filterMap (fun i =>
        if W_at s i then none else some (bList[i]?.getD 0, Nat.nth Nat.Prime (i + 1))) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      dsimp [recF] at ih ⊢
      rw [List.range_succ, List.filterMap_append, ← ih]
      by_cases h : W_at s k = true <;> simp [h]
  exact hgen (s + 1)

lemma mem_buildF_iff (W_at : ℕ → ℕ → Bool) (s : ℕ) (bList : List ℕ) (pr : ℕ × ℕ) :
    pr ∈ buildF W_at s bList ↔
      ∃ i ≤ s, W_at s i = false ∧ pr = (bList[i]?.getD 0, Nat.nth Nat.Prime (i + 1)) := by
  unfold buildF
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hopt⟩
    rw [List.mem_range] at hi
    by_cases hw : W_at s i = true
    · simp [hw] at hopt
    · have hwf : W_at s i = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopt
      exact ⟨i, Nat.lt_succ_iff.mp hi, hwf, hopt.symm⟩
  · rintro ⟨i, hi, hwf, rfl⟩
    refine ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
    simp [hwf]

lemma nthPrime_succ_prime_odd (i : ℕ) :
    (Nat.nth Nat.Prime (i + 1)).Prime ∧ Odd (Nat.nth Nat.Prime (i + 1)) := by
  have hpr : (Nat.nth Nat.Prime (i + 1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (i + 1)
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hgt : 2 < Nat.nth Nat.Prime (i + 1) := by
    rw [← h0]; exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i)
  exact ⟨hpr, hpr.odd_of_ne_two (by omega)⟩

lemma exists_large_encode_pair {α : Type*} [Encodable α] (x : α) (B : ℕ) :
    ∃ d : ℕ, B < Encodable.encode (x, d) := by
  have hinj : Function.Injective (fun d : ℕ => Encodable.encode (x, d)) := fun d₁ d₂ h =>
    congrArg Prod.snd (Encodable.encode_injective h)
  have hinf : (Set.range (fun d : ℕ => Encodable.encode (x, d))).Infinite :=
    Set.infinite_range_of_injective hinj
  obtain ⟨k, ⟨d, rfl⟩, hk⟩ := Set.infinite_iff_exists_gt.mp hinf B
  exact ⟨d, hk⟩

/-- Main unified stage construction theorem. -/
theorem exists_stage_construction {W : ℕ → Prop} (hW : REPred W) :
    ∃ (S : Set ℕ) (inS : ℕ → Bool) (b : ℕ → ℕ),
      (∀ q, inS q = true ↔ q ∈ S) ∧
      Computable inS ∧
      S.Infinite ∧
      (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧
      Computable b ∧
      StrictMono b ∧
      (∀ i, Nat.Prime (b i) ∧ Odd (b i) ∧ b i ∉ S) ∧
      (∀ i, ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2) ∧
      (∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i))) ∧
      (∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
        (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
        Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)}) ∧
      (∀ (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
          (isCaseA : Bool) (d_w : ℕ) (num_w : List ℤ) (j_iso : ℕ),
        ¬ quadSplit p →
        certValidBool p I_list Δ adj = true →
        ((isCaseA = true ∧ certN p I_list Δ adj ≠ 0 ∧ 0 < d_w ∧ num_w.length = p.1 ∧
            quadEvalHomInt p (d_w : ℤ) num_w = 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs) →
              existsModSol p (q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs +
                padicValComp q (certN p I_list Δ adj).natAbs) + 1)) = true) ∨
         (isCaseA = false ∧ 3 ≤ I_list.length ∧ certN p I_list Δ adj = 0 ∧
            num_w.length = p.1 ∧ j_iso < p.1 ∧
            certMatQList p num_w = 0 ∧ certGradList p num_w j_iso ≠ 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs) →
              existsModSol p (q ^ (4 * padicValComp q (certGradList p num_w j_iso).natAbs + 1)) = true)) →
        quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' S)) p) := by
  obtain ⟨W_at, hW_comp, hW_mono, hW_iff⟩ := exists_re_approx hW
  obtain ⟨findK, hfindK_comp, hfindK_spec⟩ := exists_kummerFinder
  obtain ⟨findE, hfindE_comp, hfindE_spec⟩ := exists_evenFinder
  obtain ⟨findO, hfindO_comp, hfindO_spec⟩ := exists_oddFinder
  let b0 : ℕ := findK (Nat.nth Nat.Prime 1, [], 2)
  let initState : StageState := ([b0], [], b0)
  let stepState : ℕ → StageState → StageState := fun s st =>
    let bList := st.1
    let SList := st.2.1
    let maxP := st.2.2
    let F := buildF W_at s bList
    let k := s / 2
    let nextS_max : List ℕ × ℕ :=
      if HMod.hMod s 2 = 0 then
        match Encodable.decode (α := (ℕ × ℤ) × ℕ) k with
        | some ((m, a), _) =>
          if evenCond F m a then
            let q := findE (F, m, a, maxP)
            (q :: SList, q)
          else (SList, maxP)
        | none => (SList, maxP)
      else
        match Encodable.decode (α := OddCertData × ℕ) k with
        | some (cd, _) =>
          if oddCertCheck SList cd.1.1 cd.1.2.1 cd.1.2.2.1 cd.1.2.2.2
              cd.2.1 cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2 then
            let q := findO (F, SList, cd, maxP)
            (q :: SList, q)
          else (SList, maxP)
        | none => (SList, maxP)
    let b_next := findK (Nat.nth Nat.Prime (s + 2), nextS_max.1, nextS_max.2)
    (bList ++ [b_next], nextS_max.1, b_next)
  have hstep_comp : Computable₂ stepState := by
    let Inp := ℕ × StageState
    have hid : Computable (fun x : Inp => x) := Computable.id
    have hs := comp_fst hid
    have hbL := comp_fst (comp_snd hid)
    have hSL := comp_fst (comp_snd (comp_snd hid))
    have hmax := comp_snd (comp_snd (comp_snd hid))
    have hF := (computable_buildF hW_comp).comp hs hbL
    have hk := comp_nat_div hs (Computable.const 2)
    have hdef := Computable.pair hSL hmax
    have hevenBranch : Computable (fun x : Inp =>
        match Encodable.decode (α := (ℕ × ℤ) × ℕ) (x.1 / 2) with
        | some ((m, a), _) =>
          if evenCond (buildF W_at x.1 x.2.1) m a then
            let q := findE (buildF W_at x.1 x.2.1, m, a, x.2.2.2)
            (q :: x.2.2.1, q)
          else (x.2.2.1, x.2.2.2)
        | none => (x.2.2.1, x.2.2.2)) := by
      have hdec := Primrec.decode (α := (ℕ × ℤ) × ℕ).to_comp.comp hk
      have hsome : Computable₂ (fun (x : Inp) (d : (ℕ × ℤ) × ℕ) =>
          if evenCond (buildF W_at x.1 x.2.1) d.1.1 d.1.2 then
            let q := findE (buildF W_at x.1 x.2.1, d.1.1, d.1.2, x.2.2.2)
            (q :: x.2.2.1, q)
          else (x.2.2.1, x.2.2.2)) := by
        let Inp2 := Inp × ((ℕ × ℤ) × ℕ)
        have hy : Computable (fun y : Inp2 => y) := Computable.id
        have hx := comp_fst hy
        have hFx := hF.comp hx
        have hm := comp_fst (comp_fst (comp_snd hy))
        have ha := comp_snd (comp_fst (comp_snd hy))
        have hcond := computable_evenCond.comp (Computable.pair hFx (Computable.pair hm ha))
        have hq := hfindE_comp.comp (Computable.pair hFx (Computable.pair hm (Computable.pair ha (hmax.comp hx))))
        have hres := Computable.pair (Primrec.list_cons.to_comp.comp hq (hSL.comp hx)) hq
        exact (Computable.cond hcond hres (hdef.comp hx)).to₂.of_eq fun ⟨x, ⟨m, a⟩, _⟩ => by
          dsimp only; cases evenCond (buildF W_at x.1 x.2.1) m a <;> rfl
      refine (Computable.option_casesOn hdec hdef hsome).of_eq ?_
      intro x; dsimp only; cases Encodable.decode (α := (ℕ × ℤ) × ℕ) (x.1 / 2) with
      | none => rfl
      | some d => rcases d with ⟨⟨m, a⟩, _⟩; rfl
    have hoddBranch : Computable (fun x : Inp =>
        match Encodable.decode (α := OddCertData × ℕ) (x.1 / 2) with
        | some (cd, _) =>
          if oddCertCheck x.2.2.1 cd.1.1 cd.1.2.1 cd.1.2.2.1 cd.1.2.2.2
              cd.2.1 cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2 then
            let q := findO (buildF W_at x.1 x.2.1, x.2.2.1, cd, x.2.2.2)
            (q :: x.2.2.1, q)
          else (x.2.2.1, x.2.2.2)
        | none => (x.2.2.1, x.2.2.2)) := by
      have hdec := Primrec.decode (α := OddCertData × ℕ).to_comp.comp hk
      have hsome : Computable₂ (fun (x : Inp) (d : OddCertData × ℕ) =>
          if oddCertCheck x.2.2.1 d.1.1.1 d.1.1.2.1 d.1.1.2.2.1 d.1.1.2.2.2
              d.1.2.1 d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 then
            let q := findO (buildF W_at x.1 x.2.1, x.2.2.1, d.1, x.2.2.2)
            (q :: x.2.2.1, q)
          else (x.2.2.1, x.2.2.2)) := by
        let Inp2 := Inp × (OddCertData × ℕ)
        have hy : Computable (fun y : Inp2 => y) := Computable.id
        have hx := comp_fst hy
        have hcd := comp_fst (comp_snd hy)
        have hcond := computable_oddCertCheck.comp (Computable.pair (hSL.comp hx) hcd)
        have hq := hfindO_comp.comp (Computable.pair (hF.comp hx)
          (Computable.pair (hSL.comp hx) (Computable.pair hcd (hmax.comp hx))))
        have hres := Computable.pair (Primrec.list_cons.to_comp.comp hq (hSL.comp hx)) hq
        exact (Computable.cond hcond hres (hdef.comp hx)).to₂.of_eq fun ⟨x, cd, _⟩ => by
          dsimp only
          cases oddCertCheck x.2.2.1 cd.1.1 cd.1.2.1 cd.1.2.2.1 cd.1.2.2.2
            cd.2.1 cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2 <;> rfl
      refine (Computable.option_casesOn hdec hdef hsome).of_eq ?_
      intro x; dsimp only; cases Encodable.decode (α := OddCertData × ℕ) (x.1 / 2) with
      | none => rfl
      | some d => rcases d with ⟨cd, _⟩; rfl
    have hnextSM := Computable.cond
      (comp_eq_nat (comp_nat_mod hs (Computable.const 2)) (Computable.const 0)) hevenBranch hoddBranch
    have hl := computable_nthPrime.comp (comp_nat_add hs (Computable.const 2))
    have hbnext := hfindK_comp.comp (Computable.pair hl hnextSM)
    have hbL' := Primrec.list_append.to_comp.comp hbL
      (Primrec.list_cons.to_comp.comp hbnext (Computable.const ([] : List ℕ)))
    exact (Computable.pair hbL' (Computable.pair (comp_fst hnextSM) hbnext)).to₂.of_eq fun ⟨s, st⟩ => by
      dsimp only [stepState]
      by_cases h : HMod.hMod s 2 = 0 <;> simp [h]
  let st : ℕ → StageState := fun s => Nat.rec initState stepState s
  have hst_comp : Computable st := by
    refine (Computable.nat_rec Computable.id (Computable.const initState)
      (hstep_comp.comp (comp_fst (comp_snd Computable.id)) (comp_snd (comp_snd Computable.id))).to₂).of_eq ?_
    intro s; induction s with
    | zero => rfl
    | succ k ih => dsimp [st] at ih ⊢
  have hinv : ∀ s : ℕ,
      (st s).1.length = s + 1 ∧
      (∀ i ≤ s, ((st s).1[i]?.getD 0).Prime ∧ Odd ((st s).1[i]?.getD 0)) ∧
      (∀ q ∈ (st s).2.1, q.Prime ∧ Odd q ∧ q ≤ (st s).2.2) ∧
      (∀ i < s, (st s).1[i]?.getD 0 < (st s).1[i + 1]?.getD 0) ∧
      (st s).2.2 = (st s).1[s]?.getD 0 ∧
      s + 2 < (st s).2.2 ∧
      (∀ i ≤ s, ¬ ∃ x : ZMod ((st s).1[i]?.getD 0), x ^ (Nat.nth Nat.Prime (i + 1)) = 2) ∧
      (∀ i ≤ s, ∀ q ∈ (st s).2.1, ¬ W i → ∃ x : ZMod ((st s).1[i]?.getD 0),
        x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod ((st s).1[i]?.getD 0))) ∧
      (∀ i ≤ s, (st s).1[i]?.getD 0 ∉ (st s).2.1) := by
    intro s; induction s with
    | zero =>
      have h0 := hfindK_spec (Nat.nth Nat.Prime 1) [] 2
        (nthPrime_succ_prime_odd 0).1 (nthPrime_succ_prime_odd 0).2 (by simp)
      dsimp only [st, initState, b0] at h0 ⊢
      refine ⟨rfl, ?_, by simp, by omega, rfl, h0.2.1, ?_, by simp, by simp⟩
      · intro i hi; have : i = 0 := by omega
        subst this; exact ⟨h0.1, h0.1.odd_of_ne_two (by omega)⟩
      · intro i hi; have : i = 0 := by omega
        subst this; exact h0.2.2.2.1
    | succ s ih =>
      rcases ih with ⟨hlen, hbpr, hSinv, hbmono, hmax_eq, hmax_gt, hno2, hpow, hbnotS⟩
      have hF_valid : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 := by
        intro pr hpr
        obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
        exact ⟨(hbpr i hi).1, (nthPrime_succ_prime_odd i).2⟩
      have hF_validO : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ (st s).2.1 := by
        intro pr hpr
        obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
        exact ⟨(hbpr i hi).1, (nthPrime_succ_prime_odd i).2, hbnotS i hi⟩
      have hS_valid : ∀ q ∈ (st s).2.1, q.Prime ∧ Odd q := fun q hq => ⟨(hSinv q hq).1, (hSinv q hq).2.1⟩
      let nextS_max : List ℕ × ℕ :=
        if HMod.hMod s 2 = 0 then
          match Encodable.decode (α := (ℕ × ℤ) × ℕ) (s / 2) with
          | some ((m, a), _) =>
            if evenCond (buildF W_at s (st s).1) m a then
              let q := findE (buildF W_at s (st s).1, m, a, (st s).2.2)
              (q :: (st s).2.1, q)
            else ((st s).2.1, (st s).2.2)
          | none => ((st s).2.1, (st s).2.2)
        else
          match Encodable.decode (α := OddCertData × ℕ) (s / 2) with
          | some (cd, _) =>
            if oddCertCheck (st s).2.1 cd.1.1 cd.1.2.1 cd.1.2.2.1 cd.1.2.2.2
                cd.2.1 cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2 then
              let q := findO (buildF W_at s (st s).1, (st s).2.1, cd, (st s).2.2)
              (q :: (st s).2.1, q)
            else ((st s).2.1, (st s).2.2)
          | none => ((st s).2.1, (st s).2.2)
      have hnext :
          (∀ q ∈ nextS_max.1, q.Prime ∧ Odd q ∧ q ≤ nextS_max.2) ∧
          (st s).2.2 ≤ nextS_max.2 ∧
          (∀ i ≤ s, ∀ q ∈ nextS_max.1, ¬ W i → ∃ x : ZMod ((st s).1[i]?.getD 0),
            x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod ((st s).1[i]?.getD 0))) ∧
          (∀ i ≤ s, (st s).1[i]?.getD 0 ∉ nextS_max.1) := by
        have htriv :
            (∀ q ∈ (st s).2.1, q.Prime ∧ Odd q ∧ q ≤ (st s).2.2) ∧
            (st s).2.2 ≤ (st s).2.2 ∧
            (∀ i ≤ s, ∀ q ∈ (st s).2.1, ¬ W i → ∃ x : ZMod ((st s).1[i]?.getD 0),
              x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod ((st s).1[i]?.getD 0))) ∧
            (∀ i ≤ s, (st s).1[i]?.getD 0 ∉ (st s).2.1) :=
          ⟨hSinv, le_refl _, hpow, hbnotS⟩
        have hadd : ∀ q : ℕ, q.Prime → Odd q → (st s).2.2 < q →
            (∀ pr ∈ buildF W_at s (st s).1, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) →
            (∀ r ∈ q :: (st s).2.1, r.Prime ∧ Odd r ∧ r ≤ q) ∧
            (st s).2.2 ≤ q ∧
            (∀ i ≤ s, ∀ r ∈ q :: (st s).2.1, ¬ W i → ∃ x : ZMod ((st s).1[i]?.getD 0),
              x ^ (Nat.nth Nat.Prime (i + 1)) = (r : ZMod ((st s).1[i]?.getD 0))) ∧
            (∀ i ≤ s, (st s).1[i]?.getD 0 ∉ q :: (st s).2.1) := by
          intro q hq hq_odd hq_gt hq_pow
          refine ⟨fun r hr => ?_, le_of_lt hq_gt, fun i hi r hr hWi => ?_, fun i hi hmem => ?_⟩
          · rcases List.mem_cons.mp hr with rfl | hrS
            · exact ⟨hq, hq_odd, le_refl _⟩
            · exact ⟨(hSinv r hrS).1, (hSinv r hrS).2.1, le_trans (hSinv r hrS).2.2 (le_of_lt hq_gt)⟩
          · rcases List.mem_cons.mp hr with rfl | hrS
            · have hwf : W_at s i = false := Bool.eq_false_iff.mpr fun ht => hWi ((hW_iff i).mpr ⟨s, ht⟩)
              exact hq_pow _ ((mem_buildF_iff W_at s (st s).1 _).mpr ⟨i, hi, hwf, rfl⟩)
            · exact hpow i hi r hrS hWi
          · rcases List.mem_cons.mp hmem with hEq | hrS
            · have hle : (st s).1[i]?.getD 0 ≤ (st s).2.2 := by
                rw [hmax_eq]
                have hmono_le : ∀ a b, a ≤ b → b ≤ s → (st s).1[a]?.getD 0 ≤ (st s).1[b]?.getD 0 := by
                  intro a b hab hb; induction b with
                  | zero =>
                    have ha0 : a = 0 := by omega
                    rw [ha0]
                  | succ b' ihb =>
                    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
                    · exact le_refl _
                    · exact le_trans (ihb (Nat.le_of_lt_succ hlt) (by omega)) (le_of_lt (hbmono b' (by omega)))
                exact hmono_le i s hi (le_refl _)
              omega
            · exact hbnotS i hi hrS
        dsimp only [nextS_max]
        split_ifs with hev
        · cases hdec : Encodable.decode (α := (ℕ × ℤ) × ℕ) (s / 2) with
          | none => exact htriv
          | some d =>
            rcases d with ⟨⟨m, a⟩, _⟩
            dsimp only
            split_ifs with hc
            · have hs := hfindE_spec _ m a (st s).2.2 hF_valid hc
              exact hadd _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2
            · exact htriv
        · cases hdec : Encodable.decode (α := OddCertData × ℕ) (s / 2) with
          | none => exact htriv
          | some d =>
            rcases d with ⟨cd, _⟩
            dsimp only
            split_ifs with hc
            · have hs := hfindO_spec _ (st s).2.1 cd (st s).2.2 hF_validO hS_valid hc
              exact hadd _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
            · exact htriv
      rcases hnext with ⟨hS'_inv, hmax_le, hpow', hbnotS'⟩
      let b_next := findK (Nat.nth Nat.Prime (s + 2), nextS_max.1, nextS_max.2)
      have hbK := hfindK_spec (Nat.nth Nat.Prime (s + 2)) nextS_max.1 nextS_max.2
        (nthPrime_succ_prime_odd (s + 1)).1 (nthPrime_succ_prime_odd (s + 1)).2
        (fun q hq => ⟨(hS'_inv q hq).1, (hS'_inv q hq).2.1⟩)
      have hst_eq : st (s + 1) = ((st s).1 ++ [b_next], nextS_max.1, b_next) := rfl
      have hget_lt : ∀ i ≤ s, ((st s).1 ++ [b_next])[i]?.getD 0 = (st s).1[i]?.getD 0 := fun i hi => by
        rw [List.getElem?_append_left (by omega)]
      have hget_last : ((st s).1 ++ [b_next])[s + 1]?.getD 0 = b_next := by
        rw [List.getElem?_append_right (by omega), hlen]; simp
      rw [hst_eq]
      refine ⟨by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hget_last]; exact ⟨hbK.1, hbK.1.odd_of_ne_two (by omega)⟩
        · rw [hget_lt i (Nat.le_of_lt_succ hlt)]; exact hbpr i (Nat.le_of_lt_succ hlt)
      · intro q hq
        exact ⟨(hS'_inv q hq).1, (hS'_inv q hq).2.1, le_trans (hS'_inv q hq).2.2 (le_of_lt hbK.2.1)⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi_eq | hlt
        · rw [hi_eq, hget_lt s (le_refl s), hget_last, ← hmax_eq]; exact lt_of_le_of_lt hmax_le hbK.2.1
        · rw [hget_lt i (le_of_lt hlt), hget_lt (i + 1) (Nat.succ_le_of_lt hlt)]; exact hbmono i hlt
      · exact hget_last.symm
      · dsimp only; have h1 := hbK.2.1; omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hget_last]; exact hbK.2.2.2.1
        · rw [hget_lt i (Nat.le_of_lt_succ hlt)]; exact hno2 i (Nat.le_of_lt_succ hlt)
      · intro i hi q hq hWi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hget_last]; exact hbK.2.2.2.2 q hq
        · rw [hget_lt i (Nat.le_of_lt_succ hlt)]; exact hpow' i (Nat.le_of_lt_succ hlt) q hq hWi
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hget_last]; intro hmem; have := (hS'_inv b_next hmem).2.2; have := hbK.2.1; omega
        · rw [hget_lt i (Nat.le_of_lt_succ hlt)]; exact hbnotS' i (Nat.le_of_lt_succ hlt)
  have hb_stable : ∀ s t i, i ≤ s → s ≤ t → (st t).1[i]?.getD 0 = (st s).1[i]?.getD 0 := by
    intro s t i his hst
    induction hst with
    | refl => rfl
    | @step m hsm ih =>
      rw [← ih]
      change ((st m).1 ++ [_])[i]?.getD 0 = (st m).1[i]?.getD 0
      have hm_len : (st m).1.length = m + 1 := (hinv m).1
      have hle_im : i ≤ m := le_trans his hsm
      rw [List.getElem?_append_left (by omega)]
  have hS_mono : ∀ s t q, s ≤ t → q ∈ (st s).2.1 → q ∈ (st t).2.1 := by
    intro s t q hst hq
    induction hst with
    | refl => exact hq
    | @step m hsm ih =>
      change q ∈ (stepState m (st m)).2.1
      dsimp only [stepState]
      split_ifs
      · cases Encodable.decode (α := (ℕ × ℤ) × ℕ) (m / 2) with
        | none => exact ih
        | some d => rcases d with ⟨⟨_, _⟩, _⟩; dsimp only; split_ifs; exact List.mem_cons_of_mem _ ih; exact ih
      · cases Encodable.decode (α := OddCertData × ℕ) (m / 2) with
        | none => exact ih
        | some d => rcases d with ⟨_, _⟩; dsimp only; split_ifs; exact List.mem_cons_of_mem _ ih; exact ih
  have hS_bound : ∀ s q, q ∈ (st s).2.1 → q ∈ (st q).2.1 := by
    intro s q hq
    induction s with
    | zero => simp [st, initState] at hq
    | succ s ih =>
      by_cases hprev : q ∈ (st s).2.1
      · exact ih hprev
      · have hq_gt : (st s).2.2 < q := by
          change q ∈ (stepState s (st s)).2.1 at hq
          have hF_v : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 := fun pr hpr => by
            obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
            exact ⟨((hinv s).2.1 i hi).1, (nthPrime_succ_prime_odd i).2⟩
          have hF_vO : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ (st s).2.1 := fun pr hpr => by
            obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
            exact ⟨((hinv s).2.1 i hi).1, (nthPrime_succ_prime_odd i).2, (hinv s).2.2.2.2.2.2.2.2 i hi⟩
          have hS_v : ∀ r ∈ (st s).2.1, r.Prime ∧ Odd r := fun r hr =>
            ⟨((hinv s).2.2.1 r hr).1, ((hinv s).2.2.1 r hr).2.1⟩
          dsimp only [stepState] at hq
          split_ifs at hq
          · cases hd : Encodable.decode (α := (ℕ × ℤ) × ℕ) (s / 2) with
            | none => rw [hd] at hq; exact absurd hq hprev
            | some d =>
              rw [hd] at hq; rcases d with ⟨⟨m, a⟩, _⟩; dsimp only at hq
              split_ifs at hq with hc
              · rcases List.mem_cons.mp hq with rfl | hmem
                · exact (hfindE_spec _ m a (st s).2.2 hF_v hc).2.2.1
                · exact absurd hmem hprev
              · exact absurd hq hprev
          · cases hd : Encodable.decode (α := OddCertData × ℕ) (s / 2) with
            | none => rw [hd] at hq; exact absurd hq hprev
            | some d =>
              rw [hd] at hq; rcases d with ⟨cd, _⟩; dsimp only at hq
              split_ifs at hq with hc
              · rcases List.mem_cons.mp hq with rfl | hmem
                · exact (hfindO_spec _ (st s).2.1 cd (st s).2.2 hF_vO hS_v hc).2.2.1
                · exact absurd hmem hprev
              · exact absurd hq hprev
        have hs_le : s + 1 ≤ q := by have := (hinv s).2.2.2.2.2.1; omega
        exact hS_mono (s + 1) q q hs_le hq
  let inS : ℕ → Bool := fun q => (st q).2.1.contains q
  let S : Set ℕ := {q : ℕ | inS q = true}
  let b : ℕ → ℕ := fun i => (st i).2.2
  have hinS_mem : ∀ q, q ∈ S ↔ ∃ s, q ∈ (st s).2.1 := fun q => by
    simp only [S, Set.mem_setOf_eq, inS, List.contains_iff_mem]
    exact ⟨fun h => ⟨q, h⟩, fun ⟨s, hs⟩ => hS_bound s q hs⟩
  have hb_eq : ∀ s i, i ≤ s → (st s).1[i]?.getD 0 = b i := fun s i hi => by
    dsimp [b]; rw [(hinv i).2.2.2.2.1]; exact hb_stable i s i (le_refl i) hi
  have hinS_comp : Computable inS :=
    computable_list_contains_nat.comp (comp_fst (comp_snd hst_comp)) Computable.id
  have hb_comp : Computable b := comp_snd (comp_snd hst_comp)
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun i => by
    rw [← hb_eq (i + 1) i (Nat.le_succ i), ← hb_eq (i + 1) (i + 1) (le_refl _)]
    exact (hinv (i + 1)).2.2.2.1 i (Nat.lt_succ_self i)
  have hS_pr : ∀ q ∈ S, Nat.Prime q ∧ Odd q := fun q hq => by
    obtain ⟨s, hs⟩ := (hinS_mem q).mp hq
    exact ⟨((hinv s).2.2.1 q hs).1, ((hinv s).2.2.1 q hs).2.1⟩
  have hb_pr : ∀ i, Nat.Prime (b i) ∧ Odd (b i) ∧ b i ∉ S := fun i => by
    have h1 := (hinv i).2.1 i (le_refl i)
    rw [hb_eq i i (le_refl i)] at h1
    refine ⟨h1.1, h1.2, fun hmem => ?_⟩
    obtain ⟨s, hs⟩ := (hinS_mem (b i)).mp hmem
    let t := max i s
    have h1' : (st t).1[i]?.getD 0 = b i := hb_eq t i (le_max_left i s)
    have h2' : b i ∈ (st t).2.1 := hS_mono s t (b i) (le_max_right i s) hs
    exact (hinv t).2.2.2.2.2.2.2.2 i (le_max_left i s) (h1'.symm ▸ h2')
  have hb_no2 : ∀ i, ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2 := fun i => by
    have h := (hinv i).2.2.2.2.2.2.1 i (le_refl i)
    rwa [hb_eq i i (le_refl i)] at h
  have hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)) := by
    intro q hq i hWi
    obtain ⟨s, hs⟩ := (hinS_mem q).mp hq
    let t := max i s
    have h := (hinv t).2.2.2.2.2.2.2.1 i (le_max_left i s) q (hS_mono s t q (le_max_right i s) hs) hWi
    rwa [hb_eq t i (le_max_left i s)] at h
  have hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)} := by
    intro m hm a hcop hcompat
    have hex_s0 : ∃ s₀ : ℕ, ∀ i ≤ m, W i → W_at s₀ i = true := by
      have hgen : ∀ n : ℕ, ∃ s₀ : ℕ, ∀ i ≤ n, W i → W_at s₀ i = true := by
        intro n; induction n with
        | zero =>
          by_cases h0 : W 0
          · obtain ⟨s0, hs0⟩ := (hW_iff 0).mp h0
            refine ⟨s0, fun i hi _ => ?_⟩
            have hi0 : i = 0 := by omega
            rw [hi0]; exact hs0
          · refine ⟨0, fun i hi hWi => ?_⟩
            have hi0 : i = 0 := by omega
            rw [hi0] at hWi; exact absurd hWi h0
        | succ n ih =>
          obtain ⟨s1, hs1⟩ := ih
          by_cases hn : W (n + 1)
          · obtain ⟨s2, hs2⟩ := (hW_iff (n + 1)).mp hn
            refine ⟨max s1 s2, fun i hi hWi => ?_⟩
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · exact hW_mono s2 (max s1 s2) (n + 1) (le_max_right _ _) hs2
            · exact hW_mono s1 (max s1 s2) i (le_max_left _ _) (hs1 i (Nat.le_of_lt_succ hlt) hWi)
          · refine ⟨s1, fun i hi hWi => ?_⟩
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · exact absurd hWi hn
            · exact hs1 i (Nat.le_of_lt_succ hlt) hWi
      exact hgen m
    obtain ⟨s₀, hs₀⟩ := hex_s0
    rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨dummy, hdummy⟩ := exists_large_encode_pair (m, a) (max s₀ B)
    let k : ℕ := Encodable.encode ((m, a), dummy)
    let s : ℕ := 2 * k
    have hs_ge_s0 : s₀ ≤ s := by omega
    have hs_gt_B : B < s := by omega
    have hF_v : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 := fun pr hpr => by
      obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
      exact ⟨((hinv s).2.1 i hi).1, (nthPrime_succ_prime_odd i).2⟩
    have hF_pos : ∀ pr ∈ buildF W_at s (st s).1, 0 < pr.1 := fun pr hpr => (hF_v pr hpr).1.pos
    have hev_cond : evenCond (buildF W_at s (st s).1) m a = true := by
      rw [evenCond_iff _ hF_pos]
      refine ⟨hm, hcop, fun pr hpr hdvd => ?_⟩
      obtain ⟨i, hi, hwf, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
      rw [hb_eq s i hi] at hdvd ⊢
      have hi_le_m : i ≤ m := by
        have hbi_le : b i ≤ m := Nat.le_of_dvd hm hdvd
        have hbi_gt : i + 2 < b i := (hinv i).2.2.2.2.2.1
        omega
      have hnWi : ¬ W i := fun hWi => by
        have ht := hW_mono s₀ s i hs_ge_s0 (hs₀ i hi_le_m hWi)
        rw [ht] at hwf; cases hwf
      exact hcompat i hnWi hdvd
    let q : ℕ := findE (buildF W_at s (st s).1, m, a, (st s).2.2)
    have hq_spec := hfindE_spec (buildF W_at s (st s).1) m a (st s).2.2 hF_v hev_cond
    have hq_mem_st : q ∈ (st (s + 1)).2.1 := by
      change q ∈ (stepState s (st s)).2.1
      dsimp only [stepState]
      have hmod0 : HMod.hMod s 2 = 0 := by simp [s]
      have hdiv : s / 2 = k := by omega
      simp only [hmod0, ↓reduceIte, hdiv, k, Encodable.encodek, hev_cond]
      exact List.mem_cons_self
    have hqS : q ∈ S := (hinS_mem q).mpr ⟨s + 1, hq_mem_st⟩
    have hq_gt_B : B < q := by
      have h1 := hq_spec.2.2.1
      have h2 := (hinv s).2.2.2.2.2.1
      omega
    obtain ⟨z, hz⟩ := hq_spec.2.2.2.1
    exact ⟨q, ⟨hqS, ⟨z, by linarith⟩⟩, hq_gt_B⟩
  have hS_inf : S.Infinite := by
    have h1 := hSupplyQ 1 (by norm_num) 1 (by simp) (fun i _ h => absurd h (hb_pr i).1.not_dvd_one)
    refine h1.mono ?_
    rintro q ⟨hqS, _⟩
    exact hqS
  have hOddLift :
      ∀ (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
          (isCaseA : Bool) (d_w : ℕ) (num_w : List ℤ) (j_iso : ℕ),
        ¬ quadSplit p →
        certValidBool p I_list Δ adj = true →
        ((isCaseA = true ∧ certN p I_list Δ adj ≠ 0 ∧ 0 < d_w ∧ num_w.length = p.1 ∧
            quadEvalHomInt p (d_w : ℤ) num_w = 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs) →
              existsModSol p (q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs +
                padicValComp q (certN p I_list Δ adj).natAbs) + 1)) = true) ∨
         (isCaseA = false ∧ 3 ≤ I_list.length ∧ certN p I_list Δ adj = 0 ∧
            num_w.length = p.1 ∧ j_iso < p.1 ∧
            certMatQList p num_w = 0 ∧ certGradList p num_w j_iso ≠ 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs) →
              existsModSol p (q ^ (4 * padicValComp q (certGradList p num_w j_iso).natAbs + 1)) = true)) →
        quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' S)) p := by
    intro p I_list Δ adj isCaseA d_w num_w j_iso hns hcv hcase
    let M₀ : ℕ := if isCaseA then 2 * Δ.natAbs * (certN p I_list Δ adj).natAbs
                  else 2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs
    -- Every q ≤ M₀ with q ∈ S already lies in (st M₀).2.1 (since q ∈ (st q).2.1 ⊆ (st M₀).2.1)!
    let cd : OddCertData := ((p, I_list, Δ, adj), (isCaseA, d_w, num_w, j_iso))
    obtain ⟨dummy, hdummy⟩ := exists_large_encode_pair cd M₀
    let k : ℕ := Encodable.encode (cd, dummy)
    let s : ℕ := 2 * k + 1
    have hM0_le_s : M₀ ≤ s := by omega
    have hq_in_st : ∀ q ≤ M₀, q ∈ S → q ∈ (st s).2.1 := fun q hqM hqS =>
      hS_mono q s q (le_trans hqM hM0_le_s) (List.contains_iff_mem.mp hqS)
    have hF_vO : ∀ pr ∈ buildF W_at s (st s).1, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ (st s).2.1 := fun pr hpr => by
      obtain ⟨i, hi, _, rfl⟩ := (mem_buildF_iff W_at s (st s).1 pr).mp hpr
      exact ⟨((hinv s).2.1 i hi).1, (nthPrime_succ_prime_odd i).2, (hinv s).2.2.2.2.2.2.2.2 i hi⟩
    have hS_v : ∀ r ∈ (st s).2.1, r.Prime ∧ Odd r := fun r hr =>
      ⟨((hinv s).2.2.1 r hr).1, ((hinv s).2.2.1 r hr).2.1⟩
    have hns_bool : (findSplitCode p).isSome = false := by
      rw [(findSplitCode_none_iff p).mpr hns]; rfl
    have hodd_ok : oddCertCheck (st s).2.1 p I_list Δ adj isCaseA d_w num_w j_iso = true := by
      unfold oddCertCheck
      rw [hns_bool, hcv]
      simp only [Bool.not_false, Bool.true_and]
      rcases hcase with ⟨rfl, hNc, hd, hlen, hev, hloc⟩ | ⟨rfl, h3, hNc0, hlen, hj, hmat0, hgne, hloc⟩
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hNc, hd⟩, hlen⟩, hev⟩, ?_⟩
        unfold checkLocalA
        rw [forallBelow_eq_true_iff]
        intro q hqlt
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem, decide_eq_true_eq]
        by_cases hqp : q.Prime
        · by_cases hqS : q ∈ (st s).2.1
          · exact Or.inl (Or.inl (Or.inr hqS))
          · by_cases hqd : q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs)
            · have hqnotS : q ∉ S := fun h => hqS (hq_in_st q (Nat.lt_succ_iff.mp hqlt) h)
              exact Or.inr (hloc q hqp hqnotS hqd)
            · exact Or.inl (Or.inr (fun hm => hqd (Nat.dvd_of_mod_eq_zero hm)))
        · exact Or.inl (Or.inl (Or.inl fun ht => hqp ((isPrimeBool_iff q).mp ht)))
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨⟨h3, hNc0⟩, hlen⟩, hj⟩, hmat0⟩, hgne⟩, ?_⟩
        unfold checkLocalB
        rw [forallBelow_eq_true_iff]
        intro q hqlt
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem, decide_eq_true_eq]
        by_cases hqp : q.Prime
        · by_cases hqS : q ∈ (st s).2.1
          · exact Or.inl (Or.inl (Or.inr hqS))
          · by_cases hqd : q ∣ (2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs)
            · have hqnotS : q ∉ S := fun h => hqS (hq_in_st q (Nat.lt_succ_iff.mp hqlt) h)
              exact Or.inr (hloc q hqp hqnotS hqd)
            · exact Or.inl (Or.inr (fun hm => hqd (Nat.dvd_of_mod_eq_zero hm)))
        · exact Or.inl (Or.inl (Or.inl fun ht => hqp ((isPrimeBool_iff q).mp ht)))
    let q_new : ℕ := findO (buildF W_at s (st s).1, (st s).2.1, cd, (st s).2.2)
    have hq_spec := hfindO_spec (buildF W_at s (st s).1) (st s).2.1 cd (st s).2.2 hF_vO hS_v hodd_ok
    have hq_mem_st : q_new ∈ (st (s + 1)).2.1 := by
      change q_new ∈ (stepState s (st s)).2.1
      dsimp only [stepState]
      have hmod1 : HMod.hMod s 2 ≠ 0 := by omega
      have hdiv : s / 2 = k := by omega
      simp only [hmod1, ↓reduceIte, hdiv, k, Encodable.encodek, cd, hodd_ok]
      exact List.mem_cons_self
    have hsub : ({q_new} ∪ ((st s).2.1.toFinset : Set ℕ)) ⊆ S := by
      intro r hr
      rcases hr with rfl | hrS
      · exact (hinS_mem q_new).mpr ⟨s + 1, hq_mem_st⟩
      · exact (hinS_mem r).mpr ⟨s, by simpa using hrS⟩
    obtain ⟨x, hxR, hxq⟩ := hq_spec.2.2.2.2
    refine ⟨x, fun i => ?_, hxq⟩
    exact Algebra.adjoin_mono (Set.image_mono hsub) (hxR i)
  exact ⟨S, inS, b, fun q => Iff.rfl, hinS_comp, hS_inf, hS_pr, hb_comp, hb_mono, hb_pr, hb_no2, hS_pow, hSupplyQ, hOddLift⟩

end StageConstruction

end PrimeQuadraticDecision
