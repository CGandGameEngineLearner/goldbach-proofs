import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.CompHelpers
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitDegrees

namespace PrimeQuadraticDecision

private lemma nat_mod_eq' (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl
private lemma int_emod_eq' (a b : ℤ) : a.emod b = HMod.hMod a b := rfl

private lemma computable_int_eq : Computable₂ (fun a b : ℤ => decide (a = b)) := by
  refine (computable_eq_bool
    (computable_int_natAbs.comp (computable_int_sub.comp Computable.fst Computable.snd))
    (Computable.const 0)).to₂.of_eq ?_
  rintro ⟨a, b⟩
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr h)
    simp [h, hne]

private lemma computable_int_ne : Computable₂ (fun a b : ℤ => decide (a ≠ b)) := by
  refine (Primrec.not.to_comp.comp computable_int_eq).to₂.of_eq ?_
  rintro ⟨a, b⟩
  by_cases h : a = b <;> simp [h]

private def splitΔNat (p : QuadInput) (i j : ℕ) : ℤ :=
  quadMatNat p i j * quadMatNat p i j - quadMatNat p i i * quadMatNat p j j

private def splitSNat (p : QuadInput) (i j : ℕ) : ℤ :=
  (Nat.sqrt (splitΔNat p i j).natAbs : ℤ)

private lemma computable_splitΔNat :
    Computable (fun q : QuadInput × ℕ × ℕ => splitΔNat q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hγ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfj))
  exact computable_int_sub.comp (computable_int_mul.comp hβ hβ) (computable_int_mul.comp hα hγ)

private lemma computable_splitSNat :
    Computable (fun q : QuadInput × ℕ × ℕ => splitSNat q.1 q.2.1 q.2.2) :=
  primrec_int_ofNat.to_comp.comp
    (Primrec.nat_sqrt.to_comp.comp (computable_int_natAbs.comp computable_splitΔNat))

private lemma splitWitness_D_eq (p : QuadInput) (i j : ℕ) :
    (splitWitnessNat p i j 0).1 =
      cond (decide (quadMatNat p i i ≠ 0))
        (-(quadMatNat p i i + quadMatNat p i i) * splitSNat p i j * splitSNat p i j)
        (quadMatNat p i j) := by
  unfold splitWitnessNat splitSNat splitΔNat
  dsimp only
  by_cases hα0 : quadMatNat p i i ≠ 0
  · simp [hα0]; ring
  · simp [hα0]

private lemma computable_splitWitness_D :
    Computable (fun q : QuadInput × ℕ × ℕ => (splitWitnessNat q.1 q.2.1 q.2.2 0).1) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hs := computable_splitSNat
  have h2α := computable_int_neg.comp (computable_int_add.comp hα hα)
  have hD1 := computable_int_mul.comp (computable_int_mul.comp h2α hs) hs
  have hcond := computable_int_ne.comp hα (Computable.const (0 : ℤ))
  refine (Computable.cond hcond hD1 hβ).of_eq ?_
  rintro ⟨p, i, j⟩
  exact (splitWitness_D_eq p i j).symm

private lemma computable_splitWitness_A :
    Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (splitWitnessNat q.1 q.2.1 q.2.2.1 q.2.2.2).2.1) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hfk : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hpij : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (q.1, q.2.1, q.2.2.1)) :=
    Computable.pair hfp (Computable.pair hfi hfj)
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hMik := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfk))
  have hMjk := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfk))
  have hs := computable_splitSNat.comp hpij
  have hA1 := computable_int_sub.comp
    (computable_int_mul.comp (computable_int_add.comp hβ hs) hMik)
    (computable_int_mul.comp hα hMjk)
  have hcond := computable_int_ne.comp hα (Computable.const (0 : ℤ))
  refine (Computable.cond hcond hA1 hMik).of_eq ?_
  rintro ⟨p, i, j, k⟩
  unfold splitWitnessNat splitSNat splitΔNat
  dsimp only
  split_ifs with hα0 <;> simp [hα0]

private lemma computable_splitWitness_B :
    Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (splitWitnessNat q.1 q.2.1 q.2.2.1 q.2.2.2).2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hfk : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hpij : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (q.1, q.2.1, q.2.2.1)) :=
    Computable.pair hfp (Computable.pair hfi hfj)
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hMik := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfk))
  have hMjk := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfk))
  have hs := computable_splitSNat.comp hpij
  have hB1 := computable_int_sub.comp
    (computable_int_mul.comp (computable_int_sub.comp hβ hs) hMik)
    (computable_int_mul.comp hα hMjk)
  have hcond := computable_int_ne.comp hα (Computable.const (0 : ℤ))
  refine (Computable.cond hcond hB1 hMjk).of_eq ?_
  rintro ⟨p, i, j, k⟩
  unfold splitWitnessNat splitSNat splitΔNat
  dsimp only
  split_ifs with hα0 <;> simp [hα0]

lemma computable_isSplitAtNat :
    Computable (fun q : QuadInput × ℕ × ℕ => isSplitAtNat q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hγ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfj))
  have hΔ := computable_splitΔNat
  have hs := computable_splitSNat
  have hD := computable_splitWitness_D
  have hinner : Computable₂ (fun (q : (QuadInput × ℕ × ℕ) × ℕ) (l : ℕ) =>
      decide ((splitWitnessNat q.1.1 q.1.2.1 q.1.2.2 0).1 * quadMatNat q.1.1 q.2 l =
        (splitWitnessNat q.1.1 q.1.2.1 q.1.2.2 q.2).2.1 * (splitWitnessNat q.1.1 q.1.2.1 q.1.2.2 l).2.2 +
        (splitWitnessNat q.1.1 q.1.2.1 q.1.2.2 l).2.1 * (splitWitnessNat q.1.1 q.1.2.1 q.1.2.2 q.2).2.2)) := by
    have hq : Computable (fun x : ((QuadInput × ℕ × ℕ) × ℕ) × ℕ => x.1.1) :=
      Computable.fst.comp Computable.fst
    have hk : Computable (fun x : ((QuadInput × ℕ × ℕ) × ℕ) × ℕ => x.1.2) :=
      Computable.snd.comp Computable.fst
    have hl : Computable (fun x : ((QuadInput × ℕ × ℕ) × ℕ) × ℕ => x.2) := Computable.snd
    have hDq := hD.comp hq
    have hMkl := computable_quadMatNat.comp
      (Computable.pair (Computable.fst.comp hq) (Computable.pair hk hl))
    have hAk := computable_splitWitness_A.comp
      (Computable.pair (Computable.fst.comp hq)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp hq))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp hq)) hk)))
    have hBk := computable_splitWitness_B.comp
      (Computable.pair (Computable.fst.comp hq)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp hq))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp hq)) hk)))
    have hAl := computable_splitWitness_A.comp
      (Computable.pair (Computable.fst.comp hq)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp hq))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp hq)) hl)))
    have hBl := computable_splitWitness_B.comp
      (Computable.pair (Computable.fst.comp hq)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp hq))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp hq)) hl)))
    have hlhs := computable_int_mul.comp hDq hMkl
    have hrhs := computable_int_add.comp (computable_int_mul.comp hAk hBl) (computable_int_mul.comp hAl hBk)
    exact (computable_int_eq.comp hlhs hrhs).to₂
  have houter : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) =>
      forallBelow (fun l =>
        decide ((splitWitnessNat q.1 q.2.1 q.2.2 0).1 * quadMatNat q.1 k l =
          (splitWitnessNat q.1 q.2.1 q.2.2 k).2.1 * (splitWitnessNat q.1 q.2.1 q.2.2 l).2.2 +
          (splitWitnessNat q.1 q.2.1 q.2.2 l).2.1 * (splitWitnessNat q.1 q.2.1 q.2.2 k).2.2)) q.1.1) :=
    ((computable_forallBelow hinner).comp Computable.id
      (Computable.fst.comp (Computable.fst.comp Computable.fst))).to₂
  have hall := (computable_forallBelow houter).comp Computable.id (Computable.fst.comp Computable.fst)
  have hc1 := computable_int_lt.comp (Computable.const (0 : ℤ)) hΔ
  have hc2 := computable_int_eq.comp (computable_int_mul.comp hs hs) hΔ
  have hc3 := Primrec.or.to_comp.comp
    (computable_int_ne.comp hα (Computable.const (0 : ℤ)))
    (computable_int_eq.comp hγ (Computable.const (0 : ℤ)))
  have hc4 := computable_int_ne.comp hD (Computable.const (0 : ℤ))
  have h12 := Primrec.and.to_comp.comp hc1 hc2
  have h123 := Primrec.and.to_comp.comp h12 hc3
  have h1234 := Primrec.and.to_comp.comp h123 hc4
  refine (Primrec.and.to_comp.comp h1234 hall).of_eq ?_
  rintro ⟨p, i, j⟩
  unfold isSplitAtNat splitSNat splitΔNat
  rfl

lemma computable_findSplitCode : Computable findSplitCode := by
  have hf : Computable₂ (fun (p : QuadInput) (code : ℕ) =>
      isSplitAtNat p (code / p.1) (Nat.mod code p.1)) :=
    (computable_isSplitAtNat.comp
      (Computable.pair Computable.fst
        (Computable.pair
          (Primrec.nat_div.to_comp.comp Computable.snd (Computable.fst.comp Computable.fst))
          (Primrec.nat_mod.to_comp.comp Computable.snd (Computable.fst.comp Computable.fst))))).to₂
  exact (computable_findBelow hf).comp Computable.id
    (Primrec.nat_mul.to_comp.comp Computable.fst Computable.fst)

lemma computable_evalDotNat {α : Type*} [Primcodable α] {f : α → ℕ → ℤ}
    (hf : Computable₂ f) :
    Computable (fun q : α × ℕ × ℕ × ℕ => evalDotNat (f q.1) q.2.1 q.2.2.1 q.2.2.2) := by
  have hstep : Computable₂ (fun (q : α × ℕ × ℕ × ℕ) (st : ℕ × ℤ) =>
      st.2 + f q.1 st.1 * ((Nat.mod (q.2.2.2 / q.2.2.1 ^ st.1) q.2.2.1 : ℕ) : ℤ)) := by
    have hM : Computable (fun x : (α × ℕ × ℕ × ℕ) × (ℕ × ℤ) => x.1.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have hcode : Computable (fun x : (α × ℕ × ℕ × ℕ) × (ℕ × ℤ) => x.1.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have hr : Computable (fun x : (α × ℕ × ℕ × ℕ) × (ℕ × ℤ) => x.2.1) :=
      Computable.fst.comp Computable.snd
    have hacc : Computable (fun x : (α × ℕ × ℕ × ℕ) × (ℕ × ℤ) => x.2.2) :=
      Computable.snd.comp Computable.snd
    have hdig : Computable (fun x : (α × ℕ × ℕ × ℕ) × (ℕ × ℤ) =>
        ((Nat.mod (x.1.2.2.2 / x.1.2.2.1 ^ x.2.1) x.1.2.2.1 : ℕ) : ℤ)) :=
      primrec_int_ofNat.to_comp.comp
        (Primrec.nat_mod.to_comp.comp
          (Primrec.nat_div.to_comp.comp hcode (computable_nat_pow.comp hM hr)) hM)
    exact (computable_int_add.comp hacc
      (computable_int_mul.comp (hf.comp (Computable.fst.comp Computable.fst) hr) hdig)).to₂
  exact (Computable.nat_rec (Computable.fst.comp Computable.snd)
    (Computable.const (0 : ℤ)) hstep).of_eq (fun q => rfl)

def vecGcdNat (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun r acc => Nat.gcd (f r).natAbs acc) n

lemma computable_vecGcdNat {α : Type*} [Primcodable α] {f : α → ℕ → ℤ}
    (hf : Computable₂ f) : Computable₂ (fun (a : α) (n : ℕ) => vecGcdNat (f a) n) := by
  have hstep : Computable₂ (fun (p : α × ℕ) (st : ℕ × ℕ) => Nat.gcd (f p.1 st.1).natAbs st.2) :=
    (computable_nat_gcd.comp
      (computable_int_natAbs.comp (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  exact (Computable.nat_rec Computable.snd (Computable.const 0) hstep).to₂.of_eq (fun _ => rfl)

lemma vecGcdNat_eq_vecGcd (f : ℕ → ℤ) (n : ℕ) :
    vecGcdNat f n = vecGcd (fun r : Fin n => f r.1) := by
  have haux : ∀ (m : ℕ), vecGcdNat f m =
      ((List.range m).map (fun r => (f r).natAbs)).foldr Nat.gcd 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold vecGcdNat
      dsimp only
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
        List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
      have hfold_comm : ∀ (l : List ℕ) (x : ℕ), l.foldr Nat.gcd x = Nat.gcd x (l.foldr Nat.gcd 0) := by
        intro l x
        induction l with
        | nil => simp
        | cons a as ihl =>
          simp only [List.foldr_cons, ihl]
          rw [Nat.gcd_comm a (Nat.gcd x _), Nat.gcd_assoc, Nat.gcd_comm (as.foldr Nat.gcd 0) a]
      rw [hfold_comm]
      exact congrArg (Nat.gcd (f m).natAbs) ih
  rw [haux n]
  unfold vecGcd
  congr 1
  have hmap : (List.finRange n).map (fun r : Fin n => (f r.1).natAbs) =
      ((List.finRange n).map Fin.val).map (fun r => (f r).natAbs) := by
    rw [List.map_map]
    rfl
  have hrange : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hmap, hrange]

def expectedIdxList (b : ℕ → ℕ) (M : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun i acc => if Nat.mod M (b i) = 0 then acc ++ [i] else acc) M

lemma computable_expectedIdxList {b : ℕ → ℕ} (hb : Computable b) :
    Computable (expectedIdxList b) := by
  have hstep : Computable₂ (fun (M : ℕ) (st : ℕ × List ℕ) =>
      cond (decide (Nat.mod M (b st.1) = 0)) (st.2 ++ [st.1]) st.2) :=
    (Computable.cond
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.fst (hb.comp (Computable.fst.comp Computable.snd)))
        (Computable.const 0))
      (Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep).of_eq ?_
  intro M
  have hinv : ∀ k,
      Nat.rec (motive := fun _ => List ℕ) []
        (fun i acc => cond (decide (Nat.mod M (b i) = 0)) (acc ++ [i]) acc) k =
      Nat.rec (motive := fun _ => List ℕ) []
        (fun i acc => if Nat.mod M (b i) = 0 then acc ++ [i] else acc) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only
      rw [ih]
      by_cases h : Nat.mod M (b k) = 0 <;> simp [h]
  exact hinv M

lemma mem_expectedIdxList_iff (b : ℕ → ℕ) (M i : ℕ) :
    i ∈ expectedIdxList b M ↔ i < M ∧ b i ∣ M := by
  have haux : ∀ k,
      i ∈ Nat.rec (motive := fun _ => List ℕ) []
        (fun t acc => if Nat.mod M (b t) = 0 then acc ++ [t] else acc) k ↔ i < k ∧ b i ∣ M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      dsimp only
      split_ifs with hmod
      · rw [List.mem_append, List.mem_singleton, ih]
        constructor
        · rintro (⟨hlt, hd⟩ | heq)
          · exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
          · subst heq; exact ⟨Nat.lt_succ_self i, Nat.dvd_of_mod_eq_zero hmod⟩
        · rintro ⟨hlt, hd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | heq
          · exact Or.inl ⟨h1, hd⟩
          · exact Or.inr heq
      · rw [ih]
        constructor
        · rintro ⟨hlt, hd⟩; exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
        · rintro ⟨hlt, hd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | heq
          · exact ⟨h1, hd⟩
          · subst heq; exact absurd (Nat.mod_eq_zero_of_dvd hd) hmod
  exact haux M

noncomputable def checkUnitResBool (b : ℕ → ℕ) (M : ℕ) (l : List (ℕ × Bool)) (u : ℕ) : Bool :=
  decide (Nat.gcd u M = 1) &&
    forallBelow (fun idx =>
      Option.casesOn (motive := fun _ => Bool) l[idx]? true
        (fun p => p.2 || existsBelow (fun z =>
          decide (Nat.mod (z ^ Nat.nth Nat.Prime (p.1 + 1)) (b p.1) = Nat.mod u (b p.1))) (b p.1)))
      l.length

lemma computable_checkUnitResBool {b : ℕ → ℕ} (hb : Computable b) :
    Computable (fun q : ℕ × List (ℕ × Bool) × ℕ => checkUnitResBool b q.1 q.2.1 q.2.2) := by
  have hinner : Computable₂ (fun (q : (ℕ × List (ℕ × Bool) × ℕ) × (ℕ × Bool)) (z : ℕ) =>
      decide (Nat.mod (z ^ Nat.nth Nat.Prime (q.2.1 + 1)) (b q.2.1) = Nat.mod q.1.2.2 (b q.2.1))) := by
    have hp1 : Computable (fun x : ((ℕ × List (ℕ × Bool) × ℕ) × (ℕ × Bool)) × ℕ => x.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hu : Computable (fun x : ((ℕ × List (ℕ × Bool) × ℕ) × (ℕ × Bool)) × ℕ => x.1.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hz : Computable (fun x : ((ℕ × List (ℕ × Bool) × ℕ) × (ℕ × Bool)) × ℕ => x.2) :=
      Computable.snd
    have hl : Computable (fun x : ((ℕ × List (ℕ × Bool) × ℕ) × (ℕ × Bool)) × ℕ =>
        Nat.nth Nat.Prime (x.1.2.1 + 1)) :=
      computable_nthPrime.comp (Primrec.succ.to_comp.comp hp1)
    have hbi := hb.comp hp1
    exact (computable_eq_bool
      (Primrec.nat_mod.to_comp.comp (computable_nat_pow.comp hz hl) hbi)
      (Primrec.nat_mod.to_comp.comp hu hbi)).to₂
  have hex : Computable₂ (fun (q : ℕ × List (ℕ × Bool) × ℕ) (p : ℕ × Bool) =>
      p.2 || existsBelow (fun z =>
        decide (Nat.mod (z ^ Nat.nth Nat.Prime (p.1 + 1)) (b p.1) = Nat.mod q.2.2 (b p.1))) (b p.1)) :=
    (Primrec.or.to_comp.comp
      (Computable.snd.comp Computable.snd)
      ((computable_existsBelow hinner).comp Computable.id (hb.comp (Computable.fst.comp Computable.snd)))).to₂
  have hget : Computable (fun x : (ℕ × List (ℕ × Bool) × ℕ) × ℕ => x.1.2.1[x.2]?) :=
    Primrec.list_getElem?.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hitem : Computable₂ (fun (q : ℕ × List (ℕ × Bool) × ℕ) (idx : ℕ) =>
      Option.casesOn (motive := fun _ => Bool) q.2.1[idx]? true
        (fun p => p.2 || existsBelow (fun z =>
          decide (Nat.mod (z ^ Nat.nth Nat.Prime (p.1 + 1)) (b p.1) = Nat.mod q.2.2 (b p.1))) (b p.1))) :=
    (Computable.option_casesOn hget (Computable.const true)
      (hex.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂
  have hall : Computable (fun q : ℕ × List (ℕ × Bool) × ℕ =>
      forallBelow (fun idx =>
        Option.casesOn (motive := fun _ => Bool) q.2.1[idx]? true
          (fun p => p.2 || existsBelow (fun z =>
            decide (Nat.mod (z ^ Nat.nth Nat.Prime (p.1 + 1)) (b p.1) = Nat.mod q.2.2 (b p.1))) (b p.1)))
        q.2.1.length) :=
    (computable_forallBelow hitem).comp Computable.id
      (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
  have hgcd : Computable (fun q : ℕ × List (ℕ × Bool) × ℕ => decide (Nat.gcd q.2.2 q.1 = 1)) :=
    computable_eq_bool
      (computable_nat_gcd.comp
        ((Computable.snd : Computable (fun r : List (ℕ × Bool) × ℕ => r.2)).comp
          (Computable.snd : Computable (fun q : ℕ × List (ℕ × Bool) × ℕ => q.2)))
        Computable.fst)
      (Computable.const 1)
  exact Primrec.and.to_comp.comp hgcd hall

lemma checkUnitResBool_iff {W : ℕ → Prop} {b : ℕ → ℕ}
    (hb_mono : StrictMono b) (hb_pr : ∀ i, Nat.Prime (b i))
    {M : ℕ} (hM : 0 < M) {l : List (ℕ × Bool)}
    (hl_idx : l.map Prod.fst = expectedIdxList b M)
    (hl_W : ∀ p ∈ l, (p.2 = true ↔ W p.1))
    {u : ℕ} (hu : u < M) :
    checkUnitResBool b M l u = true ↔ isUnitRes W b M (u : ZMod M) := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  unfold checkUnitResBool isUnitRes
  rw [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff]
  have hunit_iff : Nat.gcd u M = 1 ↔ IsUnit (u : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime, Nat.Coprime]
  rw [hunit_iff]
  apply and_congr_right
  intro _
  have hval : ZMod.val (u : ZMod M) = u := ZMod.val_natCast_of_lt hu
  rw [hval]
  constructor
  · intro hall i hbi hnW
    have hi_lt : i < M := by
      have hle : b i ≤ M := Nat.le_of_dvd hM hbi
      have hge : ∀ m, m + 2 ≤ b m := by
        intro m
        induction m with
        | zero => exact (hb_pr 0).two_le
        | succ k ihk =>
          have hlt : b k < b (k + 1) := hb_mono (Nat.lt_succ_self k)
          omega
      have := hge i
      omega
    have hi_mem : i ∈ l.map Prod.fst := by
      rw [hl_idx, mem_expectedIdxList_iff]
      exact ⟨hi_lt, hbi⟩
    obtain ⟨p, hp_mem, hp1⟩ := List.mem_map.mp hi_mem
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hp_mem
    have hitem := hall idx hidx_lt
    have hget : l[idx]? = some p := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
    rw [hget] at hitem
    dsimp only at hitem
    rw [Bool.or_eq_true, existsBelow_eq_true_iff] at hitem
    have hp2_f : p.2 ≠ true := fun ht => hnW (hp1 ▸ (hl_W p hp_mem).mp ht)
    rcases hitem with ht | ⟨z, _, hz⟩
    · exact absurd ht hp2_f
    · rw [hp1] at hz
      simp only [decide_eq_true_eq] at hz
      refine ⟨(z : ZMod (b i)), ?_⟩
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      exact hz
  · intro hpow idx hidx_lt
    have hget : l[idx]? = some l[idx] := List.getElem?_eq_getElem hidx_lt
    rw [hget]
    dsimp only
    rw [Bool.or_eq_true, existsBelow_eq_true_iff]
    set p := l[idx]
    have hp_mem : p ∈ l := List.getElem_mem hidx_lt
    by_cases hp2 : p.2 = true
    · exact Or.inl hp2
    · right
      have hnW : ¬ W p.1 := fun hW => hp2 ((hl_W p hp_mem).mpr hW)
      have hp1_mem : p.1 ∈ expectedIdxList b M := by
        rw [← hl_idx]
        exact List.mem_map.mpr ⟨p, hp_mem, rfl⟩
      have hbi : b p.1 ∣ M := ((mem_expectedIdxList_iff b M p.1).mp hp1_mem).2
      obtain ⟨z, hz⟩ := hpow p.1 hbi hnW
      have : NeZero (b p.1) := ⟨(hb_pr p.1).ne_zero⟩
      refine ⟨z.val, ZMod.val_lt z, ?_⟩
      simp only [decide_eq_true_eq]
      have hz' : ((z.val ^ Nat.nth Nat.Prime (p.1 + 1) : ℕ) : ZMod (b p.1)) = (u : ZMod (b p.1)) := by
        rw [Nat.cast_pow, ZMod.natCast_zmod_val, hz]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz'

-- Now define the three branch checkers and `evalSplitOracle`!
def splitA (p : QuadInput) (i j k : ℕ) : ℤ := (splitWitnessNat p i j k).2.1
def splitB (p : QuadInput) (i j k : ℕ) : ℤ := (splitWitnessNat p i j k).2.2
def splitD (p : QuadInput) (i j : ℕ) : ℤ := (splitWitnessNat p i j 0).1
def splitL' (p : QuadInput) (i j k : ℕ) : ℤ := splitD p i j * quadLinNat p k
def splitC' (p : QuadInput) (i j : ℕ) : ℤ := splitD p i j * quadConstNat p
def splitΔ2 (p : QuadInput) (i j : ℕ) : ℤ := splitA p i j i * splitB p i j j - splitA p i j j * splitB p i j i
def splitα1 (p : QuadInput) (i j : ℕ) : ℤ := splitL' p i j i * splitB p i j j - splitL' p i j j * splitB p i j i
def splitβ1 (p : QuadInput) (i j : ℕ) : ℤ := splitA p i j i * splitL' p i j j - splitA p i j j * splitL' p i j i
def splitΔ3 (p : QuadInput) (i j k : ℕ) : ℤ :=
  splitΔ2 p i j * splitL' p i j k - splitα1 p i j * splitA p i j k - splitβ1 p i j * splitB p i j k
def splitN (p : QuadInput) (i j : ℕ) : ℤ :=
  splitα1 p i j * splitβ1 p i j - splitΔ2 p i j * splitΔ2 p i j * splitC' p i j

def checkCase1Bool (p : QuadInput) (i j M : ℕ) : Bool :=
  existsBelow (fun code =>
    let va := evalDotNat (splitA p i j) p.1 M code
    let vb := evalDotNat (splitB p i j) p.1 M code
    let vl := evalDotNat (splitL' p i j) p.1 M code
    decide (((va * vb + vl + splitC' p i j).emod (M : ℤ)).toNat = 0)) (M ^ p.1)

def checkCase2aBool (inS : ℕ → Bool) (p : QuadInput) (i j : ℕ) : Bool :=
  let Δ2 := splitΔ2 p i j
  let gA := vecGcdNat (fun k => Δ2 * splitA p i j k) p.1
  let gB := vecGcdNat (fun k => Δ2 * splitB p i j k) p.1
  let mA := nonSPart inS gA
  let mB := nonSPart inS gB
  decide (((splitβ1 p i j).emod (mA : ℤ)).toNat = 0) ||
  decide (((splitα1 p i j).emod (mB : ℤ)).toNat = 0)

noncomputable def checkDivisor2b (b : ℕ → ℕ) (p : QuadInput) (i j M : ℕ) (l : List (ℕ × Bool))
    (d₁ d₂ : ℤ) : Bool :=
  let Δ2 := splitΔ2 p i j
  let r := splitβ1 p i j
  let s := splitα1 p i j
  existsBelow (fun u =>
    checkUnitResBool b M l u &&
    existsBelow (fun uinv =>
      decide (Nat.mod (u * uinv) M = Nat.mod 1 M) &&
      existsBelow (fun code =>
        let va := evalDotNat (fun k => Δ2 * splitA p i j k) p.1 M code
        let vb := evalDotNat (fun k => Δ2 * splitB p i j k) p.1 M code
        decide (((va + r - d₁ * (u : ℤ)).emod (M : ℤ)).toNat = 0) &&
        decide (((vb + s - d₂ * (uinv : ℤ)).emod (M : ℤ)).toNat = 0)) (M ^ p.1)) M) M

noncomputable def checkCase2bBool (b : ℕ → ℕ) (p : QuadInput) (i j M : ℕ) (l : List (ℕ × Bool)) : Bool :=
  let N := splitN p i j
  let Na := N.natAbs
  existsBelow (fun d =>
    decide (0 < d) && decide (Nat.mod Na d = 0) &&
      (let q := Na / d
       let d₂pos : ℤ := if N < 0 then -(q : ℤ) else (q : ℤ)
       let d₂neg : ℤ := if N < 0 then (q : ℤ) else -(q : ℤ)
       checkDivisor2b b p i j M l (d : ℤ) d₂pos ||
       checkDivisor2b b p i j M l (-(d : ℤ)) d₂neg)) (Na + 1)

noncomputable def evalSplitOracle (inS : ℕ → Bool) (b : ℕ → ℕ) (p : QuadInput) (l : List (ℕ × Bool)) : Option Bool :=
  Option.casesOn (motive := fun _ => Option Bool) (findSplitCode p)
    (if l.length = 0 then some false else none)
    (fun code =>
      let i := code / p.1
      let j := Nat.mod code p.1
      Option.casesOn (motive := fun _ => Option Bool)
        (findBelow (fun k => decide (splitΔ3 p i j k ≠ 0)) p.1)
        (if splitN p i j = 0 then
          if l.length = 0 then some (checkCase2aBool inS p i j) else none
         else
          let Δ2 := splitΔ2 p i j
          let M := nonSPart inS (Δ2 * Δ2 * Δ2).natAbs
          if Encodable.encode (l.map Prod.fst) = Encodable.encode (expectedIdxList b M) then
            some (checkCase2bBool b p i j M l)
          else none)
        (fun k =>
          let M := nonSPart inS (splitΔ3 p i j k).natAbs
          if l.length = 0 then some (checkCase1Bool p i j M) else none))

end PrimeQuadraticDecision
