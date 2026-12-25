import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.CompHelpers
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitDegrees
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitOracle

namespace PrimeQuadraticDecision

private lemma comp_fst {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : γ → α × β} (hf : Computable f) : Computable (fun x => (f x).1) :=
  Computable.fst.comp hf

private lemma comp_snd {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : γ → α × β} (hf : Computable f) : Computable (fun x => (f x).2) :=
  Computable.snd.comp hf

private lemma computable_splitA :
    Computable (fun q : QuadInput × ℕ × ℕ × ℕ => splitA q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hfk : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hγ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfj))
  have hMik := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfk))
  have hMjk := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfk))
  have hΔ := computable_int_sub.comp (computable_int_mul.comp hβ hβ) (computable_int_mul.comp hα hγ)
  have hs := primrec_int_ofNat.to_comp.comp (Primrec.nat_sqrt.to_comp.comp (computable_int_natAbs.comp hΔ))
  have hA1 := computable_int_sub.comp
    (computable_int_mul.comp (computable_int_add.comp hβ hs) hMik)
    (computable_int_mul.comp hα hMjk)
  have hcond := computable_eq_bool (computable_int_natAbs.comp hα) (Computable.const 0)
  refine (Computable.cond hcond hMik hA1).of_eq ?_
  rintro ⟨p, i, j, k⟩
  unfold splitA splitWitnessNat
  dsimp only
  by_cases h0 : quadMatNat p i i = 0
  · simp [h0]
  · have hna : (quadMatNat p i i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    simp [h0, hna]

private lemma computable_splitB :
    Computable (fun q : QuadInput × ℕ × ℕ × ℕ => splitB q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hfk : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hγ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfj))
  have hMik := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfk))
  have hMjk := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfk))
  have hΔ := computable_int_sub.comp (computable_int_mul.comp hβ hβ) (computable_int_mul.comp hα hγ)
  have hs := primrec_int_ofNat.to_comp.comp (Primrec.nat_sqrt.to_comp.comp (computable_int_natAbs.comp hΔ))
  have hB1 := computable_int_sub.comp
    (computable_int_mul.comp (computable_int_sub.comp hβ hs) hMik)
    (computable_int_mul.comp hα hMjk)
  have hcond := computable_eq_bool (computable_int_natAbs.comp hα) (Computable.const 0)
  refine (Computable.cond hcond hMjk hB1).of_eq ?_
  rintro ⟨p, i, j, k⟩
  unfold splitB splitWitnessNat
  dsimp only
  by_cases h0 : quadMatNat p i i = 0
  · simp [h0]
  · have hna : (quadMatNat p i i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    simp [h0, hna]

private lemma computable_splitD :
    Computable (fun q : QuadInput × ℕ × ℕ => splitD q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hα := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfi))
  have hβ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfi hfj))
  have hγ := computable_quadMatNat.comp (Computable.pair hfp (Computable.pair hfj hfj))
  have hΔ := computable_int_sub.comp (computable_int_mul.comp hβ hβ) (computable_int_mul.comp hα hγ)
  have hs := primrec_int_ofNat.to_comp.comp (Primrec.nat_sqrt.to_comp.comp (computable_int_natAbs.comp hΔ))
  have h2α := computable_int_neg.comp (computable_int_add.comp hα hα)
  have hD1 := computable_int_mul.comp (computable_int_mul.comp h2α hs) hs
  have hcond := computable_eq_bool (computable_int_natAbs.comp hα) (Computable.const 0)
  refine (Computable.cond hcond hβ hD1).of_eq ?_
  rintro ⟨p, i, j⟩
  unfold splitD splitWitnessNat
  dsimp only
  by_cases h0 : quadMatNat p i i = 0
  · simp [h0]
  · have hna : (quadMatNat p i i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    simp [h0, hna]; ring

private lemma computable_splitL' :
    Computable (fun q : QuadInput × ℕ × ℕ × ℕ => splitL' q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hid : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => q) := Computable.id
  have h1 : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => splitD q.1 q.2.1 q.2.2.1) := by
    have hproj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (q.1, q.2.1, q.2.2.1)) :=
      Computable.pair (comp_fst hid)
        (Computable.pair (comp_fst (comp_snd hid)) (comp_fst (comp_snd (comp_snd hid))))
    have h := Computable.comp computable_splitD hproj
    exact h
  have h2 : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => quadLinNat q.1 q.2.2.2) := by
    have hproj : Computable (fun q : QuadInput × ℕ × ℕ × ℕ => (q.1, q.2.2.2)) :=
      Computable.pair (comp_fst hid) (comp_snd (comp_snd (comp_snd hid)))
    have h := Computable.comp computable_quadLinNat hproj
    exact h
  exact computable_int_mul.comp h1 h2

private lemma computable_splitC' :
    Computable (fun q : QuadInput × ℕ × ℕ => splitC' q.1 q.2.1 q.2.2) :=
  computable_int_mul.comp computable_splitD (computable_quadConstNat.comp Computable.fst)

private lemma computable_splitΔ2 :
    Computable (fun q : QuadInput × ℕ × ℕ => splitΔ2 q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hAi := computable_splitA.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  have hBj := computable_splitB.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hAj := computable_splitA.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hBi := computable_splitB.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  exact computable_int_sub.comp (computable_int_mul.comp hAi hBj) (computable_int_mul.comp hAj hBi)

private lemma computable_splitα1 :
    Computable (fun q : QuadInput × ℕ × ℕ => splitα1 q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hLi := computable_splitL'.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  have hBj := computable_splitB.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hLj := computable_splitL'.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hBi := computable_splitB.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  exact computable_int_sub.comp (computable_int_mul.comp hLi hBj) (computable_int_mul.comp hLj hBi)

private lemma computable_splitβ1 :
    Computable (fun q : QuadInput × ℕ × ℕ => splitβ1 q.1 q.2.1 q.2.2) := by
  have hfp : Computable (fun q : QuadInput × ℕ × ℕ => q.1) := Computable.fst
  have hfi : Computable (fun q : QuadInput × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hfj : Computable (fun q : QuadInput × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hAi := computable_splitA.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  have hLj := computable_splitL'.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hAj := computable_splitA.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfj)))
  have hLi := computable_splitL'.comp (Computable.pair hfp (Computable.pair hfi (Computable.pair hfj hfi)))
  exact computable_int_sub.comp (computable_int_mul.comp hAi hLj) (computable_int_mul.comp hAj hLi)

private lemma computable_splitΔ3 :
    Computable (fun q : (QuadInput × ℕ × ℕ) × ℕ => splitΔ3 q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hid : Computable (fun x : (QuadInput × ℕ × ℕ) × ℕ => x) := Computable.id
  have hq := comp_fst hid
  have hk := comp_snd hid
  have hpijk : Computable (fun x : (QuadInput × ℕ × ℕ) × ℕ => (x.1.1, x.1.2.1, x.1.2.2, x.2)) :=
    Computable.pair (comp_fst hq) (Computable.pair (comp_fst (comp_snd hq)) (Computable.pair (comp_snd (comp_snd hq)) hk))
  have ht1 := computable_int_mul.comp (computable_splitΔ2.comp hq) (computable_splitL'.comp hpijk)
  have ht2 := computable_int_mul.comp (computable_splitα1.comp hq) (computable_splitA.comp hpijk)
  have ht3 := computable_int_mul.comp (computable_splitβ1.comp hq) (computable_splitB.comp hpijk)
  exact (computable_int_sub.comp (computable_int_sub.comp ht1 ht2) ht3).of_eq (fun _ => rfl)

private lemma computable_splitN :
    Computable (fun q : QuadInput × ℕ × ℕ => splitN q.1 q.2.1 q.2.2) :=
  computable_int_sub.comp
    (computable_int_mul.comp computable_splitα1 computable_splitβ1)
    (computable_int_mul.comp (computable_int_mul.comp computable_splitΔ2 computable_splitΔ2) computable_splitC')

private lemma computable_checkCase1Bool :
    Computable (fun q : (QuadInput × ℕ × ℕ) × ℕ => checkCase1Bool q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hA : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) => splitA q.1 q.2.1 q.2.2 k) :=
    (computable_splitA.comp
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))).to₂
  have hB : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) => splitB q.1 q.2.1 q.2.2 k) :=
    (computable_splitB.comp
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))).to₂
  have hL : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) => splitL' q.1 q.2.1 q.2.2 k) :=
    (computable_splitL'.comp
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))).to₂
  have hdotA := computable_evalDotNat hA
  have hdotB := computable_evalDotNat hB
  have hdotL := computable_evalDotNat hL
  have hpred : Computable₂ (fun (q : (QuadInput × ℕ × ℕ) × ℕ) (code : ℕ) =>
      decide (((evalDotNat (splitA q.1.1 q.1.2.1 q.1.2.2) q.1.1.1 q.2 code *
        evalDotNat (splitB q.1.1 q.1.2.1 q.1.2.2) q.1.1.1 q.2 code +
        evalDotNat (splitL' q.1.1 q.1.2.1 q.1.2.2) q.1.1.1 q.2 code +
        splitC' q.1.1 q.1.2.1 q.1.2.2).emod (q.2 : ℤ)).toNat = 0)) := by
    have harg : Computable (fun x : ((QuadInput × ℕ × ℕ) × ℕ) × ℕ =>
        (x.1.1, x.1.1.1.1, x.1.2, x.2)) :=
      Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
    have hval := computable_int_add.comp
      (computable_int_add.comp
        (computable_int_mul.comp (hdotA.comp harg) (hdotB.comp harg))
        (hdotL.comp harg))
      (computable_splitC'.comp (Computable.fst.comp Computable.fst))
    exact (computable_eq_bool
      (computable_int_emod_nat.comp hval (Computable.snd.comp Computable.fst))
      (Computable.const 0)).to₂
  exact (computable_existsBelow hpred).comp Computable.id
    (computable_nat_pow.comp Computable.snd (Computable.fst.comp (Computable.fst.comp Computable.fst)))

private lemma computable_checkCase2aBool {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable (fun q : QuadInput × ℕ × ℕ => checkCase2aBool inS q.1 q.2.1 q.2.2) := by
  have hA' : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) =>
      splitΔ2 q.1 q.2.1 q.2.2 * splitA q.1 q.2.1 q.2.2 k) :=
    (computable_int_mul.comp (computable_splitΔ2.comp Computable.fst)
      (computable_splitA.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))))).to₂
  have hB' : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) =>
      splitΔ2 q.1 q.2.1 q.2.2 * splitB q.1 q.2.1 q.2.2 k) :=
    (computable_int_mul.comp (computable_splitΔ2.comp Computable.fst)
      (computable_splitB.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))))).to₂
  have hmA := (computable_nonSPart hinS).comp
    ((computable_vecGcdNat hA').comp Computable.id (Computable.fst.comp Computable.fst))
  have hmB := (computable_nonSPart hinS).comp
    ((computable_vecGcdNat hB').comp Computable.id (Computable.fst.comp Computable.fst))
  exact Primrec.or.to_comp.comp
    (computable_eq_bool (computable_int_emod_nat.comp computable_splitβ1 hmA) (Computable.const 0))
    (computable_eq_bool (computable_int_emod_nat.comp computable_splitα1 hmB) (Computable.const 0))

private lemma computable_checkDivisor2b {b : ℕ → ℕ} (hb : Computable b) :
    Computable (fun q : ((QuadInput × ℕ × ℕ) × ℕ × List (ℕ × Bool)) × (ℤ × ℤ) =>
      checkDivisor2b b q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  let Base := ((QuadInput × ℕ × ℕ) × ℕ × List (ℕ × Bool)) × (ℤ × ℤ)
  have hA' : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) =>
      splitΔ2 q.1 q.2.1 q.2.2 * splitA q.1 q.2.1 q.2.2 k) :=
    (computable_int_mul.comp (computable_splitΔ2.comp Computable.fst)
      (computable_splitA.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))))).to₂
  have hB' : Computable₂ (fun (q : QuadInput × ℕ × ℕ) (k : ℕ) =>
      splitΔ2 q.1 q.2.1 q.2.2 * splitB q.1 q.2.1 q.2.2 k) :=
    (computable_int_mul.comp (computable_splitΔ2.comp Computable.fst)
      (computable_splitB.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))))).to₂
  have hdotA := computable_evalDotNat hA'
  have hdotB := computable_evalDotNat hB'
  have hcodePred : Computable₂ (fun (x : (Base × ℕ) × ℕ) (code : ℕ) =>
      decide (((evalDotNat (fun k => splitΔ2 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 *
          splitA x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 k) x.1.1.1.1.1.1 x.1.1.1.2.1 code +
        splitβ1 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 - x.1.1.2.1 * (x.1.2 : ℤ)).emod (x.1.1.1.2.1 : ℤ)).toNat = 0) &&
      decide (((evalDotNat (fun k => splitΔ2 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 *
          splitB x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 k) x.1.1.1.1.1.1 x.1.1.1.2.1 code +
        splitα1 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 - x.1.1.2.2 * (x.2 : ℤ)).emod (x.1.1.1.2.1 : ℤ)).toNat = 0)) := by
    have hbase : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hpij : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp hbase)
    have hM : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hbase))
    have hd1 : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp hbase)
    have hd2 : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp hbase)
    have hu : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have huinv : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.1.2) :=
      Computable.snd.comp Computable.fst
    have hcode : Computable (fun y : ((Base × ℕ) × ℕ) × ℕ => y.2) := Computable.snd
    have harg := Computable.pair hpij (Computable.pair (Computable.fst.comp (Computable.fst.comp hpij))
      (Computable.pair hM hcode))
    have hva := computable_int_sub.comp
      (computable_int_add.comp (hdotA.comp harg) (computable_splitβ1.comp hpij))
      (computable_int_mul.comp hd1 (primrec_int_ofNat.to_comp.comp hu))
    have hvb := computable_int_sub.comp
      (computable_int_add.comp (hdotB.comp harg) (computable_splitα1.comp hpij))
      (computable_int_mul.comp hd2 (primrec_int_ofNat.to_comp.comp huinv))
    exact (Primrec.and.to_comp.comp
      (computable_eq_bool (computable_int_emod_nat.comp hva hM) (Computable.const 0))
      (computable_eq_bool (computable_int_emod_nat.comp hvb hM) (Computable.const 0))).to₂
  have huinvPred : Computable₂ (fun (x : Base × ℕ) (uinv : ℕ) =>
      decide (Nat.mod (x.2 * uinv) x.1.1.2.1 = Nat.mod 1 x.1.1.2.1) &&
      existsBelow (fun code =>
        decide (((evalDotNat (fun k => splitΔ2 x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 *
            splitA x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 k) x.1.1.1.1.1 x.1.1.2.1 code +
          splitβ1 x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 - x.1.2.1 * (x.2 : ℤ)).emod (x.1.1.2.1 : ℤ)).toNat = 0) &&
        decide (((evalDotNat (fun k => splitΔ2 x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 *
            splitB x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 k) x.1.1.1.1.1 x.1.1.2.1 code +
          splitα1 x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 - x.1.2.2 * (uinv : ℤ)).emod (x.1.1.2.1 : ℤ)).toNat = 0))
        (x.1.1.2.1 ^ x.1.1.1.1.1)) := by
    have hM : Computable (fun y : (Base × ℕ) × ℕ => y.1.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
    have hn : Computable (fun y : (Base × ℕ) × ℕ => y.1.1.1.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
    have hu : Computable (fun y : (Base × ℕ) × ℕ => y.1.2) := Computable.snd.comp Computable.fst
    have hmod1 := computable_eq_bool
      (Primrec.nat_mod.to_comp.comp (Primrec.nat_mul.to_comp.comp hu Computable.snd) hM)
      (Primrec.nat_mod.to_comp.comp (Computable.const 1) hM)
    have hex := (computable_existsBelow hcodePred).comp Computable.id (computable_nat_pow.comp hM hn)
    exact (Primrec.and.to_comp.comp hmod1 hex).to₂
  have huPred : Computable₂ (fun (q : Base) (u : ℕ) =>
      checkUnitResBool b q.1.2.1 q.1.2.2 u &&
      existsBelow (fun uinv =>
        decide (Nat.mod (u * uinv) q.1.2.1 = Nat.mod 1 q.1.2.1) &&
        existsBelow (fun code =>
          decide (((evalDotNat (fun k => splitΔ2 q.1.1.1 q.1.1.2.1 q.1.1.2.2 *
              splitA q.1.1.1 q.1.1.2.1 q.1.1.2.2 k) q.1.1.1.1 q.1.2.1 code +
            splitβ1 q.1.1.1 q.1.1.2.1 q.1.1.2.2 - q.2.1 * (u : ℤ)).emod (q.1.2.1 : ℤ)).toNat = 0) &&
          decide (((evalDotNat (fun k => splitΔ2 q.1.1.1 q.1.1.2.1 q.1.1.2.2 *
              splitB q.1.1.1 q.1.1.2.1 q.1.1.2.2 k) q.1.1.1.1 q.1.2.1 code +
            splitα1 q.1.1.1 q.1.1.2.1 q.1.1.2.2 - q.2.2 * (uinv : ℤ)).emod (q.1.2.1 : ℤ)).toNat = 0))
          (q.1.2.1 ^ q.1.1.1.1)) q.1.2.1) := by
    have hM : Computable (fun y : Base × ℕ => y.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hl : Computable (fun y : Base × ℕ => y.1.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hures := (computable_checkUnitResBool hb).comp
      (Computable.pair hM (Computable.pair hl Computable.snd))
    have hex := (computable_existsBelow huinvPred).comp Computable.id hM
    exact (Primrec.and.to_comp.comp hures hex).to₂
  exact (computable_existsBelow huPred).comp Computable.id
    (Computable.fst.comp (Computable.snd.comp Computable.fst))

private lemma computable_checkCase2bBool {b : ℕ → ℕ} (hb : Computable b) :
    Computable (fun q : (QuadInput × ℕ × ℕ) × ℕ × List (ℕ × Bool) =>
      checkCase2bBool b q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  let S2 := (QuadInput × ℕ × ℕ) × ℕ × List (ℕ × Bool)
  have hN : Computable (fun q : S2 => splitN q.1.1 q.1.2.1 q.1.2.2) :=
    computable_splitN.comp Computable.fst
  have hNa : Computable (fun q : S2 => (splitN q.1.1 q.1.2.1 q.1.2.2).natAbs) :=
    computable_int_natAbs.comp hN
  have hdPred : Computable₂ (fun (q : S2) (d : ℕ) =>
      decide (0 < d) && decide (Nat.mod (splitN q.1.1 q.1.2.1 q.1.2.2).natAbs d = 0) &&
      (let quot := (splitN q.1.1 q.1.2.1 q.1.2.2).natAbs / d
       let d₂pos : ℤ := if splitN q.1.1 q.1.2.1 q.1.2.2 < 0 then -(quot : ℤ) else (quot : ℤ)
       let d₂neg : ℤ := if splitN q.1.1 q.1.2.1 q.1.2.2 < 0 then (quot : ℤ) else -(quot : ℤ)
       checkDivisor2b b q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 (d : ℤ) d₂pos ||
       checkDivisor2b b q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 (-(d : ℤ)) d₂neg)) := by
    have hNq : Computable (fun x : S2 × ℕ => splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2) :=
      hN.comp Computable.fst
    have hNaq : Computable (fun x : S2 × ℕ => (splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs) :=
      hNa.comp Computable.fst
    have hquot : Computable (fun x : S2 × ℕ => (splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs / x.2) :=
      Primrec.nat_div.to_comp.comp hNaq Computable.snd
    have hquotZ := primrec_int_ofNat.to_comp.comp hquot
    have hNneg := computable_int_isNeg.comp hNq
    have hd2p : Computable (fun x : S2 × ℕ =>
        cond (decide (splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2 < 0))
          (-((splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs / x.2 : ℤ))
          ((splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs / x.2 : ℤ)) :=
      Computable.cond hNneg (computable_int_neg.comp hquotZ) hquotZ
    have hd2n : Computable (fun x : S2 × ℕ =>
        cond (decide (splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2 < 0))
          ((splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs / x.2 : ℤ)
          (-((splitN x.1.1.1 x.1.1.2.1 x.1.1.2.2).natAbs / x.2 : ℤ))) :=
      Computable.cond hNneg hquotZ (computable_int_neg.comp hquotZ)
    have hdZ := primrec_int_ofNat.to_comp.comp (Computable.snd : Computable (fun x : S2 × ℕ => x.2))
    have hcpos := (computable_checkDivisor2b hb).comp
      (Computable.pair Computable.fst (Computable.pair hdZ hd2p))
    have hcneg := (computable_checkDivisor2b hb).comp
      (Computable.pair Computable.fst (Computable.pair (computable_int_neg.comp hdZ) hd2n))
    have hdiv := Primrec.and.to_comp.comp
      (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) Computable.snd)
      (computable_eq_bool (Primrec.nat_mod.to_comp.comp hNaq Computable.snd) (Computable.const 0))
    refine (Primrec.and.to_comp.comp hdiv (Primrec.or.to_comp.comp hcpos hcneg)).to₂.of_eq ?_
    rintro ⟨q, d⟩
    dsimp only
    by_cases hlt : splitN q.1.1 q.1.2.1 q.1.2.2 < 0
    · simp only [hlt, decide_true, Bool.cond_true, ↓reduceIte]; rfl
    · simp only [hlt, decide_false, Bool.cond_false, ↓reduceIte]; rfl
  exact (computable_existsBelow hdPred).comp Computable.id (Primrec.succ.to_comp.comp hNa)

private lemma computable_evalSplit_branchK {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable₂ (fun (x : (QuadInput × List (ℕ × Bool)) × ℕ) (k : ℕ) =>
      let M := nonSPart inS (splitΔ3 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) k).natAbs
      cond (decide (x.1.2.length = 0))
        (some (checkCase1Bool x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) M)) none) := by
  let P := (QuadInput × List (ℕ × Bool)) × ℕ
  have hid : Computable (fun y : P × ℕ => y) := Computable.id
  have hx := comp_fst hid
  have hk := comp_snd hid
  have hp := comp_fst (comp_fst hx)
  have hl := comp_snd (comp_fst hx)
  have hcode := comp_snd hx
  have hn := comp_fst hp
  have hi : Computable (fun y : P × ℕ => y.1.2 / y.1.1.1.1) :=
    Primrec.nat_div.to_comp.comp hcode hn
  have hj : Computable (fun y : P × ℕ => Nat.mod y.1.2 y.1.1.1.1) :=
    Primrec.nat_mod.to_comp.comp hcode hn
  have hpij : Computable (fun y : P × ℕ => (y.1.1.1, y.1.2 / y.1.1.1.1, Nat.mod y.1.2 y.1.1.1.1)) :=
    Computable.pair hp (Computable.pair hi hj)
  have hΔ3 : Computable (fun y : P × ℕ =>
      splitΔ3 y.1.1.1 (y.1.2 / y.1.1.1.1) (Nat.mod y.1.2 y.1.1.1.1) y.2) := by
    have h := Computable.comp computable_splitΔ3 (Computable.pair hpij hk)
    exact h
  have hM : Computable (fun y : P × ℕ =>
      nonSPart inS (splitΔ3 y.1.1.1 (y.1.2 / y.1.1.1.1) (Nat.mod y.1.2 y.1.1.1.1) y.2).natAbs) := by
    have h := Computable.comp (computable_nonSPart hinS) (Computable.comp computable_int_natAbs hΔ3)
    exact h
  have hlen0 : Computable (fun y : P × ℕ => decide (y.1.1.2.length = 0)) :=
    computable_eq_bool (Computable.comp Primrec.list_length.to_comp hl) (Computable.const 0)
  have hc1 : Computable (fun y : P × ℕ =>
      checkCase1Bool y.1.1.1 (y.1.2 / y.1.1.1.1) (Nat.mod y.1.2 y.1.1.1.1)
        (nonSPart inS (splitΔ3 y.1.1.1 (y.1.2 / y.1.1.1.1) (Nat.mod y.1.2 y.1.1.1.1) y.2).natAbs)) := by
    have h := Computable.comp computable_checkCase1Bool (Computable.pair hpij hM)
    exact h
  exact (Computable.cond hlen0
    (Computable.comp Computable.option_some hc1)
    (Computable.const none)).to₂

private lemma computable_evalSplit_branchNone {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : Computable inS) (hb : Computable b) :
    Computable (fun x : (QuadInput × List (ℕ × Bool)) × ℕ =>
      cond (decide (splitN x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) = 0))
        (cond (decide (x.1.2.length = 0))
          (some (checkCase2aBool inS x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1))) none)
        (let Δ2 := splitΔ2 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1)
         let M := nonSPart inS (Δ2 * Δ2 * Δ2).natAbs
         cond (decide (Encodable.encode (x.1.2.map Prod.fst) = Encodable.encode (expectedIdxList b M)))
           (some (checkCase2bBool b x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) M x.1.2))
           none)) := by
  let P := (QuadInput × List (ℕ × Bool)) × ℕ
  have hidP : Computable (fun x : P => x) := Computable.id
  have hpP := comp_fst (comp_fst hidP)
  have hlP := comp_snd (comp_fst hidP)
  have hcodeP := comp_snd hidP
  have hnP := comp_fst hpP
  have hpij : Computable (fun x : P => (x.1.1, x.2 / x.1.1.1, Nat.mod x.2 x.1.1.1)) :=
    Computable.pair hpP (Computable.pair (Primrec.nat_div.to_comp.comp hcodeP hnP) (Primrec.nat_mod.to_comp.comp hcodeP hnP))
  have hlen0 : Computable (fun x : P => decide (x.1.2.length = 0)) :=
    computable_eq_bool (Primrec.list_length.to_comp.comp hlP) (Computable.const 0)
  have hN0 : Computable (fun x : P => decide (splitN x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) = 0)) :=
    (computable_eq_bool (Computable.comp computable_int_natAbs (Computable.comp computable_splitN hpij)) (Computable.const 0)).of_eq
      (fun x => by
        dsimp only
        by_cases h0 : splitN x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) = 0
        · simp [h0]
        · have hna := Int.natAbs_ne_zero.mpr h0; simp [h0, hna])
  have h2a := Computable.cond hlen0
    (Computable.comp Computable.option_some (Computable.comp (computable_checkCase2aBool hinS) hpij))
    (Computable.const none)
  have hΔ2 := Computable.comp computable_splitΔ2 hpij
  have hM : Computable (fun x : P =>
      nonSPart inS (splitΔ2 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) *
        splitΔ2 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) *
        splitΔ2 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1)).natAbs) :=
    Computable.comp (computable_nonSPart hinS)
      (Computable.comp computable_int_natAbs (computable_int_mul.comp (computable_int_mul.comp hΔ2 hΔ2) hΔ2))
  have hmap : Computable (fun x : P => x.1.2.map Prod.fst) :=
    Computable.comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp hlP
  have hexp := Computable.comp (computable_expectedIdxList hb) hM
  have h2b := Computable.cond (computable_eq_primcodable hmap hexp)
    (Computable.comp Computable.option_some
      (Computable.comp (computable_checkCase2bBool hb)
        (Computable.pair hpij (Computable.pair hM hlP))))
    (Computable.const none)
  exact Computable.cond hN0 h2a h2b

lemma computable_evalSplitOracle {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : Computable inS) (hb : Computable b) :
    Computable (fun q : QuadInput × List (ℕ × Bool) => evalSplitOracle inS b q.1 q.2) := by
  have hcode : Computable (fun q : QuadInput × List (ℕ × Bool) => findSplitCode q.1) :=
    computable_findSplitCode.comp Computable.fst
  have hnone : Computable (fun q : QuadInput × List (ℕ × Bool) =>
      cond (decide (q.2.length = 0)) (some false) none) :=
    Computable.cond
      (computable_eq_bool (Primrec.list_length.to_comp.comp Computable.snd) (Computable.const 0))
      (Computable.const (some false))
      (Computable.const none)
  have hsome : Computable₂ (fun (q : QuadInput × List (ℕ × Bool)) (code : ℕ) =>
      let i := code / q.1.1
      let j := Nat.mod code q.1.1
      Option.casesOn (motive := fun _ => Option Bool)
        (findBelow (fun k => decide (splitΔ3 q.1 i j k ≠ 0)) q.1.1)
        (if splitN q.1 i j = 0 then
          if q.2.length = 0 then some (checkCase2aBool inS q.1 i j) else none
         else
          let Δ2 := splitΔ2 q.1 i j
          let M := nonSPart inS (Δ2 * Δ2 * Δ2).natAbs
          if Encodable.encode (q.2.map Prod.fst) = Encodable.encode (expectedIdxList b M) then
            some (checkCase2bBool b q.1 i j M q.2)
          else none)
        (fun k =>
          let M := nonSPart inS (splitΔ3 q.1 i j k).natAbs
          if q.2.length = 0 then some (checkCase1Bool q.1 i j M) else none)) := by
    let P := (QuadInput × List (ℕ × Bool)) × ℕ
    have hidP : Computable (fun x : P => x) := Computable.id
    have hpP := comp_fst (comp_fst hidP)
    have hcodeP := comp_snd hidP
    have hnP := comp_fst hpP
    have hpij : Computable (fun x : P => (x.1.1, x.2 / x.1.1.1, Nat.mod x.2 x.1.1.1)) :=
      Computable.pair hpP
        (Computable.pair
          (Primrec.nat_div.to_comp.comp hcodeP hnP)
          (Primrec.nat_mod.to_comp.comp hcodeP hnP))
    have hΔ3ne : Computable₂ (fun (x : P) (k : ℕ) =>
        decide (splitΔ3 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) k ≠ 0)) :=
      (Primrec.not.to_comp.comp
        (computable_eq_bool
          (computable_int_natAbs.comp (computable_splitΔ3.comp (Computable.pair (hpij.comp Computable.fst) Computable.snd)))
          (Computable.const 0))).to₂.of_eq (fun y => by
            dsimp only
            by_cases h0 : splitΔ3 y.1.1.1 (y.1.2 / y.1.1.1.1) (Nat.mod y.1.2 y.1.1.1.1) y.2 = 0
            · simp [h0]
            · have hna := Int.natAbs_ne_zero.mpr h0; simp [h0, hna])
    have hfindk : Computable (fun x : P =>
        findBelow (fun k => decide (splitΔ3 x.1.1 (x.2 / x.1.1.1) (Nat.mod x.2 x.1.1.1) k ≠ 0)) x.1.1.1) :=
      (computable_findBelow hΔ3ne).comp hidP hnP
    refine (Computable.option_casesOn hfindk
      (computable_evalSplit_branchNone hinS hb)
      (computable_evalSplit_branchK hinS)).to₂.of_eq ?_
    rintro ⟨⟨p, l⟩, code⟩
    dsimp only
    cases findBelow (fun k => decide (splitΔ3 p (code / p.1) (Nat.mod code p.1) k ≠ 0)) p.1 with
    | none =>
      dsimp only
      by_cases hN : splitN p (code / p.1) (Nat.mod code p.1) = 0
      · simp only [hN, decide_true, Bool.cond_true, ↓reduceIte]
        by_cases hl : l.length = 0 <;> simp [hl]
      · simp only [hN, decide_false, Bool.cond_false, ↓reduceIte]
        set Δ2 := splitΔ2 p (code / p.1) (Nat.mod code p.1)
        set M := nonSPart inS (Δ2 * Δ2 * Δ2).natAbs
        by_cases he : Encodable.encode (l.map Prod.fst) = Encodable.encode (expectedIdxList b M) <;> simp [he]
    | some k =>
      dsimp only
      by_cases hl : l.length = 0 <;> simp [hl]
  refine (Computable.option_casesOn hcode hnone hsome).of_eq ?_
  rintro ⟨p, l⟩
  unfold evalSplitOracle
  cases findSplitCode p with
  | none =>
    dsimp only
    by_cases hl : l.length = 0 <;> simp [hl]
  | some code => rfl

private lemma int_emod_toNat_eq_zero_iff {a : ℤ} {M : ℕ} (hM : 0 < M) :
    (a.emod (M : ℤ)).toNat = 0 ↔ (a : ZMod M) = 0 := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hnn : 0 ≤ a.emod (M : ℤ) := Int.emod_nonneg a (ne_of_gt hMpos)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  change (a.emod (M : ℤ)).toNat = 0 ↔ a.emod (M : ℤ) = 0
  omega

private lemma checkDivisor2b_iff {W : ℕ → Prop} {b : ℕ → ℕ}
    (hb_mono : StrictMono b) (hb_pr : ∀ i, Nat.Prime (b i))
    {p : QuadInput} {i j : Fin p.1} {M : ℕ} (hMpos : 0 < M)
    {l : List (ℕ × Bool)} (hl_idx : l.map Prod.fst = expectedIdxList b M)
    (hl_W : ∀ q ∈ l, (q.2 = true ↔ W q.1))
    (hA_eq : ∀ k : Fin p.1, splitA p i.1 j.1 k.1 = (splitWitness p i j).2.1 k)
    (hB_eq : ∀ k : Fin p.1, splitB p i.1 j.1 k.1 = (splitWitness p i j).2.2 k)
    (d₁ d₂ : ℤ) :
    let Δ2 := splitΔ2 p i.1 j.1
    checkDivisor2b b p i.1 j.1 M l d₁ d₂ = true ↔
      ∃ u : ZMod M, isUnitRes W b M u ∧
        ∃ x : Fin p.1 → ZMod M,
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.1 k : ℤ) : ZMod M) * x k) + (splitβ1 p i.1 j.1 : ZMod M) = (d₁ : ZMod M) * u ∧
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.2 k : ℤ) : ZMod M) * x k) + (splitα1 p i.1 j.1 : ZMod M) = (d₂ : ZMod M) * u⁻¹ := by
  intro Δ2
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  unfold checkDivisor2b
  rw [existsBelow_eq_true_iff]
  constructor
  · rintro ⟨u, hu_lt, hu_ok⟩
    rw [Bool.and_eq_true, existsBelow_eq_true_iff] at hu_ok
    rcases hu_ok with ⟨hures_b, ⟨uinv, _, huinv_ok⟩⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, existsBelow_eq_true_iff] at huinv_ok
    rcases huinv_ok with ⟨hmod1, ⟨c, _, hc_ok⟩⟩
    have hures := (checkUnitResBool_iff hb_mono hb_pr hMpos hl_idx hl_W hu_lt).mp hures_b
    have huinv_eq : (uinv : ZMod M) = (u : ZMod M)⁻¹ := by
      have hmul1 : (u : ZMod M) * (uinv : ZMod M) = 1 := by
        rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod M), ZMod.natCast_eq_natCast_iff']
        exact hmod1
      calc (uinv : ZMod M)
          = (u : ZMod M)⁻¹ * ((u : ZMod M) * (uinv : ZMod M)) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hures.1, one_mul]
        _ = (u : ZMod M)⁻¹ := by rw [hmul1, mul_one]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      int_emod_toNat_eq_zero_iff hMpos, int_emod_toNat_eq_zero_iff hMpos] at hc_ok
    refine ⟨(u : ZMod M), hures, fun r => ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M), ?_, ?_⟩
    · have h1 := hc_ok.1
      rw [evalDotNat_eq_sum] at h1
      push_cast at h1
      have hsA : (∑ r : Fin p.1, (splitΔ2 p i.1 j.1 : ZMod M) * (splitA p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
          ∑ r : Fin p.1, ((Δ2 * (splitWitness p i j).2.1 r : ℤ) : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
        apply Finset.sum_congr rfl; intro r _; rw [hA_eq r]; push_cast; rfl
      rw [hsA] at h1
      exact sub_eq_zero.mp h1
    · have h2 := hc_ok.2
      rw [evalDotNat_eq_sum] at h2
      push_cast at h2
      have hsB : (∑ r : Fin p.1, (splitΔ2 p i.1 j.1 : ZMod M) * (splitB p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
          ∑ r : Fin p.1, ((Δ2 * (splitWitness p i j).2.2 r : ℤ) : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
        apply Finset.sum_congr rfl; intro r _; rw [hB_eq r]; push_cast; rfl
      rw [hsB, huinv_eq] at h2
      exact sub_eq_zero.mp h2
  · rintro ⟨um, hum, xm, hxA, hxB⟩
    refine ⟨um.val, ZMod.val_lt um, ?_⟩
    rw [Bool.and_eq_true, existsBelow_eq_true_iff]
    refine ⟨(checkUnitResBool_iff hb_mono hb_pr hMpos hl_idx hl_W (ZMod.val_lt um)).mpr (by rwa [ZMod.natCast_zmod_val]), ?_⟩
    refine ⟨(um⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, existsBelow_eq_true_iff]
    refine ⟨?_, ?_⟩
    · have hmul1 : ((um.val * (um⁻¹).val : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.mul_inv_of_unit _ hum.1, Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmul1
    · have hex_c := (exists_code_iff_exists_zmod p.1 M hMpos (fun y =>
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.1 k : ℤ) : ZMod M) * y k) + (splitβ1 p i.1 j.1 : ZMod M) = (d₁ : ZMod M) * um ∧
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.2 k : ℤ) : ZMod M) * y k) + (splitα1 p i.1 j.1 : ZMod M) = (d₂ : ZMod M) * um⁻¹)).mpr ⟨xm, hxA, hxB⟩
      obtain ⟨c, hc_lt, hcA, hcB⟩ := hex_c
      refine ⟨c, hc_lt, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        int_emod_toNat_eq_zero_iff hMpos, int_emod_toNat_eq_zero_iff hMpos]
      constructor
      · rw [evalDotNat_eq_sum]
        push_cast
        have hsA : (∑ r : Fin p.1, (splitΔ2 p i.1 j.1 : ZMod M) * (splitA p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
            ∑ r : Fin p.1, ((Δ2 * (splitWitness p i j).2.1 r : ℤ) : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
          apply Finset.sum_congr rfl; intro r _; rw [hA_eq r]; push_cast; rfl
        rw [hsA, ZMod.natCast_zmod_val, hcA, sub_self]
      · rw [evalDotNat_eq_sum]
        push_cast
        have hsB : (∑ r : Fin p.1, (splitΔ2 p i.1 j.1 : ZMod M) * (splitB p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
            ∑ r : Fin p.1, ((Δ2 * (splitWitness p i j).2.2 r : ℤ) : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
          apply Finset.sum_congr rfl; intro r _; rw [hB_eq r]; push_cast; rfl
        rw [hsB, ZMod.natCast_zmod_val, hcB, sub_self]

private lemma checkCase2bBool_iff {W : ℕ → Prop} {b : ℕ → ℕ}
    (hb_mono : StrictMono b) (hb_pr : ∀ i, Nat.Prime (b i))
    {p : QuadInput} {i j : Fin p.1} {M : ℕ} (hMpos : 0 < M)
    (hN0 : splitN p i.1 j.1 ≠ 0)
    {l : List (ℕ × Bool)} (hl_idx : l.map Prod.fst = expectedIdxList b M)
    (hl_W : ∀ q ∈ l, (q.2 = true ↔ W q.1))
    (hA_eq : ∀ k : Fin p.1, splitA p i.1 j.1 k.1 = (splitWitness p i j).2.1 k)
    (hB_eq : ∀ k : Fin p.1, splitB p i.1 j.1 k.1 = (splitWitness p i j).2.2 k) :
    let Δ2 := splitΔ2 p i.1 j.1
    checkCase2bBool b p i.1 j.1 M l = true ↔
      ∃ d₁ : ℤ, d₁ ∣ splitN p i.1 j.1 ∧ ∃ u : ZMod M, isUnitRes W b M u ∧
        ∃ x : Fin p.1 → ZMod M,
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.1 k : ℤ) : ZMod M) * x k) + (splitβ1 p i.1 j.1 : ZMod M) = (d₁ : ZMod M) * u ∧
          (∑ k : Fin p.1, ((Δ2 * (splitWitness p i j).2.2 k : ℤ) : ZMod M) * x k) + (splitα1 p i.1 j.1 : ZMod M) = ((splitN p i.1 j.1 / d₁ : ℤ) : ZMod M) * u⁻¹ := by
  intro Δ2
  unfold checkCase2bBool
  rw [existsBelow_eq_true_iff]
  constructor
  · rintro ⟨d, _, hd_ok⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Bool.or_eq_true] at hd_ok
    rcases hd_ok with ⟨⟨hd_pos, hd_mod⟩, hpos_or_neg⟩
    have hd_dvdN : d ∣ (splitN p i.1 j.1).natAbs := Nat.dvd_of_mod_eq_zero hd_mod
    have hmul_nat : (d : ℤ) * ((splitN p i.1 j.1).natAbs / d : ℕ) = ((splitN p i.1 j.1).natAbs : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvdN
    rcases hpos_or_neg with hpos | hneg
    · have hmul : (d : ℤ) * (if splitN p i.1 j.1 < 0 then -(((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)
          else (((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)) = splitN p i.1 j.1 := by
        split_ifs with hlt
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = -splitN p i.1 j.1 := by omega
          linarith
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = splitN p i.1 j.1 := by omega
          linarith
      have hd1_dvd : (d : ℤ) ∣ splitN p i.1 j.1 := ⟨_, hmul.symm⟩
      have hd2_eq : splitN p i.1 j.1 / (d : ℤ) =
          if splitN p i.1 j.1 < 0 then -(((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)
          else (((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ) := by
        conv_lhs => rw [← hmul]
        exact Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos))
      refine ⟨(d : ℤ), hd1_dvd, ?_⟩
      rw [hd2_eq]
      exact (checkDivisor2b_iff hb_mono hb_pr hMpos hl_idx hl_W hA_eq hB_eq _ _).mp hpos
    · have hmul : (-(d : ℤ)) * (if splitN p i.1 j.1 < 0 then (((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)
          else -(((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)) = splitN p i.1 j.1 := by
        split_ifs with hlt
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = -splitN p i.1 j.1 := by omega
          linarith
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = splitN p i.1 j.1 := by omega
          linarith
      have hd1_dvd : (-(d : ℤ)) ∣ splitN p i.1 j.1 := ⟨_, hmul.symm⟩
      have hd2_eq : splitN p i.1 j.1 / (-(d : ℤ)) =
          if splitN p i.1 j.1 < 0 then (((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ)
          else -(((splitN p i.1 j.1).natAbs / d : ℕ) : ℤ) := by
        conv_lhs => rw [← hmul]
        exact Int.mul_ediv_cancel_left _ (neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos)))
      refine ⟨-(d : ℤ), hd1_dvd, ?_⟩
      rw [hd2_eq]
      exact (checkDivisor2b_iff hb_mono hb_pr hMpos hl_idx hl_W hA_eq hB_eq _ _).mp hneg
  · rintro ⟨d₁, hd1_dvd, hrest⟩
    have hd1_ne : d₁ ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hd1_dvd; exact hN0 hd1_dvd
    have hd_pos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd1_ne
    have hd_dvdN : d₁.natAbs ∣ (splitN p i.1 j.1).natAbs := Int.natAbs_dvd_natAbs.mpr hd1_dvd
    have hd_le : d₁.natAbs ≤ (splitN p i.1 j.1).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hN0) hd_dvdN
    refine ⟨d₁.natAbs, Nat.lt_succ_of_le hd_le, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Bool.or_eq_true]
    refine ⟨⟨hd_pos, Nat.mod_eq_zero_of_dvd hd_dvdN⟩, ?_⟩
    have hmul_nat : (d₁.natAbs : ℤ) * ((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) =
        ((splitN p i.1 j.1).natAbs : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvdN
    rcases Int.natAbs_eq d₁ with hpos | hneg
    · left
      have hmul : (d₁.natAbs : ℤ) * (if splitN p i.1 j.1 < 0 then -(((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)
          else (((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)) = splitN p i.1 j.1 := by
        split_ifs with hlt
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = -splitN p i.1 j.1 := by omega
          linarith
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = splitN p i.1 j.1 := by omega
          linarith
      have hd2_eq : splitN p i.1 j.1 / d₁ =
          if splitN p i.1 j.1 < 0 then -(((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)
          else (((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ) := by
        have hd1_eq : d₁ = (d₁.natAbs : ℤ) := hpos
        conv_lhs => rw [hd1_eq, ← hmul]
        exact Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos))
      apply (checkDivisor2b_iff hb_mono hb_pr hMpos hl_idx hl_W hA_eq hB_eq _ _).mpr
      rw [← hd2_eq, ← hpos]
      exact hrest
    · right
      have hmul : (-(d₁.natAbs : ℤ)) * (if splitN p i.1 j.1 < 0 then (((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)
          else -(((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)) = splitN p i.1 j.1 := by
        split_ifs with hlt
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = -splitN p i.1 j.1 := by omega
          linarith
        · have : ((splitN p i.1 j.1).natAbs : ℤ) = splitN p i.1 j.1 := by omega
          linarith
      have hd2_eq : splitN p i.1 j.1 / d₁ =
          if splitN p i.1 j.1 < 0 then (((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ)
          else -(((splitN p i.1 j.1).natAbs / d₁.natAbs : ℕ) : ℤ) := by
        have hd1_eq : d₁ = -(d₁.natAbs : ℤ) := hneg
        conv_lhs => rw [hd1_eq, ← hmul]
        exact Int.mul_ediv_cancel_left _ (neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos)))
      apply (checkDivisor2b_iff hb_mono hb_pr hMpos hl_idx hl_W hA_eq hB_eq _ _).mpr
      rw [← hd2_eq, ← hneg]
      exact hrest

lemma clause_A_le_W {W : ℕ → Prop} {S : Set ℕ} {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hinS_comp : Computable inS)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (hb_comp : Computable b) (hb_mono : StrictMono b)
    (hb_pr : ∀ i, Nat.Prime (b i))
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)}) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let A := fun p => quadSplit p ∧ quadSol L p
    ∃ g : (QuadInput × Bool × List (ℕ × Bool)) → Prop,
      REPred g ∧ ∀ x : QuadInput, ∀ v : Bool,
        ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ A x)) := by
  intro L A
  have hSpr : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  let gBool : QuadInput × Bool × List (ℕ × Bool) → Bool := fun q =>
    decide (Encodable.encode (evalSplitOracle inS b q.1 q.2.2) = Encodable.encode (some q.2.1))
  have hg_comp : Computable gBool := by
    have hid : Computable (fun q : QuadInput × Bool × List (ℕ × Bool) => q) := Computable.id
    have hev : Computable (fun q : QuadInput × Bool × List (ℕ × Bool) => evalSplitOracle inS b q.1 q.2.2) := by
      have h := Computable.comp (computable_evalSplitOracle hinS_comp hb_comp)
        (Computable.pair (comp_fst hid) (comp_snd (comp_snd hid)))
      exact h
    have hsome : Computable (fun q : QuadInput × Bool × List (ℕ × Bool) => some q.2.1) := by
      have h := Computable.comp Computable.option_some (comp_fst (comp_snd hid))
      exact h
    exact computable_eq_primcodable hev hsome
  refine ⟨fun q => gBool q = true,
    (ComputablePred.computable_iff.mpr ⟨gBool, hg_comp, rfl⟩).to_re, ?_⟩
  intro p v
  change (∃ l : List (ℕ × Bool),
    decide (Encodable.encode (evalSplitOracle inS b p l) = Encodable.encode (some v)) = true ∧
    ∀ q ∈ l, (q.2 = true ↔ W q.1)) ↔ (v = true ↔ A p)
  simp only [decide_eq_true_eq, Encodable.encode_inj]
  unfold evalSplitOracle
  cases hsc : findSplitCode p with
  | none =>
    have hns : ¬ quadSplit p := (findSplitCode_none_iff p).mp hsc
    have hnA : ¬ A p := fun h => hns h.1
    dsimp only
    constructor
    · rintro ⟨l, hl, _⟩
      by_cases hlen : l.length = 0
      · simp only [hlen, ↓reduceIte, Option.some.injEq] at hl
        rw [← hl]
        exact ⟨by simp, fun h => absurd h hnA⟩
      · simp only [hlen, ↓reduceIte, reduceCtorEq] at hl
    · intro hiff
      have hv : v = false := by
        cases v with
        | false => rfl
        | true => exact absurd (hiff.mp rfl) hnA
      refine ⟨[], ?_, by simp⟩
      simp [hv]
  | some code =>
    dsimp only
    have hlt_code : code < p.1 * p.1 := (findBelow_eq_some_iff _ _ _ hsc).1
    have hp0 : 0 < p.1 := by
      by_contra h0
      have hpz : p.1 = 0 := by omega
      rw [hpz, Nat.zero_mul] at hlt_code
      exact Nat.not_lt_zero _ hlt_code
    let i : Fin p.1 := ⟨code / p.1, Nat.div_lt_of_lt_mul hlt_code⟩
    let j : Fin p.1 := ⟨Nat.mod code p.1, Nat.mod_lt code hp0⟩
    have his : isSplitAt p i j = true := findSplitCode_some hsc
    have hsp : quadSplit p := (decideSplit_iff p).mp (by
      unfold decideSplit
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨i, j, his⟩)
    have hA_eq : A p ↔ quadSol L p := and_iff_right hsp
    rw [hA_eq]
    have hw := quadSplit_of_isSplitAt his
    rcases hw with ⟨hD, hind, _, hAB⟩
    have hΔpos : 0 < quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j := by
      unfold isSplitAt at his
      simp only [Bool.and_eq_true, decide_eq_true_eq] at his
      exact his.1.1.1.1
    have hA_eq : ∀ k : Fin p.1, splitA p i.1 j.1 k.1 = (splitWitness p i j).2.1 k := by
      intro k; unfold splitA; rw [splitWitnessNat_eq p i j k (le_of_lt hΔpos)]
    have hB_eq : ∀ k : Fin p.1, splitB p i.1 j.1 k.1 = (splitWitness p i j).2.2 k := by
      intro k; unfold splitB; rw [splitWitnessNat_eq p i j k (le_of_lt hΔpos)]
    have hD_eq : splitD p i.1 j.1 = (splitWitness p i j).1 := by
      unfold splitD splitWitnessNat splitWitness
      dsimp only
      rw [quadMatNat_eq p i i, quadMatNat_eq p i j, quadMatNat_eq p j j]
      have hto : (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).natAbs =
          (quadMat p i j * quadMat p i j - quadMat p i i * quadMat p j j).toNat := by omega
      rw [hto]
      split_ifs <;> rfl
    have hL'_eq : ∀ k : Fin p.1, splitL' p i.1 j.1 k.1 = (splitWitness p i j).1 * quadLin p k := by
      intro k; unfold splitL'; rw [hD_eq, quadLinNat_eq p k]
    have hC'_eq : splitC' p i.1 j.1 = (splitWitness p i j).1 * quadConst p := by
      unfold splitC'; rw [hD_eq, quadConstNat_eq p]
    have hΔ2_eq : splitΔ2 p i.1 j.1 =
        (splitWitness p i j).2.1 i * (splitWitness p i j).2.2 j -
        (splitWitness p i j).2.1 j * (splitWitness p i j).2.2 i := by
      unfold splitΔ2; rw [hA_eq i, hB_eq j, hA_eq j, hB_eq i]
    have hΔ2_ne : splitΔ2 p i.1 j.1 ≠ 0 := by rw [hΔ2_eq]; exact sub_ne_zero.mpr hind
    have hα1_eq : splitα1 p i.1 j.1 =
        ((splitWitness p i j).1 * quadLin p i) * (splitWitness p i j).2.2 j -
        ((splitWitness p i j).1 * quadLin p j) * (splitWitness p i j).2.2 i := by
      unfold splitα1; rw [hL'_eq i, hB_eq j, hL'_eq j, hB_eq i]
    have hβ1_eq : splitβ1 p i.1 j.1 =
        (splitWitness p i j).2.1 i * ((splitWitness p i j).1 * quadLin p j) -
        (splitWitness p i j).2.1 j * ((splitWitness p i j).1 * quadLin p i) := by
      unfold splitβ1; rw [hA_eq i, hL'_eq j, hA_eq j, hL'_eq i]
    have hΔ3_eq : ∀ k : Fin p.1, splitΔ3 p i.1 j.1 k.1 =
        ((splitWitness p i j).2.1 i * (splitWitness p i j).2.2 j -
          (splitWitness p i j).2.1 j * (splitWitness p i j).2.2 i) *
          ((splitWitness p i j).1 * quadLin p k) -
        (((splitWitness p i j).1 * quadLin p i) * (splitWitness p i j).2.2 j -
          ((splitWitness p i j).1 * quadLin p j) * (splitWitness p i j).2.2 i) *
          (splitWitness p i j).2.1 k -
        ((splitWitness p i j).2.1 i * ((splitWitness p i j).1 * quadLin p j) -
          (splitWitness p i j).2.1 j * ((splitWitness p i j).1 * quadLin p i)) *
          (splitWitness p i j).2.2 k := by
      intro k; unfold splitΔ3; rw [hΔ2_eq, hL'_eq k, hα1_eq, hA_eq k, hβ1_eq, hB_eq k]
    cases hfk : findBelow (fun k => decide (splitΔ3 p (code / p.1) (Nat.mod code p.1) k ≠ 0)) p.1 with
    | some k_nat =>
      dsimp only
      have ⟨hk_lt, hk_ok⟩ := findBelow_eq_some_iff _ _ _ hfk
      simp only [decide_eq_true_eq] at hk_ok
      let k : Fin p.1 := ⟨k_nat, hk_lt⟩
      have hΔ3_ne : splitΔ3 p i.1 j.1 k.1 ≠ 0 := hk_ok
      set M := nonSPart inS (splitΔ3 p i.1 j.1 k.1).natAbs
      have hMpos : 0 < M := nonSPart_pos inS _
      have hcase1 : checkCase1Bool p i.1 j.1 M = true ↔ quadSol L p := by
        have hsol1 := split_case1_iff hinS hSpr hD hAB (i := i) (j := j) (k := k) (by
          rw [← hΔ3_eq k]; exact hΔ3_ne)
        dsimp only at hsol1
        rw [← hΔ3_eq k] at hsol1
        rw [hsol1]
        unfold checkCase1Bool
        rw [existsBelow_eq_true_iff, ← exists_code_iff_exists_zmod p.1 M hMpos]
        apply exists_congr
        intro c
        apply and_congr_right
        intro _
        rw [decide_eq_true_eq, int_emod_toNat_eq_zero_iff hMpos]
        rw [evalDotNat_eq_sum, evalDotNat_eq_sum, evalDotNat_eq_sum]
        push_cast
        have hsumA : (∑ r : Fin p.1, (splitA p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
            ∑ r : Fin p.1, ((splitWitness p i j).2.1 r : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
          apply Finset.sum_congr rfl; intro r _; rw [hA_eq r]
        have hsumB : (∑ r : Fin p.1, (splitB p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
            ∑ r : Fin p.1, ((splitWitness p i j).2.2 r : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
          apply Finset.sum_congr rfl; intro r _; rw [hB_eq r]
        have hsumL : (∑ r : Fin p.1, (splitL' p i.1 j.1 r.1 : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M)) =
            ∑ r : Fin p.1, (((splitWitness p i j).1 * quadLin p r : ℤ) : ZMod M) * ((Nat.mod (c / M ^ r.1) M : ℕ) : ZMod M) := by
          apply Finset.sum_congr rfl; intro r _; rw [hL'_eq r]
        rw [hsumA, hsumB, hsumL, hC'_eq]
        push_cast
        rfl
      constructor
      · rintro ⟨l, hl, _⟩
        by_cases hlen : l.length = 0
        · simp only [hlen, ↓reduceIte, Option.some.injEq] at hl
          rw [← hl, hcase1]
        · simp only [hlen, ↓reduceIte, reduceCtorEq] at hl
      · intro hiff
        refine ⟨[], ?_, by simp⟩
        simp only [List.length_nil, ↓reduceIte, Option.some.injEq]
        exact Bool.eq_iff_iff.mpr (hcase1.trans hiff.symm)
    | none =>
      dsimp only
      have hall0 : ∀ k : Fin p.1, splitΔ3 p i.1 j.1 k.1 = 0 := by
        intro k
        have hf := (findBelow_eq_none_iff _ _).mp hfk k.1 k.2
        simp only [decide_eq_false_iff_not, not_not] at hf
        exact hf
      have hquad_factor : ∀ x : Fin p.1 → ℚ,
          ((splitΔ2 p i.1 j.1 : ℚ) ^ 2 * ((splitWitness p i j).1 : ℚ)) * quadEval p 1 x =
            ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k : ℤ) : ℚ) * x k) + (splitβ1 p i.1 j.1 : ℚ)) *
            ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k : ℤ) : ℚ) * x k) + (splitα1 p i.1 j.1 : ℚ)) -
            (splitN p i.1 j.1 : ℚ) := by
        intro x
        have h1 : ((splitWitness p i j).1 : ℚ) * quadEval p 1 x =
            (∑ k, ((splitWitness p i j).2.1 k : ℚ) * x k) * (∑ k, ((splitWitness p i j).2.2 k : ℚ) * x k) +
            (∑ k, (splitL' p i.1 j.1 k.1 : ℚ) * x k) + (splitC' p i.1 j.1 : ℚ) := by
          rw [quadEval_one_eq, mul_add, mul_add, hAB x]
          have hLs : ((splitWitness p i j).1 : ℚ) * (∑ k, (quadLin p k : ℚ) * x k) =
              ∑ k, (splitL' p i.1 j.1 k.1 : ℚ) * x k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hL'_eq k]; push_cast; ring
          rw [hLs, hC'_eq]; push_cast; ring
        have hlin_comb : (splitΔ2 p i.1 j.1 : ℚ) * (∑ k, (splitL' p i.1 j.1 k.1 : ℚ) * x k) =
            (splitα1 p i.1 j.1 : ℚ) * (∑ k, ((splitWitness p i j).2.1 k : ℚ) * x k) +
            (splitβ1 p i.1 j.1 : ℚ) * (∑ k, ((splitWitness p i j).2.2 k : ℚ) * x k) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          have hk0 := hall0 k
          unfold splitΔ3 at hk0
          rw [hA_eq k, hB_eq k] at hk0
          have hkQ : (splitΔ2 p i.1 j.1 : ℚ) * (splitL' p i.1 j.1 k.1 : ℚ) =
              (splitα1 p i.1 j.1 : ℚ) * ((splitWitness p i j).2.1 k : ℚ) +
              (splitβ1 p i.1 j.1 : ℚ) * ((splitWitness p i j).2.2 k : ℚ) := by
            have := congrArg (fun t : ℤ => (t : ℚ)) hk0
            push_cast at this
            linarith
          linear_combination hkQ * x k
        have hA's : (∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k : ℤ) : ℚ) * x k) =
            (splitΔ2 p i.1 j.1 : ℚ) * (∑ k, ((splitWitness p i j).2.1 k : ℚ) * x k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; push_cast; ring
        have hB's : (∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k : ℤ) : ℚ) * x k) =
            (splitΔ2 p i.1 j.1 : ℚ) * (∑ k, ((splitWitness p i j).2.2 k : ℚ) * x k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; push_cast; ring
        have hNQ : (splitN p i.1 j.1 : ℚ) =
            (splitα1 p i.1 j.1 : ℚ) * (splitβ1 p i.1 j.1 : ℚ) -
            (splitΔ2 p i.1 j.1 : ℚ) ^ 2 * (splitC' p i.1 j.1 : ℚ) := by
          unfold splitN; push_cast; ring
        rw [mul_assoc, h1, hA's, hB's, hNQ]
        linear_combination (splitΔ2 p i.1 j.1 : ℚ) * hlin_comb
      have hscale_ne : ((splitΔ2 p i.1 j.1 : ℚ) ^ 2 * ((splitWitness p i j).1 : ℚ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hΔ2_ne)) (Int.cast_ne_zero.mpr hD)
      have hsol_prod : quadSol L p ↔
          ∃ x : Fin p.1 → ℚ, (∀ k, x k ∈ L) ∧
            ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k : ℤ) : ℚ) * x k) + (splitβ1 p i.1 j.1 : ℚ)) *
            ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k : ℤ) : ℚ) * x k) + (splitα1 p i.1 j.1 : ℚ)) =
            (splitN p i.1 j.1 : ℚ) := by
        apply exists_congr
        intro x
        apply and_congr_right
        intro _
        constructor
        · intro hq0
          have h := hquad_factor x
          rw [hq0, mul_zero] at h
          linarith
        · intro hprod
          have h := hquad_factor x
          rw [hprod, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_left hscale_ne
      by_cases hN0 : splitN p i.1 j.1 = 0
      · have hN0' : splitN p (code / p.1) (Nat.mod code p.1) = 0 := hN0
        simp only [hN0', ↓reduceIte]
        have hcase2a : checkCase2aBool inS p i.1 j.1 = true ↔ quadSol L p := by
          rw [hsol_prod, hN0, Int.cast_zero]
          have hA'nz : ∃ k : Fin p.1, splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k ≠ 0 := by
            by_contra hall
            push Not at hall
            have hi0 : (splitWitness p i j).2.1 i = 0 := (mul_eq_zero.mp (hall i)).resolve_left hΔ2_ne
            have hj0 : (splitWitness p i j).2.1 j = 0 := (mul_eq_zero.mp (hall j)).resolve_left hΔ2_ne
            apply hind; rw [hi0, hj0]; ring
          have hB'nz : ∃ k : Fin p.1, splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k ≠ 0 := by
            by_contra hall
            push Not at hall
            have hi0 : (splitWitness p i j).2.2 i = 0 := (mul_eq_zero.mp (hall i)).resolve_left hΔ2_ne
            have hj0 : (splitWitness p i j).2.2 j = 0 := (mul_eq_zero.mp (hall j)).resolve_left hΔ2_ne
            apply hind; rw [hi0, hj0]; ring
          have hor : (∃ x : Fin p.1 → ℚ, (∀ k, x k ∈ L) ∧
              ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k : ℤ) : ℚ) * x k) + (splitβ1 p i.1 j.1 : ℚ)) *
              ((∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k : ℤ) : ℚ) * x k) + (splitα1 p i.1 j.1 : ℚ)) = 0) ↔
              (∃ x : Fin p.1 → ℚ, (∀ k, x k ∈ L) ∧
                (∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k : ℤ) : ℚ) * x k) + (splitβ1 p i.1 j.1 : ℚ) = 0) ∨
              (∃ x : Fin p.1 → ℚ, (∀ k, x k ∈ L) ∧
                (∑ k : Fin p.1, ((splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k : ℤ) : ℚ) * x k) + (splitα1 p i.1 j.1 : ℚ) = 0) := by
            constructor
            · rintro ⟨x, hxL, hmul⟩
              rcases mul_eq_zero.mp hmul with h1 | h2
              · exact Or.inl ⟨x, hxL, h1⟩
              · exact Or.inr ⟨x, hxL, h2⟩
            · rintro (⟨x, hxL, h1⟩ | ⟨x, hxL, h2⟩)
              · exact ⟨x, hxL, by rw [h1, zero_mul]⟩
              · exact ⟨x, hxL, by rw [h2, mul_zero]⟩
          have hlinA := linear_sol_iff hinS hSpr (fun k : Fin p.1 => splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k)
            (splitβ1 p i.1 j.1) hA'nz
          have hlinB := linear_sol_iff hinS hSpr (fun k : Fin p.1 => splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k)
            (splitα1 p i.1 j.1) hB'nz
          dsimp only at hlinA hlinB
          rw [hor, hlinA, hlinB]
          unfold checkCase2aBool
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          have hgA : vecGcdNat (fun k => splitΔ2 p i.1 j.1 * splitA p i.1 j.1 k) p.1 =
              vecGcd (fun k : Fin p.1 => splitΔ2 p i.1 j.1 * (splitWitness p i j).2.1 k) := by
            rw [vecGcdNat_eq_vecGcd]
            congr 1; funext k; rw [hA_eq k]
          have hgB : vecGcdNat (fun k => splitΔ2 p i.1 j.1 * splitB p i.1 j.1 k) p.1 =
              vecGcd (fun k : Fin p.1 => splitΔ2 p i.1 j.1 * (splitWitness p i j).2.2 k) := by
            rw [vecGcdNat_eq_vecGcd]
            congr 1; funext k; rw [hB_eq k]
          rw [hgA, hgB,
            int_emod_toNat_eq_zero_iff (nonSPart_pos inS _),
            int_emod_toNat_eq_zero_iff (nonSPart_pos inS _),
            ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨l, hl, _⟩
          by_cases hlen : l.length = 0
          · simp only [hlen, ↓reduceIte, Option.some.injEq] at hl
            rw [← hl, hcase2a]
          · simp only [hlen, ↓reduceIte, reduceCtorEq] at hl
        · intro hiff
          refine ⟨[], ?_, by simp⟩
          simp only [List.length_nil, ↓reduceIte, Option.some.injEq]
          exact Bool.eq_iff_iff.mpr (hcase2a.trans hiff.symm)
      · have hN0' : splitN p (code / p.1) (Nat.mod code p.1) ≠ 0 := hN0
        simp only [hN0', ↓reduceIte]
        set Δ2 := splitΔ2 p i.1 j.1
        set M := nonSPart inS (Δ2 * Δ2 * Δ2).natAbs
        have hMpos : 0 < M := nonSPart_pos inS _
        have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
        have hΔ' : (Δ2 * (splitWitness p i j).2.1 i) * (Δ2 * (splitWitness p i j).2.2 j) -
            (Δ2 * (splitWitness p i j).2.1 j) * (Δ2 * (splitWitness p i j).2.2 i) =
            Δ2 * Δ2 * Δ2 := by
          have h1 : (splitWitness p i j).2.1 i * (splitWitness p i j).2.2 j -
              (splitWitness p i j).2.1 j * (splitWitness p i j).2.2 i = Δ2 := hΔ2_eq.symm
          linear_combination Δ2 * Δ2 * h1
        have hΔ'ne : (Δ2 * (splitWitness p i j).2.1 i) * (Δ2 * (splitWitness p i j).2.2 j) -
            (Δ2 * (splitWitness p i j).2.1 j) * (Δ2 * (splitWitness p i j).2.2 i) ≠ 0 := by
          rw [hΔ']; exact mul_ne_zero (mul_ne_zero hΔ2_ne hΔ2_ne) hΔ2_ne
        have hcase2b : ∀ l : List (ℕ × Bool),
            l.map Prod.fst = expectedIdxList b M →
            (∀ q ∈ l, (q.2 = true ↔ W q.1)) →
            (checkCase2bBool b p i.1 j.1 M l = true ↔ quadSol L p) := by
          intro l hl_idx hl_W
          have h1 := checkCase2bBool_iff hb_mono hb_pr hMpos hN0 hl_idx hl_W hA_eq hB_eq
          have h2 := split_case2b_iff hinS hSpr hS_pow hSupplyQ
            (A' := fun k : Fin p.1 => Δ2 * (splitWitness p i j).2.1 k)
            (B' := fun k : Fin p.1 => Δ2 * (splitWitness p i j).2.2 k)
            (r := splitβ1 p i.1 j.1) (s := splitα1 p i.1 j.1) (N := splitN p i.1 j.1)
            (i := i) (j := j) hN0 hΔ'ne
          dsimp only at h1 h2
          rw [hΔ'] at h2
          exact (h1.trans h2.symm).trans hsol_prod.symm
        constructor
        · rintro ⟨l, hl, hl_W⟩
          by_cases he : Encodable.encode (l.map Prod.fst) = Encodable.encode (expectedIdxList b M)
          · rw [ite_eq_left_iff.mpr (fun h => absurd he h)] at hl
            have hl_eq : checkCase2bBool b p i.1 j.1 M l = v := Option.some.inj hl
            have hl_idx : l.map Prod.fst = expectedIdxList b M := Encodable.encode_injective he
            rw [← hl_eq, hcase2b l hl_idx hl_W]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h he)] at hl
            cases hl
        · intro hiff
          classical
          let lW : List (ℕ × Bool) := (expectedIdxList b M).map (fun idx => (idx, decide (W idx)))
          have hlW_idx : lW.map Prod.fst = expectedIdxList b M := by
            simp [lW, List.map_map, Function.comp_def]
          have hlW_W : ∀ q ∈ lW, (q.2 = true ↔ W q.1) := by
            intro q hq
            obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hq
            simp
          refine ⟨lW, ?_, hlW_W⟩
          have he : Encodable.encode (lW.map Prod.fst) = Encodable.encode (expectedIdxList b M) :=
            congrArg Encodable.encode hlW_idx
          rw [ite_eq_left_iff.mpr (fun h => absurd he h)]
          exact congrArg some (Bool.eq_iff_iff.mpr ((hcase2b lW hlW_idx hlW_W).trans hiff.symm))

end PrimeQuadraticDecision
