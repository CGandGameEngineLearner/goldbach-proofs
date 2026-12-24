import Conjectures.CenterManuscripts.GoelRationalQuotients.G36Rates

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat

open FieldSysCommon Computable

theorem qcodeC : Computable (fun x : ℚ ↦ (x.num,x.den)) := by
  classical
  let test (x : ℚ) (p : ℤ × ℕ) := good p ∧ mkRatSafe p = x
  have h : PrimrecRel test :=
    PrimrecPred.and (primrec_pos_coprime.comp
      (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
      (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst)
  obtain ⟨u,hu,hs⟩ := search h.decide.to_comp
  apply hu.of_eq_tot
  intro x
  have hx : test x (x.num,x.den) := ⟨⟨x.pos,x.reduced⟩,mkRatSafe_rat x⟩
  obtain ⟨p,hp,h⟩ := hs x ⟨_,decide_eq_true hx⟩
  have ht : test x p := of_decide_eq_true h
  have e : p = (x.num,x.den) := by
    rw [← ht.2, mkRatSafe_num ht.1, mkRatSafe_den ht.1]
  exact e ▸ hp

theorem qdivC : Computable₂ (fun x y : ℚ ↦ x/y) := by
  let test (t : ℚ × ℚ) (q : ℚ) := bif decide (t.2 = 0) then decide (q = 0)
    else decide (q * t.2 = t.1)
  have h : Computable₂ test :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp (snd.comp fst) (const 0))
      (Primrec.eq.decide.to_comp.comp snd (const 0))
      (Primrec.eq.decide.to_comp.comp (qmul.comp snd (snd.comp fst)) (fst.comp fst))).to₂
  have he (t : ℚ × ℚ) (q : ℚ) : test t q = true ↔ q = t.1 / t.2 := by
    by_cases hz : t.2 = 0
    · simp [test,hz]
    · simp [test,hz,eq_div_iff hz]
  obtain ⟨u,hu,hs⟩ := search h
  change Computable (fun t : ℚ × ℚ ↦ t.1/t.2)
  apply hu.of_eq_tot
  intro t
  obtain ⟨q,hq,ho⟩ := hs t ⟨_,(he t _).mpr rfl⟩
  exact (he t q |>.mp ho) ▸ hq

theorem qpowC : Computable₂ (fun x : ℚ ↦ fun n : ℕ ↦ x^n) := by
  have ch : Computable₂ (fun (t : ℚ × ℕ) (p : ℕ × ℚ) ↦ p.2 * t.1) :=
    (qmul.comp (snd.comp snd) (fst.comp fst)).to₂
  change Computable (fun t : ℚ × ℕ ↦ t.1^t.2)
  apply (Computable.nat_rec snd (const 1) ch).of_eq
  rintro ⟨x,n⟩
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

theorem seqC : Computable₂ seq := by
  have term : Computable₂ (fun (p : Terms × ℕ) (q : ℚ × ℚ) ↦ q.1 * q.2 ^ p.2) :=
    (qmul.comp (fst.comp snd) (qpowC.comp (snd.comp snd) (snd.comp fst))).to₂
  have add : Computable₂ (fun (_ : Terms × ℕ) (v : ℚ × ℚ) ↦ v.1 + v.2) :=
    (qadd.comp (fst.comp snd) (snd.comp snd)).to₂
  change Computable (fun p : Terms × ℕ ↦ seq p.1 p.2)
  apply (foldC (mapC fst term) (const 0) add).of_eq
  intro p
  simp [seq,List.sum_eq_foldr]

theorem weightC : Computable weight := by
  have u : Computable (fun x : ℚ ↦ x.num.natAbs) :=
    primrec_int_natAbs.to_comp.comp (fst.comp qcodeC)
  have v : Computable (fun x : ℚ ↦ x.den) := snd.comp qcodeC
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (u.comp fst) (v.comp fst)) (u.comp snd)) (v.comp snd)

theorem massC : Computable mass :=
  Primrec.nat_add.to_comp.comp list_length
    ((Primrec.list_sum Primrec.id).to_comp.comp (mapC Computable.id (weightC.comp snd).to₂))

theorem budgetC : Computable budget :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (massC.comp fst) (massC.comp (fst.comp snd)))
    ((Primrec.list_sum Primrec.id).to_comp.comp (snd.comp snd))

theorem capC : Computable cap := (p_splitCost Primrec.id).to_comp.comp budgetC

theorem horizonC : Computable horizon :=
  Primrec.nat_mul.to_comp.comp (const 2) ((p_cutoff Primrec.id).to_comp.comp capC)

theorem strideC : Computable stride :=
  Primrec.nat_mul.to_comp.comp (const 2) ((p_period Primrec.id).to_comp.comp capC)
end SparseRat
