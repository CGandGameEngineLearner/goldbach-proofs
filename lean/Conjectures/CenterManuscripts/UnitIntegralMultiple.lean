import Mathlib

import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldSystemVerification

open Conjectures.CenterManuscripts FieldSysCommon

private theorem castQComp : Computable (fun n : ℕ => (n:ℚ)) := by
  have step : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2+1) :=
    .mk (qadd.comp (Computable.snd.comp Computable.snd) (Computable.const 1))
  refine (Computable.id.nat_rec (Computable.const 0) step).of_eq ?_
  intro n
  change Nat.rec (0:ℚ) (fun _ x => x+1) n = (n:ℚ)
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← ih]

private theorem clear_positive {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, IsIntegral ℤ (((n+1 : ℕ) : K) / x) := by
  have h : IsAlgebraic ℤ x⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨z,hz,hi⟩ := h.exists_integral_multiple
  refine ⟨z.natAbs-1,?_⟩
  rw [Nat.sub_add_cancel (Int.natAbs_pos.mpr hz),div_eq_mul_inv]
  rw [zsmul_eq_mul] at hi
  rcases le_total 0 z with he|he
  · have eq : (z.natAbs : ℤ) = z := by omega
    rw [← Int.cast_natCast,eq]; exact hi
  · have eq : (z.natAbs : ℤ) = -z := by omega
    rw [← Int.cast_natCast,eq,Int.cast_neg,neg_mul]
    exact hi.neg

theorem Conjectures.CenterManuscripts.UnitIntegralMultiple : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ F : A × A →. ℕ, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → ∃ m ∈ F (l,b), 0 < m ∧ IsIntegral ℤ ((m : K) / val a b)) := by
  classical
  intro A P pol valid val Z
  obtain ⟨test,ct,ht⟩ := FieldIntegralDecision
  obtain ⟨inv,ci,hi⟩ := FieldPowerInverse
  let check (p : A × A) (n : ℕ) :=
    test (p.1,(inv p).map (fun x => ((n+1 : ℕ) : ℚ)*x))
  have cc : Computable₂ check := by
    refine .mk (ct.comp ((Computable.fst.comp Computable.fst).pair ?_))
    exact scaleVecC.comp (castQComp.comp (Computable.succ.comp Computable.snd))
      (ci.comp Computable.fst)
  obtain ⟨s,cs,hs⟩ := FieldSysCommon.search cc
  refine ⟨fun p => Part.map Nat.succ (s p),
    cs.map (g := fun _ n => Nat.succ n) (.mk (Computable.succ.comp Computable.snd)),?_⟩
  intro K fld nf a l b hv hb _
  have hinv : val a (inv (l,b)) = (val a b)⁻¹ := by
    apply mul_left_cancel₀ hb
    rw [mul_inv_cancel₀ hb]
    exact (hi K a l hv b hb).1
  have spec (n : ℕ) : check (l,b) n = true ↔ IsIntegral ℤ (((n+1 : ℕ) : K) / val a b) := by
    unfold check
    rw [ht K a l hv]
    change IsIntegral ℤ (Polynomial.aeval a
      (FieldSysCommon.pol ((inv (l,b)).map (((n+1 : ℕ) : ℚ) * ·)))) ↔ _
    rw [pol_scale,map_mul,Polynomial.aeval_C]
    change IsIntegral ℤ (algebraMap ℚ K ((n+1 : ℕ) : ℚ) * val a (inv (l,b))) ↔ _
    rw [hinv,map_natCast,div_eq_mul_inv]
  obtain ⟨n,hn⟩ := clear_positive (val a b)
  obtain ⟨k,hk,ok⟩ := hs (l,b) ⟨n,(spec n).mpr hn⟩
  exact ⟨k+1,(Part.mem_map_iff _).mpr ⟨k,hk,rfl⟩,Nat.succ_pos _,(spec k).mp ok⟩
