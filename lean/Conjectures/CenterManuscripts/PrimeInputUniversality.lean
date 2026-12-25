import Mathlib
import Conjectures.CenterManuscripts.PrimeInputUniversality.OrderNorm
import Conjectures.CenterManuscripts.PrimeInputUniversality.Construction

theorem Conjectures.CenterManuscripts.PrimeInputUniversality : (by
  classical
  exact ∃ S : Set ℕ, S.Infinite ∧ ComputablePred (fun q => q ∈ S) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧ ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S); ∀ n : ℕ, let Q := fun z : Fin (n+1) → K => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; let W := fun m : ℕ => Nat.Prime m ∧ ∃ (z : Fin (n+1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2+m*Q z)*y=1; REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) := by
  classical
  refine ⟨PrimeInputUniversality.S_univ, PrimeInputUniversality.S_univ_infinite,
    PrimeInputUniversality.S_univ_computable, PrimeInputUniversality.S_univ_prime_odd, ?_⟩
  intro K _ _ O hfin hden L n Q W
  have hSprime : ∀ q ∈ PrimeInputUniversality.S_univ, Nat.Prime q :=
    fun q hq => (PrimeInputUniversality.S_univ_prime_odd q hq).1
  refine ⟨PrimeInputUniversality.rePred_W O hfin hden PrimeInputUniversality.S_univ
    hSprime PrimeInputUniversality.S_univ_computable n, ?_⟩
  intro V hV
  let D : ℕ := Module.finrank ℚ K
  have hDpos : 0 < D := Module.finrank_pos
  obtain ⟨f, hf_comp, hf_ge, hf_iff⟩ :=
    PrimeInputUniversality.rePred_manyOne_univInf V hV D
  refine ⟨fun x => PrimeInputUniversality.bSeq (f x),
    PrimeInputUniversality.computable_bSeq.comp hf_comp, fun x => ?_⟩
  rw [hf_iff x]
  let i : ℕ := f x
  have hDi : D ≤ i := hf_ge x
  have hl_gt_D : D < PrimeInputUniversality.oddPrimeSeq i :=
    lt_of_le_of_lt hDi (PrimeInputUniversality.lt_oddPrimeSeq i)
  have hnot_dvd : ¬ PrimeInputUniversality.oddPrimeSeq i ∣ D := by
    intro hdvd
    have hle := Nat.le_of_dvd hDpos hdvd
    omega
  constructor
  · intro hU
    obtain ⟨q, hqS, k, hqk⟩ := PrimeInputUniversality.univInf_imp_exists_q i hU
    refine ⟨PrimeInputUniversality.bSeq_prime i,
      (PrimeInputUniversality.arity_reduction L n (PrimeInputUniversality.bSeq i)).mpr ?_⟩
    have hq_prime : Nat.Prime q := hSprime q hqS
    have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
    have hkL : (k : K) ∈ L := L.natCast_mem k
    have hqinvL : (q : K)⁻¹ ∈ L := Algebra.subset_adjoin (Or.inr ⟨q, hqS, rfl⟩)
    refine ⟨(k : K), hkL, (q : K)⁻¹, hqinvL, ?_⟩
    have hcast : (2 : K) + (PrimeInputUniversality.bSeq i : K) * (k : K) = (q : K) := by
      exact_mod_cast hqk
    rw [hcast, mul_inv_cancel₀ hq0]
  · intro hW
    by_contra hnotU
    have hnot_sol := PrimeInputUniversality.not_sol_of_power_nonresidue
      O hfin hden PrimeInputUniversality.S_univ hSprime
      (PrimeInputUniversality.bSeq i) (PrimeInputUniversality.oddPrimeSeq i)
      (PrimeInputUniversality.bSeq_prime i) (PrimeInputUniversality.oddPrimeSeq_prime i)
      (PrimeInputUniversality.oddPrimeSeq_odd i) (PrimeInputUniversality.bSeq_not_mem_S_univ i)
      hnot_dvd (PrimeInputUniversality.bSeq_two_nonresidue i)
      (PrimeInputUniversality.not_univInf_imp_all_residue i hnotU)
    have hsol := (PrimeInputUniversality.arity_reduction L n (PrimeInputUniversality.bSeq i)).mp hW.2
    exact hnot_sol hsol
