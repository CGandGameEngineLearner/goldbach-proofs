module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.InfDepth

@[expose] public section

open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory

variable {n : ℕ} (o : Fin n)

theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elimInProof_7 o t j : ℝ) * f j = t * f o := by
  simp [elimInProof_7, apply_ite NNReal.toReal]

theorem subMembershipIdentity_16 (t : ℝ≥0) (l : ℕ) : subMembership (elimInProof_7 o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [subMembership, Finset.sum_eq_single o (fun j _ hj => by simp [elimInProof_7, hj]) (by simp)]
  simp [elimInProof_7]

theorem addEqElim (i : ℕ) : infInProof o (i + 1) = infInProof o i + elimInProof_7 o 1 := by
  funext j
  simp only [infInProof, elimInProof_7, Pi.add_apply]
  split_ifs <;> simp

theorem subMembershipEqZero_3 (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : subMembership (infInProof o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [infInProof, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

theorem elimIdentity_72 (i : ℕ) (j : Fin n) : (infInProof o i j : ℝ) - elimInProof_7 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [infInProof, elimInProof_7, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infInProof o i j : ℝ) - elimInProof_7 o i j) * (infInProof o i j' - elimInProof_7 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((infInProof o i j : ℝ) - elimInProof_7 o i j) * (infInProof o i j' - elimInProof_7 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sumEqRange_2]
    simp only [elimIdentity_72]
    split_ifs <;> simp
  simp only [inner]
  rw [sumEqRange_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), rangeEqAdd_8]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
