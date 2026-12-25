module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Submodule2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
variable {R X Λ C T matrixSubmodule_2 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matrixSubmodule_2] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → submoduleInProof_6 l) → submoduleInProof_3}

lemma submoduleGt_87 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    submoduleInProof_4 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).selImpl (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma submoduleGt_55 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → submoduleInProof_6 l) → submoduleInProof_3) → Option Λ) (g : ((Λ → submoduleInProof_6 l) → submoduleInProof_3) → Option (Option (Option T)) → F) :
    submoduleInProof_4 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((hopImpl v c).selImpl (hst v) sl g).le hs fun _ => rfl

lemma submoduleGt_61 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    submoduleInProof_4 s fun κ (_ : Unit) => adjoinEqTop (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun u _ => adjoinEqTop (u ≠ 1)
  · exact submoduleGt_87 hst hs v i fun u => adjoinEqTop (u ≠ none)
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun _ _ => adjoinEqTop ((none : Option T) ≠ none)
  · exact submoduleGt_87 hst hs v i fun u => adjoinEqTop (u.join ≠ none)

lemma submoduleGtElim_5 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (valuationBound_5 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : CoeffConstantZeroCondition cardFactorial l (a + 1) J ⊕ U) :
    submoduleInProof_4 s fun κ (_ : Unit) => Sum.elim (cardFactorial_9 e cd (st v · κ) (op v · κ) cl j) (valuationBound_5 (integrableOnGtNorm (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun u _ => cardFactorial_11 e cd u k
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun u _ => elimIdentityInjective_2 e cd u k
  · exact submoduleGt_55 hst hopImpl hs v c (elimIdentityInjective e cd · k.1) fun u o => cl (if o = some none then none else elimIdentityInjective e cd u k.1) k.2
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun _ _ => valuationBound_5 none k
  · exact submoduleGt_87 hst hs v i fun _ => 0
  · exact submoduleGt_87 hst hs v i fun _ => 0
  · exact submoduleGt_87 hst hs v i fun _ => cl (some i) k.2
  · exact submoduleGt_87 hst hs v i fun u => valuationBound_5 u.join k

lemma cardLePow_33 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card matrixSubmodule_2 * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6Impl : card S + card U ≤ q) :
    card ((Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (matrixSubmodule_2 × ((lstCardFactorial_2 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ lstCardFactorial J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have hLeMulOfPosRightIdentity := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card matrixSubmodule_2 * card (lstCardFactorial_2 J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using subInProof_7 (by omega)).trans
      (by simp))
  have c2 : card (lstCardFactorial J M) ≤ card (lstCardFactorial_2 J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (subInProof_7 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have c3Impl : card matrixSubmodule_2 * card (lstCardFactorial J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mulLePow_27 c1 (aLePow_6 le_rfl))
  have ofNatCond : card (Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have ofNatCond_2 := le_refl (N * q ^ (10 * 100))
  have dvdRflAlg : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have dvdRflMk : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card matrixSubmodule_2),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card matrixSubmodule_2), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card matrixSubmodule_2 * card (lstCardFactorial_2 J M) = A, card matrixSubmodule_2 * card (lstCardFactorial J M) = B,
    card (Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) = D at *
  nb

lemma submoduleGtElim_4 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) (hJImpl : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {valuationBound_5 : Option T → U → F}
    (hd : valuationBound_5 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card matrixSubmodule_2 * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card (CoeffConstantZeroCondition cardFactorial l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    submoduleInProof_4 (N * q ^ 1020) fun κ (y : matrixSubmodule_2 × (Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × U)) =>
      y.2.elim (elimCanonicalHeights e cd γ (st · · κ) (op · · κ) cl y.1) fun z => valuationBound_5 (bindCanonicalHeights γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have isPrimeInProof_24 : 2 ^ J = 2 ^ m * 2 := by rw [hJImpl, pow_succ]
  have hMulEqZeroIdentity : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hLeMulOfPosRightIdentity := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have hZImpl : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (powBoundInProof_46 (by omega))
  have hEquivFinIff := submoduleGtEquivFin (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => arithmeticActionMatrixSubmodule (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (cardFactorial_9 e cd (st v · κ) (op v · κ) cl j) (valuationBound_5 (integrableOnGtNorm (st v · κ) j)))
    (submoduleGt_61 hst hopImpl hZImpl) (submoduleGtElim_5 e cd hst hopImpl hZImpl cl valuationBound_5) (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((cardIdentity_60 hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h9Impl h10Impl
  refine (hEquivFinIff.comp (submoduleInProof_4.submoduleCard_2 fun y => submoduleInProof_4.submoduleGt_11 (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (cardLePow_33 hγ h3 h5 h6Impl) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [elimCanonicalHeights, equivFinMatrixSubmodule, Sum.elim_inl]
    cases equivFinInProof_2 γ (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ)) (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases canonicalHeights_9 (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [bindCanonicalHeights, equivFinMatrixSubmodule, Sum.elim_inr, ofNatEqS hγ _ true]
    cases equivFinInProof_2 γ (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ)) (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases canonicalHeights_9 (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
