module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.HAVal
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M)

theorem iSupMem {f : M.toSubmoduleSystem.subalgebraEnd} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, integrableGtNorm (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ analyticAtIdentity (G.oneLeFinrank i)) : f.1 w ∈ analyticAtIdentity S :=
  (G.mulIdentity_142 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem iSupMem_2 {f : M.toSubmoduleSystem.subalgebraEnd} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, integrableGtNorm (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ analyticAtIdentity (G.valuationStrictBound_2 i)) : f.1 w ∈ analyticAtIdentity S :=
  (G.mulIdentity_339 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem subalgebraEndLeS (S : M.Sub Unit) : integrableGtNorm (0 : M.toSubmoduleSystem.subalgebraEnd) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem leISupLe_2 {i l : ℤ} (h : i ≤ l) : integrableGtNorm (G.π l) ≤ G.oneLeFinrank i := le_iSup₂ (f := fun l (_ : l ≥ i) => integrableGtNorm (G.π l)) l h
theorem leISupLe_3 {i l : ℤ} (h : l < i) : integrableGtNorm (G.π l) ≤ G.valuationStrictBound_2 i := le_iSup₂ (f := fun l (_ : l < i) => integrableGtNorm (G.π l)) l h

theorem leRflMem (i : ℤ) (w : M.W) : (G.π i).1 w ∈ analyticAtIdentity (G.oneLeFinrank i) := leISupLe_2 G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem supportIdentityMem {i : ℤ} {w : M.W} (hw : w ∈ analyticAtIdentity (G.oneLeFinrank (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ analyticAtIdentity S :=
  iSupMem G (fun l hl => by rw [G.supportIdentity i l (by omega)]; exact subalgebraEndLeS S) hw

theorem eqOrNeSubMulMem {i : ℤ} {S : M.Sub Unit} (h₁ : G.valuationStrictBound_2 i ≤ S) (h₂ : S ≤ G.valuationStrictBound_2 (i + 1)) {w : M.W}
    (hw : w ∈ analyticAtIdentity S) : (G.π i).1 w ∈ analyticAtIdentity S := by
  have : (1 - G.π i).1 w ∈ analyticAtIdentity S := iSupMem_2 G (fun l hl => by
    rcases eq_or_ne i l with rfl | hNeInProof
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact subalgebraEndLeS S
    · rw [sub_mul, one_mul, G.supportIdentity i l hNeInProof, sub_zero]; exact (leISupLe_3 G (by omega)).trans h₁) (hALe h₂ hw)
  simpa using sub_mem hw this

theorem sumIdentity_139 (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.supportIdentity i l h

theorem icoMembership_4 (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtIdentity (G.oneLeFinrank T ⊔ G.valuationStrictBound_2 (-T)) := by
  have : (fun _ => w) ∈ (G.oneLeFinrank T ⊔ G.valuationStrictBound_2 T).1 := by rw [(G.isComplLinearMap T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hvImpl, h⟩ := SubmoduleSystem.Sub.addIff_3.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (iSupMem G (fun l hl => ?_) (iffIffSub_3.1 hu))
    (iSupMem_2 G (fun l hl => ?_) (iffIffSub_3.1 hvImpl))
  · rw [sub_mul, one_mul, sumIdentity_139, ite_eq_right (by simp; omega), sub_zero]
    exact (leISupLe_2 G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sumIdentity_139]
    split_ifs with h
    · rw [sub_self]; exact subalgebraEndLeS _
    · rw [sub_zero]
      exact (leISupLe_3 G (by simp at h; omega)).trans le_sup_right

def notInPrime (idealMvPolynomial_2 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.oneLeFinrank T ⊔ G.valuationStrictBound_2 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.oneLeFinrank i ⊓ idealMvPolynomial_2 i

variable {idealMvPolynomial_2 : ℤ → M.Sub Unit} {T : ℤ}

theorem wMemNotInPrime {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtIdentity (idealMvPolynomial_2 i)) : w ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := hALe le_sup_left (icoMembership_4 G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := sum_mem fun i hi =>
    hALe ((Finset.le_sup (f := fun i => G.oneLeFinrank i ⊓ idealMvPolynomial_2 i) hi).trans le_sup_right) ⟨leRflMem G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem sumMemNotInPrime (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ idealMvPolynomial_2 i) (h₂ : ∀ i, idealMvPolynomial_2 i ≤ G.valuationStrictBound_2 (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ analyticAtIdentity (G.oneLeFinrank (i + 1)) ∨ f j ∈ analyticAtIdentity (idealMvPolynomial_2 i) ∨ b j = c i) :
    (G.instMulIdentityCard c).1 (∑ j, f j) - ∑ j, b j • f j ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := by
  refine wMemNotInPrime G fun i hi => ?_
  have e : (G.π i).1 ((G.instMulIdentityCard c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.mulIdentity_78 c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (supportIdentityMem G hj _)
  · exact Submodule.smul_mem _ _ (eqOrNeSubMulMem G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem supLeCard {J : Type} (s : Finset J) (A : J → M.Sub Unit) : rank (s.sup A) ≤ ∑ j ∈ s, rank (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact FiniteMassSubmoduleSystem.rank_bot.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (addBound_38 _ _).trans (add_le_add le_rfl ih)

theorem notInPrimeLeIco : rank (notInPrime G idealMvPolynomial_2 T) ≤ rank (G.oneLeFinrank T) + rank (G.valuationStrictBound_2 (-T)) + ∑ i ∈ Finset.Ico (-T) T, rank (G.oneLeFinrank i ⊓ idealMvPolynomial_2 i) :=
  (addBound_38 _ _).trans (add_le_add (addBound_38 _ _) (supLeCard _ _))

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
