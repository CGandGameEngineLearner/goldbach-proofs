import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def elimInr_61 (r m : ℕ) :
    ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ : Set (elimInr (depInProof r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [depInProof] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [depInProof]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hvImpl⟩ := v
    have h₂ : j ≠ 0 := hvImpl
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem elimInrEqMul (r m : ℕ) :
    ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ : Set (elimInr (depInProof r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (elimInr_61 r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem elimInrIdentity_10 (r m : ℕ) : ElimInrCondition {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0} := by
  intro v hvImpl u _ hu
  simp only [Set.mem_ofPred_eq] at hvImpl ⊢
  omega

private theorem memOfPredEqSubtype {r m : ℕ} {S : Set (elimInr (depInProof r (m + 1)))} (hS : ElimInrCondition S) {y : elimInr (depInProof r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : ElimInrCondition (S \ {y}) := by
  intro v hvImpl u hu₁ hu₂
  refine ⟨hS v hvImpl.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hvImpl.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hvImpl.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem supportedConditionIdentity (hdrop : PrimeIsAlgClosedCondition_5) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : idealMvPowerSeries K (depInProof r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ submoduleDep p _ K 1 γ) (hδ : 0 < δ)
    (hLe_74 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (elimInr (depInProof r (m + 1)))) (c : ℝ), ElimInrCondition S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → SupportedCondition (idealDep p c Q) S →
      SupportedCondition (idealDep p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hHdropIdentity
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hHdropIdentity
  | succ n ih =>
    intro S c hS hsub hn hc hHdropIdentity
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hNeInProof : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hNeInProof)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hmax' : ∀ v ∈ S \ {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hvImpl =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hvImpl)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hstepImpl := hdrop p K r m S y Q c γ δ e hS hy0 hγ hδ hLe_74 he hpk hHdropIdentity
    have hcardS := Set.ncard_add_ncard_compl S
    have hCardIdentity_42 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hSPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (memOfPredEqSubtype hS hy0 hmax')
      (fun v hvImpl => ⟨hsub hvImpl, by rintro rfl; exact hy0 hvImpl⟩) hn' (by omega) hstepImpl
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem hdropHstart : ArithmeticCondition_84 := by
  intro hpowImpl hdrop p _ K _ _ _ r m Q γ δ e hQ hγ hδ hLe_74 he hp
  have hstart : SupportedCondition (idealDep p 0 Q) (Set.univ : Set (elimInr (depInProof r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [asIdealEqP], by rw [depEqOne]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hHdropIdentity := supportedConditionIdentity hdrop p K r m Q γ δ e hγ hδ hLe_74 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, elimInrEqMul]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hdegImpl⟩ :=
    hpowImpl p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (elimInrIdentity_10 r m) hγ hδ hLe_74 he hHdropIdentity
  rw [elimInrEqMul] at hdegImpl
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hdegImpl⟩

end Arithmetic.WittCoordinateVanishing
