import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ArithmeticLeLog

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework MvPolynomial

variable [CardNatAbsCondition]

private theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJImpl : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem hJInProof_2 : CardCondition_57 := by
  intro mulNegOfNegOfPos ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 hAddLeL Q J pl w g τ γ M q y e ρ x hJImpl hτ hw
      hMStrictBound hyeImpl hρ
      hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivIdentity, hL⟩ := logBound_167 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardNatAbsCondition.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ J := by exact_mod_cast hJImpl
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardNatAbsCondition.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Impl : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ DepZMODTheory.explicitBounds_16 k / k := by
    have : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ 2 / (CardNatAbsCondition.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardNatAbsCondition.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := CardNatAbsCondition.factorialBound k; omega)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (maxLex x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, inlInProof_57 m]
  have htT : ∀ l, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (lexInProof (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (DepZMODTheory.constantTupleConstantFamily ι n s k + 1)) m, ((gp m : ℕ)) ≤
      DepZMODTheory.arithmeticExplicitInequalities (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have heightLeFinrank : ∀ l, (Q:ℝ) * (intLogHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Impl (hyeImpl l).2
  have hz0Impl : ∀ l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤
      ((lexInProof (κ := κ) x l : ℝ) - 1 /
      (CardNatAbsCondition.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Impl
  have hs0 : ∀ a : ℤ, (Q:ℝ) * intLogHeight a ≤ J → (Q:ℝ) * (intLogHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hplImpl : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hyeImpl (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0Impl
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((lexInProof (κ := κ) x l : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J ∧
      (Q : ℝ) * (intLogHeight (GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl v l) -
        ((GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨DepZMODTheory.aLeMul_5 hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · refine ⟨DepZMODTheory.aLeMul_2 NNReal.coe_one hJ0Impl (hplImpl j f) hHQQ_5, ?_⟩
      have h := heightLeFinrank (pl j f)
      rw [hQQ_2 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hvImpl : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          if_pos hji
        have logHeightLeFinrank : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_5 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := if_pos hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨DepZMODTheory.aLeMul_5 hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
      · have hvImpl : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          if_neg hji
        have logHeightLeFinrank : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_5 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := if_neg hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.mulLeJ_6 hAevalGtElim
          (DepZMODTheory.arithmeticLeLog_6 k (hgp gp m)) hL hOneDivIdentity hIdealEqPosOfNeZero hJ')⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.mulLeJ_2 hAevalGtElim
          (mulNegOfNegOfPos ι k _ (DepZMODTheory.arithmeticExplicitInequalities (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivIdentity hJ')⟩
    · have hvImpl : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hvImpl]
      exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.mulLeJ_6 hAevalGtElim
          (DepZMODTheory.arithmeticLeLog_6 k (hgp gp _)) hL hOneDivIdentity hIdealEqPosOfNeZero hJ')⟩
    · by_cases hji : j ≤ i
      · have hvImpl : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.mulLeJ_6 hAevalGtElim
            (DepZMODTheory.arithmeticLeLog_6 k (hgp gp m)) hL hOneDivIdentity hIdealEqPosOfNeZero hJ')⟩
      · have hvImpl : GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := if_neg hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
    · exact ⟨hz0Impl _, hs0 _ (DepZMODTheory.arithmeticLeJ hJ0Impl)⟩
  · intro v hvImpl
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvImpl i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change univFilterLex κ x i l = lexInProof (κ := κ) x l ∨
      (univFilterLex κ x i l = 0 ∧ GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold univFilterLex
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [DepZMODTheory.univFilter_5]) hl
      · exact absurd (by simp [DepZMODTheory.univFilter_5]) hl
      · exact absurd (by simp [DepZMODTheory.univFilter_5]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [DepZMODTheory.univFilter_5, h])
        exact if_neg hji
      · exact absurd (by simp [DepZMODTheory.univFilter_5]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hWMemM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * intLogHeight (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (CardNatAbsCondition.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => hMStrictBound (hq.trans hWMemM),
          DepZMODTheory.mulBoundInProof_173 NNReal.coe_one hJ0Impl hwJ hHQQ_5⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end ExplicitBounds.AtomDepTheory_2
