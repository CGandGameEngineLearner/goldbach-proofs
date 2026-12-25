module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.AlgebraMapIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {s : FilteredColumnSystem BinaryIndex ρ κ}

theorem PosTopCardEventuallyCurryIffData.sumBound_96 [Nonempty ρ] {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {j n : ℕ} {L K : ℝ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}
    (h : PosTopCardEventuallyCurryIffData φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ cardSSup φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logCard_8 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := existsNeIffZeroApply h.ne
  have h1 := (hπ.unfoldSupp h.pos h.ne).sumBound_60 s.β
  simp only [hπ.sumIdentity_165] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (logCard_8 φ s I j L n τ + ∑ i, inlInr_17 τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem logBound_254 (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 → MatrixSuppRowEventuallyCurryIffData s.v τ π →
    logCard_8 (polynomialGNonneg F.toTensorValuation (inlInr_8 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - negMulLogInProof (algebraMapIdentity_17 π n)) := by
  classical
  obtain ⟨K, hK⟩ := polynomialDistinct hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [logCard_8, hπ.negMulLogIdentity, sub_le_iff_le_add, div_le_iff₀' hn', polynomialGNonnegEqPolynomial]
  linarith [hK F j n L τ hj hL hn h0]

theorem primesLePadicValInt [Nonempty ρ] (F : Flat) (hs : s.IsAdmissible (LocalImpl I E)) (Φ : ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E))
    (hΦ : ∀ p {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (labelledTensor T (inlInr_8 E p.2 p.1)))
    (J : ColumnFunctional BinaryIndex)
    (hJImpl : ∀ β, Tendsto (fun p => cardSSup (Φ p) (s.withShifts β) I p.2 p.1) ultrafilterInProof (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → MoveCarrier E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ultrafilterInProof, PosTopCardEventuallyCurryIffData (Φ p) s I p.2 p.1 (n p) (τ p) ∧ MatrixSuppRowEventuallyCurryIffData s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsRowAllocation s.v (fun i => ∑ r, w r i) w ∧ IsShiftSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 (π p) (n p)) - negMulLogInProof (algebraMapIdentity_17 (π p) (n p)))) ultrafilterInProof
        (𝓝 (logWeightPlusEntropy s.v w)) := by
  obtain ⟨K, hK⟩ := logBound_254 hs
  have hJs : Tendsto (fun p => cardSSup (Φ p) s I p.2 p.1) ultrafilterInProof (𝓝 (J s)) := hJImpl s.β
  obtain ⟨w, hw, hcol, hLogNonneg_2⟩ := tendstoGt_16 (v := s.v) ultrafilterInProof (π := fun p => algebraMapIdentity_17 (π p) (n p))
    (tendstoGtFilter.mono_left filterBound_3) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, filterBound_3 (filterInProof_16 (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hlowImpl
      refine ⟨hπ.unfoldSupp ht.pos ht.ne, ?_⟩
      have h1 := ht.sumBound_96 (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : logCard_8 (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          logCard_8 (polynomialGNonneg F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integralInProof_9 _ (integralInProof_8 s p.2) (n p) (τ p)) ht.ne
        simp only [logCard_8, polynomialGNonnegEqPolynomial]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, hLogNonneg_2⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendstoGt_12 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hJImpl β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := cardBound_85 (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sumIdentity_165, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem flatIdentity_5 [Nonempty ρ] (C : LiouvilleFlatCertificate) (hs : s.IsAdmissible (LocalImpl I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L →
      ∃ n τ π, PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L n τ ∧ MatrixSuppRowEventuallyCurryIffData s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → GNonnegMonoGNonnegData (MoveCarrier E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j) → ℚ,
            (ψ ℓ).val T = sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) T (inlInr_8 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L - cardSSup (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 π n) - negMulLogInProof (algebraMapIdentity_17 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := inlInrIdentity_2 C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL hlowImpl => ?_⟩
  have hL0Impl : 0 < L := by linarith
  obtain ⟨n, τ, ht, differentiableOnEqExp⟩ := logBound_82 (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) hs hj hL0Impl K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have nonnegativeLeMax := ht.sumBound_96 (by linarith) hlowImpl
  rw [logCard_8, le_sub_iff_add_le, le_div_iff₀' hn, polynomialGNonnegEqPolynomial] at nonnegativeLeMax
  obtain ⟨π, h1, h2, h3, hdefImpl⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : MatrixSuppRowEventuallyCurryIffData s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := moveCarrier s I E j n τ
  have honeImpl (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L - cardSSup (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (labelledTensor x (inlInr_8 E j L)) -
          sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) x (inlInr_8 E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ cardSSup (ψ ℓ) s I j L := cardBound_85 (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [logCard_8, polynomialGNonnegEqPolynomial, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((hdefImpl P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right differentiableOnEqExp _) _)
    (c := n * (logWeightPlusEntropy s.v (algebraMapIdentity_17 π n) - negMulLogInProof (algebraMapIdentity_17 π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.negMulLogIdentity]
      simp only [logWeightPlusEntropy, algebraMapIdentity_17]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (honeImpl ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
