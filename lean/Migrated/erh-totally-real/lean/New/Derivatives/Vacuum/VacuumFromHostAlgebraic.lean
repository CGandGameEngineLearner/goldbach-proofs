import New.Derivatives.Vacuum.HostThetaVacuum
import New.Derivatives.Vacuum.VacuumFromOneStage

/-!
# The integral vacuum from algebraic readings of one theta function of the host field

`New.Parameters.hasIntegralVacuum_of_hostSection_isAlgebraic`: let `S : ERH.HostSection P b₀` be a
theta function of the host field `P.F = k(√−δ)` (a function on `ℂ^(InfinitePlace k)`, no stage of
the tower) and `lam ≠ 0` a scalar such that all the readings `lam * S.reading y`, `y : P.F`, are
algebraic numbers. Then `P.HasIntegralVacuum`.

No integrality, no unit reading, no bound on conjugates and no object at any stage of the tower is
assumed. The proof: the frame vector of stage `0` built on `S` has values that are products of host
readings (`exists_frameVector_apply_eq_prod_reading`); a multiple of the vacuum of stage `0` is a
finite sum of translates of it with roots of unity (`exists_smul_vac_eq_sum`), so its readings are
algebraic; then `hasIntegralVacuum_of_oneStage_isAlgebraic`.
-/

open NumberField Complex

noncomputable section

namespace New.Parameters

open Finset Space WeilData ThetaTori Fintype
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **A multiple of the vacuum of a stage with algebraic readings, from algebraic host readings.**
If `lam * S.reading y` is algebraic for every `y : P.F`, then at every stage `s` some nonzero
multiple of the vacuum has algebraic values at all finite adelic points. -/
theorem exists_isAlgebraic_vacuum_of_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (h_alg : ∀ y : P.F, IsAlgebraic ℚ (lam * S.reading y)) (s : ℕ) :
    ∃ c ≠ (0 : ℂ), ∀ x : Unit → 𝔸f (P.E s),
      IsAlgebraic ℚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x)) := by
  classical
  let L : ℕ := (NumberField.discr k).natAbs * b₀
  have hL : 0 < L :=
    Nat.mul_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) (Nat.pos_of_ne_zero hb₀)
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨F, hF_mem, hF_eq, hF_per, hF_val⟩ := exists_frameVector (P := P) (s := s) S hb₀ V
  let F_lam : 𝒮 V := (lam ^ (P.q₁ s * P.q₁ s)) • F
  have hF_ne : F ≠ 0 := fun h0 ↦ by simp [h0] at hF_val
  have hFlam_ne : F_lam ≠ 0 := smul_ne_zero (pow_ne_zero _ hlam) hF_ne
  have hFlam_apply (x : Unit → 𝔸f (P.E s)) :
      ∃ γ : Unit → P.E s,
        F_lam (finVec x) =
          ∏ i : Fin (P.q₁ s) × Fin (P.q₁ s),
            (lam * S.reading (P.relTraceMap s (P.zetaFrame s i) (γ ()) / (P.q₁ s : P.F))) := by
    obtain ⟨γ, hγ⟩ := exists_frameVector_apply_eq_prod_reading S (NeZero.ne (P.q₁ s))
      (isRelativeTightFrame_zetaFrame (P := P) (s := s)) hF_mem hF_eq x
    refine ⟨γ, ?_⟩
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_prod, Fintype.card_fin]
    dsimp only [F_lam]
    rw [V.smul_apply, hγ]
  -- the values of the frame vector are algebraic
  have hF_alg (x : Unit → 𝔸f (P.E s)) : IsIntegral ℚ (F_lam (finVec x)) := by
    obtain ⟨γ, hγ⟩ := hFlam_apply x
    rw [hγ]
    exact IsIntegral.prod _ fun i _ ↦ (h_alg _).isIntegral
  have hLq_ne : L * P.q₁ s ≠ 0 := mul_ne_zero hL.ne' (NeZero.ne (P.q₁ s))
  have hFlam_per : IsThetaFunction (star ((L * P.q₁ s : ℕ) : P.E s) • idealLattice (P.E s) Unit)
      (entireTheta F_lam) := by
    have hmul : P.q₁ s * (NumberField.discr k).natAbs * b₀ = L * P.q₁ s := by
      dsimp only [L]; ring
    have hF_per' : IsThetaFunction (star ((L * P.q₁ s : ℕ) : P.E s) • idealLattice (P.E s) Unit)
        (entireTheta F) := by rwa [← hmul]
    have h_eth : entireTheta F_lam = (lam ^ (P.q₁ s * P.q₁ s)) • entireTheta F := by
      ext z; simp [F_lam, entireTheta, mul_div_assoc]
    rw [h_eth]
    exact ⟨hF_per'.1.const_smul _, fun v hv ↦ by
      rw [map_smul, hF_per'.2 v hv]⟩
  obtain ⟨c, hc_ne, Γ, _, a, b, -, hc⟩ :=
    exists_smul_vac_eq_sum (V := V) (δ := ((L * P.q₁ s : ℕ) : P.E s)) (N := (L * P.q₁ s) ^ 2)
      (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) _) (pow_ne_zero 2 hLq_ne) (by simp [sq])
      hFlam_per hFlam_ne
  refine ⟨c, hc_ne, fun x ↦ ?_⟩
  obtain ⟨w', y, h_sum⟩ : ∃ (w' : Γ → 𝔸f (P.E s)) (y : Γ → Unit → 𝔸f (P.E s)),
      c * V.vacElem (finVec x) =
        ∑ j, stdLattice.selfDualAddChar (P.E s) (w' j) * F_lam (finVec (y j)) := by
    have h_eq := congrFun (congrArg DFunLike.coe hc) (finVec x)
    rw [V.smul_apply] at h_eq
    rw [h_eq]
    exact V.exists_sum_finHeisenbergOp_apply_eq a b x F_lam
  have h_root (j : Γ) : IsIntegral ℚ (stdLattice.selfDualAddChar (P.E s) (w' j) : ℂ) := by
    obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_ψf (E := P.E s) _).exists_pow_eq_one
    exact (ThetaTori.isAlgebraic_of_pow_eq_one hm.ne' hpow).isIntegral
  rw [h_sum]
  exact (IsIntegral.sum _ fun j _ ↦ (h_root j).mul (hF_alg (y j))).isAlgebraic

/-- **The integral vacuum from algebraic readings of one theta function of the host field.** For
every totally real `k`: if some nonzero multiple of the readings of a host theta section
`S : ERH.HostSection P b₀` consists of algebraic numbers, then `P.HasIntegralVacuum`. -/
theorem hasIntegralVacuum_of_hostSection_isAlgebraic {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (h_alg : ∀ y : P.F, IsAlgebraic ℚ (lam * S.reading y)) :
    P.HasIntegralVacuum := by
  obtain ⟨c, hc_ne, hc⟩ := exists_isAlgebraic_vacuum_of_hostSection S hb₀ hlam h_alg 0
  refine hasIntegralVacuum_of_oneStage_isAlgebraic (P := P) (s₀ := 0) hc_ne fun γ ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E 0),
      c * (stdSpace (P.E 0) Unit).vacElem (finVec x) =
        ratShift γ (c • (stdSpace (P.E 0) Unit).entireTheta (stdSpace (P.E 0) Unit).vacElem) 0 :=
    (Space.range_mul_vacElem_eq_range_ratShift (E := P.E 0) c).symm.subset ⟨γ, rfl⟩
  rw [← hx]
  exact hc x

end New.Parameters

end
