module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntervalIntegralHanti
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Local

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

section Closed
variable {T : ClosedSubmoduleSystem} {ρ : Type} [Fintype ρ]

theorem scalarColumnImageMembership (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.columnImage v ∈ T.C ρ := T.map_mem_C _ U h

theorem hSSIdentityMem : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := ClosedSubmoduleSystem.hSSIdentityMem
  rwa [nIdentity] at h

theorem scalarColumnImageIdentity_2 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v := ClosedSubmoduleSystem.mapMatrixEqUnits t _ h

theorem relIdentity_64 {P P' V : T.Sub ρ} (hP : T.IsPure P) (hP' : T.IsPure P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePos_4 : 0 ≤ ϑ) : T.rel P' (T.subInProof ϑ (P ⊔ V)) =
      T.rel (T.scale φ P') (P ⊔ (T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ClosedSubmoduleSystem.hSSIdentityMem
  have hLeSupOfLeRight := T.scale_mem_C ϑ _ ho
  have hIntermediateFieldIdentity : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ) ≤ T.scale φ (T.o.pow ρ) :=
    sup_le ((ClosedSubmoduleSystem.monotoneInProof φ hV ho).2 hVo) (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) ho)
  have e : (P ⊔ (T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ))) ⊓ T.scale φ (T.o.pow ρ) = T.scale φ (T.subInProof ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.supMemHSEq φ hIntermediateFieldIdentity hLeSupOfLeRight,
      ClosedSubmoduleSystem.supMemHSEq φ hP.1 hV, ClosedSubmoduleSystem.singleEqMul φ ϑ ho]
    ac_rfl
  have hle : T.scale φ P' ≤ T.scale φ (T.o.pow ρ) := (ClosedSubmoduleSystem.monotoneInProof φ hP'.1 ho).2 hP'.2.1
  have hIcoInclusion : T.subInProof ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem hIntermediateFieldIdentity hLeSupOfLeRight
  rw [← ClosedSubmoduleSystem.relEqENNReal φ hP'.1 hIcoInclusion, ← e]
  refine T.toMeasuredSubmoduleSystem.relIdentity_3 ?_
  rw [inf_comm _ (T.scale φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.scale (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.scale (ϑ * (n + 1)) (T.o.pow ρ)

theorem relBound_41 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsPure (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (hAddBound_24 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.scale (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ClosedSubmoduleSystem.hSSIdentityMem
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (hAddBound_24 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.scale (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.scale (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.scale (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have signIdentity : ∀ m : ℕ, (i : ℕ) < m → T.scale (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.scale (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (signIdentity n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.scale_le _ (by positivity) _ (hV k)).trans ((hAddBound_24 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((ClosedSubmoduleSystem.monotoneInProof _ (hV k) ho).2 (hVo k)).trans (signIdentity k h)))
    · exact (T.scale_le _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [relIdentity_64 (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) hValuePos_4]
    refine (T.toMeasuredSubmoduleSystem.relBound _ (up i)).trans (T.toMeasuredSubmoduleSystem.relBound_3 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.scale (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), rangeEqRel T.toMeasuredSubmoduleSystem hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toMeasuredSubmoduleSystem.relBound _ le_sup_left).trans <| T.toMeasuredSubmoduleSystem.relBound_3
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toMeasuredSubmoduleSystem.relIdentity_7 B N

theorem grpOverBound_6 {M : FiniteMassSubmoduleSystem.{0} ℚ} (b : ClosedSubPurePureData M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.grpOver U).columnImage v ≤ b.grpOver (U.columnImage fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem repDegGt {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : Z.J s = jd s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (diteEqLeftOfFintypeGt Z.F s)

include hℓ in
theorem grpOverEqENNReal {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.scale (-a) (D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have hvImpl : GaussianRealCondition s.v := hs.2
  have hrk : (fun a => D.R.T.localRank (D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = stepCard s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [stepIdentity_12, (D.grpOverPrimes_2.pure _).2]
  obtain ⟨B, hAlgebraMapIdentity_8, hB, hvol⟩ := ClosedSubmoduleSystem.rangeEqCard
    (A := fun a => D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.grpOverPrimes_2.pure _).1)
    (fun _ _ h => D.grpOverPrimes_2.grpOver.monotone (antitoneInProof_9 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrableInProof_2 Z.rep.mass hvImpl _ _)
  have hupImpl := fun a => hB.2.1 _ ⟨a, rfl⟩
  have presheafInProof_2 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.fMembershipMem (hs.1 i)
  have hn := D.R.T.toLatticeSystem.submoduleSystemMembership (matrixMulApply_3 hvImpl) fun i => ClosedSubmoduleSystem.hSTendstoMem (-s.β i) (presheafInProof_2 i)
  have hle : (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ≤ B := atomBound fun i => by
    have hU := D.R.T.L_le_C _ (presheafInProof_2 i)
    have hsup := D.R.rangeGt_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) (hs.1 i)
    have hB' := D.R.T.scale_mem_C (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.scale (s.β i) B).comap (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_comap_mem_C _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (comapSubmoduleIff.1 ?_)
      have hb := (D.grpOverPrimes_2.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.grpOverPrimes_2.pure (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.grpOverPrimes_2.grpOver ((Z.F (s.x i)).step a)).columnImage (fun j => s.v j i) ≤
          D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (grpOverBound_6 D.grpOverPrimes_2 _ _).trans (D.grpOverPrimes_2.grpOver.monotone ?_)
        simpa only [add_sub_cancel_right] using stepBoundInProof_18 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc columnImage (fun j => s.v j i) (D.R.T.scale (-a) (D.R.mvPolynomialEqLam (s.x i) a))
          = D.R.T.scale (-a) ((D.grpOverPrimes_2.grpOver ((Z.F (s.x i)).step a)).columnImage fun j => s.v j i) := by
            rw [scalarColumnImageIdentity_2 _ _ hb, D.hGrpOverIdentity_3 _ _ (hs.1 i)]
        _ ≤ D.R.T.scale (-a) (D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (ClosedSubmoduleSystem.monotoneInProof _ (scalarColumnImageMembership _ hb) hS).2 h₂
        _ = D.R.T.scale (s.β i) (D.R.T.scale (-(a + s.β i)) _) := by
            rw [← ClosedSubmoduleSystem.singleEqMul _ _ hS]
            congr 1
            ring
        _ ≤ _ := (ClosedSubmoduleSystem.monotoneInProof _ (D.R.T.scale_mem_C _ _ hS) hB.1).2 (hupImpl _)
    have h₃ : (D.R.U (s.x i)).columnImage (fun j => s.v j i) ≤ D.R.T.scale (s.β i) B := comapSubmoduleIff.2 (h₁.trans inf_le_right)
    rw [← scalarColumnImageIdentity_2 _ _ hU]
    refine ((ClosedSubmoduleSystem.monotoneInProof _ (scalarColumnImageMembership _ hU) hB').2 h₃).trans_eq ?_
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ hB.1, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hB.1]
  refine ⟨B, hupImpl, ?_⟩
  have hidx := ClosedSubmoduleSystem.comapDistinctEqIntegralIdentity hAlgebraMapIdentity_8 hn
  rw [ClosedSubmoduleSystem.comapDistinct, D.R.T.rel_eq_zero_of_le hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← jd,
    ← repDegGt hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B hAlgebraMapIdentity_8).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toMeasuredSubmoduleSystem.relBound_2 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
