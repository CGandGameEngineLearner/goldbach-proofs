import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SubgroupEquivDistConditionComp

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def depInProof_54 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : DepCarrierDepCarrier K dep → ℤ) :
    DepCarrierDepCarrier K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def depInProof_77 (u : ℤ) (β : FamElimInrDepNilData dep) (i : ℕ) (v : DepCarrierDepCarrier K dep → ℤ) :
    DepCarrierDepCarrier K dep → ℤ :=
  Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + u * v (zModGtSub K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqId (u : ℤ) : depInProof_54 K dep u 0 = id := by
  funext v x
  cases x <;> simp [depInProof_54]

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqUniv_2 (u : ℤ) :
    depInProof_54 K dep u (fun β => depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = univInProof K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqInl_3 (β : FamElimInrDepNilData dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  depEqInl_6 (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqRange_4 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : DepCarrierDepCarrier K dep → ℤ)
    (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depInProof_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depInProof_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp [depInProof_54, hi]

omit [Fintype ι] in
private theorem depEqUpdateTop (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (β : FamElimInrDepNilData dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depInProof_54 K dep u (c + Pi.single β 1) =
      depInProof_77 K dep u β (c β) ∘ depInProof_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, depInProof_77]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_4 u c v β le_rfl hc.le, hr]
    simp only [depInProof_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have hcondImpl : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FamElimInrDepNilData dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have hNeInProof : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depInProof_54, hcondImpl]
    · rfl

private theorem sumEqDep_2 (hs : DepCardDepData K dep τ) {q : Nat.Primes}
    {Z : DepCarrierDepCarrier K dep → submoduleInProof_63} {pt : A.X q} {u : ℤ} {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepImpl : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
      SubgroupEquivDistCondition Z pt (depInProof_77 K dep u β i) p δ) (N : ℕ) :
    ∀ c : FamElimInrDepNilData dep → ℕ, (∀ β, c β ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) → ∑ β, c β = N →
      SubgroupEquivDistCondition Z pt (depInProof_54 K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [depEqId] using explicitBounds_82
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! hallImpl
      simp [hallImpl] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have hTopEqBy : ∀ β', c₀ β' ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (oneLePow_4 hs (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
      omega
    have algebraMapInProof_147 := (ih c₀ hTopEqBy hInfinitePlaceEqLog).comp hZImpl (hstepImpl β (c₀ β) htop)
    rw [← depEqUpdateTop u c₀ β hQ, ← hsplit] at algebraMapInProof_147
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem univDep_3 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {q : Nat.Primes}
    {Z : DepCarrierDepCarrier K dep → submoduleInProof_63} {pt : A.X q} {u : ℤ} {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hstepImpl : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) → SubgroupEquivDistCondition Z pt
      (fun v => Function.update v (zModGtSub K dep β (i + 1))
        (v (zModGtSub K dep β (i + 1)) + u * v (zModGtSub K dep β i))) p δ) :
    SubgroupEquivDistCondition Z pt (univInProof K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : FamElimInrDepNilData dep, depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ K.Q ^ 15 :=
    calc ∑ β : FamElimInrDepNilData dep, depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ ∑ _β : FamElimInrDepNilData dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (oneLePow_4 hs _).2.1
      _ = Fintype.card (DepCarrier_2 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (cardBound_13 h hs).2.1
  have hN' : ((∑ β : FamElimInrDepNilData dep, depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algebraMapInProof_147 := sumEqDep_2 hs hZImpl hstepImpl _ _ (fun _ => le_rfl) rfl
  rw [depEqUniv_2] at algebraMapInProof_147
  exact algebraMapInProof_147.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ExplicitBounds.PrimeLevels
