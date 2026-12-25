import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

section lists

private theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem univIdentity_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem addBound_32 (hn : 0 < n) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) : DepZMODTheory.depthInProof_3 ι κ φ n s l
    ≤ n := by
  rcases l with m | c | castGt | matrixMvPolynomial | u <;> simp [DepZMODTheory.depthInProof_3] <;> omega

theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) ∈ (DepZMODTheory.univFilter_5 κ i : Finset
        (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)) := by
  simp [DepZMODTheory.univFilter_5]

theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (DepZMODTheory.univFilter_5 κ j : Finset (DepZMODTheory.BGtPrimePrimeSetoidData ι
    κ φ s)) ⊆ DepZMODTheory.univFilter_5 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [DepZMODTheory.univFilter_5] at hl ⊢
  exact hl.trans h

theorem subgroupInclusion_2 (i : Fin s) : (DepZMODTheory.univFilter_29 κ : Finset (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)) ⊆
    DepZMODTheory.univFilter_5 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u
      <;> simp [DepZMODTheory.univFilter_5, DepZMODTheory.univFilter_29] at hl ⊢

def subgroupMvPolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def subgroupInProof_22 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem evalEqSubgroup {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    eval (fun a => w (e.symm a)) (subgroupMvPolynomial e ρ u i l) = subgroupInProof_22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [subgroupMvPolynomial, subgroupInProof_22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem inrSubgroup (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (DepZMODTheory.constantTupleConstantFamily ι n s k + 1)) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = subgroupInProof_22 ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [eisensteinSeriesUpperHalfPlane, subgroupInProof_22]; split_ifs <;> rfl)

theorem subgroupInProof_46 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    subgroupInProof_22 ρ u i z l ≡ DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [subgroupInProof_22, DepZMODTheory.aevalMatrixDependent]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem inrInl_14 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (hl : l ∈ (DepZMODTheory.univFilter_5 κ j :
        Finset (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s))) :
    DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inl j)) l = DepZMODTheory.aevalMatrixDependent (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [DepZMODTheory.univFilter_5] at hl; simp [DepZMODTheory.aevalMatrixDependent, hl, hl.trans h])

theorem inlInr_42 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (hl : l ∈ (DepZMODTheory.univFilter_29 κ : Finset
        (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s))) :
    DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u (.inl ()) l = DepZMODTheory.aevalMatrixDependent (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [DepZMODTheory.univFilter_29] at hl <;> rfl

theorem elimTraceEnd_6 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ} (hy :
        DepZMODTheory.ZMODCondition_5 p n y' (DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u))
    {v w : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)} {l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s}
    (h : DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u v l = DepZMODTheory.aevalMatrixDependent (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ DepZMODTheory.depthInProof_3 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (addBound_32 hn l))

end spec

section logBound_167

private theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < DepZMODTheory.explicitBounds_16 k := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_16
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Impl 2))

private theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : DepZMODTheory.explicitBounds_16 k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Impl
  rw [div_le_one (by linarith)]
  unfold DepZMODTheory.explicitBounds_16
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : DepZMODTheory.explicitBounds_23 k s 1 ≤
    DepZMODTheory.explicitBounds_23 k s j := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_23
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold DepZMODTheory.explicitBounds_28; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)

end logBound_167

end ExplicitBounds.AtomDepTheory_2
