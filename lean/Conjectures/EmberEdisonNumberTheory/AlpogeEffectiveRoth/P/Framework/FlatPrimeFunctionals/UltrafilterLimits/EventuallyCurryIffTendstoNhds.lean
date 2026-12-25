module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsMatrixDep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injectiveGtInlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × UniformDyadicSample I j => inlLab s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from UniformDyadicSample.injectiveCMFieldProperties h2, show r = r' from Sum.inr.inj h3]

def cMFieldPropertiesInlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : InjInjectiveCatData (MoveCarrier E) where
  U := ρ × κ × UniformDyadicSample I j
  X := MoveCarrier_2 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := inlLab s I E j u.1 u.2.1 u.2.2
  inj := injectiveGtInlLab s I E j

theorem inlEqSSup (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) :
    (cMFieldPropertiesInlLab s I E j).val φ (.inl false) (inlInProof_12 s I E j (.inl false)) = φ.sSupInProof_2 (tendstoGtElimDistinct s I E j) (inlInProof_12 s I E j) := by
  have h1 : (cMFieldPropertiesInlLab s I E j).evalEqSum = tendstoGtElimDistinct s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => hqEq Iff.rfl
  refine congrArg₂ φ.sSupInProof_2 h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [inlInProof_12]

def inlInProof_31 (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (v : Matrix ρ κ ℤ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) : RealDepData ρ κ E :=
  ⟨φ, v, cMFieldPropertiesInlLab s' I E j, inlInProof_12 s' I E j (.inl false), h⟩

theorem sSupEqInl (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) :
    φ.sSupInProof_2 (tendstoGtElimDistinct (s.directSum s') I E j) (inlInProof_12 (s.directSum s') I E j) =
      (inlInProof_31 φ s.v s' I j h).matrixDep_2 (cMFieldProperties_5 s.x I E j) fun i => s.β i - ioiLogUniv (s.x i) I j := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  rw [← inlEqSSup]
  refine (InjInjectiveCatData.injectiveInjEq (N := cMFieldPropertiesInlLab (s.directSum s') I E j) (N' := (inlInProof_31 φ s.v s' I j h).inlGt (cMFieldProperties_5 s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (RealDepData.inlGtNeZero_2 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (RealDepData.encodeBoundIffComapDistinct ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]) UniformDyadicSample.injectiveCMFieldProperties.eq_iff
      · exact and_congr (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]) UniformDyadicSample.injectiveCMFieldProperties.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [inlInProof_31, cMFieldPropertiesInlLab, inlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · rintro (_ | _) <;> rfl

theorem tendstoGtLam_7 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (derivMemW p.2 * (p.2 + 1)) + K' / p.1) filterInProof_2 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [derivMemW, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem valuePos_37 (j₀ : ℕ) : ∀ᶠ p in filterInProof_2, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
