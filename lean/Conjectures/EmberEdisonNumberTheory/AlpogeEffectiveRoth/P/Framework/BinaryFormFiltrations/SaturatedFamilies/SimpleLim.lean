module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubmonoidEndToReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
open submonoidEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : submonoidEnd Λ M}

structure SubmoduleColIdentityCondition (ξ : submonoidEnd Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).ringHomEqSupport ≠ ∞

theorem SubmoduleColIdentityCondition.matrixEqENNReal_2 (h : SubmoduleColIdentityCondition ξ) : ξ.matrixInProof_16 = ENNReal.ofReal (∫ a, (ξ.step a).ringHomEqSupport.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (L2Filtration.integrableGtStep_3 h.fin (fun x => x.ringHomEqSupport.toReal) (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), matrixInProof_16]

theorem SubmoduleColIdentityCondition.transNeENNReal (h : SubmoduleColIdentityCondition ξ) : ξ.MatrixSubmonoidEndCondition := h.matrixEqENNReal_2.trans_ne ENNReal.ofReal_ne_top

theorem SubmoduleColIdentityCondition.ioiDegIdentity_5 (h : SubmoduleColIdentityCondition ξ) : TotalDegreeTopCondition N z ξ = L2Filtration.integratedDegree (submonoidEndToReal N z) ξ := by
  have bot : (submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M)).toReal = 0 := by simp [botIdentity_7]
  have top : (submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M)).toReal = 0 := by simp [submonoidEndEqZero_2]
  unfold submonoidEndToReal
  rw [L2Filtration.ioiDegIdentity_2 h.fin (by simp [submonoidEndEqZero]) bot, L2Filtration.ioiDegIdentity_3 h.fin N fun v => submonoidEndEqZero v (z v),
    L2Filtration.ioiDegEqStep h.fin bot top, TotalDegreeTopCondition, submonoidEnd.ringHomEqSupport, h.matrixEqENNReal_2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem finToFinite {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) : SubmoduleColIdentityCondition (L2Filtration.ofLatticeElement x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2Filtration.stepEqBot_2]; split_ifs <;> simp)
  dg a := by
    rw [L2Filtration.stepEqBot_2]
    split_ifs <;> simp [submonoidEndEqZero_2, botIdentity_7, hx]

theorem simpleEq {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) : TotalDegreeTopCondition N z (L2Filtration.ofLatticeElement x) = submonoidEndToReal N z x := by
  rw [(finToFinite hx).ioiDegIdentity_5, L2Filtration.stepIocEq (submonoidEndEqZero_3 N z)]

theorem finOfFiniteImage (c : SaturatedFiltration M) (f : ℕ) : SubmoduleColIdentityCondition (c.submonoidEnd_3 Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := submonoidEndDistinct f _ (c.deg a)

def sublatticeSubmonoidEnd (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Sublattice (submonoidEnd_2 Λ M) where
  carrier := {x | x.ringHomEqSupport ≠ ∞}
  supClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).1
  infClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).2

theorem SubmoduleColIdentityCondition.box (h : SubmoduleColIdentityCondition ξ) (h' : SubmoduleColIdentityCondition η) :
    SubmoduleColIdentityCondition (ξ ⊞₂ η) ∧ TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := L2Filtration.ioiDegBound (submonoidEndToReal N z) (sublatticeSubmonoidEnd Λ M) (submonoidEndEqZero_3 N z)
    (fun _ hx _ hy => addBound_212 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : SubmoduleColIdentityCondition (ξ ⊞₂ η) := ⟨L2Filtration.rangeStep_4 h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.ioiDegIdentity_5, h'.ioiDegIdentity_5, simple.ioiDegIdentity_5]⟩

theorem SubmoduleColIdentityCondition.valueNonnegPolynomialLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : SubmoduleColIdentityCondition ξ) :
    SubmoduleColIdentityCondition (ξ.valueNonnegPolynomialLe d) ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := by
  have simple : SubmoduleColIdentityCondition (ξ.valueNonnegPolynomialLe d) :=
    ⟨L2Filtration.rangeStep_6 _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (submonoidEnd_2.finGenLe d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.ioiDegIdentity_5, simple.ioiDegIdentity_5, submonoidEnd.valueNonnegPolynomialLe, L2Filtration.ioiDegIdentity]
  refine L2Filtration.ioiDegBound_2 h.fin (submonoidEndEqZero_3 N z) ?_ ?_ fun a => submonoidEndBound_5 N z d (h.dg a)
  · rw [L2Filtration.botIdentity_2 _ (submonoidEnd_2.clsIdentitySubmonoidEndEq d), submonoidEndEqZero_3]
  · simp only [submonoidEnd_2.submonoidEndEqTop_3, submonoidEndEqSum, FiniteMassSubmoduleSystem.LaxHom.mapFiltration, L2Filtration.measurableSndEq]

theorem continuousGtSum : Continuous fun ξ : submonoidEnd Λ M => ∑ v ∈ N, isIntegralToSubring v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (radius (z v))
    fun ξ η => sub_le_iff_le_add'.1 (subLeDist_5 ξ η v (z v))).continuous

theorem limTendstoLe {x : ℕ → submonoidEnd Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).MatrixSubmonoidEndCondition) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ TotalDegreeTopCondition N z (x n)) :
    ξ.MatrixSubmonoidEndCondition ∧ c ≤ TotalDegreeTopCondition N z ξ := by
  have lim := (((continuousGtSum N z).tendsto ξ).comp hx).sub hc
  have curBound : ∀ n, (x n).matrixInProof_16.toReal ≤ ∑ v ∈ N, isIntegralToSubring v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, isIntegralToSubring v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (curBound n)
  have bound : ξ.matrixInProof_16 ≤ ENNReal.ofReal (∑ v ∈ N, isIntegralToSubring v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.matrixLeLiminf x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (curBound n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def submonoidEnd_5 (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : SaturatedFiltration M) : ℝ :=
  ∑ v ∈ N, isIntegralToSubring v (z v) (c.submonoidEnd_3 Λ f) - c.ringHomEqSupport / Λ.Q f

theorem subLeSubLeftLe (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c ≤ TotalDegreeTopCondition N z (c.submonoidEnd_3 Λ f) :=
  sub_le_sub_left (c.matrixENNRealLe f).2 _

theorem tendstoBound_9 (h : ξ.MatrixSubmonoidEndCondition) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (TotalDegreeTopCondition N z ξ)) ∧
      ∀ n, low n ≤ submonoidEnd_5 Λ N z (f n) (c n) := by
  choose f _ c isOpenMemTarget torsionPoints using fun n : ℕ => ξ.distLeAdd_15 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ isOpenMemTarget n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (torsionPoints n) _⟩
  simpa only [add_zero, Function.comp_apply, TotalDegreeTopCondition] using (((continuousGtSum N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.ringHomEqSupport)

theorem addBound_18 (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : MatrixSubmonoidEndCondition (ξ ⊞₂ η) ∧ TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, hlowImpl, le⟩ := tendstoBound_9 N z h
  obtain ⟨f', c', optionEquivLeftNeAeval, lim', hLowIdentity_3, le'⟩ := tendstoBound_9 N z h'
  have box := fun n => (finOfFiniteImage (Λ := Λ) (c n) (f n)).box N z (finOfFiniteImage (c' n) (f' n))
  exact limTendstoLe N z ((continuousGt.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.transNeENNReal) (hlowImpl.add hLowIdentity_3) fun n =>
      (add_le_add ((le n).trans (subLeSubLeftLe N z _ _)) ((le' n).trans (subLeSubLeftLe N z _ _))).trans (box n).2

theorem lowLimLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : ξ.MatrixSubmonoidEndCondition) :
    (ξ.valueNonnegPolynomialLe d).MatrixSubmonoidEndCondition ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := by
  obtain ⟨f, c, low, lim, hlowImpl, le⟩ := tendstoBound_9 N z h
  have grImpl := fun n => (finOfFiniteImage (Λ := Λ) (c n) (f n)).valueNonnegPolynomialLe N z d
  exact limTendstoLe N _ (((L2Filtration.lipschitzWithInProof _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (grImpl n).1.transNeENNReal) hlowImpl fun n => ((le n).trans (subLeSubLeftLe N z _ _)).trans (grImpl n).2

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
