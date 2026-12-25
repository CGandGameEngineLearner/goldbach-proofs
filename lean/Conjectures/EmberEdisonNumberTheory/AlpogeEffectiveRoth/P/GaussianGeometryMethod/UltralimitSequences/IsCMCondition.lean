module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.SubfieldGtElim
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
open IndexOfDiscreteTheory OfDiscreteFiniteIcoTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {κ τ : Type} [Fintype κ] [Fintype τ]
structure IsCMCondition (R : UltrafilterFilterAtTopUniformOnData) (X Y : κ → submoduleProjectiveVarieties) (W : τ → submoduleProjectiveVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCondition_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logHeightLeFinrank_2 fun i => Real.log (u i)
  transLt : R.FilterLogCondition y
  size : R.FilterLogCondition fun i => x i + Real.log (u i)
variable {X Y : κ → submoduleProjectiveVarieties} {W : τ → submoduleProjectiveVarieties} {x y w u}

private theorem IsCMCondition.tendstoGtLog_27 (h : R.IsCMCondition X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine (FilterExpCondition_2.filterGtLog ⟨c, ?_⟩).1
  filter_upwards [hc, h.hLogBound_4, oneLeLog_13] with i hc hu hJImpl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem IsCMCondition.tendstoGtFilter_5 (h : R.IsCMCondition X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 y)) := by
  have := h.transLt.tendstoGtAtTop_5.add (tendstoGtLog_8.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealQuotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem IsCMCondition.tendstoGtLog_20 (h : R.IsCMCondition X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logHeightLeFinrank_2 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendstoGtLog_27

private theorem IsCMCondition.tendstoGtLog_21 (h : R.IsCMCondition X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logHeightLeFinrank_2 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendstoGtLog_27

private theorem IsCMCondition.oneLeExp_8 (h : R.IsCMCondition X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18] with i hx hu hl hJImpl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJImpl, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem IsCMCondition.oneLeExp_4 (h : R.IsCMCondition X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendstoGtLog_8 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18, h3.eventually_lt h.tendstoGtLog_27 h.depth]
    with i hx hu hl hJImpl hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hJImpl] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJImpl, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem IsCMCondition.logGt_2 (h : R.IsCMCondition X Y W x y w u) : R.FilterLogCondition fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealQuotient, oneLeLog_13] with i h₁ h₂ h₃
    linarith

private theorem zIdentity_49 (Z : submoduleProjectiveVarieties) : coeffEqSupport (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem IsCMCondition.addGtLog_3 (h : R.IsCMCondition X Y W x y w u) (k : κ) :
    R.MeasureUniformOnCondition (X k + coeffEqSupport u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_4 h.logGt_2
  rwa [zIdentity_49, add_comm] at this
theorem IsCMCondition.addGtLog_2 (h : R.IsCMCondition X Y W x y w u) (k : κ) :
    R.MeasureUniformOnCondition (coeffEqSupport u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_8 h.size
  rwa [zIdentity_49] at this
theorem IsCMCondition.logIdentity_32 (h : R.IsCMCondition X Y W x y w u) : R.logHeightLeFinrank_2 (fun i => Real.log (u i)) ≤ R.logHeightLeFinrank_2 y ∧ R.logHeightLeFinrank_2 x = R.logHeightLeFinrank_2 y ∧
    R.logHeightLeFinrank_2 (fun i => x i + Real.log (u i)) = R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 (fun i => Real.log (u i)) ∧
    R.logHeightLeFinrank_2 (fun i => y i + Real.log (u i)) = R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtAtTop_5 ?_, limsupENNRealIdentity h.tendstoGtFilter_5,
    limsupENNRealIdentity (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupENNRealIdentity (h.tendstoGtLog_20 h.transLt.tendstoGtAtTop_5)⟩
  filter_upwards [h.hLogBound_4, oneLeLog_13, valuePos_18] with i hu hl hJImpl
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJImpl.le
theorem IsCMCondition.subfieldGtElim (h : R.IsCMCondition X Y W x y w u) :
    R.subfieldInProof_2 (Sum.elim (fun k => X k + coeffEqSupport u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logHeightLeFinrank_2 y - R.logHeightLeFinrank_2 fun i => Real.log (u i)) fun β => R.logHeightLeFinrank_2 (w β))) := by
  have hswap : R.LocMeasureCondition_2 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.hElimGt.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    subfieldGtElim_2 hswap h.oneLeExp_4 (h.tendstoGtLog_20 h.transLt.tendstoGtAtTop_5) (h.tendstoGtLog_21 h.tendstoGtFilter_5)
theorem IsCMCondition.subfieldGtElim_3 (h : R.IsCMCondition X Y W x y w u) :
    R.subfieldInProof_2 (Sum.elim (fun k => coeffEqSupport u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logHeightLeFinrank_2 y - R.logHeightLeFinrank_2 fun i => Real.log (u i)) fun β => R.logHeightLeFinrank_2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtAtTop_5)
theorem existsProjectiveVarietiesReal_2 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i))
    (detEqFromCols : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.MeasureUniformOnCondition_3 Z fun α i => ∏ b with c b = detEqFromCols α, Q b i) :
    ∃ H : κ → Set ProjectiveVarietiesImpl, ProjectiveVarietiesPairwiseCondition H ∧ ∀ b, ∀ g ∈ H b, ∀ α, detEqFromCols α = c b → R.RealZMODCondition (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MixedAlphabetIndex := fun b i => Finset.univ.image fun α => ResidueGeometry.coordIndex (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    exists_etaleChart detEqFromCols c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (FilterRealCondition.algebraMapInProof_6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
