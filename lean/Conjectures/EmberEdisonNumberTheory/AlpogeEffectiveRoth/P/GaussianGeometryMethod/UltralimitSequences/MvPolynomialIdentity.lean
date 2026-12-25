module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem logPos_3 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem expBound_23 {t v : ℝ} (ht : 0 < t) (hvImpl : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hvImpl))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hvImpl] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hvImpl).1 h₁, by linarith⟩

theorem filterUpwardsEventually {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.FilterExpCondition_2 (coeffEqSupport u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  rw [div_lt_iff₀ hJImpl] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem filterInProof_17 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem finInProof_6 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (valuationSubringInProof.fin u).SubringLamCondition R :=
  ⟨filterInProof_17 hw h, filterUpwardsEventually h, fun _ e => nomatch e⟩

theorem tendstoGtLog_15 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem realZMODCondition_5 {Q Q' : ℕ → ℕ} {Z Z' : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.RealZMODCondition Q' Z Z' :=
  UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem mulLeCard_2 (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.detEqFromCols α = c b → R.RealZMODCondition (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal_2 (fun α => (d.hElimGt (d.detEqFromCols α)).1 ⟨α, rfl⟩) d.detEqFromCols c (fun b i => u b i ^ r) ?_
    (d.valuationIdentity_2 (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => filterInProof_17 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have hkjInProof := tendstoGtLog_15 (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨filterUpwardsEventually hkjInProof, (UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity hkjInProof).trans_lt (ht k)⟩

theorem mvPolynomialIdentity_10 (W : ConeActMulActionDepthData R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subInProof i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValuationCondition 𝔖 P)
    (ok : (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, ConeActMulActionDepthData.TowerConstantsImpl R 𝔖 (z α) ∧ 0 < R.logHeightLeFinrank_2 (z α)) {Z : σ → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarietiesImpl)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCondition (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarietiesImpl)⟩
  obtain ⟨p, fix, isOpenMemTarget⟩ := IsCompleteCAT0.distLeR (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (depthInProof_6 R.n r * r * √W.z2Impl)
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.projectiveVarieties_8, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine W.distLeMul_41 (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact realZMODCondition_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, isOpenMemTarget⟩

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
