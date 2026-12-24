import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv
section
section

open Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace MvPowerSeries

section subst

variable {σ R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_subst' {τ : Type*} {a : τ → MvPowerSeries σ R}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.subst a : MvPowerSeries τ R → MvPowerSeries σ R) := by
  classical
  have hc (e : σ →₀ ℕ) : (Function.support fun d : τ →₀ ℕ ↦
      MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i)).Finite := by
    have h1 := MvPowerSeries.coeff_subst_finite ha
      ((fun _ ↦ 1) : MvPowerSeries τ R) e
    simpa [Function.HasFiniteSupport, show ∀ d, MvPowerSeries.coeff (R := R) d
      ((fun _ ↦ 1) : MvPowerSeries τ R) = 1 from fun d ↦ rfl] using h1
  refine continuous_pi fun e ↦ ?_
  change Continuous fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f)
  have heq : (fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f))
      = fun f ↦ ∑ d ∈ (hc e).toFinset,
          MvPowerSeries.coeff d f * MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i) := by
    funext f
    rw [MvPowerSeries.coeff_subst ha, finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Set.Finite.coe_toFinset, Function.mem_support]
      exact fun h0 ↦ hd (by rw [h0, smul_zero])
  rw [heq]
  exact continuous_finsetSum _ fun d _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff R d).mul continuous_const

end subst

variable {σ R : Type*} [CommRing R]

theorem constantCoeff_subst_of_constantCoeff_zero {τ : Type*}
    {a : τ → MvPowerSeries σ R} (ha : HasSubst a)
    (ha' : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries τ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0 ?_]
  · simp
  · intro d hd
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, smul_eq_mul,
      Finset.prod_eq_zero hs (by
        rw [map_pow, ha' s, zero_pow (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hs)).ne']), mul_zero]

theorem continuous_pderiv [TopologicalSpace R] [IsTopologicalSemiring R] (s : σ) :
    Continuous (pderiv s : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun h : MvPowerSeries σ R ↦ coeff d (pderiv s h)
  simp only [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const

private theorem pderiv_subst_coe {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (p : MvPolynomial τ R) :
    pderiv s (subst a (p : MvPowerSeries τ R))
      = ∑ t : τ, subst a (pderiv t (p : MvPowerSeries τ R)) * pderiv s (a t) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hCc : subst a (C c : MvPowerSeries τ R) = C c := by
      rw [← coe_substAlgHom ha]
      exact (substAlgHom ha).commutes c
    have h0 : subst a (0 : MvPowerSeries τ R) = 0 := by
      rw [← MvPowerSeries.coe_substAlgHom ha]
      exact map_zero _
    rw [MvPolynomial.coe_C, hCc, pderiv_C]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [pderiv_C, h0, zero_mul]
  | add p q hp hq =>
    push_cast
    rw [MvPowerSeries.subst_add ha, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_add, MvPowerSeries.subst_add ha]
    ring
  | mul_X p i ih =>
    push_cast
    rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ih]
    have hexp (t : τ) : subst a (pderiv t ((p : MvPowerSeries τ R) * X i))
        = (if i = t then subst a (p : MvPowerSeries τ R) else 0)
          + a i * subst a (pderiv t (p : MvPowerSeries τ R)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
        MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
        MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha]
      split
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_one, mul_one]
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_zero, mul_zero]
    simp only [hexp, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

theorem pderiv_subst {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) := by
  let : UniformSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have key := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := τ) (R := R)
  have h1 : Continuous fun f : MvPowerSeries τ R ↦ pderiv s (subst a f) :=
    (continuous_pderiv s).comp (continuous_subst' ha)
  have h2 : Continuous fun f : MvPowerSeries τ R ↦
      ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) :=
    continuous_finsetSum _ fun t _ ↦
      ((continuous_subst' ha).comp (continuous_pderiv t)).mul_const _
  exact congrFun (key.equalizer h1 h2 (funext (pderiv_subst_coe ha s))) f

theorem pderiv_comm (s t : σ) (h : MvPowerSeries σ R) :
    pderiv s (pderiv t h) = pderiv t (pderiv s h) := by
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm d (Finsupp.single s 1) (Finsupp.single t 1)]
  rcases eq_or_ne s t with rfl | hst
  · ring
  · have h1 : (d + Finsupp.single s 1 : σ →₀ ℕ) t = d t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : (d + Finsupp.single t 1 : σ →₀ ℕ) s = d s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    rw [h1, h2]
    ring

theorem pderiv_subst_eq_zero {τ : Type*} [Finite τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (hz : ∀ t, pderiv s (a t) = 0) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = 0 := by
  cases nonempty_fintype τ
  rw [pderiv_subst ha]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hz t, mul_zero]

theorem coeff_X_mul_pderiv (s : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X s * pderiv s f) = ((d s : ℕ) : R) * coeff d f := by
  classical
  rw [mul_comm, show (X s : MvPowerSeries σ R) = monomial (Finsupp.single s 1) 1 from rfl,
    coeff_mul_monomial]
  rcases eq_or_ne (d s) 0 with h0 | h0
  · rw [ite_eq_right fun hle ↦ by simpa [h0] using Finsupp.single_le_iff.mp hle, h0]
    simp
  · have hle : Finsupp.single s 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0)
    rw [ite_eq_left hle, mul_one, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
      Finsupp.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
    ring

theorem coeff_sum_X_mul_pderiv [Fintype σ] (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (∑ s, X s * pderiv s f) = ((d.degree : ℕ) : R) * coeff d f := by
  rw [map_sum, Finset.sum_congr rfl fun s _ ↦ coeff_X_mul_pderiv s f d, ← Finset.sum_mul,
    Finsupp.degree_eq_sum]
  push_cast
  rfl

theorem coeff_rename_equiv {τ : Type*} (e : σ ≃ τ) (f : MvPowerSeries σ R) (d : τ →₀ ℕ) :
    coeff d (rename (⇑e) f) = coeff (Finsupp.equivMapDomain e.symm d) f := by
  have hemb : Finsupp.embDomain e.toEmbedding = Finsupp.equivMapDomain (M := ℕ) e := by
    funext v
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  have hd : Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) = d := by
    rw [hemb, ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self,
      Finsupp.equivMapDomain_refl]
  calc coeff d (rename (⇑e) f)
      = coeff (Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d))
          (rename (⇑e) f) := by rw [hd]
    _ = coeff (Finsupp.equivMapDomain e.symm d) f := coeff_embDomain_rename _ _ _

theorem rename_pderiv {τ : Type*} (e : σ ≃ τ) (s : σ) (f : MvPowerSeries σ R) :
    rename (⇑e) (pderiv s f) = pderiv (e s) (rename (⇑e) f) := by
  ext d
  rw [coeff_pderiv, coeff_rename_equiv, coeff_rename_equiv, coeff_pderiv]
  have h1 : Finsupp.equivMapDomain e.symm (d + Finsupp.single (e s) 1)
      = Finsupp.equivMapDomain e.symm d + Finsupp.single s 1 := by
    ext t
    classical
    simp [Finsupp.single_apply, e.injective.eq_iff]
  have h2 : Finsupp.equivMapDomain e.symm d s = d (e s) := by simp
  rw [h1, h2]

theorem map_pderiv {S : Type*} [CommRing S] (f : R →+* S) (s : σ) (g : MvPowerSeries σ R) :
    map f (pderiv s g) = pderiv s (map f g) := by
  ext d
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

end MvPowerSeries

end
end

-- EllipticCurves.Mathlib.Chabauty.AdicTopology
section
section

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

theorem IsAdic.isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero

theorem IsAdic.nonarchimedeanRing (hI : IsAdic I) : NonarchimedeanRing R := by
  simp only [IsAdic] at hI
  subst hI
  exact I.nonarchimedean

theorem IsAdic.isOpen_pow (hI : IsAdic I) (n : ℕ) :
    IsOpen ((I ^ n : Ideal R) : Set R) := by
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  exact (I.openAddSubgroup n).isOpen'

theorem IsAdic.isClosed_pow (hI : IsAdic I) (n : ℕ) :
    IsClosed ((I ^ n : Ideal R) : Set R) := by
  have hopen := hI.isOpen_pow n
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  have : NonarchimedeanRing R := I.nonarchimedean
  exact AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup hopen

theorem IsAdic.isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a := by
  suffices ∀ m : ℕ, ∃ n₀, ∀ n, n₀ ≤ n → a ^ n ∈ I ^ m by
    simpa [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
  exact fun m ↦ ⟨m, fun n hn ↦ Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha _)⟩

open Filter Topology in

theorem IsAdic.tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ}
    {g : γ → R} {e : γ → ℕ} (hg : ∀ i, g i ∈ I ^ e i) (he : Tendsto e l atTop) :
    Tendsto g l (𝓝 0) := by
  rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  filter_upwards [he.eventually_ge_atTop k] with i hi
  exact Ideal.pow_le_pow_right hi (hg i)

end
end

-- EllipticCurves.Mathlib.Chabauty.PadicInt
section
section

open IsLocalRing

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

theorem isAdic : IsAdic (maximalIdeal ℤ_[p]) := by
  rw [isAdic_iff]
  constructor
  · intro n
    refine Metric.isOpen_iff.mpr fun x hx ↦
      ⟨(p : ℝ) ^ (-n : ℤ), zpow_pos (mod_cast hp.out.pos) _, fun y hy ↦ ?_⟩
    rw [SetLike.mem_coe, maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← norm_le_pow_iff_mem_span_pow] at hx ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using nonarchimedean (y - x) x
      _ ≤ (p : ℝ) ^ (-n : ℤ) := max_le hy.le hx
  · intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨k, hk⟩ := exists_pow_neg_lt p hε
    refine ⟨k, fun x hx ↦ hball ?_⟩
    rw [SetLike.mem_coe, maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← norm_le_pow_iff_mem_span_pow] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact hx.trans_lt hk

instance instFactIsAdic : Fact (IsAdic (maximalIdeal ℤ_[p])) := ⟨isAdic⟩

end PadicInt

end
end

-- EllipticCurves.Mathlib.Chabauty.PSeries
section
section

open PowerSeries IsLocalRing Filter Topology
open scoped PowerSeries.WithPiTopology

namespace ChabautyColeman

namespace PSeries

variable {O : Type*} [CommRing O] [UniformSpace O]

noncomputable def eval (z₀ : O) (h : O⟦X⟧) : O :=
  PowerSeries.eval₂ (RingHom.id O) z₀ h

theorem eval_eq_eval₂ (z₀ : O) (h : O⟦X⟧) : eval z₀ h = PowerSeries.eval₂ (RingHom.id O) z₀ h :=
  rfl

@[simp]
theorem eval_coe (f : Polynomial O) (z₀ : O) : eval z₀ (f : O⟦X⟧) = f.eval z₀ := by
  rw [eval_eq_eval₂, eval₂_coe, Polynomial.eval₂_id]

@[simp]
theorem eval_C (r : O) (z₀ : O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r

@[simp]
theorem eval_X (z₀ : O) : eval z₀ (X : O⟦X⟧) = z₀ :=
  eval₂_X _ _

noncomputable def comp (k h : O⟦X⟧) : O⟦X⟧ :=
  PowerSeries.eval₂ (C (R := O)) k h

theorem comp_eq_eval₂ (k h : O⟦X⟧) : comp k h = PowerSeries.eval₂ (C (R := O)) k h := rfl

variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

instance instIsLinearTopology : IsLinearTopology O O :=
  (Fact.out : IsAdic (maximalIdeal O)).isLinearTopology

instance instNonarchimedeanRing : NonarchimedeanRing O :=
  (Fact.out : IsAdic (maximalIdeal O)).nonarchimedeanRing

theorem tendsto_mul_zero_of_tendsto_zero {ι : Type*} {l : Filter ι} {f g : ι → O}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun k ↦ f k * g k) l (𝓝 0) := by
  rw [IsLinearTopology.hasBasis_ideal.tendsto_right_iff] at hf ⊢
  intro I hI
  filter_upwards [hf I hI] with k hk
  exact I.mul_mem_right _ hk

theorem isClosed_maximalIdeal : IsClosed ((maximalIdeal O : Ideal O) : Set O) := by
  have := IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out 1
  simpa using this

theorem hasEval_of_mem {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O) : PowerSeries.HasEval z₀ :=
  (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem hz₀

theorem hasEval_of_constantCoeff_mem {k : O⟦X⟧} (hk : constantCoeff k ∈ maximalIdeal O) :
    PowerSeries.HasEval k :=
  MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (hasEval_of_mem hk)

variable [IsUniformAddGroup O] [CompleteSpace O]

theorem summable_of_mem_pow {f : ℕ → O} {m : ℕ}
    (hf : ∀ n, f n ∈ maximalIdeal O ^ (n - m)) : Summable f := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop,
    (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff]
  refine fun i _ ↦ eventually_atTop.mpr ⟨i + m, fun n hn ↦ ?_⟩
  exact Ideal.pow_le_pow_right (by lia) (hf n)

variable [T2Space O]

instance instIsAdicComplete : IsAdicComplete (maximalIdeal O) O :=
  ((Fact.out : IsAdic (maximalIdeal O)).isAdicComplete_iff).mpr ⟨‹_›, ‹_›⟩

example (g : O⟦X⟧) (hg : g.map (residue O) ≠ 0) :
    ∃ (W : Polynomial O) (u : O⟦X⟧), g.IsWeierstrassFactorization W u :=
  g.exists_isWeierstrassFactorization hg

variable [IsTopologicalRing O]
variable {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O)

include hz₀ in

theorem hasSum_eval (h : O⟦X⟧) :
    HasSum (fun k ↦ coeff k h * z₀ ^ k) (eval z₀ h) :=
  hasSum_eval₂ continuous_id (hasEval_of_mem hz₀) h

include hz₀ in
theorem eval_eq_tsum (h : O⟦X⟧) : eval z₀ h = ∑' k, coeff k h * z₀ ^ k :=
  (hasSum_eval hz₀ h).tsum_eq.symm

noncomputable def evalRingHom (hz₀ : z₀ ∈ maximalIdeal O) : O⟦X⟧ →+* O :=
  PowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

@[simp]
theorem evalRingHom_apply (h : O⟦X⟧) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h

theorem continuous_evalRingHom : Continuous (evalRingHom hz₀) := by
  rw [coe_evalRingHom]
  exact continuous_eval₂ (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

include hz₀

theorem eval_add (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ + h₂) = eval z₀ h₁ + eval z₀ h₂ := by
  simpa using map_add (evalRingHom hz₀) h₁ h₂

theorem eval_mul (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ * h₂) = eval z₀ h₁ * eval z₀ h₂ := by
  simpa using map_mul (evalRingHom hz₀) h₁ h₂

theorem eval_pow (h : O⟦X⟧) (n : ℕ) : eval z₀ (h ^ n) = eval z₀ h ^ n := by
  simpa using map_pow (evalRingHom hz₀) h n

theorem eval_sub (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂

omit hz₀

variable {k : O⟦X⟧} (hk : constantCoeff k ∈ maximalIdeal O)

include hk hz₀ in

theorem eval_comp (h : O⟦X⟧) : eval z₀ (comp k h) = eval (eval z₀ k) h := by
  have key := PowerSeries.comp_eval₂ WithPiTopology.continuous_C
    (hasEval_of_constantCoeff_mem hk) (continuous_evalRingHom hz₀)
    (φ := C (R := O)) (ε := (evalRingHom hz₀ : O⟦X⟧ →+* O))
  have h1 : (evalRingHom hz₀ : O⟦X⟧ →+* O).comp (C (R := O)) = RingHom.id O :=
    RingHom.ext fun r ↦ by simp
  have h2 := congrFun key h
  simpa [h1, eval_eq_eval₂, comp_eq_eval₂] using h2

include hk in

theorem constantCoeff_comp (h : O⟦X⟧) :
    constantCoeff (comp k h) = eval (constantCoeff k) h := by
  have hcont : Continuous (constantCoeff (R := O)) := by
    have := (WithPiTopology.uniformContinuous_coeff (R := O) 0).continuous
    simpa [funext_iff] using this
  have key := PowerSeries.comp_eval₂ WithPiTopology.continuous_C
    (hasEval_of_constantCoeff_mem hk) hcont
    (φ := C (R := O)) (ε := (constantCoeff : O⟦X⟧ →+* O))
  have h1 : (constantCoeff : O⟦X⟧ →+* O).comp (C (R := O)) = RingHom.id O :=
    RingHom.ext fun r ↦ by simp
  have h2 := congrFun key h
  simpa [h1, eval_eq_eval₂, comp_eq_eval₂] using h2

private lemma add_pow_eq {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (x + y) ^ n = x ^ n + n * x ^ (n - 1) * y
      + (∑ j ∈ Finset.range (n - 1), n.choose j * x ^ j * y ^ (n - 2 - j)) * y ^ 2 := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hsplit : ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n + 2 - j) * (n + 2).choose j
        = (∑ j ∈ Finset.range (n + 2 - 1),
              ((n + 2).choose j : R) * x ^ j * y ^ (n + 2 - 2 - j)) * y ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : n + 2 - j = (n - j) + 2 := by
        have := Finset.mem_range.mp hj; lia
      rw [hj2, pow_add]
      push_cast
      ring
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, hsplit]
    simp only [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self, pow_zero,
      show n + 2 - (n + 1) = 1 by lia, pow_one]
    push_cast
    ring

include hz₀ in

theorem eval_deriv {w : O} (hw : w ∈ maximalIdeal O) (h : O⟦X⟧) :
    ∃ r : O, eval (z₀ + w) h = eval z₀ h + eval z₀ (PowerSeries.derivative h) * w + r * w ^ 2 := by
  set c : ℕ → O := fun n ↦
    ∑ j ∈ Finset.range (n - 1), n.choose j * z₀ ^ j * w ^ (n - 2 - j) with hc

  have hmem (n : ℕ) : coeff n h * c n ∈ maximalIdeal O ^ (n - 2) := by
    refine Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    have hj2 : j + (n - 2 - j) = n - 2 := by
      have := Finset.mem_range.mp hj; lia
    have hmul := Ideal.mul_mem_mul (Ideal.pow_mem_pow hz₀ j)
      (Ideal.pow_mem_pow hw (n - 2 - j))
    rw [← pow_add, hj2] at hmul
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ hmul
  obtain ⟨r, hr⟩ := summable_of_mem_pow hmem
  refine ⟨r, ?_⟩

  have hB := hasSum_eval hz₀ h
  have hD := hasSum_eval hz₀ (PowerSeries.derivative h)
  have hD' : HasSum (fun (n : ℕ) ↦ (n : O) * coeff n h * z₀ ^ (n - 1) * w)
      (eval z₀ (PowerSeries.derivative h) * w) := by
    have h0 : (fun (n : ℕ) ↦ (n : O) * coeff n h * z₀ ^ (n - 1) * w) 0 = 0 := by simp
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, h0, PowerSeries.coeff_derivative, mul_comm, mul_assoc,
      mul_left_comm] using hD.mul_right w
  have hsum : HasSum (fun n ↦ coeff n h * (z₀ + w) ^ n)
      (eval z₀ h + eval z₀ (PowerSeries.derivative h) * w + r * w ^ 2) := by
    have := (hB.add hD').add ((hr.mul_right (w ^ 2)))
    convert this using 2 with n
    rw [add_pow_eq]
    ring
  exact (hasSum_eval (Ideal.add_mem _ hz₀ hw) h).unique hsum

include hz₀ in

theorem eval_sub_constantCoeff_mem (h : O⟦X⟧) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  obtain ⟨g, hg⟩ : (X : O⟦X⟧) ∣ h - PowerSeries.C (constantCoeff h) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  have key : eval z₀ h - constantCoeff h = z₀ * eval z₀ g := by
    rw [show eval z₀ h - constantCoeff h
        = eval z₀ (h - PowerSeries.C (constantCoeff h)) by rw [eval_sub hz₀, eval_C],
      hg, eval_mul hz₀, eval_X]
  rw [key]
  exact Ideal.mul_mem_right _ _ hz₀

end PSeries

end ChabautyColeman

section instantiation

open IsLocalRing in
example {p : ℕ} [Fact p.Prime] (h : PowerSeries ℤ_[p]) {z₀ : ℤ_[p]}
    (hz₀ : z₀ ∈ maximalIdeal ℤ_[p]) :
    HasSum (fun k ↦ PowerSeries.coeff k h * z₀ ^ k) (ChabautyColeman.PSeries.eval z₀ h) :=
  ChabautyColeman.PSeries.hasSum_eval hz₀ h

end instantiation

end
end

-- EllipticCurves.Mathlib.Chabauty.MvPSeries
section
section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

theorem Finsupp.tendsto_degree_cofinite {ι : Type*} [Finite ι] :
    Filter.Tendsto (Finsupp.degree : (ι →₀ ℕ) → ℕ) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_cofinite]
  exact (Finsupp.finite_of_degree_le b).subset fun d hd ↦ le_of_lt (by simpa using hd)

namespace ChabautyColeman

namespace MvPSeries

variable {σ : Type*} {O : Type*} [CommRing O] [UniformSpace O]

noncomputable def eval (z₀ : σ → O) (h : MvPowerSeries σ O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) z₀ h

@[simp]
theorem eval_coe (f : MvPolynomial σ O) (z₀ : σ → O) :
    eval z₀ (f : MvPowerSeries σ O) = MvPolynomial.eval z₀ f := by
  rw [eval, eval₂_coe, MvPolynomial.eval₂_id]

@[simp]
theorem eval_C (r : O) (z₀ : σ → O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r

@[simp]
theorem eval_X (z₀ : σ → O) (s : σ) : eval z₀ (X s) = z₀ s :=
  eval₂_X _ _ s

@[simp]
theorem eval_zero (z₀ : σ → O) : eval z₀ (0 : MvPowerSeries σ O) = 0 := by
  rw [show (0 : MvPowerSeries σ O) = C 0 from (map_zero _).symm, eval_C]

noncomputable def evalT (z : σ → O) (h : MvPowerSeries σ O) : O :=
  ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e

theorem evalT_eq_tsum (z : σ → O) (h : MvPowerSeries σ O) :
    evalT z h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e :=
  rfl

@[simp]
theorem evalT_zero (z : σ → O) : evalT z (0 : MvPowerSeries σ O) = 0 := by
  simp [evalT_eq_tsum]

@[simp]
theorem evalT_C (z : σ → O) (r : O) : evalT z (C r) = r := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single 0]
  · simp
  · intro d hd
    rw [coeff_C, ite_eq_right hd, zero_mul]

@[simp]
theorem evalT_X (z : σ → O) (s : σ) : evalT z (X s : MvPowerSeries σ O) = z s := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single (Finsupp.single s 1)]
  · simp [coeff_X, Finsupp.prod_single_index]
  · intro d hd
    rw [coeff_X, ite_eq_right hd, zero_mul]

@[simp]
theorem evalT_one (z : σ → O) : evalT z (1 : MvPowerSeries σ O) = 1 := by
  rw [show (1 : MvPowerSeries σ O) = C 1 from (map_one _).symm, evalT_C]

theorem decay_one : Tendsto (fun d ↦ coeff d (1 : MvPowerSeries σ O)) cofinite (𝓝 0) := by
  classical
  refine tendsto_nhds_of_eventually_eq ?_
  rw [eventually_cofinite]
  refine Set.Finite.subset (Set.finite_singleton 0) fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq] at hd
  simp only [Set.mem_singleton_iff]
  by_contra hne
  exact hd (by rw [coeff_one, ite_eq_right hne])

theorem decay_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e) [TendstoCofinite e]
    {h : MvPowerSeries σ O} (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Tendsto (fun x ↦ coeff x (rename e h)) cofinite (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ mem_cofinite.mpr ?_
  have h1 : {d : σ →₀ ℕ | coeff d h ∉ U}.Finite := by
    have h2 := tendsto_def.mp hh U hU
    rw [mem_cofinite] at h2
    exact h2.subset fun d hd ↦ hd
  refine ((h1.image (Finsupp.mapDomain e)).subset fun x hx ↦ ?_)
  rw [Set.mem_compl_iff, Set.mem_preimage] at hx
  by_cases hxr : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d, rfl⟩ := hxr
    refine ⟨d, ?_, rfl⟩
    rwa [Set.mem_ofPred_eq, ← coeff_embDomain_rename ⟨e, he⟩ h d,
      Finsupp.embDomain_eq_mapDomain]
  · rw [coeff_rename_eq_zero e h hxr] at hx
    exact absurd (mem_of_mem_nhds hU) hx

section substContinuity

variable [IsTopologicalRing O]

private lemma continuous_substAlgHom {τ : Type*} {a : τ → MvPowerSeries σ O}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.substAlgHom (R := O) (S := O) ha) := by
  rw [MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.continuous_subst' ha

end substContinuity

variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

theorem hasEval_of_mem [Finite σ] {z₀ : σ → O} (hz₀ : ∀ i, z₀ i ∈ maximalIdeal O) :
    MvPowerSeries.HasEval z₀ where
  hpow i := (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem (hz₀ i)
  tendsto_zero := by
    rw [Filter.cofinite_eq_bot]
    exact tendsto_bot

theorem tendsto_coeff_zero_of_mem_pow {h : MvPowerSeries σ O} {e : (σ →₀ ℕ) → ℕ}
    (hmem : ∀ d, coeff d h ∈ maximalIdeal O ^ e d) (he : Tendsto e cofinite atTop) :
    Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0) :=
  (Fact.out : IsAdic (maximalIdeal O)).tendsto_zero_of_mem_pow hmem he

variable [IsUniformAddGroup O] [CompleteSpace O]

theorem summable_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Summable fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (PSeries.tendsto_mul_zero_of_tendsto_zero hh)

theorem hasSum_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e) (evalT z h) :=
  (summable_evalT z hh).hasSum

variable [T2Space O] [IsTopologicalRing O]

theorem evalT_add (z : σ → O) {h₁ h₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d h₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d h₂) cofinite (𝓝 0)) :
    evalT z (h₁ + h₂) = evalT z h₁ + evalT z h₂ := by
  have hsum := (hasSum_evalT z hh₁).add (hasSum_evalT z hh₂)
  simp only [← add_mul, ← map_add] at hsum
  exact hsum.tsum_eq

theorem decay_mul {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    Tendsto (fun d ↦ coeff d (g₁ * g₂)) cofinite (𝓝 0) := by
  classical
  have s₁ : Summable fun d ↦ coeff d g₁ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₁
  have s₂ : Summable fun d ↦ coeff d g₂ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₂
  have hs : Summable fun n ↦ coeff n (g₁ * g₂) :=
    (summable_sum_mul_antidiagonal_of_summable_mul (s₁.mul_of_nonarchimedean s₂)).congr
      fun n ↦ (coeff_mul n g₁ g₂).symm
  exact hs.tendsto_cofinite_zero

theorem evalT_mul (z : σ → O) {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    evalT z (g₁ * g₂) = evalT z g₁ * evalT z g₂ := by
  classical
  have hprod := (hasSum_evalT z hh₁).mul_of_nonarchimedean (hasSum_evalT z hh₂)
  have hsig := (Equiv.hasSum_iff
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := σ →₀ ℕ))).mpr hprod
  have hg : HasSum (fun n : σ →₀ ℕ ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e)) (evalT z g₁ * evalT z g₂) := by
    refine hsig.sigma fun n ↦ ?_
    rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) fun kl ↦
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e)]
    exact hasSum_fintype _
  have hfun : (fun n : σ →₀ ℕ ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e))
      = fun n ↦ coeff n (g₁ * g₂) * n.prod fun s e ↦ z s ^ e := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, Finsupp.prod_add_index' (fun a ↦ pow_zero (z a)) (fun a b1 b2 ↦ pow_add (z a) b1 b2)]
    ring
  rw [hfun] at hg
  exact (hasSum_evalT z (decay_mul hh₁ hh₂)).unique hg

theorem decay_pow {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    Tendsto (fun d ↦ coeff d (g ^ n)) cofinite (𝓝 0) := by
  induction n with
  | zero => simpa using decay_one
  | succ n ih => rw [pow_succ]; exact decay_mul ih hh

theorem decay_prod {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    Tendsto (fun d ↦ coeff d (m.prod fun s e ↦ b s ^ e)) cofinite (𝓝 0) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using decay_one
  | single_add s n m' hs hn ih =>
    have hsplit : (Finsupp.single s n + m').prod (fun s' e ↦ b s' ^ e)
        = b s ^ n * m'.prod (fun s' e ↦ b s' ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (b a)) (fun a b1 b2 ↦ pow_add (b a) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (b s))
    rw [hsplit]
    exact decay_mul (decay_pow (hb s) n) ih

theorem evalT_pow (z : σ → O) {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    evalT z (g ^ n) = evalT z g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalT_one]
  | succ n ih => rw [pow_succ, pow_succ, evalT_mul z (decay_pow hh n) hh, ih]

theorem evalT_prod (z : σ → O) {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    evalT z (m.prod fun s e ↦ b s ^ e) = m.prod fun s e ↦ evalT z (b s) ^ e := by
  classical
  induction m using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, Finsupp.prod_zero_index, evalT_one]
  | single_add s n m' hs hn ih =>
    have hsplitb : (Finsupp.single s n + m').prod (fun s' e ↦ b s' ^ e)
        = b s ^ n * m'.prod (fun s' e ↦ b s' ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (b a)) (fun a b1 b2 ↦ pow_add (b a) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (b s))
    have hsplite : (Finsupp.single s n + m').prod (fun s' e ↦ evalT z (b s') ^ e)
        = evalT z (b s) ^ n * m'.prod (fun s' e ↦ evalT z (b s') ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (evalT z (b a)))
        (fun a b1 b2 ↦ pow_add (evalT z (b a)) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (evalT z (b s)))
    rw [hsplitb, hsplite, evalT_mul z (decay_pow (hb s) n) (decay_prod hb m'),
      evalT_pow z (hb s) n, ih]

variable {τ : Type*}

private theorem summable_subst_terms (z : τ → O) {a : σ → MvPowerSeries τ O}
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    Summable fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦
      coeff p.1 g * (coeff p.2 (p.1.prod fun s e ↦ a s ^ e) * p.2.prod fun s e ↦ z s ^ e) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [(Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  rw [eventually_cofinite]
  have hgk : {m : σ →₀ ℕ | coeff m g ∉ (maximalIdeal O ^ k : Ideal O)}.Finite := by
    have h := (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff.mp hg k
      trivial
    rwa [eventually_cofinite] at h
  have hEk : ∀ m : σ →₀ ℕ, {e : τ →₀ ℕ |
      coeff e (m.prod fun s e ↦ a s ^ e) * e.prod (fun s e ↦ z s ^ e)
        ∉ (maximalIdeal O ^ k : Ideal O)}.Finite := by
    intro m
    have hd : Tendsto (fun e ↦ coeff e (m.prod fun s e ↦ a s ^ e) * e.prod fun s e' ↦ z s ^ e')
        cofinite (𝓝 0) := PSeries.tendsto_mul_zero_of_tendsto_zero (decay_prod ha m)
    have h := (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff.mp hd k
      trivial
    rwa [eventually_cofinite] at h
  refine Set.Finite.subset (hgk.biUnion fun m _ ↦ (hEk m).image (Prod.mk m)) ?_
  rintro ⟨m, e⟩ hp
  simp only [Set.mem_ofPred_eq] at hp
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  refine ⟨m, fun hmem ↦ hp (Ideal.mul_mem_right _ _ hmem), e,
    fun hmem ↦ hp (Ideal.mul_mem_left _ _ hmem), rfl, rfl⟩

theorem evalT_subst (z : τ → O) {a : σ → MvPowerSeries τ O} (ha_subst : MvPowerSeries.HasSubst a)
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    evalT z (subst a g) = evalT (fun s ↦ evalT z (a s)) g := by
  classical
  have hsum := (summable_subst_terms z hg ha).hasSum
  have hbym := hsum.prod_fiberwise fun m ↦ (hasSum_evalT z (decay_prod ha m)).mul_left (coeff m g)
  have hw : HasSum (fun m ↦ coeff m g * evalT z (m.prod fun s e ↦ a s ^ e))
      (evalT (fun s ↦ evalT z (a s)) g) := by
    refine (hasSum_evalT (fun s ↦ evalT z (a s)) hg).congr_fun fun m ↦ ?_
    rw [evalT_prod z ha m]
  have hswap := (Equiv.prodComm (τ →₀ ℕ) (σ →₀ ℕ)).hasSum_iff.mpr hsum
  have hbye := hswap.prod_fiberwise fun e ↦ by
    have hFS := coeff_subst_finite ha_subst g e
    have hFin : (Function.support fun m ↦ coeff m g •
        coeff e (m.prod fun s e' ↦ a s ^ e')).Finite := by
      simpa only [Function.HasFiniteSupport] using hFS
    have hce : HasSum (fun m ↦ coeff m g * coeff e (m.prod fun s e' ↦ a s ^ e'))
        (coeff e (subst a g)) := by
      have hkey : HasSum (fun m ↦ coeff m g • coeff e (m.prod fun s e' ↦ a s ^ e'))
          (coeff e (subst a g)) := by
        rw [show coeff e (subst a g)
            = ∑' m, coeff m g • coeff e (m.prod fun s e' ↦ a s ^ e') by
          rw [tsum_eq_finsum hFin]; exact coeff_subst ha_subst g e]
        exact (summable_of_hasFiniteSupport hFS).hasSum
      simpa only [smul_eq_mul] using hkey
    exact (funext fun m ↦ mul_assoc (coeff m g) (coeff e (m.prod fun s e' ↦ a s ^ e'))
      (e.prod fun s e' ↦ z s ^ e')) ▸ hce.mul_right (e.prod fun s e' ↦ z s ^ e')
  exact hbye.tsum_eq.trans (hbym.unique hw)

variable {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀)

include hz₀ in

theorem hasSum_eval (h : MvPowerSeries σ O) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) (eval z₀ h) :=
  hasSum_eval₂ continuous_id hz₀ h

include hz₀ in
theorem eval_eq_tsum (h : MvPowerSeries σ O) :
    eval z₀ h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z₀ s ^ e :=
  (hasSum_eval hz₀ h).tsum_eq.symm

include hz₀ in

theorem evalT_eq_eval (h : MvPowerSeries σ O) : evalT z₀ h = eval z₀ h :=
  (hasSum_eval hz₀ h).tsum_eq

noncomputable def evalRingHom (hz₀ : MvPowerSeries.HasEval z₀) : MvPowerSeries σ O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id hz₀

theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id hz₀

@[simp]
theorem evalRingHom_apply (h : MvPowerSeries σ O) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h

theorem continuous_evalRingHom : Continuous (evalRingHom hz₀) := by
  rw [coe_evalRingHom]
  exact continuous_eval₂ (φ := RingHom.id O) continuous_id hz₀

include hz₀

theorem eval_add (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ + h₂) = eval z₀ h₁ + eval z₀ h₂ := by
  simpa using map_add (evalRingHom hz₀) h₁ h₂

theorem eval_mul (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ * h₂) = eval z₀ h₁ * eval z₀ h₂ := by
  simpa using map_mul (evalRingHom hz₀) h₁ h₂

theorem eval_pow (h : MvPowerSeries σ O) (n : ℕ) : eval z₀ (h ^ n) = eval z₀ h ^ n := by
  simpa using map_pow (evalRingHom hz₀) h n

theorem eval_sub (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂

include hz₀ in

theorem eval_sub_constantCoeff_mem (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  classical
  have htot := hasSum_eval hz₀ h
  have hupd := htot.update 0 0
  have hval : ∀ d : σ →₀ ℕ, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d
        ∈ maximalIdeal O := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Function.update_of_ne hd]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ _ ?_))
      · exact hmem i
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hmemsum : (∑' d, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d)
        ∈ maximalIdeal O :=
    tsum_mem PSeries.isClosed_maximalIdeal hval
  rw [hupd.tsum_eq] at hmemsum
  simpa [Finsupp.prod_zero_index, zero_sub, neg_add_eq_sub] using hmemsum

include hz₀ in

theorem eval_mem_maximalIdeal (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) (hcc : constantCoeff h ∈ maximalIdeal O) :
    eval z₀ h ∈ maximalIdeal O := by
  have := Ideal.add_mem _ (eval_sub_constantCoeff_mem hz₀ hmem h) hcc
  simpa using this

section algHomCompat

variable {τ : Type*} {ψ : MvPowerSeries τ O →ₐ[O] MvPowerSeries σ O} (hψ : Continuous ψ)

include hψ

theorem hasEval_eval_algHom :
    MvPowerSeries.HasEval fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  exact hXs ▸ MvPowerSeries.HasEval.X.map hcont

theorem eval_algHom (h : MvPowerSeries τ O) :
    eval z₀ (ψ h) = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have happ := congrFun (congrArg DFunLike.coe (MvPowerSeries.aeval_unique hcont)) h
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h1 : ((MvPowerSeries.aeval hz₀).comp ψ) h = eval z₀ (ψ h) := by
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h2 : (MvPowerSeries.aeval (MvPowerSeries.HasEval.X.map hcont)) h
      = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
    rw [← hXs]
    exact congrFun (MvPowerSeries.coe_aeval _) h
  rw [← h1, ← happ, h2]

end algHomCompat

section subst

variable {τ : Type*} {a : τ → MvPowerSeries σ O} (ha : MvPowerSeries.HasSubst a)

include ha

theorem hasEval_eval : MvPowerSeries.HasEval fun s ↦ eval z₀ (a s) := by
  have := hasEval_eval_algHom hz₀ (continuous_substAlgHom ha)
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

theorem eval_subst (h : MvPowerSeries τ O) :
    eval z₀ (MvPowerSeries.subst a h) = eval (fun s ↦ eval z₀ (a s)) h := by
  have := eval_algHom hz₀ (continuous_substAlgHom ha) h
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

end subst

end MvPSeries

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp
section
section

namespace MvPowerSeries

open Finset

variable {σ R : Type*} [CommRing R] {k : ℕ} {a E F : σ → MvPowerSeries σ R}

theorem leftInv_eq_rightInv (hE : HasSubst E) (hF : HasSubst a)
    (hFa : ∀ i, subst a (F i) = X i) (haE : ∀ i, subst E (a i) = X i) :
    E = F := by
  funext i
  calc E i = subst E (X i) := (subst_X hE i).symm
    _ = subst E (subst a (F i)) := by rw [hFa]
    _ = subst (fun t ↦ subst E (a t)) (F i) := subst_comp_subst_apply hF hE (F i)
    _ = subst (X : σ → MvPowerSeries σ R) (F i) := by simp only [haE]
    _ = F i := by rw [subst_self, id]

def AgreeBelow (k : ℕ) (f g : MvPowerSeries σ R) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < k → coeff e f = coeff e g

theorem AgreeBelow.mul {f f' g g' : MvPowerSeries σ R}
    (hf : AgreeBelow k f f') (hg : AgreeBelow k g g') :
    AgreeBelow k (f * g) (f' * g') := by
  classical
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpe : p.1 + p.2 = d := by simpa using hp
  have h1 : p.1.degree ≤ d.degree := hpe ▸ Finsupp.degree_mono le_self_add
  have h2 : p.2.degree ≤ d.degree := hpe ▸ Finsupp.degree_mono le_add_self
  rw [hf p.1 (h1.trans_lt hd), hg p.2 (h2.trans_lt hd)]

theorem AgreeBelow.pow {f g : MvPowerSeries σ R} (h : AgreeBelow k f g)
    (n : ℕ) : AgreeBelow k (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp [AgreeBelow]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem prod_pow_single_add (c : σ → MvPowerSeries σ R) (s : σ) (n : ℕ) (m' : σ →₀ ℕ) :
    (Finsupp.single s n + m').prod (fun s e ↦ c s ^ e)
      = c s ^ n * m'.prod fun s e ↦ c s ^ e := by
  rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (c a)) (fun a b₁ b₂ ↦ pow_add (c a) b₁ b₂)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero (c s))

theorem AgreeBelow.prod {b b' : σ → MvPowerSeries σ R}
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) (m : σ →₀ ℕ) :
    AgreeBelow k (m.prod fun s e ↦ b s ^ e) (m.prod fun s e ↦ b' s ^ e) := by
  induction m using Finsupp.induction with
  | zero => intro d _; simp
  | single_add s n m' hs hn ih =>
    rw [prod_pow_single_add, prod_pow_single_add]
    exact ((hbb s).pow n).mul ih

theorem constantCoeff_prod_pow_eq_zero {b : σ → MvPowerSeries σ R}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {m : σ →₀ ℕ} (hm : m ≠ 0) :
    constantCoeff (m.prod fun s e ↦ b s ^ e) = 0 := by
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_eq_zero hs ?_
  rw [map_pow, hb0, zero_pow (Finsupp.mem_support_iff.mp hs)]

theorem coeff_prod_pow_agree_boost {b b' : σ → MvPowerSeries σ R}
    (hb0 : ∀ s, constantCoeff (b s) = 0) (hb'0 : ∀ s, constantCoeff (b' s) = 0)
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) {m : σ →₀ ℕ} (hm2 : 2 ≤ m.degree)
    {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (m.prod fun s e ↦ b s ^ e) = coeff d (m.prod fun s e ↦ b' s ^ e) := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm2
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hms : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs))
  set m'' := m - Finsupp.single s 1 with hm''def
  have hm'' : m = Finsupp.single s 1 + m'' := by rw [hm''def, add_tsub_cancel_of_le hms]
  have hdeg'' : m''.degree = m.degree - 1 := by
    have := congrArg Finsupp.degree hm''
    rw [map_add, Finsupp.degree_single] at this; lia
  have hm''0 : m'' ≠ 0 := by rw [Ne, ← Finsupp.degree_eq_zero_iff]; lia
  have hsplit (c : σ → MvPowerSeries σ R) :
      m.prod (fun s e ↦ c s ^ e) = c s * m''.prod fun s e ↦ c s ^ e := by
    rw [hm'', prod_pow_single_add, pow_one]
  rw [hsplit b, hsplit b', coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpe : p.1 + p.2 = d := by simpa using hp
  have hpdeg : p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, hpe]
  rcases Nat.eq_zero_or_pos p.1.degree with hp1z | hp1p
  · have : p.1 = 0 := (Finsupp.degree_eq_zero_iff p.1).mp hp1z
    simp [this, coeff_zero_eq_constantCoeff_apply, hb0 s, hb'0 s]
  · have hp2 : p.2.degree < k := by lia
    have hprod2 := AgreeBelow.prod hbb m'' p.2 hp2
    rcases lt_or_ge p.1.degree k with hp1k | hp1k
    · rw [hbb s p.1 hp1k, hprod2]
    · have hp20 : p.2 = 0 := (Finsupp.degree_eq_zero_iff p.2).mp (by lia)
      simp only [hp20, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_prod_pow_eq_zero hb0 hm''0,
        constantCoeff_prod_pow_eq_zero hb'0 hm''0, mul_zero]

theorem coeff_subst_agree_boost {b b' : σ → MvPowerSeries σ R}
    (hb : HasSubst b) (hb' : HasSubst b')
    (hb0 : ∀ s, constantCoeff (b s) = 0) (hb'0 : ∀ s, constantCoeff (b' s) = 0)
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) {g : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e g = 0) {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (subst b g) = coeff d (subst b' g) := by
  rw [coeff_subst hb, coeff_subst hb']
  refine finsum_congr fun m ↦ ?_
  rcases eq_or_ne (coeff m g) 0 with h0 | h0
  · rw [h0]; simp
  · have hm2 : 2 ≤ m.degree := by by_contra h; exact h0 (hg m (by lia))
    rw [coeff_prod_pow_agree_boost hb0 hb'0 hbb hm2 hd]

section CompositionalInverse

noncomputable def iterInv (a : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | k + 1 => fun i ↦ X i - subst (iterInv a k) (a i - X i)

@[simp]
theorem iterInv_zero : iterInv a 0 = X := rfl

theorem iterInv_succ (n : ℕ) (i : σ) :
    iterInv a (n + 1) i = X i - subst (iterInv a n) (a i - X i) := rfl

noncomputable def invSubst (a : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun d ↦ coeff d (iterInv a (d.degree + 1) i)

theorem coeff_invSubst (a : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (invSubst a i) = coeff d (iterInv a (d.degree + 1) i) :=
  coeff_apply (invSubst a i) d



theorem coeff_subst_low {b : σ → MvPowerSeries σ R} (hb : HasSubst b)
    (hb0 : ∀ s, constantCoeff (b s) = 0) {g : MvPowerSeries σ R}
    (hg : ∀ e' : σ →₀ ℕ, e'.degree ≤ 1 → coeff e' g = 0) {e : σ →₀ ℕ} (he : e.degree ≤ 1) :
    coeff e (subst b g) = 0 := by
  rw [coeff_subst hb, finsum_eq_zero_of_forall_eq_zero]
  intro m
  rcases eq_or_ne (coeff m g) 0 with h0 | h0
  · rw [h0, zero_smul]
  · have hm2 : 2 ≤ m.degree := by by_contra h; exact h0 (hg m (by lia))
    have horder : (m.degree : ℕ∞) ≤ (m.prod fun s e ↦ b s ^ e).order := by
      rw [Finsupp.prod]
      calc (m.degree : ℕ∞) = ∑ s ∈ m.support, (m s : ℕ∞) := by
            rw [Finsupp.degree_apply, Nat.cast_sum]
        _ ≤ ∑ s ∈ m.support, (b s ^ m s).order :=
            Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hb0 s)
        _ ≤ (∏ s ∈ m.support, b s ^ m s).order := le_order_prod _ _
    have hlt : (e.degree : ℕ∞) < (m.prod fun s e ↦ b s ^ e).order :=
      calc (e.degree : ℕ∞) ≤ 1 := by exact_mod_cast he
        _ < (m.degree : ℕ∞) := by exact_mod_cast (show 1 < m.degree by lia)
        _ ≤ _ := horder
    rw [coeff_of_lt_order hlt, smul_zero]

variable [Finite σ] {a : σ → MvPowerSeries σ R}
  (ha : ∀ i, ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e (a i - X i) = 0)

include ha

theorem constantCoeff_iterInv (k : ℕ) (i : σ) : constantCoeff (iterInv a k i) = 0 := by
  induction k generalizing i with
  | zero => simp [iterInv_zero]
  | succ k ih =>
    have hsub : HasSubst (iterInv a k) := hasSubst_of_constantCoeff_zero ih
    have hf : constantCoeff (a i - X i) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact ha i 0 (by simp)
    rw [iterInv_succ, map_sub, constantCoeff_X, constantCoeff_subst_eq_zero hsub ih hf, sub_zero]

theorem hasSubst_iterInv (k : ℕ) : HasSubst (iterInv a k) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_iterInv ha k)

theorem agreeBelow_iterInv_succ (k : ℕ) (i : σ) :
    AgreeBelow (k + 1) (iterInv a (k + 1) i) (iterInv a k i) := by
  induction k generalizing i with
  | zero =>
    intro e he
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by lia)
    subst he0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_iterInv ha, constantCoeff_iterInv ha]
  | succ k ih =>
    intro e he
    rw [iterInv_succ (k + 1) i, iterInv_succ k i, map_sub, map_sub, sub_right_inj]
    exact coeff_subst_agree_boost (hasSubst_iterInv ha _) (hasSubst_iterInv ha _)
      (constantCoeff_iterInv ha _) (constantCoeff_iterInv ha _) ih (ha i) (by lia)

theorem coeff_iterInv_stable (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (iterInv a (d.degree + 1) i) := by
  induction j with
  | zero => lia
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
    · rw [agreeBelow_iterInv_succ ha j i d (by lia), ih (by lia)]

theorem constantCoeff_invSubst (i : σ) : constantCoeff (invSubst a i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSubst, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_iterInv ha]

theorem hasSubst_invSubst : HasSubst (invSubst (R := R) a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_invSubst ha)

theorem coeff_iterInv_eq_invSubst (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (invSubst a i) := by
  rw [coeff_invSubst, coeff_iterInv_stable ha i d hj]

theorem agreeBelow_invSubst_iterInv (k : ℕ) (i : σ) :
    AgreeBelow k (invSubst a i) (iterInv a k i) := by
  intro e he
  rw [coeff_invSubst]
  exact (coeff_iterInv_stable ha i e (by lia)).symm

theorem subst_iterInv_eq (k : ℕ) (i : σ) :
    subst (iterInv a k) (a i) = iterInv a k i + X i - iterInv a (k + 1) i := by
  have h1 : iterInv a (k + 1) i = X i - subst (iterInv a k) (a i - X i) := iterInv_succ k i
  rw [← coe_substAlgHom (hasSubst_iterInv ha k), map_sub,
    coe_substAlgHom (hasSubst_iterInv ha k), subst_X (hasSubst_iterInv ha k)] at h1
  linear_combination h1

set_option maxHeartbeats 1200000 in
theorem subst_invSubst (i : σ) : subst (invSubst a) (a i) = X i := by
  ext d
  set k := d.degree + 1 with hk
  have hstep : coeff d (subst (invSubst a) (a i)) = coeff d (subst (iterInv a k) (a i)) := by
    have haX : a i = X i + (a i - X i) := by ring
    rw [haX, subst_add (hasSubst_invSubst ha), subst_add (hasSubst_iterInv ha k),
      subst_X (hasSubst_invSubst ha), subst_X (hasSubst_iterInv ha k), map_add, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact agreeBelow_invSubst_iterInv ha k i d (by lia)
    · exact coeff_subst_agree_boost (hasSubst_invSubst ha) (hasSubst_iterInv ha k)
        (constantCoeff_invSubst ha) (constantCoeff_iterInv ha _)
        (fun s ↦ agreeBelow_invSubst_iterInv ha k s) (ha i) (by lia)
  rw [hstep, subst_iterInv_eq ha k i, map_sub, map_add,
    coeff_iterInv_eq_invSubst ha i d (by lia),
    coeff_iterInv_eq_invSubst ha i d (by lia)]
  abel

theorem agreeBelow_iterInv_X (k : ℕ) (i : σ) : AgreeBelow 2 (iterInv a k i) (X i) := by
  induction k generalizing i with
  | zero => intro e _; rfl
  | succ k ih =>
    intro e he
    rw [iterInv_succ k i, map_sub,
      coeff_subst_low (hasSubst_iterInv ha k) (constantCoeff_iterInv ha k) (ha i) (by lia),
      sub_zero]

theorem coeff_invSubst_sub_X (i : σ) (e : σ →₀ ℕ) (he : e.degree ≤ 1) :
    coeff e (invSubst a i - X i) = 0 := by
  rw [map_sub, coeff_invSubst, agreeBelow_iterInv_X ha (e.degree + 1) i e (by lia), sub_self]

theorem subst_a_invSubst (i : σ) : subst a (invSubst a i) = X i := by
  have h1 : invSubst (invSubst a) = a :=
    leftInv_eq_rightInv (hasSubst_invSubst (coeff_invSubst_sub_X ha)) (hasSubst_invSubst ha)
      (subst_invSubst ha) (subst_invSubst (coeff_invSubst_sub_X ha))
  have h2 := subst_invSubst (coeff_invSubst_sub_X ha) i
  rwa [h1] at h2

end CompositionalInverse

end MvPowerSeries

end
end

-- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Basic
section
section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

section families

variable {O : Type*} [CommRing O] {ι : Type*}

noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inl a)) fun b ↦ X (Sum.inr (Sum.inl b))) (F j))
    fun j ↦ X (Sum.inr (Sum.inr j))

noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ X (Sum.inl j))
    fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inr (Sum.inl a))) fun b ↦ X (Sum.inr (Sum.inr b))) (F j)

end families

variable (O : Type*) [CommRing O] (ι : Type*)

structure FormalGroupLaw where

  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, constantCoeff (F i) = 0
  zeroRight : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i)
    = MvPowerSeries.subst (assocRightFam F) (F i)

namespace FormalGroupLaw

variable {O ι} (Φ : FormalGroupLaw O ι)

section hasSubst

variable [Finite ι]

lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι ↦ (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a)) (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
        (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_assocLeft :
    MvPowerSeries.HasSubst (assocLeftFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero (hasSubst_emb12 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
  · simp [assocLeftFam]

lemma hasSubst_assocRight :
    MvPowerSeries.HasSubst (assocRightFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp [assocRightFam]
  · exact constantCoeff_subst_eq_zero (hasSubst_emb23 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)

end hasSubst

section diffMatrix

noncomputable def diffMatrix : Matrix ι ι (MvPowerSeries ι O) :=
  Matrix.of fun i j ↦ MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O)
    (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i))

variable [DecidableEq ι]

theorem diffMatrix_map_constantCoeff [Finite ι] :
    Φ.diffMatrix.map (constantCoeff (R := O)) = 1 := by
  cases nonempty_fintype ι
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  have hch := MvPowerSeries.pderiv_subst (hasSubst_unitL (O := O) (ι := ι)) j (Φ.F i)
  rw [Φ.zero_add' i, MvPowerSeries.pderiv_X] at hch
  have hsum : ∑ t : ι ⊕ ι,
      MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv t (Φ.F i))
      * MvPowerSeries.pderiv j
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) t)
      = MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) := by
    rw [Fintype.sum_sum_type]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  rw [hsum] at hch
  have h1 : constantCoeff (Φ.diffMatrix i j)
      = constantCoeff (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitR
      (by rintro (a | a) <;> simp) _
  have h2 : constantCoeff (MvPowerSeries.subst
        (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)))
      = constantCoeff (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitL
      (by rintro (a | a) <;> simp) _
  rw [h1, ← h2, ← hch]
  simp [Pi.single_apply]

theorem isUnit_diffMatrix [Fintype ι] : IsUnit Φ.diffMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : constantCoeff Φ.diffMatrix.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Φ.diffMatrix_map_constantCoeff,
      Matrix.det_one]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hdet]
  exact isUnit_one

theorem diffMatrixInv_map_constantCoeff [Fintype ι] :
    Φ.diffMatrix⁻¹.map (constantCoeff (R := O)) = 1 := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hmap := congrArg
    (fun A : Matrix ι ι (MvPowerSeries ι O) ↦ A.map (constantCoeff (R := O))) hNM
  simp only [Matrix.map_mul, Matrix.map_one (constantCoeff (R := O)) (map_zero _)
    (map_one _)] at hmap
  rw [Φ.diffMatrix_map_constantCoeff, mul_one] at hmap
  exact hmap

end diffMatrix

section baseChange

variable {O' : Type*} [CommRing O'] [Finite ι]

noncomputable def map (f : O →+* O') (Φ : FormalGroupLaw O ι) : FormalGroupLaw O' ι where
  F i := MvPowerSeries.map f (Φ.F i)
  zero_constantCoeff i := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Φ.zero_constantCoeff i, map_zero]
  zeroRight i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.zeroRight i)
    rw [MvPowerSeries.map_subst (hasSubst_unitR), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  zero_add' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.zero_add' i)
    rw [MvPowerSeries.map_subst (hasSubst_unitL), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  comm' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.comm' i)
    rw [MvPowerSeries.map_subst (hasSubst_swap)] at h
    rw [← h]
    congr 1
    funext s
    simp
  assoc' i := by
    have hL : (fun s ↦ MvPowerSeries.map f (assocLeftFam Φ.F s))
        = assocLeftFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb12 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
      · simp [assocLeftFam]
    have hR : (fun s ↦ MvPowerSeries.map f (assocRightFam Φ.F s))
        = assocRightFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam]
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb23 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
    have h := congrArg (MvPowerSeries.map f) (Φ.assoc' i)
    rw [MvPowerSeries.map_subst (hasSubst_assocLeft Φ),
      MvPowerSeries.map_subst (hasSubst_assocRight Φ), hL, hR] at h
    exact h

@[simp]
theorem F_map (f : O →+* O') (i : ι) :
    (Φ.map f).F i = MvPowerSeries.map f (Φ.F i) := rfl

theorem diffMatrix_map (f : O →+* O') :
    (Φ.map f).diffMatrix = Φ.diffMatrix.map (MvPowerSeries.map f) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  have hfam : (fun s ↦ MvPowerSeries.map f ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
        : ι ⊕ ι → MvPowerSeries ι O) s))
      = (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O') := by
    funext s; rcases s with a | a <;> simp
  calc (Φ.map f).diffMatrix i j
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0)
            : ι ⊕ ι → MvPowerSeries ι O')
          (MvPowerSeries.map f (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_pderiv]; rfl
    _ = MvPowerSeries.map f (MvPowerSeries.subst
          (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_subst hasSubst_unitR, hfam]
    _ = MvPowerSeries.map f (Φ.diffMatrix i j) := rfl

variable [Fintype ι] [DecidableEq ι]

theorem diffMatrixInv_map (f : O →+* O') :
    (Φ.map f).diffMatrix⁻¹ = Φ.diffMatrix⁻¹.map (MvPowerSeries.map f) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  refine Matrix.inv_eq_left_inv ?_
  rw [diffMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ hunit, map_one]

end baseChange

end FormalGroupLaw

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance
section
section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
private lemma eq_zero_of_transpose_mul_mul {R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M B : Matrix ι ι R} (hM : IsUnit M.det) (h : M.transpose * B * M = 0) :
    B = 0 := by
  calc B = M.transpose⁻¹ * M.transpose * B * (M * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hM),
          Matrix.mul_nonsing_inv _ hM, one_mul, mul_one]
    _ = M.transpose⁻¹ * (M.transpose * B * M) * M⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

section invariance

open MvPowerSeries

private lemma subst_zero' {τ : Type*} {a : τ → MvPowerSeries (ι ⊕ ι) O}
    (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (0 : MvPowerSeries τ O) = 0 := by
  rw [← coe_substAlgHom ha]
  exact map_zero _

private lemma subst_unitR_pderiv_F (a k : ι) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (pderiv (Sum.inr k) (Φ.F a))
      = Φ.diffMatrix a k := rfl

private lemma rename_sumComm_F (j : ι) :
    rename (⇑(Equiv.sumComm ι ι)) (Φ.F j) = Φ.F j := by
  rw [rename_eq_subst]
  exact Φ.comm' j

variable [Finite ι]

lemma hasSubst_F : MvPowerSeries.HasSubst fun j : ι ↦ Φ.F j :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.zero_constantCoeff j

lemma hasSubst_Yemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

private lemma hasSubst_F0 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact Φ.zero_constantCoeff j
  · simp

private lemma hasSubst_C0 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (a | b | c) <;> simp

private lemma subst_C0_assocLeft (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocLeftFam Φ.F) h)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0) h := by
  rw [subst_comp_subst_apply (hasSubst_assocLeft Φ) hasSubst_C0]
  congr 1
  funext t
  rcases t with j | j
  · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
    rw [subst_comp_subst_apply hasSubst_emb12 hasSubst_C0]
    have hfam : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inl a))
            (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
          ((Sum.elim (fun a : ι ↦ X (Sum.inl a)) fun b : ι ↦ X (Sum.inr (Sum.inl b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
        = fun s : ι ⊕ ι ↦ (X s : MvPowerSeries (ι ⊕ ι) O) := by
      funext s
      rcases s with a | b <;>
        simp [MvPowerSeries.subst_X hasSubst_C0]
    rw [hfam, subst_self]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr j)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    rw [MvPowerSeries.subst_X hasSubst_C0]
    rfl

private lemma subst_F_diffMatrix (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0)
          (pderiv (Sum.inr k) (Φ.F i)) := by
  change MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv (Sum.inr k) (Φ.F i))) = _
  rw [subst_comp_subst_apply hasSubst_unitR (hasSubst_F Φ)]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X a : MvPowerSeries ι O) = _
    rw [MvPowerSeries.subst_X (hasSubst_F Φ)]
    rfl
  · change MvPowerSeries.subst _ (0 : MvPowerSeries ι O) = _
    rw [subst_zero' (hasSubst_F Φ)]
    rfl

private lemma subst_F_Yzero (j : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0)
        (Φ.F j)
      = X (Sum.inr j) := by
  have hax := congrArg
    (MvPowerSeries.subst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
    (Φ.zeroRight j)
  rw [MvPowerSeries.subst_X hasSubst_Yemb, subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
    at hax
  rw [← hax]
  congr 1
  funext t
  rcases t with a | a <;>
    simp [MvPowerSeries.subst_X hasSubst_Yemb, subst_zero' hasSubst_Yemb]

private lemma subst_C0_assocRight (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocRightFam Φ.F) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_assocRight Φ) hasSubst_C0]
  have hfam : (fun t : ι ⊕ ι ↦ MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (assocRightFam Φ.F t))
      = fun t : ι ⊕ ι ↦ (X t : MvPowerSeries (ι ⊕ ι) O) := by
    funext t
    rcases t with j | j
    · change MvPowerSeries.subst _ (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
      rw [MvPowerSeries.subst_X hasSubst_C0]
      rfl
    · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
      rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
      have hfam2 : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
            (Sum.elim (fun a : ι ↦ X (Sum.inl a))
              (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
            ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
              fun b : ι ↦ X (Sum.inr (Sum.inr b))
              : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
          = (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0) := by
        funext s
        rcases s with a | b <;> simp [MvPowerSeries.subst_X hasSubst_C0]
      rw [hfam2, subst_F_Yzero]
  rw [hfam, subst_self]
  rfl

private lemma subst_C0_emb23_pderiv (j k : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv (Sum.inr k) (Φ.F j)))
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix j k) := by
  rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
  change _ = MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv (Sum.inr k) (Φ.F j)))
  rw [subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (X a : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, MvPowerSeries.subst_X hasSubst_Yemb]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (0 : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, subst_zero' hasSubst_Yemb]
    rfl

private lemma subst_unitR_Yemb (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = C (constantCoeff h) := by
  rw [subst_comp_subst_apply (hasSubst_Yemb) (hasSubst_unitR)]
  have hfam : (fun s : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      = (0 : ι → MvPowerSeries ι O) := by
    funext s
    rw [MvPowerSeries.subst_X (hasSubst_unitR)]
    rfl
  rw [hfam, subst_zero_eq_C_constantCoeff]
  rw [Algebra.algebraMap_self, MvPowerSeries.map_id]
  rfl

private lemma subst_unitR_F (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_F Φ) (hasSubst_unitR)]
  have hfam : (fun j : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) (Φ.F j))
      = MvPowerSeries.X :=
    funext fun j ↦ Φ.zeroRight j
  rw [hfam, subst_self]
  rfl

private lemma coeff_F_symm (i k l : ι) :
    coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i)
      = coeff (Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr l) 1) (Φ.F i) := by
  have hren : rename (Sum.swap : ι ⊕ ι → ι ⊕ ι) (Φ.F i) = Φ.F i := by
    rw [rename_eq_subst]
    exact Φ.comm' i
  have hemb := coeff_embDomain_rename (⟨Sum.swap, Sum.swap_leftInverse.injective⟩ : ι ⊕ ι ↪ ι ⊕ ι)
    (Φ.F i) (Finsupp.single (Sum.inr l) 1 + Finsupp.single (Sum.inl k) 1)
  rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single] at hemb
  change coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1)
    (rename Sum.swap (Φ.F i)) = _ at hemb
  rw [hren] at hemb
  rw [hemb, add_comm]

private lemma pderiv_substLeft (i : ι) (k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocLeftFam Φ.F) (Φ.F i))
      = MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv (Sum.inr k) (Φ.F i)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_assocLeft Φ)]
  rw [Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inl j)) = 0 := by
    refine pderiv_subst_eq_zero hasSubst_emb12 _ ?_ _
    rintro (a | b) <;> simp
  have hinr (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inr j))
      = if j = k then 1 else 0 := by
    change pderiv (Sum.inr (Sum.inr k)) (X (Sum.inr (Sum.inr j)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    simp [pderiv_X, Pi.single_apply]
  simp only [hinl, hinr, mul_zero, mul_ite, mul_one, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun j ↦ MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv (Sum.inr j) (Φ.F i)),
    ite_eq_left (Finset.mem_univ k)]

private lemma pderiv_emb23 (j k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
          : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
        (Φ.F j))
      = MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv (Sum.inr k) (Φ.F j)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst hasSubst_emb23, Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0 := by
    simp
  have hinr (b : ι) : pderiv (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inr b)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = if b = k then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, hinl, hinr, mul_zero, mul_ite, mul_one,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun b ↦ MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      (pderiv (Sum.inr b) (Φ.F j)),
    ite_eq_left (Finset.mem_univ k)]

lemma pderiv_Yemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv (Sum.inr l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Yemb)]
  have hx (t : ι) : pderiv (Sum.inr l) (X (Sum.inr t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv t h),
    ite_eq_left (Finset.mem_univ l)]

private lemma pderiv_unitR (l : ι) (h : MvPowerSeries (ι ⊕ ι) O) :
    pderiv l (MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) h)
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv (Sum.inl l) h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_unitR), Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inl a)) = if a = l then 1 else 0 := by
    change pderiv l (MvPowerSeries.X a : MvPowerSeries ι O) = _
    simp [pderiv_X, Pi.single_apply]
  have hinr (b : ι) : pderiv l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inr b)) = 0 := by
    change pderiv l (0 : MvPowerSeries ι O) = 0
    exact map_zero _
  simp only [hinl, hinr, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun a ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv (Sum.inl a) h),
    ite_eq_left (Finset.mem_univ l)]

private lemma constantCoeff_pderiv_diffMatrix (i k l : ι) :
    constantCoeff (pderiv l (Φ.diffMatrix i k))
      = coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i) := by
  classical
  rw [show Φ.diffMatrix i k = MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv (Sum.inr k) (Φ.F i)) from rfl,
    pderiv_unitR,
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_unitR)
      (by rintro (a | a) <;> simp),
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv]
  simp

lemma hasSubst_Xemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

private lemma rename_sumComm_subst_F (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h := by
  rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_F Φ) (HasSubst.X_comp _)]
  congr 1
  funext j
  exact (rename_eq_subst _ _).symm.trans (rename_sumComm_F Φ j)

private lemma rename_sumComm_Yemb (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h := by
  rw [rename_eq_subst, subst_comp_subst_apply hasSubst_Yemb (HasSubst.X_comp _)]
  congr 1
  funext s
  rw [MvPowerSeries.subst_X (HasSubst.X_comp _)]
  rfl

lemma pderiv_Xemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv (Sum.inl l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Xemb)]
  have hx (t : ι) : pderiv (Sum.inl l) (X (Sum.inl t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv t h),
    ite_eq_left (Finset.mem_univ l)]

variable [Fintype ι]

private lemma pderiv_substRight (i k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocRightFam Φ.F) (Φ.F i))
      = ∑ j, MvPowerSeries.subst (assocRightFam Φ.F) (pderiv (Sum.inr j) (Φ.F i))
          * MvPowerSeries.subst
              (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                fun b : ι ↦ X (Sum.inr (Sum.inr b))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
              (pderiv (Sum.inr k) (Φ.F j)) := by
  classical
  rw [pderiv_subst (hasSubst_assocRight Φ), Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocRightFam Φ.F (Sum.inl j)) = 0 := by
    change pderiv (Sum.inr (Sum.inr k)) (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0
    simp
  simp only [hinl, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact pderiv_emb23 Φ j k

theorem diffMatrix_subst_F (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = ∑ j, pderiv (Sum.inr j) (Φ.F i)
          * MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
              (Φ.diffMatrix j k) := by
  have hax := congrArg
    (MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O))
    (congrArg (pderiv (Sum.inr (Sum.inr k))) (Φ.assoc' i))
  rw [pderiv_substLeft, pderiv_substRight, subst_C0_assocLeft] at hax
  rw [← coe_substAlgHom hasSubst_C0, map_sum] at hax
  rw [subst_F_diffMatrix, hax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, coe_substAlgHom hasSubst_C0, subst_C0_assocRight, subst_C0_emb23_pderiv]

variable [DecidableEq ι]

theorem diffMatrixInv_subst_F (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  set SF := (substAlgHom (R := O) (hasSubst_F Φ)).mapMatrix (m := ι) with hSF
  set SY := (substAlgHom (R := O) (hasSubst_Yemb (O := O) (ι := ι))).mapMatrix (m := ι)
    with hSY
  set D : Matrix ι ι (MvPowerSeries (ι ⊕ ι) O) :=
    Matrix.of fun i j ↦ pderiv (Sum.inr j) (Φ.F i) with hD
  have h1 : SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  have h2 : SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have hMF : SF Φ.diffMatrix = D * SY Φ.diffMatrix := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.of_apply, coe_substAlgHom]
    exact Φ.diffMatrix_subst_F i k
  have key : SF Φ.diffMatrix⁻¹ * D = SY Φ.diffMatrix⁻¹ := by
    calc SF Φ.diffMatrix⁻¹ * D
        = SF Φ.diffMatrix⁻¹ * D * (SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹) := by
          rw [h2, mul_one]
      _ = SF Φ.diffMatrix⁻¹ * (D * SY Φ.diffMatrix) * SY Φ.diffMatrix⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix * SY Φ.diffMatrix⁻¹ := by rw [← hMF]
      _ = SY Φ.diffMatrix⁻¹ := by rw [h1, one_mul]
  have hik := congrFun (congrFun key i) k
  simpa only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.of_apply, coe_substAlgHom] using hik

private lemma pderiv_inr_expand (i k l : ι) :
    pderiv (Sum.inr l) (∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a))
      = (∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
            * pderiv (Sum.inr l) (Φ.F b) * pderiv (Sum.inr k) (Φ.F a))
        + ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a)) := by
  rw [map_sum]
  have hterm (a : ι) : pderiv (Sum.inr l)
      (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a))
      = (∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
            * pderiv (Sum.inr l) (Φ.F b) * pderiv (Sum.inr k) (Φ.F a))
        + MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (pderiv (Sum.inr k) (Φ.F a)), pderiv_subst (hasSubst_F Φ),
      Finset.sum_mul, add_comm]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib]

private lemma subst_Yemb_pderiv_sub (i k l : ι) :
    MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
        (pderiv l (Φ.diffMatrix⁻¹ i k) - pderiv k (Φ.diffMatrix⁻¹ i l))
      = ∑ a, ∑ b,
          MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
              (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
            * pderiv (Sum.inr k) (Φ.F a) * pderiv (Sum.inr l) (Φ.F b) := by
  have hkl := congrArg (pderiv (Sum.inr l)) (diffMatrixInv_subst_F Φ i k)
  have hlk := congrArg (pderiv (Sum.inr k)) (diffMatrixInv_subst_F Φ i l)
  rw [pderiv_inr_expand, pderiv_Yemb] at hkl hlk
  rw [← coe_substAlgHom (hasSubst_Yemb), map_sub,
    coe_substAlgHom (hasSubst_Yemb), ← hkl, ← hlk]
  have hsecond : ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (pderiv (Sum.inr l) (Φ.F a)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [pderiv_comm]
  rw [hsecond, add_sub_add_right_eq_sub]
  have hT2 : ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv b (Φ.diffMatrix⁻¹ i a))
        * pderiv (Sum.inr k) (Φ.F b) * pderiv (Sum.inr l) (Φ.F a)
      = ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv a (Φ.diffMatrix⁻¹ i b))
        * pderiv (Sum.inr k) (Φ.F a) * pderiv (Sum.inr l) (Φ.F b) :=
    Finset.sum_comm
  rw [hT2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hS : MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
      (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
        - MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv a (Φ.diffMatrix⁻¹ i b)) := by
    rw [← coe_substAlgHom (hasSubst_F Φ), map_sub]
  rw [hS]
  ring

private lemma closedness_C_eq (i k l : ι) :
    C (constantCoeff (pderiv l (Φ.diffMatrix⁻¹ i k) - pderiv k (Φ.diffMatrix⁻¹ i l)))
      = ∑ a, ∑ b, (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
          * Φ.diffMatrix a k * Φ.diffMatrix b l := by
  have h := congrArg (MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O))
    (subst_Yemb_pderiv_sub Φ i k l)
  rw [subst_unitR_Yemb] at h
  rw [h, ← coe_substAlgHom (hasSubst_unitR), map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, map_mul, coe_substAlgHom (hasSubst_unitR), subst_unitR_F Φ,
    subst_unitR_pderiv_F Φ, subst_unitR_pderiv_F Φ]

private lemma constantCoeff_pderiv_diffMatrixInv (i k l : ι) :
    constantCoeff (pderiv l (Φ.diffMatrix⁻¹ i k))
      = - constantCoeff (pderiv l (Φ.diffMatrix i k)) := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hik := congrFun (congrFun hNM i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hik
  have h := congrArg (fun g ↦ constantCoeff (pderiv l g)) hik
  have hN (j : ι) : constantCoeff (Φ.diffMatrix⁻¹ i j) = if i = j then 1 else 0 := by
    have hc := congrFun (congrFun (diffMatrixInv_map_constantCoeff Φ) i) j
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hM (j : ι) : constantCoeff (Φ.diffMatrix j k) = if j = k then 1 else 0 := by
    have hc := congrFun (congrFun Φ.diffMatrix_map_constantCoeff j) k
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hrhs : constantCoeff (pderiv l (if i = k then (1 : MvPowerSeries ι O) else 0)) = 0 := by
    split <;> simp
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hN, hM, hrhs, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  linear_combination h

private lemma closedness_sum_eq_zero (i k l : ι) :
    ∑ a, ∑ b, (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
        * Φ.diffMatrix a k * Φ.diffMatrix b l
      = 0 := by
  rw [← closedness_C_eq Φ i k l, map_sub, constantCoeff_pderiv_diffMatrixInv Φ,
    constantCoeff_pderiv_diffMatrixInv Φ, constantCoeff_pderiv_diffMatrix Φ,
    constantCoeff_pderiv_diffMatrix Φ, coeff_F_symm Φ, neg_sub_neg, sub_self, map_zero]

theorem pderiv_diffMatrixInv_symm (i k l : ι) :
    pderiv l (Φ.diffMatrix⁻¹ i k) = pderiv k (Φ.diffMatrix⁻¹ i l) := by
  set A : Matrix ι ι (MvPowerSeries ι O) :=
    Matrix.of fun a b ↦ pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b)
    with hA
  have hMAM : Φ.diffMatrix.transpose * A * Φ.diffMatrix = 0 := by
    refine Matrix.ext fun k l ↦ ?_
    calc (Φ.diffMatrix.transpose * A * Φ.diffMatrix) k l
        = ∑ a, ∑ b, A a b * Φ.diffMatrix a k * Φ.diffMatrix b l := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by
          simp only [hA, Matrix.of_apply]
          exact closedness_sum_eq_zero Φ i k l
  have h := congrFun (congrFun (eq_zero_of_transpose_mul_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix) hMAM) k) l
  simp only [hA, Matrix.of_apply, Matrix.zero_apply] at h
  exact sub_eq_zero.mp (by simpa using h)

lemma diffMatrixInv_subst_F_inl (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inl k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have h := congrArg (rename (⇑(Equiv.sumComm ι ι))) (diffMatrixInv_subst_F Φ i k)
  rw [map_sum, rename_sumComm_Yemb] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, rename_sumComm_subst_F, rename_pderiv, rename_sumComm_F]
  rfl

end invariance

end FormalGroupLaw

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Points
section
section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
variable [IsLocalRing O]

def Points (_Φ : FormalGroupLaw O ι) := ι → maximalIdeal O

instance : Zero Φ.Points := ⟨fun _ ↦ 0⟩

@[simp]
lemma zero_apply_coe (i : ι) : ((0 : Φ.Points) i : O) = 0 := rfl

def pairFam (z w : Φ.Points) : ι ⊕ ι → O :=
  Sum.elim (fun j ↦ (z j : O)) fun j ↦ (w j : O)

lemma pairFam_mem (z w : Φ.Points) (s : ι ⊕ ι) :
    pairFam Φ z w s ∈ maximalIdeal O := by
  rcases s with j | j
  · exact (z j).2
  · exact (w j).2

section points

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))] [Finite ι]

lemma hasEval_coe (z : Φ.Points) :
    MvPowerSeries.HasEval fun j : ι ↦ (z j : O) :=
  MvPSeries.hasEval_of_mem fun j ↦ (z j).2

lemma hasEval_pairFam (z w : Φ.Points) :
    MvPowerSeries.HasEval (pairFam Φ z w) :=
  MvPSeries.hasEval_of_mem (pairFam_mem Φ z w)

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

noncomputable instance : Add Φ.Points :=
  ⟨fun z w i ↦ ⟨MvPSeries.eval (pairFam Φ z w) (Φ.F i),
    MvPSeries.eval_mem_maximalIdeal (hasEval_pairFam Φ z w) (pairFam_mem Φ z w) (Φ.F i)
      (by rw [Φ.zero_constantCoeff i]; exact zero_mem _)⟩⟩

@[simp]
lemma add_apply_coe (z w : Φ.Points) (i : ι) :
    ((z + w) i : O) = MvPSeries.eval (pairFam Φ z w) (Φ.F i) := rfl

noncomputable instance : AddCommMonoid Φ.Points := by
  refine { add := (· + ·), zero := 0, nsmul := nsmulRec, add_zero := ?az, zero_add := ?za, add_comm := ?ac, add_assoc := ?aa }
  case az =>
    intro z
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.zeroRight i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitR, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ z 0 := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  case za =>
    intro z
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.zero_add' i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitL, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ 0 z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  case ac =>
    intro z w
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval (pairFam Φ z w)) (Φ.comm' i)
    rw [MvPSeries.eval_subst (hasEval_pairFam Φ z w) hasSubst_swap] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (pairFam Φ z w)
          (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O))
        = pairFam Φ w z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax.symm
  case aa =>
    intro z w u
    funext i
    refine Subtype.ext ?_
    set p3 : ι ⊕ ι ⊕ ι → O :=
      Sum.elim (fun j ↦ (z j : O)) (Sum.elim (fun j ↦ (w j : O)) fun j ↦ (u j : O))
      with hp3def
    have hp3mem (s : ι ⊕ ι ⊕ ι) : p3 s ∈ maximalIdeal O := by
      rcases s with j | j | j
      · exact (z j).2
      · exact (w j).2
      · exact (u j).2
    have hp3 : MvPowerSeries.HasEval p3 := MvPSeries.hasEval_of_mem hp3mem
    have hax := congrArg (MvPSeries.eval p3) (Φ.assoc' i)
    rw [MvPSeries.eval_subst hp3 (hasSubst_assocLeft Φ),
      MvPSeries.eval_subst hp3 (hasSubst_assocRight Φ)] at hax
    have hleft : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocLeftFam Φ.F s))
        = pairFam Φ (z + w) u := by
      funext s
      rcases s with j | j
      · have h1 : MvPSeries.eval p3 (assocLeftFam Φ.F (Sum.inl j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb12 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ z w := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ (z + w) u (Sum.inl j) = ((z + w) j : O) := rfl
        rw [h1, h3, add_apply_coe]
      · simp [assocLeftFam, pairFam, hp3def]
    have hright : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocRightFam Φ.F s))
        = pairFam Φ z (w + u) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam, pairFam, hp3def]
      · have h1 : MvPSeries.eval p3 (assocRightFam Φ.F (Sum.inr j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb23 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ w u := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ z (w + u) (Sum.inr j) = ((w + u) j : O) := rfl
        rw [h1, h3, add_apply_coe]
    rw [hleft, hright] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax

end points

end FormalGroupLaw

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.PadicValNat
section
section

open Filter

theorem Nat.log_succ_le (b n : ℕ) : Nat.log b (n + 1) ≤ Nat.log b n + 1 := by
  by_cases hb : 1 < b
  · rcases Nat.eq_zero_or_pos (Nat.log b (n + 1)) with h0 | hL
    · lia
    set L := Nat.log b (n + 1) with hLdef
    have hpL : b ^ L ≤ n + 1 := Nat.pow_log_le_self b (Nat.succ_ne_zero n)
    have hone : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by lia)
    have h2 : 2 * b ^ (L - 1) ≤ b ^ L := by
      have he : b ^ L = b ^ (L - 1) * b := by rw [← pow_succ]; congr 1; lia
      rw [he, mul_comm]
      exact Nat.mul_le_mul_left _ hb
    have h4 : b ^ (L - 1) ≤ n := by lia
    lia [Nat.le_log_of_pow_le hb h4]
  · simp [Nat.log_of_left_le_one (by lia : b ≤ 1)]

theorem tendsto_sub_log_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - Nat.log p n) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    lia [Nat.log_succ_le p n, Nat.log_mono_right (b := p) (Nat.le_succ n)]
  · intro B
    refine ⟨p ^ (B + 1), ?_⟩
    rw [Nat.log_pow hp]
    have h3 : 2 * (B + 1) ≤ 2 ^ (B + 1) := by rw [pow_succ]; lia [Nat.lt_two_pow_self (n := B)]
    lia [Nat.pow_le_pow_left (show 2 ≤ p by lia) (B + 1)]

theorem tendsto_sub_multiplicity_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - multiplicity p n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.sub_le_sub_left (multiplicity_le_nat_log n) n)
    (tendsto_sub_log_atTop hp)

end
end

-- EllipticCurves.Mathlib.Chabauty.LocalRing
section
section

open IsLocalRing

theorem isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}
    (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  by_contra hu
  have hmem : (n : O) ∈ maximalIdeal O := hu
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).symm.cast (R := O)
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hpmem)
  exact (maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

theorem isUnit_sub_of_residue_ne {O : Type*} [CommRing O] [IsLocalRing O] {a b : O}
    (h : residue O a ≠ residue O b) : IsUnit (a - b) := by
  refine notMem_maximalIdeal.mp fun hmem ↦ h ?_
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub] at this
  exact sub_eq_zero.mp this

end
end
