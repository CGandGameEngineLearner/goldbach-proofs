import Mathlib

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace UnitReducedCoordinates

/-- For a number field `K` and finite set of finite places `T`, the subgroup of `T`-units of `Kˣ`. -/
def tUnitSubgroup (K : Type) [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K)) : Subgroup Kˣ where
  carrier := {x : Kˣ | ∀ v : NumberField.FinitePlace K, v ∉ T → v (x : K) = 1}
  mul_mem' {x y} hx hy v hv := by simp [map_mul, hx v hv, hy v hv]
  one_mem' v _ := by simp
  inv_mem' {x} hx v hv := by simp [hx v hv]

/-- The `v`-adic order homomorphism `Kˣ →+ ℤ`, satisfying `v x = (N v : ℝ) ^ (-ordPlace v x)`. -/
noncomputable def ordPlace {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) : Additive Kˣ →+ ℤ where
  toFun x := -WithZero.log (v.maximalIdeal.valuation K (x.toMul : K))
  map_zero' := by simp
  map_add' x y := by
    have hx : v.maximalIdeal.valuation K (x.toMul : K) ≠ 0 :=
      (v.maximalIdeal.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
    have hy : v.maximalIdeal.valuation K (y.toMul : K) ≠ 0 :=
      (v.maximalIdeal.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
    simp only [toMul_add, Units.val_mul, map_mul, WithZero.log_mul hx hy]
    ring

lemma finitePlace_apply_eq_absNorm_zpow {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (x : Kˣ) :
    v (x : K) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v (Additive.ofMul x)) := by
  have hne : v.maximalIdeal.valuation K (x : K) ≠ 0 :=
    (v.maximalIdeal.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
  have hmk := NumberField.FinitePlace.mk_apply v.maximalIdeal (x : K)
  rw [NumberField.FinitePlace.mk_maximalIdeal] at hmk
  rw [hmk, NumberField.FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal) hne]
  simp only [ordPlace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, neg_neg,
    NNReal.coe_zpow, NNReal.coe_natCast]

lemma log_finitePlace_eq {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (x : Kˣ) :
    Real.log (v (x : K)) =
      -(ordPlace v (Additive.ofMul x) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  rw [finitePlace_apply_eq_absNorm_zpow, Real.log_zpow]
  push_cast; ring

lemma ordPlace_eq_zero_iff {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (x : Kˣ) :
    ordPlace v (Additive.ofMul x) = 0 ↔ v (x : K) = 1 := by
  have hN : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlog : 0 < Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Real.log_pos (by exact_mod_cast hN)
  have hpos : 0 < v (x : K) := NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)
  constructor
  · intro h0
    have hl := log_finitePlace_eq v x
    rw [h0] at hl; simp only [Int.cast_zero, neg_zero, zero_mul] at hl
    exact (Real.log_eq_zero.mp hl).elim (fun h => by linarith)
      (fun h => h.elim id (fun h => by linarith))
  · intro h1
    have hl := log_finitePlace_eq v x
    rw [h1, Real.log_one] at hl
    have : (ordPlace v (Additive.ofMul x) : ℝ) = 0 := by nlinarith
    exact_mod_cast this

lemma exists_ringUnit_of_all_finitePlace_eq_one {K : Type} [Field K] [NumberField K]
    (x : Kˣ) (h : ∀ v : NumberField.FinitePlace K, v (x : K) = 1) :
    ∃ u : (𝓞 K)ˣ, (u : K) = (x : K) := by
  have hle : ∀ (y : Kˣ), (∀ v : NumberField.FinitePlace K, v (y : K) = 1) →
      (y : K) ∈ (algebraMap (𝓞 K) K).range := by
    intro y hy
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (y : K) fun v => ?_
    let w : NumberField.FinitePlace K := NumberField.FinitePlace.mk v
    have hw : w (y : K) = 1 := hy w
    have hord : ordPlace w (Additive.ofMul y) = 0 := (ordPlace_eq_zero_iff w y).mpr hw
    have hwm : w.maximalIdeal = v := NumberField.FinitePlace.maximalIdeal_mk v
    have hlog0 : WithZero.log (v.valuation K (y : K)) = 0 := by
      simp only [ordPlace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hwm] at hord; omega
    have hne : v.valuation K (y : K) ≠ 0 := (v.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
    rw [← WithZero.exp_log hne, hlog0, WithZero.exp_zero]
  obtain ⟨a, ha⟩ := hle x h
  obtain ⟨b, hb⟩ := hle x⁻¹ (fun v => by simp [h v])
  have hab : a * b = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  have hba : b * a = 1 := mul_comm a b ▸ hab
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

/-- The `T`-unit logarithmic embedding into `Fin (s - 1) → ℝ`, indexed by
`{w : InfinitePlace K // w ≠ w₀} ⊕ {v : FinitePlace K // v ∈ T}`. -/
noncomputable def sUnitLogMap {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T}) :
    Additive (tUnitSubgroup K T) →+ (Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → ℝ) where
  toFun x i := match idxEquiv i with
    | Sum.inl w => (w.1.mult : ℝ) * Real.log (w.1 (x.toMul.1 : K))
    | Sum.inr v => Real.log (v.1 (x.toMul.1 : K))
  map_zero' := by ext i; cases idxEquiv i <;> simp
  map_add' x y := by
    ext i
    cases hi : idxEquiv i with
    | inl w =>
      have hx : w.1 (x.toMul.1 : K) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
      have hy : w.1 (y.toMul.1 : K) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
      simp [hi, map_mul, Real.log_mul hx hy, mul_add]
    | inr v =>
      have hx : v.1 (x.toMul.1 : K) ≠ 0 := (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
      have hy : v.1 (y.toMul.1 : K) ≠ 0 := (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
      simp [hi, map_mul, Real.log_mul hx hy]

/-- Product formula for `sUnitLogMap`: `-(∑ i, sUnitLogMap x i) = w₀.mult * log (w₀ x)`. -/
lemma sum_sUnitLogMap {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T})
    (x : tUnitSubgroup K T) :
    -(∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i) =
      (NumberField.Units.dirichletUnitTheorem.w₀ (K := K)).mult *
        Real.log (NumberField.Units.dirichletUnitTheorem.w₀ (K := K) (x.1 : K)) := by
  classical
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  have hpf := congrArg Real.log (NumberField.prod_abs_eq_one (Units.ne_zero x.1))
  rw [Real.log_one] at hpf
  have hinf_pos : (∏ w : NumberField.InfinitePlace K, w (x.1 : K) ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
  have hfin_supp : (fun v : NumberField.FinitePlace K => v (x.1 : K)).mulSupport ⊆ (T : Set _) := by
    intro v hv; by_contra hnot; exact hv (x.2 v hnot)
  have hfin_eq : (∏ᶠ v : NumberField.FinitePlace K, v (x.1 : K)) = ∏ v ∈ T, v (x.1 : K) :=
    finprod_eq_prod_of_mulSupport_subset _ hfin_supp
  have hfin_pos : (∏ v ∈ T, v (x.1 : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ =>
      (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
  rw [hfin_eq, Real.log_mul hinf_pos hfin_pos,
    Real.log_prod (fun w _ => pow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'),
    Real.log_prod (fun v _ => (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)).ne')] at hpf
  simp_rw [Real.log_pow] at hpf
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hpf
  have hsum_eq : ∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i =
      (∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * Real.log (w.1 (x.1 : K))) +
      (∑ v ∈ T, Real.log (v (x.1 : K))) := by
    rw [← Equiv.sum_comp idxEquiv.symm]
    simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Equiv.apply_symm_apply]
    rw [Fintype.sum_sum_type]
    congr 1
    rw [← Finset.sum_coe_sort T]
  rw [hsum_eq]
  linarith

/-- For any `T`-unit `x`, `(∑ |sUnitLogMap x i|) + |∑ sUnitLogMap x i| = 2 * Height.logHeight₁ x`. -/
lemma l1_add_abs_sum_sUnitLogMap {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T})
    (x : tUnitSubgroup K T) :
    (∑ i, |sUnitLogMap T idxEquiv (Additive.ofMul x) i|) +
      |∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i| =
      2 * Height.logHeight₁ (x.1 : K) := by
  classical
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  have hsum_zero : (w₀.mult : ℝ) * Real.log (w₀ (x.1 : K)) +
      ∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i = 0 := by
    linarith [sum_sUnitLogMap T idxEquiv x]
  have habs_eq : ∀ t : ℝ, |t| = 2 * max t 0 - t := fun t => by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg h, max_eq_right h.le]; ring
  have htot : (∑ i, |sUnitLogMap T idxEquiv (Additive.ofMul x) i|) +
      |∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i| =
      2 * (max ((w₀.mult : ℝ) * Real.log (w₀ (x.1 : K))) 0 +
        ∑ i, max (sUnitLogMap T idxEquiv (Additive.ofMul x) i) 0) := by
    have h0 : |∑ i, sUnitLogMap T idxEquiv (Additive.ofMul x) i| =
        |(w₀.mult : ℝ) * Real.log (w₀ (x.1 : K))| := by
      rw [← abs_neg, sum_sUnitLogMap T idxEquiv x]
    rw [h0]
    simp_rw [habs_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hsum_zero]
  rw [htot]
  congr 1
  rw [NumberField.logHeight₁_eq]
  have hfin_supp : (fun v : NumberField.FinitePlace K => Real.posLog (v (x.1 : K))).support ⊆ (T : Set _) := by
    intro v hv; by_contra hnot
    simp [Function.mem_support, x.2 v hnot, Real.posLog] at hv
  rw [finsum_eq_sum_of_support_subset _ hfin_supp, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have hposLog_eq : ∀ {t : ℝ}, 0 < t → Real.posLog t = max (Real.log t) 0 := fun {t} ht => by
    simp [Real.posLog, max_comm]
  have hposLog_mul : ∀ (n : ℕ) {t : ℝ}, 0 < t → (n : ℝ) * Real.posLog t = max ((n : ℝ) * Real.log t) 0 :=
    fun n {t} ht => by
      rw [hposLog_eq ht, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]
  rw [hposLog_mul w₀.mult (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _))]
  rw [add_assoc]
  congr 1
  rw [← Equiv.sum_comp idxEquiv.symm]
  simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Equiv.apply_symm_apply]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => (hposLog_mul w.1.mult (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _))).symm
  · rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun v _ => (hposLog_eq (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _))).symm

/-- Kernel of `sUnitLogMap` consists exactly of roots of unity in `K`. -/
lemma sUnitLogMap_eq_zero_iff_root {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T})
    (x : tUnitSubgroup K T) :
    sUnitLogMap T idxEquiv (Additive.ofMul x) = 0 ↔ ∃ k : ℕ, 0 < k ∧ (x.1 : K) ^ k = 1 := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  constructor
  · intro h0
    have hfin : ∀ v : NumberField.FinitePlace K, v (x.1 : K) = 1 := by
      intro v
      by_cases hv : v ∈ T
      · have hi := congrFun h0 (idxEquiv.symm (Sum.inr ⟨v, hv⟩))
        simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul,
          Equiv.apply_symm_apply, Pi.zero_apply] at hi
        have hpos : 0 < v (x.1 : K) := NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero _)
        exact (Real.log_eq_zero.mp hi).elim (fun h => by linarith) (fun h => h.elim id (fun h => by linarith))
      · exact x.2 v hv
    obtain ⟨u, hu⟩ := exists_ringUnit_of_all_finitePlace_eq_one x.1 hfin
    have hlog_u : NumberField.Units.logEmbedding K (Additive.ofMul u) = 0 := by
      ext w
      have hi := congrFun h0 (idxEquiv.symm (Sum.inl w))
      simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul,
        Equiv.apply_symm_apply, Pi.zero_apply] at hi
      simpa [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, hu] using hi
    have htors : u ∈ NumberField.Units.torsion K :=
      (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mp hlog_u
    refine ⟨NumberField.Units.torsionOrder K, NumberField.Units.torsionOrder_pos K, ?_⟩
    rw [← hu, ← NumberField.Units.coe_pow, NumberField.Units.pow_torsionOrder_eq_one K htors,
      NumberField.Units.coe_one]
  · rintro ⟨k, hk, hpow⟩
    ext i
    simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Pi.zero_apply]
    have hpos_k : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    cases hi : idxEquiv i with
    | inl w =>
      have hw : w.1 (x.1 : K) ^ k = 1 := by rw [← map_pow, hpow, map_one]
      have hl : (k : ℝ) * Real.log (w.1 (x.1 : K)) = 0 := by rw [← Real.log_pow, hw, Real.log_one]
      have : Real.log (w.1 (x.1 : K)) = 0 := (mul_eq_zero.mp hl).resolve_left hpos_k
      simp [hi, this]
    | inr v =>
      have hv : v.1 (x.1 : K) ^ k = 1 := by rw [← map_pow, hpow, map_one]
      have hl : (k : ℝ) * Real.log (v.1 (x.1 : K)) = 0 := by rw [← Real.log_pow, hv, Real.log_one]
      have : Real.log (v.1 (x.1 : K)) = 0 := (mul_eq_zero.mp hl).resolve_left hpos_k
      simp [hi, this]

/-- `ordPlace` equals `FractionalIdeal.count` on the principal fractional ideal `(x)`. -/
private lemma ordPlace_eq_count {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (x : Kˣ) :
    ordPlace v (Additive.ofMul x) =
      FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) := by
  obtain ⟨n, ⟨d, hd⟩, hx⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ (x : K)
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hn0 : n ≠ 0 := fun h0 => Units.ne_zero x (by
    rw [← hx, h0, IsFractionRing.mk'_eq_div, map_zero, zero_div])
  have hval : v.maximalIdeal.valuation K (x : K) =
      WithZero.exp
        ((Associates.mk v.maximalIdeal.asIdeal).count (Associates.mk (Ideal.span {d})).factors -
         (Associates.mk v.maximalIdeal.asIdeal).count (Associates.mk (Ideal.span {n})).factors : ℤ) := by
    rw [← hx, HeightOneSpectrum.valuation_of_mk',
      HeightOneSpectrum.intValuation_if_neg _ hn0,
      HeightOneSpectrum.intValuation_if_neg _ hd0,
      ← WithZero.exp_sub]
    congr 1; ring
  have hJ_ne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero x)
  have hJ_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        (Ideal.span {n} : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← map_mul]
    congr 1
    rw [← hx, IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v.maximalIdeal hJ_ne hJ_eq]
  simp only [ordPlace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hval,
    WithZero.log_exp]
  ring

/-- Construction of a `ℤ`-basis of the `T`-unit logarithmic lattice whose determinant magnitude
equals `R T = (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ)`. -/
theorem exists_sUnitLattice_basis {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T}) :
    let G := Subgroup.closure {c : ClassGroup (𝓞 K) |
      ∃ v ∈ T, ∃ I : (Ideal (𝓞 K))⁰, I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}
    let RT : ℝ := (Nat.card G : ℝ) * NumberField.Units.regulator K *
      ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
    ∃ (gen : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → tUnitSubgroup K T),
      let v : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) →
          (Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → ℝ) :=
        fun j => sUnitLogMap T idxEquiv (Additive.ofMul (gen j))
      LinearIndependent ℝ v ∧
      (∀ x : tUnitSubgroup K T, ∃ t : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → ℤ,
        sUnitLogMap T idxEquiv (Additive.ofMul x) = ∑ j, t j • v j) ∧
      |(Matrix.of (fun i j => v j i)).det| = RT := by
  classical
  intro G RT
  let r := Nat.card (NumberField.InfinitePlace K) + T.card - 1
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  let mkIdeal (v : T) : (Ideal (𝓞 K))⁰ :=
    ⟨v.1.maximalIdeal.asIdeal, mem_nonZeroDivisors_of_ne_zero v.1.maximalIdeal.ne_bot⟩
  let ordT : Additive (tUnitSubgroup K T) →+ (T → ℤ) :=
    { toFun := fun x v => ordPlace v.1 (Additive.ofMul x.toMul.1)
      map_zero' := by ext v; simp
      map_add' := fun x y => by ext v; simp [map_add] }
  let clsT : (T → ℤ) →+ Additive (ClassGroup (𝓞 K)) :=
    { toFun := fun e => ∑ v : T, e v • Additive.ofMul (ClassGroup.mk0 (mkIdeal v))
      map_zero' := by simp
      map_add' := fun e₁ e₂ => by simp [add_smul, Finset.sum_add_distrib] }
  -- Step 1: `clsT.range = G.toAddSubgroup`
  have hcls_range : clsT.range = G.toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨e, rfl⟩
      change (∑ v : T, e v • Additive.ofMul (ClassGroup.mk0 (mkIdeal v))) ∈ G.toAddSubgroup
      exact AddSubgroup.sum_mem _ fun v _ => AddSubgroup.zsmul_mem _
        (show ClassGroup.mk0 (mkIdeal v) ∈ G from
          Subgroup.subset_closure ⟨v.1, v.2, mkIdeal v, rfl, rfl⟩) (e v)
    · intro g hg
      change g.toMul ∈ G at hg
      have hg' : ∀ c ∈ G, Additive.ofMul c ∈ clsT.range := fun c hc => by
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨v, hv, I, hI, rfl⟩
          refine ⟨Pi.single (M := fun _ : T => ℤ) ⟨v, hv⟩ (1 : ℤ), ?_⟩
          have hIeq : I = mkIdeal ⟨v, hv⟩ := Subtype.ext hI
          subst hIeq
          change ∑ u : T, Pi.single (M := fun _ : T => ℤ) (⟨v, hv⟩ : T) (1 : ℤ) u • Additive.ofMul (ClassGroup.mk0 (mkIdeal u)) = _
          rw [Finset.sum_eq_single ⟨v, hv⟩ (fun u _ hu => by simp [Pi.single_eq_of_ne hu])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩; exact ⟨e₁ + e₂, by rw [map_add, he₁, he₂]; rfl⟩
        · rintro x _ ⟨e, he⟩; exact ⟨-e, by rw [map_neg, he]; rfl⟩
      exact hg' g.toMul hg
  -- Step 2: `ordT.range = clsT.ker`
  have hord_range : ordT.range = clsT.ker := by
    ext e
    constructor
    · rintro ⟨x, rfl⟩
      change ∑ v : T, ordPlace v.1 (Additive.ofMul x.toMul.1) •
        Additive.ofMul (ClassGroup.mk0 (mkIdeal v)) = 0
      set J : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton (𝓞 K)⁰ (x.toMul.1 : K)
      have hJ_ne : J ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
      have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' (R := 𝓞 K) (K := K) hJ_ne
      have hsupp : (fun w : HeightOneSpectrum (𝓞 K) =>
          (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K w J).mulSupport ⊆
          (T.image NumberField.FinitePlace.maximalIdeal : Set _) := by
        intro w hw; by_contra hnot
        have hmk_not : NumberField.FinitePlace.mk w ∉ T := fun hm =>
          hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hm, NumberField.FinitePlace.maximalIdeal_mk w⟩))
        have h1 : NumberField.FinitePlace.mk w (x.toMul.1 : K) = 1 := x.toMul.2 _ hmk_not
        have h0 : ordPlace (NumberField.FinitePlace.mk w) (Additive.ofMul x.toMul.1) = 0 :=
          (ordPlace_eq_zero_iff _ _).mpr h1
        rw [ordPlace_eq_count, NumberField.FinitePlace.maximalIdeal_mk] at h0
        exact hw (by change (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K w J = 1; rw [h0, zpow_zero])
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
        Finset.prod_image (fun v₁ _ v₂ _ h => by
          have := congrArg NumberField.FinitePlace.mk h
          rwa [NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal] at this),
        ← Finset.prod_coe_sort T] at hfac
      have hJU_eq : Units.mk0 J hJ_ne =
          ∏ v : T, (FractionalIdeal.mk0 K (mkIdeal v)) ^ ordPlace v.1 (Additive.ofMul x.toMul.1) := by
        apply Units.ext
        rw [Units.val_mk0, Units.coe_prod]
        calc J = ∏ v : T, (v.1.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
              FractionalIdeal.count K v.1.maximalIdeal J := hfac.symm
          _ = _ := Finset.prod_congr rfl fun v _ => by
              rw [Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0, ordPlace_eq_count]
      have hcls1 : ClassGroup.mk K (Units.mk0 J hJ_ne) = 1 := by
        apply (ClassGroup.equiv K).injective
        rw [ClassGroup.equiv_mk, map_one]
        rw [show QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range
          (Units.mapEquiv (↑(FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K)) (Units.mk0 J hJ_ne)) = 1 ↔
          Units.mapEquiv (↑(FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K)) (Units.mk0 J hJ_ne) ∈
            (toPrincipalIdeal (𝓞 K) K).range from QuotientGroup.eq_one_iff _]
        refine ⟨x.toMul.1, Units.ext ?_⟩
        change FractionalIdeal.spanSingleton (𝓞 K)⁰ (x.toMul.1 : K) =
          FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K J
        rw [FractionalIdeal.canonicalEquiv_self, RingEquiv.refl_apply]
      rw [hJU_eq, map_prod] at hcls1
      simp_rw [map_zpow, ClassGroup.mk_mk0] at hcls1
      have hadd := congrArg Additive.ofMul hcls1
      simpa [ofMul_prod, ofMul_zpow, ordT] using hadd
    · intro he
      have hprod1 : ∏ v : T, (ClassGroup.mk0 (mkIdeal v)) ^ (e v) = 1 := by
        have h := congrArg Additive.toMul he
        simpa [clsT, toMul_sum, toMul_zsmul] using h
      let JU : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
        ∏ v : T, (FractionalIdeal.mk0 K (mkIdeal v)) ^ (e v)
      have hcls1 : ClassGroup.mk K JU = 1 := by
        dsimp [JU]; rw [map_prod]; simp_rw [map_zpow, ClassGroup.mk_mk0]; exact hprod1
      have hmem_princ : JU ∈ (toPrincipalIdeal (𝓞 K) K).range := by
        have h1 := congrArg (ClassGroup.equiv K) hcls1
        rw [ClassGroup.equiv_mk, map_one, show Units.mapEquiv
          (↑(FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K)) JU = JU by
            apply Units.ext; change FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K JU.1 = JU.1
            rw [FractionalIdeal.canonicalEquiv_self, RingEquiv.refl_apply]] at h1
        exact (QuotientGroup.eq_one_iff _).mp h1
      obtain ⟨x, hx⟩ := hmem_princ
      have hspan_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) = JU.1 :=
        congrArg Units.val hx
      have hcount_JU : ∀ w : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K w JU.1 =
            ∑ v : T, e v * FractionalIdeal.count K w (v.1.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
        intro w
        have hJU_val : JU.1 = ∏ v : T, ((v.1.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e v)) := by
          dsimp [JU]; rw [Units.coe_prod]
          exact Finset.prod_congr rfl fun v _ => by rw [Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0]
        rw [hJU_val, FractionalIdeal.count_prod]
        · exact Finset.sum_congr rfl fun v _ => FractionalIdeal.count_zpow K w _ _
        · intro v _
          exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.1.maximalIdeal.ne_bot)
      have hx_unit : x ∈ tUnitSubgroup K T := fun u hu => by
        rw [← ordPlace_eq_zero_iff u x, ordPlace_eq_count, hspan_eq, hcount_JU]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : v.1.maximalIdeal ≠ u.maximalIdeal := fun h => by
          have := congrArg NumberField.FinitePlace.mk h
          rw [NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal] at this
          exact hu (this ▸ v.2)
        rw [FractionalIdeal.count_maximal_coprime K u.maximalIdeal hne, mul_zero]
      refine ⟨Additive.ofMul ⟨x, hx_unit⟩, ?_⟩
      ext v
      change ordPlace v.1 (Additive.ofMul x) = e v
      rw [ordPlace_eq_count, hspan_eq, hcount_JU, Finset.sum_eq_single v]
      · rw [FractionalIdeal.count_self, mul_one]
      · intro w _ hw
        have hne : w.1.maximalIdeal ≠ v.1.maximalIdeal := fun h => by
          have := congrArg NumberField.FinitePlace.mk h
          rw [NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal] at this
          exact hw (Subtype.ext this)
        rw [FractionalIdeal.count_maximal_coprime K v.1.maximalIdeal hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ v) h
  -- Step 3: Pick a `ℤ`-basis `eB` of `ordT.range` with `|det| = Nat.card G`.
  have hindex : ordT.range.index = Nat.card G := by
    have heq : (T → ℤ) ⧸ ordT.range ≃+ G.toAddSubgroup := by
      rw [hord_range, ← hcls_range]
      exact QuotientAddGroup.quotientKerEquivRange clsT
    rw [AddSubgroup.index, Nat.card_congr heq.toEquiv]
    rfl
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hfin_idx : ordT.range.FiniteIndex := ⟨by rw [hindex]; exact hG_pos.ne'⟩
  let castT : (T → ℤ) →ₗ[ℤ] (T → ℝ) := (Int.castAddHom ℝ).toIntLinearMap.compLeft T
  have hcastT_inj : Function.Injective castT := fun e₁ e₂ h => funext fun v => by
    have hv : (e₁ v : ℝ) = (e₂ v : ℝ) := congrFun h v
    exact_mod_cast hv
  let L_T : Submodule ℤ (T → ℝ) := ordT.range.toIntSubmodule.map castT
  let L_Z : Submodule ℤ (T → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ T))
  have hL_T_le : L_T ≤ L_Z := by
    rintro _ ⟨e, _, rfl⟩
    rw [(Pi.basisFun ℝ T).mem_span_iff_repr_mem ℤ]
    intro v; exact ⟨e v, by simp [Pi.basisFun_repr, castT]⟩
  haveI : DiscreteTopology L_Z := by
    have hLZ_eq : (L_Z : Set (T → ℝ)) = Set.range (fun e : T → ℤ => fun v : T => (e v : ℝ)) := by
      ext x; simp only [SetLike.mem_coe, L_Z, (Pi.basisFun ℝ T).mem_span_iff_repr_mem ℤ,
        Pi.basisFun_repr, Set.mem_range]
      exact ⟨fun h => ⟨fun v => (h v).choose, funext fun v => (h v).choose_spec⟩,
        fun ⟨e, he⟩ v => ⟨e v, by change (e v : ℝ) = x v; rw [← he]⟩⟩
    exact inferInstance
  haveI : DiscreteTopology L_T := by
    rw [← SetLike.isDiscrete_iff_discreteTopology]
    exact (inferInstance : DiscreteTopology L_Z).isDiscrete.mono hL_T_le
  haveI : IsZLattice ℝ L_T := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (Pi.basisFun ℝ T).span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmem : (Nat.card G : ℤ) • Pi.single v (1 : ℤ) ∈ ordT.range := by
      rw [← hindex]; exact AddSubgroup.nsmul_index_mem ordT.range (Pi.single v 1)
    have hmemR : (Nat.card G : ℝ) • Pi.basisFun ℝ T v ∈ L_T := by
      refine ⟨(Nat.card G : ℤ) • Pi.single v (1 : ℤ), hmem, ?_⟩
      ext u; simp [castT, Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
    have hG_ne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
    rw [show Pi.basisFun ℝ T v = (Nat.card G : ℝ)⁻¹ • ((Nat.card G : ℝ) • Pi.basisFun ℝ T v) by
      rw [inv_smul_smul₀ hG_ne]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmemR)
  haveI : IsZLattice ℝ L_Z := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (Pi.basisFun ℝ T).span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩; exact Submodule.subset_span (Submodule.subset_span ⟨v, rfl⟩)
  let eB_lat : Module.Basis T ℤ L_T := IsZLattice.basis L_T
  have heB_det : |(Matrix.of fun v w : T => (eB_lat w : T → ℝ) v).det| = (Nat.card G : ℝ) := by
    have hcov_T : ZLattice.covolume L_T = |(Matrix.of fun v w : T => (eB_lat w : T → ℝ) v).det| := by
      have h := ZLattice.covolume_eq_det L_T eB_lat
      rw [h, ← Matrix.det_transpose]; rfl
    have hcov_Z : ZLattice.covolume L_Z = 1 := by
      have hbZ_li : LinearIndependent ℤ (fun v : T => (⟨Pi.basisFun ℝ T v, Submodule.subset_span ⟨v, rfl⟩⟩ : L_Z)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have h0 : ∑ v : T, (g v : ℝ) • Pi.basisFun ℝ T v = 0 := by
          have := congrArg Subtype.val hg; simpa [← Int.cast_smul_eq_zsmul ℝ] using this
        exact fun v => by exact_mod_cast (Fintype.linearIndependent_iff.mp (Pi.basisFun ℝ T).linearIndependent) _ h0 v
      have hbZ_sp : ⊤ ≤ Submodule.span ℤ (Set.range (fun v : T => (⟨Pi.basisFun ℝ T v, Submodule.subset_span ⟨v, rfl⟩⟩ : L_Z))) := by
        rintro ⟨x, hx⟩ _
        choose t ht using ((Pi.basisFun ℝ T).mem_span_iff_repr_mem ℤ x).mp hx
        have hxeq : (⟨x, hx⟩ : L_Z) = ∑ v : T, t v • ⟨Pi.basisFun ℝ T v, Submodule.subset_span ⟨v, rfl⟩⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          change x = ∑ v : T, t v • Pi.basisFun ℝ T v
          rw [← (Pi.basisFun ℝ T).sum_repr x]
          exact Finset.sum_congr rfl fun v _ => by
            rw [← ht v]
            change ((algebraMap ℤ ℝ) (t v)) • (Pi.basisFun ℝ T) v = t v • (Pi.basisFun ℝ T) v
            rw [eq_intCast, Int.cast_smul_eq_zsmul ℝ]
        rw [hxeq]; exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (t v) (Submodule.subset_span ⟨v, rfl⟩)
      let bZ : Module.Basis T ℤ L_Z := Module.Basis.mk hbZ_li hbZ_sp
      rw [ZLattice.covolume_eq_det L_Z bZ]
      have h1 : Matrix.of (((↑) : L_Z → T → ℝ) ∘ bZ) = 1 := by
        ext v w; simp [bZ, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      rw [h1, Matrix.det_one, abs_one]
    have hrel := ZLattice.covolume_div_covolume_eq_relIndex L_T L_Z hL_T_le
    rw [hcov_T, hcov_Z, div_one] at hrel
    have hrel_eq : L_T.toAddSubgroup.relIndex L_Z.toAddSubgroup = ordT.range.index := by
      have hZ_eq : L_Z.toAddSubgroup = (⊤ : AddSubgroup (T → ℤ)).map castT.toAddMonoidHom := by
        ext x; simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]
        constructor
        · intro hx
          choose e he using ((Pi.basisFun ℝ T).mem_span_iff_repr_mem ℤ x).mp hx
          exact ⟨e, funext fun v => by simpa [Pi.basisFun_repr, castT] using he v⟩
        · rintro ⟨e, rfl⟩
          rw [(Pi.basisFun ℝ T).mem_span_iff_repr_mem ℤ]
          intro v; exact ⟨e v, by change (e v : ℝ) = (Pi.basisFun ℝ T).repr (castT e) v; simp [Pi.basisFun_repr, castT]⟩
      rw [hZ_eq, show L_T.toAddSubgroup = ordT.range.map castT.toAddMonoidHom from rfl,
        AddSubgroup.relIndex_map_map_of_injective _ _ hcastT_inj,
        AddSubgroup.relIndex_top_right]
    rw [hrel, hrel_eq, hindex]
  -- Lift `eB_lat` to `T → ordT.range` and then to `g_T : T → tUnitSubgroup K T`.
  have heB_mem : ∀ w : T, ∃ e ∈ ordT.range, castT e = (eB_lat w : T → ℝ) := fun w => (eB_lat w).2
  choose eB heB_range heB_cast using heB_mem
  have hgT_ex : ∀ w : T, ∃ g : tUnitSubgroup K T, ordT (Additive.ofMul g) = eB w := fun w => by
    obtain ⟨g, hg⟩ := heB_range w; exact ⟨g.toMul, hg⟩
  choose gT hgT using hgT_ex
  -- Map `NumberField.Units.fundSystem K` into `tUnitSubgroup K T`.
  let uK (i : Fin (NumberField.Units.rank K)) : tUnitSubgroup K T :=
    ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom (NumberField.Units.fundSystem K i), fun v _ => by
      change v (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K i : 𝓞 K)) = 1
      have h1 : ‖NumberField.FinitePlace.embedding v.maximalIdeal
          (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K i : 𝓞 K))‖ = 1 := by
        rw [NumberField.FinitePlace.norm_eq_one_iff_notMem K]
        exact fun hm => v.maximalIdeal.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (Units.isUnit _))
      have h2 := NumberField.FinitePlace.mk_apply v.maximalIdeal
        (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K i : 𝓞 K))
      rw [NumberField.FinitePlace.mk_maximalIdeal] at h2
      rw [h2, h1]⟩
  -- Combine `uK` and `gT` along `idxEquiv`!
  let eInf := NumberField.Units.equivFinRank K
  let gen : Fin r → tUnitSubgroup K T := fun j =>
    match idxEquiv j with
    | Sum.inl w => uK (eInf.symm w)
    | Sum.inr v => gT v
  let vec : Fin r → (Fin r → ℝ) := fun j => sUnitLogMap T idxEquiv (Additive.ofMul (gen j))
  -- Compute determinant by reindexing rows & cols with `idxEquiv.symm` to block upper-triangular form!
  have hdet : |(Matrix.of fun i j : Fin r => vec j i).det| = RT := by
    let Mblk : Matrix ({w : NumberField.InfinitePlace K // w ≠ w₀} ⊕ T)
        ({w : NumberField.InfinitePlace K // w ≠ w₀} ⊕ T) ℝ :=
      Matrix.of fun p q => sUnitLogMap T idxEquiv (Additive.ofMul (gen (idxEquiv.symm q))) (idxEquiv.symm p)
    have hreidx : |(Matrix.of fun i j : Fin r => vec j i).det| = |Mblk.det| := by
      have h := Matrix.det_reindex_self idxEquiv (Matrix.of fun i j : Fin r => vec j i)
      exact congrArg abs h.symm
    rw [hreidx]
    let A : Matrix {w : NumberField.InfinitePlace K // w ≠ w₀} {w : NumberField.InfinitePlace K // w ≠ w₀} ℝ :=
      Matrix.of fun w₁ w₂ => (w₁.1.mult : ℝ) * Real.log (w₁.1 (NumberField.Units.fundSystem K (eInf.symm w₂) : K))
    let B : Matrix {w : NumberField.InfinitePlace K // w ≠ w₀} T ℝ :=
      Matrix.of fun w v => (w.1.mult : ℝ) * Real.log (w.1 ((gT v).1 : K))
    let D : Matrix T T ℝ :=
      Matrix.of fun v₁ v₂ => -(eB v₂ v₁ : ℝ) * Real.log (Ideal.absNorm v₁.1.maximalIdeal.asIdeal : ℝ)
    have hMblk_eq : Mblk = Matrix.fromBlocks A B 0 D := by
      ext p q
      cases p with
      | inl w₁ =>
        cases q with
        | inl w₂ =>
          simp [Mblk, sUnitLogMap, gen, uK, A, w₀]
        | inr v₂ =>
          simp [Mblk, sUnitLogMap, gen, B, w₀]
      | inr v₁ =>
        cases q with
        | inl w₂ =>
          simp only [Mblk, Matrix.of_apply, sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            toMul_ofMul, Equiv.apply_symm_apply, gen, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          have h1 : v₁.1 ((uK (eInf.symm w₂)).1 : K) = 1 := by
            have hnorm : ‖NumberField.FinitePlace.embedding v₁.1.maximalIdeal
                (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w₂) : 𝓞 K))‖ = 1 := by
              rw [NumberField.FinitePlace.norm_eq_one_iff_notMem K]
              exact fun hm => v₁.1.maximalIdeal.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (Units.isUnit _))
            have h2 := NumberField.FinitePlace.mk_apply v₁.1.maximalIdeal
              (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w₂) : 𝓞 K))
            rw [NumberField.FinitePlace.mk_maximalIdeal] at h2
            change v₁.1 (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w₂) : 𝓞 K)) = 1
            rw [h2, hnorm]
          rw [h1, Real.log_one]
        | inr v₂ =>
          simp only [Mblk, Matrix.of_apply, sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            toMul_ofMul, Equiv.apply_symm_apply, gen, Matrix.fromBlocks_apply₂₂, D]
          rw [log_finitePlace_eq]
          have heq : ordPlace v₁.1 (Additive.ofMul (gT v₂).1) = eB v₂ v₁ := congrFun (hgT v₂) v₁
          rw [heq]
    rw [hMblk_eq, Matrix.det_fromBlocks_zero₂₁, abs_mul]
    have hdetA : |A.det| = NumberField.Units.regulator K := by
      have hreg := NumberField.Units.regulator_eq_det K w₀ eInf.symm
      rw [hreg, ← Matrix.det_transpose]
      rfl
    have hdetD : |D.det| = (Nat.card G : ℝ) * ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      let diag : T → ℝ := fun v => -Real.log (Ideal.absNorm v.1.maximalIdeal.asIdeal : ℝ)
      let E : Matrix T T ℝ := Matrix.of fun v₁ v₂ => (eB v₂ v₁ : ℝ)
      have hD_eq : D = Matrix.diagonal diag * E := by
        ext v₁ v₂; simp [D, diag, E, Matrix.mul_apply, Matrix.diagonal_apply]; ring
      rw [hD_eq, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod]
      have hlog_prod : ∏ v : T, |diag v| = ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.prod_coe_sort T]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hpos : 0 < Real.log (Ideal.absNorm v.1.maximalIdeal.asIdeal : ℝ) :=
          Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1.maximalIdeal)
        dsimp [diag]; rw [abs_neg, abs_of_pos hpos]
      have hE_det : |E.det| = (Nat.card G : ℝ) := by
        have hE_eq : E = Matrix.of fun v w : T => (eB_lat w : T → ℝ) v := by
          ext v w; exact congrFun (heB_cast w) v
        rw [hE_eq, heB_det]
      rw [hlog_prod, hE_det, mul_comm]
    rw [hdetA, hdetD]; dsimp [RT]; ring
  have hRT_pos : 0 < RT := mul_pos
    (mul_pos (Nat.cast_pos.mpr hG_pos) (NumberField.Units.regulator_pos K))
    (Finset.prod_pos fun v _ => Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  have hLI : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hmul : (Matrix.of fun i j : Fin r => vec j i).mulVec g = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hg i
    have hdet_ne : (Matrix.of fun i j : Fin r => vec j i).det ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet; linarith
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul
    exact fun i => congrFun h0 i
  refine ⟨gen, hLI, ?_, hdet⟩
  intro x
  -- Decompose `ordT x` in basis `eB_lat`, subtract lift, apply Dirichlet Unit Theorem!
  have hord_in_LT : castT (ordT (Additive.ofMul x)) ∈ L_T := ⟨ordT (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩, rfl⟩
  let tT_raw : T → ℤ := fun w => eB_lat.repr ⟨castT (ordT (Additive.ofMul x)), hord_in_LT⟩ w
  have htT_eq : ordT (Additive.ofMul x) = ∑ w : T, tT_raw w • eB w := by
    apply hcastT_inj
    have hsum : castT (ordT (Additive.ofMul x)) = ∑ w : T, tT_raw w • (eB_lat w : T → ℝ) := by
      have h := congrArg Subtype.val (eB_lat.sum_repr ⟨castT (ordT (Additive.ofMul x)), hord_in_LT⟩)
      rw [Submodule.coe_sum] at h
      exact h.symm
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_zsmul, heB_cast w]
  let y : tUnitSubgroup K T := x * (∏ w : T, (gT w) ^ (tT_raw w))⁻¹
  have hy_fin : ∀ v : NumberField.FinitePlace K, v (y.1 : K) = 1 := fun v => by
    by_cases hv : v ∈ T
    · rw [← ordPlace_eq_zero_iff v y.1]
      have hord_y : ordT (Additive.ofMul y) = 0 := by
        change ordT (Additive.ofMul (x * (∏ w : T, (gT w) ^ (tT_raw w))⁻¹)) = 0
        rw [ofMul_mul, map_add, ofMul_inv, map_neg, ofMul_prod, map_sum]
        simp_rw [ofMul_zpow, map_zsmul, hgT]
        rw [htT_eq, add_neg_cancel]
      exact congrFun hord_y ⟨v, hv⟩
    · exact y.2 v hv
  obtain ⟨u, hu⟩ := exists_ringUnit_of_all_finitePlace_eq_one y.1 hy_fin
  obtain ⟨⟨ζ, eK⟩, hu_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let t : Fin r → ℤ := fun j =>
    match idxEquiv j with
    | Sum.inl w => eK (eInf.symm w)
    | Sum.inr v => tT_raw v
  refine ⟨t, ?_⟩
  have hζ_zero : ∀ w : NumberField.InfinitePlace K, Real.log (w (ζ.1 : K)) = 0 := fun w => by
    have hpow := NumberField.Units.pow_torsionOrder_eq_one K ζ.2
    have hw : w (ζ.1 : K) ^ NumberField.Units.torsionOrder K = 1 := by
      have := congrArg (fun z : (𝓞 K)ˣ => w (z : K)) hpow
      simpa [NumberField.Units.coe_pow, NumberField.Units.coe_one, map_pow] using this
    have hl : (NumberField.Units.torsionOrder K : ℝ) * Real.log (w (ζ.1 : K)) = 0 := by
      rw [← Real.log_pow, hw, Real.log_one]
    exact (mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos K).ne')
  have hy_log : sUnitLogMap T idxEquiv (Additive.ofMul y) =
      ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
        eK (eInf.symm w) • sUnitLogMap T idxEquiv (Additive.ofMul (uK (eInf.symm w))) := by
    ext i
    rw [Finset.sum_apply]
    cases hi : idxEquiv i with
    | inl w =>
      have hterm : ∀ w' : {w : NumberField.InfinitePlace K // w ≠ w₀},
          (eK (eInf.symm w') • sUnitLogMap T idxEquiv (Additive.ofMul (uK (eInf.symm w')))) i =
            (w.1.mult : ℝ) * ((eK (eInf.symm w') : ℝ) * Real.log (w.1 (NumberField.Units.fundSystem K (eInf.symm w') : K))) :=
        fun w' => by simp [sUnitLogMap, hi, uK, zsmul_eq_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hi]
      congr 1
      rw [← hu, hu_eq]
      dsimp only
      have hne1 : (algebraMap (𝓞 K) K (ζ.1 : 𝓞 K)) ≠ 0 := by
        intro h; exact Units.ne_zero ζ.1 (NumberField.RingOfIntegers.coe_injective (by simpa using h))
      have hne2 : (algebraMap (𝓞 K) K ((∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^ (eK i) : (𝓞 K)ˣ) : 𝓞 K)) ≠ 0 := by
        intro h
        exact Units.ne_zero (∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^ (eK i))
          (NumberField.RingOfIntegers.coe_injective (by rw [map_zero]; exact h))
      rw [Units.val_mul, map_mul, map_mul, Real.log_mul
        (NumberField.InfinitePlace.pos_iff.mpr hne1).ne'
        (NumberField.InfinitePlace.pos_iff.mpr hne2).ne', hζ_zero w.1, zero_add]
      have hval_prod : (algebraMap (𝓞 K) K ((∏ j : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K j) ^ (eK j) : (𝓞 K)ˣ) : 𝓞 K)) =
          ∏ j : Fin (NumberField.Units.rank K), ((algebraMap (𝓞 K) K (NumberField.Units.fundSystem K j : 𝓞 K)) ^ (eK j)) := by
        rw [Units.coe_prod, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        let fK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
        change (fK (NumberField.Units.fundSystem K j ^ eK j) : K) = (fK (NumberField.Units.fundSystem K j) : K) ^ eK j
        rw [map_zpow, Units.val_zpow_eq_zpow_val]
      have hne_j : ∀ j : Fin (NumberField.Units.rank K),
          algebraMap (𝓞 K) K (NumberField.Units.fundSystem K j : 𝓞 K) ≠ 0 := fun j h =>
        Units.ne_zero (NumberField.Units.fundSystem K j)
          (NumberField.RingOfIntegers.coe_injective (by rw [map_zero]; exact h))
      rw [hval_prod, map_prod, Real.log_prod (fun j _ => by
        rw [map_zpow₀]
        exact zpow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr (hne_j j)).ne')]
      rw [← Equiv.sum_comp eInf.symm]
      refine Finset.sum_congr rfl fun w' _ => by rw [map_zpow₀, Real.log_zpow]
    | inr v =>
      simp only [sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hi, hy_fin v.1, Real.log_one]
      symm
      refine Finset.sum_eq_zero fun w' _ => ?_
      simp only [Pi.smul_apply, sUnitLogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hi]
      have h1 : v.1 ((uK (eInf.symm w')).1 : K) = 1 := by
        have hn : ‖NumberField.FinitePlace.embedding v.1.maximalIdeal
            (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w') : 𝓞 K))‖ = 1 := by
          rw [NumberField.FinitePlace.norm_eq_one_iff_notMem K]
          exact fun hm => v.1.maximalIdeal.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (Units.isUnit _))
        have h2 := NumberField.FinitePlace.mk_apply v.1.maximalIdeal
          (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w') : 𝓞 K))
        rw [NumberField.FinitePlace.mk_maximalIdeal] at h2
        change v.1 (algebraMap (𝓞 K) K (NumberField.Units.fundSystem K (eInf.symm w') : 𝓞 K)) = 1
        rw [h2, hn]
      rw [h1, Real.log_one, smul_zero]
  have hx_eq : sUnitLogMap T idxEquiv (Additive.ofMul x) =
      sUnitLogMap T idxEquiv (Additive.ofMul y) +
        ∑ w : T, tT_raw w • sUnitLogMap T idxEquiv (Additive.ofMul (gT w)) := by
    have : x = y * ∏ w : T, (gT w) ^ (tT_raw w) := by dsimp [y]; group
    conv_lhs => rw [this, ofMul_mul, map_add, ofMul_prod, map_sum]
    congr 1; exact Finset.sum_congr rfl fun w _ => by rw [ofMul_zpow, map_zsmul]
  rw [hx_eq, hy_log, ← Equiv.sum_comp idxEquiv.symm, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by simp [t, vec, gen]
  · exact Finset.sum_congr rfl fun v _ => by simp [t, vec, gen]

end UnitReducedCoordinates
