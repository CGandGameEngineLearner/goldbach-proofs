import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D12
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D14
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D15

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Log.lean`).
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Log.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

section euler

variable {ι K : Type*} [Field K]

noncomputable def eulerAntideriv (g : MvPowerSeries ι K) : MvPowerSeries ι K :=
  fun d ↦ (d.degree : K)⁻¹ * MvPowerSeries.coeff d g

theorem coeff_eulerAntideriv (g : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (eulerAntideriv g)
      = (d.degree : K)⁻¹ * MvPowerSeries.coeff d g := rfl

@[simp]
theorem constantCoeff_eulerAntideriv (g : MvPowerSeries ι K) :
    constantCoeff (eulerAntideriv g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerAntideriv]
  simp

end euler

namespace FormalGroupLaw

section log

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw K ι)

noncomputable def log (i : ι) : MvPowerSeries ι K :=
  eulerAntideriv (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)

@[simp]
theorem constantCoeff_log (i : ι) : constantCoeff (Φ.log i) = 0 :=
  constantCoeff_eulerAntideriv _

theorem coeff_single_log (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single j 1) (Φ.log i) = if i = j then 1 else 0 := by
  classical
  rw [log, coeff_eulerAntideriv, map_sum]
  have hterm (l : ι) : MvPowerSeries.coeff (Finsupp.single j 1)
      (Φ.diffMatrix⁻¹ i l * MvPowerSeries.X l)
      = if l = j then constantCoeff (Φ.diffMatrix⁻¹ i l) else 0 := by
    have hX : (MvPowerSeries.X l : MvPowerSeries ι K)
        = MvPowerSeries.monomial (Finsupp.single l 1) 1 := rfl
    by_cases hl : l = j
    · subst hl
      rw [ite_eq_left rfl, hX, MvPowerSeries.coeff_mul_monomial, ite_eq_left le_rfl]
      simp
    · rw [ite_eq_right hl, hX, MvPowerSeries.coeff_mul_monomial, ite_eq_right]
      intro hle
      have h1 := Finsupp.le_def.mp hle l
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hl] at h1
      exact absurd h1 (by lia)
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l,
    Finset.sum_ite_eq' Finset.univ j (fun l ↦ constantCoeff (Φ.diffMatrix⁻¹ i l)),
    ite_eq_left (Finset.mem_univ j)]
  have h2 : (Φ.diffMatrix⁻¹.map (constantCoeff (R := K))) i j
      = (1 : Matrix ι ι K) i j := by
    rw [Φ.diffMatrixInv_map_constantCoeff]
  rw [Matrix.map_apply, Matrix.one_apply] at h2
  rw [h2]
  simp [Finsupp.degree_single]

theorem log_sub_X_order (i : ι) (e : ι →₀ ℕ) (he : e.degree ≤ 1) :
    coeff e (Φ.log i - X i) = 0 := by
  rw [map_sub]
  rcases Nat.lt_or_ge e.degree 1 with h | h
  · have h0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by lia)
    subst h0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      Φ.constantCoeff_log, constantCoeff_X, sub_zero]
  · have he1 : e.degree = 1 := by lia
    obtain ⟨j, rfl⟩ : ∃ j, e = Finsupp.single j 1 := by
      have hne0 : e ≠ 0 := by intro h0; rw [h0, map_zero] at he1; simp at he1
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
      refine ⟨j, ?_⟩
      have hej : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have hejle : e j ≤ 1 := he1 ▸ Finsupp.le_degree j e
      ext s
      rcases eq_or_ne s j with rfl | hs
      · rw [Finsupp.single_eq_same]; lia
      · rw [Finsupp.single_eq_of_ne hs]
        by_contra hne
        have hes : 1 ≤ e s := Nat.one_le_iff_ne_zero.mpr hne
        have hsum : e j + e s ≤ e.degree := by
          have hsub : ({j, s} : Finset ι) ⊆ e.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hj
            · exact Finsupp.mem_support_iff.mpr hne
          calc e j + e s = ∑ x ∈ ({j, s} : Finset ι), e x := (Finset.sum_pair (Ne.symm hs)).symm
            _ ≤ ∑ x ∈ e.support, e x := Finset.sum_le_sum_of_subset hsub
            _ = e.degree := (Finsupp.degree_apply e).symm
        lia
    rw [Φ.coeff_single_log, coeff_X]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (Finsupp.single_left_injective one_ne_zero h).symm),
        sub_zero]

noncomputable def exp (i : ι) : MvPowerSeries ι K := invSubst Φ.log i

theorem log_comp_exp (i : ι) : subst Φ.exp (Φ.log i) = X i :=
  subst_invSubst (log_sub_X_order Φ) i

theorem exp_comp_log (i : ι) : subst Φ.log (Φ.exp i) = X i :=
  subst_a_invSubst (log_sub_X_order Φ) i

private lemma pderiv_log_row (i k : ι) :
    ccDerivative k (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = (∑ j, MvPowerSeries.X j * ccDerivative j (Φ.diffMatrix⁻¹ i k)) + Φ.diffMatrix⁻¹ i k := by
  rw [map_sum]
  have hterm (j : ι) : ccDerivative k (Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = MvPowerSeries.X j * ccDerivative j (Φ.diffMatrix⁻¹ i k)
        + if j = k then Φ.diffMatrix⁻¹ i j else 0 := by
    rw [pderiv_mul, ccDerivative_X, Φ.pderiv_diffMatrixInv_symm i j k, mul_comm
      (ccDerivative j (Φ.diffMatrix⁻¹ i k)) (MvPowerSeries.X j), add_comm]
    simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k fun j ↦ Φ.diffMatrix⁻¹ i j,
    ite_eq_left (Finset.mem_univ k)]

variable [CharZero K]

theorem pderiv_log (i k : ι) :
    ccDerivative k (Φ.log i) = Φ.diffMatrix⁻¹ i k := by
  ext d
  have hdeg : (d + Finsupp.single k 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hn : ((d.degree + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr d.degree.succ_ne_zero
  have hkey := congrArg (coeff (R := K) d) (pderiv_log_row Φ i k)
  rw [map_add, coeff_ccDerivative, coeff_sum_X_mul_pderiv] at hkey
  rw [coeff_ccDerivative, log, coeff_eulerAntideriv, hdeg, mul_left_comm, hkey,
    show ((d.degree : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) + coeff d (Φ.diffMatrix⁻¹ i k)
        = ((d.degree + 1 : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) by push_cast; ring,
    inv_mul_cancel_left₀ hn]

private lemma pderiv_inr_log_subst (i k : ι) :
    ccDerivative (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ccDerivative (Sum.inr k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : ccDerivative (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * ccDerivative (Sum.inr k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F Φ i k, pderiv_Yemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Xemb (Sum.inr k) (fun s ↦ by rw [ccDerivative_X]; simp) (Φ.log i),
    zero_add]

private lemma pderiv_inl_log_subst (i k : ι) :
    ccDerivative (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ccDerivative (Sum.inl k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : ccDerivative (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * ccDerivative (Sum.inl k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F_inl Φ i k, pderiv_Xemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Yemb (Sum.inl k)
      (fun s ↦ by rw [ccDerivative_X]; simp) (Φ.log i), add_zero]

theorem log_subst_F (i : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i)
        + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_pderiv_eq_zero (fun s ↦ ?_) ?_
  · rw [map_sub, sub_eq_zero]
    rcases s with k | k
    · exact pderiv_inl_log_subst Φ i k
    · exact pderiv_inr_log_subst Φ i k
  · rw [map_sub, map_add,
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_F Φ)
        (fun j ↦ Φ.zero_constantCoeff j),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_Xemb)
        (fun s ↦ by simp),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_Yemb
        (fun s ↦ by simp),
      constantCoeff_log]
    ring

end log

section logBaseChange

variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw O ι)

private lemma map_log_row (f : O →+* K) (i : ι) :
    MvPowerSeries.map f (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = ∑ j, (Φ.map f).diffMatrix⁻¹ i j * MvPowerSeries.X j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, MvPowerSeries.map_X, Φ.diffMatrixInv_map f, Matrix.map_apply]

theorem coeff_log_map (f : O →+* K) (i : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d ((Φ.map f).log i)
      = (d.degree : K)⁻¹ * f (MvPowerSeries.coeff d (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j))
      := by
  rw [log, coeff_eulerAntideriv, ← Φ.map_log_row f, coeff_map]

variable [IsLocalRing O] {p : ℕ}

theorem coeff_log_map_padic (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    ∃ c : O, f (p : O) ^ (multiplicity p d.degree)
      * MvPowerSeries.coeff d ((Φ.map f).log i) = f c := by
  rw [Φ.coeff_log_map f]
  set k := d.degree with hk
  set cd := MvPowerSeries.coeff d (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j) with hcd
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exact ⟨0, by simp [hk0]⟩
  set v := multiplicity p k with hv
  obtain ⟨m, hm⟩ : p ^ v ∣ k := (pow_multiplicity_dvd _ _)
  have hnd : ¬ p ∣ m := by
    intro hd
    have hdvd : p ^ (v + 1) ∣ k := by rw [hm, pow_succ]; exact mul_dvd_mul_left _ hd
    have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by lia)).mp hdvd
    lia
  obtain ⟨u, hu⟩ := isUnit_natCast_of_not_dvd hp hpmem hnd
  refine ⟨(↑u⁻¹ : O) * cd, ?_⟩
  have hkK : (k : K) = f (p : O) ^ v * f (↑u : O) := by
    have hkO : (k : O) = (p : O) ^ v * (↑u : O) := by rw [hm]; push_cast; rw [← hu]
    rw [← map_natCast f k, hkO, map_mul, map_pow]
  have hbne : f (↑u : O) ≠ 0 := (u.isUnit.map f).ne_zero
  have hfu : (f (↑u : O))⁻¹ = f (↑u⁻¹ : O) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one])
  rw [map_mul, ← hfu, hkK]
  field_simp

theorem coeff_log_map_scale (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    ∃ c : O, f (p : O) ^ d.degree * MvPowerSeries.coeff d ((Φ.map f).log i)
      = f ((p : O) ^ (d.degree - multiplicity p d.degree) * c) := by
  obtain ⟨c, hc⟩ := Φ.coeff_log_map_padic hp hpmem f hfp i d
  refine ⟨c, ?_⟩
  have hvle : multiplicity p d.degree ≤ d.degree :=
    (multiplicity_le_nat_log d.degree).trans (Nat.log_le_self p d.degree)
  rw [map_mul, map_pow, ← hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hvle]

end logBaseChange

section logConvergence

variable {O K : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}

theorem exists_integral_scaled_log (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) :
    ∃ H : MvPowerSeries ι O,
      (∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      Tendsto (fun d ↦ coeff d H) cofinite (𝓝 0) := by
  have hb (d : ι →₀ ℕ) : ∃ b : O,
      f b = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)
        ∧ b ∈ maximalIdeal O ^ (d.degree - multiplicity p d.degree) := by
    obtain ⟨c, hc⟩ := Φ.coeff_log_map_scale hp hpmem f hfp i d
    exact ⟨(p : O) ^ (d.degree - multiplicity p d.degree) * c, hc.symm,
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)⟩
  choose b hb1 hb2 using hb
  refine ⟨b, fun d ↦ hb1 d, ?_⟩
  exact MvPSeries.tendsto_coeff_zero_of_mem_pow (h := b)
    (e := fun d ↦ d.degree - multiplicity p d.degree) (fun d ↦ hb2 d)
    ((tendsto_sub_padicValNat_atTop hp.one_lt).comp Finsupp.tendsto_degree_cofinite)

end logConvergence

end FormalGroupLaw

end ChabautyColeman

end
