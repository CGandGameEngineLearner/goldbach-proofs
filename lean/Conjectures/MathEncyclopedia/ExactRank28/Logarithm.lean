import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Formal
import Conjectures.MathEncyclopedia.ExactRank28.Ideals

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

-- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log
section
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
    · rw [ite_eq_right hij,
        ite_eq_right (fun h ↦ hij (Finsupp.single_left_injective one_ne_zero h).symm), sub_zero]

noncomputable def exp (i : ι) : MvPowerSeries ι K := invSubst Φ.log i

theorem log_comp_exp (i : ι) : subst Φ.exp (Φ.log i) = X i :=
  subst_invSubst (log_sub_X_order Φ) i

theorem exp_comp_log (i : ι) : subst Φ.log (Φ.exp i) = X i :=
  subst_a_invSubst (log_sub_X_order Φ) i

private lemma pderiv_log_row (i k : ι) :
    pderiv k (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = (∑ j, MvPowerSeries.X j * pderiv j (Φ.diffMatrix⁻¹ i k)) + Φ.diffMatrix⁻¹ i k := by
  rw [map_sum]
  have hterm (j : ι) : pderiv k (Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = MvPowerSeries.X j * pderiv j (Φ.diffMatrix⁻¹ i k)
        + if j = k then Φ.diffMatrix⁻¹ i j else 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X,
      Φ.pderiv_diffMatrixInv_symm i j k, add_comm]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k fun j ↦ Φ.diffMatrix⁻¹ i j,
    ite_eq_left (Finset.mem_univ k)]

variable [CharZero K]

theorem pderiv_log (i k : ι) : pderiv k (Φ.log i) = Φ.diffMatrix⁻¹ i k := by
  ext d
  have hdeg : (d + Finsupp.single k 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hn : ((d.degree + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr d.degree.succ_ne_zero
  have hkey := congrArg (coeff (R := K) d) (pderiv_log_row Φ i k)
  rw [map_add, coeff_pderiv, coeff_sum_X_mul_pderiv] at hkey
  rw [coeff_pderiv, log, coeff_eulerAntideriv, hdeg, mul_assoc, hkey,
    show ((d.degree : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) + coeff d (Φ.diffMatrix⁻¹ i k)
        = ((d.degree + 1 : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) by push_cast; ring,
    inv_mul_cancel_left₀ hn]

private lemma pderiv_inr_log_subst (i k : ι) :
    pderiv (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv (Sum.inr k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv (Sum.inr k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F Φ i k, pderiv_Yemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Xemb (Sum.inr k) (fun _ ↦ by simp) (Φ.log i), zero_add]

private lemma pderiv_inl_log_subst (i k : ι) :
    pderiv (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv (Sum.inl k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv (Sum.inl k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F_inl Φ i k, pderiv_Xemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Yemb (Sum.inl k) (fun _ ↦ by simp) (Φ.log i), add_zero]

theorem log_subst_F (i : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i)
        + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i) := by
  refine pderiv.ext (fun s ↦ ?_) ?_
  · rcases s with k | k
    · exact pderiv_inl_log_subst Φ i k
    · exact pderiv_inr_log_subst Φ i k
  · rw [map_add,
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
    ∃ c : O, f (p : O) ^ multiplicity p d.degree *
      MvPowerSeries.coeff d ((Φ.map f).log i) = f c := by
  rw [Φ.coeff_log_map f]
  set k := d.degree with hk
  set cd := MvPowerSeries.coeff d (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j) with hcd
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exact ⟨0, by simp [hk0]⟩
  set v := multiplicity p k
  obtain ⟨m, hm⟩ : p ^ v ∣ k := pow_multiplicity_dvd p k
  have hnd : ¬ p ∣ m := by
    intro hd
    have hdvd : p ^ (v + 1) ∣ k := by rw [hm, pow_succ]; exact mul_dvd_mul_left _ hd
    lia [(Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by lia)).mp hdvd]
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
    ((tendsto_sub_multiplicity_atTop hp.one_lt).comp Finsupp.tendsto_degree_cofinite)

end logConvergence

end FormalGroupLaw

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw
section
section

end
end

-- EllipticCurves.Mathlib.Chabauty.ExpConverge
section
section

open MvPowerSeries Finset Filter

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [Finite σ] {a : σ → MvPowerSeries σ R}

theorem invSubst_eq_sub
    (ha : ∀ (i : σ) (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (a i - X i) = 0) (i : σ) :
    invSubst a i = X i - subst (invSubst a) (a i - X i) := by
  have h := subst_invSubst ha i
  have hb : HasSubst (invSubst a) := hasSubst_invSubst ha
  rw [show a i = X i + (a i - X i) by ring, subst_add hb, subst_X hb] at h
  linear_combination h

end MvPowerSeries

namespace ChabautyColeman

def Dexp (p n : ℕ) : ℕ := (n - 1) / (p - 1)

theorem Dexp_eq (p n : ℕ) : Dexp p n = (n - 1) / (p - 1) := rfl

section
variable {p : ℕ}

private theorem one_add_pred_mul_le_pow (hp : 2 ≤ p) (v : ℕ) : (p - 1) * v + 1 ≤ p ^ v := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : (q + 1) * ((q + 1 - 1) * v + 1) ≤ (q + 1) * (q + 1) ^ v := Nat.mul_le_mul_left _ ih
    calc (q + 1 - 1) * (v + 1) + 1 ≤ (q + 1) * ((q + 1 - 1) * v + 1) := by
            simp only [Nat.add_sub_cancel]
            lia
      _ ≤ (q + 1) * (q + 1) ^ v := h1
      _ = (q + 1) ^ (v + 1) := (pow_succ' (q + 1) v).symm

theorem pred_mul_multiplicity_le (hp : p.Prime) {M : ℕ} (hM : 1 ≤ M) :
    (p - 1) * multiplicity p M ≤ M - 1 := by
  lia [Nat.le_of_dvd (by lia) (pow_multiplicity_dvd p M),
    one_add_pred_mul_le_pow hp.two_le (multiplicity p M)]

theorem pred_mul_Dexp_le (n : ℕ) : (p - 1) * Dexp p n ≤ n - 1 := by
  rw [Dexp_eq, mul_comm]; exact Nat.div_mul_le_self (n - 1) (p - 1)

theorem Dexp_mono {n m : ℕ} (h : n ≤ m) : Dexp p n ≤ Dexp p m :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

theorem Dexp_le {n : ℕ} : Dexp p n ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

theorem multiplicity_le_Dexp (hp : p.Prime) {M : ℕ} (hM : 1 ≤ M) :
    multiplicity p M ≤ Dexp p M := by
  have hp2 := hp.two_le
  rw [Dexp_eq, Nat.le_div_iff_mul_le (by lia : 0 < p - 1), mul_comm]
  exact pred_mul_multiplicity_le hp hM

theorem Dexp_card_add_sum_le (hp : 2 ≤ p) {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, 1 ≤ k i) :
    Dexp p s.card + ∑ i ∈ s, Dexp p (k i) ≤ Dexp p (∑ i ∈ s, k i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Dexp_eq]
  have hcard1 : 1 ≤ s.card := hne.card_pos
  set N := ∑ i ∈ s, k i with hN
  have key : (∑ i ∈ s, (k i - 1)) + s.card = N := by
    have h1 : ∑ i ∈ s, ((k i - 1) + 1) = ∑ i ∈ s, k i :=
      Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hk i hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    lia
  have hcard : Dexp p s.card * (p - 1) ≤ s.card - 1 := by rw [mul_comm]; exact pred_mul_Dexp_le _
  have hsum : (∑ i ∈ s, Dexp p (k i)) * (p - 1) ≤ ∑ i ∈ s, (k i - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by rw [mul_comm]; exact pred_mul_Dexp_le _
  have final : (Dexp p s.card + ∑ i ∈ s, Dexp p (k i)) * (p - 1) ≤ N - 1 := by
    rw [add_mul]
    calc Dexp p s.card * (p - 1) + (∑ i ∈ s, Dexp p (k i)) * (p - 1)
        ≤ (s.card - 1) + ∑ i ∈ s, (k i - 1) := Nat.add_le_add hcard hsum
      _ = N - 1 := by lia
  rw [Dexp_eq p N]
  exact (Nat.le_div_iff_mul_le (by lia : 0 < p - 1)).mpr final

theorem tendsto_sub_Dexp_atTop (hp : 3 ≤ p) :
    Tendsto (fun n ↦ n - Dexp p n) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    have h2 : Dexp p n ≤ Dexp p (n + 1) := by
      rw [Dexp_eq, Dexp_eq]; exact Nat.div_le_div_right (by lia)
    have h3 : Dexp p (n + 1) ≤ Dexp p n + 1 := by
      rw [Dexp_eq, Dexp_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · calc (n + 1 - 1) / (p - 1) = n / (p - 1) := by rw [Nat.add_sub_cancel]
          _ ≤ ((n - 1) + (p - 1)) / (p - 1) := Nat.div_le_div_right (by lia)
          _ = (n - 1) / (p - 1) + 1 := Nat.add_div_right _ (by lia)
    lia
  · intro B
    refine ⟨2 * B + 2, ?_⟩
    have hD : Dexp p (2 * B + 2) ≤ (2 * B + 2 - 1) / 2 := by
      rw [Dexp_eq]; exact Nat.div_le_div_left (by lia) (by norm_num)
    lia

end

section
variable {O K : Type*} [CommRing O] [CommRing K] {f : O →+* K} {p : ℕ}

def IntLevel (f : O →+* K) (p : ℕ) (x : K) (k : ℕ) : Prop :=
  ∃ c : O, f (p : O) ^ k * x = f c

theorem IntLevel.zero (k : ℕ) : IntLevel f p 0 k := ⟨0, by simp⟩

theorem IntLevel.of_f (c : O) : IntLevel f p (f c) 0 := ⟨c, by simp⟩

theorem IntLevel.add {x y : K} {k : ℕ} (hx : IntLevel f p x k) (hy : IntLevel f p y k) :
    IntLevel f p (x + y) k := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  exact ⟨cx + cy, by rw [map_add, ← hcx, ← hcy, mul_add]⟩

theorem IntLevel.neg {x : K} {k : ℕ} (hx : IntLevel f p x k) : IntLevel f p (-x) k := by
  obtain ⟨cx, hcx⟩ := hx
  exact ⟨-cx, by rw [map_neg, ← hcx, mul_neg]⟩

theorem IntLevel.mul {x y : K} {j k : ℕ} (hx : IntLevel f p x j) (hy : IntLevel f p y k) :
    IntLevel f p (x * y) (j + k) := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  exact ⟨cx * cy, by rw [map_mul, ← hcx, ← hcy, pow_add]; ring⟩

theorem IntLevel.mono {x : K} {j k : ℕ} (hx : IntLevel f p x j) (hjk : j ≤ k) :
    IntLevel f p x k := by
  obtain ⟨cx, hcx⟩ := hx
  exact ⟨(p : O) ^ (k - j) * cx, by
    rw [map_mul, map_pow, ← hcx, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]⟩

theorem IntLevel.sum {ι : Type*} {s : Finset ι} {g : ι → K} {k : ℕ}
    (h : ∀ i ∈ s, IntLevel f p (g i) k) : IntLevel f p (∑ i ∈ s, g i) k := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IntLevel.zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem IntLevel.prod {ι : Type*} {s : Finset ι} {g : ι → K} {k : ι → ℕ}
    (h : ∀ i ∈ s, IntLevel f p (g i) (k i)) :
    IntLevel f p (∏ i ∈ s, g i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IntLevel.of_f (f := f) (p := p) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem IntLevel.finsum {ι : Type*} {g : ι → K} {k : ℕ} (hfin : Function.HasFiniteSupport g)
    (h : ∀ i, IntLevel f p (g i) k) : IntLevel f p (∑ᶠ i, g i) k := by
  rw [finsum_eq_sum _ hfin]
  exact IntLevel.sum fun i _ ↦ h i

end

open IsLocalRing

namespace FormalGroupLaw

variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} {f : O →+* K} {p : ℕ}

private lemma coeff_prod_pow_eq_zero_of_lt {b : ι → MvPowerSeries ι K}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {m d : ι →₀ ℕ} (hmd : d.degree < m.degree) :
    coeff d (m.prod fun s a ↦ b s ^ a) = 0 := by
  apply coeff_of_lt_order
  have horder : (m.degree : ℕ∞) ≤ (m.prod fun s a ↦ b s ^ a).order := by
    rw [Finsupp.prod]
    calc (m.degree : ℕ∞) = ∑ s ∈ m.support, (m s : ℕ∞) := by
          rw [Finsupp.degree_apply, Nat.cast_sum]
      _ ≤ ∑ s ∈ m.support, (b s ^ m s).order :=
          Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hb0 s)
      _ ≤ (∏ s ∈ m.support, b s ^ m s).order := le_order_prod _ _
  exact (show (d.degree : ℕ∞) < (m.degree : ℕ∞) by exact_mod_cast hmd).trans_le horder

section
variable [IsLocalRing O] [Fintype ι] [DecidableEq ι]

theorem log_coeff_level (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (Φ : FormalGroupLaw O ι) (i : ι) (m : ι →₀ ℕ) (hm : 1 ≤ m.degree) :
    IntLevel f p (coeff m ((Φ.map f).log i)) (Dexp p m.degree) :=
  (show IntLevel f p (coeff m ((Φ.map f).log i)) (multiplicity p m.degree) from
    Φ.coeff_log_map_padic hp hpmem f hfp i m).mono (multiplicity_le_Dexp hp hm)

end

private theorem prod_bound (hp2 : 2 ≤ p) {b : ι → MvPowerSeries ι K}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {N : ℕ}
    (hbN : ∀ (s : ι) (e : ι →₀ ℕ), e.degree < N → IntLevel f p (coeff e (b s)) (Dexp p e.degree))
    (m : ι →₀ ℕ) (hm2 : 2 ≤ m.degree) {d : ι →₀ ℕ} (hd : d.degree = N) :
    IntLevel f p (coeff d (m.prod fun s e ↦ b s ^ e)) (Dexp p N - Dexp p m.degree) := by
  classical
  set T : Finset (Σ _ : ι, ℕ) := m.support.sigma (fun a ↦ Finset.range (m a)) with hT
  have hTcard : T.card = m.degree := by
    rw [hT, Finset.card_sigma, Finsupp.degree_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.card_range (m a)
  have hprodeq : (m.prod fun s e ↦ b s ^ e) = ∏ x ∈ T, b x.1 := by
    rw [hT, Finset.prod_sigma, Finsupp.prod]
    exact Finset.prod_congr rfl fun a _ ↦ by simp
  rw [hprodeq, coeff_prod]
  refine IntLevel.sum fun l hl ↦ ?_
  rw [mem_finsuppAntidiag] at hl
  obtain ⟨hlsum, -⟩ := hl
  by_cases hzero : ∃ x ∈ T, l x = 0
  · obtain ⟨x0, hx0T, hx0⟩ := hzero
    have hp0 : ∏ x ∈ T, coeff (l x) (b x.1) = 0 :=
      Finset.prod_eq_zero hx0T (by rw [hx0, coeff_zero_eq_constantCoeff_apply, hb0])
    rw [hp0]; exact IntLevel.zero _
  · replace hzero : ∀ x ∈ T, l x ≠ 0 := fun x hx hlx ↦ hzero ⟨x, hx, hlx⟩
    have hdeg1 : ∀ x ∈ T, 1 ≤ (l x).degree := fun x hx ↦
      Nat.one_le_iff_ne_zero.mpr fun h ↦ hzero x hx ((Finsupp.degree_eq_zero_iff _).mp h)
    have hsumdeg : ∑ x ∈ T, (l x).degree = N := by rw [← map_sum Finsupp.degree l T, hlsum, hd]
    have hcard2 : 2 ≤ T.card := hTcard ▸ hm2
    have hltN : ∀ x ∈ T, (l x).degree < N := by
      intro x0 hx0T
      obtain ⟨x1, hx1T, hx1ne⟩ := Finset.exists_mem_ne (by lia : 1 < T.card) x0
      have h2 : ∑ x ∈ ({x0, x1} : Finset _), (l x).degree ≤ ∑ x ∈ T, (l x).degree :=
        Finset.sum_le_sum_of_subset (by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption)
      rw [Finset.sum_pair (Ne.symm hx1ne)] at h2
      lia [hdeg1 x1 hx1T]
    have hlevel : IntLevel f p (∏ x ∈ T, coeff (l x) (b x.1)) (∑ x ∈ T, Dexp p (l x).degree) :=
      IntLevel.prod fun x hx ↦ hbN x.1 (l x) (hltN x hx)
    refine hlevel.mono ?_
    have hpart := Dexp_card_add_sum_le hp2 T (fun x ↦ (l x).degree) hdeg1
    rw [hTcard, hsumdeg] at hpart
    lia

variable [IsLocalRing O] [Fintype ι] [DecidableEq ι]

theorem exp_bounded (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0)
    (Φ : FormalGroupLaw O ι) (i : ι) (d : ι →₀ ℕ) :
    IntLevel f p (coeff d ((Φ.map f).exp i)) (Dexp p d.degree) := by
  set G := Φ.map f with hG
  have ha : ∀ (j : ι) (e : ι →₀ ℕ), e.degree ≤ 1 → coeff e (G.log j - X j) = 0 :=
    fun j ↦ G.log_sub_X_order j
  have hexp0 : ∀ s, constantCoeff (G.exp s) = 0 := fun s ↦ constantCoeff_invSubst ha s
  have hsubst : HasSubst (G.exp) := hasSubst_invSubst ha
  have hrec : ∀ j, G.exp j = X j - subst G.exp (G.log j - X j) := fun j ↦ invSubst_eq_sub ha j
  suffices H : ∀ N, (∀ N' < N, ∀ (j : ι) (e : ι →₀ ℕ), e.degree = N' →
      IntLevel f p (coeff e (G.exp j)) (Dexp p e.degree)) →
      ∀ (j : ι) (e : ι →₀ ℕ), e.degree = N →
        IntLevel f p (coeff e (G.exp j)) (Dexp p e.degree) by
    have key : ∀ N, ∀ (j : ι) (e : ι →₀ ℕ), e.degree = N →
        IntLevel f p (coeff e (G.exp j)) (Dexp p e.degree) := fun N ↦ by
      induction N using Nat.strong_induction_on with
      | _ N ih => exact H N ih
    exact key d.degree i d rfl
  intro N ih j d hd
  rcases lt_or_ge d.degree 2 with hlt2 | hge2
  · have hEX : coeff d (G.exp j) = coeff d (X j : MvPowerSeries ι K) := by
      have h0 := coeff_invSubst_sub_X ha j d (by lia)
      rwa [map_sub, sub_eq_zero] at h0
    rw [hEX, coeff_X]
    refine (show IntLevel f p (if d = Finsupp.single j 1 then (1 : K) else 0) 0 from ?_).mono
      (Nat.zero_le _)
    split_ifs
    · exact ⟨1, by simp⟩
    · exact IntLevel.zero 0
  · have hXd : coeff d (X j : MvPowerSeries ι K) = 0 := by
      rw [coeff_X, ite_eq_right]
      intro h; have hd1 : d.degree = 1 := by rw [h, Finsupp.degree_single]
      lia
    have hcoeff : coeff d (G.exp j) = -coeff d (subst G.exp (G.log j - X j)) := by
      rw [hrec j, map_sub, hXd, zero_sub]
    rw [hcoeff]
    refine IntLevel.neg ?_
    rw [coeff_subst hsubst]
    refine IntLevel.finsum (coeff_subst_finite hsubst (G.log j - X j) d) fun m ↦ ?_
    rw [smul_eq_mul]
    rcases eq_or_ne (coeff m (G.log j - X j)) 0 with h0 | h0
    · rw [h0, zero_mul]; exact IntLevel.zero _
    · have hm2 : 2 ≤ m.degree := by by_contra hc; exact h0 (ha j m (by lia))
      have hgm : coeff m (G.log j - X j) = coeff m (G.log j) := by
        rw [map_sub, coeff_X, ite_eq_right, sub_zero]
        intro h; rw [h, Finsupp.degree_single] at hm2; lia
      rw [hgm]
      rcases lt_or_ge d.degree m.degree with hmd | hmd
      · have hP0 : coeff d (m.prod fun s a ↦ G.exp s ^ a) = 0 :=
          coeff_prod_pow_eq_zero_of_lt hexp0 hmd
        rw [hP0, mul_zero]; exact IntLevel.zero _
      · have hlog : IntLevel f p (coeff m (G.log j)) (Dexp p m.degree) :=
          log_coeff_level hp hpmem hfp Φ j m (by lia)
        have hprod : IntLevel f p (coeff d (m.prod fun s a ↦ G.exp s ^ a))
            (Dexp p d.degree - Dexp p m.degree) :=
          prod_bound hp.two_le hexp0 (fun s e he' ↦ ih e.degree (hd ▸ he') s e rfl) m hm2 rfl
        have hle : Dexp p m.degree ≤ Dexp p d.degree := Dexp_mono hmd
        have hmul := hlog.mul hprod
        rwa [show Dexp p m.degree + (Dexp p d.degree - Dexp p m.degree) = Dexp p d.degree
          by lia] at hmul

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]

open Topology in

theorem exp_converges (hp : p.Prime) (hp2 : p ≠ 2) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (Φ : FormalGroupLaw O ι) (i : ι) :
    ∃ H : MvPowerSeries ι O,
      (∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d ((Φ.map f).exp i)) ∧
      Tendsto (fun d ↦ coeff d H) cofinite (𝓝 0) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hb (d : ι →₀ ℕ) : ∃ b : O,
      f b = f (p : O) ^ d.degree * coeff d ((Φ.map f).exp i)
        ∧ b ∈ maximalIdeal O ^ (d.degree - Dexp p d.degree) := by
    obtain ⟨c, hc⟩ := exp_bounded hp hpmem hfp Φ i d
    refine ⟨(p : O) ^ (d.degree - Dexp p d.degree) * c, ?_,
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)⟩
    rw [map_mul, map_pow, ← hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel Dexp_le]
  choose b hb1 hb2 using hb
  exact ⟨b, fun d ↦ hb1 d, MvPSeries.tendsto_coeff_zero_of_mem_pow (h := b)
    (e := fun d ↦ d.degree - Dexp p d.degree) (fun d ↦ hb2 d)
    ((tendsto_sub_Dexp_atTop hp3).comp Finsupp.tendsto_degree_cofinite)⟩

end FormalGroupLaw

end ChabautyColeman

end
end

-- EllipticCurves.Mathlib.Chabauty.LogIso
section
section

open MvPowerSeries IsLocalRing Filter Topology ChabautyColeman.MvPSeries

namespace ChabautyColeman.FormalGroupLaw

section Helpers

variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K]
  {f : O →+* K} {p : ℕ}

theorem map_eq_rescale {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : ∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d L) :
    MvPowerSeries.map f H = rescale (fun _ ↦ (p : K)) L := by
  ext d
  rw [coeff_map, hH d, coeff_rescale, map_natCast]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]

theorem map_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := ι) f) := fun φ ψ h ↦ by
  ext d; exact hf (by rw [← coeff_map, ← coeff_map, h])

theorem rescale_const_eq_subst (c : K) (L : MvPowerSeries ι K) :
    rescale (fun _ ↦ c) L = subst (fun j ↦ c • X j) L := by
  rw [rescale_eq_subst]; rfl

end Helpers

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}

theorem subst_descent (hf : Function.Injective f)
    {HL HE Hh : ι → MvPowerSeries ι O} {Lg : ι → MvPowerSeries ι K} {E : MvPowerSeries ι K} {i : ι}
    (hHL : ∀ j, MvPowerSeries.map f (HL j) = rescale (fun _ ↦ (p : K)) (Lg j))
    (hHE : MvPowerSeries.map f (HE i) = rescale (fun _ ↦ (p : K)) E)
    (hHh : ∀ j, (p : O) • Hh j = HL j) (hHh0 : ∀ j, constantCoeff (Hh j) = 0)
    (hLg : HasSubst Lg) (hcomp : subst Lg E = X i) :
    subst Hh (HE i) = (p : O) • X i := by
  have hpX : HasSubst (fun j : ι ↦ (p : K) • (X j : MvPowerSeries ι K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hHhs : HasSubst Hh := hasSubst_of_constantCoeff_zero hHh0
  have hmHh : HasSubst (fun j ↦ MvPowerSeries.map f (Hh j)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by rw [← coeff_zero_eq_constantCoeff_apply,
      coeff_map, coeff_zero_eq_constantCoeff_apply, hHh0, map_zero]
  apply map_injective_of_injective hf
  calc MvPowerSeries.map f (subst Hh (HE i))
      = subst (fun j ↦ MvPowerSeries.map f (Hh j)) (MvPowerSeries.map f (HE i)) :=
        map_subst hHhs (HE i)
    _ = subst (fun j ↦ MvPowerSeries.map f (Hh j)) (subst (fun j ↦ (p : K) • X j) E) := by
        rw [hHE, rescale_const_eq_subst]
    _ = subst (fun j ↦ (p : K) • MvPowerSeries.map f (Hh j)) E := by
        rw [subst_comp_subst_apply hpX hmHh]
        congr 1; funext j; rw [subst_smul hmHh, subst_X hmHh]
    _ = subst (fun j ↦ MvPowerSeries.map f (HL j)) E := by
        congr 1; funext j; rw [← map_natCast_smul (MvPowerSeries.map f) O K, hHh]
    _ = subst (fun j ↦ subst (fun j ↦ (p : K) • X j) (Lg j)) E := by
        congr 1; funext j; rw [hHL, rescale_const_eq_subst]
    _ = subst (fun j ↦ (p : K) • X j) (subst Lg E) := (subst_comp_subst_apply hLg hpX E).symm
    _ = subst (fun j ↦ (p : K) • X j) (X i) := by rw [hcomp]
    _ = (p : K) • X i := by rw [subst_X hpX]
    _ = MvPowerSeries.map f ((p : O) • X i) := by
        rw [map_natCast_smul (MvPowerSeries.map f) O K, MvPowerSeries.map_X]

theorem decay_nsmul {h : MvPowerSeries ι O} (n : ℕ)
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Tendsto (fun d ↦ coeff d (n • h)) cofinite (𝓝 0) := by
  simpa only [map_nsmul, smul_zero] using hh.const_smul n

theorem evalT_nsmul (z : ι → O) (n : ℕ) {h : MvPowerSeries ι O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    evalT z (n • h) = n • evalT z h := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, evalT_add z (decay_nsmul n hh) hh, ih]

theorem evalT_natCast_smul (z : ι → O) (n : ℕ) {h : MvPowerSeries ι O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    evalT z ((n : O) • h) = (n : O) • evalT z h := by
  rw [Nat.cast_smul_eq_nsmul, evalT_nsmul z n hh, Nat.cast_smul_eq_nsmul]

theorem decay_X (i : ι) :
    Tendsto (fun d ↦ coeff d (X i : MvPowerSeries ι O)) cofinite (𝓝 0) := by
  refine tendsto_nhds_of_eventually_eq ?_
  rw [eventually_cofinite]
  refine (Set.finite_singleton (Finsupp.single i 1)).subset fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq] at hd
  simp only [Set.mem_singleton_iff]
  by_contra hne; exact hd (by rw [coeff_X, ite_eq_right hne])

theorem tendsto_cancel_smul {g : (ι →₀ ℕ) → O}
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hp0 : (p : O) ≠ 0)
    (hg : Tendsto (fun d ↦ (p : O) * g d) cofinite (𝓝 0)) :
    Tendsto g cofinite (𝓝 0) := by
  rw [(Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff] at hg ⊢
  intro k _
  filter_upwards [hg (k + 1) trivial] with d hd
  rw [hpm, Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton] at hd ⊢
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, mul_left_cancel₀ hp0 (by rw [hw, pow_succ]; ring)⟩

open scoped Classical in

theorem log_injective (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (Φ : FormalGroupLaw O ι) :
    ∃ HL : ι → MvPowerSeries ι O,
      (∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      Function.Injective fun y : ι → O ↦ (fun i ↦ evalT y (HL i)) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  have hfp : f (p : O) ≠ 0 := by rw [map_natCast]; exact_mod_cast hp.pos.ne'
  have hp0 : (p : O) ≠ 0 := fun h ↦ hfp (by rw [h, map_zero])
  choose HL hHL_scale hHL_decay using fun i ↦ Φ.exists_integral_scaled_log hp hpmem f hfp i
  choose HE hHE_scale hHE_decay using fun i ↦ Φ.exp_converges hp hp2 hpmem hfp i
  refine ⟨HL, hHL_scale, ?_⟩

  have hdvd : ∀ i d, (p : O) ∣ coeff d (HL i) := by
    intro i d
    rw [← Ideal.mem_span_singleton, ← hpm]
    rcases eq_or_ne d 0 with rfl | hd0
    · have : coeff 0 (HL i) = 0 := hf (by
        rw [map_zero, hHL_scale i 0, map_zero Finsupp.degree, pow_zero, one_mul,
          coeff_zero_eq_constantCoeff_apply, (Φ.map f).constantCoeff_log])
      rw [this]; exact zero_mem _
    · obtain ⟨c, hc⟩ := Φ.coeff_log_map_scale hp hpmem f hfp i d
      have heq : coeff d (HL i) = (p : O) ^ (d.degree - multiplicity p d.degree) * c :=
        hf (by rw [hHL_scale i d, hc, map_mul, map_pow])
      have hpos : 0 < d.degree :=
        Nat.pos_of_ne_zero fun h ↦ hd0 ((Finsupp.degree_eq_zero_iff d).mp h)
      have hvp : 0 < d.degree - multiplicity p d.degree := by
        lia [ChabautyColeman.pred_mul_multiplicity_le hp (Nat.one_le_iff_ne_zero.mpr hpos.ne'),
          Nat.le_mul_of_pos_left (multiplicity p d.degree) (show 0 < p - 1 by lia [hp.two_le])]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpmem _ hvp)
  choose c hc using fun i d ↦ hdvd i d
  set Hh : ι → MvPowerSeries ι O := fun i ↦ (c i : MvPowerSeries ι O) with hHhdef
  have hHh : ∀ i, (p : O) • Hh i = HL i := fun i ↦ by
    ext d; rw [hHhdef]; exact (hc i d).symm
  have hHL0 : ∀ i, constantCoeff (HL i) = 0 := fun i ↦ hf (by
    rw [map_zero, ← coeff_zero_eq_constantCoeff_apply, hHL_scale i 0, map_zero Finsupp.degree,
      pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, (Φ.map f).constantCoeff_log])
  have hHh0 : ∀ i, constantCoeff (Hh i) = 0 := fun i ↦ by
    have h2 := congrArg (coeff 0) (hHh i)
    rw [MvPowerSeries.coeff_smul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hHL0 i] at h2
    exact (mul_eq_zero.mp h2).resolve_left hp0
  have hHh_decay : ∀ s, Tendsto (fun d ↦ coeff d (Hh s)) cofinite (𝓝 0) := fun s ↦ by
    refine tendsto_cancel_smul hpm hp0 ?_
    have heq : (fun d ↦ (p : O) * coeff d (Hh s)) = fun d ↦ coeff d (HL s) := by
      funext d; simp only [← hHh s, MvPowerSeries.coeff_smul]
    rw [heq]; exact hHL_decay s
  have hdescent : ∀ i, subst Hh (HE i) = (p : O) • X i := fun i ↦
    subst_descent hf (fun j ↦ map_eq_rescale (hHL_scale j)) (map_eq_rescale (hHE_scale i))
      hHh hHh0 (hasSubst_of_constantCoeff_zero fun s ↦ (Φ.map f).constantCoeff_log s)
      ((Φ.map f).exp_comp_log i)
  have hkey : ∀ (y : ι → O) (i), evalT (fun s ↦ evalT y (Hh s)) (HE i) = (p : O) • y i :=
    fun y i ↦ by
      rw [← evalT_subst y (hasSubst_of_constantCoeff_zero hHh0) (hHE_decay i) hHh_decay,
        hdescent i, evalT_natCast_smul y p (decay_X i), evalT_X]
  intro y y' hyy
  have hHh_eq : ∀ i, evalT y (Hh i) = evalT y' (Hh i) := fun i ↦ by
    have h := congrFun hyy i
    simp only [] at h
    rw [← hHh i, evalT_natCast_smul y p (hHh_decay i),
      evalT_natCast_smul y' p (hHh_decay i), smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ hp0 h
  funext i
  have hval : (p : O) • y i = (p : O) • y' i := by
    rw [← hkey y i, ← hkey y' i, funext hHh_eq]
  rw [smul_eq_mul, smul_eq_mul] at hval
  exact mul_left_cancel₀ hp0 hval

section ScaledF

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (p : ℕ)

noncomputable def scaledF (j : ι) : MvPowerSeries (ι ⊕ ι) O :=
  fun d ↦ (p : O) ^ (d.degree - 1) * coeff d (Φ.F j)

@[simp]
theorem coeff_scaledF (j : ι) (d : ι ⊕ ι →₀ ℕ) :
    coeff d (Φ.scaledF p j) = (p : O) ^ (d.degree - 1) * coeff d (Φ.F j) := rfl

theorem constantCoeff_scaledF (j : ι) : constantCoeff (Φ.scaledF p j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledF, map_zero Finsupp.degree,
    coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff, mul_zero]

variable [Finite ι] in
theorem hasSubst_scaledF : MvPowerSeries.HasSubst (Φ.scaledF p) :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.constantCoeff_scaledF p j

end ScaledF

section ScaledFTop

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Finite ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}

theorem decay_scaledF (hpm : maximalIdeal O = Ideal.span {(p : O)}) (j : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledF p j)) cofinite (𝓝 0) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  refine MvPSeries.tendsto_coeff_zero_of_mem_pow
    (fun d ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)) ?_
  exact (tendsto_sub_atTop_nat 1).comp Finsupp.tendsto_degree_cofinite

end ScaledFTop

section Descent

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [Field K]
  {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

private lemma subst_smulX_subst_X_comp (e : ι → ι ⊕ ι) (L : MvPowerSeries ι K) :
    MvPowerSeries.subst (fun t : ι ⊕ ι ↦ (p : K) • (X t : MvPowerSeries (ι ⊕ ι) K))
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L)
      = MvPowerSeries.subst
          (fun s : ι ↦ (p : K) • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have he : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hpX2 : HasSubst fun t : ι ⊕ ι ↦ (p : K) • (X t : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  rw [subst_comp_subst_apply he hpX2]
  congr 1
  funext s
  rw [subst_X hpX2]

private lemma map_subst_X_comp (e : ι → ι ⊕ ι) {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : MvPowerSeries.map f H = rescale (fun _ ↦ (p : K)) L) :
    MvPowerSeries.map f
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O)) H)
      = MvPowerSeries.subst
          (fun s : ι ↦ (p : K) • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have heO : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have heK : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hpX : HasSubst fun j : ι ↦ (p : K) • (X j : MvPowerSeries ι K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hXe : (fun s : ι ↦ MvPowerSeries.map f (X (e s) : MvPowerSeries (ι ⊕ ι) O))
      = fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    funext fun s ↦ MvPowerSeries.map_X f (e s)
  rw [map_subst heO, hXe, hH, rescale_const_eq_subst, subst_comp_subst_apply hpX heK]
  congr 1
  funext s
  rw [subst_smul heK, subst_X heK]

theorem map_scaledF_smul (j : ι) :
    (p : K) • MvPowerSeries.map f (Φ.scaledF p j)
      = rescale (fun _ ↦ (p : K)) ((Φ.map f).F j) := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_map, coeff_scaledF, coeff_rescale, map_mul, map_pow,
    map_natCast, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  have hF : (Φ.map f).F j = MvPowerSeries.map f (Φ.F j) := rfl
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff j]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, hF, coeff_map]

end Descent

section DescentLog

variable {O : Type*} [CommRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

theorem scaled_log_unique (hf : Function.Injective f) {HL HL' : ι → MvPowerSeries ι O}
    (h : ∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i))
    (h' : ∀ i d, f (coeff d (HL' i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) :
    HL = HL' :=
  funext fun i ↦ MvPowerSeries.ext fun d ↦ hf ((h i d).trans (h' i d).symm)

variable [CharZero K]

theorem subst_scaledF_descent (hf : Function.Injective f)
    {HL : ι → MvPowerSeries ι O}
    (hHL : ∀ j, MvPowerSeries.map f (HL j)
      = rescale (fun _ ↦ (p : K)) ((Φ.map f).log j)) (i : ι) :
    MvPowerSeries.subst (Φ.scaledF p) (HL i)
      = MvPowerSeries.subst
          (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) (HL i)
        + MvPowerSeries.subst
            (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) (HL i) := by
  have hpX : HasSubst (fun j : ι ↦ (p : K) • (X j : MvPowerSeries ι K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hpX2 : HasSubst (fun t : ι ⊕ ι ↦ (p : K) • (X t : MvPowerSeries (ι ⊕ ι) K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hmsF : HasSubst fun j ↦ MvPowerSeries.map f (Φ.scaledF p j) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        Φ.constantCoeff_scaledF, map_zero]
  apply map_injective_of_injective hf
  rw [map_add, map_subst_X_comp Sum.inl (hHL i), map_subst_X_comp Sum.inr (hHL i)]
  calc MvPowerSeries.map f (MvPowerSeries.subst (Φ.scaledF p) (HL i))
      = MvPowerSeries.subst (fun j ↦ MvPowerSeries.map f (Φ.scaledF p j))
          (MvPowerSeries.map f (HL i)) := map_subst (Φ.hasSubst_scaledF p) (HL i)
    _ = MvPowerSeries.subst (fun j ↦ MvPowerSeries.map f (Φ.scaledF p j))
          (MvPowerSeries.subst (fun j ↦ (p : K) • X j) ((Φ.map f).log i)) := by
        rw [hHL, rescale_const_eq_subst]
    _ = MvPowerSeries.subst (fun j ↦ (p : K) • MvPowerSeries.map f (Φ.scaledF p j))
          ((Φ.map f).log i) := by
        rw [subst_comp_subst_apply hpX hmsF]
        congr 1
        funext j
        rw [subst_smul hmsF, subst_X hmsF]
    _ = MvPowerSeries.subst
          (fun j ↦ MvPowerSeries.subst (fun t : ι ⊕ ι ↦ (p : K) • X t) ((Φ.map f).F j))
          ((Φ.map f).log i) := by
        congr 1
        funext j
        rw [Φ.map_scaledF_smul j, rescale_const_eq_subst]
    _ = MvPowerSeries.subst (fun t : ι ⊕ ι ↦ (p : K) • X t)
          (MvPowerSeries.subst (fun j ↦ (Φ.map f).F j) ((Φ.map f).log i)) :=
        (subst_comp_subst_apply (Φ.map f).hasSubst_F hpX2 _).symm
    _ = MvPowerSeries.subst
          (fun s : ι ↦ (p : K) • (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          ((Φ.map f).log i)
        + MvPowerSeries.subst
            (fun s : ι ↦ (p : K) • (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
            ((Φ.map f).log i) := by
        rw [(Φ.map f).log_subst_F i, ← coe_substAlgHom hpX2, map_add, coe_substAlgHom hpX2,
          subst_smulX_subst_X_comp Sum.inl, subst_smulX_subst_X_comp Sum.inr]

end DescentLog

section AddHom

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}

open MvPSeries in

theorem log_addHom (hp : p.Prime)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (Φ : FormalGroupLaw O ι) :
    ∃ HL : ι → MvPowerSeries ι O,
      (∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      ∀ (y z : ι → O) (i : ι),
        evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF p j)) (HL i)
          = evalT y (HL i) + evalT z (HL i) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  have hfp : f (p : O) ≠ 0 := by rw [map_natCast]; exact_mod_cast hp.pos.ne'
  choose HL hHL_scale hHL_decay using fun i ↦ Φ.exists_integral_scaled_log hp hpmem f hfp i
  refine ⟨HL, hHL_scale, fun y z i ↦ ?_⟩
  have hTCl : TendstoCofinite (Sum.inl : ι → ι ⊕ ι) :=
    tendstoCofinite_of_injective Sum.inl_injective
  have hTCr : TendstoCofinite (Sum.inr : ι → ι ⊕ ι) :=
    tendstoCofinite_of_injective Sum.inr_injective
  have hdXl : Tendsto (fun d ↦ coeff d (MvPowerSeries.subst
      (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) (HL i))) cofinite (𝓝 0) := by
    have h1 : (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
        = X ∘ Sum.inl := rfl
    rw [h1, ← rename_eq_subst]
    exact decay_rename Sum.inl_injective (hHL_decay i)
  have hdXr : Tendsto (fun d ↦ coeff d (MvPowerSeries.subst
      (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) (HL i))) cofinite (𝓝 0) := by
    have h1 : (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
        = X ∘ Sum.inr := rfl
    rw [h1, ← rename_eq_subst]
    exact decay_rename Sum.inr_injective (hHL_decay i)
  rw [← evalT_subst (Sum.elim y z) (Φ.hasSubst_scaledF p) (hHL_decay i)
      (Φ.decay_scaledF hpm),
    Φ.subst_scaledF_descent hf (fun j ↦ map_eq_rescale (hHL_scale j)) i,
    evalT_add _ hdXl hdXr,
    evalT_subst (Sum.elim y z) hasSubst_Xemb (hHL_decay i) fun s ↦ decay_X _,
    evalT_subst (Sum.elim y z) hasSubst_Yemb (hHL_decay i) fun s ↦ decay_X _]
  have hyl : (fun s ↦ MvPSeries.evalT (Sum.elim y z)
      (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) = y :=
    funext fun s ↦ by rw [evalT_X, Sum.elim_inl]
  have hzr : (fun s ↦ MvPSeries.evalT (Sum.elim y z)
      (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) = z :=
    funext fun s ↦ by rw [evalT_X, Sum.elim_inr]
  rw [hyl, hzr]

end AddHom

section ScaledLogDef

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

noncomputable def scaledLog (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) : MvPowerSeries ι O :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose

theorem coeff_scaledLog_map (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    f (coeff d (Φ.scaledLog hp hpmem f hfp i))
      = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i) :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose_spec.1 d

theorem decay_scaledLog (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (i : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledLog hp hpmem f hfp i)) cofinite (𝓝 0) :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose_spec.2

end ScaledLogDef

section ScaledLogEval

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

theorem evalT_scaledLog_injective (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0) :
    Function.Injective
      fun y : ι → O ↦ (fun i ↦ evalT y (Φ.scaledLog hp hpmem f hfp i)) := by
  obtain ⟨HL, hsc, hinj⟩ := Φ.log_injective hp hp2 hpm hf
  have hEq : Φ.scaledLog hp hpmem f hfp = HL :=
    Φ.scaled_log_unique hf (fun i d ↦ Φ.coeff_scaledLog_map hp hpmem hfp i d) hsc
  rw [hEq]
  exact hinj

theorem evalT_scaledLog_add (hp : p.Prime)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0) (y z : ι → O) (i : ι) :
    evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF p j))
        (Φ.scaledLog hp hpmem f hfp i)
      = evalT y (Φ.scaledLog hp hpmem f hfp i)
        + evalT z (Φ.scaledLog hp hpmem f hfp i) := by
  obtain ⟨HL, hsc, hadd⟩ := Φ.log_addHom hp hpm hf
  have hEq : Φ.scaledLog hp hpmem f hfp = HL :=
    Φ.scaled_log_unique hf (fun i d ↦ Φ.coeff_scaledLog_map hp hpmem hfp i d) hsc
  rw [hEq]
  exact hadd y z i

theorem natCast_mul_evalT_scaledF {p : ℕ}
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (y : ι ⊕ ι → O) (j : ι) :
    (p : O) * evalT y (Φ.scaledF p j) = evalT (fun s ↦ (p : O) * y s) (Φ.F j) := by
  rw [show (p : O) * evalT y (Φ.scaledF p j) = evalT y ((p : O) • Φ.scaledF p j) by
    rw [evalT_natCast_smul y p (Φ.decay_scaledF hpm j), smul_eq_mul]]
  rw [evalT_eq_tsum, evalT_eq_tsum]
  refine tsum_congr fun d ↦ ?_
  rw [MvPowerSeries.coeff_smul, coeff_scaledF]
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff j]
  · have hprod : (d.prod fun s k ↦ ((p : O) * y s) ^ k)
        = (p : O) ^ d.degree * d.prod fun s k ↦ y s ^ k := by
      rw [Finsupp.prod, Finsupp.prod,
        show (∏ s ∈ d.support, ((p : O) * y s) ^ d s)
            = ∏ s ∈ d.support, (p : O) ^ d s * y s ^ d s from
          Finset.prod_congr rfl fun s _ ↦ mul_pow _ _ _,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    have hpp : (p : O) * (p : O) ^ (d.degree - 1) = (p : O) ^ d.degree := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    calc (p : O) * ((p : O) ^ (d.degree - 1) * coeff d (Φ.F j))
          * (d.prod fun s k ↦ y s ^ k)
        = (p : O) * (p : O) ^ (d.degree - 1) * coeff d (Φ.F j)
          * (d.prod fun s k ↦ y s ^ k) := by ring
      _ = coeff d (Φ.F j) * ((p : O) ^ d.degree * (d.prod fun s k ↦ y s ^ k)) := by
          rw [hpp]; ring
      _ = coeff d (Φ.F j) * (d.prod fun s k ↦ ((p : O) * y s) ^ k) := by rw [hprod]

end ScaledLogEval

end ChabautyColeman.FormalGroupLaw

end
end

-- EllipticCurves.Mathlib.AdicFormalGroupLog
section
section

open MvPowerSeries IsLocalRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

instance factIsAdic_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩

end IsDedekindDomain.HeightOneSpectrum

namespace ChabautyColeman

section Helpers

variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K] {f : O →+* K} {c : O}

theorem map_eq_rescale_of_forall_coeff {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : ∀ d, f (coeff d H) = f c ^ d.degree * coeff d L) :
    MvPowerSeries.map f H = rescale (fun _ ↦ f c) L := by
  ext d
  rw [coeff_map, hH d, coeff_rescale]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]

end Helpers

namespace FormalGroupLaw

section ScaledFC

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (c : O)

noncomputable def scaledFC (j : ι) : MvPowerSeries (ι ⊕ ι) O :=
  fun d ↦ c ^ (d.degree - 1) * coeff d (Φ.F j)

@[simp]
theorem coeff_scaledFC (j : ι) (d : ι ⊕ ι →₀ ℕ) :
    coeff d (Φ.scaledFC c j) = c ^ (d.degree - 1) * coeff d (Φ.F j) := rfl

theorem constantCoeff_scaledFC (j : ι) : constantCoeff (Φ.scaledFC c j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledFC, map_zero Finsupp.degree,
    coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff, mul_zero]

variable [Finite ι] in
theorem hasSubst_scaledFC : MvPowerSeries.HasSubst (Φ.scaledFC c) :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.constantCoeff_scaledFC c j

end ScaledFC

section Descent

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [Field K]
  {f : O →+* K} {c : O} (Φ : FormalGroupLaw O ι)

private lemma adic_subst_smulX_subst_X_comp (e : ι → ι ⊕ ι) (L : MvPowerSeries ι K) :
    MvPowerSeries.subst (fun t : ι ⊕ ι ↦ f c • (X t : MvPowerSeries (ι ⊕ ι) K))
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L)
      = MvPowerSeries.subst
          (fun s : ι ↦ f c • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have he : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hcX2 : HasSubst fun t : ι ⊕ ι ↦ f c • (X t : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  rw [subst_comp_subst_apply he hcX2]
  congr 1
  funext s
  rw [subst_X hcX2]

private lemma adic_map_subst_X_comp (e : ι → ι ⊕ ι) {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : MvPowerSeries.map f H = rescale (fun _ ↦ f c) L) :
    MvPowerSeries.map f
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O)) H)
      = MvPowerSeries.subst
          (fun s : ι ↦ f c • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have heO : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have heK : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hcX : HasSubst fun j : ι ↦ f c • (X j : MvPowerSeries ι K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hXe : (fun s : ι ↦ MvPowerSeries.map f (X (e s) : MvPowerSeries (ι ⊕ ι) O))
      = fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    funext fun s ↦ MvPowerSeries.map_X f (e s)
  rw [map_subst heO, hXe, hH, rescale_const_eq_subst, subst_comp_subst_apply hcX heK]
  congr 1
  funext s
  rw [subst_smul heK, subst_X heK]

theorem map_scaledFC_smul (j : ι) :
    f c • MvPowerSeries.map f (Φ.scaledFC c j)
      = rescale (fun _ ↦ f c) ((Φ.map f).F j) := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_map, coeff_scaledFC, coeff_rescale, map_mul, map_pow,
    Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  have hF : (Φ.map f).F j = MvPowerSeries.map f (Φ.F j) := rfl
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff j]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, hF, coeff_map]

variable [Fintype ι] [DecidableEq ι] [CharZero K]

theorem subst_scaledFC_descent (hf : Function.Injective f)
    {HL : ι → MvPowerSeries ι O}
    (hHL : ∀ j, MvPowerSeries.map f (HL j)
      = rescale (fun _ ↦ f c) ((Φ.map f).log j)) (i : ι) :
    MvPowerSeries.subst (Φ.scaledFC c) (HL i)
      = MvPowerSeries.subst
          (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) (HL i)
        + MvPowerSeries.subst
            (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) (HL i) := by
  have hcX : HasSubst (fun j : ι ↦ f c • (X j : MvPowerSeries ι K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hcX2 : HasSubst (fun t : ι ⊕ ι ↦ f c • (X t : MvPowerSeries (ι ⊕ ι) K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hmsF : HasSubst fun j ↦ MvPowerSeries.map f (Φ.scaledFC c j) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        Φ.constantCoeff_scaledFC, map_zero]
  apply map_injective_of_injective hf
  rw [map_add, adic_map_subst_X_comp Sum.inl (hHL i), adic_map_subst_X_comp Sum.inr (hHL i)]
  calc MvPowerSeries.map f (MvPowerSeries.subst (Φ.scaledFC c) (HL i))
      = MvPowerSeries.subst (fun j ↦ MvPowerSeries.map f (Φ.scaledFC c j))
          (MvPowerSeries.map f (HL i)) := map_subst (Φ.hasSubst_scaledFC c) (HL i)
    _ = MvPowerSeries.subst (fun j ↦ MvPowerSeries.map f (Φ.scaledFC c j))
          (MvPowerSeries.subst (fun j ↦ f c • X j) ((Φ.map f).log i)) := by
        rw [hHL, rescale_const_eq_subst]
    _ = MvPowerSeries.subst (fun j ↦ f c • MvPowerSeries.map f (Φ.scaledFC c j))
          ((Φ.map f).log i) := by
        rw [subst_comp_subst_apply hcX hmsF]
        congr 1
        funext j
        rw [subst_smul hmsF, subst_X hmsF]
    _ = MvPowerSeries.subst
          (fun j ↦ MvPowerSeries.subst (fun t : ι ⊕ ι ↦ f c • X t) ((Φ.map f).F j))
          ((Φ.map f).log i) := by
        congr 1
        funext j
        rw [Φ.map_scaledFC_smul j, rescale_const_eq_subst]
    _ = MvPowerSeries.subst (fun t : ι ⊕ ι ↦ f c • X t)
          (MvPowerSeries.subst (fun j ↦ (Φ.map f).F j) ((Φ.map f).log i)) :=
        (subst_comp_subst_apply (Φ.map f).hasSubst_F hcX2 _).symm
    _ = MvPowerSeries.subst
          (fun s : ι ↦ f c • (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          ((Φ.map f).log i)
        + MvPowerSeries.subst
            (fun s : ι ↦ f c • (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
            ((Φ.map f).log i) := by
        rw [(Φ.map f).log_subst_F i, ← coe_substAlgHom hcX2, map_add, coe_substAlgHom hcX2,
          adic_subst_smulX_subst_X_comp Sum.inl, adic_subst_smulX_subst_X_comp Sum.inr]

end Descent

section MulSeries

variable {O : Type*} [CommRing O] (Φ : FormalGroupLaw O Unit)

noncomputable def mulSeries : ℕ → MvPowerSeries Unit O
  | 0 => 0
  | m + 1 => MvPowerSeries.subst
      (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ mulSeries m)
      (Φ.F ())

theorem mulSeries_zero : Φ.mulSeries 0 = 0 := rfl

theorem mulSeries_succ (m : ℕ) : Φ.mulSeries (m + 1) = MvPowerSeries.subst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m)
    (Φ.F ()) := rfl

theorem constantCoeff_mulSeries (m : ℕ) : constantCoeff (Φ.mulSeries m) = 0 := by
  induction m with
  | zero => rw [mulSeries_zero, map_zero]
  | succ m ih =>
    have h0 : ∀ i : Unit ⊕ Unit, constantCoeff (Sum.elim (fun _ : Unit ↦
        (X () : MvPowerSeries Unit O)) (fun _ : Unit ↦ Φ.mulSeries m) i) = 0 := by
      rintro (u | u)
      · exact constantCoeff_X ()
      · exact ih
    rw [mulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0
      (Φ.zero_constantCoeff ())

theorem hasSubst_mulSeries_pair (m : ℕ) : MvPowerSeries.HasSubst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero (by
    rintro (u | u)
    · exact constantCoeff_X ()
    · exact Φ.constantCoeff_mulSeries m)

theorem hasSubst_mulSeries (m : ℕ) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ Φ.constantCoeff_mulSeries m

theorem map_mulSeries {O' : Type*} [CommRing O'] (f : O →+* O') (m : ℕ) :
    MvPowerSeries.map f (Φ.mulSeries m) = (Φ.map f).mulSeries m := by
  induction m with
  | zero => rw [mulSeries_zero, mulSeries_zero, map_zero]
  | succ m ih =>
    rw [mulSeries_succ, mulSeries_succ, map_subst (Φ.hasSubst_mulSeries_pair m)]
    congr 1
    funext i
    rcases i with u | u
    · exact MvPowerSeries.map_X f _
    · exact ih

end MulSeries

section LogMul

private lemma subst_zero_fam {σ R : Type*} [Finite σ] [CommRing R] {f : MvPowerSeries σ R}
    (hf : constantCoeff f = 0) :
    MvPowerSeries.subst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) f = 0 := by
  have h0 : MvPowerSeries.HasSubst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ map_zero _
  ext d
  rw [coeff_subst h0]
  refine (finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_).trans (map_zero (coeff d)).symm
  rcases eq_or_ne m 0 with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    rw [Finsupp.prod, Finset.prod_eq_zero hi
      (zero_pow (Finsupp.mem_support_iff.mp hi)), map_zero, smul_zero]

variable {K : Type*} [Field K] [CharZero K] (Φ : FormalGroupLaw K Unit)

theorem subst_mulSeries_log (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.log ()) = m • Φ.log () := by
  induction m with
  | zero => rw [mulSeries_zero, zero_smul, subst_zero_fam (Φ.constantCoeff_log ())]
  | succ m ih =>
    have hpair := Φ.hasSubst_mulSeries_pair m
    have hXfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Φ.mulSeries m)) (X (Sum.inl s) : MvPowerSeries (Unit ⊕ Unit) K))
        = (X ∘ id : Unit → MvPowerSeries Unit K) :=
      funext fun s ↦ by cases s; rw [subst_X hpair]; rfl
    have hψfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Φ.mulSeries m)) (X (Sum.inr s) : MvPowerSeries (Unit ⊕ Unit) K))
        = fun _ : Unit ↦ Φ.mulSeries m :=
      funext fun s ↦ by rw [subst_X hpair]; rfl
    have hinl : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inl s) :
        MvPowerSeries (Unit ⊕ Unit) K) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    have hinr : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inr s) :
        MvPowerSeries (Unit ⊕ Unit) K) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    calc MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries (m + 1)) (Φ.log ())
        = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
            (MvPowerSeries.subst (fun j : Unit ↦ Φ.F j) (Φ.log ())) := by
          rw [show (fun _ : Unit ↦ Φ.mulSeries (m + 1)) = fun j : Unit ↦ MvPowerSeries.subst
            (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m) (Φ.F j) from
              funext fun j ↦ by cases j; rw [mulSeries_succ],
            subst_comp_subst_apply (hasSubst_F Φ) hpair]
      _ = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
            (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
                MvPowerSeries (Unit ⊕ Unit) K)) (Φ.log ()))
          + MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
              (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
                  MvPowerSeries (Unit ⊕ Unit) K)) (Φ.log ())) := by
          rw [Φ.log_subst_F (), ← coe_substAlgHom hpair, map_add, coe_substAlgHom hpair]
      _ = Φ.log () + m • Φ.log () := by
          rw [subst_comp_subst_apply hinl hpair, subst_comp_subst_apply hinr hpair,
            hXfam, hψfam, ← rename_eq_subst, rename_id, ih]
          rfl
      _ = (m + 1) • Φ.log () := (succ_nsmul' _ _).symm

theorem subst_mulSeries_diffInv_mul_pderiv (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ())
        * pderiv () (Φ.mulSeries m)
      = m • Φ.diffMatrix⁻¹ () () := by
  have h := congrArg (pderiv ()) (Φ.subst_mulSeries_log m)
  rw [map_nsmul, pderiv_subst (Φ.hasSubst_mulSeries m), Φ.pderiv_log] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, Φ.pderiv_log] at h
  exact h

end LogMul

end FormalGroupLaw

section AdicScaledLog

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

private lemma coe_injective :
    Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
  fun _ _ h ↦ Subtype.ext h

private lemma exists_prime_mem_maximalIdeal [Finite (R ⧸ v.asIdeal)] :
    ∃ p : ℕ, p.Prime ∧
      (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) := by
  have hfin : Finite (v.adicCompletionIntegers K ⧸ maximalIdeal (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  have := Fintype.ofFinite (v.adicCompletionIntegers K ⧸ maximalIdeal (v.adicCompletionIntegers K))
  set p := ringChar (v.adicCompletionIntegers K ⧸ maximalIdeal (v.adicCompletionIntegers K))
  refine ⟨p, CharP.char_is_prime
    (v.adicCompletionIntegers K ⧸ maximalIdeal (v.adicCompletionIntegers K)) p, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem exists_valued_eq_exp_neg {x : v.adicCompletionIntegers K}
    (hx : x ∈ maximalIdeal (v.adicCompletionIntegers K)) (hx0 : x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-(e : ℤ)) := by
  have hv0 : Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    simpa using hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K)
      = exp m := ⟨_, (exp_log hv0).symm⟩
  have hle := (v.mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)).mp (by rwa [pow_one])
  rw [hm, exp_le_exp] at hle
  push_cast at hle
  exact ⟨(-m).toNat, by lia, by rw [hm]; congr 1; lia⟩

variable [CharZero K] in
open FormalGroupLaw in

private lemma exists_integral_scaled_log {p e : ℕ} {π : v.adicCompletionIntegers K}
    (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpe : Valued.v (((p : v.adicCompletionIntegers K) :
      v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-(e : ℤ)))
    (hπe : Valued.v ((π : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-1 : ℤ))
    (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit) :
    ∃ lhat : MvPowerSeries Unit (v.adicCompletionIntegers K), ∀ d : Unit →₀ ℕ,
      ((coeff d lhat : v.adicCompletionIntegers K) : v.adicCompletion K)
        = ((π : v.adicCompletionIntegers K) : v.adicCompletion K) ^ (e * (d.degree - 1)) *
          coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K)
            (v.adicCompletion K))).log ()) := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have hfp : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (p : v.adicCompletionIntegers K) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast hp.pos.ne'
  have hint : ∀ d : Unit →₀ ℕ,
      Valued.v (((π : v.adicCompletionIntegers K) : v.adicCompletion K) ^ (e * (d.degree - 1)) *
        coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).log ())) ≤ 1 := by
    intro d
    rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
    · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_log, mul_zero, map_zero]
      exact zero_le_one
    · obtain ⟨b, hb⟩ := Φ.coeff_log_map_padic hp hpmem _ hfp () d
      have hvp : multiplicity p d.degree < d.degree :=
        lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
          (Nat.le_of_dvd hpos (pow_multiplicity_dvd ..))

      have h1 := congrArg Valued.v hb
      rw [map_mul, map_pow, show algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
          (p : v.adicCompletionIntegers K) = (((p : v.adicCompletionIntegers K) :
            v.adicCompletionIntegers K) : v.adicCompletion K) from rfl, hpe] at h1
      have hfb : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) b)
          ≤ 1 := b.2
      have h3 : Valued.v (coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).log ())) ≤ exp ((e * multiplicity p d.degree : ℕ) : ℤ) := by
        have h4 := mul_le_mul_right (h1.le.trans hfb)
          (exp ((e * multiplicity p d.degree : ℕ) : ℤ))
        rwa [mul_one, ← mul_assoc, ← exp_nsmul, nsmul_eq_mul, ← exp_add,
          show ((e * multiplicity p d.degree : ℕ) : ℤ) + (multiplicity p d.degree : ℤ) *
            -(e : ℤ) = 0 by push_cast; ring, exp_zero, one_mul] at h4
      rw [map_mul, map_pow, hπe]
      refine le_trans (mul_le_mul_right h3 _) ?_
      rw [← exp_nsmul, nsmul_eq_mul, ← exp_add, ← exp_zero, exp_le_exp]
      lia [Nat.mul_le_mul_left e (show multiplicity p d.degree ≤ d.degree - 1 by lia)]
  exact ⟨fun d ↦ ⟨_, hint d⟩, fun d ↦ rfl⟩

private lemma unit_finsupp_of_degree_le_one {d : Unit →₀ ℕ} (h : d.degree ≤ 1) :
    d = 0 ∨ d = Finsupp.single () 1 := by
  have hd : d = Finsupp.single () (d ()) := Finsupp.ext fun i ↦ by cases i; simp
  rw [hd, Finsupp.degree_single] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact .inl (by rw [hd, h0, Finsupp.single_zero])
  · exact .inr (by rw [hd, h1])

private lemma smul_left_cancel {O : Type*} [CommRing O] [NoZeroDivisors O] {σ : Type*}
    {c : O} (hc : c ≠ 0) {A B : MvPowerSeries σ O} (h : c • A = c • B) : A = B := by
  ext d
  have h' := congrArg (coeff d) h
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul] at h'
  exact mul_left_cancel₀ hc h'

section ScaledPackage

variable {e : ℕ} {π : v.adicCompletionIntegers K}
  {Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit}
  {lhat : MvPowerSeries Unit (v.adicCompletionIntegers K)}

private def IsScaledLog (e : ℕ) (π : v.adicCompletionIntegers K)
    (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)
    (lhat : MvPowerSeries Unit (v.adicCompletionIntegers K)) : Prop :=
  ∀ d : Unit →₀ ℕ, ((coeff d lhat : v.adicCompletionIntegers K) : v.adicCompletion K)
    = ((π : v.adicCompletionIntegers K) : v.adicCompletion K) ^ (e * (d.degree - 1)) *
      coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K))).log ())

open FormalGroupLaw in
private lemma constantCoeff_of_isScaledLog (hl : IsScaledLog e π Φ lhat) :
    constantCoeff lhat = 0 := by
  have h := hl 0
  rw [map_zero Finsupp.degree, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_log, mul_zero] at h
  exact Subtype.ext (by push_cast; exact h)

open FormalGroupLaw in
private lemma coeff_single_of_isScaledLog (hl : IsScaledLog e π Φ lhat) :
    coeff (Finsupp.single () 1) lhat = 1 := by
  have h := hl (Finsupp.single () 1)
  rw [Finsupp.degree_single, Nat.sub_self, mul_zero, pow_zero, one_mul,
    coeff_single_log] at h
  simp only [ite_eq_left] at h
  exact Subtype.ext (by push_cast; exact h)

private lemma sub_X_of_isScaledLog (hl : IsScaledLog e π Φ lhat) (i : Unit)
    (d : Unit →₀ ℕ) (hd : d.degree ≤ 1) :
    coeff d ((fun _ : Unit ↦ lhat) i - X i) = 0 := by
  rcases unit_finsupp_of_degree_le_one hd with rfl | rfl
  · rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_of_isScaledLog hl, constantCoeff_X, sub_zero]
  · rw [map_sub, coeff_single_of_isScaledLog hl, MvPowerSeries.coeff_X,
      ite_eq_left (by cases i; rfl), sub_self]

open FormalGroupLaw in

private lemma subst_scaledFC_of_isScaledLog [CharZero K] (hπ0 : π ≠ 0)
    (hl : IsScaledLog e π Φ lhat) :
    MvPowerSeries.subst (Φ.scaledFC (π ^ e)) lhat
      = MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
          MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat
        + MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
            MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have hHL : ∀ j : Unit, MvPowerSeries.map
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) ((π ^ e) • lhat)
      = rescale (fun _ ↦ algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
          (π ^ e))
        ((Φ.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).log j) := by
    intro j
    cases j
    refine map_eq_rescale_of_forall_coeff fun d ↦ ?_
    rw [MvPowerSeries.coeff_smul, map_mul, show algebraMap (v.adicCompletionIntegers K)
      (v.adicCompletion K) (coeff d lhat) = ((coeff d lhat : v.adicCompletionIntegers K) :
        v.adicCompletion K) from rfl, hl d, map_pow, show algebraMap
      (v.adicCompletionIntegers K) (v.adicCompletion K) π =
        ((π : v.adicCompletionIntegers K) : v.adicCompletion K) from rfl]
    rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
    · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_log, mul_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, ← pow_add, ← pow_mul]
      congr 2
      conv_rhs => rw [← Nat.succ_pred_eq_of_pos hpos]
      rw [Nat.mul_succ, Nat.pred_eq_sub_one]
      omega
  have hInl : HasSubst fun s : Unit ↦ (X (Sum.inl s) :
      MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hInr : HasSubst fun s : Unit ↦ (X (Sum.inr s) :
      MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have h1 := Φ.subst_scaledFC_descent coe_injective hHL ()
  rw [subst_smul (Φ.hasSubst_scaledFC _), subst_smul hInl, subst_smul hInr, ← smul_add] at h1
  exact smul_left_cancel (pow_ne_zero e hπ0) h1

open FormalGroupLaw in

theorem exists_scaledLog [Finite (R ⧸ v.asIdeal)] [CharZero K]
    (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit) :
    ∃ (n : ℕ) (π : v.adicCompletionIntegers K)
      (lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)),
      1 ≤ n ∧ π ≠ 0 ∧ maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π} ∧
      constantCoeff lhat = 0 ∧ constantCoeff ehat = 0 ∧
      MvPowerSeries.subst (fun _ : Unit ↦ ehat) lhat = X () ∧
      MvPowerSeries.subst (fun _ : Unit ↦ lhat) ehat = X () ∧
      MvPowerSeries.subst (Φ.scaledFC (π ^ n)) lhat
        = MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
            MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat
          + MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
              MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat := by
  obtain ⟨p, hp, hpmem⟩ := exists_prime_mem_maximalIdeal (v := v) (K := K)
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have hp0 : (p : v.adicCompletionIntegers K) ≠ 0 := fun h ↦ hp.ne_zero (by
    have h' := congrArg (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) h
    rw [map_natCast, map_zero] at h'
    exact_mod_cast h')
  obtain ⟨e, he1, hpe⟩ := exists_valued_eq_exp_neg hpmem hp0
  obtain ⟨π, hπirr⟩ :=
    IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨lhat, hl⟩ := exists_integral_scaled_log hp hpmem hpe
    (v.valued_irreducible_adicCompletionIntegers hπirr) Φ
  have hl' : IsScaledLog e π Φ lhat := hl
  have ha := sub_X_of_isScaledLog hl'
  refine ⟨e, π, lhat, invSubst (fun _ ↦ lhat) (), he1, hπirr.ne_zero, hπirr.maximalIdeal_eq,
    constantCoeff_of_isScaledLog hl', constantCoeff_invSubst ha (), ?_, ?_,
    subst_scaledFC_of_isScaledLog hπirr.ne_zero hl'⟩
  · rw [show (fun _ : Unit ↦ invSubst (fun _ ↦ lhat) ()) = invSubst (fun _ ↦ lhat) from
      funext fun i ↦ by cases i; rfl]
    exact subst_invSubst ha ()
  · exact subst_a_invSubst ha ()

end ScaledPackage

end AdicScaledLog

section EvalLayer

open MvPSeries

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))]

private lemma hasEval_pair {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    MvPowerSeries.HasEval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂) :=
  hasEval_of_mem fun i ↦ by rcases i with u | u <;> simpa

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

theorem eval_unit_mem {t : O} (ht : t ∈ maximalIdeal O) {h : MvPowerSeries Unit O}
    (hcc : constantCoeff h = 0) : eval (fun _ : Unit ↦ t) h ∈ maximalIdeal O :=
  eval_mem_maximalIdeal (hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht) h (hcc ▸ zero_mem _)

theorem eval_eval_of_subst_eq_X {t : O} (ht : t ∈ maximalIdeal O)
    {g h : MvPowerSeries Unit O} (hg0 : constantCoeff g = 0)
    (hcomp : MvPowerSeries.subst (fun _ : Unit ↦ g) h = X ()) :
    eval (fun _ : Unit ↦ eval (fun _ : Unit ↦ t) g) h = t := by
  have hE : MvPowerSeries.HasEval (fun _ : Unit ↦ t) := hasEval_of_mem fun _ ↦ ht
  have hS : MvPowerSeries.HasSubst (fun _ : Unit ↦ g) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ hg0
  have h1 := congrArg (eval (fun _ : Unit ↦ t)) hcomp
  rwa [eval_subst hE hS, eval_X] at h1

open FormalGroupLaw in

theorem eval_scaledFC_add (Φ : FormalGroupLaw O Unit) {c : O}
    {lhat : MvPowerSeries Unit O}
    (hadd : MvPowerSeries.subst (Φ.scaledFC c) lhat
      = MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
          MvPowerSeries (Unit ⊕ Unit) O)) lhat
        + MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
            MvPowerSeries (Unit ⊕ Unit) O)) lhat)
    {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    eval (fun _ : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
        (Φ.scaledFC c ())) lhat
      = eval (fun _ : Unit ↦ s₁) lhat + eval (fun _ : Unit ↦ s₂) lhat := by
  have hE := hasEval_pair h₁ h₂
  have hInl : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inl s) :
      MvPowerSeries (Unit ⊕ Unit) O) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hInr : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inr s) :
      MvPowerSeries (Unit ⊕ Unit) O) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have h1 := congrArg (eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)) hadd
  rw [eval_add hE, eval_subst hE (Φ.hasSubst_scaledFC c), eval_subst hE hInl,
    eval_subst hE hInr,
    show (fun s : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
      (X (Sum.inl s) : MvPowerSeries (Unit ⊕ Unit) O)) = fun _ : Unit ↦ s₁ from
      funext fun s ↦ by rw [eval_X, Sum.elim_inl],
    show (fun s : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
      (X (Sum.inr s) : MvPowerSeries (Unit ⊕ Unit) O)) = fun _ : Unit ↦ s₂ from
      funext fun s ↦ by rw [eval_X, Sum.elim_inr]] at h1
  exact h1

open FormalGroupLaw in

theorem eval_F_eq_mul_eval_scaledFC (Φ : FormalGroupLaw O Unit) (c : O)
    {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    eval (Sum.elim (fun _ : Unit ↦ c * s₁) fun _ : Unit ↦ c * s₂) (Φ.F ())
      = c * eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂) (Φ.scaledFC c ()) := by
  have hE := hasEval_pair h₁ h₂
  have hcX : MvPowerSeries.HasSubst fun t : Unit ⊕ Unit ↦ c • (X t :
      MvPowerSeries (Unit ⊕ Unit) O) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hform : MvPowerSeries.subst (fun t : Unit ⊕ Unit ↦ c • X t) (Φ.F ())
      = C c * Φ.scaledFC c () := by
    rw [← rescale_const_eq_subst]
    ext d
    rw [coeff_rescale, MvPowerSeries.coeff_C_mul, coeff_scaledFC, Finsupp.prod,
      Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
    · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
      rw [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff, mul_zero, mul_zero,
        mul_zero]
    · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
  have h1 := congrArg (eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)) hform
  rw [eval_subst hE hcX, eval_mul hE, eval_C,
    show (fun t : Unit ⊕ Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
      (c • (X t : MvPowerSeries (Unit ⊕ Unit) O)))
      = Sum.elim (fun _ : Unit ↦ c * s₁) fun _ : Unit ↦ c * s₂ from funext fun t ↦ by
        rcases t with u | u <;>
          rw [smul_eq_C_mul, eval_mul hE, eval_C, eval_X] <;> simp] at h1
  exact h1

end EvalLayer

section AdicMulSeries

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FormalGroupLaw

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
  (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)

private lemma constantCoeff_diffInv :
    constantCoeff (Φ.diffMatrix⁻¹ () ()) = 1 := by
  have h := congrArg (fun A ↦ A () ()) Φ.diffMatrixInv_map_constantCoeff
  simpa using h

variable [CharZero K]

private lemma subst_mulSeries_diffInv_mul_pderiv_int (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ())
        * pderiv () (Φ.mulSeries m)
      = m • Φ.diffMatrix⁻¹ () () := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  apply map_injective_of_injective coe_injective
  rw [map_mul, map_subst (Φ.hasSubst_mulSeries m), map_pderiv, map_nsmul,
    show (fun i : Unit ↦ MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)) (Φ.mulSeries m))
      = fun _ : Unit ↦ (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).mulSeries m from
      funext fun _ ↦ Φ.map_mulSeries _ m,
    Φ.map_mulSeries _ m,
    show MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
        (Φ.diffMatrix⁻¹ () ())
      = (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).diffMatrix⁻¹ () () from by
      rw [Φ.diffMatrixInv_map]
      rfl]
  exact (Φ.map _).subst_mulSeries_diffInv_mul_pderiv m

private lemma coeff_pderiv_mulSeries_mem (m : ℕ) (e : Unit →₀ ℕ) :
    coeff e (pderiv () (Φ.mulSeries m)) ∈ Ideal.span {(m : v.adicCompletionIntegers K)} := by
  have hU : IsUnit (MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m)
      (Φ.diffMatrix⁻¹ () ())) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
        (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ]
    exact isUnit_one
  obtain ⟨Uinv, hUinv⟩ := hU.exists_left_inv
  have hψ : pderiv () (Φ.mulSeries m) = Uinv * (m • Φ.diffMatrix⁻¹ () ()) := by
    rw [← subst_mulSeries_diffInv_mul_pderiv_int Φ m, ← mul_assoc, hUinv, one_mul]
  rw [hψ, MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self _))

theorem coeff_single_mulSeries (m : ℕ) :
    coeff (Finsupp.single () 1) (Φ.mulSeries m) = m := by
  have h := congrArg constantCoeff (subst_mulSeries_diffInv_mul_pderiv_int Φ m)
  rw [map_mul, constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
      (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ, one_mul, map_nsmul,
    constantCoeff_diffInv, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at h
  simpa using h

theorem coeff_mulSeries_mem_span {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    {d : Unit →₀ ℕ} (hd : ¬ p ∣ d ()) :
    coeff d (Φ.mulSeries p) ∈ Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hne : d () ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hstep := coeff_pderiv_mulSeries_mem Φ p (d - Finsupp.single () 1)
  rw [coeff_pderiv] at hstep
  have hd1 : (d - Finsupp.single () 1) + Finsupp.single () 1 = d :=
    Finsupp.ext fun i ↦ by
      cases i
      simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)]
  have hd2 : ((d - Finsupp.single () 1 : Unit →₀ ℕ) () : v.adicCompletionIntegers K) + 1
      = (d () : v.adicCompletionIntegers K) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one, sub_add_cancel]
  rw [hd1, hd2] at hstep
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem hd).exists_left_inv
  rw [show coeff d (Φ.mulSeries p)
      = coeff d (Φ.mulSeries p) * (d () : v.adicCompletionIntegers K) * u by
    rw [mul_assoc, mul_comm _ u, hu, mul_one]]
  exact Ideal.mul_mem_right _ _ hstep

end AdicMulSeries

end ChabautyColeman

end
end
