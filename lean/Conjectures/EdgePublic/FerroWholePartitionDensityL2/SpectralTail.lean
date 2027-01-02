import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralDyadicCount
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralEwCr
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.ClassBasis

/-
Spectral tail bound `(Ci6)` / `(Fn5)` at `b = 0` for class functions:
decomposes `L_l = symmAvg (L_heat l (β l))` into real characters `g_k`,
uses `irrep_torus_lowEnergy_matEntry_mem_VPerm` + central projection orthogonality
to kill all low-energy irreps inside `(I - projK l K) L_l`, and bounds the high-energy
tail in `L²(Q_q)` via `ew4_bound`, `irrep_torus_lowEnergy_end_bound`, and `torusD_bound`.
Adapted from FerroCoolingBridgeWindow (Apache-2.0, origin/main:2b6382d606).
-/

noncomputable section
open Finset BigOperators Filter Topology Matrix
open scoped Classical ComplexOrder

namespace FerroWPD

open FerroBridge

/-! ### Part 1: Every finite permutation is conjugate to its inverse ⇒ real characters -/

lemma isConj_inv_perm {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    ∃ γ : Equiv.Perm X, γ * σ * γ⁻¹ = σ⁻¹ := by
  by_cases hne : Nonempty X
  swap
  · exact ⟨1, Equiv.ext fun x => (hne ⟨x⟩).elim⟩
  obtain ⟨x0⟩ := hne
  let rep (O : Finset X) : X := if h : O.Nonempty then Classical.choose h else x0
  have hrep_mem : ∀ x : X, rep (permOrb σ x) ∈ permOrb σ x := fun x => by
    have hne : (permOrb σ x).Nonempty := ⟨x, mem_permOrb_self σ x⟩
    simp only [rep, dif_pos hne]; exact Classical.choose_spec hne
  let idx (x : X) : ℕ :=
    let r := rep (permOrb σ x)
    let p := Function.minimalPeriod σ r
    Classical.choose (show ∃ k : ℕ, k < p ∧ (σ ^ k) r = x by
      obtain ⟨m, hm⟩ := permOrb_back σ (hrep_mem x)
      exact ⟨m % p, Nat.mod_lt m (perm_minPer_pos σ r), by rw [perm_pow_mod_minPer, hm]⟩)
  have hidx_spec : ∀ x : X,
      idx x < Function.minimalPeriod σ (rep (permOrb σ x)) ∧
      (σ ^ idx x) (rep (permOrb σ x)) = x := fun x =>
    Classical.choose_spec (show ∃ k : ℕ, k < Function.minimalPeriod σ (rep (permOrb σ x)) ∧
      (σ ^ k) (rep (permOrb σ x)) = x by
      obtain ⟨m, hm⟩ := permOrb_back σ (hrep_mem x)
      exact ⟨m % Function.minimalPeriod σ (rep (permOrb σ x)),
        Nat.mod_lt m (perm_minPer_pos σ _), by rw [perm_pow_mod_minPer, hm]⟩)
  let f (x : X) : X :=
    let r := rep (permOrb σ x)
    let p := Function.minimalPeriod σ r
    (σ ^ (p - idx x)) r
  have hforb : ∀ x : X, permOrb σ (f x) = permOrb σ x := fun x => by
    have hr := hrep_mem x
    have hf : f x ∈ permOrb σ (rep (permOrb σ x)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl⟩
    exact (permOrb_eq_of_mem σ hf).trans (permOrb_eq_of_mem σ hr)
  have hf_inj : Function.Injective f := fun x y hxy => by
    have ho : permOrb σ x = permOrb σ y := (hforb x).symm.trans ((congrArg (permOrb σ) hxy).trans (hforb y))
    set r := rep (permOrb σ x)
    set p := Function.minimalPeriod σ r
    have hry : rep (permOrb σ y) = r := by rw [← ho]
    have hx := hidx_spec x; have hy := hidx_spec y
    have hx1 : idx x < p := hx.1
    have hy1 : idx y < p := by dsimp [p]; rw [← hry]; exact hy.1
    have hp_pos : 0 < p := perm_minPer_pos σ r
    have hfe : (σ ^ (p - idx x)) r = (σ ^ (p - idx y)) r := by simpa [f, r, p, hry] using hxy
    have hstep : p - idx x = p - idx y ∨ (p - idx x = p ∧ p - idx y = p) := by
      by_cases hx0 : idx x = 0 <;> by_cases hy0 : idx y = 0
      · right; omega
      · left; exfalso
        have h1 : (σ ^ 0) r = (σ ^ (p - idx y)) r := by
          rw [pow_zero, Equiv.Perm.one_apply]
          have hmp : (σ ^ p) r = r := perm_pow_minPer_apply σ r
          exact hmp.symm.trans (by simpa [hx0] using hfe)
        have := perm_pow_injective_lt_minPer σ r hp_pos (by omega) h1; omega
      · left; exfalso
        have h1 : (σ ^ (p - idx x)) r = (σ ^ 0) r := by
          rw [pow_zero, Equiv.Perm.one_apply]
          have hmp : (σ ^ p) r = r := perm_pow_minPer_apply σ r
          exact (by simpa [hy0] using hfe : (σ ^ (p - idx x)) r = (σ ^ p) r).trans hmp
        have := perm_pow_injective_lt_minPer σ r (by omega) hp_pos h1; omega
      · left; exact perm_pow_injective_lt_minPer σ r (by omega) (by omega) hfe
    have hidx_eq : idx x = idx y := by omega
    rw [← hx.2, ← hy.2, hry, hidx_eq]
  let γ : Equiv.Perm X := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨γ, Equiv.ext fun y => ?_⟩
  -- Equivalently `σ (γ (σ x)) = γ x` for all `x`!
  have hcomm : ∀ x : X, σ (f (σ x)) = f x := fun x => by
    have horb : permOrb σ (σ x) = permOrb σ x :=
      permOrb_eq_of_mem σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩)
    set r := rep (permOrb σ x)
    set p := Function.minimalPeriod σ r
    have h1 := hidx_spec x
    have h2 := hidx_spec (σ x)
    have h2' : idx (σ x) < p ∧ (σ ^ idx (σ x)) r = σ x := by simpa [horb, r, p] using h2
    have hmod : idx (σ x) = (idx x + 1) % p := by
      apply perm_pow_injective_lt_minPer σ r h2'.1 (Nat.mod_lt _ (perm_minPer_pos σ r))
      rw [h2'.2, perm_pow_mod_minPer, perm_pow_succ_apply, h1.2]
    have hf_def : ∀ z : X, f z = (σ ^ (Function.minimalPeriod σ (rep (permOrb σ z)) - idx z)) (rep (permOrb σ z)) := fun _ => rfl
    rw [hf_def (σ x), hf_def x, horb, ← perm_pow_succ_apply]
    change (σ ^ (p - idx (σ x) + 1)) r = (σ ^ (p - idx x)) r
    have hx_lt : idx x < p := h1.1
    by_cases hlast : idx x + 1 < p
    · have : idx (σ x) = idx x + 1 := by rw [hmod, Nat.mod_eq_of_lt hlast]
      congr 2; omega
    · have he : idx x + 1 = p := by omega
      have h0 : idx (σ x) = 0 := by rw [hmod, he, Nat.mod_self]
      rw [h0, Nat.sub_zero, perm_pow_succ_apply, perm_pow_minPer_apply]
      rw [show p - idx x = 1 by omega, pow_one]
  set x := γ⁻¹ y
  have hy : γ x = y := γ.apply_symm_apply y
  have h1 : σ (f (σ x)) = f x := hcomm x
  change γ (σ x) = σ⁻¹ y
  rw [← hy]; apply σ.injective
  have h2 : σ (σ⁻¹ (γ x)) = γ x := by
    change σ (σ.symm (γ x)) = γ x; exact σ.apply_symm_apply _
  rw [h2]; exact h1

lemma matEntry_one_im_zero {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : URep (Equiv.Perm X)) (σ : Equiv.Perm X) :
    (URep.matEntry ρ 1 σ).im = 0 := by
  obtain ⟨γ, hγ⟩ := isConj_inv_perm σ
  have hconj : URep.matEntry ρ 1 σ = URep.matEntry ρ 1 σ⁻¹ := by
    rw [← hγ, URep.matEntry_conj, Matrix.mul_one, ← ρ.mat_inv γ, ← ρ.map_mul, inv_mul_cancel, ρ.map_one]
  have hstar : star (URep.matEntry ρ 1 σ) = URep.matEntry ρ 1 σ⁻¹ := by
    unfold URep.matEntry
    rw [Matrix.one_mul, Matrix.one_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, ← Matrix.trace_conjTranspose, ρ.mat_inv, mul_comm]
  have he : star (URep.matEntry ρ 1 σ) = URep.matEntry ρ 1 σ := hstar.trans hconj.symm
  have him := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

lemma matEntry_one_isClassFun {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : URep (Equiv.Perm X)) : isClassFun (fun σ => (URep.matEntry ρ 1 σ).re) := by
  intro τ σ
  have h := URep.matEntry_conj ρ 1 τ σ
  rw [Matrix.mul_one, show (ρ.mat τ)ᴴ * ρ.mat τ = 1 by rw [← ρ.mat_inv, ← ρ.map_mul, inv_mul_cancel, ρ.map_one]] at h
  exact congrArg Complex.re h

/-! ### Part 2: Central projection orthogonality for `VPerm l K` -/

lemma matEntry_one_ortho_VPerm {l K : ℕ}
    (k : Fin (URep.irrCount (Equiv.Perm (Torus l))))
    (hnot : (fun σ : Equiv.Perm (Torus l) => (URep.matEntry (URep.irrRep (Equiv.Perm (Torus l)) k) 1 σ).re) ∉ VPerm l K)
    {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ VPerm l K) :
    ewensE 1 (fun σ => (URep.matEntry (URep.irrRep (Equiv.Perm (Torus l)) k) 1 σ).re * f σ) = 0 := by
  let G := Equiv.Perm (Torus l)
  let ρk := URep.irrRep G k
  let gk : G → ℝ := fun σ => (URep.matEntry ρk 1 σ).re
  have hgk_eq : ∀ σ : G, (gk σ : ℂ) = URep.matEntry ρk 1 σ := fun σ =>
    Complex.ext rfl (matEntry_one_im_zero ρk σ).symm
  have hwt1 : ∀ σ : G, ewensWt 1 σ = 1 := fun σ => by rw [ewensWt_eq_pow le_rfl]; simp
  let h : G → ℝ := symmAvg f
  have hh_mem : h ∈ VPerm l K := symmAvg_mem_VPerm hf
  have hh_cf : isClassFun h := symmAvg_isClassFun f
  have hE_eq : ewensE 1 (fun σ => gk σ * f σ) = ewensE 1 (fun σ => gk σ * h σ) := by
    unfold ewensE
    have hden1 : ∑ σ : G, ewensWt 1 σ = (Fintype.card G : ℝ) := by
      simp_rw [hwt1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hnum_l : ∑ σ : G, ewensWt 1 σ * (gk σ * f σ) = ∑ σ : G, gk σ * f σ :=
      Finset.sum_congr rfl fun σ _ => by rw [hwt1 σ, one_mul]
    have hnum_r : ∑ σ : G, ewensWt 1 σ * (gk σ * h σ) = ∑ σ : G, gk σ * h σ :=
      Finset.sum_congr rfl fun σ _ => by rw [hwt1 σ, one_mul]
    rw [hden1, hnum_l, hnum_r]
    unfold h symmAvg
    congr 1
    have hGne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hinv : ∀ τ : G, ∑ σ : G, gk σ * f (τ * σ * τ⁻¹) = ∑ σ : G, gk σ * f σ := fun τ =>
      Fintype.sum_equiv
        { toFun := fun σ => τ * σ * τ⁻¹
          invFun := fun ρ => τ⁻¹ * ρ * τ
          left_inv := fun σ => by group
          right_inv := fun ρ => by group }
        (fun σ => gk σ * f (τ * σ * τ⁻¹)) (fun ρ => gk ρ * f ρ) fun σ => by
          dsimp only [Equiv.coe_fn_mk]
          have hcf : gk (τ * σ * τ⁻¹) = gk σ := matEntry_one_isClassFun ρk τ σ
          rw [hcf]
    have hsum_c : (Fintype.card G : ℝ) * ∑ σ : G, gk σ * f σ =
        ∑ τ : G, ∑ σ : G, gk σ * f (τ * σ * τ⁻¹) := by
      simp_rw [hinv]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ σ : G, gk σ * f σ
        = ((Fintype.card G : ℝ) * ∑ σ : G, gk σ * f σ) / (Fintype.card G : ℝ) :=
          (mul_div_cancel_left₀ _ hGne).symm
      _ = (∑ τ : G, ∑ σ : G, gk σ * f (τ * σ * τ⁻¹)) / (Fintype.card G : ℝ) := by rw [hsum_c]
      _ = (∑ σ : G, gk σ * ∑ τ : G, f (τ * σ * τ⁻¹)) / (Fintype.card G : ℝ) := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ σ : G, gk σ * ((∑ τ : G, f (τ * σ * τ⁻¹)) / (Fintype.card G : ℝ)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun σ _ => mul_div_assoc _ _ _
      _ = ∑ σ : G, gk σ * ((∑ τ : G, f (τ * σ * τ⁻¹)) / ((Fintype.card (Torus l)).factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [show (Fintype.card G : ℝ) = ((Fintype.card (Torus l)).factorial : ℝ) by
            exact_mod_cast Fintype.card_perm]
  rw [hE_eq]
  by_contra hne
  -- Define central projection `P_k h (σ) := (1 / |G|) * ∑ τ, gk τ * h (τ⁻¹ * σ)` ∈ `VPerm l K`!
  let Pk (σ : G) : ℝ := (1 / (Fintype.card G : ℝ)) * ∑ τ : G, gk τ * h (τ⁻¹ * σ)
  have hPk_mem : Pk ∈ VPerm l K := by
    have heq : Pk = (1 / (Fintype.card G : ℝ)) • ∑ τ : G, gk τ • (fun σ => h (τ⁻¹ * σ)) := by
      funext σ; simp [Pk, Finset.sum_apply, Pi.smul_apply]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ =>
      Submodule.smul_mem _ _ (VPerm_left_mul_mem τ⁻¹ hh_mem))
  -- Compute `Pk σ = (ewensE 1 (gk * h) / (ρk.dim * √ρk.dim)) * gk σ` via Peter-Weyl + Schur!
  have hPk_eq : ∀ σ : G, Pk σ = (ewensE 1 (fun π => gk π * h π) / ((ρk.dim : ℝ) * Real.sqrt (ρk.dim : ℝ))) * gk σ := by
    intro σ
    have hcoeff : ∀ j : Fin (URep.irrCount G),
        ∃ c : ℂ, URep.fourierCoeff (URep.irrRep G j) (fun π => (h π : ℂ)) = c • (1 : Matrix _ _ ℂ) := by
      intro j
      let ρj := URep.irrRep G j
      have havg : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
          ∑ γ : G, (ρj.mat γ)ᴴ * URep.fourierCoeff ρj (fun π => (h π : ℂ)) * ρj.mat γ =
          URep.fourierCoeff ρj (fun π => (h π : ℂ)) := by
        unfold URep.fourierCoeff
        simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        have hstep : ∀ γ : G, ∑ π : G, (h π : ℂ) • ((ρj.mat γ)ᴴ * ρj.mat π * ρj.mat γ) =
            ∑ π : G, (h π : ℂ) • ρj.mat π := fun γ => by
          let e : G ≃ G :=
            { toFun := fun π => γ⁻¹ * π * γ
              invFun := fun π => γ * π * γ⁻¹
              left_inv := fun π => by group
              right_inv := fun π => by group }
          refine Fintype.sum_equiv e _ _ fun π => ?_
          have hcf : h (γ⁻¹ * π * γ) = h π := by simpa using hh_cf γ⁻¹ π
          have hmat : ρj.mat (γ⁻¹ * π * γ) = (ρj.mat γ)ᴴ * ρj.mat π * ρj.mat γ := by
            rw [ρj.map_mul, ρj.map_mul, ρj.mat_inv]
          simp only [e, Equiv.coe_fn_mk, hcf, hmat]
        simp_rw [hstep]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
        have hGne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        push_cast; field_simp [hGne]
      rw [← havg]
      exact ⟨_, URep.schur_group_avg (URep.irrRep_isIrred G j) _⟩
    have hmat_inv_entry : ∀ (j : Fin (URep.irrCount G)) (τ : G),
        URep.matEntry (URep.irrRep G j) 1 (τ⁻¹ * σ) =
          star (URep.matEntry (URep.irrRep G j) ((URep.irrRep G j).mat σ) τ) := fun j τ => by
      let ρj := URep.irrRep G j
      unfold URep.matEntry
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.one_mul, ρj.map_mul, ρj.mat_inv, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      exact congrArg _ (Matrix.trace_mul_comm _ _)
    have hC : (Pk σ : ℂ) =
        ((ewensE 1 (fun π => gk π * h π) / ((ρk.dim : ℝ) * Real.sqrt (ρk.dim : ℝ))) * gk σ : ℝ) := by
      have hL : (Pk σ : ℂ) = ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ τ : G, (gk τ : ℂ) * (h (τ⁻¹ * σ) : ℂ) := by
        simp [Pk]
      rw [hL]
      have hrew_g : ∑ τ : G, (gk τ : ℂ) * (h (τ⁻¹ * σ) : ℂ) = ∑ τ : G, URep.matEntry ρk 1 τ * (h (τ⁻¹ * σ) : ℂ) :=
        Finset.sum_congr rfl fun τ _ => by rw [hgk_eq]
      have hpw_sum : ∑ τ : G, URep.matEntry ρk 1 τ * (h (τ⁻¹ * σ) : ℂ) =
          ∑ τ : G, ∑ j : Fin (URep.irrCount G),
            URep.matEntry ρk 1 τ * URep.matEntry (URep.irrRep G j) (URep.fourierCoeff (URep.irrRep G j) (fun π => (h π : ℂ))) (τ⁻¹ * σ) :=
        Finset.sum_congr rfl fun τ _ => by
          rw [URep.peter_weyl_decomp (fun π => (h π : ℂ)) (τ⁻¹ * σ), Finset.mul_sum]
      rw [hrew_g, hpw_sum, Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · obtain ⟨c, hc⟩ := hcoeff k
        rw [hc]
        have hcomp : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            ∑ τ : G, URep.matEntry ρk 1 τ * URep.matEntry ρk (c • 1) (τ⁻¹ * σ) =
            (c / (Real.sqrt (ρk.dim : ℝ) : ℂ)) * URep.matEntry ρk 1 σ := by
          have hrew : ∀ τ : G, URep.matEntry ρk 1 τ * URep.matEntry ρk (c • 1) (τ⁻¹ * σ) =
              c * (star (URep.matEntry ρk (ρk.mat σ) τ) * URep.matEntry ρk 1 τ) := fun τ => by
            rw [URep.matEntry_smul, hmat_inv_entry k τ]; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [mul_left_comm, URep.schur_orth_same (URep.irrRep_isIrred G k) (ρk.mat σ) 1, Matrix.mul_one]
          unfold URep.matEntry; rw [Matrix.one_mul]
          have hsd : ((Real.sqrt (ρk.dim : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast ρk.dim_pos)).ne'
          field_simp [hsd]
        rw [hcomp]
        have hc_val : c = ((ewensE 1 (fun π => gk π * h π) : ℝ) : ℂ) / (ρk.dim : ℂ) := by
          have hin := URep.fourierCoeff_eq_inner ρk (fun π => (h π : ℂ)) 1
          rw [hc, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
            Fintype.card_fin, smul_eq_mul] at hin
          have hE : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ π : G, star (URep.matEntry ρk 1 π) * (h π : ℂ) =
              ((ewensE 1 (fun π => gk π * h π) : ℝ) : ℂ) := by
            unfold ewensE; simp_rw [hwt1, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ← hgk_eq, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
          rw [hE] at hin
          have hd_ne : (ρk.dim : ℂ) ≠ 0 := by exact_mod_cast ρk.dim_pos.ne'
          exact eq_div_of_mul_eq hd_ne hin.symm
        rw [hc_val, ← hgk_eq σ]; push_cast; ring
      · intro j _ hjk
        obtain ⟨c, hc⟩ := hcoeff j
        rw [hc]
        have hrew : ∀ τ : G, URep.matEntry ρk 1 τ * URep.matEntry (URep.irrRep G j) (c • 1) (τ⁻¹ * σ) =
            c * (star (URep.matEntry (URep.irrRep G j) ((URep.irrRep G j).mat σ) τ) * URep.matEntry ρk 1 τ) := fun τ => by
          rw [URep.matEntry_smul, hmat_inv_entry j τ]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hsum0 : ∑ τ : G, star (URep.matEntry (URep.irrRep G j) ((URep.irrRep G j).mat σ) τ) * URep.matEntry ρk 1 τ = 0 :=
          (mul_eq_zero.mp (URep.schur_orth_ne (URep.irrRep_isIrred G j) (URep.irrRep_isIrred G k)
            (fun he => URep.irrRep_distinct G hjk he) ((URep.irrRep G j).mat σ) 1)).resolve_left
            (by exact_mod_cast div_ne_zero one_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
        rw [hsum0, mul_zero]
      · intro h; simp at h
    exact Complex.ofReal_injective hC
  have hc_ne : ewensE 1 (fun π => gk π * h π) / ((ρk.dim : ℝ) * Real.sqrt (ρk.dim : ℝ)) ≠ 0 :=
    div_ne_zero hne (mul_pos (by exact_mod_cast ρk.dim_pos) (Real.sqrt_pos.mpr (by exact_mod_cast ρk.dim_pos))).ne'
  have hgk_in : gk ∈ VPerm l K := by
    have heq : gk = (ewensE 1 (fun π => gk π * h π) / ((ρk.dim : ℝ) * Real.sqrt (ρk.dim : ℝ)))⁻¹ • Pk := by
      funext σ; simp only [Pi.smul_apply, smul_eq_mul, hPk_eq σ, inv_mul_cancel_left₀ hc_ne]
    rw [heq]; exact Submodule.smul_mem _ _ hPk_mem
  exact hnot hgk_in

/-! ### Part 3: Ewens(`q`) expectation = average over partitions `P : Torus l → Fin q` -/

lemma sum_ewensWt_eq_sum_partSubgroup {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℕ} (hq : 1 ≤ q) (f : Equiv.Perm X → ℝ) :
    ∑ σ : Equiv.Perm X, ewensWt q σ * f σ =
      ∑ P : X → Fin q, ∑ h : partSubgroup P, f h.1 := by
  have hcnt : ∀ σ : Equiv.Perm X,
      ((Finset.univ.filter fun P : X → Fin q => σ ∈ partSubgroup P).card : ℝ) = ewensWt q σ := fun σ => by
    rw [ewensWt_eq_pow hq]
    let Orbs := Finset.univ.image (permOrb σ)
    have hcard_eq : (Finset.univ.filter fun P : X → Fin q => σ ∈ partSubgroup P).card =
        Fintype.card (↥Orbs → Fin q) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨P, hP⟩ ⟨O, hO⟩ => P (Classical.choose (Finset.mem_image.mp hO))
          invFun := fun g =>
            ⟨fun x => g ⟨permOrb σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
               have hmem : σ x ∈ permOrb σ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩
               exact congrArg g (Subtype.ext (permOrb_eq_of_mem σ hmem))⟩⟩
          left_inv := fun ⟨P, hP⟩ => Subtype.ext (funext fun x => by
            have hP' := (Finset.mem_filter.mp hP).2
            have hinv : ∀ m : ℕ, ∀ y : X, P ((σ ^ m) y) = P y := fun m => by
              induction m with | zero => intro _; simp | succ m ih => intro y; rw [perm_pow_succ_apply, hP', ih]
            have hxO : permOrb σ x ∈ Orbs := Finset.mem_image_of_mem (permOrb σ) (Finset.mem_univ x)
            let y := Classical.choose (Finset.mem_image.mp hxO)
            have hspec : permOrb σ y = permOrb σ x := (Classical.choose_spec (Finset.mem_image.mp hxO)).2
            have hmem : y ∈ permOrb σ x := hspec ▸ mem_permOrb_self σ y
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hmem).2
            change P y = P x; rw [← hm, hinv])
          right_inv := fun g => funext fun ⟨O, hO⟩ => by
            have hspec := (Classical.choose_spec (Finset.mem_image.mp hO)).2
            change g ⟨permOrb σ _, _⟩ = g ⟨O, hO⟩
            congr 1; exact Subtype.ext hspec }
    rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]; rfl
  simp_rw [← hcnt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, one_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun σ : Equiv.Perm X => σ ∈ partSubgroup P)
    (p := fun σ : Equiv.Perm X => σ ∈ partSubgroup P) (fun σ => by simp) f

lemma ewensE_char_sq_le_max_end {l q : ℕ} (hq : 1 ≤ q)
    (k : Fin (URep.irrCount (Equiv.Perm (Torus l)))) {s : ℝ} (hs : 0 ≤ s)
    (hpos : 0 < eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (Torus l)) k) (torusLapAlg_symm l))
      (s / (R l) ^ 2)) :
    ewensE q (fun σ : Equiv.Perm (Torus l) => ((URep.matEntry (URep.irrRep (Equiv.Perm (Torus l)) k) 1 σ).re) ^ 2) ≤
      ((URep.irrRep (Equiv.Perm (Torus l)) k).dim : ℝ) *
        Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
          (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let G := Equiv.Perm (Torus l)
  let ρ := URep.irrRep G k
  have hwt_sum_eq : ∑ σ : G, ewensWt q σ = ∑ P : Torus l → Fin q, (Fintype.card (partSubgroup P) : ℝ) := by
    have := sum_ewensWt_eq_sum_partSubgroup hq (fun _ : G => (1 : ℝ))
    simpa using this
  have hnum_eq : ∑ σ : G, ewensWt q σ * ((URep.matEntry ρ 1 σ).re) ^ 2 =
      ∑ P : Torus l → Fin q, ∑ h : partSubgroup P, ((URep.matEntry ρ 1 h.1).re) ^ 2 :=
    sum_ewensWt_eq_sum_partSubgroup hq _
  have hper_P : ∀ P : Torus l → Fin q,
      ∑ h : partSubgroup P, ((URep.matEntry ρ 1 h.1).re) ^ 2 ≤
      (Fintype.card (partSubgroup P) : ℝ) * ((ρ.dim : ℝ) *
        Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
          (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s))) := by
    intro P
    have hle1 : ∑ h : partSubgroup P, ((URep.matEntry ρ 1 h.1).re) ^ 2 ≤
        (1 / (Fintype.card G : ℝ)) * ∑ g : G, ∑ h : partSubgroup P, ‖URep.matEntry ρ 1 (g * h.1 * g⁻¹)‖ ^ 2 := by
      have hconst : ∀ g : G, ∑ h : partSubgroup P, ‖URep.matEntry ρ 1 (g * h.1 * g⁻¹)‖ ^ 2 =
          ∑ h : partSubgroup P, ‖URep.matEntry ρ 1 h.1‖ ^ 2 := fun g =>
        Finset.sum_congr rfl fun h _ => by
          have hcf : (URep.matEntry ρ 1 (g * h.1 * g⁻¹)).re = (URep.matEntry ρ 1 h.1).re :=
            matEntry_one_isClassFun ρ g h.1
          have h1 : (URep.matEntry ρ 1 (g * h.1 * g⁻¹)) = ((URep.matEntry ρ 1 (g * h.1 * g⁻¹)).re : ℂ) :=
            Complex.ext rfl (matEntry_one_im_zero ρ _)
          have h2 : (URep.matEntry ρ 1 h.1) = ((URep.matEntry ρ 1 h.1).re : ℂ) :=
            Complex.ext rfl (matEntry_one_im_zero ρ _)
          rw [h1, h2, hcf]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℝ) ≠ 0), one_mul]
      refine Finset.sum_le_sum fun h _ => ?_
      have h2 : URep.matEntry ρ 1 h.1 = ((URep.matEntry ρ 1 h.1).re : ℂ) :=
        Complex.ext rfl (matEntry_one_im_zero ρ _)
      rw [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    have hew := URep.ew4_bound (URep.irrRep_isIrred G k) (partSubgroup P) 1
    have hhs : hsNormSq (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = (ρ.dim : ℝ) :=
      Complex.ofReal_injective ((hsNormSq_eq_trace_conjTranspose_mul _).symm.trans (by simp))
    rw [hhs] at hew
    have hend := irrep_torus_lowEnergy_end_bound hq P (URep.irrRep_isIrred G k) hs hpos
    have hJpos : (0 : ℝ) < (Fintype.card (partSubgroup P) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    have hmul : (1 / (Fintype.card G : ℝ)) * ∑ g : G, ∑ h : partSubgroup P, ‖URep.matEntry ρ 1 (g * h.1 * g⁻¹)‖ ^ 2 ≤
        (Fintype.card (partSubgroup P) : ℝ) * ((Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) * (ρ.dim : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hew hJpos.le
      calc _ = (Fintype.card (partSubgroup P) : ℝ) *
              ((1 / ((Fintype.card G : ℝ) * (Fintype.card (partSubgroup P) : ℝ))) *
                ∑ g : G, ∑ h : partSubgroup P, ‖URep.matEntry ρ 1 (g * h.1 * g⁻¹)‖ ^ 2) := by
              field_simp [hJpos.ne', hGpos.ne']
        _ ≤ _ := this
    exact hle1.trans (hmul.trans (by
      have := mul_le_mul_of_nonneg_right hend (Nat.cast_nonneg ρ.dim)
      have := mul_le_mul_of_nonneg_left this hJpos.le
      linarith))
  unfold ewensE; rw [hnum_eq, hwt_sum_eq]
  have hden_pos : 0 < ∑ P : Torus l → Fin q, (Fintype.card (partSubgroup P) : ℝ) := by
    rw [← hwt_sum_eq, sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast ewensM_pos hq _)
  rw [div_le_iff₀ hden_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun P _ => by rw [mul_comm]; exact hper_P P

/-! ### Part 4: Spectral tail convergence `lim_K limsup_l ‖L_l - projK l K L_l‖_{L²(Q_q)} = 0` -/

private lemma summable_exp_sub_three_quarters_log {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    Summable (fun j : ℕ => Real.exp (-(t / 2) * (j : ℝ) + C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))))) := by
  -- Use `log x ≤ 8 * x^(1/8)` (from `log y ≤ y - 1` applied to `y = x^(1/8)`), then Young/cutoff `j ≥ J0`!
  have hlog : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := fun x hx => by
    have hpos : 0 < x := by linarith
    have h1 : Real.log (x ^ ((1 : ℝ) / 8)) ≤ x ^ ((1 : ℝ) / 8) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)
    rw [Real.log_rpow hpos] at h1; linarith
  have hgrowth : Tendsto (fun j : ℕ => C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) / (3 + (j : ℝ)))
      atTop (nhds 0) := by
    have hbd : ∀ j : ℕ, 0 ≤ C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) / (3 + (j : ℝ)) ∧
        C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) / (3 + (j : ℝ)) ≤
        8 * C * ((3 + (j : ℝ)) ^ (-(1 : ℝ) / 8)) := fun j => by
      have hx : 1 ≤ 3 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hpos : 0 < 3 + (j : ℝ) := by linarith
      refine ⟨div_nonneg (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg hx))) hpos.le, ?_⟩
      have h1 : (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) ≤ (3 + (j : ℝ)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 := hlog (3 + (j : ℝ)) hx
      have hpow : (3 + (j : ℝ)) ^ ((3 : ℝ) / 4) * (3 + (j : ℝ)) ^ ((1 : ℝ) / 8) / (3 + (j : ℝ)) =
          (3 + (j : ℝ)) ^ (-(1 : ℝ) / 8) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_sub_one hpos.ne']; congr 1; norm_num
      calc C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) / (3 + (j : ℝ))
          ≤ C * ((3 + (j : ℝ)) ^ ((3 : ℝ) / 4) * (8 * (3 + (j : ℝ)) ^ ((1 : ℝ) / 8))) / (3 + (j : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (Real.log_nonneg hx) (Real.rpow_nonneg hpos.le _)) hC) hpos.le
        _ = 8 * C * ((3 + (j : ℝ)) ^ ((3 : ℝ) / 4) * (3 + (j : ℝ)) ^ ((1 : ℝ) / 8) / (3 + (j : ℝ))) := by ring
        _ = 8 * C * (3 + (j : ℝ)) ^ (-(1 : ℝ) / 8) := by rw [hpow]
    have ht0 : Tendsto (fun j : ℕ => 8 * C * (3 + (j : ℝ)) ^ (-(1 : ℝ) / 8)) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        (Filter.tendsto_atTop_mono (fun j => by linarith) tendsto_natCast_atTop_atTop :
          Tendsto (fun j : ℕ => 3 + (j : ℝ)) atTop atTop)
      simpa [neg_div] using tendsto_const_nhds.mul this
    exact squeeze_zero (fun j => (hbd j).1) (fun j => (hbd j).2) ht0
  have hev : ∀ᶠ j : ℕ in atTop,
      C * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) / (3 + (j : ℝ)) ≤ t / 8 :=
    (hgrowth.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < t / 8))).mono fun _ h => h.le
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff J0]
  have hgeom : Summable (fun j : ℕ => Real.exp (3 * t / 8) * (Real.exp (-(t / 4))) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) hgeom
  have hb := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 + ((j + J0 : ℕ) : ℝ))).mp (hJ0 (j + J0) (Nat.le_add_left J0 j))
  rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  have : ((j + J0 : ℕ) : ℝ) ≥ (j : ℝ) := by exact_mod_cast Nat.le_add_right j J0
  nlinarith

private lemma actLin_sub_norm_sq_le_four_wpd {G : Type*} [Group G] (ρ : URep G)
    (g : G) (v : EuclideanSpace ℂ (Fin ρ.dim)) (hv : ‖v‖ = 1) :
    ‖ρ.actLin g v - v‖ ^ 2 ≤ 4 := by
  have hact : ‖ρ.actLin g v‖ = 1 := by
    have h1 : ‖ρ.actLin g v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h2 : RCLike.re (inner ℂ (ρ.actLin g v) (ρ.actLin g v)) = RCLike.re (inner ℂ v v) :=
        congrArg RCLike.re (ρ.actLin_inner g v v)
      rwa [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at h2
    rw [hv] at h1
    nlinarith [norm_nonneg (ρ.actLin g v)]
  have htri : ‖ρ.actLin g v - v‖ ≤ 2 := by
    calc ‖ρ.actLin g v - v‖ ≤ ‖ρ.actLin g v‖ + ‖v‖ := norm_sub_le _ _
      _ = 2 := by rw [hact, hv]; norm_num
  nlinarith [norm_nonneg (ρ.actLin g v - v)]

private lemma torusLapAlg_eigenvalue_bounds_wpd (l : ℕ) (ρ : URep (Equiv.Perm (Torus l)))
    (i : Fin ρ.dim) :
    0 ≤ (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)).eigenvalues i ∧
    (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)).eigenvalues i ≤ 3 * (vol l : ℝ) := by
  let hH := URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)
  let v : EuclideanSpace ℂ (Fin ρ.dim) := hH.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hq : (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (torusLapAlg l) *ᵥ v.ofLp)).re = hH.eigenvalues i := by
    rw [herm_quad_eq_sum_eigenvalues hH v, Finset.sum_eq_single i]
    · have h1 : inner ℂ (hH.eigenvectorBasis i) v = 1 := by
        simpa [v] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i i
      simp [h1]
    · intro j _ hj
      have h0 : inner ℂ (hH.eigenvectorBasis j) v = 0 := by
        simpa [v, hj] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad := evalAlg_graphLapAlg_quad ρ (fun e : E l => (e.1, tip e)) v
  have hM_eq : URep.evalAlg ρ (torusLapAlg l) =
      URep.evalAlg ρ (graphLapAlg (fun e : E l => (e.1, tip e))) := by
    unfold URep.evalAlg torusLapAlg
    exact Finset.sum_congr (by congr 1) fun g _ => by congr 2
  have hq2 : hH.eigenvalues i =
      (1 / 4 : ℝ) * ∑ e : E l, ‖ρ.actLin (Equiv.swap e.1 (tip e)) v - v‖ ^ 2 :=
    hq.symm.trans ((congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hM_eq).trans hquad)
  rw [hq2]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
  calc (1 / 4 : ℝ) * ∑ e : E l, ‖ρ.actLin (Equiv.swap e.1 (tip e)) v - v‖ ^ 2
      ≤ (1 / 4 : ℝ) * ∑ _e : E l, (4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => actLin_sub_norm_sq_le_four_wpd ρ (Equiv.swap e.1 (tip e)) v hv1)
          (by norm_num)
    _ = 3 * (vol l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_E l, nsmul_eq_mul]; unfold vol V; push_cast; ring

private lemma sum_p0_smul_mat_eq_hermFunc_wpd (l : ℕ) (v : ℝ) (ρ : URep (Equiv.Perm (Torus l))) :
    (∑ σ : Equiv.Perm (Torus l), (p0 l v σ : ℂ) • ρ.mat σ) =
      hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) := by
  let A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := ∑ e : E l, ρ.mat (step e)
  have hnet_pow : ∀ n : ℕ, (∑ e : Fin n → E l, ρ.mat (net e)) = A ^ n := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, net, List.finRange_zero, List.foldl_nil, Fintype.sum_unique, ρ.map_one]
    | succ n ih =>
      let eqv : (E l × (Fin n → E l)) ≃ (Fin (n + 1) → E l) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => E l)
      rw [← Fintype.sum_equiv eqv (fun p : E l × (Fin n → E l) => ρ.mat (net p.2) * ρ.mat (step p.1)) _ (fun p => ?_)]
      · rw [Fintype.sum_prod_type, pow_succ]
        simp_rw [← Finset.sum_mul, ih]
        rw [← Finset.mul_sum]
      · have hnet : net (eqv p) = net p.2 * step p.1 := by
          change (List.finRange (n + 1)).foldl (fun a i => a.trans (step (eqv p i))) 1 =
            ((List.finRange n).foldl (fun a i => a.trans (step (p.2 i))) 1) * step p.1
          rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
          have h1 : (1 : Equiv.Perm (X l)).trans (step (eqv p 0)) = step p.1 :=
            Equiv.ext fun _ => rfl
          have hfn_eq : (fun (b : Equiv.Perm (X l)) (i : Fin n) => b.trans (step (eqv p i.succ))) =
              (fun b i => b.trans (step (p.2 i))) := rfl
          have hfold : ∀ (a : Equiv.Perm (X l)) (L : List (Fin n)),
              L.foldl (fun b i => b.trans (step (p.2 i))) a =
                (L.foldl (fun b i => b.trans (step (p.2 i))) 1) * a := by
            intro a L; induction L generalizing a with
            | nil => ext x; simp
            | cons hd tl ihL =>
              simp only [List.foldl_cons]
              have ha1 : a.trans (step (p.2 hd)) = step (p.2 hd) * a := rfl
              have h1s : (1 : Equiv.Perm (X l)).trans (step (p.2 hd)) = step (p.2 hd) :=
                Equiv.ext fun _ => rfl
              rw [ha1, h1s, ihL (step (p.2 hd) * a), ihL (step (p.2 hd)), mul_assoc]
          rw [hfn_eq, hfold, h1]
        rw [hnet, ρ.map_mul]
  have hH_eq : (-v : ℂ) • URep.evalAlg ρ (torusLapAlg l) =
      ((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) +
        (((v / 2 : ℝ) : ℂ)) • A := by
    rw [torusLapAlg, evalAlg_graphLapAlg]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_E l, nsmul_eq_mul, A, step, ← Finset.mul_sum]
    push_cast
    ring
  rw [hermFunc_exp, hH_eq]
  have hcomm : Commute (((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ))
      (((v / 2 : ℝ) : ℂ) • A) :=
    (Commute.one_left A).smul_left _ |>.smul_right _
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have hexp1 : NormedSpace.exp (((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) =
      ((Real.exp (-3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1; funext i
    simp [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    congr 1; push_cast; ring
  rw [hexp1, smul_mul_assoc, Matrix.one_mul]
  have hsummC_all : ∀ (i j : Fin ρ.dim), Summable fun n : ℕ =>
      (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j := by
    intro i j
    have hbd : Summable fun n : ℕ => (|v| / 2 * (3 * (V l : ℝ))) ^ n / (n.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded hbd fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
      mul_pow, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hunit : ∀ σ : Equiv.Perm (X l), ‖ρ.mat σ i j‖ ≤ 1 := fun σ => by
      have h1 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M j j) (ρ.unitary σ)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre1 : ∑ r : Fin ρ.dim, ‖ρ.mat σ r j‖ ^ 2 = 1 := by
        have h2 : ∑ r : Fin ρ.dim, star (ρ.mat σ r j) * ρ.mat σ r j = (1 : ℂ) := h1
        have h3 : (((∑ r : Fin ρ.dim, ‖ρ.mat σ r j‖ ^ 2 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, Complex.ofReal_one, ← h2]
          refine Finset.sum_congr rfl fun r _ => by
            rw [← complex_mul_star_eq_norm_sq, mul_comm]
        exact Complex.ofReal_injective h3
      have hle : ‖ρ.mat σ i j‖ ^ 2 ≤ 1 := by
        rw [← hre1]
        exact Finset.single_le_sum (f := fun r => ‖ρ.mat σ r j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (ρ.mat σ i j)]
    calc ‖∑ e : Fin n → E l, ρ.mat (net e) i j‖
        ≤ ∑ e : Fin n → E l, ‖ρ.mat (net e) i j‖ := norm_sum_le _ _
      _ ≤ ∑ _e : Fin n → E l, (1 : ℝ) := Finset.sum_le_sum fun e _ => hunit _
      _ = (3 * (V l : ℝ)) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_E l, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hexpA : (NormedSpace.exp (((v / 2 : ℝ) : ℂ) • A)) i j =
      ∑' n : ℕ, (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (A ^ n) i j := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hsummM : Summable fun n : ℕ =>
        ((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n) := by
      change Summable fun n : ℕ =>
        (fun (r c : Fin ρ.dim) => (((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) r c)
      rw [Pi.summable]; intro r
      rw [Pi.summable]; intro c
      refine (hsummC_all r c).congr fun n => ?_
      simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast]
      rw [← hnet_pow n, Matrix.sum_apply]
      ring
    let proj : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ρ.dim => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ρ.dim => Fin ρ.dim → ℂ) i)
    have hts := (hsummM.hasSum.map proj proj.continuous).tsum_eq
    change proj (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) = _
    rw [← hts]
    refine tsum_congr fun n => ?_
    change (((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) i j = _
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
  rw [hexpA]
  have hL : ∑ σ : Equiv.Perm (X l), ((p0 l v σ : ℂ) • ρ.mat σ) i j =
      ((Real.exp (-3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) *
        ∑' n : ℕ, (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
          (∑ e : Fin n → E l, ρ.mat (net e) i j) := by
    have hre : (∑ σ : Equiv.Perm (X l), p0 l v σ * (ρ.mat σ i j).re) =
        Real.exp (-3 * (V l : ℝ) * v / 2) *
          ∑' n : ℕ, (v / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E l, (ρ.mat (net e) i j).re := by
      rw [← bg_eq_sum_p0 l v (fun σ => (ρ.mat σ i j).re)]; rfl
    have him : (∑ σ : Equiv.Perm (X l), p0 l v σ * (ρ.mat σ i j).im) =
        Real.exp (-3 * (V l : ℝ) * v / 2) *
          ∑' n : ℕ, (v / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E l, (ρ.mat (net e) i j).im := by
      rw [← bg_eq_sum_p0 l v (fun σ => (ρ.mat σ i j).im)]; rfl
    have hsummC := hsummC_all i j
    apply Complex.ext
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]; congr 1
      change _ = Complex.reCLM _
      rw [← (hsummC.hasSum.map Complex.reCLM Complex.reCLM.continuous).tsum_eq]
      refine tsum_congr fun n => ?_
      change _ = ((((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him]; congr 1
      change _ = Complex.imCLM _
      rw [← (hsummC.hasSum.map Complex.imCLM Complex.imCLM.continuous).tsum_eq]
      refine tsum_congr fun n => ?_
      change _ = ((((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum]
  rw [hL]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← hnet_pow n, Matrix.sum_apply]

/-- Uniform `L²(Q_q)` spectral tail bound for `L_l - projK l K L_l`! -/
theorem spectral_tail_L2 {q : ℕ} (hq : 1 ≤ q) {β : ℕ → ℝ} {t : ℝ}
    (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) :
    let raw := fun (l : ℕ) (σ : Equiv.Perm (Torus l)) =>
      ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * β l / 2) *
        ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, if net e = σ then (1 : ℝ) else 0
    ∀ ε > 0, ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ᶠ l : ℕ in atTop,
      ewensE q (fun σ : Equiv.Perm (Torus l) => (symmAvg (raw l) σ - projK l K (symmAvg (raw l)) σ) ^ 2) ≤ ε := by
  intro raw ε hε
  let Cq : ℝ := (20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) / 2
  let Ctot : ℝ := Cq + C_ar4
  have hCtot_nn : 0 ≤ Ctot := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h1 : 0 ≤ Real.log (2402 * (q : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 < C_ar4 := C_ar4_pos
    dsimp [Ctot, Cq]; positivity
  have hsum := summable_exp_sub_three_quarters_log ht hCtot_nn
  have htail_lim : Tendsto (fun m : ℕ =>
      ∑' j : ℕ, Real.exp (-(t / 2) * ((m + j : ℕ) : ℝ) + Ctot * ((2 + ((m + j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + ((m + j : ℕ) : ℝ)))))
      atTop (nhds 0) :=
    (tendsto_sum_nat_add (fun n : ℕ => Real.exp (-(t / 2) * (n : ℝ) + Ctot * ((2 + (n : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (n : ℝ)))))).congr
      fun m => tsum_congr fun j => by rw [Nat.add_comm]
  have hev_m : ∀ᶠ m : ℕ in atTop,
      ∑' j : ℕ, Real.exp (-(t / 2) * ((m + j : ℕ) : ℝ) + Ctot * ((2 + ((m + j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + ((m + j : ℕ) : ℝ)))) ≤
      Real.sqrt ε :=
    (htail_lim.eventually (gt_mem_nhds (Real.sqrt_pos.mpr hε))).mono fun _ h => h.le
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp hev_m
  refine ⟨12 * m0, fun K hK_ge => ?_⟩
  have hβ_ev : ∀ᶠ l : ℕ in atTop, t / 2 ≤ β l / (R l) ^ 2 :=
    (hlim.eventually (lt_mem_nhds (by linarith : t / 2 < t))).mono fun _ h => h.le
  have hdet_ev : ∀ᶠ l : ℕ in atTop, IsUnit (charlierGram l K 1).det := by
    have hG : Tendsto (fun l : ℕ => charlierGram l K 1) atTop (nhds (charlierDiag K)) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => tendsto_charlierGram_one K a b
    have hd : Tendsto (fun l : ℕ => (charlierGram l K 1).det) atTop (nhds (charlierDiag K).det) :=
      (continuous_id.matrix_det.tendsto _).comp hG
    have hne : (charlierDiag K).det ≠ 0 := isUnit_iff_ne_zero.mp (charlierDiag_isUnit_det K)
    exact (hd.eventually (compl_singleton_mem_nhds hne)).mono fun _ h => isUnit_iff_ne_zero.mpr h
  filter_upwards [hβ_ev, hdet_ev] with l hβl hdet
  have hRl_pos : 0 < R l := by unfold R; positivity
  let G := Equiv.Perm (Torus l)
  let gk (k : Fin (URep.irrCount G)) (σ : G) : ℝ := (URep.matEntry (URep.irrRep G k) 1 σ).re
  let trB (k : Fin (URep.irrCount G)) : ℝ :=
    (hermFunc (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l))
      (fun x => Real.exp (-(β l) * x))).trace.re
  let ck (k : Fin (URep.irrCount G)) : ℝ := trB k / Real.sqrt ((URep.irrRep G k).dim : ℝ)
  have hraw_eq : raw l = fun σ => L_heat l (β l) σ := by
    funext σ; unfold raw L_heat p0 bg tot
    rw [Fintype.card_perm, card_torus]; simp only [vol, V]; ring
  -- Decompose `symmAvg (raw l) = ∑ k, ck k • gk k` via Peter-Weyl + `schur_group_avg`!
  have hL_eq : symmAvg (raw l) = ∑ k : Fin (URep.irrCount G), ck k • gk k := by
    funext σ; rw [hraw_eq]
    have h1 : (symmAvg (L_heat l (β l)) σ : ℂ) =
        ∑ k : Fin (URep.irrCount G), ((ck k : ℝ) : ℂ) * URep.matEntry (URep.irrRep G k) 1 σ := by
      unfold symmAvg
      simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, card_torus]
      have hpw : ∀ τ : G, (L_heat l (β l) (τ * σ * τ⁻¹) : ℂ) =
          ∑ k : Fin (URep.irrCount G),
            URep.matEntry (URep.irrRep G k)
              (((URep.irrRep G k).mat τ)ᴴ * URep.fourierCoeff (URep.irrRep G k) (fun π => (L_heat l (β l) π : ℂ)) *
                (URep.irrRep G k).mat τ) σ := fun τ => by
        rw [URep.peter_weyl_decomp (fun π => (L_heat l (β l) π : ℂ)) (τ * σ * τ⁻¹)]
        exact Finset.sum_congr rfl fun k _ => URep.matEntry_conj _ _ τ σ
      simp_rw [hpw]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      let ρ := URep.irrRep G k
      have hfc : URep.fourierCoeff ρ (fun π => (L_heat l (β l) π : ℂ)) =
          ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) •
            hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (fun x => Real.exp (-(β l) * x)) := by
        -- Match `fourierCoeff_L_heat`!
        unfold URep.fourierCoeff L_heat
        have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hsum_p0 : ∑ π : G, (p0 l (β l) π : ℂ) • ρ.mat π =
            hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (fun x => Real.exp (-(β l) * x)) :=
          sum_p0_smul_mat_eq_hermFunc_wpd l (β l) ρ
        rw [← hsum_p0, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [smul_smul, smul_smul]; congr 1
        have hc : Fintype.card (Equiv.Perm (X l)) = Fintype.card G := rfl
        rw [hc]; push_cast; field_simp [hG]
      rw [← URep.matEntry_sum]
      have hdiv : ((∑ τ : G, ((ρ.mat τ)ᴴ * URep.fourierCoeff ρ (fun π => (L_heat l (β l) π : ℂ)) * ρ.mat τ)) |>
          fun M => URep.matEntry ρ M σ) / (Fintype.card G : ℂ) =
          URep.matEntry ρ (((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
            ∑ τ : G, (ρ.mat τ)ᴴ * URep.fourierCoeff ρ (fun π => (L_heat l (β l) π : ℂ)) * ρ.mat τ) σ := by
        rw [URep.matEntry_smul]; push_cast; ring
      have hF : (Fintype.card G : ℂ) = ((vol l).factorial : ℂ) := by
        rw [Fintype.card_perm, card_torus]
      rw [← hF, hdiv, URep.schur_group_avg (URep.irrRep_isIrred G k), URep.matEntry_smul, hfc,
        Matrix.trace_smul, smul_eq_mul]
      have htr_re : ((hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l))
          (fun x => Real.exp (-(β l) * x))).trace) = ((trB k : ℝ) : ℂ) := by
        rw [hermFunc_trace]; dsimp [trB]; rw [hermFunc_trace_re]; push_cast; rfl
      rw [htr_re]; dsimp [ck]
      have hsq : ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) = (ρ.dim : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have hsd : ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast ρ.dim_pos)).ne'
      rw [Complex.ofReal_div]
      change (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * ((trB k : ℝ) : ℂ) / (ρ.dim : ℂ)) * URep.matEntry ρ 1 σ =
        (((trB k : ℝ) : ℂ) / ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) * URep.matEntry ρ 1 σ
      rw [← hsq]; field_simp [hsd]
    have hre := congrArg Complex.re h1
    simpa [Finset.sum_apply, gk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  -- Apply `projK l K` term-by-term!
  have hproj_lin : projK l K (symmAvg (raw l)) = ∑ k : Fin (URep.irrCount G), ck k • projK l K (gk k) := by
    funext σ; unfold projK; rw [hL_eq]
    have hb : (fun a : ↥(MIdx K) => ewensE 1 (fun π => (∑ k, ck k • gk k) π * charlierK (fun i => (a.1 i).1) π)) =
        ∑ k : Fin (URep.irrCount G), ck k • (fun a : ↥(MIdx K) => ewensE 1 (fun π => gk k π * charlierK (fun i => (a.1 i).1) π)) := by
      funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; unfold ewensE
      have hnum : ∑ π : G, ewensWt 1 π * ((∑ k, ck k * gk k π) * charlierK (fun i => (a.1 i).1) π) =
          ∑ k : Fin (URep.irrCount G), ck k * ∑ π : G, ewensWt 1 π * (gk k π * charlierK (fun i => (a.1 i).1) π) := by
        calc _ = ∑ π : G, ∑ k : Fin (URep.irrCount G), ck k * (ewensWt 1 π * (gk k π * charlierK (fun i => (a.1 i).1) π)) :=
              Finset.sum_congr rfl fun π _ => by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin (URep.irrCount G), ∑ π : G, ck k * (ewensWt 1 π * (gk k π * charlierK (fun i => (a.1 i).1) π)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hnum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => mul_div_assoc _ _ _
    rw [hb]; dsimp only
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  let bad : Finset (Fin (URep.irrCount G)) := Finset.univ.filter fun k => gk k ∉ VPerm l K
  have hdiff : symmAvg (raw l) - projK l K (symmAvg (raw l)) = ∑ k ∈ bad, ck k • gk k := by
    rw [hproj_lin, hL_eq, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => gk k ∉ VPerm l K)]
    have hin : ∑ k ∈ Finset.univ.filter (fun k => ¬ gk k ∉ VPerm l K), (ck k • gk k - ck k • projK l K (gk k)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hmem : gk k ∈ VPerm l K := not_not.mp (Finset.mem_filter.mp hk).2
        have hc_mem : gk k ∈ cycSpan (Torus l) K := by
          have := symmAvg_mem_cycSpan_of_mem_VPerm hmem
          rwa [symmAvg_eq_self (matEntry_one_isClassFun (URep.irrRep G k))] at this
        rw [projK_eq_self_of_mem_cycSpan hdet hc_mem, sub_self]
    rw [hin, add_zero]
    exact Finset.sum_congr rfl fun k hk => by
      rw [projK_eq_zero_of_ortho (fun f hf => matEntry_one_ortho_VPerm k (Finset.mem_filter.mp hk).2 hf), smul_zero, sub_zero]
  -- Minkowski triangle inequality in `L²(Q_q)`!
  have hwt_nn : ∀ σ : G, 0 ≤ ewensWt q σ := fun σ => by rw [ewensWt_eq_pow hq]; positivity
  have hden_pos : 0 < ∑ σ : G, ewensWt q σ := by
    rw [sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast ewensM_pos hq _)
  have hnorm_tri : Real.sqrt (ewensE q (fun σ => (∑ k ∈ bad, ck k * gk k σ) ^ 2)) ≤
      ∑ k ∈ bad, |ck k| * Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) := by
    let v : Fin (URep.irrCount G) → EuclideanSpace ℝ G := fun k =>
      WithLp.toLp 2 fun σ => Real.sqrt (ewensWt q σ / ∑ τ : G, ewensWt q τ) * (ck k * gk k σ)
    have hnorm_eq : ∀ f : G → ℝ, ‖WithLp.toLp 2 (fun σ => Real.sqrt (ewensWt q σ / ∑ τ : G, ewensWt q τ) * f σ)‖ =
        Real.sqrt (ewensE q (fun σ => (f σ) ^ 2)) := fun f => by
      rw [EuclideanSpace.norm_eq]; congr 1; unfold ewensE
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (hwt_nn σ) hden_pos.le)]; ring
    have hlhs : ∑ k ∈ bad, v k = WithLp.toLp 2 fun σ =>
        Real.sqrt (ewensWt q σ / ∑ τ : G, ewensWt q τ) * (∑ k ∈ bad, ck k * gk k σ) := by
      ext σ; simp [v, Finset.mul_sum]
    calc Real.sqrt (ewensE q (fun σ => (∑ k ∈ bad, ck k * gk k σ) ^ 2))
        = ‖∑ k ∈ bad, v k‖ := by rw [hlhs, hnorm_eq]
      _ ≤ ∑ k ∈ bad, ‖v k‖ := norm_sum_le _ _
      _ = ∑ k ∈ bad, |ck k| * Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [v]
          rw [hnorm_eq (fun σ => ck k * gk k σ)]
          unfold ewensE
          have hnum : (∑ σ : G, ewensWt q σ * (ck k * gk k σ) ^ 2) =
              ck k ^ 2 * ∑ σ : G, ewensWt q σ * gk k σ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [mul_pow, ← mul_assoc, mul_comm (ewensWt q σ) (ck k ^ 2), mul_assoc]
          have hpull : (∑ σ : G, ewensWt q σ * (ck k * gk k σ) ^ 2) / ∑ σ : G, ewensWt q σ =
              ck k ^ 2 * ((∑ σ : G, ewensWt q σ * gk k σ ^ 2) / ∑ σ : G, ewensWt q σ) := by
            rw [hnum, mul_div_assoc]
          rw [hpull, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- Bound each term `(k, i)` by bucket `j = ⌊R² * λ_{k,i}⌋ ≥ m0`!
  have hL2_le : Real.sqrt (ewensE q (fun σ => (symmAvg (raw l) σ - projK l K (symmAvg (raw l)) σ) ^ 2)) ≤
      Real.sqrt ε := by
    have hd_eq : (fun σ : G => (symmAvg (raw l) σ - projK l K (symmAvg (raw l)) σ) ^ 2) =
        fun σ : G => ((symmAvg (raw l) - projK l K (symmAvg (raw l))) σ) ^ 2 := rfl
    rw [hd_eq, hdiff]; refine (show Real.sqrt (ewensE q (fun σ => ((∑ k ∈ bad, ck k • gk k) σ) ^ 2)) ≤ _ from by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hnorm_tri).trans ?_
    have hterm_k : ∀ k ∈ bad,
        |ck k| * Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) ≤
        ∑ i : Fin (URep.irrRep G k).dim,
          Real.exp (-(t / 2) * (Nat.floor ((R l) ^ 2 *
            (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i) : ℝ) +
          Cq * ((2 + (Nat.floor ((R l) ^ 2 *
            (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i) : ℝ)) ^ ((3 : ℝ) / 4) *
            Real.log (3 + (Nat.floor ((R l) ^ 2 *
              (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i) : ℝ)))) := by
      intro k hk
      let ρ := URep.irrRep G k
      let hH := URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)
      have htr_eq : trB k = ∑ i : Fin ρ.dim, Real.exp (-(β l) * hH.eigenvalues i) :=
        hermFunc_trace_re hH _
      have htr_nn : 0 ≤ trB k := htr_eq ▸ Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
      rw [show |ck k| = trB k / Real.sqrt (ρ.dim : ℝ) by dsimp [ck]; rw [abs_div, abs_of_nonneg htr_nn, abs_of_nonneg (Real.sqrt_nonneg _)],
        htr_eq, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      let j := Nat.floor ((R l) ^ 2 * hH.eigenvalues i)
      have hj_gt : (R l) ^ 2 * hH.eigenvalues i < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((R l) ^ 2 * hH.eigenvalues i)
      have hnn_i : 0 ≤ hH.eigenvalues i := (torusLapAlg_eigenvalue_bounds_wpd l ρ i).1
      have hj_le : (j : ℝ) ≤ (R l) ^ 2 * hH.eigenvalues i := Nat.floor_le (by positivity)
      have hpos_i : 0 < eigCount hH (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) := by
        unfold eigCount
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (lt_div_iff₀ (by positivity : (0 : ℝ) < (R l) ^ 2)).mpr (by linarith) |>.le⟩⟩
      have hew := ewensE_char_sq_le_max_end hq k (Nat.cast_nonneg (j + 1)) hpos_i
      have hsq_ew : Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) / Real.sqrt (ρ.dim : ℝ) ≤
          Real.exp (Cq * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)))) := by
        have h1 := Real.sqrt_le_sqrt hew
        rw [Real.sqrt_mul (Nat.cast_nonneg _), ← Real.exp_half] at h1
        have hsd_ne : Real.sqrt (ρ.dim : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast ρ.dim_pos)).ne'
        calc _ ≤ Real.sqrt (ρ.dim : ℝ) * Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
                  (1 + ((j + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (2 + ((j + 1 : ℕ) : ℝ)) / 2) / Real.sqrt (ρ.dim : ℝ) :=
              div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.exp (Cq * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)))) := by
              rw [mul_div_cancel_left₀ _ hsd_ne]; congr 1; dsimp [Cq]; push_cast; ring
      have hexp_i : Real.exp (-(β l) * hH.eigenvalues i) ≤ Real.exp (-(t / 2) * (j : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have h1 : (t / 2) * (R l) ^ 2 ≤ β l := (le_div_iff₀ (by positivity : (0 : ℝ) < (R l) ^ 2)).mp hβl
          nlinarith)
      calc Real.exp (-(β l) * hH.eigenvalues i) * Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) / Real.sqrt (ρ.dim : ℝ)
          = Real.exp (-(β l) * hH.eigenvalues i) * (Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2)) / Real.sqrt (ρ.dim : ℝ)) := by ring
        _ ≤ Real.exp (-(t / 2) * (j : ℝ)) * Real.exp (Cq * ((2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)))) :=
            mul_le_mul hexp_i hsq_ew (by positivity) (Real.exp_pos _).le
        _ = _ := (Real.exp_add ..).symm
    let M : ℕ := Nat.floor ((R l) ^ 2 * (3 * (vol l : ℝ))) + 1
    let gVal (n : ℕ) : ℝ := Real.exp (-(t / 2) * (n : ℝ) + Cq * ((2 + (n : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (n : ℝ))))
    calc ∑ k ∈ bad, |ck k| * Real.sqrt (ewensE q (fun σ => (gk k σ) ^ 2))
        ≤ ∑ k ∈ bad, ∑ i : Fin (URep.irrRep G k).dim,
            gVal (Nat.floor ((R l) ^ 2 *
              (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i)) :=
          Finset.sum_le_sum hterm_k
      _ ≤ ∑ j ∈ Finset.range M, (torusD l ((m0 + j + 1 : ℕ) : ℝ) : ℝ) * gVal (m0 + j) := by
          let Sidx : Finset (Σ k : Fin (URep.irrCount G), Fin (URep.irrRep G k).dim) :=
            bad.sigma fun _ => Finset.univ
          let bkt (p : Σ k : Fin (URep.irrCount G), Fin (URep.irrRep G k).dim) : ℕ :=
            Nat.floor ((R l) ^ 2 * (URep.evalAlg_isHermitian (URep.irrRep G p.1) (torusLapAlg_symm l)).eigenvalues p.2) - m0
          have hlo : ∀ p ∈ Sidx,
              m0 ≤ Nat.floor ((R l) ^ 2 * (URep.evalAlg_isHermitian (URep.irrRep G p.1) (torusLapAlg_symm l)).eigenvalues p.2) := by
            rintro ⟨k, i⟩ hp
            have hk : k ∈ bad := (Finset.mem_sigma.mp hp).1
            have h0 : eigCount (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l))
                ((K : ℝ) / (12 * (R l) ^ 2)) = 0 := by
              by_contra hne
              exact (Finset.mem_filter.mp hk).2
                (irrep_torus_lowEnergy_matEntry_mem_VPerm (URep.irrRep_isIrred G k) (Nat.pos_of_ne_zero hne) 1)
            have hgt : (K : ℝ) / (12 * (R l) ^ 2) < (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i :=
              not_le.mp fun hle =>
                absurd (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)
                  (by unfold eigCount at h0; rw [h0]; exact lt_irrefl 0)
            have hm0_le : (m0 : ℝ) ≤ (R l) ^ 2 * (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i := by
              have hK12 : (12 : ℝ) * (m0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
              have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * (R l) ^ 2)).mp hgt
              nlinarith
            exact Nat.le_floor hm0_le
          have hhi : ∀ p ∈ Sidx, bkt p ∈ Finset.range M := by
            rintro ⟨k, i⟩ _
            refine Finset.mem_range.mpr ?_
            have hup := (torusLapAlg_eigenvalue_bounds_wpd l (URep.irrRep G k) i).2
            have hfl : Nat.floor ((R l) ^ 2 * (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i) ≤
                Nat.floor ((R l) ^ 2 * (3 * (vol l : ℝ))) :=
              Nat.floor_mono (mul_le_mul_of_nonneg_left hup (sq_nonneg _))
            dsimp [bkt, M]; omega
          rw [← Finset.sum_sigma (s := bad) (t := fun _ => Finset.univ)
            (f := fun p : Σ k : Fin (URep.irrCount G), Fin (URep.irrRep G k).dim =>
              gVal (Nat.floor ((R l) ^ 2 * (URep.evalAlg_isHermitian (URep.irrRep G p.1) (torusLapAlg_symm l)).eigenvalues p.2)))]
          calc ∑ p ∈ Sidx, gVal (Nat.floor ((R l) ^ 2 *
                  (URep.evalAlg_isHermitian (URep.irrRep G p.1) (torusLapAlg_symm l)).eigenvalues p.2))
              = ∑ j ∈ Finset.range M, ∑ p ∈ Sidx.filter (fun p => bkt p = j), gVal (m0 + j) := by
                rw [← Finset.sum_fiberwise_of_maps_to hhi]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
                have hge := hlo p (Finset.mem_filter.mp hp).1
                have heq := (Finset.mem_filter.mp hp).2
                congr 1; dsimp [bkt] at heq; omega
            _ = ∑ j ∈ Finset.range M, ((Sidx.filter fun p => bkt p = j).card : ℝ) * gVal (m0 + j) :=
                Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range M, (torusD l ((m0 + j + 1 : ℕ) : ℝ) : ℝ) * gVal (m0 + j) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by
                  exact_mod_cast (by
                    let Tall : Finset (Σ k : Fin (URep.irrCount G), Fin (URep.irrRep G k).dim) :=
                      Finset.univ.sigma fun k => Finset.univ.filter fun i =>
                        (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i ≤
                          ((m0 + j + 1 : ℕ) : ℝ) / (R l) ^ 2
                    have hsub : Sidx.filter (fun p => bkt p = j) ⊆ Tall := by
                      rintro ⟨k, i⟩ hp
                      have hge := hlo ⟨k, i⟩ (Finset.mem_filter.mp hp).1
                      have heq := (Finset.mem_filter.mp hp).2
                      have hfl_eq : Nat.floor ((R l) ^ 2 *
                          (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i) = m0 + j := by
                        dsimp only [bkt] at hge heq; omega
                      have hlt := Nat.lt_floor_add_one ((R l) ^ 2 *
                        (URep.evalAlg_isHermitian (URep.irrRep G k) (torusLapAlg_symm l)).eigenvalues i)
                      rw [hfl_eq] at hlt
                      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                      exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < (R l) ^ 2)).mpr
                        (by rw [mul_comm]; push_cast at hlt ⊢; exact hlt)).le
                    have hcardT : Tall.card = torusD l ((m0 + j + 1 : ℕ) : ℝ) := by
                      rw [Finset.card_sigma]; rfl
                    rw [← hcardT]; exact Finset.card_le_card hsub : (Sidx.filter fun p => bkt p = j).card ≤ torusD l ((m0 + j + 1 : ℕ) : ℝ)))
                  (Real.exp_pos _).le
      _ ≤ ∑ j ∈ Finset.range M,
            Real.exp (-(t / 2) * ((m0 + j : ℕ) : ℝ) +
              Ctot * ((2 + ((m0 + j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + ((m0 + j : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun j _ => by
            have hd := torusD_bound l (Nat.cast_nonneg (m0 + j + 1))
            have hle_d : (torusD l ((m0 + j + 1 : ℕ) : ℝ) : ℝ) ≤
                Real.exp (C_ar4 * ((2 + ((m0 + j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + ((m0 + j : ℕ) : ℝ)))) :=
              hd.trans (Real.exp_le_exp.mpr (by
                have he1 : (1 + ((m0 + j + 1 : ℕ) : ℝ)) = 2 + ((m0 + j : ℕ) : ℝ) := by push_cast; ring
                have he2 : (2 + ((m0 + j + 1 : ℕ) : ℝ)) = 3 + ((m0 + j : ℕ) : ℝ) := by push_cast; ring
                rw [he1, he2]; linarith))
            refine (mul_le_mul_of_nonneg_right hle_d (Real.exp_pos _).le).trans_eq ?_
            rw [← Real.exp_add]; exact congrArg Real.exp (by dsimp [Ctot]; ring)
      _ ≤ ∑' j : ℕ, Real.exp (-(t / 2) * ((m0 + j : ℕ) : ℝ) +
            Ctot * ((2 + ((m0 + j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + ((m0 + j : ℕ) : ℝ)))) :=
          ((summable_nat_add_iff m0).mpr hsum |>.congr fun j => by rw [Nat.add_comm]).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
      _ ≤ Real.sqrt ε := hm0 m0 le_rfl
  exact (Real.sq_sqrt (by unfold ewensE; exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2_le 2 |>.trans_eq (Real.sq_sqrt hε.le))

end FerroWPD
