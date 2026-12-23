import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_004
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_023

section BaysSec_203




 











































 

 public section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

 
def rothConst (m : ℕ) : ℝ := 2 * (m + 1)

theorem rothConst_le (m : ℕ) : rothConst m ≤ 2 * m + 2 := le_of_eq (by rw [rothConst]; ring)

theorem rothConst_nonneg (m : ℕ) : 0 ≤ rothConst m := by
  rw [rothConst]
  positivity

theorem rothConst_succ (m : ℕ) : rothConst (m + 1) = 2 * (m + 2) := by
  rw [rothConst]
  push_cast
  ring


 
def RothProp (K : Type*) [Field K] [NumberField K] (m : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ^ 2 ^ m ≤ 1 / 2 →
    ∀ d : Fin (m + 1) → ℕ, (∀ j, 1 ≤ d j) →
      (∀ j : Fin m, (d j.castSucc : ℝ) ≤ θ ^ 2 ^ m * d j.succ) →
      ∀ P : MvPolynomial (Fin (m + 1)) K, P ≠ 0 → (∀ j, P.degreeOf j ≤ d j) →
        ∀ ξ : Fin (m + 1) → K,
          (∀ j, P.logHeight + 4 * (m + 1) * d (Fin.last m) * totalWeight K
                  ≤ θ ^ 2 ^ m * (d j * logHeight₁ (ξ j))) →
          index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (rothConst m * θ)

variable {K : Type*} [Field K] [NumberField K]

 
theorem rothProp_zero : RothProp K 0 := by
  let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j ↦ Fin.ext (by omega)⟩
  intro θ hθ0 hθ1 d hd1 _ P hP hdeg ξ hheight
  simp only [pow_zero, pow_one] at hθ1 hheight
  have hlast : (Fin.last 0 : Fin (0 + 1)) = default := Fin.ext (by omega)
  have hfun : (fun j : Fin (0 + 1) ↦ (d j : ℝ))
      = fun _ : Fin (0 + 1) ↦ ((d default : ℕ) : ℝ) :=
    by
      ext j
      rw [show j = default from Fin.ext (by omega)]
  rw [hfun]
  refine le_trans (index_le_base hP (hd1 default) (hdeg default) ξ hθ0 ?_) ?_
  · have h := hheight default
    rw [hlast] at h
    push_cast at h ⊢
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [rothConst]
    push_cast
    linarith




 
theorem logHeight_det_le_roth {m p : ℕ} {d : Fin (m + 2) → ℕ} {P : MvPolynomial (Fin (m + 2)) K}
    (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (hdd : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ d j.succ)
    (hple : p ≤ d 0 + 1) (ρ : Fin p → Fin p → (Fin (m + 2) →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) := by
  have hmono : Monotone fun j ↦ (d j : ℝ) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 : (0 : ℝ) ≤ (d j.castSucc : ℝ) := Nat.cast_nonneg _
    linarith
  set M : ℝ := (d (Fin.last (m + 1)) : ℝ) with hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0M : (d 0 : ℝ) ≤ M := hmono (Fin.zero_le _)
  have hDsum : ∑ j, (d j : ℝ) ≤ 2 * M :=
    Fin.sum_le_two_mul_last _ (fun j ↦ Nat.cast_nonneg _) hdd
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hplereal : (p : ℝ) ≤ M + 1 := by
    have hpd : (p : ℝ) ≤ (d 0 : ℝ) + 1 := by exact_mod_cast hple
    linarith
  have hlogp : Real.log p ≤ M := by
    rcases Nat.eq_zero_or_pos p with rfl | hpp
    · simpa using hM0
    · refine le_trans (Real.log_le_log (by exact_mod_cast hpp) hplereal) ?_
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M + 1 by linarith)
      linarith
  have hfact : Real.log (p.factorial : ℝ) ≤ (p : ℝ) * M := by
    have h1 : ((p.factorial : ℕ) : ℝ) ≤ ((p ^ p : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow p
    refine le_trans (Real.log_le_log (by exact_mod_cast p.factorial_pos) h1) ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogp hp0
  have hlog2' : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 2 * (∑ j, (d j : ℝ)) * p * Real.log 2 ≤ 4 * M * p * Real.log 2 := by
    nlinarith [hDsum, mul_nonneg hp0 hlog2']
  have hB : 4 * M * p * Real.log 2 ≤ 4 * M * p * 0.6931471808 := by
    nlinarith [Real.log_two_lt_d9, mul_nonneg hM0 hp0]
  have hkey : Real.log (p.factorial : ℝ) + 2 * (∑ j, (d j : ℝ)) * p * Real.log 2
      ≤ 4 * (p : ℝ) * M := by
    nlinarith [hfact, hA, hB, mul_nonneg hp0 hM0]
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  refine le_trans (logHeight_det_hasseDeriv_le hP hdeg ρ) ?_
  nlinarith [hkey, htw]

 
end MvPolynomial
end
section BaysRootTmp_203_162
open MvPolynomial
open Finset Height AdmissibleAbsValues
open scoped ENNReal
variable {K : Type*} [Field K] [NumberField K]
theorem Finsupp.sum_div_le_degree_div {σ : Type*} (μ : σ →₀ ℕ) {D : σ → ℝ} {e : ℝ}
    (he : 0 < e) (hD : ∀ l, e ≤ D l) :
    (μ.sum fun l k ↦ (k : ℝ) / D l) ≤ ((μ.degree : ℕ) : ℝ) / e := by
  have hDpos : ∀ l, 0 < D l := fun l ↦ lt_of_lt_of_le he (hD l)
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.sum_div, Finsupp.sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) he (hD l)

 
end BaysRootTmp_203_162
section
open Finset Height AdmissibleAbsValues
open scoped ENNReal
namespace MvPolynomial
variable {K : Type*} [Field K] [NumberField K]

theorem rothProp_succ {m : ℕ} (ih : RothProp K m) : RothProp K (m + 1) := by
  intro θ hθ0 hθ1 d hd1 hratio P hP hdeg ξ hheight
  set s : ℝ := θ ^ 2 ^ (m + 1) with hsdef
  obtain ⟨dr, hdrf⟩ : ∃ dr : Fin (m + 2) → ℝ, dr = fun j ↦ (d j : ℝ) := ⟨_, rfl⟩
  have hdr : ∀ j, dr j = (d j : ℝ) := fun j ↦ by rw [hdrf]
  rw [← hdrf]
  have hdrpos : ∀ j, 0 < dr j := fun j ↦ by
    rw [hdr]
    exact_mod_cast hd1 j
  have hdrnn : ∀ j, 0 ≤ dr j := fun j ↦ (hdrpos j).le
  have hθlt1 : θ < 1 := by
    by_contra hc
    push Not at hc
    exact absurd hθ1 (by nlinarith [one_le_pow₀ hc (n := 2 ^ (m + 1))])
  have hs0 : 0 < s := by
    rw [hsdef]
    positivity
  have hsθ2 : s ≤ θ ^ 2 := by
    rw [hsdef]
    exact pow_le_pow_of_le_one hθ0.le hθlt1.le
      (by simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ m + 1 by omega))
  have hshalf : s ≤ 1 / 2 := hθ1
  have hdd : ∀ j : Fin (m + 1), 2 * dr j.castSucc ≤ dr j.succ := by
    intro j
    have h := hratio j
    have h2 : s * dr j.succ ≤ (1 / 2) * dr j.succ :=
      mul_le_mul_of_nonneg_right hshalf (hdrnn _)
    rw [hdr, hdr]
    rw [hdr] at h2
    linarith
  have hTcard : index dr ξ P ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
    have h := index_le_card hdrpos hP (fun j ↦ by rw [hdr]; exact_mod_cast hdeg j) ξ
    simpa using h
  rcases le_or_gt (1 / 2 : ℝ) θ with hbig | hsmall
  · refine le_trans hTcard ?_
    rw [← ENNReal.ofReal_natCast, rothConst_succ]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith
  by_contra hcon
  push Not at hcon
  have hTne : index dr ξ P ≠ ⊤ := ne_top_of_le_ne_top (by simp) hTcard
  set t : ℝ := (index dr ξ P).toReal with htdef
  have hTeq : index dr ξ P = ENNReal.ofReal t := (ENNReal.ofReal_toReal hTne).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have htlb : rothConst (m + 1) * θ < t := by
    by_contra hle
    push Not at hle
    have hbad : index dr ξ P ≤ ENNReal.ofReal (rothConst (m + 1) * θ) := by
      rw [hTeq]
      exact ENNReal.ofReal_le_ofReal hle
    exact absurd hbad (not_le.mpr hcon)
  obtain ⟨p, f, g, hp0, hple, hfind, hgind, hdecomp⟩ := exists_tensor_decomposition hP
  obtain ⟨μ, hμord, hWf0⟩ := exists_genWronskian_ne_zero hfind
  obtain ⟨ν, hνord, hWg0⟩ := exists_genWronskian_ne_zero hgind
  set Wf := genWronskian μ f with hWfd
  set Wg := genWronskian ν g with hWgd
  set U := (hasseDerivMatrix μ ν P).det with hUd
  have hple' : p ≤ d 0 + 1 := le_trans hple (Nat.add_le_add_right (hdeg 0) 1)
  have hUeq : U = rename Fin.succ Wf * rename (lastVar (m + 1)) Wg :=
    det_hasseDerivMatrix f g hdecomp μ ν
  have hrenWf0 : rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf ≠ 0 :=
    fun h ↦ hWf0 (rename_injective _ (Fin.succ_injective _) (by rw [h, map_zero]))
  have hrenWg0 : rename (lastVar (m + 1)) Wg ≠ 0 :=
    fun h ↦ hWg0 (rename_injective _ (lastVar_injective _) (by rw [h, map_zero]))
  have hU0 : U ≠ 0 := by
    rw [hUeq]
    exact mul_ne_zero hrenWf0 hrenWg0
  have hdisj : Disjoint (Set.range (Fin.succ : Fin (m + 1) → Fin (m + 2)))
      (Set.range (lastVar (m + 1))) := by
    rw [range_lastVar, Set.disjoint_singleton_right]
    exact zero_notMem_range_succ
  have hEdeg : ∀ (i j : Fin p) (l : Fin (m + 2)),
      (hasseDerivMatrix μ ν P i j).degreeOf l ≤ d l := fun i j l ↦
    le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _) (Nat.sub_le _ _)) (hdeg l)
  have hUdeg : ∀ l, U.degreeOf l ≤ p * d l := fun l ↦
    degreeOf_det_le _ l fun i j ↦ hEdeg i j l
  have hWfdeg : ∀ j : Fin (m + 1), Wf.degreeOf j ≤ p * d j.succ := by
    intro j
    have h1 : U.degreeOf j.succ = (rename Fin.succ Wf).degreeOf j.succ
        + (rename (lastVar (m + 1)) Wg).degreeOf j.succ := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero (notMem_range_lastVar (Fin.succ_ne_zero j)),
      degreeOf_rename_of_injective (Fin.succ_injective _), add_zero] at h1
    rw [← h1]
    exact hUdeg j.succ
  have hWgdeg : Wg.degreeOf default ≤ p * d 0 := by
    have hdf : (default : Fin 1) = 0 := Subsingleton.elim _ _
    have h2 : (rename (lastVar (m + 1)) Wg).degreeOf 0 = Wg.degreeOf 0 :=
      degreeOf_rename_of_injective (lastVar_injective (m + 1)) (0 : Fin 1)
    have h1 : U.degreeOf 0 = (rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf).degreeOf 0
        + (rename (lastVar (m + 1)) Wg).degreeOf 0 := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero zero_notMem_range_succ, zero_add, h2] at h1
    rw [hdf, ← h1]
    exact hUdeg 0
  have hdd' : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ (d j.succ : ℝ) := fun j ↦ by
    rw [← hdr, ← hdr]
    exact hdd j
  have hUheight : U.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) :=
    logHeight_det_le_roth hP hdeg hdd' hple'
      (fun i j ↦ (μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1)))
  have hsplit : Wf.logHeight + Wg.logHeight = U.logHeight := by
    rw [hUeq]
    exact (logHeight_rename_mul_rename_of_disjoint (Fin.succ_injective _)
      (lastVar_injective _) hdisj hWf0 hWg0).symm
  have hWfh : Wf.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wg
    linarith [hsplit]
  have hWgh : Wg.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wf
    linarith [hsplit]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  have hpow : (θ ^ 2) ^ 2 ^ m = s := by
    rw [hsdef, ← pow_mul, pow_succ]
    ring_nf
  have hmono : Monotone dr := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 := hdrnn j.castSucc
    linarith
  have hIHf : index (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ)) (fun j ↦ ξ j.succ) Wf
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2) := by
    refine ih (θ ^ 2) (by positivity) (by rw [hpow]; exact hθ1) (fun j ↦ p * d j.succ)
      (fun j ↦ Nat.mul_pos hp0 (hd1 j.succ)) (fun j ↦ ?_) Wf hWf0 hWfdeg
      (fun j ↦ ξ j.succ) (fun j ↦ ?_)
    · rw [hpow]
      have h := hratio j.succ
      rw [← Fin.succ_castSucc] at h
      push_cast
      nlinarith [h, hpr]
    · rw [hpow, Fin.succ_last]
      have hh := mul_le_mul_of_nonneg_left (hheight j.succ) hpr.le
      push_cast at hh ⊢
      nlinarith [hWfh, hUheight, hh]
  have hIHg : index (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) (fun _ ↦ ξ 0) Wg
      ≤ ENNReal.ofReal s := by
    refine index_le_base hWg0 (Nat.mul_pos hp0 (hd1 0)) hWgdeg (fun _ ↦ ξ 0) hs0 ?_
    have hh := mul_le_mul_of_nonneg_left (hheight 0) hpr.le
    have hd0M : (d 0 : ℝ) ≤ (d (Fin.last (m + 1)) : ℝ) := by
      rw [← hdr, ← hdr]
      exact hmono (Fin.zero_le _)
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    push_cast at hh ⊢
    have hWgU : Wg.logHeight ≤ (p : ℝ) * P.logHeight
        + 4 * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
      nlinarith [hWgh, hUheight]
    have hA : 4 * ((p : ℝ) * (d 0 : ℝ)) * (totalWeight K : ℝ)
        ≤ 4 * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ)) * (totalWeight K : ℝ) := by
      have h1 : (0 : ℝ) ≤ 4 * (p : ℝ) * (totalWeight K : ℝ) := by positivity
      nlinarith [hd0M, h1]
    have hB : (8 : ℝ) * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ)
        ≤ 4 * ((m : ℝ) + 1 + 1) * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ))
          * (totalWeight K : ℝ) := by
      have h2 : (0 : ℝ) ≤ (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
        positivity
      nlinarith [hmm, h2]
    linarith [hWgU, hA, hB, hh]
  have hcastf : (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ))
      = fun j : Fin (m + 1) ↦ (p : ℝ) * dr j.succ := by
    funext j
    rw [hdr]
    push_cast
    ring
  have hcastg : (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) = fun _ : Fin 1 ↦ (p : ℝ) * dr 0 := by
    funext j
    rw [hdr]
    push_cast
    ring
  rw [hcastf] at hIHf
  rw [hcastg] at hIHg
  have hUup : index (fun l ↦ (p : ℝ) * dr l) ξ U
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
    rw [hUeq, index_mul _ (fun l ↦ mul_nonneg hpr.le (hdrnn l)) ξ,
      index_rename (Fin.succ_injective _), index_rename (lastVar_injective _),
      ENNReal.ofReal_add (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le]
    exact add_le_add hIHf hIHg
  have hdr0succ : dr 0 ≤ s * dr (Fin.succ 0) := by
    have h := hratio 0
    rw [Fin.castSucc_zero] at h
    rw [hdr, hdr]
    exact h
  have hμbound : ∀ i : Fin p, ((μ i).sum fun l k ↦ (k : ℝ) / dr l.succ) ≤ s := by
    intro i
    have hminw : ∀ l : Fin (m + 1), dr (Fin.succ 0) ≤ dr l.succ := fun l ↦
      hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le l))
    refine le_trans (Finsupp.sum_div_le_degree_div (μ i) (hdrpos _) hminw) ?_
    rw [div_le_iff₀ (hdrpos _)]
    have h1 : (((μ i).degree : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hμord i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
    have h2 : (p : ℝ) ≤ dr 0 + 1 := by
      rw [hdr]
      exact_mod_cast hple'
    linarith [hdr0succ]
  have hνbound : ∀ j : Fin p, ((ν j).sum fun _ k ↦ (k : ℝ) / dr 0) ≤ ((j : ℕ) : ℝ) / dr 0 := by
    intro j
    refine le_trans (Finsupp.sum_div_le_degree_div (ν j) (hdrpos 0) fun _ ↦ le_refl _) ?_
    have h1 : (((ν j).degree : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hνord j
    gcongr
    exact hdrnn 0
  have hweight : ∀ i j : Fin p,
      (((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))).sum
          fun l k ↦ (k : ℝ) / dr l)
        ≤ s + ((j : ℕ) : ℝ) / dr 0 := by
    intro i j
    rw [Finsupp.sum_add_index' (fun l ↦ by simp) (fun l k₁ k₂ ↦ by push_cast; ring),
      sum_mapDomain_div (Fin.succ_injective _), sum_mapDomain_div (lastVar_injective _)]
    exact add_le_add (hμbound i) (hνbound j)
  have hentry : ∀ i j : Fin p,
      index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0)
        ≤ index dr ξ (hasseDerivMatrix μ ν P i j) := by
    intro i j
    rw [tsub_le_iff_right, hasseDerivMatrix_apply]
    exact le_trans (index_le_hasseDeriv_add dr hdrnn ξ P
        ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))))
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hweight i j)))
  have hlow : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      ≤ index dr ξ U := by
    rw [hUd]
    exact le_index_det dr hdrnn ξ _ hentry
  have hSum : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      = ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ le_max_left _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : (0 : ℝ) ≤ s + ((j : ℕ) : ℝ) / dr 0 := add_nonneg hs0.le (div_nonneg (Nat.cast_nonneg _) (hdrnn 0))
    have hcg : t - (s + ((j : ℕ) : ℝ) / dr 0) = t - s - ((j : ℕ) : ℝ) / dr 0 := by ring
    rw [hTeq, ← ENNReal.ofReal_sub _ hnn, hcg]
    rcases le_or_gt 0 (t - s - ((j : ℕ) : ℝ) / dr 0) with hge | hlt
    · rw [max_eq_right hge]
    · rw [max_eq_left hlt.le, ENNReal.ofReal_of_nonpos hlt.le, ENNReal.ofReal_zero]
  have hcomb : (p : ℝ)⁻¹ * (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
      ≤ rothConst m * θ ^ 2 + s := by
    have h1 : ENNReal.ofReal ((p : ℝ)⁻¹)
        * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
        ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
      calc ENNReal.ofReal ((p : ℝ)⁻¹)
            * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
          ≤ ENNReal.ofReal ((p : ℝ)⁻¹) * index dr ξ U := by
            gcongr
            exact hSum ▸ hlow
        _ = index (fun l ↦ (p : ℝ) * dr l) ξ U :=
            (index_const_mul_weights dr hpr hdrnn ξ U).symm
        _ ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := hUup
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h1
    exact add_nonneg (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le
  have hrc : rothConst (m + 1) * θ = 2 * ((m : ℝ) + 2) * θ := by
    rw [rothConst_succ]
  rw [hrc] at htlb
  have hts : (0 : ℝ) ≤ t - s := by
    have h2 : θ ^ 2 < θ := by nlinarith
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith [htlb, hsθ2, hθ0]
  have hS : (p : ℝ) * min ((t - s) / 2) ((t - s) ^ 2 / 4)
      ≤ ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0) := by
    have heq : ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)
        = ∑ j ∈ Finset.range p, max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ))) p]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hdr]
    rw [heq]
    exact Real.le_sum_max_sub_div hp0 hple' (hd1 0) hts
  have hmin : min ((t - s) / 2) ((t - s) ^ 2 / 4) ≤ rothConst m * θ ^ 2 + s := by
    refine le_of_mul_le_mul_left ?_ hpr
    refine le_trans hS ?_
    have h := mul_le_mul_of_nonneg_left hcomb hpr.le
    rw [← mul_assoc, mul_inv_cancel₀ hpr.ne', one_mul] at h
    exact h
  exact Real.roth_numeric (Nat.cast_nonneg m) hθ0 hsmall hsθ2 rfl (rothConst_le m) htlb hmin


theorem rothConst_le_two_mul (m : ℕ) : rothConst m ≤ 2 * ((m : ℝ) + 1) :=
  le_of_eq (by rw [rothConst])


 
theorem rothProp_of (m : ℕ) : RothProp K m := by
  induction m with
  | zero => exact rothProp_zero
  | succ m ih => exact rothProp_succ ih








 
theorem index_le_of_degree_ratio {m : ℕ} {d : Fin (m + 1) → ℕ} (hd1 : ∀ j, 1 ≤ d j)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ j : Fin m, (d j.succ : ℝ) ≤ σ * d j.castSucc)
    {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (ξ : Fin (m + 1) → K)
    (hheight : ∀ j, P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * (d j * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  set θ : ℝ := σ ^ ((1 / 2 : ℝ) ^ m) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hσ0 _
  have hθpow : θ ^ 2 ^ m = σ := by
    rw [hθdef, ← Real.rpow_natCast (σ ^ ((1 / 2 : ℝ) ^ m)) (2 ^ m), ← Real.rpow_mul hσ0.le]
    rw [show ((1 / 2 : ℝ) ^ m) * ((2 ^ m : ℕ) : ℝ) = 1 by
      push_cast
      rw [div_pow, one_pow, div_mul_cancel₀]
      positivity]
    exact Real.rpow_one σ
  have hkey := rothProp_of (K := K) m θ hθ0 (by rw [hθpow]; exact hσ1)
    (fun j ↦ d j.rev) (fun j ↦ hd1 _) (fun j ↦ ?_) (rename Fin.rev P)
    (fun h ↦ hP (rename_injective _ Fin.rev_injective (by rw [h, map_zero]))) (fun j ↦ ?_)
    (fun j ↦ ξ j.rev) (fun j ↦ ?_)
  · rw [index_rename Fin.rev_injective] at hkey
    simp only [Fin.rev_rev] at hkey
    refine le_trans hkey (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (rothConst_le_two_mul m) hθ0.le
  · rw [hθpow]
    have h := hratio j.rev
    rw [← Fin.rev_castSucc, ← Fin.rev_succ] at h
    exact h
  · have h := hdeg j.rev
    have h2 : (rename Fin.rev P).degreeOf j = P.degreeOf j.rev := by
      have := degreeOf_rename_of_injective (p := P) Fin.rev_injective j.rev
      rwa [Fin.rev_rev] at this
    rw [h2]
    exact h
  · rw [hθpow, Fin.rev_last, logHeight_rename_of_injective Fin.rev_injective]
    exact hheight j.rev

 

section Acceptance



 
example {d : Fin 1 → ℕ} (hd1 : ∀ j, 1 ≤ d j) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    {P : MvPolynomial (Fin 1) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j) (ξ : Fin 1 → K)
    (hheight : ∀ j, P.logHeight + 4 * (((0 : ℕ) : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
        ≤ σ * ((d j : ℝ) * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (2 * σ) := by
  simpa using index_le_of_degree_ratio hd1 hσ0 hσ1 (fun j ↦ j.elim0) hP hdeg ξ hheight



 
example {d : Fin 2 → ℕ} (hd1 : ∀ j, 1 ≤ d j) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ j : Fin 1, (d j.succ : ℝ) ≤ σ * (d j.castSucc : ℝ))
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j) (ξ : Fin 2 → K)
    (hheight : ∀ j, P.logHeight + 4 * (((1 : ℕ) : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
        ≤ σ * ((d j : ℝ) * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (4 * Real.sqrt σ) := by
  refine le_trans (index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hP hdeg ξ hheight)
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [Real.sqrt_eq_rpow]
  norm_num




 
example : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (1 : ℝ) ^ 2 ∧ (3.5 : ℝ) = 4.5 - 1
    ∧ (2 : ℝ) ≤ 2 * 0 + 2 ∧ 2 * ((0 : ℝ) + 2) * 1 < 4.5
    ∧ min ((3.5 : ℝ) / 2) ((3.5 : ℝ) ^ 2 / 4) ≤ 2 * (1 : ℝ) ^ 2 + 1 := by
  norm_num



 
example :
    (∑ i ∈ Finset.range 3, max 0 ((1 : ℝ) / 2 - (i : ℕ) / (2 : ℝ)) < 3 * ((1 : ℝ) / 2) / 2)
      ∧ 3 * ((1 : ℝ) / 2) ^ 2 / 4
          ≤ ∑ i ∈ Finset.range 3, max 0 ((1 : ℝ) / 2 - (i : ℕ) / (2 : ℝ)) := by
  norm_num [Finset.sum_range_succ]

end Acceptance

end MvPolynomial
end
end BaysSec_203

section BaysSec_204




 


























































 

 public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]


 
theorem FinitePlace.hasFiniteMulSupport_max_one' (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, max_eq_right zero_le_one]
    exact Function.hasFiniteMulSupport_one
  · exact FinitePlace.hasFiniteMulSupport_max_one hx

 
theorem one_le_of_forall_apply_le
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {s : InfinitePlace K → ℝ} {t : FinitePlace K → ℝ}
    (hs0 : ∀ v, 0 ≤ s v)
    (hs1 : ∀ v ∉ Sinf, s v = 1) (ht1 : ∀ v ∉ Sfin, t v = 1)
    (hinf : ∀ v : InfinitePlace K,
      v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v)
    (hfin : ∀ v : FinitePlace K,
      v y ≤ (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hmax : ∀ (v : AbsoluteValue K ℝ) (i : ι), (0 : ℝ) ≤ max (v (β i)) 1 :=
    fun v i ↦ le_trans zero_le_one (le_max_right _ _)
  have hprodmax : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ∏ i, max (v (β i)) 1 ^ e i :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax v i) _
  
  have hInf : (∏ v : InfinitePlace K, v y ^ v.mult)
      ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
        * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
        * ∏ v ∈ Sinf, s v ^ v.mult := by
    calc (∏ v : InfinitePlace K, v y ^ v.mult)
        ≤ ∏ v : InfinitePlace K,
            (C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v) ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (v.1.nonneg _) _)
            fun v _ ↦ pow_le_pow_left₀ (v.1.nonneg _) (hinf v) _
      _ = (∏ _v : InfinitePlace K, C ^ _v.mult)
            * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult)
            * ∏ v : InfinitePlace K, s v ^ v.mult := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ v ∈ Sinf, s v ^ v.mult := by
          congr 1
          · congr 1
            · congr 1
              · rw [Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult]
            · calc ∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult
                  = ∏ v : InfinitePlace K, ∏ i, (max (v (β i)) 1 ^ v.mult) ^ e i := by
                    refine Finset.prod_congr rfl fun v _ ↦ ?_
                    rw [← Finset.prod_pow]
                    exact Finset.prod_congr rfl fun i _ ↦ by
                      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
                _ = ∏ i, ∏ v : InfinitePlace K, (max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_comm
                _ = ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ _ _
          · exact (Finset.prod_subset (Finset.subset_univ Sinf)
              fun v _ hv ↦ by rw [hs1 v hv, one_pow]).symm
  
  have hfsup : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) :=
    FinitePlace.hasFiniteMulSupport_iSup hx
  have hfmax : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v (β i)) 1 ^ e i :=
    fun i ↦ Set.Finite.subset (FinitePlace.hasFiniteMulSupport_max_one' (β i)) fun v hv ↦ by
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun h ↦ hv (by rw [h, one_pow])
  have hfprod : Function.HasFiniteMulSupport
      fun v : FinitePlace K ↦ ∏ i, max (v (β i)) 1 ^ e i :=
    Set.Finite.subset ((Finset.univ : Finset ι).finite_toSet.biUnion fun i _ ↦ hfmax i)
      (Finset.mulSupport_prod Finset.univ _)
  have hmulsupp : ∀ {f g : FinitePlace K → ℝ}, Function.HasFiniteMulSupport f →
      Function.HasFiniteMulSupport g → Function.HasFiniteMulSupport fun v ↦ f v * g v :=
    fun {f g} hf hg ↦ Set.Finite.subset (Set.Finite.union hf hg) (Function.mulSupport_mul f g)
  have hft : Function.HasFiniteMulSupport t :=
    Set.Finite.subset Sfin.finite_toSet fun v hv ↦ by
      by_contra hmem
      exact hv (ht1 v hmem)
  have hFin : (∏ᶠ v : FinitePlace K, v y)
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
        * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
        * ∏ v ∈ Sfin, t v := by
    calc (∏ᶠ v : FinitePlace K, v y)
        ≤ ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v :=
          finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hy) (fun v ↦ v.1.nonneg _)
            (hmulsupp (hmulsupp hfsup hfprod) hft) hfin
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ᶠ v : FinitePlace K, ∏ i, max (v (β i)) 1 ^ e i)
            * ∏ᶠ v : FinitePlace K, t v := by
          rw [finprod_mul_distrib (hmulsupp hfsup hfprod) hft,
            finprod_mul_distrib hfsup hfprod]
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
            * ∏ v ∈ Sfin, t v := by
          congr 1
          · congr 1
            rw [finprod_prod_comm _ _ fun i _ ↦ hfmax i]
            exact Finset.prod_congr rfl fun i _ ↦
              (finprod_pow (FinitePlace.hasFiniteMulSupport_max_one' (β i)) (e i)).symm
          · exact finprod_eq_prod_of_mulSupport_subset t fun v hv ↦ by
              by_contra hmem
              exact hv (ht1 v hmem)
  
  have hInf0 : (0 : ℝ) ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
      * ∏ v ∈ Sinf, s v ^ v.mult := by
    have h1 : (0 : ℝ) ≤ C ^ totalWeight K := pow_nonneg (le_trans zero_le_one hC) _
    have h2 : (0 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hsup v.1) _
    have h3 : (0 : ℝ) ≤ ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hmax v.1 i) _) _
    have h4 : (0 : ℝ) ≤ ∏ v ∈ Sinf, s v ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hs0 v) _
    positivity
  calc (1 : ℝ) = (∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ v : FinitePlace K, v y :=
        (prod_abs_eq_one hy).symm
    _ ≤ (C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
          * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
          * ∏ v ∈ Sinf, s v ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
          * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
          * ∏ v ∈ Sfin, t v) :=
        mul_le_mul hInf hFin (finprod_nonneg fun v ↦ v.1.nonneg _) hInf0
    _ = C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
          * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
        have hxsplit : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = mulHeight x := (mulHeight_eq hx).symm
        have hβsplit : (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i
              = ∏ i, mulHeight₁ (β i) ^ e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mulHeight₁_eq, mul_pow]
        rw [← hxsplit, ← hβsplit]
        ring




 
def sPlaceAbsValue {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : AbsoluteValue K ℝ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).1) fun v : ↥Sfin ↦ (v : FinitePlace K).1

@[simp]
theorem sPlaceAbsValue_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceAbsValue (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).1 := rfl

@[simp]
theorem sPlaceAbsValue_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) :
    (sPlaceAbsValue (Sinf := Sinf) (Sum.inr v)) = (v : FinitePlace K).1 := rfl


 
noncomputable def sPlaceWeight {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : ℕ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).mult) fun _ : ↥Sfin ↦ 1

@[simp]
theorem sPlaceWeight_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceWeight (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).mult := rfl

@[simp]
theorem sPlaceWeight_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) : (sPlaceWeight (Sinf := Sinf) (Sum.inr v)) = 1 := rfl

 
theorem one_le_sPlaceWeight {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : 1 ≤ sPlaceWeight a := by
  cases a with
  | inl v => exact Nat.one_le_iff_ne_zero.mpr (v : InfinitePlace K).mult_ne_zero
  | inr v => exact le_rfl

 
theorem sPlaceWeight_le_two {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : sPlaceWeight a ≤ 2 := by
  cases a with
  | inl v =>
    change (v : InfinitePlace K).mult ≤ 2
    unfold InfinitePlace.mult
    split_ifs <;> norm_num
  | inr v => exact one_le_two

 
theorem sum_sPlaceWeight_le {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)} :
    ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a ≤ 2 * (Sinf.card + Sfin.card) := by
  calc ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a ≤ ∑ _a : ↥Sinf ⊕ ↥Sfin, 2 :=
        Finset.sum_le_sum fun a _ ↦ sPlaceWeight_le_two a
    _ = 2 * (Sinf.card + Sfin.card) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_coe,
          Fintype.card_coe, smul_eq_mul, mul_comm]

 
theorem one_le_of_forall_apply_le_sum
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {g : (↥Sinf ⊕ ↥Sfin) → ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hinf : ∀ v : InfinitePlace K, v y ≤ C * (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i)
    (hfin : ∀ v : FinitePlace K, v y ≤ (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i)
    (hS : ∀ a : ↥Sinf ⊕ ↥Sfin, sPlaceAbsValue a y ≤ C * (⨆ i, sPlaceAbsValue a (x i))
      * (∏ i, max (sPlaceAbsValue a (β i)) 1 ^ e i) * g a) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ∏ a, (C * g a) ^ sPlaceWeight a := by
  classical
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC
  set s : InfinitePlace K → ℝ :=
    fun v ↦ if h : v ∈ Sinf then C * g (Sum.inl ⟨v, h⟩) else 1 with hsdef
  set t : FinitePlace K → ℝ :=
    fun v ↦ if h : v ∈ Sfin then C * g (Sum.inr ⟨v, h⟩) else 1 with htdef
  have hs0 : ∀ v, 0 ≤ s v := fun v ↦ by
    simp only [hsdef]
    by_cases h : v ∈ Sinf <;> simp [h, mul_nonneg hC0 (hg0 _)]
  have hs1 : ∀ v ∉ Sinf, s v = 1 := fun v hv ↦ by simp [hsdef, hv]
  have ht1 : ∀ v ∉ Sfin, t v = 1 := fun v hv ↦ by simp [htdef, hv]
  have key := one_le_of_forall_apply_le hy hx β e hC hs0 hs1 ht1
    (fun v ↦ by
      by_cases h : v ∈ Sinf
      · have hsv : s v = C * g (Sum.inl ⟨v, h⟩) := by simp [hsdef, h]
        have hb := hS (Sum.inl ⟨v, h⟩)
        simp only [sPlaceAbsValue_inl] at hb
        have hnn : (0 : ℝ) ≤ (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i :=
          mul_nonneg (Real.iSup_nonneg fun _ ↦ v.1.nonneg _)
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
        rw [hsv]
        calc v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * g (Sum.inl ⟨v, h⟩) := hb
          _ ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * (C * g (Sum.inl ⟨v, h⟩)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by rw [mul_assoc]; exact mul_nonneg hC0 hnn)
              nlinarith [hg0 (Sum.inl ⟨v, h⟩)]
      · rw [hs1 v h, mul_one]
        exact hinf v)
    (fun v ↦ by
      by_cases h : v ∈ Sfin
      · have htv : t v = C * g (Sum.inr ⟨v, h⟩) := by simp [htdef, h]
        rw [htv]
        have hb := hS (Sum.inr ⟨v, h⟩)
        simp only [sPlaceAbsValue_inr] at hb
        calc v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * g (Sum.inr ⟨v, h⟩) := hb
          _ = (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * (C * g (Sum.inr ⟨v, h⟩)) := by ring
      · rw [ht1 v h, mul_one]
        exact hfin v)
  refine le_trans key (le_of_eq ?_)
  congr 1
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [← Finset.prod_coe_sort Sinf fun v ↦ s v ^ v.mult]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [hsdef, v.2, sPlaceWeight]
  · rw [← Finset.prod_coe_sort Sfin fun v ↦ t v]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [htdef, v.2, sPlaceWeight]

end NumberField

end
end BaysSec_204

section BaysSec_205




 



































































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

 
theorem abs_algebraNorm_eq_norm (z : mixedSpace K) :
    |Algebra.norm ℝ z| = mixedEmbedding.norm z := by
  classical
  rw [norm_mixedSpace, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ Complex.normSq_nonneg _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex, Complex.normSq_eq_norm_sq]

 
theorem abs_algebraNorm_mixedEmbedding (x : K) :
    |Algebra.norm ℝ (mixedEmbedding K x)| = |Algebra.norm ℚ x| := by
  rw [abs_algebraNorm_eq_norm, norm_eq_norm]

open scoped Classical in

 
theorem exists_idealLatticeBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K)),
      (∀ k, b k = mixedEmbedding K (a k)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      MeasureTheory.volume (ZSpan.fundamentalDomain b) =
        ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
          MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, (fractionalIdealLatticeBasis K I).reindex e,
    fun k ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_fractionalIdealLatticeBasis]


open MeasureTheory in
open scoped Classical in
 
instance instBorelSpacePi : @BorelSpace (ι → mixedSpace K)
    (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) _ := by
  have h : BorelSpace (mixedSpace K) := inferInstance
  exact @Pi.borelSpace ι (fun _ ↦ mixedSpace K) _ _ _ _ (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in
 
instance instIsAddHaarMeasurePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure := by
  have h : MeasurableAdd (mixedSpace K) := inferInstance
  exact @Measure.pi.isAddHaarMeasure ι (fun _ ↦ mixedSpace K) _ _ (fun _ ↦ volume) _ _ _ _
    (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in
 
theorem fundamentalDomain_pi_basis {η : Type*} (b : ι → Basis η ℝ (mixedSpace K)) :
    ZSpan.fundamentalDomain (Pi.basis b) =
      Set.univ.pi fun i ↦ ZSpan.fundamentalDomain (b i) := by
  ext z
  simp only [ZSpan.mem_fundamentalDomain, Pi.basis_repr, Set.mem_pi, Set.mem_univ, true_implies,
    Sigma.forall]

end NumberField.mixedEmbedding

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

 
noncomputable def mixedImage (Λ : Submodule (𝓞 K) (ι → K)) : Submodule ℤ (ι → mixedSpace K) :=
  (Λ.restrictScalars ℤ).map ((mixedEmbedding K).compLeft ι).toAddMonoidHom.toIntLinearMap

omit [NumberField K] [Fintype ι] in
 
theorem mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} {z : ι → mixedSpace K} :
    z ∈ Λ.mixedImage ↔ ∃ x ∈ Λ, (fun j ↦ mixedEmbedding K (x j)) = z := by
  simp [mixedImage]
  rfl


 
theorem exists_integral_pseudoBasis (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) :
    ∃ (y : ι → ι → K) (J : ι → Ideal (𝓞 K)), LinearIndependent K y ∧ (∀ i, J i ≠ ⊥) ∧
      ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i := by
  have hk : finrank K (Submodule.span K (Λ : Set (ι → K))) = Fintype.card ι := by
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨y', 𝔞, hy', h𝔞, hchar⟩ := Submodule.exists_pseudoBasis _ Λ hΛ hk
  set e := Fintype.equivFin ι
  choose a aI ha h𝔞eq using fun i ↦ FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 (e i))
  have haK : ∀ i, (algebraMap (𝓞 K) K (a i)) ≠ 0 := fun i ↦ by
    simpa using ha i
  have hmem : ∀ i (t : K), t ∈ 𝔞 (e i) ↔ ∃ c ∈ aI i, t = (algebraMap (𝓞 K) K (a i))⁻¹ * c := by
    intro i t
    rw [h𝔞eq i, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨fun i ↦ (algebraMap (𝓞 K) K (a i))⁻¹ • y' (e i), aI, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · have := (hy'.comp e (Equiv.injective e)).units_smul
      (fun i ↦ Units.mk0 ((algebraMap (𝓞 K) K (a i))⁻¹) (inv_ne_zero (haK i)))
    exact this
  · intro hbot
    apply h𝔞 (e i)
    rw [h𝔞eq i, hbot]
    simp
  · rw [hchar]
    constructor
    · rintro ⟨c, hc, rfl⟩
      choose c' hc' hcc' using fun i ↦ (hmem i (c (e i))).1 (hc (e i))
      refine ⟨c', hc', ?_⟩
      rw [← Equiv.sum_comp e (fun k ↦ c k • y' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcc' i, smul_smul, mul_comm]
    · rintro ⟨c', hc', rfl⟩
      refine ⟨fun k ↦ (algebraMap (𝓞 K) K (a (e.symm k)))⁻¹ * c' (e.symm k), fun k ↦ ?_, ?_⟩
      · have := (hmem (e.symm k) _).2 ⟨c' (e.symm k), hc' _, rfl⟩
        simpa using this
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply, smul_smul]
        congr 1
        ring

open MeasureTheory in
open scoped Classical in

 
theorem exists_basis_mixedImage_of_pseudoBasis [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K))
    (y : ι → ι → K) (J : ι → Ideal (𝓞 K)) (hy : LinearIndependent K y) (hJ : ∀ i, J i ≠ ⊥)
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i) :
    ∃ b : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K),
      Λ.mixedImage = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) =
        |Algebra.norm ℚ (Matrix.of y).det| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  have hJ0 : ∀ i, (J i : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun i ↦ by
    simpa [FractionalIdeal.coeIdeal_ne_zero] using hJ i
  choose a bI hbI hspan_a hvol using fun i ↦
    mixedEmbedding.exists_idealLatticeBasis (Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) (hJ0 i))
  have ha : ∀ i k, ∃ c : 𝓞 K, c ∈ J i ∧ (c : K) = a i k := fun i k ↦ by
    have := (hspan_a i (a i k)).1 (Submodule.subset_span ⟨k, rfl⟩)
    simpa [FractionalIdeal.mem_coeIdeal] using this
  choose ca hcaJ hca using ha
  
  set b' : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K) := Pi.basis bI with hb'
  set A : Matrix ι ι (mixedSpace K) := (Matrix.of y)ᵀ.map (mixedEmbedding K) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hdetA : A.det = mixedEmbedding K (Matrix.of y).det := by
    rw [hA, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.det_transpose]
  have hdetT : LinearMap.det T = Algebra.norm ℝ (mixedEmbedding K (Matrix.of y).det) := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin', hdetA]
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
  have habs : |LinearMap.det T| = |Algebra.norm ℚ (Matrix.of y).det| := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_mixedEmbedding]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h' : ((|Algebra.norm ℚ (Matrix.of y).det| : ℚ) : ℝ) = 0 := by
      rw [← habs, h, abs_zero]
    rw [Rat.cast_eq_zero, abs_eq_zero, Algebra.norm_eq_zero_iff] at h'
    exact hdetY h'
  set Te := T.equivOfDetNeZero hdet0 with hTe
  set b := b'.map Te with hb
  have hbq : ∀ i k, b ⟨i, k⟩ = fun j ↦ mixedEmbedding K (a i k * y i j) := by
    intro i k
    funext j
    rw [hb, Basis.map_apply, hb', Pi.basis_apply, hTe]
    change (Matrix.toLin' A) (Pi.single i (bI i k)) j = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single, hbI, hA]
    simp [mul_comm]
  
  have hZ : Λ.restrictScalars ℤ = Submodule.span ℤ
      (Set.range fun q : (_ : ι) × Fin (finrank ℚ K) ↦ a q.1 q.2 • y q.1) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar x).1 hx
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ k, n k • a i k = (c i : K) := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2
          ((FractionalIdeal.mem_coeIdeal _).2 ⟨c i, hc i, rfl⟩))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.1 q.2, ?_⟩
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      refine (hchar _).2 ⟨Pi.single q.1 (ca q.1 q.2), fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i q.1 with rfl | hne
        · simpa using hcaJ _ _
        · simp [Pi.single_eq_of_ne hne]
      · rw [Finset.sum_eq_single q.1]
        · simp [hca]
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
  have hL : Λ.mixedImage = Submodule.span ℤ (Set.range b) := by
    rw [mixedImage, hZ, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
  refine ⟨b, hL, ?_⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)]
  have hfd : ZSpan.fundamentalDomain b = T '' ZSpan.fundamentalDomain b' := by
    rw [hb, ← ZSpan.map_fundamentalDomain]
    rfl
  have hO : volume (ZSpan.fundamentalDomain (latticeBasis K))
      = ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (fundamentalDomain_integerLattice K), measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [measureReal_def, hfd, Measure.addHaar_image_linearMap, hb', fundamentalDomain_pi_basis,
    volume_pi_pi]
  simp_rw [hvol, hO]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_prod, habs]
  simp_rw [ENNReal.toReal_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · rw [ENNReal.toReal_ofReal (ZLattice.covolume_pos _ volume).le]

omit [Fintype ι] in
 
theorem discreteTopology_mixedImage [Finite ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) : DiscreteTopology Λ.mixedImage := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  rw [hL]
  infer_instance

open scoped Classical in
 
theorem isZLattice_mixedImage (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) [DiscreteTopology Λ.mixedImage] :
    IsZLattice ℝ Λ.mixedImage := by
  classical
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  constructor
  rw [hL]
  exact ZSpan.span_top b

 
private theorem bp205_det_le_and_exists [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (y : ι → ι → K)
    (J : ι → Ideal (𝓞 K))
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i)
    {m : ι → ℕ} (g : ∀ i, Fin (m i) → 𝓞 K) (hg : ∀ i, Ideal.span (Set.range (g i)) = J i)
    (hgne : ∀ i, Nonempty (Fin (m i))) (v : FinitePlace K) :
    (∀ x : ι → ι → K, (∀ k, x k ∈ Λ) →
      v (Matrix.of x).det ≤ v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K)) ∧
    ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧
      v (Matrix.of x).det = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
  classical
  have hbdd : ∀ i, BddAbove (Set.range fun k ↦ v (g i k : K)) := fun i ↦
    (Set.finite_range _).bddAbove
  have hM0 : ∀ i, 0 ≤ ⨆ k, v (g i k : K) := fun i ↦ Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · choose c hc hcx using fun k ↦ (hchar (x k)).1 (hx k)
    have hmat : Matrix.of x = Matrix.of (fun k i ↦ (c k i : K)) * Matrix.of y := by
      ext k j
      rw [Matrix.mul_apply, Matrix.of_apply, hcx k, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [hmat, Matrix.det_mul, map_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    rw [Matrix.det_apply]
    refine FinitePlace.apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hM0 i) fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : v ((σ.sign : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul, map_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
    rw [Matrix.of_apply]
    exact FinitePlace.apply_le_iSup_of_mem_span v (g i) (by rw [hg i]; exact hc (σ i) i)
  · have hk : ∀ i, ∃ k, v (g i k : K) = ⨆ k, v (g i k : K) := fun i ↦
      exists_eq_ciSup_of_finite
    choose k hk using hk
    refine ⟨fun i ↦ (g i (k i) : K) • y i, fun i ↦ (hchar _).2 ⟨Pi.single i (g i (k i)),
      fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · rw [Pi.single_eq_same, ← hg j]
        exact Ideal.subset_span ⟨k j, rfl⟩
      · rw [Pi.single_eq_of_ne hne]
        exact (J j).zero_mem
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    · have hmat : Matrix.of (fun i ↦ (g i (k i) : K) • y i)
          = Matrix.diagonal (fun i ↦ (g i (k i) : K)) * Matrix.of y := by
        ext i j
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ hk i

open scoped Classical in



 
theorem covolume_mixedImage [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) {B : FinitePlace K → ℝ}
    (hle : ∀ (v : FinitePlace K) (x : ι → ι → K), (∀ k, x k ∈ Λ) → v (Matrix.of x).det ≤ B v)
    (hex : ∀ v : FinitePlace K, ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧ v (Matrix.of x).det = B v) :
    ZLattice.covolume Λ.mixedImage =
      (∏ᶠ v, B v)⁻¹ * ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, hcov⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  have hgen : ∀ i, ∃ (m : ℕ) (g : Fin m → 𝓞 K), Ideal.span (Set.range g) = J i := fun i ↦
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (J i))
  choose m g hg using hgen
  have hgne : ∀ i, g i ≠ 0 := by
    intro i h
    apply hJ i
    rw [← hg i, h]
    simp
  have hgne' : ∀ i, Nonempty (Fin (m i)) := fun i ↦ by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hgne i (baysFunext fun k ↦ (IsEmpty.false k).elim)
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
  have hB : ∀ v : FinitePlace K, B v = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
    intro v
    obtain ⟨hdle, x', hx', hx'v⟩ := bp205_det_le_and_exists Λ y J hchar g hg hgne' v
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hxv⟩ := hex v
      rw [← hxv]
      exact hdle x hx
    · rw [← hx'v]
      exact hle v x' hx'
  have hsupp : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ k, v (g i k : K) := by
    intro i
    have hne : (fun k ↦ (g i k : K)) ≠ 0 := by
      intro h
      apply hgne i
      funext k
      have := congrFun h k
      simpa using this
    exact FinitePlace.hasFiniteMulSupport_iSup hne
  rw [hL, hcov, finprod_congr hB, finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hdetY)
    (Function.HasFiniteMulSupport.prod hsupp _), FinitePlace.prod_eq_inv_abs_norm hdetY,
    finprod_prod_comm _ _ fun i _ ↦ hsupp i]
  have hN : ∀ i, ∏ᶠ v : FinitePlace K, ⨆ k, v (g i k : K) = ((Ideal.absNorm (J i) : ℝ))⁻¹ := by
    intro i
    have hex' : ∃ k, g i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hgne i (baysFunext h)
    rw [FinitePlace.finprod_iSup_eq_inv_absNorm hex', hg i]
  simp_rw [hN]
  push_cast
  rw [Finset.prod_inv_distrib, ← mul_inv, inv_inv]

end Submodule
end
end BaysSec_205
