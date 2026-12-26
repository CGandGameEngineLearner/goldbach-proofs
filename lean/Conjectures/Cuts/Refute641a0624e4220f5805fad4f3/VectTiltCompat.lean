import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFreeCoh
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFilA
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFil
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKN1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFlagBridge
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltSub

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltCompat

open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFree
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFlagBridge
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltSub

/-! ### Helper lemmas for family degrees on subspaces and quotients -/

private lemma deg_restrictRFil_sub {n : Type 0} [Fintype n] [DecidableEq n]
    (F : RFil n) (U : Submodule ℝ (n → ℝ)) (W' : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) :
    (restrictRFil F U).deg W' =
      F.deg ((W'.map (subEquiv U).symm.toLinearMap).map U.subtype) := by
  let W : Submodule ℝ (n → ℝ) := (W'.map (subEquiv U).symm.toLinearMap).map U.subtype
  have hW_le : W ≤ U := Submodule.map_subtype_le U _
  let eInc : (Fin (Module.finrank ℝ U) → ℝ) →ₗ[ℝ] (n → ℝ) :=
    U.subtype.comp (subEquiv U).symm.toLinearMap
  have heInc_inj : Function.Injective eInc :=
    Submodule.subtype_injective U |>.comp (subEquiv U).symm.injective
  have hW_eq : W = W'.map eInc := by
    dsimp [W, eInc]; rw [Submodule.map_comp]
  rw [(rfil_deg_eq_integral (restrictRFil F U) W').2, (rfil_deg_eq_integral F W).2]
  congr 1; funext t
  dsimp only [rfilIntegrand]
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ W' := by
    rw [hW_eq]; exact (Submodule.equivMapOfInjective eInc heInc_inj W').finrank_eq.symm
  have hinf_eq : (W' ⊓ (restrictRFil F U).sub t).map eInc = W ⊓ F.sub t := by
    rw [Submodule.map_inf eInc heInc_inj, ← hW_eq, restrictRFil_sub]
    have hsub : (((U ⊓ F.sub t).comap U.subtype).map (subEquiv U).toLinearMap).map eInc = U ⊓ F.sub t := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eInc,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa using hu
      · intro hx
        exact ⟨subEquiv U ⟨x, hx.1⟩, ⟨⟨x, hx.1⟩, hx, rfl⟩, by simp⟩
    rw [hsub, ← inf_assoc, inf_eq_left.mpr hW_le]
  have hdim_inf : Module.finrank ℝ (W ⊓ F.sub t : Submodule ℝ (n → ℝ)) =
      Module.finrank ℝ (W' ⊓ (restrictRFil F U).sub t :
        Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) := by
    rw [← hinf_eq]; exact (Submodule.equivMapOfInjective eInc heInc_inj _).finrank_eq.symm
  rw [hdimW, hdim_inf]

private lemma famDeg_bot {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ} (F : Fin r → RFil n) :
    famDeg F ⊥ = 0 := by
  simp [famDeg, RFil.deg_bot]

private lemma famDeg_supermod {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    (F : Fin r → RFil n) (U V : Submodule ℝ (n → ℝ)) :
    famDeg F U + famDeg F V ≤ famDeg F (U ⊓ V) + famDeg F (U ⊔ V) := by
  unfold famDeg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => rfil_deg_supermod (F i) U V

private lemma famDeg_le_restrict_add_quot {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    (F : Fin r → RFil n) (U W : Submodule ℝ (n → ℝ)) :
    famDeg F W ≤
      famDeg (fun i => restrictRFil (F i) U) (((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap) +
      famDeg (fun i => quotRFil (F i) U) ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) := by
  unfold famDeg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => deg_le_restrict_add_quot (F i) U W

private lemma famDeg_eq_of_le {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    (F : Fin r → RFil n) {U W : Submodule ℝ (n → ℝ)} (hUW : U ≤ W) :
    famDeg F W = famDeg F U +
      famDeg (fun i => quotRFil (F i) U) ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) := by
  unfold famDeg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => deg_eq_of_le (F i) hUW

private lemma famDeg_tensor_box {n m : Type 0} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {r : ℕ} (F : Fin r → RFil n) (G : Fin r → RFil m)
    (U : Submodule ℝ (n → ℝ)) (V : Submodule ℝ (m → ℝ)) :
    famDeg (fun i => (F i).tensor (G i)) (boxSub U V) =
      famDeg F U * (Module.finrank ℝ V : ℝ) + (Module.finrank ℝ U : ℝ) * famDeg G V := by
  unfold famDeg
  simp_rw [deg_tensor_box, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma finrank_comap_mkQ {n : Type 0} [Fintype n] [DecidableEq n]
    (U : Submodule ℝ (n → ℝ)) (Q : Submodule ℝ (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ)) :
    let W := (Q.map (quotEquiv U).symm.toLinearMap).comap (Submodule.mkQ U)
    U ≤ W ∧
    (W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap = Q ∧
    Module.finrank ℝ W = Module.finrank ℝ U + Module.finrank ℝ Q := by
  intro W
  have hUW : U ≤ W := by
    intro u hu
    change Submodule.mkQ U u ∈ Q.map (quotEquiv U).symm.toLinearMap
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu]
    exact Submodule.zero_mem _
  have hmapQ : (W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap = Q := by
    have h1 : W.map (Submodule.mkQ U) = Q.map (quotEquiv U).symm.toLinearMap :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U) _
    rw [h1]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
      rw [LinearEquiv.apply_symm_apply] at hv
      rwa [← hv]
    · intro hv
      exact ⟨(quotEquiv U).symm v, ⟨v, hv, rfl⟩, by simp⟩
  have hdim : Module.finrank ℝ W = Module.finrank ℝ U + Module.finrank ℝ Q := by
    have hsplit := finrank_sub_add_quot U W
    rw [hmapQ] at hsplit
    have hWU : Module.finrank ℝ (((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap) =
        Module.finrank ℝ U := by
      rw [inf_eq_right.mpr hUW]
      have htop : (U.comap U.subtype).map (subEquiv U).toLinearMap = ⊤ := by
        ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Submodule.mem_top, iff_true]
        exact ⟨(subEquiv U).symm v, ((subEquiv U).symm v).2, by simp⟩
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    rw [hWU] at hsplit; exact hsplit
  exact ⟨hUW, hmapQ, hdim⟩

/-! ### Harder-Narasimhan decomposition and tensor call identity -/

structure HNDecomp {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ} (F : Fin r → RFil n) where
  p : ℕ
  V : Fin (p + 1) → Submodule ℝ (n → ℝ)
  μ : Fin p → ℝ
  V_bot : V ⟨0, Nat.zero_lt_succ p⟩ = ⊥
  V_top : V ⟨p, Nat.lt_succ_self p⟩ = ⊤
  V_mono : Monotone V
  dim_pos : ∀ j : Fin p,
    Module.finrank ℝ (V ⟨j.1, by omega⟩) < Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩)
  μ_strictAnti : StrictAnti μ
  deg_step : ∀ j : Fin p,
    famDeg F (V ⟨j.1 + 1, by omega⟩) - famDeg F (V ⟨j.1, by omega⟩) =
      ((Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩) : ℕ) : ℝ) * μ j
  upper_single : ∀ (U : Submodule ℝ (n → ℝ)) (t : ℝ),
    famDeg F U - t * (Module.finrank ℝ U : ℝ) ≤
      (finSLaw (fun j : Fin p =>
        Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩)) μ).call t
  upper_from_ss : ∀ {d : ℕ} (H : Fin r → RFil (Fin d)) (ν : ℝ), FamSemistable H ν →
    ∀ (Z : Submodule ℝ ((Fin d × n) → ℝ)) (t : ℝ),
      famDeg (fun i => (H i).tensor (F i)) Z - t * (Module.finrank ℝ Z : ℝ) ≤
        (((d : ℝ≥0) • SLaw.dirac ν) *
          finSLaw (fun j : Fin p =>
            Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩)) μ).call t
  upper_tensor : ∀ {m : Type 0} [Fintype m] [DecidableEq m] (G : Fin r → RFil m) (σG : SLaw),
    (∀ {d : ℕ} (H : Fin r → RFil (Fin d)) (ν : ℝ), FamSemistable H ν →
      ∀ (Z : Submodule ℝ ((Fin d × m) → ℝ)) (t : ℝ),
        famDeg (fun i => (H i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ) ≤
          (((d : ℝ≥0) • SLaw.dirac ν) * σG).call t) →
    ∀ (Z : Submodule ℝ ((n × m) → ℝ)) (t : ℝ),
      famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ) ≤
        ((finSLaw (fun j : Fin p =>
          Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩)) μ) * σG).call t

def HNDecomp.weights {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ} {F : Fin r → RFil n}
    (H : HNDecomp F) : Fin H.p → ℕ :=
  fun j => Module.finrank ℝ (H.V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (H.V ⟨j.1, by omega⟩)

def HNDecomp.law {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ} {F : Fin r → RFil n}
    (H : HNDecomp F) : SLaw :=
  finSLaw H.weights H.μ

private lemma finrank_V_eq_sum {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    {F : Fin r → RFil n} (H : HNDecomp F) (k : ℕ) (hk : k ≤ H.p) :
    Module.finrank ℝ (H.V ⟨k, by omega⟩) =
      ∑ j : Fin H.p, if j.1 < k then H.weights j else 0 := by
  induction k with
  | zero =>
    rw [H.V_bot]; simp
  | succ k ih =>
    have hlt : Module.finrank ℝ (H.V ⟨k, by omega⟩) < Module.finrank ℝ (H.V ⟨k + 1, by omega⟩) :=
      H.dim_pos ⟨k, by omega⟩
    have hih := ih (by omega)
    have hsum : (∑ j : Fin H.p, if j.1 < k + 1 then H.weights j else 0) =
        (∑ j : Fin H.p, if j.1 < k then H.weights j else 0) + H.weights ⟨k, by omega⟩ := by
      have hsplit : ∀ j : Fin H.p, (if j.1 < k + 1 then H.weights j else 0) =
          (if j.1 < k then H.weights j else 0) + (if j = ⟨k, by omega⟩ then H.weights j else 0) := by
        intro j
        by_cases h1 : j.1 < k
        · have hne : j ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, show j.1 < k + 1 by omega, hne]
        · by_cases h2 : j.1 = k
          · have heq : j = ⟨k, by omega⟩ := Fin.ext h2
            simp [h1, show j.1 < k + 1 by omega, heq]
          · have hne : j ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            simp [h1, show ¬ j.1 < k + 1 by omega, hne]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1; simp
    have hw : H.weights ⟨k, by omega⟩ =
        Module.finrank ℝ (H.V ⟨k + 1, by omega⟩) - Module.finrank ℝ (H.V ⟨k, by omega⟩) := rfl
    rw [hsum, ← hih, hw]; omega

private lemma famDeg_V_eq_sum {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    {F : Fin r → RFil n} (H : HNDecomp F) (k : ℕ) (hk : k ≤ H.p) :
    famDeg F (H.V ⟨k, by omega⟩) =
      ∑ j : Fin H.p, if j.1 < k then (H.weights j : ℝ) * H.μ j else 0 := by
  induction k with
  | zero =>
    rw [H.V_bot, famDeg_bot]; simp
  | succ k ih =>
    have hih := ih (by omega)
    have hstep : famDeg F (H.V ⟨k + 1, by omega⟩) - famDeg F (H.V ⟨k, by omega⟩) =
        (H.weights ⟨k, by omega⟩ : ℝ) * H.μ ⟨k, by omega⟩ := H.deg_step ⟨k, by omega⟩
    have hsum : (∑ j : Fin H.p, if j.1 < k + 1 then (H.weights j : ℝ) * H.μ j else 0) =
        (∑ j : Fin H.p, if j.1 < k then (H.weights j : ℝ) * H.μ j else 0) +
          (H.weights ⟨k, by omega⟩ : ℝ) * H.μ ⟨k, by omega⟩ := by
      have hsplit : ∀ j : Fin H.p,
          (if j.1 < k + 1 then (H.weights j : ℝ) * H.μ j else 0) =
          (if j.1 < k then (H.weights j : ℝ) * H.μ j else 0) +
          (if j = ⟨k, by omega⟩ then (H.weights j : ℝ) * H.μ j else 0) := by
        intro j
        by_cases h1 : j.1 < k
        · have hne : j ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, show j.1 < k + 1 by omega, hne]
        · by_cases h2 : j.1 = k
          · have heq : j = ⟨k, by omega⟩ := Fin.ext h2
            simp [h1, show j.1 < k + 1 by omega, heq]
          · have hne : j ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            simp [h1, show ¬ j.1 < k + 1 by omega, hne]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1; simp
    rw [hsum, ← hih]; linarith

/-- Existence of the Harder-Narasimhan decomposition by strong induction on dimension. -/
lemma exists_hn_of_card : ∀ (N : ℕ) {n : Type 0} [Fintype n] [DecidableEq n],
    Fintype.card n = N → ∀ {r : ℕ} (F : Fin r → RFil n), Nonempty (HNDecomp F) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n _ _ hcard r F
    classical
    by_cases hN0 : N = 0
    · subst hN0
      haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨{
        p := 0
        V := fun _ => ⊥
        μ := Fin.elim0
        V_bot := rfl
        V_top := Subsingleton.elim _ _
        V_mono := fun _ _ _ => le_rfl
        dim_pos := fun j => j.elim0
        μ_strictAnti := fun j => j.elim0
        deg_step := fun j => j.elim0
        upper_single := fun U t => by
          have hU : U = ⊥ := Subsingleton.elim _ _
          rw [hU, famDeg_bot, finrank_bot, Nat.cast_zero, mul_zero, sub_zero, finSLaw_call]
          simp
        upper_from_ss := fun {d} H ν _ Z t => by
          haveI : IsEmpty (Fin d × n) := inferInstance
          have hZ : Z = ⊥ := Subsingleton.elim _ _
          rw [hZ, famDeg_bot, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
          have h0 : finSLaw (fun j : Fin 0 => Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ)) -
              Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ))) Fin.elim0 = 0 := by
            simp [finSLaw]
          rw [h0, mul_zero, slaw_call_zero]
        upper_tensor := fun {m} _ _ G σG _ Z t => by
          haveI : IsEmpty (n × m) := inferInstance
          have hZ : Z = ⊥ := Subsingleton.elim _ _
          rw [hZ, famDeg_bot, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
          have h0 : finSLaw (fun j : Fin 0 => Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ)) -
              Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ))) Fin.elim0 = 0 := by
            simp [finSLaw]
          rw [h0, zero_mul, slaw_call_zero]
      }⟩
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
      have hcard_pos : 0 < Fintype.card n := by omega
      -- Step 1: Finiteness of slope values {famDeg F U / finrank U | U ≠ ⊥}
      let slopeVal : Submodule ℝ (n → ℝ) → ℝ := fun U => famDeg F U / (Module.finrank ℝ U : ℝ)
      let KeyTy := Fin (Fintype.card n + 1) × (Fin r → Fin (Fintype.card n - 1) → Fin (Fintype.card n + 1))
      let keyOf : Submodule ℝ (n → ℝ) → KeyTy := fun U =>
        (⟨Module.finrank ℝ U, by have := Submodule.finrank_le U; rw [Module.finrank_pi] at this; omega⟩,
         fun i k => ⟨Module.finrank ℝ (U ⊓ (F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ)),
           by have := Submodule.finrank_le (U ⊓ (F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))
              rw [Module.finrank_pi] at this; omega⟩)
      let valOf : KeyTy → ℝ := fun p =>
        (∑ i : Fin r, ((F i).wt ⟨0, hcard_pos⟩ * (p.1.1 : ℝ) +
          ∑ k : Fin (Fintype.card n - 1),
            ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) * ((p.2 i k).1 : ℝ))) /
        (p.1.1 : ℝ)
      have hslope_eq : ∀ U : Submodule ℝ (n → ℝ), slopeVal U = valOf (keyOf U) := fun U => by
        dsimp [slopeVal, valOf, keyOf, famDeg]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold RFil.deg
        rw [dif_pos hcard_pos]
      have hfin_slopes : (slopeVal '' {U : Submodule ℝ (n → ℝ) | U ≠ ⊥}).Finite := by
        refine (Set.finite_range valOf).subset ?_
        rintro _ ⟨U, _, rfl⟩
        exact ⟨keyOf U, (hslope_eq U).symm⟩
      have htop_ne : (⊤ : Submodule ℝ (n → ℝ)) ≠ ⊥ := by
        intro h
        have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (n → ℝ)) = 0 := by rw [h, finrank_bot]
        rw [finrank_top, Module.finrank_pi] at h1; omega
      have hne_slopes : (hfin_slopes.toFinset).Nonempty :=
        ⟨slopeVal ⊤, hfin_slopes.mem_toFinset.mpr ⟨⊤, htop_ne, rfl⟩⟩
      let μ1 : ℝ := hfin_slopes.toFinset.max' hne_slopes
      have hμ1_ge : ∀ U : Submodule ℝ (n → ℝ), U ≠ ⊥ → slopeVal U ≤ μ1 := fun U hU =>
        Finset.le_max' _ _ (hfin_slopes.mem_toFinset.mpr ⟨U, hU, rfl⟩)
      have hμ1_deg : ∀ U : Submodule ℝ (n → ℝ), famDeg F U ≤ μ1 * (Module.finrank ℝ U : ℝ) := fun U => by
        by_cases hU : U = ⊥
        · rw [hU, famDeg_bot, finrank_bot]; simp
        · have hpos : (0 : ℝ) < (Module.finrank ℝ U : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hU))
          have hle := hμ1_ge U hU
          dsimp [slopeVal] at hle
          rwa [div_le_iff₀ hpos] at hle
      -- Step 2: Among U ≠ ⊥ attaining slopeVal U = μ1, choose U1 of maximal finrank d1!
      let Dset : Finset ℕ := (Finset.range (Fintype.card n + 1)).filter
        (fun d => ∃ U : Submodule ℝ (n → ℝ), U ≠ ⊥ ∧ Module.finrank ℝ U = d ∧ slopeVal U = μ1)
      have hDset_ne : Dset.Nonempty := by
        obtain ⟨U0, hU0_ne, hU0_eq⟩ := hfin_slopes.mem_toFinset.mp (Finset.max'_mem _ hne_slopes)
        refine ⟨Module.finrank ℝ U0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, U0, hU0_ne, rfl, hU0_eq⟩⟩
        have := Submodule.finrank_le U0; rw [Module.finrank_pi] at this; omega
      let d1 : ℕ := Dset.max' hDset_ne
      obtain ⟨U1, hU1_ne, hU1_dim, hU1_slope⟩ := (Finset.mem_filter.mp (Finset.max'_mem Dset hDset_ne)).2
      have hd1_pos : 0 < Module.finrank ℝ U1 := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hU1_ne)
      have hU1_deg : famDeg F U1 = μ1 * (Module.finrank ℝ U1 : ℝ) := by
        have hpos : (0 : ℝ) < (Module.finrank ℝ U1 : ℝ) := Nat.cast_pos.mpr hd1_pos
        dsimp [slopeVal] at hU1_slope
        exact (div_eq_iff hpos.ne').mp hU1_slope
      have hU1_strict : ∀ W : Submodule ℝ (n → ℝ), Module.finrank ℝ U1 < Module.finrank ℝ W →
          famDeg F W < μ1 * (Module.finrank ℝ W : ℝ) := by
        intro W hW_gt
        have hW_ne : W ≠ ⊥ := by
          intro h; rw [h, finrank_bot] at hW_gt; omega
        have hW_pos : (0 : ℝ) < (Module.finrank ℝ W : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle := hμ1_deg W
        refine lt_of_le_of_ne hle fun heq => ?_
        have hslopeW : slopeVal W = μ1 := (div_eq_iff hW_pos.ne').mpr heq
        have hmemD : Module.finrank ℝ W ∈ Dset :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have := Submodule.finrank_le W; rw [Module.finrank_pi] at this; omega), W, hW_ne, rfl, hslopeW⟩
        have hmax := Finset.le_max' Dset _ hmemD
        omega
      -- Step 3: Restrict F to U1 is FamSemistable of slope μ1!
      let FU1 : Fin r → RFil (Fin (Module.finrank ℝ U1)) := fun i => restrictRFil (F i) U1
      have hFU1_ss : FamSemistable FU1 μ1 := by
        refine ⟨?_, fun W' => ?_⟩
        · have htop : famDeg FU1 ⊤ = famDeg F U1 := by
            unfold famDeg; exact Finset.sum_congr rfl fun i _ => deg_restrictRFil_top (F i) U1
          rw [htop, hU1_deg, Fintype.card_fin]
        · let W := (W'.map (subEquiv U1).symm.toLinearMap).map U1.subtype
          have hdegW : famDeg FU1 W' = famDeg F W := by
            unfold famDeg; exact Finset.sum_congr rfl fun i _ => deg_restrictRFil_sub (F i) U1 W'
          have hdimW : Module.finrank ℝ W = Module.finrank ℝ W' := by
            dsimp [W]
            rw [(Submodule.equivMapOfInjective U1.subtype (Submodule.subtype_injective U1) _).finrank_eq.symm,
                (Submodule.equivMapOfInjective (subEquiv U1).symm.toLinearMap (subEquiv U1).symm.injective _).finrank_eq.symm]
          rw [hdegW, ← hdimW]
          exact hμ1_deg W
      -- Step 4: Quotient F by U1 has strictly smaller dimension dQ < N and every nonzero subspace has slope < μ1!
      let dQ := Module.finrank ℝ ((n → ℝ) ⧸ U1)
      have hdQ_lt : dQ < N := by
        have h1 := Submodule.finrank_quotient_add_finrank U1
        rw [Module.finrank_pi, hcard] at h1
        omega
      let FQ : Fin r → RFil (Fin dQ) := fun i => quotRFil (F i) U1
      have hFQ_lt : ∀ Q : Submodule ℝ (Fin dQ → ℝ), Q ≠ ⊥ →
          famDeg FQ Q < μ1 * (Module.finrank ℝ Q : ℝ) := by
        intro Q hQ_ne
        have hQ_pos : 0 < Module.finrank ℝ Q := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hQ_ne)
        let W := (Q.map (quotEquiv U1).symm.toLinearMap).comap (Submodule.mkQ U1)
        obtain ⟨hUW, hmapQ, hdimW⟩ := finrank_comap_mkQ U1 Q
        have hdimW' : Module.finrank ℝ W = Module.finrank ℝ U1 + Module.finrank ℝ Q := hdimW
        have hdegW : famDeg F W = famDeg F U1 + famDeg FQ Q := by
          have := famDeg_eq_of_le F hUW
          rwa [hmapQ] at this
        have hlt := hU1_strict W (by omega)
        have hdimWR : (Module.finrank ℝ W : ℝ) = (Module.finrank ℝ U1 : ℝ) + (Module.finrank ℝ Q : ℝ) := by
          exact_mod_cast hdimW'
        rw [hdimWR, mul_add] at hlt
        linarith
      -- Step 5: Apply strong IH to FQ on Fin dQ!
      obtain ⟨HQ⟩ := ih dQ hdQ_lt (Fintype.card_fin dQ) FQ
      have hμQ_lt : ∀ j : Fin HQ.p, HQ.μ j < μ1 := by
        intro j
        have hHQp : 0 < HQ.p := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        have h0lt : HQ.μ ⟨0, hHQp⟩ < μ1 := by
          have hdim1 : 0 < Module.finrank ℝ (HQ.V ⟨1, by omega⟩) := by
            have := HQ.dim_pos ⟨0, hHQp⟩; rw [HQ.V_bot, finrank_bot] at this; exact this
          have hne1 : HQ.V ⟨1, by omega⟩ ≠ ⊥ := by
            intro h; rw [h, finrank_bot] at hdim1; omega
          have hdeg1 : famDeg FQ (HQ.V ⟨1, by omega⟩) =
              (Module.finrank ℝ (HQ.V ⟨1, by omega⟩) : ℝ) * HQ.μ ⟨0, hHQp⟩ := by
            have hst := HQ.deg_step ⟨0, hHQp⟩
            rw [HQ.V_bot, famDeg_bot, finrank_bot, Nat.sub_zero, sub_zero] at hst
            exact hst
          have hlt := hFQ_lt (HQ.V ⟨1, by omega⟩) hne1
          have hposR : (0 : ℝ) < (Module.finrank ℝ (HQ.V ⟨1, by omega⟩) : ℝ) := Nat.cast_pos.mpr hdim1
          nlinarith
        by_cases hj0 : j.1 = 0
        · have heq : j = ⟨0, hHQp⟩ := Fin.ext hj0
          rw [heq]; exact h0lt
        · exact (HQ.μ_strictAnti (Fin.lt_def.mpr (by dsimp; omega))).trans h0lt
      -- Assemble combined HN filtration of length p := HQ.p + 1!
      let V : Fin (HQ.p + 1 + 1) → Submodule ℝ (n → ℝ) := fun j =>
        if hj : j.1 = 0 then ⊥
        else ((HQ.V ⟨j.1 - 1, by omega⟩).map (quotEquiv U1).symm.toLinearMap).comap (Submodule.mkQ U1)
      let μ : Fin (HQ.p + 1) → ℝ := fun j =>
        if hj : j.1 = 0 then μ1 else HQ.μ ⟨j.1 - 1, by omega⟩
      have hV_zero : V ⟨0, Nat.zero_lt_succ _⟩ = ⊥ := by simp [V]
      have hV_succ : ∀ j : Fin (HQ.p + 1),
          V ⟨j.1 + 1, by omega⟩ =
            ((HQ.V j).map (quotEquiv U1).symm.toLinearMap).comap (Submodule.mkQ U1) := fun j => by
        simp [V]
      have hV_one : V ⟨1, by omega⟩ = U1 := by
        rw [hV_succ ⟨0, Nat.zero_lt_succ _⟩, HQ.V_bot, Submodule.map_bot]
        ext x; simp
      have hV_top : V ⟨HQ.p + 1, Nat.lt_succ_self _⟩ = ⊤ := by
        rw [hV_succ ⟨HQ.p, Nat.lt_succ_self _⟩, HQ.V_top]
        ext x; simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
        exact ⟨quotEquiv U1 (Submodule.mkQ U1 x), by simp⟩
      have hV_mono : Monotone V := by
        intro j1 j2 hle
        by_cases h1 : j1.1 = 0
        · have heq : j1 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
          rw [heq, hV_zero]; exact bot_le
        · have h2 : j2.1 ≠ 0 := by omega
          have hj1 : j1 = ⟨(j1.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hj2 : j2 = ⟨(j2.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj1, hj2, hV_succ ⟨j1.1 - 1, by omega⟩, hV_succ ⟨j2.1 - 1, by omega⟩]
          exact Submodule.comap_mono (Submodule.map_mono (HQ.V_mono (Fin.le_def.mpr (by dsimp; omega))))
      have hdim_V_succ : ∀ j : Fin (HQ.p + 1),
          Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) =
            Module.finrank ℝ U1 + Module.finrank ℝ (HQ.V j) := fun j => by
        rw [hV_succ j]
        exact (finrank_comap_mkQ U1 (HQ.V j)).2.2
      have hdim_pos : ∀ j : Fin (HQ.p + 1),
          Module.finrank ℝ (V ⟨j.1, by omega⟩) < Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) := by
        intro j
        by_cases hj0 : j.1 = 0
        · have h1 : (⟨j.1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hV_zero, hV_one, finrank_bot]; exact hd1_pos
        · have h1 : (⟨j.1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨((j.1 - 1) + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hdim_V_succ ⟨j.1 - 1, by omega⟩, hdim_V_succ ⟨(j.1 - 1) + 1, by omega⟩]
          have hlt : Module.finrank ℝ (HQ.V ⟨j.1 - 1, by omega⟩) <
              Module.finrank ℝ (HQ.V ⟨(j.1 - 1) + 1, by omega⟩) := HQ.dim_pos ⟨j.1 - 1, by omega⟩
          omega
      have hμ_anti : StrictAnti μ := by
        intro j1 j2 hlt
        dsimp [μ]
        by_cases h1 : j1.1 = 0
        · rw [dif_pos h1, dif_neg (by omega)]
          exact hμQ_lt ⟨j2.1 - 1, by omega⟩
        · rw [dif_neg h1, dif_neg (by omega)]
          exact HQ.μ_strictAnti (Fin.lt_def.mpr (by dsimp; omega))
      have hdeg_step : ∀ j : Fin (HQ.p + 1),
          famDeg F (V ⟨j.1 + 1, by omega⟩) - famDeg F (V ⟨j.1, by omega⟩) =
            ((Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩) : ℕ) : ℝ) * μ j := by
        intro j
        by_cases hj0 : j.1 = 0
        · have h1 : (⟨j.1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hV_zero, hV_one, famDeg_bot, finrank_bot, Nat.sub_zero, sub_zero]
          dsimp [μ]; rw [dif_pos hj0, hU1_deg]; ring
        · have h1 : (⟨j.1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (HQ.p + 1 + 1)) = ⟨((j.1 - 1) + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hdim_V_succ ⟨j.1 - 1, by omega⟩, hdim_V_succ ⟨(j.1 - 1) + 1, by omega⟩,
              Nat.add_sub_add_left]
          obtain ⟨hUW1, hmap1, _⟩ := finrank_comap_mkQ U1 (HQ.V ⟨j.1 - 1, by omega⟩)
          obtain ⟨hUW2, hmap2, _⟩ := finrank_comap_mkQ U1 (HQ.V ⟨(j.1 - 1) + 1, by omega⟩)
          have hdeg1 : famDeg F (V ⟨(j.1 - 1) + 1, by omega⟩) =
              famDeg F U1 + famDeg FQ (HQ.V ⟨j.1 - 1, by omega⟩) := by
            rw [hV_succ ⟨j.1 - 1, by omega⟩]; have := famDeg_eq_of_le F hUW1; rwa [hmap1] at this
          have hdeg2 : famDeg F (V ⟨((j.1 - 1) + 1) + 1, by omega⟩) =
              famDeg F U1 + famDeg FQ (HQ.V ⟨(j.1 - 1) + 1, by omega⟩) := by
            rw [hV_succ ⟨(j.1 - 1) + 1, by omega⟩]; have := famDeg_eq_of_le F hUW2; rwa [hmap2] at this
          rw [hdeg1, hdeg2, add_sub_add_left_eq_sub]
          dsimp [μ]; rw [dif_neg hj0]
          exact HQ.deg_step ⟨j.1 - 1, by omega⟩
      -- Law decomposition: finSLaw (weights) μ = (finrank U1 • dirac μ1) + HQ.law!
      have hlaw_eq : finSLaw (fun j : Fin (HQ.p + 1) =>
          Module.finrank ℝ (V ⟨j.1 + 1, by omega⟩) - Module.finrank ℝ (V ⟨j.1, by omega⟩)) μ =
          ((Module.finrank ℝ U1 : ℝ≥0) • SLaw.dirac μ1) + HQ.law := by
        unfold finSLaw HNDecomp.law HNDecomp.weights
        rw [Fin.sum_univ_succ]
        congr 1
        · dsimp only
          have h1 : V ⟨(0 : Fin (HQ.p + 1)).1, by omega⟩ = ⊥ := hV_zero
          have h2 : V ⟨(0 : Fin (HQ.p + 1)).1 + 1, by omega⟩ = U1 := hV_one
          rw [h1, h2, finrank_bot, Nat.sub_zero]
          simp [μ]
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          have h1 : Module.finrank ℝ (V ⟨(j.succ).1, by omega⟩) =
              Module.finrank ℝ U1 + Module.finrank ℝ (HQ.V ⟨j.1, by omega⟩) := hdim_V_succ ⟨j.1, by omega⟩
          have h2 : Module.finrank ℝ (V ⟨(j.succ).1 + 1, by omega⟩) =
              Module.finrank ℝ U1 + Module.finrank ℝ (HQ.V ⟨j.1 + 1, by omega⟩) := hdim_V_succ ⟨j.1 + 1, by omega⟩
          rw [h1, h2, Nat.add_sub_add_left]
          have hμs : μ j.succ = HQ.μ j := by simp [μ]
          rw [hμs]
      refine ⟨{
        p := HQ.p + 1
        V := V
        μ := μ
        V_bot := hV_zero
        V_top := hV_top
        V_mono := hV_mono
        dim_pos := hdim_pos
        μ_strictAnti := hμ_anti
        deg_step := hdeg_step
        upper_single := fun U t => by
          rw [hlaw_eq, slaw_call_add, slaw_call_smul, slaw_call_dirac]
          let WU := ((U ⊓ U1).comap U1.subtype).map (subEquiv U1).toLinearMap
          let WQ := (U.map (Submodule.mkQ U1)).map (quotEquiv U1).toLinearMap
          have hdeg : famDeg F U ≤ famDeg FU1 WU + famDeg FQ WQ := famDeg_le_restrict_add_quot F U1 U
          have hdim := finrank_sub_add_quot U1 U
          have hdimR : (Module.finrank ℝ U : ℝ) = (Module.finrank ℝ WU : ℝ) + (Module.finrank ℝ WQ : ℝ) := by
            exact_mod_cast hdim
          have hdim_t : t * (Module.finrank ℝ U : ℝ) =
              t * (Module.finrank ℝ WU : ℝ) + t * (Module.finrank ℝ WQ : ℝ) := by
            linear_combination t * hdimR
          have hWU_le : famDeg FU1 WU - t * (Module.finrank ℝ WU : ℝ) ≤
              (Module.finrank ℝ U1 : ℝ) * max (μ1 - t) 0 := by
            have hss := hFU1_ss.2 WU
            have hdim_le : (Module.finrank ℝ WU : ℝ) ≤ (Module.finrank ℝ U1 : ℝ) := by
              have h := Submodule.finrank_le WU
              rw [Module.finrank_pi, Fintype.card_fin] at h; exact_mod_cast h
            calc famDeg FU1 WU - t * (Module.finrank ℝ WU : ℝ)
                ≤ (μ1 - t) * (Module.finrank ℝ WU : ℝ) := by linarith
              _ ≤ max (μ1 - t) 0 * (Module.finrank ℝ WU : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
              _ ≤ max (μ1 - t) 0 * (Module.finrank ℝ U1 : ℝ) :=
                  mul_le_mul_of_nonneg_left hdim_le (le_max_right _ _)
              _ = (Module.finrank ℝ U1 : ℝ) * max (μ1 - t) 0 := mul_comm _ _
          have hWQ_le : famDeg FQ WQ - t * (Module.finrank ℝ WQ : ℝ) ≤ HQ.law.call t :=
            HQ.upper_single WQ t
          simp only [NNReal.coe_natCast]
          linarith
        upper_from_ss := fun {d} H ν hH_ss Z t => by
          rw [hlaw_eq, mul_add, slaw_call_add]
          obtain ⟨Z1, Z2, hdimZ, hdegZ⟩ := deg_tensor_splitRight U1 Z
          have hfam : famDeg (fun i => (H i).tensor (F i)) Z ≤
              famDeg (fun i => (H i).tensor (FU1 i)) Z1 +
              famDeg (fun i => (H i).tensor (FQ i)) Z2 := by
            unfold famDeg; rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => hdegZ (H i) (F i)
          have hdimZR : (Module.finrank ℝ Z : ℝ) = (Module.finrank ℝ Z1 : ℝ) + (Module.finrank ℝ Z2 : ℝ) := by
            exact_mod_cast hdimZ
          have hdim_t : t * (Module.finrank ℝ Z : ℝ) =
              t * (Module.finrank ℝ Z1 : ℝ) + t * (Module.finrank ℝ Z2 : ℝ) := by
            linear_combination t * hdimZR
          have hZ1_ss := TotaroKempfNess.semistable_tensor H FU1 hH_ss hFU1_ss
          have hZ1_le : famDeg (fun i => (H i).tensor (FU1 i)) Z1 - t * (Module.finrank ℝ Z1 : ℝ) ≤
              (((d : ℝ≥0) • SLaw.dirac ν) * ((Module.finrank ℝ U1 : ℝ≥0) • SLaw.dirac μ1)).call t := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, slaw_dirac_mul, slaw_call_smul, slaw_call_dirac]
            simp only [NNReal.coe_mul, NNReal.coe_natCast]
            have hle1 := hZ1_ss.2 Z1
            have hdim1 : (Module.finrank ℝ Z1 : ℝ) ≤ (d : ℝ) * (Module.finrank ℝ U1 : ℝ) := by
              have h := Submodule.finrank_le Z1
              rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
              exact_mod_cast h
            calc famDeg (fun i => (H i).tensor (FU1 i)) Z1 - t * (Module.finrank ℝ Z1 : ℝ)
                ≤ (ν + μ1 - t) * (Module.finrank ℝ Z1 : ℝ) := by linarith
              _ ≤ max (ν + μ1 - t) 0 * (Module.finrank ℝ Z1 : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
              _ ≤ max (ν + μ1 - t) 0 * ((d : ℝ) * (Module.finrank ℝ U1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdim1 (le_max_right _ _)
              _ = (d : ℝ) * (Module.finrank ℝ U1 : ℝ) * max (ν + μ1 - t) 0 := by ring
          have hZ2_le : famDeg (fun i => (H i).tensor (FQ i)) Z2 - t * (Module.finrank ℝ Z2 : ℝ) ≤
              (((d : ℝ≥0) • SLaw.dirac ν) * HQ.law).call t :=
            HQ.upper_from_ss H ν hH_ss Z2 t
          linarith
        upper_tensor := fun {m} _ _ G σG hG_ss Z t => by
          rw [hlaw_eq, add_mul, slaw_call_add]
          obtain ⟨Z1, Z2, hdimZ, hdegZ⟩ := deg_tensor_splitLeft U1 Z
          have hfam : famDeg (fun i => (F i).tensor (G i)) Z ≤
              famDeg (fun i => (FU1 i).tensor (G i)) Z1 +
              famDeg (fun i => (FQ i).tensor (G i)) Z2 := by
            unfold famDeg; rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => hdegZ (F i) (G i)
          have hdimZR : (Module.finrank ℝ Z : ℝ) = (Module.finrank ℝ Z1 : ℝ) + (Module.finrank ℝ Z2 : ℝ) := by
            exact_mod_cast hdimZ
          have hdim_t : t * (Module.finrank ℝ Z : ℝ) =
              t * (Module.finrank ℝ Z1 : ℝ) + t * (Module.finrank ℝ Z2 : ℝ) := by
            linear_combination t * hdimZR
          have hZ1_le := hG_ss FU1 μ1 hFU1_ss Z1 t
          have hZ2_le : famDeg (fun i => (FQ i).tensor (G i)) Z2 - t * (Module.finrank ℝ Z2 : ℝ) ≤
              (HQ.law * σG).call t :=
            HQ.upper_tensor G σG hG_ss Z2 t
          linarith
      }⟩

lemma exists_hn {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ} (F : Fin r → RFil n) :
    Nonempty (HNDecomp F) :=
  exists_hn_of_card (Fintype.card n) rfl F

/-! ### Single-space and tensor-product sSup identities -/

lemma hn_sSup_single {n : Type 0} [Fintype n] [DecidableEq n] {r : ℕ}
    {F : Fin r → RFil n} (H : HNDecomp F) (t : ℝ) :
    sSup ((fun U : Submodule ℝ (n → ℝ) => famDeg F U - t * (Module.finrank ℝ U : ℝ)) '' Set.univ) =
      H.law.call t := by
  classical
  have hne : ((fun U : Submodule ℝ (n → ℝ) => famDeg F U - t * (Module.finrank ℝ U : ℝ)) '' Set.univ).Nonempty :=
    ⟨_, ⊥, Set.mem_univ ⊥, rfl⟩
  have hbdd : BddAbove ((fun U : Submodule ℝ (n → ℝ) => famDeg F U - t * (Module.finrank ℝ U : ℝ)) '' Set.univ) :=
    ⟨H.law.call t, by rintro _ ⟨U, _, rfl⟩; exact H.upper_single U t⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨U, _, rfl⟩; exact H.upper_single U t)
  · -- Witness: V k where k = #{j | t < H.μ j}!
    let k := (Finset.univ.filter fun j : Fin H.p => t < H.μ j).card
    have hk_le : k ≤ H.p := (Finset.card_filter_le _ _).trans (by simp)
    have hlt_iff : ∀ j : Fin H.p, j.1 < k ↔ t < H.μ j := by
      intro j
      have hset : Finset.univ.filter (fun l : Fin H.p => t < H.μ l) =
          Finset.univ.filter (fun l : Fin H.p => l.1 < k) := by
        have hdown : ∀ a b : Fin H.p, b ≤ a → t < H.μ a → t < H.μ b := fun a b hba ha =>
          lt_of_lt_of_le ha (H.μ_strictAnti.antitone hba)
        by_contra hne_s
        by_cases hex : ∃ a : Fin H.p, k ≤ a.1 ∧ t < H.μ a
        · obtain ⟨a, ha_ge, ha_lt⟩ := hex
          have hsub : Finset.univ.filter (fun b : Fin H.p => b.1 ≤ k) ⊆
              Finset.univ.filter (fun b : Fin H.p => t < H.μ b) := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact hdown a b (Fin.le_def.mpr (hb.trans ha_ge)) ha_lt
          have hcle := Finset.card_le_card hsub
          have hk_lt : k < H.p := lt_of_le_of_lt ha_ge a.2
          have hc_eq : (Finset.univ.filter (fun b : Fin H.p => b.1 ≤ k)).card = k + 1 := by
            refine (Finset.card_bij
              (fun (b : Fin H.p) hb => (⟨b.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2⟩ : Fin (k + 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k + 1)) h))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                by ext; rfl⟩)).trans (Fintype.card_fin (k + 1))
          omega
        · push Not at hex
          have hsub : Finset.univ.filter (fun b : Fin H.p => t < H.μ b) ⊆
              Finset.univ.filter (fun b : Fin H.p => b.1 < k) := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            by_contra hge; push Not at hge; exact not_lt.mpr (hex b hge) hb
          have hc_eq : (Finset.univ.filter (fun b : Fin H.p => b.1 < k)).card = k := by
            refine (Finset.card_bij
              (fun (b : Fin H.p) hb => (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin k))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
                by ext; rfl⟩)).trans (Fintype.card_fin k)
          exact hne_s (Finset.eq_of_subset_of_card_le hsub (by omega))
      have := Finset.ext_iff.mp hset j
      simpa using this.symm
    have hwit : H.law.call t =
        famDeg F (H.V ⟨k, by omega⟩) - t * (Module.finrank ℝ (H.V ⟨k, by omega⟩) : ℝ) := by
      rw [HNDecomp.law, finSLaw_call, famDeg_V_eq_sum H k hk_le, finrank_V_eq_sum H k hk_le]
      rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < k
      · have hgt : t < H.μ j := (hlt_iff j).mp hj
        rw [if_pos hj, if_pos hj, max_eq_left (by linarith)]; ring
      · have hle : H.μ j ≤ t := not_lt.mp (mt (hlt_iff j).mpr hj)
        rw [if_neg hj, if_neg hj, max_eq_right (by linarith)]; simp
    rw [hwit]
    exact le_csSup hbdd ⟨H.V ⟨k, by omega⟩, Set.mem_univ _, rfl⟩

lemma hn_sSup_tensor {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {r : ℕ} {F : Fin r → RFil n} {G : Fin r → RFil m}
    (HF : HNDecomp F) (HG : HNDecomp G) (t : ℝ) :
    sSup ((fun Z : Submodule ℝ ((n × m) → ℝ) =>
        famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ)) '' Set.univ) =
      (HF.law * HG.law).call t := by
  classical
  have hne : ((fun Z : Submodule ℝ ((n × m) → ℝ) =>
      famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ)) '' Set.univ).Nonempty :=
    ⟨_, ⊥, Set.mem_univ ⊥, rfl⟩
  have hupper : ∀ Z : Submodule ℝ ((n × m) → ℝ),
      famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ) ≤ (HF.law * HG.law).call t :=
    fun Z => HF.upper_tensor G HG.law HG.upper_from_ss Z t
  have hbdd : BddAbove ((fun Z : Submodule ℝ ((n × m) → ℝ) =>
      famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ)) '' Set.univ) :=
    ⟨(HF.law * HG.law).call t, by rintro _ ⟨Z, _, rfl⟩; exact hupper Z⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨Z, _, rfl⟩; exact hupper Z)
  · -- Construct the staircase subspace Z_m := ⨆_{j < m} boxSub (HF.V (j+1)) (HG.V (k j))!
    let k : Fin HF.p → ℕ := fun j =>
      (Finset.univ.filter fun l : Fin HG.p => t < HF.μ j + HG.μ l).card
    have hk_le : ∀ j : Fin HF.p, k j ≤ HG.p := fun j =>
      (Finset.card_filter_le _ _).trans (by simp)
    have hk_anti : Antitone k := by
      intro j1 j2 hle
      refine Finset.card_le_card fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have hμ := HF.μ_strictAnti.antitone hle
      linarith
    have hk_iff : ∀ (j : Fin HF.p) (l : Fin HG.p), l.1 < k j ↔ t < HF.μ j + HG.μ l := by
      intro j l
      have hset : Finset.univ.filter (fun q : Fin HG.p => t < HF.μ j + HG.μ q) =
          Finset.univ.filter (fun q : Fin HG.p => q.1 < k j) := by
        have hdown : ∀ a b : Fin HG.p, b ≤ a → t < HF.μ j + HG.μ a → t < HF.μ j + HG.μ b :=
          fun a b hba ha => by have := HG.μ_strictAnti.antitone hba; linarith
        by_contra hne_s
        by_cases hex : ∃ a : Fin HG.p, k j ≤ a.1 ∧ t < HF.μ j + HG.μ a
        · obtain ⟨a, ha_ge, ha_lt⟩ := hex
          have hsub : Finset.univ.filter (fun b : Fin HG.p => b.1 ≤ k j) ⊆
              Finset.univ.filter (fun b : Fin HG.p => t < HF.μ j + HG.μ b) := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact hdown a b (Fin.le_def.mpr (hb.trans ha_ge)) ha_lt
          have hcle := Finset.card_le_card hsub
          have hkj_lt : k j < HG.p := lt_of_le_of_lt ha_ge a.2
          have hc_eq : (Finset.univ.filter (fun b : Fin HG.p => b.1 ≤ k j)).card = k j + 1 := by
            refine (Finset.card_bij
              (fun (b : Fin HG.p) hb => (⟨b.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2⟩ : Fin (k j + 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k j + 1)) h))
              (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                by ext; rfl⟩)).trans (Fintype.card_fin (k j + 1))
          have hkj_def : (Finset.univ.filter (fun b : Fin HG.p => t < HF.μ j + HG.μ b)).card = k j := rfl
          omega
        · push Not at hex
          have hsub : Finset.univ.filter (fun b : Fin HG.p => t < HF.μ j + HG.μ b) ⊆
              Finset.univ.filter (fun b : Fin HG.p => b.1 < k j) := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            by_contra hge; push Not at hge; exact not_lt.mpr (hex b hge) hb
          have hkj_le : k j ≤ HG.p := hk_le j
          have hc_eq : (Finset.univ.filter (fun b : Fin HG.p => b.1 < k j)).card = k j := by
            refine (Finset.card_bij
              (fun (b : Fin HG.p) hb => (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin (k j)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k j)) h))
              (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩,
                by ext; rfl⟩)).trans (Fintype.card_fin (k j))
          have hkj_def : (Finset.univ.filter (fun b : Fin HG.p => t < HF.μ j + HG.μ b)).card = k j := rfl
          exact hne_s (Finset.eq_of_subset_of_card_le hsub (by omega))
      have := Finset.ext_iff.mp hset l
      simpa using this.symm
    -- Build Zseq by induction on s ≤ HF.p with both Zseq s ≤ boxSub (HF.V s) ⊤ and the score bound!
    have hstair : ∀ (s : ℕ) (hs : s ≤ HF.p),
        ∃ Z : Submodule ℝ ((n × m) → ℝ),
          Z ≤ boxSub (HF.V ⟨s, by omega⟩) ⊤ ∧
          (∀ hpos : 0 < s,
            boxSub (HF.V ⟨s, by omega⟩)
              (HG.V ⟨k ⟨s - 1, by omega⟩, Nat.lt_succ_of_le (hk_le _)⟩) ≤ Z) ∧
          (∑ j : Fin HF.p, if j.1 < s then
            ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) ≤
            famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ) := by
      intro s
      induction s with
      | zero =>
        intro _
        refine ⟨⊥, bot_le, fun h => by omega, ?_⟩
        simp [famDeg_bot]
      | succ s ih =>
        intro hs
        obtain ⟨Zprev, hZprev_le, hZprev_ge, hZprev_score⟩ := ih (by omega)
        let j0 : Fin HF.p := ⟨s, by omega⟩
        let kj0 : Fin (HG.p + 1) := ⟨k j0, Nat.lt_succ_of_le (hk_le j0)⟩
        let B := boxSub (HF.V ⟨s + 1, by omega⟩) (HG.V kj0)
        let Znext := Zprev ⊔ B
        have hinf : Zprev ⊓ B = boxSub (HF.V ⟨s, by omega⟩) (HG.V kj0) := by
          apply le_antisymm
          · calc Zprev ⊓ B
                ≤ boxSub (HF.V ⟨s, by omega⟩) ⊤ ⊓ boxSub (HF.V ⟨s + 1, by omega⟩) (HG.V kj0) :=
                  inf_le_inf_right B hZprev_le
              _ = boxSub (HF.V ⟨s, by omega⟩ ⊓ HF.V ⟨s + 1, by omega⟩) (⊤ ⊓ HG.V kj0) :=
                  boxSub_inf_boxSub _ _ _ _
              _ = boxSub (HF.V ⟨s, by omega⟩) (HG.V kj0) := by
                  rw [inf_eq_left.mpr (HF.V_mono (Fin.le_def.mpr (by dsimp; omega))), top_inf_eq]
          · refine le_inf ?_ (boxSub_mono (HF.V_mono (Fin.le_def.mpr (by dsimp; omega))) le_rfl)
            by_cases hs0 : s = 0
            · subst hs0; rw [HF.V_bot, boxSub_bot_left]; exact bot_le
            · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
              have hkle : k j0 ≤ k ⟨s - 1, by omega⟩ := hk_anti (Fin.le_def.mpr (by dsimp [j0]; omega))
              exact (boxSub_mono le_rfl (HG.V_mono (Fin.le_def.mpr hkle))).trans (hZprev_ge hspos)
        have hZnext_le : Znext ≤ boxSub (HF.V ⟨s + 1, by omega⟩) ⊤ :=
          sup_le (hZprev_le.trans (boxSub_mono (HF.V_mono (Fin.le_def.mpr (by dsimp; omega))) le_rfl))
            (boxSub_mono le_rfl le_top)
        have hZnext_ge : ∀ _ : 0 < s + 1,
            boxSub (HF.V ⟨s + 1, by omega⟩)
              (HG.V ⟨k ⟨(s + 1) - 1, by omega⟩, Nat.lt_succ_of_le (hk_le _)⟩) ≤ Znext :=
          fun _ => le_sup_right
        -- Score step via supermodularity + deg_tensor_box!
        have hsup_deg : famDeg (fun i => (F i).tensor (G i)) Zprev + famDeg (fun i => (F i).tensor (G i)) B ≤
            famDeg (fun i => (F i).tensor (G i)) (Zprev ⊓ B) + famDeg (fun i => (F i).tensor (G i)) Znext :=
          famDeg_supermod (fun i => (F i).tensor (G i)) Zprev B
        have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq Zprev B
        have hsup_dimR : (Module.finrank ℝ Znext : ℝ) + (Module.finrank ℝ (Zprev ⊓ B : Submodule ℝ ((n × m) → ℝ)) : ℝ) =
            (Module.finrank ℝ Zprev : ℝ) + (Module.finrank ℝ B : ℝ) := by exact_mod_cast hsup_dim
        have hstep_box : famDeg (fun i => (F i).tensor (G i)) B -
            famDeg (fun i => (F i).tensor (G i)) (Zprev ⊓ B) -
            t * ((Module.finrank ℝ B : ℝ) - (Module.finrank ℝ (Zprev ⊓ B : Submodule ℝ ((n × m) → ℝ)) : ℝ)) =
            ∑ l : Fin HG.p, (HF.weights j0 : ℝ) * (HG.weights l : ℝ) * max (HF.μ j0 + HG.μ l - t) 0 := by
          rw [hinf, famDeg_tensor_box, famDeg_tensor_box, finrank_boxSub, finrank_boxSub,
              Nat.cast_mul, Nat.cast_mul]
          have hFstep := HF.deg_step j0
          have hdimF_sub : (Module.finrank ℝ (HF.V ⟨s + 1, by omega⟩) : ℝ) -
              (Module.finrank ℝ (HF.V ⟨s, by omega⟩) : ℝ) = (HF.weights j0 : ℝ) := by
            have hle := (HF.dim_pos j0).le
            dsimp [HNDecomp.weights, j0]; exact (Nat.cast_sub hle).symm
          have hLHS : famDeg F (HF.V ⟨s + 1, by omega⟩) * (Module.finrank ℝ (HG.V kj0) : ℝ) +
              (Module.finrank ℝ (HF.V ⟨s + 1, by omega⟩) : ℝ) * famDeg G (HG.V kj0) -
              (famDeg F (HF.V ⟨s, by omega⟩) * (Module.finrank ℝ (HG.V kj0) : ℝ) +
              (Module.finrank ℝ (HF.V ⟨s, by omega⟩) : ℝ) * famDeg G (HG.V kj0)) -
              t * ((Module.finrank ℝ (HF.V ⟨s + 1, by omega⟩) : ℝ) * (Module.finrank ℝ (HG.V kj0) : ℝ) -
              (Module.finrank ℝ (HF.V ⟨s, by omega⟩) : ℝ) * (Module.finrank ℝ (HG.V kj0) : ℝ)) =
              (HF.weights j0 : ℝ) * ((HF.μ j0 - t) * (Module.finrank ℝ (HG.V kj0) : ℝ) +
                famDeg G (HG.V kj0)) := by
            have hFstep' : famDeg F (HF.V ⟨s + 1, by omega⟩) - famDeg F (HF.V ⟨s, by omega⟩) =
                (HF.weights j0 : ℝ) * HF.μ j0 := hFstep
            linear_combination
              (Module.finrank ℝ (HG.V kj0) : ℝ) * hFstep' +
              (famDeg G (HG.V kj0) - t * (Module.finrank ℝ (HG.V kj0) : ℝ)) * hdimF_sub
          rw [hLHS]
          have hGdim := finrank_V_eq_sum HG (k j0) (hk_le j0)
          have hGdeg := famDeg_V_eq_sum HG (k j0) (hk_le j0)
          change (HF.weights j0 : ℝ) * ((HF.μ j0 - t) * (Module.finrank ℝ (HG.V ⟨k j0, by have := hk_le j0; omega⟩) : ℝ) +
            famDeg G (HG.V ⟨k j0, by have := hk_le j0; omega⟩)) = _
          rw [hGdim, hGdeg, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l.1 < k j0
          · have hgt : t < HF.μ j0 + HG.μ l := (hk_iff j0 l).mp hl
            rw [if_pos hl, if_pos hl, max_eq_left (by linarith)]; ring
          · have hle : HF.μ j0 + HG.μ l ≤ t := not_lt.mp (mt (hk_iff j0 l).mpr hl)
            rw [if_neg hl, if_neg hl, max_eq_right (by linarith)]; simp
        have hsum_succ : (∑ j : Fin HF.p, if j.1 < s + 1 then
              ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) =
            (∑ j : Fin HF.p, if j.1 < s then
              ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) +
            ∑ l : Fin HG.p, (HF.weights j0 : ℝ) * (HG.weights l : ℝ) * max (HF.μ j0 + HG.μ l - t) 0 := by
          have hsplit : ∀ j : Fin HF.p,
              (if j.1 < s + 1 then
                ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) =
              (if j.1 < s then
                ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) +
              (if j = j0 then
                ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0) := by
            intro j
            by_cases h1 : j.1 < s
            · have hne : j ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega
              simp [h1, show j.1 < s + 1 by omega, hne]
            · by_cases h2 : j.1 = s
              · have heq : j = j0 := Fin.ext h2
                rw [heq]; dsimp only [j0]; simp
              · have hne : j ≠ j0 := fun h => h2 (congrArg Fin.val h)
                simp [h1, show ¬ j.1 < s + 1 by omega, hne]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1; simp
        refine ⟨Znext, hZnext_le, hZnext_ge, ?_⟩
        rw [hsum_succ]
        have hdim_t : t * (Module.finrank ℝ Znext : ℝ) +
            t * (Module.finrank ℝ (Zprev ⊓ B : Submodule ℝ ((n × m) → ℝ)) : ℝ) =
            t * (Module.finrank ℝ Zprev : ℝ) + t * (Module.finrank ℝ B : ℝ) := by
          linear_combination t * hsup_dimR
        linarith
    obtain ⟨Zfull, _, _, hZfull_score⟩ := hstair HF.p le_rfl
    have hlaw_eq : (HF.law * HG.law).call t =
        ∑ j : Fin HF.p, if j.1 < HF.p then
          ∑ l : Fin HG.p, (HF.weights j : ℝ) * (HG.weights l : ℝ) * max (HF.μ j + HG.μ l - t) 0 else 0 := by
      rw [HNDecomp.law, HNDecomp.law, finSLaw_mul_call]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    rw [hlaw_eq]
    exact hZfull_score.trans (le_csSup hbdd ⟨Zfull, Set.mem_univ _, rfl⟩)

/-! ### Connecting Deg.H and Deg.slope of tilted vectCoh degrees to HNDecomp -/

private lemma vectCoh_reg_iff (A : vectFree.Ob) (X : vectFree.Cut) :
    vectCoh.Reg A X ↔ X ≤ A.full := by
  constructor
  · intro h; exact h.toHost.le
  · intro h; exact ⟨⟨trivial, h⟩, ⟨X, h, rfl⟩⟩

private lemma vectCoh_deg_zero (A : vectFree.Ob) (X : vectFree.Cut) :
    vectCoh.deg A X = 0 := rfl

private lemma vectCoh_tilt_H_eq (A : vectFree.Ob) {r : ℕ} (x : Fin r → A.Flag)
    (F : Fin r → RFil (Key.Basis A.key))
    (hF : ∀ (i : Fin r) (t : ℝ), toSubspace A ((x i).atCut t) = (F i).sub t) (t : ℝ) :
    ((vectCoh.D A).tilt x).H t =
      sSup ((fun U : Submodule ℝ (VecT A) => famDeg F U - t * (Module.finrank ℝ U : ℝ)) '' Set.univ) := by
  unfold Deg.H
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨X, hreg, rfl⟩
    have hX : X ≤ A.full := (vectCoh_reg_iff A X).mp hreg
    refine ⟨toSubspace A X, ?_⟩
    unfold Deg.score Deg.tilt Deg.plus
    dsimp only
    have hdeg0 : (vectCoh.D A).deg X = 0 := rfl
    rw [hdeg0, zero_add, len_cut_le_full hX]
    congr 1
    unfold famDeg
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (pair_eq_deg A (x i) (F i) (hF i) hX).symm
  · rintro ⟨U, rfl⟩
    let X := ofSubspace A U
    have hX : X ≤ A.full := ofSubspace_le_full A U
    refine ⟨X, (vectCoh_reg_iff A X).mpr hX, ?_⟩
    unfold Deg.score Deg.tilt Deg.plus
    dsimp only
    have hdeg0 : (vectCoh.D A).deg X = 0 := rfl
    rw [hdeg0, zero_add, len_cut_le_full hX, toSubspace_ofSubspace]
    congr 1
    unfold famDeg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_eq_deg A (x i) (F i) (hF i) hX, toSubspace_ofSubspace]

private lemma deg_slope_eq_of_call {L : Type*} [HeckeWeil.AR.Len L]
    (D : Deg L ℝ) (σ : SLaw) (h : ∀ t : ℝ, D.H t = σ.call t) :
    D.slope = σ := by
  have hex : ∃ τ : SLaw, τ.call = D.H := ⟨σ, funext fun t => (h t).symm⟩
  have hspec : D.slope.call = D.H := Classical.epsilon_spec hex
  exact slaw_call_injective (hspec.trans (funext h))

/-! ### Main instances: vectCoh.TiltCompat and vectCoh.Core -/

instance instVectCohTiltCompat : vectCoh.TiltCompat where
  mul {A B} _ _ {r} x y := by
    let A' : vectFree.Ob := A
    let B' : vectFree.Ob := B
    have hF_ex : ∀ i : Fin r, ∃ F : RFil (Key.Basis A'.key),
        ∀ t : ℝ, toSubspace A' ((x i).atCut t) = F.sub t := fun i => exists_rfil_of_flag A' (x i)
    have hG_ex : ∀ i : Fin r, ∃ G : RFil (Key.Basis B'.key),
        ∀ t : ℝ, toSubspace B' ((y i).atCut t) = G.sub t := fun i => exists_rfil_of_flag B' (y i)
    let F : Fin r → RFil (Key.Basis A'.key) := fun i => (hF_ex i).choose
    let G : Fin r → RFil (Key.Basis B'.key) := fun i => (hG_ex i).choose
    have hF : ∀ (i : Fin r) (t : ℝ), toSubspace A' ((x i).atCut t) = (F i).sub t :=
      fun i => (hF_ex i).choose_spec
    have hG : ∀ (i : Fin r) (t : ℝ), toSubspace B' ((y i).atCut t) = (G i).sub t :=
      fun i => (hG_ex i).choose_spec
    let FG : Fin r → RFil (Key.Basis (A' * B').key) :=
      fun i => rfilEquiv (kronEquivLab A' B') ((F i).tensor (G i))
    have hFG : ∀ (i : Fin r) (t : ℝ),
        toSubspace (A' * B') ((A'.tensorFlag B' (x i) (y i)).atCut t) = (FG i).sub t :=
      fun i t => tensorFlag_atCut A' B' (x i) (y i) (F i) (G i) (hF i) (hG i) t
    obtain ⟨HF⟩ := exists_hn F
    obtain ⟨HG⟩ := exists_hn G
    have hA_slope : ((vectCoh.D A).tilt x).slope = HF.law :=
      deg_slope_eq_of_call _ HF.law fun t =>
        (vectCoh_tilt_H_eq A' x F hF t).trans (hn_sSup_single HF t)
    have hB_slope : ((vectCoh.D B).tilt y).slope = HG.law :=
      deg_slope_eq_of_call _ HG.law fun t =>
        (vectCoh_tilt_H_eq B' y G hG t).trans (hn_sSup_single HG t)
    have hAB_slope :
        ((vectCoh.D (A * B)).tilt (fun i => (vectCoh.η.ob A).tensorFlag (vectCoh.η.ob B) (x i) (y i))).slope =
          HF.law * HG.law :=
      deg_slope_eq_of_call _ (HF.law * HG.law) fun t => by
        refine (vectCoh_tilt_H_eq (A' * B') (fun i => A'.tensorFlag B' (x i) (y i)) FG hFG t).trans ?_
        have hset_eq : ((fun U : Submodule ℝ (VecT (A' * B')) =>
            famDeg FG U - t * (Module.finrank ℝ U : ℝ)) '' Set.univ) =
            ((fun Z : Submodule ℝ ((Key.Basis A'.key × Key.Basis B'.key) → ℝ) =>
            famDeg (fun i => (F i).tensor (G i)) Z - t * (Module.finrank ℝ Z : ℝ)) '' Set.univ) := by
          let eInv : VecT (A' * B') ≃ₗ[ℝ] ((Key.Basis A'.key × Key.Basis B'.key) → ℝ) :=
            LinearEquiv.funCongrLeft ℝ ℝ (kronEquivLab A' B')
          ext v
          simp only [Set.mem_image, Set.mem_univ, true_and]
          constructor
          · rintro ⟨U, rfl⟩
            refine ⟨U.map eInv.toLinearMap, ?_⟩
            have hdeg : famDeg FG U = famDeg (fun i => (F i).tensor (G i)) (U.map eInv.toLinearMap) := by
              unfold famDeg; exact Finset.sum_congr rfl fun i _ => rfilEquiv_deg (kronEquivLab A' B') _ U
            have hdim : Module.finrank ℝ (U.map eInv.toLinearMap) = Module.finrank ℝ U :=
              (Submodule.equivMapOfInjective eInv.toLinearMap eInv.injective U).finrank_eq.symm
            rw [hdeg, hdim]
          · rintro ⟨Z, rfl⟩
            let U := Z.map eInv.symm.toLinearMap
            have hUmap : U.map eInv.toLinearMap = Z := by
              dsimp [U]; ext w
              simp only [Submodule.mem_map, LinearEquiv.coe_coe]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
                rw [LinearEquiv.apply_symm_apply] at hw
                rwa [← hw]
              · intro hz
                exact ⟨eInv.symm w, ⟨w, hz, rfl⟩, by simp⟩
            refine ⟨U, ?_⟩
            have hdeg : famDeg FG U = famDeg (fun i => (F i).tensor (G i)) Z := by
              unfold famDeg
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [rfilEquiv_deg (kronEquivLab A' B') _ U, hUmap]
            have hdim : Module.finrank ℝ U = Module.finrank ℝ Z :=
              (Submodule.equivMapOfInjective eInv.symm.toLinearMap eInv.symm.injective Z).finrank_eq.symm
            rw [hdeg, hdim]
        rw [hset_eq, hn_sSup_tensor HF HG t]
    exact hAB_slope.trans (by rw [hA_slope, hB_slope])

instance instVectCohCore : vectCoh.Core where
  free := inferInstance

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltCompat
