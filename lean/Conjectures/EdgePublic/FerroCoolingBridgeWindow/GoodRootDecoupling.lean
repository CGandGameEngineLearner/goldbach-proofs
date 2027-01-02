import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralTrunc
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.GoodRootArrow
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.GoodRootAux

/-
Good-root decoupling (Ch. 23, section 5):
- Arrow-graph inclusion-exclusion lemma: any stab(r)-conjugation-invariant function
  in VPerm l K depends only on short cycle counts (C_1, ..., C_K) on goodRoots K.
- b = 0 short-cycle density approximation for Ferro_conj relative to Q2_prob.
- (Ar9) good-part TV decoupling for m = 1 (unforcedLaw1) and uniformly over
  Δ ∈ [0, β l / 2] for m = 2 (unforcedLaw2_gap).
- Nonnegative short-cycle resampling approximation for goodMarg1 (used in section 6).
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology
open scoped Classical

/-- Predicate packaging the truncation degree properties produced by SpectralTrunc. -/
def TruncWitness (β : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  Tendsto (fun l => (K l : ℝ) / (V l : ℝ)) atTop (nhds 0) ∧
  Tendsto (fun l => av0 l (β l) (shortCycleMass l (2 * K l))) atTop (nhds 0) ∧
  ∀ (b : ℕ), b ≤ 4 → ∀ (a_frac : ℝ), 0 < a_frac →
    ∀ᶠ l in atTop, ∀ (v : ℝ), a_frac * β l ≤ v → v ≤ β l →
      ∃ g_fn : (Fin b ↪ X l) → Equiv.Perm (X l) → (Equiv.Perm (X l) → ℝ),
        (∀ (r : Fin b ↪ X l) (W : Equiv.Perm (X l)),
          g_fn r W ∈ VPerm l (K l)) ∧
        (∀ (r : Fin b ↪ X l) (W : Equiv.Perm (X l)) (γ : stab r) (π : Equiv.Perm (X l)),
          g_fn r W (γ.1 * π * γ.1⁻¹) = g_fn r W π) ∧
        ∀ W_choice : (Fin b ↪ X l) → Equiv.Perm (X l),
          (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
            ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
              Q2_prob l π *
                |conjAvg r (fun σ => L_heat l v (σ * W_choice r)) π - g_fn r (W_choice r) π|
            ≤ (V l : ℝ) ^ (-(10 : ℤ))

/-! ### Theorem 1: b = 0 short-cycle density for Ferro_conj -/

/-- b = 0 short-cycle density: Ferro_conj l (β l) is o_TV(1) from a nonnegative
function of (C_1, ..., C_{K l}) times Q2_prob l. -/
theorem ferro_short_cycle_density
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    ∃ h : ∀ l : ℕ, Equiv.Perm (X l) → ℝ,
      (∀ l π, 0 ≤ h l π) ∧
      (∀ l π₁ π₂, (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
        h l π₁ = h l π₂) ∧
      Tendsto (fun l => ∑ π : Equiv.Perm (X l), |Ferro_conj l (β l) π - h l π * Q2_prob l π|)
        atTop (nhds 0) := by
  let r0 : ∀ l : ℕ, Fin 0 ↪ X l := fun _ => ⟨Fin.elim0, fun i => i.elim0⟩
  have hFerro_eq : ∀ (l : ℕ) (π : Equiv.Perm (X l)),
      Ferro_conj l (β l) π =
        (((V l : ℝ) + 1) / bg l (β l) wt0) * conjAvg (r0 l) (L_heat l (β l)) π * Q2_prob l π := by
    intro l π
    unfold Ferro_conj Ferro_prob conjAvg L_heat Q2_prob
    have hcard_stab : Fintype.card (stab (r0 l)) = Fintype.card (Equiv.Perm (X l)) := by
      have := stab_card_mul_descFactorial (l := l) (b := 0) (Nat.zero_le _) (r0 l)
      simpa using this
    let eqv : Equiv.Perm (X l) ≃ stab (r0 l) :=
      { toFun := fun γ => ⟨γ⁻¹, fun i => i.elim0⟩
        invFun := fun s => s.1⁻¹
        left_inv := fun γ => by simp
        right_inv := fun s => Subtype.ext (by simp) }
    have hsum : (∑ γ : Equiv.Perm (X l), p0 l (β l) (γ⁻¹ * π * γ) * wt0 (γ⁻¹ * π * γ) / bg l (β l) wt0) =
        (wt0 π / bg l (β l) wt0) * ∑ s : stab (r0 l), p0 l (β l) (s.1 * π * s.1⁻¹) := by
      have hwt : ∀ γ : Equiv.Perm (X l), wt0 (γ⁻¹ * π * γ) = wt0 π := fun γ => by
        simpa only [inv_inv] using wt0_conj γ⁻¹ π
      simp_rw [hwt]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv eqv _ _ fun γ => ?_
      dsimp only [eqv, Equiv.coe_fn_mk]
      rw [inv_inv]
      ring
    rw [hsum, hcard_stab]
    simp_rw [← Finset.mul_sum]
    have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
    have hV1 : (0 : ℝ) < (V l : ℝ) + 1 := by positivity
    have hbg : (0 : ℝ) < bg l (β l) wt0 := bg_wt0_pos l (hβ l).le
    field_simp [hS.ne', hV1.ne', hbg.ne']
  let P : ℕ → Prop := fun l =>
    ∃ g : Equiv.Perm (X l) → ℝ,
      g ∈ VPerm l (K l) ∧
      (∀ (γ : stab (r0 l)) (π : Equiv.Perm (X l)), g (γ.1 * π * γ.1⁻¹) = g π) ∧
      (∑ π : Equiv.Perm (X l),
        Q2_prob l π * |conjAvg (r0 l) (L_heat l (β l)) π - g π|) ≤ (V l : ℝ) ^ (-(10 : ℤ))
  let h : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    if hP : P l then max 0 ((((V l : ℝ) + 1) / bg l (β l) wt0) * Classical.choose hP π) else 0
  refine ⟨h, ?_, ?_, ?_⟩
  · intro l π
    dsimp only [h]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  · intro l π₁ π₂ hcyc
    dsimp only [h]
    by_cases hP : P l
    · simp only [dite_eq_left hP]
      have hspec := Classical.choose_spec hP
      have hgood₁ : goodRoots (K l) π₁ (r0 l) := ⟨fun i => i.elim0, fun i => i.elim0⟩
      have hgood₂ : goodRoots (K l) π₂ (r0 l) := ⟨fun i => i.elim0, fun i => i.elim0⟩
      rw [arrow_graph_invariance (K l) (r0 l) (Classical.choose hP) hspec.1 hspec.2.1 π₁ π₂
        hgood₁ hgood₂ hcyc]
    · simp only [dite_eq_right hP]
  · have hP_ev : ∀ᶠ l in atTop, P l := by
      have h0 := hK.2.2 0 (by omega) 1 zero_lt_one
      refine h0.mono fun l hl => ?_
      obtain ⟨g_fn, hgV, hginv, hgbnd⟩ := hl (β l) (by linarith) le_rfl
      refine ⟨g_fn (r0 l) 1, hgV (r0 l) 1, hginv (r0 l) 1, ?_⟩
      have hbd := hgbnd (fun _ => 1)
      have huniv : (Finset.univ : Finset (Fin 0 ↪ X l)) = {r0 l} := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact i.elim0
      rw [huniv, Finset.sum_singleton] at hbd
      simpa only [Nat.descFactorial_zero, Nat.cast_one, div_one, one_mul, mul_one] using hbd
    have hdom : Tendsto (fun l : ℕ =>
        ((V l : ℝ) + 1) * (((V l).descFactorial 0 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)))
        atTop (nhds 0) := trunc_err_tendsto_zero (b := 0) (by omega)
    refine squeeze_zero' (Eventually.of_forall fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hP_ev.mono fun l hP => ?_) hdom
    have hspec := Classical.choose_spec hP
    let g := Classical.choose hP
    let c : ℝ := ((V l : ℝ) + 1) / bg l (β l) wt0
    have hc_pos : 0 ≤ c := div_nonneg (by positivity) (bg_wt0_pos l (hβ l).le).le
    have hc_le : c ≤ (V l : ℝ) + 1 :=
      div_le_self (by positivity) (bg_wt0_ge_one l (hβ l).le)
    calc ∑ π : Equiv.Perm (X l), |Ferro_conj l (β l) π - h l π * Q2_prob l π|
        = ∑ π : Equiv.Perm (X l),
            Q2_prob l π * |c * conjAvg (r0 l) (L_heat l (β l)) π - max 0 (c * g π)| := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [hFerro_eq l π]
          simp only [h, dite_eq_left hP, c, g]
          rw [← sub_mul, abs_mul, abs_of_nonneg (Q2_prob_nonneg l π), mul_comm]
      _ ≤ ∑ π : Equiv.Perm (X l),
            Q2_prob l π * |c * conjAvg (r0 l) (L_heat l (β l)) π - c * g π| := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (Q2_prob_nonneg l π)
          have ha : 0 ≤ c * conjAvg (r0 l) (L_heat l (β l)) π := by
            refine mul_nonneg hc_pos ?_
            unfold conjAvg L_heat
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (p0_nonneg l (hβ l).le _))
          by_cases hb : 0 ≤ c * g π
          · rw [max_eq_right hb]
          · rw [max_eq_left (le_of_not_ge hb), sub_zero, abs_of_nonneg ha,
              abs_of_nonneg (by linarith)]
            linarith
      _ = c * ∑ π : Equiv.Perm (X l),
            Q2_prob l π * |conjAvg (r0 l) (L_heat l (β l)) π - g π| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg hc_pos]
          ring
      _ ≤ ((V l : ℝ) + 1) * (V l : ℝ) ^ (-(10 : ℤ)) :=
          mul_le_mul hc_le hspec.2.2
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Q2_prob_nonneg l _) (abs_nonneg _))
            (by positivity)
      _ = ((V l : ℝ) + 1) * (((V l).descFactorial 0 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
          simp

/-! ### m = 1 good-set short-cycle approximation -/

private lemma unforcedLaw1_good_approx
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    ∀ᶠ l in atTop, ∃ ψ : Equiv.Perm (X l) → ℝ,
      (∀ π₁ π₂ : Equiv.Perm (X l),
        (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) → ψ π₁ = ψ π₂) ∧
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          (if goodRoots (K l) π r then ψ π * Q2_prob l π / (V l : ℝ) ^ 2 else 0)|)
        ≤ ((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
  have h2 := hK.2.2 2 (by omega) 1 zero_lt_one
  refine h2.mono fun l hl => ?_
  obtain ⟨g_fn, hgV, hginv, hgbnd⟩ := hl (β l) (by linarith) le_rfl
  have hFe_ex : ∀ e : E l, ∃ F : Equiv.Perm (X l) → ℝ,
      (∀ π₁ π₂ : Equiv.Perm (X l),
        (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) → F π₁ = F π₂) ∧
      (∀ σ : Equiv.Perm (X l), goodRoots (K l) σ (edgeEmb e) → g_fn (edgeEmb e) 1 σ = F σ) :=
    fun e =>
      arrow_graph_exists_shortCycle_fn (K l) (edgeEmb e) (g_fn (edgeEmb e) 1)
        (hgV (edgeEmb e) 1) (hginv (edgeEmb e) 1)
  let Fe : E l → Equiv.Perm (X l) → ℝ := fun e => Classical.choose (hFe_ex e)
  have hFe_cyc : ∀ e π₁ π₂,
      (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) → Fe e π₁ = Fe e π₂ :=
    fun e => (Classical.choose_spec (hFe_ex e)).1
  have hFe_eq : ∀ (e : E l) (σ : Equiv.Perm (X l)),
      goodRoots (K l) σ (edgeEmb e) → g_fn (edgeEmb e) 1 σ = Fe e σ :=
    fun e => (Classical.choose_spec (hFe_ex e)).2
  have h2leV : 2 ≤ V l := by have := V_ge_27 l; omega
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h2leV
  have hE_pos : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  have hbg_pos : (0 : ℝ) < bg l (β l) wt0 := bg_wt0_pos l (hβ l).le
  have hV_pos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  let Cpref : ℝ := ((V l : ℝ) + 1) /
    (bg l (β l) wt0 * (((V l).descFactorial 2 : ℕ) : ℝ) * (Fintype.card (E l) : ℝ))
  have hCpref_nonneg : 0 ≤ Cpref := by positivity
  let ψ : Equiv.Perm (X l) → ℝ := fun π =>
    Cpref * (V l : ℝ) ^ 2 * ∑ e : E l, Fe e π
  refine ⟨ψ, ?_, ?_⟩
  · intro π₁ π₂ hcyc
    dsimp only [ψ]
    congr 1
    exact Finset.sum_congr rfl fun e _ => hFe_cyc e π₁ π₂ hcyc
  · have hψ_div : ∀ π, ψ π * Q2_prob l π / (V l : ℝ) ^ 2 =
        Cpref * Q2_prob l π * ∑ e : E l, Fe e π := fun π => by
      dsimp only [ψ]
      field_simp [hV_pos.ne']
    have hpt_le : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 ↪ X l),
        (if goodRoots (K l) π r
          then |unforcedLaw1 l (β l) π r - ψ π * Q2_prob l π / (V l : ℝ) ^ 2|
          else 0) ≤
        Cpref * Q2_prob l π *
          ∑ e : E l, |conjAvg (edgeEmb e) (L_heat l (β l))
              ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) -
            g_fn (edgeEmb e) 1
              ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r)| := by
      intro π r
      by_cases hg : goodRoots (K l) π r
      · simp only [hg, ite_true, unforcedLaw1_eq_conjAvg (hβ l).le π r, hψ_div π]
        have hFe_match : ∀ e : E l,
            Fe e π = g_fn (edgeEmb e) 1
              ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) := by
          intro e
          have hgood_e : goodRoots (K l)
              ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) (edgeEmb e) := by
            have hcomp : (choosePerm (edgeEmb e) r) ∘ (edgeEmb e) = r :=
              funext (choosePerm_spec (edgeEmb e) r)
            have h1 := goodRoots_conj (K l) (choosePerm (edgeEmb e) r)
              ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) (edgeEmb e)
            have h2 : choosePerm (edgeEmb e) r *
                ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) *
                (choosePerm (edgeEmb e) r)⁻¹ = π := by group
            rw [h2, hcomp] at h1
            exact h1.mp hg
          rw [hFe_eq e _ hgood_e]
          refine hFe_cyc e _ _ fun k _ => ?_
          simpa only [inv_inv] using (shortCycleCount_conj (choosePerm (edgeEmb e) r)⁻¹ π).symm
        simp_rw [hFe_match]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))
      · simp only [hg, ite_false]
        exact mul_nonneg (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have herr_u : ∀ e : E l,
        (∑ π : Equiv.Perm (X l), Q2_prob l π *
          |conjAvg (edgeEmb e) (L_heat l (β l)) π - g_fn (edgeEmb e) 1 π|) ≤
        (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := fun e => by
      simpa only [mul_one] using trunc_single_le h2leV (β l) g_fn hgbnd (edgeEmb e) 1
    calc ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
              (if goodRoots (K l) π r then ψ π * Q2_prob l π / (V l : ℝ) ^ 2 else 0)|
        = ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 ↪ X l,
            if goodRoots (K l) π r
            then |unforcedLaw1 l (β l) π r - ψ π * Q2_prob l π / (V l : ℝ) ^ 2|
            else 0 := Finset.sum_congr rfl fun π _ =>
              sum_goodRoots_eq_sum_emb (K l) π (unforcedLaw1 l (β l) π)
                (fun _ => ψ π * Q2_prob l π / (V l : ℝ) ^ 2)
      _ ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 ↪ X l,
            Cpref * Q2_prob l π *
              ∑ e : E l, |conjAvg (edgeEmb e) (L_heat l (β l))
                  ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) -
                g_fn (edgeEmb e) 1
                  ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r)| :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => hpt_le π r
      _ = Cpref * ∑ e : E l, ∑ r : Fin 2 ↪ X l, ∑ π : Equiv.Perm (X l),
            Q2_prob l π *
              |conjAvg (edgeEmb e) (L_heat l (β l))
                  ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) -
                g_fn (edgeEmb e) 1
                  ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r)| :=
          sum_pull_const_swap3 Cpref (Q2_prob l) fun π r e =>
            |conjAvg (edgeEmb e) (L_heat l (β l))
                ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) -
              g_fn (edgeEmb e) 1
                ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r)|
      _ = Cpref * ∑ e : E l, ∑ _r : Fin 2 ↪ X l, ∑ π : Equiv.Perm (X l),
            Q2_prob l π * |conjAvg (edgeEmb e) (L_heat l (β l)) π - g_fn (edgeEmb e) 1 π| :=
          congrArg (Cpref * ·) (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ =>
            sum_Q2_conj_equiv (choosePerm (edgeEmb e) r)
              (fun σ => |conjAvg (edgeEmb e) (L_heat l (β l)) σ - g_fn (edgeEmb e) 1 σ|))
      _ ≤ Cpref * ∑ _e : E l, ∑ _r : Fin 2 ↪ X l,
            (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun _ _ => herr_u e) hCpref_nonneg
      _ = (((V l : ℝ) + 1) / bg l (β l) wt0) *
            (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Fintype.card_embedding_eq, card_X l, Fintype.card_fin]
          dsimp only [Cpref]
          field_simp [hbg_pos.ne', hdesc_pos.ne', hE_pos.ne']
      _ ≤ ((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
          have hle : ((V l : ℝ) + 1) / bg l (β l) wt0 ≤ (V l : ℝ) + 1 :=
            div_le_self (by positivity) (bg_wt0_ge_one l (hβ l).le)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (by positivity)

/-! ### Theorem 2: (Ar9) good-part TV decoupling for m = 1 -/

/-- (Ar9) for m = 1: the good-root part of unforcedLaw1 decouples in TV from its π-marginal × U_2. -/
theorem good_part_decoupling_m1
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
        goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2|)
      atTop (nhds 0) := by
  have hbound : Tendsto (fun l : ℕ =>
      2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
        2 * (2 : ℝ) * av0 l (β l) (shortCycleMass l (2 * K l)) +
        2 * ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ))
      atTop (nhds 0) := by
    have ht1 : Tendsto (fun l : ℕ =>
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))))
        atTop (nhds 0) := by
      simpa using (trunc_err_tendsto_zero (b := 2) (by omega)).const_mul 2
    have ht2 : Tendsto (fun l : ℕ =>
        2 * (2 : ℝ) * av0 l (β l) (shortCycleMass l (2 * K l)))
        atTop (nhds 0) := by
      simpa using hK.2.1.const_mul (2 * (2 : ℝ))
    have ht3 : Tendsto (fun l : ℕ =>
        2 * ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ))
        atTop (nhds 0) := by
      have hrew : (fun l : ℕ => 2 * ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)) =
          fun l : ℕ => 8 * ((K l : ℝ) / (V l : ℝ)) + 4 * ((1 : ℝ) / (V l : ℝ)) := by
        funext l
        push_cast
        ring
      rw [hrew]
      simpa using (hK.1.const_mul 8).add (inv_V_tendsto_zero.const_mul 4)
    simpa using (ht1.add ht2).add ht3
  refine squeeze_zero'
    (Eventually.of_forall fun l =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((unforcedLaw1_good_approx β hβ K hK).mono fun l ⟨ψ, _, happrox⟩ => ?_)
    hbound
  exact good_part_decoupling_of_approx (b := 2) (β l) (hβ l).le (K l)
    (unforcedLaw1 l (β l)) (unforcedLaw1_nonneg l (hβ l).le) (unforcedLaw1_pi_marg l (β l))
    ψ _ happrox

/-! ### Theorem 3: Short-cycle conditional resampling for goodMarg1 -/

/-- Short-cycle conditional resampling for goodMarg1 (used in Ch. 23, section 6 for (Ar10)):
goodMarg1 is o_TV(1) from a nonnegative function of (C_1, ..., C_{2 K l}) times Q2_prob l. -/
theorem good_part_short_cycle_resampling_m1
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    ∃ f : ∀ l : ℕ, Equiv.Perm (X l) → ℝ,
      (∀ l π, 0 ≤ f l π) ∧
      (∀ l π₁ π₂, (∀ k ≤ 2 * K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
        f l π₁ = f l π₂) ∧
      Tendsto (fun l => ∑ π : Equiv.Perm (X l),
        |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|)
        atTop (nhds 0) := by
  let c2K : ∀ l : ℕ, Equiv.Perm (X l) → (Fin (2 * K l + 1) → ℕ) := fun l π k =>
    shortCycleCount l k.1 π
  let η : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    2 * shortCycleMass l (2 * K l) π + ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)
  let classSet : ∀ l : ℕ, Equiv.Perm (X l) → Finset (Equiv.Perm (X l)) := fun l π =>
    Finset.univ.filter fun π' => c2K l π' = c2K l π
  let pGood : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    ((Finset.univ.filter (fun r : Fin 2 → X l => goodRoots (K l) π r)).card : ℝ) /
      (V l : ℝ) ^ 2
  let MClass : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    ∑ π' ∈ classSet l π, goodMarg1 (K l) l (β l) π'
  let ZGood : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    ∑ π' ∈ classSet l π, pGood l π' * Q2_prob l π'
  let f : ∀ l : ℕ, Equiv.Perm (X l) → ℝ := fun l π =>
    if η l π ≤ (1 / 2 : ℝ) then MClass l π / ZGood l π else 0
  have hc2K_iff : ∀ l π₁ π₂, c2K l π₁ = c2K l π₂ ↔
      ∀ k ≤ 2 * K l, shortCycleCount l k π₁ = shortCycleCount l k π₂ := by
    intro l π₁ π₂
    constructor
    · intro h k hk
      exact congrFun h ⟨k, by omega⟩
    · intro h
      funext ⟨k, hk⟩
      exact h k (by omega)
  have hη_congr : ∀ l π₁ π₂, c2K l π₁ = c2K l π₂ → η l π₁ = η l π₂ := by
    intro l π₁ π₂ hc
    dsimp only [η]
    rw [shortCycleMass_congr ((hc2K_iff l π₁ π₂).mp hc)]
  have hgoodMarg_nonneg : ∀ l π, 0 ≤ goodMarg1 (K l) l (β l) π := fun l π =>
    Finset.sum_nonneg fun r _ => by
      split_ifs
      · exact unforcedLaw1_nonneg l (hβ l).le π r
      · exact le_rfl
  have hgoodMarg_le : ∀ l π, goodMarg1 (K l) l (β l) π ≤ Ferro_conj l (β l) π := fun l π => by
    rw [← unforcedLaw1_pi_marg l (β l) π]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact le_rfl
    · exact unforcedLaw1_nonneg l (hβ l).le π r
  refine ⟨f, ?_, ?_, ?_⟩
  · intro l π
    dsimp only [f]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun π' _ => hgoodMarg_nonneg l π')
        (Finset.sum_nonneg fun π' _ => mul_nonneg (by positivity) (Q2_prob_nonneg l π'))
    · exact le_rfl
  · intro l π₁ π₂ hcyc
    have hc : c2K l π₁ = c2K l π₂ := (hc2K_iff l π₁ π₂).mpr hcyc
    have hηeq : η l π₁ = η l π₂ := hη_congr l π₁ π₂ hc
    have hcl : classSet l π₁ = classSet l π₂ := by
      ext π'; simp [classSet, hc]
    dsimp only [f, MClass, ZGood]
    rw [hηeq, hcl]
  · have hbound : Tendsto (fun l : ℕ =>
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
          4 * (2 * av0 l (β l) (shortCycleMass l (2 * K l)) +
            ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)))
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun l : ℕ =>
          2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))))
          atTop (nhds 0) := by
        simpa using (trunc_err_tendsto_zero (b := 2) (by omega)).const_mul 2
      have ht2 : Tendsto (fun l : ℕ =>
          2 * av0 l (β l) (shortCycleMass l (2 * K l))) atTop (nhds 0) := by
        simpa using hK.2.1.const_mul 2
      have ht3 : Tendsto (fun l : ℕ =>
          ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)) atTop (nhds 0) := by
        have hrew : (fun l : ℕ => ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)) =
            fun l : ℕ => 4 * ((K l : ℝ) / (V l : ℝ)) + 2 * ((1 : ℝ) / (V l : ℝ)) := by
          funext l; push_cast; ring
        rw [hrew]
        simpa using (hK.1.const_mul 4).add (inv_V_tendsto_zero.const_mul 2)
      have ht23 : Tendsto (fun l : ℕ =>
          4 * (2 * av0 l (β l) (shortCycleMass l (2 * K l)) +
            ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ))) atTop (nhds 0) := by
        simpa using (ht2.add ht3).const_mul 4
      simpa using ht1.add ht23
    refine squeeze_zero'
      (Eventually.of_forall fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((unforcedLaw1_good_approx β hβ K hK).mono fun l ⟨ψ, hψ_cyc, happrox⟩ => ?_)
      hbound
    let μg : Equiv.Perm (X l) → (Fin 2 → X l) → ℝ := fun π r =>
      if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0
    let ν : Equiv.Perm (X l) → (Fin 2 → X l) → ℝ := fun π r =>
      if goodRoots (K l) π r then ψ π * Q2_prob l π / (V l : ℝ) ^ 2 else 0
    let T : (Equiv.Perm (X l) → (Fin 2 → X l) → ℝ) →
        Equiv.Perm (X l) → (Fin 2 → X l) → ℝ := fun α π r =>
      if ZGood l π = 0 then 0
      else if goodRoots (K l) π r then
        ((∑ π' ∈ classSet l π, ∑ r' : Fin 2 → X l, α π' r') / ZGood l π) *
          Q2_prob l π / (V l : ℝ) ^ 2
      else 0
    have hV2pos : (0 : ℝ) < (V l : ℝ) ^ 2 := pow_pos (by exact_mod_cast V_pos l) 2
    have hT_fix_ν : ∀ π r, T ν π r = ν π r := by
      intro π r
      by_cases hZ : ZGood l π = 0
      · simp only [T, hZ, ite_true]
        have hng : ¬ goodRoots (K l) π r := by
          intro hg
          have hmem : π ∈ classSet l π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hppos : 0 < pGood l π := by
            dsimp only [pGood]
            refine div_pos ?_ hV2pos
            exact_mod_cast Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hg⟩⟩
          have hterm_pos : 0 < pGood l π * Q2_prob l π := mul_pos hppos (Q2_prob_pos l π)
          have hle := Finset.single_le_sum (f := fun π' => pGood l π' * Q2_prob l π')
            (fun π' _ => mul_nonneg (by positivity) (Q2_prob_nonneg l π')) hmem
          linarith
        simp [ν, hng]
      · simp only [T, hZ, ite_false]
        have hsum_ν : (∑ π' ∈ classSet l π, ∑ r' : Fin 2 → X l, ν π' r') = ψ π * ZGood l π := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π' hπ' => ?_
          have hψeq : ψ π' = ψ π := by
            have hc := (Finset.mem_filter.mp hπ').2
            exact hψ_cyc π' π fun k hk => ((hc2K_iff l π' π).mp hc) k (by omega)
          simp only [ν, hψeq]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          dsimp only [pGood]
          ring
        rw [hsum_ν]
        by_cases hg : goodRoots (K l) π r
        · simp only [ν, hg, ite_true]
          field_simp [hZ]
        · simp [ν, hg]
    have hT_sub : ∀ π r, T μg π r - T ν π r = T (fun π' r' => μg π' r' - ν π' r') π r := by
      intro π r
      by_cases hZ : ZGood l π = 0
      · simp [T, hZ]
      · by_cases hg : goodRoots (K l) π r
        · simp only [T, hZ, hg, ite_false, ite_true, Finset.sum_sub_distrib, sub_div, sub_mul]
        · simp [T, hZ, hg]
    have hT_contr : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |T (fun π' r' => μg π' r' - ν π' r') π r|) ≤
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |μg π r - ν π r| := by
      let Classes := Finset.univ.image (c2K l)
      rw [← Finset.sum_fiberwise_of_maps_to (t := Classes) (g := c2K l)
        (fun π _ => Finset.mem_image_of_mem (c2K l) (Finset.mem_univ π))]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Classes) (g := c2K l)
        (fun π _ => Finset.mem_image_of_mem (c2K l) (Finset.mem_univ π))]
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨π0, _, rfl⟩ := Finset.mem_image.mp hc
      have hfib_eq : Finset.univ.filter (fun π : Equiv.Perm (X l) => c2K l π = c2K l π0) =
          classSet l π0 := rfl
      rw [hfib_eq]
      have hcl_eq : ∀ π ∈ classSet l π0, classSet l π = classSet l π0 := fun π hπ => by
        have h := (Finset.mem_filter.mp hπ).2
        ext π'; simp [classSet, h]
      have hZ_eq : ∀ π ∈ classSet l π0, ZGood l π = ZGood l π0 := fun π hπ => by
        dsimp only [ZGood]; rw [hcl_eq π hπ]
      by_cases hZ0 : ZGood l π0 = 0
      · have h0 : ∀ π ∈ classSet l π0,
            (∑ r : Fin 2 → X l, |T (fun π' r' => μg π' r' - ν π' r') π r|) = 0 := fun π hπ => by
          simp [T, hZ_eq π hπ, hZ0]
        rw [Finset.sum_eq_zero h0]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      · have hZ0_pos : 0 < ZGood l π0 := lt_of_le_of_ne
          (Finset.sum_nonneg fun π' _ => mul_nonneg (by positivity) (Q2_prob_nonneg l π'))
          (Ne.symm hZ0)
        have hsum_cl : (∑ π ∈ classSet l π0, ∑ r : Fin 2 → X l,
              |T (fun π' r' => μg π' r' - ν π' r') π r|) =
            |∑ π' ∈ classSet l π0, ∑ r' : Fin 2 → X l, (μg π' r' - ν π' r')| := by
          let S_diff := ∑ π' ∈ classSet l π0, ∑ r' : Fin 2 → X l, (μg π' r' - ν π' r')
          have hinner : ∀ π ∈ classSet l π0,
              (∑ r : Fin 2 → X l, |T (fun π' r' => μg π' r' - ν π' r') π r|) =
              (|S_diff| / ZGood l π0) * (pGood l π * Q2_prob l π) := by
            intro π hπ
            have hZp : ZGood l π = ZGood l π0 := hZ_eq π hπ
            have hcp : classSet l π = classSet l π0 := hcl_eq π hπ
            simp only [T, hZp, hZ0, ite_false, hcp]
            change (∑ r : Fin 2 → X l,
              |if goodRoots (K l) π r then S_diff / ZGood l π0 * Q2_prob l π / (V l : ℝ) ^ 2 else 0|) = _
            have hterm : ∀ r : Fin 2 → X l,
                |if goodRoots (K l) π r then S_diff / ZGood l π0 * Q2_prob l π / (V l : ℝ) ^ 2 else 0| =
                if goodRoots (K l) π r then |S_diff| / ZGood l π0 * Q2_prob l π / (V l : ℝ) ^ 2 else 0 := by
              intro r
              by_cases hg : goodRoots (K l) π r
              · simp only [hg, ite_true]
                rw [abs_div, abs_mul, abs_div, abs_of_pos hZ0_pos,
                  abs_of_nonneg (Q2_prob_nonneg l π), abs_of_pos hV2pos]
              · simp [hg]
            simp_rw [hterm]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            dsimp only [pGood]
            ring
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
          change (|S_diff| / ZGood l π0) * ZGood l π0 = |S_diff|
          field_simp [hZ0_pos.ne']
        rw [hsum_cl]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    have hT_dist : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |μg π r - T μg π r|) ≤
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
      calc ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |μg π r - T μg π r|
          ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, (|μg π r - ν π r| + |T μg π r - T ν π r|) := by
            refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => ?_
            rw [hT_fix_ν π r]
            calc |μg π r - T μg π r| = |(μg π r - ν π r) + (ν π r - T μg π r)| := by ring_nf
              _ ≤ |μg π r - ν π r| + |ν π r - T μg π r| := abs_add_le _ _
              _ = |μg π r - ν π r| + |T μg π r - ν π r| := by rw [abs_sub_comm (ν π r)]
        _ = (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |μg π r - ν π r|) +
            (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |T (fun π' r' => μg π' r' - ν π' r') π r|) := by
            simp_rw [Finset.sum_add_distrib, hT_sub]
        _ ≤ (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
            (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
            exact add_le_add happrox (hT_contr.trans happrox)
        _ = 2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
            ring
    have hT_marg : ∀ π : Equiv.Perm (X l),
        (∑ r : Fin 2 → X l, T μg π r) =
          if ZGood l π = 0 then 0 else pGood l π * (MClass l π / ZGood l π) * Q2_prob l π := by
      intro π
      by_cases hZ : ZGood l π = 0
      · simp [T, hZ]
      · simp only [T, hZ, ite_false]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hM : (∑ π' ∈ classSet l π, ∑ r' : Fin 2 → X l, μg π' r') = MClass l π := rfl
        rw [hM]
        dsimp only [pGood]
        ring
    have hmarg_dist : (∑ π : Equiv.Perm (X l),
        |goodMarg1 (K l) l (β l) π -
          (if ZGood l π = 0 then 0 else pGood l π * (MClass l π / ZGood l π) * Q2_prob l π)|) ≤
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
      calc ∑ π : Equiv.Perm (X l),
              |goodMarg1 (K l) l (β l) π -
                (if ZGood l π = 0 then 0 else pGood l π * (MClass l π / ZGood l π) * Q2_prob l π)|
          = ∑ π : Equiv.Perm (X l), |∑ r : Fin 2 → X l, (μg π r - T μg π r)| := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.sum_sub_distrib, hT_marg π]; rfl
        _ ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |μg π r - T μg π r| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ 2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) :=
            hT_dist
    have hpGood_ge : ∀ π : Equiv.Perm (X l), 1 - η l π ≤ pGood l π := fun π => by
      have hbd := badRootProb_le (b := 2) (K l) π
      dsimp only [pGood, η]
      norm_num at hbd ⊢
      linarith
    have hpGood_le : ∀ π : Equiv.Perm (X l), pGood l π ≤ 1 := fun π => by
      dsimp only [pGood]
      rw [div_le_one hV2pos]
      have h1 : (Finset.univ.filter (fun r : Fin 2 → X l => goodRoots (K l) π r)).card ≤
          (Finset.univ : Finset (Fin 2 → X l)).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hZ_half : ∀ π : Equiv.Perm (X l), η l π ≤ (1 / 2 : ℝ) →
        (1 / 2 : ℝ) * (∑ π' ∈ classSet l π, Q2_prob l π') ≤ ZGood l π := by
      intro π hη
      dsimp only [ZGood]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun π' hπ' => ?_
      have hη' : η l π' ≤ (1 / 2 : ℝ) := by
        rw [hη_congr l π' π (Finset.mem_filter.mp hπ').2]; exact hη
      have hp' : (1 / 2 : ℝ) ≤ pGood l π' := by linarith [hpGood_ge π']
      exact mul_le_mul_of_nonneg_right hp' (Q2_prob_nonneg l π')
    have hZ_pos_of_half : ∀ π : Equiv.Perm (X l), η l π ≤ (1 / 2 : ℝ) → 0 < ZGood l π := by
      intro π hη
      have h1 := hZ_half π hη
      have hmem : π ∈ classSet l π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hq : Q2_prob l π ≤ ∑ π' ∈ classSet l π, Q2_prob l π' :=
        Finset.single_le_sum (fun π' _ => Q2_prob_nonneg l π') hmem
      linarith [Q2_prob_pos l π]
    let Low := Finset.univ.filter fun π : Equiv.Perm (X l) => η l π ≤ (1 / 2 : ℝ)
    let High := Finset.univ.filter fun π : Equiv.Perm (X l) => ¬ η l π ≤ (1 / 2 : ℝ)
    have hsplit_sum : (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) =
        (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) +
        (∑ π ∈ High, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun π : Equiv.Perm (X l) => η l π ≤ (1 / 2 : ℝ))]
    have hHigh_le : (∑ π ∈ High, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) ≤
        2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := by
      calc ∑ π ∈ High, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|
          = ∑ π ∈ High, goodMarg1 (K l) l (β l) π := by
            refine Finset.sum_congr rfl fun π hπ => ?_
            have hnot : ¬ η l π ≤ (1 / 2 : ℝ) := (Finset.mem_filter.mp hπ).2
            simp only [f, ite_eq_right hnot, zero_mul, sub_zero, abs_of_nonneg (hgoodMarg_nonneg l π)]
        _ ≤ ∑ π ∈ High, 2 * (η l π * Ferro_conj l (β l) π) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            have hgt : (1 / 2 : ℝ) < η l π := lt_of_not_ge (Finset.mem_filter.mp hπ).2
            have hF_nonneg : 0 ≤ Ferro_conj l (β l) π := Ferro_conj_nonneg l (hβ l).le π
            calc goodMarg1 (K l) l (β l) π ≤ Ferro_conj l (β l) π := hgoodMarg_le l π
              _ = 1 * Ferro_conj l (β l) π := (one_mul _).symm
              _ ≤ (2 * η l π) * Ferro_conj l (β l) π :=
                mul_le_mul_of_nonneg_right (by linarith) hF_nonneg
              _ = 2 * (η l π * Ferro_conj l (β l) π) := by ring
        _ ≤ ∑ π : Equiv.Perm (X l), 2 * (η l π * Ferro_conj l (β l) π) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun π _ _ => by
              have hη_nn : 0 ≤ η l π := by
                dsimp only [η]
                have hsm : 0 ≤ shortCycleMass l (2 * K l) π := by
                  unfold shortCycleMass
                  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
                  split_ifs <;> norm_num
                positivity
              exact mul_nonneg (by norm_num) (mul_nonneg hη_nn (Ferro_conj_nonneg l (hβ l).le π))
        _ = 2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := (Finset.mul_sum _ _ _).symm
    have hLow_le : (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) ≤
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
        2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := by
      have htri : (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) ≤
          (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π -
            pGood l π * (MClass l π / ZGood l π) * Q2_prob l π|) +
          (∑ π ∈ Low, (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun π hπ => ?_
        have hη : η l π ≤ (1 / 2 : ℝ) := (Finset.mem_filter.mp hπ).2
        simp only [f, ite_eq_left hη]
        have hrem_nn : 0 ≤ (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π := by
          refine mul_nonneg (mul_nonneg (sub_nonneg.mpr (hpGood_le π)) ?_) (Q2_prob_nonneg l π)
          exact div_nonneg (Finset.sum_nonneg fun _ _ => hgoodMarg_nonneg l _)
            (hZ_pos_of_half π hη).le
        calc |goodMarg1 (K l) l (β l) π - MClass l π / ZGood l π * Q2_prob l π|
            = |(goodMarg1 (K l) l (β l) π - pGood l π * (MClass l π / ZGood l π) * Q2_prob l π) -
                (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π| := by ring_nf
          _ ≤ |goodMarg1 (K l) l (β l) π - pGood l π * (MClass l π / ZGood l π) * Q2_prob l π| +
              |(1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π| := abs_sub _ _
          _ = |goodMarg1 (K l) l (β l) π - pGood l π * (MClass l π / ZGood l π) * Q2_prob l π| +
              (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π := by
              rw [abs_of_nonneg hrem_nn]
      have hpart1 : (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π -
            pGood l π * (MClass l π / ZGood l π) * Q2_prob l π|) ≤
          2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
        calc ∑ π ∈ Low, |goodMarg1 (K l) l (β l) π -
                pGood l π * (MClass l π / ZGood l π) * Q2_prob l π|
            = ∑ π ∈ Low, |goodMarg1 (K l) l (β l) π -
                (if ZGood l π = 0 then 0 else pGood l π * (MClass l π / ZGood l π) * Q2_prob l π)| := by
              refine Finset.sum_congr rfl fun π hπ => ?_
              have hZne : ZGood l π ≠ 0 := (hZ_pos_of_half π (Finset.mem_filter.mp hπ).2).ne'
              simp [hZne]
          _ ≤ ∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π -
                (if ZGood l π = 0 then 0 else pGood l π * (MClass l π / ZGood l π) * Q2_prob l π)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
          _ ≤ 2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) :=
              hmarg_dist
      have hpart2 : (∑ π ∈ Low, (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π) ≤
          2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := by
        let LowClasses := Low.image (c2K l)
        rw [← Finset.sum_fiberwise_of_maps_to (t := LowClasses) (g := c2K l)
          (fun π hπ => Finset.mem_image_of_mem (c2K l) hπ)]
        calc ∑ c ∈ LowClasses, ∑ π ∈ Low.filter (fun π' => c2K l π' = c),
                (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π
            ≤ ∑ c ∈ LowClasses, ∑ π ∈ Low.filter (fun π' => c2K l π' = c),
                2 * (η l π * Ferro_conj l (β l) π) := by
              refine Finset.sum_le_sum fun c hc => ?_
              obtain ⟨π0, hπ0Low, rfl⟩ := Finset.mem_image.mp hc
              have hη0 : η l π0 ≤ (1 / 2 : ℝ) := (Finset.mem_filter.mp hπ0Low).2
              have hZ0pos : 0 < ZGood l π0 := hZ_pos_of_half π0 hη0
              have hfib : Low.filter (fun π' => c2K l π' = c2K l π0) = classSet l π0 := by
                ext π'
                simp only [Low, classSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨by rw [hη_congr l π' π0 h]; exact hη0, h⟩⟩
              rw [hfib]
              have hcl_eq : ∀ π ∈ classSet l π0, classSet l π = classSet l π0 := fun π hπ => by
                have h := (Finset.mem_filter.mp hπ).2
                ext π'; simp [classSet, h]
              have hterm : ∀ π ∈ classSet l π0,
                  (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π ≤
                  η l π0 * (MClass l π0 / ZGood l π0) * Q2_prob l π := by
                intro π hπ
                have hηeq : η l π = η l π0 := hη_congr l π π0 (Finset.mem_filter.mp hπ).2
                have h1p : 1 - pGood l π ≤ η l π0 := by linarith [hpGood_ge π, hηeq]
                have hMeq : MClass l π = MClass l π0 := by dsimp only [MClass]; rw [hcl_eq π hπ]
                have hZeq : ZGood l π = ZGood l π0 := by dsimp only [ZGood]; rw [hcl_eq π hπ]
                rw [hMeq, hZeq]
                have hMZ : 0 ≤ MClass l π0 / ZGood l π0 :=
                  div_nonneg (Finset.sum_nonneg fun _ _ => hgoodMarg_nonneg l _) hZ0pos.le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1p hMZ) (Q2_prob_nonneg l π)
              have hη0_nn : 0 ≤ η l π0 := by
                dsimp only [η]
                have hsm : 0 ≤ shortCycleMass l (2 * K l) π0 := by
                  unfold shortCycleMass
                  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
                  split_ifs <;> norm_num
                positivity
              have hM0_nn : 0 ≤ MClass l π0 := Finset.sum_nonneg fun _ _ => hgoodMarg_nonneg l _
              calc ∑ π ∈ classSet l π0, (1 - pGood l π) * (MClass l π / ZGood l π) * Q2_prob l π
                  ≤ ∑ π ∈ classSet l π0, η l π0 * (MClass l π0 / ZGood l π0) * Q2_prob l π :=
                    Finset.sum_le_sum hterm
                _ = η l π0 * (MClass l π0 / ZGood l π0) * ∑ π ∈ classSet l π0, Q2_prob l π := by
                    rw [← Finset.mul_sum]
                _ ≤ η l π0 * (MClass l π0 / ZGood l π0) * (2 * ZGood l π0) := by
                    have h2Z : ∑ π ∈ classSet l π0, Q2_prob l π ≤ 2 * ZGood l π0 := by
                      linarith [hZ_half π0 hη0]
                    exact mul_le_mul_of_nonneg_left h2Z
                      (mul_nonneg hη0_nn (div_nonneg hM0_nn hZ0pos.le))
                _ = 2 * η l π0 * MClass l π0 := by
                    field_simp [hZ0pos.ne']
                _ = ∑ π ∈ classSet l π0, 2 * (η l π * goodMarg1 (K l) l (β l) π) := by
                    dsimp only [MClass]
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun π hπ => ?_
                    rw [hη_congr l π π0 (Finset.mem_filter.mp hπ).2]
                    ring
                _ ≤ ∑ π ∈ classSet l π0, 2 * (η l π * Ferro_conj l (β l) π) := by
                    refine Finset.sum_le_sum fun π hπ => ?_
                    have hηp : 0 ≤ η l π := by
                      rw [hη_congr l π π0 (Finset.mem_filter.mp hπ).2]; exact hη0_nn
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hgoodMarg_le l π) hηp) (by norm_num)
          _ = ∑ π ∈ Low, 2 * (η l π * Ferro_conj l (β l) π) :=
              Finset.sum_fiberwise_of_maps_to (t := LowClasses) (g := c2K l)
                (fun π hπ => Finset.mem_image_of_mem (c2K l) hπ) _
          _ ≤ ∑ π : Equiv.Perm (X l), 2 * (η l π * Ferro_conj l (β l) π) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun π _ _ => by
                have hη_nn : 0 ≤ η l π := by
                  dsimp only [η]
                  have hsm : 0 ≤ shortCycleMass l (2 * K l) π := by
                    unfold shortCycleMass
                    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
                    split_ifs <;> norm_num
                  positivity
                exact mul_nonneg (by norm_num) (mul_nonneg hη_nn (Ferro_conj_nonneg l (hβ l).le π))
          _ = 2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := (Finset.mul_sum _ _ _).symm
      exact htri.trans (add_le_add hpart1 hpart2)
    have hEη : (∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π) =
        2 * av0 l (β l) (shortCycleMass l (2 * K l)) +
          ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ) := by
      dsimp only [η]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ π : Equiv.Perm (X l), 2 * shortCycleMass l (2 * K l) π * Ferro_conj l (β l) π) =
          2 * av0 l (β l) (shortCycleMass l (2 * K l)) := by
        rw [← Ferro_conj_avg_eq l (shortCycleMass l (2 * K l)) (fun γ σ => shortCycleMass_conj γ σ),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => by ring
      have h2 : (∑ π : Equiv.Perm (X l),
            ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ) * Ferro_conj l (β l) π) =
          ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ) := by
        rw [← Finset.mul_sum, Ferro_conj_sum_eq_one l (hβ l).le, mul_one]
      rw [h1, h2]
    rw [hsplit_sum]
    calc (∑ π ∈ Low, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) +
          (∑ π ∈ High, |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|)
        ≤ (2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
            2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π) +
          2 * ∑ π : Equiv.Perm (X l), η l π * Ferro_conj l (β l) π := add_le_add hLow_le hHigh_le
      _ = 2 * (((V l : ℝ) + 1) * (((V l).descFactorial 2 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
          4 * (2 * av0 l (β l) (shortCycleMass l (2 * K l)) +
            ((2 * (2 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)) := by
          rw [hEη]; ring

/-! ### m = 2 good-set approximation and Theorem 4 -/

private lemma unforcedLaw2_gap_good_approx
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    ∀ᶠ l in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (β l / 2),
      ∃ ψ : Equiv.Perm (X l) → ℝ,
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |(if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
            (if goodRoots (K l) π r then ψ π * Q2_prob l π / (V l : ℝ) ^ 4 else 0)|)
          ≤ ((V l : ℝ) + 1) * (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
  have h4 := hK.2.2 4 (by omega) (1 / 2) (by norm_num)
  refine h4.mono fun l hl Δ hΔ => ?_
  have hΔ0 : 0 ≤ Δ := hΔ.1
  have hΔhalf : Δ ≤ β l / 2 := hΔ.2
  have hv_lo : (1 / 2 : ℝ) * β l ≤ β l - Δ := by linarith
  have hv_hi : β l - Δ ≤ β l := by linarith
  obtain ⟨g_fn, hgV, hginv, hgbnd⟩ := hl (β l - Δ) hv_lo hv_hi
  have hF_ex : ∀ (u : Fin 4 ↪ X l) (A₂ : Equiv.Perm (X l)), ∃ F : Equiv.Perm (X l) → ℝ,
      (∀ π₁ π₂ : Equiv.Perm (X l),
        (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) → F π₁ = F π₂) ∧
      (∀ σ : Equiv.Perm (X l), goodRoots (K l) σ u → g_fn u A₂⁻¹ σ = F σ) := fun u A₂ =>
    arrow_graph_exists_shortCycle_fn (K l) u (g_fn u A₂⁻¹) (hgV u A₂⁻¹) (hginv u A₂⁻¹)
  let F_u : (Fin 4 ↪ X l) → Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ := fun u A₂ =>
    Classical.choose (hF_ex u A₂)
  have hFu_cyc : ∀ (u : Fin 4 ↪ X l) (A₂ π₁ π₂ : Equiv.Perm (X l)),
      (∀ k ≤ K l, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
      F_u u A₂ π₁ = F_u u A₂ π₂ := fun u A₂ => (Classical.choose_spec (hF_ex u A₂)).1
  have hFu_eq : ∀ (u : Fin 4 ↪ X l) (A₂ σ : Equiv.Perm (X l)),
      goodRoots (K l) σ u → g_fn u A₂⁻¹ σ = F_u u A₂ σ :=
    fun u A₂ => (Classical.choose_spec (hF_ex u A₂)).2
  have h4leV : 4 ≤ V l := by have := V_ge_27 l; omega
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h4leV
  have hE_pos : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  have hbg_pos : (0 : ℝ) < bg l (β l) wt0 := bg_wt0_pos l (hβ l).le
  have hV_pos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  let Cpref : ℝ := ((V l : ℝ) + 1) /
    (bg l (β l) wt0 * (((V l).descFactorial 4 : ℕ) : ℝ) * (Fintype.card (E l) : ℝ) ^ 2)
  have hCpref_nonneg : 0 ≤ Cpref := by positivity
  let termF : E l → E l → Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ := fun e₁ e₂ A₂ π =>
    if hu : Function.Injective (pairTuple e₁ e₂ A₂) then
      p0 l Δ A₂ * F_u ⟨pairTuple e₁ e₂ A₂, hu⟩ A₂ π
    else 0
  let ψ : Equiv.Perm (X l) → ℝ := fun π =>
    Cpref * (V l : ℝ) ^ 4 * ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), termF e₁ e₂ A₂ π
  refine ⟨ψ, ?_⟩
  have hψ_div : ∀ π, ψ π * Q2_prob l π / (V l : ℝ) ^ 4 =
      Cpref * Q2_prob l π * ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), termF e₁ e₂ A₂ π :=
    fun π => by
      dsimp only [ψ]
      field_simp [hV_pos.ne']
  let termG : E l → E l → Equiv.Perm (X l) → Equiv.Perm (X l) → (Fin 4 ↪ X l) → ℝ :=
    fun e₁ e₂ A₂ π r =>
      if hu : Function.Injective (pairTuple e₁ e₂ A₂) then
        p0 l Δ A₂ * g_fn ⟨pairTuple e₁ e₂ A₂, hu⟩ A₂⁻¹
          ((choosePerm ⟨pairTuple e₁ e₂ A₂, hu⟩ r)⁻¹ * π * choosePerm ⟨pairTuple e₁ e₂ A₂, hu⟩ r)
      else 0
  have hpt_le : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 ↪ X l),
      (if goodRoots (K l) π r
        then |unforcedLaw2_gap l (β l) Δ π r - ψ π * Q2_prob l π / (V l : ℝ) ^ 4|
        else 0) ≤
      Cpref * Q2_prob l π *
        ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l),
          |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r| := by
    intro π r
    by_cases hg : goodRoots (K l) π r
    · simp only [hg, ite_true, unforcedLaw2_gap_eq_conjAvg (hβ l).le π r, hψ_div π]
      have hF_match : ∀ (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)),
          termF e₁ e₂ A₂ π = termG e₁ e₂ A₂ π r := by
        intro e₁ e₂ A₂
        dsimp only [termF, termG]
        by_cases hu : Function.Injective (pairTuple e₁ e₂ A₂)
        · rw [dite_eq_left hu, dite_eq_left hu]
          let u : Fin 4 ↪ X l := ⟨pairTuple e₁ e₂ A₂, hu⟩
          congr 1
          have hgood_u : goodRoots (K l) ((choosePerm u r)⁻¹ * π * choosePerm u r) u := by
            have hcomp : (choosePerm u r) ∘ u = r := funext (choosePerm_spec u r)
            have h1 := goodRoots_conj (K l) (choosePerm u r)
              ((choosePerm u r)⁻¹ * π * choosePerm u r) u
            have h2 : choosePerm u r * ((choosePerm u r)⁻¹ * π * choosePerm u r) *
                (choosePerm u r)⁻¹ = π := by group
            rw [h2, hcomp] at h1
            exact h1.mp hg
          rw [hFu_eq u A₂ _ hgood_u]
          refine hFu_cyc u A₂ _ _ fun k _ => ?_
          simpa only [inv_inv] using (shortCycleCount_conj (choosePerm u r)⁻¹ π).symm
        · rw [dite_eq_right hu, dite_eq_right hu]
      simp_rw [hF_match]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₂ _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    · simp only [hg, ite_false]
      exact mul_nonneg (mul_nonneg hCpref_nonneg (Q2_prob_nonneg l π))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have herr_term : ∀ (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)) (r : Fin 4 ↪ X l),
      (∑ π : Equiv.Perm (X l), Q2_prob l π * |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r|) ≤
      p0 l Δ A₂ * ((((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) := by
    intro e₁ e₂ A₂ r
    by_cases hu : Function.Injective (pairTuple e₁ e₂ A₂)
    · let u : Fin 4 ↪ X l := ⟨pairTuple e₁ e₂ A₂, hu⟩
      have hrew : ∀ π : Equiv.Perm (X l),
          Q2_prob l π * |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r| =
          p0 l Δ A₂ * (Q2_prob l π *
            |conjAvg u (fun σ => L_heat l (β l - Δ) (σ * A₂⁻¹))
                ((choosePerm u r)⁻¹ * π * choosePerm u r) -
              g_fn u A₂⁻¹ ((choosePerm u r)⁻¹ * π * choosePerm u r)|) := fun π => by
        unfold pairTermL
        dsimp only [termG]
        rw [dite_eq_left hu, dite_eq_left hu, ← mul_sub, abs_mul, abs_of_nonneg (p0_nonneg l hΔ0 A₂)]
        ring
      simp_rw [hrew, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (p0_nonneg l hΔ0 A₂)
      rw [sum_Q2_conj_equiv (choosePerm u r)
        (fun σ => |conjAvg u (fun τ => L_heat l (β l - Δ) (τ * A₂⁻¹)) σ - g_fn u A₂⁻¹ σ|)]
      exact trunc_single_le h4leV (β l - Δ) g_fn hgbnd u A₂⁻¹
    · have h0 : ∀ π : Equiv.Perm (X l),
          Q2_prob l π * |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r| = 0 := fun π => by
        unfold pairTermL
        dsimp only [termG]
        rw [dite_eq_right hu, dite_eq_right hu, sub_self, abs_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun π _ => h0 π)]
      exact mul_nonneg (p0_nonneg l hΔ0 A₂) (by positivity)
  calc ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |(if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
            (if goodRoots (K l) π r then ψ π * Q2_prob l π / (V l : ℝ) ^ 4 else 0)|
      = ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 ↪ X l,
          if goodRoots (K l) π r
          then |unforcedLaw2_gap l (β l) Δ π r - ψ π * Q2_prob l π / (V l : ℝ) ^ 4|
          else 0 := Finset.sum_congr rfl fun π _ =>
            sum_goodRoots_eq_sum_emb (K l) π (unforcedLaw2_gap l (β l) Δ π)
              (fun _ => ψ π * Q2_prob l π / (V l : ℝ) ^ 4)
    _ ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 ↪ X l,
          Cpref * Q2_prob l π *
            ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l),
              |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r| :=
        Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => hpt_le π r
    _ = Cpref * ∑ r : Fin 4 ↪ X l, ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l),
          ∑ π : Equiv.Perm (X l), Q2_prob l π * |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r| :=
        sum_pull_const_swap5 Cpref (Q2_prob l) fun π r e₁ e₂ A₂ =>
          |pairTermL (β l) Δ e₁ e₂ A₂ π r - termG e₁ e₂ A₂ π r|
    _ ≤ Cpref * ∑ _r : Fin 4 ↪ X l, ∑ _e₁ : E l, ∑ _e₂ : E l, ∑ A₂ : Equiv.Perm (X l),
          p0 l Δ A₂ * ((((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e₁ _ =>
            Finset.sum_le_sum fun e₂ _ => Finset.sum_le_sum fun A₂ _ => herr_term e₁ e₂ A₂ r)
          hCpref_nonneg
    _ = (((V l : ℝ) + 1) / bg l (β l) wt0) *
          (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
        have hinner : (∑ A₂ : Equiv.Perm (X l),
            p0 l Δ A₂ * ((((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)))) =
            (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
          rw [← Finset.sum_mul, p0_sum_eq_one l Δ, one_mul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Fintype.card_embedding_eq, card_X l, Fintype.card_fin]
        dsimp only [Cpref]
        field_simp [hbg_pos.ne', hdesc_pos.ne', hE_pos.ne']
    _ ≤ ((V l : ℝ) + 1) * (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
        have hle : ((V l : ℝ) + 1) / bg l (β l) wt0 ≤ (V l : ℝ) + 1 :=
          div_le_self (by positivity) (bg_wt0_ge_one l (hβ l).le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (by positivity)

/-- (Ar9) for m = 2: uniformly over all Δ ∈ [0, β l / 2], the good-root part of
unforcedLaw2_gap decouples in TV from its π-marginal × U_4. -/
theorem good_part_decoupling_m2_gap
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (β l / 2),
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |(if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
          goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4|) < ε := by
  intro ε hε
  have hbound : Tendsto (fun l : ℕ =>
      2 * (((V l : ℝ) + 1) * (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
        2 * (4 : ℝ) * av0 l (β l) (shortCycleMass l (2 * K l)) +
        2 * ((4 * (4 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ))
      atTop (nhds 0) := by
    have ht1 : Tendsto (fun l : ℕ =>
        2 * (((V l : ℝ) + 1) * (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))))
        atTop (nhds 0) := by
      simpa using (trunc_err_tendsto_zero (b := 4) (by omega)).const_mul 2
    have ht2 : Tendsto (fun l : ℕ =>
        2 * (4 : ℝ) * av0 l (β l) (shortCycleMass l (2 * K l)))
        atTop (nhds 0) := by
      simpa using hK.2.1.const_mul (2 * (4 : ℝ))
    have ht3 : Tendsto (fun l : ℕ =>
        2 * ((4 * (4 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ))
        atTop (nhds 0) := by
      have hrew : (fun l : ℕ => 2 * ((4 * (4 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ)) =
          fun l : ℕ => 48 * ((K l : ℝ) / (V l : ℝ)) + 24 * ((1 : ℝ) / (V l : ℝ)) := by
        funext l
        push_cast
        ring
      rw [hrew]
      simpa using (hK.1.const_mul 48).add (inv_V_tendsto_zero.const_mul 24)
    simpa using (ht1.add ht2).add ht3
  have hlt_ev : ∀ᶠ l in atTop,
      2 * (((V l : ℝ) + 1) * (((V l).descFactorial 4 : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))) +
        2 * (4 : ℝ) * av0 l (β l) (shortCycleMass l (2 * K l)) +
        2 * ((4 * (4 - 1) * (2 * K l + 1) : ℕ) : ℝ) / (V l : ℝ) < ε :=
    hbound.eventually (gt_mem_nhds hε)
  refine ((unforcedLaw2_gap_good_approx β hβ K hK).and hlt_ev).mono fun l ⟨happrox_all, hlt⟩ Δ hΔ => ?_
  obtain ⟨ψ, happrox⟩ := happrox_all Δ hΔ
  have hΔleB : Δ ≤ β l := hΔ.2.trans (by linarith [hβ l])
  have hdec := good_part_decoupling_of_approx (b := 4) (β l) (hβ l).le (K l)
    (unforcedLaw2_gap l (β l) Δ)
    (unforcedLaw2_gap_nonneg l hΔ.1 hΔleB)
    (unforcedLaw2_gap_pi_marg l (β l) Δ)
    ψ _ happrox
  exact lt_of_le_of_lt hdec hlt

end FerroBridge
