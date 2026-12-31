import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PSingle
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistPairPoint

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}




/-
Paired-swap indexing adapted from History726 and WindowCouplingPrep.lean
by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: keep the unmarked-support property of both sides in the witness
and couple their two physical observations to a common shuffled state.
-/

open History726 Hide801

lemma p_pair_join {n : ℕ} (x y : Fin m → Fin k) (a b : Fin n → Fin k)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (h : ∀ i j, x i ≠ a j ∧ x i ≠ b j ∧ y i ≠ a j ∧ y i ≠ b j)
    {P : Fin k → Prop} (h₁ : ∀ i, P (x i) ∧ P (y i)) (h₂ : ∀ i, P (a i) ∧ P (b i)) :
    ∃ u v : Fin (m+n) → Fin k, Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i, P (u i) ∧ P (v i)) ∧ (sw x y)⁻¹ * sw a b = sw u v := by
  refine ⟨Fin.append (x ∘ Fin.rev) a, Fin.append (y ∘ Fin.rev) b,
    Fin.append_injective_iff.mpr ⟨hx.comp Fin.rev_injective,ha,fun i j => (h i.rev j).1⟩,
    Fin.append_injective_iff.mpr ⟨hy.comp Fin.rev_injective,hb,fun i j => (h i.rev j).2.2.2⟩,?_,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [Fin.append_left,
      Fin.append_right,Function.comp_apply]
    · exact hxy _ _
    · exact (h _ _).2.1
    · exact (h _ _).2.2.1.symm
    · exact hab _ _
  · intro i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
    · exact h₁ _
    · exact h₂ _
  · rw [sw_append,sw_rev]

lemma p_err_two {s : ℕ} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {I : ℝ} (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (root : Fin r → X d l) (u v : Fin m → Fin r) (γ : Perm (Fin m)) (σ : Perm (X d l)) :
    |err root s u v γ f I σ| ≤ 2 := by
  unfold err
  split
  · refine (abs_sub _ _).trans ?_
    split
    · exact (add_le_add (hf _ _) hI).trans (by norm_num)
    · rw [abs_zero,zero_add]
      exact hI.trans (by norm_num)
  · norm_num

lemma p_product {D : ℝ} (f g F G : Perm (Fin k) → ℝ)
    (hf : ∀ π, |f π| ≤ 2) (hG : ∀ π, |G π| ≤ 2)
    (ha : ∀ π, |f π - F π| ≤ D) (hb : ∀ π, |g π - G π| ≤ D) :
    |unifK k (fun τ => f τ * g τ) - unifK k (fun τ => F τ * G τ)| ≤ 4 * D := by
  rw [← unifK_sub]
  have H (a : Perm (Fin k) → ℝ) : |unifK k a| ≤ unifK k (fun π => |a π|) := by
    unfold unifK
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine (H _).trans (le_trans (b:=unifK k (fun _ => 4 * D)) (unifK_mono fun τ => ?_)
    (unifK_const _ _).le)
  calc
    |f τ * g τ - F τ * G τ| = |(f τ - F τ) * G τ + f τ * (g τ - G τ)| := by ring_nf
    _ ≤ |(f τ - F τ) * G τ| + |f τ * (g τ - G τ)| := abs_add_le _ _
    _ ≤ D * 2 + 2 * D := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (ha _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (ha τ)))
        (mul_le_mul (hf _) (hb _) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem p_paired {d l r m k p h i j n R a s : ℕ} (hij : i+j=h)
    (hk : 1 ≤ k) (hR : 8 ≤ R) {z : X d l} {t : BoxInj d l p k}
    {e : Fin h → E d l} {w : Fin n → E d l} (hsep : PairSep d l R h e)
    (hgood : GoodH d l p k R a h z t e n w)
    {root : Fin r → X d l}
    (hguard : PGuard root e a s (net d l n w) (shiftedCut t z) (shiftedCut_injective t z))
    (hsafe : Safe root s (net d l n w) (shiftedCut t z))
    (u v : Fin m → Fin r) (γ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    {I ε L : ℝ} (hI : |I| ≤ 1) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hmod : ModTest f ε L) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let F := err root s u v γ f I
    let F' := fun π => F (σ * liftPerm T hT π)
    let N := ballEffCount d l R a h e n w
    ∃ x y : Fin N → Fin k, Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧
      (∀ i, ¬ Marked root σ T hT (x i) ∧ ¬ Marked root σ T hT (y i)) ∧
      |unifK k (fun π => F ((σ * liftPerm T hT π) * leftNet d l hij e) *
                         F ((σ * liftPerm T hT π) * rightNet d l hij e)) -
       unifK k (fun π => F' π * F' (π * sw x y))| ≤
        4 * (ε + L * (4 * (h:ℝ) * (size σ T hT + (a:ℝ) / V d l))) := by
  subst h
  intro σ T hT F F' N
  let e₁ := e ∘ Fin.castAdd j
  let e₂ := e ∘ Fin.natAdd i
  let m₁ := ballEffCount d l R a i e₁ n w
  let m₂ := ballEffCount d l R a j e₂ n w
  have hm : N = m₁ + m₂ := count_split e w
  obtain ⟨hs₁,hg₁⟩ := good_restrict hsep hgood (Fin.castAdd j) (Fin.castAdd_injective _ _)
  obtain ⟨hs₂,hg₂⟩ := good_restrict hsep hgood (Fin.natAdd i) (Fin.natAdd_injective _ _)
  have h₁ := hguard.restrict (Fin.castAdd j)
  have h₂ := hguard.restrict (Fin.natAdd i)
  obtain ⟨x,y,hx,hy,hxy,he₁,hr₁⟩ :=
    p_single hk hR hs₁ hg₁ h₁ hsafe u v γ (I:=I) hε hL hmod
  obtain ⟨b,c,hb,hc,hbc,he₂,hr₂⟩ :=
    p_single hk hR hs₂ hg₂ h₂ hsafe u v γ (I:=I) hε hL hmod
  obtain ⟨U,W,hu,hw,huw,hfree,hsw⟩ := p_pair_join x y b c hx hy hxy hb hc hbc (fun s t =>
    ⟨owned_disjoint hgood (he₁ s).1 (he₂ t).1, owned_disjoint hgood (he₁ s).1 (he₂ t).2,
      owned_disjoint hgood (he₁ s).2 (he₂ t).1, owned_disjoint hgood (he₁ s).2 (he₂ t).2⟩)
    (P:=fun q => ¬ Marked root σ T hT q)
    (fun s => ⟨fun ⟨v,hv⟩ => h₁.1 v _ (he₁ s).1 hv,fun ⟨v,hv⟩ => h₁.1 v _ (he₁ s).2 hv⟩)
    (fun s => ⟨fun ⟨v,hv⟩ => h₂.1 v _ (he₂ s).1 hv,fun ⟨v,hv⟩ => h₂.1 v _ (he₂ s).2 hv⟩)
  rw [hm]
  refine ⟨U,W,hu,hw,huw,hfree,?_⟩
  have hmean := paired_change F' 1 (sw x y) (sw b c)
  simp only [one_mul,hsw] at hmean
  rw [← hmean]
  have mono (q : ℕ) (hq : q ≤ i+j) :
      ε + L * (4 * (q:ℝ) * (size σ T hT + (a:ℝ) / V d l)) ≤
      ε + L * (4 * ((i+j:ℕ):ℝ) * (size σ T hT + (a:ℝ) / V d l)) := by
    have hnon : 0 ≤ size σ T hT := Real.sqrt_nonneg _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq)
        (by norm_num)) (by positivity)) hL)
  exact p_product _ _ _ _
    (fun π => p_err_two hf hI root u v γ _) (fun π => p_err_two hf hI root u v γ _)
    (fun π => (hr₁ π).trans (mono i (by omega)))
    (fun π => (hr₂ π).trans (mono j (by omega)))

end
end Mask847
