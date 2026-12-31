import Mathlib
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistExtract

/-
Adapted from WindowCouplingPrep.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Use both continuations at the same uniformly shuffled initial permutation.
Right translation by the first segment update reduces the product to the
original disjoint-swap kernel with the sum of the two effective counts.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section


lemma abs_mean_prod {k : ℕ} (f g F G : Equiv.Perm (Fin k) → ℝ)
    (hf : ∀ π, |f π| ≤ 1) (hG : ∀ π, |G π| ≤ 1) :
    |unifK k (fun τ => f τ * g τ) - unifK k (fun τ => F τ * G τ)| ≤
      unifK k (fun τ => |f τ - F τ|) + unifK k (fun τ => |g τ - G τ|) := by
  rw [← unifK_sub, ← unifK_add]
  have h : ∀ a : Equiv.Perm (Fin k) → ℝ, |unifK k a| ≤ unifK k (fun π => |a π|) := by
    intro a
    unfold unifK
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  refine (h _).trans (unifK_mono fun τ => ?_)
  calc
    |f τ * g τ - F τ * G τ| = |(f τ - F τ) * G τ + f τ * (g τ - G τ)| := by ring_nf
    _ ≤ |(f τ - F τ) * G τ| + |f τ * (g τ - G τ)| := abs_add_le _ _
    _ ≤ |f τ - F τ| * 1 + 1 * |g τ - G τ| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))
    _ = _ := by ring

lemma paired_change {k : ℕ} (F : Equiv.Perm (Fin k) → ℝ) (S ρ₁ ρ₂ : Equiv.Perm (Fin k)) :
    unifK k (fun τ => F (S * τ * ρ₁) * F (S * τ * ρ₂)) =
    unifK k (fun π => F π * F (π * (ρ₁⁻¹ * ρ₂))) := by
  rw [unifK_mul_left k S (fun π => F (π * ρ₁) * F (π * ρ₂))]
  rw [← unifK_mul_right k ρ₁ (fun π => F π * F (π * (ρ₁⁻¹ * ρ₂)))]
  simp only [← mul_assoc, mul_inv_cancel_right]

def leftNet (d l : ℕ) {i j h : ℕ} (hij : i+j=h) (e : Fin h → E d l) :=
  net d l i (e ∘ Fin.cast hij ∘ Fin.castAdd j)

def rightNet (d l : ℕ) {i j h : ℕ} (hij : i+j=h) (e : Fin h → E d l) :=
  net d l j (e ∘ Fin.cast hij ∘ Fin.natAdd i)

lemma paired_pointwise {d l r k R a_h h i j : ℕ} (hij : i+j=h)
    (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let m := ballEffCount d l R a_h h e n w
    let F := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |unifK k (fun τ =>
        g (ranks d l ((σ * liftPerm T hT τ) * leftNet d l hij e)) *
        g (ranks d l ((σ * liftPerm T hT τ) * rightNet d l hij e))) -
      unifK k (fun π => F π * ((K_op k)^[m] F π))| ≤
      2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
      2 * Real.sqrt (∑ v : Fin k, (segWeight σ T hT v) ^ 2) +
      (∑ v : Fin h, (segWeightAt σ T hT (e v).1 + segWeightAt σ T hT (edgeEnd2 (e v)))) +
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by
  subst h
  intro σ T hT m F
  let e₁ := e ∘ Fin.castAdd j
  let e₂ := e ∘ Fin.natAdd i
  let m₁ := ballEffCount d l R a_h i e₁ n w
  let m₂ := ballEffCount d l R a_h j e₂ n w
  have hm : m = m₁ + m₂ := count_split e w
  obtain ⟨hs₁, hg₁⟩ := good_restrict hsep hgood (Fin.castAdd j) (Fin.castAdd_injective _ _)
  obtain ⟨hs₂, hg₂⟩ := good_restrict hsep hgood (Fin.natAdd i) (Fin.natAdd_injective _ _)
  obtain ⟨x,y,hx,hy,hxy,he₁,hr₁⟩ := extract_owned hk1 hR hs₁ hg₁ hη
  obtain ⟨a,b,ha,hb,hab,he₂,hr₂⟩ := extract_owned hk1 hR hs₂ hg₂ hη
  obtain ⟨u,v,hu,hv,huv,hsw⟩ := pairedSwaps x y a b hx hy hxy ha hb hab (fun s t =>
    ⟨owned_disjoint hgood (he₁ s).1 (he₂ t).1, owned_disjoint hgood (he₁ s).1 (he₂ t).2,
      owned_disjoint hgood (he₁ s).2 (he₂ t).1, owned_disjoint hgood (he₁ s).2 (he₂ t).2⟩)
  let S := segPerm σ T hT
  let ρ₁ := sw x y
  let ρ₂ := sw a b
  let f₁ := fun τ => g (ranks d l ((σ * liftPerm T hT τ) * net d l i e₁))
  let f₂ := fun τ => g (ranks d l ((σ * liftPerm T hT τ) * net d l j e₂))
  let D := fun π : Equiv.Perm (Fin k) =>
    (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
        (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  let wt := fun p : E d l => segWeightAt σ T hT p.1 + segWeightAt σ T hT (edgeEnd2 p)
  let L := Real.sqrt (∑ v : Fin k, (segWeight σ T hT v)^2)
  have bd (ρ : Equiv.Perm (Fin k)) : unifK k (fun τ => D (S * τ * ρ)) ≤ L := by
    rw [unifK_mul_left k S (fun π => D (π * ρ)), unifK_mul_right k ρ D]
    exact unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
  have h₁ : unifK k (fun τ => |f₁ τ - F (S * τ * ρ₁)|) ≤
      (i : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
      L + (∑ s : Fin i, wt (e₁ s)) + |cutMass σ T hT - η| := by
    have hp : ∀ τ, |f₁ τ - F (S * τ * ρ₁)| ≤
        (i : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
        D (S * τ * ρ₁) + (∑ s : Fin i, wt (e₁ s)) + |cutMass σ T hT - η| :=
      fun τ => by apply hg.2; intro p; exact hr₁ τ p
    refine (unifK_mono hp).trans ?_
    simp_rw [unifK_add, unifK_const]
    exact add_le_add_left (add_le_add_left (add_le_add_right (bd ρ₁) _) _) _
  have h₂ : unifK k (fun τ => |f₂ τ - F (S * τ * ρ₂)|) ≤
      (j : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
      L + (∑ s : Fin j, wt (e₂ s)) + |cutMass σ T hT - η| := by
    have hp : ∀ τ, |f₂ τ - F (S * τ * ρ₂)| ≤
        (j : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
        D (S * τ * ρ₂) + (∑ s : Fin j, wt (e₂ s)) + |cutMass σ T hT - η| :=
      fun τ => by apply hg.2; intro p; exact hr₂ τ p
    refine (unifK_mono hp).trans ?_
    simp_rw [unifK_add, unifK_const]
    exact add_le_add_left (add_le_add_left (add_le_add_right (bd ρ₂) _) _) _
  have hstep := (abs_mean_prod f₁ f₂ (fun τ => F (S * τ * ρ₁)) (fun τ => F (S * τ * ρ₂))
    (fun _ => hg.1 _) (fun _ => hg.1 _)).trans (add_le_add h₁ h₂)
  rw [paired_change F S ρ₁ ρ₂] at hstep
  have hsw' : ρ₁⁻¹ * ρ₂ = sw u v := hsw
  rw [hsw'] at hstep
  have hF : ∀ γ π, F (γ * π * γ⁻¹) = F π := by
    intro γ π
    dsimp only [F]
    congr 1
    funext i
    rw [ranksK_conj_inv]
  have hs := unifK_distinct_swaps_sub_K_op_iter_le hk1 F (fun _ => hg.1 _) hF u v hu hv huv
  have heff : m₁ + m₂ ≤ i+j := by
    rw [← hm]
    classical
    dsimp only [m, ballEffCount]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hf : 4 * ((m₁ + m₂ : ℕ) : ℝ)^2 / k ≤ 4 * ((i + j : ℕ) : ℝ)^2 / k := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast heff) _) (by norm_num))
      (by positivity)
  have hwt : (∑ s : Fin (i+j), wt (e s)) =
      (∑ s : Fin i, wt (e₁ s)) + ∑ s : Fin j, wt (e₂ s) := Fin.sum_univ_add _
  change |unifK k (fun τ => f₁ τ * f₂ τ) - unifK k (fun π => F π * ((K_op k)^[m] F π))| ≤
    2 * maxUncut σ T + 2 * |cutMass σ T hT - η| + 2 * L +
    (∑ s : Fin (i+j), wt (e s)) + ((i+j : ℕ) : ℝ) * a_h / V d l +
    4 * ((i+j : ℕ) : ℝ)^2 / k
  rw [hm,hwt]
  refine (abs_sub_le _ (unifK k (fun π => F π * F (π * sw u v))) _).trans
    ((add_le_add hstep (hs.trans hf)).trans ?_)
  rw [Nat.cast_add]
  exact le_of_eq (by ring)

end
end History726
