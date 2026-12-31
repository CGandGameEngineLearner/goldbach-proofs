import Conjectures.EdgePublic.TothHiddenClockThreshold.NecGrid
import Conjectures.EdgePublic.TothHiddenClockThreshold.NecLimit
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Finset Topology Filter
open scoped Classical
noncomputable section

set_option maxHeartbeats 600000 in
theorem necessary {d : ℕ} (hd : 0 < d) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E d l) (t : ℕ → W0 → ℕ → ℝ) :
    let num := fun l w (u : E d l) (A : Set ℝ) =>
      ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
    let endp := fun l w => ((List.range (N l w)).map (fun j => step d l (e l w j))).reverse.prod
    (∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧ (∀ j, j < k → t l w j < t l w k)) →
    (∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
    (∀ l, Usha409.countLaw β ρ (num l)) →
    ∀ B : ∀ l, E d l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
    (∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      ∀ (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ),
      (∀ l j, MeasurableSet (A l j)) →
      ∀ g : ℕ → W0 → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
      (∀ l w v, (∀ j, num l w (u l j) (A l j \ B l (u l j)) =
        num l v (u l j) (A l j \ B l (u l j))) → g l w = g l v) →
      Tendsto (fun l => ∫ w, g l w*(f (ranks d l (endp l w))-
        ∫ θ, f (fun i => η*P θ i) ∂ν) ∂ρ) atTop (𝓝 0)) →
    Tendsto (fun l => ∑ u : E d l, (volume (B l u)).toReal) atTop atTop := by
  intro num' endp' ht hm hl B hB hsep
  let Y (l : ℕ) (w : W0) := ranks d l (endp' l w) 0
  have hY (l) : Measurable (Y l) :=
    endp_meas hd hβ (N l) (e l) (t l) (ht l) (hm l) (fun σ => ranks d l σ 0)
  have hx : Measurable (fun θ => η * P θ 0) :=
    measurable_const.mul ((measurable_pi_apply 0).comp hP)
  have : NullSingletonClass TothMixing.unif1 := by
    unfold TothMixing.unif1
    infer_instance
  have hatom := no_atom_max hU TothMixing.unif1 (TothMixing.law_U_fin hU hu hlaw) hu hp hη
  refine tendsto_atTop.2 fun C => ?_
  let δ := Real.exp (-C) / 6
  have hδ : 0 < δ := by unfold δ; positivity
  choose K hK using fun l => grid_choice hd hβ ρ (N l) (e l) (t l) (ht l) (hm l) (hl l)
    (B l) (hB l) hδ
  let code (l : ℕ) := grid β (N l) (e l) (t l) (B l) (K l)
  let read (l : ℕ) (c : E d l → Fin (K l) → ℕ) := ranks d l (Usha409.decode hd (K l) c) 0
  have hc (l) : Measurable (code l) :=
    grid_meas (N l) (e l) (t l) (hm l) (B l) (fun u => (hB l u).1) β (K l)
  have hr (l c) : read l c ∈ Set.Icc (0:ℝ) 1 := rank_cube _ _
  let k (l : ℕ) := Fintype.card (E d l × Fin (K l))
  let a (l : ℕ) : Fin (k l) ≃ E d l × Fin (K l) := (Fintype.equivFin _).symm
  have he : ∀ᶠ l in atTop, ρ.real {w | Y l w = read l (code l w)} ≤ 4 * δ := by
    refine no_predict hx hatom hY code hc read hr ?_ hδ
    intro f hf hb g hg hv
    refine hsep (fun x => f (x 0)) (hf.comp (continuous_apply 0)) (fun x => hb _)
      k (fun l j => (a l j).1) (fun l j => Usha409.slot β (K l) (a l j).2)
      (fun _ _ => measurableSet_Ioc) g hg ?_
    intro l w v h
    apply hv l w v
    funext u i
    obtain ⟨j,hj⟩ := (a l).surjective (u,i)
    have hh := h j
    rw [hj] at hh
    exact hh
  filter_upwards [he] with l h
  have hh := (hK l).trans (add_le_add h le_rfl)
  apply neg_le_neg_iff.mp
  apply Real.exp_le_exp.mp
  exact hh.trans (by unfold δ; linarith [Real.exp_pos (-C)])

end
end Hide801
