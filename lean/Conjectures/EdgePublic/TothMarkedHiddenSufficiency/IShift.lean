import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IFixed
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.ITight
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsWindow

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

set_option maxHeartbeats 450000 in
theorem markedInsertion {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => num (N l) (e l) (t l) w u A))
    (hp : ∀ l, Usha409.countLaw β ρ (num (N l) (e l) (t l)))
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    {r : ℕ} (root : ∀ l, Fin r → X d l) :
    ∃ (D : ∀ l, E d l → ℝ) (b δ : ℕ → ℝ) (S P : ∀ l, W → Perm (X d l)),
      Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ l i, 0 ≤ D l i ∧ D l i ≤ b l) ∧
      (∀ l, ∑ i, D l i = 1) ∧
      (∀ l w, S l w = P l w * endp (N l) (e l) w * (P l w)⁻¹) ∧
      (∀ l, Law β ρ (S l)) ∧
      (∀ l (F : Perm (X d l) → ℝ), Measurable (fun w => F (P l w))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l, ∃ T : Finset (Fin r → X d l),
        T.card ≤ L ∧ ρ.real {w | (P l w) ∘ root l ∉ T} ≤ ε) ∧
      ∀ l (k : ℕ) (u : Fin k → E d l) (A : Fin k → Set ℝ),
      (∀ i, MeasurableSet (A i)) → ∀ g : W → ℝ, TestBound g →
      (∀ w v, (∀ i,
        num (N l) (e l) (t l) w (u i) (A i \ B l (u i)) =
        num (N l) (e l) (t l) v (u i) (A i \ B l (u i))) → g w = g v) →
      ∀ H : Perm (X d l) → ℝ, (∀ p, |H p| ≤ 1) →
        Shift ρ (S l) (fun w => g w * H (P l w)) (D l) (δ l)
    := by
  obtain ⟨s,u,hs,hr,hw⟩ := insWindow hβ B hB hv
  let H := fun l => ∑ z, volume.real (B l z ∩ Set.Ioc (s l) (s l+u l))
  let a (l : ℕ) := 4 * (d:ℝ) * u l
  let b (l : ℕ) := if 0 < H l then β / H l else 1
  let δ (l : ℕ) := if 0 < H l then a l + Real.sqrt (1/H l + 2*a l) else 2
  have hlim : Tendsto H atTop atTop := hw
  have hpos : ∀ᶠ l in atTop, 0 < H l := hlim.eventually (eventually_gt_atTop 0)
  have hb : Tendsto b atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := β)).div_atTop hlim).congr' ?_
    filter_upwards [hpos] with l hl
    simp [b,hl]
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using hr.const_mul (4 * (d:ℝ))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hlim
    have h0 : Tendsto (fun l => a l + Real.sqrt (1 / H l + 2 * a l)) atTop (𝓝 0) := by
      simpa using ha.add (hi.add (ha.const_mul 2)).sqrt
    refine h0.congr' ?_
    filter_upwards [hpos] with l hl
    simp [δ,hl]
  have hd' : 0 < d := by omega
  let R (l : ℕ) := word (N l) (e l) (t l)
  have hR (l w) : valid β (R l w) := word_valid _ (ht l) _
  have hmR (l) : Readable (R l) := by
    intro z A hA
    simp only [R,word_cnt]
    exact hm l _ _ hA
  have hlR (l) : Usha409.countLaw β ρ (fun w => cnt (R l w)) := by
    have he : (fun w => cnt (R l w)) = num (N l) (e l) (t l) :=
      funext fun w => funext fun z => funext fun U => word_cnt _ _ _ w z U
    rw [he]
    exact hp l
  let S (l) (w) := term (spin β (s l) (R l w))
  let P (l) (w) := term (early (s l) (R l w))
  have hx (l : ℕ) := marked_fixed hd' hβ (hR l) (hmR l) (hlR l) (B l) (hB l)
    (H := H l) (hs l).1 (hs l).2.1 (hs l).2.2 rfl
  choose D hD hn hS hshift using hx
  refine ⟨D,b,δ,S,P,hb,hδ,hD,hn,?_,hS,?_,?_,?_⟩
  · intro l w
    exact (spin_conjugate (s l) (hR l w)).trans
      (congrArg (fun σ => P l w * σ * (P l w)⁻¹) (word_term (N l) (e l) (t l) w))
  · intro l F
    exact early_meas hd' hβ (s l) (hR l) (hmR l) F
  · intro ε hε
    obtain ⟨K,hK⟩ := early_K d r β hε
    refine ⟨((2*K+1)^d)^r,fun l => ?_⟩
    have hb' : s l ≤ β := (le_add_of_nonneg_right (hs l).2.1.le).trans (hs l).2.2
    obtain ⟨T,hT,he⟩ := early_tight hd' hβ (hs l).1 hb' (hR l) (hmR l) (hlR l) (root l) K
    exact ⟨T,hT,he.trans hK⟩
  intro l k z A hA g hg hg' J hJ
  refine hshift l k z A hA g hg ?_ J hJ
  intro w v hw
  apply hg' w v
  intro i
  simpa only [R,word_cnt] using hw i
end
end Hide801
