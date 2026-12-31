import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsEstimate
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SpinLaw

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {d l : ℕ} {β s r : ℝ}

lemma spun_visible (hs : 0 ≤ s) (hs' : s ≤ β) {L : Bells d l} (hL : valid β L)
    (z u : E d l) (B : E d l → Set ℝ) (A : Set ℝ) (r : ℝ) :
    cnt (trim z (spun β s (B z) ∩ Set.Ioc 0 r) (spin β s L)) u (spun β s (A \ B u)) =
      cnt L u (A \ B u) := by
  rw [trim_cnt]
  have ht : spun β s (A \ B u) \ dropSet z (spun β s (B z) ∩ Set.Ioc 0 r) u =
      spun β s (A \ B u) := by
    by_cases hu : u = z
    · subst u
      ext t
      refine ⟨fun h => h.1,fun ht => ⟨ht,?_⟩⟩
      simp only [dropSet, ↓reduceIte]
      exact fun hx => ht.2.2 hx.1.2
    · simp [dropSet,hu]
  rw [ht,spun_cnt hs hs' hL]

set_option maxHeartbeats 600000 in
theorem ins_fixed {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (ht : Sorted β N t)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num N e t w u A))
    (hp : Usha409.countLaw β ρ (num N e t))
    (havg : ∀ F : Perm (X d l) → ℝ, (∫ w, F (endp N e w) ∂ρ) = avg d l β F)
    (B : E d l → Set ℝ) (hB : ∀ u, MeasurableSet (B u) ∧ B u ⊆ Set.Ioc 0 β)
    (k : ℕ) (u : Fin k → E d l) (A : Fin k → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i))
    (g : W → ℝ) (hg : Measurable g ∧ ∀ w, |g w| ≤ 1)
    (hvis : ∀ w v, (∀ i, num N e t w (u i) (A i \ B (u i)) =
      num N e t v (u i) (A i \ B (u i))) → g w = g v)
    {s r H : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hs' : s + r ≤ β)
    (hH : H = ∑ z, volume.real (B z ∩ Set.Ioc s (s+r))) (hH' : 0 < H) :
    ∃ (D : E d l → ℝ) (S : W → Perm (X d l)),
      (∀ i, 0 ≤ D i ∧ D i ≤ β / H) ∧
      (∑ i, D i = 1) ∧
      (∀ w, ranks d l (S w) = ranks d l (endp N e w)) ∧
      (∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (S w)) ∧
        (∫ w, F (S w) ∂ρ) = avg d l β F) ∧
      ∀ F : Perm (X d l) → ℝ, (∀ σ, |F σ| ≤ 1) →
        |(∫ w, g w * F (S w) ∂ρ) -
         (∫ w, g w * (∑ i, D i * F (S w * step d l i)) ∂ρ)| ≤
           4 * (d:ℝ) * r + Real.sqrt (1 / H + 2 * (4 * (d:ℝ) * r)) := by
  have hd' : 0 < d := by omega
  have hsb : s ≤ β := (le_add_of_nonneg_right hr.le).trans hs'
  have hrb : r ≤ β := (le_add_of_nonneg_left hs).trans hs'
  let P := word N e t
  let L (w : W) := spin β s (P w)
  let C (z : E d l) := spun β s (B z) ∩ Set.Ioc 0 r
  let D (z : E d l) := volume.real (C z) / H
  let T (i : Fin k) := spun β s (A i \ B (u i))
  have hP (w) : valid β (P w) := word_valid e ht w
  have hmp : Readable P := by
    intro z U hU
    simp only [P,word_cnt]
    exact hm _ _ hU
  have hlp : Usha409.countLaw β ρ (fun w => cnt (P w)) := by
    have he : (fun w => cnt (P w)) = num N e t :=
      funext fun w => funext fun z => funext fun U => word_cnt N e t w z U
    rw [he]
    exact hp
  have hL (w) : valid β (L w) := spin_valid hs hsb (hP w)
  have hml : Readable L := spin_read s hP hmp
  have hll : Usha409.countLaw β ρ (fun w => cnt (L w)) := spin_law hs hsb hP hlp
  have hC (z) : MeasurableSet (C z) := (spun_meas _ _ (hB z).1).inter measurableSet_Ioc
  have hC' (z) : C z ⊆ Set.Ioc 0 r := Set.inter_subset_right
  have hTC : H = ∑ z, volume.real (C z) := by
    rw [hH]
    exact Finset.sum_congr rfl fun z _ => (spun_vol hs hr hs' (hB z).1).symm
  have hT (i) : MeasurableSet (T i) := spun_meas _ _ ((hA i).diff (hB _).1)
  refine ⟨D,fun w => term (L w),?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨div_nonneg measureReal_nonneg hH'.le,div_le_div_of_nonneg_right ?_ hH'.le⟩
    have hle : volume.real (C i) ≤ volume.real (Set.Ioc 0 β) :=
      measureReal_mono ((hC' i).trans (Set.Ioc_subset_Ioc_right hrb)) (by simp)
    simpa [Real.volume_real_Ioc_of_le hβ.le] using hle
  · unfold D
    rw [← Finset.sum_div,← hTC,div_self hH'.ne']
  · intro w
    exact (spin_ranks s (hP w)).trans (congrArg (ranks d l) (word_term N e t w))
  · intro F
    refine ⟨term_meas hd' hβ hL hml F,(term_law hd' hβ hL hml hll hP hmp hlp F).trans ?_⟩
    simpa only [P,word_term] using havg F
  · intro F hF
    refine ins_estimate hd' hβ hL hml hll hr hrb C hC hC' T hT g hg ?_ F hF hTC hH'
    intro z w v hv
    apply hvis w v
    intro i
    have he (x : W) : cnt (trim z (C z) (L x)) (u i) (T i) =
        num N e t x (u i) (A i \ B (u i)) :=
      (spun_visible hs hsb (hP x) z (u i) B (A i) r).trans (word_cnt ..)
    exact (he w).symm.trans ((hv (u i) i).trans (he v))

end
end Hide801
