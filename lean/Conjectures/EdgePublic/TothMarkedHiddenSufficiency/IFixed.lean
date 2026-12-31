import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IVisible

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

open Usha409

set_option maxHeartbeats 650000 in
theorem marked_fixed {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {P : W → Bells d l} (hP : ∀ w, valid β (P w)) (hmp : Readable P)
    (hlp : countLaw β ρ (fun w => cnt (P w)))
    (B : E d l → Set ℝ) (hB : ∀ u, MeasurableSet (B u) ∧ B u ⊆ Set.Ioc 0 β)
    {s r H : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hs' : s + r ≤ β)
    (hH : H = ∑ z, volume.real (B z ∩ Set.Ioc s (s+r))) :
    ∃ D : E d l → ℝ,
      (∀ i, 0 ≤ D i ∧ D i ≤ if 0 < H then β / H else 1) ∧
      (∑ i, D i = 1) ∧
      (Law β ρ (fun w => term (spin β s (P w)))) ∧
      ∀ (k : ℕ) (u : Fin k → E d l) (A : Fin k → Set ℝ),
      (∀ i, MeasurableSet (A i)) → ∀ g : W → ℝ, TestBound g →
      (∀ w v, (∀ i,
        cnt (P w) (u i) (A i \ B (u i)) =
        cnt (P v) (u i) (A i \ B (u i))) → g w = g v) →
      ∀ J : Perm (X d l) → ℝ, (∀ p, |J p| ≤ 1) →
        Shift ρ (fun w => term (spin β s (P w))) (fun w => g w * J (term (early s (P w)))) D
          (if 0 < H then 4 * (d:ℝ) * r + Real.sqrt (1 / H + 2 * (4 * (d:ℝ) * r)) else 2) := by
  have hsb : s ≤ β := (le_add_of_nonneg_right hr.le).trans hs'
  have hrb : r ≤ β := (le_add_of_nonneg_left hs).trans hs'
  let L (w : W) := spin β s (P w)
  let C (z : E d l) := spun β s (B z) ∩ Set.Ioc 0 r
  let D (z : E d l) := volume.real (C z) / H
  have hL (w) : valid β (L w) := spin_valid hs hsb (hP w)
  have hml : Readable L := spin_read s hP hmp
  have hll : Usha409.countLaw β ρ (fun w => cnt (L w)) := spin_law hs hsb hP hlp
  have hS : Law β ρ (fun w => term (L w)) := directLaw hd hβ hL hml hll
  by_cases hH' : 0 < H
  case neg =>
    simp only [ite_eq_right hH']
    let z : E d l := (0,⟨0,hd⟩)
    let R (i : E d l) : ℝ := if i = z then 1 else 0
    have hR : ∀ i, 0 ≤ R i ∧ R i ≤ 1 := by intro i; unfold R; split <;> norm_num
    have hrn : ∑ i, R i = 1 := by simp [R]
    refine ⟨R,hR,hrn,hS,?_⟩
    intro k u A hA g hg hv J hJ F hF
    have hb : TestBound (fun w => g w * J (term (early s (P w)))) :=
      ⟨hg.1.mul (early_meas hd hβ s hP hmp J), fun w => test_mul (S := fun w => term (early s (P w))) hg hJ w⟩
    exact (abs_sub _ _).trans ((add_le_add
      (weigh_le (ρ := ρ) (S := fun w => term (L w)) hb hF) (weigh_le (ρ := ρ) (S := fun w => term (L w)) hb (mix_bound (fun i => (hR i).1) hrn hF))).trans (by norm_num))
  simp only [ite_eq_left hH']
  have hC (z) : MeasurableSet (C z) := (spun_meas _ _ (hB z).1).inter measurableSet_Ioc
  have hC' (z) : C z ⊆ Set.Ioc 0 r := Set.inter_subset_right
  have hTC : H = ∑ z, volume.real (C z) := by
    rw [hH]
    exact Finset.sum_congr rfl fun z _ => (spun_vol hs hr hs' (hB z).1).symm
  have hn : ∑ i, D i = 1 := by
    unfold D
    rw [← Finset.sum_div,← hTC,div_self hH'.ne']
  have hD (i) : 0 ≤ D i := div_nonneg measureReal_nonneg hH'.le
  refine ⟨D,?_,hn,hS,?_⟩
  · intro i
    refine ⟨hD i,div_le_div_of_nonneg_right ?_ hH'.le⟩
    have hle : volume.real (C i) ≤ volume.real (Set.Ioc 0 β) :=
      measureReal_mono ((hC' i).trans (Set.Ioc_subset_Ioc_right hrb)) (by simp)
    simpa [Real.volume_real_Ioc_of_le hβ.le] using hle
  intro k u A hA g hg hvis J hJ
  refine marked_limit hd hβ hS (fun w => early_valid s (hP w)) (early_read s hmp)
    hD hn g hg J hJ ?_
  intro K F hF
  let T : Fin k ⊕ Fin K → Set ℝ := Sum.elim (fun i => spun β s (A i \ B (u i)))
    (fun i => spun β s (slot β K i ∩ Set.Iic s))
  have hT : ∀ i, MeasurableSet (T i) := by
    rintro (i|i)
    · exact spun_meas _ _ ((hA i).diff (hB _).1)
    exact spun_meas _ _ (measurableSet_Ioc.inter measurableSet_Iic)
  let G (w) := g w * J (disc hd β K (early s (P w)))
  have hG : TestBound G :=
    ⟨hg.1.mul (disc_meas hd β K (early_read s hmp) J), fun w => test_mul (S := fun w => disc hd β K (early s (P w))) hg hJ w⟩
  refine ins_estimate hd hβ hL hml hll hr hrb C hC hC' T hT G hG ?_ F hF hTC hH'
  intro z w v hv
  have hgw : g w = g v := by
    apply hvis w v
    intro i
    have he (x : W) := spun_visible hs hsb (hP x) z (u i) B (A i) r
    exact (he w).symm.trans ((hv (u i) (.inl i)).trans (he v))
  unfold G
  rw [hgw]
  exact congrArg (fun c => g v * J (decode hd K c))
    (show (fun u i => cnt (early s (P w)) u (slot β K i)) =
         (fun u i => cnt (early s (P v)) u (slot β K i)) from by
       funext u i
       have he (x : W) := spun_early hs hsb hs' (hP x) z u (B z) (slot β K i)
       exact (he w).symm.trans ((hv u (.inr i)).trans (he v)))
end
end Hide801
