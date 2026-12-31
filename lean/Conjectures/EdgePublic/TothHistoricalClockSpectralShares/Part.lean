import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitTransfer
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkContract

noncomputable section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Air495
open scoped ENNReal Classical
namespace HC10.Part
variable {d l m : ℕ} {β : ℝ}

def fallback (hd : 3 ≤ d) (hb : 0 < β) (e : Fin m → E d l) (B : Fin m → Set ℝ)
    (hu : ∀ u t, t ∈ Set.Ioc 0 β → ∃! j, e j = u ∧ t ∈ B j) : Fin m :=
  (hu (0, ⟨0,by omega⟩) β ⟨hb,le_rfl⟩).exists.choose

def pick (hd : 3 ≤ d) (hb : 0 < β) (e : Fin m → E d l) (B : Fin m → Set ℝ)
    (hu : ∀ u t, t ∈ Set.Ioc 0 β → ∃! j, e j = u ∧ t ∈ B j)
    (p : E d l × ℝ) : Fin m :=
  if h : p.2 ∈ Set.Ioc 0 β then (hu p.1 p.2 h).exists.choose else fallback hd hb e B hu

variable
    (hd : 3 ≤ d) (hb : 0 < β) (e : Fin m → E d l) (B : Fin m → Set ℝ)
    (hu : ∀ u t, t ∈ Set.Ioc 0 β → ∃! j, e j = u ∧ t ∈ B j)
    (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc 0 β)

lemma at_point (p : E d l × ℝ) (hp : p.2 ∈ Set.Ioc 0 β) (j : Fin m) :
    pick hd hb e B hu p = j ↔ p.1 = e j ∧ p.2 ∈ B j := by
  have hc := (hu p.1 p.2 hp).exists.choose_spec
  rw [pick, dite_eq_left hp]
  constructor
  · intro h
    exact h ▸ (show p.1 = e (hu p.1 p.2 hp).exists.choose ∧
      p.2 ∈ B (hu p.1 p.2 hp).exists.choose from ⟨hc.1.symm, hc.2⟩)
  · intro h
    exact (hu p.1 p.2 hp).unique hc ⟨h.1.symm,h.2⟩

include hB in
lemma pick_meas : Measurable (pick hd hb e B hu) := by
  apply measurable_to_countable'
  intro j
  let T : Set (E d l × ℝ) := Set.univ ×ˢ Set.Ioc 0 β
  have hm : MeasurableSet T := MeasurableSet.univ.prod measurableSet_Ioc
  have he : pick hd hb e B hu ⁻¹' {j} = ({e j} ×ˢ B j) ∪
      (Tᶜ ∩ {_p : E d l × ℝ | fallback hd hb e B hu = j}) := by
    ext p
    have ht : p ∈ T ↔ p.2 ∈ Set.Ioc 0 β := by simp [T]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_compl_iff, ht, Set.mem_ofPred_eq]
    by_cases h : p.2 ∈ Set.Ioc 0 β
    · simp [at_point hd hb e B hu p h, h]
    · have hh : p.2 ∉ B j := fun hh => h ((hB _).2 hh)
      simp [hh, h, pick]
  rw [he]
  exact ((measurableSet_singleton _).prod (hB j).1).union
    (hm.compl.inter (measurableSet_eq_fun measurable_const measurable_const))

include hB in
lemma size_eq (j : Fin m) :
    mass (mark d l β) (vol d l β) (pick hd hb e B hu) j = (volume (B j)).toReal := by
  let T : Set (E d l × ℝ) := Set.univ ×ˢ Set.Ioc 0 β
  let S := {p | pick hd hb e B hu p = j}
  have hm : MeasurableSet S := (pick_meas hd hb e B hu hB) (measurableSet_singleton j)
  have he : S ∩ T = {e j} ×ˢ B j := by
    ext p
    constructor
    · intro h
      exact (at_point hd hb e B hu p h.2.2 j).mp h.1
    · intro h
      have h' := (hB j).2 h.2
      exact ⟨(at_point hd hb e B hu p h' j).mpr h, Set.mem_univ _, h'⟩
  have hr : (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc 0 β))) S =
      volume (B j) := by
    have h' : (Measure.count : Measure (E d l)).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 β)) =
        (Measure.count.prod volume).restrict T := by
      rw [show T = Set.univ ×ˢ Set.Ioc 0 β from rfl, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h', Measure.restrict_apply hm, he, Measure.prod_prod, Measure.count_singleton, one_mul]
  have hv := markVolPos d l hd hb
  change vol d l β * (mark d l β S).toReal = _
  rw [markRaw d l hb, smul_apply, smul_eq_mul, hr, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hv.le, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]

lemma avg_congr {F G : Z d l → ℝ}
    (h : ∀ z : Z d l, (∀ x ∈ z, x.2 ∈ Set.Ioc 0 β) → F z = G z) :
    zAvg β F = zAvg β G := by
  unfold zAvg
  refine congrArg (_ * ·) (tsum_congr fun n => congrArg (_ * ·)
    (Finset.sum_congr rfl fun a _ => ?_))
  apply integral_congr_ae
  rw [← markTimePi, ← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))] with t ht
  apply h
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact ht j (Set.mem_univ j)

lemma keep_eq (U : Finset (Fin m)) (p : E d l × ℝ) (hp : p.2 ∈ Set.Ioc 0 β) :
    decide (pick hd hb e B hu p ∈ U) = decide (∃ j ∈ U, p.1 = e j ∧ p.2 ∈ B j) := by
  apply decide_eq_decide.mpr
  constructor
  · intro h
    exact ⟨_,h,(at_point hd hb e B hu p hp _).mp rfl⟩
  · rintro ⟨j,hj,h⟩
    rw [(at_point hd hb e B hu p hp _).mpr h]
    exact hj

include hB in
theorem actual_share (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    let F := fun z : Z d l => f (score z)
    let V0 := zAvg β (fun z => (F z - zAvg β F)^2)
    let cond := fun (A : Finset (Fin m)) (z : Z d l) =>
      let keep := fun p : E d l × ℝ => decide (∃ j ∈ A, p.1 = e j ∧ p.2 ∈ B j)
      zAvg β (fun y => F (z.filter keep ++ y.filter (fun p => !(keep p))))
    let p := fun A : Finset (Fin m) => if A = ∅ then 0 else zAvg β (fun z =>
      (∑ U ∈ A.powerset, (-1:ℝ)^(A.card-U.card)*cond U z)^2)/V0
    let μ := cells (mark d l β) (vol d l β) (pick hd hb e B hu)
    rms μ (liftF f) = V0 ∧ ∀ A, share μ (liftF f) A = p A := by
  obtain ⟨hr,hp⟩ := transfer_share hd hb (pick_meas hd hb e B hu hB) f hf
  refine ⟨hr, fun A => (hp A).trans ?_⟩
  dsimp only
  split
  · rfl
  refine congrArg (· / _) (avg_congr fun z hz => ?_)
  refine congrArg (· ^ 2) (Finset.sum_congr rfl fun U _ => congrArg (_ * ·) ?_)
  refine avg_congr fun y hy => ?_
  refine congrArg f (congrArg score (congrArg₂ (· ++ ·) ?_ ?_))
  · exact List.filter_congr fun p h => keep_eq hd hb e B hu U p (hz p h)
  · exact List.filter_congr fun p h => congrArg Bool.not (keep_eq hd hb e B hu U p (hy p h))

end HC10.Part
end
