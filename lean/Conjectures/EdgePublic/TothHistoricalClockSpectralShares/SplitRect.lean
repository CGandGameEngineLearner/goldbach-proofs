import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitCount

noncomputable section
namespace HC10.SplitCount
open MeasureTheory ProbabilityTheory Air495
open scoped ENNReal Classical

variable {A : Type} {m : ℕ}

def rect (q : A → Fin m) (B : Fin m → Set (List A)) : Set (List A) :=
  {w | ∀ j, block q w j ∈ B j}

lemma sum_block (q : A → Fin m) (w : List A) :
    ∑ j, (block q w j).length = w.length := by
  induction w with
  | nil => simp [block]
  | cons a w ih =>
    have h (j : Fin m) : (block q (a::w) j).length =
        (block q w j).length + if q a = j then 1 else 0 := by
      rw [block_cons]
      split <;> simp
    simp_rw [h]
    simp [Finset.sum_add_distrib, ih]

lemma length_rect (q : A → Fin m) {K : Fin m → ℕ} {B : Fin m → Set (List A)}
    (hK : ∀ j, ∀ w ∈ B j, w.length = K j) :
    ∀ w ∈ rect q B, w.length = ∑ j, K j := by
  intro w hw
  rw [← sum_block q w]
  exact Finset.sum_congr rfl fun j _ => hK j _ (hw j)

lemma tails (q : A → Fin m) (B : Fin m → Set (List A)) {j : Fin m} {a : A} (ha : q a = j) :
    tailEvent (rect q B) a =
      rect q (fun i => if i = j then tailEvent (B j) a else B i) := by
  subst j
  ext w
  apply forall_congr'
  intro i
  rw [block_cons]
  by_cases h : i = q a
  · subst i
    simp [tailEvent]
  · simp [h, Ne.symm h]

lemma shorter (K : Fin m → ℕ) {j : Fin m} (hj : K j ≠ 0) :
    (∑ i, if i = j then K j - 1 else K i) + 1 = ∑ i, K i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ K (Finset.mem_univ j)]
  have he : (∑ i ∈ Finset.univ.erase j, if i = j then K j - 1 else K i) =
      ∑ i ∈ Finset.univ.erase j, K i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  rw [he, ite_eq_left rfl]
  omega

lemma parts (q : A → Fin m) : (⋃ j, {x | q x = j}) = Set.univ := by
  ext a
  simp

lemma apart (q : A → Fin m) :
    Pairwise (fun i j => Disjoint {x | q x = i} {x | q x = j}) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij ((Eq.symm hi).trans hj)

variable [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) (q : A → Fin m)

lemma measured_parts (hq : Measurable q) (j : Fin m) : MeasurableSet {x | q x = j} :=
  hq (measurableSet_singleton j)

lemma measured_rect (hq : Measurable q) {B : Fin m → Set (List A)}
    (hB : ∀ j, MeasurableSet (B j)) : MeasurableSet (rect q B) := by
  have hr : rect q B = (block q) ⁻¹' Set.pi Set.univ B := by
    ext w
    simp [rect, Set.mem_pi]
  rw [hr]
  exact block_meas q hq (MeasurableSet.univ_pi hB)

lemma sum_mass (hq : Measurable q) : ∑ j, mass μ D q j = D := by
  unfold mass
  rw [← Finset.mul_sum, ← measureReal_iUnion_fintype (apart q) (measured_parts q hq), parts]
  simp

lemma layer_nil (hD : 0 < D) (hq : Measurable q) {B : Fin m → Set (List A)}
    (hB : ∀ j, MeasurableSet (B j)) (hK : ∀ j, ∀ w ∈ B j, w.length = 0) :
    (law μ D).real (rect q B) = ∏ j, (cells μ D q j).real (B j) := by
  have hlen : ∀ w ∈ rect q B, w.length = 0 := by
    simpa only [Finset.sum_const_zero] using length_rect q (K := fun _ => 0) hK
  have he (j : Fin m) : (cells μ D q j).real (B j) =
      if [] ∈ B j then Real.exp (-(mass μ D q j)) else 0 :=
    layer_zero (atom μ q j) _ (mass_nonneg μ D q hD j) (hB j) (hK j)
  rw [layer_zero μ D hD.le (measured_rect q hq hB) hlen]
  simp_rw [he]
  by_cases hz : ∀ j, [] ∈ B j
  · have hr : [] ∈ rect q B := fun i => hz i
    rw [ite_eq_left hr]
    simp_rw [ite_eq_left (hz _)]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, sum_mass μ D q hq]
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have hr : [] ∉ rect q B := fun h => hj (h j)
    rw [ite_eq_right hr]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

end HC10.SplitCount
end
