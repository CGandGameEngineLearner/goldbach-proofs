import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitRect

noncomputable section
namespace HC10.SplitCount
open MeasureTheory ProbabilityTheory Air495
open scoped ENNReal Classical

variable {A : Type} [MeasurableSpace A] {m : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) (q : A → Fin m)

def formula (n : ℕ) : Prop :=
  ∀ (K : Fin m → ℕ) (B : Fin m → Set (List A)), (∑ i, K i) = n →
    (∀ i, MeasurableSet (B i)) → (∀ i, ∀ w ∈ B i, w.length = K i) →
    (law μ D).real (rect q B) = ∏ i, (cells μ D q i).real (B i)

omit [IsProbabilityMeasure μ] in
lemma tail_value {n : ℕ} (ih : formula μ D q n) {K : Fin m → ℕ}
    {B : Fin m → Set (List A)} (hn : (∑ i, K i) = n+1) (hB : ∀ i, MeasurableSet (B i))
    (hK : ∀ i, ∀ w ∈ B i, w.length = K i) (j : Fin m) {a : A} (ha : q a = j) :
    (law μ D).real (tailEvent (rect q B) a) =
    (cells μ D q j).real (tailEvent (B j) a) *
      ∏ i ∈ Finset.univ.erase j, (cells μ D q i).real (B i) := by
  by_cases hzero : K j = 0
  · have e1 : tailEvent (B j) a = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => Nat.succ_ne_zero _ ((hK j (a::w) hw).trans hzero)
    have e2 : tailEvent (rect q B) a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      change ∀ i, block q (a :: w) i ∈ B i at hw
      have hv := hw j
      rw [block_cons, ite_eq_left ha] at hv
      exact Nat.succ_ne_zero _ ((hK j _ hv).trans hzero)
    simp [e1, e2]
  let K' (i : Fin m) := if i = j then K j - 1 else K i
  let B' (i : Fin m) := if i = j then tailEvent (B j) a else B i
  have hlen : (∑ i, K' i) = n := Nat.succ.inj ((shorter K hzero).trans hn)
  have hm : ∀ i, MeasurableSet (B' i) := by
    intro i
    unfold B'
    split
    · exact tail_meas (hB j) a
    · exact hB i
  have hlen' : ∀ i, ∀ w ∈ B' i, w.length = K' i := by
    intro i w hw
    unfold B' at hw
    unfold K'
    split
    next h =>
      rw [ite_eq_left h] at hw
      have hq := hK j (a::w) hw
      rw [List.length_cons] at hq
      omega
    next h =>
      rw [ite_eq_right h] at hw
      exact hK i w hw
  rw [tails q B ha, ih K' B' hlen hm hlen', ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [B']
  · exact Finset.prod_congr rfl fun i hi => by simp [B', (Finset.mem_erase.mp hi).1]

lemma tail_cell (hD : 0 < D) (hq : Measurable q) {n : ℕ} (ih : formula μ D q n) {K : Fin m → ℕ}
    {B : Fin m → Set (List A)} (hn : (∑ i, K i) = n+1) (hB : ∀ i, MeasurableSet (B i))
    (hK : ∀ i, ∀ w ∈ B i, w.length = K i) (j : Fin m) :
    D * (∫ a in {x | q x = j}, (law μ D).real (tailEvent (rect q B) a) ∂μ) =
      (K j : ℝ) * ∏ i, (cells μ D q i).real (B i) := by
  let P := ∏ i ∈ Finset.univ.erase j, (cells μ D q i).real (B i)
  have he : (∫ a in {x | q x = j}, (law μ D).real (tailEvent (rect q B) a) ∂μ) =
      ∫ a in {x | q x = j}, (cells μ D q j).real (tailEvent (B j) a) * P ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measured_parts q hq j)] with a ha
    exact tail_value μ D q ih hn hB hK j ha
  have htail : (K j : ℝ) * (cells μ D q j).real (B j) =
      mass μ D q j * (∫ a, (cells μ D q j).real (tailEvent (B j) a) ∂atom μ q j) :=
    poisson_tail _ _ (mass_nonneg μ D q hD j) (hB j) (hK j)
  rw [he, integral_mul_const, ← mul_assoc, ← cell_int,
      ← htail, mul_assoc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

lemma formula_all (hD : 0 < D) (hq : Measurable q) (n : ℕ) : formula μ D q n := by
  induction n with
  | zero =>
    intro K B hsum hB hK
    refine layer_nil μ D q hD hq hB fun i w hw => (hK i w hw).trans ?_
    exact Nat.eq_zero_of_le_zero <| hsum ▸
      (Finset.single_le_sum (f := K) (fun i _ => Nat.zero_le (K i)) (Finset.mem_univ i))
  | succ n ih =>
    intro K B hn hB hK
    have hp : 0 < (∑ i, K i : ℕ) := hn.symm ▸ Nat.succ_pos n
    apply mul_left_cancel₀ (show ((∑ i, K i : ℕ) : ℝ) ≠ 0 by positivity)
    let _ := law_prob_all μ D
    have hint := tail_int μ (law μ D) (measured_rect q hq hB)
    have he := integral_iUnion_fintype (measured_parts q hq) (apart q)
      (fun _ => hint.integrableOn)
    rw [parts, setIntegral_univ] at he
    rw [poisson_tail μ D hD.le (measured_rect q hq hB) (length_rect q hK), he,
      Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => tail_cell μ D q hD hq ih hn hB hK j

end HC10.SplitCount
end
