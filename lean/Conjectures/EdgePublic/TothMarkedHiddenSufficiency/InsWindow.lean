import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsBase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section

private lemma window_union (B : Set ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    volume.real (B ∩ Set.Ioc 0 (n*r)) ≤
      ∑ i ∈ range n, volume.real (B ∩ Set.Ioc ((i:ℝ)*r) (i*r+r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul,
      ← Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0:ℝ) ≤ n*r) (le_add_of_nonneg_right hr),
      Set.inter_union_distrib_left]
    exact (measureReal_union_le _ _).trans (add_le_add ih le_rfl)

private lemma window_max {ι : Type} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (B : ι → Set ℝ) (hB : ∀ u, B u ⊆ Set.Ioc 0 β) (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : ℝ, 0 ≤ s ∧ s + β/k ≤ β ∧
      (∑ u, volume.real (B u)) / k ≤ ∑ u, volume.real (B u ∩ Set.Ioc s (s + β/k)) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let r := β / k
  have hr : 0 < r := div_pos hβ hp
  have he : (k:ℝ)*r = β := mul_div_cancel₀ _ hp.ne'
  let T (i : ℕ) := ∑ u, volume.real (B u ∩ Set.Ioc (i*r) (i*r+r))
  obtain ⟨i, hi, hm⟩ := exists_max_image (range k) T (nonempty_range_iff.mpr (by omega))
  refine ⟨i*r, by positivity, ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have h : (i:ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp hi
    simpa only [add_mul,one_mul,he] using mul_le_mul_of_nonneg_right h hr.le
  calc
    _ ≤ ∑ i ∈ range k, T i := by
      unfold T
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      simpa only [he, Set.inter_eq_left.mpr (hB u)] using window_union (B u) hr.le k
    _ ≤ ∑ _ ∈ range k, T i := sum_le_sum hm
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem insWindow {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop) :
    ∃ s r : ℕ → ℝ, (∀ l, 0 ≤ s l ∧ 0 < r l ∧ s l + r l ≤ β) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun l => ∑ i, volume.real (B l i ∩ Set.Ioc (s l) (s l + r l))) atTop atTop
    := by
  let V (l : ℕ) := ∑ u, volume.real (B l u)
  let k (l : ℕ) := max 1 ⌊Real.sqrt (V l)⌋₊
  have hk (l) : 1 ≤ k l := le_max_left _ _
  have hp (l) : 0 < (k l:ℝ) := Nat.cast_pos.mpr (hk l)
  have hu : Tendsto (fun l => Real.sqrt (V l)) atTop atTop := Real.tendsto_sqrt_atTop.comp hv
  have hk' : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp hu)
  have hkR : Tendsto (fun l => (k l:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk'
  choose s hs ht hm using fun l => window_max hβ (B l) (fun u => (hB l u).2) (k l) (hk l)
  refine ⟨s,fun l => β/k l,fun l => ⟨hs l,div_pos hβ (hp l),ht l⟩,
      tendsto_const_nhds.div_atTop hkR, ?_⟩
  refine tendsto_atTop_mono' atTop ?_ hu
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with l hl
  refine le_trans ?_ (hm l)
  have he : (k l:ℝ) ≤ Real.sqrt (V l) := by
    unfold k
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le hl (Nat.floor_le (Real.sqrt_nonneg _))
  refine (le_div_iff₀ (hp l)).mpr ?_
  exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by unfold V; positivity))

end
end Hide801
