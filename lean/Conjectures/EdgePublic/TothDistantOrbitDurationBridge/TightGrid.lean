import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightBridge

open MeasureTheory TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

variable {d k m : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

def idx (k m : ℕ) (q : ℚ) := min ⌊clip k q * m⌋₊ (k*m-1)

def snap (k m : ℕ) (q : ℚ) : ℚ := (idx k m q : ℚ) / m

def edge (b : ℝ) (m n : ℕ) := (n:ℝ) / m * b

lemma idx_lt (hk : 0 < k) (hm : 0 < m) (q : ℚ) : idx k m q < k*m := by
  exact (min_le_right _ _).trans_lt (Nat.sub_lt (by positivity) (by norm_num))

lemma snap_finite (hk : 0 < k) (hm : 0 < m) : (Set.range (snap k m)).Finite := by
  apply (((Finset.range (k*m)).finite_toSet).image (fun n : ℕ => (n:ℚ)/m)).subset
  rintro _ ⟨q,rfl⟩
  exact ⟨_,Finset.mem_range.mpr (idx_lt hk hm q),rfl⟩

lemma mesh_bound (hk : 0 < k) (hm : 0 < m) (q : ℚ) :
    snap k m q ≤ clip k q ∧ clip k q ≤ ((idx k m q : ℚ)+1)/m := by
  obtain ⟨h₀,hkq⟩ := clip_bounds k q
  have hm' : 0 < (m:ℚ) := by positivity
  have hp : 0 < k*m := by positivity
  unfold snap idx
  rw [div_le_iff₀ hm', le_div_iff₀ hm']
  constructor
  · exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  rcases min_choice ⌊clip k q * m⌋₊ (k*m-1) with h|h
  · rw [h]; exact (Nat.lt_floor_add_one _).le
  · rw [h, ← Nat.cast_add_one, Nat.sub_add_cancel hp,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hkq hm'.le

lemma snap_clip (hk : 0 < k) (hm : 0 < m) (q : ℚ) :
    clip k (snap k m q) = snap k m q := by
  have hh := (mesh_bound hk hm q).1.trans (clip_bounds k q).2
  have hp : 0 ≤ snap k m q := by unfold snap; positivity
  exact (congrArg (min (k:ℚ)) (max_eq_right hp)).trans (min_eq_right hh)

lemma edge_bounds (hk : 0 < k) (hm : 0 < m) (q : ℚ) {b : ℝ} (hb : 0 < b) :
    edge b m (idx k m q) ≤ (clip k q:ℝ)*b ∧ (clip k q:ℝ)*b ≤ edge b m (idx k m q + 1) := by
  obtain ⟨hl,hu⟩ := mesh_bound hk hm q
  unfold snap at hl
  unfold edge
  constructor <;> apply mul_le_mul_of_nonneg_right _ hb.le
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hl
    push_cast at hh
    exact hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hu
    push_cast at hh ⊢
    exact hh

def fail (k m : ℕ) (η : ℝ) (J : Finset ℚ) : Set (Paths d) :=
  {p | ∃ q ∈ J, ∃ i, η < |p q i - p (snap k m q) i|}

omit [MeasurableSpace Ξ] in
lemma mesh_signed (hk : 0 < k) (hm : 0 < m) {b : ℝ} (hb : 0 < b) {η : ℝ}
    {q : ℚ} {i : Fin d} {ξ : Ξ}
    (h : η < |clamped k (path N b ξ) q i - clamped k (path N b ξ) (snap k m q) i|) :
    ∃ j : Dir d, η * Real.sqrt b <
      signed N (edge b m (idx k m q)) ((clip k q : ℝ)*b) ξ j := by
  have hp : 0 < Real.sqrt b := by positivity
  unfold clamped at h
  rw [snap_clip hk hm] at h
  unfold path at h
  rw [← sub_div, abs_div, abs_of_pos hp,lt_div_iff₀ hp] at h
  have he : (↑(snap k m q) : ℝ)*b = edge b m (idx k m q) := by
    unfold snap edge
    push_cast
    rfl
  rw [he] at h
  rcases lt_abs.mp h with h|h
  · exact ⟨(i,true), by simpa [signed,delta] using h⟩
  · exact ⟨(i,false), by simp [signed,delta]; linarith⟩

def cost (d k m : ℕ) (η b : ℝ) :=
  ((k*m:ℕ):ℝ) * ((d:ℝ)*2 * ((2 / Real.sqrt b)^d *
    (768 * Real.exp 1 * (b/m)^2 / (η * Real.sqrt b)^4)))

lemma finite_grid (target : Fin d → ℤ) (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hL : JointLaw ν N) (hk : 0 < k)
    (hM : 2 ≤ m) {η b : ℝ} (he : 0 < η) (h4 : 4 ≤ b) (hb : (m:ℝ) ≤ b)
    (J : Finset ℚ) :
    ν.real ((fun ξ => clamped k (path N b ξ)) ⁻¹' fail k m η J ∩
      {ξ | disp N ξ (k*b) = target}) ≤ cost d k m η b := by
  have hp : 0 < b := by linarith
  have hm' : 0 < m := by omega
  have hmR : 0 < (m:ℝ) := by positivity
  let t := fun q : ℚ => (clip k q:ℝ)*b
  let U := fun n => (J.filter (fun q => idx k m q = n)).image t
  let A := fun n j => high N (edge b m n) (η * Real.sqrt b) j (U n) ∩
    {ξ | disp N ξ (k*b) = target}
  have heq (n : ℕ) : edge b m (n+1) - edge b m n = b/m := by
    unfold edge
    push_cast
    ring
  have hcell (n : ℕ) (hn : n ∈ Finset.range (k*m)) (j : Dir d) :
      ν.real (A n j) ≤ (2 / Real.sqrt b)^d * (768 * Real.exp 1 * (b/m)^2 /
        (η * Real.sqrt b)^4) := by
    have hT : b ≤ k*b := le_mul_of_one_le_left hp.le (by exact_mod_cast hk)
    have ha : 0 ≤ edge b m n := by unfold edge; positivity
    have hab : 1 ≤ edge b m (n+1) - edge b m n := by
      rw [heq,le_div_iff₀ hmR,one_mul]
      exact hb
    have hbt : edge b m (n+1) ≤ k*b := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      rw [div_le_iff₀ hmR]
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    have hs : edge b m (n+1) - edge b m n ≤ b/2 := by
      rw [heq]
      exact div_le_div_of_nonneg_left hp.le (by norm_num) (by exact_mod_cast hM)
    have ht : ∀ w ∈ U n, edge b m n ≤ w ∧ w ≤ edge b m (n+1) := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      rw [← (Finset.mem_filter.mp hq).2]
      exact edge_bounds hk hm' _ hp
    have h := pinned_max target hN hm h0 hL h4 hT ha hab hbt hs (show 0 < η * Real.sqrt b by positivity) j _ ht
    rw [heq] at h
    exact h
  have hsub : ((fun ξ => clamped k (path N b ξ)) ⁻¹' fail k m η J ∩
      {ξ | disp N ξ (k*b) = target}) ⊆ ⋃ n ∈ Finset.range (k*m), ⋃ j, A n j := by
    rintro ξ ⟨⟨q,hq,i,hi⟩,hξ⟩
    obtain ⟨j,hj⟩ := mesh_signed hk hm' hp hi
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr (idx_lt hk hm' q),
      Set.mem_iUnion.mpr ⟨j,⟨t q,Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩,rfl⟩,hj⟩,hξ⟩⟩
  refine (measureReal_mono hsub (measure_ne_top ν _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun n hn =>
    (measureReal_iUnion_fintype_le (μ:=ν) (A n)).trans (Finset.sum_le_sum fun j _ => hcell n hn j))).trans ?_
  simp [cost,Dir]

end
end DistantBridge.RW
