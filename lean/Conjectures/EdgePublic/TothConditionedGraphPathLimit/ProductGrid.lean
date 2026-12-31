import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Tight

noncomputable section
namespace GPathBridge.Multi
open MeasureTheory Filter RW GPathHeat
open scoped Classical

variable {d m : ℕ}

def coord (R : TothPTL.RWData d) (b : ℝ) (s : Q → ℝ) (ξ : R.Ξ) (q : Q) (i : Fin d) :=
  (disp R.N ξ (s q) i : ℝ) / Real.sqrt b

def spaced (b : ℝ) (m : ℕ) (s : Q → ℝ) :=
  ∀ q : Q, 0 ≤ s q ∧ s q ≤ b ∧ |s q - (q.val:ℝ)*b| ≤ b/m

def missed (R : TothPTL.RWData d) (b : ℝ) (s : Q → ℝ) (m : ℕ) (η : ℝ)
    (ξ : R.Ξ) (q : Q) := ∃ i, η < |coord R b s ξ q i -
      clamped 1 (path R.N b ξ) (snap 1 m q.val) i|

lemma miss_meas (R : TothPTL.RWData d) (b : ℝ) (s : Q → ℝ) (m : ℕ) (η : ℝ) (q : Q) :
    MeasurableSet {ξ | missed R b s m η ξ q} := by
  simp only [missed, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have h₁ := meas_disp R.hN_meas (s q)
  have h₂ := meas_clamped_path R.hN_meas b 1
  unfold coord
  exact measurableSet_lt measurable_const (by fun_prop)

private lemma high_cell (R : TothPTL.RWData d) (ξ : R.Ξ) (U : Finset ℝ)
    {s t a z : ℝ} (hs : s ∈ U) (ht : t ∈ U) (i : Fin d)
    (h : z < |(disp R.N ξ s i:ℝ) - disp R.N ξ t i|) :
    ∃ j : Dir d, ξ ∈ high R.N a (z/2) j U := by
  by_contra hn
  have aux (v : ℝ) (hv : v ∈ U) (j : Dir d) : signed R.N a v ξ j ≤ z/2 :=
    le_of_not_gt fun h' => hn ⟨j, v, hv, h'⟩
  have hs₁ := aux s hs (i,true)
  have hs₂ := aux s hs (i,false)
  have ht₁ := aux t ht (i,true)
  have ht₂ := aux t ht (i,false)
  simp [signed,delta] at hs₁ hs₂ ht₁ ht₂
  exact h.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma clip_Q (q : Q) : clip 1 q.val = q.val := by
  simp only [clip,Nat.cast_one,max_eq_right q.property.1,min_eq_right q.property.2]

lemma finite_moved (R : TothPTL.RWData d) (z : Fin d → ℤ)
    {b η : ℝ} (he : 0 < η) (hm : 6 ≤ m) (hb : (m:ℝ) ≤ b) {s : Q → ℝ}
    (hs : spaced b m s) (J : Finset Q) :
    R.ν.real ({ξ | ∃ q ∈ J, missed R b s m η ξ q} ∩ {ξ | disp R.N ξ b = z}) ≤
      144 * cost d 1 m η b := by
  have hm' : 0 < m := by omega
  have hmr : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hb' : 0 < b := by linarith
  have hr : 0 < Real.sqrt b := by positivity
  let w := b / (m:ℝ)
  have hw : 1 ≤ w := (one_le_div (by positivity : 0 < (m : ℝ))).mpr hb
  have hwb : 3*w ≤ b/2 := by
    have : w ≤ b/6 := div_le_div_of_nonneg_left hb'.le (by norm_num) hmr
    linarith
  let g := edge b m
  have hstep (n : ℕ) : g (n+1) = g n + w := by unfold g edge w; push_cast; ring
  let a := fun n => max 0 (g n - w)
  let f := fun n => min b (g n + 2*w)
  let U := fun n => insert (g n) ((J.filter (fun q => idx 1 m q.val = n)).image s)
  let A := fun n j => high R.N (a n) (η * Real.sqrt b/2) j (U n) ∩
    {ξ | disp R.N ξ b = z}
  have hcell (n : ℕ) (hn : n ∈ Finset.range m) (j : Dir d) :
      R.ν.real (A n j) ≤ 144 * ((2 / Real.sqrt b)^d *
        (768 * Real.exp 1 * (b/m)^2 / (η * Real.sqrt b)^4)) := by
    have hg : 0 ≤ g n := by unfold g edge; positivity
    have hgb : g n + w ≤ b := by
      rw [← hstep]
      apply mul_le_of_le_one_left hb'.le
      exact (div_le_one (by positivity : 0 < (m:ℝ))).mpr
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn))
    have ha : a n ≤ g n := max_le hg (by linarith)
    have hf : g n + w ≤ f n := le_min hgb (by linarith)
    have hab : 1 ≤ f n - a n := by linarith
    have hlen : f n - a n ≤ 3*w := by
      have h₁ : g n - w ≤ a n := le_max_right _ _
      have h₂ : f n ≤ g n + 2*w := min_le_right _ _
      linarith
    have ht : ∀ v ∈ U n, a n ≤ v ∧ v ≤ f n := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨ha, by linarith⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
      have eq := (Finset.mem_filter.mp hq).2
      have hq' := edge_bounds zero_lt_one hm' q.val hb'
      rw [clip_Q,eq] at hq'
      change g n ≤ _ ∧ _ ≤ g (n+1) at hq'
      rw [hstep] at hq'
      have hdist : |s q - (q.val:ℝ)*b| ≤ w := (hs q).2.2
      rw [abs_le] at hdist
      exact ⟨max_le (hs q).1 (by linarith), le_min (hs q).2.1 (by linarith)⟩
    have hx := pinned_max z R.hN_meas R.hN_mono R.hN0 R.hN_law
      (by linarith : 4 ≤ b) le_rfl (le_max_left 0 (g n-w)) hab (min_le_left _ _)
      (hlen.trans hwb) (show 0 < η * Real.sqrt b/2 by positivity) j _ ht
    refine hx.trans ?_
    calc
      _ ≤ (2 / Real.sqrt b)^d * (768 * Real.exp 1 * (3*w)^2 /
          (η * Real.sqrt b/2)^4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlen 2)
            (by positivity)) (by positivity)) (by positivity)
      _ = _ := by unfold w; ring
  have sub : ({ξ | ∃ q ∈ J, missed R b s m η ξ q} ∩ {ξ | disp R.N ξ b = z}) ⊆
      ⋃ n ∈ Finset.range m, ⋃ j, A n j := by
    rintro ξ ⟨⟨q,hq,i,hi⟩, hξ⟩
    let n := idx 1 m q.val
    have hn : n < m := by simpa [n] using idx_lt zero_lt_one hm' q.val
    unfold clamped path coord at hi
    rw [snap_clip zero_lt_one hm', ← sub_div, abs_div, abs_of_pos hr, lt_div_iff₀ hr] at hi
    have eq : (snap 1 m q.val:ℝ)*b = g n := by unfold g edge n snap; push_cast; rfl
    rw [eq] at hi
    have hs' : s q ∈ U n := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := high_cell (a:=a n) R ξ (U n) hs' (Finset.mem_insert_self _ _) i hi
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, Set.mem_iUnion.mpr ⟨j,hj,hξ⟩⟩
  refine (measureReal_mono sub (measure_ne_top R.ν _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun n hn =>
    (measureReal_iUnion_fintype_le (μ:=R.ν) (A n)).trans (Finset.sum_le_sum fun j _ => hcell n hn j))).trans ?_
  simp [cost,Dir]
  exact le_of_eq (by ring)

end GPathBridge.Multi
end
