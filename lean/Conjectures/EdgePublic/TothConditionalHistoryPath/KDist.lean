import Conjectures.EdgePublic.TothConditionalHistoryPath.KClip

namespace Path765
open RefreshPath Finset
open TothMixing (d1 rank_l1_contr)
open scoped Pointwise
noncomputable section

lemma scl_rank {a : ℝ} (ha : 0 < a) (x : Y) :
    rank (scl a x) = scl a (rank x) := by
  funext i
  have he : levels (scl a x) i = a • levels x i := by
    ext r
    simp only [Set.mem_smul_set, levels, Set.mem_setOf_eq, smul_eq_mul, scl]
    constructor
    · rintro ⟨hr,e,h,h'⟩
      exact ⟨r/a,⟨div_pos hr ha,e,h,fun j => (div_le_iff₀' ha).mpr (h' j)⟩,
        mul_div_cancel₀ _ ha.ne'⟩
    · rintro ⟨s,⟨hs,e,h,h'⟩,rfl⟩
      exact ⟨mul_pos ha hs,e,h,fun j => mul_le_mul_of_nonneg_left (h' j) ha.le⟩
  rw [rank,he,Real.sSup_smul_of_nonneg ha.le]
  rfl

lemma van_rank {m : ℕ} {y : Y} (hv : van m y) : van m (rank y) := by
  intro i hi
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (rank_nonneg _ _)
  rintro t ⟨ht,e,h,he⟩
  by_contra h'
  have hb (v) : e v < m := by
    by_contra! h1
    exact ht.not_ge ((he v).trans_eq (hv _ h1))
  have hl := Fintype.card_le_of_injective (fun v => (⟨e v,hb v⟩ : Fin m))
    (fun _ _ eq => h (congrArg Fin.val eq))
  simp only [Fintype.card_fin] at hl
  omega

private lemma shift_rank {x z : Y} (hx : State x) (hz : State (rank z))
    (hb : ∀ j, z j ≤ 1) (i : ℕ) {f : ℕ → ℕ} (hf : Function.Injective f)
    (he : ∀ j, j ≠ i → x j ≤ z (f j)) (m : ℕ) :
    x (m+1) ≤ rank z m := by
  rcases (hx.2.1 (m+1)).eq_or_lt with h|h
  · exact h.symm.trans_le (hz.2.1 _)
  let u (l : Fin (m+1)) := if l.val < i then l.val else l.val+1
  have hu : Function.Injective u := by
    intro v w eq
    apply Fin.ext
    unfold u at eq
    split_ifs at eq <;> omega
  refine le_csSup (levels_bdd hb m) ⟨h,f ∘ u,hf.comp hu,?_⟩
  intro l
  exact (hx.1 (show u l ≤ m+1 by unfold u; split <;> omega)).trans
    (he (u l) (by unfold u; split <;> omega))

lemma d_step {x z y w : Y} {m : ℕ} (hx : State x) (hz : State z)
    (hy : Summable y) (hw : Summable w) (hvy : van (m+1) y) (hvw : van m w)
    (hc : d1 z w ≤ d1 x y) (hi : ∀ i, x (i+1) ≤ z i) :
    preD m z w ≤ preD (m+1) x y := by
  rw [← sum_preD hx.2.2.summable hy hx.2.1 hvy, ← sum_preD hz.2.2.summable hw hz.2.1 hvw] at hc
  have ht : ∑' i, x (i+(m+1)) ≤ ∑' i, z (i+m) := by
    apply ((summable_nat_add_iff (m+1)).2 hx.2.2.summable).tsum_le_tsum _
      ((summable_nat_add_iff m).2 hz.2.2.summable)
    intro i
    rw [← Nat.add_assoc]
    exact hi _
  linarith

lemma d_cut {a : ℝ} (ha : 0 < a) {x y : Y} (hx : State x) (hy : State y)
    {m : ℕ} (hv : van m y) {n : ℕ} (hm : m+1 ≤ n)
    (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let z := rank (cut x i t)
    let w := rank (cut y i t)
    State z ∧ State w ∧ van (m+1) w ∧
    preD n z (scl a w) ≤ preD (n+1) x (scl a y) := by
  intro z w
  have hx0 := cut_nn hx.2.1 i ht
  have hs := cut_sum hx.2.2 i t
  have hz := rank_state hx0 hs
  have hw := rank_state (cut_nn hy.2.1 i ht) (cut_sum hy.2.2 i t)
  have hvw : van (m+1) w := by
    apply van_rank
    intro j hj
    simp [cut, show j ≠ 0 by omega, hv (j-1) (by omega)]
    by_cases h : j-1=i
    · subst i; simp [hv (j-1) (by omega)]
    · simp [h]
  refine ⟨hz,hw,hvw,d_step hx hz (hy.2.2.summable.mul_left a) (hw.2.2.summable.mul_left a)
    (fun j hj => by simp [scl,hv j (by omega)]) (fun j hj => by simp [scl,hvw j (by omega)])
    ?_ ?_⟩
  · have e : scl a w = rank (cut (scl a y) i t) := by
      unfold w
      rw [← scl_rank ha]
      congr 1
      funext j
      simp only [scl,cut]
      split_ifs <;> ring
    rw [e]
    exact (rank_l1_contr hx0 (cut_nn (x:=scl a y) (fun j => mul_nonneg ha.le (hy.2.1 j)) i ht)
      hs.summable (by
        have h : cut (scl a y) i t = scl a (cut y i t) := by
          funext j; simp only [scl,cut]; split_ifs <;> ring
        rw [h]
        exact (cut_sum hy.2.2 i t).summable.mul_left a)).trans
      (TothMixing.d1_cut_same_t hx.2.2.summable (hy.2.2.summable.mul_left a) i ht).le
  · exact shift_rank hx hz (fun j => by simpa using sum_bound hx0 hs {j}) i
      Nat.succ_injective (fun j hj => by simp [cut,hj])

lemma d_join {a : ℝ} (ha : 0 < a) {x y : Y} (hx : State x) (hy : State y)
    {m : ℕ} (hv : van m y) {n : ℕ} (hm : m+1 ≤ n)
    {i j : ℕ} (hi : i < m) (hne : i ≠ j) :
    let z := rank (RefreshPath.join x i j)
    let w := rank (RefreshPath.join y i j)
    State z ∧ State w ∧ van (m+1) w ∧
    preD n z (scl a w) ≤ preD (n+1) x (scl a y) := by
  intro z w
  have hx0 := join_nn hx.2.1 i j
  have hs := join_sum hx.2.2 hne
  have hz := rank_state hx0 hs
  have hw := rank_state (join_nn hy.2.1 i j) (join_sum hy.2.2 hne)
  have hvw : van (m+1) w := by
    apply van_rank
    intro v h
    simp [RefreshPath.join,show v ≠ i by omega,hv v (by omega)]
  refine ⟨hz,hw,hvw,d_step hx hz (hy.2.2.summable.mul_left a) (hw.2.2.summable.mul_left a)
    (fun v h => by simp [scl,hv v (by omega)]) (fun v h => by simp [scl,hvw v (by omega)])
    ?_ ?_⟩
  · have e : RefreshPath.join (scl a y) i j = scl a (RefreshPath.join y i j) := by
      funext v; simp only [scl,RefreshPath.join]; split_ifs <;> ring
    unfold w
    rw [← scl_rank ha,← e]
    exact (rank_l1_contr hx0 (join_nn (x:=scl a y) (fun v => mul_nonneg ha.le (hy.2.1 v)) i j)
      hs.summable (by rw [e]; exact (join_sum hy.2.2 hne).summable.mul_left a)).trans
      (TothMixing.d1_join_le hx.2.2.summable (hy.2.2.summable.mul_left a) hne)
  · refine shift_rank hx hz (fun v => by simpa using sum_bound hx0 hs {v}) j
      Function.injective_id (fun v h => ?_)
    by_cases e : v = i
    · subst v; simp [RefreshPath.join,hy.2.1,hx.2.1]
    · simp [RefreshPath.join,e,h]

end
end Path765
