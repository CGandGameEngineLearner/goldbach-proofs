import Mathlib

namespace SSC

open scoped BigOperators

private lemma overlap_split (a b : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    max 0 (min b x - max a 0) + max 0 (min b y - max a x)
      = max 0 (min b y - max a 0) := by
  have h0 : (0:ℝ) ≤ y := le_trans hx hxy
  simp only [max_def, min_def]
  split_ifs <;> linarith

def AT (T : Finset ℕ) (v : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ y ∈ T.filter (fun y => x < y), v y

private lemma AT_insert_min (T : Finset ℕ) (z : ℕ) (hz : ∀ y ∈ T, z < y) (v : ℕ → ℝ) :
    AT (insert z T) v z = ∑ y ∈ T, v y := by
  unfold AT
  have h : (insert z T).filter (fun y => z < y) = T := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · rw [h1] at h2
        exact absurd h2 (lt_irrefl z)
      · exact h1
    · intro hy
      exact ⟨Or.inr hy, hz y hy⟩
  rw [h]

lemma partition_sum (T : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ x ∈ T, 0 < v x) :
    ∀ a b : ℝ,
    ∑ x ∈ T, max 0 (min b (AT T v x + v x) - max a (AT T v x))
      = max 0 (min b (∑ x ∈ T, v x) - max a 0) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro a b
    simp only [Finset.sum_empty]
    have hle : min b 0 - max a 0 ≤ 0 := by
      have h1 : min b 0 ≤ 0 := min_le_right _ _
      have h2 : 0 ≤ max a 0 := le_max_right _ _
      linarith
    rw [max_eq_left hle]
  | insert z S hz ih =>
    intro a b
    have hzS : z ∉ S := fun h => absurd (hz z h) (lt_irrefl z)
    have hvS : ∀ x ∈ S, 0 < v x := fun x hx => hv x (Finset.mem_insert_of_mem hx)
    have hvz : 0 < v z := hv z (Finset.mem_insert_self z S)
    have hAT_S : ∀ x ∈ S, AT (insert z S) v x = AT S v x := by
      intro x hx
      unfold AT
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy | hy, hlt⟩
        · rw [hy] at hlt
          exact absurd hlt (not_lt.mpr (le_of_lt (hz x hx)))
        · exact ⟨hy, hlt⟩
      · rintro ⟨hy, hlt⟩
        exact ⟨Or.inr hy, hlt⟩
    have hAT_z : AT (insert z S) v z = ∑ y ∈ S, v y := AT_insert_min S z hz v
    rw [Finset.sum_insert hzS]
    have hsum : ∑ x ∈ S, max 0 (min b (AT (insert z S) v x + v x) - max a (AT (insert z S) v x))
        = ∑ x ∈ S, max 0 (min b (AT S v x + v x) - max a (AT S v x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hAT_S x hx]
    rw [hsum, ih hvS a b, hAT_z]
    have hW : 0 ≤ ∑ y ∈ S, v y := Finset.sum_nonneg (fun y hy => le_of_lt (hvS y hy))
    have hstep := overlap_split a b hW (by linarith : ∑ y ∈ S, v y ≤ ∑ y ∈ S, v y + v z)
    rw [Finset.sum_insert hzS]
    rw [show v z + ∑ y ∈ S, v y = ∑ y ∈ S, v y + v z by ring]
    linarith [hstep]

private lemma min_add_shift (a b s : ℝ) : min (a + s) b = min a (b - s) + s := by
  rcases le_total (a + s) b with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

private lemma max_add_shift (a b s : ℝ) : max (a + s) b = max a (b - s) + s := by
  rcases le_total (a + s) b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]

private lemma maxmin_shift (W B v T : ℝ) :
    max 0 (min (W + B + v - T) W - max (W + B - T) 0)
      = max 0 (min T (B + v) - max (T - W) B) := by
  have h1 : min (W + B + v - T) W = W + min (B + v - T) 0 := by
    have h : W + B + v - T = W + (B + v - T) := by ring
    rw [h]
    have := min_add_add_left W (B + v - T) 0
    simpa using this
  have h2 : max (W + B - T) 0 = W + max (B - T) (-W) := by
    have h : W + B - T = W + (B - T) := by ring
    have h0 : (0:ℝ) = W + (-W) := by ring
    rw [h, h0]
    have := max_add_add_left W (B - T) (-W)
    simpa using this
  rw [h1, h2]
  have e1 : min (B + v - T) 0 + T = min (B + v) T := by
    have h := min_add_add_right (B + v - T) 0 T
    rw [show (B + v - T) + T = B + v by ring, zero_add] at h
    exact h.symm
  have e2 : max (B - T) (-W) + T = max B (T - W) := by
    have h := max_add_add_right (B - T) (-W) T
    rw [show (B - T) + T = B by ring, show -W + T = T - W by ring] at h
    exact h.symm
  have h3 : (W + min (B + v - T) 0) - (W + max (B - T) (-W)) = min (B + v) T - max B (T - W) := by
    linarith
  rw [h3, min_comm (B + v) T, max_comm B (T - W)]

lemma sum_residue (V : Finset ℕ) {l : ℕ} (hl : 0 < l) (f : ℕ → ℝ) :
    ∑ c ∈ Finset.range l, ∑ x ∈ V.filter (fun x => x % l = c), f x = ∑ x ∈ V, f x := by
  have h1 : ∀ c ∈ Finset.range l, ∑ x ∈ V.filter (fun x => x % l = c), f x
      = ∑ x ∈ V, if x % l = c then f x else 0 := by
    intro c hc
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (x % l)]
  · simp
  · intro c hc hne
    rw [if_neg (fun h : x % l = c => hne h.symm)]
  · intro hnot
    exact absurd (Finset.mem_range.2 (Nat.mod_lt x hl)) hnot

lemma class_cross (V : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ x ∈ V, 0 < v x)
    (e : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ i ∈ V.filter (fun i => e < i), ∑ j ∈ V.filter (fun j => j ≤ e),
      max 0 (min (AT V v i + v i + T) (AT V v j + v j) - max (AT V v i + T) (AT V v j)) ≤ T := by
  set W : Finset ℕ := V.filter (fun i => e < i) with hWdef
  set R : Finset ℕ := V.filter (fun j => j ≤ e) with hRdef
  have hvW : ∀ x ∈ W, 0 < v x := by
    intro x hx
    rw [hWdef] at hx
    exact hv x (Finset.mem_filter.1 hx).1
  have hvR : ∀ x ∈ R, 0 < v x := by
    intro x hx
    rw [hRdef] at hx
    exact hv x (Finset.mem_filter.1 hx).1
  have hAT_W : ∀ i ∈ W, AT V v i = AT W v i := by
    intro i hi
    rw [hWdef] at hi
    have hie : e < i := (Finset.mem_filter.1 hi).2
    unfold AT
    congr 1
    ext y
    simp only [hWdef, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hlt⟩; exact ⟨⟨hy, by omega⟩, hlt⟩
    · rintro ⟨⟨hy, _⟩, hlt⟩; exact ⟨hy, hlt⟩
  have hAT_R : ∀ j ∈ R, AT V v j = (∑ i ∈ W, v i) + AT R v j := by
    intro j hj
    rw [hRdef] at hj
    have hje : j ≤ e := (Finset.mem_filter.1 hj).2
    unfold AT
    have hunion : V.filter (fun y => j < y) = W ∪ R.filter (fun y => j < y) := by
      ext y
      simp only [hWdef, hRdef, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hy, hlt⟩
        rcases lt_or_ge e y with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨⟨hy, h⟩, hlt⟩
      · rintro (⟨hy, h⟩ | ⟨⟨hy, h⟩, hlt⟩)
        · exact ⟨hy, by omega⟩
        · exact ⟨hy, hlt⟩
    have hdisj : Disjoint W (R.filter (fun y => j < y)) := by
      rw [Finset.disjoint_left]
      intro y hyW hyR
      rw [hWdef] at hyW
      rw [hRdef] at hyR
      have h1' : e < y := (Finset.mem_filter.1 hyW).2
      have h2' : y ≤ e := (Finset.mem_filter.1 (Finset.mem_filter.1 hyR).1).2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hinner : ∀ j ∈ R,
      ∑ i ∈ W, max 0 (min (AT V v i + v i + T) (AT V v j + v j) - max (AT V v i + T) (AT V v j))
        = max 0 (min T (AT R v j + v j) - max (T - ∑ i ∈ W, v i) (AT R v j)) := by
    intro j hj
    have h1' : ∑ i ∈ W, max 0 (min (AT V v i + v i + T) (AT V v j + v j) - max (AT V v i + T) (AT V v j))
        = ∑ i ∈ W, max 0 (min (AT W v i + v i + T) (AT V v j + v j) - max (AT W v i + T) (AT V v j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hAT_W i hi]
    rw [h1']
    have h2' : ∀ i ∈ W, max 0 (min (AT W v i + v i + T) (AT V v j + v j) - max (AT W v i + T) (AT V v j))
        = max 0 (min (AT V v j + v j - T) (AT W v i + v i) - max (AT V v j - T) (AT W v i)) := by
      intro i hi
      rw [min_add_shift (AT W v i + v i) (AT V v j + v j) T,
          max_add_shift (AT W v i) (AT V v j) T]
      rw [min_comm (AT W v i + v i) (AT V v j + v j - T), max_comm (AT W v i) (AT V v j - T)]
      congr 1
      ring
    rw [Finset.sum_congr rfl h2']
    rw [partition_sum W v hvW (AT V v j - T) (AT V v j + v j - T)]
    rw [hAT_R j hj]
    exact maxmin_shift (∑ i ∈ W, v i) (AT R v j) (v j) T
  rw [Finset.sum_comm]
  have hsum' : ∑ j ∈ R, ∑ i ∈ W, max 0 (min (AT V v i + v i + T) (AT V v j + v j) - max (AT V v i + T) (AT V v j))
      = ∑ j ∈ R, max 0 (min T (AT R v j + v j) - max (T - ∑ i ∈ W, v i) (AT R v j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hinner j hj
  rw [hsum', partition_sum R v hvR (T - ∑ i ∈ W, v i) T]
  refine max_le hT ?_
  have h1' : min T (∑ x ∈ R, v x) ≤ T := min_le_left _ _
  have h2' : 0 ≤ max (T - ∑ i ∈ W, v i) 0 := le_max_right _ _
  linarith

end SSC

open SSC

theorem Conjectures.Collatz.ShellStripCoupling : (by
  classical
  exact (∀ (K l : ℕ) (N : ℝ) (w : ℕ → ℝ),
    0 < l → 10000000 * (l : ℝ) ≤ N →
    (∀ i < K, (10849 : ℝ) / 10000 * l ≤ w i ∧ w i ≤ (6 : ℝ) / 5 * l) →
    let L := ⌊(922 : ℝ) / 1000 * N⌋₊;
    let T := N + 6 * l;
    let I := Finset.range K;
    ∃ p : ℕ → ℕ → ℝ,
      (∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j) ∧
      (∀ i ∈ I, (∑ j ∈ I, p i j) = if L ≤ i then w i else 0) ∧
      (∀ j ∈ I, (∑ i ∈ I, p i j) ≤ w j) ∧
      (∀ i ∈ I, ∀ j ∈ I, 0 < p i j →
        ∃ k : ℕ, j + k * l = i ∧ k * l ≤ L ∧
          (∑ r ∈ Finset.range k, w (i - r * l)) ∈ Set.Icc (N + 4 * l) (N + 8 * l)) ∧
      (∀ e < K - 1, (∑ i ∈ I, ∑ j ∈ I, if j ≤ e ∧ e < i then p i j else 0) ≤ T * l))) := by
  classical
  intro K l N w hl hN hw
  dsimp only
  set L : ℕ := ⌊(922 : ℝ) / 1000 * N⌋₊ with hLdef
  set T : ℝ := N + 6 * l with hTdef
  set I : Finset ℕ := Finset.range K with hIdef
  let A : ℕ → ℝ := fun i => ∑ j ∈ I.filter (fun j => i < j ∧ j % l = i % l), w j
  let p : ℕ → ℕ → ℝ := fun i j =>
    if L ≤ i ∧ j % l = i % l then
      max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j))
    else 0
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hN0 : (0 : ℝ) ≤ N := by
    have h0 : (0 : ℝ) ≤ 10000000 * (l : ℝ) := by positivity
    linarith
  have hT0 : (0 : ℝ) ≤ T := by rw [hTdef]; linarith
  have hIiff : ∀ j : ℕ, j ∈ I ↔ j < K := by
    intro j; rw [hIdef]; simp
  have hwpos : ∀ i < K, 0 < w i := by
    intro i hi
    have h := (hw i hi).1
    have h2 : (0:ℝ) < (10849:ℝ)/10000 * (l:ℝ) := by positivity
    linarith
  have hwlo : ∀ i < K, (10849:ℝ)/10000 * (l:ℝ) ≤ w i := fun i hi => (hw i hi).1
  have hwhi : ∀ i < K, w i ≤ (6:ℝ)/5 * (l:ℝ) := fun i hi => (hw i hi).2
  have hTle : ∀ i < K, w i ≤ T := by
    intro i hi
    have h1 := hwhi i hi
    rw [hTdef]
    linarith
  have hLle : (L : ℝ) ≤ (922:ℝ)/1000 * N := by
    rw [hLdef]
    exact Nat.floor_le (show (0:ℝ) ≤ (922:ℝ)/1000 * N by positivity)
  have hLgt : (922:ℝ)/1000 * N < (L:ℝ) + 1 := by
    rw [hLdef]
    exact Nat.lt_floor_add_one _
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonneg
    intro i hi j hj
    show 0 ≤ p i j
    by_cases h : L ≤ i ∧ j % l = i % l
    · dsimp only [p]
      rw [if_pos h]
      exact le_max_left _ _
    · dsimp only [p]
      rw [if_neg h]
  · -- row sums
    intro i hi
    by_cases hLi : L ≤ i
    · rw [if_pos hLi]
      set Tc : Finset ℕ := I.filter (fun j => j % l = i % l) with hTcdef
      have hiTc : i ∈ Tc := by rw [hTcdef]; exact Finset.mem_filter.2 ⟨hi, rfl⟩
      have hA_mem : A i = ∑ j ∈ Tc.filter (fun j => i < j), w j := by
        rw [hTcdef]
        show ∑ j ∈ I.filter (fun j => i < j ∧ j % l = i % l), w j
            = ∑ j ∈ (I.filter (fun j => j % l = i % l)).filter (fun j => i < j), w j
        congr 1
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
      have hA_all : ∀ j ∈ Tc, A j = AT Tc w j := by
        intro j hj
        rw [hTcdef] at hj
        have hjI : j ∈ I := (Finset.mem_filter.1 hj).1
        have hjmod : j % l = i % l := (Finset.mem_filter.1 hj).2
        rw [hTcdef]
        show ∑ k ∈ I.filter (fun k => j < k ∧ k % l = j % l), w k
            = ∑ k ∈ (I.filter (fun k => k % l = i % l)).filter (fun k => j < k), w k
        congr 1
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.trans hjmod⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3.trans hjmod.symm⟩
      have houter : ∑ j ∈ I, p i j
          = ∑ j ∈ Tc, max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j)) := by
        have h1 : ∑ j ∈ I, p i j
            = ∑ j ∈ I, if j % l = i % l then
                max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j)) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          show p i j = _
          by_cases h : j % l = i % l
          · have hc : L ≤ i ∧ j % l = i % l := ⟨hLi, h⟩
            dsimp only [p]
            rw [if_pos hc, if_pos h]
          · have hc : ¬ (L ≤ i ∧ j % l = i % l) := fun hh => h hh.2
            dsimp only [p]
            rw [if_neg hc, if_neg h]
        rw [h1, ← Finset.sum_filter]
      rw [houter]
      have hpt : ∀ j ∈ Tc, max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j))
          = max 0 (min (A i + w i + T) (AT Tc w j + w j) - max (A i + T) (AT Tc w j)) := by
        intro j hj
        rw [← hA_all j hj]
      rw [Finset.sum_congr rfl hpt]
      have hv : ∀ x ∈ Tc, 0 < w x := by
        intro x hx
        exact hwpos x (hIiff x |>.1 (Finset.mem_filter.1 hx).1)
      have key := partition_sum Tc w hv (A i + T) (A i + w i + T)
      -- capacity bound
      have hcap : A i + w i + T ≤ ∑ j ∈ Tc, w j := by
        have h1 : A i + w i = ∑ j ∈ Tc.filter (fun j => i ≤ j), w j := by
          have hins : Tc.filter (fun j => i ≤ j) = insert i (Tc.filter (fun j => i < j)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hj, hle⟩
              rcases lt_or_eq_of_le hle with hh | hh
              · exact Or.inr ⟨hj, hh⟩
              · exact Or.inl hh.symm
            · rintro (hjeq | ⟨hj, hlt⟩)
              · rw [hjeq]
                exact ⟨hiTc, le_refl i⟩
              · exact ⟨hj, le_of_lt hlt⟩
          have hni : i ∉ Tc.filter (fun j => i < j) := by
            simp
          rw [hins, Finset.sum_insert hni, hA_mem]
          ring
        have h2 : ∑ j ∈ Tc, w j = ∑ j ∈ Tc.filter (fun j => j < i), w j
            + ∑ j ∈ Tc.filter (fun j => i ≤ j), w j := by
          have hfil : Tc.filter (fun j => ¬ j < i) = Tc.filter (fun j => i ≤ j) := by
            ext j; simp [not_lt]
          rw [← Finset.sum_filter_add_sum_filter_not Tc (fun j => j < i) w, hfil]
        have h3 : T ≤ ∑ j ∈ Tc.filter (fun j => j < i), w j := by
          set q : ℕ := i / l with hqdef
          have hdiv := Nat.div_add_mod i l
          have hql_nat : l * q + i % l = i := by
            rw [hqdef]; exact hdiv
          have hq_le : q * l ≤ i := by
            have : l * q ≤ i := by omega
            rwa [Nat.mul_comm] at this
          have hsub : ∀ t ∈ Finset.range q, i - (t+1)*l ∈ Tc.filter (fun j => j < i) := by
            intro t ht
            have htq : t < q := Finset.mem_range.1 ht
            have htl : (t+1)*l ≤ i := by
              have h1 : (t+1) ≤ q := by omega
              have h2 : (t+1)*l ≤ q*l := Nat.mul_le_mul_right l h1
              omega
            have hjadd : i - (t+1)*l + (t+1)*l = i := Nat.sub_add_cancel htl
            have hlt : i - (t+1)*l < i := by
              have hpos : 0 < (t+1)*l := by
                have : 0 < t+1 := by omega
                exact Nat.mul_pos this hl
              omega
            have hmod : (i - (t+1)*l) % l = i % l := by
              have hzero : ((t+1)*l) % l = 0 := by
                rw [Nat.mul_comm]
                exact Nat.mul_mod_right l (t+1)
              have h : i % l = (i - (t+1)*l + (t+1)*l) % l := by rw [hjadd]
              rw [h, Nat.add_mod, hzero, add_zero]
              exact (Nat.mod_mod _ _).symm
            have hiK : i < K := (hIiff i).1 hi
            have hmemI : i - (t+1)*l ∈ I := (hIiff _).2 (by omega)
            exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hmemI, hmod⟩, hlt⟩
          have hinj : Set.InjOn (fun t => i - (t+1)*l) (↑(Finset.range q)) := by
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            change i - (a+1)*l = i - (b+1)*l at hab
            have ha' : (a+1)*l ≤ i := by
              have h1 : (a+1) ≤ q := by omega
              have h2 : (a+1)*l ≤ q*l := Nat.mul_le_mul_right l h1
              omega
            have hb' : (b+1)*l ≤ i := by
              have h1 : (b+1) ≤ q := by omega
              have h2 : (b+1)*l ≤ q*l := Nat.mul_le_mul_right l h1
              omega
            have e1 : i - (a+1)*l + (a+1)*l = i := Nat.sub_add_cancel ha'
            have e2 : i - (b+1)*l + (b+1)*l = i := Nat.sub_add_cancel hb'
            have xa : (a+1)*l = i - (i - (a+1)*l) := by omega
            have xb : (b+1)*l = i - (i - (b+1)*l) := by omega
            have hmul : (a+1)*l = (b+1)*l := by rw [xa, xb, hab]
            have h2 : a + 1 = b + 1 := Nat.mul_right_cancel hl hmul
            omega
          let g : ℕ → ℕ := fun t => i - (t+1)*l
          have hsub' : (Finset.range q).image g ⊆ Tc.filter (fun j => j < i) := by
            intro j hj
            rw [Finset.mem_image] at hj
            rcases hj with ⟨t, ht, rfl⟩
            exact hsub t ht
          have hle1 : ∑ j ∈ (Finset.range q).image g, w j ≤ ∑ j ∈ Tc.filter (fun j => j < i), w j := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub'
            intro j hj _
            have hjI : j ∈ I := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1
            exact le_of_lt (hwpos j (hIiff j |>.1 hjI))
          have hsumim : ∑ j ∈ (Finset.range q).image g, w j = ∑ t ∈ Finset.range q, w (g t) := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            exact hinj ha hb hab
          have hle2 : (q : ℝ) * ((10849:ℝ)/10000 * (l:ℝ))
              ≤ ∑ t ∈ Finset.range q, w (g t) := by
            have hstep : ∑ t ∈ Finset.range q, ((10849:ℝ)/10000 * (l:ℝ))
                ≤ ∑ t ∈ Finset.range q, w (g t) := by
              apply Finset.sum_le_sum
              intro t ht
              apply hwlo
              have := hsub t ht
              exact hIiff _ |>.1 (Finset.mem_filter.1 (Finset.mem_filter.1 this).1).1
            rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep
          have hnum : T ≤ (q : ℝ) * ((10849:ℝ)/10000 * (l:ℝ)) := by
            have hmodlt : i % l < l := Nat.mod_lt i hl
            have hql : (q:ℝ) * (l:ℝ) = (i:ℝ) - ((i % l : ℕ) : ℝ) := by
              have h : (l:ℝ) * (q:ℝ) + ((i % l : ℕ) : ℝ) = (i:ℝ) := by
                exact_mod_cast hql_nat
              linarith
            have hmodR : ((i % l : ℕ) : ℝ) ≤ (l:ℝ) - 1 := by
              have h1 : i % l ≤ l - 1 := by omega
              have h2 : ((i % l : ℕ) : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast h1
              have h3 : ((l - 1 : ℕ) : ℝ) = (l:ℝ) - 1 := by
                rw [Nat.cast_sub hl]; norm_num
              linarith
            have hi_gt : (922:ℝ)/1000 * N - 1 < (i:ℝ) := by
              have hLi' : (L:ℝ) ≤ (i:ℝ) := by exact_mod_cast hLi
              linarith
            have hq_gt : (922:ℝ)/1000 * N - (l:ℝ) < (q:ℝ) * (l:ℝ) := by
              linarith
            have hcoef : (10849:ℝ)/10000 * ((922:ℝ)/1000) = 1 + (2778:ℝ)/10000000 := by norm_num
            rw [hTdef]
            nlinarith [hq_gt, hcoef, hN, hl1, hl0]
          linarith [hle1, hsumim, hle2, hnum]
        linarith [h1, h2, h3]
      have hgoal : ∑ x ∈ Tc, max 0 (min (A i + w i + T) (AT Tc w x + w x) - max (A i + T) (AT Tc w x))
          = w i := by
        rw [key]
        have hmin : min (A i + w i + T) (∑ x ∈ Tc, w x) = A i + w i + T := min_eq_left hcap
        have hAi0 : 0 ≤ A i := by
          apply Finset.sum_nonneg
          intro j hj
          exact le_of_lt (hwpos j (hIiff j |>.1 (Finset.mem_filter.1 hj).1))
        have hmax : max (A i + T) 0 = A i + T := max_eq_left (by linarith)
        rw [hmin, hmax]
        have hw0 : 0 ≤ w i := le_of_lt (hwpos i (hIiff i |>.1 hi))
        rw [show A i + w i + T - (A i + T) = w i by ring]
        exact max_eq_right hw0
      exact hgoal
    · rw [if_neg hLi]
      have hzero : ∀ j ∈ I, p i j = 0 := by
        intro j hj
        show p i j = 0
        have hnot : ¬ (L ≤ i ∧ j % l = i % l) := fun h => hLi h.1
        dsimp only [p]
        rw [if_neg hnot]
      rw [Finset.sum_eq_zero hzero]
  · -- column sums
    intro j hj
    set Tc : Finset ℕ := I.filter (fun t => t % l = j % l) with hTcdef
    have hjTc : j ∈ Tc := by rw [hTcdef]; exact Finset.mem_filter.2 ⟨hj, rfl⟩
    have hA_all : ∀ x ∈ Tc, A x = AT Tc w x := by
      intro x hx
      rw [hTcdef] at hx
      have hxI : x ∈ I := (Finset.mem_filter.1 hx).1
      have hxmod : x % l = j % l := (Finset.mem_filter.1 hx).2
      rw [hTcdef]
      show ∑ k ∈ I.filter (fun k => x < k ∧ k % l = x % l), w k
          = ∑ k ∈ (I.filter (fun k => k % l = j % l)).filter (fun k => x < k), w k
      congr 1
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.trans hxmod⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3.trans hxmod.symm⟩
    have hv : ∀ x ∈ Tc, 0 < w x := by
      intro x hx
      have hxI : x ∈ I := (Finset.mem_filter.1 hx).1
      exact hwpos x ((hIiff x).1 hxI)
    have hstep1 : ∑ i ∈ I, p i j ≤
        ∑ i ∈ Tc, max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j)) := by
      have hsplit : ∑ i ∈ I, p i j
          = ∑ i ∈ I, if i % l = j % l then p i j else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i % l = j % l
        · rw [if_pos h]
        · rw [if_neg h]
          have hnot : ¬ (L ≤ i ∧ j % l = i % l) := fun hh => h hh.2.symm
          dsimp only [p]
          rw [if_neg hnot]
      rw [hsplit, ← Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i hi
      have hicon : i ∈ I ∧ i % l = j % l := Finset.mem_filter.1 hi
      by_cases hLi : L ≤ i
      · have hc : L ≤ i ∧ j % l = i % l := ⟨hLi, hicon.2.symm⟩
        dsimp only [p]
        rw [if_pos hc]
      · have hnc : ¬ (L ≤ i ∧ j % l = i % l) := fun hh => hLi hh.1
        show p i j ≤ _
        dsimp only [p]
        rw [if_neg hnc]
        exact le_max_left _ _
    have hstep2 : ∑ i ∈ Tc, max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j))
        = ∑ i ∈ Tc, max 0 (min (AT Tc w j + w j - T) (AT Tc w i + w i) - max (AT Tc w j - T) (AT Tc w i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hA_all i hi, hA_all j hjTc,
          min_add_shift (AT Tc w i + w i) (AT Tc w j + w j) T,
          max_add_shift (AT Tc w i) (AT Tc w j) T]
      rw [min_comm (AT Tc w i + w i) (AT Tc w j + w j - T), max_comm (AT Tc w i) (AT Tc w j - T)]
      congr 1
      ring
    have hstep3 : ∑ i ∈ Tc, max 0 (min (AT Tc w j + w j - T) (AT Tc w i + w i) - max (AT Tc w j - T) (AT Tc w i))
        = max 0 (min (AT Tc w j + w j - T) (∑ x ∈ Tc, w x) - max (AT Tc w j - T) 0) :=
      partition_sum Tc w hv (AT Tc w j - T) (AT Tc w j + w j - T)
    calc ∑ i ∈ I, p i j
        ≤ ∑ i ∈ Tc, max 0 (min (A i + w i + T) (A j + w j) - max (A i + T) (A j)) := hstep1
      _ = ∑ i ∈ Tc, max 0 (min (AT Tc w j + w j - T) (AT Tc w i + w i) - max (AT Tc w j - T) (AT Tc w i)) := hstep2
      _ = max 0 (min (AT Tc w j + w j - T) (∑ x ∈ Tc, w x) - max (AT Tc w j - T) 0) := hstep3
      _ ≤ w j := by
          have hwj : 0 ≤ w j := le_of_lt (hwpos j ((hIiff j).1 hj))
          apply max_le hwj
          have h1 : min (AT Tc w j + w j - T) (∑ x ∈ Tc, w x) ≤ AT Tc w j + w j - T := min_le_left _ _
          have h2 : AT Tc w j - T ≤ max (AT Tc w j - T) 0 := le_max_left _ _
          linarith
  · -- support
    intro i hi j hj hp
    have hiK : i < K := (hIiff i).1 hi
    have hjK : j < K := (hIiff j).1 hj
    have hcond : L ≤ i ∧ j % l = i % l := by
      by_contra h
      have hz : p i j = 0 := by
        dsimp only [p]; rw [if_neg h]
      linarith
    obtain ⟨hLi, hmod⟩ := hcond
    have hAstep : ∀ x : ℕ, x + l < K → A x = w (x + l) + A (x + l) := by
      intro x hxK
      show ∑ t ∈ I.filter (fun t => x < t ∧ t % l = x % l), w t
          = w (x + l) + ∑ t ∈ I.filter (fun t => x + l < t ∧ t % l = (x + l) % l), w t
      have hmodl : (x + l) % l = x % l := by
        rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
      have hset : I.filter (fun t => x < t ∧ t % l = x % l)
          = insert (x + l) (I.filter (fun t => x + l < t ∧ t % l = (x + l) % l)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, hIdef, Finset.mem_range]
        constructor
        · rintro ⟨htK, hxt, hmodt⟩
          by_cases heq : t = x + l
          · exact Or.inl heq
          · right
            refine ⟨htK, ?_, ?_⟩
            · have hdvd : l ∣ t - x := Nat.ModEq.dvd' (show x ≡ t [MOD l] from hmodt.symm)
              obtain ⟨m, hm⟩ := hdvd
              have hmpos : 0 < m := by
                rcases Nat.eq_zero_or_pos m with h0 | h0
                · subst h0; simp at hm; omega
                · exact h0
              have hmul : l ≤ l * m := by
                have := Nat.mul_le_mul_left l hmpos
                simpa using this
              omega
            · rw [hmodl]; exact hmodt
        · rintro (rfl | ⟨htK, hxl, hmodt⟩)
          · refine ⟨by omega, by omega, ?_⟩
            rw [hmodl]
          · refine ⟨htK, by omega, ?_⟩
            rw [← hmodl]; exact hmodt
      rw [hset]
      have hnot : x + l ∉ I.filter (fun t => x + l < t ∧ t % l = (x + l) % l) := by simp
      rw [Finset.sum_insert hnot]
    have hAlt : ∀ a b : ℕ, a ∈ I → b ∈ I → a < b → a % l = b % l → A b + w b ≤ A a := by
      intro a b ha hb hab hmodab
      set Tc := I.filter (fun t => t % l = a % l) with hTc
      have hbTc : b ∈ Tc := Finset.mem_filter.2 ⟨hb, hmodab.symm⟩
      have hAa : A a = AT Tc w a := by
        rw [hTc]
        show ∑ k ∈ I.filter (fun k => a < k ∧ k % l = a % l), w k
            = ∑ k ∈ (I.filter (fun k => k % l = a % l)).filter (fun k => a < k), w k
        congr 1; ext k; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1,h3⟩,h2⟩
        · rintro ⟨⟨h1,h3⟩,h2⟩; exact ⟨h1,h2,h3⟩
      have hAb : A b = AT Tc w b := by
        rw [hTc]
        show ∑ k ∈ I.filter (fun k => b < k ∧ k % l = b % l), w k
            = ∑ k ∈ (I.filter (fun k => k % l = a % l)).filter (fun k => b < k), w k
        congr 1; ext k; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1, h3.trans hmodab.symm⟩, h2⟩
        · rintro ⟨⟨h1,h3⟩,h2⟩; exact ⟨h1,h2,h3.trans hmodab⟩
      rw [hAa, hAb]
      unfold AT
      have hsub : insert b (Tc.filter (fun t => b < t)) ⊆ Tc.filter (fun t => a < t) := by
        intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with htb | ht2
        · rw [htb]; exact Finset.mem_filter.2 ⟨hbTc, hab⟩
        · rcases Finset.mem_filter.1 ht2 with ⟨htc, hbt⟩
          exact Finset.mem_filter.2 ⟨htc, lt_trans hab hbt⟩
      have hnb : b ∉ Tc.filter (fun t => b < t) := by simp
      have hnn : ∀ t ∈ Tc.filter (fun t => a < t), t ∉ insert b (Tc.filter (fun t => b < t)) → 0 ≤ w t := by
        intro t ht _
        have htI : t ∈ I := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
        exact le_of_lt (hwpos t ((hIiff t).1 htI))
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      rw [Finset.sum_insert hnb] at hle
      linarith
    have hji : j < i := by
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hii : p i i = 0 := by
          have hc : L ≤ i ∧ i % l = i % l := ⟨hLi, rfl⟩
          dsimp only [p]
          rw [if_pos hc]
          have h1 : min (A i + w i + T) (A i + w i) = A i + w i := min_eq_right (by linarith [hT0])
          have h2 : max (A i + T) (A i) = A i + T := max_eq_left (by linarith [hT0])
          rw [h1, h2]
          have h3 : A i + w i - (A i + T) = w i - T := by ring
          rw [h3]
          have hle : w i - T ≤ 0 := by linarith [hTle i hiK]
          rw [max_eq_left hle]
        rw [heq] at hp
        rw [hii] at hp
        exact lt_irrefl 0 hp
      · exfalso
        have hle' := hAlt i j hi hj hgt hmod.symm
        have hc : L ≤ i ∧ j % l = i % l := ⟨hLi, hmod⟩
        have hpos := hp
        dsimp only [p] at hpos
        rw [if_pos hc] at hpos
        have h1 : min (A i + w i + T) (A j + w j) ≤ A j + w j := min_le_right _ _
        have h2 : A i + T ≤ max (A i + T) (A j) := le_max_left _ _
        have : min (A i + w i + T) (A j + w j) - max (A i + T) (A j) ≤ 0 := by linarith
        rw [max_eq_left this] at hpos
        exact lt_irrefl 0 hpos
    have hdvd : l ∣ i - j := Nat.ModEq.dvd' (show j ≡ i [MOD l] from hmod)
    set k : ℕ := (i - j) / l with hkdef
    have hkl : k * l = i - j := by
      rw [hkdef]
      exact Nat.div_mul_cancel hdvd
    have hstep : j + k * l = i := by omega
    have htel : ∀ m : ℕ, m * l ≤ i → A (i - m * l) = A i + ∑ r ∈ Finset.range m, w (i - r * l) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hmul : (m + 1) * l = m * l + l := by ring
        have hm' : m * l ≤ i := by omega
        have hih := ihm hm'
        have hll : l ≤ i - m * l := by omega
        have hsub : i - (m + 1) * l = (i - m * l) - l := by
          rw [hmul, ← Nat.sub_sub]
        have hx : ((i - m * l) - l) + l = i - m * l := Nat.sub_add_cancel hll
        have hxlt : ((i - m * l) - l) + l < K := by rw [hx]; omega
        have hAst := hAstep ((i - m * l) - l) hxlt
        rw [hx] at hAst
        rw [hsub, hAst, hih, Finset.sum_range_succ]
        ring
    have hk_le_i : k * l ≤ i := by omega
    have htel_k := htel k hk_le_i
    have hsum_eq : ∑ r ∈ Finset.range k, w (i - r * l) = A j - A i := by
      have hijk : i - k * l = j := by omega
      rw [hijk] at htel_k
      linarith
    have hpos := hp
    dsimp only [p] at hpos
    rw [if_pos (show L ≤ i ∧ j % l = i % l from ⟨hLi, hmod⟩)] at hpos
    have hX : 0 < min (A i + w i + T) (A j + w j) - max (A i + T) (A j) := by
      by_contra hle
      push_neg at hle
      rw [max_eq_left hle] at hpos
      exact lt_irrefl 0 hpos
    have hAj_lt : A j < A i + w i + T := by
      have h1 : A j ≤ max (A i + T) (A j) := le_max_right _ _
      have h2 : min (A i + w i + T) (A j + w j) ≤ A i + w i + T := min_le_left _ _
      linarith
    have hAi_lt : A i + T < A j + w j := by
      have h1 : A i + T ≤ max (A i + T) (A j) := le_max_left _ _
      have h2 : min (A i + w i + T) (A j + w j) ≤ A j + w j := min_le_right _ _
      linarith
    have hS_low : N + 4 * l ≤ A j - A i := by
      have hwj := hwhi j hjK
      rw [hTdef] at hAi_lt
      linarith
    have hS_high : A j - A i ≤ N + 8 * l := by
      have hwi := hwhi i hiK
      rw [hTdef] at hAj_lt
      linarith
    have hk_l_le : k * l ≤ L := by
      have hS_ge : (k : ℝ) * ((10849:ℝ)/10000 * (l:ℝ)) ≤ A j - A i := by
        rw [← hsum_eq]
        have hstep2 : ∑ r ∈ Finset.range k, ((10849:ℝ)/10000 * (l:ℝ))
            ≤ ∑ r ∈ Finset.range k, w (i - r * l) := by
          apply Finset.sum_le_sum
          intro r hr
          apply hwlo
          have hrk : r < k := Finset.mem_range.1 hr
          have hle_i : i - r * l ≤ i := Nat.sub_le _ _
          omega
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep2
        exact hstep2
      have hS_lt : A j - A i < N + (72:ℝ)/10 * (l:ℝ) := by
        have hwi := hwhi i hiK
        rw [hTdef] at hAj_lt
        linarith
      have hNl : (10000000:ℝ) * (l:ℝ) ≤ N := hN
      have hkey : N + (72:ℝ)/10 * (l:ℝ) < (922:ℝ)/1000 * N * ((10849:ℝ)/10000) := by
        have hcoef : (922:ℝ)/1000 * ((10849:ℝ)/10000) = 1 + (2778:ℝ)/10000000 := by norm_num
        nlinarith [hNl, hl1, hcoef]
      have h1 : ((k:ℝ)*(l:ℝ)) * ((10849:ℝ)/10000) < N + (72:ℝ)/10 * (l:ℝ) := by
        linarith
      have h2 : (k:ℝ)*(l:ℝ) < (922:ℝ)/1000 * N := by nlinarith [h1, hkey]
      have h3 : ((k * l : ℕ) : ℝ) < (L : ℝ) + 1 := by
        have h4 : ((k * l : ℕ) : ℝ) = (k:ℝ)*(l:ℝ) := by push_cast; ring
        rw [h4]; linarith [hLgt]
      have h3' : k * l < L + 1 := by exact_mod_cast h3
      omega
    refine ⟨k, hstep, hk_l_le, ?_⟩
    rw [hsum_eq]
    exact ⟨hS_low, hS_high⟩
  · -- edge sums
    intro e he
    set S : Finset ℕ := I.filter (fun i => e < i) with hSdef
    set R : Finset ℕ := I.filter (fun j => j ≤ e) with hRdef
    have hstep1 : ∑ i ∈ I, ∑ j ∈ I, (if j ≤ e ∧ e < i then p i j else 0)
        = ∑ i ∈ S, ∑ j ∈ R, p i j := by
      calc ∑ i ∈ I, ∑ j ∈ I, (if j ≤ e ∧ e < i then p i j else 0)
          = ∑ i ∈ I, ∑ j ∈ I, (if e < i then (if j ≤ e then p i j else 0) else 0) := by
              apply Finset.sum_congr rfl; intro i hi
              apply Finset.sum_congr rfl; intro j hj
              by_cases h1 : j ≤ e <;> by_cases h2 : e < i <;> simp [h1, h2]
        _ = ∑ i ∈ I, (if e < i then ∑ j ∈ I, (if j ≤ e then p i j else 0) else 0) := by
              apply Finset.sum_congr rfl; intro i hi
              by_cases h2 : e < i <;> simp [h2]
        _ = ∑ i ∈ S, ∑ j ∈ R, p i j := by
              rw [hSdef, hRdef]
              rw [← Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro i hi
              rw [← Finset.sum_filter]
    have hstep2 : ∑ i ∈ S, ∑ j ∈ R, p i j
        = ∑ c ∈ Finset.range l, ∑ i ∈ S.filter (fun i => i % l = c),
              ∑ j ∈ R.filter (fun j => j % l = c), p i j := by
      rw [← sum_residue S hl (fun i => ∑ j ∈ R, p i j)]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro i hi
      have hic : i % l = c := (Finset.mem_filter.1 hi).2
      have hcongr : ∀ j ∈ R, p i j = if j % l = c then p i j else 0 := by
        intro j hj
        by_cases h : j % l = c
        · simp [h]
        · have hne : ¬ (j % l = i % l) := by rw [hic]; exact h
          have hcond : ¬ (L ≤ i ∧ j % l = i % l) := fun hh => hne hh.2
          dsimp only [p]
          rw [if_neg hcond]
          simp [h]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
    have hbound : ∀ c ∈ Finset.range l,
        ∑ i ∈ S.filter (fun i => i % l = c), ∑ j ∈ R.filter (fun j => j % l = c), p i j ≤ T := by
      intro c hc
      set Tc : Finset ℕ := I.filter (fun x => x % l = c) with hTcdef
      have hSc : S.filter (fun i => i % l = c) = Tc.filter (fun i => e < i) := by
        rw [hSdef, hTcdef]
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hxI, hxe⟩, hxc⟩; exact ⟨⟨hxI, hxc⟩, hxe⟩
        · rintro ⟨⟨hxI, hxc⟩, hxe⟩; exact ⟨⟨hxI, hxe⟩, hxc⟩
      have hRc : R.filter (fun j => j % l = c) = Tc.filter (fun j => j ≤ e) := by
        rw [hRdef, hTcdef]
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hxI, hxe⟩, hxc⟩; exact ⟨⟨hxI, hxc⟩, hxe⟩
        · rintro ⟨⟨hxI, hxc⟩, hxe⟩; exact ⟨⟨hxI, hxe⟩, hxc⟩
      rw [hSc, hRc]
      have hA_all : ∀ x ∈ Tc, A x = AT Tc w x := by
        intro x hx
        have hxc : x % l = c := (Finset.mem_filter.1 hx).2
        rw [hTcdef]
        show ∑ k ∈ I.filter (fun k => x < k ∧ k % l = x % l), w k
            = ∑ k ∈ (I.filter (fun k => k % l = c)).filter (fun k => x < k), w k
        congr 1; ext k; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1, h3.trans hxc⟩, h2⟩
        · rintro ⟨⟨h1,h3⟩,h2⟩; exact ⟨h1, h2, h3.trans hxc.symm⟩
      have hvTc : ∀ x ∈ Tc, 0 < w x := by
        intro x hx
        exact hwpos x ((hIiff x).1 (Finset.mem_filter.1 hx).1)
      have hle_form : ∑ i ∈ Tc.filter (fun i => e < i), ∑ j ∈ Tc.filter (fun j => j ≤ e), p i j
          ≤ ∑ i ∈ Tc.filter (fun i => e < i), ∑ j ∈ Tc.filter (fun j => j ≤ e),
              max 0 (min (AT Tc w i + w i + T) (AT Tc w j + w j) - max (AT Tc w i + T) (AT Tc w j)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hiTc : i ∈ Tc := (Finset.mem_filter.1 hi).1
        have hjTc : j ∈ Tc := (Finset.mem_filter.1 hj).1
        have him : i % l = c := (Finset.mem_filter.1 hiTc).2
        have hjm : j % l = c := (Finset.mem_filter.1 hjTc).2
        by_cases hLi : L ≤ i
        · have hc2 : L ≤ i ∧ j % l = i % l := ⟨hLi, by rw [hjm, him]⟩
          dsimp only [p]
          rw [if_pos hc2, hA_all i hiTc, hA_all j hjTc]
        · have hc2 : ¬ (L ≤ i ∧ j % l = i % l) := fun hh => hLi hh.1
          dsimp only [p]
          rw [if_neg hc2]
          exact le_max_left _ _
      refine le_trans hle_form ?_
      exact class_cross Tc w hvTc e T hT0
    rw [hstep1, hstep2]
    calc ∑ c ∈ Finset.range l, ∑ i ∈ S.filter (fun i => i % l = c),
            ∑ j ∈ R.filter (fun j => j % l = c), p i j
        ≤ ∑ c ∈ Finset.range l, T := Finset.sum_le_sum hbound
      _ = T * l := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
