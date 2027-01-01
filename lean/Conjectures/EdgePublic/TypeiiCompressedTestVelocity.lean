import Mathlib

theorem Conjectures.EdgePublic.TypeiiCompressedTestVelocity : (by
  classical
  exact (∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (d : ℝ),
  0 < d → (∀ i j, i ≠ j → d ≤ ‖p i - p j‖) →
  ∃ v : Fin n → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖v i‖ ≤ 2 * (n : ℝ)) ∧
    ∀ i j, ‖v i - v j‖ ≤ ‖p i - p j‖ / d ∧
      ‖p i - p j‖ / 2 ≤ inner ℝ (v i - v j) (p i - p j))) := by
  classical
  intro n p d hd hs
  have scalar (x : Fin n → ℝ) (s : Finset (Fin n)) :
      ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ s.card) ∧
        (∀ i j, x i ≤ x j → 0 ≤ f j - f i ∧ f j - f i ≤ x j - x i) ∧
        (∀ i ∈ s, ∀ j, x i ≤ x j → min 1 (x j - x i) ≤ f j - f i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, by simp, ?_, by simp⟩
      intro i j h
      simp [h]
    | @insert a s ha ih =>
      obtain ⟨f,hf,hl,hb⟩ := ih
      let r := fun i => (x i - f i) - (x a - f a)
      let g := fun i => min 1 (max 0 (r i))
      have hg i : 0 ≤ g i ∧ g i ≤ 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hpair (i j) (h : x i ≤ x j) : g i ≤ g j ∧ g j - g i ≤ r j - r i := by
        have hr : r i ≤ r j := by dsimp only [r]; linarith [(hl i j h).2]
        have A : max 0 (r i) ≤ max 0 (r j) := max_le_max le_rfl hr
        refine ⟨min_le_min le_rfl A, ?_⟩
        have B : max 0 (r j) - max 0 (r i) ≤ r j - r i := by
          rcases le_total (r j) 0 with l|l
          · rw [max_eq_left l, max_eq_left (hr.trans l)]; linarith
          · rw [max_eq_right l]; linarith [le_max_right (0:ℝ) (r i)]
        dsimp only [g]
        rcases le_total 1 (max 0 (r i)) with l|l
        · rw [min_eq_left l, min_eq_left (l.trans A)]; linarith
        · rw [min_eq_right l]; linarith [min_le_right (1:ℝ) (max 0 (r j))]
      refine ⟨fun i => f i + g i, ?_, ?_, ?_⟩
      · intro i
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        exact ⟨add_nonneg (hf i).1 (hg i).1, add_le_add (hf i).2 (hg i).2⟩
      · intro i j h
        obtain ⟨h1,h2⟩ := hpair i j h
        dsimp only [r] at h2
        constructor <;> linarith [(hl i j h).1]
      · intro i hi j h
        rcases Finset.mem_insert.mp hi with hia|hi
        · subst a
          have ga : g i = 0 := by simp [g,r]
          have hj : 0 ≤ r j := by dsimp only [r]; linarith [(hl i j h).2]
          change min 1 (x j-x i) ≤ (f j + g j) - (f i + g i)
          rw [ga, show g j = min 1 (r j) by simp only [g,max_eq_right hj]]
          rcases le_total 1 (r j) with l|l
          · rw [min_eq_left l]; linarith [(hl i j h).1, min_le_left (1:ℝ) (x j-x i)]
          · rw [min_eq_right l]; dsimp only [r]; linarith [min_le_right (1:ℝ) (x j-x i)]
        · linarith [hb i hi j h, (hpair i j h).1]
  let c := fun (k : Fin 2) (i : Fin n) => p i k / d
  choose f hf hl hb using (fun k => scalar (c k) Finset.univ)
  let v : Fin n → EuclideanSpace ℝ (Fin 2) := fun i => WithLp.toLp 2 (fun k => f k i)
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hsq (k : Fin 2) : (f k i)^2 ≤ (n:ℝ)^2 := by
      exact pow_le_pow_left₀ (hf k i).1 (by simpa using (hf k i).2) _
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [v,Real.norm_eq_abs,sq_abs]
    nlinarith [hsq 0,hsq 1, sq_nonneg (n:ℝ)]
  have hOne (i j : Fin n) (hne : i ≠ j) (k : Fin 2) (ho : p j k ≤ p i k) :
      (f k i - f k j)^2 ≤ (p i k - p j k)^2 / d^2 ∧
      (p i k - p j k)^2 ≤ ((f k i - f k j)*(p i k - p j k))*‖p i - p j‖ := by
    have hcc : c k j ≤ c k i := div_le_div_of_nonneg_right ho hd.le
    have hcd : c k i - c k j = (p i k-p j k)/d := (sub_div _ _ _).symm
    obtain ⟨hpos,hup⟩ := hl k j i hcc
    have hlo := hb k j (Finset.mem_univ j) i hcc
    rw [hcd] at hup hlo
    constructor
    · rw [←div_pow]
      exact pow_le_pow_left₀ hpos hup _
    · have hh : p i k-p j k ≤ ‖p i-p j‖ := by
        have hj := PiLp.norm_apply_le (p i-p j) k
        rw [PiLp.sub_apply, Real.norm_eq_abs] at hj
        exact (le_abs_self _).trans hj
      have h : p i k-p j k ≤ (f k i - f k j)*‖p i-p j‖ := by
        rcases le_total 1 ((p i k-p j k)/d) with h|h
        · rw [min_eq_left h] at hlo
          exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) hlo)
        · rw [min_eq_right h] at hlo
          exact ((div_le_iff₀ hd).mp hlo).trans (mul_le_mul_of_nonneg_left (hs i j hne) hpos)
      linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ho)]
  intro i j
  by_cases hij : i = j
  · subst j; simp
  have hm (k : Fin 2) :
      (f k i - f k j)^2 ≤ (p i k - p j k)^2 / d^2 ∧
      (p i k - p j k)^2 ≤ ((f k i - f k j)*(p i k - p j k))*‖p i - p j‖ := by
    rcases le_total (p j k) (p i k) with h|h
    · exact hOne i j hij k h
    · obtain ⟨a,b⟩ := hOne j i (Ne.symm hij) k h
      rw [←neg_sub,neg_sq,←neg_sub (p i k) (p j k),neg_sq] at a
      rw [norm_sub_rev, ←neg_sub (p i k) (p j k), ←neg_sub (f k i) (f k j), neg_sq,neg_mul_neg] at b
      exact ⟨a,b⟩
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    simpa only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs,v,PiLp.toLp_apply] using (hm k).1
  · have hpos := hd.trans_le (hs i j hij)
    have hx : ‖p i-p j‖^2 ≤ inner ℝ (v i-v j) (p i-p j) * ‖p i-p j‖ := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      simpa only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs,v,PiLp.toLp_apply,Real.inner_apply] using (hm k).2
    rw [sq] at hx
    exact (half_le_self hpos.le).trans ((mul_le_mul_iff_left₀ hpos).mp hx)