import Conjectures.TriangleLogSaving.Gw09.Many

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ExtraS

private def reachN (n s : ℕ) (F : Finset ℤ) := (elite n s).filter fun (x : ℕ) =>
  ∃ t ∈ F, ∃ y ∈ U n, (y:ℤ) = (x:ℤ)+t
private theorem stepGain (n s : ℕ) (F : Finset ℤ) (hu : 4 ≤ (U n).card)
    (hf : 2 * (reachN n s F).card < (elite n s).card) :
    ∃ t : ℤ, t ≠ 0 ∧ t ≠ s ∧
      (elite n s).card * (U n).card ≤
        4 * ((reachN n s (insert t F)).card - (reachN n s F).card) * (2*n+1) := by
  let X := elite n s \ reachN n s F
  let P := X.sigma fun x => ((U n).erase x).erase (x+s)
  let f : (Σ _ : ℕ, ℕ) → ℤ := fun a => (a.2 : ℤ) - a.1
  have hX : (elite n s).card ≤ 2 * X.card := by
    have := card_sdiff_add_card_eq_card (show reachN n s F ⊆ elite n s from filter_subset _ _)
    unfold X
    omega
  have hP : X.card * ((U n).card - 2) ≤ P.card := by
    unfold P
    rw [card_sigma, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    rw [card_erase_eq_ite, card_erase_eq_ite]
    split_ifs <;> omega
  have hsize : (elite n s).card * (U n).card ≤ 4 * P.card := by
    calc
      _ ≤ 2 * X.card * (2 * ((U n).card - 2)) := Nat.mul_le_mul hX (by omega)
      _ = 4 * (X.card * ((U n).card - 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hP
  have hpos : 0 < P.card := by
    have := Nat.mul_pos (show 0 < (elite n s).card by omega) (show 0 < (U n).card by omega)
    omega
  let T := P.image f
  have ht : T.card ≤ 2*n+1 := by
    have hsub : T ⊆ Icc (-(n:ℤ)) n := by
      intro t h
      obtain ⟨⟨x,y⟩,ha,rfl⟩ := mem_image.mp h
      simp only [P, mem_sigma, X, Finset.mem_sdiff, elite, A, I, U, mem_filter, mem_Icc, mem_erase] at ha
      simp only [f, mem_Icc]
      omega
    refine (card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  obtain ⟨t, htT, hmax⟩ := exists_max_image T
    (fun t => (P.filter fun a => f a = t).card) ((card_pos.mp hpos).image f)
  have hp := card_le_mul_card_image_of_maps_to (s := P) (t := T) (f := f)
    (fun a ha => mem_image_of_mem f ha) _ hmax
  obtain ⟨⟨x,y⟩,ha,he⟩ := mem_image.mp htT
  simp only [P, mem_sigma, mem_erase] at ha
  simp only [f] at he
  refine ⟨t, by omega, by omega, hsize.trans ?_⟩
  have hgain : (P.filter fun a => f a = t).card ≤
      (reachN n s (insert t F) \ reachN n s F).card := by
    apply card_le_card_of_injOn (fun a => a.1)
    · rintro ⟨i,j⟩ h
      simp only [mem_coe, mem_filter, P, mem_sigma, mem_erase, X, Finset.mem_sdiff, f] at h
      exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.1.1.1,t,mem_insert_self _ _,j,h.1.2.2.2,
        by change (j:ℤ) = i + t; omega⟩, h.1.1.2⟩
    · rintro ⟨i,j⟩ hi ⟨a,b⟩ hb eq
      simp only [mem_coe, mem_filter, f] at hi hb
      change i = a at eq
      have : j = b := by omega
      subst i b
      rfl
  rw [card_sdiff_of_subset (show reachN n s F ⊆ reachN n s (insert t F) by
    intro i hi
    obtain ⟨hi,t',ht',hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,t',mem_insert_of_mem ht',hh⟩)] at hgain
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul hgain ht))

private theorem iterateGain (n s : ℕ) (hu : 4 ≤ (U n).card) (k : ℕ) :
    ∃ F : Finset ℤ, F.card ≤ k ∧ 0 ∉ F ∧ (s:ℤ) ∉ F ∧
      ((elite n s).card ≤ 2 * (reachN n s F).card ∨
       k * ((elite n s).card * (U n).card) ≤ 4 * (reachN n s F).card * (2*n+1)) := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨F,hF,h0,hs,h⟩ := ih
    by_cases hh : (elite n s).card ≤ 2 * (reachN n s F).card
    · exact ⟨F, by omega, h0, hs, Or.inl hh⟩
    obtain ⟨t,ht,hts,hgain⟩ := stepGain n s F hu (lt_of_not_ge hh)
    refine ⟨insert t F, (card_insert_le _ _).trans (Nat.succ_le_succ hF),
      by simp [ht.symm,h0], by simp [hts.symm,hs], Or.inr ?_⟩
    have hm : (reachN n s F).card ≤ (reachN n s (insert t F)).card := by
      apply card_le_card
      intro i hi
      obtain ⟨hi,t',ht',hh'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,t',mem_insert_of_mem ht',hh'⟩
    rw [Nat.succ_mul]
    apply (Nat.add_le_add (h.resolve_left hh) hgain).trans
    rw [← add_mul, ← mul_add, Nat.add_sub_of_le hm]

private theorem byBudget (n s k : ℕ) (hu : 4 ≤ (U n).card)
    (hk : 4 * (2*n+1) ≤ k * (U n).card) :
    ∃ F : Finset ℤ, F.card ≤ k ∧ 0 ∉ F ∧ (s:ℤ) ∉ F ∧
      (elite n s).card ≤ 2 * (reachN n s F).card := by
  obtain ⟨F,hf,h0,hs,h⟩ := iterateGain n s hu k
  refine ⟨F,hf,h0,hs,h.elim id fun h' => ?_⟩
  have hr : (elite n s).card ≤ (reachN n s F).card := by
    apply le_of_mul_le_mul_right _ (show 0 < 4 * (2*n+1) by omega)
    calc
      _ ≤ (elite n s).card * (k * (U n).card) := Nat.mul_le_mul_left _ hk
      _ = k * ((elite n s).card * (U n).card) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  omega

private theorem sameCard (n s : ℕ) (F : Finset ℤ) :
    (reachN n s F).card = (reaches n s F).card := by
  unfold reachN reaches
  refine card_bij (fun x _ => (x:ℤ)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by simpa using h,h'⟩
  · intro x _ y _ h
    exact_mod_cast h
  · intro y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    simp at h
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x, mem_filter.mpr ⟨hx,h'⟩, rfl⟩

theorem greedy (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
  ∃ F : Finset ℤ, covers n s F ∧ (F.card:ℝ) ≤ (Real.log n)^((1:ℝ)/2+ε) := by
  obtain ⟨C,hC,hm⟩ := many
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hm, hlog.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop he).comp hlog).eventually (eventually_ge_atTop (12*C+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((4*C)^2)),
    eventually_ge_atTop 1] with n hn hl hp hbig h1
  change (Real.log n)^ε ≥ 12*C+1 at hp
  change (n:ℝ) > (4*C)^2 at hbig
  have hd : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hC' : 0 < C := by linarith
  have hs : 1 ≤ Real.sqrt (Real.log n) := by
    simpa using Real.sqrt_le_sqrt hl
  have hu : 4 ≤ (U n).card := by
    by_contra! h
    have hh : ((U n).card:ℝ) ≤ 4 := by exact_mod_cast h.le
    have hlt : 4*C < Real.sqrt n := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity), Real.sqrt_nonneg (n:ℝ)]
    have hsq : Real.sqrt (Real.log n) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)])
    have hbad := calc
      (n:ℝ) ≤ C * Real.sqrt (Real.log n) * (U n).card := hn
      _ ≤ C * Real.sqrt n * 4 := by gcongr
      _ = 4*C * Real.sqrt n := by ring
      _ < Real.sqrt n * Real.sqrt n := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = n := Real.mul_self_sqrt (by positivity)
    exact (lt_irrefl _ hbad)
  let k := ⌈12*C*Real.sqrt (Real.log n)⌉₊
  have hk : 4 * (2*n+1) ≤ k * (U n).card := by
    have hk' : 12*C*Real.sqrt (Real.log n) ≤ (k:ℝ) := Nat.le_ceil _
    have hh := calc
      (4:ℝ) * (2*n+1) ≤ 12*C*Real.sqrt (Real.log n) * (U n).card := by linarith
      _ ≤ k * ((U n).card:ℝ) := by gcongr
    exact_mod_cast hh
  intro s
  obtain ⟨F,hf,h0,hss,h⟩ := byBudget n s k hu hk
  refine ⟨F,⟨h0,hss,by rwa [← sameCard]⟩,?_⟩
  calc
    (F.card:ℝ) ≤ k := by exact_mod_cast hf
    _ ≤ 12*C*Real.sqrt (Real.log n) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ Real.sqrt (Real.log n) * (Real.log n)^ε := by
      nlinarith [mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg (Real.log n))]
    _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_add (by linarith : 0 < Real.log n)]

end ExtraS
