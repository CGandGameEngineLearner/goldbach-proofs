import Conjectures.TriangleLogSaving.Gb04.Contacts

-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Rules with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace ReedK


private theorem oneColumn (E X : Finset ℕ) (g : Fin 5 → ℕ → ℝ)
    (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
    (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
    (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (up i) x = 1 ∧ g (up j) x = 1)
    (h3 : ∃ x ∈ E, g 3 x = 2) (h4 : ∃ x ∈ E, g 4 x = 2)
    (hx : X.Nonempty) (he : X ⊆ E)
    (b : Fin 5 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ x ∈ E, (if x ∈ X then (1:ℝ) else 0) = ∑ i, b i * g i x) :
    ∃ i : Fin 3, X = E.filter (fun x => g (up i) x = 1) := by
  have bit (j : Fin 5) : b j = 0 ∨ b j = 1 := by
    obtain ⟨x,hx,hg⟩ := ha j
    have h := hw x hx
    simp [hg] at h
    split at h <;> simp [← h]
  have bound (x : ℕ) (h : x ∈ E) : ∑ i, b i * g i x ≤ 1 := by
    rw [← hw x h]
    split <;> norm_num
  have dbl (j : Fin 5) (hj : ∃ x ∈ E, g j x = 2) : b j = 0 := by
    obtain ⟨x,h,hx'⟩ := hj
    have hle := (single_le_sum (s:=univ) (f:=fun i => b i * g i x)
      (fun i _ => mul_nonneg (hb i) (hn i x h)) (mem_univ j)).trans (bound x h)
    rw [hx'] at hle
    exact (bit j).resolve_right (by linarith)
  have classify (j : Fin 5) : b j = 0 ∨ ∃ k : Fin 3, j = up k := by
    by_cases h : j.val < 3
    · exact .inr ⟨⟨j.val,h⟩,rfl⟩
    have e : j = 3 ∨ j = 4 := by omega
    rcases e with rfl|rfl
    · exact .inl (dbl 3 h3)
    · exact .inl (dbl 4 h4)
  have hits : ∃ i : Fin 3, b (up i) = 1 := by
    by_contra! H
    have hzero (i : Fin 5) : b i = 0 := by
      rcases classify i with hz|⟨k,rfl⟩
      · exact hz
      exact (bit (up k)).resolve_right (H k)
    obtain ⟨x,hx'⟩ := hx
    simpa [hx',hzero] using hw x (he hx')
  obtain ⟨i,hi⟩ := hits
  have uniq (j : Fin 5) (hj : j ≠ (up i)) : b j = 0 := by
    rcases classify j with hz|⟨k,rfl⟩
    · exact hz
    have hk := hj
    refine (bit (up k)).resolve_right ?_
    intro h1
    obtain ⟨x,hx',hk',hi'⟩ := hp k i (fun e => hk (congrArg up e))
    have hle := (sum_le_sum_of_subset_of_nonneg (f:=fun j => b j * g j x)
      (subset_univ ({(up k),(up i)} : Finset (Fin 5)))
      (fun j _ _ => mul_nonneg (hb j) (hn j x hx'))).trans (bound x hx')
    rw [sum_pair hk, h1, hk', hi, hi'] at hle
    norm_num at hle
  refine ⟨i,?_⟩
  ext x
  rw [mem_filter]
  by_cases h : x ∈ E
  · have hh := hw x h
    rw [sum_eq_single_of_mem (up i) (mem_univ _) (fun j _ hj => by rw [uniq j hj,zero_mul]),
      hi,one_mul] at hh
    simp [h, ← hh]
  · simp [h,show x ∉ X from mt (@he x) h]

theorem rules (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 5 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 5 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
   (hg : ∀ i : Fin 3, ∀ x ∈ E, g (up i) x = 0 ∨ g (up i) x = 1)
   (hs : ∀ x ∈ E, (∑ i : Fin 3, g (up i) x) ≤ 2)
   (hu : ∀ x ∈ E, g 3 x + g 4 x ≤ 2)
   (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
   (h3 : ∃ x ∈ E, g 1 x = 1 ∧ g 2 x = 1 ∧ g 3 x = 2)
   (h4 : ∃ x ∈ E, g 0 x = 1 ∧ g 2 x = 1 ∧ g 4 x = 2)
   (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (up i) x = 1 ∧ g (up j) x = 1) :
   let W := fun i : Fin 3 => E.filter (fun x => g (up i) x = 1)
   let w := fun x => (g 3 x + g 4 x)/2
   Function.Injective W ∧
   (∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i) ∧
   (∀ i j, i ≠ j → ¬Disjoint (W i) (W j)) ∧
   (∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2)) ∧
   ((∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)) := by
  intro W w
  have pos (x : ℕ) (hx : x ∈ E) : 0 ≤ w x :=
    div_nonneg (add_nonneg (hn 3 x hx) (hn 4 x hx)) (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j he
    obtain ⟨x,hx,h⟩ := ha (up i)
    have hw : x ∈ W i := mem_filter.mpr ⟨hx,by simp [h]⟩
    rw [he] at hw
    have hh := (mem_filter.mp hw).2
    by_contra hij
    have hne : up j ≠ up i := fun e => hij (Fin.ext (congrArg (Fin.val (n := 5)) e.symm))
    simp [h,hne] at hh
  · intro X
    constructor
    · rintro ⟨hx,he,hM⟩
      obtain ⟨b,hb,hw⟩ := (law (fun x => if x ∈ X then 1 else 0)
        (by intro x _; split <;> norm_num)).mp (by
          intro d hd
          simp only [mul_ite,mul_one,mul_zero,← sum_filter]
          rw [show E.filter (fun x => x ∈ X) = X by ext; simp; exact fun h => he h]
          exact hM d hd)
      obtain ⟨z,hz,_,_,hz3⟩ := h3
      obtain ⟨y,hy,_,_,hy4⟩ := h4
      exact oneColumn E X g hn ha hp ⟨z,hz,hz3⟩ ⟨y,hy,hy4⟩ hx he b hb hw
    · rintro ⟨i,rfl⟩
      obtain ⟨x,hx,h⟩ := ha (up i)
      refine ⟨⟨x,mem_filter.mpr ⟨hx,by simp [h]⟩⟩,filter_subset _ _,?_⟩
      have hl := (law (g (up i)) (hn _)).mpr
        ⟨fun j => if j = (up i) then 1 else 0,
         by intro j; by_cases hj : j = (up i) <;> simp [hj], by intro x _; simp⟩
      intro d hd
      unfold W
      rw [sum_filter]
      refine Eq.trans (sum_congr rfl ?_) (hl d hd)
      intro y hy
      rcases hg i y hy with h'|h' <;> simp [h']
  · intro i j hij h
    obtain ⟨x,hx,hi,hj⟩ := hp i j hij
    exact disjoint_left.mp h (mem_filter.mpr ⟨hx,hi⟩) (mem_filter.mpr ⟨hx,hj⟩)
  · rintro x ⟨h0,h1,h2⟩
    have h := hs x (mem_filter.mp h0).1
    have ha0 : g (up 0) x = 1 := (mem_filter.mp h0).2
    have ha1 : g (up 1) x = 1 := (mem_filter.mp h1).2
    have ha2 : g (up 2) x = 1 := (mem_filter.mp h2).2
    rw [Fin.sum_univ_three,ha0,ha1,ha2] at h
    norm_num at h
  · intro x hx
    refine ⟨pos x hx,?_⟩
    unfold w
    linarith only [hu x hx]
  · apply (law w pos).mpr
    refine ⟨![0,0,0,1/2,1/2],?_,?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x _
      simp [w, Fin.sum_univ_succ]
      ring

end ReedK
