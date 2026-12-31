import Mathlib

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Rules with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineL


private theorem oneColumn (E X : Finset ℕ) (g : Fin 4 → ℕ → ℝ)
    (hn : ∀ i x, 0 ≤ g i x)
    (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
    (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1)
    (h4 : ∃ x ∈ E, g 3 x = 2)
    (hx : X.Nonempty) (he : X ⊆ E)
    (b : Fin 4 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ x ∈ E, (if x ∈ X then (1:ℝ) else 0) = ∑ i, b i * g i x) :
    ∃ i : Fin 3, X = E.filter (fun x => g i.castSucc x = 1) := by
  have bit (j : Fin 4) : b j = 0 ∨ b j = 1 := by
    obtain ⟨x,hx,hg⟩ := ha j
    have h := hw x hx
    simp [hg] at h
    split at h <;> simp [← h]
  have bound (x : ℕ) (h : x ∈ E) : ∑ i, b i * g i x ≤ 1 := by
    rw [← hw x h]
    split <;> norm_num
  have last : b 3 = 0 := by
    obtain ⟨x,h,hx'⟩ := h4
    have hle := (single_le_sum (s:=univ) (f:=fun i => b i * g i x)
      (fun i _ => mul_nonneg (hb i) (hn i x)) (mem_univ 3)).trans (bound x h)
    rw [hx'] at hle
    exact (bit 3).resolve_right (by linarith)
  have hits : ∃ i : Fin 3, b i.castSucc = 1 := by
    by_contra! H
    have hzero (i : Fin 4) : b i = 0 := by
      refine Fin.lastCases ?_ (fun j => (bit j.castSucc).resolve_right (H j)) i
      exact last
    obtain ⟨x,hx'⟩ := hx
    simpa [hx',hzero] using hw x (he hx')
  obtain ⟨i,hi⟩ := hits
  have uniq (j : Fin 4) (hj : j ≠ i.castSucc) : b j = 0 := by
    revert hj
    refine Fin.lastCases (fun _ => last) ?_ j
    intro k hk
    refine (bit k.castSucc).resolve_right ?_
    intro h1
    obtain ⟨x,hx',hk',hi'⟩ := hp k i (fun e => hk (congrArg Fin.castSucc e))
    have hle := (sum_le_sum_of_subset_of_nonneg (f:=fun j => b j * g j x)
      (subset_univ ({k.castSucc,i.castSucc} : Finset (Fin 4)))
      (fun j _ _ => mul_nonneg (hb j) (hn j x))).trans (bound x hx')
    rw [sum_pair hk, h1, hk', hi, hi'] at hle
    norm_num at hle
  refine ⟨i,?_⟩
  ext x
  rw [mem_filter]
  by_cases h : x ∈ E
  · have hh := hw x h
    rw [sum_eq_single_of_mem i.castSucc (mem_univ _) (fun j _ hj => by rw [uniq j hj,zero_mul]),
      hi,one_mul] at hh
    simp [h, ← hh]
  · simp [h,show x ∉ X from mt (@he x) h]

theorem rules (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 4 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i x, 0 ≤ g i x)
   (hs : ∀ x ∈ E, ∑ i, g i x ≤ 2)
   (hg : ∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1)
   (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
   (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1)
   (h4 : ∃ x ∈ E, g 3 x = 2) :
   let W := fun i : Fin 3 => E.filter (fun x => g i.castSucc x = 1)
   let w := fun x => ∑ i, (1/2:ℝ) * g i x
   Function.Injective W ∧
   (∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i) ∧
   (∀ i j, i ≠ j → ¬Disjoint (W i) (W j)) ∧
   (∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2)) ∧
   ((∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)) := by
  intro W w
  have pos (x : ℕ) : 0 ≤ w x :=
    sum_nonneg fun i _ => mul_nonneg (by norm_num) (hn i x)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j he
    obtain ⟨x,hx,h⟩ := ha i.castSucc
    have hw : x ∈ W i := mem_filter.mpr ⟨hx,by simp [h]⟩
    rw [he] at hw
    have hh := (mem_filter.mp hw).2
    by_contra hij
    simp [h,Ne.symm hij] at hh
  · intro X
    constructor
    · rintro ⟨hx,he,hM⟩
      obtain ⟨b,hb,hw⟩ := (law (fun x => if x ∈ X then 1 else 0)
        (by intro x _; split <;> norm_num)).mp (by
          intro d hd
          simp only [mul_ite,mul_one,mul_zero,← sum_filter]
          rw [show E.filter (fun x => x ∈ X) = X by ext; simp; exact fun h => he h]
          exact hM d hd)
      exact oneColumn E X g hn ha hp h4 hx he b hb hw
    · rintro ⟨i,rfl⟩
      obtain ⟨x,hx,h⟩ := ha i.castSucc
      refine ⟨⟨x,mem_filter.mpr ⟨hx,by simp [h]⟩⟩,filter_subset _ _,?_⟩
      have hl := (law (g i.castSucc) (fun x _ => hn _ x)).mpr
        ⟨fun j => if j = i.castSucc then 1 else 0,
         by intro j; by_cases hj : j = i.castSucc <;> simp [hj], by intro x _; simp⟩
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
    have ha0 : g 0 x = 1 := (mem_filter.mp h0).2
    have ha1 : g 1 x = 1 := (mem_filter.mp h1).2
    have ha2 : g 2 x = 1 := (mem_filter.mp h2).2
    rw [Fin.sum_univ_four,ha0,ha1,ha2] at h
    linarith only [h,hn 3 x]
  · intro x hx
    refine ⟨pos x,?_⟩
    unfold w
    rw [← mul_sum]
    linarith only [hs x hx]
  · exact (law w (fun x _ => pos x)).mpr ⟨fun _ => 1/2,by intro; norm_num,fun _ _ => rfl⟩

end EngineL
