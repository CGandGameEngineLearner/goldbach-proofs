import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic
noncomputable section
namespace ScaleGap
open BH04 Finset
open scoped Classical

def baseSet (P : ℕ → Bool) : Set ℕ := {p | 2 ≤ p ∧ P p = true}
def basis (P : ℕ → Bool) (n : ℕ) := (Icc 2 n).filter (fun p => p ∈ baseSet P)
def expanded (P : ℕ → Bool) (n : ℕ) :=
  ((univ : Finset (Fin (n+1) → Fin (n+1))).filter
   (fun v => (∀ i, i.val ∉ basis P n → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)).card
def powers (P : ℕ → Bool) (n : ℕ) := ∑ p ∈ basis P n, ∑ j ∈ Icc 1 n,
    if p^j = n then Real.log p else 0

variable {n : ℕ} {P : ℕ → Bool}
def index (i : Fin (n-1)) : Fin (n+1) := ⟨i.val+2,by omega⟩
def filled (f : Fin (n-1) → Fin (n+1)) (i : Fin (n+1)) : Fin (n+1) :=
  if h : 2 ≤ i.val then f ⟨i.val-2,by omega⟩ else 0
lemma index_inj : Function.Injective (@index n) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
lemma filled_at (f : Fin (n-1) → Fin (n+1)) (i : Fin (n-1)) :
    filled f (index i) = f i := by simp [filled,index]
lemma range_hit (i : Fin (n+1)) (h : 2 ≤ i.val) :
    ∃ j : Fin (n-1), index j = i :=
  ⟨⟨i.val-2,by omega⟩,Fin.ext (Nat.sub_add_cancel h)⟩

lemma factors (f : Fin (n-1) → Fin (n+1)) :
    (∏ i, i.val ^ (filled f i).val) = ∏ i, (i.val+2)^(f i).val := by
  let t := (univ : Finset (Fin (n-1))).image index
  rw [←prod_subset (subset_univ t)]
  · rw [show t = univ.image (@index n) from rfl,prod_image index_inj.injOn]
    exact prod_congr rfl fun i _ => by rw [filled_at];rfl
  intro i _ hi
  have h : ¬2 ≤ i.val := fun h => hi (by obtain ⟨j,rfl⟩ := range_hit i h;exact mem_image_of_mem _ (mem_univ j))
  simp [filled,h]
lemma allowed (f : Fin (n-1) → Fin (n+1)) :
    (∀ i, i.val ∉ basis P n → filled f i = 0) ↔
      ∀ i, (f i).val ≠ 0 → P (i.val+2) = true := by
  constructor
  · intro h i hi
    by_contra! hh
    have hu : (index i).val ∉ basis P n := fun h => hh ((mem_filter.mp h).2.2)
    have he := h (index i) hu
    rw [filled_at] at he
    exact hi (by simp [he])
  · intro h i hi
    by_cases hm : 2 ≤ i.val
    · obtain ⟨j,rfl⟩ := range_hit i hm
      rw [filled_at]
      apply Fin.ext
      by_contra! hh
      exact hi (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,by unfold index;simp;omega⟩,hm,h j hh⟩)
    simp [filled,hm]
end ScaleGap
