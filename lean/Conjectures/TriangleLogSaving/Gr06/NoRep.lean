import Mathlib

-- Cast identification adapted from our GR05 NoRep.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV

private theorem cancelZ (Z F : Finset ℤ) (hz : Z.Nonempty) (u : ℤ → ℝ)
    (hu : ∀ t, u t ≠ 0 → t ∈ F) (hs : ∀ y, ∑ x ∈ Z, u (y-x) = 0) (t : ℤ) :
    u t = 0 := by
  by_contra ht
  let A := F.filter fun i => u i ≠ 0
  have ha : A.Nonempty := ⟨t,mem_filter.mpr ⟨hu t ht,ht⟩⟩
  let a := A.max' ha
  let b := Z.max' hz
  have h := hs (a+b)
  rw [sum_eq_single_of_mem b (max'_mem Z hz), add_sub_cancel_right] at h
  · exact (mem_filter.mp (max'_mem A ha)).2 h
  · intro i hi hne
    by_contra hn
    have h₁ : a+b-i ≤ a := le_max' A _ (mem_filter.mpr ⟨hu _ hn,hn⟩)
    have h₂ : i ≤ b := le_max' Z _ hi
    omega

private theorem endpoints (D F : Finset ℤ) (g v : ℤ → ℝ) (S T : ℤ)
    (hlt : S < T) (h : ∀ t, v t = g (t-S) + g (t-T))
    (hg : ∀ i, g i ≠ 0 → i ∈ F) (hn : ∃ i, g i ≠ 0)
    (hd : ∀ t, v t ≠ 0 → t ∈ D)
    (sep : ∀ a ∈ D, ∀ b ∈ D, (T-S) ∣ a-b → a=b) : False := by
  obtain ⟨i,hi⟩ := hn
  let A := F.filter fun j => g j ≠ 0 ∧ T-S ∣ j-i
  have ha : A.Nonempty := ⟨i,mem_filter.mpr ⟨hg i hi,hi,by simp⟩⟩
  let a := A.min' ha
  let b := A.max' ha
  have h₁ : g a ≠ 0 ∧ T-S ∣ a-i := (mem_filter.mp (min'_mem A ha)).2
  have h₂ : g b ≠ 0 ∧ T-S ∣ b-i := (mem_filter.mp (max'_mem A ha)).2
  have h₃ : a ≤ b := min'_le A _ (max'_mem A ha)
  have hl : g (a+S-T) = 0 := by
    by_contra hh
    have hm : a+S-T ∈ A := mem_filter.mpr ⟨hg _ hh,hh,by
      rw [show a+S-T-i = a-i-(T-S) by ring]
      exact dvd_sub h₁.2 (dvd_refl _)⟩
    have : a ≤ a+S-T := min'_le A _ hm
    omega
  have hr : g (b+T-S) = 0 := by
    by_contra hh
    have hm : b+T-S ∈ A := mem_filter.mpr ⟨hg _ hh,hh,by
      rw [show b+T-S-i = b-i+(T-S) by ring]
      exact dvd_add h₂.2 (dvd_refl _)⟩
    have : b+T-S ≤ b := le_max' A _ hm
    omega
  have ha' := hd (a+S) (by rw [h,add_sub_cancel_right,hl,add_zero]; exact h₁.1)
  have hb' := hd (b+T) (by rw [h,add_sub_cancel_right,hr,zero_add]; exact h₂.1)
  have := sep _ ha' _ hb' (by
    rw [show a+S-(b+T) = (a-i)-(b-i)-(T-S) by ring]
    exact dvd_sub (dvd_sub h₁.2 h₂.2) (dvd_refl _))
  omega

theorem noRep (Z D : Finset ℤ) (n : ℕ) (P E : Finset ℕ) (S T : ℤ) (hz : Z.Nonempty)
    (hp : ∀ f : ℤ → ℝ, (∑ p ∈ P, f p) = ∑ x ∈ Z, (f ((n:ℤ)-x-S) + f ((n:ℤ)-x-T)))
    (hne : S ≠ T) (sep : ∀ a ∈ D, ∀ b ∈ D, (T-S) ∣ a-b → a=b)
    (w : ℕ → ℝ) (v : ℤ → ℝ) (hd : ∀ t, v t ≠ 0 → t ∈ D)
    (he : ∀ a : ℤ, (if a ∈ E.image (fun x : ℕ => (x:ℤ)) then w a.toNat else 0) =
        ∑ x ∈ Z, v ((n:ℤ)-a-x))
    (hw : ∃ x ∈ E, 0 < w x) :
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
¬ ∃ C f, rep w C f := by
  intro cv ind Pz Ez ext rep
  rintro ⟨C,f,hr⟩
  have castImg (A : Finset ℕ) : A.image (fun x => (x:ℤ)) = A.image (fun x : ℕ => (x:ℤ)) := by
    ext y
    simp [Finset.bind_def]
  let g := fun t : ℤ => if -t ∈ C then f (-t) else 0
  let F := C.image fun j => -j
  have hg (t : ℤ) (ht : g t ≠ 0) : t ∈ F := by
    exact mem_image.mpr ⟨-t,by by_contra hh; simp [g,hh] at ht,neg_neg _⟩
  have hc (a : ℤ) : ext w a = ∑ p ∈ P, g ((p:ℤ)-a) := by
    rw [hr]
    have hcv (j : ℤ) : ind Pz (a-j) = ∑ p ∈ Pz, if a-j = p then (1:ℝ) else 0 := by
      simp [ind]
    unfold cv
    simp_rw [hcv,mul_sum]
    rw [sum_comm]
    have hz' : Pz = P.image (fun x : ℕ => (x:ℤ)) := castImg P
    rw [hz',sum_image (by exact_mod_cast (Nat.cast_injective (R := ℤ)).injOn)]
    refine sum_congr rfl fun p _ => ?_
    simp [show ∀ j : ℤ, a-j = p ↔ j = a-p by intro j; omega,g,neg_sub]
  have hv (a : ℤ) : ext w a = ∑ x ∈ Z, v ((n:ℤ)-a-x) := by
    unfold ext Ez
    rw [castImg]
    exact he a
  have hn : ∃ i, g i ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx,hpos⟩ := hw
    have hm : (x:ℤ) ∈ Ez := by unfold Ez; rw [castImg]; exact mem_image_of_mem _ hx
    have hh := hc x
    simp [ext,hm,h] at hh
    exact hpos.ne' hh
  let u := fun t => v t - (g (t-S) + g (t-T))
  have hu (t : ℤ) (ht : u t ≠ 0) :
      t ∈ D ∪ F.image (· + S) ∪ F.image (· + T) := by
    by_cases h : v t ≠ 0
    · exact mem_union_left _ (mem_union_left _ (hd _ h))
    by_cases h' : g (t-S) ≠ 0
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hg _ h',sub_add_cancel _ _⟩))
    have h'' : g (t-T) ≠ 0 := by intro hh; simp [u,not_ne_iff.mp h,not_ne_iff.mp h',hh] at ht
    exact mem_union_right _ (mem_image.mpr ⟨_,hg _ h'',sub_add_cancel _ _⟩)
  have hs (y : ℤ) : ∑ x ∈ Z, u (y-x) = 0 := by
    unfold u
    rw [sum_sub_distrib,sub_eq_zero]
    have hh := (hv (n-y)).symm.trans ((hc (n-y)).trans (hp (fun p => g (p-(n-y)))))
    rw [sub_sub_cancel] at hh
    refine hh.trans (sum_congr rfl fun x _ => ?_)
    congr 2 <;> ring
  have eq (t : ℤ) : v t = g (t-S) + g (t-T) := sub_eq_zero.mp (cancelZ Z _ hz u hu hs t)
  rcases lt_or_gt_of_ne hne with h | h
  · exact endpoints D F g v S T h eq hg hn hd sep
  · refine endpoints D F g v T S h (fun t => (eq t).trans (add_comm _ _)) hg hn hd ?_
    intro a ha b hb hab
    apply sep a ha b hb
    rwa [← neg_sub S T, neg_dvd]

end PairV
