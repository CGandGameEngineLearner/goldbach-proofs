import Conjectures.TriangleLogSaving.Gb04.Maxim
import Conjectures.TriangleLogSaving.Gb04.Rules

-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReedK

open scoped Topology

-- Adapted from our GQ03 optimization, GQ10 BProfit and Values, GQ05 and GL06.
theorem optimize (E B J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 5 → ℕ → ℝ)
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
   (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (up i) x = 1 ∧ g (up j) x = 1)
   (m : ℝ) (hm : 1000 ≤ m)
   (hw : ∀ i : Fin 5, (∑ x ∈ E ∩ B, g i x) = ![m+24,m+24,m+24,3*m+24,3*m+24] i) :
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let w := fun x => (g 3 x + g 4 x)/2
opt E ((6*m+48)/2) (3*(m+24)/2) (m+24) ∧
  valid w ∧ val w = (6*m+48)/2 ∧
  (∀ u, valid u → val u = (6*m+48)/2 → ∀ x ∈ E, u x = w x) ∧
  fam.card = 3 ∧ ∀ X ∈ fam, X.Nonempty ∧ X ⊆ E ∧ ∃ i : Fin 3, ∀ x ∈ E,
     (if x ∈ X then (1:ℝ) else 0) = g (up i) x := by
  intro opt valid val legal₀ fam w
  let W := fun i : Fin 3 => E.filter (fun x => g (up i) x = 1)
  obtain ⟨hW,hfam,hpair,ht,hvalid⟩ := rules E J M g law hn hg hs hu ha h3 h4 hp
  have hwmax : val w = (6*m+48)/2 := by
    unfold val w
    rw [← sum_div, sum_add_distrib, hw, hw]
    norm_num
    ring
  have hmax := maxim E J M g law hn h3 h4 B m hm hw
  change Function.Injective W at hW
  change ∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i at hfam
  change ∀ i j, i ≠ j → ¬Disjoint (W i) (W j) at hpair
  change ∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2) at ht
  have score (i : Fin 3) : ((W i ∩ B).card:ℝ) = m+24 := by
    have e : (∑ x ∈ E ∩ B, g (up i) x) =
        (((E.filter (fun x => g (up i) x = 1)) ∩ B).card:ℝ) := by
      calc
        _ = ∑ x ∈ E ∩ B, if g (up i) x = 1 then (1:ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rcases hg i x (mem_inter.mp hx).1 with h|h <;> simp [h]
        _ = _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
          congr 2
          ext x
          simp [and_assoc,and_comm,and_left_comm]
    unfold W
    rw [← e, hw]
    fin_cases i <;> norm_num [up]

  let legal := fun X : Finset ℕ => X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0
  let family := E.powerset.filter fun X => X.Nonempty ∧ legal X
  have hwit (i) := (hfam (W i)).mpr ⟨i,rfl⟩
  have he : family = univ.image W := by
    ext X
    simp only [family,mem_filter,mem_powerset,legal,mem_image,mem_univ,true_and]
    specialize hfam X
    constructor
    · intro h
      obtain ⟨i,hi⟩ := hfam.mp h.2
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,hi⟩
      have h := hfam.mpr ⟨i,hi.symm⟩
      exact ⟨h.2.1,h⟩
  have hsum (g : Finset ℕ → ℝ) :
      (∑ X ∈ family, g X) = g (W 0)+(g (W 1)+(g (W 2)+0)) := by
    rw [he,sum_image hW.injOn]
    simp [Fin.sum_univ_succ]

  refine ⟨?_,hvalid,hwmax,fun u hv => (hmax u hv).2,?_,?_⟩
  · refine ⟨⟨w,hvalid,hwmax⟩,fun u hv => (hmax u hv).1,⟨fun _ => 1/2,⟨fun _ _ => by norm_num,?_⟩,?_⟩,
      ?_,⟨W 1,(hwit 1).2,score 1⟩,?_⟩
    · intro x _
      rw [hsum]
      specialize ht x
      split_ifs <;> norm_num
      grind
    · change (∑ X ∈ family, 1/2 * ((X ∩ B).card:ℝ)) = 3*(m+24)/2
      rw [hsum, score, score, score]
      norm_num
      ring
    · intro z hz
      have hp (i j) (hij : i ≠ j) : z (W i) + z (W j) ≤ 1 := by
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hpair i j hij)
        have e : {W i,W j} ⊆ family := by
          rw [he]
          exact insert_subset (mem_image_of_mem W (mem_univ _))
            (singleton_subset_iff.mpr (mem_image_of_mem W (mem_univ _)))
        have h := (sum_le_sum_of_subset_of_nonneg (f := fun X => if x ∈ X then z X else 0)
          e (by intro X hX _; split; exact hz.1 X hX; exact le_rfl)).trans (hz.2 x ((hwit i).2.1 hx))
        simpa [hW.ne hij,hx,hy] using h
      change (∑ X ∈ family, z X * ((X ∩ B).card:ℝ)) ≤ 3*(m+24)/2
      rw [hsum, score, score, score]
      have h : z (W 0) + z (W 1) + z (W 2) ≤ 3/2 := by
        linarith only [hp 0 1 (by decide),hp 0 2 (by decide),hp 1 2 (by decide)]
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ m+24 by linarith)]
    · intro X hX
      rcases eq_empty_or_nonempty X with h|h
      · simp only [h,empty_inter,card_empty,Nat.cast_zero]
        linarith
      obtain ⟨j,rfl⟩ := (hfam X).mp ⟨h,hX⟩
      exact (score j).le
  · change family.card = 3
    rw [he,card_image_of_injective _ hW]
    simp
  · intro X hx
    change X ∈ family at hx
    rw [he] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨(hwit i).1,(hwit i).2.1,i,?_⟩
    intro x hx
    rcases hg i x hx with h|h <;> simp [W,hx,h]

end ReedK
