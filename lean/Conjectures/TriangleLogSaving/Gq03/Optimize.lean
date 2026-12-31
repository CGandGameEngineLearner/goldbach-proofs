import Conjectures.TriangleLogSaving.Gq03.BRules

-- Adapted from our GQ10 BProfit and Values.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Profit with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP

-- Adapted from our GL06 with the new score range.
private lemma triangleBound (x y z : ℝ)
    (hxy : x+y ≤ 1) (hxz : x+z ≤ 1) (hyz : y+z ≤ 1) :
    x + 2*y + 2*z ≤ 5/2 := by
  linarith only [hxy,hxz,hyz]

theorem optimize (E B J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 4 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i x, 0 ≤ g i x)
   (hs : ∀ x ∈ E, ∑ i, g i x ≤ 2)
   (hg : ∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1)
   (ha : ∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0)
   (hp : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1)
   (h4 : ∃ x ∈ E, g 3 x = 2)
   (r : ℝ) (hr : 0 < r)
   (hw : ∀ i, (∑ x ∈ E ∩ B, g i x) = if i=0 then r else 2*r) :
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
opt E (7*r/2) (5*r/2) (2*r) := by
  intro opt
  let W := fun i : Fin 3 => E.filter (fun x => g i.castSucc x = 1)
  let w := fun x => ∑ i, (1/2:ℝ) * g i x
  obtain ⟨hW,hfam,hpair,ht,hvalid⟩ := EngineA.rules E J M g law hn hs hg ha hp h4
  change Function.Injective W at hW
  change ∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i at hfam
  change ∀ i j, i ≠ j → ¬Disjoint (W i) (W j) at hpair
  change ∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2) at ht
  have score (i : Fin 3) : ((W i ∩ B).card:ℝ) = if i=0 then r else 2*r := by
    have e : (∑ x ∈ E ∩ B, g i.castSucc x) =
        (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) := by
      calc
        _ = ∑ x ∈ E ∩ B, if g i.castSucc x = 1 then (1:ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rcases hg i x (mem_inter.mp hx).1 with h|h <;> simp [h]
        _ = _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
          congr 2
          ext x
          simp [and_assoc,and_comm,and_left_comm]
    unfold W
    rw [← e, hw]
    fin_cases i <;> norm_num
  have total (b : Fin 4 → ℝ) :
      (∑ x ∈ E ∩ B, ∑ i, b i * g i x) =
        (b 0 + 2*b 1 + 2*b 2 + 2*b 3)*r := by
    rw [sum_comm]
    simp only [← mul_sum, hw, Fin.sum_univ_four]
    norm_num
    ring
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
  refine ⟨⟨w,hvalid,?_⟩,?_,⟨fun _ => 1/2,⟨fun _ _ => by norm_num,?_⟩,?_⟩,
    ?_,⟨W 1,(hwit 1).2,?_⟩,?_⟩
  · exact (total (fun _ => 1/2)).trans (by ring)
  · intro v hv
    obtain ⟨b,hb,hv'⟩ := (law v (fun x hx => (hv.1 x hx).1)).mp hv.2
    have cap (x : ℕ) (hx : x ∈ E) : (∑ i, b i * g i x) ≤ 1 :=
      (hv' x hx).symm.trans_le (hv.1 x hx).2
    have pair (i j : Fin 3) (hij : i ≠ j) : b i.castSucc + b j.castSucc ≤ 1 := by
      obtain ⟨x,hx,hi,hj⟩ := hp i j hij
      have h := (sum_le_sum_of_subset_of_nonneg (f := fun k => b k * g k x)
        (subset_univ ({i.castSucc,j.castSucc} : Finset (Fin 4)))
        (fun k _ _ => mul_nonneg (hb k) (hn k x))).trans (cap x hx)
      simpa [hij,hi,hj] using h
    have tri := triangleBound (b 0) (b 1) (b 2) (pair 0 1 (by decide))
      (pair 0 2 (by decide)) (pair 1 2 (by decide))
    obtain ⟨x,hx,hx4⟩ := h4
    have last := (single_le_sum (f := fun i => b i * g i x)
      (fun i _ => mul_nonneg (hb i) (hn i x)) (mem_univ 3)).trans (cap x hx)
    rw [hx4] at last
    calc
      _ = ∑ x ∈ E ∩ B, ∑ i, b i * g i x :=
        sum_congr rfl fun y hy => hv' y (mem_inter.mp hy).1
      _ = _ := total b
      _ ≤ 7*r/2 := by
        linarith only [mul_le_mul_of_nonneg_right tri hr.le, mul_le_mul_of_nonneg_right last hr.le]
  · intro x _
    rw [hsum]
    specialize ht x
    split_ifs <;> norm_num
    grind
  · change (∑ X ∈ family, 1/2 * ((X ∩ B).card:ℝ)) = 5*r/2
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
    change (∑ X ∈ family, z X * ((X ∩ B).card:ℝ)) ≤ 5*r/2
    rw [hsum, score, score, score]
    have h := triangleBound _ _ _ (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 1 2 (by decide))
    norm_num
    linarith only [mul_le_mul_of_nonneg_right h hr.le]
  · simpa using score 1
  · intro X hX
    rcases eq_empty_or_nonempty X with h|h
    · simp [h,hr.le]
    obtain ⟨j,rfl⟩ := (hfam X).mp ⟨h,hX⟩
    rw [score]
    split <;> linarith

end StarAP
