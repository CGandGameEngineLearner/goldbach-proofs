import Mathlib

open Finset
namespace SparseShifts

private def UniqueGap (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a < b → c < d → b - a = d - c → a = c ∧ b = d

private def blocked (A : Finset ℕ) :=
  A ∪ ((A ×ˢ A) ×ˢ A).image (fun t => t.1.1 + t.1.2 - t.2) ∪
    (A ×ˢ A).image (fun t => (t.1 + t.2) / 2)

private lemma insert_ok {A : Finset ℕ} {x : ℕ} (hs : UniqueGap A) (h : x ∉ blocked A) :
    x ∉ A ∧ UniqueGap (insert x A) := by
  simp only [blocked, mem_union, mem_image, not_or] at h
  have no3 (u v w) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) : x + w ≠ u + v := by
    intro he
    exact h.1.2 ⟨((u,v),w), mem_product.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hw⟩, by dsimp; omega⟩
  have no2 (u v) (hu : u ∈ A) (hv : v ∈ A) : x + x ≠ u + v := by
    intro he
    exact h.2 ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, by dsimp; omega⟩
  refine ⟨h.1.1, ?_⟩
  intro a ha b hb c hc d hd ab cd e
  simp only [mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;> rcases hc with rfl|hc <;>
    rcases hd with rfl|hd
  all_goals try omega
  all_goals first
    | exact hs _ ha _ hb _ hc _ hd ab cd e
    | exact (no2 _ _ hb hc (by omega)).elim
    | exact (no2 _ _ ha hd (by omega)).elim
    | exact (no3 _ _ _ hb hc hd (by omega)).elim
    | exact (no3 _ _ _ ha hd hc (by omega)).elim
    | exact (no3 _ _ _ ha hd hb (by omega)).elim
    | exact (no3 _ _ _ hb hc ha (by omega)).elim

private lemma available (P A : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hP : 100 * k ^ 4 ≤ P.card)
    (hA : A.card ≤ k) : 97 * (P.card : ℝ) / 100 ≤ ((P \ blocked A).card : ℝ) := by
  have h1 : (blocked A).card ≤ k + k*k*k + k*k := by
    unfold blocked
    refine (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add hA (card_image_le.trans ?_))) (card_image_le.trans ?_))
    · simp only [card_product]; gcongr
    · simp only [card_product]; gcongr
  have h2 : k + k*k*k + k*k ≤ 3*k^4 := by
    have q : 1 ≤ k := by omega
    have f (i : ℕ) (hi : i ≤ 4) : k^i ≤ k^4 := Nat.pow_le_pow_right q hi
    nlinarith [f 1 (by decide), f 2 (by decide), f 3 (by decide)]
  have h3 := card_sdiff_add_card_inter P (blocked A)
  have h4 := card_le_card (inter_subset_right (s₁ := P) (s₂ := blocked A))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact_mod_cast (show 97 * P.card ≤ (P \ blocked A).card * 100 by omega)

end SparseShifts

open SparseShifts

theorem Conjectures.Goldbach.RoughShiftSidonSelection : (by
  classical
  exact ∀ (P : Finset ℕ) (k : ℕ), 2 ≤ k → 100 * k ^ 4 ≤ P.card →
    ∀ f : ℕ → ℕ → ℝ, (∀ a ∈ P, ∀ b ∈ P, 0 ≤ f a b) →
    ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a < b → c < d → b - a = d - c → a = c ∧ b = d) ∧
      10 * (P.card : ℝ) * ((P.card : ℝ) - 1) * (∑ a ∈ A, ∑ b ∈ A.erase a, f a b) ≤
        11 * (k : ℝ) * ((k : ℝ) - 1) * (∑ a ∈ P, ∑ b ∈ P.erase a, f a b)) := by
  classical
  intro P k hk hP f hf
  let g : ℕ → ℕ → ℝ := fun x y => if x = y then 0 else f x y
  let W (A : Finset ℕ) := ∑ x ∈ A, ∑ y ∈ A, g x y
  have diag (x) : g x x = 0 := by simp [g]
  have hg (x) (hx : x ∈ P) (y) (hy : y ∈ P) : 0 ≤ g x y := by
    unfold g
    split
    · exact le_rfl
    · exact hf x hx y hy
  have hw : 0 ≤ W P := sum_nonneg fun x hx => sum_nonneg (hg x hx)
  have cost (A : Finset ℕ) : (∑ x ∈ A, ∑ y ∈ A.erase x, f x y) = W A := by
    apply sum_congr rfl
    intro x hx
    rw [← sum_erase_add A (g x) hx, diag, add_zero]
    exact sum_congr rfl fun y hy => (ite_eq_right (Ne.symm (mem_erase.mp hy).1)).symm
  let inc (A : Finset ℕ) (x : ℕ) := ∑ y ∈ A, (g x y + g y x)
  let D (A : Finset ℕ) := ∑ y ∈ A, inc P y
  have hinc (A : Finset ℕ) : ∑ x ∈ P, inc A x = D A := by
    unfold inc D
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => add_comm _ _
  have hD : D P = 2 * W P := by
    unfold D inc W
    simp only [sum_add_distrib]
    rw [two_mul]
    congr 1
    exact sum_comm
  have step (A : Finset ℕ) (x) (hx : x ∉ A) : W (insert x A) = W A + inc A x := by
    unfold W inc
    simp only [sum_insert hx, diag, sum_add_distrib]
    ring
  have np : 0 < (P.card : ℝ) := by
    have kp : 0 < k := by omega
    exact_mod_cast (show 0 < P.card from lt_of_lt_of_le (by positivity) hP)
  let R : ℝ := 97 * P.card / 100
  have rp : 0 < R := by unfold R; positivity
  have extend (n : ℕ) (A : Finset ℕ) (sub : A ⊆ P) (sid : UniqueGap A)
      (size : A.card + n = k) :
      ∃ B : Finset ℕ, B ⊆ P ∧ B.card = k ∧ UniqueGap B ∧
        R^2 * W B ≤ R^2 * W A + n * R * D A + n * ((n:ℝ)-1) * W P := by
    induction n generalizing A with
    | zero => exact ⟨A,sub,by simpa using size,sid,by simp⟩
    | succ n ih =>
      let U := P \ blocked A
      have hu : R ≤ (U.card : ℝ) := available P A k hk hP (by omega)
      have ne : U.Nonempty := card_pos.mp (by exact_mod_cast rp.trans_le hu)
      let L (x : ℕ) := R * inc A x + n * inc P x
      have hL (x) (hx : x ∈ P) : 0 ≤ L x := by
        have z (T : Finset ℕ) (ht : T ⊆ P) : 0 ≤ inc T x := sum_nonneg fun y hy =>
          by linarith only [hg x hx y (ht hy), hg y (ht hy) x hx]
        have v := z A sub
        have w := z P Subset.rfl
        unfold L
        positivity
      obtain ⟨x,hx,hmin⟩ := exists_min_image U L ne
      obtain ⟨xp,xb⟩ := mem_sdiff.mp hx
      obtain ⟨xa,xok⟩ := insert_ok sid xb
      have hsum : R * L x ≤ R * D A + n * (2 * W P) := calc
        _ ≤ U.card * L x := mul_le_mul_of_nonneg_right hu (hL x xp)
        _ = ∑ _y ∈ U, L x := by simp
        _ ≤ ∑ y ∈ U, L y := sum_le_sum hmin
        _ ≤ ∑ y ∈ P, L y := sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun y hy _ => hL y hy)
        _ = _ := by
          unfold L
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hinc, hinc, hD]
      obtain ⟨B,sb,kb,ok,bd⟩ := ih (insert x A) (insert_subset xp sub) xok
        (by rw [card_insert_of_notMem xa]; omega)
      refine ⟨B,sb,kb,ok,?_⟩
      have dx : D (insert x A) = inc P x + D A := sum_insert xa
      rw [step A x xa,dx] at bd
      unfold L at hsum
      push_cast
      linarith only [hsum,bd]
  obtain ⟨B,sb,kb,ok,bd⟩ := extend k ∅ (empty_subset _) (by simp [UniqueGap]) (by simp)
  refine ⟨B,sb,kb,ok,?_⟩
  rw [cost,cost]
  have zero1 : W ∅ = 0 := by simp [W]
  have zero2 : D ∅ = 0 := by simp [D]
  rw [zero1,zero2,mul_zero,mul_zero,add_zero,zero_add] at bd
  have hwb : 0 ≤ W B := sum_nonneg fun x hx => sum_nonneg fun y hy => hg x (sb hx) y (sb hy)
  calc
    _ ≤ 11 * R^2 * W B := by
      apply mul_le_mul_of_nonneg_right _ hwb
      unfold R
      nlinarith
    _ ≤ _ := by linarith only [bd]
