import Conjectures.TriangleLogSaving.Ou02.Weights
import Conjectures.TriangleLogSaving.Ou01.Assembly
import Conjectures.TriangleLogSaving.Ou01.Bridge

namespace OU02
open Finset PairErasure

theorem original : M₀ = M := table_eq

private theorem pairing {C : Finset ℕ} (hs : C ⊆ D) (i : ℕ) :
    (value C i : ℝ) =
      ∑ x ∈ D, if x ∈ C then -Rank.coeff x i else Rank.coeff x i := by
  have e (x : ℕ) : (coef x i : ℝ) = Rank.coeff x i := by
    simp [coef, Rank.coeff]
  have ep (x : ℕ) : (if x ∈ C then -Rank.coeff x i else Rank.coeff x i) =
      Rank.coeff x i - 2 * (if x ∈ C then Rank.coeff x i else 0) := by
    split <;> ring
  have hd : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter, and_iff_right_of_imp (fun h => hs h)]
  unfold value
  push_cast
  simp only [ep, sum_sub_distrib, ← mul_sum, ← sum_filter, hd, e]

/- After erasing two rows, the old relation and the new measurement give
    two equations in the two omitted readings. -/
set_option maxRecDepth 8192 in
private theorem equations {C : Finset ℕ} (hs : C ⊆ D)
    {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hne : i ≠ j)
    {d : ℕ → ℝ} (hd : ∀ U ∈ M \ {row i,row j}, obs U d = 0) :
    (z 171 i : ℝ) * PairErasure.lin d i + (z 171 j : ℝ) * PairErasure.lin d j = 0 ∧
    (value C i : ℝ) * PairErasure.lin d i + (value C j : ℝ) * PairErasure.lin d j =
      330254320 * obs C d := by
  have pair (f : ℕ → ℝ) :
      ∑ q ∈ PairErasure.I, f q * PairErasure.lin d q =
        f i * PairErasure.lin d i + f j * PairErasure.lin d j := by
    have sub : ({i,j} : Finset ℕ) ⊆ PairErasure.I := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact fam_sub hi
      · exact fam_sub hj
    rw [← sum_subset sub (by
      intro q hq hnq
      simp only [mem_insert,mem_singleton,not_or] at hnq
      have hq' : PairErasure.lin d q = 0 := by
        apply hd (row q)
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ hq, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun e => hnq.1 (inj hq (fam_sub hi) e),
            fun e => hnq.2 (inj hq (fam_sub hj) e)⟩⟩
      rw [hq',mul_zero]),sum_pair hne]
  constructor
  · rw [← pair (fun q => (z 171 q : ℝ))]
    exact relation d (show 171 ∈ checks by decide)
  rw [pairing hs, pairing hs, sum_mul, sum_mul, ← sum_add_distrib]
  change _ = 330254320 * ∑ x ∈ D, if x ∈ C then -d x else d x
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  have hx' : x ∈ PairErasure.I :=
    mem_range.mpr (Nat.lt_trans (mem_range.mp hx) (by decide : 171 < 181))
  have hr := Rank.recover d hx'
  rw [pair (Rank.coeff x), ite_eq_left (show x ∈ PairErasure.D from hx)] at hr
  by_cases h : x ∈ C
  · simp only [ite_eq_left h, neg_mul, mul_neg, ← neg_add, hr]
  · simp only [ite_eq_right h, hr]

private theorem determinant {a b c d x y w : ℝ} (hb : b ≠ 0) (hx : x ≠ 0)
    (h : a*x+b*y=0) (h' : c*x+d*y=330254320*w) :
    w = 0 ↔ c*b=d*a := by
  have h'' : (c*b-d*a)*x = (330254320*b)*w := by
    linear_combination b*h' - d*h
  rw [← sub_eq_zero (a := c*b) (b := d*a)]
  constructor
  · intro hw
    exact (mul_eq_zero.mp (h''.trans (by rw [hw, mul_zero]))).resolve_right hx
  · intro he
    exact (mul_eq_zero.mp (h''.symm.trans (by rw [he, zero_mul]))).resolve_left
      (mul_ne_zero (by norm_num) hb)

/- On any nonzero vector surviving the old pair, a new cut vanishes
    precisely when the corresponding two ratios coincide. -/
set_option maxRecDepth 8192 in
private theorem obs_iff {C : Finset ℕ} (hs : C ⊆ D)
    {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hne : i ≠ j)
    {d : ℕ → ℝ} (hd : ∀ U ∈ M \ {row i,row j}, obs U d = 0)
    (hn : ¬ ∀ x ∈ D, d x = 0) :
    obs C d = 0 ↔ value C i * z 171 j = value C j * z 171 i := by
  have hxi : PairErasure.lin d i ≠ 0 := by
    intro h
    apply hn
    apply single (row j) (mem_image_of_mem _ (fam_sub hj)) d
    intro U hU
    obtain ⟨hne',hm⟩ := mem_erase.mp hU
    by_cases e : U = row i
    · subst U
      exact h
    exact hd U (mem_sdiff.mpr ⟨hm,by simp [e,hne']⟩)
  obtain ⟨h,h'⟩ := equations hs hi hj hne hd
  rw [determinant (by exact_mod_cast z_ne_zero hj) hxi h h']
  norm_cast

set_option maxRecDepth 8192 in
private theorem original_pair {C U V : Finset ℕ} (hc : C ∉ M)
    (hu : U ∈ insert C M) (hv : V ∈ insert C M) (hne : U ≠ V)
    {d : ℕ → ℝ} (hd : ∀ R ∈ insert C M \ {U,V}, obs R d = 0)
    (hn : ¬ ∀ x ∈ D, d x = 0) : U ∈ M := by
  rcases mem_insert.mp hu with rfl|h
  · have vm : V ∈ M := (mem_insert.mp hv).resolve_left (Ne.symm hne)
    apply False.elim
    apply hn
    apply single V vm d
    intro R hr
    obtain ⟨e,hr'⟩ := mem_erase.mp hr
    have e' : R ≠ U := by
      intro a
      exact hc (a ▸ hr')
    exact hd R (mem_sdiff.mpr ⟨mem_insert_of_mem hr',by simp [e,e']⟩)
  · exact h

/- The exceptional pairs are exactly those found in OU01, since erasing
   the new row leaves only a single erasure of the old family. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem double_iff {C : Finset ℕ} (hs : C ⊆ D) (hc : C ∉ M₀) :
    double (insert C M₀) ↔ ∀ i ∈ fam, ∀ j ∈ fam, i ≠ j →
      value C i * z 171 j ≠ value C j * z 171 i := by
  rw [original] at hc ⊢
  change (∀ F ∈ (insert C M).powersetCard 2, Full (insert C M \ F)) ↔ _
  constructor
  · intro h i hi j hj hne eq
    apply bad hi hj hne
    intro d hd
    by_contra hn
    have hw := (obs_iff hs hi hj hne hd hn).mpr eq
    have hf : {row i,row j} ∈ (insert C M).powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_,card_pair (fun e => hne (inj (fam_sub hi) (fam_sub hj) e))⟩
      intro R hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact mem_insert_of_mem (mem_image_of_mem _ (fam_sub hi))
      · exact mem_insert_of_mem (mem_image_of_mem _ (fam_sub hj))
    apply hn
    apply h _ hf d
    intro R hr
    obtain ⟨hr',ne⟩ := mem_sdiff.mp hr
    rcases mem_insert.mp hr' with rfl|hr'
    · exact hw
    · exact hd R (mem_sdiff.mpr ⟨hr',ne⟩)
  · intro h F hf d hd
    by_contra hn
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hf
    obtain ⟨U,V,ne,rfl⟩ := card_eq_two.mp card
    have u := sub (mem_insert_self _ _)
    have v := sub (mem_insert_of_mem (mem_singleton_self V))
    have um := original_pair hc u v ne hd hn
    have vm := original_pair hc v u ne.symm (by rw [pair_comm]; exact hd) hn
    have hw : obs C d = 0 := by
      apply hd C
      exact mem_sdiff.mpr ⟨mem_insert_self _ _, by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨fun e => hc (e.symm ▸ um), fun e => hc (e.symm ▸ vm)⟩⟩
    have hu : ∀ R ∈ M \ {U,V}, obs R d = 0 := by
      intro R hr
      obtain ⟨hr',ned⟩ := mem_sdiff.mp hr
      exact hd R (mem_sdiff.mpr ⟨mem_insert_of_mem hr',ned⟩)
    obtain ⟨hU,hV⟩ := (criterion um vm ne).mp (fun hf => hn (hf d hu))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hV
    have hne : i ≠ j := fun e => ne (congrArg row e)
    exact h i hi j hj hne ((obs_iff hs hi hj hne hu hn).mp hw)

end OU02
