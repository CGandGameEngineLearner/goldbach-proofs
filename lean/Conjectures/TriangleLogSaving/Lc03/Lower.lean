import Conjectures.TriangleLogSaving.Lc03.Family
import Conjectures.TriangleLogSaving.Lc03.Fit

open Finset
namespace BoolLC

def BoundAll : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ},
    Fam P N C x y a b c → N.card ≤ P.card → P.card + N.card ≤ 22 →
    C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card

private theorem lowArithmetic {n p : ℕ} (h : n ≤ p) (hs : p+n ≤ 22) :
    (p-n+2)*2^n ≤ 4096 := by
  have h1 : 11-n < 2^(11-n) := Nat.lt_two_pow_self
  calc
    _ ≤ (2 * 2^(11-n))*2^n := Nat.mul_le_mul_right _ (by omega)
    _ = 4096 := by rw [mul_assoc, ← pow_add, show 11-n+n=11 by omega]; norm_num

private theorem lowBound (bound : BoundAll) {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ}
    (f : Fam P N C x y a b c) (hs : P.card + N.card ≤ 22) : C.card + 1 ≤ 4096 := by
  rcases le_total N.card P.card with h|h
  · exact (bound f h hs).trans (lowArithmetic h hs)
  have g : Fam N P C y x b a (1-c) := by
    refine ⟨f.hn, f.hp, fun i hi j hj e d => f.hi i hi j hj d e, ?_, f.hb, f.ha, ?_⟩
    · intro i hi j hj
      obtain ⟨k, hk, e, d⟩ := f.hc i hi j hj
      exact ⟨k, hk, d, e⟩
    · intro i hi
      have hw := f.hw i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      rcases hw with e|e
      · right; linarith
      · left; linarith
  rw [add_comm] at hs
  exact (bound g h hs).trans (lowArithmetic h hs)

private theorem lowInt {l : ℕ} (a : Finset (Fin l) → ℝ)
    (hf : ∀ T : Finset (Fin l), (∑ U ∈ T.powerset, a U) = 0 ∨
      (∑ U ∈ T.powerset, a U) = 1) (T : Finset (Fin l)) : ∃ z : ℤ, a T = z := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hw : ∀ U ∈ T.powerset.erase T, ∃ z : ℤ, a U = z := by
      intro U h
      obtain ⟨hne, hm⟩ := mem_erase.mp h
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm, hne⟩)
    choose! z hz using hw
    have he : ((∑ U ∈ T.powerset.erase T, z U : ℤ) : ℝ) + a T =
        ∑ U ∈ T.powerset, a U := by
      rw [Int.cast_sum, sum_congr rfl (fun U h => (hz U h).symm)]
      exact sum_erase_add _ _ (mem_powerset.mpr (Subset.refl T))
    rcases hf T with h|h
    · refine ⟨-∑ U ∈ T.powerset.erase T, z U, ?_⟩
      rw [Int.cast_neg]; linarith
    · refine ⟨1 - ∑ U ∈ T.powerset.erase T, z U, ?_⟩
      rw [Int.cast_sub, Int.cast_one]; linarith

private theorem lowEval {l : ℕ} (a : Finset (Fin l) → ℝ)
    (S : Finset (Finset (Fin l))) (hS : ∀ U, U ∈ S ↔ U ≠ ∅ ∧ a U ≠ 0)
    (T : Finset (Fin l)) :
    (∑ U ∈ T.powerset, a U) = a ∅ + ∑ U ∈ S ∩ T.powerset, a U := by
  rw [← add_sum_erase _ a (show ∅ ∈ T.powerset by simp)]
  congr 1
  symm
  apply sum_subset
  · exact fun U h => mem_erase.mpr ⟨((hS U).mp (mem_inter.mp h).1).1, (mem_inter.mp h).2⟩
  · intro U h hn
    by_contra q
    exact hn (mem_inter.mpr ⟨(hS U).mpr ⟨(mem_erase.mp h).1, q⟩, (mem_erase.mp h).2⟩)

theorem lower (bound : BoundAll) (s : ℕ) (h : fit true s) : 23 ≤ s := by
  classical
  obtain ⟨l, a, X, Y, hf, he, hc⟩ := h
  specialize hf rfl
  dsimp only at he
  let S := univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0
  have hS (U) : U ∈ S ↔ U ≠ ∅ ∧ a U ≠ 0 := by simp [S]
  let R := fun T : Finset (Fin l) => S ∩ T.powerset
  let C := univ.image R
  have meet (T V) : R (T ∩ V) = R T ∩ R V := by
    ext U
    simp only [R, mem_inter, mem_powerset, subset_inter_iff]
    tauto
  have hinj : Function.Injective (fun b => R (Y b)) := by
    intro b d hbd
    ext i
    have eq := congrArg (fun Z => a ∅ + ∑ U ∈ R (X i) ∩ Z, a U) hbd
    change a ∅ + (∑ U ∈ R (X i) ∩ R (Y b), a U) =
      a ∅ + ∑ U ∈ R (X i) ∩ R (Y d), a U at eq
    rw [← meet, ← meet] at eq
    unfold R at eq
    rw [← lowEval a S hS, ← lowEval a S hS, he, he] at eq
    by_cases hb : i ∈ b <;> by_cases hd : i ∈ d <;> simp [hb,hd] at eq ⊢
  have many : 4096 ≤ C.card := by
    have ht := card_le_card_of_injOn (s := (univ : Finset (Finset (Fin 12)))) (t := C)
      (fun b => R (Y b)) (fun b _ => mem_image_of_mem R (mem_univ (Y b))) hinj.injOn
    simpa using ht
  let P := S.filter fun U => 0 < a U
  let N := S \ P
  have hsP : P ⊆ S := filter_subset _ _
  have sub (i) (hi : i ∈ C) : i ⊆ S := by
    obtain ⟨T, _, rfl⟩ := mem_image.mp hi
    exact inter_subset_left
  have splitS (i) (hi : i ∈ C) : i ∩ N = i \ P := by
    ext U
    simp only [N, mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sub i hi h.1, h.2⟩⟩
  have fam : Fam P N C (fun i => i ∩ P) (fun i => i ∩ N) a (fun U => -a U) (a ∅) := by
    refine ⟨fun _ _ => inter_subset_right, fun _ _ => inter_subset_right, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj ep en
      rw [splitS i hi, splitS j hj] at en
      rw [← sdiff_union_inter i P, en, ep, sdiff_union_inter]
    · intro i hi j hj
      obtain ⟨T, _, rfl⟩ := mem_image.mp hi
      obtain ⟨V, _, rfl⟩ := mem_image.mp hj
      refine ⟨_, mem_image_of_mem R (mem_univ (T ∩ V)), ?_, ?_⟩ <;>
        rw [meet] <;> ext <;> simp
    · intro U hu
      have hp := (mem_filter.mp hu).2
      obtain ⟨z, hz⟩ := lowInt a hf U
      rw [hz] at hp ⊢
      have hz0 : 0 < z := by exact_mod_cast hp
      exact_mod_cast (show 1 ≤ z by omega)
    · intro U hu
      obtain ⟨hu, hnp⟩ := mem_sdiff.mp hu
      have hn : a U < 0 := lt_of_le_of_ne (le_of_not_gt fun q => hnp
        (mem_filter.mpr ⟨hu, q⟩)) ((hS U).mp hu).2
      obtain ⟨z, hz⟩ := lowInt a hf U
      rw [hz] at hn ⊢
      have hz0 : z < 0 := by exact_mod_cast hn
      exact_mod_cast (show 1 ≤ -z by omega)
    · intro i hi
      have eq := sum_sdiff (inter_subset_left (s₁ := i) (s₂ := P)) (f := a)
      have aux : i \ (i ∩ P) = i \ P := by ext; simp
      rw [aux] at eq
      rw [splitS i hi, sum_neg_distrib, sub_neg_eq_add, add_assoc, add_comm (∑ U ∈ i ∩ P, a U), eq]
      obtain ⟨T, _, rfl⟩ := mem_image.mp hi
      unfold R
      rw [← lowEval a S hS]
      exact hf T
  by_contra! hsmall
  change S.card ≤ s at hc
  have hpn : N.card + P.card = S.card := card_sdiff_add_card_eq_card hsP
  have := lowBound bound fam (by omega)
  omega

end BoolLC
