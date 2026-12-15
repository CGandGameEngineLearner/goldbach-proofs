import Conjectures.Goldbach.PoleLong.ScanSpacing
import Conjectures.Goldbach.PoleLong.Certificate

/-! Bounds for the absolute Vandermonde sums of actual Hecke labels.
The lower bound uses one tuple with distinct labels. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Matrix HeckeVolume Partial
open scoped Classical

def Bounded (N : ℕ) (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p ∧ p ≤ N

theorem Bounded.subset {N : ℕ} {F S : Finset ℕ} (h : Bounded N F) (hs : S ⊆ F) :
    Bounded N S := fun p hp => h p (hs hp)

theorem Bounded.card {N : ℕ} {F : Finset ℕ} (h : Bounded N F) : F.card ≤ N := by
  have hs : F ⊆ Icc 1 N := fun p hp => mem_Icc.mpr ⟨(h p hp).1.pos,(h p hp).2⟩
  simpa using card_le_card hs

variable {N k : ℕ} {F : Finset ℕ}

theorem minor_prod (u : Fin k → ℕ) :
    minor (powers k value) u =
      ∏ i : Fin k, ∏ j ∈ Ioi i, |value (u j)-value (u i)| := by
  change |(vandermonde (value ∘ u)).det| = _
  simp only [det_vandermonde,abs_prod,Function.comp_apply]

theorem minor_le (h : Bounded N F) (u : Fin k → ℕ) (hu : ∀ i, u i ∈ F) :
    minor (powers k value) u ≤ (2:ℝ)^(k^2) := by
  rw [minor_prod,sq,pow_mul,show ∀ x : ℝ, (x^k)^k = ∏ _i : Fin k, x^k by simp]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _)) ?_
  intro i _
  have hh (j : Fin k) : |value (u j)-value (u i)| ≤ 2 := by
    linarith [abs_sub (value (u j)) (value (u i)),
      prime_value_bound (h _ (hu j)).1,prime_value_bound (h _ (hu i)).1]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hh j)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ (Ioi i))

theorem vol_le (h : Bounded N F) (k : ℕ) :
    vol (powers k value) F ≤ (N:ℝ)^k * 2^(k^2) := by
  refine (sum_le_sum (s:=tuples k F) fun u hu => minor_le h u
    (Fintype.mem_piFinset.mp hu)).trans ?_
  rw [sum_const,nsmul_eq_mul,tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_pow]
  have := h.card
  gcongr

theorem minor_ge (hN : 1 ≤ N) (h : Bounded N F)
    (u : Fin k → ℕ) (hu : ∀ i, u i ∈ F) (he : Function.Injective (value ∘ u)) :
    (gap N)^(k^2) ≤ minor (powers k value) u := by
  rw [minor_prod,sq,pow_mul,show ∀ x : ℝ, (x^k)^k = ∏ _i : Fin k, x^k by simp]
  refine prod_le_prod₀ (fun _ _ => pow_nonneg (gap_pos hN).le _) ?_
  intro i _
  refine le_trans (pow_le_pow_of_le_one (gap_pos hN).le (gap_le hN)
    (show (Ioi i).card ≤ k by simpa using card_le_univ (Ioi i))) ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => (gap_pos hN).le) fun j hj => ?_
  obtain ⟨ha,hb⟩ := h _ (hu j)
  obtain ⟨hc,hd⟩ := h _ (hu i)
  exact value_gap ha hc hb hd (fun hji => (mem_Ioi.mp hj).ne' (he hji))

theorem vol_ge (hN : 1 ≤ N) (h : Bounded N F) (hk : k ≤ (F.image value).card) :
    (gap N)^(k^2) ≤ vol (powers k value) F := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (F.image value) by simpa using hk)
  choose u hu he using fun i => mem_image.mp (e i).property
  have hi : Function.Injective (value ∘ u) := by
    intro i j hij
    apply e.injective
    exact Subtype.ext ((he i).symm.trans (hij.trans (he j)))
  exact (minor_ge hN h u hu hi).trans
    (single_le_sum (f:=minor (powers k value)) (fun _ _ => abs_nonneg _)
      (show u ∈ tuples k F from Fintype.mem_piFinset.mpr hu))

end HeckeShadow.Scan
