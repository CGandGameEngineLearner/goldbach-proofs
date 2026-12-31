import Conjectures.TriangleLogSaving.Lp01.CubeLower
import Conjectures.TriangleLogSaving.Lp01.PProbe

namespace LP01
open Finset

private lemma p_as (B Y : Finset ℕ) :
    p B Y = (∑ a ∈ Y, χ B a) % 2 := by
  have he : B ∩ Y = Y.filter (fun a => a ∈ B) := by
    ext x
    simp only [mem_inter,mem_filter,and_comm]
  rw [p,he,card_filter]
  rfl

lemma cube_read {S T : Fin 12 → Finset ℕ}
    (hrow : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧
      G (S i) = G (T i)+1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (hx : ∀ i, x i ∈ S i) (hz : z ∈ S 1)
    {q r : Finset (Fin 12)} (hp : ∀ i, p (side S T q) (probe i) = p (side S T r) (probe i)) :
    q = r := by
  have hi (i : Fin 12) (hi : i ≠ 0) : i ∈ q ↔ i ∈ r := by
    have he := hp i
    rw [probe,ite_eq_right hi,p_as,p_as,sum_singleton,sum_singleton] at he
    simp only [χ,side_pos hrow hd (hx i)] at he
    by_cases hq : i ∈ q <;> by_cases hr : i ∈ r <;> simp [hq,hr] at he ⊢
  ext i
  by_cases hi0 : i = 0
  · subst i
    have he := hp 0
    have hxz : x 0 ≠ z := by decide
    rw [probe,ite_eq_left rfl,p_as,p_as,sum_pair hxz,sum_pair hxz] at he
    simp only [χ,side_pos hrow hd (hx 0),side_pos hrow hd hz,hi 1 (by decide)] at he
    by_cases h1 : (1 : Fin 12) ∈ r <;> by_cases hq : (0 : Fin 12) ∈ q <;>
      by_cases hr : (0 : Fin 12) ∈ r <;> simp [h1,hq,hr] at he ⊢
  · exact hi i hi0

theorem cube_spec (S T : Fin 12 → Finset ℕ)
    (he : ∀ i, ∀ B Y : Finset ℕ, B ⊆ A → Y ⊆ A → same B Y →
      (b B (w i) = b Y (w i) ↔ p B (probe i) = p Y (probe i)))
    (hrow : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧
      G (S i) = G (T i)+1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (hx : ∀ i, x i ∈ S i) (hz : z ∈ S 1) :
    (cube S T).card ≤ 4096 ∧ (∀ u ∈ cube S T, u ⊆ A) ∧
    (∀ U, U ⊆ I → ok (cube S T) U → 12 ≤ U.card) ∧ ok (cube S T) probes := by
  refine ⟨?_,?_,fun _ _ hok => cube_lower hrow hd hok,?_⟩
  · apply card_image_le.trans
    rw [card_powerset,card_univ,Fintype.card_fin]
    exact le_rfl
  · intro u hu
    obtain ⟨q,_,rfl⟩ := mem_image.mp hu
    exact side_sub hrow q
  · intro u hu v hv hs hb
    obtain ⟨q,_,rfl⟩ := mem_image.mp hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    have hr : q = r := cube_read hrow hd hx hz (fun i =>
      (he i _ _ (side_sub hrow q) (side_sub hrow r) hs).mp
        (hb _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    rw [hr]

end LP01
