import Conjectures.Goldbach.PoleLong.PrimePower

/-! A set with many points has a popular forward difference among
T, 2T, ..., 4DT. Quantitative form for six successive differences. -/
namespace HeckeShadow.Mid
open Finset

def overlap (S : Finset ℕ) (h : ℕ) := S.filter fun x => x + h ∈ S

theorem pack {S : Finset ℕ} {D Y T : ℕ} (hd : 0 < D)
    (hT : 4*D*T ≤ Y) (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y)
    (ho : ∀ k ∈ Ioc 0 (4*D), 8*D^2 * (overlap S (k*T)).card ≤ Y) :
    D * S.card ≤ Y := by
  classical
  let B := (Ioc 0 (4*D)).biUnion fun k => overlap S (k*T)
  let U := S \ B
  have separated {a b i j : ℕ} (ha : a ∈ U) (hb : b ∈ U)
      (hi : i < 4*D) (hij : j < i) (he : a + i*T = b + j*T) : False := by
    have h : a + (i-j)*T = b := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right T hij.le
      omega
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨i-j,mem_Ioc.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h.symm ▸ (mem_sdiff.mp hb).1⟩⟩)
  have hu : (U ×ˢ range (4*D)).card ≤ (Ioc 0 (2*Y)).card := by
    apply card_le_card_of_injOn (fun z => z.1 + z.2*T)
    · rintro ⟨a,i⟩ h
      obtain ⟨ha,hi⟩ := mem_product.mp h
      have := hs a (mem_sdiff.mp ha).1
      have : i*T ≤ Y := (Nat.mul_le_mul_right T (mem_range.mp hi).le).trans hT
      exact mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩
    · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
      obtain ⟨ha,hi⟩ := mem_product.mp ha
      obtain ⟨hb,hj⟩ := mem_product.mp hb
      change a + i*T = b + j*T at he
      rcases lt_trichotomy i j with h|h|h
      · exact (separated hb ha (mem_range.mp hj) h he.symm).elim
      · subst j
        exact Prod.ext (Nat.add_right_cancel he) rfl
      · exact (separated ha hb (mem_range.mp hi) h he).elim
  rw [card_product,card_range,Nat.card_Ioc,Nat.sub_zero] at hu
  have hb : 8*D^2 * B.card ≤ 4*D * Y := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum ho).trans_eq ?_
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul]
  have hb' : 2 * D * B.card ≤ Y := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*D by positivity)
    convert hb using 1
    ring
  have h : S.card ≤ U.card + B.card :=
    (card_le_card (show S ⊆ U ∪ B from fun x hx => by
      by_cases hxB : x ∈ B
      · exact mem_union_right _ hxB
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hxB⟩))).trans (card_union_le _ _)
  linarith [Nat.mul_le_mul_left D h]

end HeckeShadow.Mid
