import Conjectures.TriangleLogSaving.Oj02.SepCheck
namespace OJ.Verify
open Finset

theorem dom_bit {x : ℕ} (hx : x ∈ D) : domain.testBit x = true := by
  have h : x < 171 := mem_range.mp hx
  simp only [domain,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,h]

theorem union_spec {α : Type} {x : ℕ} (J : List α) (h : α → ℕ) :
    (unionWords (J.map h)).testBit x = true ↔ ∃ i ∈ J, (h i).testBit x = true := by
  induction J with
  | nil => simp [unionWords]
  | cons i is ih => simp only [List.map_cons,unionWords,Nat.testBit_or,Bool.or_eq_true,
      ih,List.mem_cons,exists_eq_or_imp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem augment_ok : ∀ i ∈ G, ∀ z ∈ X, ¬ban i z → (augment i).testBit z = true := by
  unfold ban
  decide +kernel

def fits (f : ℕ → Finset ℕ) := valid f ∧ allowed f

theorem base_bit {f : ℕ → Finset ℕ} {i z : ℕ} (hi : i ∈ N) (hz : z ∈ D)
    (b : (M i).testBit z = true) : z ∈ row f i :=
  mem_union.mpr (.inl ((M_spec i hi z hz).mp b))

variable {f : ℕ → Finset ℕ} (hf : fits f)
include hf

theorem poss_bit {i z : ℕ} (hi : i ∈ N) (hz : z ∈ D)
    (h : z ∈ row f i) : (possible i).testBit z = true := by
  rw [possible,Nat.testBit_or,Bool.or_eq_true]
  rcases mem_union.mp h with h|h
  · exact .inl ((M_spec i hi z hz).mpr h)
  · by_cases hg : i ∈ G
    · rw [ite_eq_left hg] at h
      have hx : z ∈ X := hf.1.1 ▸ (mem_biUnion.mpr ⟨i,hg,h⟩ : z ∈ G.biUnion f)
      exact .inr (augment_ok i hg z hx (hf.2 i hg z h))
    · rw [ite_eq_right hg] at h
      exact (notMem_empty _ h).elim

theorem force_sep {i x y : ℕ} (hi : i ∈ N) (hx : x ∈ D) (hy : y ∈ D)
    (h : (force x i).testBit y = true) : sep (row f i) x y := by
  unfold force at h
  unfold sep
  split at h
  · rename_i b
    have hm := base_bit (f := f) hi hx b
    have ha : y ∉ row f i := by
      intro e
      simp [Nat.testBit_xor,dom_bit hy,poss_bit hf hi hy e] at h
    exact ⟨fun _ => ha, fun _ => hm⟩
  · split at h
    · simp at h
    · rename_i b
      have hm := base_bit (f := f) hi hy h
      exact ⟨fun e => (b (poss_bit hf hi hx e)).elim, fun e => (e hm).elim⟩

theorem avoid_sep {i z t : ℕ} (hi : i ∈ N) (hz : z ∈ D) (ht : t ∈ D)
    (h : (avoid z i).testBit t = true) : ¬ sep (row f i) z t := by
  intro e
  unfold avoid at h
  split at h
  · rename_i b
    exact e.mp (base_bit hi hz b) (base_bit hi ht h)
  · split at h
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
      subst t
      exact iff_not_self e
    · rename_i b
      have ha : t ∉ row f i := by
        intro m
        simp [Nat.testBit_xor,dom_bit ht,poss_bit hf hi ht m] at h
      exact b (poss_bit hf hi hz (e.mpr ha))

end OJ.Verify
