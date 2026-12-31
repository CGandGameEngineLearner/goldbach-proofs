import Conjectures.TriangleLogSaving.Gv04.Twins

-- Uses kamyururi's interval (Gu03) and tiphereth-a's sieve framework (Gc07).
open Finset SiftU3
namespace LiftM
open scoped Classical

private theorem coverBound {ι : Type} (s : Finset ι) (f : ι → Finset ℕ)
    (r : ℝ) (h : ∀ i, ((f i).card : ℝ) ≤ r) :
    ((s.biUnion f).card : ℝ) ≤ s.card * r := by
  calc
    _ ≤ (((∑ i ∈ s, (f i).card) : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ s, r := by push_cast; exact sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem manyBound {n m H : ℕ} (hn : 1024 ≤ n) (hm : 0 < m) (hh : n ≤ H*(2*m))
    (M T : ℝ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (h1 : ∀ d : ℤ, d ≠ 0 → ((BB n ∩ mates n d).card:ℝ) ≤ M)
    (h2 : ∀ d e : ℤ, d ≠ 0 → e ≠ 0 → d ≠ e → ((SS n ∩ mates n d ∩ mates n e).card:ℝ) ≤ T) :
    ((many n m).card:ℝ) ≤ (2*H+1:ℝ)*M + (2*H+1:ℝ)^2*T := by
  let D := (Icc (-(H:ℤ)) (H:ℤ)).image (fun j => j*(2*m:ℤ))
  have hd : (D.card : ℝ) ≤ 2*H+1 := by
    refine le_trans (Nat.cast_le.mpr (show D.card ≤ (Icc (-(H:ℤ)) (H:ℤ)).card from
      card_image_le)) ?_
    rw [Int.card_Icc]
    exact_mod_cast (show ((H:ℤ)+1-(-(H:ℤ))).toNat ≤ 2*H+1 by omega)
  have quot (x : ℕ) (hx : x ∈ interval n) : x / (2*m) ≤ H := by
    have hpos : 0 < 2*m := by omega
    have hxn : x ≤ n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk] at hx ⊢
      simp [interval] at hx
      omega
    exact (Nat.div_le_div_right (hxn.trans hh)).trans_eq (Nat.mul_div_cancel H hpos)
  let F := fun d : ℤ => if d ≠ 0 then BB n ∩ mates n d else ∅
  let P := fun d e : ℤ => if d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e then SS n ∩ mates n d ∩ mates n e else ∅
  have cov : many n m ⊆ D.biUnion F ∪ D.biUnion (fun d => D.biUnion (P d)) := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    obtain ⟨ha,hu⟩ := mem_inter.mp hx
    have hq := quot x (mem_filter.mp ha).1
    have get (b : ℕ) (hb : b ∈ fibre m (x % (2*m)) (BB n)) :
        (b:ℤ) - x ∈ D ∧ x ∈ mates n (b-x) := by
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      have hqb := quot b (mem_filter.mp hb).1
      have h0 : (0:ℤ) ≤ ((b/(2*m):ℕ):ℤ) := Nat.cast_nonneg _
      have h0x : (0:ℤ) ≤ ((x/(2*m):ℕ):ℤ) := Nat.cast_nonneg _
      refine ⟨mem_image.mpr ⟨((b/(2*m):ℕ):ℤ) - ((x/(2*m):ℕ):ℤ),
        mem_Icc.mpr (by omega), ?_⟩, mem_filter.mpr ⟨ha,b,hb,by omega⟩⟩
      have eq : b + 2*m*(x/(2*m)) = x + 2*m*(b/(2*m)) := by
        have := Nat.mod_add_div b (2*m)
        have := Nat.mod_add_div x (2*m)
        omega
      have eq' := congrArg (Nat.cast : ℕ → ℤ) eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at eq'
      linarith
    obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp hc
    by_cases h : x ∈ BB n
    · apply mem_union_left
      have useOne (a : ℕ) (ha' : a ∈ fibre m (x % (2*m)) (BB n)) (hne : a ≠ x) :
          x ∈ D.biUnion F := by
        obtain ⟨hd',hm'⟩ := get a ha'
        refine mem_biUnion.mpr ⟨_,hd',?_⟩
        unfold F
        rw [ite_eq_left (by omega)]
        exact mem_inter.mpr ⟨h,hm'⟩
      by_cases hbx : b = x
      · exact useOne c hc (by omega)
      exact useOne b hb hbx
    · have hbx := h
      have hs := (mem_union.mp hu).resolve_left h
      have hbn : b ≠ x := fun he => hbx (he ▸ (mem_filter.mp hb).1)
      have hcn : c ≠ x := fun he => hbx (he ▸ (mem_filter.mp hc).1)
      obtain ⟨hbd,hbm⟩ := get b hb
      obtain ⟨hcd,hcm⟩ := get c hc
      apply mem_union_right
      refine mem_biUnion.mpr ⟨_,hbd,mem_biUnion.mpr ⟨_,hcd,?_⟩⟩
      unfold P
      rw [ite_eq_left (by omega)]
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hs,hbm⟩,hcm⟩
  have hf := coverBound D F M (by
    intro d
    unfold F
    split
    · exact h1 d ‹_›
    simpa using hM)
  have hp := coverBound D (fun d => D.biUnion (P d)) (D.card*T) (by
    intro d
    apply coverBound
    intro e
    unfold P
    split
    · next h => exact h2 d e h.1 h.2.1 h.2.2
    simpa using hT)
  refine le_trans (Nat.cast_le.mpr ((card_le_card cov).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add, sq, mul_assoc]
  exact add_le_add (hf.trans (by gcongr)) (hp.trans (by gcongr))

end LiftM
