import Conjectures.TriangleLogSaving.Oj02.Sound
import Conjectures.TriangleLogSaving.Oj02.Bridge
import Conjectures.TriangleLogSaving.Oj02.Options
namespace OJ.Alg
open Finset Cover
open scoped Classical
noncomputable section

theorem rules_base (i : ℕ) (hi : i ∈ G) :
    rules false i = ((choices i).map bitsView).toFinset := by
  ext t
  rw [rules_iff, options i hi, List.mem_toFinset]
  simp

theorem rules_last (b : Bool) : rules b 175 = (last.map bitsView).toFinset := by
  ext t
  rw [rules_iff, options 175 (by decide), List.mem_toFinset]
  simp [choices,ban]

private theorem bansTest : ∀ i ∈ G, bans i < 2^171 ∧
    ∀ x ∈ D, (bans i).testBit x = true ↔ ban i x := by
  unfold ban
  decide +kernel

theorem keep_eq (i : ℕ) (hi : i ∈ G) (m : ℕ) :
    keep i m = true ↔ ∀ x ∈ bitsView m, ¬ ban i x := by
  rw [keep,beq_iff_eq]
  constructor
  · intro he x hx hb
    obtain ⟨hd,hm⟩ := mem_filter.mp hx
    have ht := (bansTest i hi).2 x hd |>.mpr hb
    have h := congrArg (fun n : ℕ => n.testBit x) he
    simp [Nat.testBit_and,ht,hm] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    by_cases hx : x ∈ D
    · by_cases hm : m.testBit x = true
      · have hn := h x (mem_filter.mpr ⟨hx,hm⟩)
        rw [← (bansTest i hi).2 x hx] at hn
        simp [hn]
      · simp [hm]
    · have hle : 171 ≤ x := Nat.le_of_not_lt (fun lt => hx (mem_range.mpr lt))
      have hlt : bans i < 2 ^ x := lt_of_lt_of_le (bansTest i hi).1 (Nat.pow_le_pow_right (by decide) hle)
      simp [Nat.testBit_lt_two_pow hlt]

theorem rules_good (i : ℕ) (hi : i ∈ G) :
    rules true i = ((good i).map bitsView).toFinset := by
  ext t
  rw [rules_iff,options i hi, List.mem_toFinset]
  simp only [good,List.mem_map,List.mem_filter,keep_eq i hi,forall_const]
  constructor
  · rintro ⟨⟨m,hm,rfl⟩,hh⟩
    exact ⟨m,⟨hm,hh⟩,rfl⟩
  · rintro ⟨m,⟨hm,hh⟩,rfl⟩
    exact ⟨⟨m,hm,rfl⟩,hh⟩

theorem map_good_nd (i : ℕ) (hi : i ∈ G) : ((good i).map bitsView).Nodup :=
  (choices_nodup i hi).sublist ((List.filter_sublist (p := keep i) (l := choices i)).map _)

theorem normal_shape (m : ℕ) (hm : m ∈ ordinary) : bitsView m ⊆ X ∧ (bitsView m).card = 3 := by
  have h := (options 30 (by decide +kernel) _).mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
  exact ⟨h.1,h.2.1⟩

theorem last_shape (m : ℕ) (hm : m ∈ last) : bitsView m ⊆ X ∧ (bitsView m).card = 3 := by
  have h := (options 175 (by decide) _).mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
  exact ⟨h.1,h.2.1⟩

end
end OJ.Alg
