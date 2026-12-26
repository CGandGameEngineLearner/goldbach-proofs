import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxProjectionPR

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
variable {W : ℕ → Prop} (S : Setup W)

namespace Periodic
variable (P : Periodic) (x : Input)
lemma signed_representation (i : ℤ) : ∃ n : Bool, i = signed n i.natAbs ∧
    P.stride x i = signed n (P.step x) := by
  by_cases h : 0 < i.toNat
  · exact ⟨false,by simp only [signed,Bool.false_eq_true,ite_false];omega,by simp [stride,signed,h]⟩
  exact ⟨true,by simp only [signed,ite_true];omega,by simp [stride,signed,h]⟩

lemma window (hb : 2 ≤ x.2.1) {i : ℤ} (hi : P.fiber x i = true) (h : P.cut x ≤ i.natAbs) :
    ∃ j, j ∈ P.large x := by
  obtain ⟨neg,hn,_⟩ := P.signed_representation x i
  let t := i.natAbs
  let z := P.cut x + (t - P.cut x) % P.step x
  have hz : P.cut x ≤ z := Nat.le_add_right _ _
  have hz' : z < P.cut x + P.step x := Nat.add_lt_add_left (Nat.mod_lt _ (P.step_pos x)) _
  have ht : (t:ℤ) ≡ z [ZMOD P.step x] := by
    rw [Int.natCast_modEq_iff]
    change t % P.step x = (P.cut x + (t-P.cut x) % P.step x) % P.step x
    rw [Nat.add_mod_mod,Nat.add_sub_of_le h]
  refine ⟨signed neg z,(P.mem_large x _).mpr ?_⟩
  rw [signed_natAbs]
  exact ⟨⟨hz', P.move x hb neg t z h hz ht (hn ▸ hi : P.fiber x (signed neg t) = true)⟩,hz⟩

lemma samples_complete (hb : 2 ≤ x.2.1) (he : P.large x = []) (i : ℤ) :
    P.fiber x i = true ↔ i ∈ P.samples x := by
  rw [mem_samples]
  refine ⟨fun hi => ⟨?_,hi⟩,And.right⟩
  by_contra! hn
  obtain ⟨j,hj⟩ := P.window x hb hi (by omega)
  simp [he] at hj

lemma large_progression (hb : 2 ≤ x.2.1) (i : ℤ) (hi : i ∈ P.large x) :
    P.stride x i ≠ 0 ∧ ∀ n : ℕ, P.fiber x (i + P.stride x i * n) = true := by
  obtain ⟨neg,hn,hstep⟩ := P.signed_representation x i
  have hpos := P.step_pos x
  obtain ⟨⟨_,hf⟩,hcut⟩ := (P.mem_large x i).mp hi
  rw [hstep]
  refine ⟨by cases neg <;> simp [signed,hpos.ne'],?_⟩
  intro n
  let z := i.natAbs + P.step x*n
  have hz : P.cut x ≤ z := hcut.trans (Nat.le_add_right _ _)
  have ht : (i.natAbs:ℤ) ≡ z [ZMOD P.step x] := by
    rw [Int.modEq_iff_dvd]
    simp [z]
  have he : i + signed neg (P.step x) * n = signed neg z := by
    conv => lhs; lhs; rw [hn]
    cases neg <;> simp [signed,z]
    ring
  rw [he]
  apply P.move x hb neg i.natAbs z hcut hz ht
  exact hn ▸ hf

lemma answer_spec (hb : 2 ≤ x.2.1) :
    (∀ l, P.answer x = Sum.inl l → ∀ t, (P.fiber x t = true ↔ t ∈ l)) ∧
    ∀ a d, P.answer x = Sum.inr (a,d) → d ≠ 0 ∧ ∀ n : ℕ, P.fiber x (a+d*n) = true := by
  unfold answer
  split_ifs with h
  · exact ⟨fun l hl => by cases hl; exact P.samples_complete x hb h, fun a d ha => by cases ha⟩
  refine ⟨fun l hl => (by cases hl),?_⟩
  intro a d ha
  cases ha
  apply P.large_progression x hb
  cases hs : P.large x with
  | nil => contradiction
  | cons i l => simp

lemma decision_spec (hb : 2 ≤ x.2.1) : P.decision x = true ↔ ∃ t, P.fiber x t = true := by
  unfold decision
  split_ifs with h
  · have he : P.large x = [] := by simp [large,h,select]
    simp [P.samples_complete x hb he,h]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
  exact iff_of_true rfl ⟨i,((P.mem_samples x i).mp hi).2⟩
end Periodic

end
end SFD
