import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Shrink

namespace SFB
noncomputable section

open SurfaceCore
variable {D : Data} {c r e h B : ℕ} {w u : Word}

lemma tall_iff : Tall B w ↔ ∀ i, i ∈ w.take (w.length-B) := by
  constructor
  · intro ht i
    obtain ⟨a,b,rfl,hle⟩ := ht i
    have he : (a++i::b).length-B = a.length+(b.length-B+1) := by simp;omega
    rw [he,List.take_length_add_append]
    simp
  · intro h
    have hl : B ≤ w.length := by
      by_contra! hb
      have := h 0
      simp [Nat.sub_eq_zero_of_le hb.le] at this
    rw [← List.take_append_drop (w.length-B) w]
    exact tall_join h (by simp;omega)

lemma cut_red (hw : Reduced w) (h : ℕ) : Reduced (w.take h) ∧ Reduced (w.drop h) := by
  have hu : Reduced (w.take h ++ w.drop h) := by simpa
  exact ⟨(reduced_iff_chain _).mpr (((reduced_iff_chain _).mp hu).left_of_append),tail_red hu⟩
lemma tall_cut (ht : Tall B (w.drop (h+1))) :
    ∃ i u v, w = i::(u++v) ∧ u.length = h ∧ Tall B v := by
  obtain ⟨a,b,eq,-⟩ := ht 0
  have hl := congrArg List.length eq
  simp at hl
  have ha : (w.take (h+1)).length = h+1 := by simp;omega
  cases he : w.take (h+1) with
  | nil => simp [he] at ha
  | cons i u =>
    exact ⟨i,u,w.drop (h+1),by rw [← List.cons_append,← he,List.take_append_drop],
      by simpa [he] using ha,ht⟩

lemma forced {i j k : I} {x : Word} (hw : Reduced (i::j::x)) (hk : k ∉ i::j::x)
    (m : ℕ) (hl : x.length = 2*m) : i ≠ j ∧ i::j::x = alt i j (m+1) := by
  have hij : i ≠ j := by simpa using hw 0 (by simp)
  refine ⟨hij,?_⟩
  induction m generalizing x with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by simpa using hl : x.length = 0)
    subst x; rfl
  | succ m ih =>
    match x with
    | [] => simp at hl
    | [l] => simp at hl;omega
    | a::b::x =>
      have h1 : j ≠ a := hw 1 (by simp)
      have h2 : a ≠ b := hw 2 (by simp)
      have h3 : k ≠ i ∧ k ≠ j ∧ k ≠ a ∧ k ≠ b := by simp at hk;tauto
      obtain ⟨rfl,rfl⟩ := (by decide : ∀ i j a b k : I, i ≠ j → j ≠ a → a ≠ b →
        k ≠ i ∧ k ≠ j ∧ k ≠ a ∧ k ≠ b → a=i ∧ b=j) i j a b k hij h1 h2 h3
      have hh := ih (SurfaceCore.reduced_tail (SurfaceCore.reduced_tail hw))
        (by simp at hk ⊢;tauto) (by simp at hl;omega)
      exact congrArg (fun v => a::b::v) hh

lemma even_alt {i : I} (hr : Reduced w) (hi : i ∉ w) (m : ℕ) (hm : w.length = 2*m) :
    ∃ a b : I, a ≠ b ∧ w = alt a b m := by
  match w with
  | [] => have : m = 0 := by simp at hm;omega
          subst m;exact ⟨0,1,by decide,rfl⟩
  | [_] => simp at hm;omega
  | a::b::x =>
    cases m with
    | zero => simp at hm
    | succ m => exact ⟨a,b,forced hr hi m (by simp at hm;omega)⟩

def small (c r e h B : ℕ) := h+B+3 + 4*(c*(1+e+(h+B+3))^r)

lemma exceptional (hS : Short D c r) (hw : Reduced w) (he : D.Exact e w)
    (hn : ¬ Tall B (w.drop h)) : ∃ u : Word, u.length ≤ small c r e h B ∧ D.Exact e u := by
  rw [tall_iff] at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  let a := w.take h
  let v := w.drop h
  let n := (v.length-B)/4
  let b := v.drop (4*n)
  have hv : Reduced v := (cut_red hw h).2
  have hk' : k ∉ v.take (4*n) := by
    have hle : 4*n ≤ v.length-B := by unfold n;omega
    intro h
    exact hk (List.mem_of_mem_take (by rw [List.take_take,min_eq_left hle];exact h :
      k ∈ (v.take (v.length-B)).take (4*n)))
  obtain ⟨i,j,hij,hij'⟩ := even_alt (cut_red hv (4*n)).1 hk' (2*n) (by simp;unfold n;omega)
  have hwe : w = a++alt i j (2*n)++b := by
    rw [List.append_assoc,← hij']; unfold b;rw [List.take_append_drop];exact (List.take_append_drop h w).symm
  have hlen : (a++b).length ≤ h+B+3 := by
    simp only [a,b,List.length_append,List.length_take,List.length_drop]
    unfold n;omega
  by_cases hl : c*(1+e+(a++b).length)^r < n
  · exact ⟨a++b,by unfold small;omega,hS e a b i j n hij (by rw [← hwe];exact he) hl⟩
  have hm := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_left hlen (1+e)) r)
  refine ⟨w,?_,he⟩
  rw [hwe];simp only [small,List.length_append,alt_length]
  simp only [List.length_append] at hlen hl hm;omega

end
end SFB
