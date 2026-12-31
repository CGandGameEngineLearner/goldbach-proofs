import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8


private lemma splitNodup (p : ℕ → Bool) (xs : List ℕ)
    (hf : (xs.filter fun x => !p x).Nodup) (ht : (xs.filter p).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      simp only [List.filter_cons,hp,Bool.not_false,↓reduceIte,Bool.false_eq_true,
        List.nodup_cons] at hf ht
      exact List.nodup_cons.mpr ⟨fun hx => hf.1 (List.mem_filter.mpr ⟨hx,by simp [hp]⟩),
        ih hf.2 ht⟩
    | true =>
      simp only [List.filter_cons,hp,Bool.not_true,↓reduceIte,Bool.false_eq_true,
        List.nodup_cons] at hf ht
      exact List.nodup_cons.mpr ⟨fun hx => ht.1 (List.mem_filter.mpr ⟨hx,hp⟩),ih hf ht.2⟩

/-- Partition by the low 24 bits. The residual check handles collisions
between numbers that only differ in their higher bits. -/
private def radix : ℕ → List ℕ → Bool
  | 0, xs => decide xs.Nodup
  | _+1, [] => true
  | _+1, [_] => true
  | j+1, x::y::xs =>
    radix j ((x::y::xs).filter fun z => !z.testBit j) &&
      radix j ((x::y::xs).filter fun z => z.testBit j)

private lemma radix_ok (n : ℕ) (xs : List ℕ) (h : radix n xs = true) : xs.Nodup := by
  induction n generalizing xs with
  | zero =>
    rw [radix] at h
    exact of_decide_eq_true h
  | succ n ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩
    · simp
    · simp
    · rw [radix,Bool.and_eq_true] at h
      exact splitNodup (fun z => z.testBit n) _ (ih _ h.1) (ih _ h.2)

def unique (xs : List ℕ) : Bool := radix 24 xs

lemma unique_ok {xs : List ℕ} (h : unique xs = true) : xs.Nodup :=
  radix_ok 24 xs h

end JG8
end
