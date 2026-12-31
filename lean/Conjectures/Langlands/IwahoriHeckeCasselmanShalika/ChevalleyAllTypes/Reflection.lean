import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.ExceptionalRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace LanglandsGroups.ChevalleyAllTypes.Coords

theorem term_correct (x y i : ℕ) :
    (term (digit x i) (digit y i) : ℤ) = coord x i * coord y i + 64 := by
  have bound (a b : ℕ) (ha : a < 16) (hb : b < 16) : 8 * (a+b) ≤ a*b + 128 := by
    interval_cases a <;> omega
  have small (z : ℕ) : digit z i < 16 := Nat.mod_lt _ (by decide)
  unfold term coord
  rw [Nat.cast_sub (bound _ _ (small x) (small y))]
  push_cast
  ring

theorem dot_formula (x y : ℕ) : dot x y =
    coord x 0 * coord y 0 +
    coord x 1 * coord y 1 +
    coord x 2 * coord y 2 +
    coord x 3 * coord y 3 +
    coord x 4 * coord y 4 +
    coord x 5 * coord y 5 +
    coord x 6 * coord y 6 +
    coord x 7 * coord y 7 := by
  simp only [dot, inner, Nat.cast_add, term_correct]
  omega

theorem reflection {xs : List ℕ} (h : closed xs = true)
    {x y : ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    ∃ z ∈ xs, ∃ r : ℤ, r * (norm x : ℤ) = 2 * dot x y ∧
      ∀ i : ℕ, i < 8 → coord z i = coord y i - r * coord x i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  unfold checkReflection at e
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
  rcases e with e | ⟨⟨he,hz⟩,ha⟩
  · exact ⟨y,hy,0, by simp [dot,e], by simp⟩
  let k := (2 * inner x y + 3*norm x - 1024) / norm x
  refine ⟨_,hz,(k : ℤ)-3,?_,?_⟩
  · change k * norm x + 1024 = _ at he
    have hh := congrArg (fun a : ℕ => (a : ℤ)) he
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
    rw [sub_mul,dot]
    omega
  · intro i hi
    have get (p : ℕ → Bool) (hp : eight p = true) : p i = true := by
      simp only [eight, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hp
      interval_cases i <;> assumption
    have hh := get _ ha
    rw [beq_iff_eq] at hh
    have hh' := congrArg (fun a : ℕ => (a : ℤ)) hh
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh'
    unfold coord
    rw [sub_mul, mul_sub, mul_sub]
    unfold k
    omega

end LanglandsGroups.ChevalleyAllTypes.Coords
