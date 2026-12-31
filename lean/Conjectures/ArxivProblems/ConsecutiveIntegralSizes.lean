import Mathlib

/-!
A counterexample to Kiermaier and Kurz, arXiv:0804.1285v2, Conjecture 3(b).
Coordinates are residues. All computations are kernel reductions.
-/
namespace ConsecutiveIntegral

local instance : Fact (Nat.Prime 67) := ⟨by decide⟩
abbrev F := ZMod 67
abbrev Point := ℕ × ℕ

def red (x : Point) : F × F := (x.1, x.2)

def integral (x y : F × F) : Prop :=
  IsSquare ((x.1-y.1)^2+(x.2-y.2)^2)

def check (x y : Point) : Bool :=
  let v := ((x.1 + 67 - y.1)^2 + (x.2 + 67 - y.2)^2) % 67
  v == 0 || v^33 % 67 == 1

lemma euler (n : ℕ) :
    ((n % 67 == 0 || (n % 67)^33 % 67 == 1) = true) ↔ IsSquare (n : F) := by
  have ev : (↑(n % 67) : F) = ↑n := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  have ea : n % 67 = 0 ↔ (n : F) = 0 := by rw [← ZMod.val_natCast, ZMod.val_eq_zero]
  have eb : (n % 67)^33 % 67 = 1 ↔ (n : F)^33 = 1 := by
    rw [← ZMod.val_natCast, Nat.cast_pow, ev]
    have eo : (1:F).val = 1 := ZMod.val_one_eq_one_mod 67
    exact (iff_of_eq (congrArg (fun t => ((n:F)^33).val = t) eo.symm)).trans
      (ZMod.val_injective 67).eq_iff
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ea, eb]
  by_cases h : (n : F) = 0
  · simp [h]
  rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) h, ZMod.card]
  simp [h]

lemma correct (x y : Point) (hy : y.1 < 67 ∧ y.2 < 67) :
    check x y = true ↔ integral (red x) (red y) := by
  unfold check
  rw [euler]
  have h : (67 : F) = 0 := by decide
  simp only [integral, red, Nat.cast_add, Nat.cast_pow, Nat.cast_sub (show y.1 ≤ x.1 + 67 by omega),
    Nat.cast_sub (show y.2 ≤ x.2 + 67 by omega), Nat.cast_ofNat, h, add_zero]

def cert (s : List Point) : Bool :=
  s.all (fun y => y.1 < 67 && y.2 < 67) &&
  s.all (fun x => s.all (check x)) &&
  (List.range 67).all (fun a => (List.range 67).all (fun b =>
    !(s.all (check (a,b))) || s.contains (a,b)))

def points (s : List Point) := (s.map red).toFinset

lemma sound (s : List Point) (h : cert s = true) :
    ∀ x : F × F, (∀ y ∈ points s, integral x y) ↔ x ∈ points s := by
  simp only [cert, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro x
  constructor
  · intro hx
    let z : Point := (x.1.val, x.2.val)
    have hz : red z = x := by simp [z, red]
    have hb : s.all (check z) = true := by
      rw [List.all_eq_true]
      intro y hy
      rw [correct _ _ (h.1.1 y hy), hz]
      exact hx (red y) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
    have ht := h.2 z.1 (List.mem_range.mpr x.1.val_lt) z.2 (List.mem_range.mpr x.2.val_lt)
    have mm : z ∈ s := by
      rw [show (z.1,z.2) = z by rfl, hb] at ht
      simpa using ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,mm,hz⟩)
  · intro hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact (correct a b (h.1.1 b hb)).mp (h.1.2 a ha b hb)

def left : List Point := [(0,1),(0,66),(0,2),(0,65)] ++
    [0,5,6,8,13,16,17,22,25,42,45,50,51,54,59,61,62].map (·,0)
def right : List Point := [(0,1),(1,22)] ++
    [0,3,4,6,8,13,15,16,22,25,27,40,42,50,51,54,56,59,61,63].map (·,0)

set_option maxHeartbeats 1600000 in
theorem left_ok : cert left = true := by decide +kernel
set_option maxHeartbeats 1600000 in
theorem right_ok : cert right = true := by decide +kernel

theorem left_card : (points left).card = 21 := by decide +kernel
theorem right_card : (points right).card = 22 := by decide +kernel

end ConsecutiveIntegral

open ConsecutiveIntegral in
theorem Conjectures.ArxivProblems.ConsecutiveIntegralSizes : (by
  exact ∃ p n : ℕ, p.Prime ∧ p % 4 = 3 ∧ 2 * ((p + 1) / 8) + 5 ≤ n ∧
    ∀ k ∈ ({n, n + 1} : Finset ℕ), ∃ S : Finset (ZMod p × ZMod p),
      S.card = k ∧ ∀ x : ZMod p × ZMod p,
        (∀ y ∈ S, IsSquare ((x.1 - y.1)^2 + (x.2 - y.2)^2)) ↔ x ∈ S) := by
  refine ⟨67,21,by decide,by decide,by decide,?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨points left,left_card,sound left left_ok⟩
  · exact ⟨points right,right_card,sound right right_ok⟩
