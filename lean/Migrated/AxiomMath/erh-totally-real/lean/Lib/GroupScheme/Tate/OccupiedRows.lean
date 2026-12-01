import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The occupied rows form one cycle under "previous occupied row"

Node H1.R-rows. There are `h ≥ 1` rows, indexed by `Fin h` and read cyclically, with row lengths
`d : ℕ → ℕ`; a row `s` is *occupied* if `0 < d s`. For an occupied row `j`, the *previous occupied
row* is the row `(j + h - g % h) % h`, `g` steps before `j`, for the least `g ≥ 1` such that this
row is occupied (`g ≤ h`, since `g = h` gives the row `j` itself). This is the convention of
`Tate.CarryWeightMinimum` and `Tate.LeadingCoefficient`.

* `exists_gap`, `gap`, `gap_spec`: the distance from an occupied row to the previous occupied row.
* `prevRow`, `prevRow_injective`, `prevPerm`: "previous occupied row" is a permutation of the
  occupied rows.
* `prevPerm_cyclic`: this permutation has a single orbit: every occupied row is reached from
  every other one by iterating it.
* `top`, `top_injective`, `mem_range_top_iff`, `top_prevRow`, `top_eq_coord`: the coordinate
  `(s, 0)` of an occupied row, and its relation to `Tate.LeadingCoefficient.coord`.
-/

open Tate.CarryWeightMinimum Tate.LeadingCoefficient

namespace Tate.OccupiedRows

/-- The occupied rows. -/
abbrev Occ (h : ℕ) (d : ℕ → ℕ) : Type := {s : Fin h // 0 < d s}

variable {h : ℕ} {d : ℕ → ℕ}

/-! ### Indices -/

/-- The two cases of the row `g` steps before `j`, for `j < h` and `g ≤ h`: it is `j - g` if
`g ≤ j`, and `j + h - g` otherwise. -/
theorem prev_cases {j g : ℕ} (hj : j < h) (hgh : g ≤ h) :
    (g ≤ j ∧ (j + h - g % h) % h = j - g) ∨ (j < g ∧ (j + h - g % h) % h = j + h - g) := by
  rcases Nat.lt_or_ge g h with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    rcases Nat.lt_or_ge j g with hjg | hjg
    · exact Or.inr ⟨hjg, Nat.mod_eq_of_lt (by omega)⟩
    · refine Or.inl ⟨hjg, ?_⟩
      have h1 : j + h - g = (j - g) + h := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : g = h := by omega
    refine Or.inr ⟨by omega, ?_⟩
    rw [h1, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    omega

/-- The two cases of `x % h` for `x < 2 * h`. -/
theorem mod_cases {x : ℕ} (hx : x < 2 * h) : (x < h ∧ x % h = x) ∨ (h ≤ x ∧ x % h = x - h) := by
  rcases Nat.lt_or_ge x h with hlt | hge
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · refine Or.inr ⟨hge, ?_⟩
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

/-! ### The distance to the previous occupied row -/

/-- An occupied row `j < h` has a previous occupied row: there is `g` with `1 ≤ g ≤ h` such that
the row `g` steps before `j` is occupied and the rows strictly between it and `j` are
unoccupied. -/
theorem exists_gap (hh : 0 < h) {j : ℕ} (hj : j < h) (hdj : 0 < d j) :
    ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < d ((j + h - g % h) % h) ∧
      ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0 := by
  have hPh : 1 ≤ h ∧ 0 < d ((j + h - h % h) % h) := by
    refine ⟨hh, ?_⟩
    rw [Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact hdj
  have hex : ∃ g, 1 ≤ g ∧ 0 < d ((j + h - g % h) % h) := ⟨h, hPh⟩
  obtain ⟨g, ⟨hg1, hd0⟩, hmin⟩ : ∃ g, (1 ≤ g ∧ 0 < d ((j + h - g % h) % h)) ∧
      ∀ m < g, ¬ (1 ≤ m ∧ 0 < d ((j + h - m % h) % h)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  have hgh : g ≤ h := by
    by_contra hlt
    exact hmin h (by omega) hPh
  refine ⟨g, hg1, hgh, hd0, fun k hk0 hkg ↦ ?_⟩
  have hgk : g - k ≤ h := by omega
  have e1 := prev_cases hj hgh
  have e2 := prev_cases hj hgk
  have e0 := Nat.mod_lt (j + h - g % h) hh
  have e3 := mod_cases (h := h) (x := (j + h - g % h) % h + k) (by omega)
  have key : ((j + h - g % h) % h + k) % h = (j + h - (g - k) % h) % h := by omega
  rw [key]
  by_contra hne
  exact hmin (g - k) (by omega) ⟨by omega, by omega⟩

/-- The distance from an occupied row to the previous occupied row. -/
noncomputable def gap (s : Occ h d) : ℕ :=
  (exists_gap (Fin.pos s.1) s.1.isLt s.2).choose

/-- The distance `gap s` satisfies `1 ≤ gap s ≤ h`, the row `gap s` steps before `s` is occupied,
and the rows strictly between it and `s` are unoccupied. -/
theorem gap_spec (s : Occ h d) :
    1 ≤ gap s ∧ gap s ≤ h ∧ 0 < d (((s.1 : ℕ) + h - gap s % h) % h) ∧
      ∀ k, 0 < k → k < gap s → d ((((s.1 : ℕ) + h - gap s % h) % h + k) % h) = 0 :=
  (exists_gap (Fin.pos s.1) s.1.isLt s.2).choose_spec

/-! ### The previous occupied row -/

/-- The previous occupied row. -/
noncomputable def prevRow (s : Occ h d) : Occ h d :=
  ⟨⟨((s.1 : ℕ) + h - gap s % h) % h, Nat.mod_lt _ (Fin.pos s.1)⟩, (gap_spec s).2.2.1⟩

/-- The previous occupied row of `s` is the row `(s + h - gap s % h) % h`. -/
theorem prevRow_val (s : Occ h d) :
    ((prevRow s).1 : ℕ) = ((s.1 : ℕ) + h - gap s % h) % h := rfl

/-- If two occupied rows have the same previous occupied row, then the distance of the second
is at most the distance of the first. -/
theorem gap_le_of_prevRow_eq {s s' : Occ h d} (hss : prevRow s = prevRow s') :
    gap s' ≤ gap s := by
  by_contra hlt
  have hval : ((s.1 : ℕ) + h - gap s % h) % h = ((s'.1 : ℕ) + h - gap s' % h) % h :=
    congrArg (fun r : Occ h d ↦ (r.1 : ℕ)) hss
  have h1 := (gap_spec s').2.2.2 (gap s) (gap_spec s).1 (by omega)
  rw [← hval, prev_add_mod s.1.isLt (gap_spec s).2.1] at h1
  exact absurd h1 s.2.ne'

/-- Two occupied rows with the same previous occupied row are equal. -/
theorem prevRow_injective : Function.Injective (prevRow : Occ h d → Occ h d) := by
  intro s s' hss
  have hg : gap s = gap s' :=
    le_antisymm (gap_le_of_prevRow_eq hss.symm) (gap_le_of_prevRow_eq hss)
  have hval : ((s.1 : ℕ) + h - gap s % h) % h = ((s'.1 : ℕ) + h - gap s' % h) % h :=
    congrArg (fun r : Occ h d ↦ (r.1 : ℕ)) hss
  have h1 := prev_add_mod s.1.isLt (gap_spec s).2.1
  have h2 := prev_add_mod s'.1.isLt (gap_spec s').2.1
  rw [hval, hg] at h1
  exact Subtype.ext (Fin.ext (h1.symm.trans h2))

/-- The previous occupied row, as a permutation of the occupied rows. -/
noncomputable def prevPerm : Equiv.Perm (Occ h d) :=
  Equiv.ofBijective prevRow (Finite.injective_iff_bijective.mp prevRow_injective)

/-- The permutation `prevPerm` sends an occupied row to its previous occupied row. -/
@[simp]
theorem prevPerm_apply (s : Occ h d) : prevPerm s = prevRow s := rfl

/-- **The occupied rows form one cycle.** Every occupied row `t` is reached from every occupied
row `s` by passing to the previous occupied row a number of times. -/
theorem prevPerm_cyclic (s t : Occ h d) :
    ∃ m : ℕ, (prevPerm : Equiv.Perm (Occ h d))^[m] s = t := by
  have key : ∀ n, ∀ s : Occ h d, ((s.1 : ℕ) + h - (t.1 : ℕ)) % h = n →
      ∃ m : ℕ, (prevPerm : Equiv.Perm (Occ h d))^[m] s = t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hn
      have hj : (s.1 : ℕ) < h := s.1.isLt
      have hi : (t.1 : ℕ) < h := t.1.isLt
      have hh : 0 < h := Fin.pos s.1
      have e1 := mod_cases (h := h) (x := (s.1 : ℕ) + h - (t.1 : ℕ)) (by omega)
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have hst : (s.1 : ℕ) = (t.1 : ℕ) := by omega
        exact ⟨0, Subtype.ext (Fin.ext hst)⟩
      · obtain ⟨hg1, hgh, -, hun⟩ := gap_spec s
        have e2 := prev_cases hj hgh
        have e0 := Nat.mod_lt ((s.1 : ℕ) + h - gap s % h) hh
        have hgn : gap s ≤ n := by
          by_contra hlt
          have h1 := hun (gap s - n) (by omega) (by omega)
          have e3 := mod_cases (h := h)
            (x := ((s.1 : ℕ) + h - gap s % h) % h + (gap s - n)) (by omega)
          have h2 : (((s.1 : ℕ) + h - gap s % h) % h + (gap s - n)) % h = (t.1 : ℕ) := by
            omega
          rw [h2] at h1
          exact absurd h1 t.2.ne'
        have e4 := mod_cases (h := h)
          (x := ((s.1 : ℕ) + h - gap s % h) % h + h - (t.1 : ℕ)) (by omega)
        obtain ⟨m, hm⟩ := ih (n - gap s) (by omega) (prevRow s) (by rw [prevRow_val]; omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, prevPerm_apply]; exact hm⟩
  exact key _ s rfl

/-! ### The coordinate `(s, 0)` of an occupied row -/

/-- The coordinate `(s, 0)` of an occupied row. -/
def top (s : Occ h d) : Coord h d := ⟨s.1, ⟨0, s.2⟩⟩

/-- Distinct occupied rows have distinct coordinates `(s, 0)`. -/
theorem top_injective : Function.Injective (top : Occ h d → Coord h d) := by
  intro s s' hss
  exact Subtype.ext (congrArg Sigma.fst hss)

/-- A coordinate is the coordinate `(s, 0)` of an occupied row exactly when its second index
is `0`. -/
theorem mem_range_top_iff (x : Coord h d) :
    x ∈ Set.range (top : Occ h d → Coord h d) ↔ (x.2 : ℕ) = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    rfl
  · intro hx
    obtain ⟨a, ⟨i, hi⟩⟩ := x
    change i = 0 at hx
    subst hx
    exact ⟨⟨a, hi⟩, rfl⟩

/-- The coordinate `(prevRow s, 0)` is the coordinate `coord` of the row
`(s + h - gap s % h) % h`, in the form used by `Tate.LeadingCoefficient`. -/
theorem top_prevRow (s : Occ h d) (hh : 0 < h)
    (hd0 : 0 < d (((s.1 : ℕ) + h - gap s % h) % h)) :
    top (prevRow s) = coord d (Nat.mod_lt _ hh) hd0 := rfl

/-- The coordinate `(s, 0)` of an occupied row is the coordinate `coord` of the row `s`. -/
theorem top_eq_coord (s : Occ h d) : top s = coord d s.1.isLt s.2 := rfl

end Tate.OccupiedRows
