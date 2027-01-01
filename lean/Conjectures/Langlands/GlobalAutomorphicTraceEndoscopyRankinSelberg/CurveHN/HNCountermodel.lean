
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.Rank2HN
import Mathlib.Data.Sym.Sym2


/-! Split graded lines in degrees a and b. Isomorphism classes forget the order of the
summands. A single copy of ℤ embeds even into the zero-instability locus. -/

noncomputable section
namespace LFInfra.CurveHN.Split

def lines : Lines := ⟨ℤ, id, (· ≤ ·), fun h => h⟩

/-- The two coordinate subobjects in the finite split model. -/
def coordinates (a b : ℤ) : ExactFamily lines where
  degree := a + b
  Flag := Bool
  inhabited := ⟨true⟩
  sub i := if i then a else b
  quo i := if i then b else a
  additive i := by cases i <;> simp [lines, add_comm]
  transverse i j h := by cases i <;> cases j <;> simp_all [lines]

def split (a b : ℤ) : RankTwo lines :=
  @ExactFamily.ofFinite lines (coordinates a b) (inferInstanceAs (Finite Bool))

def isoClass (a b : ℤ) : Sym2 ℤ := s(a, b)

theorem iso_iff (a b c d : ℤ) :
    isoClass a b = isoClass c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := Sym2.eq_iff

theorem degree_invariant {a b c d : ℤ} (h : isoClass a b = isoClass c d) :
    (split a b).degree = (split c d).degree := by
  change a + b = c + d
  rw [iso_iff] at h
  omega

theorem double_semistable (n : ℤ) : (split n n).Semistable := by
  intro i
  change Bool at i
  cases i <;> change 2 * n ≤ n + n <;> omega

theorem double_polygon (n : ℤ) : (split n n).polygon = (2 * n, 2 * n) := by
  rw [RankTwo.flat _ (double_semistable n)]
  change (n + n, n + n) = _
  rw [two_mul]

theorem zero_gap (n : ℤ) :
    (split n n).μMax - ((split n n).degree : ℚ) / 2 = 0 := by
  have ht : (split n n).top = (split n n).degree :=
    congrArg Prod.fst ((split n n).flat (double_semistable n))
  rw [RankTwo.μMax, ht, sub_self]

theorem unstable_example (a b : ℤ) (h : b < a) :
    (split a b).canonical = some true ∧ (split a b).polygon = (2 * a, 2 * b) := by
  have hi : (split a b).IsHN (some true) := h
  exact ⟨((split a b).canonical_iff _).mpr hi, (split a b).broken hi⟩

/-- Every nonzero matrix entry yields a map from a line quotient of the source
to a line summand of the target. This tests the abstract Hom argument on actual maps. -/
theorem matrix_vanishing {a b c d : ℤ}
    (gap : (split c d).μMax < (split a b).μMin)
    (f : Bool → Bool → ℚ)
    (filtered : ∀ i j, f i j ≠ 0 →
      (if i then a else b) ≤ (if j then c else d)) : f = 0 := by
  funext i j
  let Entry := {x : ℚ // x ≠ 0 → (if i then a else b) ≤ (if j then c else d)}
  let : Zero Entry := ⟨⟨0, fun h => (h rfl).elim⟩⟩
  have him : ∀ x : Entry, x ≠ 0 → RankTwo.ImageData (split a b) (split c d) := by
    intro x hx
    have h := x.property (fun he => hx (Subtype.ext he))
    apply RankTwo.ImageData.rankOne (!i) j
    cases i <;> cases j <;> exact h
  exact congrArg Subtype.val
    (RankTwo.hom_vanishing him gap (⟨f i j, filtered i j⟩ : Entry))

theorem distinct_doubles : Function.Injective (fun n : ℤ => isoClass n n) := by
  intro m n h
  have hd := degree_invariant h
  change m + m = n + n at hd
  omega

theorem infinitely_many_classes :
    {p | ∃ a b, (split a b).Semistable ∧ isoClass a b = p}.Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective distinct_doubles)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, n, double_semistable n, rfl⟩

theorem unbounded_center :
    {p | ∃ E : RankTwo.{0,0} lines, E.μMax - (E.degree : ℚ) / 2 ≤ 0 ∧ E.polygon = p}.Infinite := by
  have hinj : Function.Injective (fun n : ℤ => (2 * n, 2 * n)) := by
    intro m n h
    have he : 2 * m = 2 * n := congrArg Prod.fst h
    omega
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨n, rfl⟩
  exact ⟨split n n, (zero_gap n).le, double_polygon n⟩

end LFInfra.CurveHN.Split
