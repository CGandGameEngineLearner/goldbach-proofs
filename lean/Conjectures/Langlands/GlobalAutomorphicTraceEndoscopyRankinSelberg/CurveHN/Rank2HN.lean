
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith


/-! A numerical exact model of rank two. The indices are saturated subobjects, i.e.
short exact sequences modulo isomorphisms of their ends. Distinct subobjects give
a nonzero composite from one line to the quotient by the other. -/

noncomputable section
namespace LFInfra.CurveHN

universe u v w

structure Lines where
  Obj : Type u
  deg : Obj → ℤ
  maps : Obj → Obj → Prop
  monotone : ∀ {A B}, maps A B → deg A ≤ deg B

/-- Numerical data of all the sequences 0 → sub i → E → quo i → 0. -/
structure ExactFamily (L : Lines.{u}) where
  degree : ℤ
  Flag : Type v
  inhabited : Nonempty Flag
  sub : Flag → L.Obj
  quo : Flag → L.Obj
  additive : ∀ i, L.deg (sub i) + L.deg (quo i) = degree
  transverse : ∀ i j, i ≠ j → L.maps (sub i) (quo j)

structure RankTwo (L : Lines.{u}) extends ExactFamily.{u,v} L where
  bounded : BddAbove (Set.range fun i => L.deg (sub i))

variable {L : Lines.{u}}

def ExactFamily.ofFinite (E : ExactFamily L) [Finite E.Flag] : RankTwo L :=
  ⟨E, Finite.bddAbove_range _⟩

namespace RankTwo

variable (E : RankTwo.{u,v} L)

def lineDeg (i : E.Flag) : ℤ := L.deg (E.sub i)

theorem maximum_exists : ∃ m, IsGreatest (Set.range E.lineDeg) m := by
  obtain ⟨i⟩ := E.inhabited
  exact Int.exists_greatest_of_bdd (P := fun z => z ∈ Set.range E.lineDeg)
    (by obtain ⟨b, hb⟩ := E.bounded; exact ⟨b, fun _ hz => hb hz⟩)
    ⟨_, i, rfl⟩ |>.imp fun _ h => ⟨h.1, fun {_} => h.2 _⟩

def maxLine : ℤ := E.maximum_exists.choose

theorem attained : ∃ i, E.lineDeg i = E.maxLine :=
  E.maximum_exists.choose_spec.1

theorem line_le (i : E.Flag) : E.lineDeg i ≤ E.maxLine :=
  E.maximum_exists.choose_spec.2 ⟨i, rfl⟩

def Semistable : Prop := ∀ i, 2 * E.lineDeg i ≤ E.degree

theorem semistable_iff : E.Semistable ↔ 2 * E.maxLine ≤ E.degree := by
  obtain ⟨i, hi⟩ := E.attained
  constructor
  · intro h
    rw [← hi]
    exact h i
  · intro h j
    have := E.line_le j
    omega

/-- The unrefined filtration has one rank-two graded piece. -/
def IsHN : Option E.Flag → Prop
  | none => E.Semistable
  | some i => L.deg (E.quo i) < E.lineDeg i

theorem destabilizes (i : E.Flag) :
    E.IsHN (some i) ↔ E.degree < 2 * E.lineDeg i := by
  change L.deg (E.quo i) < E.lineDeg i ↔ _
  have ha : E.lineDeg i + L.deg (E.quo i) = E.degree := E.additive i
  omega

theorem distinct_sum_le (i j : E.Flag) (hne : i ≠ j) :
    E.lineDeg i + E.lineDeg j ≤ E.degree := by
  have hi : E.lineDeg i ≤ L.deg (E.quo j) := L.monotone (E.transverse i j hne)
  have hj : E.lineDeg j + L.deg (E.quo j) = E.degree := E.additive j
  omega

theorem unique_destabilizer {i j : E.Flag} (hi : E.IsHN (some i))
    (hj : E.IsHN (some j)) : i = j := by
  by_contra hne
  have := E.distinct_sum_le i j hne
  rw [E.destabilizes] at hi hj
  omega

theorem unstable_filtration (hu : ¬E.Semistable) :
    ∃! i, E.IsHN (some i) := by
  obtain ⟨i, hi⟩ := E.attained
  have hd := (E.destabilizes i).mpr (by rw [E.semistable_iff] at hu; omega)
  exact ⟨i, hd, fun _ hj => E.unique_destabilizer hj hd⟩

theorem filtration : ∃! F, E.IsHN F := by
  by_cases hs : E.Semistable
  · refine ⟨none, hs, ?_⟩
    rintro (_ | i) hi
    · rfl
    · exact ((E.destabilizes i |>.mp hi).not_ge (hs i)).elim
  · obtain ⟨i, hi, hu⟩ := E.unstable_filtration hs
    refine ⟨some i, hi, ?_⟩
    rintro (_ | j) hj
    · exact (hs hj).elim
    · exact congrArg some (hu j hj)

def canonical : Option E.Flag := E.filtration.exists.choose

theorem canonical_iff (F : Option E.Flag) : E.canonical = F ↔ E.IsHN F :=
  ⟨fun h => h ▸ E.filtration.exists.choose_spec,
   fun h => E.filtration.unique E.filtration.exists.choose_spec h⟩

/-- Double the slopes to keep the semistable odd-degree case integral. -/
def top : ℤ := max E.degree (2 * E.maxLine)
def bottom : ℤ := 2 * E.degree - E.top
def polygon : ℤ × ℤ := (E.top, E.bottom)

theorem flat (h : E.Semistable) : E.polygon = (E.degree, E.degree) := by
  have ht : E.top = E.degree := max_eq_left (E.semistable_iff.mp h)
  simp [polygon, bottom, ht]
  omega

theorem broken {i : E.Flag} (hi : E.IsHN (some i)) :
    E.polygon = (2 * E.lineDeg i, 2 * L.deg (E.quo i)) := by
  obtain ⟨j, hj⟩ := E.attained
  have hdi := (E.destabilizes i).mp hi
  have hle := E.line_le i
  have hij := E.unique_destabilizer hi ((E.destabilizes j).mpr (by omega))
  have ha : E.lineDeg i + L.deg (E.quo i) = E.degree := E.additive i
  subst j
  unfold polygon bottom top
  rw [max_eq_right (by omega)]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def μMax : ℚ := E.top / (2 : ℚ)
def μMin : ℚ := E.bottom / (2 : ℚ)

theorem slopes_ordered : E.bottom ≤ E.degree ∧ E.degree ≤ E.top := by
  have : E.degree ≤ E.top := le_max_left _ _
  unfold bottom
  omega

theorem quotient_ge (i : E.Flag) : E.bottom ≤ 2 * L.deg (E.quo i) := by
  have h : 2 * E.maxLine ≤ E.top := le_max_right _ _
  have ha : E.lineDeg i + L.deg (E.quo i) = E.degree := E.additive i
  have := E.line_le i
  unfold bottom
  omega

variable {E} {F : RankTwo.{u,w} L}

/-- The generic image of a nonzero map either has rank two (use its determinant)
or has rank one (use the kernel and the saturated image). -/
inductive ImageData (E : RankTwo.{u,v} L) (F : RankTwo.{u,w} L) : Prop
  | determinant : E.degree ≤ F.degree → ImageData E F
  | rankOne (kernel : E.Flag) (image : F.Flag) :
      L.maps (E.quo kernel) (F.sub image) → ImageData E F

theorem image_slope (h : ImageData E F) : E.bottom ≤ F.top := by
  cases h with
  | determinant hd => exact E.slopes_ordered.1.trans (hd.trans F.slopes_ordered.2)
  | rankOne i j hm =>
    have h₁ := E.quotient_ge i
    have h₂ : L.deg (E.quo i) ≤ F.lineDeg j := L.monotone hm
    have h₃ := F.line_le j
    have h₄ : 2 * F.maxLine ≤ F.top := le_max_right _ _
    omega

theorem hom_vanishing {H : Type*} [Zero H] (images : ∀ f : H, f ≠ 0 → ImageData E F)
    (gap : F.μMax < E.μMin) (f : H) : f = 0 := by
  by_contra hf
  have h : (E.bottom : ℚ) ≤ F.top := by exact_mod_cast image_slope (images f hf)
  unfold μMin μMax at gap
  linarith

/-- Polygons of *all* objects with a given determinant degree and bounded gap. -/
def truncation (L : Lines.{u}) (d : ℤ) (C : ℚ) : Set (ℤ × ℤ) :=
  {p | ∃ E : RankTwo.{u,v} L, E.degree = d ∧ E.μMax - (d : ℚ) / 2 ≤ C ∧ E.polygon = p}

theorem finite_truncation (L : Lines.{u}) (d : ℤ) (C : ℚ) :
    (truncation.{u,v} L d C).Finite := by
  obtain ⟨b, hb⟩ := exists_int_ge ((d : ℚ) + 2 * C)
  apply ((Set.finite_Icc d b).image (fun t => (t, 2 * d - t))).subset
  rintro p ⟨E, hd, hC, rfl⟩
  have hu : (E.top : ℚ) ≤ b := by unfold μMax at hC; linarith
  exact ⟨E.top, ⟨hd ▸ E.slopes_ordered.2, by exact_mod_cast hu⟩,
    by simp [polygon, bottom, hd]⟩

/-- Using the maximum over lines alone gives the same finiteness assertion, even
if this maximum is strictly below the slope of the whole object. -/
theorem finite_line_truncation (L : Lines.{u}) (d : ℤ) (C : ℚ) :
    {p | ∃ E : RankTwo.{u,v} L, E.degree = d ∧
      (E.maxLine : ℚ) - (d : ℚ) / 2 ≤ C ∧ E.polygon = p}.Finite := by
  apply (finite_truncation.{u,v} L d (max 0 C)).subset
  rintro p ⟨E, hd, hC, hp⟩
  refine ⟨E, hd, ?_, hp⟩
  unfold μMax top
  rcases le_total (2 * E.maxLine) E.degree with h | h
  · rw [max_eq_left h, hd, sub_self]
    exact le_max_left _ _
  · rw [max_eq_right h]
    push_cast
    exact le_trans (by linarith : _ ≤ C) (le_max_right _ _)

end RankTwo
end LFInfra.CurveHN
