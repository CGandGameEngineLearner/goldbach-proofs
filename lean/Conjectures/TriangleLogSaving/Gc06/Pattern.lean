import Conjectures.TriangleLogSaving.Gc06.Layout
import Conjectures.TriangleLogSaving.Gc06.Plenty

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

-- Generalization of our GR07 and GB04 rows.
variable {k : ℕ} {s : Ix k → ℤ} {S b : ℤ}
def spanL (S : ℤ) := 10*S.natAbs
def needs (s : Ix k → ℤ) (S b : ℤ) (O F : Finset ℤ) :=
  O.biUnion fun j => (ports s S ∪ F).image fun d => S-b+j+d
def wants (s : Ix k → ℤ) (b : ℤ) (O : Finset ℤ) :=
  O.biUnion fun j => (seed s).image fun d => b-j-d
def weak (s : Ix k → ℤ) (S b : ℤ) (O F : Finset ℤ) :=
  O.biUnion fun j => (allF s \ F).image fun d => S-b+j+d
def barr (s : Ix k → ℤ) (S b : ℤ) (O : Finset ℤ) :=
  O.biUnion fun j => ((seed s).image fun d => b+2*S-j-d) ∪
    (allF s).image fun d => b+S-j-d

structure Want (s : Ix k → ℤ) (O F : Finset ℤ) : Prop where
  orig : 0 ∈ O
  sub : O ⊆ extra s
  good : F ⊆ allF s
  choice : O = {0} ∨ F = allF s

theorem Layout.Sbit (u : Layout s S b) {x : ℤ} (hx : x ∈ seed s) : 10*|x| ≤ S :=
  u.small x (mem_union_right _ (mem_union_left _ hx))
theorem Layout.Sfull (u : Layout s S b) {x : ℤ} (hx : x ∈ allF s) : 10*|x| ≤ S :=
  u.small x (mem_union_right _ (mem_union_right _ hx))
theorem Layout.Sextra (u : Layout s S b) {x : ℤ} (hx : x ∈ extra s) : 10*|x| ≤ S :=
  u.small x (mem_union_left _ hx)
theorem Layout.Sports (u : Layout s S b) {x : ℤ} (hx : x ∈ ports s S) :
    -2*S ≤ x ∧ x ≤ 2*S ∧ x ∉ allF s := by
  have pos := u.pos
  rcases mem_union.mp hx with hx|hx <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp hx <;>
    have he := u.Sbit hd <;> rw [abs_eq_max_neg] at he <;>
    refine ⟨by omega,by omega,fun ha => ?_⟩ <;>
    have hw := u.Sfull ha <;> rw [abs_eq_max_neg] at hw <;> omega

theorem arrange (u : Layout s S b) {O F : Finset ℤ} (p : Want s O F) :
    needs s S b O F ⊆ window (spanL S) ∧ wants s b O ⊆ window (spanL S) ∧
    weak s S b O F ⊆ window (spanL S) ∧ barr s S b O ⊆ window (spanL S) ∧
    0 ∈ needs s S b O F ∧ 0 ∈ wants s b O ∧
    Disjoint (needs s S b O F) (weak s S b O F) ∧ Disjoint (barr s S b O) (wants s b O) := by
  have hb := u.Sbit u.base
  have pos := u.pos
  have big : (spanL S : ℤ) = 10*S := by simp [spanL,abs_of_pos pos]
  rw [abs_eq_max_neg] at hb
  have bb {i} (hi : i ∈ O) : 10*max i (-i) ≤ S := by
    simpa only [abs_eq_max_neg] using u.Sextra (p.sub hi)
  have bounded {d} (hd : d ∈ ports s S ∪ F) : -2*S ≤ d ∧ d ≤ 2*S := by
    rcases mem_union.mp hd with h|h
    · exact ⟨(u.Sports h).1,(u.Sports h).2.1⟩
    have := u.Sfull (p.good h)
    rw [abs_eq_max_neg] at this
    omega
  have far {x} (hx : x ∈ barr s S b O) : b+S ≤ 2*x-b := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    have := bb hi
    rcases mem_union.mp h with h|h <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    · have hw := u.Sbit hd
      rw [abs_eq_max_neg] at hw
      omega
    have hw := u.Sfull hd
    rw [abs_eq_max_neg] at hw
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have := bb hi
    have := bounded hd
    exact mem_Icc.mpr (by omega)
  · intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have := bb hi
    have hw := u.Sbit hd
    rw [abs_eq_max_neg] at hw
    exact mem_Icc.mpr (by omega)
  · intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have := bb hi
    have hw := u.Sfull (mem_sdiff.mp hd).1
    rw [abs_eq_max_neg] at hw
    exact mem_Icc.mpr (by omega)
  · intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    have := bb hi
    rcases mem_union.mp h with h|h <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    · have hw := u.Sbit hd
      rw [abs_eq_max_neg] at hw
      exact mem_Icc.mpr (by omega)
    have hw := u.Sfull hd
    rw [abs_eq_max_neg] at hw
    exact mem_Icc.mpr (by omega)
  · have e : b-S ∈ ports s S := mem_union_right _ (mem_image.mpr ⟨b,u.base,rfl⟩)
    exact mem_biUnion.mpr ⟨0,p.orig,mem_image.mpr ⟨_,mem_union_left _ e,by ring⟩⟩
  · exact mem_biUnion.mpr ⟨0,p.orig,mem_image.mpr ⟨b,u.base,by ring⟩⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,e⟩ := mem_image.mp h'
    rcases p.choice with eq|eq
    · have hij : i = j := by rw [eq,mem_singleton] at hi hj; omega
      have ed : d = a := by omega
      subst d
      exact (mem_union.mp hd).elim (fun h => (u.Sports h).2.2 (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2
    rw [eq] at ha
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have := bb hi
    have hh := far hx
    have hw := u.Sbit hd
    rw [abs_eq_max_neg] at hw
    omega
end TileC
