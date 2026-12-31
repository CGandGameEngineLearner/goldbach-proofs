
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Lattices in the standard rank-two disk over k⟦X⟧. The first column gives
a normalized point of the residue projective line and the second contains X. -/
noncomputable section
namespace LFInfra.GeoCorr.GL2
open PowerSeries
variable {k : Type*} [Field k]

abbrev Plane (k : Type*) [Field k] := k⟦X⟧ × k⟦X⟧
abbrev Lattice (k : Type*) [Field k] := Submodule k⟦X⟧ (Plane k)

def frame (a : Option k) : Module.End k⟦X⟧ (Plane k) where
  toFun w := match a with
    | none => (X * w.2, w.1)
    | some t => (w.1, C t * w.1 + X * w.2)
  map_add' u v := by cases a <;> ext1 <;> simp <;> ring
  map_smul' c u := by cases a <;> ext1 <;> simp <;> ring

theorem frame_injective (a : Option k) : Function.Injective (frame a) := by
  rintro ⟨u,v⟩ ⟨x,y⟩ e
  cases a with
  | none =>
    change (X * v, u) = (X * y, x) at e
    exact Prod.ext (congrArg Prod.snd e)
      (mul_left_cancel₀ X_ne_zero (congrArg Prod.fst e))
  | some t =>
    change (u, C t * u + X * v) = (x, C t * x + X * y) at e
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    exact Prod.ext rfl (mul_left_cancel₀ X_ne_zero (add_left_cancel h))

def branch (a : Option k) : Lattice k := (frame a).range

def residue (a : Option k) : Plane k →+ k where
  toFun w := match a with
    | none => constantCoeff w.1
    | some t => constantCoeff w.2 - t * constantCoeff w.1
  map_zero' := by cases a <;> simp
  map_add' u v := by cases a <;> simp; ring

theorem onto (a : Option k) : Function.Surjective (residue a) := by
  intro t
  cases a with
  | none => exact ⟨(C t,0), constantCoeff_C _⟩
  | some s => exact ⟨(0,C t), by simp [residue]⟩

theorem mem_branch (a : Option k) (w : Plane k) :
    w ∈ branch a ↔ residue a w = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    cases a <;> simp [residue, frame]
  · intro h
    cases a with
    | none =>
      obtain ⟨u, e⟩ := X_dvd_iff.mpr (show constantCoeff w.1 = 0 from h)
      exact ⟨(w.2,u), Prod.ext e.symm rfl⟩
    | some t =>
      have hz : constantCoeff (w.2 - C t * w.1) = 0 := by
        simpa [residue] using h
      obtain ⟨u, e⟩ := X_dvd_iff.mpr hz
      exact ⟨(w.1,u), Prod.ext rfl (show C t * w.1 + X * u = w.2 by
        rw [← e, add_sub_cancel])⟩

/-- Index q, with the residue field as additive quotient. -/
def quotient (a : Option k) : (Plane k ⧸ (branch a).toAddSubgroup) ≃+ k := by
  have h : (branch a).toAddSubgroup = (residue a).ker := by
    ext w
    exact mem_branch a w
  rw [h]
  exact QuotientAddGroup.quotientKerEquivOfSurjective _ (onto a)

def Primitive (w : Plane k) : Prop :=
  constantCoeff w.1 ≠ 0 ∨ constantCoeff w.2 ≠ 0

theorem line_unique {w : Plane k} (hw : Primitive w) {a b : Option k}
    (ha : w ∈ branch a) (hb : w ∈ branch b) : a = b := by
  rw [mem_branch] at ha hb
  cases a <;> cases b <;> simp [residue, sub_eq_zero] at ha hb ⊢
  · exact (hw.elim (· ha) (fun h => h (by rw [hb, ha, mul_zero]))).elim
  · exact (hw.elim (· hb) (fun h => h (by rw [ha, hb, mul_zero]))).elim
  · have hx : constantCoeff w.1 ≠ 0 := by
      intro e
      exact hw.elim (· e) (fun h => h (by rw [ha, e, mul_zero]))
    exact mul_right_cancel₀ hx (ha.symm.trans hb)

theorem projective_line (w : Plane k) (hw : Primitive w) : ∃! a, w ∈ branch a := by
  suffices ∃ a, w ∈ branch a by
    obtain ⟨a,h⟩ := this
    exact ⟨a,h,fun _ h' => line_unique hw h' h⟩
  by_cases h : constantCoeff w.1 = 0
  · exact ⟨none, (mem_branch _ _).mpr h⟩
  · refine ⟨some (constantCoeff w.2 / constantCoeff w.1), (mem_branch _ _).mpr ?_⟩
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm

theorem column (a : Option k) : Primitive (frame a (1,0)) := by
  cases a <;> simp [Primitive, frame]

theorem branch_injective : Function.Injective (branch (k := k)) := by
  intro a b h
  have ha : frame a (1,0) ∈ branch a := ⟨_, rfl⟩
  exact line_unique (column a) ha (h ▸ ha : frame a (1,0) ∈ branch b)

def scalar (r : k⟦X⟧) : Lattice k :=
  (r • (LinearMap.id : Module.End k⟦X⟧ (Plane k))).range

def Homothetic (L : Lattice k) : Prop := ∃ r : k⟦X⟧, r ≠ 0 ∧ L = scalar r

theorem scalar_imprimitive {r : k⟦X⟧} {a : Option k} (h : scalar r ≤ branch a)
    {w : Plane k} (hw : w ∈ scalar r) : ¬ Primitive w := by
  have hz : constantCoeff r = 0 := by
    cases a with
    | none =>
      have he := (mem_branch _ _).mp (h (show r • ((1,0) : Plane k) ∈ scalar r from ⟨_,rfl⟩))
      simpa [residue] using he
    | some t =>
      have he := (mem_branch _ _).mp (h (show r • ((0,1) : Plane k) ∈ scalar r from ⟨_,rfl⟩))
      simpa [residue] using he
  obtain ⟨v, rfl⟩ := hw
  simp [Primitive, hz]


theorem zero_mod_X (w : Plane k) : w ∈ scalar X ↔ ¬ Primitive w := by
  constructor
  · rintro ⟨u,rfl⟩
    simp [Primitive]
  · simp only [Primitive, not_or, not_not]
    rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx⟩ := X_dvd_iff.mpr h₁
    obtain ⟨y,hy⟩ := X_dvd_iff.mpr h₂
    exact ⟨(x,y), Prod.ext hx.symm hy.symm⟩

theorem maximal {L : Lattice k} (a : Option k) (h : branch a ≤ L) (hp : L ≠ ⊤) :
    L = branch a := by
  refine le_antisymm (fun w hw => ?_) h
  rw [mem_branch]
  by_contra hne
  apply hp
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  let t := residue a z / residue a w
  apply (L.sub_mem_iff_left (L.smul_mem (C t) hw)).mp
  apply h
  rw [mem_branch, map_sub]
  have he : residue a (C t • w) = t * residue a w := by
    cases a <;> simp [residue]; ring
  rw [he, show t * residue a w = _ from div_mul_cancel₀ _ hne, sub_self]

theorem generate {L : Lattice k} (h : scalar X ≤ L) (a : Option k) (v : Plane k)
    (hv : frame a v ∈ L) (hp : Primitive (frame a v)) : branch a ≤ L := by
  have hu : IsUnit v.1 := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    cases a <;> simp [Primitive, frame] at hp <;> grind
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv'.mp hu
  rintro _ ⟨⟨x,y⟩, rfl⟩
  apply (L.sub_mem_iff_left (L.smul_mem (x*d) hv)).mp
  apply h
  rw [← map_smul, ← map_sub, zero_mod_X]
  cases a <;> simp [Primitive, frame, mul_assoc, hd]

/-- All intermediate lattices strictly between XΛ and Λ occur exactly once. -/
theorem classify (L : Lattice k) :
    scalar X < L ∧ L < ⊤ ↔ ∃! a, L = branch a := by
  constructor
  · rintro ⟨hl,hu⟩
    obtain ⟨w,hw,hn⟩ := IsConcreteLE.exists_of_lt hl
    have hp := not_not.mp (mt (zero_mod_X w).mpr hn)
    obtain ⟨a,⟨v,rfl⟩,_⟩ := projective_line w hp
    have e := maximal a (generate hl.le a v hw hp) hu.ne
    exact ⟨a,e,fun b eb => branch_injective (eb.symm.trans e)⟩
  · rintro ⟨a,rfl,_⟩
    constructor
    · apply lt_of_le_of_ne
      · rintro _ ⟨v,rfl⟩
        rw [mem_branch]
        cases a <;> simp [residue]
      · intro e
        have hm : frame a (1,0) ∈ scalar X := by rw [e]; exact ⟨_,rfl⟩
        exact (zero_mod_X _).mp hm (column _)
    · apply lt_top_iff_ne_top.mpr
      intro e
      obtain ⟨w,hw⟩ := onto a 1
      have hz := (mem_branch a w).mp (by rw [e]; exact Submodule.mem_top)
      exact one_ne_zero (hw.symm.trans hz)

end LFInfra.GeoCorr.GL2
