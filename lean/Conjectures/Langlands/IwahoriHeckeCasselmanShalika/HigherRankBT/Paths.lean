
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Cell


namespace LanglandsGroups.HigherRankBT.Hecke
open Weyl

variable {n : ℕ} {G : Type*} [Group G] {I : Subgroup G} {m : Extended n →* G}
  {w v : Extended n} {a b g : G}

theorem Cell.sandwich (h : Cell I m w g) (ha : a ∈ I) (hb : b ∈ I) :
    Cell I m w (a * g * b) := by
  obtain ⟨l,hl,r,hr,rfl⟩ := h
  exact ⟨a*l, I.mul_mem ha hl, r*b, I.mul_mem hr hb, by simp only [mul_assoc]⟩

theorem Cell.inv (h : Cell I m w g) : Cell I m w⁻¹ g⁻¹ := by
  obtain ⟨l,hl,r,hr,rfl⟩ := h
  exact ⟨r⁻¹, I.inv_mem hr, l⁻¹, I.inv_mem hl, by simp [mul_assoc]⟩

theorem cell_one : Cell I m 1 g ↔ g ∈ I := by
  constructor
  · rintro ⟨l,hl,r,hr,rfl⟩
    simpa using I.mul_mem hl hr
  · exact fun h => ⟨g,h,1,I.one_mem,by simp⟩

/-- Relative position on the actual quotient. -/
def Step (I : Subgroup G) (m : Extended n →* G) (w : Extended n) (x y : G ⧸ I) : Prop :=
  ∃ a b : G, (a : G ⧸ I) = x ∧ (b : G ⧸ I) = y ∧ Cell I m w (a⁻¹ * b)

theorem step_mk : Step I m w a b ↔ Cell I m w (a⁻¹ * b) := by
  constructor
  · rintro ⟨c,d,hc,hd,h⟩
    have e := h.sandwich (QuotientGroup.eq.mp hc.symm) (QuotientGroup.eq.mp hd)
    simpa only [mul_assoc, mul_inv_cancel_left] using e
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem step_at_one : Step I m w ((1 : G) : G ⧸ I) g ↔ Cell I m w g := by
  rw [step_mk,inv_one,one_mul]

variable {x y z : G ⧸ I}

theorem Step.rev (h : Step I m w x y) : Step I m w⁻¹ y x := by
  obtain ⟨a,b,rfl,rfl,h⟩ := h
  rw [step_mk]
  simpa using h.inv

theorem step_one : Step I m 1 x y ↔ x = y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  rw [step_mk, cell_one, QuotientGroup.eq]

theorem Step.split (h : Step I m (w * v) x z) :
    ∃ y, Step I m w x y ∧ Step I m v y z := by
  obtain ⟨a,b,rfl,rfl,l,hl,r,hr,h⟩ := h
  rw [map_mul] at h
  refine ⟨↑(a * l * m w),step_mk.mpr ⟨l,hl,1,I.one_mem,by group⟩,
    step_mk.mpr ⟨1,I.one_mem,r,hr,?_⟩⟩
  rw [inv_mul_eq_iff_eq_mul.mp h]
  group

theorem Step.comp {P : G → Prop} (h : Step I m w x y) (k : Step I m v y z)
    (C : ∀ a ∈ I, P (m w * a * m v))
    (L : ∀ {a g b : G}, a ∈ I → b ∈ I → P g → P (a * g * b)) :
    ∃ a b : G, (a : G ⧸ I) = x ∧ (b : G ⧸ I) = z ∧ P (a⁻¹ * b) := by
  obtain ⟨a,c,rfl,rfl,l,hl,r,hr,h⟩ := h
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨l',hl',r',hr',k⟩ := step_mk.mp k
  refine ⟨a,b,rfl,rfl,?_⟩
  rw [show a⁻¹ * b = a⁻¹ * c * (c⁻¹ * b) by group, h, k]
  simpa only [mul_assoc] using L hl hr' (C _ (I.mul_mem hr hl'))

theorem Step.join (h : Step I m w x y) (k : Step I m v y z)
    (C : ∀ a ∈ I, Cell I m (w*v) (m w * a * m v)) : Step I m (w*v) x z :=
  h.comp k C fun ha hb t => t.sandwich ha hb

/-- A geodesic composition has one intermediate coset over every endpoint in its
support and none elsewhere. -/
structure Reduced (I : Subgroup G) (m : Extended n →* G) (w v : Extended n) : Prop where
  join : ∀ {x y z}, Step I m w x y → Step I m v y z → Step I m (w*v) x z
  unique : ∀ {x y y' z}, Step I m w x y → Step I m v y z →
    Step I m w x y' → Step I m v y' z → y = y'

theorem Reduced.assoc {s : Extended n} (wv : Reduced I m w v)
    (wvs : Reduced I m (w*v) s) : Reduced I m w (v*s) where
  join := by
    intro x y z h k
    obtain ⟨a,p,q⟩ := k.split
    rw [← mul_assoc]
    exact wvs.join (wv.join h p) q
  unique := by
    intro x y y' z h k h' k'
    obtain ⟨a,p,q⟩ := k.split
    obtain ⟨b,r,t⟩ := k'.split
    obtain rfl := wvs.unique (wv.join h p) q (wv.join h' r) t
    exact wv.unique h p h' r

open scoped Pointwise

theorem Reduced.doubleCoset (h : Reduced I m w v) :
    DoubleCoset.doubleCoset (m w) I I * DoubleCoset.doubleCoset (m v) I I =
      DoubleCoset.doubleCoset (m (w*v)) I I := by
  ext g
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rw [← cell_iff, ← step_at_one]
    refine h.join (step_at_one.mpr ((cell_iff _ _ _ _).mpr ha)) (step_mk.mpr ?_)
    rw [inv_mul_cancel_left, cell_iff]
    exact hb
  · rw [← cell_iff, ← step_at_one]
    intro p
    obtain ⟨y,h₁,h₂⟩ := p.split
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨a,(cell_iff _ _ _ _).mp (step_at_one.mp h₁),a⁻¹*g,
      (cell_iff _ _ _ _).mp (step_mk.mp h₂),mul_inv_cancel_left _ _⟩

end LanglandsGroups.HigherRankBT.Hecke
