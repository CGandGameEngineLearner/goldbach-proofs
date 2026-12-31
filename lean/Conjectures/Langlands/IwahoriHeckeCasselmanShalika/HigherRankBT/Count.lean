
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Paths
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Simple
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma


namespace LanglandsGroups.HigherRankBT.Hecke

open Weyl

variable {n : ℕ} {G : Type*} [Group G] {I : Subgroup G} {m : Extended n →* G}
  {w v : Extended n} {i j : Fin n} {x y z : G ⧸ I}

/-- Local matrix calculations used for the global multiplication laws. -/
structure Rules (I : Subgroup G) (m : Extended n →* G) : Prop where
  unique : ∀ {w v g}, Cell I m w g → Cell I m v g → w = v
  norm : ∀ w, length w = 0 → ∀ a ∈ I, m w * a * (m w)⁻¹ ∈ I
  rise : ∀ i j, Simple i j → ∀ w, length (w * refl i j) = length w + 1 →
    ∀ a ∈ I, Cell I m (w * refl i j) (m w * a * m (refl i j))
  square : ∀ i j, Simple i j → ∀ a ∈ I, m (refl i j) * a * m (refl i j) ∈ I ∨
    Cell I m (refl i j) (m (refl i j) * a * m (refl i j))

/-- One residue field parameter in each rank-one Bruhat cell. -/
def Panels (I : Subgroup G) (m : Extended n →* G) (k : Type*) : Prop :=
  ∀ i j, Simple i j → ∃ r : k → G, (∀ a, Cell I m (refl i j) (r a)) ∧
    (∀ g, Cell I m (refl i j) g → ∃! a, (r a)⁻¹ * g ∈ I)

/-- Quotient of the double coset by right multiplication by I at the base coset. -/
abbrev Fibre (I : Subgroup G) (m : Extended n →* G) (w : Extended n) (x : G ⧸ I) :=
  {y : G ⧸ I // Step I m w x y}

theorem fibre_eq_image (w : Extended n) :
    {y : G ⧸ I | Step I m w ((1 : G) : G ⧸ I) y} =
      QuotientGroup.mk '' DoubleCoset.doubleCoset (m w) I I := by
  ext y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  constructor
  · exact fun h => ⟨a,(cell_iff _ _ _ _).mp (step_at_one.mp h),rfl⟩
  · rintro ⟨b,hb,e⟩
    change Step I m w ((1 : G) : G ⧸ I) ↑a
    rw [← e, step_at_one, cell_iff]
    exact hb

theorem Rules.eq (A : Rules I m) (h : Step I m w x y) (k : Step I m v x y) : w = v := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  exact A.unique (step_mk.mp h) (step_mk.mp k)

theorem Rules.no_loop (A : Rules I m) (s : Simple i j) (x : G ⧸ I) :
    ¬ Step I m (refl i j) x x := by
  intro p
  have e := congrArg Weyl.length (A.eq p (step_one.mpr rfl))
  rw [s.length, length_one] at e
  contradiction

theorem symm_step (s : Simple i j) (p : Step I m (refl i j) x y) :
    Step I m (refl i j) y x := by simpa only [s.inv] using p.rev

theorem Rules.two (A : Rules I m) (s : Simple i j)
    (h : Step I m (refl i j) x y) (k : Step I m (refl i j) y z) :
    x = z ∨ Step I m (refl i j) x z := by
  obtain ⟨a,b,rfl,rfl,p⟩ := h.comp k (P := fun g => g ∈ I ∨ Cell I m (refl i j) g) (A.square _ _ s) (by
    intro a g b ha hb h
    exact h.imp (fun hg => I.mul_mem (I.mul_mem ha hg) hb) (fun hg => hg.sandwich ha hb))
  rw [QuotientGroup.eq, step_mk]
  exact p

theorem Rules.asc (A : Rules I m) (s : Simple i j)
    (l : length (w * refl i j) = length w + 1) : Reduced I m w (refl i j) where
  join h k := h.join k (A.rise _ _ s _ l)
  unique := by
    intro x y y' z h k h' k'
    rcases A.two s k (symm_step s k') with e|p
    · exact e
    · have e := A.eq (h.join p (A.rise _ _ s _ l)) h'
      rw [e] at l
      omega

theorem Rules.zero (A : Rules I m) (l : length v = 0) (w : Extended n) :
    Reduced I m w v where
  join := by
    intro x y z h k
    apply h.join k
    intro a ha
    have b := A.norm v⁻¹ (by rw [length_inv,l]) a ha
    rw [map_inv, inv_inv] at b
    refine ⟨1,I.one_mem,_,b,?_⟩
    rw [map_mul]
    group
  unique := by
    intro x y y' z _ k _ k'
    apply (step_one (m := m)).mp
    rw [← mul_inv_cancel v]
    exact k.join k'.rev (by
      intro a ha
      rw [mul_inv_cancel, cell_one, map_inv]
      exact A.norm v l a ha)

theorem Rules.only (A : Rules I m) (l : length w = 0)
    (h : Step I m w x y) (k : Step I m w x z) : y = z := by
  apply (step_one (m := m)).mp
  rw [← inv_mul_cancel w]
  exact (A.zero l _).join h.rev k

/-- The Tits inclusion for simple right multiplication, with both alternatives retained. -/
theorem Rules.tits (A : Rules I m) (s : Simple i j) (h : Step I m w x y)
    (k : Step I m (refl i j) y z) : Step I m (w * refl i j) x z ∨ Step I m w x z := by
  by_cases e : 0 ≤ offset w⁻¹ i j
  · exact Or.inl ((A.asc s (s.ascend_right _ e)).join h k)
  · have l := s.descend_right w (lt_of_not_ge e)
    have f : w * refl i j * refl i j = w := by rw [mul_assoc, s.mul_self,mul_one]
    rw [← f] at h
    obtain ⟨t,p,q⟩ := h.split
    rcases A.two s q k with rfl | r
    · exact Or.inl p
    · right
      rw [← f]
      exact (A.asc s (by rw [f, l])).join p r

theorem fibre_nonempty (I : Subgroup G) (m : Extended n →* G) (w : Extended n) (x : G ⧸ I) :
    Nonempty (Fibre I m w x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨⟨↑(a*m w), step_mk.mpr ⟨1,I.one_mem,1,I.one_mem,by simp⟩⟩⟩

variable {k : Type*}

theorem Panels.bijection (P : Panels I m k) (s : Simple i j) (x : G ⧸ I) :
    Nonempty (k ≃ Fibre I m (refl i j) x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨r,hr,h⟩ := P _ _ s
  let f : k → Fibre I m (refl i j) ↑a :=
    fun u => ⟨↑(a * r u),step_mk.mpr (by rw [inv_mul_cancel_left]; exact hr _)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u v huv
    have hv := QuotientGroup.eq.mp (show (↑(a*r u) : G ⧸ I) = ↑(a*r v) from congrArg Subtype.val huv)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hv
    exact (h _ (hr v)).unique hv (by rw [inv_mul_cancel]; exact I.one_mem)
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨u,hu,_⟩ := h _ (step_mk.mp hy)
    refine ⟨u, Subtype.ext (QuotientGroup.eq.mpr ?_)⟩
    rw [mul_inv_rev,mul_assoc]
    exact hu

/-- Forgetting the intermediate coset is a bijection for reduced products. -/
theorem Reduced.product (h : Reduced I m w v) (x : G ⧸ I) :
    Nonempty ((Σ y : Fibre I m w x, Fibre I m v y.val) ≃ Fibre I m (w*v) x) := by
  let f : (Σ y : Fibre I m w x, Fibre I m v y.val) → Fibre I m (w*v) x :=
    fun p => ⟨p.2.val,h.join p.1.property p.2.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩ ⟨⟨y',hy'⟩,⟨z',hz'⟩⟩ e
    obtain rfl : z = z' := congrArg Subtype.val e
    obtain rfl := h.unique hy hz hy' hz'
    rfl
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,k⟩ := hy.split
    exact ⟨⟨⟨z,hz⟩,⟨y,k⟩⟩,rfl⟩

end LanglandsGroups.HigherRankBT.Hecke
