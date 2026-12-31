
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Determinant



namespace LanglandsGroups.HigherRankBT.BN
noncomputable section
open Matrix Weyl Hecke
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {π : R} {n : ℕ}

variable [IsFractionRing R F] (hp : Irreducible π)

/- Restriction to an intermediate subgroup containing the special linear group.
We use an embedding so that the restriction is literally on the given group. -/
variable {A : Type*} [Group A] (f : A →* GL (Fin n) F)

def B (hp : Irreducible π) (f : A →* (GL (Fin n) F)) : Subgroup A := (iw π F n hp).comap f
def M (hp : Irreducible π) (f : A →* (GL (Fin n) F)) : Subgroup A := (monomials F hp n).comap f

def liftM (hp : Irreducible π) (f : A →* (GL (Fin n) F)) : M hp f →* monomials F hp n where
  toFun x := ⟨f x.val, x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

/-- A product in one cell can be written on either side of any other representative. -/
theorem replace {w : Extended n} {g x : (GL (Fin n) F)} (hg : Cell (iw π F n hp) (mono F hp (n := n)) w g) (hx : Cell (iw π F n hp) (mono F hp (n := n)) w x) :
    ∃ a ∈ (iw π F n hp), ∃ b ∈ (iw π F n hp), g = a * x * b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hg
  obtain ⟨c,hc,d,hd,rfl⟩ := hx
  refine ⟨a*c⁻¹,((iw π F n hp)).mul_mem ha (((iw π F n hp)).inv_mem hc),d⁻¹*b,((iw π F n hp)).mul_mem (((iw π F n hp)).inv_mem hd) hb,?_⟩
  group

/- Determinant-one lifts are sufficient to move every integral unit
determinant from a Bruhat multiplier to the monomial factor. -/
variable (hs : ∀ x : GL (Fin n) F, Matrix.GeneralLinearGroup.det x = 1 → x ∈ f.range)
variable [NeZero n] in
include hs in
theorem adjust {g : (GL (Fin n) F)} (hg : g ∈ (iw π F n hp)) :
    ∃ a ∈ B hp f, ∃ u : Fin n → Rˣ, g = f a * torus F u := by
  obtain ⟨u,hu⟩ := correct hp hg
  obtain ⟨a,ha⟩ := hs (g * (torus F u)⁻¹) (by rw [map_mul,map_inv,hu,mul_inv_cancel])
  exact ⟨a,show f a ∈ (iw π F n hp) by rw [ha]; exact ((iw π F n hp)).mul_mem hg (((iw π F n hp)).inv_mem (torus_mem hp _)),
    u,by rw [ha,inv_mul_cancel_right]⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

def pr (hp : Irreducible π) (f : A →* (GL (Fin n) F)) : M hp f →* Extended n :=
  (label F hp n).comp (liftM hp f)

theorem pr_cell (x : M hp f) : Cell (iw π F n hp) (mono F hp (n := n)) (pr hp f x) (f x.val) :=
  label_cell hp (liftM hp f x)

theorem exact_kernel : (pr hp f).ker = (B hp f).comap (M hp f).subtype := by
  ext x
  exact label_one hp (liftM hp f x)

section
variable [NeZero n]
include hs in
/-- Passage from GL cells to the cells of the subgroup. The second multiplier
automatically lifts once the first multiplier is adjusted. -/
theorem restrict_cell (g : A) (x : M hp f) :
    Cell (iw π F n hp) (mono F hp (n := n)) (pr hp f x) (f g) ↔ g ∈ DoubleCoset.doubleCoset x.val (B hp f) (B hp f) := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,hg⟩ := replace hp h (pr_cell hp f x)
    obtain ⟨a',ha',u,hu⟩ := adjust hp f hs ha
    refine ⟨a',ha',(a' * x.val)⁻¹ * g,?_,(mul_inv_cancel_left _ _).symm⟩
    change f _ ∈ (iw π F n hp)
    rw [map_mul,map_inv,map_mul,hg,hu]
    have hn := normal_torus hp (show f x.val ∈ (monomials F hp n) from x.property) u
    convert ((iw π F n hp)).mul_mem hn hb using 1
    group
  · rintro ⟨a,ha,b,hb,rfl⟩
    rw [map_mul,map_mul]
    exact (pr_cell hp f x).sandwich ha hb

include hs in
theorem cover (g : A) : ∃ x : M hp f, g ∈ DoubleCoset.doubleCoset x.val (B hp f) (B hp f) := by
  obtain ⟨w,a,b,ha,hb,hg⟩ := bruhat_exists hp (f g)
  obtain ⟨l,hl,u,hu⟩ := adjust hp f hs ha
  obtain ⟨r,hr,v,hv⟩ := adjust hp f hs (((iw π F n hp)).inv_mem hb)
  have hn : l⁻¹ * g * r ∈ M hp f := by
    change f _ ∈ (monomials F hp n)
    rw [map_mul,map_mul,map_inv,hg,hu,← inv_inv b,hv]
    have H := ((monomials F hp n)).mul_mem (((monomials F hp n)).mul_mem (torus_monomial hp u) (mono_mem hp w))
      (((monomials F hp n)).inv_mem (torus_monomial hp v))
    convert H using 1
    group
  exact ⟨⟨_,hn⟩,DoubleCoset.mem_doubleCoset.mpr
    ⟨l,hl,r⁻¹,(B hp f).inv_mem hr,by simp [mul_assoc]⟩⟩

include hs in
theorem affine_le_range : affine n ≤ (pr hp f).range := by
  intro w hw
  obtain ⟨u,hu⟩ := mono_det (F := F) hp w
  rw [(mem_affine _).mp hw, neg_zero,zpow_zero,one_mul] at hu
  obtain ⟨v,hv⟩ := torus_det (n := n) (F := F) u
  obtain ⟨a,ha⟩ := hs ((torus F v)⁻¹ * (mono F hp (n := n)) w) (by
    rw [map_mul,map_inv,show (Matrix.GeneralLinearGroup.det) (torus F v) = (Matrix.GeneralLinearGroup.det) ((mono F hp (n := n)) w) from Units.ext (hv.trans hu.symm),
      inv_mul_cancel])
  have hn : a ∈ M hp f := by
    change f a ∈ (monomials F hp n)
    rw [ha]
    exact ((monomials F hp n)).mul_mem (((monomials F hp n)).inv_mem (torus_monomial hp v)) (mono_mem hp w)
  refine ⟨⟨a,hn⟩,cell_unique hp (pr_cell hp f _) ?_⟩
  exact ⟨_,((iw π F n hp)).inv_mem (torus_mem hp v),1,((iw π F n hp)).one_mem,by rw [mul_one]; exact ha⟩

theorem special_range :
    (pr hp (SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F))).range = affine n := by
  refine le_antisymm ?_ (affine_le_range hp _ (by
    intro x hx; rw [SpecialLinearGroup.range_toGL_eq_ker_det]; exact hx))
  rintro _ ⟨x,rfl⟩
  exact det_one_affine hp (pr_cell hp _ x) (SpecialLinearGroup.coeToGL_det _)

end

theorem general_range : (pr hp (MonoidHom.id (GL (Fin n) F))).range = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨x,hx⟩ := label_onto (F := F) hp w
  exact ⟨⟨x.val,x.property⟩,hx⟩

end
end LanglandsGroups.HigherRankBT.BN
