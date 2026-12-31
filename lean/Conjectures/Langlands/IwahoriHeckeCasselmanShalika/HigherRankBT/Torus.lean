
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Elimination
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Descent
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Count



namespace LanglandsGroups.HigherRankBT.BN
noncomputable section
open Matrix Weyl
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {π : R} {n : ℕ}

/-- Integral diagonal units. -/
def torus (F : Type*) [Field F] [Algebra R F] : (Fin n → Rˣ) →* GL (Fin n) F where
  toFun := unitDiag F
  map_one' := Units.ext (by simp [unitDiag])
  map_mul' u v := Units.ext (by simp [unitDiag,diagonal_mul_diagonal])

theorem torus_val (u : Fin n → Rˣ) :
    (torus F u).val = diagonal fun i => (algebraMap R F) (u i).val := rfl

variable [IsFractionRing R F] (hp : Irreducible π)

theorem torus_mem (u : Fin n → Rˣ) : torus F u ∈ (iw π F n hp) :=
  unitDiag_mem hp _

theorem commute (w : Extended n) (u : Fin n → Rˣ) :
    (mono F hp (n := n)) w * torus F u = torus F (u ∘ back w) * (mono F hp (n := n)) w := by
  apply Units.ext
  ext i j
  rw [mono_left, torus_val, Units.val_mul, torus_val, diagonal_mul, mono_apply]
  simp [diagonal_apply, mul_ite, mul_comm]

/-- The full monomial subgroup, factored into the compact diagonal part and
the canonical representative of an extended Weyl element. -/
def monomials (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | ∃ w : Extended n, ∃ u : Fin n → Rˣ, g = torus F u * mono F hp w}
  one_mem' := ⟨1,1,by rw [map_one,map_one,one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨w,u,rfl⟩ ⟨v,t,rfl⟩
    refine ⟨w*v,u*(t ∘ back w),?_⟩
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (mono F hp w),commute,mul_assoc,mul_assoc]
  inv_mem' := by
    rintro _ ⟨w,u,rfl⟩
    exact ⟨w⁻¹,u⁻¹ ∘ back w⁻¹, by rw [DivisionMonoid.mul_inv_rev,← map_inv,← map_inv,commute]⟩


theorem mono_mem (w : Extended n) : (mono F hp (n := n)) w ∈ (monomials F hp n) := ⟨w,1,by rw [map_one,one_mul]⟩

theorem torus_monomial (u : Fin n → Rˣ) : torus F u ∈ (monomials F hp n) :=
  ⟨1,u,by rw [map_one,mul_one]⟩

theorem normal_torus {x : (GL (Fin n) F)} (hx : x ∈ (monomials F hp n)) (u : Fin n → Rˣ) :
    x⁻¹ * torus F u * x ∈ (iw π F n hp) := by
  have hInv := ((monomials F hp n)).inv_mem hx
  obtain ⟨w,v,e⟩ := hInv
  rw [← inv_inv x, inv_inv x⁻¹, e, DivisionMonoid.mul_inv_rev, mul_assoc (torus F v), commute,
    mul_assoc, mul_assoc, mul_inv_cancel_left, ← mul_assoc]
  exact ((iw π F n hp)).mul_mem (((iw π F n hp)).mul_mem (torus_mem hp _) (torus_mem hp _)) (((iw π F n hp)).inv_mem (torus_mem hp _))

variable [IsDomain R] [IsDiscreteValuationRing R] in
theorem monomial_iff (g : (GL (Fin n) F)) : g ∈ (monomials F hp n) ↔
    ∃ (p : Equiv.Perm (Fin n)) (x : Fin n → Fˣ),
      ∀ i j, g.val i j = if p i = j then (x i).val else 0 := by
  constructor
  · rintro ⟨w,u,rfl⟩
    refine ⟨back w,fun i => Units.mk0 ((algebraMap R F) (u i).val * (algebraMap R F) π ^ (-weight w i))
      (mul_ne_zero (mt IsFractionRing.to_map_eq_zero_iff.mp (u i).ne_zero)
        (zpow_ne_zero _ (pi_ne F hp))),?_⟩
    intro i j
    simp [torus_val,diagonal_mul,mono_apply,mul_ite]
  rintro ⟨p,x,h⟩
  choose z u hu using fun i => factor_entry hp (x i).ne_zero
  refine ⟨elem (-z) p.symm,u,Units.ext ?_⟩
  ext i j
  rw [h,Units.val_mul,torus_val,diagonal_mul,mono_apply,hu]
  change _ = (algebraMap R F) (u i).val * (if p i = j then (algebraMap R F) π ^ (- -z i) else 0)
  simp [mul_ite,mul_comm]

theorem torus_cell (w : Extended n) (u : Fin n → Rˣ) :
    Hecke.Cell (iw π F n hp) (mono F hp (n := n)) w (torus F u * (mono F hp (n := n)) w) :=
  ⟨_,torus_mem hp _,1,((iw π F n hp)).one_mem,by rw [mul_one]⟩

def select (x : (monomials F hp n)) : Extended n :=
  (show ∃ w : Extended n, ∃ u : Fin n → Rˣ, x.val = torus F u * (mono F hp (n := n)) w from x.property).choose

theorem select_spec (x : (monomials F hp n)) : ∃ u : Fin n → Rˣ, x.val = torus F u * (mono F hp (n := n)) (select hp x) :=
  (show ∃ w : Extended n, ∃ u : Fin n → Rˣ, x.val = torus F u * (mono F hp (n := n)) w from x.property).choose_spec

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The quotient homomorphism has the same labels as the Bruhat partition. -/
def label (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (n : ℕ) : monomials F hp n →* Extended n where
  toFun := select hp
  map_one' := by
    obtain ⟨u,hu⟩ := select_spec hp (1 : monomials F hp n)
    apply cell_unique hp (torus_cell (F := F) hp _ u)
    rw [← hu,Hecke.cell_one]
    exact (iw π F n hp).one_mem
  map_mul' x y := by
    obtain ⟨u,hu⟩ := select_spec hp x
    obtain ⟨v,hv⟩ := select_spec hp y
    obtain ⟨a,ha⟩ := select_spec hp (x*y)
    apply cell_unique hp (torus_cell (F := F) hp _ a)
    rw [← ha,Subgroup.coe_mul,hu,hv,mul_assoc,← mul_assoc (mono F hp _),
      commute,← mul_assoc,← mul_assoc,← map_mul, mul_assoc,← map_mul]
    exact torus_cell hp _ _

theorem label_spec (x : (monomials F hp n)) : ∃ u : Fin n → Rˣ, x.val = torus F u * (mono F hp (n := n)) (label F hp n x) :=
  (show ∃ w : Extended n, ∃ u : Fin n → Rˣ, x.val = torus F u * (mono F hp (n := n)) w from x.property).choose_spec

theorem label_cell (x : (monomials F hp n)) : Hecke.Cell (iw π F n hp) (mono F hp (n := n)) (label F hp n x) x.val := by
  obtain ⟨u,hu⟩ := label_spec hp x
  rw [hu]
  exact torus_cell hp _ _

theorem label_one (x : (monomials F hp n)) : label F hp n x = 1 ↔ x.val ∈ (iw π F n hp) := by
  constructor
  · intro h
    have e := label_cell hp x
    rwa [h, Hecke.cell_one] at e
  · exact fun h => cell_unique hp (label_cell hp x) (Hecke.cell_one.mpr h)

theorem label_onto : Function.Surjective (label F hp n) := by
  intro w
  refine ⟨⟨(mono F hp (n := n)) w, mono_mem hp w⟩,cell_unique hp (label_cell hp _) ?_⟩
  exact ⟨1,((iw π F n hp)).one_mem,1,((iw π F n hp)).one_mem,by simp⟩

end
end LanglandsGroups.HigherRankBT.BN
