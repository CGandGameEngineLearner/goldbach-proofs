import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightPoly
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldSelmerFinite

namespace PRank
noncomputable section
open scoped Classical nonZeroDivisors
open NumberField WeierstrassCurve IsDedekindDomain
open IntegralOrbit

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) (m : ℕ)

abbrev tors := (m • AddMonoidHom.id (B E)).ker

/-- The auxiliary field M splits the torsion and characters. The larger field H
contains the roots needed for the restrictions of all Selmer cocycles to M. -/
structure SplitData (M H : IntermediateField K (L K)) [NumberField M] where
  hm : 2 ≤ m
  hMH : M ≤ H
  R : B E
  n : ℕ
  D : ℕ
  s : ℕ
  hs : 0 < s
  hn : Module.finrank ℚ M ≤ n
  hD : (discr M).natAbs ≤ D
  he : ∀ P : B E, m • P = 0 → IntegralOrbit.Fix M P
  hR : IntegralOrbit.Fix M R
  fixed : ∀ x : L K, x^m = 1 → x ∈ M
  regular : ∀ p : HeightOneSpectrum (𝓞 M), (s:𝓞 M) ∉ p.asIdeal →
    IntegralOrbit.Regular (M:=M) p (tors E m).subtype R
  roots : Roots H m n (coeffBound n m s D)

namespace SplitData
variable {E m} {M H : IntermediateField K (L K)} [NumberField M]
    [E.IsElliptic] (d : SplitData E m M H)

include d

/-- After weighting a Kummer eigenvector by a scalar in M, its m-th power
has bounded minimal polynomial. Thus all its characters are trivial over H. -/
theorem vanish (z : C E m) (σ : G K) (hσ : σ ∈ H.fixingSubgroup) : z.val σ = 0 := by
  let T := tors E m
  have ht (t : T) : m • t = 0 := Subtype.ext (show m • t.val = 0 from t.property)
  have he (t : T) : IntegralOrbit.Fix M (T.subtype t) := d.he t.val t.property
  have hm := d.hm
  have hf : Finite T := (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let : Fintype T := Fintype.ofFinite _
  let y : G K → T := fun τ => ⟨z.val τ,z.property.2 τ⟩
  have hy : Admissible (E:=E) T.subtype y :=
    ⟨z.property.1.1,z.property.1.2.1,z.property.1.2.2.2⟩
  have fixed (τ : Gal(L K/M)) (x : L K) (hx : x^m = 1) : τ x = x :=
    τ.commutes (⟨x,d.fixed x hx⟩ : M)
  have hσ' : σ ∈ M.fixingSubgroup := (M.mem_fixingSubgroup_iff _).mpr fun x hx =>
    (H.mem_fixingSubgroup_iff _).mp hσ x (d.hMH hx)
  suffices hs : y σ = 0 by exact congrArg T.subtype hs
  apply Multiplicative.ofAdd.injective
  apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative T) (M:=L K)).mp
  intro χ
  obtain ⟨a,ha,w,hw,hpow,hwχ⟩ :=
    parameter (m:=m) (by omega) ht T.subtype_injective he d.hR fixed χ y hy
  have hwH : w ∈ H := by
    refine d.roots.power (by omega) d.hs d.hn d.hD d.hMH a ?_ hpow
    intro p hp
    have hi := ha p (not_not.mpr (d.regular p hp))
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      FractionalIdeal.toAdd_valuationOfNeZero,Int.dvd_neg] at hi
    exact hi
  have hχ : valc χ (y σ) * σ w = w := hwχ (M.fixingSubgroupEquiv ⟨σ,hσ'⟩)
  rw [(H.mem_fixingSubgroup_iff σ).mp hσ _ hwH] at hχ
  rw [ofAdd_zero,map_one]
  exact Units.ext (mul_right_cancel₀ hw (hχ.trans (one_mul _).symm))


theorem fix_division (Q : B E) (hQ : ∃ P, ArithmeticFibre.inc E P = m • Q)
    (σ : G K) (hσ : σ ∈ H.fixingSubgroup) : act E σ Q = Q := by
  have hm : m • ArithmeticFibre.cob E Q = 0 := by
    rw [← map_nsmul]
    exact (ArithmeticFibre.descent E _).mpr hQ
  have localQ (V : Type) [Field V] [Algebra K V] :
      ArithmeticFibre.soluble E (ArithmeticFibre.cob E Q) V := by
    have h : ArithmeticFibre.soluble E 0 V := by
      intro ι
      exact ⟨0,fun τ ρ _ => by simp⟩
    simpa only [zero_add] using ArithmeticFibre.shift E Q h
  have hz : Z E (ArithmeticFibre.cob E Q) :=
    ⟨ArithmeticFibre.locally E Q,ArithmeticFibre.cocycle E Q,fun _ => localQ _,fun _ => localQ _⟩
  exact sub_eq_zero.mp (d.vanish ⟨ArithmeticFibre.cob E Q,hz,fun τ => congrFun hm τ⟩ σ hσ)

theorem coords_division (x y : L K)
    (h : (E.toAffine.baseChange (L K)).Nonsingular x y)
    (hQ : ∃ P, ArithmeticFibre.inc E P = m • Affine.Point.some x y h) :
    x ∈ H ∧ y ∈ H := by
  have he (σ : G K) (hσ : σ ∈ H.fixingSubgroup) : σ x = x ∧ σ y = y := by
    have he := d.fix_division _ hQ σ hσ
    rw [act,Affine.Point.map_some] at he
    exact Affine.Point.some.inj he
  rw [← InfiniteGalois.fixedField_fixingSubgroup H,
    IntermediateField.mem_fixedField_iff,IntermediateField.mem_fixedField_iff]
  exact ⟨fun σ hσ => (he σ hσ).1,fun σ hσ => (he σ hσ).2⟩

theorem lift_division (Q : B E) (hQ : ∃ P, ArithmeticFibre.inc E P = m • Q) :
    ∃ q : (E.toAffine.baseChange H).Point, Affine.Point.map (W':=E.toAffine) H.val q = Q := by
  cases Q with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    obtain ⟨hx,hy⟩ := d.coords_division x y h hQ
    let a : H := ⟨x,hx⟩
    let b : H := ⟨y,hy⟩
    have h' := (E.toAffine.baseChange_nonsingular H.val.injective a b).mp h
    exact ⟨Affine.Point.some a b h',rfl⟩

end SplitData

end
end PRank
