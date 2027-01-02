import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHaarAverage
import Conjectures.LanglandsBridges.Assembly.LiuV4.FormSpread
namespace LiuGlobalTransfer.Parabolic
open ICv Form MvPolynomial
set_option maxHeartbeats 8000000
variable {I B E : Type} [Fintype I] [DecidableEq I] [Field B] [IsAlgClosed B] [Field E]
    {S : Set (MvPolynomial (Z I) ℤ)} {H N : Subgroup (G I B)}

theorem pointBlock (ι : B →+* E) (hH : ∀ g, g ∈ H ↔ good S g)
    (closed : ClosedModel N) (sub : N ≤ H) (r : I → I → Prop) (c : G I B)
    (eq : ∀ y ∈ H, y ∈ N ↔ Block r c y) (x : G I E) (hx : good S x) :
    Point ι N x ↔ Block r (mp ι c) x := by
  classical
  constructor
  · intro hp i j hij
    apply sub_eq_zero.mp
    apply spread ι closed
      (fun {R} _ a y _ => (mp a c * y * (mp a c)⁻¹).val i j - (1 : M I R) i j) _ _ hp hp
    · intro A D _ _ f a y z
      rw [show mp (f.comp a) c = mp f (mp a c) from rfl,map_sub,← map_inv (mp f),← map_mul,← map_mul,Matrix.one_apply,Matrix.one_apply,
        apply_ite f,map_one,map_zero]
      rfl
    · intro y z
      exact sub_eq_zero.mpr ((eq y.val (sub y.property)).mp y.property i j hij)
  intro hb p hp
  by_contra ne
  let := ι.toAlgebra
  let t := eval₂Hom ι (coord x) p
  let D := insert t⁻¹ (Set.range (coord x))
  let A := Algebra.adjoin B D
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let f := A.val.toRingHom
  let a := algebraMap B A
  obtain ⟨u,hu⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self z)))
  have inj : Function.Injective f := fun _ _ h => Subtype.ext h
  have goodU : good S u := fun q hq => inj (by
    rw [evmap,show mp f u = x from hu,hx q hq,map_zero])
  obtain ⟨φ⟩ := AscDiff.point B A
  let g := φ.toRingHom
  have fg : f.comp a = ι := rfl
  have gg : g.comp a = RingHom.id B := RingHom.ext fun z => φ.commutes z
  have hg : mp g u ∈ H := (hH _).mpr (fun q hq => by rw [← evmap,goodU q hq,map_zero])
  have hc : Block r (mp a c) u := by
    intro k l h
    apply inj
    have hz := hb k l h
    rw [← show mp f u = x from hu] at hz
    change (mp f (mp a c * u * (mp a c)⁻¹)).val k l = _
    rw [map_mul,map_mul,map_inv,Matrix.one_apply,apply_ite f,map_one,map_zero]
    rw [show mp f (mp a c) = mp ι c from rfl]
    simpa only [Matrix.one_apply] using hz
  have hm := blockMap g hc
  have cg : mp g (mp a c) = c := Units.ext (Matrix.ext fun i j => φ.commutes (c.val i j))
  rw [cg] at hm
  have hh := hp _ ((eq _ hg).mpr hm)
  have z : g (eval₂Hom a (coord u) p) = 0 := by
    rw [natEv,gg]
    exact hh
  let v : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have one : eval₂Hom a (coord u) p * v = 1 := inj (by
    rw [map_mul,natEv,fg,show mp f u = x from hu,map_one]
    exact mul_inv_cancel₀ ne)
  have h1 := congrArg g one
  rw [map_mul,z,zero_mul,map_one] at h1
  exact zero_ne_one h1
#print axioms pointBlock
end LiuGlobalTransfer.Parabolic
