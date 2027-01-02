import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenGroup
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Decomposition

namespace LiuGlobalTransfer.Parabolic
open ICv
set_option maxHeartbeats 3000000
variable {I B E : Type} [Fintype I] [DecidableEq I]
  [Field B] [IsAlgClosed B] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (G I B)}

def Block {R : Type} [CommRing R] (r : I → I → Prop) (c x : G I R) :=
  ∀ i j, r i j → (c * x * c⁻¹).val i j = (1 : M I R) i j

theorem blockMap {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    {r : I → I → Prop} {c x : G I R} (h : Block r c x) :
    Block r (mp f c) (mp f x) := by
  intro i j hij
  rw [← map_inv,← map_mul,← map_mul]
  change f ((c*x*c⁻¹).val i j) = _
  rw [h i j hij,Matrix.one_apply,Matrix.one_apply,apply_ite f,map_one,map_zero]

theorem spreadBlock (ι : B →+* E) (hH : ∀ g, g ∈ H ↔ good S g)
    {r s : I → I → Prop} {c d : G I B}
    (imp : ∀ x ∈ H, Block r c x → Block s d x)
    {x : G I E} (hx : good S x) (hr : Block r (mp ι c) x) : Block s (mp ι d) x := by
  classical
  intro i j hij
  apply sub_eq_zero.mp
  by_contra ne
  let := ι.toAlgebra
  let t := (mp ι d * x * (mp ι d)⁻¹).val i j - (1 : M I E) i j
  let D := insert t⁻¹ (Set.range (coord x))
  let A := Algebra.adjoin B D
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let f := A.val.toRingHom
  let a := algebraMap B A
  obtain ⟨u,hu⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self z)))
  have inj : Function.Injective f := fun _ _ h => Subtype.ext h
  have goodU : good S u := fun p hp => inj (by
    rw [evmap,show mp f u = x from hu,hx p hp,map_zero])
  obtain ⟨φ⟩ := AscDiff.point B A
  let g := φ.toRingHom
  have fg (b : G I B) : mp f (mp a b) = mp ι b := rfl
  have gg (b : G I B) : mp g (mp a b) = b := by
    apply Units.ext
    ext k l
    exact φ.commutes (b.val k l)
  have nat {R : Type} [CommRing R] (w : A →+* R) (b : G I B) (k l : I) :
      w ((mp a b * u * (mp a b)⁻¹).val k l - (1 : M I A) k l) =
      (mp w (mp a b) * mp w u * (mp w (mp a b))⁻¹).val k l - (1 : M I R) k l := by
    rw [map_sub,← map_inv (mp w),← map_mul,← map_mul,Matrix.one_apply,Matrix.one_apply,
      apply_ite w,map_one,map_zero]
    rfl
  have hc : Block r (mp a c) u := by
    intro k l h
    apply sub_eq_zero.mp
    apply inj
    rw [nat,fg,show mp f u = x from hu,hr k l h,sub_self,map_zero]
  have hc' := blockMap g hc
  rw [gg] at hc'
  have hd := imp _ ((hH _).mpr (go g goodU)) hc' i j hij
  let v : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have h1 : ((mp a d * u * (mp a d)⁻¹).val i j - (1 : M I A) i j) * v = 1 := by
    apply inj
    rw [map_mul,nat,fg,show mp f u = x from hu,map_one]
    exact mul_inv_cancel₀ ne
  have z := congrArg g h1
  rw [map_mul,nat,gg,hd,sub_self,zero_mul,map_one] at z
  exact zero_ne_one z

theorem blockIff (ι : B →+* E) (hH : ∀ g, g ∈ H ↔ good S g)
    {r s : I → I → Prop} {c d : G I B}
    (eq : ∀ x ∈ H, Block r c x ↔ Block s d x)
    {x : G I E} (hx : good S x) : Block r (mp ι c) x ↔ Block s (mp ι d) x :=
  ⟨spreadBlock ι hH (fun y hy => (eq y hy).mp) hx,
   spreadBlock ι hH (fun y hy => (eq y hy).mpr) hx⟩
end LiuGlobalTransfer.Parabolic
