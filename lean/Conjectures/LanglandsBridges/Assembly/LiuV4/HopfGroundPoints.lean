import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfLocalEquations
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial
set_option maxHeartbeats 6000000
variable {F L : Type} [Field F] [Field L] {m : ℕ}
  [TopologicalSpace L] [IsTopologicalDivisionRing L]

theorem groundLift (e : B F →+* L) (x : U (Fin m) L)
    (hx : ∀ i, ICv.coord x i ∈ ground e) :
    ∃ y : U (Fin m) (ground e), ICv.mp (ground e).subtype y = x := by
  let f := (ground e).subtype
  let a : Matrix (Fin m) (Fin m) (ground e) :=
    Matrix.of fun i j => ⟨x.val i j,hx (true,i,j)⟩
  have he : f.mapMatrix a = x.val := rfl
  have ha : IsUnit a := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    have hd := (Matrix.isUnit_iff_isUnit_det x.val).mp x.isUnit
    rw [← he, ← RingHom.map_det,hz,map_zero] at hd
    exact hd.ne_zero rfl
  exact ⟨ha.unit,Units.ext he⟩

theorem groundCriterion {H : Subgroup (U (Fin m) (B F))}
    (e : B F →+* L) (cl : ClosedModel H) (h : DefinedOver F H)
    (g : U (Fin m) (ground e)) :
    ICv.mp (ground e).subtype g ∈ localGroup e cl ↔
    ∀ p : MvPolynomial (Index m) F, (∀ y ∈ H,eval₂ (algebraMap F (B F)) (coords y) p=0) →
      eval₂Hom (incl e) (coords g) p=0 := by
  let j := (ground e).subtype
  have ev (p : MvPolynomial (Index m) F) :
      j (eval₂Hom (incl e) (coords g) p) =
        eval₂Hom (e.comp (algebraMap F (B F))) (coords (ICv.mp j g)) p := by
    rw [MvPolynomial.map_eval₂Hom]
    have he : (fun i => j (coords g i)) = coords (ICv.mp j g) := by
      funext ⟨b,a,c⟩
      cases b <;> rfl
    rw [he]
    rfl
  constructor
  · intro hg p hp
    apply j.injective
    rw [map_zero,ev]
    exact (equations h e _).mp hg.1 p hp
  · intro hg
    refine ⟨(equations h e _).mpr ?_,?_⟩
    · intro p hp
      rw [← ev, hg p hp, map_zero]
    · rintro ⟨b,a,c⟩
      cases b
      · exact (g.inv a c).property
      · exact (g.val a c).property
#print axioms groundLift
#print axioms groundCriterion
end LiuGlobalTransfer.Hopf
