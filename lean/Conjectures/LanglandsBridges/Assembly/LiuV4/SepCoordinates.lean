import Conjectures.LanglandsBridges.Assembly.LiuV4.DescendModels
namespace LiuGlobalTransfer.Twisted
theorem sepCoordinates {B F : Type} [Field B] [Field F] [Algebra F B] {n : ℕ}
    (x : (Mat B n)ˣ) :
    (∀ i j, IsSeparable F (x.val i j)) ↔
    ∀ z : Bool × Fin n × Fin n,
      (if z.1 then x.val z.2.1 z.2.2 else x.inv z.2.1 z.2.2) ∈
        (separableClosure F B).toSubalgebra.toSubring := by
  let K := separableClosure F B
  let f : K →+* B := K.val.toRingHom
  constructor
  · intro h
    let y : Mat K n := Matrix.of fun i j => ⟨x.val i j,mem_separableClosure_iff.mpr (h i j)⟩
    have he : f.mapMatrix y = x.val := rfl
    have hu : IsUnit y := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      intro hz
      have hd := (Matrix.isUnit_iff_isUnit_det x.val).mp x.isUnit
      rw [← he, ← RingHom.map_det, hz, map_zero] at hd
      exact hd.ne_zero rfl
    have hx : Units.map f.mapMatrix.toMonoidHom hu.unit = x := Units.ext he
    rw [← hx]
    rintro ⟨b,i,j⟩
    cases b
    · exact (hu.unit.inv i j).property
    · exact (hu.unit.val i j).property
  · intro h i j
    exact mem_separableClosure_iff.mp (h (true,i,j))
#print axioms sepCoordinates
end LiuGlobalTransfer.Twisted
