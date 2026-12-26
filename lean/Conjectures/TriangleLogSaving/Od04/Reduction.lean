import Mathlib
import Conjectures.TriangleLogSaving.Od04.Balance
import Conjectures.TriangleLogSaving.Od04.Data
import Conjectures.TriangleLogSaving.Od04.Kernels
import Conjectures.TriangleLogSaving.Od04.Lemmas

/- PositiveD -/

namespace Reed
open Finset

theorem netD {b x y : ℕ} (hb : b < 3) (hx : x ∈ D) (hy : y ∈ D) (xy : x < y)
    {f : Frame} (hf : f ∈ frames b) :
    lin {x,y} (drift f) = 0 ↔ valD f x + valD f y = 262144 := by
  rw [lin_pair hx hy xy, (drift_ok hb hf).1]
  unfold drift
  have ce : valD f x + valD f y = 262144 ↔ (valD f x : ℝ) + (valD f y : ℝ) = 262144 := by
    norm_cast
  rw [ce]
  constructor <;> intro h <;> linarith

theorem positiveD {b x y : ℕ} (hb : b < 3) (hp : (x,y) ∈ pairsD)
    (cert : (frames b).all (aliveD b x y) = true) :
    resolve (row b) {x,y} := by
  obtain ⟨hx,hy,lt,sub,n⟩ := valid_pair hp
  by_contra bad
  obtain ⟨S,si,cr,m,d,pm,bm,hd,nz,ne,last⟩ :=
    geometry (size_ok b hb) (data_diff b hb) sub n bad
  obtain ⟨o,ft,lt'⟩ := bothD hb
  obtain ⟨f,hf,eq⟩ := keyFrame hb o ft lt' si cr hd nz ne
  subst S
  have test := List.all_eq_true.mp cert f hf
  have ids := (shapeD hb hf).1
  have hc := last.resolve_left (avoidD hb hx hy lt ids test pm bm)
  have mi : f.i ∈ ({f.i,f.j,f.k} : Finset ℕ) := mem_insert_self _ _
  have z := oneDirection hb si cr mi hd (drift_ok hb hf).2.1 (nz f.i mi) {x,y} hc
  have v := (netD hb hx hy lt hf).mp z
  simp [aliveD, v] at test
end Reed

/- NegativeD -/

namespace Reed
open Finset
theorem negativeD {b x y : ℕ} (hb : b < 3) (hp : (x,y) ∈ pairsD)
    {f : Frame} (hf : f ∈ frames b) (bad : breakD b x y f = true) :
    ¬ resolve (row b) {x,y} := by
  obtain ⟨hx,hy,lt,_⟩ := valid_pair hp
  obtain ⟨ids,sh⟩ := shapeD hb hf
  obtain ⟨m,pm,bm,z⟩ := failD hb hx hy lt bad ids sh
  obtain ⟨_,hd,nz⟩ := drift_ok hb hf
  refine collide pm bm hd (fun h => nz ?_) (z.imp_right (netD hb hx hy lt hf).mpr)
  exact sum_eq_zero fun i hi => by simp [h i hi]

theorem decidesD {b x y : ℕ} (hb : b < 3) (c : coveredD b = true)
    (hp : (x,y) ∈ pairsD) :
    resolve (row b) {x,y} ↔ yesD b x y = true := by
  have e : auditD b x y = true := List.all_eq_true.mp c (x,y) hp
  unfold auditD at e
  split at e
  · rename_i h
    exact iff_of_true (positiveD hb hp e) h
  · rename_i h
    split at e
    · rename_i f he
      exact iff_of_false (negativeD hb hp (List.mem_of_getElem? he) e) h
    · contradiction
end Reed
