import Conjectures.TriangleLogSaving.Gc06.Cost
import Conjectures.TriangleLogSaving.Gc06.Arena
import Conjectures.TriangleLogSaving.Gc06.Products
import Conjectures.TriangleLogSaving.Gc06.Street

open Finset
open scoped Classical
noncomputable section
namespace TileC

private theorem shapeInj {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (i : Fin 4) :
    Set.InjOn (enc s) (shape k i) := by
  have bd (d) (hd : d ∈ shape k i) (j) : |d j| ≤ 16 := by
    obtain ⟨ε,_,rfl⟩ := mem_image.mp hd
    unfold digit
    split_ifs <;> norm_num
  exact fun d hd e he => coords hs (bd d hd) (bd e he)

private theorem fullShape {k : ℕ} (s : Ix k → ℤ) (i : Fin 3) :
    (shape k i.castSucc).image (enc s) = full s i.castSucc := by
  have hi : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
  have eq : digit (k := k) i.castSucc = wave i.castSucc := by
    funext ε j
    simp [digit,axes,hi,wave,bit]
  rw [shape,eq,image_image]
  change univ.image (fun ε : Face k => enc s (wave i.castSucc ε)) = univ.image (tip s i.castSucc)
  simp_rw [enc_wave]

theorem imageShape {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (i : Fin 3) (f : ℤ → ℝ) :
    (∑ d ∈ shape k i.castSucc, f (enc s d)) = ∑ x ∈ full s i.castSucc, f x := by
  rw [← fullShape, sum_image (shapeInj hs _)]

private theorem negShape {k : ℕ} (s : Ix k → ℤ) (i : Fin 4)
    (z : ℤ) (hz : z ∈ (shape k i).image (enc s)) :
    -z ∈ (shape k i).image (enc s) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨-d,?_,by simp [enc,neg_mul,sum_neg_distrib]⟩
  obtain ⟨ε,_,rfl⟩ := mem_image.mp hd
  refine mem_image.mpr ⟨fun j => !(ε j),mem_univ _,?_⟩
  funext j
  by_cases hj : j ∈ axes k i <;> cases e : ε j.2 <;> simp [digit,e,hj]

private theorem markSum (L R A F : Finset ℤ) (hneg : ∀ d ∈ F, -d ∈ F)
    (hc : ∀ y ∈ L ∪ R, ∀ d ∈ F, y+d ∈ A) (t : ℤ) (f : ℤ → ℝ) :
    (∑ z ∈ A, mark F L R z * f (t-z)) =
    ∑ d ∈ F, ((∑ y ∈ L, f (t-y+d)) - ∑ y ∈ R, f (t-y+d)) := by
  have row (y : ℤ) (hy : y ∈ L ∪ R) :
      (∑ z ∈ A, ii F (z-y) * f (t-z)) = ∑ d ∈ F, f (t-y+d) := by
    simp only [ii,ite_mul,one_mul,zero_mul,← sum_filter]
    refine sum_bij (fun z _ => -(z-y)) (fun z hz => hneg _ (mem_filter.mp hz).2)
      (fun a _ b _ e => by omega) ?_ (fun z _ => by congr 1; omega)
    intro d hd
    refine ⟨y+(-d),mem_filter.mpr ⟨hc y hy _ (hneg d hd),?_⟩,by omega⟩
    simpa using hneg d hd
  simp only [mark,sig,sub_mul,sum_mul,sum_sub_distrib]
  rw [sum_comm (t := L),sum_comm (t := R),sum_comm (s := F) (t := L),
    sum_comm (s := F) (t := R)]
  exact congrArg₂ (· - ·) (sum_congr rfl (fun y hy => row y (mem_union_left _ hy)))
    (sum_congr rfl (fun y hy => row y (mem_union_right _ hy)))

theorem realTable {k N m : ℕ} {v : V k} (h : Ready N m v) :
    tableSum v 3 v.P ∧ ∀ (i : Fin 3) (W : Finset ℕ),
      (∀ x, x ∈ W ↔ x ∈ v.E ∧ v.panel i.castSucc x = 1) →
      tableSum v i.castSucc W := by
  obtain ⟨_,_,_,_,bounds,_,_,_,_,_,reach,_⟩ := street h
  have p := products h.toDry
  constructor
  · intro f
    let A := v.Z.biUnion fun y => (seed v.s).image (y+·)
    have hc (y) (hy : y ∈ v.L ∪ v.R) (d) (hd : d ∈ seed v.s) : y+d ∈ A :=
      mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hd⟩
    have sub : v.X ⊆ A := filter_subset _ _
    have cast (x) (hx : x ∈ v.X) :
        (face v.n (x+v.S) : ℤ) = v.n-v.S-x := by
      have := (bounds x hx).2
      unfold face
      omega
    have inj : Set.InjOn (fun x => face v.n (x+v.S)) v.X := by
      intro x hx y hy e
      have hx' := cast x hx
      have hy' := cast y hy
      change face v.n (x+v.S) = face v.n (y+v.S) at e
      omega
    rw [V.P, front, sum_image inj]
    refine Eq.trans ?_ ((markSum v.L v.R A (seed v.s) (negShape v.s 3) hc
      (v.n-v.S) f).trans ?_)
    · simp_rw [← p.1]
      simp only [ii,ite_mul,one_mul,zero_mul,← sum_filter]
      rw [show A.filter (fun z => z ∈ v.X) = v.X by
        ext z; rw [mem_filter]; exact and_iff_right_of_imp (fun hz => sub hz)]
      exact sum_congr rfl fun x hx => congrArg f (cast x hx)
    · rw [seed,sum_image (shapeInj h.hs 3)]
      simp [tilt]
  · intro i W hW f
    let F := full v.s i.castSucc
    let A := v.E.image fun (x : ℕ) => (v.n:ℤ)-x
    have hc (y) (hy : y ∈ v.L ∪ v.R) (d) (hd : d ∈ F) : y+d ∈ A := by
      obtain ⟨x,hx,he⟩ := reach y hy d (mem_biUnion.mpr ⟨i.castSucc,mem_univ _,hd⟩)
      exact mem_image.mpr ⟨x,hx,he.symm⟩
    have neg : ∀ d ∈ F, -d ∈ F := by
      unfold F
      rw [← fullShape]
      exact negShape _ _
    refine Eq.trans ?_ ((markSum v.L v.R A F neg hc v.n f).trans ?_)
    · have inj : Function.Injective (fun x : ℕ => (v.n:ℤ)-x) := by
        intro x y e
        dsimp only at e
        omega
      rw [show W = v.E.filter (fun x => v.panel i.castSucc x = 1) by
        ext x; rw [mem_filter,hW],sum_filter]
      unfold A
      rw [sum_image inj.injOn]
      refine sum_congr rfl fun x hx => ?_
      rw [sub_sub_cancel]
      change (if v.col i.castSucc ((v.n:ℤ)-x) = 1 then f x else 0) =
        v.col i.castSucc ((v.n:ℤ)-x) * f x
      rcases (p.2.2.1 ((v.n:ℤ)-x)).1 i with h0|h1
      · simp [h0]
      · simp [h1]
    · have hi : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
      simp only [tilt,ite_eq_right hi,sub_zero]
      exact (imageShape h.hs i (fun d =>
        (∑ y ∈ v.L, f ((v.n:ℤ)-y+d)) - ∑ y ∈ v.R, f ((v.n:ℤ)-y+d))).symm

end TileC
