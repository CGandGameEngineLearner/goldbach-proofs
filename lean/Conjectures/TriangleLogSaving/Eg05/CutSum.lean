import Conjectures.TriangleLogSaving.Eg05.CutGrid

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

variable {M W : ℕ} {V : Box}

lemma grid_sum (hv : Fits V M) (W : ℕ) (F : Oct ℤ → ℝ) :
    (∑ x ∈ V.points, weight x/(W:ℝ)^8 * F (lift x)) =
    ∑ i ∈ grid M, shade V M W (readPt i) * F (readPt i) := by
  have hi : V.points.image place ⊆ grid M := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (hv x hx).place_mem
  have hu := sum_subset (f:=fun i => shade V M W (readPt i)*F (readPt i)) hi
    (fun i _ hn => by
      have hz : shade V M W (readPt i) = 0 := by
        by_contra he
        obtain ⟨x,hx,heq⟩ := shade_some he
        exact hn (mem_image.mpr ⟨x,hx,read_inj ((read_place x).trans heq)⟩)
      rw [hz,zero_mul])
  rw [←hu,sum_image place_inj.injOn]
  exact sum_congr rfl fun x hx => by rw [read_place,(hv _ hx).value hx]

def four (f g j k : ℤ → ℝ) (z : Oct ℤ) := f z.P*g z.Q*j z.Rr*k z.Sg

def quadSum (V : Box) (W : ℕ) (f g j k : ℤ → ℝ) :=
  ∑ x ∈ V.points, weight x/(W:ℝ)^8 * four f g j k (lift x)

def sideA (V : Box) (M W a c : ℕ) (j : ℤ → ℝ) (p : Shift) (y z : ℤ) :=
  atom M W V.a a * atom M W V.b z * atom M W V.c c * atom M W V.d p.2.1 *
  atom M W V.f (z+p.1) * atom M W V.h (p.2.1-y) *
  j (point a c p 0 y z).Rr

def sideB (V : Box) (M W a c : ℕ) (k : ℤ → ℝ) (p : Shift) (x z : ℤ) :=
  atom M W V.e x * atom M W V.g p.2.2 * k (point a c p x 0 z).Sg

def sideC (a c : ℕ) (g : ℤ → ℝ) (p : Shift) (x y : ℤ) := g (point a c p x y 0).Q

def slice (V : Box) (M W : ℕ) (f g j k : ℤ → ℝ) (a c : ℕ) (p : Shift) :=
  cut M (offset p) f (sideA V M W a c j p) (sideB V M W a c k p) (sideC a c g p)

lemma point_weight (f g j k : ℤ → ℝ) (a c : ℕ) (p : Shift) (x y z : ℤ) :
    shade V M W (point a c p x y z) * four f g j k (point a c p x y z) =
    sideA V M W a c j p y z * (sideB V M W a c k p x z * sideC a c g p x y *
      f (offset p+x*y*z)) := by
  rw [four,point_form]
  have hr : (point a c p x y z).Rr = (point a c p 0 y z).Rr := rfl
  have hs : (point a c p x y z).Sg = (point a c p x 0 z).Sg := rfl
  have hq : (point a c p x y z).Q = (point a c p x y 0).Q := rfl
  rw [hr,hs,hq]
  simp only [shade,sideA,sideB,sideC,point]
  ring

def normFac (M : ℕ) := ((sym M).card:ℝ)*((segment M).card:ℝ)*(sym M).card

lemma by_slices (hv : Fits V M) (W : ℕ) (f g j k : ℤ → ℝ) :
    quadSum V W f g j k =
      normFac M * ∑ a ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ p ∈ shifts M, slice V M W f g j k a c p := by
  rw [quadSum,grid_sum hv,grid]
  simp only [sum_product,readPt,point_weight,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
  rw [slice,cut,normFac,mul_assoc (↑(sym M).card * ↑(segment M).card:ℝ),
    card_mul_expect,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc,card_mul_expect,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_expect, card_mul_expect]

lemma by_one_side (h : Span M W) (V : Box) {f g j k : ℤ → ℝ}
    (hg : ∀ z, |g z| ≤ 1) (hj : ∀ z, |j z| ≤ 1) (hk : ∀ z, |k z| ≤ 1)
    (hf : (∑ u ∈ sym (M^3), oct M f u) ≤ (↑(8*M^3:ℕ):ℝ) * ((W:ℝ)^1000)⁻¹)
    (a c : ℕ) :
    (∑ p ∈ shifts M, |slice V M W f g j k a c p|) ≤ 2*(M:ℝ)^3*((W:ℝ)^100)⁻¹ := by
  refine shift_cut h (A:=sideA V M W a c j) (B:=sideB V M W a c k)
    (C:=sideC a c g) ?_ ?_ ?_ hf
  · intro p y z
    unfold sideA
    repeat' first | apply pairs | apply hj | apply atom_bound h
  · intro p x z
    unfold sideB
    exact pairs (pairs (atom_bound h _ _) (atom_bound h _ _)) (hk _)
  · exact fun _ _ _ => hg _

end EG05.Uniform
end
