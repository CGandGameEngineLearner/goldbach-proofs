import Conjectures.TriangleLogSaving.Eg05.Incidence
import Conjectures.TriangleLogSaving.Eg05.Separate

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Fourier.Cloud

variable {L Q N X Y : ℕ} [NeZero L] {ι κ : Type*} {r s : ℝ}

def dot (A : Cloud ι) (h : ℤ) (t : ZMod L) (x : ℕ × ℕ → ℂ) :=
  ∑ i ∈ A.pts, A.weight h i * wave t (A.shift i) * x (A.base i)

def Factors (A : Cloud ι) (x : ℕ × ℕ → ℂ) (d : ℝ) : Prop :=
  ∃ (u v : ℕ → ℂ) (c e : ℝ), 0 ≤ c ∧ 0 ≤ e ∧ d = c*e ∧
    x = (fun p => u p.1*v p.2) ∧
    (∀ i ∈ A.pts, ‖u (A.base i).1‖ ≤ c) ∧
    (∀ i ∈ A.pts, ‖v (A.base i).2‖ ≤ e)

def Dual (A : Cloud ι) (H : Finset ℤ) (t : ZMod L) (r : ℝ) : Prop :=
  ∀ (x : ℕ × ℕ → ℂ) (d : ℝ), Factors A x d →
    ∑ h ∈ H, ‖A.dot h t x‖^2 ≤ (r*d)^2

variable {A : Cloud ι} {B : Cloud κ} {H : Finset ℤ} {t : ZMod L}

def front (A : Cloud ι) (B : Cloud κ) (t : ZMod L) (p : ℤ × ι × κ) :=
  A.weight p.1 p.2.1 * wave t (A.shift p.2.1) *
  (B.weight p.1 p.2.2 * wave t (B.shift p.2.2)) * wave t (-p.1)

lemma dual_pair (ha : A.Dual H t r) (hb : B.Dual H t s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {x y : ℕ × ℕ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hx : Factors A x 1) (hy : Factors B y d) :
    ‖∑ p ∈ H ×ˢ A.pts ×ˢ B.pts, A.front B t p * x (A.base p.2.1) * y (B.base p.2.2)‖ ≤ r*s*d := by
  have he : ∑ p ∈ H ×ˢ A.pts ×ˢ B.pts, A.front B t p * x (A.base p.2.1) * y (B.base p.2.2) =
      ∑ h ∈ H, A.dot h t x * (B.dot h t y * wave t (-h)) := by
    simp only [front,sum_product,dot,sum_mul,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (cs_prod H (fun h => A.dot h t x) (fun h => B.dot h t y * wave t (-h))).trans ?_
  simp only [norm_mul,norm_wave,mul_one]
  refine (mul_le_mul (ha x 1 hx) (hb y d hy) (by positivity)
    (sq_nonneg _)).trans_eq ?_
  ring

lemma pair_major (ha : A.Dual H t r) (hb : B.Dual H t s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : Major Q N t) (hN : 0 < N) (α β : ℤ)
    (hX : ∀ i ∈ A.pts, (A.base i).1 ≤ X ∧ (A.base i).2 ≤ X)
    (hY : ∀ i ∈ B.pts, (-α*(B.base i).1).natAbs ≤ Y ∧ (β*(B.base i).2).natAbs ≤ Y) :
    ‖∑ h ∈ H, pair A B α β h t‖ ≤ (Q * (1 + X * (8*(Y:ℝ)/N)))^2 * (r*s) := by
  let S := H ×ˢ A.pts ×ˢ B.pts
  let a (p : ℤ × ι × κ) := (A.base p.2.1).1
  let b (p : ℤ × ι × κ) := -α*(B.base p.2.2).1
  let c (p : ℤ × ι × κ) := (A.base p.2.1).2
  let e (p : ℤ × ι × κ) := β*(B.base p.2.2).2
  let f := A.front B t
  let g (p) := f p * wave t ((c p:ℤ) * e p)
  let W : ℝ := 1 + X * (8*(Y:ℝ)/N)
  have heq : ∑ h ∈ H, pair A B α β h t = ∑ p ∈ S, g p * wave t ((a p:ℤ)*b p) := by
    simp only [S,g,f,front,a,b,c,e,pair,sum_product]
    refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show incidence A B α β i j h = A.shift i + B.shift j + -h +
      (A.base i).2*(β*(B.base j).2) + (A.base i).1*(-α*(B.base j).1)
      by unfold incidence; ring]
    simp only [wave_add]
    ring
  have mem (p) (hp : p ∈ S) : p.2.1 ∈ A.pts ∧ p.2.2 ∈ B.pts :=
    mem_product.mp (mem_product.mp hp).2
  have hsep : Separated S g a b (Q*(r*s*W)) := by
    intro x y D hd hx hy
    let h (p) := f p * x (a p) * y (b p)
    have he : ∑ p ∈ S, g p*x (a p)*y (b p) =
        ∑ p ∈ S, h p*wave t ((c p:ℤ)*e p) := by
      exact sum_congr rfl fun p _ => by unfold h g; ring
    have hh : Separated S h c e (r*s*D) := by
      intro x' y' D' hd' hx' hy'
      let v (ij : ℕ × ℕ) := x ij.1*x' ij.2
      let w (ij : ℕ × ℕ) := y (-α*ij.1)*y' (β*ij.2)
      have he' : ∑ p ∈ S, h p*x' (c p)*y' (e p) =
          ∑ p ∈ S, f p*v (A.base p.2.1)*w (B.base p.2.2) := by
        exact sum_congr rfl fun p _ => by unfold h a b c e v w; ring
      rw [he',mul_assoc (r*s)]
      by_cases h0 : S.Nonempty
      · obtain ⟨p,hp⟩ := h0
        obtain ⟨hh0,hp'⟩ := mem_product.mp hp
        obtain ⟨hi,hj⟩ := mem_product.mp hp'
        refine dual_pair ha hb hr hs (by positivity) ?_ ?_
        · refine ⟨x,x',1,1,zero_le_one,zero_le_one,(one_mul _).symm,rfl,?_,?_⟩
          · exact fun i hI => hx (p.1,i,p.2.2) (mem_product.mpr ⟨hh0,mem_product.mpr ⟨hI,hj⟩⟩)
          · exact fun i hI => hx' (p.1,i,p.2.2) (mem_product.mpr ⟨hh0,mem_product.mpr ⟨hI,hj⟩⟩)
        · refine ⟨fun a => y (-α*a),fun b => y' (β*b),D,D',hd,hd',rfl,rfl,?_,?_⟩
          · exact fun j hJ => hy (p.1,p.2.1,j) (mem_product.mpr ⟨hh0,mem_product.mpr ⟨hi,hJ⟩⟩)
          · exact fun j hJ => hy' (p.1,p.2.1,j) (mem_product.mpr ⟨hh0,mem_product.mpr ⟨hi,hJ⟩⟩)
      · rw [not_nonempty_iff_eq_empty.mp h0,sum_empty,norm_zero]
        positivity
    rw [he]
    refine (separate_major hh (by positivity) ht hN
      (fun i h => (hX _ (mem _ h).1).2) (fun i h => (hY _ (mem _ h).2).2)).trans_eq ?_
    unfold W; ring
  rw [heq]
  refine (separate_major hsep (by unfold W; positivity) ht hN
    (fun i h => (hX _ (mem _ h).1).1) (fun i h => (hY _ (mem _ h).2).1)).trans_eq ?_
  unfold W; ring

end EG05.Fourier.Cloud
end
