import Conjectures.ArxivProblems.BalancedDenseHalf.Clique
import Conjectures.ArxivProblems.BalancedDenseHalf.Sample

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

def links (G : SimpleGraph (Fin n)) (X : Profile n) (F : Fin n → Fin n → ℝ) :=
  wt X fun i => wt (nb G X i) (F i)

def rect (G : SimpleGraph (Fin n)) (X : Profile n) (i j : Fin n) :=
  cross G (nb G X i) (nb G X j)

def around (G : SimpleGraph (Fin n)) (X : Profile n) (i : Fin n) :=
  cross G (nb G X i) X

def walking (G : SimpleGraph (Fin n)) (X : Profile n) :=
  links G X (fun i j => deg G X i*deg G X j)

variable {F H : Fin n → Fin n → ℝ}

theorem links_sum (G : SimpleGraph (Fin n)) (X : Profile n) (F H : Fin n → Fin n → ℝ) :
    links G X (fun i j => F i j+H i j) = links G X F+links G X H := by
  simp only [links,wt_sum]

theorem links_factor (G : SimpleGraph (Fin n)) (a : ℝ) (X : Profile n) (F : Fin n → Fin n → ℝ) :
    links G X (fun i j => a*F i j) = a*links G X F := by
  simp only [links,wt_factor]

theorem links_const (G : SimpleGraph (Fin n)) (a : ℝ) (X : Profile n) :
    links G X (fun _ _ => a) = a*(2*cost G X) := by
  simp only [links,wt_const,mass_nb,wt_factor,wt_deg,cross_self]

theorem links_flip (G : SimpleGraph (Fin n)) (X : Profile n) (F : Fin n → Fin n → ℝ) :
    links G X F = links G X (fun i j => F j i) := by
  unfold links wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [nb,G.adj_comm j i]
  split <;> ring

theorem links_mono (G : SimpleGraph (Fin n)) (hx : 0 ≤ X)
    (h : ∀ i j, 0 < X i → 0 < X j → G.Adj i j → F i j ≤ H i j) :
    links G X F ≤ links G X H := by
  refine wt_le hx fun i hi => wt_le (nb_nn G hx i) fun j hj => ?_
  exact h i j hi (mem_nb hj).2 (mem_nb hj).1

theorem links_upper (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) {c : ℝ}
    (h : ∀ i j, 0 < X i → 0 < X j → G.Adj i j → F i j ≤ c) :
    links G X F ≤ c*(2*cost G X) := by
  rw [← links_const]
  exact links_mono G hx h

theorem links_left (G : SimpleGraph (Fin n)) (X f : Profile n) :
    links G X (fun i _ => f i) = wt X (fun i => f i * deg G X i) := by
  simp only [links,wt_const,mass_nb]

theorem links_around (G : SimpleGraph (Fin n)) (X : Profile n) :
    links G X (fun i _ => around G X i) = walking G X := by
  rw [links_left]
  unfold walking links around
  simp only [wt_factor,wt_deg]
  unfold wt
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem links_formula (G : SimpleGraph (Fin n)) (X : Profile n) (F : Fin n → Fin n → ℝ) :
    links G X F = wt X (fun i => wt X fun j => if G.Adj i j then F i j else 0) := by
  unfold links wt
  refine Finset.sum_congr rfl fun i _ => congrArg (X i * ·) ?_
  exact Finset.sum_congr rfl fun j _ => by by_cases h : G.Adj i j <;> simp [nb,h]

end


noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Flag

def edge (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := if G.Adj i j then 1 else 0

theorem edge_total (G : SimpleGraph (Fin n)) (X : Profile n) :
    wt X (fun i => wt X (fun j => edge G i j)) = 2*cost G X := by
  have h := links_formula G X (fun _ _ => 1)
  rw [links_const,one_mul] at h
  exact h.symm

theorem edge_rect (G : SimpleGraph (Fin n)) (X : Profile n) (i j : Fin n) :
    wt X (fun k => wt X fun l =>
        edge G j k * (edge G k l * edge G i l)) = rect G X i j := by
  rw [rect,cross_symm,cross_eq]
  unfold wt
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h : G.Adj k l <;> by_cases hk : G.Adj j k <;> by_cases hl : G.Adj i l <;>
    simp [nb,edge,h,hk,hl]

theorem edge_factor (G : SimpleGraph (Fin n)) (X : Profile n) (F : Fin n → Fin n → ℝ) :
    wt X (fun i => wt X fun j => edge G i j * F i j) = links G X F := by
  rw [links_formula]
  refine congrArg (wt X) ?_
  funext i
  refine congrArg (wt X) ?_
  funext j
  by_cases h : G.Adj i j <;> simp [edge,h]

end Flag
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

theorem wt_right (X f : Profile n) (a : ℝ) :
    wt X (fun i => f i*a) = wt X f*a := by
  simp only [wt,Finset.sum_mul,mul_assoc]

namespace Flag

def cycle (G : SimpleGraph (Fin n)) (v : Index → Fin n) :=
  edge G (v 0) (v 1) * (edge G (v 1) (v 2) * (edge G (v 2) (v 3) * edge G (v 0) (v 3)))

def pair (G : SimpleGraph (Fin n)) (v : Index → Fin n) :=
  edge G (v 0) (v 1) * edge G (v 2) (v 3)

def single (G : SimpleGraph (Fin n)) (v : Index → Fin n) := edge G (v 0) (v 1)

theorem draw_four (X : Profile n) (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    draw X (fun v : Index → Fin n => F (v 0) (v 1) (v 2) (v 3)) =
      wt X (fun i => wt X fun j => wt X fun k => wt X fun l => F i j k l) * mass X^2 := by
  rw [draw_six]
  change wt X (fun i => wt X fun j => wt X fun k => wt X fun l =>
    wt X fun _ => wt X fun _ => F i j k l) = _
  simp only [wt_const,wt_right,pow_two,mul_assoc]

theorem count_single (G : SimpleGraph (Fin n)) (X : Profile n) :
    draw X (single G) = 2*cost G X*mass X^4 := by
  unfold single
  rw [draw_six]
  change wt X (fun i => wt X fun j => wt X fun _ => wt X fun _ =>
    wt X fun _ => wt X fun _ => edge G i j) = _
  simp only [wt_const,wt_right,edge_total]
  ring

theorem count_pair (G : SimpleGraph (Fin n)) (X : Profile n) :
    draw X (pair G) = (2*cost G X)^2*mass X^2 := by
  have h := draw_four X (fun i j k l => edge G i j * edge G k l)
  simp only [wt_factor,edge_total,wt_right] at h
  unfold pair
  rw [h]; ring

theorem count_cycle (G : SimpleGraph (Fin n)) (X : Profile n) :
    draw X (cycle G) = links G X (rect G X)*mass X^2 := by
  have h := draw_four X (fun i j k l => edge G i j *
    (edge G j k * (edge G k l * edge G i l)))
  have hg (i j : Fin n) : wt X (fun k => wt X fun l => edge G i j *
      (edge G j k * (edge G k l * edge G i l))) = edge G i j * rect G X i j := by
    rw [← edge_rect,← wt_factor]
    exact congrArg (wt X) (funext fun k => wt_factor _ _ _)
  simp_rw [hg] at h
  rw [edge_factor] at h
  exact h

end Flag
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Flag

def kernelForm (s : List (ℕ × ℕ)) (i j : ℕ) : ℝ :=
  (((s.map fun r => (r.1:ℤ) * coef r.2 i * coef r.2 j).sum : ℤ) : ℝ)

theorem kernel_add (x y : ℕ) (s : List (ℕ × ℕ)) (i j : ℕ) :
    kernelForm ((x,y)::s) i j = (x:ℝ)*(coef y i:ℝ)*(coef y j:ℝ)+kernelForm s i j := by
  simp [kernelForm]

theorem kernel_pos (X : Profile n) (f : Fin n → ℕ) (s : List (ℕ × ℕ)) :
    0 ≤ wt X (fun i => wt X fun j => kernelForm s (f i) (f j)) := by
  induction s with
  | nil => simp [kernelForm,wt]
  | cons v vs ih =>
    obtain ⟨x,y⟩ := v
    let h : Profile n := fun i => (coef y (f i) : ℝ)
    have he : wt X (fun i => wt X fun j => (x:ℝ)*h i*h j) = (x:ℝ)*(wt X h)^2 := by
      have hh (i : Fin n) :
          wt X (fun j => (x:ℝ)*h i*h j) = (wt X h*(x:ℝ))*h i := by rw [wt_factor]; ring
      simp_rw [hh]
      rw [wt_factor]
      ring
    simp only [kernel_add,wt_sum]
    refine add_nonneg ?_ ih
    change 0 ≤ wt X (fun i => wt X fun j => (x:ℝ)*h i*h j)
    rw [he]
    positivity

theorem expr_pos (X : Profile n) (t : ℕ) (f : Fin n → ℕ) :
    0 ≤ wt X (fun i => wt X fun j => (sqexpr t (f i) (f j) : ℝ)) :=
  kernel_pos X f (squares t)

def loss (B : Net) := (sqexpr (root B) (wing B 4) (wing B 5) : ℝ)

def edgeb (G : SimpleGraph (Fin n)) (i j : Fin n) := decide (G.Adj i j)

theorem atom (G : SimpleGraph (Fin n)) (v : Index → Fin n) (i j : Index) :
    sample G v i j = edgeb G (v i) (v j) := rfl

theorem loss_nonneg (hx : 0 ≤ X) (G : SimpleGraph (Fin n)) :
    0 ≤ draw X (fun v => loss (sample G v)) := by
  rw [draw_six]
  refine wt_nonneg hx fun i _ => wt_nonneg hx fun j _ => wt_nonneg hx fun k _ =>
    wt_nonneg hx fun l _ => ?_
  let t := root (sample G ![i,j,k,l,i,i])
  let f := fun u => wing (sample G ![i,j,k,l,u,u]) 4
  have h1 (v w : Fin n) : root (sample G ![i,j,k,l,v,w]) = t := by
    simp [t,root,atom]
  have h2 (v w : Fin n) : wing (sample G ![i,j,k,l,v,w]) 4 = f v := by
    simp [f,wing,atom]
  have h3 (v w : Fin n) : wing (sample G ![i,j,k,l,v,w]) 5 = f w := by
    simp [f,wing,atom]
  simp only [loss,h1,h2,h3]
  exact expr_pos X t f

end Flag
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

theorem degree_product {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d) :
    3*d^2 ≤ x*y+d^3*(x⁻¹+y⁻¹) := by
  let z := Real.sqrt (x*y)
  have hz : z^2 = x*y := Real.sq_sqrt (mul_pos hx hy).le
  have hp : 0 ≤ z := Real.sqrt_nonneg _
  have ha : 2*z ≤ x+y := by
    nlinarith only [sq_nonneg (x-y),hz,hp,hx,hy]
  have hh : 0 ≤ z*(z-d)^2*(z+2*d) := by positivity
  have ht := mul_le_mul_of_nonneg_left ha (pow_nonneg hd 3)
  field_simp
  nlinarith only [ht,hh,congrArg (fun u => u^2) hz,
    congrArg (fun u => d^2*u) hz]

theorem bound_inverse (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) :
    links G X (fun i _ => (deg G X i)⁻¹) ≤ mass X := by
  rw [links_left]
  refine le_trans (wt_upper hx (a := 1) ?_) (one_mul _).le
  intro i _
  by_cases h : deg G X i = 0
  · simp [h]
  · simp [h]

theorem walk_control (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) {d : ℝ} (hd : 0 ≤ d) :
    3*d^2*(2*cost G X) ≤ walking G X + d^3*(mass X+mass X) := by
  have hh : links G X (fun _ _ => 3*d^2) ≤
      links G X (fun i j => deg G X i*deg G X j+d^3*((deg G X i)⁻¹+(deg G X j)⁻¹)) := by
    refine links_mono G hx ?_
    intro i j hi hj hij
    have h1 : 0 < deg G X i := by
      exact Finset.sum_pos' (fun v _ => nb_nn G hx i v)
        ⟨j,Finset.mem_univ j,show 0 < nb G X i j by simp [nb,hij,hj]⟩
    have h2 : 0 < deg G X j := by
      exact Finset.sum_pos' (fun v _ => nb_nn G hx j v)
        ⟨i,Finset.mem_univ i,show 0 < nb G X j i by simp [nb,hij.symm,hi]⟩
    exact degree_product h1 h2 hd
  rw [links_const,links_sum,links_factor,links_sum,
    links_flip G X (fun _ j => (deg G X j)⁻¹)] at hh
  exact le_trans hh (add_le_add (le_refl (walking G X))
    (mul_le_mul_of_nonneg_left (add_le_add (bound_inverse G hx) (bound_inverse G hx))
      (pow_nonneg hd 3)))

theorem walk_lower (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (hp : 0 < mass X) :
    (2*cost G X)^3 ≤ mass X^2*walking G X := by
  have hh := walk_control G hx (d := 2*cost G X/mass X)
    (div_nonneg (mul_nonneg (by norm_num) (cost_nn G hx)) hp.le)
  field_simp at hh
  linarith

end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Flag

def oneIf (b : Bool) : ℝ := if b then 1 else 0

theorem one_and (b c : Bool) : oneIf (b && c) = oneIf b * oneIf c := by
  cases b <;> cases c <;> simp [oneIf]

theorem one_sample (G : SimpleGraph (Fin n)) (v : Index → Fin n) (i j : Index) :
    oneIf (sample G v i j) = edge G (v i) (v j) := by
  simp [sample,edge,oneIf]

theorem one_cast (b : Bool) (z : ℤ) :
    ((if b then z else 0 : ℤ) : ℝ) = z * oneIf b := by
  cases b <;> simp [oneIf]

theorem expand (G : SimpleGraph (Fin n)) (v : Index → Fin n) :
    (value (sample G v):ℝ) =
      7786443000*cycle G v-7617172500*pair G v+2112495840*single G v-loss (sample G v) := by
  simp only [value,Int.cast_sub,Int.cast_add,one_cast,one_and,one_sample,cycle,pair,single,
    loss,Int.cast_ofNat,mul_assoc]

theorem rectangle_avg (hx : 0 ≤ X) (ht : Tri G X) (hp : 0 < mass X) :
    (45/23*cost G X-156/575*mass X^2)*(2*cost G X) ≤ links G X (rect G X) := by
  have hh := value_average hx ht
  simp only [expand,draw_diff,draw_sum,draw_factor,count_cycle,count_single,count_pair] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [hh,loss_nonneg hx G]

end Flag
end

end BDH
