import Conjectures.TriangleLogSaving.Eg05.Collect
import Conjectures.TriangleLogSaving.Eg05.BilinearMinor

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L R N X Y : ℕ} [NeZero L]

def MatrixBound (t : ZMod L) (X Y R : ℕ) :=
  ∀ u v : ℕ → ℂ,
  R * ‖∑ i ∈ range X, ∑ j ∈ range Y, u i * v j * wave t ((i:ℤ)*j)‖^2 ≤
    22*(X:ℝ)*Y*((∑ i ∈ range X, ‖u i‖^2) * ∑ j ∈ range Y, ‖v j‖^2)

lemma matrix_bound (t : ZMod L) (hR : 0 < R) (hy : R ≤ Y) (hN : 2*Y ≤ N)
    (hL : ∀ q, 0 < q → q ≤ R → q ∣ L)
    {T : ℕ} (ht : R*N ≤ Y*T) (hx : R*T ≤ X)
    (hm : ¬Major R N t) : MatrixBound t X Y R := by
  intro u v
  let f (i : ℕ) := ∑ j ∈ range Y, v j * wave t ((j:ℤ)*i)
  have he (i : ℕ) : ∑ j ∈ range Y, u i * v j * wave t ((i:ℤ)*j) = u i * f i := by
    unfold f
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_assoc,mul_comm (i:ℤ)]
  simp_rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (cs_prod (range X) u f) (by positivity))
  rw [mul_left_comm (R:ℝ), mul_left_comm (22*(X:ℝ)*Y)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact matrix_minor t hR hy hN hL ht hx hm v

variable {ι κ : Type*}

lemma MatrixBound.inject {t : ZMod L} (hm : MatrixBound t X Y R)
    (S : Finset ι) (T : Finset κ) (a : ι → ℕ) (b : κ → ℕ)
    (ha : ∀ i ∈ S, a i < X) (hb : ∀ j ∈ T, b j < Y)
    (hia : Set.InjOn a ↑S) (hib : Set.InjOn b ↑T) (u : ι → ℂ) (v : κ → ℂ) :
    R * ‖∑ i ∈ S, ∑ j ∈ T, u i * v j * wave t ((a i:ℤ)*b j)‖^2 ≤
      22*(X:ℝ)*Y*((∑ i ∈ S, ‖u i‖^2) * ∑ j ∈ T, ‖v j‖^2) := by
  have ha' : ∀ i ∈ S, a i ∈ range X := fun i hi => mem_range.mpr (ha i hi)
  have hb' : ∀ j ∈ T, b j ∈ range Y := fun j hj => mem_range.mpr (hb j hj)
  have ht := hm (collect S a u) (collect T b v)
  rw [collect_sq ha' hia, collect_sq hb' hib] at ht
  suffices he : ∑ i ∈ range X, ∑ j ∈ range Y,
      collect S a u i * collect T b v j * wave t ((i:ℤ)*j) =
      ∑ i ∈ S, ∑ j ∈ T, u i*v j*wave t ((a i:ℤ)*b j) by
    rw [he] at ht; exact ht
  have he (i : ℕ) : ∑ j ∈ range Y, collect S a u i * collect T b v j * wave t ((i:ℤ)*j) =
      collect S a u i * ∑ j ∈ T, v j * wave t ((i:ℤ)*b j) := by
    simp_rw [mul_assoc, ← mul_sum]
    rw [collect_sum hb' v (fun j => wave t ((i:ℤ)*j))]
  simp_rw [he]
  rw [collect_sum ha' u (fun i => ∑ j ∈ T, v j * wave t ((i:ℤ)*b j))]
  simp only [mul_sum,mul_assoc]

def grid (X : ℕ) := range X ×ˢ range X

def tensor (X Y : ℕ) (t s : ZMod L) (u v : ℕ × ℕ → ℂ) :=
  ∑ i ∈ grid X, ∑ j ∈ grid Y,
    u i * v j * wave t ((i.1:ℤ)*j.1) * wave s ((i.2:ℤ)*j.2)

lemma MatrixBound.tensor_bound {t : ZMod L} (hm : MatrixBound t X Y R)
    (s : ZMod L) (u v : ℕ × ℕ → ℂ) :
    R * ‖tensor X Y t s u v‖^2 ≤
      22*((X:ℝ)*Y)^2*((∑ i ∈ grid X, ‖u i‖^2) * ∑ j ∈ grid Y, ‖v j‖^2) := by
  let F (p : ℕ × ℕ) := ∑ i ∈ range X, ‖u (i,p.1)‖^2
  let G (p : ℕ × ℕ) := ∑ j ∈ range Y, ‖v (j,p.2)‖^2
  let A (p : ℕ × ℕ) := (∑ i ∈ range X, ∑ j ∈ range Y,
    u (i,p.1)*v (j,p.2)*wave t ((i:ℤ)*j)) * wave s ((p.1:ℤ)*p.2)
  have hA (p) : R * ‖A p‖^2 ≤ 22*(X:ℝ)*Y*(F p*G p) := by
    unfold A
    rw [norm_mul,norm_wave,mul_one]
    exact hm (fun i => u (i,p.1)) (fun j => v (j,p.2))
  have eA : tensor X Y t s u v = ∑ p ∈ range X ×ˢ range Y, A p := by
    simp only [tensor,grid,A,sum_product,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
  have eF : ∑ p ∈ range X ×ˢ range Y, F p = (Y:ℝ)*∑ i ∈ grid X, ‖u i‖^2 := by
    simp only [grid,F,sum_product,sum_const,card_range,nsmul_eq_mul,← mul_sum]
    congr 1
    rw [sum_comm]
  have eG : ∑ p ∈ range X ×ˢ range Y, G p = (X:ℝ)*∑ j ∈ grid Y, ‖v j‖^2 := by
    simp only [grid,G,sum_product,sum_const,card_range,nsmul_eq_mul]
    congr 1
    rw [sum_comm]
  rw [eA]
  refine (cs_mixed (range X ×ˢ range Y) (v:=A) (c:=22*(X:ℝ)*Y) (r:=(R:ℝ)) (f:=F) (g:=G) (by positivity) (by positivity)
    (fun _ _ => by unfold F; positivity) (fun _ _ => by unfold G; positivity)
    (fun p _ => hA p)).trans_eq ?_
  rw [eF,eG]
  ring

end EG05.Fourier
end
