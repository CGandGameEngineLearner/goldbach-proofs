import Conjectures.TriangleLogSaving.Eg05.ArcLift

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Fourier

variable {L X m Q N : ℕ} [NeZero L]

lemma fiber_lower {D : ℕ} (hd : 0 < D) (hL : D ∣ L) (t : ZMod L) :
    D ≤ (univ.filter fun u : ZMod L => D*u = D*t).card := by
  let b := L / D
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hL) hd
  have he : D * b = L := Nat.mul_div_cancel' hL
  let f (n : ℕ) := t+(↑(n*b) : ZMod L)
  conv_lhs => rw [← card_range D]
  apply card_le_card_of_injOn f
  · intro n _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [show f n = t+↑(n*b) from rfl,mul_add, ← Nat.cast_mul, mul_left_comm D,
      he,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  · intro n hn j hj e
    have ht (i) (hi : i ∈ range D) : i*b < L :=
      (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hb).trans_eq he
    have e' : (↑(n*b) : ZMod L) = ↑(j*b) := add_left_cancel e
    have ev := congrArg ZMod.val e'
    rw [ZMod.val_natCast_of_lt (ht n hn),ZMod.val_natCast_of_lt (ht j hj)] at ev
    exact Nat.eq_of_mul_eq_mul_right hb ev

variable {ι κ : Type*} [DecidableEq κ]

lemma sum_fibers_upper (S : Finset ι) (g : ι → κ) (f : κ → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (h : ∀ y, (S.filter (fun x => g x = y)).card ≤ m) :
    ∑ x ∈ S, f (g x) ≤ m * ∑ y ∈ S.image g, f y := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := S.image g)
    (fun x hx => mem_image_of_mem g hx), mul_sum]
  refine sum_le_sum fun y _ => ?_
  calc
    _ = ∑ _ ∈ S.filter (fun x => g x = y), f y :=
      sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h y) (hf y)

lemma sum_fibers_lower (S U : Finset ι) (g : ι → κ) (f : κ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hs : S ⊆ U)
    (h : ∀ x ∈ S, m ≤ (U.filter fun u => g u = g x).card) :
    m * ∑ y ∈ S.image g, f y ≤ ∑ x ∈ U, f (g x) := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := U.image g)
    (fun x hx => mem_image_of_mem g hx), mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (image_mono g hs)
    (fun i _ _ => sum_nonneg fun _ _ => hf _))
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  calc
    _ ≤ ((U.filter fun u => g u = g x).card:ℝ) * f (g x) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h x hx) (hf _)
    _ = _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2.symm

lemma arc_total (S : Finset (ZMod L)) (f : ZMod L → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hm : 0 < m) (hx : 0 < X) (hs : 2*(m*X)*Q^2 < N)
    (hd : m*X ∣ L) (hcop : ∀ q, 0 < q → q ≤ Q → q.Coprime X)
    (hS : ∀ u ∈ S, Major Q N u) :
    X * ∑ t ∈ S, f ((↑(m*X):ZMod L)*t) ≤ ∑ t : ZMod L, f ((↑(m*X):ZMod L)*t) := by
  let g (t : ZMod L) := (↑(m*X):ZMod L)*t
  have hc (y) : (S.filter fun x => g x = y).card ≤ m := by
    apply arc_fiber hm hx hs hcop _ (fun u hu => hS _ (mem_filter.mp hu).1)
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  apply le_trans (mul_le_mul_of_nonneg_left (sum_fibers_upper (m:=m) S g f hf hc)
    (by positivity : (0:ℝ) ≤ X))
  rw [← mul_assoc,mul_comm (X:ℝ),← Nat.cast_mul]
  exact sum_fibers_lower (m:=m*X) S univ g f hf (subset_univ _) fun t _ =>
    fiber_lower (Nat.mul_pos hm hx) hd t

theorem arc_parseval (S : Finset (ZMod L)) (T : Finset ι) (a : ι → ℤ) (w : ι → ℂ)
    (hm : 0 < m) (hx : 0 < X) (hs : 2*(m*X)*Q^2 < N)
    (hd : m*X ∣ L) (hcop : ∀ q, 0 < q → q ≤ Q → q.Coprime X)
    (hS : ∀ u ∈ S, Major Q N u) (hi : Set.InjOn a ↑T)
    (hb : ∀ i ∈ T, ∀ j ∈ T, m*X*(a i-a j).natAbs < L) :
    X * ∑ t ∈ S, ‖poly T a w ((↑(m*X):ZMod L)*t)‖^2 ≤ (L:ℝ)*∑ j ∈ T, ‖w j‖^2 := by
  refine (arc_total S (fun t => ‖poly T a w t‖^2) (by intros; positivity)
    hm hx hs hd hcop hS).trans ?_
  let b (i) : ℤ := (m*X:ℕ) * a i
  have hi' : Set.InjOn b ↑T := fun i h j h' he =>
    hi h h' (mul_left_cancel₀ (by positivity : ((m*X:ℕ) : ℤ) ≠ 0) he)
  have hb' (i) (h : i ∈ T) (j) (h' : j ∈ T) : (b i-b j).natAbs < L := by
    unfold b
    rw [← mul_sub,Int.natAbs_mul, Int.natAbs_natCast]
    exact hb i h j h'
  have hp := parseval_short T b w hi' hb'
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,
    div_eq_iff (by exact_mod_cast (NeZero.pos L).ne' : (L:ℝ) ≠ 0),mul_comm _ (L:ℝ)] at hp
  have he (t : ZMod L) : poly T a w ((↑(m*X):ZMod L)*t) = poly T b w t := by
    unfold poly b
    apply sum_congr rfl
    intro i _
    rw [← scale_wave,Int.cast_natCast]
  simp_rw [he]
  exact hp.le

end EG05.Fourier
end
