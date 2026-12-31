import Conjectures.TriangleLogSaving.Eg05.Approx
import Conjectures.TriangleLogSaving.Eg05.Arc

open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L X Y R N : ℕ} [NeZero L]

def geom (t : ZMod L) (X : ℕ) (j : ℤ) := ∑ i ∈ range X, wave t (j*i)

lemma geom_neg (t : ZMod L) (X : ℕ) (j : ℤ) :
    ‖geom t X (-j)‖ = ‖geom t X j‖ := by
  have he : geom t X (-j) = conj (geom t X j) := by
    simp [geom,neg_mul,wave_neg,map_sum]
  rw [he,Complex.norm_conj]

lemma geom_triv (t : ZMod L) (X : ℕ) (j : ℤ) : ‖geom t X j‖ ≤ X := by
  exact (norm_sum_le _ _).trans (by simp)

lemma geom_far (t : ZMod L) {T : ℕ} (hT : 0 < T) (X b : ℕ) (hf : ¬ Approx.close t T b) :
    ‖geom t X b‖ ≤ T := by
  have he (j : ℕ) : wave t ((b:ℤ)*j) = Approx.wave t b ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,mul_add,mul_one,wave_add,ih,pow_succ]
      simp [wave,Approx.wave]
  simp_rw [geom,he]
  exact Approx.far X t T b hT hf

lemma close_count (t : ZMod L) (hR : 0 < R) (hy : R ≤ Y) (hN : 2*Y ≤ N)
    (hL : ∀ q, 0 < q → q ≤ R → q ∣ L)
    {T : ℕ} (ht : R*N ≤ Y*T) (hm : ¬Major R N t) :
    ((range Y).filter (Approx.close t T)).card * R ≤ 10*Y := by
  have hn : 0 < N := by omega
  have ht' : 0 < T := Nat.pos_of_mul_pos_left ((Nat.mul_pos hR hn).trans_le ht)
  obtain ⟨a,q,hq,hq',ha,hap⟩ := Approx.approximate t N hn
  have hlarge : R < q := lt_of_not_ge fun h =>
    hm (major_of_approx q a hq h (hL q hq h) hap)
  let A := (range Y).filter (Approx.close t T)
  let U := A.filter fun b => q ∣ b
  let V := A.filter fun b => ¬ q ∣ b
  have hu : U.card ≤ Y/q + 1 := by
    have h0 : U.card ≤ (range (Y/q+1)).card := by
      apply card_le_card_of_injOn fun b => b/q
      · intro b hb
        have hb' := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb'.le))
      · intro b hb c hc e
        have he := congrArg (fun i => i*q) e
        change b/q*q = c/q*q at he
        rwa [Nat.div_mul_cancel (mem_filter.mp hb).2,Nat.div_mul_cancel (mem_filter.mp hc).2] at he
    simpa using h0
  have hv : V.card*T ≤ 4*(Y+q) := by
    apply Approx.card_short_excl V t a q N T Y hq ha hap hN ht'
    intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    obtain ⟨hu,hv⟩ := mem_filter.mp h
    exact ⟨(mem_range.mp hu).le,h',hv⟩
  have h1 : U.card*R ≤ 2*Y := by
    refine (Nat.mul_le_mul_right _ hu).trans ?_
    rw [add_mul,one_mul]
    have := (Nat.mul_le_mul_left (Y/q) hlarge.le).trans (Nat.div_mul_le_self Y q)
    omega
  have h2 : V.card*R ≤ 8*Y := by
    apply Nat.le_of_mul_le_mul_right _ ht'
    rw [mul_right_comm V.card, mul_assoc 8]
    refine (Nat.mul_le_mul_right R (show V.card*T ≤ 8*N by omega)).trans ?_
    rw [mul_assoc,mul_comm N]
    exact Nat.mul_le_mul_left _ ht
  rw [← card_filter_add_card_filter_not (fun b => q ∣ b),add_mul]
  exact (Nat.add_le_add h1 h2).trans (by omega)

lemma geom_mass (t : ZMod L) (hR : 0 < R) (hy : R ≤ Y) (hN : 2*Y ≤ N)
    (hL : ∀ q, 0 < q → q ≤ R → q ∣ L)
    {T : ℕ} (ht : R*N ≤ Y*T) (hx : R*T ≤ X)
    (hm : ¬Major R N t) :
    (∑ j ∈ range Y, ‖geom t X j‖)*R ≤ 11*(X:ℝ)*Y := by
  have hn : 0 < N := by omega
  have ht' : 0 < T := Nat.pos_of_mul_pos_left ((Nat.mul_pos hR hn).trans_le ht)
  have hc := close_count t hR hy hN hL ht hm
  let C := (range Y).filter (Approx.close t T)
  have hs : ∑ j ∈ range Y, ‖geom t X j‖ ≤
      ∑ j ∈ range Y, ((T:ℝ) + if Approx.close t T j then (X:ℝ) else 0) := by
    refine sum_le_sum fun j _ => ?_
    split
    · exact (geom_triv _ _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      exact geom_far t ht' X j (by assumption)
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (R:ℝ))).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hc' : (C.card:ℝ)*R ≤ 10*Y := by exact_mod_cast hc
  have hx' : (R:ℝ)*T ≤ X := by exact_mod_cast hx
  nlinarith only [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg Y),mul_nonneg (Nat.cast_nonneg X)
      (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)]

lemma geom_row (t : ZMod L) (X : ℕ) {j : ℕ} (hj : j ∈ range Y) :
    ∑ i ∈ range Y, ‖geom t X ((i:ℤ)-j)‖ ≤ 2*∑ i ∈ range Y, ‖geom t X i‖ := by
  have hj' := mem_range.mp hj
  let S := (range Y).filter (fun i => j ≤ i)
  let T := (range Y).filter (fun i => ¬ j ≤ i)
  have hs : ∑ i ∈ S, ‖geom t X ((i:ℤ)-j)‖ ≤ ∑ i ∈ range Y, ‖geom t X i‖ := by
    let f (i : ℕ) := i-j
    have hi : Set.InjOn f ↑S := by
      intro i hi k hk h
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hk).2
      dsimp [f] at h
      omega
    calc
      _ = ∑ i ∈ S.image f, ‖geom t X i‖ := by
        rw [sum_image hi]
        exact sum_congr rfl fun i hi => by rw [show f i = i-j from rfl,Nat.cast_sub (mem_filter.mp hi).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro k hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hi).1)))
          (fun _ _ _ => norm_nonneg _)
  have ht : ∑ i ∈ T, ‖geom t X ((i:ℤ)-j)‖ ≤ ∑ i ∈ range Y, ‖geom t X i‖ := by
    let f (i : ℕ) := j-i
    have hi : Set.InjOn f ↑T := by
      intro i hi k hk h
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hk).2
      dsimp [f] at h
      omega
    calc
      _ = ∑ i ∈ T.image f, ‖geom t X i‖ := by
        rw [sum_image hi]
        refine sum_congr rfl fun i hi => ?_
        rw [show f i = j-i from rfl,Nat.cast_sub (le_of_not_ge (mem_filter.mp hi).2),
          ← geom_neg t X ((j:ℤ)-i),neg_sub]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro k hk
        obtain ⟨i,_,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr ((Nat.sub_le _ _).trans_lt hj'))
          (fun _ _ _ => norm_nonneg _)
  rw [← sum_filter_add_sum_filter_not (range Y) (fun i => j ≤ i),two_mul]
  exact add_le_add hs ht

lemma schur {ι : Type*} (S : Finset ι) (F : ι → ι → ℝ) (w : ι → ℝ) (r : ℝ)
    (hs : ∀ i j, F i j = F j i) (hf : ∀ i j, 0 ≤ F i j)
    (hm : ∀ i ∈ S, ∑ j ∈ S, F i j ≤ r) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * F i j ≤ r * ∑ i ∈ S, w i ^ 2 := by
  have ht : ∑ i ∈ S, ∑ j ∈ S, w i^2 * F i j ≤ r * ∑ i ∈ S, w i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm _ hi) (sq_nonneg _)
  have ht' : ∑ i ∈ S, ∑ j ∈ S, w j^2 * F i j ≤ r * ∑ i ∈ S, w i^2 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (fun a => w i^2 * a) (hs j i))) ht
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (r * _),mul_sum]
  apply le_trans _ (add_le_add ht ht')
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      nlinarith only [mul_nonneg (sq_nonneg (w i-w j)) (hf i j)]

lemma matrix_energy (t : ZMod L) (X Y : ℕ) (w : ℕ → ℂ) :
    ∑ i ∈ range X, ‖∑ j ∈ range Y, w j * wave t ((j:ℤ)*i)‖^2 ≤
    (2*∑ j ∈ range Y, ‖geom t X j‖)*∑ j ∈ range Y, ‖w j‖^2 := by
  let a (i j : ℕ) := (j:ℤ)*i
  have he : ((∑ i ∈ range X, ‖∑ j ∈ range Y, w j * wave t ((j:ℤ)*i)‖^2 : ℝ) : ℂ) =
      ∑ j ∈ range Y, ∑ k ∈ range Y, (conj (w j)*w k)*geom t X ((k:ℤ)-j) := by
    change ((∑ i ∈ range X, ‖poly (range Y) (a i) w t‖^2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum]
    simp_rw [poly_sq]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp [a,geom,sub_mul,mul_sum]
  rw [← Real.norm_of_nonneg (sum_nonneg fun i hi => sq_nonneg _),
    ← Complex.norm_real, he]
  refine (norm_sum_le _ _).trans ?_
  let F := fun j k : ℕ => ‖geom t X ((k:ℤ)-j)‖
  apply le_trans _ (schur (range Y) F (fun i => ‖w i‖) _
    (fun i j => by unfold F; rw [← geom_neg t X ((j:ℤ)-i),neg_sub])
    (fun _ _ => norm_nonneg _) (fun j h => geom_row t X h))
  exact sum_le_sum fun j _ => (norm_sum_le _ _).trans (by simp [F,norm_mul])

theorem matrix_minor (t : ZMod L) (hR : 0 < R) (hy : R ≤ Y) (hN : 2*Y ≤ N)
    (hL : ∀ q, 0 < q → q ≤ R → q ∣ L)
    {T : ℕ} (ht : R*N ≤ Y*T) (hx : R*T ≤ X)
    (hm : ¬Major R N t) (w : ℕ → ℂ) :
    R * ∑ i ∈ range X, ‖∑ j ∈ range Y, w j * wave t ((j:ℤ)*i)‖^2 ≤
      22*(X:ℝ)*Y*∑ j ∈ range Y, ‖w j‖^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (matrix_energy t X Y w) (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith only [geom_mass t hR hy hN hL ht hx hm]

end EG05.Fourier
end
