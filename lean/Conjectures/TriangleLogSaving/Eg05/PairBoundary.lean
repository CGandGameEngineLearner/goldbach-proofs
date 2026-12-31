import Conjectures.TriangleLogSaving.Eg05.Joined

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W α β L : ℕ} [NeZero L] {A B : Side}
  {w v : ℤ → Twin → ℂ} {u b : Twin → ℝ}

def badSum (A B : Side) (f : Twin → Twin → ℂ) :=
  ∑ x ∈ A.bad, ∑ y ∈ B.twins, ‖f x y‖

lemma boundary (A B : Side) (f : Twin → Twin → ℂ) :
    ‖(∑ x ∈ A.twins, ∑ y ∈ B.twins, f x y) - (∑ x ∈ A.good, ∑ y ∈ B.good, f x y)‖ ≤
      badSum A B f + badSum B A (fun y x => f x y) := by
  have split (A : Side) (g : Twin → ℂ) :
      ∑ x ∈ A.twins, g x = (∑ x ∈ A.bad, g x)+(∑ x ∈ A.good, g x) :=
    (sum_filter_add_sum_filter_not A.twins (fun x : Twin => x.1.1=x.2.1) g).symm
  have he : (∑ x ∈ A.twins, ∑ y ∈ B.twins, f x y) - (∑ x ∈ A.good, ∑ y ∈ B.good, f x y) =
      (∑ x ∈ A.bad, ∑ y ∈ B.twins, f x y) + (∑ y ∈ B.bad, ∑ x ∈ A.good, f x y) := by
    rw [split A,add_sub_assoc,← sum_sub_distrib]
    conv_rhs => rhs; rw [sum_comm]
    exact congrArg (fun z => _+z) (sum_congr rfl fun i _ => by rw [split B,add_sub_cancel_right])
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => norm_sum_le _ _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (good_subset A)
      (fun _ _ _ => norm_nonneg _))

structure Regular (A B : Side) (M W α β : ℕ) (w v : ℤ → Twin → ℂ) : Prop where
  left : ∃ u, Budget A M W w u
  right : ∃ b, Budget B M W v b
  leftDirect : badSum A B (pairVal α β w v) ≤ diagonal A B α β+(W:ℝ)^40*M^7
  rightDirect : badSum B A (pairVal α β v w) ≤ diagonal A B α β+(W:ℝ)^40*M^7

lemma full_regular (h : Valid A M W) (g : Valid B M W) (r : Span M W) (l : PairSize W α β) :
    Regular A B M W α β (A.full α β) (B.full α β) :=
  ⟨⟨_,h.full_budget r l⟩,⟨_,g.full_budget r l⟩,h.full_repeated g r l,
    (g.full_repeated h r l).trans_eq (by rw [diagonal_symm])⟩

lemma cut_repeated (h : Valid A M W) (r : Span M W) (hw : Budget A M W w (cutCap W))
    (hv : Budget B M W v b) :
    badSum A B (pairVal α β w v) ≤ (W:ℝ)^40*M^7 := by
  have hA : ∑ x ∈ A.bad, cutCap W x ≤ (W:ℝ)^20*M^3 := by
    unfold cutCap
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul (r.power (by decide)) (by exact_mod_cast h.bad_size)
      (by positivity) (by positivity)
  refine (le_trans (b:=(∑ x ∈ A.bad, cutCap W x)*∑ y ∈ B.twins, b y) ?_ ?_)
  · rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    exact sum_le_sum fun y hy => by
      rw [pairVal,norm_mul]
      exact mul_le_mul (hw.cap _ _ (bad_subset A hx)) (hv.cap _ _ hy) (norm_nonneg _)
        (hw.nonneg _)
  · exact (mul_le_mul hA hv.total (sum_nonneg fun _ _ => hv.nonneg _) (by positivity)).trans_eq
      (by ring)

lemma cut_regular {Q N : ℕ} {S : Finset (ZMod L)}
    (h : Valid A M W) (g : Valid B M W) (r : Span M W) (l : PairSize W α β)
    (z : Room M L) (c : ShortArcs M W Q N S) :
    Regular A B M W α β (A.cut α β S) (B.cut α β S) := by
  have ha := h.cut_budget r l z c
  have hb := g.cut_budget r l z c
  exact ⟨⟨_,ha⟩,⟨_,hb⟩,(cut_repeated h r ha hb).trans
    (le_add_of_nonneg_left (diagonal_nonneg _ _ _ _)),(cut_repeated g r hb ha).trans
    (le_add_of_nonneg_left (diagonal_nonneg _ _ _ _))⟩

def phaseVal (α β : ℕ) (w v : ℤ → Twin → ℂ) (t : ZMod L) (H : ℤ) (x y : Twin) :=
  w H x * v H y * wave t (joined α β x y-H)

def phaseMass (A B : Side) (α β M W : ℕ) (w v : ℤ → Twin → ℂ) (T : Finset (ZMod L)) :=
  ∑ t ∈ T, ∑ H ∈ heights M W, Cloud.pair (A.cloud α β w) (B.cloud α β v) α β H t

def phaseOff (A B : Side) (α β M W : ℕ) (w v : ℤ → Twin → ℂ) (T : Finset (ZMod L)) :=
  ∑ t ∈ T, ∑ H ∈ heights M W, Cloud.pair (A.off α β w) (B.off α β v) α β H t

lemma Budget.row_bound (_hw : Budget A M W w u) (hv : Budget B M W v b)
    (t : ZMod L) (H : ℤ) (α β : ℕ) :
    badSum A B (phaseVal α β w v t H) ≤
      (∑ x ∈ A.bad, ‖w H x‖)*((W:ℝ)^20*M^4) := by
  unfold badSum phaseVal
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  simp only [norm_mul,norm_wave,mul_one,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum fun y hy => hv.cap H y hy).trans hv.total)
    (norm_nonneg _)

lemma Budget.height_bound (hw : Budget A M W w u) (hv : Budget B M W v b)
    (r : Span M W) (t : ZMod L) (α β : ℕ) :
    ∑ H ∈ heights M W, badSum A B (phaseVal α β w v t H) ≤ 4*(W:ℝ)^42*M^9 := by
  have zero : badSum A B (phaseVal α β w v t 0) ≤ (W:ℝ)^40*M^8 := by
    refine (hw.row_bound hv t 0 α β).trans ?_
    have he : ∑ x ∈ A.bad, ‖w 0 x‖ ≤ (W:ℝ)^20*M^4 :=
      (sum_le_sum fun x hx => hw.cap 0 _ (bad_subset A hx)).trans
        ((sum_le_sum_of_subset_of_nonneg (bad_subset A) (fun x _ _ => hw.nonneg x)).trans hw.total)
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)
  have other (H) (hh : H ∈ (heights M W).erase 0) :
      badSum A B (phaseVal α β w v t H) ≤ (W:ℝ)^40*M^7 := by
    obtain ⟨hne,hh⟩ := mem_erase.mp hh
    exact (hw.row_bound hv t H α β).trans
      ((mul_le_mul_of_nonneg_right (hw.repeated H hh hne) (by positivity)).trans_eq (by ring))
  rw [← add_sum_erase _ _ (show (0:ℤ) ∈ heights M W from mem_heights.mpr (by simp))]
  refine (add_le_add zero (sum_le_sum other)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he : (((heights M W).erase 0).card:ℝ) ≤ 3*(W:ℝ)^2*M^2 := by
    exact_mod_cast (card_erase_le ..).trans (height_card r)
  have he' : (W:ℝ)^40*M^8 ≤ (W:ℝ)^42*M^9 := mul_le_mul (r.power (by decide))
    (pow_le_pow_right₀ (by exact_mod_cast r.mpos) (by decide)) (by positivity) (by positivity)
  exact (add_le_add he' (mul_le_mul_of_nonneg_right he (by positivity))).trans_eq (by ring)

lemma Regular.major_boundary (hw : Regular A B M W α β w v) (r : Span M W) (T : Finset (ZMod L)) :
    ‖phaseMass A B α β M W w v T - phaseOff A B α β M W w v T‖ ≤
      T.card*(8*(W:ℝ)^42*M^9) := by
  obtain ⟨⟨u,ha⟩,⟨b,hb⟩,_⟩ := hw
  unfold phaseMass phaseOff
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun H _ => boundary A B (phaseVal α β w v t H))).trans ?_
  have hs (H x y) : phaseVal α β w v t H x y = phaseVal α β v w t H y x := by
    rw [phaseVal,phaseVal,joined_symm,mul_comm (w H x)]
  rw [sum_add_distrib]
  conv_lhs => rhs; simp only [badSum,hs]
  exact (add_le_add (ha.height_bound hb r t α β) (hb.height_bound ha r t α β)).trans_eq (by ring)

lemma Regular.all_boundary (hw : Regular A B M W α β w v)
    (h : Valid A M W) (g : Valid B M W) (r : Span M W) (l : PairSize W α β) (z : Room M L) :
    ‖(L:ℂ)*paired A B α β w v - phaseOff A B α β M W w v (univ : Finset (ZMod L))‖ ≤
      L*(2*(diagonal A B α β + (W:ℝ)^40*M^7)) := by
  have he : phaseOff A B α β M W w v (univ : Finset (ZMod L)) =
      (L:ℂ)*∑ x ∈ A.good, ∑ y ∈ B.good, pairVal α β w v x y :=
    h.pair_orth g r l z w v _ _ (good_subset A) (good_subset B)
  rw [he,← mul_sub,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (boundary A B (pairVal α β w v)).trans ?_
  rw [two_mul]
  refine add_le_add hw.leftDirect ?_
  simpa only [badSum,pairVal_symm α β w v] using hw.rightDirect

end EG05
end
