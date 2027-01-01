import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseGateWire
noncomputable section
namespace FTOD.HalfPulse.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω]

def diag (s : ℂ) (u v : I → Bool) := if u = v then Q s u else 0

def left (r : ℂ) (u : I → Bool) := ∏ i, tag r (u i)

def hop (p : Perm I) (u v : I → Bool) : ℝ := if u = v ∘ p then 1 else 0

def localOp (o : Option (Perm I)) (u v : I → Bool) : ℝ :=
  match o with
  | none => if u = v then up univ u else 0
  | some p => (hop p u v + hop p.symm u v) / 2

def kernel (o : Option (Perm I)) (s b : ℂ) (u v : I → Bool) :=
  diag s u v + b * (localOp o u v : ℂ)

lemma tied (a r : ℂ) (u v : I → Bool) :
    ties univ (fun _ => a) (fun _ => r) u v =
      if u=v then ∏ i, (if u i then a else r) else 0 := by
  by_cases h : u = v
  · subst v; simp [ties,tie]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by simp [tie,hi])

lemma left_diag (s r : ℂ) (u v : I → Bool) :
    left r u * diag s u v = ties univ (fun _ => 1+s) (fun _ => r) u v := by
  rw [tied,diag,mul_ite,mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [left,Q,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases u i <;> simp [tag]

lemma left_hop (r : ℂ) (p : Perm I) (u v : I → Bool) :
    left r u * (hop p u v : ℂ) = ties univ 1 (fun _ => r) u (v ∘ p) := by
  rw [show (1 : I → ℂ) = fun _ => 1 from rfl,tied]
  by_cases hh : u = v ∘ p <;> simp [hop,left,tag,hh]

lemma left_all (r : ℂ) (u v : I → Bool) :
    left r u * (localOp none u v : ℂ) = ties univ 1 0 u v := by
  rw [show (1 : I → ℂ) = fun _ => 1 from rfl,show (0 : I → ℂ) = fun _ => 0 from rfl,tied]
  by_cases h : ∀ i, u i = true
  · by_cases hh : v = u <;> simp [localOp,left,up,h,tag,hh,Ne.symm]
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hz : (∏ i, if u i then (1:ℂ) else 0) = 0 :=
    prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp [localOp,up,h,hz]

def atZero (f : Ω → ℂ) (u v : Ω → I → Bool) :=
  ∑ w, f w * wires univ 0 0 (u w) (v w)

lemma hop_bound {f : Ω → ℂ} {u v : Ω → I → Bool}
    (h : Free univ f u v) (p : Perm I) {r : ℂ} (hr : ‖r‖ < 1) :
    ‖∑ w, f w * (left r (u w) * (hop p (u w) (v w) : ℂ))‖ ≤
    2^Fintype.card I * ‖atZero f u v‖ := by
  simp only [left_hop]
  have h' := (tie_bound univ f u (fun w => v w ∘ p) (free_permute p h)
    1 (fun _ => r) (fun _ => by simpa using hr)).2
  simp only [Pi.one_apply,norm_one,prod_const,card_univ,wires_permute,
    show (0:I → ℂ) ∘ p.symm = 0 from rfl] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+‖r‖ ≤ 2 by linarith) _) (norm_nonneg _))

lemma local_bound {f : Ω → ℂ} {u v : Ω → I → Bool}
    (h : Free univ f u v) (o : Option (Perm I)) {r : ℂ} (hr : ‖r‖ < 1) :
    ‖∑ w, f w * (left r (u w) * (localOp o (u w) (v w) : ℂ))‖ ≤
    2^Fintype.card I * ‖atZero f u v‖ := by
  cases o with
  | none =>
    simp only [left_all]
    have h' := (tie_bound univ f u v h 1 0 (fun _ => by simp)).2
    simp only [Pi.one_apply,Pi.zero_apply,norm_one,norm_zero,add_zero,prod_const_one,one_mul] at h'
    exact h'.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  | some p =>
    simp only [localOp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add,
      ← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,norm_div,Complex.norm_ofNat]
    have h1 := hop_bound h p hr
    have h2 := hop_bound h p.symm hr
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))

def Allowed (I : Type) [Fintype I] (s b : ℂ) : Prop :=
  (s = 0 ∧ b = 0) ∨ (0 < s.re ∧ ‖s‖ ≤ 1 ∧ ‖b‖ ≤ (s.re/8)^Fintype.card I)

lemma local_ne [Nonempty I] {f : Ω → ℂ} {u v : Ω → I → Bool}
    (h : Free univ f u v) (o : Option (Perm I)) {r : ℂ} (hr : ‖r‖ < 1)
    {s b : ℂ} (ha : Allowed I s b) :
    (∑ w, f w * (left r (u w) * kernel o s b (u w) (v w))) ≠ 0 := by
  have hs : 0 ≤ s.re := ha.elim (fun z => by simp [z.1]) (fun z => z.1.le)
  have h1 := Complex.re_le_norm (1+s)
  rw [Complex.add_re, Complex.one_re] at h1
  have hd : ‖r‖ < ‖1+s‖ := by linarith
  have hlt : ‖b‖ * 2^Fintype.card I < (‖1+s‖-‖r‖)^Fintype.card I := by
    rcases ha with ⟨_,rfl⟩ | ⟨h0,_,hz⟩
    · rw [norm_zero,zero_mul]
      exact pow_pos (sub_pos.mpr hd) _
    · refine (mul_le_mul_of_nonneg_right hz (by positivity : (0:ℝ) ≤ 2^Fintype.card I)).trans_lt ?_
      rw [← mul_pow]
      apply pow_lt_pow_left₀ (by linarith) (by positivity)
      exact Fintype.card_ne_zero
  have h0 : Lee.Small (0 : I → ℂ) := fun _ => by simp
  have hp : 0 < ‖atZero f u v‖ := norm_pos_iff.mpr (h _ _ h0 h0)
  have h2 := (tie_bound univ f u v h (fun _ => 1+s) (fun _ => r) (fun _ => hd)).1
  simp only [prod_const,card_univ] at h2
  have he (w : Ω) :
      f w * (left r (u w) * kernel o s b (u w) (v w)) =
      f w * ties univ (fun _ => 1+s) (fun _ => r) (u w) (v w) +
        b * (f w * (left r (u w) * (localOp o (u w) (v w) : ℂ))) := by
    rw [← left_diag,kernel]
    ring
  simp only [he,sum_add_distrib,← mul_sum]
  intro hz
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_mul] at h2
  exact (not_lt.mpr (h2.trans (mul_le_mul_of_nonneg_left (local_bound h o hr)
    (norm_nonneg _)))) (by rw [← mul_assoc];exact mul_lt_mul_of_pos_right hlt hp)

end FTOD.HalfPulse.Gate
