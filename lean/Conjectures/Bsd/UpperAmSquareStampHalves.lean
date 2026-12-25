import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

namespace GStampMain
open Conjectures.Bsd.UpperAirMidV1.SquareLensRect
open Real

lemma base (s : Stamp) :
    0 < s.ell ∧ s.ell < 1 ∧ 0 < s.mu ∧ 0 < s.nu ∧
    s.mu / s.b ≤ s.nu ∧ s.nu ≤ s.mu / s.a ∧
    s.t * s.nu / 2 ≤ s.selfCost ∧ s.selfCost ≤ s.t * (s.t * 2 / s.a) ∧
    0 < s.selfCost := by
  have ha := s.a_pos
  have hb := ha.trans s.lt
  have ht := s.t_pos
  have e : 0 < s.ell := log_pos ((one_lt_div ha).2 s.lt)
  have e1 : s.ell < 1 := by
    have hh : s.b / s.a ≤ 2 := (div_le_iff₀ ha).mpr s.b_le
    exact (log_le_log (div_pos hb ha) hh).trans_lt (by linarith [log_two_lt_d9])
  have hu : 0 < s.mu := mul_pos ht e
  have hv : 0 < s.nu := mul_pos ht (sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt ha s.lt))
  have hlo : s.mu / s.b ≤ s.nu := by
    unfold Stamp.mu Stamp.nu Stamp.ell
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply (div_le_div_of_nonneg_right (log_le_sub_one_of_pos (div_pos hb ha)) hb.le).trans
    exact le_of_eq (by field_simp)
  have hup : s.nu ≤ s.mu / s.a := by
    unfold Stamp.mu Stamp.nu Stamp.ell
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply le_trans _ (div_le_div_of_nonneg_right (one_sub_inv_le_log_of_pos (div_pos hb ha)) ha.le)
    exact le_of_eq (by field_simp)
  have lg : 1/2 ≤ log (2/s.ell) := by
    apply le_trans _ (log_le_log (show (0:ℝ)<2 by norm_num)
      (show (2:ℝ) ≤ 2 / s.ell from (le_div_iff₀ e).mpr (by linarith)))
    linarith [log_two_gt_d9]
  refine ⟨e,e1,hu,hv,hlo,hup,?_,?_,mul_pos (mul_pos ht hv) (by linarith)⟩
  · unfold Stamp.selfCost
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left lg (mul_nonneg ht.le hv.le)
  · unfold Stamp.selfCost
    have hll : log (2/s.ell) ≤ 2/s.ell :=
      (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc
      _ ≤ s.t * (s.mu / s.a) * (2/s.ell) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hup ht.le) hll (by linarith) (by positivity)
      _ = _ := by unfold Stamp.mu; field_simp
end GStampMain

namespace GStampMain
open Conjectures.Bsd.UpperAirMidV1.SquareLensRect
open Real

lemma part (s t : Stamp) (h : t.le s) :
    t.selfCost ≤ s.t * t.nu * Real.log (2 / s.ell) + 2 * s.selfCost := by
  obtain ⟨a,_,w⟩ := h
  have sa := s.a_pos
  have ta := t.a_pos
  have sb := sa.trans s.lt
  have st := s.t_pos
  have tt := t.t_pos
  obtain ⟨es,_,_,_,lo,_,hs,_,_⟩ := base s
  obtain ⟨et,et1,_,v,_,up,_,_,_⟩ := base t
  have e : 0 < log (2/t.ell) := log_pos ((one_lt_div et).mpr (by linarith))
  have le : log (s.ell/t.ell) ≤ s.ell / (2*t.ell) := by
    rw [show s.ell / t.ell = (s.ell / (2*t.ell)) * 2 by field_simp,
      log_mul (by positivity) (by norm_num)]
    linarith [log_two_lt_d9, log_le_sub_one_of_pos (show 0 < s.ell / (2*t.ell) by positivity)]
  have rel : t.nu * log (s.ell/t.ell) ≤ s.nu := by
    calc
      _ ≤ t.nu * (s.ell / (2*t.ell)) := mul_le_mul_of_nonneg_left le v.le
      _ ≤ (s.t * t.ell / s.a) * (s.ell / (2*t.ell)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact up.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w et.le) ta.le).trans
          (div_le_div_of_nonneg_left (by positivity) sa a))
      _ = s.mu / (2*s.a) := by unfold Stamp.mu; field_simp
      _ ≤ s.mu / s.b := div_le_div_of_nonneg_left (base s).2.2.1.le sb s.b_le
      _ ≤ _ := lo
  calc
    _ ≤ s.t * t.nu * log (2/t.ell) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w v.le) e.le
    _ = s.t * t.nu * log (2/s.ell) + s.t * (t.nu * log (s.ell/t.ell)) := by
      rw [log_div (by norm_num) et.ne',log_div (by norm_num) es.ne',log_div es.ne' et.ne']
      ring
    _ ≤ _ := add_le_add_right ((mul_le_mul_of_nonneg_left rel st.le).trans (by linarith)) _
end GStampMain

theorem Conjectures.Bsd.UpperAmSquareStampHalves : (
Conjectures.Bsd.UpperAirMidV1.SquareLensRect.AmSquareStampHalves
) := by
  refine ⟨GStampMain.base, ?_, ?_, GStampMain.part, ?_⟩
  · intro s n
    exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (mul_nonneg (by positivity) s.t_pos.le)⟩
  · intro s c h1 h2
    refine ⟨⟨s.a,c,s.t,s.a_pos,h1,s.t_pos,h2.le.trans s.b_le⟩,
      ⟨c,s.b,s.t,s.a_pos.trans h1,h2,s.t_pos,s.b_le.trans (by linarith)⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro s l r c h
    have a : l.le s := ⟨h.la.ge,by rw [h.lb,← h.ra,← h.rb]; exact r.lt.le,h.lt.le⟩
    have b : r.le s := ⟨by rw [h.ra,← h.lb,← h.la]; exact l.lt.le,h.rb.le,h.rt.le⟩
    have u : l.nu + r.nu = s.nu := by
      unfold Conjectures.Bsd.UpperAirMidV1.SquareLensRect.Stamp.nu
      rw [h.la,h.lb,h.lt,h.ra,h.rb,h.rt]
      ring
    refine ⟨a,b,u,?_⟩
    have ha := GStampMain.part s l a
    have hb := GStampMain.part s r b
    have eq : s.t * l.nu * Real.log (2 / s.ell) +
        s.t * r.nu * Real.log (2 / s.ell) = s.selfCost := by
      rw [← add_mul, ← mul_add, u]; rfl
    linarith
