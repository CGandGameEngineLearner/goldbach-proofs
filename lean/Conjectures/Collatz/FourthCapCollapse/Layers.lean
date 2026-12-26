import Conjectures.Collatz.FourthCapCollapse.Base
import Conjectures.Collatz.GapFibre
import Conjectures.Collatz.GapBoxes
import Conjectures.Collatz.ReturnLayer

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
namespace CapCollapse

def lowerSet (r n : ℕ) := (sel r n).filter (fun x => K (2*n) x < D r)
def leading (r n i : ℕ) :=
  (sel r n).filter (fun x => K (2*n) x = D r ∧ K n x = i)

lemma q_positive (d : ℕ) : 0 < q d := by unfold q; positivity

lemma layers_unbounded (hb : ¬Bounded) (k : ℕ) : ∃ r, 1 ≤ r ∧ k ≤ D r := by
  unfold Bounded at hb
  push Not at hb
  obtain ⟨x,r,hx,hr,hper,hbig⟩ := hb (3^k+2)
  have hpr : P r x = true := pb.mpr ⟨hx,r,hr,le_rfl,hper⟩
  have hl : x ≤ H r := (env r).1 x (lt_of_le_of_lt (Nat.le_add_left _ _) hbig) hpr
  exact ⟨r,hr,Nat.le_log_of_pow_le (by decide) (show 3^k ≤ 4*H r by omega)⟩

lemma mass_large (n d y : ℕ) (hd : 0 < d) (hl : 3^d < y) (hu : y < 2*3^d)
    (hy : y % 3 ≠ 0) :
    Nat.choose (2*n+2-3*d) d ≤ q d * (mass n y).card := by
  have hf := Conjectures.Collatz.GapFibre.2 (2*n) d y hd hl hu
  have hb := (Conjectures.Collatz.GapBoxes d (2*n) y hd hy).1
  exact hb.trans_eq (congrArg (fun t : ℕ => q d * t) hf.symm)

lemma mass_sub {r y : ℕ} (n : ℕ) (hy : Y r y = true) : mass n y ⊆ sel r n := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by rw [he];exact hy⟩

lemma selected_large (r n : ℕ) (hd : 0 < D r) :
    Nat.choose (2*n+2-3*D r) (D r) ≤ q (D r) * (sel r n).card := by
  obtain ⟨y,hl,hu,hy,he⟩ := highTarget hd
  exact (mass_large n _ y hd hl hu hy).trans
    (Nat.mul_le_mul_left _ (card_le_card (mass_sub n he)))

lemma selected_pos (r n : ℕ) (hd : 0 < D r) (hn : 4*D r ≤ n) :
    0 < (sel r n).card :=
  Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.choose_pos (by omega)) (selected_large r n hd))

lemma low_count (r n : ℕ) (hn : 0 < n) :
    (lowerSet r n).card ≤ D r * (2*n)^(D r-1) := by
  have hm : Set.MapsTo (K (2*n)) (↑(lowerSet r n)) (↑(range (D r))) :=
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm]
  have aux (i : ℕ) (hi : i ∈ range (D r)) :
      ((lowerSet r n).filter (fun x => K (2*n) x = i)).card ≤ (2*n)^(D r-1) := by
    have hs : ((lowerSet r n).filter (fun x => K (2*n) x = i)) ⊆
        (I (2*n)).filter (fun x => K (2*n) x = i) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,he⟩
    have hf : ((I (2*n)).filter (fun x => K (2*n) x = i)).card = Nat.choose (2*n) i :=
      Conjectures.Collatz.ReturnLayer _ _
    have h := mem_range.mp hi
    exact (card_le_card hs).trans (hf.le.trans ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))))
  exact (sum_le_sum aux).trans_eq (by simp)

lemma low_ratio (d t n : ℕ) (hd : 0 < d) (hn : 4*d ≤ n)
    (hsize : d.factorial*t*q d*d*2^(d-1) ≤ n) :
    t * q d * (d * (2*n)^(d-1)) ≤ Nat.choose (2*n+2-3*d) d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos d)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (d.factorial*t*q d*d*2^(d-1))*n^(d-1) := by rw [mul_pow];ring
    _ ≤ n*n^(d-1) := Nat.mul_le_mul_right _ hsize
    _ = n^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ (2*n+2-3*d+1-d)^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial _ _

lemma lower_small (r t n : ℕ) (hd : 0 < D r) (hn : 4*D r ≤ n)
    (hs : (D r).factorial*t*q (D r)*D r*2^(D r-1) ≤ n) :
    t * (lowerSet r n).card ≤ (sel r n).card := by
  apply Nat.le_of_mul_le_mul_left _ (q_positive (D r))
  rw [← mul_assoc, mul_comm (q (D r)) t]
  exact (Nat.mul_le_mul_left _ (low_count r n (by omega))).trans
    ((low_ratio _ _ _ hd hn hs).trans (selected_large r n hd))

end CapCollapse
