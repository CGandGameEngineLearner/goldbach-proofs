import Conjectures.Goldbach.PoleLong.ScanVolume

/-! If every nonempty subset has an uncertified point, the set is small.
Only a single bad endpoint is needed at each deletion, and the endpoint
may depend on the subset. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset HeckeVolume Partial
open scoped Classical

def width (D : ℕ) := 2*D+1
def start (D : ℕ) := threshold D * width D
def volume (D : ℕ) (F : Finset ℕ) := vol (powers (width D) value) F

def Obstructed (D : ℕ) (F : Finset ℕ) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∃ p ∈ S, ¬ certified D S p

variable {D N : ℕ} {F S : Finset ℕ}

theorem threshold_pos (D : ℕ) : 0 < threshold D := by unfold threshold; positivity

theorem start_pos (D : ℕ) : 0 < start D :=
  Nat.mul_pos (threshold_pos D) (by unfold width; omega)

theorem Obstructed.subset (h : Obstructed D F) (hs : S ⊆ F) : Obstructed D S :=
  fun T ht => h T (ht.trans hs)

theorem Obstructed.rank (h : Obstructed D F) (hc : start D ≤ F.card) :
    width D ≤ (F.image value).card := by
  have hb : F.card ≤ threshold D * (F.image value).card := by
    apply card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem value hi)
    intro y _
    by_contra! hi
    let T := F.filter fun i => value i = y
    obtain ⟨p,hp,hn⟩ := h T (filter_subset _ _) (card_pos.mp ((threshold_pos D).trans hi))
    apply hn
    left
    have he : T.filter (fun i => value i = value p) = T :=
      filter_true_of_mem (fun i h => (mem_filter.mp h).2.trans (mem_filter.mp hp).2.symm)
    rw [he]
    exact hi.le
  exact Nat.le_of_mul_le_mul_left (hc.trans hb) (threshold_pos D)

theorem log_charge {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 ≤ B)
    (h : x < B*(x-y)) : 1 ≤ B*(Real.log x - Real.log y) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have ha : 1 ≤ B*(1-y/x) := by
    rw [one_sub_div hx.ne',← mul_div_assoc,le_div_iff₀ hx,one_mul]
    exact h.le
  exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) hb)

theorem Obstructed.scan (hN : 1 ≤ N) (h : Obstructed D F) (hb : Bounded N F)
    (hc : start D ≤ F.card) :
    (F.card:ℝ) ≤ start D + (threshold D:ℝ) *
      (Real.log (volume D F) - Real.log ((gap N)^(width D ^ 2))) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have hg : 0 < gap N ^ (width D ^ 2) := pow_pos (gap_pos hN) _
    have hl : gap N ^ (width D ^ 2) ≤ volume D F := vol_ge hN hb (h.rank hc)
    rcases hc.eq_or_lt with hc|hc
    · rw [← hc]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.log_le_log hg hl)))
    obtain ⟨p,hp,hp'⟩ := h F (Subset.refl _) (card_pos.mp ((start_pos D).trans hc))
    have hs := erase_subset p F
    have he : start D ≤ (F.erase p).card := by rw [card_erase_of_mem hp]; omega
    have ho := h.subset hs
    have hm := hb.subset hs
    have hh := ih (F.erase p) (erase_ssubset hp) ho hm he
    have hy : 0 < volume D (F.erase p) := hg.trans_le (vol_ge hN hm (ho.rank he))
    have hx := hg.trans_le hl
    have hu : volume D F < (threshold D:ℝ) * (volume D F - volume D (F.erase p)) := by
      by_contra! hv
      exact hp' (.inr ⟨F,Subset.refl _,hp,width D,le_rfl,hx,hv⟩)
    have hd := log_charge hx hy (Nat.cast_nonneg _) hu
    have hcard : (F.card:ℝ) = (F.erase p).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one hp).symm
    linarith

def cost (N D : ℕ) : ℝ :=
  start D + (threshold D:ℝ) * (Real.log ((N:ℝ)^(width D) * 2^(width D ^ 2)) -
    Real.log ((gap N)^(width D ^ 2)))

theorem Obstructed.bound (hN : 1 ≤ N) (h : Obstructed D F) (hb : Bounded N F) :
    (F.card:ℝ) ≤ cost N D := by
  have hg : 0 < gap N ^ (width D ^ 2) := pow_pos (gap_pos hN) _
  rcases le_total (start D) F.card with hc|hc
  · have hp : 0 < volume D F := hg.trans_le (vol_ge hN hb (h.rank hc))
    refine (h.scan hN hb hc).trans ?_
    unfold cost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (Real.log_le_log hp (vol_le hb _)) le_rfl) (by positivity))
  · have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have hm : (gap N)^(width D ^ 2) ≤ (N:ℝ)^(width D) * 2^(width D ^ 2) :=
      (pow_le_one₀ (gap_pos hN).le (gap_le hN)).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (one_le_pow₀ (by norm_num)))
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log hg hm))))

end HeckeShadow.Scan
