import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Thermo

noncomputable section
namespace FTOD

open Finset
open scoped Classical

variable {A : Type} [DecidableEq A]

lemma swap_avoid (σ : Equiv.Perm A) (x y z : A) (k : ℕ)
    (h : ∀ i < k, (σ^i) z ≠ x ∧ (σ^i) z ≠ y) :
    ∀ j ≤ k, ((σ * Equiv.swap x y)^j) z = (σ^j) z := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    obtain ⟨hx,hy⟩ := h j hj
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,ih (Nat.le_of_succ_le hj),
      Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.Perm.mul_apply]

theorem swap_hit (σ : Equiv.Perm A) (x y z : A) (k : ℕ)
    (h : ¬ (Alive σ z k ↔ Alive (σ * Equiv.swap x y) z k)) :
    ∃ i < k, (σ^i) z = x ∨ (σ^i) z = y := by
  by_contra! hn
  have ht := swap_avoid σ x y z k hn
  apply h
  constructor
  · intro ha j hj hle
    rw [ht j hle]
    exact ha j hj hle
  · intro ha j hj hle
    rw [← ht j hle]
    exact ha j hj hle

def swapZone (σ : Equiv.Perm A) (x y : A) (k : ℕ) :=
  ((range k).image fun i => (σ^i).symm x) ∪
  ((range k).image fun i => (σ^i).symm y)

lemma swapZone_card (σ : Equiv.Perm A) (x y : A) (k : ℕ) :
    (swapZone σ x y k).card ≤ 2*k := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (card_range k))
    (card_image_le.trans_eq (card_range k)))

lemma swapZone_mem (σ : Equiv.Perm A) (x y z : A) (k : ℕ)
    (h : ¬ (Alive σ z k ↔ Alive (σ * Equiv.swap x y) z k)) :
    z ∈ swapZone σ x y k := by
  obtain ⟨i,hi,hz|hz⟩ := swap_hit σ x y z k h
  · exact mem_union_left _ (mem_image.mpr
      ⟨i,mem_range.mpr hi,by rw [← hz,Equiv.symm_apply_apply]⟩)
  · exact mem_union_right _ (mem_image.mpr
      ⟨i,mem_range.mpr hi,by rw [← hz,Equiv.symm_apply_apply]⟩)

theorem swap_cut_changes (σ : Equiv.Perm A) (x y : A) (k : ℕ) (D : Finset A) :
    (D.filter fun z => ¬ (Alive σ z k ↔ Alive (σ * Equiv.swap x y) z k)).card ≤ 2*k := by
  refine le_trans (card_le_card ?_) (swapZone_card σ x y k)
  exact fun z hz => swapZone_mem σ x y z k (mem_filter.mp hz).2

theorem swap_cut (σ : Equiv.Perm A) (x y : A) (k : ℕ) (D : Finset A) :
    |((D.filter fun z => Alive (σ * Equiv.swap x y) z k).card:ℝ) -
      ((D.filter fun z => Alive σ z k).card:ℝ)| ≤ 2 * (k:ℝ) := by
  let P := D.filter fun z => Alive (σ * Equiv.swap x y) z k
  let Q := D.filter fun z => Alive σ z k
  have hp : P ⊆ Q ∪ swapZone σ x y k := by
    intro z hz
    obtain ⟨hd,ha⟩ := mem_filter.mp hz
    by_cases hb : Alive σ z k
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,hb⟩)
    exact mem_union_right _ (swapZone_mem σ x y z k (fun h => hb (h.mpr ha)))
  have hq : Q ⊆ P ∪ swapZone σ x y k := by
    intro z hz
    obtain ⟨hd,ha⟩ := mem_filter.mp hz
    by_cases hb : Alive (σ * Equiv.swap x y) z k
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,hb⟩)
    exact mem_union_right _ (swapZone_mem σ x y z k (fun h => hb (h.mp ha)))
  have hp' : P.card ≤ Q.card + 2*k :=
    (card_le_card hp).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (swapZone_card σ x y k) _))
  have hq' : Q.card ≤ P.card + 2*k :=
    (card_le_card hq).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (swapZone_card σ x y k) _))
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨by exact_mod_cast hp',by exact_mod_cast hq'⟩

theorem swap_cut_sum (σ : Equiv.Perm A) (x y : A) (k : ℕ) (D : Finset A) :
    |(∑ z ∈ D, if Alive (σ * Equiv.swap x y) z k then (1:ℝ) else 0) -
      (∑ z ∈ D, if Alive σ z k then (1:ℝ) else 0)| ≤ 2 * (k:ℝ) := by
  rw [sum_boole,sum_boole]
  exact swap_cut σ x y k D

end FTOD

end

noncomputable section
namespace FTOD
open Finset Real Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] {β m : ℝ}

def longCount (k : ℕ) (σ : Equiv.Perm A) : ℝ :=
  ∑ x, if Alive σ x k then (1 : ℝ) else 0

lemma count_log (k : ℕ) (h : ℝ) (σ : Equiv.Perm A) :
    quota h k * longCount k σ ≤ Real.log (weight h σ / weight 0 σ) := by
  rw [Real.log_div (weight_pos _ _).ne' (weight_pos _ _).ne', log_weight_eq,
    longCount, mul_sum]
  exact sum_le_sum fun x _ => bonus_point h k σ x

theorem av_exp_global (l k : ℕ) (hb : 0 < β) (h : ℝ) :
    av l β (fun σ => Real.exp (quota h k * longCount k σ)) ≤
      Real.exp ((press β h l - press β 0 l) * (V l : ℝ)) := by
  rw [← log_ratio l hb, Real.exp_log (div_pos (part_pos l hb h) (part_zero l hb)),
    ← ratio_av]
  exact av_mono hb fun σ =>
    (Real.exp_le_exp.mpr (count_log k h σ)).trans_eq
      (Real.exp_log (div_pos (weight_pos _ σ) (weight_pos _ σ)))

def side (R : ℕ) : ℝ := R + (1 : ℝ)

def localCount (l R k : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  ∑ i : Fin 3 → Fin (R+1), if Alive σ (md l (Cub R i)) k then (1 : ℝ) else 0

def localMGF (l : ℕ) (β a : ℝ) (R k : ℕ) :=
  av l β fun σ => Real.exp (a * localCount l R k σ)

def globalMGF (l : ℕ) (β a : ℝ) (k : ℕ) :=
  av l β fun σ => Real.exp (a * longCount k σ)

def CutComparison (β : ℝ) : Prop :=
  ∀ k : ℕ, ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
    localMGF l β a R k ≤ Real.exp (C * side R ^ 2) * globalMGF (R - 2) β a k

theorem side_pos (R : ℕ) : 0 < side R := by unfold side; positivity

theorem side_volume {R : ℕ} (hr : 2 ≤ R) :
    (V (R-2) : ℝ) = side R ^ 3 := by
  unfold V side
  rw [show R - 2 + 3 = R + 1 by omega]
  push_cast
  rfl

theorem side_inf : Tendsto side atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem sub_two_inf : Tendsto (fun r : ℕ => r - 2) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b+2)).mono fun r h => by omega

omit [Fintype A] in
lemma weight_cut [DecidableEq A] (σ : Equiv.Perm A) (x y : A) (D : Finset A) (k : ℕ)
    {a : ℝ} (ha : 0 < a) :
    Real.exp (a * ∑ z ∈ D, if Alive (σ * Equiv.swap x y) z k then (1:ℝ) else 0) ≤
    Real.exp (2 * a * k) * Real.exp (a * ∑ z ∈ D, if Alive σ z k then (1:ℝ) else 0) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left (le_of_abs_le (swap_cut_sum σ x y k D)) ha.le
  linarith only [ht]

end FTOD

end

noncomputable section
namespace FTOD
open Filter Real
open scoped Topology Classical

variable {β h m : ℝ}

lemma choose_field {P : ℝ → ℝ} (hs : Slope P m) {ε : ℝ} (he : 0 < ε) :
    ∃ (h : ℝ) (k : ℕ), 0 < quota h k ∧ P h - P 0 < quota h k * (2*m + ε) := by
  obtain ⟨h,hh,_,hs'⟩ := hs.small (show 0 < ε/2 by positivity)
  have hle : P h - P 0 < h / 2 * (2*m + ε) := by
    have h' : (P h - P 0) / h < m + ε/2 := by linarith [(abs_lt.mp hs').2]
    linarith only [(div_lt_iff₀ hh).mp h']
  obtain ⟨k,hk,hkm⟩ := ((quota_lim h).eventually_const_lt (half_pos hh) |>.and
    (((quota_lim h).mul_const (2*m + ε)).eventually_const_lt hle)).exists
  exact ⟨h,k,hk,hkm⟩

lemma effective_free_energy {P : ℝ → ℝ} (hp : PressureLimit β P) (C h : ℝ) :
    Tendsto (fun R : ℕ => C / side R + (press β h (R-2) - press β 0 (R-2)))
      atTop (𝓝 (P h - P 0)) := by
  have hh := ((hp h).sub (hp 0)).comp sub_two_inf
  have hc : Tendsto (fun R : ℕ => C / side R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop side_inf
  simpa only [Function.comp_def, zero_add] using hc.add hh

theorem local_growth (hb : 0 < β) (hg : Mag β m) (cut : CutComparison β)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ᶠ R : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
        localMGF l β a R k ≤ Real.exp ((a * (2*m+ε) - b) * side R ^ 3) := by
  obtain ⟨P,hp,hs⟩ := hg
  obtain ⟨h,k,hq,hlt⟩ := choose_field hs he
  obtain ⟨C,hc⟩ := cut k _ hq
  obtain ⟨v,hv,hv'⟩ := exists_between hlt
  refine ⟨k,quota h k,quota h k * (2*m+ε) - v,hq,sub_pos.mpr hv',?_⟩
  filter_upwards [hc, eventually_ge_atTop 2, (effective_free_energy hp C h).eventually_lt_const hv]
    with R hR hr hgap
  filter_upwards [hR] with l hl
  refine hl.trans ((mul_le_mul_of_nonneg_left (av_exp_global (R-2) k hb h)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp, side_volume hr, sub_sub_cancel]
  have hp' := side_pos R
  calc
    _ = (C / side R + (press β h (R-2) - press β 0 (R-2))) * side R ^ 3 := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hgap.le (by positivity)

end FTOD

end
