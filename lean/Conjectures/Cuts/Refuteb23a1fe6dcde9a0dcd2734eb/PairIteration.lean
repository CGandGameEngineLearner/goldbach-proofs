import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Basic
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxTrim
import Conjectures.Erdos.P89.Lattice

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Keep a separate subset of each colour throughout the descent and use a common population bound.
-/

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.PairIteration

open Rotation.Signal.Wide.Terminal.Rebox

def cost (A B : Finset ℂ) : ℝ := (Cross661.count A B:ℝ)*√(L (A ∪ B).card)

def Begin (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℂ, (A ∪ B).card = n → Disjoint A B →
    A.card = B.card → cost A B ≤ n/1024 →
    ∃ Q ⊆ A, ∃ R ⊆ B, (1/160:ℝ)*A.card ≤ Q.card ∧ (1/160:ℝ)*B.card ≤ R.card ∧
      InBox (Q ∪ R) (exp ((δ/2)*W n)) (100 * W n^2)

def Improve (δ t : ℝ) : Prop :=
  ∀ A B : Finset ℂ, Disjoint A B → A.card = B.card → Admissible (A ∪ B) δ t →
    cost A B ≤ ((A ∪ B).card:ℝ)/2 →
    ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = R.card ∧
      (A.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox (Q ∪ R) (exp (t/2)) ((t/2)^3)

def Finish (δ t : ℝ) : Prop :=
  ∀ A B : Finset ℂ, Disjoint A B → A.card = B.card → Admissible (A ∪ B) δ t →
    exp (-114*t)*(A ∪ B).card ≤ cost A B

variable {P Q R A B : Finset ℂ} {δ T s t t₀ : ℝ}

theorem cost_le (ha : Q ⊆ A) (hb : R ⊆ B) (hn : 2 ≤ (Q ∪ R).card) :
    cost Q R ≤ cost A B := by
  have hlen := Nat.cast_le (α:=ℝ) |>.mpr (Cross661.mono ha hb)
  have hu := card_le_card (union_subset_union ha hb)
  have hp : 0 < (Q ∪ R).card := by omega
  refine mul_le_mul hlen (sqrt_le_sqrt ?_) (by positivity) (by positivity)
  unfold L
  exact Real.log_le_log (by positivity) (by gcongr)

theorem half_loss (ht : 2 ≤ t) : 1/t^4 ≤ 1/2 := by
  have ht' : 1 ≤ t := by linarith
  exact one_div_le_one_div_of_le (by norm_num) (ht.trans (le_self_pow₀ ht' (by norm_num)))

set_option maxHeartbeats 1200000 in
theorem descend (hsep : Disjoint A B) (hT : 2 ≤ T) (hs : 0 ≤ s)
    (step : ∀ t : ℝ, T ≤ t → Improve δ t)
    (valid : ∀ Q ⊆ A, ∀ R ⊆ B, Q.card = R.card → s/2 ≤ Q.card →
      2 ≤ (Q ∪ R).card ∧ t₀ ≤ δ*W (Q ∪ R).card ∧ cost Q R ≤ ((Q ∪ R).card:ℝ)/2)
    (ht : T ≤ t) (hu : t ≤ t₀) (hq : Q ⊆ A) (hr : R ⊆ B)
    (he : Q.card = R.card) (hn : s*(1-1/t^4) ≤ Q.card)
    (hbox : InBox (Q ∪ R) (exp t) (t^3)) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = V.card ∧ s/2 ≤ U.card ∧
      ∃ u : ℝ, T ≤ u ∧ u ≤ 2*T ∧ Admissible (U ∪ V) δ u := by
  have hT' : 0 < T := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/T) (show (1:ℝ) < 2 by norm_num)
  have bound : t ≤ 2^k*T := ((div_lt_iff₀ hT').mp hk).le
  clear hk
  induction k generalizing t Q R with
  | zero =>
    have hh : s/2 ≤ (Q.card:ℝ) := by
      linarith only [hn,mul_le_mul_of_nonneg_left (half_loss (hT.trans ht)) hs]
    obtain ⟨h₂,hm,_⟩ := valid Q hq R hr he hh
    rw [pow_zero,one_mul] at bound
    exact ⟨Q,hq,R,hr,he,hh,t,ht,by linarith,h₂,hu.trans hm,hbox⟩
  | succ k ih =>
    have h₁ := half_loss (hT.trans ht)
    have hh : s/2 ≤ (Q.card:ℝ) := by
      linarith only [hn,mul_le_mul_of_nonneg_left h₁ hs]
    obtain ⟨h₂,hm,hc⟩ := valid Q hq R hr he hh
    have hadm : Admissible (Q ∪ R) δ t := ⟨h₂,hu.trans hm,hbox⟩
    by_cases stop : t ≤ 2*T
    · exact ⟨Q,hq,R,hr,he,hh,t,ht,stop,hadm⟩
    obtain ⟨U,hu',V,hv',he',hn',hb'⟩ := step t ht Q R (hsep.mono hq hr) he hadm hc
    rw [pow_succ] at bound
    exact ih (t:=t/2) (by linarith) (by linarith) (hu'.trans hq) (hv'.trans hr) he'
      (transport_size hs zero_le_one h₁ hn hn') hb' (by linarith)

theorem size_union (hs : Disjoint A B) (he : A.card = B.card) (hq : Q ⊆ A) (hr : R ⊆ B)
    (he' : Q.card = R.card) (hh : ((1/160:ℝ)*A.card)/2 ≤ Q.card) :
    (1/320:ℝ)*(A ∪ B).card ≤ (Q ∪ R).card := by
  rw [card_union_of_disjoint hs,card_union_of_disjoint (hs.mono hq hr),
    Nat.cast_add,Nat.cast_add,← he,← he']
  linarith only [hh]

theorem first_scale (hd : 0 < δ) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, T ≤ δ*W n ∧ exp ((δ/2)*W n)+160 ≤ exp (δ*W n) := by
  let d := δ/2
  have hh : 0 < d := half_pos hd
  filter_upwards [tendsto_W.eventually (eventually_ge_atTop (max T 160 / d))] with n hn
  have he : max T 160 ≤ d*W n := (div_le_iff₀' hh).mp hn
  have ht := (le_max_left T 160).trans he
  have hs := (le_max_right T 160).trans he
  have hw : δ*W n = d*W n + d*W n := by unfold d; ring
  rw [hw,exp_add]
  have hf : 161 ≤ exp (d*W n) := by linarith [add_one_le_exp (d*W n)]
  constructor
  · linarith
  · change exp (d*W n)+160 ≤ _
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lower_bound (hd : 0 < δ) (start : Begin δ)
    (improve : ∀ᶠ t : ℝ in atTop, Improve (2*δ) t)
    (finish : ∀ᶠ t : ℝ in atTop, Finish (2*δ) t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℂ, (A ∪ B).card = n →
      Disjoint A B → A.card = B.card → c*n < cost A B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℝ)).and (improve.and finish))
  have hT' := (hT T le_rfl).1
  let p := exp (-228*T)
  let c := p/2048
  have hp : 0 < p := exp_pos _
  have h₁ : p ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : c ≤ 1/2048 := by unfold c; linarith
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [start,initial_degree hd,first_scale hd T,
    dense_card (by norm_num : (0:ℝ)<1/320),eventually_ge_atTop 2]
    with n hstart hdeg hscale hdense hn A B hab hsep he
  subst n
  have hn' : 0 < ((A ∪ B).card:ℝ) := by exact_mod_cast (by omega : 0 < (A ∪ B).card)
  by_contra! hl
  have hsmall : cost A B ≤ ((A ∪ B).card:ℝ)/2048 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hc hn'.le]
  obtain ⟨Q,hq,R,hr,h₁,h₂,hbox⟩ := hstart A B rfl hsep he (by linarith)
  have hrho : 1 ≤ (1/160:ℝ)*exp 160 := by linarith [add_one_le_exp 160]
  obtain ⟨X,hx,Y,hy,hxy,hsize,hb⟩ := balance_in_box hsep he hq hr h₁ h₂
    (by norm_num : (0:ℝ) ≤ 160) hrho hbox
  let s : ℝ := (1/160:ℝ)*A.card
  let t := δ*W (A ∪ B).card
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : s*(1-1/t^4) ≤ X.card := by
    exact (mul_le_of_le_one_right hs (sub_le_self _ (by positivity))).trans hsize
  have valid : ∀ U ⊆ A, ∀ V ⊆ B, U.card = V.card → s/2 ≤ U.card →
      2 ≤ (U ∪ V).card ∧ t ≤ 2*δ*W (U ∪ V).card ∧ cost U V ≤ ((U ∪ V).card:ℝ)/2 := by
    intro U hu V hv huv hm
    have hpop := size_union hsep he hu hv huv hm
    obtain ⟨h2,hw⟩ := hdense _ hpop
    refine ⟨h2,?_,(cost_le hu hv h2).trans ?_⟩
    · unfold t
      linarith only [mul_le_mul_of_nonneg_left hw hd.le]
    · linarith only [hpop,hsmall,hn']
  obtain ⟨U,hu,V,hv,huv,hm,u,hut,hub,hadm⟩ := descend hsep hT' hs
    (fun t ht => (hT t ht).2.1) valid hscale.1 le_rfl hx hy hxy ht (hb.mono hscale.2 hdeg)
  have hpop := size_union hsep he hu hv huv hm
  have hlast := (hT u hut).2.2 U V (hsep.mono hu hv) huv hadm
  have hlower : p ≤ exp (-114*u) := exp_le_exp.mpr (by linarith)
  have hfinal := (mul_le_mul_of_nonneg_right hlower (Nat.cast_nonneg (α:=ℝ) (U ∪ V).card)).trans
    (hlast.trans (cost_le hu hv hadm.1))
  unfold c at hl
  linarith only [hl,hfinal,mul_le_mul_of_nonneg_left hpop hp.le,mul_pos hp hn']

theorem refute (hd : 0 < δ) (start : Begin δ)
    (improve : ∀ᶠ t : ℝ in atTop, Improve (2*δ) t)
    (finish : ∀ᶠ t : ℝ in atTop, Finish (2*δ) t) : ¬ Cross661.Small := by
  intro h
  obtain ⟨c,hc,hm⟩ := lower_bound hd start improve finish
  have h₂ : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  obtain ⟨n,hh,A,B,ha,hb,hs,hval⟩ := ((h₂.eventually hm).and (Cross661.small_witness h hc)).exists
  have hn : (A ∪ B).card = n+n := by rw [card_union_of_disjoint hs,ha,hb]
  have hv : cost A B ≤ c*((A ∪ B).card:ℝ) := hval
  rw [hn] at hv
  exact (hh A B hn hs (ha.trans hb.symm)).not_ge hv

end Erdos89.PairIteration
end
