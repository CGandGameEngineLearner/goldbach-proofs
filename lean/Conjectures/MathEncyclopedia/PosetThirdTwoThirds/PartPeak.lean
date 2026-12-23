import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartMeanLine
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.RelayCore

/- Peak -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {i j m : ℕ}

namespace Line
variable (L : Line S)

def dev (i : ℕ) : ℝ := (i:ℝ)+1-L.h i

structure Peak (m : ℕ) : Prop where
  valid : m < S.card
  max : ∀ i, i < S.card → |L.dev i| ≤ L.dev m

def rev : Line (P := Pᵒᵈ) S where
  sep := L.sep.dual
  atPos i := L.atPos (S.card-1-i)
  mem := by
    intro i hi
    change i < S.card at hi
    exact L.mem (show S.card-1-i < S.card by omega)
  inc := by
    intro i j hij hj
    change j < S.card at hj
    have hi' : S.card-1-i < S.card := by omega
    have hj' : S.card-1-j < S.card := by omega
    have h := L.inc (by omega : S.card-1-j < S.card-1-i) hi'
    have e := mean_dual (P := P) (L.mem hi')
    have e' := mean_dual (P := P) (L.mem hj')
    linarith only [h,e,e']

theorem rev_dev (hi : i < S.card) : L.rev.dev i = -L.dev (S.card-1-i) := by
  have hu := mean_dual (P := P) (L.mem (show S.card-1-i < S.card by omega))
  change (i:ℝ)+1-mean (P := Pᵒᵈ) S (L.atPos (S.card-1-i)) =
    -(((S.card-1-i:ℕ):ℝ)+1-mean S (L.atPos (S.card-1-i)))
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  linarith only [hu]

theorem by_peak (D : ℝ) (h : ∀ m, L.Peak m → L.dev m ≤ D)
    (h' : ∀ m, L.rev.Peak m → L.rev.dev m ≤ D) (hi : i < S.card) :
    |L.dev i| ≤ D := by
  obtain ⟨m,hm,he⟩ := Finset.exists_max_image (range S.card) (fun j => |L.dev j|)
    ⟨i,mem_range.mpr hi⟩
  have hb := mem_range.mp hm
  refine (he i (mem_range.mpr hi)).trans ?_
  rcases le_total 0 (L.dev m) with hg|hg
  · rw [abs_of_nonneg hg]
    exact h m ⟨hb,fun j hj => (he j (mem_range.mpr hj)).trans_eq (abs_of_nonneg hg)⟩
  let n := S.card-1-m
  have hn : n < S.card := by unfold n;omega
  have hd : |L.dev m| = L.rev.dev n := by
    rw [abs_of_nonpos hg,L.rev_dev hn,show S.card-1-n=m by unfold n;omega]
  rw [hd]
  apply h'
  refine ⟨hn,?_⟩
  intro j hj
  rw [L.rev_dev hj,abs_neg,← hd]
  exact he _ (mem_range.mpr (by omega))

theorem peak_wait (p : L.Peak m) (hi : i < S.card) : 0.0938*L.w i ≤ L.dev m + 0.547 := by
  have lo : 0.453+0.0938*L.w i ≤ L.h i - (i:ℝ) + L.dev m := by
    by_cases hz : i = 0
    · subst i
      rw [Nat.cast_zero]
      have hw : L.w 0 ≤ L.h 0 := wait_lower (L.mem hi)
      linarith only [hw,L.one hi,(abs_nonneg _).trans (p.max 0 hi)]
    have h₁ : i-1 < i := by omega
    have hh := (L.pair h₁ hi).b1_0
    have hg := (abs_le.mp (p.max (i-1) (by omega))).2
    unfold dev at *
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hg
    linarith only [hh,hg,le_max_right (L.w (i-1)) (L.w i)]
  have up : 0.453+0.0938*L.w i ≤ (i:ℝ)+2+L.dev m-L.h i := by
    by_cases hz : i+1 < S.card
    · have hh := (L.pair (Nat.lt_succ_self i) hz).b1_0
      have hg := (abs_le.mp (p.max (i+1) hz)).1
      unfold dev at *
      rw [Nat.cast_add,Nat.cast_one] at hg
      linarith only [hh,hg,le_max_left (L.w i) (L.w (i+1))]
    have he : L.h i + L.w i ≤ (S.card:ℝ)+1 := wait_upper (L.mem hi)
    rw [show S.card = i+1 by omega,Nat.cast_add,Nat.cast_one] at he
    linarith only [he,L.one hi,(abs_nonneg _).trans (p.max i hi)]
  linarith only [lo,up]

theorem rev_sum (hm : m < S.card) (f : P → ℝ) :
    ∑ j ∈ range (m+1), f (L.atPos (m-j)) = ∑ x ∈ L.pre (m+1), f x := by
  apply sum_bij (fun j _ => L.atPos (m-j))
  · intro j _
    exact L.in_pre (by omega)
  · intro i hi j hj he
    rw [mem_range] at hi hj
    have hh := L.unique (show m-i < S.card by omega) (show m-j < S.card by omega) he
    omega
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := L.pre_mem.mp hx
    exact ⟨m-j,mem_range.mpr (by omega),by simp only [show m-(m-j)=j by omega]⟩
  · intros;rfl

end Line
end Balance
end
end

/- Motion -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance

theorem WaitSeparation.flip {a b d : ℝ} (h : WaitSeparation a b d) : WaitSeparation b a d := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
  constructor <;> first | assumption | (simp only [max_comm b a,add_comm b a]; assumption)

structure Motion where
  m : ℕ
  D : ℝ
  t : ℕ → ℝ
  u : ℕ → ℝ
  mass : ℕ → ℝ
  g : ℕ → ℝ
  dpos : 0 ≤ D
  zero : t 0 = 0
  one : ∀ j, j ≤ m → 1 ≤ u j
  upper : ∀ j, j ≤ m → 0.0938*u j ≤ D+0.547
  close : ∀ j, j ≤ m → t j ≤ j
  far : ∀ j, j ≤ m → j - 2*D ≤ t j
  spread : ∀ i j, i ≤ j → j ≤ m → psi (j-i) ≤ t j - t i
  gap : ∀ j, j < m → WaitSeparation (u j) (u (j+1)) (t (j+1) - t j)
  end_space : t m + u m ≤ m+1
  mass_pos : ∀ j, j ≤ m → 0 ≤ mass j
  ceiling : ∀ j, j ≤ m → g j ≤ 1
  time : ∀ j, j ≤ m → g j ≤ mass j * u j
  priced : ∀ j, j < m → 0 < g (j+1) →
    Prices (g (j+1) - mass (j+1)*(t (j+1)-t j)) (mass (j+1)) (u (j+1))
  total : ∀ τ : ℝ, D+1 ≤ τ + ∑ j ∈ range (m+1), (g j - mass j*(t j+τ))

namespace Line
variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {m : ℕ}
  (L : Line S)

theorem peak_total (p : L.Peak m) (τ : ℝ) :
    L.dev m + 1 ≤ τ + ∑ j ∈ range (m+1),
    (overlap S (L.pre (m+1)) (L.atPos (m-j)) - lastP (L.pre (m+1)) (L.atPos (m-j)) *
      (L.h m - L.h (m-j) + τ)) := by
  let B := L.pre (m+1)
  have hs : m+1 ≤ S.card := p.valid
  have hb : B.Nonempty := ⟨L.atPos m,L.in_pre (by omega)⟩
  have h := overlap_lower (L.lower hs) hb
  rw [L.pre_card hs,Nat.cast_succ] at h
  change L.dev m + 1 ≤ τ + ∑ j ∈ range (m+1), (overlap S B (L.atPos (m-j)) -
    lastP B (L.atPos (m-j)) * (L.h m - mean S (L.atPos (m-j)) + τ))
  rw [L.rev_sum p.valid (fun x => overlap S B x - lastP B x * (L.h m - mean S x + τ))]
  have he (x : P) : lastP B x * (L.h m - mean S x + τ) =
      lastP B x * (L.h m+τ) - lastP B x * mean S x := by ring
  simp_rw [he,sum_sub_distrib]
  rw [← sum_mul,lastP_sum hb]
  unfold dev
  linarith only [h]

theorem peak_prices (p : L.Peak m) (j : ℕ) (hj : j < m)
    (hg : 0 < overlap S (L.pre (m+1)) (L.atPos (m-(j+1)))) :
    let i := m-(j+1)
    let x := L.atPos i
    let B := L.pre (m+1)
    Prices (overlap S B x - lastP B x*((L.h m-L.h i)-(L.h m-L.h (m-j))))
      (lastP B x) (L.w i) := by
  have hm := p.valid
  have hi : m-(j+1) < m-j := by omega
  have ht : m-j < S.card := by omega
  have hl : 0 < lastP (L.pre (m+1)) (L.atPos (m-(j+1))) := by
    by_contra! he
    have hw := overlap_wait (L.mem (hi.trans ht)) (L.pre (m+1))
    exact hg.not_ge (hw.trans (mul_nonpos_of_nonpos_of_nonneg he
      (zero_le_one.trans (wait_one (L.mem (hi.trans ht))))))
  have hn := lastP_supp hl
  have ho := (L.cases hi ht).resolve_left fun he =>
    he.ne (hn.2 _ (L.in_pre (by omega : m-j < m+1)) he.le).symm
  dsimp
  rw [show (L.h m-L.h (m-(j+1)))-(L.h m-L.h (m-j)) =
    delta S (L.atPos (m-(j+1))) (L.atPos (m-j)) by unfold h delta;ring]
  exact ho.prices _

def motion (p : L.Peak m) : Motion where
  m := m
  D := L.dev m
  t j := L.h m - L.h (m-j)
  u j := L.w (m-j)
  mass j := lastP (L.pre (m+1)) (L.atPos (m-j))
  g j := overlap S (L.pre (m+1)) (L.atPos (m-j))
  dpos := (abs_nonneg _).trans (p.max m p.valid)
  zero := by simp
  one j _ := L.one (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)
  upper j _ := L.peak_wait p (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)
  close j hj := by
    have h := (abs_le.mp (p.max (m-j) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid))).2
    unfold dev at h
    rw [Nat.cast_sub hj] at h
    linarith
  far j hj := by
    have h := (abs_le.mp (p.max (m-j) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid))).1
    unfold dev at *
    rw [Nat.cast_sub hj] at h
    linarith
  spread i j hij hj := by
    have h := L.spread_to (show m-j ≤ m-i by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)
    rw [show m-i-(m-j) = j-i by omega] at h
    linarith only [h]
  gap j hj := by
    rw [show (L.h m-L.h (m-(j+1)))-(L.h m-L.h (m-j)) = L.h (m-j)-L.h (m-(j+1)) by ring]
    exact (L.pair (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)).flip
  end_space := by
    rw [Nat.sub_self]
    have hm := (abs_nonneg _).trans (p.max m p.valid)
    have he : L.w 0 ≤ L.h 0 := wait_lower (L.mem (Nat.zero_le m |>.trans_lt p.valid))
    unfold dev at hm
    linarith
  mass_pos _ _ := lastP_nonneg _ _
  ceiling _ _ := overlap_cap (L.mem (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)) _
  time _ _ := overlap_wait (L.mem (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.valid)) _
  priced j hj := L.peak_prices p j hj
  total := L.peak_total p

end Line
end Balance
end
end

/- FirstCap -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Balance.Motion

variable (M : Motion) {i j : ℕ} {τ : ℝ}

def earn (τ : ℝ) (j : ℕ) := M.g j - M.mass j*(M.t j+τ)
def tally (j : ℕ) := ∑ i ∈ Ico 2 (j+1), max (M.earn 0 i) 0
def growth (x : ℝ) := 0.66*exp (3/8*x)

theorem spaced (hj : j ≤ M.m) : psi j ≤ M.t j := by
  have he := M.spread 0 j (by omega) hj
  simpa only [Nat.sub_zero,M.zero,sub_zero] using he

theorem tpos (hj : j ≤ M.m) : 0 ≤ M.t j := by
  have he := M.spaced hj
  exact le_trans (show 0 ≤ psi j from le_trans (by positivity : (0:ℝ) ≤ 2*j/3) (le_max_left ..)) he

theorem earn_cap (hj : j ≤ M.m) (ht : 0 ≤ τ) : M.earn τ j ≤ 1 := by
  exact (sub_le_self _ (mul_nonneg (M.mass_pos _ hj) (add_nonneg (M.tpos hj) ht))).trans
    (M.ceiling j hj)

theorem earn_time (hj : j ≤ M.m) : M.earn τ j ≤ M.mass j*(M.u j-M.t j-τ) := by
  unfold earn
  linarith only [M.time j hj]

theorem earn_pos (hj : j ≤ M.m) (he : 0 < M.earn τ j) : 0 < M.u j-M.t j-τ := by
  by_contra! hh
  exact he.not_ge ((M.earn_time hj).trans (mul_nonpos_of_nonneg_of_nonpos (M.mass_pos j hj) hh))

theorem earn_fraction (hj : j ≤ M.m) (ht : 0 ≤ τ) (he : 0 < M.earn τ j) :
    M.u j*M.earn τ j ≤ M.u j-M.t j-τ := by
  have h₁ := mul_le_mul_of_nonneg_left (M.earn_time (τ := τ) hj) (add_nonneg (M.tpos hj) ht)
  have h₂ := mul_le_mul_of_nonneg_right
    (show M.earn τ j ≤ 1-M.mass j*(M.t j+τ) from sub_le_sub (M.ceiling _ hj) le_rfl)
    (M.earn_pos hj he).le
  linarith only [h₁,h₂]

theorem increment (hi : i+1 ≤ M.m) (he : 0 < M.earn 0 (i+1)) :
    3/8*M.t (i+1)*M.earn 0 (i+1) ≤ M.t (i+1)-M.t i := by
  have h₁ := M.earn_fraction hi le_rfl he
  have hp := M.tpos hi
  have h₂ : 4*M.t (i+1)*M.earn 0 (i+1) ≤ M.u (i+1) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (M.one _ hi))
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,sq_nonneg (M.u (i+1)-2*M.t (i+1))]
  linarith only [h₂,M.one _ hi,(M.gap i hi).b1_0,le_max_right (M.u i) (M.u (i+1))]

theorem advance {x t t' b : ℝ} (hx : growth x ≤ t) (hb : b ≤ 1)
    (hh : 3/8*t'*b ≤ t'-t) : growth (x+b) ≤ t' := by
  have hi : 0 < 1-3/8*b := by linarith only [hb]
  apply le_of_mul_le_mul_right _ hi
  have ha := add_one_le_exp (-(3/8*b))
  have he := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ growth (x+b) by unfold growth;positivity)
  have hf : growth (x+b)*exp (-(3/8*b)) = growth x := by
    rw [growth,mul_assoc,← exp_add,show 3/8*(x+b)+ -(3/8*b)=3/8*x by ring,growth]
  rw [hf] at he
  linarith only [he,hx,hh]

theorem grow (hi : 1 ≤ i) (hm : i ≤ M.m) :
    growth (M.tally i) ≤ M.t i ∧ 0.0938*growth (M.tally i) ≤ M.D+0.547 := by
  induction i, hi using Nat.le_induction with
  | base =>
    have he : 2/3 ≤ M.t 1 := by simpa only [M.zero,sub_zero] using (M.gap 0 hm).short
    have h : growth (M.tally 1) = 0.66 := by norm_num [tally,growth]
    rw [h]
    exact ⟨by linarith,by linarith [M.dpos]⟩
  | succ i hi ih =>
    have h₁ := ih (by omega)
    have h₂ : M.tally (i+1) = M.tally i + max (M.earn 0 (i+1)) 0 :=
      sum_Ico_succ_top (by omega) _
    rw [h₂]
    rcases le_or_gt (M.earn 0 (i+1)) 0 with he|he
    · rw [max_eq_right he,add_zero]
      exact ⟨by linarith only [h₁.1,(M.gap i hm).short],h₁.2⟩
    rw [max_eq_left he.le]
    have h₃ := advance h₁.1 (M.earn_cap hm le_rfl) (M.increment hm he)
    exact ⟨h₃,by linarith only [h₃,M.earn_pos hm he,M.upper _ hm]⟩

theorem tally_lower (hm : 1 ≤ M.m) : M.D-1 ≤ M.tally M.m := by
  have he := M.total 0
  have ht : M.D+1 ≤ ∑ j ∈ range (M.m+1), M.earn 0 j := by simpa only [earn,zero_add] using he
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ M.m+1 by omega),sum_range_succ,sum_range_succ,
    sum_range_zero] at ht
  have hh : (∑ k ∈ Ico 2 (M.m+1), M.earn 0 k) ≤ M.tally M.m :=
    sum_le_sum fun _ _ => le_max_left .. 
  linarith only [hh,ht,M.earn_cap hm (le_refl 0),M.earn_cap (Nat.zero_le M.m) (le_refl 0)]

theorem growth_large {x : ℝ} (hx : 16 ≤ x) : x+1+0.547 < 0.0938*growth x := by
  have h : (350:ℝ) ≤ exp 6 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 6
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_one] at he
    exact le_trans (by norm_num) he
  have ha := add_one_le_exp (3/8*x-6)
  have he := mul_le_mul h ha (show 0 ≤ 3/8*x-6+1 by linarith) (exp_pos _).le
  rw [← exp_add,show 6+(3/8*x-6)=3/8*x by ring] at he
  unfold growth
  linarith only [hx,he]

theorem preliminary : M.D ≤ 17 := by
  rcases Nat.eq_zero_or_pos M.m with h|h
  · have he := M.total 0
    have hb := M.earn_cap (Nat.zero_le M.m) (le_refl 0)
    rw [h,sum_range_one] at he
    unfold earn at hb
    linarith only [hb,he]
  have he := M.tally_lower h
  by_contra! hh
  linarith only [he,(M.grow h le_rfl).2,growth_large (show 16 ≤ M.tally M.m by linarith only [hh,he])]

end Balance.Motion
end
end

/- Ticks -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
noncomputable section
namespace Balance.Relay

def tick (n : ℕ) : ℝ := n / 600000

variable {a b c : ℕ} {x y d : ℝ}

theorem tick_le : tick a ≤ tick b ↔ a ≤ b := by
  unfold tick
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

theorem tick_mono (h : a ≤ b) : tick a ≤ tick b := tick_le.mpr h

theorem tick_add (a b : ℕ) : tick (Nat.add a b) = tick a + tick b := by
  change tick (a+b) = _
  simp [tick,add_div]

theorem tick_sub (hx : 0 ≤ x) (he : tick a - tick b ≤ x) :
    tick (Nat.sub a b) ≤ x := by
  change tick (a-b) ≤ _
  rcases le_total b a with h|h
  · simpa only [tick,Nat.cast_sub h,sub_div] using he
  · simpa [Nat.sub_eq_zero_of_le h,tick] using hx

theorem tick_mx : tick (mx a b) ≤ x ↔ tick a ≤ x ∧ tick b ≤ x := by
  simp only [mx,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i h
    exact ⟨fun t => ⟨(tick_mono h).trans t,t⟩,And.right⟩
  · rename_i h
    exact ⟨fun t => ⟨t,(tick_mono (le_of_not_ge h)).trans t⟩,And.left⟩

theorem tick_floor (a c : ℕ) :
    tick (Nat.div (Nat.mul c a) 10000) ≤ c / 10000 * tick a := by
  have h : (↑(c*a/10000 : ℕ) : ℝ)*10000 ≤ c* (a:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (c*a) 10000
  change tick (c*a/10000) ≤ _
  unfold tick
  linarith only [h]

theorem tick_one : tick 600000 = 1 := by norm_num [tick]
theorem tick_full (j : ℕ) : tick (Nat.mul j 600000) = j := by
  change tick (j*600000) = _
  norm_num [tick]

theorem first_gap (h : WaitSeparation x y d) (ha : tick a ≤ max x y) :
    tick (m1 a) + 0.0938 * max x y ≤ d := by
  simp only [m1,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b1_6 (le_max_iff.mpr he)]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b1_5 (le_max_iff.mpr he)]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b1_4 (le_max_iff.mpr he)]
  norm_num [tick]
  linarith only [h.b1_0]

theorem second_gap (h : WaitSeparation x y d) (ha : tick a ≤ x+y) :
    tick (m2 a) + 0.0735 * (x+y) ≤ d := by
  simp only [m2,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b2_10 he]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b2_8 he]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b2_7 he]
  split
  · rename_i h₁
    have he := (tick_mono h₁).trans ha
    norm_num [tick] at he ⊢
    linarith only [h.b2_6 he]
  norm_num [tick]
  linarith only [h.b2_0]

theorem space_gap (h : WaitSeparation x y d) (ha : tick a ≤ x) (hb : tick b ≤ y) :
    tick (space a b) ≤ d := by
  have hr := tick_mx.mpr ⟨ha.trans (le_max_left x y),hb.trans (le_max_right x y)⟩
  have hs : tick (Nat.add a b) ≤ x+y := (tick_add ..).le.trans (add_le_add ha hb)
  simp only [space,tick_mx,tick_add]
  refine ⟨?_,?_,?_⟩
  · norm_num [tick]
    exact h.short
  · linarith only [hr,first_gap h hr,tick_floor (mx a b) 938]
  · linarith only [hs,second_gap h hs,tick_floor (Nat.add a b) 735]

end Balance.Relay
end
end

/- RelayBound -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

noncomputable section
namespace Balance.Relay

variable {M : Motion} {C : Rule} {i j w : ℕ}

structure Safe (M : Motion) (C : Rule) : Prop where
  cap : M.D ≤ tick C.D
  top : tick C.D + 0.547 < 0.0938 * tick C.W

theorem Safe.wait (h : Safe M C) (hj : j ≤ M.m) : M.u j < tick C.W := by
  linarith only [h.cap,h.top,M.upper _ hj]

theorem Safe.low_bound (h : Safe M C) (hj : j ≤ M.m) :
    tick (low C j) ≤ M.t j := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (M.spaced hj)
  simp only [low,tick_mx]
  refine ⟨?_,tick_sub (M.tpos hj) ?_,tick_sub (M.tpos hj) ?_⟩
  · change tick (j*400000) ≤ _
    unfold tick
    push_cast
    linarith only [h₁]
  · change tick (j*450000) - tick 100000 ≤ _
    unfold tick
    push_cast
    linarith only [h₂]
  · change tick (j*600000) - tick (C.D*2) ≤ _
    have he := h.cap
    unfold tick at he ⊢
    push_cast
    linarith only [M.far j hj,he]

theorem later (hi : i ≤ j) (hj : j ≤ M.m) :
    M.t i + 3/4*((j:ℝ)-i) ≤ M.t j + 1/6 := by
  have he := (max_le_iff.mp (M.spread i j hi hj)).2
  rw [Nat.cast_sub hi] at he
  linarith only [he]

theorem advance_bound (hj : j ≤ M.m) (hw : tick w ≤ M.u j) :
    M.t j + tick (space w 600000) ≤ (j:ℝ)+1 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    have ho := M.one _ le_rfl
    have hg := space_gap (WaitSeparation.comparable ho le_rfl ho) hw tick_one.le
    linarith only [M.end_space,hg]
  have hg := space_gap (M.gap j h) hw (tick_one.le.trans (M.one _ h))
  have hc := M.close _ h
  rw [Nat.cast_succ] at hc
  linarith only [hg,hc]

end Balance.Relay
end
end

/- Lines -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

noncomputable section
namespace Balance.Relay

variable {j m x v y z z' p n b e : ℕ} {E r : ℝ}

theorem mix_pay (h : mixture z z' b p e n = true)
    (hp : E ≤ b + r*p) (hn : E ≤ e - r*n) : z+E ≤ z' := by
  simp only [mixture,Bool.and_eq_true,Nat.ble_eq] at h
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast h.1
  have h₂ : ((z:ℝ)+b)*n + (z+e)*p ≤ z'*(p+(n:ℝ)) := by
    change 1 ≤ p ∧ (z+b)*n + (z+e)*p ≤ z'*(p+n) at h
    exact_mod_cast h.2
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)+n by positivity)
  linarith only [h₂,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg p)]

theorem sub_pay (hr : 0 ≤ r) (h : E ≤ b + r*((p:ℝ)-n)) :
    E ≤ b + r*↑(Nat.sub p n) := by
  change E ≤ b + r*↑(p-n)
  rcases le_total n p with h₁|h₁
  · rwa [Nat.cast_sub h₁]
  · rw [Nat.sub_eq_zero_of_le h₁,Nat.cast_zero]
    exact h.trans (by gcongr; exact sub_nonpos.mpr (by exact_mod_cast h₁))

theorem minus_pay (he : p ≤ n) (h : E ≤ b + r*((p:ℝ)-n)) :
    E ≤ b - r*↑(Nat.sub n p) := by
  change E ≤ b - r*↑(n-p)
  rw [Nat.cast_sub he]
  linarith only [h]

structure Lines (j v x y : ℕ) (E r : ℝ) : Prop where
  pos : 0 ≤ r
  lo : E ≤ 0 + r*((v:ℝ)-(x+405000))*1000
  hi : E ≤ 600000 - r*((x:ℝ)+405000)*1000
  a : j ≠ 0 → E ≤ 372000 - r*((y:ℝ)+546600)*1000
  b : j ≠ 0 → E ≤ 150600 + r*(497*v-((y:ℝ)+578400)*1000)
  c : j ≠ 0 → E ≤ 46200 + r*(772*v-((y:ℝ)+631800)*1000)

theorem negate (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem price_pay (h : price j m v x y z z' = true) (L : Lines j v x y E r) :
    z+E ≤ z' := by
  let p := (v-(x+405000))*1000
  have lo : E ≤ (↑(0:ℕ):ℝ)+r*p := by
    have he : E ≤ (↑(0:ℕ):ℝ)+r*(↑(v*1000:ℕ)-↑((x+405000)*1000:ℕ)) := by
      push_cast
      linarith only [L.lo]
    have hh := sub_pay L.pos he
    change E ≤ (↑(0:ℕ):ℝ)+r*↑(v*1000-(x+405000)*1000) at hh
    rwa [← Nat.sub_mul] at hh
  simp only [price,Bool.cond_eq_ite,Nat.beq_eq] at h
  split at h
  · apply mix_pay h lo
    change E ≤ (↑(600000:ℕ):ℝ) - r*↑((x+405000)*1000:ℕ)
    push_cast
    linarith only [L.hi]
  simp only [Bool.and_eq_true,negate,Nat.beq_eq] at h
  have ha : E ≤ (↑(372000:ℕ):ℝ) - r*↑((y+546600)*1000:ℕ) := by
    push_cast
    linarith only [L.a h.1]
  have hb : E ≤ (↑(150600:ℕ):ℝ) + r*(↑(497*v:ℕ)-↑((y+578400)*1000:ℕ)) := by
    push_cast
    exact L.b h.1
  have hc : E ≤ (↑(46200:ℕ):ℝ) + r*(↑(772*v:ℕ)-↑((y+631800)*1000:ℕ)) := by
    push_cast
    exact L.c h.1
  obtain ⟨_,h⟩ := h
  split at h
  · exact mix_pay h lo ha
  split at h
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact mix_pay h.2 lo (minus_pay h.1 hb)
  split at h
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact mix_pay h.2 lo (minus_pay h.1 hc)
  split at h
  · exact mix_pay h (sub_pay L.pos hb) ha
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  exact mix_pay h.2 (sub_pay L.pos hc) (minus_pay h.1 hb)

end Balance.Relay
end
end

/- RelayPay -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

noncomputable section
namespace Balance.Relay

variable {M : Motion} {j x y v z z' m : ℕ}

def active (M : Motion) (j : ℕ) := j = 0 ∨ 0 < M.earn 0.675 j

theorem price_lines (hj : j ≤ M.m) (he : active M j)
    (hx : tick x ≤ M.t j) (hy : j ≠ 0 → tick y ≤ M.t (j-1)) (hv : M.u j ≤ tick v) :
    Lines j v x y (600000*M.earn 0.675 j) (M.mass j/1000) := by
  have hm := M.mass_pos _ hj
  have ha (h : j ≠ 0) :
      Prices (M.g j - M.mass j*(M.t j-M.t (j-1))) (M.mass j) (M.u j) := by
    obtain _|k := j
    · contradiction
    have g := Or.resolve_left he h
    have hg : 0 < M.g (k+1) := by
      unfold Motion.earn at g
      linarith only [g,mul_nonneg hm (add_nonneg (M.tpos hj) (by norm_num : (0:ℝ) ≤ 0.675))]
    exact M.priced k hj hg
  have hb (h : j ≠ 0) := mul_le_mul_of_nonneg_left (hy h) hm
  have hc := mul_le_mul_of_nonneg_left hx hm
  have hd := mul_le_mul_of_nonneg_left hv hm
  unfold tick at hb hc hd
  unfold Motion.earn
  constructor
  · positivity
  · linarith only [M.time _ hj,hc,hd]
  · linarith only [M.ceiling _ hj,hc]
  · intro h
    linarith only [(ha h).first,hb h]
  · intro h
    linarith only [(ha h).second,hb h,hd]
  · intro h
    linarith only [(ha h).third,hb h,hd]

theorem step_pay (hj : j ≤ M.m) (he : active M j)
    (hx : tick x ≤ M.t j) (hy : j ≠ 0 → tick y ≤ M.t (j-1)) (hv : M.u j ≤ tick v)
    (hp : price j m v x y z z' = true) : tick z + M.earn 0.675 j ≤ tick z' := by
  have he := price_pay hp (price_lines hj he hx hy hv)
  unfold tick
  linarith only [he]

end Balance.Relay
end
end

/- RelayFoot -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
noncomputable section
namespace Balance.Relay

variable {M : Motion} {C : Rule} {j w a t q v d X Y : ℕ} {s : Cell}

def prefixSum (M : Motion) (j : ℕ) := ∑ i ∈ range j, M.earn 0.675 i

structure Foot (M : Motion) (j t a q : ℕ) : Prop where
  time : tick t ≤ M.t j
  wait : tick a ≤ M.u j
  later : ∀ k, j ≤ k → k ≤ M.m → tick q + 3/4*((k:ℝ)-j) ≤ M.t k + 1/6

structure Bound (M : Motion) (C : Rule) (j : ℕ) (s : Cell) : Prop where
  pay : prefixSum M j ≤ tick s.z
  cap : s.z ≤ C.K
  trail : j ≠ 0 → Foot M (j-1) s.t s.a s.q

def Ready (M : Motion) (C : Rule) (j X : ℕ) :=
  ∃ i, i < size X ∧ Bound M C j (get X i)

theorem prefix_next (M : Motion) (j : ℕ) :
    prefixSum M (j+1) = prefixSum M j + M.earn 0.675 j := sum_range_succ .. 

theorem start (M : Motion) (C : Rule) : Ready M C 0 1 := by
  refine ⟨0,by decide,?_⟩
  have he : (get 1 0).z = 0 := by decide
  constructor
  · simp [he,prefixSum,tick]
  · rw [he]
    omega
  · simp

theorem arrived (h : accept C Y d t a q = true) (hf : Foot M j t a q)
    (hp : prefixSum M (j+1) ≤ tick (get Y (Nat.sub d 1)).z) :
    Ready M C (j+1) Y := by
  simp only [accept,Bool.and_eq_true,Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hd,hs⟩,ht⟩,ha⟩,hq⟩,hz⟩
  refine ⟨d-1,by omega,hp,hz,fun _ => ?_⟩
  rw [Nat.add_sub_cancel]
  refine ⟨(tick_mono ht).trans hf.time,(tick_mono ha).trans hf.wait,?_⟩
  intro k hk hm
  exact (add_le_add_left (tick_mono hq) _).trans (hf.later k hk hm)

theorem at_past (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j s) (h : j ≠ 0) :
    tick (past C j s) ≤ M.t (j-1) := by
  simp only [past,Bool.cond_eq_ite,Nat.beq_eq,h,ite_false]
  exact tick_mx.mpr ⟨(B.trail h).time,H.low_bound (show j-1 ≤ M.m by omega)⟩

theorem at_plane (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j s)
    (hw : tick w ≤ M.u j) :
    tick (plane C j (past C j s) s.a w) ≤ M.t j := by
  simp only [plane,Bool.cond_eq_ite,Nat.beq_eq]
  split
  · simpa [tick] using M.tpos hj
  rename_i h
  have hg := M.gap (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hg
  have hs := space_gap hg (B.trail h).wait hw
  apply tick_mx.mpr
  refine ⟨H.low_bound hj,?_⟩
  rw [tick_add]
  exact (add_le_add (at_past H hj B h) hs).trans (by linarith)

theorem reset (_hj : j ≤ M.m) (ht : tick t ≤ M.t j) (hw : tick a ≤ M.u j) :
    Foot M j t a t := by
  refine ⟨ht,hw,?_⟩
  intro k hk hm
  exact (add_le_add_left ht _).trans (later hk hm)

theorem forecast (hj : j ≤ M.m) (B : Bound M C j s) (hn : j ≠ 0) :
    tick (Nat.add s.q 350000) ≤ M.t j := by
  have he := (B.trail hn).later j (by omega) hj
  rw [Nat.cast_sub (by omega),Nat.cast_one] at he
  rw [tick_add]
  have hh : tick 350000 = 7/12 := by norm_num [tick]
  linarith only [hh,he]

theorem extend (hj : j ≤ M.m) (B : Bound M C j s) (hn : j ≠ 0)
    (ht : tick t ≤ M.t j) : Foot M j t 600000 (mx t (Nat.add s.q 450000)) := by
  refine ⟨ht,tick_one.le.trans (M.one _ hj),?_⟩
  intro k hk hm
  rw [← le_sub_iff_add_le,tick_mx,tick_add]
  have he := (B.trail hn).later k (by omega) hm
  rw [Nat.cast_sub (by omega),Nat.cast_one] at he
  have hh : tick 450000 = 3/4 := by norm_num [tick]
  constructor
  · linarith only [ht,later hk hm]
  · linarith only [hh,he]

end Balance.Relay
end
end

/- RelayStep -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

noncomputable section
namespace Balance.Relay

variable {M : Motion} {C : Rule} {j w n m P v d X Y : ℕ} {s : Cell}

theorem skip_sound (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j s)
    (he : ¬active M j) (h : skip C j Y (past C j s) s d = true) :
    Ready M C (j+1) Y := by
  have hn := not_or.mp he
  have ht := at_plane H hj B (tick_one.le.trans (M.one _ hj))
  have hx := tick_mx.mpr ⟨ht,forecast hj B hn.1⟩
  simp only [skip,Bool.or_eq_true,Bool.and_eq_true,negate,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with (e|e)|⟨ha,hc⟩
  · exact (hn.1 e).elim
  · exact (e (tick_le.mp ((hx.trans (M.close j hj)).trans_eq (tick_full j).symm))).elim
  apply arrived ha (extend hj B hn.1 hx)
  rw [prefix_next]
  exact (add_le_of_nonpos_right (le_of_not_gt hn.2)).trans (B.pay.trans (tick_mono hc))

theorem segment_sound (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j s)
    (he : active M j) (hw : tick w ≤ M.u j) (hv : M.u j ≤ tick v)
    (h : segment C j Y (past C j s) s w v d m = true) :
    Ready M C (j+1) Y := by
  have hx := at_plane H hj B hw
  simp only [segment,Bool.or_eq_true,Bool.and_eq_true,negate,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with ((h|h)|⟨hn,h⟩)|⟨ha,hc⟩
  · exact (h (tick_le.mp ((hx.trans (M.close j hj)).trans_eq (tick_full j).symm))).elim
  · exfalso
    apply h
    rw [← tick_le,tick_add,tick_full,Nat.cast_succ]
    exact (add_le_add_left hx _).trans (advance_bound hj hw)
  · have hu := hv.trans (tick_mono h)
    rw [tick_add] at hu
    have ht : tick 405000 = 0.675 := by norm_num [tick]
    linarith only [M.earn_pos hj (Or.resolve_left he hn),hu,hx,ht]
  apply arrived ha (reset hj hx hw)
  rw [prefix_next]
  exact (add_le_add_left B.pay _).trans (step_pay hj he hx (at_past H hj B) hv hc)

theorem routes_sound (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j s)
    (he : active M j) (hw : tick w ≤ M.u j)
    (h : routes C j Y (past C j s) s n w P = true) :
    Ready M C (j+1) Y := by
  induction n generalizing w P with
  | zero =>
    simp only [routes,Nat.ble_eq] at h
    exact ((H.wait hj).not_ge ((tick_mono h).trans hw)).elim
  | succ n ih =>
    simp only [routes,Bool.and_eq_true] at h
    rcases le_total (M.u j) (tick (Nat.land P 134217727)) with hv|hv
    · exact segment_sound H hj B he hw hv h.1
    exact ih hv h.2

end Balance.Relay
end
end

/- RelayRun -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
noncomputable section
namespace Balance.Relay

variable {M : Motion} {C : Rule} {i j k n P X Y : ℕ} {ps : List ℕ}
  {l : List (ℕ × List ℕ)}

theorem rows_sound (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j (get X k))
    (hi : i ≤ k) (hk : k < i+n) (h : rows C j X Y n i P = true) :
    Ready M C (j+1) Y := by
  induction n generalizing i P with
  | zero => omega
  | succ n ih =>
    simp only [rows,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with e|e
    · subst i
      by_cases he : active M j
      · exact routes_sound H hj B he (tick_one.le.trans (M.one _ hj)) h.1.2
      · exact skip_sound H hj B he h.1.1
    · exact ih e (by omega) h.2

theorem blocks_sound (H : Safe M C) (hj : j ≤ M.m) (B : Bound M C j (get X k))
    (hi : i ≤ k) (hk : k < size X) (h : blocks C j X Y ps i = true) :
    Ready M C (j+1) Y := by
  induction ps generalizing i with
  | nil =>
    simp only [blocks,Nat.beq_eq] at h
    omega
  | cons P ps ih =>
    simp only [blocks,Bool.and_eq_true] at h
    rcases lt_or_ge k (i+Nat.land P 255) with e|e
    · exact rows_sound H hj B hi e h.1
    exact ih e h.2

theorem tail_nonpos (H : Safe M C) (hi : j ≤ k) (hk : k ≤ M.m)
    (h : C.W ≤ Nat.add (low C j) 405000) : M.earn 0.675 k ≤ 0 := by
  have ht := (max_le_iff.mp (M.spread j k hi hk)).1
  have he := (H.wait hk).trans_le (tick_mono h)
  rw [tick_add] at he
  have hu : tick 405000 = 0.675 := by norm_num [tick]
  by_contra! ha
  linarith only [he,hu,H.low_bound (hi.trans hk),ht,M.earn_pos hk ha,
    Nat.cast_nonneg (α := ℝ) (k-j)]

theorem cap_prefix (B : Ready M C j X) : prefixSum M j ≤ tick C.K := by
  obtain ⟨_,_,h⟩ := B
  exact h.pay.trans (tick_mono h.cap)

theorem run_sound (H : Safe M C) (hj : j ≤ M.m+1) (B : Ready M C j X)
    (h : run C l j X = true) : prefixSum M (M.m+1) ≤ tick C.K := by
  induction l generalizing j X with
  | nil =>
    simp only [run,Nat.ble_eq] at h
    unfold prefixSum
    rw [← sum_range_add_sum_Ico _ hj]
    refine (add_le_of_nonpos_right ?_).trans (cap_prefix B)
    apply sum_nonpos
    intro k hk
    obtain ⟨hi,hk⟩ := mem_Ico.mp hk
    exact tail_nonpos H hi (by omega) h
  | cons r l ih =>
    obtain ⟨Y,ps⟩ := r
    rcases hj.eq_or_lt with e|e
    · subst j
      exact cap_prefix B
    obtain ⟨k,hk,B⟩ := B
    simp only [run,Bool.and_eq_true] at h
    exact ih e (blocks_sound H (by omega) B (Nat.zero_le _) hk h.1) h.2

theorem improved (H : Safe M C) (h : run C l 0 1 = true) : M.D ≤ tick C.K - 0.325 := by
  have he := run_sound H (Nat.zero_le _) (start M C) h
  have ht : M.D+1 ≤ 0.675 + prefixSum M (M.m+1) := M.total _
  linarith only [he,ht]

end Balance.Relay
end
end
