import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Kernel
-- SPDX-License-Identifier: Apache-2.0

/-! ### Original06 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### ReverseAt -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def revLength (C D N R S : ℝ) (a : ℤ) (l : ℕ) :=
  N/l + turn C D N R S a * (1+8*D^2*R)

lemma length_pos (e : Params C D N R S a k) (l : ℕ) :
    0 ≤ revLength C D N R S a l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold revLength turn
  positivity

theorem rev_at (e : Params C D N R S a k)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (hm : r ∈ band R) (hs : s ∈ band S) (u v : ℕ) :
    ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      260 * revLength C D N R S a l *
        ((W 1)^2 * load (pairs D C 1 0 0 s r) (freq (-a*l) s r)) := by
  obtain ⟨hc,hd,hn,hr,hS,_⟩ := e.basic
  have h₁ := Nat.cast_pos.mp (hr.trans (band_range hr hm).1)
  have h₂ := Nat.cast_pos.mp (hS.trans (band_range hS hs).1)
  have hl' : 0 < l := (mem_Icc.mp hl).1
  have he : ∀ i ∈ pairs D C 1 0 0 s r, flipped C D k u v r s l g 0 i = 0 := by
    intro b _
    rw [flipped]
    split_ifs
    · simp only [entry,zero_mul,Nat.cast_zero]
      apply hbox
      exact .inr (.inr (.inr (.inr (.inl (by norm_num)))))
    · rfl
  have hh := near_move (by positivity) (freq_separated (D:=C) hd hr hm (-a*l) 1 0 0 s)
    (rev_tilt e hm hs l) he (X:=N/l) (B:=W 1)
    (fun n b _ => flipped_step hg hw k u v r s l n b hn)
    (hw 1).le (by positivity) (by positivity) (rev_turn e hl).le
  rw [one_div,one_div,inv_inv] at hh
  simp_rw [rev_kernel h₁ h₂ hbox]
  exact hh

end
end MovingKloosterman

/-! ### ReverseTotal -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem rev_line (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (hs : s ∈ band S) (u v : ℕ) :
    ∑ r ∈ band R, ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      260 * revLength C D N R S a l * ((W 1)^2 * (16*T^3*(D*C*R+C^2))) := by
  obtain ⟨hc,hd,hn,hr,hS,_⟩ := e.basic
  have e' : Params D C N S R (-a) k := ⟨e.hd,e.hc,e.hn,e.hs,e.hr,neg_ne_zero.mpr e.ha,e.hk⟩
  have hh := scale_l e' hl
  rw [show scale D C N S R (-a) k = scale C D N R S a k by
    unfold scale; rw [Int.natAbs_neg];ring] at hh
  have h := load_sum ht e.hd hc hr (e'.numerator hl).1 hh 1 0 0 s
  refine (sum_le_sum fun r hm => rev_at e hg hbox hw hl hm hs u v).trans ?_
  simp_rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (mul_nonneg (by norm_num) (length_pos e l))

lemma rev_sum (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (u v : ℕ) :
    energy (N/l) R S (indexed l (kernel C D a k u v g)) ≤
      8320 * (W 1)^2*T^3 * (revLength C D N R S a l * S * (D*C*R+C^2)) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := ht.pos
  have hu := length_pos e l
  have h := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  unfold energy
  simp_rw [sum_comm (s:=band R) (t:=band S)]
  rw [sum_comm]
  refine (upper_sum h (by positivity : 0 ≤ 260 * revLength C D N R S a l *
    ((W 1)^2 * (16*T^3*(D*C*R+C^2)))) (fun s hh =>
      (sum_comm ..).le.trans (rev_line e ht hg hbox hw hl hh u v))).trans_eq ?_
  ring

end
end MovingKloosterman

/-! ### PartEnvelope -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

lemma part_expense (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hd : d ∈ partA N a.natAbs) (u v : ℕ) :
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * expense C D (N/d) R S := by
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have ht0 := ht.pos
  have ht1 := ht.one
  have h : ((partB N a.natAbs d).card:ℝ) ≤ N/d :=
    range_card (by positivity) (filter_subset _ _)
  have h' := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have hp : 0 ≤ (lineCost W * (12 * T^3))^2 * (8 * T * (D^2 + C^3*S^2)) := by positivity
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*R) hp)
    (fun m hm => upper_sum h' hp (fun r _ =>
      kernel_sq_sum e ht hg hbox hw (part_product hn hd hm) u v r))).trans ?_
  unfold expense
  refine (le_mul_of_one_le_right (by positivity) ht1).trans_eq ?_
  ring

lemma part_sparse (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j) (d u v : ℕ) :
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * sparseCost C D (N/d) R S k := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have h1 : ((partB N a.natAbs d).card:ℝ) ≤ N/d :=
    range_card (by positivity) (filter_subset _ _)
  have h2 := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have h3 := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  have h4 : 0 ≤ (width C k * (width D k * W 0))^2 := sq_nonneg _
  refine (upper_sum h1 (mul_nonneg (by positivity : 0 ≤ 2*R) (mul_nonneg (by positivity :
    0 ≤ 2*S) h4)) (fun m _ => upper_sum h2 (mul_nonneg (by positivity) h4)
      fun r _ => upper_sum h3 h4 (fun s _ => pow_le_pow_left₀ (norm_nonneg _)
        (kernel_trivial e hg hw u v (m*d) r s) 2))).trans ?_
  have hw' : 2*W 0 ≤ 48 * lineCost W * T^4 := by
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (by norm_num) (lineCost_pos hw).le)
      (one_le_pow₀ ht.one))
    unfold lineCost
    linarith [hw 0,hw 1]
  have h0 := hw 0
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hw' 2) (by unfold sparseCost; positivity))
  unfold sparseCost
  ring

def cheapest (C D N R S : ℝ) (k : ℕ) :=
  min (columnCost C D N R S) (envelope C D N R S k)

lemma part_minimum (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hd : d ∈ partA N a.natAbs) (u v : ℕ) :
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * cheapest C D (N/d) R S k := by
  rw [cheapest,envelope,mul_min_of_nonneg _ _ (sq_nonneg _),mul_min_of_nonneg _ _ (sq_nonneg _)]
  exact le_min ((mass_le ..).trans (column_energy e ht hg hbox hw (mem_filter.mp hd).1 u v))
    (le_min (part_expense e ht hg hbox hw hd u v) (part_sparse e ht hg hw d u v))


end
end MovingKloosterman

/-! ### Original07 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### PartCore -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

def Expensive (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  4 * prize C D N R S a k d < cheapest C D (N/d) R S k

def Affordable (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  cheapest C D (N/d) R S k ≤ 4 * prize C D N R S a k d

def Within (C D N R S : ℝ) (a : ℤ) (k : ℕ) :=
  ∀ d ∈ partA N a.natAbs, Affordable C D N R S a k d

theorem affordable_blocks : Blocks Affordable := by
  intro ε he W hw
  obtain ⟨H,hH,h⟩ := allowance_exists he
  have hw0 := lineCost_pos hw
  refine ⟨96 * lineCost W * H,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hbox hg
  obtain ⟨T,ht,he'⟩ := h _ e.scale_lower.1
  rw [mul_assoc (96 * lineCost W) H,←he']
  refine (part_minimum e ht hg hbox hw hd u v).trans ?_
  unfold Affordable at hp
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (48 * lineCost W * T^4))).trans_eq ?_
  ring

theorem within_claim : Claim Within :=
  claim_of_blocks (affordable_blocks.restrict (fun _ hd hp => hp _ hd))

theorem first_blocks : First ↔ Blocks Expensive := by
  constructor
  · intro hf
    have h : Claim (fun _ _ _ _ _ _ _ => True) := by
      intro ε he W hw
      obtain ⟨K,hK,h⟩ := hf ε he W hw
      refine ⟨K,hK,?_⟩
      intro C D N R S a k u v hc hd hn hr hs ha hk hcop _
      exact h C D N R S a k u v hc hd hn hr hs ha hk hcop
    exact (blocks_of_claim h).restrict (fun _ _ _ => trivial)
  · intro hf
    have hh : Claim Outside := claim_of_blocks
      ((affordable_blocks.join hf).restrict (fun _ _ _ => le_or_gt _ _))
    exact outside_iff.mpr hh

lemma part_floor (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    budget C D N R S a k ≤ prize C D N R S a k d := add_le_add_left (mul_le_mul_of_nonneg_left (floor_le_part e hd) (by positivity)) _

lemma sector_within (e : Params C D N R S a k) (hs : Sector C D N R S a k) :
    Within C D N R S a k := by
  intro d hd
  obtain ⟨hC,hD,hN,hR,hS,_⟩ := e.basic
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have h₂ := div_le_self hN.le h₁
  refine (min_le_right ..).trans ?_
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (part_floor e hd) (by norm_num)))
  unfold envelope expense sparseCost
  gcongr


end
end MovingKloosterman

/-! ### PartWide -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

lemma prize_simple (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    C*S*(R*S+N/d)*(C+R*D) + a.natAbs*S*N*R + diagonal C D N R S ≤
      prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht : 0 ≤ theta := by norm_num [theta]
  unfold prize partTerm
  exact add_le_add
    ((le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hd' ht)).trans
      (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (Real.one_le_rpow ha ht))))
    (le_mul_of_one_le_left (diagonal_lower e).2 (one_le_pow₀ hk))

lemma prize_each (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    (N/d)*R*(C*D*S) ≤ prize C D N R S a k d ∧
    D^2*N*R ≤ prize C D N R S a k d ∧
    C^2*D*S*Real.sqrt (R*(R*S+N)) ≤ prize C D N R S a k d ∧
    (R*S)*R*(C*D*S) ≤ prize C D N R S a k d ∧
    a.natAbs*S*N*R ≤ prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have h := prize_simple e hd
  unfold diagonal at h
  have h₁ : 0 ≤ C^2*D*S*Real.sqrt (R*(R*S+N)) := by positivity
  have h₂ : 0 ≤ (a.natAbs:ℝ)*S*N*R := by positivity
  have h₃ : 0 ≤ D^2*N*R := by positivity
  have h₄ : 0 ≤ C*S*(R*S+N/d)*C := by positivity
  have h₅ : 0 ≤ N/d*R*(C*D*S) := by positivity
  have h₆ : 0 ≤ R*S*R*(C*D*S) := by positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma wide_point (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hn : C^2*S ≤ N)
    (h : (C^2*S)*R*(C*D*S) ≤ prize C D N R S a k d) :
    Affordable C D N R S a k d := by
  obtain ⟨hc,hD,hN,hr,hs,_⟩ := e.basic
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have h₁ := div_le_self hN.le hd'
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add h₁ hn) (show 0 ≤ R*D^2 by positivity)
  obtain ⟨h₃,h₄,_⟩ := prize_each e hd
  unfold Affordable cheapest columnCost
  exact (min_le_left ..).trans (by linarith)

lemma wide_sqrt (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hn : C^2*R*S^2 ≤ N) : Affordable C D N R S a k d := by
  obtain ⟨hc,hD,hN,hr,hs,_⟩ := e.basic
  have ht := one_le_mul_of_one_le_of_one_le e.hr e.hs
  have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ C^2*S) ht
  refine wide_point e hd (by linarith) ?_
  have h₂ : C*R*S ≤ Real.sqrt (R*(R*S+N)) := by
    apply Real.le_sqrt_of_sq_le
    linarith [mul_le_mul_of_nonneg_left hn hr.le,show 0 ≤ R*R*S by positivity]
  refine le_trans ?_ (prize_each e hd).2.2.1
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₂ (by positivity))


end
end MovingKloosterman

/-! ### PartRange -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

lemma wide_long (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hn : C^2*S ≤ N/d) : Affordable C D N R S a k d := by
  obtain ⟨hc,hD,hN,hr,hs,_⟩ := e.basic
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  refine wide_point e hd (hn.trans (div_le_self hN.le hd')) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hr.le)
    (by positivity)).trans (prize_each e hd).1

lemma wide_extra (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hn : C^2*S ≤ N) (hs : C^2 ≤ R ∨ C*D ≤ (a.natAbs:ℝ) ∨ 1 = a.natAbs) :
    Affordable C D N R S a k d := by
  obtain ⟨hc,hD,hN,hr,hS,_⟩ := e.basic
  obtain ⟨_,_,_,h₁,h₂⟩ := prize_each e hd
  rcases hs with h|h|h
  · refine wide_point e hd hn (le_trans ?_ h₁)
    gcongr
  · refine wide_point e hd hn (le_trans ?_ h₂)
    rw [show C^2*S*R*(C*D*S) = C*D*S*(C^2*S)*R by ring]
    gcongr
  · have h₃ : d = 1 := by
      by_contra he
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
      have hpp := (mem_filter.mp hd).2 p hp hpd
      exact hp.not_dvd_one (h ▸ hpp)
    refine wide_long e hd ?_
    rwa [h₃,Nat.cast_one,div_one]

def LargeN (C D N R S : ℝ) (a : ℤ) (_ : ℕ) :=
  C^2*R*S^2 ≤ N ∨ (C^2*S ≤ N ∧ (C^2 ≤ R ∨ C*D ≤ (a.natAbs:ℝ) ∨ 1 = a.natAbs))

lemma largeN_within (e : Params C D N R S a k) (h : LargeN C D N R S a k) :
    Within C D N R S a k := by
  intro d hd
  rcases h with h|⟨h,h'⟩
  · exact wide_sqrt e hd h
  · exact wide_extra e hd h h'

theorem largeN_claim : Claim LargeN := by
  apply claim_of_blocks
  exact affordable_blocks.restrict fun e hd h => largeN_within e h _ hd

theorem unit_largeN : Claim (fun C _ N _ S a _ => a.natAbs = 1 ∧ C^2*S ≤ N) := by
  apply claim_of_blocks
  exact affordable_blocks.restrict fun e hd h => wide_extra e hd h.2 (.inr (.inr h.1.symm))

theorem all_largeN : Claim (fun C _ N R S _ _ => C^2*R*S^2 ≤ N) := by
  apply claim_of_blocks
  exact affordable_blocks.restrict fun e hd h => wide_sqrt e hd h


end
end MovingKloosterman

/-! ### ReverseCost -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def revCost (C D N R S : ℝ) (a : ℤ) (l : ℕ) :=
  (N/l+D^2*R+(a.natAbs:ℝ)*N*D/(C*S))*C*S*(C+R*D)

lemma rev_reduce (e : Params C D N R S a k) (l : ℕ) :
    revLength C D N R S a l * S * (D*C*R+C^2) ≤ 9 * revCost C D N R S a l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have h₁ : 1 ≤ D^2*R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ e.hd) e.hr
  have h₂ : 0 ≤ turn C D N R S a := by unfold turn;positivity
  have h := mul_le_mul_of_nonneg_left (by linarith : 1+8*D^2*R ≤ 9*(D^2*R)) h₂
  have h' : turn C D N R S a * (9*(D^2*R)) =
      9*(D^2*R+(a.natAbs:ℝ)*N*D/(C*S)) := by
    unfold turn
    field_simp
  rw [h'] at h
  unfold revCost
  rw [show 9*((N/l+D^2*R+(a.natAbs:ℝ)*N*D/(C*S))*C*S*(C+R*D)) =
    9*(N/l+D^2*R+(a.natAbs:ℝ)*N*D/(C*S))*S*(D*C*R+C^2) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hs.le
  unfold revLength
  linarith [show 0 ≤ N/l by positivity]

lemma rev_coef (ht : 1 ≤ T) (hw : ∀ j, 0 < W j) :
    8320 * (W 1)^2*T^3 * 9 ≤ (384 * lineCost W * T^4)^2 := by
  have h := hw 1
  rw [show 8320 * (W 1)^2*T^3 * 9 = 74880 * (W 1)^2*T^3 by ring,
    mul_pow _ (T^4),←pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_right₀ ht (by norm_num)) (by positivity) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (74880:ℝ) ≤ 384^2) (sq_nonneg _)) ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold lineCost;linarith [hw 0]) 2

theorem rev_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (u v : ℕ) :
    energy (N/l) R S (indexed l (kernel C D a k u v g)) ≤
      (384 * lineCost W * T^4)^2 * revCost C D N R S a l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have h := ht.pos
  refine (rev_sum e ht hg hbox hw hl u v).trans ?_
  refine (mul_le_mul_of_nonneg_left (rev_reduce e l)
    (by positivity : 0 ≤ 8320 * (W 1)^2*T^3)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (rev_coef ht.one hw) (by unfold revCost;positivity)

end
end MovingKloosterman

/-! ### ReverseClaim -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def Reversed (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  revCost C D N R S a d ≤ 4 * prize C D N R S a k d

def BothLarge (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  Expensive C D N R S a k d ∧ 4 * prize C D N R S a k d < revCost C D N R S a d

theorem reverse_blocks : Blocks Reversed := by
  intro ε he W hw
  obtain ⟨H,hH,h⟩ := allowance_exists he
  have hw0 := lineCost_pos hw
  refine ⟨768 * lineCost W * H,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hbox hg
  obtain ⟨T,ht,he'⟩ := h _ e.scale_lower.1
  rw [mul_assoc (768 * lineCost W) H,←he']
  refine (mass_le ..).trans ((rev_energy e ht hg hbox hw (mem_filter.mp hd).1 u v).trans ?_)
  unfold Reversed at hp
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (384 * lineCost W * T^4))).trans_eq ?_
  ring

theorem first_reversed : First ↔ Blocks BothLarge := by
  rw [first_blocks]
  constructor
  · intro hh
    exact hh.restrict (fun _ _ h => h.1)
  · intro hh
    apply (reverse_blocks.join hh).restrict
    intro C D N R S a k d _ _ he
    exact (le_or_gt _ _).imp_right (fun h => ⟨he,h⟩)

lemma rev_expand (e : Params C D N R S a k) (l : ℕ) :
    revCost C D N R S a l =
      C*S*(N/l+D^2*R)*(C+R*D) + a.natAbs*N*D*(C+R*D) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold revCost
  rw [add_mul,add_mul,add_mul]
  field_simp

end
end MovingKloosterman

/-! ### ReverseLong -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma rev_pay (e : Params C D N R S a k) (hl : l ∈ partA N a.natAbs) :
    C*S*(R*S+N/l)*(C+R*D) ≤ prize C D N R S a k l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have h := diagonal_lower e
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (a.natAbs:ℝ)*S*N*R)).trans
    ((le_add_of_nonneg_right h.2).trans (prize_simple e hl))

lemma rev_main (e : Params C D N R S a k) (hl : l ∈ partA N a.natAbs)
    (hd : D^2*R ≤ R*S+N/l)
    (ha : (a.natAbs:ℝ)*N*D*(C+R*D) ≤ 2*prize C D N R S a k l) :
    Reversed C D N R S a k l := by
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have h₀ : N/l + D^2*R ≤ 2*(R*S+N/l) := by linarith [show 0 ≤ R*S by positivity]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ C*S by positivity)) (show 0 ≤ C+R*D by positivity)
  unfold Reversed
  rw [rev_expand e]
  linarith only [h₁,ha,rev_pay e hl]

lemma rev_unit (e : Params C D N R S a k) (hl : l ∈ partA N a.natAbs)
    (ha : a.natAbs = 1) (hd : D^2*R ≤ R*S+N) : Reversed C D N R S a k l := by
  have hl' : l = 1 := by
    by_contra he
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
    exact hp.not_dvd_one (ha ▸ (mem_filter.mp hl).2 p hp hpd)
  subst l
  refine rev_main e hl (by rwa [Nat.cast_one,div_one]) ?_
  obtain ⟨h,h',_⟩ := prize_each e hl
  rw [Nat.cast_one,div_one] at h
  rw [ha,Nat.cast_one,one_mul]
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have hu := le_mul_of_one_le_right (by positivity : 0 ≤ N*D*C)
    (one_le_mul_of_one_le_of_one_le e.hr e.hs)
  linarith only [h,h',hu]

end
end MovingKloosterman

/-! ### ReverseShort -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma rev_small (e : Params C D N R S a k) (hl : l ∈ partA N a.natAbs)
    (hd : D^2 ≤ S)
    (hh : D*C ≤ S*R ∨ (a.natAbs:ℝ)*N*D ≤ C*S*(R*S+N/l)) :
    Reversed C D N R S a k l := by
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have h := mul_le_mul_of_nonneg_left hd hr.le
  refine rev_main e hl (by linarith [show 0 ≤ N/l by positivity]) ?_
  rcases hh with hh|hh
  · have hm : D*(C+R*D) ≤ 2*(S*R) := by linarith only [hh,h]
    have h' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (a.natAbs:ℝ)*N)
    linarith only [h',(prize_each e hl).2.2.2.2]
  · have h' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ C+R*D)
    linarith only [h',rev_pay e hl,prize_nn e l]

def ReverseRange (C D N R S : ℝ) (a : ℤ) (_ : ℕ) :=
  a.natAbs = 1 ∧ D^2*R ≤ R*S+N ∨
  D^2 ≤ S ∧ (D*C ≤ S*R ∨ (a.natAbs:ℝ)*N*D ≤ C*S*(R*S))

theorem reversed_claim : Claim ReverseRange := by
  apply claim_of_blocks
  apply reverse_blocks.restrict
  intro C D N R S a k l e hl hh
  rcases hh with ⟨ha,hd⟩ | ⟨hd,h⟩
  · exact rev_unit e hl ha hd
  · refine rev_small e hl hd (h.imp_right fun hu => hu.trans ?_)
    obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem short_D_claim : Claim (fun C D _ R S _ _ => D^2 ≤ S ∧ D*C ≤ S*R) := by
  apply claim_of_blocks
  exact (blocks_of_claim reversed_claim).restrict (fun _ _ h => .inr ⟨h.1,.inl h.2⟩)

theorem unit_short_D : Claim (fun _ D N R S a _ => a.natAbs = 1 ∧ D^2*R ≤ R*S+N) := by
  apply claim_of_blocks
  exact (blocks_of_claim reversed_claim).restrict (fun _ _ h => .inl h)

end
end MovingKloosterman

/-! ### Original08 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### LongAP -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem ap_full (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r.Coprime m) (hU : (U:ℝ) ≤ Y) (v : ℕ) (A : ℤ) :
    ‖∑ d ∈ layer m k v U, osc A m r d‖ ≤
      (gcdInfty k m:ℝ) * basic (m / gcdInfty k m) A (Y / (gcdInfty k m:ℝ)) := by
  let l := gcdInfty k m
  let w := m/l
  have he : layer m k v U = (Icc 1 U).filter (fun x : ℕ =>
        (x:ℤ) ≡ (v:ℤ) [ZMOD (k:ℤ)] ∧ Nat.Coprime x m) := by
    ext x
    simp only [layer,mem_filter,Int.natCast_modEq_iff]
    rfl
  have hl : 1 ≤ l := gcdInfty_pos hm
  have hd : l ∣ m := gcdInfty_dvd k m
  have hw : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hm hd) hl
  have hw' : w ∣ m := Nat.div_dvd_of_dvd hd
  have hq := incomplete_kloosterman_ap 1 U k m 1 hk hm le_rfl v (A*(invVal r m:ℤ))
  have hcop := (inv_coprime hm hr).of_dvd_right hw'
  simp only [Int.natAbs_mul,Int.natAbs_natCast,
    Nat.divisors_one,card_singleton,Nat.cast_one,mul_one,one_mul,Nat.add_sub_cancel] at hq
  refine le_trans (le_of_eq (congrArg norm (sum_congr he (fun d hd =>
    num_swap hm hr (mem_filter.mp hd).2.2 A)))) (hq.trans ?_)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hw' : (0:ℝ) < w := by linarith
  have hlo := Real.log_nonneg hw₁
  have hg : (1:ℝ) ≤ k.gcd m := by exact_mod_cast Nat.gcd_pos_of_pos_left m hk
  dsimp only [w,l] at hcop
  rw [basic,mul_add (gcdInfty k m:ℝ),hcop.gcd_mul_right_cancel]
  refine add_le_add ?_ ?_
  · have hU' := div_le_div₀ ((Nat.cast_nonneg U).trans hU) hU
      hw' (le_mul_of_one_le_right hw'.le (by exact_mod_cast hk : (1:ℝ) ≤ k))
    refine (mul_le_mul_of_nonneg_left hU' (by positivity :
      0 ≤ tau w * (Nat.gcd A.natAbs w:ℝ))).trans_eq ?_
    change _ = (l:ℝ) * (tau w * (Nat.gcd A.natAbs w:ℝ) * (Y/l/w))
    field_simp
  · have hh := div_le_self hl'.le hg
    change 3*((l:ℝ)/↑(k.gcd m))*tau w ^ 2*(Real.log (w:ℝ)+1)*Real.sqrt w ≤ (l:ℝ) * (3*tau w ^ 2*(Real.log (w:ℝ)+1)*Real.sqrt w)
    rw [show (l:ℝ) * (3*tau w ^ 2*(Real.log (w:ℝ)+1)*Real.sqrt w) =
      3*(l:ℝ)*tau w ^ 2*(Real.log (w:ℝ)+1)*Real.sqrt w by ring]
    gcongr


end
end MovingKloosterman

/-! ### LongSmooth -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma split_modulus (hk : 1 ≤ k) (hl : 1 ≤ l) (hi : 1 ≤ i) (hd : 1 ≤ d)
    (hh : supported k l) (h : i.Coprime k) (hd' : d.Coprime k) :
    gcdInfty k (i*l*d) = l := by
  have hx : gcdInfty k l = l := by
    refine Nat.dvd_antisymm (gcdInfty_dvd _ _) ?_
    have hp := hh.coprime (coprime_div_gcdInfty hk hl).symm
    exact hp.dvd_of_dvd_mul_right ((gcdInfty_mul_div k l).symm ▸ dvd_refl l)
  rw [gcdInfty_mul (Nat.mul_pos hi hl) hd,gcdInfty_mul hi hl,hx,
    gcdInfty_eq_one_of_coprime hd hd'.symm,gcdInfty_eq_one_of_coprime hi h.symm,one_mul,mul_one]

lemma Smooth.control_c (hg : Smooth C D N R S W g) (d n r s : ℝ) :
    Differentiable ℝ (fun c => g c d n r s) ∧
    (∀ c, ‖g c d n r s‖ ≤ W 0) ∧
    (∀ c, ‖deriv (fun c => g c d n r s) c‖ ≤ W 1 / C) := by
  obtain ⟨_,_,_,_,hc,hb⟩ := hg
  refine ⟨?_,fun c => ?_,fun c => ?_⟩
  · simpa using hc 0 0 0 0 0 d n r s
  · simpa using (hb 0 0 0 0 0).2 c d n r s
  · simpa [Real.rpow_neg_one, div_eq_mul_inv] using (hb 1 0 0 0 0).2 c d n r s


end
end MovingKloosterman

/-! ### LongLens -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma discrete_abel {P H : ℕ → ℂ} (hc : 0 < C)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hu : (U:ℝ) ≤ 2 * C)
    (hp : ∀ l ≤ U, ‖∑ i ∈ range l, P i‖ ≤ T)
    (hf : ∀ i, ‖H i‖ ≤ 1) (hv : ∀ i, ‖H (i+1) - H i‖ ≤ B / C) :
    ‖∑ i ∈ range U, H i * P i‖ ≤ (1 + 2 * B) * T := by
  have hf' := sum_range_by_parts H P U
  simp only [smul_eq_mul] at hf'
  rw [hf',add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf _) (hp U le_rfl) (norm_nonneg _) zero_le_one
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (U-1), B/C * T := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (hv _) (hp (i+1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        have hh : ((U-1:ℕ):ℝ) ≤ 2*C := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hu
        refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ B/C*T)).trans_eq ?_
        field_simp

def lens (C Y : ℝ) (c : ℕ) := eC (Y / max C (c:ℝ))

lemma lens_step (hc : 0 < C) (Y : ℝ) (i : ℕ) :
    ‖lens C Y (i+1) - lens C Y i‖ ≤ 8 * (|Y| / C) / C := by
  let A := max C (i:ℝ)
  let L := max C (↑(i+1):ℝ)
  have ha : C ≤ A := le_max_left _ _
  have hl : C ≤ L := le_max_left _ _
  have hp := hc.trans_le ha
  have hq := hc.trans_le hl
  have hu : A ≤ L := max_le_max le_rfl (by simp)
  have hv : L ≤ A + 1 := by
    unfold L A
    push_cast
    exact max_le (by linarith [le_max_left C (i:ℝ)])
      (by linarith [le_max_right C (i:ℝ)])
  refine (norm_eC_sub_le ..).trans ?_
  rw [show Y/L - Y/A = Y*(A-L)/(A*L) by field_simp,
    abs_div,abs_mul,abs_of_nonpos (by linarith : A-L ≤ 0), abs_of_pos (by positivity : 0 < A*L)]
  calc
    _ ≤ 8 * (|Y| * 1/(C*C)) := by
      have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have hl : -(A-L) ≤ 1 := by linarith
      have hn : 0 ≤ -(A-L) := by linarith
      gcongr
    _ = _ := by ring_nf


end
end MovingKloosterman

/-! ### LongApply -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def backLine (m k u s : ℕ) (A : ℤ) (C Y : ℝ) (G : ℝ → ℂ) :=
  ∑ c ∈ residue k u C, if (s*c).Coprime m then
    G c * (lens C Y c * osc A m s c) else 0

theorem back_weight (hm : 1 ≤ m) (hk : 1 ≤ k) (hc : 0 < C)
    {G : ℝ → ℂ} {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hf : Differentiable ℝ G) (hb : ∀ x, ‖G x‖ ≤ B₀) (hv : ∀ x, ‖deriv G x‖ ≤ B₁ / C)
    (u s : ℕ) (A : ℤ) (Y : ℝ) :
    ‖backLine m k u s A C Y G‖ ≤
    (B₀ + 2 * B₁) * ((1 + 2*(8*(|Y|/C))) *
       ((gcdInfty k m:ℝ) * basic (m / gcdInfty k m) A (2*C/(gcdInfty k m:ℝ)))) := by
  have hl : 1 ≤ gcdInfty k m := gcdInfty_pos hm
  have hd : gcdInfty k m ∣ m := gcdInfty_dvd k m
  have ht := basic_nonneg (Nat.div_pos (Nat.le_of_dvd hm hd) hl) A
    (by positivity : 0 ≤ 2*C/(gcdInfty k m:ℝ))
  by_cases hh : s.Coprime m
  · let P (i : ℕ) := if (i+1) % k = u % k ∧ Nat.Coprime (i+1) m then osc A m s (i+1) else 0
    let H (i : ℕ) := lens C Y (i+1)
    have hu := Nat.floor_le (show (0:ℝ) ≤ 2*C by positivity)
    have hp : ∀ l ≤ ⌊2*C⌋₊, ‖∑ i ∈ range l, H i * P i‖ ≤
       (1 + 2*(8*(|Y|/C))) *
       ((gcdInfty k m:ℝ) * basic (m / gcdInfty k m) A (2*C/(gcdInfty k m:ℝ))) := by
      intro l hu'
      have hl' := (Nat.cast_le.mpr hu').trans hu
      refine discrete_abel hc (by positivity) (by positivity) hl' ?_ ?_ ?_
      · intro j hj
        unfold P
        rw [shift_filter m k u (osc A m s)]
        exact ap_full hm hk hh ((Nat.cast_le.mpr hj).trans hl') u A
      · intro i
        exact (norm_eC _).le
      · intro i
        exact lens_step hc Y (i+1)
    refine le_trans (le_of_eq (congrArg norm ?_)) (abel hc h₁ (by positivity) hu hp hf hb hv)
    simp only [H,P,mul_ite,mul_zero]
    rw [shift_filter m k u (fun c => G c * (lens C Y c * osc A m s c))]
    simp only [backLine,residue,layer,sum_filter,Nat.coprime_mul_iff_left,ite_and,ite_eq_left hh]
  · simp only [backLine,Nat.coprime_mul_iff_left,hh,false_and,ite_false,sum_const_zero,norm_zero]
    positivity


end
end MovingKloosterman

/-! ### LongTranspose -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma coprime_residue (hh : u.Coprime k) (hc : c ∈ residue k u C) : c.Coprime k :=
  show c.gcd k = 1 from (show c ≡ u [MOD k] from (mem_filter.mp hc).2).gcd_eq.trans hh

def angle (a : ℤ) (n r s d : ℕ) := ((a*n:ℤ):ℝ) / ((↑(r*d):ℝ)*s)

def rear (C : ℝ) (a : ℤ) (k u n r s d : ℕ) (g : Weight) :=
  backLine (r*d) k u s (-(a*n)) C (angle a n r s d) (fun c => g c d n r s)

lemma turn_kernel (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : u.Coprime k)
    (hbox : OnBox C D N R S g) (a : ℤ) (n v : ℕ) :
    kernel C D a k u v g n r s =
      if k.Coprime s then ∑ d ∈ active k v D, rear C a k u n r s d g else 0 := by
  unfold kernel lineSum
  rw [sum_comm]
  rw [←sum_subset (show active k v D ⊆ residue k v D from filter_subset _ _)
    (f:=fun d => ∑ c ∈ residue k u C, if Nat.Coprime (k*r*d) (s*c)
      then g c d n r s * osc (a*n) (s*c) r d else 0) (by
    intro d hd hx
    have hd' : (d:ℝ) ≤ D := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨hd,h⟩))
    simp only [hbox _ d n r s (.inr (.inr (.inl hd'))),zero_mul,ite_self,sum_const_zero])]
  split_ifs with hh
  · refine sum_congr rfl fun d hd => sum_congr rfl fun c hc => ?_
    have hc' := (coprime_residue hu hc).symm
    have he : Nat.Coprime (k*r*d) (s*c) ↔ (s*c).Coprime (r*d) := by
      rw [mul_assoc,Nat.coprime_mul_iff_left]
      exact (and_iff_right (Nat.coprime_mul_iff_right.mpr ⟨hh,hc'⟩)).trans Nat.coprime_comm
    rw [if_congr he rfl rfl]
    split_ifs with he
    · by_cases he' : (c:ℝ) ≤ C
      · simp only [hbox c d n r s (.inl he'),zero_mul]
      have h1 := Nat.mul_pos hr (mem_Icc.mp (active_sub k v D hd)).1
      have h2 := Nat.mul_pos hs (mem_Icc.mp (mem_filter.mp hc).1).1
      rw [osc,eC_reciprocity_two _ h1 h2 he.symm, lens,max_eq_right (not_le.mp he').le,
        angle,osc]
      push_cast
      ring_nf
    · rfl
  · refine sum_eq_zero fun d _ => sum_eq_zero fun c _ => ite_eq_right (fun h => ?_)
    exact hh ((Nat.coprime_mul_iff_right.mp
      (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp h).1).1).1)


end
end MovingKloosterman

/-! ### LongAngle -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma angle_upper (e : Params C D N R S a k) (hn : n ∈ small N)
    (hr : r ∈ band R) (hs : s ∈ band S) (hd : d ∈ active k v D) :
    1 + 2*(8*(|angle a n r s d|/C)) ≤ 16 * turn C D N R S a := by
  obtain ⟨hc,hD,hN,hR,hS,_⟩ := e.basic
  have hu := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hN.le)
  have hh := (sc_range hD hR hr hd).1
  have hj := (band_range hS hs).1.le
  have ht : |angle a n r s d|/C ≤ a.natAbs*N/(C*D*R*S) := by
    rw [angle,abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(r*d):ℝ)*s),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.cast_mul,div_div]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
    rw [show C*D*R*S = R*D*S*C by ring]
    gcongr
  unfold turn
  linarith

lemma rescaled_band (hR : 0 < R) (hl : 1 ≤ l) (hr : i*l ∈ band R) :
    i ∈ band (R/l) := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  obtain ⟨h₁,h₂⟩ := band_range hR hr
  rw [Nat.cast_mul] at h₁ h₂
  exact mem_Ioc.mpr ⟨Nat.floor_lt (by positivity) |>.mpr ((div_lt_iff₀ hl').mpr h₁),
    Nat.le_floor (by rw [←mul_div_assoc];exact (le_div_iff₀ hl').mpr h₂)⟩

lemma turn_pos (e : Params C D N R S a k) : 0 < turn C D N R S a := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold turn
  positivity


end
end MovingKloosterman

/-! ### LongRow -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem rear_bound (e : Params C D N R S a k) (hn : n ∈ small N)
    (hr : i*l ∈ band R) (hs : s ∈ band S) (hd : d ∈ active k v D)
    (hl : 1 ≤ l) (hi : i.Coprime k) (hh : supported k l) (hv : v.Coprime k)
    (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j) (u : ℕ) :
    ‖rear C a k u n (i*l) s d g‖ ≤
      lineCost W * (16 * turn C D N R S a) * l * basic (i*d) (-(a*n)) (2*(C/l)) := by
  have hp := (mem_Icc.mp (band_sub R hr)).1
  have hd₀ := (mem_Icc.mp (active_sub k v D hd)).1
  have hi₀ : 1 ≤ i := Nat.pos_of_mul_pos_right hp
  obtain ⟨hf,hb,hv'⟩ := hg.control_c d n (↑(i*l):ℝ) s
  have hc := e.basic.1
  have hq := back_weight (Nat.mul_pos hp hd₀) e.hk hc (hw 0).le (hw 1).le
    hf hb hv' u s (-(a*n)) (angle a n (i*l) s d)
  rw [split_modulus e.hk hl hi₀ hd₀ hh hi (coprime_residue hv (mem_filter.mp hd).1),
    show i*l*d/l = i*d by rw [mul_right_comm,Nat.mul_div_cancel _ hl],
    mul_div_assoc] at hq
  have hv₀ := basic_nonneg (Nat.mul_pos hi₀ hd₀) (-(a*n)) (by positivity : 0 ≤ 2*(C/l))
  rw [mul_assoc _ (l:ℝ),mul_assoc (lineCost W)]
  exact hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (angle_upper e hn hr hs hd)
      (mul_nonneg (by positivity) hv₀)) (lineCost_pos hw).le)


end
end MovingKloosterman

/-! ### LongKernel -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def sweepFee (C D N R S T : ℝ) (a : ℤ) (W : ℕ → ℝ) :=
  lineCost W * (16 * turn C D N R S a) * (12 * T^3)

lemma flipped_scale (e : Params C D N R S a k) (hl : 1 ≤ l) :
    4 * (R/l*D) ≤ 4 * scale C D N R S a k := by
  have e' : Params D C N S R a k := ⟨e.hd,e.hc,e.hn,e.hs,e.hr,e.ha,e.hk⟩
  have hr := e'.scale_lower.2.1
  rw [show scale D C N S R a k = scale C D N R S a k by unfold scale;ring] at hr
  refine le_trans ?_ hr
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_self (by linarith [e.hr] : 0 ≤ R) (by exact_mod_cast hl))
    (by linarith [e.hd])) (by norm_num)

theorem rear_kernel (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (huv : (u*v).Coprime k) (hn : n ∈ small N) (hr : i*l ∈ band R) (hs : s ∈ band S)
    (hl : 1 ≤ l) (hi : i.Coprime k) (hh : supported k l) :
    ‖kernel C D a k u v g n (i*l) s‖ ≤
      sweepFee C D N R S T a W * l * cost D (C/l) (R/l) (a*n:ℤ).natAbs i := by
  obtain ⟨hc,hd,hN,hR,hS,_⟩ := e.basic
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp huv
  have hb := (mem_Icc.mp (band_sub R hr)).1
  have hb' := (mem_Icc.mp (band_sub S hs)).1
  have ht' := ht.pos
  have hw' := lineCost_pos hw
  have ht₀ := turn_pos e
  rw [turn_kernel hb hb' hu hbox]
  split_ifs
  · obtain ⟨h₁,h₂⟩ := e.numerator hn
    have h₃ : (((-(a*n):ℤ)).natAbs:ℝ) ≤ 4*scale C D N R S a k := by simpa using h₂
    have he := basic_sum_le ht hd (by positivity : 0 < R/l) (by positivity : 0 < C/l)
      (neg_ne_zero.mpr h₁) h₃ (flipped_scale e hl) (rescaled_band hR hl hr) k v
    rw [Int.natAbs_neg] at he
    refine (norm_sum_le ..).trans ((sum_le_sum fun d h =>
      rear_bound e hn hr hs h hl hi hh hv hg hw u).trans ?_)
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ lineCost W * (16 * turn C D N R S a) * l)).trans_eq ?_
    unfold sweepFee
    ring
  · rw [norm_zero]
    have := cost_nn hd (by positivity : 0 < C/l) (by positivity : 0 < R/l) (a*n:ℤ).natAbs i
    unfold sweepFee
    positivity


end
end MovingKloosterman

/-! ### LongBand -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma band_split (hr : 0 < R) (k : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ band R, f r =
    ∑ l ∈ partA (2*R) k, ∑ i ∈ (partB (2*R) k l).filter (fun i => i*l ∈ band R), f (i*l) := by
  let t (r : ℕ) := if r ∈ band R then f r else 0
  have h := sum_parts (by positivity : 0 < 2*R) k t
  dsimp only [t] at h
  simp_rw [←sum_filter] at h
  rw [show (small (2*R)).filter (fun r => r ∈ band R) = band R by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp fun hr => band_sub R hr)] at h
  exact h

theorem rear_band_one (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (huv : (u*v).Coprime k) (hn : n ∈ small N) (hs : s ∈ band S)
    (hl : l ∈ partA (2*R) k) :
    (∑ i ∈ (partB (2*R) k l).filter (fun i => i*l ∈ band R),
       ‖kernel C D a k u v g n (i*l) s‖^2) ≤
       (sweepFee C D N R S T a W)^2 * (8*T*(C^2+D^3*R^2)) := by
  obtain ⟨hc,hd,hN,hR,hS,_⟩ := e.basic
  obtain ⟨hl',hh⟩ := mem_filter.mp hl
  have hl₀ := (mem_Icc.mp hl').1
  obtain ⟨h₁,h₂⟩ := e.numerator hn
  have ha : 1 ≤ (a*n:ℤ).natAbs := Int.natAbs_pos.mpr h₁
  have h := cost_sq_sum ht hd (by positivity : 0 < R/l) (by positivity : 0 < C/l) ha h₂
  refine (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _)
    (rear_kernel e ht hg hbox hw huv hn (mem_filter.mp hi).2 hs hl₀
      (mem_filter.mp (mem_filter.mp hi).1).2 hh) 2).trans ?_
  simp_rw [mul_pow (sweepFee C D N R S T a W * ↑l),←mul_sum]
  have hle : ((partB (2*R) k l).filter fun i => i*l ∈ band R) ⊆ band (R/l) :=
    fun i hi => rescaled_band hR hl₀ (mem_filter.mp hi).2
  refine (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => sq_nonneg _)).trans h)
    (sq_nonneg _)).trans_eq ?_
  have hl' : (0:ℝ) < l := by exact_mod_cast hl₀
  field_simp


end
end MovingKloosterman

/-! ### LongMass -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem rear_band (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (huv : (u*v).Coprime k) (hn : n ∈ small N) (hs : s ∈ band S) :
    (∑ r ∈ band R, ‖kernel C D a k u v g n r s‖^2) ≤
       ((partA (2*R) k).card:ℝ) *
       ((sweepFee C D N R S T a W)^2 * (8*T*(C^2+D^3*R^2))) := by
  have hD := e.basic.2.1
  have hT := ht.pos
  rw [band_split e.basic.2.2.2.1 k (fun r => ‖kernel C D a k u v g n r s‖^2)]
  exact upper_sum le_rfl (by positivity) (fun _ h => rear_band_one e ht hg hbox hw huv hn hs h)

def longCost (C D N R S : ℝ) (a : ℤ) (l : ℕ) :=
  (turn C D N R S a)^2 * (N/l)*S*(C^2+D^3*R^2)

theorem rear_mass (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (huv : (u*v).Coprime k) (hl : l ∈ partA N a.natAbs) :
    mass N R S a.natAbs l (kernel C D a k u v g) ≤
      ((partA (2*R) k).card:ℝ) * (768*lineCost W*T^4)^2 * longCost C D N R S a l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := ht.pos
  have h : ((partB N a.natAbs l).card:ℝ) ≤ N/l := range_card (by positivity) (filter_subset _ _)
  have h' := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  have hp : 0 ≤ ((partA (2*R) k).card:ℝ) *
       ((sweepFee C D N R S T a W)^2 * (8*T*(C^2+D^3*R^2))) := by positivity
  unfold mass slice
  simp_rw [sum_comm (s:=band R) (t:=band S)]
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*S) hp)
    (fun m hm => upper_sum h' hp (fun s hs =>
      rear_band e ht hg hbox hw huv (part_product hn hl hm) hs))).trans ?_
  refine (le_mul_of_one_le_right (by positivity) ht.one).trans_eq ?_
  unfold sweepFee longCost
  ring


end
end MovingKloosterman

/-! ### LongClaim -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma rear_scale (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {k : ℕ},
      Params C D N R S a k →
      ((partA (2*R) k).card:ℝ) ≤ (K * (scale C D N R S a k)^ε)^2 := by
  obtain ⟨L,hL,hb⟩ := part_tiny he
  refine ⟨L*2^ε,by positivity,?_⟩
  intro C D N R S a k e
  have hR := e.hr
  have hz := zero_le_one.trans e.scale_lower.1
  have ha := e.basic.2.2.2.2.2.1
  have h : (k:ℝ)*(2*R) ≤ 2*scale C D N R S a k := by
    unfold scale
    rw [show 2*(a.natAbs*k*C*D*N*R*S:ℝ) = k*(2*R)*(a.natAbs*C*D*N*S) by ring]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le ha e.hc) e.hd) e.hn) e.hs)
  refine le_trans (b:=(((partA (2*R) k).card:ℝ))^2) ?_
    (pow_le_pow_left₀ (by positivity) ?_ 2)
  · exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (partA (2*R) k).card
  rw [mul_assoc,←Real.mul_rpow (by norm_num) hz]
  exact (hb _ e.hk (2*R) (by linarith)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h he.le) hL.le)

def LongFits (C D N R S : ℝ) (a : ℤ) (k l : ℕ) :=
  longCost C D N R S a l ≤ 16 * prize C D N R S a k l

def Uncovered (C D N R S : ℝ) (a : ℤ) (k l : ℕ) :=
  BothLarge C D N R S a k l ∧ 16 * prize C D N R S a k l < longCost C D N R S a l

theorem long_blocks : Blocks LongFits := by
  intro ε he W hw
  obtain ⟨H,hH,h⟩ := allowance_exists (half_pos he)
  obtain ⟨L,hL,hs⟩ := rear_scale (half_pos he)
  have hw0 := lineCost_pos hw
  refine ⟨3072 * lineCost W * H * L,by positivity,?_⟩
  intro C D N R S a k u v l g e huv hl hp hbox hg
  obtain ⟨T,ht,he'⟩ := h _ e.scale_lower.1
  have hz := zero_lt_one.trans_le e.scale_lower.1
  have h' := mul_le_mul_of_nonneg_right (hs e) (sq_nonneg (768*lineCost W*T^4))
  unfold LongFits at hp
  have hc : 0 ≤ longCost C D N R S a l := by
    obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
    unfold longCost
    positivity
  refine (rear_mass e ht hg hbox hw huv hl).trans ((mul_le_mul h' hp hc
    (by positivity)).trans_eq ?_)
  rw [he',show (scale C D N R S a k)^ε =
    (scale C D N R S a k)^(ε/2) * (scale C D N R S a k)^(ε/2) by
      rw [←Real.rpow_add hz,add_halves]]
  ring

theorem first_uncovered : First ↔ Blocks Uncovered := by
  rw [first_reversed]
  constructor
  · intro hh
    exact hh.restrict (fun _ _ h => h.1)
  · intro hh
    apply (long_blocks.join hh).restrict
    intro C D N R S a k d _ _ he
    exact (le_or_gt _ _).imp_right (fun h => ⟨he,h⟩)


end
end MovingKloosterman

/-! ### LongRanges -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def LongRange (C D N R S : ℝ) (a : ℤ) (_ : ℕ) :=
  (a.natAbs:ℝ)*N ≤ C*D*R*S ∧
    (D^3*R^2 ≤ C^2 ∨ D^2*N ≤ C*S ∨ D^3*R*N ≤ C^2*S)

lemma long_range_fits (e : Params C D N R S a k) (hl : l ∈ partA N a.natAbs)
    (hp : LongRange C D N R S a k) : LongFits C D N R S a k l := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have hl₀ : (1:ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hl).1).1
  have ht : turn C D N R S a ≤ 2 := by
    have h := (div_le_iff₀ (by positivity : 0 < C*D*R*S)).mpr
      (by simpa using hp.1 : (a.natAbs:ℝ)*N ≤ 1*(C*D*R*S))
    unfold turn
    linarith
  let P := prize C D N R S a k l
  have ha := rev_pay e hl
  have h₁ : (N/l)*S*C^2 ≤ P := by
    apply le_trans _ ha
    rw [show N/l*S*C^2 = C*S*(N/l)*C by ring]
    gcongr <;> first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)
  have h₂ : (N/l)*S*(D^3*R^2) ≤ P := by
    rcases hp.2 with h|h|h
    · exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) h₁
    · apply le_trans _ (prize_each e hl).2.2.2.1
      have hy := (mul_le_mul_of_nonneg_left (div_le_self hn.le hl₀) (by positivity : 0 ≤ D^2)).trans h
      linarith only [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ S*D*R^2)]
    · apply le_trans _ ha
      have hy := (mul_le_mul_of_nonneg_left (div_le_self hn.le hl₀)
        (by positivity : 0 ≤ D^3*R)).trans h
      refine le_trans (b:=C*S*(R*S)*C) ?_ ?_
      · linarith only [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ S*R)]
      · gcongr <;> exact le_add_of_nonneg_right (by positivity)
  have ht' := pow_le_pow_left₀ (turn_pos e).le ht 2
  unfold LongFits longCost
  rw [mul_assoc _ (N/l) S,mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht' (by positivity)).trans ?_
  unfold P at h₁ h₂
  linarith only [h₁,h₂,prize_nn e l]

theorem long_range_claim : Claim LongRange := by
  apply claim_of_blocks
  exact long_blocks.restrict (fun e hl hp => long_range_fits e hl hp)

theorem unit_long_C : Claim (fun C D _ R _ a _ => a.natAbs = 1 ∧ D^3*R^2 ≤ C^2) := by
  apply claim_of_blocks
  apply (long_blocks.join reverse_blocks).restrict
  intro C D N R S a k l e hl h
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  obtain ⟨ha,hc'⟩ := h
  rcases le_total (D^2*R) (R*S+N) with h|h
  · exact .inr (rev_unit e hl ha h)
  left
  refine long_range_fits e hl ⟨?_,.inl hc'⟩
  rw [ha,Nat.cast_one,one_mul]
  have hD : D ≤ C := by
    refine le_of_sq_le_sq ?_ hc.le
    refine le_trans ?_ hc'
    exact le_trans (pow_le_pow_right₀ e.hd (by norm_num : 2 ≤ 3))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ e.hr))
  have hN : N ≤ D^2*R := by linarith [show 0 ≤ R*S by positivity]
  refine hN.trans ((le_mul_of_one_le_right (by positivity) e.hs).trans ?_)
  rw [pow_two]
  gcongr


end
end MovingKloosterman
