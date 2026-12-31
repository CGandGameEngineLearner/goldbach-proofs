import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Combined
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Modes
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Products
-- SPDX-License-Identifier: Apache-2.0

/-! ### ShiftRanges -/

/-! Elementary bounds on both sides of the frequency transition. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


variable {A M U V J W Q L X α : ℝ}

lemma shifted_low (h₀ : 1 ≤ A) (_hm : 0 < M) (hj : 0 < J) (hw : 0 < W) 
    (hα : α ≤ 1/2) (Q : ℝ) :
    shifted α Q A M (max (A*M) (J/W))*W ≤
      A^α*((Q+M)*W) + Real.sqrt (J*W) := by
  have ha := one_pos.trans_le h₀
  have hp := Real.rpow_pos_of_pos ha α
  rw [shifted,max_def]
  split
  · have hs : A^α ≤ Real.sqrt A := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h₀ hα
    have h : A^α * Real.sqrt (J/W/A) * W ≤ Real.sqrt (J*W) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
        (Real.sqrt_nonneg _)) hw.le).trans_eq ?_
      rw [←Real.sqrt_mul ha.le,mul_div_cancel₀ _ ha.ne']
      nth_rw 2 [←Real.sqrt_sq hw.le]
      rw [←Real.sqrt_mul (div_pos hj hw).le,show J/W*W^2=J*W by field_simp]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (basis_low M (J/W/A)) hp.le) hw.le
    linarith only [h,hh]
  refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
  rw [mul_assoc,mul_div_cancel_left₀ _ ha.ne']
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (basis_high M M)) hw.le) hp.le

lemma shifted_high (ha : 0 < A) (hm : 0 < M) (hx : 0 < X) (hl : 0 < L)
    (hv : 0 < V) (_hu : 0 < U) (huv : U/A*X = M*V) (hvx : V ≤ X) (Q α : ℝ) :
    X/V * shifted α Q A M U * (1+V/L) ≤
      A^α*(X/V*Q + M + (Q+M)*X/L) := by
  have hh : X/V*(U/A) = M := by
    rw [div_mul_eq_mul_div,mul_comm X,huv,mul_div_cancel_right₀ _ hv.ne']
  have hp := Real.rpow_pos_of_pos ha α
  rw [shifted]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (basis_high M (U/A))) hp.le)
    (by positivity)) (by positivity)).trans ?_
  rw [mul_left_comm,mul_add (X/V),hh,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_add,mul_one,←mul_div_assoc,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hv.ne']
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hl.le
  rw [add_mul,mul_comm X]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hvx hm.le)

end Line
end MovingPlane.Average
end

/-! ### ShiftFinance -/

/-! A common upper bound for every divisor of the multiplier. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}

variable {F : Line.Tariff} {P : ℝ}

def income (η G P : ℝ) := Line.capCost p.k G (p.expand η * P)

lemma income_nn (hη : 0 < η) (hg : 0 < G) (hp : 0 < P) : 0 ≤ p.income η G P :=
  Line.cap_nn _ hg (mul_pos (one_pos.trans_le (p.expand_one hη)) hp)

lemma financed (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (hE : e ∈ (p.mult d).divisors)
    (hu : 0 < U) (hU : U ≤ p.box.X^2)
    (hp' : Line.Allows F (p.R*p.S) (p.mult d) (dualSize p.C p.D p.S p.k) U P)
    (hg : 0 < G) (hl : Line.AtScale F p.room G) :
    ∃ z : ℕ → ℝ, (∀ u, 0 ≤ z u) ∧ (∑ u ∈ span (p.R*p.S), z u ≤
      e.divisors.card * p.income η G P) ∧ p.Fund η σ d e U z := by
  by_cases hm : 1 ≤ p.box.window η/e
  swap
  · refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · rw [sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (p.income_nn hη hg hp'.pos)
    exact fun _ _ _ _ _ _ _ hx => False.elim (hm hx)
  have hdv := Nat.dvd_of_mem_divisors hE
  let l := p.kind η hσ hd hdv hm
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hE
  have he' := one_pos.trans_le he
  have h₀ : 0 < U/(e:ℝ)^2 := by positivity
  have h₁ := div_le_self hu.le (one_le_pow₀ he (n:=2))
  have h₂ : l.M ≤ p.box.window η := div_le_self (p.box.window_pos η).le he
  have h₃ : l.A = p.mult d/e := p.kind_A hσ hd hdv hm
  have h₄ : (l.A:ℝ) ≤ p.room := by
    rw [h₃]
    exact (Nat.cast_le.mpr (Nat.div_le_self ..)).trans ((p.mult_le hd).trans p.room_large)

  have ha : (l.A:ℝ) ≤ p.mult d := by rw [h₃]; exact Nat.cast_le.mpr (Nat.div_le_self ..)
  have ha' : U/(e:ℝ)^2/l.A ≤ U/p.mult d := by
    have hh := Nat.cast_pos (α:=ℝ) |>.mpr (p.mult_pos hd)
    rw [h₃,Nat.cast_div hdv he'.ne',div_div_eq_mul_div]
    refine (le_of_eq ?_).trans (div_le_self (div_pos hu hh).le he)
    field_simp
  rw [p.expanded] at h₂
  obtain ⟨z,hz,hz',hh⟩ := hl.broad (l:=l) hg (p.k_X.trans p.fit_room) h₄
    ((h₂.trans_eq (p.expanded η).symm).trans (p.win_room hη')) p.rs_pos (p.rs_X.trans p.fit_room)
    h₀ (h₁.trans (hU.trans (pow_le_pow_left₀ p.box.xp.le p.fit_room 2)))
    e hp' ha (p.expand_one hη) h₂ h₁ ha'
  refine ⟨z,hz,hz',?_⟩
  intro r hr s hs hσ' hd' hE' _ V Z w hu' hw
  have hh' : s.gcd e ∈ e.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,(Nat.pos_of_mem_divisors hE).ne'⟩
  rw [p.moved_line hσ' hd' hdv hm hE' w hw (anchor_half _) s]
  exact moveRate (p.scale_link hr hs l rfl e)
    (hh _ (p.rs_span hr hs) _ hh' (r*reduced s e) (by rw [mul_left_comm,reduced_mul])
      (p.angle s e σ) (ZMod.val_lt _))

end MovingKloosterman.Trial
end

/-! ### ShiftAudience -/

/-! Simultaneous interval bounds on the reduced level family. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}

variable {F : Line.Tariff} {P : ℝ}
theorem each_part (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs)
    (hu : 0 < U) (hU : U ≤ p.box.X^2)
    (hp' : Line.Allows F (p.R*p.S) (p.mult d) (dualSize p.C p.D p.S p.k) U P)
    (hg : 0 < G) (hl : Line.AtScale F p.room G) (ht : WattEnergy.Allowance p.room T) :
    ∃ z : ℕ → ℝ, (∀ u, 0 ≤ z u) ∧
      (∑ r ∈ band p.R, ∑ s ∈ band p.S, z (r*s) ≤ T^3*p.income η G P) ∧
      p.Deposits η σ d U z := by
  have h (e : ℕ) (he : e ∈ (p.mult d).divisors) :=
    p.financed hη hη' hσ hd he hu hU hp' hg hl
  choose! z hz hs hf using h
  let f (u : ℕ) := ∑ e ∈ (p.mult d).divisors, z e u
  have hp (u : ℕ) : 0 ≤ f u := sum_nonneg fun e he => hz _ he _
  have hm := p.mult_tau hd (p.restriction ht)
  have hc := p.income_nn hη hg hp'.pos
  have ht' := ht.pos
  refine ⟨f,hp,(p.rs_sum ht hp).trans ?_,?_⟩
  · unfold f
    rw [sum_comm,show T^3 * p.income η G P = T*(T*(T*p.income η G P)) by ring]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    refine (sum_le_sum (g:=fun _ => T*p.income η G P) (fun e he => (hs _ he).trans ?_)).trans ?_
    swap
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    apply mul_le_mul_of_nonneg_right _ hc
    exact ht.divisors _ (Nat.pos_of_mem_divisors he) ((Nat.cast_le.mpr
      (Nat.le_of_dvd (p.mult_pos hd) (Nat.dvd_of_mem_divisors he))).trans
        ((p.mult_le hd).trans p.room_large))
  intro e he r hr s hs hσ' hd' he' hm' V Z w hu' hw f' hf'
  have hp' : z e (r*s) ≤ f (r*s) := single_le_sum
    (f:=fun e => z e (r*s)) (fun e he => hz e he _) he
  exact (hf _ he r hr s hs hσ' hd' he' hm' w hu' hw f' hf').trans
    (mul_le_mul_of_nonneg_left hp' (mul_nonneg w.left.area_pos.le (zero_le_one.trans hm')))

theorem each_row (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (hp' : Line.Allows F (p.R*p.S) (p.mult d) (dualSize p.C p.D p.S p.k) U P)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hl : Line.AtScale F p.room G) :
    p.totalMass d (p.side η σ) ≤
      4*(p.D/p.k)^2 * (T^2*p.priceLine η T K U V d) * (T^3*p.income η G P) := by
  have hX := h.ux
  rw [←p.box_X] at hX
  obtain ⟨F,hF,hsum,hf⟩ := p.each_part hη hη' hσ hd h.up hX hp' hg hl ht
  have ht' := p.restriction ht
  have hp := p.priceLine_nn hη ht' K h.up h.vp d
  rw [p.rows_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
  rw [mul_assoc (4*_)]
  have hf' := hF (r*s)
  refine p.row_bound hs (by positivity) ?_
  intro v z hz
  have hn : 0 ≤ p.norm2 d v := sum_nonneg fun _ _ => sq_nonneg _
  rw [p.shift hr hs η hσ hd v z,mul_assoc (T^2),mul_assoc (T^2)]
  exact divisor_sum _ _ (p.pieces_card hd r ht') (by positivity) (fun _ he =>
    p.on_piece hr hs hη hσ hd he v hz h ht' hk hK hf' hf)

end MovingKloosterman.Trial
end

/-! ### ShiftPayment -/

/-! Uniform shifted-interval bound for each block. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable  {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}

variable {F : Line.Tariff} {P : ℝ}

def intervalCost (C D N R S : ℝ) (k d : ℕ) (P U V : ℝ) :=
  (k:ℝ)^3 * D^2 * R * dualSize C D S k * (traceSize C R S k/(U*V)) *
    P * fare (levelSize R S k) (N/d) V

def MovedFits (F : Line.Tariff) (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ P U V, MoveCaps C D N R S a k d U V ∧
    Line.Allows F (R*S) (a*d:ℤ).natAbs (dualSize C D S k) U P ∧
    intervalCost C D N R S k d P U V ≤ 256*prize C D N R S a k d

namespace Trial
variable (p : Trial)

set_option maxHeartbeats 650000 in
theorem quoted_sum (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (hp' : Line.Allows F (p.R*p.S) (p.mult d) (dualSize p.C p.D p.S p.k) U P)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hl : Line.AtScale F p.room G) :
    p.totalMass d (p.side η σ) ≤ avgFactor K * (T^8*G*(p.box.X^η)^39) *
      intervalCost p.C p.D p.N p.R p.S p.k d P U V := by
  have ht' := ht.pos
  refine (p.each_row hη hη' hσ hd h hp' ht hk hK hg hl).trans_eq ?_
  have he : 8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η)) =
      8*(traceSize p.C p.R p.S p.k/(U*V))*p.expand η := by
    rw [←mul_div_assoc,div_div_eq_mul_div]
    ring
  rw [priceLine,taper,intervalCost,income,Line.capCost,avgFactor,he,p.expanded]
  have hkp := p.kpos
  generalize dualSize p.C p.D p.S p.k = H
  generalize traceSize p.C p.R p.S p.k/(U*V) = Y
  generalize fare (levelSize p.R p.S p.k) (p.N/d) V = A
  unfold expand
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero 2 hkp.ne')).mpr
  ring

end Trial

end MovingKloosterman
end

/-! ### ShiftTight -/

/-! Recovering the extra factor from the progression in the geometric comparison. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

lemma tight_rate (e : Params C D N R S a k) :
    (R*S+dualSize C D S k)*D ≤ k*S*(C+R*D) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  rw [add_mul,dualSize,div_mul_cancel₀ _ hD.ne']
  exact (add_le_add_left (le_mul_of_one_le_left (by positivity : 0 ≤ R*S*D)
    hk) (k*S*C)).trans_eq (by ring)

lemma tight_main (e : Params C D N R S a k) (d : ℕ) :
    (k:ℝ)^3*D^2*R*dualSize C D S k *
      ((R*S+dualSize C D S k)*wideArea N R S k d)/levelSize R S k ≤
      mainTerm C D N R S k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  calc
    _ = ((R*S+dualSize C D S k)*D) * (wideArea N R S k d)*((k:ℝ)^3*C) := by
        unfold dualSize levelSize
        field_simp
    _ ≤ (k*S*(C+R*D))*(k*(R*S+N/d))*((k:ℝ)^3*C) := by
      have hv := one_pos.trans_le (wide_one e d)
      have ht := (geom_sizes e).2.1
      gcongr ?_ * ?_ * _
      · exact tight_rate e
      exact area_max e d
    _ = _ := by unfold mainTerm; ring

lemma tight_error (e : Params C D N R S a k) :
    (k:ℝ)^3*D^2*R*dualSize C D S k *
      (k*S*C*Real.sqrt (R*(R*S+N)))/levelSize R S k =
      errorTerm C D N R S k := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  unfold dualSize levelSize errorTerm
  field_simp

end MovingKloosterman
end

/-! ### ShiftLow -/

/-! The interval estimate suffices in the range below the frequency transition. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}
open MovingPlane.Average

lemma force_eq (a : ℤ) (d : ℕ) : ((a*d:ℤ).natAbs:ℝ)^theta = force a d := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  rfl

lemma interval_low (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*N ≤ 4*C*D*R*S) :
    MovedFits (Line.shifted theta) C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_⟩ := geom_sizes e
  have hp := one_pos.trans_le hq
  have hv := one_pos.trans_le (wide_one e d)
  obtain ⟨hu,hf⟩ := lane_caps e hd ha
  have hup := hu.up
  have hk' := one_pos.trans_le hk
  have hm := mult_pos e hd
  have hh := one_pos.trans_le hm
  have hn₀ := one_pos.trans_le (force_one e hd)
  have hv₀ := Line.shifted_pos theta (mul_pos hr hs) hh ht hup
  refine ⟨_,_,_,hu,Line.shifted_allows (by norm_num [theta]) (mul_pos hr hs) hh ht hup,?_⟩
  rw [intervalCost,mul_div_cancel₀ _ hup.ne',div_self hj.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left (lane_fare e hf) (by positivity)).trans ?_
  have hb : Line.shifted theta (R*S) (a*d:ℤ).natAbs (dualSize C D S k)
      (laneArea C D N R S a k d)*wideArea N R S k d ≤
      force a d*((R*S+dualSize C D S k)*wideArea N R S k d) +
        k*S*C*Real.sqrt (R*(R*S+N)) := by
    refine (Line.shifted_low hm ht hj hv (by norm_num [theta] : theta ≤ 1/2) (R*S)).trans ?_
    rw [force_eq]
    exact add_le_add le_rfl (trace_root e hd)
  have h₁ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (k:ℝ)^3*D^2*R*dualSize C D S k by positivity)
  have h₂ := div_le_div_of_nonneg_right h₁ hp.le
  have h₃ := mul_le_mul_of_nonneg_left (tight_main e d) hn₀.le
  have h₄ := tight_error e
  have h₅ : 0 ≤ errorTerm C D N R S k := by unfold errorTerm; positivity
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ ⊢
  linarith only [h₂,h₃,h₄,h₅,force_pay e hd,prize_nn e d]

end MovingKloosterman
end

/-! ### ShiftCeiling -/

/-! Controlling the two high-frequency terms by the exact multiplier-weighted price. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}
open MovingPlane.Average

lemma force_both (e : Params C D N R S a k) (d : ℕ) :
    force a d * (mainTerm C D N R S k d + (k:ℝ)^5*(a.natAbs*S*N*R)) ≤ 
      prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  unfold force mainTerm prize partTerm diagonal
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_of_eq (by ring)

lemma high_coefficient (e : Params C D N R S a k) (d : ℕ) :
    (k:ℝ)^3*D^2*R*dualSize C D S k *
        (dualSize C D S k + (R*S+dualSize C D S k)*(N/d)/levelSize R S k) ≤ 
      2*mainTerm C D N R S k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_⟩ := geom_sizes e
  have hp := one_pos.trans_le hq
  have hk' := one_pos.trans_le hk
  let W := wideArea N R S k d
  let P := R*S+dualSize C D S k
  have hm : R*S+dualSize C D S k ≤ P := le_rfl
  have h₁ : dualSize C D S k ≤ P*W/levelSize R S k :=
    (le_div_iff₀ hp).mpr (mul_le_mul ((le_add_of_nonneg_left (by positivity)).trans hm)
      (le_max_left ..) hp.le (ht.le.trans ((le_add_of_nonneg_left (by positivity)).trans hm)))
  have h₂ : (R*S+dualSize C D S k)*(N/d)/levelSize R S k ≤ P*W/levelSize R S k :=
    div_le_div_of_nonneg_right (mul_le_mul hm (le_max_right ..) (by positivity)
      ((by positivity : 0 ≤ R*S+dualSize C D S k).trans hm)) hp.le
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans ?_
  have hl := tight_main e d
  unfold P W
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

lemma high_spike (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) : 
    (k:ℝ)^3*D^2*R*dualSize C D S k *
      (N/d/(C*D*R*S/(a*d:ℤ).natAbs)*(R*S)) ≤ (k:ℝ)^5*(a.natAbs*S*N*R) := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht := one_pos.trans_le (mult_pos e hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk 
    (by decide : (4:ℕ) ≤ 5)) (by positivity))
  rw [show (a.natAbs:ℝ)*S*N*R=(a.natAbs*N)*S*R by ring,←mult_x a N hd']
  unfold dualSize
  exact le_of_eq (by field_simp)

lemma high_payment (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) : 
    (k:ℝ)^3*D^2*R*dualSize C D S k * (((a*d:ℤ).natAbs:ℝ)^theta *
      (N/d/(C*D*R*S/(a*d:ℤ).natAbs)*(R*S) + dualSize C D S k + 
        (R*S+dualSize C D S k)*(N/d)/levelSize R S k)) ≤ 
      256*prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  rw [force_eq,mul_left_comm,add_assoc,mul_add _ (_ * (R*S))]
  have hf := one_pos.trans_le (force_one e hd)
  refine (mul_le_mul_of_nonneg_left (add_le_add (high_spike e hd) 
    (high_coefficient e d)) hf.le).trans ?_
  have h : 0 ≤ force a d * ((k:ℝ)^5*(a.natAbs*S*N*R)) := by positivity
  linarith only [force_both e d,h,prize_nn e d]

end MovingKloosterman
end

/-! ### ShiftHigh -/

/-! The large phase and the unconditional parameter comparison. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}
open MovingPlane.Average

lemma interval_high (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : C*D*R*S ≤ (a.natAbs:ℝ)*N) :
    MovedFits (Line.shifted theta) C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_⟩ := geom_sizes e
  have hp := one_pos.trans_le hq
  have hk' := one_pos.trans_le hk
  have hh := one_pos.trans_le (mult_pos e hd)
  have hu := high_caps e hd ha
  have hx := one_pos.trans_le (part_range hn hd).1
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [←mult_x a N hd'] at ha
  have hv := (div_le_iff₀ hh).mpr (ha.trans_eq (mul_comm ..))
  have hv₀ := Line.shifted_pos theta (mul_pos hr hs) hh ht hu.up
  refine ⟨_,_,_,hu,Line.shifted_allows (by norm_num [theta]) (mul_pos hr hs) hh ht hu.up,?_⟩
  have hv₁ := hu.vp
  have hu₁ := hu.up
  have hh₁ : traceSize C R S k/(N/d)/(a*d:ℤ).natAbs*(N/d) = 
      dualSize C D S k * (C*D*R*S/(a*d:ℤ).natAbs) := by
    rw [←mul_div_assoc (dualSize ..),trace_vol e]
    field_simp
  have hh₂ : traceSize C R S k /
      (traceSize C R S k/(N/d)*(C*D*R*S/(a*d:ℤ).natAbs)) = N/d/(C*D*R*S/(a*d:ℤ).natAbs) := by
    field_simp
  rw [intervalCost,hh₂,mul_assoc,mul_assoc,←mul_assoc (N/d/_)]
  apply le_trans _ (high_payment e hd)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (Line.shifted_high hh ht hx hp hv₁ hu₁ hh₁ hv (R*S) theta)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left ..)) (by positivity)

theorem intervals_fit (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    MovedFits (Line.shifted theta) C D N R S a k d := by
  rcases le_total (C*D*R*S) ((a.natAbs:ℝ)*N) with h|h
  · exact interval_high e hd h
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  exact interval_low e hd (h.trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 4)).trans_eq (by ring)))

end MovingKloosterman
end

/-! ### ShiftSettlement -/

/-! Summation of a general shifted-interval estimate with the given derivative losses. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable  {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}

namespace Trial
variable (p : Trial) {L : Line.Tariff}

theorem quoted_fit (hη : 0 < η) (hη' : η ≤ 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : MovedFits L p.C p.D p.N p.R p.S p.a p.k d)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 1 ≤ G) (hl : Line.AtScale L p.room G) :
    p.totalMass d p.original ≤ mixC p.W K η * (T^8*G*(p.box.X^η)^39) * p.budget d := by
  have hh := p.large_enough.trans p.room_large
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans hh),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans hh)⟩
  obtain ⟨P,U,V,hc,hb,h⟩ := h
  let F := T^8*G*(p.box.X^η)^39
  have h₁ := one_le_pow₀ (Real.one_le_rpow p.box.hX hη.le) (n:=39)
  have h₂ : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht.one) hg) h₁
  have ht' := ht.pos
  have h₃ : T^5 ≤ F := (pow_le_pow_right₀ ht.one (by decide : (5:ℕ) ≤ 8)).trans
    ((le_mul_of_one_le_right (by positivity) hg).trans
      (le_mul_of_one_le_right (by positivity) h₁))
  have hp := one_pos.trans_le h₂
  have hpn := avg_nonneg K
  have hz : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ avgFactor K*256*F*p.budget d := by
    intro σ hσ
    refine (p.quoted_sum hη hη' hσ hd hc hb ht hk hK (one_pos.trans_le hg) hl).trans ?_
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hpn hp.le)).trans_eq ?_
    unfold budget
    ring
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold mixC
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]

end Trial

theorem quoted_pair {L : Line.Tariff} (hf : Line.Provides L) : PairBound (MovedFits L) := by
  intro ε he W hw
  let η := min 1 (ε/39)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/12 by positivity)
  obtain ⟨D₀,hD₀,hD⟩ := decay_exists W
  obtain ⟨J,hJ,hj⟩ := hf _ (show 0 < ε/6 by positivity)
  have hc := Trial.mix_pos W D₀ η
  have hp : 0 < multCost K J ε := by unfold multCost; positivity
  refine ⟨Real.sqrt (Trial.mixC W D₀ η * multCost K J ε),by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd ha hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (6*p.box.X^3) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ p.box.hX))
  have hq := hj p.room p.room_two
  have h₁ : 1 ≤ J*p.room^(ε/6) := one_le_mul_of_one_le_of_one_le hJ
    (Real.one_le_rpow (one_le_two.trans p.room_two) (by positivity))
  refine (p.quoted_fit hη (min_le_left ..) hd ha ht hD₀ hD h₁ hq).trans ?_
  have hu := avg_power p.box.hX (min_le_right (1:ℝ) (ε/39)) hJ ht'
  refine mul_le_mul_of_nonneg_right ?_ (prize_nn e d)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (mul_pos hc hp).le,mul_assoc (Trial.mixC ..)]
  rw [←p.box_X]
  exact mul_le_mul_of_nonneg_left hu hc.le
end MovingKloosterman
end

/-! ### ShiftComplete -/

/-! Reduction of the issued conjunction to the positive interval norm with one multiplier. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}
open MovingPlane.Average

theorem shift_first (h : Line.Provides (Line.shifted theta)) : First := by
  apply beyond_iff.mpr
  exact (quoted_pair h).blocks.restrict (fun e hd _ => intervals_fit e hd)

theorem shift_complete (h : Line.Provides (Line.shifted (7/32))) : LiveAssing :=
  ⟨shift_first h,prime_distribution⟩

end MovingKloosterman
end

/-! ### FiniteJoint -/

/-! An asymptotic estimate at a fixed unramified prime suffices for the whole conjunction. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


open MovingKloosterman

theorem law_first (h : Law (7/32)) : First :=
  shift_first (intervals_of_law (by norm_num) h)

theorem law_joint (h : Law (7/32)) : LiveAssing :=
  ⟨law_first h,prime_distribution⟩

end MovingPlane.Hecke
end

/-! ### AtomJoint -/

/-! The remaining implication for the issued clause with one positive unit-frequency test. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


open MovingKloosterman

theorem single_joint (h : Single (7/32)) : LiveAssing :=
  law_joint ((single_iff (by norm_num)).mp h)

end MovingPlane.Hecke
end
