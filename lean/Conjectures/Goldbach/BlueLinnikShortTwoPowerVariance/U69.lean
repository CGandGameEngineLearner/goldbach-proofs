import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U68
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R11
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger069 for the common LinnikFiveUnconditional environment.

/- NectarShape -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

variable {h : ℝ}

def front (h x : ℝ) := 1-(h-x)^2/h^2
def slack (h y : ℝ) := max (h-√(1-y^2)) 0
def back (h x : ℝ) := slack h x ^ 2 / h^2

lemma opposed (hxy : x^2+y^2 ≤ 1) :
    front h x + back h y ≤ 1 := by
  have ht : x ≤ √(1-y^2) := Real.le_sqrt_of_sq_le (by linarith only [hxy])
  have ha : slack h y ≤ |h-x| := max_le
    ((sub_le_sub_left ht h).trans (le_abs_self _)) (abs_nonneg _)
  have hb : 0 ≤ slack h y := le_max_right _ _
  have hc := pow_le_pow_left₀ hb ha 2
  rw [sq_abs] at hc
  have h₁ := div_le_div_of_nonneg_right hc (sq_nonneg h)
  unfold front back
  linarith only [h₁]

def bend (hp : 0 < h) (hu : h ≤ 1) : Conflict where
  f := front h
  g := back h
  hf := by unfold front; fun_prop
  hg := by unfold back slack; fun_prop
  zf := by simp [front,hp.ne']
  zg := by simp [back,slack,max_eq_right (sub_nonpos.mpr hu)]
  unit := fun _ _ _ _ hxy => opposed (h:=h) hxy

end
end Linnik2.Finch.Nectar

end

/- NectarMoment -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

variable (v : I → ℝ) (h : ℝ)

omit [Nonempty I] in
theorem mixed (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, v i * √(1-v i^2)) ≤ √((𝔼 i, v i)^2 - (𝔼 i, v i^2)^2) := by
  have ha := Arcade.jensen (fun i => (hv i).1) v
  have hb := Arcade.jensen (fun i => (hv i).1) (fun i => √(1-v i^2))
  have ht (i) : (√(1-v i^2))^2 = 1-v i^2 := Real.sq_sqrt (sub_nonneg.mpr
    (pow_le_one₀ (hv i).1 (hv i).2))
  simp only [←pow_two] at ha
  simp only [ht,mul_sub,mul_one,expect_sub_distrib] at hb
  exact Real.le_sqrt_of_sq_le (by linarith only [ha,hb])

def debit (h m V : ℝ) := max (h*m - √(m^2-V^2)) 0

omit [Nonempty I] in
lemma cover (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    debit h (𝔼 i, v i) (𝔼 i, v i^2) ≤ 𝔼 i, v i * slack h (v i) := by
  apply max_le
  · have h₀ : (𝔼 i, v i*(h-√(1-v i^2))) ≤ 𝔼 i, v i*slack h (v i) :=
      expect_le_expect fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hv i).1
    simp only [mul_sub,expect_sub_distrib,←expect_mul] at h₀
    rw [mul_comm h]
    exact (sub_le_sub_left (mixed v hv) _).trans h₀
  exact expect_nonneg fun i _ => mul_nonneg (hv i).1 (le_max_right _ _)

omit [Nonempty I] in
theorem debit_sq (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    debit h (𝔼 i, v i) (𝔼 i, v i^2) ^ 2 ≤
      (𝔼 i, v i^2) * (𝔼 i, slack h (v i)^2) :=
  (pow_le_pow_left₀ (le_max_right _ _) (cover v h hv) 2).trans
    (expect_mul_sq_le_sq_mul_sq univ v (fun i => slack h (v i)))

end
end Linnik2.Finch.Nectar

end

/- NectarPrice -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

variable {h : ℝ} (v : I → ℝ)

def bill (h m V : ℝ) := V-2*h*m+h^2
def credit (h m V : ℝ) := debit h m V ^ 2 / V

theorem front_eq (h : ℝ) :
    (𝔼 i, front h (v i)) = 1-bill h (𝔼 i, v i) (𝔼 i, v i^2)/h^2 := by
  simp only [front,sub_sq,expect_sub_distrib,expect_add_distrib,←expect_div,←mul_expect,
    expect_const univ_nonempty,bill]
  ring

omit [Nonempty I] in
theorem back_lower (h : ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    credit h (𝔼 i, v i) (𝔼 i, v i^2)/h^2 ≤ 𝔼 i, back h (v i) := by
  simp only [credit,back,←expect_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 ≤ 𝔼 i, v i^2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h₀|hp
  · rw [←h₀,div_zero]
    exact expect_nonneg fun _ _ => sq_nonneg _
  rw [div_le_iff₀ hp,mul_comm]
  exact debit_sq v h hv

theorem bill_high (hp : 0 < h) (hu : h ≤ 1)
    (ha : bill h (𝔼 i, v i) (𝔼 i, v i^2) ≤ a) :
    1-a/h^2 ≤ 𝔼 i, (bend hp hu).f (v i) := by
  change 1-a/h^2 ≤ 𝔼 i, front h (v i)
  rw [front_eq]
  exact sub_le_sub_left (div_le_div_of_nonneg_right ha (sq_nonneg h)) _

omit [Nonempty I] in
theorem credit_low (hp : 0 < h) (hu : h ≤ 1)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hb : b ≤ credit h (𝔼 i, v i) (𝔼 i, v i^2)) :
    b/h^2 ≤ 𝔼 i, (bend hp hu).g (v i) :=
  (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans (back_lower v h hv)

end
end Linnik2.Finch.Nectar

end

/- NectarCoins -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

variable (C : Conflict)

def heads (v : I → ℝ) (z : I × Fin n) :=
  gate (headAt C z.2) ((1+(v z.1)^2)/2)
def tails (v : I → ℝ) (z : I × Fin n) :=
  gate (tailAt C z.2) ((1+(v z.1)^2)/2)

lemma greater (h : a ≤ x → b ≤ y) : gate a x ≤ gate b y := by
  by_cases h₀ : a ≤ x
  · simp only [gate,ite_eq_left h₀,ite_eq_left (h h₀),le_refl]
  rw [gate,ite_eq_right h₀]
  exact (gate_mem ..).1

variable [NeZero n] (v : I → ℝ)

lemma mean_heads (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, C.f (v i))-1/(n:ℝ) ≤ 𝔼 z : I × Fin n, heads C v z := by
  have ha := expect_le_expect (s:=univ) fun i _ => sample_one n (left C (hv i))
  rw [expect_sub_distrib,expect_const univ_nonempty] at ha
  rw [←univ_product_univ,expect_product]
  refine ha.trans (expect_le_expect fun i _ => expect_le_expect fun j _ => ?_)
  exact greater ((thresholds C j).choose_spec.choose_spec.2.1 _ (hv i))

lemma mean_tails (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, C.g (v i))-1/(n:ℝ) ≤ 𝔼 z : I × Fin n, tails C v z := by
  have ha := expect_le_expect (s:=univ) fun i _ => sample_rev n (right C (hv i))
  rw [expect_sub_distrib,expect_const univ_nonempty] at ha
  rw [←univ_product_univ,expect_product]
  refine ha.trans (expect_le_expect fun i _ => expect_le_expect fun j _ => ?_)
  exact greater ((thresholds C j).choose_spec.choose_spec.2.2 _ (hv i))

variable [NeZero m]

lemma head_gate (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hr : r+2*δ ≤ 𝔼 i, C.f (v i)) (hn : 1/(n:ℝ) ≤ δ)
    (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    1-ε ≤ 𝔼 z : Fin m → I × Fin n, gate r (𝔼 j, heads C v (z j)) := by
  refine chance _ (fun _ => gate_mem ..) hδ (le_trans ?_ (mean_heads C v hv)) hm
  linarith only [hn,hr]

lemma tail_gate (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : s+2*δ ≤ 𝔼 i, C.g (v i)) (hn : 1/(n:ℝ) ≤ δ)
    (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    1-ε ≤ 𝔼 z : Fin m → I × Fin n, gate s (𝔼 j, tails C v (z j)) := by
  refine chance _ (fun _ => gate_mem ..) hδ (le_trans ?_ (mean_tails C v hv)) hm
  linarith only [hn,hs]

end
end Linnik2.Finch.Nectar

end

/- NectarBoard -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac Gannet
open Pecan (gate)
variable (ρ : Law)

variable (C : Conflict)

lemma choice (i : Fin n) (σ : Law) :
    SlotTest (shaped σ) (max (headAt C i) (tailAt C i)) (min (headAt C i) (tailAt C i)) := by
  obtain ⟨hu,hv,hc⟩ := scoresAt C i
  let b := (1.5+headAt C i+tailAt C i)/2
  have hb : 1.5 < b := by unfold b; linarith
  refine (shaped_qualified σ hb).slotTest (lt_min ?_ ?_) (min_le_max ..)
    (max_le hu.2 hv.2) ?_
  · linarith only [hu.1]
  · linarith only [hv.1]
  rw [max_add_min]
  unfold b
  linarith only [hc]

def table (P : Program) (r t r' t' : ℝ) (z : Fin m → Law × Fin n) :=
  program ρ P (fun i => shaped (z i).1) (fun i => headAt C (z i).2)
    (fun i => tailAt C (z i).2) r t r' t'

variable {P : Program}

lemma table_at (z : Fin m → Law × Fin n) (v : Fin d → ℝ) :
    table ρ C P r t r' t' z d v = factor (selected ρ d v) (P d v)
      (𝔼 j, gate (headAt C (z j).2) ((1+selected (z j).1 d v)/2))
      (𝔼 j, gate (tailAt C (z j).2) ((1+selected (z j).1 d v)/2)) r t r' t' := rfl

lemma table_chain (a : ℕ → Fin m → Law × Fin n) (d : ℕ) :
    table ρ C P r t r' t' (a d) d =
      table ρ C P r t r' t' (fun j => (chain fun n => (a n j).1,(a d j).2)) d := by
  funext v
  rw [table_at,table_at]
  simp only [selected,chain]

theorem adaptive (m n : ℕ) [NeZero m] (hP : SlotTest P r t)
    (hc : 1 < r'+t') : Flexible (table (m:=m) (n:=n) ρ C P r t r' t') 2.2043 := by
  intro a ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε he
  let b (d : ℕ) : Fin m → Fin n := fun i => (a d i).2
  let σ (i : Fin m) := chain (fun d => (a d i).1)
  let test (z : Fin m → Fin n) := table ρ C P r t r' t' (fun i => (σ i,z i))
  have ht (z : Fin m → Fin n) : Pays (test z) 2.2043 :=
    program_paid ρ hP (fun i => choice C (z i) (σ i)) hc
  filter_upwards [eventually_all.mpr (fun z => ht z h hv hk hk' ε he)] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  intro w _ hw
  have gh : weightAt (fun d => table ρ C P r t r' t' (a d) d) q.factorial =
      weightAt (test (b q.factorial)) q.factorial := by
    funext X _ y
    rw [weightAt,table_chain]
    rfl
  simp_rw [gh]
  exact hq (b q.factorial) w hw

def sampled (m n : ℕ) (P : Program) (r t r' t' : ℝ) : Program := fun d v =>
  𝔼 z : Fin m → Fin d × Fin n, factor (selected ρ d v) (P d v)
    (𝔼 j, heads C v (z j)) (𝔼 j, tails C v (z j)) r t r' t'

theorem board_sample (m n : ℕ) [NeZero n] (P : Program) (r t r' t' : ℝ) :
    Sampled (table (m:=m) (n:=n) ρ C P r t r' t') (sampled ρ C m n P r t r' t') := by
  intro d _
  let Z := Fin m → Fin d × Fin n
  have ht : 0 < (Fintype.card Z:ℝ) := by positivity
  refine ⟨Z,inferInstance,fun _ => (Fintype.card Z:ℝ)⁻¹,
    fun z j => (atNat (z j).1.val,(z j).2),fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ ht.ne']
  intro v
  rw [sampled,expect_eq_sum_div_card,card_univ,←mul_sum,div_eq_inv_mul]
  simp only [Z,heads,tails,table_at,atNat_select]

end
end Linnik2.Finch.Nectar

end

/- NectarSignal -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac Gannet
open Pecan (gate)
variable (ρ : Law)

variable (C : Conflict)

variable {P : Program}

def active (P : Program) (r t r' t' : ℝ) : Program := fun d v =>
  factor (selected ρ d v) (P d v) (𝔼 i, C.f (v i)) (𝔼 i, C.g (v i)) r t r' t'

lemma high {x : ℝ} {w : I → ℝ} {R : Prop} [Decidable R]
    (h : R → 1-ε ≤ 𝔼 z, gate r' (w z)) :
    (1-ε)*(if r ≤ x ∧ R then (1:ℝ) else 0) ≤
      𝔼 z, (if r ≤ x ∧ r' ≤ w z then (1:ℝ) else 0) := by
  by_cases a : r ≤ x
  · simp only [a,true_and]
    split
    · rename_i hh
      rw [mul_one]
      exact h hh
    rw [mul_zero]
    exact expect_nonneg fun _ _ => (gate_mem _ _).1
  simp [a,expect_const univ_nonempty]

variable [NeZero d] [NeZero n] [NeZero m]

lemma sample_below {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hp : selected ρ d v ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (he : 0 ≤ ε) (hn : 1/(n:ℝ) ≤ δ) (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    (1-ε)*active ρ C P r t r' t' d v ≤ sampled ρ C m n P r t (r'-2*δ) (t'-2*δ) d v := by
  have hh : r' ≤ (𝔼 i, C.f (v i)) → 1-ε ≤
      𝔼 z : Fin m → Fin d × Fin n, gate (r'-2*δ) (𝔼 j, heads C v (z j)) := by
    intro hr
    exact head_gate C v hv hδ (by rw [sub_add_cancel];exact hr) hn hm
  have hg : t' ≤ (𝔼 i, C.g (v i)) → 1-ε ≤
      𝔼 z : Fin m → Fin d × Fin n, gate (t'-2*δ) (𝔼 j, tails C v (z j)) := by
    intro ht
    exact tail_gate C v hv hδ (by rw [sub_add_cancel];exact ht) hn hm
  unfold active sampled Gannet.factor
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε),
    expect_add_distrib,←mul_expect,←mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (high hh) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (low_rate he hg) hp.1)

end
end Linnik2.Finch.Nectar

end

/- NectarTariff -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac Gannet
open Pecan (gate)
variable (ρ : Law)

variable (C : Conflict)

variable {P : Program}
theorem active_cost (hP : SlotTest P r t) (hc : 1 < r'+t') :
    Pays (active ρ C P r t r' t') 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  let δ := (r'+t'-1)/8
  have hδ : 0 < δ := by unfold δ; linarith only [hc]
  obtain ⟨n,hn₀,hn⟩ := size_choice hδ
  obtain ⟨m,hm₀,hm⟩ := size_choice (show 0 < η*δ^2 by positivity)
  have hPay : Pays (sampled ρ C m n P r t (r'-2*δ) (t'-2*δ)) 2.2043 := (adaptive ρ C m n hP
    (show 1 < r'-2*δ+(t'-2*δ) by unfold δ; linarith only [hc])).sample
      (board_sample ρ C m n P r t (r'-2*δ) (t'-2*δ))
  filter_upwards [hPay h hv hk hk' (21*η) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (fun y => sample_below ρ C (envelope_mem _ y) (selected_mem ρ y) hδ hη.le hn hm)

def label (hP : SlotTest P r t) (hc : 1 < r'+t') : Label :=
  ⟨active ρ C P r t r' t',2.2043,by norm_num,active_cost ρ C hP hc,by
   intro d X _ _ y
   have hp := selected_mem (d:=d) ρ y
   unfold weightAt active Gannet.factor
   exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (by split <;> norm_num))
     (mul_nonneg hp.1 (by split <;> norm_num))⟩

end
end Linnik2.Finch.Nectar

end

/- NectarLocal -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac Gannet
open Pecan (gate)
variable (ρ : Law)

variable {a b h : ℝ} {P : Program}

def fee (h a b : ℝ) (P : Program) (r t : ℝ) : Program := fun d v =>
  (1-selected ρ d v)*(if r ≤ P d v ∧ bill h (plain d v) (squared d v) ≤ a then (1:ℝ) else 0) +
  selected ρ d v*(if t ≤ P d v ∨ b ≤ credit h (plain d v) (squared d v) then (1:ℝ) else 0)

lemma monotone {A B : Prop} [Decidable A] [Decidable B] (h : A → B) :
    (if A then (1:ℝ) else 0) ≤ (if B then (1:ℝ) else 0) := by
  by_cases ha : A
  · rw [ite_eq_left ha,ite_eq_left (h ha)]
  rw [ite_eq_right ha]
  split <;> norm_num

theorem fee_cost (hp : 0 < h) (hu : h ≤ 1) (hab : a < b) (hP : SlotTest P r t) :
    Pays (fee ρ h a b P r t) 2.2043 := by
  have hh : 1 < 1-a/h^2 + b/h^2 := by
    linarith only [div_lt_div_of_pos_right hab (pow_pos hp 2)]
  apply pays_mean (P:=fun _ : Unit => active ρ (bend hp hu) P r t (1-a/h^2) (b/h^2))
    (fun _ => active_cost ρ _ hP hh)
  intro d X _ _ y
  rw [expect_const univ_nonempty]
  have hs := selected_mem (d:=d) ρ y
  unfold weightAt fee active Gannet.factor
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (monotone ?_) (sub_nonneg.mpr hs.2)
    exact fun hxy => ⟨hxy.1,bill_high _ hp hu hxy.2⟩
  refine mul_le_mul_of_nonneg_left (monotone ?_) hs.1
  exact fun hxy => hxy.imp_right (credit_low _ hp hu (envelope_mem _ y))

def price (hp : 0 < h) (hu : h ≤ 1) (hab : a < b) (hP : SlotTest P r t) : Label :=
  ⟨fee ρ h a b P r t,2.2043,by norm_num,fee_cost ρ hp hu hab hP,by
   intro d X _ _ y
   have hs := selected_mem (d:=d) ρ y
   unfold weightAt fee
   exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (by split <;> norm_num))
     (mul_nonneg hs.1 (by split <;> norm_num))⟩

end
end Linnik2.Finch.Nectar

end

/- TamarackFour -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

omit [Fintype I] in
def mask (σ : Equiv.Perm I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun u i := (27*u i + 9*u (σ i) + 3*u (σ (σ i)) + u (σ (σ (σ i))))/40
  map_add' u v := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c u := by funext i; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

def rough (f : I → ℝ) := 𝔼 i, (f i-f (σ i))^2
def energy (f : I → ℝ) := (𝔼 i, f i^2) + (3/4)*rough σ f

omit [Fintype I] in
lemma ripple (i : I) :
    (3 * mask σ f i - mask σ f (σ i)) / 2 =
      (81*f i - f ((σ^4) i))/80 := by
  rw [show (σ^4) i = σ (σ (σ (σ i))) by simp [pow_succ] ]
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma diff (a : ℝ) :
    (𝔼 i, (a*f i - f (σ i))^2) =
       (a-1)^2*(𝔼 i, f i^2) + a*rough σ f := by
  have hu : (𝔼 i, f (σ i)^2) = 𝔼 i, f i^2 :=
    Fintype.expect_equiv σ _ _ fun _ => rfl
  simp only [rough,sub_sq,mul_pow,expect_add_distrib,expect_sub_distrib,←mul_expect,
    mul_assoc,hu]
  ring

lemma recorded : energy σ (mask σ f) =
    (𝔼 i, f i ^ 2) + 81/6400*rough (σ^4) f := by
  have hh := expect_congr (show (univ : Finset I) = univ from rfl)
    (fun i _ => congrArg (fun t : ℝ => t^2) (ripple σ f i))
  simp only [div_pow,←expect_div] at hh
  rw [diff σ (mask σ f) 3,diff (σ^4) f 81] at hh
  unfold energy
  linarith only [hh]

end
end Linnik2.Tamarack

end

/- TamarackSolve -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

lemma control : (𝔼 i, f i^2) ≤ energy σ (mask σ f) := by
  rw [recorded]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (expect_nonneg fun _ _ => sq_nonneg _))

lemma faithful : Function.Injective (mask σ) := by
  intro v w he
  have hh := control σ (v-w)
  rw [map_sub,he,sub_self,energy,rough] at hh
  have hz : (𝔼 _ : I, (0:ℝ)) = 0 := by simp
  simp only [Pi.zero_apply,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    hz,mul_zero,add_zero] at hh
  have hn (i : I) : (v-w) i ^ 2 ≤ 0 := by
    have ht : (∑ i, (v-w) i ^ 2) ≤ 0 := by
      have : Nonempty I := ⟨i⟩
      rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),zero_mul] at hh
      exact hh
    exact (single_le_sum (f:=fun i => ((v-w) i)^2) (fun i _ => sq_nonneg _)
      (mem_univ i)).trans ht
  funext i
  have hh' := hn i
  rw [Pi.sub_apply] at hh'
  nlinarith only [hh']

lemma mask_mean : (𝔼 i, mask σ f i) = 𝔼 i, f i := by
  have hu (g : I → ℝ) : (𝔼 i, g (σ i)) = 𝔼 i, g i :=
    Fintype.expect_equiv σ _ _ fun _ => rfl
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk,←expect_div,expect_add_distrib,←mul_expect]
  rw [hu f,hu (fun i => f (σ i)),hu f,hu (fun i => f (σ (σ i))),hu (fun i => f (σ i)),hu f]
  ring

theorem recover :
    ∃ w : I → ℝ, mask σ w = f ∧ (𝔼 i, w i) = (𝔼 i, f i) ∧
      (𝔼 i, w i ^ 2) ≤ energy σ f := by
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective (faithful σ) f
  exact ⟨w,rfl,(mask_mean σ w).symm,control σ w⟩

end
end Linnik2.Tamarack

end

/- TamarackTwin -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

lemma relay :
    (𝔼 i, f i*g (σ i)) = 𝔼 i, f (σ.symm i)*g i :=
  Fintype.expect_equiv σ _ _ fun i => by rw [σ.symm_apply_apply]

lemma twin :
    (𝔼 i, f i * mask σ g i) = 𝔼 i, mask σ.symm f i * g i := by
  have h₂ : (𝔼 i, f i*g (σ (σ i))) = 𝔼 i, f (σ.symm (σ.symm i))*g i :=
    Fintype.expect_equiv (σ.trans σ) _ _ fun i => by simp
  have h₃ : (𝔼 i, f i*g (σ (σ (σ i)))) = 𝔼 i, f (σ.symm (σ.symm (σ.symm i)))*g i :=
    Fintype.expect_equiv ((σ.trans σ).trans σ) _ _ fun i => by simp
  have hr := relay σ f g
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk,mul_div_assoc',div_mul_eq_mul_div,
    mul_add,add_mul,mul_left_comm (f _),mul_assoc,←expect_div,expect_add_distrib,←mul_expect]
  rw [hr,h₂,h₃]

def pair (K : I × I → ℝ) (p : I × I) :=
  mask σ.symm (fun i => mask σ.symm (fun j => K (i,j)) p.2) p.1

lemma two (K : I × I → ℝ) :
    (𝔼 ij, K ij * (mask σ f ij.1 * mask σ g ij.2)) =
    𝔼 ij, pair σ K ij * (f ij.1*g ij.2) := by
  rw [←univ_product_univ,expect_product,expect_product]
  let H := fun i j => mask σ.symm (fun j => K (i,j)) j
  refine Eq.trans (b:=(𝔼 i, 𝔼 j, H i j * (mask σ f i*g j))) ?_ ?_
  · refine expect_congr rfl fun i _ => ?_
    simp only [mul_comm (mask σ f i),←mul_assoc,←expect_mul,H]
    rw [twin σ _ g]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  simp only [←mul_assoc,←expect_mul]
  rw [twin σ _ f]
  rfl

end
end Linnik2.Tamarack

end

/- TamarackCubic -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

def triple (K : (I × I) × I → ℝ) (p : (I × I) × I) :=
  pair σ (fun ij => mask σ.symm (fun k => K (ij,k)) p.2) p.1

lemma three (h : I → ℝ) (K : (I × I) × I → ℝ) :
    (𝔼 p, K p * (mask σ f p.1.1 * mask σ g p.1.2 * mask σ h p.2)) =
    𝔼 p, triple σ K p * (f p.1.1*g p.1.2*h p.2) := by
  rw [←univ_product_univ,expect_product,expect_product]
  let H := fun ij k => mask σ.symm (fun k => K (ij,k)) k
  refine Eq.trans (b:=(𝔼 ij, 𝔼 k, H ij k * (mask σ f ij.1*mask σ g ij.2*h k))) ?_ ?_
  · refine expect_congr rfl fun ij _ => ?_
    simp only [mul_comm (mask σ f ij.1 * mask σ g ij.2),
      ←mul_assoc,←expect_mul,H]
    rw [twin σ _ h]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  simp only [← mul_assoc _ _ (h k),←expect_mul]
  rw [two σ f g]
  rfl

lemma norm_pair :
    (𝔼 ij : I × I, (f ij.1*g ij.2)^2) = (𝔼 i, f i^2)*(𝔼 i, g i^2) := by
  rw [←univ_product_univ,expect_product]
  simp only [mul_pow,←mul_expect,←expect_mul]

lemma norm_triple (h : I → ℝ) :
    (𝔼 p : (I × I) × I, (f p.1.1*g p.1.2*h p.2)^2) =
      (𝔼 i, f i^2)*(𝔼 i, g i^2)*(𝔼 i, h i^2) := by
  rw [←univ_product_univ,expect_product]
  simp only [show ∀ a b : ℝ, (a*b)^2 = a^2*b^2 from fun a b => mul_pow a b 2,←mul_expect,←expect_mul]
  rw [←norm_pair]
  simp only [mul_pow]

end
end Linnik2.Tamarack

end

/- TamarackDual -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

lemma energy_nn : 0 ≤ energy σ f := add_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num)
    (expect_nonneg fun _ _ => sq_nonneg _))

lemma one_bound (K : I → ℝ) :
    (𝔼 i, K i*f i)^2 ≤ (𝔼 i, (mask σ.symm K i)^2)*energy σ f := by
  obtain ⟨u,rfl,_,hu⟩ := recover σ f
  rw [twin]
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_left hu (expect_nonneg fun _ _ => sq_nonneg _))

lemma two_bound (K : I × I → ℝ) :
    (𝔼 i, K i*(f i.1*g i.2))^2 ≤ (𝔼 i, pair σ K i^2)*(energy σ f*energy σ g) := by
  obtain ⟨u,rfl,_,hu⟩ := recover σ f
  obtain ⟨v,rfl,_,hv⟩ := recover σ g
  rw [two]
  have ht := (norm_pair u v).trans_le
    (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (energy_nn _ _))
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_left ht (expect_nonneg fun _ _ => sq_nonneg _))

lemma three_bound (h : I → ℝ) (K : (I × I) × I → ℝ) :
    (𝔼 i, K i*(f i.1.1*g i.1.2*h i.2))^2 ≤
      (𝔼 i, triple σ K i^2)*(energy σ f*energy σ g*energy σ h) := by
  obtain ⟨u,rfl,_,hu⟩ := recover σ f
  obtain ⟨v,rfl,_,hv⟩ := recover σ g
  obtain ⟨w,rfl,_,hw⟩ := recover σ h
  rw [three]
  have ht := (norm_triple u v w).trans_le (mul_le_mul
    (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (energy_nn _ _)) hw
    (expect_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (energy_nn _ _) (energy_nn _ _)))
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_left ht (expect_nonneg fun _ _ => sq_nonneg _))

end
end Linnik2.Tamarack

end

/- TamarackFilter -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

omit [Fintype I] in
def short (σ : Equiv.Perm I) (f : I → ℝ) (i : I) := (3*f i + f (σ i))/4

omit [Fintype I] in
lemma mask_short (i : I) :
    mask σ f i = (9*short σ f i + short σ f ((σ^2) i))/10 := by
  simp only [mask, short, LinearMap.coe_mk, AddHom.coe_mk, sq, Equiv.Perm.mul_apply]
  ring

lemma short_square :
    (𝔼 i, (short σ f i)^2) = (𝔼 i, f i^2) - (3/16)*rough σ f := by
  have he := diff σ f (-3)
  have ht (i : I) : short σ f i^2 = ((-3)*f i-f (σ i))^2/16 := by
    unfold short
    ring
  simp_rw [ht]
  rw [←expect_div,he]
  ring

lemma mask_square :
    (𝔼 i, mask σ f i^2) = (𝔼 i, f i^2) - (3/16)*rough σ f -
      (9/100)*rough (σ^2) (short σ f) := by
  have ht (i : I) : mask σ f i^2 =
      ((-9)*short σ f i-short σ f ((σ^2) i))^2/100 := by
    rw [mask_short]
    ring
  simp_rw [ht]
  rw [←expect_div,diff (σ^2) (short σ f) (-9),short_square]
  ring

lemma rough_symm : rough σ.symm f = rough σ f := by
  symm
  exact Fintype.expect_equiv σ _ _ fun i => by
    simp only [Equiv.symm_apply_apply]
    ring

lemma mask_gain :
    (𝔼 i, mask σ.symm f i^2) + (3/16)*rough σ f ≤ 𝔼 i, f i^2 := by
  rw [mask_square,rough_symm]
  have ht : 0 ≤ rough (σ.symm^2) (short σ.symm f) := expect_nonneg fun _ _ => sq_nonneg _
  linarith only [ht]

end
end Linnik2.Tamarack

end

/- TamarackCircle -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

def speed (σ : Equiv.Perm I) (f g : I → ℝ) : ℝ :=
  (𝔼 i, mask σ.symm f i^2) + (𝔼 i, mask σ.symm g i^2)

variable [Nonempty I]
variable {e : I → ℂ} {z : ℂ}

lemma jump (h : ∀ i, ‖e i‖ = 1) (ht : (𝔼 i, e i) = z)
    (hd : ∀ i, e (σ i) = e i^2) :
    rough σ (fun i => (e i).re-z.re) + rough σ (fun i => (e i).im-z.im) =
    2 - 2*z.re := by
  have hu : (𝔼 i, (e i).re) = z.re := by
    rw [←ht]
    simp only [expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]
  have h1 (i : I) : ‖e i-e (σ i)‖^2 = 2 - 2*(e i).re := by
    rw [hd,show e i-e i^2 = (1-e i)*e i by ring,norm_mul,h,mul_one,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have he := Complex.normSq_eq_norm_sq (e i)
    rw [h,Complex.normSq_apply] at he
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    linarith only [he]
  unfold rough
  rw [←expect_add_distrib]
  refine Eq.trans (b := 𝔼 i, (2-2*(e i).re)) ?_ (by
    rw [expect_sub_distrib,expect_const univ_nonempty,←mul_expect,hu])
  refine expect_congr rfl fun i _ => ?_
  rw [←h1,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

end
end Linnik2.Tamarack

end

/- TamarackSpeed -/
section
namespace Linnik2.Tamarack
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] (σ : Equiv.Perm I) (f g : I → ℝ)

variable [Nonempty I]
variable {e : I → ℂ} {z : ℂ}

lemma circle (h : ∀ i, ‖e i‖ = 1) (ht : (𝔼 i, e i) = z) :
    (𝔼 i, ((e i).re-z.re)^2) + (𝔼 i, ((e i).im-z.im)^2) =
      1 - ‖z‖^2 := by
  have ht1 : (𝔼 i, (e i).re) = z.re := by
    rw [←ht]
    simp only [expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]
  have ht2 : (𝔼 i, (e i).im) = z.im := by
    rw [←ht]
    simp only [expect_eq_sum_div_card,Complex.div_natCast_im,Complex.im_sum]
  rw [←expect_add_distrib]
  have hb (i : I) :
      ((e i).re-z.re)^2+((e i).im-z.im)^2 =
      1 + ‖z‖^2 - 2*z.re*(e i).re - 2*z.im*(e i).im := by
    have he := Complex.normSq_eq_norm_sq (e i)
    rw [h,Complex.normSq_apply] at he
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linarith only [he]
  simp only [hb,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,ht1,ht2]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma speed_bound (h : ∀ i, ‖e i‖ = 1) (ht : (𝔼 i, e i) = z)
    (hd : ∀ i, e (σ i) = e i^2) :
    speed σ (fun i => (e i).re-z.re) (fun i => (e i).im-z.im) ≤
      5/8 + 3/8*z.re - ‖z‖^2 := by
  have hb := add_le_add (mask_gain σ fun i => (e i).re-z.re)
    (mask_gain σ fun i => (e i).im-z.im)
  rw [circle h ht] at hb
  unfold speed
  linarith only [hb,jump σ h ht hd]

lemma speed_uniform (h : ∀ i, ‖e i‖ = 1) (ht : (𝔼 i, e i) = z)
    (hd : ∀ i, e (σ i) = e i^2) :
    speed σ (fun i => (e i).re-z.re) (fun i => (e i).im-z.im) ≤ 169/256 := by
  refine (speed_bound σ h ht hd).trans ?_
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [sq_nonneg (z.re-3/16),sq_nonneg z.im]

end
end Linnik2.Tamarack

end

/- HollyDrive -/
section
namespace Linnik2.Holly
open Finset Real
open Linnik2.Tamarack (rough)
open scoped BigOperators Classical NNReal
noncomputable section
variable {I : Type} [Fintype I] (x : ℝ≥0) (σ : Equiv.Perm I) (f g : I → ℝ)

def rate (x : ℝ≥0) : ℝ := x*(1+(x:ℝ))
def load (x : ℝ≥0) (σ : Equiv.Perm I) (f : I → ℝ) : ℝ :=
  (𝔼 i, f i^2) + rate x * rough σ f

omit [Fintype I] in
def drive (x : ℝ≥0) (σ : Equiv.Perm I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := (1+(x:ℝ))*f i-(x:ℝ)*f (σ i)
  map_add' u v := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c u := by funext i; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma identity : (𝔼 i, drive x σ f i^2) = load x σ f := by
  have hu : (𝔼 i, f (σ i)^2) = 𝔼 i, f i^2 :=
    Fintype.expect_equiv σ _ _ fun _ => rfl
  have ht (i : I) : drive x σ f i^2 = f i^2 + rate x*(f i-f (σ i))^2 +
      (x:ℝ)*(f i^2-f (σ i)^2) := by
    simp only [drive,LinearMap.coe_mk,AddHom.coe_mk,rate]
    ring
  simp only [ht,load,rough,expect_add_distrib,←mul_expect,expect_sub_distrib,hu,
    sub_self,mul_zero,add_zero]

lemma control : (𝔼 i, f i^2) ≤ 𝔼 i, drive x σ f i^2 := by
  rw [identity]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold rate; positivity)
    (expect_nonneg fun _ _ => sq_nonneg _))

lemma adjoint :
    (𝔼 i, f i * drive x σ g i) = 𝔼 i, drive x σ.symm f i * g i := by
  simp only [drive,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,sub_mul,mul_assoc,
    mul_left_comm (f _) (1+(x:ℝ)),mul_left_comm (f _) (x:ℝ),
    expect_sub_distrib,←mul_expect,Tamarack.relay σ f g]


end
end Linnik2.Holly

end

/- HollySolve -/
section
namespace Linnik2.Holly
open Finset Real
open Linnik2.Tamarack (rough)
open scoped BigOperators Classical NNReal
noncomputable section
variable {I : Type} [Fintype I] (x : ℝ≥0) (σ : Equiv.Perm I) (f g : I → ℝ)

lemma faithful : Function.Injective (drive x σ) := by
  intro v w he
  have hh := control x σ (v-w)
  rw [map_sub,he,sub_self] at hh
  have hz : (𝔼 _ : I, (0:ℝ)) = 0 := by simp
  simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    hz] at hh
  have hn (i : I) : (v-w) i ^ 2 ≤ 0 := by
    have ht : (∑ i, (v-w) i ^ 2) ≤ 0 := by
      have : Nonempty I := ⟨i⟩
      rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),zero_mul] at hh
      exact hh
    exact (single_le_sum (f:=fun i => ((v-w) i)^2) (fun i _ => sq_nonneg _)
      (mem_univ i)).trans ht
  funext i
  have hh' := hn i
  rw [Pi.sub_apply] at hh'
  nlinarith only [hh']

def unit (x : ℝ≥0) (σ : Equiv.Perm I) : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  LinearEquiv.ofBijective (drive x σ)
    ⟨faithful x σ,LinearMap.surjective_of_injective (faithful x σ)⟩
def mask (x : ℝ≥0) (σ : Equiv.Perm I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  (unit x σ).symm.toLinearMap

@[simp] lemma right : drive x σ (mask x σ f) = f := (unit x σ).apply_symm_apply f
@[simp] lemma left : mask x σ (drive x σ f) = f := (unit x σ).symm_apply_apply f

lemma twin :
    (𝔼 i, f i * mask x σ g i) = 𝔼 i, mask x σ.symm f i * g i := by
  have ht := adjoint x σ (mask x σ.symm f) (mask x σ g)
  rw [right,right] at ht
  exact ht.symm

lemma gain : load x σ (mask x σ f) = 𝔼 i, f i^2 := by
  rw [←identity,right]

lemma recover : ∃ u : I → ℝ, mask x σ u = f ∧ (𝔼 i, u i^2) = load x σ f :=
  ⟨drive x σ f,left x σ f,identity x σ f⟩

end
end Linnik2.Holly

end

/- HollyProduct -/
section
namespace Linnik2.Holly
open Finset Real
open Linnik2.Tamarack (rough)
open scoped BigOperators Classical NNReal
noncomputable section
variable {I : Type} [Fintype I] (x : ℝ≥0) (σ : Equiv.Perm I) (f g : I → ℝ)

def pair (K : I × I → ℝ) (p : I × I) :=
  mask x σ.symm (fun i => mask x σ.symm (fun j => K (i,j)) p.2) p.1

lemma two (K : I × I → ℝ) :
    (𝔼 ij, K ij * (mask x σ f ij.1 * mask x σ g ij.2)) =
    𝔼 ij, pair x σ K ij * (f ij.1*g ij.2) := by
  rw [←univ_product_univ,expect_product,expect_product]
  let H := fun i j => mask x σ.symm (fun j => K (i,j)) j
  refine Eq.trans (b:=(𝔼 i, 𝔼 j, H i j * (mask x σ f i*g j))) ?_ ?_
  · refine expect_congr rfl fun i _ => ?_
    simp only [mul_comm (mask x σ f i),←mul_assoc,←expect_mul,H]
    rw [twin x σ _ g]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  simp only [←mul_assoc,←expect_mul]
  rw [twin x σ _ f]
  rfl

def triple (K : (I × I) × I → ℝ) (p : (I × I) × I) :=
  pair x σ (fun ij => mask x σ.symm (fun k => K (ij,k)) p.2) p.1

lemma three (h : I → ℝ) (K : (I × I) × I → ℝ) :
    (𝔼 p, K p * (mask x σ f p.1.1 * mask x σ g p.1.2 * mask x σ h p.2)) =
    𝔼 p, triple x σ K p * (f p.1.1*g p.1.2*h p.2) := by
  rw [←univ_product_univ,expect_product,expect_product]
  let H := fun ij k => mask x σ.symm (fun k => K (ij,k)) k
  refine Eq.trans (b:=(𝔼 ij, 𝔼 k, H ij k * (mask x σ f ij.1*mask x σ g ij.2*h k))) ?_ ?_
  · refine expect_congr rfl fun ij _ => ?_
    simp only [mul_comm (mask x σ f ij.1 * mask x σ g ij.2),
      ←mul_assoc,←expect_mul,H]
    rw [twin x σ _ h]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  simp only [← mul_assoc _ _ (h k),←expect_mul]
  rw [two x σ f g]
  rfl

end
end Linnik2.Holly

end

/- HollyDual -/
section
namespace Linnik2.Holly
open Finset Real
open Linnik2.Tamarack (rough)
open scoped BigOperators Classical NNReal
noncomputable section
variable {I : Type} [Fintype I] (x : ℝ≥0) (σ : Equiv.Perm I) (f g : I → ℝ)

lemma one_bound (K : I → ℝ) :
    (𝔼 i, K i*f i)^2 ≤ (𝔼 i, (mask x σ.symm K i)^2)*load x σ f := by
  obtain ⟨u, rfl, hu⟩ := recover x σ f
  rw [twin,←hu]
  exact expect_mul_sq_le_sq_mul_sq ..

lemma two_bound (K : I × I → ℝ) :
    (𝔼 i, K i*(f i.1*g i.2))^2 ≤ (𝔼 i, pair x σ K i^2)*(load x σ f*load x σ g) := by
  obtain ⟨u, rfl, hu⟩ := recover x σ f
  obtain ⟨v, rfl, hv⟩ := recover x σ g
  rw [two,←hu,←hv,←Tamarack.norm_pair]
  exact expect_mul_sq_le_sq_mul_sq ..

lemma three_bound (h : I → ℝ) (K : (I × I) × I → ℝ) :
    (𝔼 i, K i*(f i.1.1*g i.1.2*h i.2))^2 ≤
      (𝔼 i, triple x σ K i^2)*(load x σ f*load x σ g*load x σ h) := by
  obtain ⟨u, rfl, hu⟩ := recover x σ f
  obtain ⟨v, rfl, hv⟩ := recover x σ g
  obtain ⟨w, rfl, hw⟩ := recover x σ h
  rw [three,←hu,←hv,←hw,←Tamarack.norm_triple]
  exact expect_mul_sq_le_sq_mul_sq ..

end
end Linnik2.Holly

end

/- MintSlope -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

def span (p t α β m V : ℝ) : ℝ :=
  (p^2-2*t-t^2)*V + t^2*m + α*(V-2*t*(m-V)+t^2*(1-m)) -
    β*(2*t*V-t^2*m) - (V-p*m)^2

lemma support (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hp : α-β = 1+2*t-2*p) :
    (x^2-p*x)^2 ≤ (p^2-2*t-t^2)*x^2 + t^2*x + α*(x^2-2*t*(x-x^2)+t^2*(1-x)) -
      β*(2*t*x^2-t^2*x) := by
  have h₀ := hx.1
  have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have h : 0 ≤ (x*(1-x)+α*(1-x)+β*x)*(x-t)^2 := by positivity
  linarith only [h,congrArg (fun y => y*x^3) hp]

theorem variance (hx : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hm : (𝔼 i, v i) = m) (hV : (𝔼 i, v i ^ 2) = V)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hp : α-β = 1+2*t-2*p) :
    (𝔼 i, (v i ^ 2-p*v i-(V-p*m))^2) ≤ span p t α β m V := by
  have ht := expect_le_expect (s:=univ) fun i _ => support (hx i) ha hb hp
  simp only [expect_add_distrib,expect_sub_distrib,←mul_expect,hm,hV,
     expect_const,univ_nonempty] at ht
  have he (i : I) : (v i ^ 2-p*v i-(V-p*m))^2 =
      (v i ^ 2-p*v i)^2-2*(V-p*m)*(v i ^ 2-p*v i)+(V-p*m)^2 := by ring
  simp only [he,expect_add_distrib,expect_sub_distrib,←mul_expect,hm,hV,
    expect_const,univ_nonempty]
  unfold span
  linarith only [ht]

end
end Linnik2.Mint

end

/- MintTable -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

lemma step : ∀ b i, stem b (i+1) = root b (i+1) - root b i := by decide +kernel
lemma height : ∀ b i, -292 ≤ stem b i ∧ stem b i ≤ 324 := by decide +kernel
lemma square_root : ∀ b, (∑ i, (root b i)^2) = if b then 236080 else 234544 := by
  decide +kernel
lemma square_stem : ∀ b, (∑ i, (stem b i)^2) = 491712 := by decide +kernel
lemma stem_zero : ∀ b, (∑ i, stem b i) = 0 := by decide +kernel

def core (b : Bool) (i : Fin 12) := (stem b i : ℝ)/735
def anti (b : Bool) (i : Fin 12) := (root b i : ℝ)/735

lemma split (b : Bool) (i : Fin 12) :
    core b (i+1) = anti b (i+1) - anti b i := by
  simp only [core,anti,step,Int.cast_sub,sub_div]

lemma ranged (b : Bool) (i : Fin 12) : core b i ∈ Set.Icc (-0.398:ℝ) 0.441 := by
  have hh : (-292:ℝ) ≤ stem b i ∧ (stem b i:ℝ) ≤ 324 := by exact_mod_cast height b i
  unfold core
  constructor <;> linarith only [hh.1,hh.2]

end
end Linnik2.Mint

end

/- MintClock -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

lemma anti_cost (b : Bool) :
    (𝔼 i, anti b i ^ 2) ≤ (0.19084:ℝ)^2 := by
  simp only [anti,expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,square_root]
  split <;> norm_num

lemma core_cost (b : Bool) :
    (𝔼 i, core b i ^ 2) ≤ (0.27542:ℝ)^2 := by
  simp only [core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,square_stem]
  norm_num

structure Clock (σ : Equiv.Perm I) (ι : I → Fin 12) : Prop where
  next : ∀ i, ι (σ i) = ι i + 1

variable {σ : Equiv.Perm I} {ι : I → Fin 12}

omit [Fintype I] [Nonempty I] in
lemma Clock.later (hc : Clock σ ι) (i : I) (n : ℕ) :
    ι ((σ^n) i) = ι i + n • (1:Fin 12) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hc.next,ih,succ_nsmul,add_assoc]

theorem Clock.mean (hc : Clock σ ι) (F : Fin 12 → ℝ) :
    (𝔼 i, F (ι i)) = 𝔼 j, F j := by
  have he (j : Fin 12) : (𝔼 i, F (ι i)) = 𝔼 i, F (ι i+j) := by
    symm
    refine Fintype.expect_equiv (σ^j.val) _ _ fun i => ?_
    have hx : ∀ k : Fin 12, k.val • (1:Fin 12) = k := by decide +kernel
    rw [hc.later,hx]
  have hs (i : I) : (𝔼 j, F (ι i+j)) = 𝔼 j, F j :=
    Fintype.expect_equiv (Equiv.addLeft (ι i)) _ _ fun _ => rfl
  conv_lhs => rw [←expect_const (univ_nonempty (α:=Fin 12)) (𝔼 i, F (ι i))]
  refine Eq.trans (b := 𝔼 j, 𝔼 i, F (ι i+j)) (expect_congr rfl fun j _ => he j) ?_
  rw [expect_comm]
  simp only [hs,expect_const,univ_nonempty]

end
end Linnik2.Mint

end

/- MintGradient -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} (b : Bool)

omit [Nonempty I] in
theorem Clock.exchange (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i) = 𝔼 i, anti b (ι i)*(w i-w (σ i)) := by
  have hh : (𝔼 i, (anti b (ι i)-core b (ι i))*w i) =
      𝔼 i, anti b (ι i)*w (σ i) := by
    symm
    refine Fintype.expect_equiv σ _ _ fun i => ?_
    rw [hc.next,split]
    ring
  simp only [sub_mul,expect_sub_distrib] at hh
  simp only [mul_sub,expect_sub_distrib]
  linarith only [hh]

lemma Clock.gradient (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i)^2 ≤ 0.19084^2 * Tamarack.rough σ w := by
  rw [hc.exchange b]
  have ht : (𝔼 i, anti b (ι i)^2) ≤ 0.19084^2 :=
    (hc.mean (fun j => anti b j ^ 2)).trans_le (anti_cost b)
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _))

lemma Clock.plain (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i)^2 ≤ 0.27542^2 * (𝔼 i, w i^2) := by
  have ht : (𝔼 i, core b (ι i)^2) ≤ 0.27542^2 :=
    (hc.mean (fun j => core b j ^ 2)).trans_le (core_cost b)
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _))

end
end Linnik2.Mint

end

/- MintDigit -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

def plus (b : Bool) (i : Fin 12) := ∑ j, ∑ k, ∑ l, flag b i j k l
def minus (b : Bool) (k : Fin 12) := ∑ i, ∑ j, ∑ l, flag b i j k l
def east (b : Bool) : Fin 12 → ℕ :=
  if b then ![408,286,504,288,374,312,504,264,408,312,462,288]
  else ![504,288,374,312,504,264,408,312,462,288,408,286]
def west (b : Bool) : Fin 12 → ℕ :=
  if b then ![286,480,312,374,312,480,286,408,312,440,312,408]
  else ![286,408,312,440,312,408,286,480,312,374,312,480]

lemma plus_exact : ∀ b i, plus b i = east b i := by decide +kernel
lemma minus_exact : ∀ b i, minus b i = west b i := by decide +kernel
lemma plus_total : ∀ b, ∑ i, east b i = 4410 := by decide +kernel
lemma balance : ∀ b i, 4*((east b i:ℤ)+west b i-735) = stem b i := by decide +kernel

end
end Linnik2.Mint

end

/- MintBox -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

abbrev R105 := ZMod 105
def yes (z d : R105) : ℕ :=
  if d.val % 3=1 ∧ (z+d).val % 5 ≠ 0 ∧ (z+d).val % 7 ≠ 0 then 1 else 0

def expn (i : Fin 12) : R105 := lift i
def four (z : R105) (i j k l : Fin 12) :=
  yes z (expn i+expn j-expn k-expn l)

lemma view (z d : ℕ) :
    yes z d = if d % 3=1 ∧ (z+d) % 5 ≠ 0 ∧ (z+d) % 7 ≠ 0 then 1 else 0 := by
  unfold yes R105
  rw [←Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 105)]

lemma lifted (b : Bool) (i j k l : Fin 12) :
    four (start b) i j k l = flag b i j k l := by
  have h : ∀ u : Fin 12, lift u ≤ 4096 := by decide +kernel
  have ha := h k
  have hb := h l
  unfold flag four
  dsimp only
  rw [←view,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,show ((105:ℕ):R105) = 0 by decide]
  unfold expn
  ring_nf

lemma recovered (b : Bool) (i : Fin 12) :
    24*((∑ j, ∑ k, ∑ l, (four (start b) i j k l : ℝ))+
        (∑ j, ∑ k, ∑ l, (four (start b) j k i l : ℝ)))/4410 - 4 = core b i := by
  simp only [lifted,←Nat.cast_sum]
  change 24*((plus b i:ℝ)+minus b i)/4410-4 = core b i
  rw [plus_exact,minus_exact,core,←balance]
  push_cast
  ring

end
end Linnik2.Mint

end

/- MintSpin -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

def mul (i : Fin 12) : R105 := (-2)^i.val
def flip (i : Fin 12) : Bool := decide (i.val % 2=1)

lemma orbits : ∀ z : R105, z.val % 3=1 → z.val % 5 ≠ 0 → z.val % 7 ≠ 0 →
    ∃ b : Bool, ∃ j, z = mul j*start b := by decide +kernel

lemma see (j : Fin 12) (z d : R105) :
    yes (mul j*z) (mul j*d) = yes z d := by
  have h : ∀ j z, (mul j*z).val % 3 = z.val % 3 ∧
      ((mul j*z).val % 5 ≠ 0 ↔ z.val % 5 ≠ 0) ∧
      ((mul j*z).val % 7 ≠ 0 ↔ z.val % 7 ≠ 0) := by decide +kernel
  unfold yes
  simp only [←mul_add,(h j d).1,(h j (z+d)).2.1,(h j (z+d)).2.2]

lemma tune : ∀ i j : Fin 12, expn (i+j) =
    if flip j then -(mul j * expn i) else mul j * expn i := by decide +kernel

lemma turn (z : R105) (r i j k l : Fin 12) :
    four (mul r*z) (i+r) (j+r) (k+r) (l+r) =
    if flip r then four z k l i j else four z i j k l := by
  simp only [four,tune]
  split
  · exact Eq.trans (congrArg (yes (mul r*z)) (show
        -(mul r * expn i) + -(mul r * expn j) - -(mul r * expn k) - -(mul r * expn l)
          = mul r * (expn k+expn l-expn i-expn j) by ring)) (see ..)
  · exact Eq.trans (congrArg (yes (mul r*z)) (show
        mul r * expn i + mul r * expn j - mul r * expn k - mul r * expn l
          = mul r * (expn i+expn j-expn k-expn l) by ring)) (see ..)

end
end Linnik2.Mint

end

/- MintRoll -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

def counts (z : R105) (i : Fin 12) :=
  ∑ j, ∑ k, ∑ l, ((four z i j k l:ℝ)+four z k l i j)
def score (z : R105) (i : Fin 12) := 24*counts z i/4410-4

lemma cycle (F : Fin 12 → Fin 12 → Fin 12 → ℝ) :
    (∑ j, ∑ k, ∑ l, F k l j) = ∑ j, ∑ k, ∑ l, F j k l := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma counts_eq (z : R105) (i : Fin 12) :
    counts z i = (∑ j, ∑ k, ∑ l, (four z i j k l:ℝ))+
        (∑ j, ∑ k, ∑ l, (four z j k i l:ℝ)) := by
  simp only [counts,sum_add_distrib]
  rw [cycle (fun j k l => (four z j k i l:ℝ))]

lemma counts_orbit (z : R105) (r i : Fin 12) :
    counts (mul r*z) (i+r) = counts z i := by
  symm
  unfold counts
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun j => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,turn]
  split <;> ring

lemma score_orbit (b : Bool) (r i : Fin 12) :
    score (mul r*start b) (i+r) = core b i := by
  rw [score,counts_orbit,counts_eq,recovered]

theorem score_exists {z : R105} (h3 : z.val % 3=1) (h5 : z.val % 5 ≠ 0) (h7 : z.val % 7 ≠ 0) :
    ∃ b r, ∀ i, score z i = core b (i-r) := by
  obtain ⟨b,r,h⟩ := orbits z h3 h5 h7
  refine ⟨b,r,fun i => ?_⟩
  rw [h,←score_orbit b r (i-r),sub_add_cancel]

end
end Linnik2.Mint

end

/- MintMean -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} {z : R105}

omit [Fintype I] [Nonempty I] in
lemma Clock.shift (hc : Clock σ ι) (r : Fin 12) : Clock σ (fun i => ι i-r) := by
  constructor
  intro i
  rw [hc.next]
  abel

def Legal (z : R105) := z.val % 3=1 ∧ z.val % 5 ≠ 0 ∧ z.val % 7 ≠ 0

lemma Legal.amount (hz : Legal z) : (∑ i, counts z i) = (2:ℝ)*4410 := by
  obtain ⟨b,r,h⟩ := score_exists hz.1 hz.2.1 hz.2.2
  have hh : (∑ i, score z i) = ∑ i, core b i :=
    Fintype.sum_equiv (Equiv.subRight r) _ _ fun i => h i
  simp only [score,core,sum_sub_distrib,←mul_sum,←sum_div,←Int.cast_sum,stem_zero,
     Int.cast_zero,zero_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  push_cast at hh
  linarith only [hh]

lemma Legal.cost (hz : Legal z) (hc : Clock σ ι) (f : I → ℝ) :
    (𝔼 i, score z (ι i)*f i)^2 ≤
      min (0.19084^2*Tamarack.rough σ f) (0.27542^2*(𝔼 i, f i^2)) := by
  obtain ⟨b,r,h⟩ := score_exists hz.1 hz.2.1 hz.2.2
  simp_rw [h]
  exact le_min ((hc.shift r).gradient b f) ((hc.shift r).plain b f)

lemma Legal.zero (hz : Legal z) (hc : Clock σ ι) :
    (𝔼 i, score z (ι i)) = 0 := by
  have h := (hz.cost hc (fun _ => 1)).trans (min_le_left _ _)
  simp only [Tamarack.rough,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,expect_const,univ_nonempty,mul_zero,mul_one] at h
  nlinarith only [h]

end
end Linnik2.Mint

end

/- MintDebit -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} {z : R105}
variable {R : I → ℝ} {a B U T : ℝ}

lemma debit (hz : Legal z) (hc : Clock σ ι)
    (hr : (𝔼 i, R i ^ 2) ≤ a^2) (ha : 0 ≤ a) (f : I → ℝ)
    (hf : (𝔼 i, f i ^ 2) ≤ B^2) (hg : Tamarack.rough σ f ≤ U^2)
    (hb : 0 ≤ B) (hu : 0 ≤ U) :
    |𝔼 i, (score z (ι i)+R i)*f i| ≤ min (0.19084*U) (0.27542*B)+a*B := by
  have hs := hz.cost hc f
  have hq := (expect_mul_sq_le_sq_mul_sq univ R f).trans
    (mul_le_mul hr hf (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have hh : |𝔼 i, R i*f i| ≤ a*B :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs,mul_pow]; exact hq)
  simp only [add_mul,expect_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add (le_min ?_ ?_) hh)
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    exact (hs.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    exact (hs.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _))

def form (p m V : ℝ) (x : ℝ) := x^2-p*x-(V-p*m)

omit [Fintype I] [Nonempty I] in
lemma drift (hx : x ∈ Set.Icc (0:ℝ) 1) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ≤ T) (hq : 2-p ≤ T) :
    (form p m V x - form p m V y)^2 ≤ T^2*(x-y)^2 := by
  have h : |x+y-p| ≤ T := abs_le.mpr
    ⟨by linarith only [hp,hx.1,hy.1],by linarith only [hq,hx.2,hy.2]⟩
  rw [show form p m V x - form p m V y = (x+y-p)*(x-y) by unfold form; ring,
    mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)

end
end Linnik2.Mint

end

/- MintTilt -/
section
namespace Linnik2.Mint
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} {z : R105}
variable {R : I → ℝ} {a B U T : ℝ}

def tile (F v : I → ℝ) (m : ℝ) := 𝔼 i, F i*(v i-m)

theorem tilt (hz : Legal z) (hc : Clock σ ι)
    (hr : (𝔼 i, R i ^ 2) ≤ a^2) (ha : 0 ≤ a)
    (hx : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hm : (𝔼 i, v i) = m) (hV : (𝔼 i, v i ^ 2) = V)
    (hg : Tamarack.rough σ v ≤ U^2) (hu : 0 ≤ U)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α-β = 1+2*t-2*p)
    (hb : 0 ≤ B) (hs : span p t α β m V ≤ B^2) (hp : p ≤ T) (hq : 2-p ≤ T) :
    let F := fun i => score z (ι i)+R i
    |tile F (fun i => v i^2) V - p*tile F v m| ≤
      min (0.19084*(T*U)) (0.27542*B)+a*B := by
  let f := fun i => form p m V (v i)
  have ht : 0 ≤ T := by linarith only [hp,hq]
  have hd : Tamarack.rough σ f ≤ (T*U)^2 := by
    have he' := expect_le_expect (s:=univ) fun i _ =>
      drift (m:=m) (V:=V) (hx i) (hx (σ i)) hp hq
    rw [←mul_expect] at he'
    rw [mul_pow]
    exact he'.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  have h := debit hz hc hr ha f ((variance hx hm hV hα hβ he).trans hs) hd hb
    (mul_nonneg ht hu)
  have hj (i : I) :
      (score z (ι i)+R i)*f i = (score z (ι i)+R i)*(v i^2-V) -
        p*((score z (ι i)+R i)*(v i-m)) := by unfold f form; ring
  simp only [hj,expect_sub_distrib,←mul_expect] at h
  exact h

end
end Linnik2.Mint

end

/- JuniperTone -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

def level (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)^2
def shift (p : ℕ) (u : ZMod p) : ℂ := if u = 0 then level p else 0
def tone (p : ℕ) [NeZero p] (a : I → ZMod p) (t : (ZMod p)ˣ) (i : I) : ℂ :=
  ZMod.stdAddChar (a i*t.val)-entry p (a i)+shift p (a i)

lemma cov (A B : J → ℂ) [Nonempty J] (x y : ℂ) :
    (𝔼 t, (A t-(𝔼 t, A t)+x)*conj (B t-(𝔼 t, B t)+y)) =
      (𝔼 t, A t*conj (B t))-(𝔼 t, A t)*conj (𝔼 t, B t)+x*conj y := by
  have he : (𝔼 t, conj (B t)) = conj (𝔼 t, B t) := by
    simp only [expect_eq_sum_div_card,map_div₀,map_natCast,map_sum]
  have h (t : J) : (A t-(𝔼 t, A t)+x)*conj (B t-(𝔼 t, B t)+y) =
      A t*conj (B t)+(x-(𝔼 t, A t))*conj (B t)+A t*conj (y-(𝔼 t, B t))+
        (x-(𝔼 t, A t))*conj (y-(𝔼 t, B t)) := by
    simp only [map_add,map_sub]
    ring
  simp only [h,expect_add_distrib,←mul_expect,←expect_mul,he,expect_const,univ_nonempty]
  rw [map_sub]
  ring

omit [Fintype I] in
lemma changed (hp : p.Prime) (a : I → ZMod p) :
    density (tone p a) = unitBand p a - tip p a + rank (fun i => shift p (a i)) := by
  rw [unitBand_density hp]
  funext i j
  simp only [Pi.add_apply,Pi.sub_apply,density,tip,rank,tone,←point hp]
  exact cov (fun t : (ZMod p)ˣ => ZMod.stdAddChar (a i*t.val))
    (fun t : (ZMod p)ˣ => ZMod.stdAddChar (a j*t.val)) _ _

end
end Linnik2.Juniper

end

/- JuniperGram -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

def band (p : ℕ) (a : I → ZMod p) : Kernel I :=
  unitBand p a - tip p a + rank (fun i => shift p (a i))

omit [Fintype I] [NeZero p] in
lemma band_gram (hp : p.Prime) (a : I → ZMod p) : Gram (band p a) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [band,←changed hp]
  exact Gram.density _

def fee (p : ℕ) (v : ZMod p) : ℝ :=
  if v = 0 then (level p)^2 else (p:ℝ)/(p-1)
def diagonal (p : ℕ) (a : I → ZMod p) : Kernel I :=
  fun i j => if a i = a j then (fee p (a i):ℂ) else 0

omit [Fintype I] [NeZero p] in
lemma rebate (hp : p.Prime) (a : I → ZMod p) :
    diagonal p a = gap p a + band p a := by
  have he : diagonal p a = branch p a + rank (fun i => shift p (a i)) := by
    funext i j
    by_cases h : a i = a j
    · by_cases u : a j = 0 <;>
        simp [diagonal,rank,branch,shift,fee,h,u,sq]
    by_cases u : a i = 0
    · have hu : a j ≠ 0 := fun hv => h (u.trans hv.symm)
      simp [diagonal,rank,branch,shift,h,hu]
    simp [diagonal,rank,branch,shift,h,u]
  rw [he,band,←add_sub_cancel_right (branch p a) (tip p a),balance hp]
  abel

variable (S : Finset ℕ)
lemma allowance (hh : ∀ p ∈ S, Nat.Prime p) (a : ∀ p, I → ZMod p) (c : I → ℂ) :
    bill c (∏ p ∈ S, band p (a p)) ≤ bill c (∏ p ∈ S, diagonal p (a p)) := by
  rw [prod_congr (f:=fun p => diagonal p (a p))
     (g:=fun p => gap p (a p) + band p (a p)) rfl fun p h => rebate (hh p h) (a p),
     bill_prod]
  exact slash c (fun p _ => gap_gram (a p)) (fun p h => band_gram (hh p h) (a p))
    (fun _ _ => rfl)

end
end Linnik2.Juniper

end

/- JuniperBand -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

variable (w : Plot)
abbrev Keys (w : Plot) := ∀ p : w.primes, ZMod p.val

def waves (w : Plot) (a : ∀ p, I → ZMod p) (t : w.Space) (i : I) :=
  ∏ p : w.primes, tone p.val (a p.val) (t p) i

omit [Fintype I] in
theorem waves_density (a : ∀ p, I → ZMod p) :
    density (waves w a) = ∏ p ∈ w.primes, band p (a p) := by
  funext i j
  simp only [density,waves,map_prod,←prod_mul_distrib]
  rw [vec_mean (L:=fun p : w.primes => (ZMod p.val)ˣ) (fun p x =>
    tone p.val (a p.val) x i * conj (tone p.val (a p.val) x j))]
  rw [products,←prod_attach w.primes (fun p => band p (a p) i j)]
  refine prod_congr rfl fun p _ => ?_
  rw [band,←changed (w.prop _ p.property)]
  rfl

def price (w : Plot) (k : Keys w) :=
  ∏ p : w.primes, fee p.val (k p)

omit [Fintype I] in
lemma off (a : ∀ p, I → ZMod p) (i j : I)
    (h : base a w.primes i ≠ base a w.primes j) :
    (∏ p ∈ w.primes, diagonal p (a p)) i j = 0 := by
  simp only [ne_eq,base_eq] at h
  push Not at h
  obtain ⟨p,hp,ht⟩ := h
  rw [products]
  exact prod_eq_zero hp (show diagonal p (a p) i j = 0 by simp [diagonal,ht])

omit [Fintype I] in
lemma at_diag (a : ∀ p, I → ZMod p) (i : I) :
    (∏ p ∈ w.primes, diagonal p (a p)) i i = (price w (base a w.primes i):ℂ) := by
  simp only [products,diagonal,ite_true,price,Complex.ofReal_prod]
  rw [←prod_attach w.primes (fun p => (fee p (a p i):ℂ))]
  rfl

end
end Linnik2.Juniper

end

/- JuniperPrice -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

variable (w : Plot) (a : ∀ p, I → ZMod p) (c : I → ℂ)

lemma total (h : Function.Injective (base a w.primes)) :
    bill c (∏ p ∈ w.primes, diagonal p (a p)) =
      ∑ i, price w (base a w.primes i) * ‖c i‖^2 := by
  rw [bill,Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [at_diag,Complex.mul_conj,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.normSq_eq_norm_sq,mul_comm]
  intro j _ hj
  rw [off w a i j (fun he => hj (h he).symm),mul_zero]

theorem restricted (h : Function.Injective (base a w.primes)) :
    (𝔼 t, ‖∑ i, c i*waves w a t i‖^2) ≤
      ∑ i, price w (base a w.primes i) * ‖c i‖^2 := by
  rw [←bill_density,waves_density,←total w a c h]
  exact allowance w.primes w.prop a c

def coords (w : Plot) (p : ℕ) (i : Keys w) : ZMod p :=
  if h : p ∈ w.primes then i ⟨p,h⟩ else 0

lemma key_eq (i : Keys w) : base (coords w) w.primes i = i := by
  funext p
  simp [base,coords,p.property]

theorem full (C : Keys w → ℂ) :
    (𝔼 t, ‖∑ i, C i*waves w (coords w) t i‖^2) ≤
      ∑ i, price w i * ‖C i‖^2 := by
  have h : Function.Injective (base (coords w) w.primes) := fun i j => by
    rw [key_eq,key_eq]
    exact id
  simpa only [key_eq] using restricted w (coords w) C h

end
end Linnik2.Juniper

end

/- JuniperLocal -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

def simple (p : ℕ) (z : ZMod p) : ℝ := if z = 0 then 0 else (p:ℝ)/(p-1)
def bias (p : ℕ) (z : ZMod p) : ℝ :=
  if z = 0 then (p:ℝ)/(p-1) else level p

lemma mean (u : ZMod p) (c : ℂ) :
    (∑ a : ZMod p, (if a = 0 then (1:ℂ) else c) * ZMod.stdAddChar (a*u)) =
      (1-c)+c*(if u = 0 then (p:ℂ) else 0) := by
  have h (a : ZMod p) : (if a = 0 then (1:ℂ) else c)*ZMod.stdAddChar (a*u) =
      (if a = 0 then (1:ℂ)-c else 0)+c*ZMod.stdAddChar (a*u) := by
    by_cases ha : a = 0
    · simp [ha,AddChar.map_zero_eq_one]
    simp [ha]
  simp only [h,sum_add_distrib,←mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  simp

lemma ordinary (hp : p.Prime) (u : ZMod p) :
    (∑ a, entry p a*ZMod.stdAddChar (a*u)) = (simple p u:ℂ) := by
  have he : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  unfold entry
  rw [mean]
  by_cases h : u=0 <;> simp only [simple,h,ite_true,ite_false,Complex.ofReal_zero,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one] <;>
    field_simp <;> ring

lemma special (hp : p.Prime) (u : ZMod p) :
    (∑ a, entry p a*ZMod.stdAddChar (a*u)*entry p a) = (bias p u:ℂ) := by
  have he : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have h (a : ZMod p) :
      entry p a*ZMod.stdAddChar (a*u)*entry p a =
        (if a=0 then (1:ℂ) else 1/((p:ℂ)-1)^2)*ZMod.stdAddChar (a*u) := by
    unfold entry
    split_ifs <;> field_simp
  simp_rw [h]
  rw [mean]
  by_cases ht : u=0 <;> simp only [bias,ht,ite_true,ite_false,level,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_pow] <;>
    field_simp <;> ring

end
end Linnik2.Juniper

end

/- JuniperDrop -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

def crop (p : ℕ) (t : (ZMod p)ˣ) (u : ZMod p) :=
  if u = 0 then level p else simple p (u+t.val)

omit [NeZero p] in
lemma level_range (hp : p.Prime) : level p ∈ Set.Icc (0:ℝ) 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hs |>.trans (by norm_num))
  · exact sub_le_self _ (by positivity)

omit [NeZero p] in
lemma crop_nn (hp : p.Prime) (t : (ZMod p)ˣ) (u : ZMod p) : 0 ≤ crop p t u := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold crop simple
  split_ifs
  · exact (level_range hp).1
  · exact le_rfl
  exact div_nonneg (Nat.cast_nonneg _) (by linarith only [h])

omit [NeZero p] in
lemma crop_le (hp : p.Prime) (t : (ZMod p)ˣ) (u : ZMod p) :
    crop p t u ≤ simple p (u+t.val) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hu : u = 0
  · have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    simp only [crop,hu,ite_true,simple,zero_add,ite_eq_right (Units.ne_zero t)]
    refine (level_range hp).2.trans ?_
    apply (le_div_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
    linarith
  simp only [crop,ite_eq_right hu,le_refl]

omit [NeZero p] in
lemma crop_as (hp : p.Prime) (t : (ZMod p)ˣ) (u : ZMod p) :
    (crop p t u:ℂ) = (simple p (u+t.val):ℂ) - bias p u + level p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hu : u = 0
  · simp [crop,hu,simple,bias,t.ne_zero]
  simp [crop,hu,bias]

end
end Linnik2.Juniper

end

/- JuniperExpand -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

def component (p : ℕ) [NeZero p] (u a : ZMod p) :=
  entry p a*ZMod.stdAddChar (a*u)

lemma roof (u : ZMod p) :
    (∑ a, component p u a*shift p a) = (level p:ℂ) := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [component,entry,shift,AddChar.map_zero_eq_one]
  intro a _ h
  simp [shift,h]

lemma expansion (hp : p.Prime) (u : ZMod p) (t : (ZMod p)ˣ) :
    (∑ a, component p u a * tone p id t a) = (crop p t u:ℂ) := by
  have hh (a : ZMod p) : component p u a*ZMod.stdAddChar (a*t.val) =
      entry p a*ZMod.stdAddChar (a*(u+t.val)) := by
    rw [component,mul_assoc,←AddChar.map_add_eq_mul,←mul_add]
  have ht : (∑ a, component p u a * entry p a) = (bias p u:ℂ) := special hp u
  simp only [tone,id_eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hh,roof,ht]
  simp_rw [←mul_add]
  rw [ordinary hp,crop_as hp]

end
end Linnik2.Juniper

end

/- JuniperBundle -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

variable (w : Plot)

def clipped (w : Plot) (t : w.Space) (u : Keys w) :=
  ∏ p : w.primes, crop p (t p) (u p)

def natural (w : Plot) (t : w.Space) (u : Keys w) :=
  ∏ p : w.primes, simple p (u p + (t p).val)

def coeff (w : Plot) (u i : Keys w) :=
  ∏ p : w.primes, component p (u p) (i p)

lemma bounds (t : w.Space) (u : Keys w) :
    0 ≤ clipped w t u ∧ clipped w t u ≤ natural w t u :=
  ⟨prod_nonneg (fun p _ => crop_nn (w.prop _ p.property) _ _),
    Finset.prod_le_prod₀ (fun p _ => crop_nn (w.prop _ p.property) _ _)
      (fun p _ => crop_le (w.prop _ p.property) _ _)⟩

lemma spectrum (t : w.Space) (u : Keys w) :
    (∑ i, coeff w u i * waves w (coords w) t i) = (clipped w t u:ℂ) := by
  have he (i : Keys w) : coeff w u i * waves w (coords w) t i =
      ∏ p : w.primes, component p (u p) (i p)*tone p.val id (t p) (i p) := by
    rw [coeff,waves,←prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [tone,id_eq,coords,dite_eq_left p.property]
  simp only [he,clipped,Complex.ofReal_prod]
  rw [←Fintype.prod_sum (fun (p : w.primes) (a : ZMod p.val) =>
    component p (u p) a*tone p.val id (t p) a)]
  exact prod_congr rfl fun p _ => expansion (w.prop _ p.property) _ _

end
end Linnik2.Juniper

end

/- JuniperPanels -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

variable (w : Plot) (k : J → ℂ) (d : J → Keys w)

def center (w : Plot) := ∏ p : w.primes, level p.val
def gross (w : Plot) (u : Keys w) := ∏ p : w.primes, bias p.val (u p)

lemma tone_mean (hp : p.Prime) (a : ZMod p) :
    (𝔼 t, tone p id t a) = shift p a := by
  simp only [tone,id_eq,expect_add_distrib,expect_sub_distrib,expect_const,
    univ_nonempty,point hp,sub_self,zero_add]

lemma crop_mean (hp : p.Prime) (u : ZMod p) :
    (𝔼 t, (crop p t u:ℂ)) = (level p:ℂ) := by
  simp only [←expansion hp,expect_sum_comm,←mul_expect,tone_mean hp,roof]

lemma simple_mean (hp : p.Prime) (u : ZMod p) :
    (𝔼 t : (ZMod p)ˣ, (simple p (u+t.val):ℂ)) = (bias p u:ℂ) := by
  have h := crop_mean hp u
  simp only [crop_as hp,expect_add_distrib,expect_sub_distrib,expect_const,
    univ_nonempty] at h
  exact sub_eq_zero.mp (add_right_cancel (h.trans (zero_add _).symm))

theorem clipped_mean (u : Keys w) :
    (𝔼 t, clipped w t u) = center w := by
  apply Complex.ofReal_injective
  simp only [Arcade.real_mean,clipped,center,Complex.ofReal_prod]
  rw [vec_mean (L:=fun p : w.primes => (ZMod p.val)ˣ) (fun p x =>
    (crop p.val x (u p):ℂ))]
  exact prod_congr rfl fun p _ => crop_mean (w.prop _ p.property) _

theorem natural_mean (u : Keys w) :
    (𝔼 t, natural w t u) = gross w u := by
  apply Complex.ofReal_injective
  simp only [Arcade.real_mean,natural,gross,Complex.ofReal_prod]
  rw [vec_mean (L:=fun p : w.primes => (ZMod p.val)ˣ) (fun p x =>
    (simple p.val (u p + x.val):ℂ))]
  exact prod_congr rfl fun p _ => simple_mean (w.prop _ p.property) _

theorem panels :
    (𝔼 t, ‖∑ j, k j*(clipped w t (d j):ℂ)‖^2) ≤
      ∑ i, price w i * ‖∑ j, k j*coeff w (d j) i‖^2 := by
  refine le_trans (le_of_eq ?_) (full w (fun i => ∑ j, k j*coeff w (d j) i))
  refine expect_congr rfl fun t _ => ?_
  simp only [←spectrum,mul_sum,←mul_assoc,sum_mul]
  rw [sum_comm]

end
end Linnik2.Juniper

end

/- JuniperResidual -/
section
namespace Linnik2.Juniper
open Finset Real Aster
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p]

variable (w : Plot) (k : J → ℂ) (d : J → Keys w)

lemma null_coeff (u : Keys w) : coeff w u 0 = 1 := by
  simp [coeff,component,entry,AddChar.map_zero_eq_one]

lemma null_tone (t : w.Space) :
    waves w (coords w) t 0 = (center w:ℂ) := by
  simp only [waves,center,Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  simp [tone,coords,p.property,entry,shift,AddChar.map_zero_eq_one]

def taxable (i : Keys w) : ℂ := if i = 0 then 0 else ∑ j, k j*coeff w (d j) i

theorem residual :
    (𝔼 t, ‖∑ j, k j*((clipped w t (d j):ℂ)-center w)‖^2) ≤
      ∑ i ∈ univ.erase (0:Keys w), price w i * ‖∑ j, k j*coeff w (d j) i‖^2 := by
  refine le_trans (le_of_eq ?_) ((full w (taxable w k d)).trans (le_of_eq ?_))
  · refine expect_congr rfl fun t _ => ?_
    have h (i : Keys w) :
        taxable w k d i*waves w (coords w) t i =
        (∑ j, k j*coeff w (d j) i)*waves w (coords w) t i -
          (if i=0 then (∑ j, k j)*center w else 0) := by
      by_cases hi : i = 0
      · simp [taxable,hi,null_coeff,null_tone]
      simp [taxable,hi]
    simp only [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,mul_sub,←sum_mul]
    have hs :
        (∑ i, (∑ j, k j*coeff w (d j) i)*waves w (coords w) t i) =
          ∑ j, k j*(clipped w t (d j):ℂ) := by
      simp only [sum_mul,←spectrum,mul_sum,←mul_assoc]
      rw [sum_comm]
    rw [hs]
  · rw [←add_sum_erase _ _ (mem_univ (0:Keys w))]
    simp only [taxable,ite_true,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]

end
end Linnik2.Juniper

end

/- ChestnutMass -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

def mass (q : ℕ) := tailWeight q / tailOrder q

lemma nn (q : ℕ) : 0 ≤ mass q :=
  div_nonneg (tailWeight_nonneg q) (Nat.cast_nonneg _)

lemma dominates (ho : Odd q) (hj : 1 ≤ j) : tailMoment q j ≤ mass q :=
  (tailMoment_mono _ hj).trans (tailMoment_first ho)

lemma reduce (hp : p ∣ q) (ho : Odd q) (hs : Squarefree q) :
    mass q ≤ tailWeight p * mass (q/p) := by
  have he := Nat.mul_div_cancel' hp
  have hc : p.Coprime (q/p) := Nat.coprime_of_squarefree_mul (he.symm ▸ hs)
  have hd : (q/p) ∣ q := Nat.div_dvd_of_dvd hp
  have ht := Nat.le_of_dvd (tailOrder_pos ho) (tailOrder_dvd hd)
  rw [mass,mass,←mul_div_assoc,←tailWeight_mul hc,he]
  exact div_le_div_of_nonneg_left (tailWeight_nonneg _) (by
    exact_mod_cast tailOrder_pos (ho.of_dvd_nat hd)) (by exact_mod_cast ht)

lemma small (h : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, tailOrder q ≤ 150000) :
    ∑ q ∈ S, mass q ≤ 2.65 := by
  refine le_trans (sum_le_sum fun q hq => ?_) (tail_aux S h ht)
  refine le_mul_of_one_le_right (nn _) ?_
  have h1 : 1 ∈ (tailOrder q).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _,(tailOrder_pos (h q hq).1).ne'⟩
  refine le_trans ?_ (single_le_sum (f:=fun r : ℕ => (r.totient:ℝ)/r)
    (fun r _ => by positivity) h1)
  norm_num

theorem total (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, mass q ≤ 2.651 := by
  rw [←sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 150000)]
  refine le_trans (add_le_add (small (S:=S.filter fun q => tailOrder q ≤ 150000)
    (fun q hq => h _ (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
    (tail_unweighted _ (fun q hq => h _ (mem_filter.mp hq).1)
      (fun _ hq => lt_of_not_ge (mem_filter.mp hq).2))) ?_
  norm_num

end
end Linnik2.Chestnut

end

/- ChestnutBoost -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

def boost (F : ℕ → ℝ) (T : Finset ℕ) (q : ℕ) : ℝ :=
  ∏ r ∈ T, if r ∣ q then 1+F r else 1

variable {F : ℕ → ℝ}

lemma boost_one (hf : ∀ r ∈ T, 0 ≤ F r) (q : ℕ) : 1 ≤ boost F T q := by
  refine one_le_prod₀ ?_
  intro r hr
  split
  · exact le_add_of_nonneg_right (hf r hr)
  exact le_rfl

lemma boost_nn (hf : ∀ r ∈ T, 0 ≤ F r) (q : ℕ) : 0 ≤ boost F T q :=
  zero_le_one.trans (boost_one hf q)

lemma boost_reduce (h : ∀ r ∈ T, Nat.Prime r) (hp : p.Prime)
    (hn : p ∉ T) (hd : p ∣ q) :
    boost F T q = boost F T (q/p) := by
  refine prod_congr rfl fun r hr => ?_
  have hc : ¬ r ∣ p := fun e =>
    hn ((Nat.prime_dvd_prime_iff_eq (h r hr) hp).mp e ▸ hr)
  have he : r ∣ q ↔ r ∣ q/p :=
    calc
      r ∣ q ↔ r ∣ p*(q/p) := by rw [Nat.mul_div_cancel' hd]
      _ ↔ r ∣ q/p := by rw [(h r hr).dvd_mul, or_iff_right hc]
  simp only [he]

lemma split (S : Finset ℕ) (F : ℕ → ℝ) (hn : p ∉ T) :
    ∑ q ∈ S, mass q * boost F (insert p T) q =
      ∑ q ∈ S, mass q * boost F T q +
      F p * ∑ q ∈ S.filter (fun q => p ∣ q), mass q * boost F T q := by
  rw [sum_filter,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [boost,prod_insert hn]
  split_ifs <;> ring

end
end Linnik2.Chestnut

end

/- ChestnutLift -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

variable {F : ℕ → ℝ}

lemma pull (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hT : ∀ r ∈ T, Nat.Prime r)
    (hf : ∀ r ∈ T, 0 ≤ F r) (hp : p.Prime) (hn : p ∉ T) (hd : ∀ q ∈ S, p ∣ q) :
    ∑ q ∈ S, mass q * boost F T q ≤
      tailWeight p * ∑ r ∈ S.image (fun q => q/p), mass r * boost F T r := by
  have hi : Set.InjOn (fun q => q/p) S := by
    intro a ha b hb he
    exact (Nat.mul_div_cancel' (hd a ha)).symm.trans
      ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (hd b hb)))
  rw [sum_image hi,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [boost_reduce hT hp hn (hd q hq),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (reduce (hd q hq) (h q hq).1 (h q hq).2)
    (boost_nn hf _)

theorem raised (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hT : ∀ r ∈ T, Nat.Prime r)
    (hf : ∀ r ∈ T, 0 ≤ F r) :
    ∑ q ∈ S, mass q * boost F T q ≤
      2.651 * ∏ r ∈ T, (1 + F r * tailWeight r) := by
  induction T using Finset.induction_on generalizing S with
  | empty => simpa only [boost,prod_empty,mul_one] using total h
  | @insert p T hn ih =>
    have hp := hT p (mem_insert_self ..)
    have hT (r : ℕ) (hr : r ∈ T) := hT r (mem_insert_of_mem hr)
    have hF (r : ℕ) (hr : r ∈ T) := hf r (mem_insert_of_mem hr)
    have hf := hf p (mem_insert_self ..)
    let R := S.filter (fun q => p ∣ q)
    have hr (q : ℕ) (hq : q ∈ R) := h q (mem_filter.mp hq).1
    have hd (q : ℕ) (hq : q ∈ R) := (mem_filter.mp hq).2
    have hu (r : ℕ) (hr' : r ∈ R.image (fun q => q/p)) : Odd r ∧ Squarefree r := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr'
      have e := Nat.div_dvd_of_dvd (hd q hq)
      exact ⟨(hr _ hq).1.of_dvd_nat e, (hr _ hq).2.squarefree_of_dvd e⟩
    have hg := (pull hr hT hF hp hn hd).trans
      (mul_le_mul_of_nonneg_left (ih hu hT hF) (tailWeight_nonneg _))
    rw [Chestnut.split S F hn,prod_insert hn]
    refine le_trans (add_le_add (ih h hT hF) (mul_le_mul_of_nonneg_left hg hf)) ?_
    exact le_of_eq (by ring)

end
end Linnik2.Chestnut

end

/- ChestnutFee -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

def u (p : ℕ) := 1/((p:ℝ)-1)
def ramp (n : ℕ) := 1/((n:ℝ)-2)

lemma positive (hp : p.Prime) : 0 ≤ u p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_nonneg zero_le_one (by linarith)

lemma local_fee (hp : p.Prime) (h : 3 ≤ p) :
    u p * tailWeight p ≤ ramp p - ramp (p+1) := by
  have h1 : 0 < (p:ℝ)-2 := by
    have : (3:ℝ) ≤ p := by exact_mod_cast h
    linarith
  have h2 : 0 < (p:ℝ)-1 := by linarith
  rw [u,tailWeight,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,ramp,
    ramp,Nat.cast_add,Nat.cast_one,show (p:ℝ)+1-2=p-1 by ring]
  field_simp
  nlinarith

theorem fee {R : ℕ} (hR : 3 ≤ R) (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, R ≤ p) :
    ∑ p ∈ T, u p * tailWeight p ≤ ramp R := by
  let n := R + T.sup id + 1
  have hr : R ≤ n := by unfold n; omega
  have hs : T ⊆ Ico R n := by
    intro p hp
    have hu : p ≤ T.sup id := le_sup (f:=id) hp
    exact mem_Ico.mpr ⟨hl p hp,by unfold n; omega⟩
  refine (sum_le_sum (fun p hp => local_fee (hT p hp) (hR.trans (hl p hp)))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro p h _
    have ht : (3:ℝ) ≤ p := by exact_mod_cast hR.trans (mem_Ico.mp h).1
    rw [ramp,ramp,Nat.cast_add,Nat.cast_one]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  simp_rw [←neg_sub (ramp (_+1))]
  rw [sum_neg_distrib,sum_Ico_sub ramp hr,neg_sub]
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hR.trans hr
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

end
end Linnik2.Chestnut

end

/- ChestnutBudget -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

def charge (m p : ℕ) := 13*(m:ℝ)*u p

lemma charge_nn (m : ℕ) (hp : p.Prime) : 0 ≤ charge m p :=
  mul_nonneg (by positivity) (positive hp)

lemma exponent (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) :
    ∑ p ∈ T, charge m p * tailWeight p ≤ 2 := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := fee (R:=8*m+1) (by omega) hT hl
  simp only [charge,mul_assoc,←mul_sum]
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 13*m)).trans ?_
  rw [ramp,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,←mul_div_assoc]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

lemma product (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) :
    ∏ p ∈ T, (1 + charge m p * tailWeight p) ≤ 9 := by
  refine le_trans ?_ ((Real.exp_le_exp.mpr (exponent hm hT hl)).trans ?_)
  · rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
      (mul_nonneg (charge_nn m (hT _ hp)) (tailWeight_nonneg p))) fun p hp => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  · have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 1]

theorem budget (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hm : 1 ≤ m)
    (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) :
    ∑ q ∈ S, mass q * boost (charge m) T q ≤ 24 := by
  refine (raised h hT (fun p hp => charge_nn m (hT p hp))).trans ?_
  linarith only [product hm hT hl]

end
end Linnik2.Chestnut

end

/- ChestnutScalar -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

lemma step {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1/8) : (1+x)^8 ≤ 1+13*x := by
  have h1 : (1+x)^2 ≤ 1+17/8*x := by nlinarith only [h,hx]
  have h2 : (1+x)^4 ≤ 1+39/8*x := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (by nlinarith only [h,hx])
  rw [show 8=4*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by nlinarith only [h,hx])

lemma eighth (x : ℝ) : 290000*(x-3) ≤ (1+x)^8 := by
  by_cases hx : x ≤ 3
  · exact le_trans (by linarith : 290000*(x-3) ≤ 0) (by positivity)
  have h1 := sq_nonneg ((1+x)-9/2)
  have h2 := sq_nonneg ((1+x)^2-(9/2)^2)
  have h4 := sq_nonneg ((1+x)^4-(9/2)^4)
  linarith only [hx,h1,h2,h4]

end
end Linnik2.Chestnut

end

/- ChestnutPay -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

def dilate (m p : ℕ) := (m:ℝ)*u p

lemma enlarge (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p) (q : ℕ) :
    1 + (m:ℝ)*(boost u T q - 1) ≤ boost (dilate m) T q := by
  induction T using Finset.induction_on with
  | empty => simp [boost]
  | @insert p T hn ih =>
    have hp := hT p (mem_insert_self ..)
    have hf (p : ℕ) (h : p ∈ T) := hT p (mem_insert_of_mem h)
    have hi := ih hf
    have hg := boost_one (T:=T) (fun r hr => positive (hf r hr)) q
    have he (F : ℕ → ℝ) : boost F (insert p T) q =
        (if p ∣ q then 1+F p else 1) * boost F T q := prod_insert hn
    rw [he,he]
    by_cases hd : p ∣ q
    · simp only [hd,ite_true,dilate]
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hx := mul_nonneg (by positivity : (0:ℝ) ≤ m) (positive hp)
      have hh := mul_nonneg hx (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg))
      have hh' := mul_le_mul_of_nonneg_left hi (add_nonneg zero_le_one hx)
      linarith only [hh,hh']
    simpa only [ite_eq_right hd,one_mul] using hi

lemma charge_dilated (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) (q : ℕ) :
    boost (dilate m) T q ^ 8 ≤ boost (charge m) T q := by
  rw [boost,boost,←prod_pow]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  by_cases hd : p ∣ q
  · simp only [hd,ite_true,charge,dilate,mul_assoc]
    refine step (mul_nonneg (Nat.cast_nonneg _) (positive (hT p hp))) ?_
    have hl' : (8:ℝ)*m+1 ≤ p := by exact_mod_cast hl p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
    rw [u,←mul_div_assoc]
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  simp [hd]

theorem penalty (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p)
    (hl : ∀ p ∈ T, 8*m < p) (q : ℕ) :
    290000 * ((m:ℝ)*(boost u T q - 1)-3) ≤ boost (charge m) T q := by
  refine (eighth _).trans (le_trans (pow_le_pow_left₀ ?_ (enlarge hm hT q) 8)
    (charge_dilated hT hl q))
  exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (boost_one (fun r hr => positive (hT r hr)) q)))

end
end Linnik2.Chestnut

end

/- ChestnutMain -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

variable {F : ℕ → ℝ} {A : ℝ}

lemma pay (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p)
    (hl : ∀ p ∈ T, 8*m < p) (hf : 0 ≤ F q) (hb : F q ≤ A * mass q) :
    290000*((m:ℝ)*(F q * boost u T q) - (m+3)*F q) ≤
      A * (mass q * boost (charge m) T q) := by
  have he := mul_le_mul_of_nonneg_left (penalty hm hT hl q) hf
  have hg := mul_le_mul_of_nonneg_right hb
    (boost_nn (fun p hp => charge_nn m (hT p hp)) q)
  linarith only [he,hg]

theorem main (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hm : 1 ≤ m)
    (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) (ha : 0 ≤ A)
    (hf : ∀ q ∈ S, 0 ≤ F q) (hb : ∀ q ∈ S, F q ≤ A * mass q) :
    ∑ q ∈ S, F q * boost u T q ≤
      (1+3/(m:ℝ)) * ∑ q ∈ S, F q + 0.000083 * A / m := by
  have he := sum_le_sum (s:=S) fun q hq => pay hm hT hl (hf q hq) (hb q hq)
  rw [←mul_sum,←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum] at he
  have hg := he.trans (mul_le_mul_of_nonneg_left (budget h hm hT hl) ha)
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',←mul_assoc,mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [hg,ha]

theorem moment (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hm : 1 ≤ m)
    (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p) (hj : 1 ≤ j) :
    ∑ q ∈ S, tailMoment q j * boost u T q ≤
      (1+3/(m:ℝ)) * ∑ q ∈ S, tailMoment q j + 0.000083 / m := by
  refine (main (F:=fun q => tailMoment q j) h hm hT hl zero_le_one
    (fun q _ => tailMoment_nonneg _ _) ?_).trans (by rw [mul_one])
  exact fun q hq => by rw [one_mul]; exact dominates (h q hq).1 hj

end
end Linnik2.Chestnut

end

/- ChestnutDirect -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

lemma high (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    ∑ q ∈ S, g q ≤ 0.0002085 := by
  have hq := tail_high_of_bounds_sharp tail_J_sharp tail_quarter tail_half S h ht
  have hh (q : ℕ) (hq : q ∈ S) : 2*g q ≤ g q / tailLambda q := by
    refine (le_div_iff₀ (tailLambda_pos _)).mpr ?_
    rw [mul_comm 2, mul_assoc]
    refine mul_le_of_le_one_right (g_nonneg _) ?_
    rw [tailLambda,ite_eq_right (not_le.mpr (ht q hq))]
    have he : (150000:ℝ) < tailOrder q := by exact_mod_cast ht q hq
    have hc := Real.rpow_le_one (by positivity : (0:ℝ) ≤ 150000 / tailOrder q)
      ((div_le_one (by linarith : (0:ℝ) < tailOrder q)).mpr he.le) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [hc]
  have hg := (sum_le_sum hh).trans hq
  rw [←mul_sum] at hg
  linarith only [hg]

theorem direct (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, g q ≤ 0.0009145 := by
  have h₁ (R : Finset ℕ) (hr : R ⊆ S) (hb : ∀ q ∈ R, tailOrder q ≤ 150000) :
      ∑ q ∈ R, g q ≤ 0.000532 + 0.000174 := by
    rw [←sum_filter_add_sum_filter_not R tailKnown]
    exact add_le_add (tail_known _ (fun q hq => h _ (hr (mem_filter.mp hq).1))
      (fun q hq => ht _ (hr (mem_filter.mp hq).1))
      (fun q hq => hb _ (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
      (tail_unknown_of_aux tail_aux _ (fun q hq => h _ (hr (mem_filter.mp hq).1))
        (fun q hq => hb _ (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
  rw [←sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 150000)]
  exact (add_le_add (h₁ _ (filter_subset _ _) (fun _ hq => (mem_filter.mp hq).2))
    (high (fun q hq => h _ (mem_filter.mp hq).1)
      (fun _ hq => not_le.mp (mem_filter.mp hq).2))).trans (by norm_num)

end
end Linnik2.Chestnut

end

/- ChestnutRate -/
section
namespace Linnik2.Chestnut
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q j m : ℕ} {S T : Finset ℕ}

open Linden
variable {A B : ℝ}

lemma sum_g (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, (0.235 * tailMoment q 2 + 4.5 * tailMoment q 3) ≤ 0.0009145 := by
  refine (sum_le_sum fun q hq => ?_).trans (direct h ht)
  have he : 0.00035 * tailMoment q 1 + 0.235 * tailMoment q 2 + 4.5 * tailMoment q 3 =
      g q := by
    rw [g,tailMoment,tailMoment,tailMoment]
    ring
  linarith only [he,tailMoment_nonneg q 1]

lemma ratio_bound (hA : 0 ≤ A) (hB : 0 ≤ B) (ho : Odd q) :
    0 ≤ rate A B q ∧ rate A B q ≤ (A+4.735*B) * mass q := by
  have h1 := tailMoment_nonneg q 1
  have h2 := tailMoment_nonneg q 2
  have h3 := tailMoment_nonneg q 3
  unfold rate
  refine ⟨by positivity, ?_⟩
  have hh := mul_le_mul_of_nonneg_left (dominates ho (le_refl 1)) hA
  have he := mul_le_mul_of_nonneg_left (dominates ho (by decide : 1 ≤ 2)) hB
  have hf := mul_le_mul_of_nonneg_left (dominates ho (by decide : 1 ≤ 3)) hB
  linarith only [hh,he,hf]

lemma table (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ q ∈ S, rate A B q ≤ A * 0.00190024626749 + B * 0.0009145 := by
  simp only [rate,sum_add_distrib,←mul_sum]
  have hg := sum_g h ht
  simp only [sum_add_distrib,←mul_sum] at hg
  exact add_le_add (mul_le_mul_of_nonneg_left (Avenue.tail h ht) hA)
    (mul_le_mul_of_nonneg_left hg hB)

theorem payment (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q)
    (hm : 1 ≤ m) (hT : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 8*m < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ q ∈ S, Linden.scale q * rate A B q * boost u T q ≤
      4*((1+3/(m:ℝ))*(A*0.00190024626749+B*0.0009145)+0.000083*(A+4.735*B)/m) := by
  have hm' := main (F:=rate A B) h hm hT hl (A:=A+4.735*B) (by positivity)
    (fun q hq => (ratio_bound hA hB (h q hq).1).1) (fun q hq => (ratio_bound hA hB (h q hq).1).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm'.trans (add_le_add (mul_le_mul_of_nonneg_left (table h ht hA hB) (by positivity)) le_rfl)) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold Linden.scale; split <;> norm_num)
    (mul_nonneg (ratio_bound hA hB (h q hq).1).1 (boost_nn (fun p hp => positive (hT p hp)) _))

end
end Linnik2.Chestnut

end

/- SumacDigits -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Avenue

end
end Linnik2.Sumac

end

/- SumacSlice -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Avenue
lemma test_eq (F : ℕ → ℕ) :
    test F = ∑ q ∈ oddSquarefreeDenominators 16383, F q := by
  rw [test,head_eq,sum_filter]
  simp only [run_sum]
  exact partition (mark F) 128

lemma slices (F : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range n, slice F a =
      ∑ i ∈ range (16*n), ∑ j ∈ range 128, mark F (128*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add,slice]
    simp only [run_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    congr 1
    ring

lemma pair (F : ℕ → ℕ) : test F = ∑ a ∈ range 8, slice F a := by
  rw [slices,test]
  simp only [run_sum]

lemma join (f : ℕ → ℕ) (x0 : ℕ) (x1 : ℕ) (x2 : ℕ) (x3 : ℕ) (x4 : ℕ) (x5 : ℕ) (x6 : ℕ) (x7 : ℕ)
    (h0 : f 0 = x0) (h1 : f 1 = x1) (h2 : f 2 = x2) (h3 : f 3 = x3) (h4 : f 4 = x4) (h5 : f 5 = x5) (h6 : f 6 = x6) (h7 : f 7 = x7) :
    ∑ a ∈ range 8, f a = x0+x1+x2+x3+x4+x5+x6+x7 := by
    rw [show 8 = 7+1 by decide,sum_range_succ,h7,sum_range_succ,h6,
      sum_range_succ,h5,sum_range_succ,h4,sum_range_succ,h3,sum_range_succ,h2,
      sum_range_succ,h1,sum_range_one,h0]

lemma conclude :
    (∑ q ∈ oddSquarefreeDenominators 16383, rebate q) = 4186672119399 := by
  have he : (∑ a ∈ range 8, slice rebate a) = 4186672119399 := by
    exact join _ _ _ _ _ _ _ _ _ grant0 grant1 grant2 grant3 grant4 grant5 grant6 grant7
  exact (test_eq rebate).symm.trans ((pair rebate).trans he)

lemma measured :
    (∑ q ∈ oddSquarefreeDenominators 16383, charge q) = 174504378484834 :=
  (test_eq _).symm.trans tall

end
end Linnik2.Sumac

end

/- SumacEuler -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Chestnut (u)
def cost (q : ℕ) := 1/(q.totient:ℝ)^2

lemma nonnegative (q : ℕ) : 0 ≤ cost q := by unfold cost; positivity

lemma cost_mul (hd : d ∣ q) (hs : Squarefree q) :
    cost q = cost d * cost (q/d) := by
  have he := Nat.mul_div_cancel' hd
  have hc : d.Coprime (q/d) := Nat.coprime_of_squarefree_mul (he.symm ▸ hs)
  simp only [cost,div_mul_div_comm,one_mul,←mul_pow,←Nat.cast_mul,
    ←Nat.totient_mul hc,he]

lemma cost_prime (hp : p.Prime) : cost p = u p ^ 2 := by
  rw [cost,u,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,div_pow,one_pow]

lemma measure (h : ∀ q ∈ S, Squarefree q)
    (ht : ∀ q ∈ S, ∀ p, p.Prime → p ∣ q → p ∈ T)
    (hp : ∀ p ∈ T, Nat.Prime p) :
    ∑ q ∈ S, cost q ≤ ∏ p ∈ T, (1+u p^2) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have hs : S ⊆ {1} := by
      intro q hq
      refine mem_singleton.mpr (by_contra fun hn => ?_)
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      exact notMem_empty _ (ht q hq p hp hd)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => nonnegative i)).trans ?_
    simp [cost]
  | @insert p T hn ih =>
    have ha := hp p (mem_insert_self ..)
    have hb (r : ℕ) (hr : r ∈ T) := hp r (mem_insert_of_mem hr)
    let L := S.filter (fun q => p ∣ q)
    have hd (q : ℕ) (hq : q ∈ L) := (mem_filter.mp hq).2
    have hg (q : ℕ) (hq : q ∈ L) := h q (mem_filter.mp hq).1
    have hf (q : ℕ) (hq : q ∈ L) : q/p ∣ q := Nat.div_dvd_of_dvd (hd _ hq)
    have hq (q : ℕ) (hq : q ∈ L) : ¬ p ∣ q/p := by
      intro he
      have hc := Nat.coprime_of_squarefree_mul
        (show Squarefree (p*(q/p)) by rw [Nat.mul_div_cancel' (hd _ hq)];exact hg _ hq)
      exact ha.coprime_iff_not_dvd.mp hc he
    have hk : ∑ q ∈ L.image (fun q => q/p), cost q ≤ ∏ r ∈ T, (1+u r^2) := by
      refine ih ?_ ?_ hb
      · intro x hx
        obtain ⟨q,hw,rfl⟩ := mem_image.mp hx
        exact (hg _ hw).squarefree_of_dvd (hf _ hw)
      intro x hx r hr he
      obtain ⟨q,hw,rfl⟩ := mem_image.mp hx
      exact (mem_insert.mp (ht _ (mem_filter.mp hw).1 r hr (he.trans (hf _ hw)))).resolve_left
        (fun e => hq _ hw (e ▸ he))
    have hi : Set.InjOn (fun q => q/p) L := by
      intro a ha b hb he
      exact (Nat.mul_div_cancel' (hd a ha)).symm.trans
        ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (hd b hb)))
    rw [sum_image hi] at hk
    rw [←sum_filter_add_sum_filter_not S (fun q => p ∣ q),prod_insert hn,add_mul,
      one_mul,add_comm]
    refine add_le_add (ih (fun q hq => h q (mem_filter.mp hq).1) ?_ hb) ?_
    · intro q hy r hr he
      exact (mem_insert.mp (ht _ (mem_filter.mp hy).1 r hr he)).resolve_left
        (fun e => (mem_filter.mp hy).2 (e ▸ he))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hk (sq_nonneg (u p)))
    rw [mul_sum]
    exact sum_congr rfl fun q hy => by rw [cost_mul (hd q hy) (hg q hy),cost_prime ha]

end
end Linnik2.Sumac

end

/- SumacPairs -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

def size (d : ℕ) := ∑ k ∈ d.divisors, (k.totient:ℝ)^2

lemma size_ge (hd : d ≠ 0) : (d.totient:ℝ)^2 ≤ size d := by
  exact single_le_sum (f:=fun k : ℕ => (k.totient:ℝ)^2)
    (fun k _ => sq_nonneg _) (Nat.mem_divisors.mpr ⟨dvd_refl d,hd⟩)

lemma size_pos (hd : d ≠ 0) : 0 < size d :=
  lt_of_lt_of_le (pow_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (Nat.pos_of_ne_zero hd))) _) (size_ge hd)

lemma shrink (hs : Squarefree q) (hd : d ∣ q) :
    cost q * (d.totient:ℝ)^2 = cost (q/d) := by
  rw [cost_mul hd hs,cost,mul_right_comm]
  have hn := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs.ne_zero)
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  rw [div_mul_cancel₀ _ (by positivity),one_mul]

lemma divides {i j : ℕ} (hi : i ∣ q) (hj : j ∣ r)
    (hr : i ∣ r) (hs : Squarefree q)
    (he : q/i = r/j) : i ∣ j := by
  have hc := Nat.coprime_of_squarefree_mul (show Squarefree (i*(q/i)) by
    rw [Nat.mul_div_cancel' hi]; exact hs)
  apply hc.dvd_of_dvd_mul_left
  rw [he,Nat.div_mul_cancel hj]
  exact hr

lemma injects (hs : ∀ q ∈ S, Squarefree q) (hd : ∀ q ∈ S, d ∣ q) :
    Set.InjOn (fun x : ℕ × ℕ => x.1/x.2) (S ×ˢ d.divisors : Finset _) := by
  rintro ⟨q,i⟩ hi ⟨r,j⟩ hj he
  obtain ⟨hq,hi⟩ := mem_product.mp hi
  obtain ⟨hr,hj⟩ := mem_product.mp hj
  have hi := Nat.dvd_of_mem_divisors hi
  have hj := Nat.dvd_of_mem_divisors hj
  have hiq := hi.trans (hd _ hq)
  have hjr := hj.trans (hd _ hr)
  change q/i = r/j at he
  have hij : i = j := Nat.dvd_antisymm
    (divides hiq hjr (hi.trans (hd _ hr)) (hs _ hq) he)
    (divides hjr hiq (hj.trans (hd _ hq)) (hs _ hr) he.symm)
  subst j
  exact Prod.ext ((Nat.mul_div_cancel' hiq).symm.trans
    ((congrArg (i*·) he).trans (Nat.mul_div_cancel' hjr))) rfl

end
end Linnik2.Sumac

end

/- SumacShare -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

def net (d : ℕ) : ℝ := prim d 1 / size d

lemma net_nn (d : ℕ) : 0 ≤ net d :=
  div_nonneg (prim_nonneg _ _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma net_le (hd : d ≠ 0) : net d ≤ tailMoment d 1 := by
  have hh := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  exact div_le_div_of_nonneg_left (prim_nonneg _ _) (by positivity) (size_ge hd)

variable {A : ℝ}
def Envelope (A : ℝ) :=
  ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) → ∑ q ∈ S, cost q ≤ A

lemma multiple (ha : Envelope A)
    (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hd : ∀ q ∈ S, d ∣ q) :
    (∑ q ∈ S, cost q) * size d ≤ A := by
  let F (x : ℕ × ℕ) := x.1/x.2
  have hh (q : ℕ) (hq : q ∈ S) (k : ℕ) (hk : k ∈ d.divisors) : k ∣ q :=
    (Nat.dvd_of_mem_divisors hk).trans (hd q hq)
  have hg (r : ℕ) (hr : r ∈ (S ×ˢ d.divisors).image F) : Odd r ∧ Squarefree r := by
    obtain ⟨⟨q,k⟩,hm,rfl⟩ := mem_image.mp hr
    obtain ⟨hq,hk⟩ := mem_product.mp hm
    have he := Nat.div_dvd_of_dvd (hh q hq k hk)
    exact ⟨(h q hq).1.of_dvd_nat he,(h q hq).2.squarefree_of_dvd he⟩
  refine le_trans (le_of_eq ?_) (ha _ hg)
  rw [sum_image (injects (fun q hq => (h _ hq).2) hd),sum_product,size,sum_mul_sum]
  exact sum_congr rfl fun q hq => sum_congr rfl fun k hk =>
    shrink (h _ hq).2 (hh _ hq _ hk)

lemma share (ha : Envelope A) (h : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hd : d ≠ 0) :
    ∑ q ∈ S.filter (fun q => d ∣ q), cost q * prim d 1 ≤ A * net d := by
  have hh := multiple ha (S:=S.filter (fun q => d ∣ q)) (fun q hq => h q (mem_filter.mp hq).1)
    (d:=d) (fun _ hq => (mem_filter.mp hq).2)
  rw [←sum_mul,net,←mul_div_assoc]
  refine (le_div_iff₀ (size_pos hd)).mpr ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (prim_nonneg _ _)

end
end Linnik2.Sumac

end

/- SumacQuote -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Avenue

lemma amount (hg : good q = true) : (volume q : ℝ) = size q := by
  rw [volume,←List.sum_toFinset _ (GBLin.AliasPack.divs_nodup hg),
    GBLin.AliasPack.divs_eq hg,Nat.cast_sum,size]
  refine sum_congr rfl fun d hd => ?_
  rw [tot_eq (good_dvd hg (Nat.dvd_of_mem_divisors hd)).1,Nat.cast_pow]

lemma toll (hg : good q = true) :
    (charge q:ℝ) ≤ Chestnut.mass q * 100000000000000 := by
  have ho := ord_positive hg
  have hp : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr ((good_iff q).mp hg).2.1.pos
  have he := Nat.div_mul_le_self (q * 100000000000000) (ord q * tot q^2)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ord q * (tot q:ℝ)^2)
  refine le_trans (b:=(q:ℝ)*100000000000000) ?_ (le_of_eq ?_)
  · unfold charge
    exact_mod_cast he
  rw [Chestnut.mass,tailWeight,tailOrder,ord_eq hg,tot_eq hg]
  field_simp

lemma saving (hg : good q = true) :
    (rebate q:ℝ) ≤ (tailMoment q 1 - net q) * 100000000000000 := by
  have ho := ord_positive hg
  have hq := ((good_iff q).mp hg).2.1.pos
  have hp : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr hq
  have hv : tot q ^ 2 ≤ volume q := by
    have hh := size_ge hq.ne'
    rw [←amount hg,tot_eq hg] at hh
    exact_mod_cast hh
  have hn : 0 < volume q := lt_of_lt_of_le (by positivity) hv
  have he := Nat.div_mul_le_self (digit q * (volume q-tot q^2) * 100000000000000)
    (ord q * volume q * tot q^2)
  apply le_of_mul_le_mul_right _ (by positivity :
    (0:ℝ) < ord q * (volume q:ℝ) * (tot q:ℝ)^2)
  refine le_trans (b:= (digit q:ℝ) * ((volume q - tot q^2:ℕ):ℝ) * 100000000000000)
    ?_ (le_of_eq ?_)
  · unfold rebate
    exact_mod_cast he
  rw [Nat.cast_sub hv,Nat.cast_pow,←raw_digit hg,tailMoment,net,←amount hg,tot_eq hg]
  field_simp

end
end Linnik2.Sumac

end

/- SumacHead -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

def pack := oddSquarefreeDenominators 16383

lemma criterion (hq : q ∈ pack) : good q = true := by
  unfold pack at hq
  rw [head_eq] at hq
  exact (mem_filter.mp hq).2

lemma sound (hq : q ∈ pack) : Odd q ∧ Squarefree q := ((good_iff q).mp (criterion hq)).2

lemma top (hq : q ∈ pack) : q < 16384 := ((good_iff q).mp (criterion hq)).1

lemma raw_floor : 1.74504378484834 ≤ ∑ q ∈ pack, Chestnut.mass q := by
  have he := sum_le_sum (s:=pack) (fun q hq => toll (criterion hq))
  rw [←sum_mul,←Nat.cast_sum,show ∑ q ∈ pack, charge q = 174504378484834 from measured] at he
  norm_num1 at he
  linarith only [he]

lemma included : 0.04186672119399 ≤ ∑ q ∈ pack, (tailMoment q 1 - net q) := by
  have he := sum_le_sum (s:=pack) (fun q hq => saving (criterion hq))
  rw [←sum_mul,←Nat.cast_sum,show ∑ q ∈ pack, rebate q = 4186672119399 from conclude] at he
  norm_num1 at he
  linarith only [he]

theorem corrected (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, net q ≤ 1.23728327880601 := by
  have hu (q : ℕ) (hq : q ∈ S ∪ pack) : Odd q ∧ Squarefree q :=
    (mem_union.mp hq).elim (h _) sound
  have hs : (∑ q ∈ S, net q) ≤ ∑ q ∈ S ∪ pack, net q :=
    sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun q _ _ => net_nn q)
  have hg : (∑ q ∈ pack, (tailMoment q 1 - net q)) ≤
      ∑ q ∈ S ∪ pack, (tailMoment q 1 - net q) :=
    sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun q hq _ => sub_nonneg.mpr (net_le (hu q hq).1.pos.ne'))
  have he := included.trans hg
  rw [sum_sub_distrib] at he
  linarith only [he,hs,k11 _ hu]

end
end Linnik2.Sumac

end

/- SumacGroup -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

def wide (S : Finset ℕ) := S.biUnion Nat.divisors

lemma wide_cond (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∀ d ∈ wide S, Odd d ∧ Squarefree d := by
  intro d hd
  obtain ⟨q,hq,hv⟩ := mem_biUnion.mp hd
  have hh := Nat.dvd_of_mem_divisors hv
  exact ⟨(h _ hq).1.of_dvd_nat hh,(h _ hq).2.squarefree_of_dvd hh⟩

lemma exact_raw (ho : Odd q) :
    Chestnut.mass q = ∑ d ∈ q.divisors, cost q * prim d 1 := by
  rw [←mul_sum,←raw_eq_sum ho,raw_one ho (h:=tailOrder q) rfl,Chestnut.mass,tailWeight,cost]
  ring

lemma organize (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, Chestnut.mass q = ∑ d ∈ wide S, ∑ q ∈ S.filter (fun q => d ∣ q),
      cost q * prim d 1 := by
  simp only [sum_filter]
  rw [sum_comm (s:=wide S)]
  refine sum_congr rfl fun q hq => ?_
  rw [exact_raw (h q hq).1,←sum_filter]
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,(h q hq).1.pos.ne',ne_eq,not_false_eq_true,and_true]
  exact ⟨fun hd => ⟨mem_biUnion.mpr ⟨q,hq,Nat.mem_divisors.mpr ⟨hd,(h q hq).1.pos.ne'⟩⟩,hd⟩,
    fun hd => hd.2⟩

theorem bound {A : ℝ} (ha : Envelope A) (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, Chestnut.mass q ≤ A * ∑ d ∈ wide S, net d := by
  rw [organize h,mul_sum]
  exact sum_le_sum fun d hd => share ha h (wide_cond h d hd).1.pos.ne'

end
end Linnik2.Sumac

end

/- SumacGate -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Briar

lemma legal (hp : p.Prime) (ho : Odd p) (hl : p < 16384) : admits p = true := by
  have hh := (good_iff p).mpr ⟨hl,ho,hp.squarefree⟩
  have hb : 2 < p := by
    have := hp.two_le
    obtain ⟨j,hj⟩ := ho
    omega
  simp [admits,hb,hh,←tot_eq hh,Nat.totient_prime hp]

theorem valid (p : ℕ) : 0 < base p := by
  rw [base]
  split
  next h =>
    have hx : 2 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1
    exact pow_pos (by omega) _
  exact Nat.one_pos

end
end Linnik2.Sumac

end

/- SumacHigh -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Chestnut (u)

lemma geometric (T : Finset ℕ) :
    (1 - ∑ p ∈ T, u p^2) * (∏ p ∈ T, (1+u p^2)) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hn ih =>
    have hs := sum_nonneg (s:=T) (fun q _ => sq_nonneg (u q))
    rw [sum_insert hn,prod_insert hn,←mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (prod_nonneg (fun q _ => add_nonneg zero_le_one (sq_nonneg _)))) ih
    nlinarith only [mul_nonneg (sq_nonneg (u p)) hs,sq_nonneg (u p^2)]

lemma discount (h : ∀ p ∈ T, Nat.Prime p) (hl : ∀ p ∈ T, 16384 ≤ p) :
    ∏ p ∈ T, (1+u p^2) ≤ 16382/16381 := by
  have ht : ∑ p ∈ T, u p^2 ≤ 1/16382 := by
    refine (sum_le_sum ?_).trans ((Chestnut.fee (by decide : 3 ≤ 16384) h hl).trans
      (by norm_num [Chestnut.ramp]))
    intro p hp
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (Chestnut.positive (h _ hp))
    have ht : (16384:ℝ) ≤ p := by exact_mod_cast hl p hp
    rw [u,tailWeight,Nat.totient_prime (h _ hp),Nat.cast_sub (h _ hp).one_le,Nat.cast_one]
    have hd : (0:ℝ) < p - 1 := by linarith
    field_simp
    linarith
  have hs := mul_le_mul_of_nonneg_right ht (prod_nonneg (s:=T) (f:=fun p => 1+u p^2)
    (fun p _ => add_nonneg zero_le_one (sq_nonneg _)))
  linarith only [hs,geometric T]

end
end Linnik2.Sumac

end

/- SumacBound -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Chestnut (u)

def ratio (p : ℕ) : ℝ := (raised p:ℝ)/base p

lemma ge (p : ℕ) : 1 ≤ ratio p := by
  rw [ratio,one_le_div (by exact_mod_cast valid p)]
  apply Nat.cast_le.mpr
  rw [raised,base]
  split_ifs with h
  · exact Nat.le_succ _
  · exact le_rfl

lemma small_estimate (S : Finset ℕ) (h : 10000000 * (∏ p ∈ S, raised p) ≤ 14132020 * (∏ p ∈ S, base p)) :
    ∏ p ∈ S, ratio p ≤ 1.413202 := by
  have he : (10000000:ℝ) * ∏ p ∈ S, (raised p:ℝ) ≤
      14132020 * ∏ p ∈ S, (base p:ℝ) := by exact_mod_cast h
  have hb : 0 < ∏ p ∈ S, (base p:ℝ) :=
    prod_pos (s:=S) (f:=fun p => (base p:ℝ)) fun p _ => Nat.cast_pos.mpr (valid p)
  unfold ratio
  rw [prod_div_distrib]
  apply (div_le_iff₀ hb).mpr
  linarith only [he]

lemma scan_estimate :
    ∏ p ∈ range 16384, ratio p ≤ 1.413202 := by
  have h := factors
  rw [Briar.scan_eq,Briar.scan_eq] at h
  exact small_estimate _ h

lemma match_ratio (hp : p.Prime) (ho : Odd p) (hl : p < 16384) :
    1 + u p ^ 2 = ratio p := by
  have hh := legal hp ho hl
  have hx : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  simp only [ratio,raised,base,hh,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_sub hp.one_le,u]
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp

theorem early (h : ∀ p ∈ T, Nat.Prime p ∧ Odd p) (hl : ∀ p ∈ T, p < 16384) :
    ∏ p ∈ T, (1+u p^2) ≤ 1.413202 := by
  rw [prod_congr (s₂:=T) rfl (fun p hp => match_ratio (h _ hp).1 (h _ hp).2 (hl _ hp))]
  refine le_trans ?_ scan_estimate
  exact prod_le_prod_of_subset_of_one_le₀ (fun p hp => mem_range.mpr (hl p hp))
    (fun p _ => zero_le_one.trans (ge p)) (fun p _ _ => ge p)

end
end Linnik2.Sumac

end

/- SumacUniversal -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

open Chestnut (u)

theorem product (h : ∀ p ∈ T, Nat.Prime p ∧ Odd p) :
    ∏ p ∈ T, (1+u p^2) ≤ 1.41329 := by
  rw [←prod_filter_mul_prod_filter_not T (fun p => p < 16384)]
  refine le_trans (mul_le_mul (early (fun p hp => h _ (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2))
    (discount (fun p hp => (h _ (mem_filter.mp hp).1).1)
      (fun _ hp => not_lt.mp (mem_filter.mp hp).2))
    (prod_nonneg (fun p _ => add_nonneg zero_le_one (sq_nonneg _))) (by norm_num)) ?_
  norm_num

theorem universal : Envelope 1.41329 := by
  intro S h
  let T := S.biUnion Nat.primeFactors
  have hc (p : ℕ) (hp : p ∈ T) : p.Prime ∧ Odd p := by
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,
      (h _ hq).1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩
  refine le_trans (measure (fun q hq => (h _ hq).2) ?_ (fun p hp => (hc p hp).1)) (product hc)
  exact fun q hq p hp hd => mem_biUnion.mpr
    ⟨q,hq,Nat.mem_primeFactors.mpr ⟨hp,hd,(h q hq).1.pos.ne'⟩⟩

end
end Linnik2.Sumac

end

/- SumacFar -/
section
namespace Linnik2.Sumac
open Finset GoldbachLiLiuFourier GBLin.Alias GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {p q r d n : ℕ} {S T : Finset ℕ}

theorem full (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, Chestnut.mass q ≤ 1.7486401 := by
  exact (bound universal h).trans
    ((mul_le_mul_of_nonneg_left (corrected (wide_cond h)) (by norm_num)).trans (by norm_num))

theorem far (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, Chestnut.mass q ≤ 0.003597 := by
  have hd : Disjoint S pack := disjoint_left.mpr fun q hq hp =>
    not_lt.mpr (ht _ hq) (top hp)
  have hh := full (S:=S ∪ pack) (fun q hq => (mem_union.mp hq).elim (h _) sound)
  rw [sum_union hd] at hh
  linarith only [hh,raw_floor]

end
end Linnik2.Sumac

end

/- HawthornClock -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]

def gram (q : ℕ) (i j : Fin n) : ℝ :=
  if spark (Q:=q) i = spark (Q:=q) j then q else 0

omit [NeZero n] in
lemma periodic (ht : 2^n ≡ 1 [MOD q]) (m : ℕ) :
    (2:ZMod q)^(m % n) = (2:ZMod q)^m := by
  have he : (2:ZMod q)^n = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff ..).mpr ht
  conv_rhs => rw [←Nat.mod_add_div m n]
  rw [pow_add,pow_mul,he,one_pow,mul_one]

omit [NeZero n] in
lemma translate (ht : 2^n ≡ 1 [MOD q]) (i j : Fin n) :
    spark (Q:=q) (i+j) = (2:ZMod q)^i.val * spark (Q:=q) j := by
  simp only [spark,Fin.add_def,pow_succ,periodic ht,pow_add,mul_assoc]

lemma gram_row (ho : Odd q) (ht : 2^n ≡ 1 [MOD q]) (i : Fin n) :
    (𝔼 j, gram q i j) = 𝔼 j : Fin n, gram q 0 j := by
  have hx : IsUnit (2:ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  symm
  refine Fintype.expect_equiv (Equiv.addLeft i) _ _ fun j => ?_
  change gram q 0 j = gram q i (i+j)
  have he := translate ht i 0
  rw [add_zero] at he
  rw [gram,gram,translate ht,he]
  simp only [(hx.pow i.val).mul_right_inj]

end
end Linnik2.Hawthorn

end

/- HawthornWave -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]

def phase (Q : ℕ) [NeZero Q] (i : Fin n) (q a : ℕ) :=
  slotChar q a (spark (Q:=Q) i)

omit [NeZero n] in
lemma unroll (h : q ∣ Q) (i j : Fin n) :
    (∑ a ∈ range q, phase Q i q a * conj (phase Q j q a)) = (gram q i j:ℂ) := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  let z := spark (Q:=q) i - spark (Q:=q) j
  have eq (a : ℕ) : phase Q i q a * conj (phase Q j q a) =
      ZMod.stdAddChar ((a:ZMod q)*z) := by
    rw [phase,phase,←slotChar_sub h,slotChar_std h]
    simp only [z,spark,map_sub,map_pow,map_ofNat]
  have hc (f : ZMod q → ℂ) : ∑ a ∈ range q, f a = ∑ a : ZMod q, f a := by
    refine sum_bij' (fun a _ => (a:ZMod q)) (fun a _ => a.val)
      (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ (fun _ _ => rfl)
    · exact fun a h => ZMod.val_natCast_of_lt (mem_range.mp h)
    exact fun a _ => ZMod.natCast_zmod_val a
  simp only [eq]
  rw [hc (fun a => ZMod.stdAddChar (a*z)),AddChar.sum_mulShift _
    (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  simp [z,gram,sub_eq_zero,apply_ite Complex.ofReal]

def spin (Q : ℕ) [NeZero Q] (v : Fin n → ℝ) (q a : ℕ) :=
  𝔼 i, (v i:ℂ)*phase Q i q a

omit [NeZero n] in
lemma lift_gram (h : q ∣ Q) (v : Fin n → ℝ) (i j : Fin n) :
    (∑ a ∈ range q, (v i:ℂ)*phase Q i q a * conj ((v j:ℂ)*phase Q j q a)) =
      ((v i * v j * gram q i j:ℝ):ℂ) := by
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,←unroll h,mul_sum]
  exact sum_congr rfl fun a _ => by ring

end
end Linnik2.Hawthorn

end

/- HawthornGram -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]

omit [NeZero n] in
lemma all (h : q ∣ Q) (v : Fin n → ℝ) :
    ∑ a ∈ range q, ‖spin Q v q a‖^2 = 𝔼 i, 𝔼 j, v i * v j * gram q i j := by
  have he (f : Fin n → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
    simp only [expect_eq_sum_div_card,map_div₀,map_natCast,map_sum]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,spin,
    he,expect_mul,mul_expect,←expect_sum_comm,lift_gram h,Arcade.real_mean]
  rw [expect_comm]

lemma uniform (ho : Odd q) (ht : 2^n ≡ 1 [MOD q]) (v : Fin n → ℝ) :
    (𝔼 i, 𝔼 j, v i * v j * gram q i j) ≤
      (𝔼 i, v i ^ 2) * 𝔼 i : Fin n, 𝔼 j, gram q i j := by
  have hh : (𝔼 i, 𝔼 j, (v i^2+v j^2)*gram q i j) = 2 * 𝔼 i, 𝔼 j, v i^2 * gram q i j := by
    have he : (𝔼 i, 𝔼 j, v j^2 * gram q i j) = 𝔼 i, 𝔼 j, v i^2 * gram q i j := by
      rw [expect_comm]
      refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
      simp only [gram,eq_comm]
    simp only [add_mul,expect_add_distrib,he,two_mul]
  have hg : (𝔼 i, 𝔼 j, 2*(v i*v j*gram q i j)) ≤ 𝔼 i, 𝔼 j, (v i^2+v j^2)*gram q i j := by
    refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (v i-v j)]) ?_
    unfold gram
    split <;> positivity
  rw [hh] at hg
  have hc : ∀ i : Fin n, (𝔼 j, gram q i j) = 𝔼 j : Fin n, gram q 0 j := gram_row ho ht
  simp only [←mul_expect,hc,expect_const univ_nonempty,←expect_mul] at hg ⊢
  linarith only [hg]

end
end Linnik2.Hawthorn

end

/- HawthornMass -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]

lemma bound (w : Wide Q n) (hd : q ∣ Q) (v : Fin n → ℝ) :
    (∑ a ∈ range q, ‖spin Q v q a‖^2) ≤ (𝔼 i, v i^2) * ((q:ℝ) / tailOrder q) := by
  have ho := w.odd.of_dvd_nat hd
  have ht := w.cycle.of_dvd hd
  have hg := all hd (fun _ : Fin n => 1)
  simp only [spin,phase,one_mul,Complex.ofReal_one,spark_mean hd ho ht] at hg
  rw [all hd,←raw_one ho (h:=tailOrder q) rfl]
  simp only [GBLin.AliasPack.raw,mul_one,hg]
  exact uniform ho ht v

lemma primitive (w : Wide Q n) (hd : q ∣ Q) (v : Fin n → ℝ) :
    Arcade.energy (spin Q v) q ≤ (𝔼 i, v i^2) * Chestnut.mass q := by
  have hq : openNumerators q ⊆ range q := filter_subset _ _
  unfold Arcade.energy Chestnut.mass tailWeight
  rw [div_right_comm,←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hq fun a _ _ => sq_nonneg _).trans
      (bound w hd v)) (sq_nonneg _)

theorem tail (w : Wide Q n) (hd : S ⊆ Q.divisors) (ht : ∀ q ∈ S, 16384 ≤ q)
    (v : Fin n → ℝ) :
    ∑ q ∈ S, Arcade.energy (spin Q v) q ≤ (𝔼 i, v i^2) * 0.003597 := by
  have h q hq := Nat.dvd_of_mem_divisors (hd (show q ∈ S from hq))
  have hv : 0 ≤ 𝔼 i, v i^2 := expect_nonneg fun _ _ => sq_nonneg _
  refine le_trans (sum_le_sum fun q hq => primitive w (h q hq) v) ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (Sumac.far
    (fun q hq => ⟨w.odd.of_dvd_nat (h q hq), w.sq.squarefree_of_dvd (h q hq)⟩) ht) hv

end
end Linnik2.Hawthorn

end

/- HawthornMixed -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

omit [NeZero d] in
lemma mixed (h : d.Coprime s) (hs : Squarefree s) (hr : r ∣ d*s) (he : s ∣ r)
    (ha : a ∈ openNumerators r) [NeZero (d*s)] :
    (𝔼 b : (ZMod s)ˣ, slotChar r a (↑(d*b.val.val):ZMod (d*s))) = rebate s := by
  obtain ⟨k,rfl⟩ := he
  have hk : k ∣ d := by
    rw [mul_comm d] at hr
    exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos _) hr
  obtain ⟨t,rfl⟩ := hk
  have hc : (a*t).Coprime s :=
    ((mem_filter.mp ha).2.of_dvd_right (dvd_mul_right _ _)).mul_left
      (h.of_dvd_left (dvd_mul_left _ _))
  refine Eq.trans ?_ (coprime_atom hs hc)
  refine expect_congr rfl fun b _ => ?_
  rw [slotChar_natCast hr,slotChar]
  congr 1
  push_cast
  have hk : (k:ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne _) hr)
  field_simp

lemma cut_atom (h : d.Coprime s) (hs : Squarefree s) (hr : r ∣ d*s) (he : s ∣ r)
    (ha : a ∈ openNumerators r) (x : ZMod d) (t : ZMod (d*s)) :
    (𝔼 b : (ZMod s)ˣ, slotChar r a (glue h x b.val + t)) =
      rebate s * slotChar r a (cut h x+t) := by
  have h₀ : IsUnit (d:ZMod s) := (ZMod.isUnit_iff_coprime ..).mpr h
  refine Eq.trans ((Fintype.expect_equiv (Equiv.mulLeft h₀.unit)
    (fun b => slotChar r a (glue h x ((d:ZMod s)*b.val)+t))
    (fun b => slotChar r a (glue h x b.val+t)) (fun _ => rfl)).symm) ?_
  rw [←mixed h hs hr he ha,expect_mul]
  refine expect_congr rfl fun b _ => ?_
  rw [cut_add,add_comm (cut h x),add_assoc,slotChar_add hr]

end
end Linnik2.Hawthorn

end

/- HawthornCollapse -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

lemma cut_spectrum (h : d.Coprime s) (hs : Squarefree s) (hr : S ⊆ (d*s).divisors)
    (he : ∀ r ∈ S, s ∣ r) (u : ℕ → ℕ → ℂ) (x : ZMod d) (t : ZMod (d*s)) :
    (𝔼 b : (ZMod s)ˣ, compose (d*s) S u (glue h x b.val + t)) =
      rebate s * compose (d*s) S u (cut h x+t) := by
  simp only [crop hr,expect_sum_comm,←mul_expect,mul_sum]
  refine sum_congr rfl fun r hR => sum_congr rfl fun a ha => ?_
  rw [cut_atom h hs (Nat.dvd_of_mem_divisors (hr hR)) (he _ hR) ha,mul_left_comm]

lemma collapse (h : d.Coprime s) (hs : Squarefree s) (hr : S ⊆ (d*s).divisors)
    (he : ∀ r ∈ S, s ∣ r) (u : ℕ → ℕ → ℂ) (hd : d ∣ Q) (hu : d*s ∣ Q)
    (f : (ZMod d)ˣ → ℂ) (x : ZMod Q) :
    (𝔼 b : (ZMod Q)ˣ, f (ZMod.unitsMap hd b) * compose Q S u (b.val + x)) =
      rebate s * 𝔼 b, f b * compose (d*s) S u
        (cut h b.val+ ZMod.castHom hu (ZMod (d*s)) x) := by
  have hs' := (dvd_mul_left s d).trans hu
  let t := ZMod.castHom hu (ZMod (d*s)) x
  let G (b : (ZMod d)ˣ × (ZMod s)ˣ) :=
    f b.1 * compose (d*s) S u (glue h b.1.val b.2.val + t)
  have hq : S ⊆ Q.divisors := hr.trans (Nat.divisors_subset_of_dvd (NeZero.ne _) hu)
  have hg (b : (ZMod Q)ˣ) :
      f (ZMod.unitsMap hd b) * compose Q S u (b.val + x) = G (branch hd hs' b) := by
    simp only [G,branch,MonoidHom.prod_apply,glue_out h hd hs' hu,crop hr,crop hq]
    refine congrArg (_ * ·) (sum_congr rfl fun r hR => sum_congr rfl fun a _ => ?_)
    change _ = _ * slotChar r a (ZMod.castHom hu (ZMod (d*s)) b.val + _)
    unfold t
    rw [←map_add,slot_cast hu (Nat.dvd_of_mem_divisors (hr hR))]
  simp only [hg]
  rw [sum_fibres _ (branch_onto hd hs' h) G,←univ_product_univ,expect_product,mul_expect]
  refine expect_congr rfl fun b _ => ?_
  simp only [G,←mul_expect,cut_spectrum h hs hr he]
  rw [mul_left_comm]

end
end Linnik2.Hawthorn

end

/- HawthornSeparate -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

open Real
def hit (hd : d ∣ Q) (f : Fin n → (ZMod d)ˣ → ℂ) (S : Finset ℕ) (u : ℕ → ℕ → ℂ)
    (m : Bool) :=
  𝔼 i, 𝔼 b : (ZMod Q)ˣ, f i (ZMod.unitsMap hd b) * compose Q S u (b.val + blaze m i)

def budget (f : Fin n → (ZMod d)ˣ → ℂ) := (d:ℝ)/d.totient * 𝔼 i, 𝔼 b, ‖f i b‖^2

omit [NeZero n] in
lemma budget_nn (f : Fin n → (ZMod d)ˣ → ℂ) : 0 ≤ budget f :=
  mul_nonneg (by positivity) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)

omit [NeZero n] in
lemma close (h : d.Coprime s) (hs : Squarefree s) (hr : S ⊆ (d*s).divisors)
    (he : ∀ r ∈ S, s ∣ r) (u : ℕ → ℕ → ℂ) (hd : d ∣ Q) (hu : d*s ∣ Q)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    hit hd f S u m =
      rebate s * 𝔼 i, 𝔼 b, f i b * compose (d*s) S u (cut h b.val+blaze m i) := by
  rw [hit,mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [collapse h hs hr he u hd hu]
  cases m <;> simp only [blaze,spark, Bool.false_eq_true,ite_false,ite_true,map_neg,map_pow,map_ofNat]

lemma separate (w : Wide Q n) (h : d.Coprime s) (hr : S ⊆ (d*s).divisors)
    (he : ∀ r ∈ S, s ∣ r) (u : ℕ → ℕ → ℂ) (hd : d ∣ Q) (hu : d*s ∣ Q)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    ‖hit hd f S u m‖ ≤ 1/(s.totient:ℝ) * (√(𝔼 i, 𝔼 b, ‖f i b‖^2) *
      √((d:ℝ)/d.totient * ((s:ℝ)/tailOrder s) * ∑ q ∈ S, Arcade.energy u q)) := by
  have hs := w.sq.squarefree_of_dvd ((dvd_mul_left s d).trans hu)
  rw [close h hs hr he u hd hu,norm_mul,rebate_norm hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have tt : Covered (fun x : Fin n × (ZMod d)ˣ => x) 1 := fun _ _ => by rw [one_mul]
  have hc := cover_cross tt (cover_cut h (blaze_cover w hu h m))
    (fun x => f x.1 x.2) (fun x => conj (compose (d*s) S u x))
  simp only [one_mul,←univ_product_univ,expect_product,Complex.norm_conj,starRingEnd_self_apply,
    exact_energy (w.sq.squarefree_of_dvd hu) hr] at hc
  exact hc

end
end Linnik2.Hawthorn

end

/- HawthornSingle -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

open Real
lemma price_nn (u : ℕ → ℕ → ℂ) (q : ℕ) : 0 ≤ Arcade.energy u q :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma price_eq {F C : ℝ} (he : 0 ≤ F) (hc : 0 ≤ C) (d s : ℕ) :
    1/(s.totient:ℝ) * (√F * √((d:ℝ)/d.totient * ((s:ℝ)/tailOrder s) * C)) =
      √(Chestnut.mass s) * √((d:ℝ)/d.totient * F * C) := by
  have h₁ : 0 ≤ (d:ℝ)/d.totient * ((s:ℝ)/tailOrder s) * C := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt he,sq_sqrt h₁,mul_pow,sq_sqrt (Chestnut.nn _),
    sq_sqrt (by positivity),Chestnut.mass,tailWeight]
  ring

omit [NeZero s] in
theorem single (w : Wide Q n) (h : d.Coprime s) (hr : S ⊆ (d*s).divisors)
    (he : ∀ r ∈ S, s ∣ r) (u : ℕ → ℕ → ℂ) (hd : d ∣ Q) (hu : d*s ∣ Q)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    ‖hit hd f S u m‖ ≤ √(Chestnut.mass s) *
      √(budget f * ∑ q ∈ S, Arcade.energy u q) := by
  let : NeZero s := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) ((dvd_mul_left s d).trans hu)⟩
  exact (separate w h hr he u hd hu f m).trans_eq (price_eq
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => price_nn u _) _ _)

end
end Linnik2.Hawthorn

end
