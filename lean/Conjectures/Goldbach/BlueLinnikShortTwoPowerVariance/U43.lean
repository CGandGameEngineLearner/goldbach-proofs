import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U42
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger043 for the common LinnikFiveUnconditional environment.

/- AlderHarmonic -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

open ArithmeticFunction
variable {Z : ℕ} {m : ℤ}

/- Adapted from RowGram's Ramanujan identity. -/
theorem mark_ram {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ d ∈ q.divisors, (ramSum d x.natAbs:ℝ)) =
      if (q:ℤ) ∣ x then (q:ℝ) else 0 := by
  refine (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (ramSum d x.natAbs:ℝ))
    (g := fun d => if (d:ℤ) ∣ x then (d:ℝ) else 0)).mpr ?_ q hq
  intro n hn
  have he : (n.gcd x.natAbs).divisors = n.divisors.filter (· ∣ x.natAbs) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left x.natAbs hn).ne', and_iff_left hn.ne']
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i:ℝ) *
    (if (j:ℤ) ∣ x then (j:ℝ) else 0)), ramSum, he, Int.cast_sum, sum_filter]
  simp only [Int.natCast_dvd, mul_zero, Int.cast_mul, Int.cast_natCast, apply_ite]

def tone (q : ℕ) (m : ℤ) : ℝ := ramSum q m.natAbs

lemma mark_eq (hq : 0 < q) (m : ℤ) :
    mark q m = (1/(q:ℝ)) * ∑ d ∈ q.divisors, tone d m := by
  unfold tone mark
  rw [mark_ram hq]
  split <;> simp [hq.ne']

def readback (Z q : ℕ) (m : ℤ) (V : ℤ → ℝ) : ℝ :=
  (1/(Z:ℝ))*∑ j ∈ range Z, tone q (j+m) * V j

lemma read_tone (hz : 0 < Z) (hq : q ∣ Z) (hd : r ∣ Z) (m : ℤ) :
    readback Z q m (tone r) = if q = r then tone q m else 0 := by
  simpa only [readback,tone,add_zero,sub_zero] using Row.ram_pair_dvd hz hq hd m 0

lemma read_sum (Z q : ℕ) (m : ℤ) (A : Finset ℕ) (f : ℕ → ℝ) (V : ℕ → ℤ → ℝ) :
    readback Z q m (fun n => ∑ a ∈ A, f a * V a n) =
      ∑ a ∈ A, f a * readback Z q m (V a) := by
  simp only [readback,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring

end
end Linnik2.Alder

end

/- AlderGap -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

variable {V : ℤ → ℝ} {T₀ : ℕ} {h : ℤ}

theorem Control.gap (hc : Control Y D R S M n)
    (hk : 4*(M+1) ≤ 2^k) (hd : D ≤ M) (hr : R < M) (hx : 1 ≤ X)
    (hL : H*R*S ≤ X) (hb : Skew.Budget X C) (hv : Detached H Y (C^8) V)
    (ht : 1 ≤ T₀) (hm : ∀ d ∈ Icc 1 X, d ∣ T₀)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) (ha : 0 ≤ a)
    (hF : ∀ α β γ : ℕ → ℂ, (∀ j, ‖α j‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      (∀ j, ‖γ j‖ ≤ 1) →
      ‖masked (ShiftSum.err w X h) (H*R*S) (H*R) S α β γ‖ ≤ a) :
    ‖Skew.gap w X T₀ h (V * strike Y D) (V * strike Y D)‖ ≤
      base k ^ fare n * (C^18 * a) := by
  obtain ⟨f,rfl,hf,hz⟩ := hv
  have ht' := fit_bounds hf (by positivity) Y R S
  let P := walk M D R n
  let t := fit H Y R S f
  let g := t.total (H*R) S (test P)
  have hg (q : ℕ) (hq : q ∈ Icc 1 (H*R*S)) : |g q| ≤ C^2*C^8 :=
    collect_cost hb (Icc_subset_Icc le_rfl hL hq) (by positivity) (ht'.unit P)
  have hu : Bill k (fare n) P := Bill.journey hk hd (by have := hc.pos; omega) hr n
  rw [← hc.product hz,gap_lift w hw hx ht (fun d e => hm d (Icc_subset_Icc le_rfl hL e))]
  refine (ht'.transfer (by positivity) ha hg hu hF).trans_eq ?_
  ring

end
end Linnik2.Alder

end

/- AlderCost -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

def bits (X : ℕ) := Nat.log 2 X + 5

lemma bits_fit (hx : 1 ≤ X) : 4*((X+1)+1) ≤ 2^bits X := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  rw [bits,show Nat.log 2 X + 5 = Nat.log 2 X + 1 + 4 by omega,pow_add]
  omega

lemma bits_loss (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, base (bits X)^n ≤ 24^n*(X:ℝ)^(0.0000005:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (n:ℝ)
    (by norm_num : (0:ℝ) < 0.0000005)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hx hlog hlim
  simp only [Function.comp_apply,Real.rpow_natCast] at hlim
  have hu : Real.log X ^ n ≤ (X:ℝ)^(0.0000005:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : base (bits X) ≤ 24*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    simp only [base,bits,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hp,hm,hlog]
  exact (pow_le_pow_left₀ (zero_le_one.trans (base_ge _)) hn n).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hu (by positivity))

end
end Linnik2.Alder

end

/- AlderGapSum -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

theorem gapSum (n : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {H Y D R S T : ℕ} {V : ℤ → ℝ},
      1 ≤ H → Control Y D R S (X+1) n → High.Admits X h (H*R*S) (H*R) S →
      (∀ {B : ℝ}, Skew.Budget X B → Detached H Y (B^8) V) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖Skew.gap w X T h (V * strike Y D) (V * strike Y D)‖ ≤
        C*(X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨K,hK,hk⟩ := High.uniform_both w hw
  obtain ⟨J,hJ,hj⟩ := budget_exists (0.0000005/18) (by norm_num)
  have hJ' := zero_lt_one.trans_le hJ
  refine ⟨24^fare n * J^18 * K,by positivity,?_⟩
  filter_upwards [hk,bits_loss (fare n),eventually_ge_atTop 2] with X he hc hx
  intro h H Y D R S T V hH hy hs hv ht hm
  have hb := hj X hx
  have hL : H*R*S ≤ X := hs.elim (fun x => x.left) (fun x => x.left)
  have hL' : R*S ≤ X := by
    rw [mul_assoc] at hL
    exact (Nat.le_mul_of_pos_left _ hH).trans hL
  have hX : 1 ≤ X := by omega
  have hd := hy.room.trans hL'
  have hr := (Nat.le_mul_of_pos_right R hy.high).trans hL'
  refine (hy.gap (bits_fit hX) (by omega) (by omega) hX hL hb (hv hb) ht hm w hw
    (by positivity) (he hs)).trans ?_
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  apply le_of_eq
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.0000005/18:ℝ)*(↑(18:ℕ):ℝ) = 0.0000005 by norm_num]
  rw [show (0.999998:ℝ) = 0.0000005 + (0.0000005 + 0.999997) by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < X),Real.rpow_add (by positivity : (0:ℝ) < X)]
  ring

end
end Linnik2.Alder

end

/- AlderCover -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

open Skew.UnitHeight (wave)
variable {V : ℤ → ℝ}

def Cut (Z : ℕ) (V : ℤ → ℝ) : Prop := ∀ m : ℤ, V (m.natAbs.gcd Z) = V m

lemma clipped {Z : ℕ} (h : q ∣ Z) : Cut Z (wave q) := by
  intro m
  have he : q.gcd (m.natAbs.gcd Z) = q.gcd m.natAbs := by
    rw [Nat.gcd_comm m.natAbs,← Nat.gcd_assoc,Nat.gcd_eq_left h]
  simp only [wave,ramSum,Int.natAbs_natCast,he]

lemma Cut.mul {Z : ℕ} {W : ℤ → ℝ} (hv : Cut Z V) (hw : Cut Z W) : Cut Z (V*W) :=
  fun m => by rw [Pi.mul_apply,Pi.mul_apply,hv m,hw m]

lemma Cut.scale {Z : ℕ} (hv : Cut Z V) (c : ℝ) : Cut Z (fun m => V m/c) :=
  fun m => by dsimp only; rw [hv m]

lemma Cut.detached {Z : ℕ} (hv : Cut Z V) (hz : Z.Coprime Y)
    (h : ShortPoly H C V) (hc : 0 ≤ C) : Detached H Y C V := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨fun d => if d ∣ Z then f d else 0,?_,?_,?_⟩
  · funext m
    rw [← hv m]
    unfold series
    refine sum_congr rfl fun d _ => ?_
    simp only [Int.natCast_dvd,Int.natAbs_natCast,Nat.dvd_gcd_iff]
    split_ifs <;> tauto
  · intro d hd
    dsimp only
    split
    · exact hf d hd
    · rwa [abs_zero]
  · intro d _ hn
    exact ite_eq_right (fun hd => hn (Nat.Coprime.of_dvd_left hd hz))

end
end Linnik2.Alder

end

/- AlderReadback -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

variable {Z : ℕ} {V : ℤ → ℝ}

lemma read_mark (hz : 0 < Z) (hq : q ∣ Z) (hr : r ∣ Z) (hn : ¬q ∣ r) (m : ℤ) :
    readback Z q m (mark r) = 0 := by
  have eq : mark r = fun j => ∑ d ∈ r.divisors, (1/(r:ℝ)) * tone d j := by
    funext j
    rw [mark_eq (Nat.pos_of_dvd_of_pos hr hz),mul_sum]
  rw [eq,read_sum]
  refine sum_eq_zero fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  have e : q ≠ d := fun he => hn (he.symm ▸ hd')
  rw [read_tone hz hq (hd'.trans hr),ite_eq_right e,mul_zero]

lemma read_off (hv : Detached H Y C V) (hz : 0 < Z) (hq : q ∣ Z)
    (hm : ∀ r ∈ Icc 1 H, r ∣ Z) (hn : ¬(q ≤ H ∧ q.Coprime Y)) (m : ℤ) :
    readback Z q m V = 0 := by
  obtain ⟨f,rfl,_,hf⟩ := hv
  have eq : series H f = fun j => ∑ d ∈ Icc 1 H, f d * mark d j := by
    funext j
    simp only [series,mark,mul_ite,mul_zero,mul_one]
  rw [eq,read_sum]
  refine sum_eq_zero fun d hd => ?_
  by_cases hc : d.Coprime Y
  · have hh : ¬q ∣ d := fun h => hn ⟨(Nat.le_of_dvd (mem_Icc.mp hd).1 h).trans
        (mem_Icc.mp hd).2,Nat.Coprime.of_dvd_left h hc⟩
    rw [read_mark hz hq (hm _ hd) hh,mul_zero]
  · rw [hf d hd hc,zero_mul]

lemma read_current (hz : 0 < Z) (hq : q ∈ A) (hm : ∀ r ∈ A, r ∣ Z)
    (f : ℕ → ℝ) (m : ℤ) :
    readback Z q m (fun j => ∑ d ∈ A, f d * tone d j) = f q * tone q m := by
  rw [read_sum,sum_eq_single_of_mem q hq]
  · rw [read_tone hz (hm q hq) (hm q hq),ite_eq_left rfl]
  · intro d hd e
    rw [read_tone hz (hm q hq) (hm d hd),ite_eq_right (Ne.symm e),mul_zero]

end
end Linnik2.Alder

end

/- AlderFrame -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

open Skew.Band.Crown.Mean (Spectrum period_exists)
variable {V : ℤ → ℝ}

def price (C : ℝ) (q : ℕ) : ℝ := C * 3 ^ q.primeFactors.card / (q.totient:ℝ)

structure Frame (A : Finset ℕ) (f : ℕ → ℝ) (C : ℝ) (V : ℤ → ℝ) : Prop where
  free : ∀ q ∈ A, Squarefree q
  pays : ∀ q ∈ A, |f q| ≤ price C q
  showAt : ∀ m : ℤ, V m = ∑ q ∈ A, f q * tone q m

theorem Frame.spectrum (hv : Frame A f C V) (hle : ∀ q ∈ A, q ≤ X) : Spectrum X C V := by
  refine ⟨A,f,?_,hv.pays,hv.showAt⟩
  intro q hq
  have hs := hv.free q hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,hle q hq⟩,hs⟩

theorem truncate (h : Spectrum X C V) (hv : Detached H Y E V) (hh : H ≤ X) :
    ∃ A f, Frame A f C V ∧ ∀ q ∈ A, q ≤ H ∧ q.Coprime Y := by
  obtain ⟨A,f,ha,hf,e⟩ := h
  obtain ⟨Z,hz,hz'⟩ := period_exists X
  have sm : ∀ q ∈ A, q ∣ Z := fun q hq => hz' q (mem_filter.mp (ha hq)).1
  let B := A.filter fun q => q ≤ H ∧ q.Coprime Y
  refine ⟨B,f,⟨fun _ h => (mem_filter.mp (ha (mem_filter.mp h).1)).2,
    fun _ h => hf _ (mem_filter.mp h).1,?_⟩,fun _ h => (mem_filter.mp h).2⟩
  intro m
  refine (e m).trans (sum_subset (filter_subset _ _) ?_).symm
  intro q hq hn
  have he : V = (fun j => ∑ d ∈ A, f d * tone d j) := funext e
  change f q * tone q m = 0
  rw [←read_current hz hq sm f m,←he]
  exact read_off hv hz (sm q hq) (fun r hr => hz' r (Icc_subset_Icc le_rfl hh hr))
    (fun h => hn (mem_filter.mpr ⟨hq,h⟩)) m

end
end Linnik2.Alder

end

/- AlderTone -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

open Skew.UnitHeight (wave wave_mul)
open ArithmeticFunction

lemma tone_of_wave (hq : Squarefree q) (m : ℤ) :
    tone q m = (moebius q:ℝ)*q.totient * wave q m := by
  have hp : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)
  have hu : (moebius q:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hq
  change tone q m = _ * (_ * tone q m / (q.totient:ℝ))
  field_simp
  linear_combination -tone q m * hu

lemma tone_mul (hr : Squarefree r) (hs : Squarefree s) (hc : r.Coprime s) (m : ℤ) :
    tone (r*s) m = tone r m * tone s m := by
  rw [tone_of_wave ((Nat.squarefree_mul hc).mpr ⟨hr,hs⟩),tone_of_wave hr,tone_of_wave hs,
    isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc,wave_mul hc,
    Pi.mul_apply,Int.cast_mul,Nat.cast_mul]
  ring

lemma price_mul (hc : r.Coprime s) (C E : ℝ) :
    price (C*E) (r*s) = price C r * price E s := by
  rw [price,price,price,hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors,
    Nat.totient_mul hc,Nat.cast_mul,pow_add]
  ring

lemma price_lower (hq : 0 < q) (hc : 0 ≤ C) : C / q ≤ price C q := by
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold price
  exact div_le_div₀ (by positivity)
    (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) hp (by exact_mod_cast Nat.totient_le q)

end
end Linnik2.Alder

end

/- AlderFrameMul -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

open Skew.Band.Crown.Mean (Spectrum)
variable {V W : ℤ → ℝ}

theorem Frame.product (hv : Frame A f C V) (hw : Frame B g E W)
    (ha : A ⊆ root H Y) (hb : B ⊆ row Y R) (hl : H*R ≤ X) :
    Spectrum X (C*E) (V*W) := by
  let z (p : ℕ × ℕ) := p.1*p.2
  let I := (A ×ˢ B).image z
  let h (n : ℕ) := f (trunk Y n)*g (twig Y n)
  have hc : ∀ r ∈ A, ∀ s ∈ B, r.Coprime s := fun _ hr _ hs =>
    Nat.Coprime.of_dvd_right (row_dvd (hb hs)) (mem_filter.mp (ha hr)).2
  have he : Set.InjOn z ↑(A ×ˢ B) := by
    rintro ⟨r,s⟩ h ⟨i,j⟩ g e
    obtain ⟨hr,hs⟩ := mem_product.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp g
    change r*s = i*j at e
    exact Prod.ext ((trunk_eq (ha hr) (hb hs)).symm.trans
      ((congrArg (trunk Y) e).trans (trunk_eq (ha hi) (hb hj))))
      ((twig_eq (ha hr) (hb hs)).symm.trans
      ((congrArg (twig Y) e).trans (twig_eq (ha hi) (hb hj))))
  have eq : Frame I h (C*E) (V*W) := by
    constructor
    · intro q hq
      obtain ⟨⟨r,s⟩,e,rfl⟩ := mem_image.mp hq
      obtain ⟨hr,hs⟩ := mem_product.mp e
      exact (Nat.squarefree_mul (hc r hr s hs)).mpr ⟨hv.free r hr,hw.free s hs⟩
    · intro q hq
      obtain ⟨⟨r,s⟩,e,rfl⟩ := mem_image.mp hq
      obtain ⟨hr,hs⟩ := mem_product.mp e
      dsimp only [z,h]
      rw [price_mul (hc r hr s hs),trunk_eq (ha hr) (hb hs),twig_eq (ha hr) (hb hs),abs_mul]
      exact mul_le_mul (hv.pays r hr) (hw.pays s hs) (abs_nonneg _)
        ((abs_nonneg _).trans (hv.pays r hr))
    · intro m
      rw [Pi.mul_apply,hv.showAt m,hw.showAt m,sum_mul_sum]
      unfold I
      rw [sum_image he,sum_product]
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      dsimp only [z,h]
      rw [trunk_eq (ha hr) (hb hs),twig_eq (ha hr) (hb hs),
        tone_mul (hv.free r hr) (hw.free s hs) (hc r hr s hs)]
      ring
  refine eq.spectrum fun q hq => ?_
  obtain ⟨⟨r,s⟩,e,rfl⟩ := mem_image.mp hq
  obtain ⟨hr,hs⟩ := mem_product.mp e
  exact (mem_Icc.mp (deck_sub _ _ _ (deck_mem (ha hr) (hb hs)))).2.trans hl

end
end Linnik2.Alder

end

/- AlderRates -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

def ledger (Y : ℕ) : ℝ := ∑ d ∈ Y.divisors, 1/(d:ℝ)
def bundle (Y D q : ℕ) := (front Y D).filter (q ∣ ·)
def rate (Y D q : ℕ) := ∑ d ∈ bundle Y D q, pulse d / (d:ℝ)

lemma ledger_nn (Y : ℕ) : 0 ≤ ledger Y := sum_nonneg fun _ _ => by positivity

lemma rate_bound (hq : q ∈ row Y D) : |rate Y D q| ≤ ledger Y / q := by
  have hp := row_pos hq
  let I := bundle Y D q
  have hi : ∀ d ∈ I, q ∣ d := fun _ hd => (mem_filter.mp hd).2
  have ht : I.image (· / q) ⊆ Y.divisors := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    have hg := Nat.mem_divisors.mp (mem_front.mp (mem_filter.mp hd).1).1
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (hi _ hd)).trans hg.1,hg.2⟩
  have he : Set.InjOn (· / q) ↑I := by
    intro d hd e he eq
    simpa only [Nat.mul_div_cancel' (hi _ hd),Nat.mul_div_cancel' (hi _ he)]
      using congrArg (q*·) eq
  have hm : ∑ j ∈ I.image (· / q), 1/(j:ℝ) ≤ ledger Y :=
    sum_le_sum_of_subset_of_nonneg ht (fun j _ _ => by positivity)
  rw [sum_image he] at hm
  unfold rate
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (Nat.cast_nonneg q))
  rw [sum_div]
  refine sum_le_sum fun d hd => ?_
  rw [abs_div,abs_pulse,Nat.abs_cast,div_div,← Nat.cast_mul,Nat.div_mul_cancel (hi _ hd)]

end
end Linnik2.Alder

end

/- AlderFront -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

theorem strike_frame (hy : Squarefree Y) (hd : 1 < D) :
    Frame (row Y D) (rate Y D) (ledger Y) (strike Y D) := by
  refine ⟨fun _ hq => row_squarefree hy hq,
    fun _ hq => (rate_bound hq).trans (price_lower (row_pos hq) (ledger_nn Y)),?_⟩
  intro m
  rw [strike,rosser_sum hy hd]
  simp only [rate,bundle,sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm (s:=row Y D)]
  refine sum_congr rfl fun d hd' => ?_
  have hv := (mem_front.mp hd').1
  have hp := Nat.pos_of_mem_divisors hv
  have hf := Nat.dvd_of_mem_divisors hv
  have hg := length hd (hy.squarefree_of_dvd hf) (mem_front.mp hd').2
  have e : (row Y D).filter (· ∣ d) = d.divisors := by
    ext q
    rw [mem_filter,Nat.mem_divisors,and_iff_left hp.ne']
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    exact mem_row.mpr ⟨Nat.mem_divisors.mpr ⟨h.trans hf,hy.ne_zero⟩,
      (Nat.le_of_dvd hp h).trans hg.le⟩
  rw [mark_eq hp,← sum_filter,e,← mul_sum]
  ring

open Skew.Band.Crown.Mean (Spectrum)
variable {V : ℤ → ℝ}

theorem with_front (h : Spectrum X C V) (he : Detached H Y E V) (hy : Squarefree Y)
    (hd : 1 < D) (hl : H*D ≤ X) :
    Spectrum X (C*ledger Y) (V*strike Y D) := by
  obtain ⟨A,f,hf,ha⟩ := truncate h he ((Nat.le_mul_of_pos_right _ (by omega : 0 < D)).trans hl)
  refine hf.product (strike_frame hy hd) ?_ (Subset.refl _) hl
  exact fun q hq => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hf.free q hq).ne_zero,
    (ha q hq).1⟩,(ha q hq).2⟩

end
end Linnik2.Alder

end

/- AcornEuler -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

lemma euler_ge (h : ∀ p ∈ P, Nat.Prime p) : 1 ≤ euler P :=
  one_le_prod₀ fun _ hp => (factor_bounds (h _ hp).two_le).1

lemma euler_ge' (x : ℝ) : 1 ≤ euler (primes x) :=
  euler_ge fun _ hp => (in_primes.mp hp).1

lemma euler_part (h : ∀ p ∈ P, Nat.Prime p ∧ x ≤ p ∧ (p:ℝ) ≤ z)
    (hx : 0 < x) (hz : x ≤ z) :
    euler P * euler (primes (x/2)) ≤ euler (primes z) := by
  have hd : Disjoint P (primes (x/2)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    linarith only [hx,(h p hp).2.1,(in_primes.mp hq).2]
  have hs : P ∪ primes (x/2) ⊆ primes z := by
    intro p hp
    rw [in_primes]
    rcases mem_union.mp hp with hp|hp
    · exact ⟨(h p hp).1,(h p hp).2.2⟩
    exact ⟨(in_primes.mp hp).1,by linarith only [hx,hz,(in_primes.mp hp).2]⟩
  rw [euler,euler,euler,← prod_union hd]
  exact prod_le_prod_of_subset_of_one_le₀ hs
    (fun _ hp => zero_le_one.trans (factor_bounds (in_primes.mp (hs hp)).1.two_le).1)
    (fun _ hp _ => (factor_bounds (in_primes.mp hp).1.two_le).1)

lemma even_exp (hx : 0 ≤ x) (hy : x ≤ 1/2) : exp x ≤ 1+2*x := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]

lemma error_data :
    ∃ C : ℝ, 0 < C ∧ ∃ w : ℝ, 2 ≤ w ∧ ∀ x ≥ w, |Mertens.E₃ x| ≤ C/log x := by
  obtain ⟨C,hC,h⟩ := Mertens.E₃.bound.exists_pos
  obtain ⟨w,hw⟩ := eventually_atTop.1 h.bound
  refine ⟨C,hC,max 2 w,le_max_left _ _,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  have ht := hw x h₂
  have hp := log_pos (by linarith : 1 < x)
  simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/log x),mul_one_div] using ht

end
end Linnik2.Acorn

end

/- AcornCompare -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

lemma log_multiplier (hc : 0 < C) (ha : 2*(3*C+2) ≤ a)
    (hab : a ≤ b+1) (hz : a ≤ c) (hu : u ≤ C/b) (hv : -v ≤ C/c) :
    exp (u-v) * (a/b) ≤ 1+2*(3*C+2)/a := by
  have hA : 0 < a := by linarith
  have hB : 0 < b := by linarith
  have hC : 0 < c := by linarith
  have hw : C/b ≤ 2*C/a := by
    rw [div_le_div_iff₀ hB hA]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : a ≤ 2*b) hc.le]
  have he : u-v + 2/a ≤ (3*C+2)/a := by
    have hb := hv.trans (div_le_div_of_nonneg_left hc.le hA hz)
    rw [show (3*C+2)/a = 2*C/a + C/a + 2/a by ring]
    linarith only [hu,hw,hb]
  have hm : a/b ≤ exp (2/a) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ hB,add_mul,one_mul,div_mul_eq_mul_div]
    have hs : 1 ≤ 2*b/a := (le_div_iff₀ hA).mpr (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_left hm (exp_pos (u-v)).le).trans ?_
  rw [← exp_add]
  refine (exp_le_exp.mpr he).trans ((even_exp (by positivity)
    ((div_le_iff₀ hA).mpr (by linarith))).trans_eq ?_)
  ring

lemma log_product (hc : 0 < C) (ha : 2*(3*C+2) ≤ a)
    (hab : a ≤ b+1) (hz : a ≤ c) (hu : u ≤ C/b) (hv : -v ≤ C/c) (g : ℝ) :
    exp (g-v) * c ≤ c/a * (1+2*(3*C+2)/a) * (exp (g-u)*b) := by
  have hA : 0 < a := by linarith
  have hB : 0 < b := by linarith
  have hC : 0 < c := by linarith
  have he := log_multiplier hc ha hab hz hu hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ c/a by positivity)) (by positivity))
  rw [show g-v = (u-v)+(g-u) by ring,exp_add]
  apply le_of_eq
  field_simp

end
end Linnik2.Acorn

end

/- AcornLocal -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

def Local (K w : ℝ) : Prop := ∀ {x z : ℝ}, w ≤ x → x ≤ z →
  ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ x ≤ p ∧ (p:ℝ) ≤ z) →
  euler P ≤ log z / log x * (1+K/log x)

theorem local_product : ∃ K w : ℝ, 1 < K ∧ 2 ≤ w ∧ Local K w := by
  obtain ⟨C,hC,w,hw,h⟩ := error_data
  let A := 2*(3*C+2)
  refine ⟨A,max (2*w) (exp A),by unfold A; linarith,le_max_of_le_left (by linarith),?_⟩
  intro x z hx hz P hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  have hx' : 1 < x/2 := by linarith
  have hx₀ : 0 < x := by linarith
  have hz' : 1 < z := by linarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (euler_ge' (x/2)))
  refine (euler_part hp hx₀ hz).trans ?_
  rw [euler_exact hx',euler_exact hz']
  have hl : A ≤ log x := (exp_le_exp.mp (h₂.trans_eq (exp_log hx₀).symm))
  have hs : log x ≤ log (x/2)+1 := by
    rw [log_div hx₀.ne' (by norm_num)]
    linarith only [log_two_lt_d9]
  exact log_product hC hl hs (log_le_log hx₀ hz)
    (abs_le.mp (h (x/2) (by linarith))).2
    ((neg_le_abs _).trans (h z (by linarith))) _

lemma Local.extend (h : Local K w) (hk : 1 < K)
    (hx : 2 ≤ x) (hxz : x ≤ z) (hp : ∀ p ∈ P, Nat.Prime p ∧ w ≤ p) :
    euler (P.filter (fun p : ℕ => x ≤ (p:ℝ) ∧ (p:ℝ) < z)) ≤ log z / log x * (1+K/log x) := by
  have hl := log_pos (by linarith : 1 < x)
  have hn := hl.trans_le (log_le_log (by linarith : 0 < x) hxz)
  by_cases hz : w ≤ z
  · refine (h (le_max_right x w) (max_le hxz hz) _ ?_).trans ?_
    · intro p hq
      obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hq
      exact ⟨(hp p he).1,max_le h₁ (hp p he).2,h₂.le⟩
    have hs := log_le_log (by linarith : 0 < x) (le_max_left x w)
    have ht := hl.trans_le hs
    have hK : 0 < K := by linarith
    gcongr
  · have he : P.filter (fun p : ℕ => x ≤ (p:ℝ) ∧ (p:ℝ) < z) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hq => hz ((hp _ hq.1).2.trans hq.2.2.le)
    rw [he,euler,prod_empty]
    have hK : 0 < K := by linarith
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hl).mpr (log_le_log (by linarith) hxz))
      (le_add_of_nonneg_right (by positivity))

end
end Linnik2.Acorn

end

/- AcornSuzuki -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

def reciprocal : ArithmeticFunction ℝ := ⟨fun d => 1/(d:ℝ),by simp⟩

def sieve (hy : Squarefree Y) : BoundingSieve where
  support := ∅
  prodPrimes := Y
  prodPrimes_squarefree := hy
  weights := 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := reciprocal
  nu_mult := by
    refine ⟨show 1/(1:ℕ) = (1:ℝ) by norm_num,?_⟩
    intro a b _
    change 1/((a*b:ℕ):ℝ) = 1/(a:ℝ) * (1/(b:ℝ))
    rw [Nat.cast_mul,div_mul_div_comm,one_mul]
  nu_pos_of_prime := by
    intro p hp _
    change (0:ℝ) < 1/p
    exact one_div_pos.mpr (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    change 1/(p:ℝ) < 1
    exact (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_lt)

lemma dimension (hy : Squarefree Y) (h : Local K w) (hk : 1 < K)
    (hp : ∀ p ∈ Y.primeFactors, w ≤ (p:ℝ)) :
    SwitchingPrinciple.HasDimensionOneLocalProductBound (sieve hy) K :=
  fun _ _ hx hz => h.extend hk hx hz (fun p he => ⟨Nat.prime_of_mem_primeFactors he,hp p he⟩)

def tax (Y D : ℕ) : ℝ := ∑ d ∈ Y.divisors, upperRosserWeight Y D d * (1/(d:ℝ))

theorem density (he : 0 < ε) :
    ∃ w z₀ : ℝ, ∀ {Y : ℕ} {z Δ s : ℝ}, Squarefree Y → z₀ ≤ z → 2 ≤ z →
    0 < Δ → (∀ p ∈ Y.primeFactors, w ≤ p ∧ (p:ℝ) ≤ z) →
    s = log Δ / log z → 3/2 ≤ s → s ≤ 3 →
    tax Y (⌊Δ⌋₊+1) * euler Y.primeFactors ≤ 2 * exp eulerMascheroniConstant / s + ε := by
  obtain ⟨K,w,hK,_,h⟩ := local_product
  obtain ⟨z₀,hz⟩ := Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity K ε hK he
  refine ⟨w,z₀,?_⟩
  intro Y z Δ s hy h₀ ht hd hp hs h₁ h₂
  have hj := hz (sieve hy) z Δ s h₀ ht hd
    (dimension hy h hK (fun p e => (hp p e).1)) (fun p e => (hp p e).2) hs h₁ (by linarith)
  simp only [ite_eq_left h₂] at hj
  have hu := zero_lt_one.trans_le (euler_ge (fun _ h => Nat.prime_of_mem_primeFactors h :
    ∀ p ∈ Y.primeFactors, Nat.Prime p))
  refine (mul_le_mul_of_nonneg_right hj hu.le).trans_eq ?_
  rw [mul_assoc]
  have eq : (∏ p ∈ (sieve hy).prodPrimes.primeFactors, (1-(sieve hy).nu p)) *
      euler Y.primeFactors = 1 := by
    change (∏ p ∈ Y.primeFactors, (1-1/(p:ℝ))) * euler Y.primeFactors = 1
    rw [mul_comm,euler,←prod_mul_distrib]
    exact prod_eq_one (fun _ e => (factor_bounds (Nat.prime_of_mem_primeFactors e).two_le).2.2)
  rw [eq,mul_one]

end
end Linnik2.Acorn

end

/- AlderHit -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def Sparse (Y X n : ℕ) : Prop := ∀ d ∈ Y.divisors, d ≤ 5*X → d.primeFactors.card ≤ n

lemma struck (hy : Y ≠ 0) (D : ℕ) (m : ℤ) :
    strike Y D m = ∑ d ∈ (Y.gcd m.natAbs).divisors, upperRosserWeight Y D d := by
  have eq : (Y.gcd m.natAbs).divisors = Y.divisors.filter (· ∣ m.natAbs) := by
    ext d
    rw [Nat.mem_divisors,mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_ne_zero_left hy),and_iff_left hy]
  simp only [strike,mark,eq,sum_filter,mul_ite,mul_one,mul_zero,Int.natCast_dvd]

lemma nohit (hy : Y ≠ 0) (hd : 1 < D) {m : ℤ} (h : Y.Coprime m.natAbs) :
    strike Y D m = 1 := by
  have e : UpperRosserAdmissible D 1 := by
    simp [UpperRosserAdmissible,UpperRosserAdmissibleSet]
  rw [struck hy,h.gcd_eq_one]
  simp [upperRosserWeight,hy,hd,e]

lemma safe (hy : Squarefree Y) (hd : 1 < D) (hv : ∀ p ∈ Y.primeFactors, p < D)
    (m : ℤ) : 0 ≤ strike Y D m := by
  rw [struck hy.ne_zero]
  refine le_trans ?_ (upperRosserWeight_certificate hy hy.ne_zero hd hv _ (Nat.gcd_dvd_left _ _))
  split <;> norm_num

lemma weight_le (Y D d : ℕ) : |upperRosserWeight Y D d| ≤ 1 := by
  unfold upperRosserWeight
  split_ifs <;> norm_num

lemma Sparse.small (h : Sparse Y X n) (hy : Squarefree Y) {m : ℤ} (hm : m ≠ 0)
    (hh : m.natAbs ≤ 5*X) (D : ℕ) : |strike Y D m| ≤ 2^n := by
  have hv := hy.squarefree_of_dvd (Nat.gcd_dvd_left Y m.natAbs)
  have he := h _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left Y m.natAbs,hy.ne_zero⟩)
    ((Nat.gcd_le_right _ (Int.natAbs_pos.mpr hm)).trans hh)
  rw [struck hy.ne_zero,Internal.sum_divisors_eq_sum_primeFactors_powerset hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ _ => weight_le Y D _)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) he

end
end Linnik2.Alder

end

/- AcornMark -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike)
def tick (q n : ℕ) : ℝ := ((n+q-1) % q:ℕ)

lemma wrap (hq : 0 < q) (n : ℕ) :
    tick q (n+1) = if q ∣ n then 0 else tick q n + 1 := by
  let a := (n+q-1) % q
  have ha : a < q := Nat.mod_lt _ hq
  have he : (a+1) % q = n % q := by
    unfold a
    rw [Nat.mod_add_mod,show n+q-1+1 = n+q by omega,Nat.add_mod_right]
  rw [tick,show n+1+q-1 = n+q by omega,Nat.add_mod_right]
  split
  next hd => simp [Nat.mod_eq_zero_of_dvd hd]
  next hd =>
    have hn : a+1 < q := by
      by_contra! h
      rw [show a+1=q by omega,Nat.mod_self] at he
      exact hd (Nat.dvd_of_mod_eq_zero he.symm)
    rw [Nat.mod_eq_of_lt hn] at he
    rw [←he,Nat.cast_add,Nat.cast_one]
    rfl

lemma mark_step (hq : 0 < q) (n : ℕ) :
    mark q (n:ℤ) * q = 1 + (tick q n-tick q (n+1)) := by
  rw [wrap hq,mark]
  simp only [Int.natCast_dvd, Int.natAbs_natCast]
  split
  next hd =>
    have h : (n+q-1) % q = q-1 := by
      rw [show n+q-1=n+(q-1) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,
        Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    rw [tick,h,Nat.cast_sub hq,Nat.cast_one]
    ring
  next => ring

lemma mark_total (hq : 0 < q) (w N : ℕ) :
    (∑ i ∈ range N, mark q (↑(w+i:ℕ))) * q = N + (tick q w - tick q (w+N)) := by
  rw [sum_mul]
  simp_rw [mark_step hq,add_assoc w]
  rw [sum_add_distrib,sum_range_sub' (fun i => tick q (w+i))]
  simp

end
end Linnik2.Acorn

end

/- AcornRound -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike)
lemma mark_exact (h : q ∣ Y) (hy : 0 < Y) :
    (∑ i ∈ range Y, mark q (i:ℤ)) = Y * (1/(q:ℝ)) := by
  have hp := Nat.pos_of_dvd_of_pos h hy
  have ht : tick q Y = tick q 0 := by
    unfold tick
    rw [zero_add,show Y+q-1=Y+(q-1) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,
      Nat.mod_mod]
  have e := mark_total hp 0 Y
  simp only [zero_add,ht,sub_self,add_zero] at e
  rw [mul_one_div,eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')]
  exact e

lemma mark_round (hq : 0 < q) (w N : ℕ) :
    |(∑ i ∈ range N, mark q (↑(w+i:ℕ))) - N * (1/(q:ℝ))| ≤ 1 := by
  have h (n : ℕ) : 0 ≤ tick q n ∧ tick q n ≤ q :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.mod_lt _ hq).le⟩
  have hp : 0 < (q:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,mark_total hq,
      mul_assoc (N:ℝ),one_div,inv_mul_cancel₀ hp.ne',mul_one,abs_le]
  constructor <;> linarith only [(h w).1,(h w).2,(h (w+N)).1,(h (w+N)).2]

lemma strike_total (hy : 0 < Y) (D : ℕ) :
    (∑ i ∈ range Y, strike Y D i) = Y * tax Y D := by
  unfold strike tax
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [←mul_sum,mark_exact (Nat.dvd_of_mem_divisors hd) hy]
  ring

end
end Linnik2.Acorn

end

/- AcornTax -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike ledger)
lemma euler_totient (Y : ℕ) : euler Y.primeFactors * (Y.totient:ℝ) = Y := by
  have ht := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors Y)
  push_cast at ht
  rw [ht,mul_left_comm,euler,←prod_mul_distrib]
  refine (congrArg ((Y:ℝ) * ·) (prod_eq_one ?_)).trans (mul_one _)
  intro p h
  rw [←one_div]
  exact (factor_bounds (Nat.prime_of_mem_primeFactors h).two_le).2.2

lemma tax_min (hy : Squarefree Y) (hd : 1 < D) (hp : ∀ p ∈ Y.primeFactors, p < D) :
    1 ≤ tax Y D * euler Y.primeFactors := by
  have he : (Y.totient:ℝ) ≤ Y * tax Y D := by
    rw [←strike_total (Nat.pos_of_ne_zero hy.ne_zero),Nat.totient_eq_card_coprime]
    rw [← sum_boole]
    refine sum_le_sum fun i _ => ?_
    split
    next h => rw [Alder.nohit hy.ne_zero hd (by simpa using h)]
    next => exact Alder.safe hy hd hp _
  have hu := euler_ge (P:=Y.primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h)
  have hY : 0 < (Y:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy.ne_zero)
  apply le_of_mul_le_mul_left _ hY
  rw [mul_one,← mul_assoc,mul_comm _ (euler _)]
  exact (euler_totient Y).symm.le.trans (mul_le_mul_of_nonneg_left he (by linarith))

lemma ledger_le (hy : Squarefree Y) : ledger Y ≤ euler Y.primeFactors := by
  have he : ledger Y = ∏ p ∈ Y.primeFactors, (1 + 1/(p:ℝ)) := by
    rw [ledger,Internal.sum_divisors_eq_sum_primeFactors_powerset hy,prod_one_add]
    simp only [one_div,prod_inv_distrib,Nat.cast_prod,id_eq]
  rw [he,euler]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have h := (factor_bounds (Nat.prime_of_mem_primeFactors hp).two_le)
  have hn := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ (1:ℝ)/p by positivity)
  linarith only [hn,h.2.2]

lemma tax_positive (hy : Squarefree Y) (hd : 1 < D) (hp : ∀ p ∈ Y.primeFactors, p < D) :
    0 < tax Y D := by
  have he := euler_ge (P:=Y.primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h)
  exact pos_of_mul_pos_left (zero_lt_one.trans_le (tax_min hy hd hp)) (zero_le_one.trans he)

end
end Linnik2.Acorn

end

/- AcornDiff -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike)

def spread (N e : ℕ) (F : ℤ → ℝ) : ℝ := ∑ i ∈ range N, F (↑(e+i:ℕ))

lemma spread_sum (N e : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) (F : ℕ → ℤ → ℝ) :
    spread N e (fun n => ∑ d ∈ A, f d * F d n) =
      ∑ d ∈ A, f d * spread N e (F d) := by
  simp only [spread,mul_sum]
  exact sum_comm

lemma spread_mix (N e : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) (F : ℕ → ℤ → ℝ) (V : ℤ → ℝ) :
    spread N e ((fun n => ∑ d ∈ A, f d * F d n) * V) =
      ∑ d ∈ A, f d * spread N e (F d * V) := by
  simp only [spread,Pi.mul_apply,sum_mul,mul_assoc,mul_sum]
  exact sum_comm

lemma spread_mark (N e : ℕ) (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) :
    |spread N e (mark r * mark q) - (1/(r:ℝ)) * spread N e (mark q)| ≤ 2 := by
  have hm : mark r * mark q = mark (r*q) := funext fun n => (Alder.mark_mul hc.symm n).symm
  have h := mark_round (Nat.mul_pos hr hq) e N
  have g := mark_round hq e N
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl := one_div_le_one_div_of_le zero_lt_one hr'
  rw [one_div_one] at hl
  have hg := mul_le_mul_of_nonneg_left g (show 0 ≤ 1/(r:ℝ) by positivity)
  rw [mul_one] at hg
  have he : 1/(r:ℝ)*(N*(1/(q:ℝ))) = N*(1/((r*q:ℕ):ℝ)) := by
    rw [Nat.cast_mul]
    ring
  rw [hm,spread,spread,abs_le]
  rw [←abs_of_nonneg (by positivity : 0 ≤ 1/(r:ℝ)),←abs_mul] at hg
  rw [mul_sub,he,abs_of_nonneg (by positivity : 0 ≤ 1/(r:ℝ))] at hg
  constructor <;> linarith only [(abs_le.mp hg).1,(abs_le.mp hg).2,(abs_le.mp h).1,(abs_le.mp h).2,hl]

end
end Linnik2.Acorn

end

/- AcornError -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike)

lemma sum_error (A : Finset ℕ) (f g h : ℕ → ℝ) (c : ℝ)
    (hf : ∀ d ∈ A, |f d| ≤ C) (hg : ∀ d ∈ A, |g d - h d * c| ≤ E) :
    |(∑ d ∈ A, f d * g d) - (∑ d ∈ A, f d * h d)*c| ≤ A.card*(C*E) := by
  rw [sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [mul_assoc,←mul_sub,abs_mul]
  exact mul_le_mul (hf d hd) (hg d hd) (abs_nonneg _) ((abs_nonneg _).trans (hf d hd))

lemma spread_strike (N e : ℕ) (hy : Squarefree Y) (hd : 1 < D)
    (hq : 0 < q) (hc : q.Coprime Y) :
    |spread N e (strike Y D * mark q) - tax Y D * spread N e (mark q)| ≤ D*2 := by
  have ht : strike Y D = fun n => ∑ d ∈ Alder.front Y D, Alder.pulse d * mark d n :=
    funext fun n => Alder.rosser_sum hy hd (fun d => mark d n)
  have hs : Alder.front Y D ⊆ range D := fun d h =>
    mem_range.mpr (Alder.length hd
      (hy.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Alder.mem_front.mp h).1)) (Alder.mem_front.mp h).2)
  have hcard := card_le_card hs
  rw [card_range] at hcard
  rw [ht,spread_mix,tax,Alder.rosser_sum hy hd (fun d => 1/(d:ℝ))]
  refine (sum_error _ _ _ _ _ (C:=1) (E:=2) (fun _ _ => (Alder.abs_pulse _).le)
    ?_).trans ?_
  · intro d h
    have hv := (Alder.mem_front.mp h).1
    exact spread_mark N e hq (Nat.pos_of_mem_divisors hv)
      (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hv) hc)
  · rw [one_mul]
    gcongr

end
end Linnik2.Acorn

end

/- AcornBase -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

def batch (B y j : ℕ) := modOf (band B y) (bright _ y j)
def supply (B y k j : ℕ) := numbers (band B y) (Hybrid.rest _ y k j)

lemma batch_free (B y j : ℕ) : Squarefree (batch B y j) := modOf_free _ _

lemma batch_primes (B y j : ℕ) :
    (batch B y j).primeFactors = Hybrid.firstPrimes (band B y) j y := prime_factors _ _

lemma batch_member (hp : p ∈ (batch B y j).primeFactors) :
    p ∈ primes y ∧ exp (log y/2^j) < p := by
  rw [batch_primes] at hp
  exact Hybrid.exterior (fun _ => top _) hp

lemma open_sheet (Z : Band) (hy : 1 ≤ y) (k : ℕ) :
    Hybrid.total Z y k 0 = sheet (partition Z y) (limits k) := by
  refine filter_true_of_mem fun A _ => ?_
  simpa [Hybrid.front] using hy

lemma retained_cost (p₀ : Setting) (hy : 1 ≤ y) (hs : ∀ p, Z.num p ≤ y) (j : ℕ) :
    0.99999 * (∏ p, Z.muler p) ≤
      euler (Hybrid.firstPrimes Z j y) * Hybrid.price Z (Hybrid.rest Z y p₀.width j) := by
  have h₁ := Hybrid.saved Z.law (Hybrid.light20 hs) p₀.pos
  have h₂ := Hybrid.head_mass Z y p₀.width 0 j
  have hp : 0 ≤ Hybrid.price Z (Hybrid.rest Z y p₀.width j) :=
    zero_le_one.trans (mass_lower Z.law (Hybrid.tail_zero Z y _ _))
  have hu : 0 ≤ ∏ p, Z.muler p := prod_nonneg fun p _ => zero_le_one.trans (Z.law.lo p)
  have he : 20/(p₀.width:ℝ) ≤ 0.00001 :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) K_one)
      (Nat.cast_nonneg _)).trans p₀.cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hp)
  rw [←open_sheet Z hy] at h₁
  unfold Hybrid.total mass Shell.diag at h₁
  rw [Hybrid.factored (Nat.zero_le j)] at h₁
  unfold Hybrid.price mass Shell.diag Hybrid.rest
  nlinarith only [h₁,mul_le_mul_of_nonneg_right he hu]

end
end Linnik2.Acorn

end

/- AcornMass -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma retained (p₀ : Setting) (hb : 0 < B) (hy : wheel B ≤ y) (j : ℕ) :
    0.99999 * euler (primes y) ≤
      euler (batch B y j).primeFactors * sizeOfSet (baseSet B y p₀.width j) := by
  rw [batch_primes,Fen.size_base hb,euler_band hb hy]
  have h := retained_cost (Z:=band B y) p₀ ((wheel_pos hb).trans_le hy) (fun _ => top _) j
  rw [mul_left_comm,mul_left_comm (euler _) (residueMass B)]
  exact mul_le_mul_of_nonneg_left h (zero_le_one.trans (residue_ge _))

lemma euler_floor :
    ∀ᶠ y : ℕ in atTop, 0.99999 * exp eulerMascheroniConstant * log y ≤ euler (primes y) := by
  have he : 0 < -log (0.99999) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have h := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  filter_upwards [eventually_gt_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (h.eventually (gt_mem_nhds he))] with y hy hl
  have hx : (1:ℝ) < y := by exact_mod_cast hy
  rw [euler_exact hx]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hx.le)
  rw [← exp_log (by norm_num : (0:ℝ) < 0.99999),←exp_add,exp_le_exp]
  linarith only [show Mertens.E₃ y < -log (0.99999) from hl]

lemma supply_min (B y k j : ℕ) : 1 ≤ sizeOfSet (supply B y k j) := by
  rw [supply,sizeOfSet,←(Fen.numbers_clear _ _).eval,Fen.numbers_price]
  exact mass_lower (band B y).law (Hybrid.tail_zero _ _ _ _)

lemma base_factor (hb : 0 < B) (y k j : ℕ) :
    sizeOfSet (baseSet B y k j) = residueMass B * sizeOfSet (supply B y k j) := by
  rw [Fen.size_base hb,supply,sizeOfSet,←(Fen.numbers_clear _ _).eval,Fen.numbers_price]

end
end Linnik2.Acorn

end

/- AcornPanel -/
section
namespace Linnik2.Acorn
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z H Y D L : ℕ} {A B C E ε : ℝ}
variable {F G V W : ℤ → ℝ} {c : ℤ}

def Panel (n X : ℕ) (F : ℤ → ℝ) : Prop :=
  ∃ (H Y D R S : ℕ) (V : ℤ → ℝ), 1 ≤ H ∧ Alder.Control Y D R S (X+1) n ∧
    (∀ {h : ℤ}, GoodStep X h → High.Admits X h (H*R*S) (H*R) S) ∧
    H*R*S ≤ length X ∧ Birch.Twin X V ∧ Alder.Sparse Y X n ∧ Alder.ledger Y ≤ n+1 ∧
    (∀ {B : ℝ}, Budget X B → Alder.Detached H Y (B^8) V) ∧ F = V*Alder.strike Y D

theorem self_shift (n : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      Panel n X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Alder.gapSum n w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,large] with X hc hX
  rintro T h F ⟨H,Y,D,R,S,V,hH,hy,hg,_,_,_,_,hf,rfl⟩ hh ha ht hm
  exact (hc (V:=V) hH hy (hg ⟨hh,ha⟩) hf ht hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX.pos) (by norm_num)) hC.le)

lemma Panel.short (h : Panel n X F) (hx : Large X) (hb : Budget X B) :
    ShortPoly (length X) (B^10) F := by
  obtain ⟨H,Y,D,R,S,V,_,hy,_,hl,_,_,_,hv,rfl⟩ := h
  obtain ⟨f,rfl,hf,hz⟩ := hv hb
  apply Short_extend _ (by positivity) hl
  rw [← hy.product hz]
  refine ⟨_,rfl,fun _ hq => ?_⟩
  have h₁ := Alder.fit_bounds hf (by positivity) Y R S
  have h₂ := Icc_subset_Icc le_rfl (hl.trans hx.length_le) hq
  exact (Alder.collect_cost hb h₂ (by positivity) (h₁.unit _)).trans_eq (by ring)

end
end Linnik2.Acorn

end

/- AcornBulk -/
section
namespace Linnik2.Acorn
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z H Y D L : ℕ} {A B C E ε : ℝ}
variable {F G V W : ℤ → ℝ} {c : ℤ}

theorem panel_spectrum (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {F : ℤ → ℝ}, Large X → Panel n X F → Spectrum X C F := by
  obtain ⟨C,hC,h⟩ := Birch.twin_spectrum
  obtain ⟨J,_,hj⟩ := budget_exists 1 zero_lt_one
  refine ⟨C*(n+1),by positivity,?_⟩
  rintro X F hx ⟨H,Y,D,R,S,V,_,hy,_,hl,ht,_,hp,hv,rfl⟩
  have hX := hx.lower.trans (hx.lengths.2.1.trans hx.length_le)
  have he : H*D ≤ X := by
    rw [mul_assoc] at hl
    exact (Nat.mul_le_mul_left H hy.room).trans (hl.trans hx.length_le)
  obtain ⟨a,f,ha,hf,hg⟩ := Alder.with_front (h hx ht) (hv (hj X hX)) hy.free hy.pos he
  refine ⟨a,f,ha,?_,hg⟩
  intro q hq
  refine (hf q hq).trans ?_
  gcongr

lemma Panel.bulk (h : Panel n X F) (hx : Large X) (hc : Skew.Band.mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ ((2^n:ℝ)^2 * (160*3^16)) * X * log X^18 := by
  obtain ⟨H,Y,D,R,S,V,_,hy,_,_,hv,hs,_,_,rfl⟩ := h
  have e : realBulk X (trim (V*Alder.strike Y D)) ≤ (2^n:ℝ)^2 * realBulk X (trim V) := by
    rw [realBulk,realBulk,mul_sum]
    refine sum_le_sum fun m hm => ?_
    by_cases hn : m = 0
    · simp [trim,hn]
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    have hu := hs.small hy.free hn (by omega) D
    rw [trim,trim,ite_eq_right hn,ite_eq_right hn,Pi.mul_apply,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2) (sq_nonneg _)
  exact (e.trans (mul_le_mul_of_nonneg_left (hv.diag hx hc) (sq_nonneg _))).trans_eq
    (by ring)

theorem panel_diagonal (n R : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ}, Panel n X F → ShortPoly R D W →
      realBulk X (trim F) + realBulk X W ≤ C * X * log X^18 := by
  refine ⟨(2^n:ℝ)^2*(160*3^16) + 11*(R*D)^2,by positivity,?_⟩
  filter_upwards [large,cheap] with X hx hc
  intro F W hf hw
  rw [add_mul,add_mul]
  exact add_le_add (hf.bulk hx hc) (fixed_diag hw hx)

end
end Linnik2.Acorn

end

/- AcornReady -/
section
namespace Linnik2.Acorn
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z H Y D L : ℕ} {A B C E ε : ℝ}
variable {F G V W : ℤ → ℝ} {c : ℤ}

theorem panel_coefficients (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ F, Panel n X F →
      ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F := by
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/10) (by norm_num)
  refine ⟨D^10,one_le_pow₀ hD,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with X h hx
  intro F hf
  have e := hf.short h (hd X hx)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/10:ℝ)*(↑(10:ℕ):ℝ) = 0.000001 by norm_num] at e
  exact e

theorem panel_polys (n R : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ},
      Panel n X F → ShortPoly R D W → Loose X B F ∧ Loose X B W := by
  obtain ⟨A,hA,ha⟩ := panel_coefficients n
  refine ⟨A+D,le_add_of_le_of_nonneg hA hD,?_⟩
  filter_upwards [ha,long_enough R,large] with X he hl H
  intro F W hf hw
  refine ⟨(he F hf).weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
    (by positivity)),(Short_extend hw hD hl.1).weaken ?_⟩
  exact (le_add_of_nonneg_left (zero_le_one.trans hA)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (by exact_mod_cast H.pos) (by norm_num)))

theorem prepared (n : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (hw' : ∀ x : ℝ, |(w x).re| ≤ 1) (R : ℕ) (D : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {F W : ℤ → ℝ},
      Panel n X F → ShortPoly R D W → 1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      Function.Periodic F (T:ℤ) ∧ Function.Periodic W (T:ℤ) ∧
      Ready w X T F W (C*(X:ℝ)^(0.999999:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := panel_polys n R D (zero_le_one.trans hd)
  obtain ⟨C,hC,hc⟩ := term_cross w hw R D B hr hd hB
  obtain ⟨Y,hY,hy⟩ := self_shift n w hw
  let E := C + Y + (B^2+B^2)
  have hc' : C ≤ E := by unfold E; linarith [sq_nonneg B]
  have hy' : Y ≤ E := by unfold E; linarith [sq_nonneg B]
  have ht' : B^2+B^2 ≤ E := by unfold E; linarith
  have h1 : B^2 ≤ E := (le_add_of_nonneg_right (sq_nonneg B)).trans ht'
  refine ⟨E,hC.trans_le hc',?_⟩
  filter_upwards [hb,hc,hy,large] with X e k y H
  intro T F W hf hw₀ hT hm
  obtain ⟨a,b⟩ := e hf hw₀
  have he (d) (hd' : d ∈ Icc 1 (length X)) := hm d (Icc_subset_Icc le_rfl H.length_le hd')
  refine ⟨Short_period a he,Short_period b he,?_⟩
  rintro h ⟨hh,ha⟩
  obtain ⟨e₁,e₂⟩ := trim_large H.pos H.level hB a b hh ha hw'
  have mul {q : ℝ} (h : q ≤ E) := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (X:ℝ)^(0.999999:ℝ) by positivity)
  exact ⟨(y hf hh ha hT hm).trans (mul hy'),(k a hw₀ hh ha hT hm).trans (mul hc'),
    (k b hw₀ hh ha hT hm).trans (mul hc'),e₁.trans (mul h1),e₂.trans (mul ht')⟩

end
end Linnik2.Acorn

end

/- AcornTilt -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Crown.Mean GridCS
open Skew.Band.Mean (span span_size span_grows diffuse repeated)
open Fen (Weigh tilt tilt_mean weighted tilt_control project_low)
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {c : ℤ}
open GBLin.RowWeight

theorem tilt_project (l : ℕ) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Panel l X F →
        ∃ W : ℤ → ℝ, (∀ (n : ℕ), R ≤ n → Periodic W (wheel n.factorial:ℤ)) ∧
          ∀ b : Walker d X → ℝ, Weigh b → ms X (tilt b (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := panel_spectrum l
  have hm := mass_nonneg hw
  let δ := (ε/3)/(GBLin.RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := panel_diagonal l R D
  obtain ⟨E,hE,h⟩ := prepared l w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  obtain ⟨W,hw',hw₀,hg⟩ := project_low (hc' H hf) hC (Nat.le_succ Y)
  refine ⟨W,hw₀,?_⟩
  intro b hβ
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (tilt_mean H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hf hw') hg hB hβ).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * Skew.Band.Mean.atom (jump d c X) ≤ ε/3 := h₆
  have hh : GBLin.RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  exact (add_le_add (add_le_add hh h₇) ha).trans_eq (by ring)

theorem weighted_test (l : ℕ) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {n : ℕ} {F : ℤ → ℝ}
      {b : Walker d X → ℝ} {g : ZMod X → ℝ} {R : ℝ}, Panel l X F → wheel n.factorial ∣ X → K ≤ n → Weigh b → Centered (wheel n.factorial) g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * weighted b (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := tilt_project l hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := panel_coefficients l
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ n F b g R hF ht hT hβ h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F hF).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (tilt_control hβ (capX_nonneg X hp.le) hf hj (hw' b hβ) hh.le h₁ ht (hw n hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR

end
end Linnik2.Acorn

end

/- AcornSite -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

structure Site (B N y : ℕ) : Prop where
  stage : 0 < B
  input : 1 ≤ N
  low : 2 ≤ y
  full : Skew.Band.Crown.Mean.Large (wheel B*N)
  small : log (wheel B) ≤ 0.000001*log (wheel B*N:ℕ)
  left : 0.25*log (wheel B*N:ℕ) ≤ log y
  right : log y ≤ 0.3*log (wheel B*N:ℕ)

theorem sites (hb : 0 < B) : ∀ᶠ N : ℕ in atTop, Site B N (depthY N) := by
  have hw := wheel_pos hb
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,Fen.depthY_bounds,
    (dilation hw).eventually Skew.Band.Crown.Mean.large,ht.eventually_ge_atTop (1000000*log (wheel B))]
    with N hn hy hX hs
  change 1000000*log (wheel B) ≤ log N at hs
  have hw' := log_natCast_nonneg (wheel B)
  have he : log (wheel B*N:ℕ) = log (wheel B)+log N := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  refine ⟨hb,hn,hy.1,hX,by linarith only [hw',he,hs],by linarith only [hw',he,hs,hy.2.2.2],?_⟩
  have hp := hy.1
  have h := log_le_log (by positivity) hy.2.2.1
  rw [Real.log_rpow (by positivity)] at h
  linarith only [h,he,hw',log_natCast_nonneg N]

lemma Site.covers (h : Site B N y) : wheel B ≤ y := by
  have hp : 0 < (y:ℝ) := by have := h.low; positivity
  have he := (log_le_log_iff (Nat.cast_pos.mpr (wheel_pos h.stage)) hp).mp
    (by linarith only [h.full.log,h.small,h.left])
  exact_mod_cast he

lemma Site.cap (h : Site B N y) : 5*(wheel B*N) ≤ y^5 := by
  have hn := h.full.pos
  have hy := h.low
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_mul,log_mul (by norm_num) (by positivity),Nat.cast_pow,log_pow]
  simp only [Nat.cast_ofNat]
  linarith only [h.full.log,h.left,log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))]

end
end Linnik2.Acorn

end

/- AcornPrice -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma price_arithmetic (ht : 0 < t) (hb : 0.25*t ≤ b) (hc : 0 < C) (he : 0 < E)
    (ha : a*E ≤ 2*C/(0.6242*t/b)+0.00001*C)
    (hm : 0.99999*(0.99999*C*b) ≤ E*x) :
    a*t ≤ 3.2043*x := by
  have hb' : 0 < b := by linarith
  apply le_of_mul_le_mul_right _ he
  calc
    _ = a*E*t := by ring
    _ ≤ (2*C/(0.6242*t/b)+0.00001*C)*t := by gcongr
    _ = C*((2/0.6242)*b+0.00001*t) := by field_simp
    _ ≤ C*(3.2043*0.99999*0.99999*b) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith only [ht,hb]
    _ = 3.2043*(0.99999*(0.99999*C*b)) := by ring
    _ ≤ 3.2043*(E*x) := by gcongr
    _ = _ := by ring

def level (X : ℕ) := ⌊exp (0.6242*log X)⌋₊+1

lemma level_eq (X : ℕ) :
    level X = Skew.Band.ceiling (log X) 0.624195 := by
  unfold level Skew.Band.ceiling Skew.Band.cutoff
  rw [show (0.624195:ℝ)+0.000005=0.6242 by norm_num]

lemma Site.prime_limit (h : Site B N y) (p : ℕ) (hp : p ∈ (batch B y j).primeFactors) :
    p < level (wheel B*N) := by
  have he := (in_primes.mp (batch_member hp).1).2
  refine Nat.lt_succ_of_le (Nat.le_floor (he.trans ?_))
  have hy : 0 < (y:ℝ) := by have := h.low; positivity
  exact (log_le_iff_le_exp hy).mp (by linarith only [h.right,h.full.log])

end
end Linnik2.Acorn

end

/- AcornBill -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

def duty (B N y j : ℕ) := tax (batch B y j) (level (wheel B*N))

lemma Site.big (h : Site B N y) : 1 < level (wheel B*N) := by
  rw [level_eq]
  exact (Skew.Band.ceiling_bounds h.full.log (by norm_num : (0:ℝ) ≤ 0.624195)).1

lemma Site.duty_pos (h : Site B N y) (j : ℕ) : 0 < duty B N y j :=
  tax_positive (batch_free B y j) h.big h.prime_limit

lemma Site.duty_floor (h : Site B N y) (j : ℕ) :
    1 ≤ duty B N y j * euler (batch B y j).primeFactors :=
  tax_min (batch_free B y j) h.big h.prime_limit

lemma boundary (j : ℕ) :
    Tendsto (fun y : ℕ => exp (log y/2^j)) atTop atTop :=
  tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (by positivity))

lemma ratio_bound (j : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ B N, Site B N y →
    duty B N y j * euler (batch B y j).primeFactors ≤
      2*exp eulerMascheroniConstant/(0.6242*log (wheel B*N:ℕ)/log y) +
        0.00001*exp eulerMascheroniConstant := by
  obtain ⟨w,z,hu⟩ := density (by positivity : (0:ℝ) < 0.00001*exp eulerMascheroniConstant)
  filter_upwards [(boundary j).eventually_ge_atTop w,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)] with y hw hz
  intro B N h
  have hy : (2:ℝ) ≤ y := by exact_mod_cast h.low
  have hl := log_pos (by linarith : (1:ℝ) < y)
  refine hu (Δ:=exp (0.6242*log (wheel B*N:ℕ))) (batch_free B y j) hz hy (exp_pos _) ?_ ?_ ?_ ?_
  · intro p hp
    exact ⟨le_trans hw (batch_member hp).2.le,(in_primes.mp (batch_member hp).1).2⟩
  · rw [log_exp]
  · rw [le_div_iff₀ hl]
    linarith only [h.right,h.full.log]
  · rw [div_le_iff₀ hl]
    linarith only [h.left,h.full.log]

theorem log_price (p₀ : Setting) (j : ℕ) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, duty B N (depthY N) j * log (wheel B*N:ℕ) ≤
      3.2043 * sizeOfSet (baseSet B (depthY N) p₀.width j) := by
  filter_upwards [sites hb,Fen.depthY_grows.eventually euler_floor,
    Fen.depthY_grows.eventually (ratio_bound j)] with N h he hu
  have hp := euler_ge (P:=(batch B (depthY N) j).primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  exact price_arithmetic (by linarith only [h.full.log]) h.left (exp_pos _)
    (zero_lt_one.trans_le hp) (hu B N h)
    ((mul_le_mul_of_nonneg_left he (by norm_num)).trans (retained p₀ hb h.covers j))

end
end Linnik2.Acorn

end

/- AcornSparse -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

def depth (j : ℕ) : ℕ := 5*2^j

lemma Site.sparse (h : Site B N y) (j : ℕ) :
    Alder.Sparse (batch B y j) (wheel B*N) (depth j) := by
  intro d hd hs
  have hx : 1 < (y:ℝ) := by exact_mod_cast h.low
  have hl := log_pos hx
  have hm := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (batch_free B y j).ne_zero
  have he : (∑ _p ∈ d.primeFactors, log y/2^j) ≤ ∑ p ∈ d.primeFactors, log p := by
    refine sum_le_sum fun p hp => ?_
    exact ((exp_lt_exp.mp ((batch_member (hm hp)).2.trans_eq
      (exp_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)).symm))).le
  have hn (p : ℕ) (hp : p ∈ d.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hf := (batch_free B y j).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  rw [sum_const,nsmul_eq_mul,←Real.log_prod hn,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hf] at he
  have hu := he.trans (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
    (Nat.cast_le.mpr (hs.trans h.cap)))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,←mul_div_assoc,div_le_iff₀ (by positivity),
    mul_right_comm (5:ℝ)] at hu
  unfold depth
  exact_mod_cast le_of_mul_le_mul_right hu hl

lemma batch_cost (j : ℕ) : ∀ᶠ y : ℕ in atTop, ∀ B,
    euler (batch B y j).primeFactors ≤ 2 * 2^j := by
  filter_upwards [Hybrid.prime_ratio j (by norm_num : (1:ℝ)<2)] with y hy
  intro B
  rw [batch_primes]
  exact hy (band B y) (fun _ => top _)

lemma ledger_bound (j : ℕ) : ∀ᶠ y : ℕ in atTop, ∀ B,
    Alder.ledger (batch B y j) ≤ (depth j:ℝ)+1 := by
  filter_upwards [batch_cost j] with y hy
  intro B
  refine ((ledger_le (batch_free B y j)).trans (hy B)).trans ?_
  unfold depth
  push_cast
  linarith [show (0:ℝ) ≤ 2^j by positivity]

end
end Linnik2.Acorn

end

/- AcornLevels -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Skew.Band.Crown (ceiling ceiling_bounds ceiling_size cutoff smoothLength size)
open Skew.Band.Crown.Mean (Large limit length GoodStep)
variable {h : ℤ}

def block (X : ℕ) := ceiling (log X) 0
def leftWidth (X : ℕ) := ceiling (log X) 0.374495
def rightWidth (X : ℕ) := ceiling (log X) 0.249745
def baseLength (X : ℕ) := block X * block X

lemma block_large (hX : Large X) : 2 ≤ block X := (ceiling_bounds hX.log le_rfl).1

lemma left_large (hX : Large X) : 2 ≤ leftWidth X :=
  (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.374495)).1

lemma right_large (hX : Large X) : 2 ≤ rightWidth X :=
  (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.249745)).1

lemma base_large (hX : Large X) : 1 ≤ baseLength X :=
  Nat.mul_pos (by have := block_large hX;omega) (by have := block_large hX;omega)

lemma block_limit (X : ℕ) : block X ≤ limit X := by
  unfold block limit Skew.Band.Crown.ceiling cutoff
  exact Nat.succ_le_succ (Nat.floor_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg _))))

lemma width_fit (hX : Large X) : level X ≤ leftWidth X * rightWidth X := by
  have hr := (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.374495)).2.1
  have hs := (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.249745)).2.1
  have hd := (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.624195)).2.2
  have hw := mul_le_mul hr.le hs.le (exp_pos _).le (Nat.cast_nonneg _)
  rw [← exp_add,← add_mul] at hw
  rw [level_eq]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hd.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num)
    (log_natCast_nonneg _))).trans hw)

lemma smooth_min (hX : Large X) : exp (0.12498*log X) ≤ (smoothLength X:ℝ) := by
  have he : 1 ≤ exp (0.12498*log X) :=
    one_le_exp_iff.mpr (by have := hX.log;linarith)
  have hw : 2 ≤ exp (0.00001*log X) := by
    linarith only [hX.log,add_one_le_exp (0.00001*log X)]
  have hf := mul_le_mul_of_nonneg_right hw (exp_pos (0.12498*log X)).le
  rw [← exp_add,← add_mul,show (0.00001:ℝ)+0.12498 = 0.12499 by norm_num] at hf
  rw [smoothLength,cutoff,show size Skew.Band.Crown.a = 0.12499 by norm_num [size,Skew.Band.Crown.a] ]
  linarith only [he,hf,Nat.lt_floor_add_one (exp (0.12499*log X))]

end
end Linnik2.Acorn

end

/- AcornSpace -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Skew.Band.Crown (ceiling ceiling_bounds ceiling_size cutoff smoothLength size)
open Skew.Band.Crown.Mean (Large limit length GoodStep)
variable {h : ℤ}

lemma actual_left (hX : Large X) :
    (↑(baseLength X * leftWidth X : ℕ):ℝ) ≤ exp (0.374525*log X) := by
  have hu := (ceiling_bounds hX.log (le_refl (0:ℝ))).2.2
  have hl := (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.374495)).2.2
  rw [baseLength,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul hu hu (by positivity) (exp_pos _).le)
    hl (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

lemma actual_right (hX : Large X) :
    (rightWidth X : ℝ) ≤ exp (0.249755*log X) := by
  rw [show (0.249755:ℝ)=0.249745+0.00001 by norm_num]
  exact (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.249745)).2.2

lemma whole_le (hX : Large X) :
    baseLength X * leftWidth X * rightWidth X ≤ length X := by
  have he := mul_le_mul (actual_left hX) (actual_right hX) (by positivity) (by positivity)
  have hl := (ceiling_bounds hX.log (by norm_num : (0:ℝ) ≤ 0.4993)).2.1.le
  have hh := mul_le_mul hl (smooth_min hX) (by positivity) (by positivity)
  rw [← exp_add] at he hh
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [length,Nat.cast_mul,Nat.cast_mul (limit X)]
  exact he.trans ((exp_le_exp.mpr (by linarith only [hX.log])).trans hh)

lemma base_le (hX : Large X) : baseLength X ≤ length X := by
  have hs := right_large hX
  have hr := left_large hX
  exact (Nat.le_mul_of_pos_right _ (show 0 < leftWidth X by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < rightWidth X by omega)).trans (whole_le hX))

lemma actual_range (hX : Large X) (hh : GoodStep X h) :
    Skew.High.Admits X h (baseLength X * leftWidth X * rightWidth X)
      (baseLength X * leftWidth X) (rightWidth X) := by
  have ha : rightWidth X ≤ leftWidth X := by
    unfold rightWidth leftWidth Skew.Band.Crown.ceiling cutoff
    exact Nat.succ_le_succ (Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg _))))
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr hX.pos
  refine Or.inl (Skew.High.lengths (r:=0.374525) (s:=0.249755)
    hX.pos hh.1 (ha.trans (Nat.le_mul_of_pos_left _ (base_large hX)))
    (by norm_num) (by norm_num : (0:ℝ) ≤ 0.0627) le_rfl ?_ ?_ hh.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · rw [Real.rpow_def_of_pos hp,mul_comm (log X)]
    exact actual_left hX
  · rw [Real.rpow_def_of_pos hp,mul_comm (log X)]
    exact actual_right hX

end
end Linnik2.Acorn

end

/- AcornSeparation -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma supply_off (hq : q ∈ supply B y k j) : q.Coprime (batch B y j) := by
  obtain ⟨A,he,rfl⟩ := mem_image.mp hq
  unfold batch modOf
  let Z := band B y
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun t ht =>
    Z.pair (fun h => ?_)
  have hx := (mem_filter.mp he).2 p hp
  have ht' := (mem_filter.mp ht).2
  exact hx.not_gt (h ▸ ht' : (partition Z y p).val < j)

lemma wheel_off (B y j : ℕ) : Nat.Coprime (wheel B) (batch B y j) := by
  unfold batch modOf
  exact Nat.coprime_prod_right_iff.mpr fun p _ =>
    ((band B y).prime p).coprime_iff_not_dvd.mpr (factor_clear p) |>.symm

lemma base_off (hb : 0 < B) (hq : q ∈ baseSet B y k j) : q.Coprime (batch B y j) := by
  obtain ⟨⟨a,b⟩,e,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb'⟩ := mem_product.mp e
  have h := ((hub_iff (wheel_pos hb)).mp ha).2
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.Coprime.of_dvd_left h (wheel_off B y j),supply_off hb'⟩

lemma box_cut (h : ∀ q ∈ P, Nat.Coprime q Y) :
    ∃ Z : ℕ, Z.Coprime Y ∧ Alder.Cut Z (box P) := by
  refine ⟨∏ q ∈ P, q,Nat.coprime_prod_left_iff.mpr h,?_⟩
  intro m
  refine sum_congr rfl fun q hq => ?_
  exact congrArg ((1:ℝ)*·) (Alder.clipped (dvd_prod_of_mem id hq) m)

end
end Linnik2.Acorn

end

/- AcornPlace -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma Site.widths (h : Site B N y) :
    (wheel B:ℝ)*(y:ℝ)^(0.00001:ℝ) < block (wheel B*N) := by
  have hl := (Skew.Band.Crown.ceiling_bounds h.full.log (le_refl (0:ℝ))).2.1
  have hy : 0 < (y:ℝ) := by have := h.low; positivity
  have hw : 0 < (wheel B:ℝ) := Nat.cast_pos.mpr (wheel_pos h.stage)
  refine lt_trans ?_ hl
  rw [←exp_log hw,Real.rpow_def_of_pos hy,←exp_add,exp_lt_exp]
  linarith only [h.small,h.right,h.full.log]

lemma Site.short_base (h : Site B N y) (hc : (k:ℝ)*carry j ≤ 0.00001) :
    baseSet B y k j ⊆ Ico 1 (block (wheel B*N)) :=
  Fen.base_range h.stage h.low hc h.widths

lemma Site.short_supply (h : Site B N y) (hc : (k:ℝ)*carry j ≤ 0.00001) :
    supply B y k j ⊆ Ico 1 (block (wheel B*N)) := by
  intro q hq
  have hg : 1 ∈ hub (wheel B) := (hub_iff (wheel_pos h.stage)).mpr
    ⟨squarefree_one,one_dvd _⟩
  exact h.short_base hc
    (mem_image.mpr ⟨(1,q),mem_product.mpr ⟨hg,hq⟩,one_mul q⟩)

lemma Site.control (h : Site B N y) (j : ℕ) :
    let X := wheel B*N
    Alder.Control (batch B y j) (level X) (leftWidth X) (rightWidth X) (X+1) (depth j) := by
  intro X
  have hw : leftWidth X * rightWidth X ≤ X := by
    have hu := (whole_le h.full).trans h.full.length_le
    rw [mul_assoc] at hu
    exact (Nat.le_mul_of_pos_left _ (base_large h.full)).trans hu
  have hl := left_large h.full
  have hr := right_large h.full
  refine ⟨batch_free B y j,h.big,width_fit h.full,(by decide : 1≤2).trans hl,(by decide : 1≤2).trans hr,?_,?_⟩
  · intro p hp
    have he := (h.prime_limit p hp).trans_le ((width_fit h.full).trans hw)
    exact Nat.lt_succ_of_le he.le
  · intro d hd hs
    exact h.sparse j _ hd (hs.trans (hw.trans (Nat.le_mul_of_pos_left _ (by decide : 0<5))))

end
end Linnik2.Acorn

end

/- AcornPaint -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

open Skew.Band.Crown.Mean (Large Controlled normalize)
open GBLin.ShiftSel (series)
open Skew (ShortPoly Budget)

lemma detached (hX : Large X) (hs : P ⊆ Ico 1 (block X)) (hc : ∀ q ∈ P, Nat.Coprime q Y)
    (h : Budget X C) :
    Alder.Detached (baseLength X) Y (C^8) (box P * box P) := by
  have hp : Controlled (block X) (box P) := Fen.box_control hs
  obtain ⟨Z,hz,he⟩ := box_cut hc
  exact (he.mul he).detached hz
    (Birch.product_control h (block_large hX) (block_large hX)
      ((base_le hX).trans hX.length_le) hp hp) (by positivity)

lemma divided (hX : Large X) {V : ℤ → ℝ}
    (h : Alder.Detached n Y C V) : Alder.Detached n Y C (normalize X V) := by
  obtain ⟨f,rfl,hf,hz⟩ := h
  refine ⟨fun q => f q / log X,?_,?_,?_⟩
  · funext m
    simp only [Skew.Band.Crown.Mean.normalize,series,sum_div]
    exact sum_congr rfl fun _ _ => by split <;> simp
  · intro q hq
    have h₁ : 1 ≤ log X := by linarith [hX.log]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le h₁)]
    exact (div_le_self (abs_nonneg _) h₁).trans (hf q hq)
  · intro q hq hn
    dsimp only
    rw [hz q hq hn,zero_div]

def paint (B N y k j : ℕ) : ℤ → ℝ :=
  let P := baseSet B y k j
  normalize (wheel B*N) (box P*box P) *
    Alder.strike (batch B y j) (level (wheel B*N))

lemma Site.panel (h : Site B N y) (hc : (k:ℝ)*carry j ≤ 0.00001)
    (hl : Alder.ledger (batch B y j) ≤ (depth j:ℝ)+1) :
    Panel (depth j) (wheel B*N) (paint B N y k j) := by
  have hg := h.short_base hc
  have hp : Controlled (block (wheel B*N)) (box (baseSet B y k j)) := Fen.box_control hg
  refine ⟨_,_,_,_,_,_,base_large h.full,h.control j,fun e => actual_range h.full e,
    whole_le h.full,⟨_,_,_,block_large h.full,block_limit _,base_le h.full,hp,hp,rfl⟩,
    h.sparse j,hl,?_,rfl⟩
  exact fun hb => divided h.full (detached h.full hg (fun _ hq => base_off h.stage hq) hb)

end
end Linnik2.Acorn

end

/- AcornDistribution -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Alder (mark strike)
open GBLin.ShiftSel (series)
open Skew.Band.Crown.Mean (avg_eq)
variable {V : ℤ → ℝ}

lemma spread_bound (N e : ℕ) (hy : Squarefree Y) (hd : 1 < D) (hC : 0 ≤ C)
    (hv : Alder.Detached n Y C V) :
    |spread N e (strike Y D * V) - spread N e V * tax Y D| ≤ n * (C * (D*2)) := by
  obtain ⟨f,rfl,hf,hz⟩ := hv
  have eq : series n f = fun m => ∑ d ∈ Alder.root n Y, f d * mark d m :=
    funext fun m => (Alder.rooted hz m).symm
  have hs : (Alder.root n Y).card ≤ n := by
    have h := card_le_card (show Alder.root n Y ⊆ Icc 1 n from filter_subset _ _)
    simpa using h
  rw [mul_comm (strike _ _) (series _ _),eq,spread_mix,spread_sum]
  refine (sum_error _ _ _ _ _ (C:=C) (E:=D*2) (fun d h => hf d (mem_filter.mp h).1) ?_).trans ?_
  · intro d h
    obtain ⟨he,hg⟩ := mem_filter.mp h
    rw [mul_comm (mark _) (strike _ _),mul_comm _ (tax _ _)]
    exact spread_strike N e hy hd (mem_Icc.mp he).1 hg
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

lemma avg_spread [NeZero N] (e : ℕ) (V : ℤ → ℝ) :
    (𝔼 x : ZMod N, V ((e:ℤ)+x.val)) = spread N e V/N := by
  rw [avg_eq (fun n => V (e+n))]
  simp only [spread,Nat.cast_add]

lemma average_bound [NeZero N] (e : ℕ) (hy : Squarefree Y) (hd : 1 < D) (hC : 0 ≤ C)
    (hv : Alder.Detached n Y C V) (ht : 0 < tax Y D) :
    |(𝔼 x : ZMod N, strike Y D ((e:ℤ)+x.val) * V ((e:ℤ)+x.val) / tax Y D) -
      (𝔼 x : ZMod N, V ((e:ℤ)+x.val))| ≤
      n * (C * (D*2)) / N / tax Y D := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have he := avg_spread (N:=N) e (strike Y D * V)
  simp only [Pi.mul_apply] at he
  rw [← expect_div,he,avg_spread,div_sub' ht.ne',
    mul_comm (tax Y D),div_mul_eq_mul_div,← sub_div,abs_div,abs_div,abs_of_pos ht,abs_of_pos hN]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (spread_bound N e hy hd hC hv) hN.le) ht.le

end
end Linnik2.Acorn

end

/- AcornShrink -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma shrink (hX : 0 < x) (hN : 0 < t) (hw : w*t = x) (hc : 0 < C)
    (ha : 0 < a) (hi : 1 ≤ a*b)
    (hl : u*v ≤ x^(0.6248:ℝ)) (he : 0 < ε)
    (hr : C^8 * 2 * b * w / ε ≤ x^(0.2952:ℝ)) :
    u*((C*x^(0.01:ℝ))^8*(v*2))/t/a ≤ ε := by
  have hw' : 0 < w := pos_of_mul_pos_left (hw.symm ▸ hX) hN.le
  have h : u*((C*x^(0.01:ℝ))^8*(v*2)) ≤ C^8*2*x^(0.7048:ℝ) := by
    rw [mul_pow,←rpow_mul_natCast hX.le,
      show (0.01:ℝ)*(↑(8:ℕ):ℝ)=0.08 by norm_num]
    rw [show (0.7048:ℝ)=0.6248+0.08 by norm_num,rpow_add hX]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl (rpow_nonneg hX.le _)) (by positivity))
    exact le_of_eq (by ring)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hN.le) ha.le).trans ?_
  refine le_trans (b:=C^8*2*x^(0.7048:ℝ)/t*b) ?_ ?_
  · rw [div_eq_mul_one_div _ a]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mpr (by rw [mul_comm]; exact hi)) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ hw'
  have hn := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hr)
    (show 0 ≤ x^(0.7048:ℝ) by positivity)
  calc
    _ = C^8*2*b*w*x^(0.7048:ℝ) := by ring
    _ ≤ x^(0.2952:ℝ)*ε*x^(0.7048:ℝ) := hn
    _ = _ := by
      rw [mul_right_comm,←rpow_add hX,show (0.2952:ℝ)+0.7048=1 by norm_num,rpow_one,←hw]
      ring

end
end Linnik2.Acorn

end

/- AcornResidual -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

lemma products (hX : Skew.Band.Crown.Mean.Large X) :
    (baseLength X:ℝ)*(level X:ℝ) ≤ (X:ℝ)^(0.6248:ℝ) := by
  have hl := whole_le hX
  rw [mul_assoc] at hl
  rw [←Nat.cast_mul]
  exact (Nat.cast_le.mpr ((Nat.mul_le_mul_left _ (width_fit hX)).trans hl)).trans hX.level

def parcel (B N y k j : ℕ) (m : ℤ) : ℝ :=
  Alder.strike (batch B y j) (level (wheel B*N)) m * box (supply B y k j) m ^ 2 /
    duty B N y j

theorem shift_cost (hb : 0 < B) (hk : (k:ℝ)*carry j ≤ 0.00001) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (e : ℕ),
      |(𝔼 x : ZMod N, parcel B N (depthY N) k j ((e:ℤ)+x.val)) -
       (𝔼 x : ZMod N, box (supply B (depthY N) k j) ((e:ℤ)+x.val)^2)| ≤ ε := by
  obtain ⟨C,hC,h⟩ := Skew.budget_exists 0.01 (by norm_num)
  have hp := zero_lt_one.trans_le hC
  let w := wheel B
  have hw : 0 < w := wheel_pos hb
  let b : ℝ := 2*2^j
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.2952)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (dilation hw))
  filter_upwards [sites hb,Fen.depthY_grows.eventually (batch_cost j),
    ht.eventually_ge_atTop (C^8*2*b*w/ε)] with N hf hb' hr
  intro _ e
  let X := wheel B*N
  let y := depthY N
  have hX : 2 ≤ X := hf.full.lower.trans (hf.full.lengths.2.1.trans hf.full.length_le)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hf.input
  have hC' := h X hX
  have ha := hf.duty_pos j
  have hu : 1 ≤ duty B N y j * b :=
    (hf.duty_floor j).trans (mul_le_mul_of_nonneg_left (hb' B) ha.le)
  have hz := detached hf.full (hf.short_supply hk) (fun _ hq => supply_off hq) hC'
  have hh := average_bound (N:=N) e (batch_free B y j) hf.big (by positivity) hz ha
  simp only [Pi.mul_apply,←sq] at hh
  exact hh.trans (shrink (x:=(X:ℝ)) (w:=(w:ℝ)) (by positivity) hN
    (by rw [← Nat.cast_mul]) hp ha hu (products hf.full) he hr)

end
end Linnik2.Acorn

end

/- AcornMean -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

open Skew.Band.Mean (Large large limit)

lemma Site.compare (h : Site B N y) (hN : Large N) : block (wheel B*N) ≤ limit N := by
  have hw := wheel_pos h.stage
  have hn := h.input
  have he : log (wheel B*N:ℕ) = log (wheel B) + log N := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hx := (Skew.Band.Crown.ceiling_bounds h.full.log (le_refl (0:ℝ))).2.2
  have hl := (Skew.Band.ceiling_bounds hN.log (by norm_num : (0:ℝ) ≤ 0.4748)).2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact hx.trans ((exp_le_exp.mpr (by linarith only [h.small,h.full.log,he])).trans hl.le)

lemma Site.low_limit (h : Site B N y) : y ≤ limit (wheel B*N) := by
  have hy : 0 < (y:ℝ) := by have := h.low; positivity
  have hl := (Skew.Band.ceiling_bounds h.full.log (by norm_num : (0:ℝ) ≤ 0.4748)).2.1
  exact Nat.cast_le (α:=ℝ) |>.mp (((log_le_iff_le_exp hy).mp
    (by linarith only [h.right,h.full.log])).trans hl.le)

theorem parcel_mean (hb : 0 < B) (hk : (k:ℝ)*carry j ≤ 0.00001) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (e : ℕ),
      |(𝔼 x : ZMod N, parcel B N (depthY N) k j ((e:ℤ)+x.val)) -
       sizeOfSet (supply B (depthY N) k j)| ≤ ε := by
  have ht : 0 < ε/2 := by positivity
  filter_upwards [sites hb,large,shift_cost hb hk ht,Fen.translated_mean ht] with N h hN hc hr
  intro _ e
  have hg : supply B (depthY N) k j ⊆ Icc 1 (limit N) := fun _ hq =>
    mem_Icc.mpr ⟨(mem_Ico.mp (h.short_supply hk hq)).1,
      (mem_Ico.mp (h.short_supply hk hq)).2.le.trans (h.compare hN)⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (hc e) (hr _ hg e)).trans_eq (by ring))

end
end Linnik2.Acorn

end

/- AcornTranslate -/
section
namespace Linnik2.Acorn
open Finset Real Filter Sieve.Shell MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped Topology BigOperators Classical
noncomputable section
variable {X N Y D n p q r s j k y B : ℕ} {A U P Q : Finset ℕ}
variable {a b c t x z u v w C E K ε δ : ℝ}

open Sieve Sieve.Shell.Bins Wheel Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Fen (baseSet sizeOfSet numbers bright depthY)
variable {Z : Band} {p₀ : Setting}

open Skew.UnitHeight (wave_factors)

lemma parcel_translate (B N y k j r : ℕ) : ∃ e : ℕ, ∀ n : ℕ,
    parcel B N y k j (r+wheel B*n:ℕ) = parcel B N y k j ((e:ℤ)+n) := by
  let Z := band B y
  have hw : Nat.Coprime (wheel B) (modOf Z univ) :=
    Nat.coprime_prod_right_iff.mpr fun p _ =>
      ((Z.prime p).coprime_iff_not_dvd.mpr (factor_clear p)).symm
  obtain ⟨e,he⟩ := Fen.inverse_exists hw (modOf_pos ..) r
  refine ⟨e,fun n => ?_⟩
  have h : r+wheel B*n ≡ wheel B*(e+n) [MOD modOf Z univ] := by
    rw [mul_add]
    exact he.symm.add_right _
  have eq (p : ℕ) (hp : p ∣ modOf Z univ) : p ∣ r+wheel B*n ↔ p ∣ e+n :=
    (h.dvd_iff hp).trans ⟨(hw.symm.of_dvd_left hp).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩
  rw [← Nat.cast_add]
  have hs : Alder.strike (batch B y j) (level (wheel B*N)) (r+wheel B*n:ℕ) =
      Alder.strike (batch B y j) (level (wheel B*N)) (e+n:ℕ) := by
    apply sum_congr rfl
    intro d hd
    have hb : batch B y j ∣ modOf Z univ :=
      prod_dvd_prod_of_subset _ _ _ (subset_univ (bright Z y j))
    have hx := eq d ((Nat.dvd_of_mem_divisors hd).trans hb)
    simp only [Alder.mark,Int.natCast_dvd,Int.natAbs_natCast,hx]
  have hb : box (supply B y k j) (r+wheel B*n:ℕ) = box (supply B y k j) (e+n:ℕ) := by
    unfold Half.box Skew.UnitHeight.pulse supply
    apply sum_congr rfl
    intro q hq
    have hfree := Fen.numbers_clear _ _ q hq
    rw [wave_factors hfree,wave_factors hfree]
    simp only [Int.natAbs_natCast]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hx := eq p ((Nat.dvd_of_mem_primeFactors hp).trans (Fen.num_dvd hq))
    simp only [GBLin.ShiftDisp.aloc,hx]
  rw [parcel,parcel,hs,hb]

end
end Linnik2.Acorn

end

/- AcornWeight -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

def rich (B N y K j : ℕ) (x : ZMod (wheel B*N)) :=
  Alder.strike (batch B y j) (level (wheel B*N)) x.val * box (baseSet B y K j) x.val ^ 2 /
    duty B N y j / sizeOfSet (baseSet B y K j)

def broad (p₀ : Setting) (j : ℕ) : Stream :=
  fun n N => rich n.factorial N (depthY N) p₀.width j

lemma base_min (hb : 0 < B) (y K j : ℕ) :
    1 ≤ sizeOfSet (baseSet B y K j) := by
  rw [base_factor hb]
  exact one_le_mul_of_one_le_of_one_le (residue_ge B) (supply_min B y K j)

lemma Site.rich_nn (h : Site B N y) (K j : ℕ) (x : ZMod (wheel B*N)) :
    0 ≤ rich B N y K j x :=
  div_nonneg (div_nonneg (mul_nonneg
    (Alder.safe (batch_free B y j) h.big h.prime_limit _) (sq_nonneg _)) (h.duty_pos j).le)
    (zero_le_one.trans (base_min h.stage _ _ _))

lemma rich_class (hb : 0 < B) [NeZero N] {r : ℕ} (hr : r < wheel B) (y K j : ℕ)
    (x : ZMod N) :
    rich B N y K j (embed (wheel B) r x) =
      Full.scale B r * (parcel B N y K j (r+wheel B*x.val:ℕ) / sizeOfSet (supply B y K j)) := by
  rw [rich,embed_id hr,Fen.box_base hb,Pi.mul_apply,base_factor hb,parcel]
  have he : box (hub (wheel B)) (r+wheel B*x.val:ℕ) = Full.scale B r := by
    rw [Half.box,hub_value hb]
    simp [Full.scale]
  rw [he,Full.scale]
  split
  · have hh := zero_lt_one.trans_le (residue_ge B)
    change _ * (residueMass B * box (supply B y K j) _ )^2 / _ / _ = _
    field_simp
  · simp

end
end Linnik2.Acorn

end

/- AcornPrime -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

lemma Site.block_low (h : Site B N y) : block (wheel B*N) ≤ y := by
  have he := (Skew.Band.Crown.ceiling_bounds h.full.log (le_refl (0:ℝ))).2.2
  apply Nat.cast_le (α:=ℝ) |>.mp
  have hp : 0 < (y:ℝ) := by have := h.low; positivity
  exact he.trans ((exp_le_exp.mpr (by linarith only [h.full.log,h.left])).trans_eq (exp_log hp))

lemma Site.hit_prime (h : Site B N y) (hp : Nat.Prime p)
    (hl : limit (wheel B*N) < p) (j : ℕ) :
    Alder.strike (batch B y j) (level (wheel B*N)) (p:ℤ) = 1 := by
  apply Alder.nohit (batch_free _ _ _).ne_zero h.big
  rw [Int.natAbs_natCast,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro hd
  have he := batch_member (Nat.mem_primeFactors.mpr ⟨hp,hd,(batch_free B y j).ne_zero⟩)
  exact (h.low_limit.trans_lt hl).not_ge (Nat.cast_le.mp (in_primes.mp he.1).2)

lemma Site.prime_weight [NeZero N] (h : Site B N y) (hc : (K:ℝ)*carry j ≤ 0.00001)
    (hp : duty B N y j * log (wheel B*N:ℕ) ≤ 3.2043 * sizeOfSet (baseSet B y K j))
    (x : ZMod (wheel B*N)) :
    Half.P (wheel B*N) x ≤ 3.2043 * rich B N y K j x := by
  let : NeZero (wheel B*N) := ⟨(show 0 < wheel B*N from h.full.pos).ne'⟩
  rw [Half.P,Full.prime]
  split
  next hx =>
    have hs := (h.short_base hc).trans
      (Ico_subset_Ico_right ((h.block_low.trans h.low_limit).trans hx.2.le))
    have he : box (baseSet B y K j) (x.val:ℤ) = sizeOfSet (baseSet B y K j) :=
      pulse_prime hx.1 hs _
    refine (log_le_log (Nat.cast_pos.mpr hx.1.pos) (Nat.cast_le.mpr x.val_lt.le)).trans ?_
    have hu := h.duty_pos j
    rw [rich,h.hit_prime hx.1 hx.2,one_mul,he,div_right_comm,sq,mul_self_div_self,
      ←mul_div_assoc,le_div_iff₀ hu,mul_comm]
    exact hp
  exact mul_nonneg (by norm_num) (h.rich_nn K j x)

lemma prime_dom (p₀ : Setting) (hc : (p₀.width:ℝ)*carry j ≤ 0.00001) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      Half.P (wheel n.factorial*N) x ≤ 3.2043 * broad p₀ j n N x := by
  have hb := Nat.factorial_pos n
  filter_upwards [sites hb,log_price p₀ j hb] with N h hp
  intro _ x
  exact h.prime_weight hc hp x

end
end Linnik2.Acorn

end

/- AcornClass -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

open Model
open Fen (scalar_expect)
lemma class_mean [NeZero (wheel B)] (hb : 0 < B) (hc : (K:ℝ)*carry j ≤ 0.00001) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ {C : ℝ} {f : ZMod (wheel B*N) → ℝ},
      Invariant (wheel B) f → 0 ≤ C → (∀ x, |f x| ≤ C) →
      |Model.pair (rich B N (depthY N) K j-omegaW B) f| ≤ ε*C := by
  filter_upwards [parcel_mean hb hc he] with N ht
  intro _ C f hi _ hF
  let y := depthY N
  rw [Model.pair,classes_avg]
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 r : Fin (wheel B), Full.scale B r.val * (ε*C) := by
      refine expect_le_expect fun r _ => ?_
      obtain ⟨e,he'⟩ := parcel_translate B N y K j r.val
      have hu (x : ZMod N) : f (embed (wheel B) r.val x) = f r.val := by
        rw [embed,Nat.cast_add,Nat.cast_mul,hi]
      have h0 := supply_min B y K j
      have h₁ := ht e
      have e₁ := scalar_expect (b:=fun x : ZMod N => parcel B N y K j ((e:ℤ)+x.val))
        (scale_nn B r.val) h0 he h₁ (hF r.val)
      refine le_of_eq_of_le (congrArg abs (expect_congr rfl fun x _ => ?_)) e₁
      rw [hu,Pi.sub_apply,rich_class hb r.isLt,omegaW,lift_embed _ r.isLt]
      rw [he' x.val]
    _ = _ := by rw [←expect_mul,mean_scale hb,one_mul]

lemma mass_bound (p₀ : Setting) (hc : (p₀.width:ℝ)*carry j ≤ 0.00001) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (broad p₀ j n N-omegaW n.factorial) ≤ 3 := by
  have hb := Nat.factorial_pos n
  let : NeZero (wheel n.factorial) := ⟨(wheel_pos hb).ne'⟩
  filter_upwards [class_mean hb hc zero_lt_one,sites hb] with N hm h
  intro _
  have hh := hm (f:=fun _ => 1) (fun _ _ => rfl) zero_le_one (fun _ => abs_one.le)
  simp only [Model.pair,Pi.sub_apply,mul_one,expect_sub_distrib,wheel_mean hb] at hh
  have h₁ : (𝔼 x, (broad p₀ j n N x + omegaW n.factorial x)) ≤ 3 := by
    rw [expect_add_distrib,wheel_mean hb,broad]
    linarith only [(abs_le.mp hh).2]
  refine le_trans (expect_le_expect fun x _ => ?_) h₁
  have h₂ : 0 ≤ omegaW n.factorial x := scale_nn _ _
  have h₃ : 0 ≤ broad p₀ j n N x := h.rich_nn _ _ _
  exact (abs_sub (broad p₀ j n N x) (omegaW n.factorial x)).trans_eq (by rw [abs_of_nonneg h₃,abs_of_nonneg h₂])

end
end Linnik2.Acorn

end

/- AcornMeasure -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

def loss (j : ℕ) : ℝ := 3.2043 * (2 * 2^j)^2
lemma loss_pos (j : ℕ) : 0 < loss j := by unfold loss; positivity

lemma Site.inverse_duty (h : Site B N y) (hc : euler (batch B y j).primeFactors ≤ 2*2^j) :
    1 ≤ duty B N y j * (2*2^j) :=
  (h.duty_floor j).trans (mul_le_mul_of_nonneg_left hc (h.duty_pos j).le)

lemma loss_ratio {T F a : ℝ} (ha : 0 < a) (hf : 0 < F)
    (hc : a*T ≤ 3.2043*F) (h₁ : 1 ≤ a*(2*2^j)) :
    T / (a*F) ≤ loss j := by
  rw [div_le_iff₀ (by positivity : 0 < a*F)]
  have hn := one_le_pow₀ h₁ (n:=2)
  apply le_of_mul_le_mul_left _ ha
  refine hc.trans ?_
  exact (le_mul_of_one_le_right (show 0 ≤ 3.2043*F by positivity) hn).trans_eq
    (by unfold loss;ring)

lemma Site.normalized_bound [NeZero (wheel B*N)] (h : Site B N y) (hc : euler (batch B y j).primeFactors ≤ 2*2^j)
    (hv : duty B N y j * log (wheel B*N:ℕ) ≤ 3.2043 * sizeOfSet (baseSet B y K j))
    {g : ZMod (wheel B*N) → ℝ}
    (ht : |𝔼 x, paint B N y K j x.val * g x| ≤ ε) :
    |Model.pair (rich B N y K j) g| ≤ loss j * ε := by
  have hl : 0 < log (wheel B*N:ℕ) := by linarith only [h.full.log]
  have hh := zero_lt_one.trans_le (base_min h.stage y K j)
  have ha := h.duty_pos j
  have he : Model.pair (rich B N y K j) g =
      log (wheel B*N:ℕ) / (duty B N y j * sizeOfSet (baseSet B y K j)) *
        (𝔼 x, paint B N y K j x.val * g x) := by
    rw [Model.pair,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    simp only [rich,paint,Skew.Band.Crown.Mean.normalize,Pi.mul_apply]
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hl (mul_pos ha hh))]
  exact mul_le_mul (loss_ratio ha hh hv (h.inverse_duty hc)) ht (abs_nonneg _) (loss_pos _).le

end
end Linnik2.Acorn

end

/- AcornLinear -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

open Fen (weighted_center weighted_inv weighted_bound decomposition centered_abs omega_inv)
theorem positive_linear (p₀ : Setting) (hj : (p₀.width:ℝ)*carry j ≤ 0.00001)
    (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ {b : Walker d (wheel n.factorial*N) → ℝ} {g : Dom n N → ℝ} {C : ℝ},
      Weigh b → 0 ≤ C → (∀ x, |g x| ≤ C) →
      |Model.pair (broad p₀ j n N - omegaW n.factorial)
        (weighted b (jump d c (wheel n.factorial*N)) g)| ≤ ε*C := by
  let t := 2*loss j+1
  have ht' : 0 < t := by unfold t; have := loss_pos j; positivity
  have hδ : 0 < ε/t := by positivity
  obtain ⟨L,hL⟩ := weighted_test (depth j) hd hc hδ
  filter_upwards [eventually_ge_atTop L] with n hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel n.factorial) := ⟨hw.ne'⟩
  filter_upwards [sites hb,log_price p₀ j hb,Fen.depthY_grows.eventually (batch_cost j),
    Fen.depthY_grows.eventually (ledger_bound j),class_mean hb hj hδ,(dilation hw).eventually hL,
    (dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hf hv hb' hq ht hl hs
  intro _ b g C hβ hC hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let a := jump d c (wheel n.factorial*N)
  let T := wheel n.factorial
  have e := hf.panel hj (hq n.factorial)
  have h₁ := hl e (dvd_mul_right _ _) hn hβ (delta_center T g) (by positivity)
    (centered_abs T hg)
  have h₂ := hf.normalized_bound (hb' _) hv h₁
  have h₃ := ht (weighted_inv (a:=a) (b:=b) (average_inv T g)) hC
    (weighted_bound a hβ (class_le T hg))
  have h₄ : Model.pair (omegaW n.factorial) (weighted b a (Half.delta T g)) = 0 :=
    center_cancel omega_inv (weighted_center (delta_center T g))
  rw [decomposition _ _ _ _ T,Model.pair_sub,h₄,sub_zero]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans ?_)
  have e' : (ε/t)*t = ε := div_mul_cancel₀ _ ht'.ne'
  exact le_of_eq (by
    calc
      _ = ε/t*t*C := by unfold t; ring
      _ = _ := by rw [e'])

end
end Linnik2.Acorn

end

/- AcornStride -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

open Model
open Skew Skew.UnitHeight Skew.Band.Mean
open Fen (drift_bound mask_bound)

theorem shifted (p₀ : Setting) (hj : (p₀.width:ℝ)*carry j ≤ 0.00001)
    (hd : 0 < d) (hh : 0 < h) (hk : 20 ≤ k) (hT : 0 < T) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ g ∈ Cube (Dom n N) D, ∀ v ∈ Cube (Dom n N) 1, Invariant T v →
      |Model.pair (broad p₀ j n N - omegaW n.factorial)
        (shift (ray _ d h) (v*strideTest _ d k h g))| ≤ ε := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  have hδ : 0 < ε / (T*2*D) := by positivity
  filter_upwards [positive_linear p₀ hj hd h₀ hδ] with n hn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hS
  intro _ g hg v hv hi
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  rw [strideTest,strides_twenty hk]
  refine drift_bound _ _ hi (cube.mp hv) (strides_bound _ _ _ (cube.mp hg)) ?_
  intro u hu h₁ f h₂
  refine (mask_bound hT hu h₁ hD.le h₂ (fun b hb _ hf => hN hb hD.le hf)).trans_eq ?_
  field_simp

end
end Linnik2.Acorn

end

/- AcornCost -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew.Band.Mean (limit Large span span_grows jump Walker Centered pulse_prime)
open Fen (numbers kept rightSet baseSet joined Separate Clear sizeOfSet depthY Weigh weighted slim)
open GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B Q : ℕ} {t u v C D Y ε : ℝ} {A P : Finset ℕ}
variable {c : ℤ} {p₀ : Setting}

open Words

lemma fee_cover (j : ℕ) : (2:ℝ)^depth j*(2*2^j) ≤ Setting.fee j := by
  have hj : j+1 ≤ depth j := by
    unfold depth
    have := Nat.lt_two_pow_self (n:=j)
    omega
  have hn : (2:ℝ)^depth j ≤ exp (40*j+(depth j:ℝ)) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (depth j)).trans ?_
    rw [←exp_nat_mul,mul_one,exp_le_exp]
    exact le_add_of_nonneg_left (by positivity)
  rw [mul_comm (2:ℝ) (2^j),←pow_succ]
  exact (mul_le_mul hn ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans hn)
    (by positivity) (exp_pos _).le).trans_eq (sq _).symm

lemma Site.charge (h : Site B N y) (hc : euler (batch B y j).primeFactors ≤ 2*2^j)
    (hm : 0 < m) (hx : m ≤ wheel B*N) :
    Alder.strike (batch B y j) (level (wheel B*N)) (m:ℤ) / duty B N y j ≤ Setting.fee j := by
  have he := (h.sparse j).small (batch_free B y j) (Int.natCast_ne_zero.mpr hm.ne')
    (by rw [Int.natAbs_natCast];omega) (level (wheel B*N))
  have hp := h.duty_pos j
  rw [div_eq_mul_one_div]
  exact (mul_le_mul ((le_abs_self _).trans he)
    ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h.inverse_duty hc)) (by positivity)
    (by positivity)).trans (fee_cover j)

lemma Site.parcel_cost (h : Site B N y) (hc : euler (batch B y j).primeFactors ≤ 2*2^j)
    {x : ZMod N} {r : ℕ} (h₀ : 0 < r+wheel B*x.val)
    (he : r+wheel B*x.val ≤ wheel B*N) (K : ℕ) :
    parcel B N y K j (r+wheel B*x.val:ℕ) / sizeOfSet (supply B y K j) ≤
      Setting.fee j * lattice B y (Hybrid.rest _ y K j) N r x := by
  have hx := h.charge hc h₀ he
  have hu : sizeOfSet (supply B y K j) = Hybrid.price (band B y) (Hybrid.rest _ y K j) := by
    rw [sizeOfSet,supply,←(Fen.numbers_clear _ _).eval,Fen.numbers_price]
  have hh := supply_min B y K j
  rw [parcel,Words.lattice,Band.layer,Shell.squareWeight,Fen.price_column]
  rw [mul_div_right_comm, mul_div_assoc]
  rw [←show sizeOfSet (supply B y K j) = Shell.mass _ _ _ from hu]
  exact mul_le_mul_of_nonneg_right hx (div_nonneg (sq_nonneg _) (zero_le_one.trans hh))

end
end Linnik2.Acorn

end

/- AcornNet -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Words Model
open Fen (depthY slim ready_tail)

lemma dominated (p₀ : Setting) (j n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      broad p₀ j n N x ≤ Setting.fee j * slim p₀ j n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  filter_upwards [sites hb,Fen.depthY_grows.eventually (batch_cost j)] with N hf hp
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := depthY N
  change rich B N y p₀.width j (embed (wheel B) r.val t) ≤
    Setting.fee j * rebase B (lattice B y (Hybrid.rest _ y p₀.width j) N) (embed (wheel B) r.val t)
  rw [rich_class hb r.isLt,rebase,lift_embed _ r.isLt,mul_left_comm (Setting.fee j)]
  by_cases h₀ : 0 < r.val+wheel B*t.val
  · have e := (embed (wheel B) r.val t).val_lt
    rw [embed_id r.isLt] at e
    exact mul_le_mul_of_nonneg_left (hf.parcel_cost (hp B) h₀ e.le _) (scale_nn _ _)
  have hr : r.val = 0 := by omega
  have hu : ¬(wheel B).Coprime r.val := by
    rw [hr,Nat.coprime_zero_right]
    have := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) hb.ne')
    unfold wheel B
    omega
  rw [Full.scale,ite_eq_right hu,zero_mul,zero_mul]

structure Net where
  seed : Setting
  idx : ℕ
  cheap : (seed.width:ℝ)*carry idx ≤ 0.00001
  two : Serves (Bool × Unit) (slim seed idx)
  four : Serves (Bool × (Bool × Unit)) (slim seed idx)

lemma choose_net : Nonempty Net := by
  obtain ⟨p⟩ := choose_setting
  have ha := (Hybrid.carry_limit p.width).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.00001))
  obtain ⟨j,he,⟨_,h₂⟩,_,h₄⟩ := (ha.and ((ready_tail p (Bool × Unit)).and
    (ready_tail p (Bool × (Bool × Unit))))).exists
  exact ⟨p,j,he,h₂,h₄⟩

namespace Net
variable (p : Net)

abbrev wide := broad p.seed p.idx
abbrev narrow := slim p.seed p.idx

theorem prime_dom (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      Half.P (wheel n.factorial*N) x ≤ 3.2043 * p.wide n N x :=
  Acorn.prime_dom _ p.cheap n

theorem budget :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (p.wide n N-omegaW n.factorial) ≤ 3 :=
  Eventually.of_forall (mass_bound _ p.cheap)

theorem ample :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x : Dom n N,
      |p.wide n N x-omegaW n.factorial x| ≤
        (1+Setting.fee p.idx)*(p.narrow n N x+omegaW n.factorial x) := by
  filter_upwards [p.two.nn] with n hn
  filter_upwards [hn,dominated p.seed p.idx n,sites (Nat.factorial_pos n)] with N h₁ h₂ hf
  intro _ x
  have hp : 0 ≤ omegaW n.factorial x := scale_nn ..
  have hw : 0 ≤ p.wide n N x := hf.rich_nn _ _ _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hw,abs_of_nonneg hp]
  unfold wide narrow
  linarith only [h₂ x,h₁ x,mul_nonneg (Setting.fee_pos p.idx).le hp]

end Net

end
end Linnik2.Acorn

end

/- AcornExchange -/
section
namespace Linnik2.Acorn
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Linnik2.Model
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem Net.exchange (p : Net) [Nonempty I] (hA : Serves (Bool × I) p.narrow) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : 2*exponent (Vertex Unit) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
      |Model.pair (p.wide n N-omegaW n.factorial) (shift (ray _ d h) (χ*weave d a u))| ≤ ε := by
  obtain ⟨δ,hδ,_,hprice⟩ := tiny_continuous
    (f:=fun t => Real.sqrt (4*(Setting.fee p.idx*(t+t))) + Real.sqrt (4*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨D,hD,h₀⟩ := project_mask hd hk hd hh hδ k
  obtain ⟨r,hr⟩ := h₀.exists
  have hR : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hr,p.budget,hA.error hd hk hδ hR h,
    Acorn.shifted p.seed p.cheap hd hh (Fen.twenty hu) (wheel_pos (Nat.factorial_pos r)) hD (half_pos he),eventually_ge_atTop h,eventually_ge_atTop r]
      with n hn hm ha hb hl hrn
  filter_upwards [hn,hm,ha,hb,dominated p.seed p.idx n,sites (Nat.factorial_pos n),(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hM hQ hT hW hZ hS
  intro _ a ha' hc u hc' χ hχ hi
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨g,hg,v,hv,hv',he'⟩ := hN a ha' hc u hc' χ hχ hi
  have hf : Layered I d k n 1 (χ*weave d a u) := ⟨_,ha',hc,_,hc',_,hχ,hi,rfl⟩
  have hi' := inv_widen (wheel_chain hrn) hv'
  have hv₀ := hT g hg v hv hv'
  have hv₁ := hQ _ _ (hf.grow (le_max_left _ _))
    ((layered_stride hh hl hD k hg hv hi').grow (le_max_right _ _))
  have hP (x : Dom n N) : 0 ≤ p.wide n N x := hZ.rich_nn _ _ x
  have hx := estimate_cost _ _ _ hP hM (Setting.fee_pos p.idx).le hW he' hv₁
  rw [←pair_undo] at hx
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hx.trans hprice))).trans
    ((add_le_add le_rfl hv₀).trans_eq (add_halves ε))

end
end Linnik2.Acorn

end

/- AcornScreen -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

theorem acorn_replica [DecidableEq I] [Nonempty I] (p : Acorn.Net) (hs : Serves (Bool × I) p.narrow) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k+1) (b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Moor.Replica (row I (wheel n.factorial*N) d (k+1) b)
        (p.wide n N-omegaW n.factorial) ((2:ℝ)⁻¹^t) (D*(t:ℝ)^2) := by
  obtain ⟨C,hr⟩ := recip
  have ha : 0 < 1+Setting.fee p.idx := add_pos zero_lt_one (Setting.fee_pos p.idx)
  have hb := upper_ge I C
  refine ⟨12*(1+Setting.fee p.idx)*upper I C+2,by positivity,?_⟩
  filter_upwards [doubled hs hd hk b,Moor.block_limit (1+Setting.fee p.idx) (upper I C),
    eventually_ge_atTop 1] with t ht hδ h₁
  filter_upwards [ht,p.budget,p.ample] with n hn hm hl
  filter_upwards [hn,hm,hl,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N he hₘ hₗ hS
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  exact he.replica (sector_bound I hr h₁ _) hb hₘ ha hₗ h₁ hδ row_size

end
end Linnik2.Marina

namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

lemma acorn_ray [DecidableEq I] [Nonempty I] (p : Acorn.Net) (hs : Serves (Bool × I) p.narrow) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (hu : 2*exponent (Vertex Unit) < k)
    (b : ℕ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    Near (row I (wheel n.factorial*N) d k b)
      (shift (-ray _ d h) (p.wide n N-omegaW n.factorial)) ε := by
  filter_upwards [p.exchange hs hd hh hk hu he,eventually_ge_atTop b] with n hn hb
  filter_upwards [hn] with N hN
  intro _ f hf
  obtain ⟨a,ha,hc,u,hc',rfl⟩ := hf
  have hv := hN a ha (fun i j => (hc i j).trans hb) u hc' 1
    (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  rw [one_mul,pair_adj,pair_symm] at hv
  exact hv

lemma acorn_all [DecidableEq I] [Nonempty I] (p : Acorn.Net) (hs : Serves (Bool × I) p.narrow) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (hu : 2*exponent (Vertex Unit) < k)
    (b H : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h ∈ Icc 1 H,
    Near (row I (wheel n.factorial*N) d k b)
      (shift (-ray _ d h) (p.wide n N-omegaW n.factorial)) ε := by
  filter_upwards [(eventually_all_finset (Icc 1 H)).mpr (fun _ hh =>
    acorn_ray p hs hd hk hu b (mem_Icc.mp hh).1 he)] with n hn
  filter_upwards [(eventually_all_finset (Icc 1 H)).mpr hn] with N hN
  intro _ h hh
  exact hN h hh

end
end Linnik2.Inlet

namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

theorem acorn_screened [DecidableEq I] [Nonempty I] (p : Acorn.Net) (hs : Serves (Bool × I) p.narrow) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k+1) (hu : 2*exponent (Vertex Unit) < k+1)
    (b H : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Shield (row I (wheel n.factorial*N) d (k+1) b)
        (p.wide n N-omegaW n.factorial) d H δ (2*(2:ℝ)⁻¹^t) (B*(t:ℝ)^2) := by
  obtain ⟨D,hD,hr⟩ := acorn_replica p hs hd hk b
  obtain ⟨c,hc⟩ := select_c hδ hδ'
  have hv : 0 < ticks c H := Nat.succ_pos _
  let B := D*(ticks c H:ℝ)^2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [(dilation hv).eventually hr,pay_loss hδ.le hδ' hc hB.le] with t ht he
  filter_upwards [ht,acorn_all p hs hd hk hu b H
    (by positivity : 0 < (2:ℝ)⁻¹^(ticks c H*t))] with n hn ha
  filter_upwards [hn,ha,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N h₁ h₂ hS
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  apply shield (row_stable I _ _ _ _) row_size hδ.le hδ' _ h₂ he
  unfold B
  rw [mul_assoc,←mul_pow,←Nat.cast_mul]
  exact h₁

end
end Linnik2.Inlet

end

/- AcornTransfer -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

theorem sealed_acorn (P₀ : Acorn.Net) (hd : 0 < d) (hk : Depth (k+1)) (b : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Seal (wheel n.factorial*N) d (k+1) b t
        (P₀.wide n N-omegaW n.factorial) B := by
  obtain ⟨B,hB,hh⟩ := acorn_screened (I:=Bool × Unit) P₀ P₀.four hd hk.1 hk.2.2 b (2^(150+d))
    (by norm_num : (0:ℝ) < 0.000000005) (by norm_num)
  refine ⟨Real.sqrt B*3,by positivity,?_⟩
  filter_upwards [(dilation (by decide : 0 < 3)).eventually hh] with t ht
  filter_upwards [ht] with n hn
  filter_upwards [hn] with N hN
  intro _
  obtain ⟨w,hw,hl,he⟩ := hN
  refine ⟨w,hl,?_,fun _ _ => seal_pair he⟩
  refine (Real.sqrt_le_sqrt hw).trans_eq ?_
  rw [Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  push_cast
  ring

theorem tight_acorn (P₀ : Acorn.Net) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (b : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Tight (wheel n.factorial*N) d (k+1) b t
        (P₀.wide n N-omegaW n.factorial) A := by
  have hs := P₀.two
  obtain ⟨C,hr⟩ := recip
  have ha : 0 < 1+Setting.fee P₀.idx := add_pos zero_lt_one (Setting.fee_pos P₀.idx)
  have hb := upper_ge Unit C
  refine ⟨(1+Setting.fee P₀.idx)*upper Unit C,by positivity,?_⟩
  filter_upwards [doubled hs hd hk b,eventually_ge_atTop 1] with t ht h₁
  filter_upwards [ht,P₀.ample] with n hn hl
  filter_upwards [hn,hl] with N he hₗ
  intro _
  exact block_square ha.le hb hₗ (sector_bound Unit hr h₁ _) he

theorem transfer_acorn (P₀ : Acorn.Net) (hd : 0 < d) (hk : Depth (k+1)) (b : ℕ)
    (hp : Pair p₀ p₁ r s) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel d) χ →
    ∀ f ∈ row Unit (wheel n.factorial*N) d (k+1) b,
    ∀ g ∈ row Unit (wheel n.factorial*N) d (k+1) b,
      |pair (χ*(P₀.wide n N-omegaW n.factorial)) ((p₀.polish i).act f * (p₀.polish i).act g)| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := universal
  obtain ⟨A,hA,ha⟩ := tight_acorn P₀ hd hk.2.1 b
  obtain ⟨B,hB,hb⟩ := sealed_acorn P₀ hd hk b
  filter_upwards [affordable p₀ p₁,(limitCost_zero A B C).eventually (ge_mem_nhds he),
    height_grows.eventually ha,height_grows.eventually hb] with i hi ht hi₁ hi₂
  filter_upwards [hi₁,hi₂] with n hn₁ hn₂
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows zero_lt_one).eventually_ge_atTop (200000000*d))]
    with N h₁ h₂ h₃ h₄
  intro _ χ hχ hv f hf g hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have hm := hc _ d hd h₄ f (cube.mp (row_cap hf))
  exact (comparison (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hp hi hf hg hm hC.le).trans ht

end
end Linnik2.Mesa

end

/- DeltaAcornNet -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k K n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y V : FieldAt} {p : Setting}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {x : Sample}

lemma acorn_available_net (I : Type) [Fintype I] [DecidableEq I] :
    ∃ p : Acorn.Net, Serves I p.narrow := by
  obtain ⟨p⟩ := choose_setting
  have ha := (Hybrid.carry_limit p.width).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.00001))
  obtain ⟨j,he,⟨_,h₂⟩,⟨_,h₄⟩,_,hi⟩ := (ha.and ((Fen.ready_tail p (Bool × Unit)).and
    ((Fen.ready_tail p (Bool × (Bool × Unit))).and (Fen.ready_tail p I)))).exists
  exact ⟨⟨p,j,he,h₂,h₄⟩,hi⟩

theorem acorn_net_bill (p : Acorn.Net) (o : Run s (k+1) l η) [NeZero j]
    (ht : Serves (Bool × (Bool × Fin j)) p.narrow) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < K)
    (hu : 2*exponent (Vertex Unit) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, Bill x.level d h K j
      (atRay d h p.wide x - terrain x.level x.modulus d h) ε := by
  refine o.sitewise (P:=fun n N [_] => Bill n d h K j
      (shift (-(ray _ d h)) (p.wide n N) - terrain n (wheel n.factorial*N) d h) ε) ?_
  filter_upwards [p.exchange ht hd hh hk hu he,eventually_ge_atTop h] with n hn hhn
  filter_upwards [hn] with N hN
  intro _ χ hχ hi u hb
  have heq : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  rw [terrain,heq,←map_sub,pair_symm,←pair_adj]
  exact hN (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hhn) u (fun i => cube.mp (hb i)) χ hχ hi

end
end Linnik2.Cubes.Full.Half

end

/- RowanTest -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

def weights : List ℕ := [100000000000000,13444350000000,319796000000,2935000000,
    13900000,33000,10,1,1,1]

def vv (i : ℤ) : ℚ := (weights.getD i.natAbs 0 : ℚ) / 100000000000000
def bval (i : ℤ) : ℚ := ∑ k ∈ range 11, bq i k * (9/10:ℚ)^k
def uval (i : ℤ) : ℚ :=
  ([8694680252479519/7168000000000000,81449196974721/163840000000000,
    221715876969/2048000000000,1308435407307/81920000000000,
    7286618169/4096000000000,91198956321/573440000000000,
    170120169/14336000000000,1743657921/2293760000000000,
    4782969/114688000000000,4782969/2293760000000000] : List ℚ).getD i.natAbs 0
theorem table : ∀ i < (19:ℕ), bval ((i:ℤ)-9) = uval ((i:ℤ)-9) := by
  decide +kernel

theorem passes : ∀ m < (19:ℕ),
    ∑ i ∈ Icc (-9:ℤ) 9, vv i * uval (2 * ((m:ℤ)-9) - i) ≤
    (134735/100000:ℚ) * vv ((m:ℤ)-9) := by
  decide +kernel

end
end Linnik2.Rowan

end

/- RowanStep -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

def v (i : ℤ) : ℝ := (vv i : ℝ)
def u (i : ℤ) : ℝ := (uval i : ℝ)

lemma v_nonneg (i : ℤ) : 0 ≤ v i := by
  simp only [v,vv,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  positivity

lemma v_zero : v 0 = 1 := by
  have : vv 0 = 1 := by decide +kernel
  rw [v,this,Rat.cast_one]

lemma u_nonneg (i : ℤ) : 0 ≤ u i := by
  have h : ∀ j < (10:ℕ), 0 ≤ uval j := by decide +kernel
  unfold u
  apply Rat.cast_nonneg.mpr
  by_cases ht : i.natAbs < 10
  · simpa only [uval,Int.natAbs_natCast] using h _ ht
  unfold uval
  rw [List.getD_eq_default _ _ (by simpa using (not_lt.mp ht))]

lemma cast_bound (i : ℤ) (hi : -9 ≤ i ∧ i ≤ 9) : bR i (9/10) = u i := by
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, j < 19 ∧ i = (j:ℤ)-9 := ⟨(i+9).toNat, by omega, by omega⟩
  simp only [u, ← table j hj, bval, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_ofNat, bR]

lemma sub_eigen (m : ℤ) (hm : m ∈ Icc (-9:ℤ) 9) :
    (∑ i ∈ Icc (-9:ℤ) 9, v i * u (2*m-i)) ≤ (134735/100000:ℝ)*v m := by
  rw [mem_Icc] at hm
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, j < 19 ∧ m = (j:ℤ)-9 := ⟨(m+9).toNat, by omega, by omega⟩
  have ht := Rat.cast_le (K:=ℝ) |>.mpr (passes j hj)
  simpa only [v,u,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using ht

lemma step {s : ℂ} (hs : ‖s‖ = 9/10) (c : ℤ → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i ∈ Icc (-9:ℤ) 9, ‖c i‖ ≤ a * v i) (m : ℤ) (hm : m ∈ Icc (-9:ℤ) 9) :
    ‖T (beta s) c m‖ ≤ a * ((134735/100000:ℝ)*v m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_eigen m hm) ha)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,←mul_assoc]
  apply mul_le_mul (hc i hi) _ (norm_nonneg _) (mul_nonneg ha (v_nonneg i))
  split_ifs with ht
  · rw [←cast_bound _ ht,←hs]
    exact norm_beta_le s _
  rw [norm_zero]
  exact u_nonneg _

end
end Linnik2.Rowan

end
