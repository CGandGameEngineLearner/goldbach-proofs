import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U37
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R01
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger038 for the common LinnikFiveUnconditional environment.

/- FlumeBudget -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
theorem spike_eventual (hb : 0 < B) (hm : 528 < m) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 2*N ≤ 2^(M^2) →
      (m.factorial:ℝ)^2 * spike B N ≤ (M:ℝ)^m * ε := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (((m.factorial:ℝ)^2 * spikeK B)/ε))] with M hM ht
  intro N _ h
  have hu : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  refine (mul_le_mul_of_nonneg_left (spike_size hb hM h) (sq_nonneg _)).trans ?_
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (by positivity :
    0 ≤ (M:ℝ)^528)).trans ?_
  rw [mul_right_comm,←pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hm) he.le

lemma rounding_at_scale (e : Rill.Epoch N T E) (he : 0 < ε) (ht : 1/ε ≤ T) :
    T^99974/N ≤ ε := by
  have hn := NeZero.pos N
  have hl := e.large
  rw [div_le_iff₀ (by positivity),←e.wall]
  have hv := (div_le_iff₀ he).mp ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (by decide : 99974+1 ≤ 100000)) he.le)
  rw [pow_succ T 99974,mul_comm ε, mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hv

end
end Linnik2.Cubes.Words

end

/- FlumeScale -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (power_fit dilation)
def Reach (f : ℕ → ℕ) : Prop :=
  Tendsto f atTop atTop ∧ ∀ᶠ X : ℕ in atTop, (f X:ℝ) ≤ (X:ℝ)^(0.12610:ℝ)

lemma Reach.at_scale {f : ℕ → ℕ} (hf : Reach f)
    (hb : 0 < B) (hE : Rill.Turan E) :
    ∀ᶠ N : ℕ in atTop,
      AtScale B N (f (wheel B*N)) ((N:ℝ)^(0.00001:ℝ)) E := by
  have hw := wheel_pos hb
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hN := dilation hw
  have hg := hf.1.comp hN
  filter_upwards [Rill.epoch E hE,ht.eventually_ge_atTop (wheel B), hg.eventually_ge_atTop 2,
    hN.eventually hf.2,hg.eventually (sharp_mass hb),hN.eventually cheap,
    power_fit (W:=wheel B) 1 (by norm_num : (0.12610:ℝ)<0.12611)]
      with N he h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨he,h₁,h₂,?_,h₄,h₅⟩
  rw [one_mul] at h₆
  change (f (wheel B*N):ℝ) ≤ (↑(wheel B*N:ℕ):ℝ)^(0.12610:ℝ) at h₃
  refine h₃.trans (h₆.le.trans_eq ?_)
  rw [←rpow_mul_natCast (Nat.cast_nonneg N)]
  congr 1
  norm_num

end
end Linnik2.Cubes.Words

end

/- FlumeMeasured -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (dilation fits deep_count)
def Measured (I : Type) [Fintype I] [DecidableEq I] (B M m N y C : ℕ) [NeZero N] (ε : ℝ) :=
  1 ≤ M ∧ ∀ d : I → Fin m → ℕ, Forms B C d → ∀ r : ℕ, 0 < r → r < wheel B →
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N) (steep B y r-1) ≤ ε

lemma vertex_four : Fintype.card (Vertex Bool) = 4 := by
  simp only [Vertex,Fintype.card_coe,card_powerset,card_univ,Fintype.card_bool]
  norm_num

def chargeK := uniformK^Fintype.card (Vertex Bool) * budget (Vertex Bool) + 1

lemma chargeK_pos : 0 < chargeK := add_pos (mul_pos (pow_pos (zero_lt_one.trans_le K_one) _) (budget_pos _)) zero_lt_one

lemma attain (hm : 16384 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧
      ∀ (N y C : ℕ) [NeZero N] {T E : ℝ},
      Room Bool n.factorial M m N (Skew.Band.smoothLength (wheel n.factorial*N)) C →
      AtScale n.factorial N y T E → T^99974/N ≤ ε →
      Measured Bool n.factorial M m N y C (chargeK*ε) := by
  let : Nonempty (Vertex Bool) := ⟨⟨∅,by simp⟩⟩
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hdeep := deep_count.trans_lt hm
  filter_upwards [safe exponent_pos hdeep he,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex Bool)/min ε 1))] with n a hn b
  have hd : drift (Vertex Bool) n ≤ min ε 1 := by
    have h := (div_le_iff₀ (lt_min he zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop 1,spike_eventual (Nat.factorial_pos n)
    (by omega : 528 < m) he] with M ha hM ht
  let : NeZero M := ⟨by omega⟩
  refine ⟨hM,?_⟩
  intro N y C _ T E g v he'
  have hh := v.age.tiny v.limit (by decide)
  have hc : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (hh.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans g.capacity))
  refine ⟨hM,?_⟩
  intro d l r hr hr'
  have h := frame y l g.short g.capacity
  exact h.volume_four v he.le (ha _ (band_out _ _) hc) hn (le_min_iff.mp hd).2
    (le_min_iff.mp hd).1 vertex_four hr hr' he' (ht N g.capacity)

end
end Linnik2.Cubes.Words

end

/- FlumeReach -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (dilation fits)

theorem Reach.measured {f : ℕ → ℕ} (hf : Reach f)
    (hm : 16384 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Measured Bool n.factorial (span n.factorial (wheel n.factorial*N)) m N
        (f (wheel n.factorial*N)) (n*2^n.factorial) ε := by
  let δ := ε/chargeK
  have hd := div_pos he chargeK_pos
  obtain ⟨E,hE⟩ := Rill.turan
  filter_upwards [attain hm hd] with n hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fits hw hb (n*2^n.factorial) m,((span_grows hb).comp (dilation hw)).eventually hn,
    hf.at_scale hb hE,ht.eventually_ge_atTop (1/δ)] with N hg ha hs ht
  intro _
  have h := ha.2 N (f (wheel n.factorial*N)) _ hg hs (rounding_at_scale hs.age hd ht)
  rwa [mul_div_cancel₀ ε chargeK_pos.ne'] at h

end
end Linnik2.Cubes.Words

end

/- WillowLevel -/
section
/- MassTable -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

/- Logarithmic sizes are in millionths. In the half-interval [0,b/2]
we mark (x,y] and (z,w], with the smooth factor on opposite sides. -/

def good (j : ℕ) : Prop :=
  1000 ≤ x j ∧ x j < y j ∧ y j ≤ z j ∧ z j < w j ∧ 2*w j ≤ b j ∧
  2*d j ≤ x j + a + 999700 ∧ 2*d j ≤ z j + 999700 ∧
  2*(y j+a) ≤ d j ∧ 2*w j ≤ d j ∧
  2*d j + 3*(y j + a) ≤ 1999300 ∧ 2*d j + 3*w j ≤ 1999300 ∧
  2*d j + 3*(y j+a) ≤ 1999300 ∧ 2*d j + 3*w j ≤ 1999300 ∧
  d j ≤ 624500

theorem row (j : ℕ) (hj : j < 124) : good j := by
  unfold good w z y x hi lo d b a
  omega

end
end Linnik2.Skew.Band.Willow
end

/- MassPrice -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

def size (k : ℕ) : ℝ := (k:ℝ)/1000000
def credit (j : ℕ) : ℝ := 2 * size (width j) / (size (b j) + size (width j))
def level : ℝ := size 435870 + ∑ j ∈ range 124, size 500 * credit j

private lemma table (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp

theorem gain_le (j : ℕ) : (gain j : ℝ)/1000000000 ≤ size 500 * credit j := by
  have hb : 0 < b j := by unfold b; omega
  have hd : (gain j : ℝ) * ((b j:ℝ) + width j) ≤ 1000000*width j := by
    exact_mod_cast Nat.div_mul_le_self (1000000 * width j) (b j + width j)
  unfold credit size
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hd]

theorem level_lower : 0.47608288 ≤ level := by
  have ht : (∑ i ∈ range 124, gain i) = 40212880 := (table gain 124).trans exact_gain
  have hr : (∑ i ∈ range 124, (gain i:ℝ)) = 40212880 := by exact_mod_cast ht
  have hh := sum_le_sum (s:=range 124) fun i _ => gain_le i
  rw [← Finset.sum_div,hr] at hh
  unfold level
  have hs : size 435870 = 0.43587 := by norm_num [size]
  rw [hs]
  linarith only [hh]

/-- Reserve for replacing the limiting model by actual separated profiles. -/
theorem price_bound {A B : ℝ} (hA : 0.12642 ≤ A) (hB : level - 0.00005 ≤ B) :
    (1-B)/A ≤ 4.181 := by
  rw [div_le_iff₀ (by linarith)]
  linarith only [level_lower,hA,hB]

end
end Linnik2.Skew.Band.Willow
end

/- MassZone -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight

/-- The small and large factors, each enlarged by at most ten millionths,
still pass the integer energy tests. -/
theorem admissible {j : ℕ} (hj : j < 124) {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : p+v = size (d j)) (hw : p ≤ v)
    (hl : 2*size (d j) ≤ p + 0.9997) (hs : 2*size (d j)+3*p ≤ 1.9993)
    (hR : (R:ℝ) ≤ (X:ℝ)^(v+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(p+0.00001)) :
    High.Admits X h (R*S) R S := by
  have hc : size (d j) ≤ 0.6245 := by
    have h : d j ≤ 624500 := by unfold d b a; omega
    unfold size
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000000)]
    norm_num
    exact_mod_cast h
  have hx := min_eq_right (add_le_add_left hw (0.00001:ℝ))
  refine High.admissible_lengths hX hh ?_ ?_ (by norm_num) (by norm_num) hR hS ha ?_ ?_ ?_ ?_ ?_
  all_goals linarith

theorem sizes {j : ℕ} (hj : j < 124) {p : ℝ}
    (h : (size (x j)+size a ≤ p ∧ p ≤ size (y j)+size a) ∨
      (size (z j) ≤ p ∧ p ≤ size (w j))) :
    0 ≤ p ∧ p ≤ size (d j)-p ∧ 2*size (d j) ≤ p+0.9997 ∧
      2*size (d j)+3*p ≤ 1.9993 ∧ 2*size (d j)+3*p ≤ 1.9993 := by
  obtain ⟨_,_,_,_,_,hx,hz,hy,hw,sy,sw,ty,tw,_⟩ := row j hj
  have px : (0:ℝ) ≤ x j := Nat.cast_nonneg _
  have pz : (0:ℝ) ≤ z j := Nat.cast_nonneg _
  have pa : (0:ℝ) ≤ a := Nat.cast_nonneg _
  rify at hx hz hy hw sy sw ty tw
  unfold size at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨by linarith only [px,pa,h₁],by linarith only [hy,h₂],by linarith only [hx,h₁],
      by linarith only [sy,h₂],by linarith only [ty,h₂]⟩
  · exact ⟨by linarith only [pz,h₁],by linarith only [hw,h₂],by linarith only [hz,h₁],
      by linarith only [sw,h₂],by linarith only [tw,h₂]⟩

end
end Linnik2.Skew.Band.Willow
end

/- MassSelected -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

def chosen (j : ℕ) (T : ℝ) :=
  mirror (size (b j)*T) (size (x j)*T) (size (y j)*T) ∪
    mirror (size (b j)*T) (size (z j)*T) (size (w j)*T)

lemma size_nonneg (n : ℕ) : 0 ≤ size n := by unfold size; positivity

lemma size_mono : Monotone size := by
  intro i k h
  unfold size
  gcongr

lemma size_width {j : ℕ} (hj : j < 124) :
    size (width j) = 2*((size (y j)-size (x j))+(size (w j)-size (z j))) := by
  obtain ⟨_,h₁,_,h₂,_⟩ := row j hj
  simp only [size,width,Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁.le,Nat.cast_sub h₂.le]
  push_cast
  ring

theorem constraints {j : ℕ} (hj : j < 124) :
    0.001 ≤ size (x j) ∧ size (x j) ≤ size (y j) ∧ size (y j) ≤ size (z j) ∧
    size (z j) ≤ size (w j) ∧ 2*size (w j) ≤ size (b j) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := row j hj
  refine ⟨?_,size_mono h₁.le,size_mono h₂,size_mono h₃.le,?_⟩
  · exact le_trans (by norm_num [size] : (0.001:ℝ) ≤ size 1000) (size_mono h₀)
  · unfold size
    rify at h₄
    linarith

theorem Distribution.chosen_mass {C T : ℝ} (H : Distribution C) (hT : 0 < T)
    {j : ℕ} (hj : j < 124) :
    EvenMass (chosen j T) (size (b j)*T) (size (width j)*T) (12*C) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have hd := mul_le_mul_of_nonneg_right h₄ hT.le
  have hv := mul_le_mul_of_nonneg_right h₃ hT.le
  have hw := mul_le_mul_of_nonneg_right h₂ hT.le
  have hu := mul_le_mul_of_nonneg_right h₁ hT.le
  have f := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hu
    (by linarith : 2*(size (y j)*T) ≤ size (b j)*T)
  have g := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hv
    (by linarith : 2*(size (w j)*T) ≤ size (b j)*T)
  have e := f.union g (mirror_sep hw (by linarith))
  rw [size_width hj,show (12:ℝ)*C = 6*C+6*C by ring, show
    2*((size (y j)-size (x j))+(size (w j)-size (z j)))*T =
      2*(size (y j)*T-size (x j)*T)+2*(size (w j)*T-size (z j)*T) by ring]
  exact e

end
end Linnik2.Skew.Band.Willow
end

/- MassRealized -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

lemma mirror_range {B l r : ℝ} (hr : 2*r ≤ B) {p : ℕ} (hp : p ∈ mirror B l r) :
    l ≤ log p ∧ log p ≤ B-l := by
  rcases mem_union.mp hp with he|he <;>
    obtain ⟨_,a,b⟩ := in_primes.mp he <;> constructor <;> linarith

theorem chosen_size {j : ℕ} (hj : j < 124) {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p ∈ chosen j T) :
    0.001*T ≤ log p ∧ log p ≤ (size (b j) - size 500)*T := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have h := mul_le_mul_of_nonneg_right h₄ hT.le
  have v := mul_le_mul_of_nonneg_right h₃ hT.le
  have hmid := mul_le_mul_of_nonneg_right h₂ hT.le
  have u := mul_le_mul_of_nonneg_right h₁ hT.le
  have m := mul_le_mul_of_nonneg_right h₀ hT.le
  rw [show size 500 = 0.0005 by norm_num [size] ]
  rcases mem_union.mp hp with e|e
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (y j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (w j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]

def bandProfit (j : ℕ) (T : ℝ) :=
  profit (chosen j T) (slope (size (b j)) (size (width j)) / T)

def bandGain (j : ℕ) (T : ℝ) :=
  earning (size (b j)) (size 500) T (bandProfit j T)

theorem band_lower {j : ℕ} (hj : j < 124) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 500 * credit j - ε ≤ bandGain j T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  obtain ⟨D,hD⟩ := distribution_exists
  have hb : 0 < size (b j) := by unfold size b; positivity
  have hs : 0 < size 500 := by norm_num [size]
  have h := Harmonic.earning_wide hC (D:=12*D) hb (size_nonneg (width j)) hs he
  filter_upwards [h,eventually_gt_atTop 0] with T ht hT
  exact ht (Distribution.chosen_mass hD hT hj) (fun _ hp => chosen_size hj hT hp)

end
end Linnik2.Skew.Band.Willow
end

/- MassTotal -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

def baseGain (T : ℝ) := mass (exp (size 435870*T)) / T
def totalGain (T : ℝ) := baseGain T + ∑ j ∈ range 124, bandGain j T

lemma base_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 435870 - ε ≤ baseGain T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  filter_upwards [eventually_ge_atTop (C/ε),eventually_gt_atTop (0:ℝ)] with T h hT
  have hx := hC.err (one_le_exp_iff.mpr (mul_nonneg (size_nonneg 435870) hT.le))
  rw [log_exp] at hx
  rw [baseGain,le_div_iff₀ hT]
  linarith only [(abs_le.mp hx).1,(div_le_iff₀ he).mp h]

theorem total_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, level - ε ≤ totalGain T := by
  have hx : 0 < ε/125 := by positivity
  have hall : ∀ᶠ T : ℝ in atTop, ∀ j ∈ range 124, size 500 * credit j - ε/125 ≤ bandGain j T :=
    (eventually_all_finset _).mpr fun _ hj => band_lower (mem_range.mp hj) hx
  filter_upwards [hall,base_lower hx] with T ht hb
  have hh := sum_le_sum ht
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  push_cast at hh
  unfold level totalGain
  linarith only [hh,hb]

theorem lower_concrete : ∀ᶠ T : ℝ in atTop, 0.47608 ≤ totalGain T := by
  filter_upwards [total_lower (by norm_num : (0:ℝ) < 0.000002)] with T h
  linarith only [level_lower,h]

end
end Linnik2.Skew.Band.Willow
end

end

/- SedgeGrid -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeCarry -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

def slot : ℕ → ℕ → ℕ
  | 0, r => r % radix
  | i+1, r => slot i (r/radix)

lemma miss_le (j i : ℕ) : miss j i ≤ 1 := by
  unfold miss
  split <;> omega

lemma div_slot {a b t : ℕ} (h : slot 0 a + t*slot 0 b < radix) :
    (a + t*b) / radix = a/radix + t*(b/radix) := by
  have e : a+t*b = slot 0 a + t*slot 0 b + radix*(a/radix+t*(b/radix)) := by
    rw [slot,slot]
    linear_combination -(Nat.mod_add_div a radix) - t * (Nat.mod_add_div b radix)
  rw [e,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt h,zero_add]

theorem add_slots {a b t : ℕ} (h : ∀ m ≤ i, slot m a + t * slot m b < radix) :
    slot i (a+t*b) = slot i a + t*slot i b := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0 le_rfl
    rw [slot,Nat.add_mod,Nat.mul_mod _ b,Nat.mod_mul_mod,Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt h0
  | succ i ih =>
    rw [slot,div_slot (h 0 (Nat.zero_le _))]
    exact ih (fun m hm => h (m+1) (by omega))

lemma read_book (h : i < n) :
    slot i (book j n) = miss j (topIndex-n + (i+1)) ∨ topIndex < n := by
  rcases lt_or_ge topIndex n with e|e
  · exact Or.inr e
  left
  induction i generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    rw [book,slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
      ((miss_le ..).trans_lt (by decide : 1 < radix))]
    congr 1
    omega
  | succ i ih =>
    obtain _|n := n
    · omega
    rw [book,slot,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt ((miss_le ..).trans_lt (by decide : 1 < radix)),zero_add,
      ih (by omega) (by omega)]
    congr 1
    omega
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeDigit -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

def loss (j i : ℕ) : ℕ :=
  if 2 ≤ i then full - min (value j i) (value j (i-1)) else 0

def sheet (j i k : ℕ) := ∑ t ∈ range i, loss j t * miss j (i+k-t)

lemma loss_le (j i : ℕ) : loss j i ≤ full := by
  unfold loss
  split <;> omega

lemma prev (hi : 1 ≤ i) : (bank j i).2 = value j (i-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [bank,Nat.succ_sub_one,value]

lemma bank_next (j i : ℕ) : (bank j (i+1)).1 =
    (bank j i).1/radix + loss j i * book j topIndex := by
  rw [bank, loss]
  simp only [value]
  split
  · rw [prev (by omega)]
    rfl
  · rfl

lemma sheet_le (j i k : ℕ) : sheet j i k ≤ i*full := by
  refine (sum_le_sum (s:=range i) (g:=fun _ => full) fun t _ => ?_).trans_eq
    (by rw [sum_const, card_range, smul_eq_mul])
  exact (Nat.mul_le_mul (loss_le ..) (miss_le ..)).trans_eq (mul_one _)

lemma leaf (hk : k < topIndex) : slot k (book j topIndex) = miss j (k+1) := by
  simpa using (read_book (j:=j) hk).resolve_right (lt_irrefl _)

theorem digits (h : i+k ≤ topIndex) :
    slot k (bank j i).1 = sheet j i k := by
  induction i generalizing k with
  | zero =>
    have hz (a : ℕ) : slot a 0 = 0 := by
      induction a with
      | zero => simp [slot]
      | succ a ih => simpa [slot]
    simp [bank,sheet,hz]
  | succ i ih =>
    rw [bank_next,add_slots]
    · rw [←slot,ih (by omega),leaf (by omega),sheet,sheet,sum_range_succ]
      rw [show i+1+k-i=k+1 by omega,show i+(k+1)=i+1+k by omega]
    intro m hm
    rw [←slot,ih (by omega),leaf (by omega)]
    refine lt_of_le_of_lt (Nat.add_le_add (sheet_le ..)
      (Nat.mul_le_mul (loss_le ..) (miss_le ..))) ?_
    unfold topIndex at h
    norm_num [radix,full]
    omega
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeValue -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

def branch (j i t : ℕ) :=
  if place j (i-t) then full else min (value j t) (value j (t-1))

def legs (i : ℕ) := Ico 2 i

lemma value_le (j i : ℕ) : value j i ≤ full := by
  unfold value pay
  split
  · exact le_rfl
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < i+1)]
  unfold full
  omega

lemma branch_le (j i t : ℕ) : branch j i t ≤ full := by
  unfold branch
  split
  · exact le_rfl
  exact min_le_of_left_le (value_le ..)

lemma sheet_zero (j i : ℕ) :
    (bank j i).1 % radix = slot 0 (bank j i).1 := rfl

theorem split_loss (j i : ℕ) :
    sheet j i 0 + (∑ t ∈ legs i, branch j i t) = (i-2)*full := by
  unfold sheet
  have hs : legs i ⊆ range i := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hs,←sum_add_distrib]
  · have he : (∑ _t ∈ legs i, full) = (i-2)*full := by
      rw [sum_const,legs,Nat.card_Ico,smul_eq_mul]
    refine Eq.trans (sum_congr rfl fun t ht => ?_) he
    rw [add_zero,loss,ite_eq_left (mem_Ico.mp ht).1,miss,branch]
    split
    · simp
    · rw [mul_one,Nat.sub_add_cancel (min_le_of_left_le (value_le ..))]
  · intro t ht hn
    have h : ¬ 2 ≤ t := fun h => hn (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    rw [loss,ite_eq_right h,zero_mul]

theorem recurrence (hi : i ≤ topIndex) (hp : ¬ place j i) :
    value j i * (i+1) ≤ ∑ t ∈ legs i, branch j i t := by
  rw [value,pay,ite_eq_right hp,sheet_zero,digits (by omega),←split_loss,
    Nat.add_sub_cancel_left]
  exact Nat.div_mul_le_self _ _

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeHit -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def lev (T : ℝ) (n : ℕ) := log n/T
def large (T : ℝ) (n : ℕ) := n.primeFactors.filter (fun p => 0.0005 < lev T p)
def cell (i : ℕ) (v : ℝ) := i * (0.0005:ℝ) ≤ v ∧ v ≤ (i+1:ℝ)*0.0005
def covered (j : ℕ) (v : ℝ) := ∃ i, place j i ∧ cell i v

def hit (j : ℕ) (T v : ℝ) (n : ℕ) :=
  ∃ M ⊆ large T n, covered j (∑ p ∈ M, lev T p) ∨ covered j (v - ∑ p ∈ M, lev T p)

lemma covered.hit (h : covered j v) (T : ℝ) (n : ℕ) : hit j T v n :=
  ⟨∅,empty_subset _, Or.inr (by simpa using h)⟩

lemma on_prime (hp : p.Prime) (hl : 0.0005 < lev T p) (hd : p ∣ n) (hn : n ≠ 0) :
    p ∈ large T n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩,hl⟩

lemma hit.single (h : covered j (lev T p)) (hp : p.Prime) (hl : 0.0005 < lev T p)
    (hd : p ∣ n) (hn : n ≠ 0) (v : ℝ) : hit j T v n :=
  ⟨{p},singleton_subset_iff.mpr (on_prime hp hl hd hn), Or.inl (by simpa using h)⟩

lemma hit.grow (h : hit j T (v - lev T p) m) (hp : p.Prime) (hl : 0.0005 < lev T p)
    (hm : m ≠ 0) (hc : ¬ p ∣ m) : hit j T v (p*m) := by
  obtain ⟨M,hM,hw⟩ := h
  have hn := mul_ne_zero hp.ne_zero hm
  have hs : M ⊆ large T (p*m) := by
    intro r hr
    obtain ⟨hr',e⟩ := mem_filter.mp (hM hr)
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hr'
    exact on_prime h₁ e (h₂.trans (dvd_mul_left _ _)) hn
  rcases hw with hw|hw
  · exact ⟨M,hs,.inl hw⟩
  have hp' : p ∉ M := fun h => hc (Nat.mem_primeFactors.mp (mem_filter.mp (hM h)).1).2.1
  refine ⟨insert p M,insert_subset (on_prime hp hl (dvd_mul_right ..) hn) hs,.inr ?_⟩
  rwa [sum_insert hp',←sub_sub]

def scan (v T : ℝ) := win (exp ((v-0.0005)*T)) (exp (v*T))
def stock (j : ℕ) (v T : ℝ) := ∑ n ∈ scan v T, if hit j T v n then mu n else 0

lemma stock_nn (j : ℕ) (v T : ℝ) : 0 ≤ stock j v T :=
  sum_nonneg fun _ _ => by split; exact mu_nonneg _; exact le_rfl

lemma scan_pos (hn : n ∈ scan v T) : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeWindow -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def pots (v T : ℝ) := ∑ n ∈ scan v T, mu n
def share (v T : ℝ) (p : ℕ) := ∑ n ∈ scan v T, if p ∣ n then mu n else 0
def part (j : ℕ) (v T : ℝ) (p : ℕ) :=
  ∑ n ∈ scan v T, if p ∣ n ∧ hit j T v n then mu n else 0

lemma shrink (p : ℕ) (hp : 0 < p) (v : ℝ) (hT : 0 < T) :
    scan (v - lev T p) T = win (exp ((v-0.0005)*T)/p) (exp (v*T)/p) := by
  have he (z : ℝ) : exp ((z-lev T p)*T) = exp (z*T)/p := by
    rw [lev,sub_mul,div_mul_cancel₀ _ hT.ne',exp_sub,exp_log (by positivity)]
  rw [scan,sub_right_comm,he,he]

lemma log_width (v T : ℝ) :
    log (exp (v*T)/exp ((v-0.0005)*T)) = 0.0005*T := by
  rw [←exp_sub,log_exp]
  ring

lemma pots_bounds (H : Harmonic C) (hT : 0 < T) (hv : 0.0005 ≤ v) :
    0.0005*T - 2*C ≤ pots v T ∧ pots v T ≤ 0.0005*T + 2*C := by
  have h₁ : 1 ≤ exp ((v-0.0005)*T) :=
    one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hv) hT.le)
  have h₂ : exp ((v-0.0005)*T) ≤ exp (v*T) :=
    exp_monotone (by linarith only [hT])
  rw [← log_width v T]
  exact ⟨H.lower h₁ h₂, H.upper (by positivity) h₂⟩

lemma share_bound (H : Harmonic C) (hT : 0 < T) (hp : 0 < p) (v : ℝ) :
    share v T p ≤ mu p * (0.0005*T + 2*C) := by
  have h₂ : exp ((v-0.0005)*T) ≤ exp (v*T) :=
    exp_monotone (by linarith only [hT])
  rw [←log_width v T]
  have e := H.bulk_upper (by positivity) h₂ hp
  rwa [bulk,multiples,sum_filter] at e

lemma part_scale (hp : 0 < p) (hT : 0 < T) (v : ℝ) (j : ℕ) :
    part j v T p = ∑ m ∈ scan (v-lev T p) T, if hit j T v (p*m) then mu (p*m) else 0 := by
  rw [part,shrink p hp _ hT]
  symm
  have h : 0 < exp ((v-0.0005)*T) := exp_pos _
  have hh : ∀ n : ℕ, (if p ∣ n ∧ hit j T v n then mu n else 0) =
      if p ∣ n then (if hit j T v n then mu n else 0) else 0 := by
    intro n
    by_cases hd : p ∣ n <;> simp [hd]
  simp_rw [hh]
  conv_rhs => rw [←sum_filter,scan]
  refine sum_nbij' (fun m => p*m) (fun n => n/p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hx,hy⟩ := (in_win (by positivity)).mp hm
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < p)] at hx
    rw [le_div_iff₀ (by positivity : (0:ℝ) < p)] at hy
    rw [mem_filter,in_win h.le,Nat.cast_mul,mul_comm (p:ℝ)]
    exact ⟨⟨hx,hy⟩,dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hh',hp'⟩ := mem_filter.mp hn
    rw [in_win h.le] at hh'
    rw [in_win (by positivity),div_lt_iff₀ (by positivity : (0:ℝ) < p),
      le_div_iff₀ (by positivity : (0:ℝ) < p),← Nat.cast_mul,Nat.div_mul_cancel hp']
    exact hh'
  · intro m _
    exact Nat.mul_div_cancel_left m hp
  · exact fun _ h' => Nat.mul_div_cancel' (mem_filter.mp h').2

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeLift -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def child (j : ℕ) (T v : ℝ) (p : ℕ) :=
  if covered j (lev T p) then pots (v-lev T p) T else stock j (v-lev T p) T

lemma child_eq (j : ℕ) (T v : ℝ) (p : ℕ) :
    child j T v p = ∑ m ∈ scan (v-lev T p) T,
      if covered j (lev T p) ∨ hit j T (v-lev T p) m then mu m else 0 := by
  by_cases h : covered j (lev T p) <;> simp [child,h,stock,pots]

lemma lift (hp : p.Prime) (hT : 0 < T) (hl : 0.0005 < lev T p) (v : ℝ) (j : ℕ) :
    atom p * (child j T v p - share (v-lev T p) T p) ≤ mark p * part j v T p := by
  rw [←mark_mul hp,mul_assoc,part_scale hp.pos hT,child_eq,share,←sum_sub_distrib,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (mark_nonneg _)
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mu_nonneg _)
      (sub_nonpos.mpr (by split; exact le_rfl; exact mu_nonneg _)))
      (by split; exact mu_nonneg _; exact le_rfl)
  have hm' := (scan_pos hm).ne'
  rw [ite_eq_right hd,sub_zero,mu_mul (hp.coprime_iff_not_dvd.mpr hd)]
  split
  · next h =>
    have hh : hit j T v (p*m) := h.elim
      (fun h => hit.single h hp hl (dvd_mul_right ..) (mul_ne_zero hp.ne_zero hm') _)
      (fun h => h.grow hp hl hm' hd)
    rw [ite_eq_left hh]
  rw [mul_zero]
  split
  · exact mul_nonneg (mu_nonneg _) (mu_nonneg _)
  · exact le_rfl

def batch (i t : ℕ) (T : ℝ) :=
  primes ((i-t:ℕ)*0.0005*T) (((i-t:ℕ)+1:ℝ)*0.0005*T)

lemma batch_info (hT : 0 < T) (ht : t ∈ legs i) (hp : p ∈ batch i t T) :
    p.Prime ∧ (i-t:ℕ) * (0.0005:ℝ) < lev T p ∧
    lev T p ≤ ((i-t:ℕ)+1:ℝ)*0.0005 ∧ 0.0005 < lev T p := by
  obtain ⟨h,hl,hr⟩ := in_primes.mp hp
  have hw : (1:ℝ) ≤ (i-t:ℕ) := by
    exact_mod_cast (show 1 ≤ i-t by have := (mem_Ico.mp ht).2;omega)
  exact ⟨h,(lt_div_iff₀ hT).mpr hl,(div_le_iff₀ hT).mpr hr,
    (lt_div_iff₀ hT).mpr ((mul_le_mul_of_nonneg_right (by linarith) hT.le).trans_lt hl)⟩

theorem band_residual (hT : 0 < T) (ht : t ∈ legs i) (hp : p ∈ batch i t T)
    (hv : cell i v) :
    0.0005 ≤ v - lev T p ∧ (cell t (v - lev T p) ∨ cell (t-1) (v - lev T p)) := by
  have hb := batch_info hT ht hp
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  have h₂ : (2:ℝ) ≤ t := by exact_mod_cast hl
  have h₁ := Nat.cast_sub (R:=ℝ) hr.le
  have h₃ := Nat.cast_sub (R:=ℝ) (by omega : 1 ≤ t)
  rw [Nat.cast_one] at h₃
  unfold cell at *
  constructor
  · linarith only [hb.2.2.1,hv.1,h₁,h₂]
  rcases le_total ((t:ℝ)*0.0005) (v-lev T p) with h|h
  · exact Or.inl ⟨h,by linarith only [hb.2.1,hv.2,h₁]⟩
  right
  rw [h₃]
  constructor <;> linarith only [h,hv.1,hb.2.2.1,h₁]
end
end Linnik2.Skew.Band.Sedge

end

/- WillowRows -/
section
/- MassRegion -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def inner (j : ℕ) (t : ℝ) := (size (x j) ≤ t ∧ t ≤ size (y j)) ∨
    (size (z j) ≤ t ∧ t ≤ size (w j))

lemma size_d (j : ℕ) : size (d j) = size (b j) + size a := by
  simp only [d,size,Nat.cast_add,add_div]

lemma top (hj : j < 124) : size (b j) ≤ 0.4983 := by
  have h : b j ≤ 498300 := by unfold b; omega
  exact (size_mono h).trans (by norm_num [size])

lemma inside (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    p.Prime ∧ (inner j (log p/t) ∨ inner j (size (b j)-log p/t)) := by
  rcases mem_union.mp hp with e|e <;> rcases mem_union.mp e with e|e <;>
    obtain ⟨hp,hl,hr⟩ := in_primes.mp e <;> refine ⟨hp,?_⟩
  · exact Or.inl (.inl ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; left
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith
  · exact Or.inl (.inr ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; right
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith

lemma offer_small (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : (size (x j)+size a ≤ l ∧ l ≤ size (y j)+size a) ∨
      (size (z j) ≤ l ∧ l ≤ size (w j))) (hd : l + r = size (d j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001)) :
    High.Admits X h (R*S) R S := by
  obtain ⟨hp,hw,hl,hu,_⟩ := sizes hj hs
  have e := admissible hj hX hh ha hp (show 0 ≤ r by linarith) hd (by linarith) hl hu hS hR
  rw [mul_comm] at e
  exact Or.symm e

end
end Linnik2.Skew.Band.Willow
end

/- MassOffer -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

lemma enlarge (hX : 1 ≤ X) (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    ((R*A:ℕ):ℝ) ≤ (X:ℝ)^(l+size a+0.00001) := by
  rw [Nat.cast_mul,add_right_comm,Real.rpow_add (by positivity)]
  exact mul_le_mul hR hA (by positivity) (by positivity)

lemma offer (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l) (hd : l + r = size (b j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · right
    have e := offer_small hj hX hh ha
      (Or.inl ⟨add_le_add_left hs.1 (size a),add_le_add_left hs.2 (size a)⟩)
      (by rw [size_d]; linarith : l + size a + r = size (d j)) (enlarge hX hR hA) hS
    rw [mul_comm (R*A),← mul_assoc] at e
    exact Or.symm e
  · left
    rw [mul_assoc]
    exact offer_small hj hX hh ha (Or.inr hs)
      (by rw [size_d]; linarith : l + (r + size a) = size (d j)) hR (enlarge hX hS hA)

lemma offer_both (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l ∨ inner j (size (b j) - l))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hS : (S:ℝ) ≤ (X:ℝ)^(size (b j) - l + 0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · exact offer hj hX hh ha hs (by ring) hR hS hA
  · exact Or.symm (offer hj hX hh ha hs (by ring) hS hR hA)

end
end Linnik2.Skew.Band.Willow
end

/- MassRounded -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def cutoff (t l : ℝ) := ⌊exp (l*t)⌋₊
def ceiling (t l : ℝ) := cutoff t (l + 0.000005) + 1
def cell (t : ℝ) (p : ℕ) := ⌊200000*(log p/t)⌋₊

theorem cell_close (ht : 0 < t) {p q : ℕ} (e : cell t q = cell t p) :
    log q / t ≤ log p / t + 0.000005 ∧ log p / t ≤ log q / t + 0.000005 := by
  have w (n : ℕ) : (cell t n:ℝ) ≤ 200000*(log n/t) ∧
      200000*(log n/t) < (cell t n:ℝ)+1 := by
    have ha : 0 ≤ log n := log_natCast_nonneg n
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have h := w q
  rw [e] at h
  constructor <;> linarith only [h,w p]

lemma cutoff_le (t l : ℝ) : (cutoff t l:ℝ) ≤ exp (l*t) :=
  Nat.floor_le (exp_pos _).le

lemma cutoff_size (hX : 1 ≤ X) (l : ℝ) :
    (cutoff (log X) l:ℝ) ≤ (X:ℝ)^l := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact cutoff_le _ _

theorem ceiling_bounds (ht : 200000 ≤ t) (hl : 0 ≤ l) :
    2 ≤ ceiling t l ∧ exp ((l+0.000005)*t) < (ceiling t l:ℝ) ∧
      (ceiling t l:ℝ) ≤ exp ((l+0.00001)*t) := by
  have h0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ exp ((l+0.000005)*t) := one_le_exp_iff.mpr (by positivity)
  have hp : 1 ≤ cutoff t (l+0.000005) := Nat.le_floor (by simpa using h1)
  have h2 : 2 ≤ exp (0.000005*t) := by linarith [Real.add_one_le_exp (0.000005*t)]
  refine ⟨Nat.succ_le_succ hp,?_,?_⟩
  · simp only [ceiling,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [ceiling,Nat.cast_add,Nat.cast_one,
      show (l + 0.00001)*t = (l+0.000005)*t + 0.000005*t by ring,exp_add]
    have h := mul_le_mul_of_nonneg_left h2 (exp_pos ((l+0.000005)*t)).le
    linarith [cutoff_le t (l+0.000005)]

lemma ceiling_size (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hl : 0 ≤ l) :
    (ceiling (log X) l:ℝ) ≤ (X:ℝ)^(l+0.00001) := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact (ceiling_bounds ht hl).2.2

end
end Linnik2.Skew.Band.Willow
end

/- MassCell -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

theorem compartment (ht : 200000 ≤ t) {p q : ℕ} (hq : q.Prime) (hp : log p / t ≤ l)
    (e : cell t q = cell t p) :
    q < ceiling t (log p / t) ∧ cutoff t l < q * ceiling t (l - log p / t) := by
  have ht' : 0 < t := by linarith
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨hr,hs⟩ := cell_close ht' e
  rw [div_le_iff₀ ht'] at hr
  rw [←sub_le_iff_le_add,le_div_iff₀ ht'] at hs
  constructor
  · have a := (exp_le_exp.mpr hr).trans_lt (ceiling_bounds ht hp0).2.1
    rw [exp_log hq0] at a
    exact_mod_cast a
  · have b := (ceiling_bounds ht (sub_nonneg.mpr hp)).2.1
    have a : (cutoff t l:ℝ) < (q:ℝ) * (ceiling t (l - log p / t):ℝ) := by
      refine (cutoff_le t l).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left b hq0))
      rw [←exp_log hq0,←exp_add,exp_le_exp]
      linarith
    exact_mod_cast a

theorem short (hj : j < 124) (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    log p / t ≤ size (b j) ∧ log p / t < 1 := by
  have he := (chosen_size hj ht hp).2
  have e : log p / t ≤ size (b j) :=
    (div_le_iff₀ ht).mpr (he.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht.le))
  exact ⟨e,lt_of_le_of_lt (e.trans (top hj)) (by norm_num)⟩

theorem few (hj : j < 124) (ht : 0 < t) :
    ((chosen j t).image (cell t)).card ≤ 200000 := by
  have he : (chosen j t).image (cell t) ⊆ range 200000 := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hp' := (short hj ht hp).2
    have ha : 0 ≤ log p := log_natCast_nonneg p
    rw [mem_range,cell,Nat.floor_lt (by positivity)]
    push_cast
    linarith
  simpa using card_le_card he

end
end Linnik2.Skew.Band.Willow
end

/- MassPieces -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def smoothLength (X : ℕ) := cutoff (log X) (size a)
def upper (j X : ℕ) := cutoff (log X) (size (b j))
def below (j X : ℕ) := cutoff (log X) (size (b j)-size 500)

lemma smooth_low (ht : 200000 ≤ log X) : 2 ≤ smoothLength X := by
  refine Nat.le_floor ?_
  have ha : size a = 0.12643 := by norm_num [size,a]
  rw [ha]
  push_cast
  linarith [add_one_le_exp (0.12643*log X)]

theorem cover (hj : j < 124) (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Pieces X h (smoothLength X) (upper j X) (chosen j (log X)) 200000 := by
  have ht' : 0 < log X := by linarith
  refine ⟨cell (log X),few hj ht',?_⟩
  intro p hp
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have he := (short hj ht' hp).1
  have hq0 := sub_nonneg.mpr he
  obtain ⟨hpr,hi⟩ := inside ht' hp
  obtain ⟨hR,hD⟩ := compartment ht hpr he (rfl : cell (log X) p = _)
  refine ⟨ceiling (log X) (log p/log X),ceiling (log X) (size (b j)-log p/log X),
    offer_both hj hX hh ha hi (ceiling_size hX ht hp0) (ceiling_size hX ht hq0) (cutoff_size hX _),
    (ceiling_bounds ht hp0).1,(ceiling_bounds ht hq0).1,
    hD.trans_le (Nat.mul_le_mul_right _ hR.le),?_,?_⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    have hq' := (inside ht' e).1
    exact mem_Ico.mpr ⟨hq'.pos,(compartment ht hq' he z).1⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    exact (compartment ht (inside ht' e).1 he z).2

end
end Linnik2.Skew.Band.Willow
end

/- MassGap -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def rowWt (X p : ℕ) := mark p / log X

def rowSeries (u : ℝ → ℝ) (j X : ℕ) :=
  sieve (chosen j (log X)) (rowWt X) (below j X) (upper j X) u (smoothLength X)

theorem row_bound (hj : j < 124) (ht : 0 < log X) {p : ℕ} (hp : p ∈ chosen j (log X)) :
    |rowWt X p| ≤ 1 := by
  rw [rowWt,abs_of_nonneg (div_nonneg (mark_nonneg p) ht.le)]
  exact (div_le_div_of_nonneg_right (mark_le (inside ht hp).1) ht.le).trans (short hj ht hp).2.le

lemma bounds (hj : j < 124) (hX : 1 ≤ X) : below j X ≤ upper j X ∧ upper j X ≤ X := by
  have ht : 0 ≤ log X := log_natCast_nonneg _
  constructor
  · exact Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht))
  · have h : (X:ℝ)^size (b j) ≤ X := by
      have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
        ((top hj).trans (by norm_num : (0.4983:ℝ) ≤ 1))
      rwa [Real.rpow_one] at he
    exact Nat.cast_le.mp ((cutoff_size hX _).trans h)

theorem row_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {j T : ℕ} {h : ℤ},
      j < 124 → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (rowSeries u j X) (rowSeries u j X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.glued hu W hw
  refine ⟨(200000:ℕ)*C,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  have ht' : 0 < log X := by linarith
  intro j T h hj hh ha hT hm
  obtain ⟨h₁,h₂⟩ := bounds hj hX
  exact he (cover hj hX ht hh ha) (smooth_low ht) (fun _ hp => (inside ht' hp).1)
    h₁ h₂ hT hm (fun _ hp => row_bound hj ht' hp)

end
end Linnik2.Skew.Band.Willow
end

/- MassInitial -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def firstLength (X : ℕ) := cutoff (log X) (size 435870)
def initial (u : ℝ → ℝ) (X : ℕ) :=
  tagged (pulse (Icc 1 (firstLength X)) (fun _ => 1)) u (smoothLength X)

def sharp (x : ℝ) : ℝ := if x < 1 then 1 else 0

lemma sharp_top (x : ℝ) (h : 1 ≤ x) : sharp x = 0 := by simp [sharp,h.not_gt]
lemma sharp_abs (x : ℝ) : |sharp x| ≤ 1 := by unfold sharp; split <;> norm_num

theorem initial_eq (u : ℝ → ℝ) (hR : 2 ≤ firstLength X+1) :
    initial u X = fun n : ℤ =>
      UnitHeight.mixed sharp u (firstLength X+1) (smoothLength X) n.natAbs := by
  let D := firstLength X
  have hp : Icc 1 D ⊆ Ico 1 (D+1) := fun _ hi =>
    mem_Ico.mpr ⟨(mem_Icc.mp hi).1,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
  have eq (n : ℤ) : GBLin.ShiftDisp.Bsum (pack (D+1) (Icc 1 D) (fun _ => 1)) (D+1) n.natAbs =
      GBLin.ShiftDisp.Bsum sharp (D+1) n.natAbs := by
    unfold GBLin.ShiftDisp.Bsum
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq,h⟩ := mem_Icc.mp hq
    rw [pack_at hR hp hq]
    by_cases e : q ≤ D
    · have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      have l : log q / log (↑(D+1:ℕ)) < 1 := (div_lt_one hh).mpr
        (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_of_le e))
      rw [ite_eq_left (mem_Icc.mpr ⟨hq,e⟩),sharp,ite_eq_left l]
    · have ne : q ∉ Icc 1 D := fun e' => e (mem_Icc.mp e').2
      have h' : q = D+1 := by omega
      have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      rw [ite_eq_right ne,h',div_self hh.ne',sharp_top _ le_rfl]
  funext n
  rw [initial,tagged,UnitHeight.mixed,←eq,pack_sum hR hp]

lemma initial_range (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h ((firstLength X+1)*smoothLength X) (firstLength X+1) (smoothLength X) := by
  have hs : size a = 0.12643 := by norm_num [size,a]
  have he : size 435870 = 0.43587 := by norm_num [size]
  have hl : smoothLength X ≤ firstLength X := Nat.floor_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith : size a ≤ size 435870) (log_natCast_nonneg _)))
  have hr : firstLength X + 1 ≤ ceiling (log X) (size 435870) := Nat.succ_le_succ
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith : size 435870 ≤ size 435870+0.000005) (log_natCast_nonneg _))))
  exact High.lengths hX hh (hl.trans (Nat.le_succ _)) (size_nonneg a) (by norm_num) (by norm_num)
    ((Nat.cast_le.mpr hr).trans (ceiling_size hX ht (size_nonneg 435870)))
    (cutoff_size hX _) ha (by linarith) (by linarith) (by linarith) (by linarith)

end
end Linnik2.Skew.Band.Willow
end

/- MassInitialGap -/
section
namespace Linnik2.Skew.Band.Willow
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

theorem initial_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (initial u X) (initial u X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.raw_shifted sharp u hu.smooth hu.compact
    sharp_top hu.top sharp_abs hu.abs W hw
  refine ⟨C,hC,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  intro T h hh ha hT hm
  have r := initial_range hX ht hh ha
  have hs := smooth_low ht
  have e := he r hs hT (fun d hd => hm d (Icc_subset_Icc le_rfl r.left hd))
  rw [initial_eq u (hs.trans r.short)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
      (by norm_num : (0.999998:ℝ) ≤ 0.999999)) hC.le)
  simpa only [gap,Int.natAbs_natCast] using e

end
end Linnik2.Skew.Band.Willow
end

end

/- WillowEarly -/
section
/- RowWave -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {q X : ℕ} {n : ℤ}

lemma wave_abs_one (hq : Squarefree q) (n : ℤ) : |wave q n| ≤ 1 := by
  rw [wave_factors hq,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p hp
  have he : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold aloc
  split
  · norm_num
  · rw [abs_of_nonneg (by exact div_nonneg zero_le_one (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

lemma wave_free (hq : Squarefree q) (hn : Nat.Coprime q n.natAbs) : wave q n = mu q := by
  rw [wave_factors hq,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,
    ←prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h : ¬ p ∣ n.natAbs := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  simp [aloc,h]

theorem wave_bound (q : ℕ) (n : ℤ) : |wave q n| ≤ mu (q / q.gcd n.natAbs) := by
  by_cases hs : Squarefree q
  · let g := q.gcd n.natAbs
    have he : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h : Squarefree (g*(q/g)) := by rw [he]; exact hs
    have hc := Nat.coprime_of_squarefree_mul h
    obtain ⟨hg,hr⟩ := (Nat.squarefree_mul hc).mp h
    have hw := wave_mul hc
    rw [he] at hw
    rw [hw,Pi.mul_apply,wave_free hr (Nat.coprime_div_gcd_of_squarefree hs),abs_mul,
      abs_of_nonneg (mu_nonneg _)]
    exact mul_le_of_le_one_left (mu_nonneg _) (wave_abs_one hg n)
  · rw [wave_non hs,Pi.zero_apply,abs_zero]
    exact mu_nonneg _

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowPoint -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {X : ℕ} {M : Finset ℕ} {f : ℕ → ℝ} {n : ℤ}

def splitGcd (n q : ℕ) := (q.gcd n,q/q.gcd n)

lemma unsplit (n q : ℕ) : (splitGcd n q).1 * (splitGcd n q).2 = q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma split_inj (n : ℕ) : Function.Injective (splitGcd n) :=
  Function.LeftInverse.injective (g:=fun a : ℕ × ℕ => a.1*a.2) (unsplit n)

theorem pulse_abs (hs : M ⊆ Icc 1 X) (hf : ∀ q ∈ M, |f q| ≤ 1) (hn : n ≠ 0) :
    |pulse M f n| ≤ n.natAbs.divisors.card * mass X := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ n.natAbs.divisors ×ˢ Icc 1 X, mu x.2 := by
      refine sum_le_sum_of_injOn (splitGcd n.natAbs) (split_inj n.natAbs).injOn ?_ ?_
        (fun _ _ _ => mu_nonneg _)
      · intro _ he
        obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨h,h'⟩ := mem_Icc.mp (hs hq)
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right _ _,Int.natAbs_ne_zero.mpr hn⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h),
            (Nat.div_le_self _ _).trans h'⟩⟩
      · intro q hq
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf q hq)).trans (wave_bound q n)
    _ = _ := by simp [sum_product,mass]

lemma full_B {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (hn : n ≠ 0) (X : ℕ) :
    |Bsum u X n.natAbs| ≤ n.natAbs.divisors.card * mass X := by
  have he : Bsum u X n.natAbs =
      pulse (Icc 1 X) (fun d => u (log d / log X)) n := by
    unfold Bsum pulse wave
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact pulse_abs (Subset.refl _) (fun _ _ => hu _) hn

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowTally -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X d : ℕ}

theorem score_le {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hd : 0 < d) :
    score P d ≤ log d := by
  have h : P.filter (· ∣ d) ⊆ d.primeFactors := by
    intro p e
    obtain ⟨he,hm⟩ := mem_filter.mp e
    exact Nat.mem_primeFactors.mpr ⟨hp p he,hm,hd.ne'⟩
  have he := Nat.le_of_dvd hd d.prod_primeFactors_dvd
  rw [score,←sum_filter]
  calc
    _ ≤ ∑ p ∈ P.filter (· ∣ d), log p :=
      sum_le_sum fun p e => mark_le (hp p (mem_filter.mp e).1)
    _ ≤ ∑ p ∈ d.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg h (fun p _ _ => log_natCast_nonneg p)
    _ = log (↑(∏ p ∈ d.primeFactors, p : ℕ)) := by
      rw [Nat.cast_prod,log_prod (fun p e => Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors e).ne_zero)]
    _ ≤ _ := log_le_log (by exact_mod_cast prod_pos fun p e =>
      (Nat.prime_of_mem_primeFactors e).pos) (Nat.cast_le.mpr he)

theorem tally_abs (hj : j < 124) (ht : 0 < log X) (hd : d ∈ Ioc (below j X) (upper j X)) :
    |tally (chosen j (log X)) (rowWt X) d| ≤ 1 := by
  have hx : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at ht)
  have hp (p) (e : p ∈ chosen j (log X)) := (inside ht e).1
  have h : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  have he : tally (chosen j (log X)) (rowWt X) d = score (chosen j (log X)) d / log X := by
    simp only [tally,score,rowWt,sum_div]
    exact sum_congr rfl fun p _ => by split <;> simp
  rw [he,abs_of_nonneg (div_nonneg (score_nonneg _ _) ht.le),div_le_one ht]
  exact (score_le hp h).trans
    (log_le_log (by positivity) (Nat.cast_le.mpr ((mem_Ioc.mp hd).2.trans (bounds hj hx).2)))

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowPaired -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def limit (X : ℕ) := ceiling (log X) 0.4983

def normalize (X : ℕ) (F : ℤ → ℝ) (n : ℤ) := F n / log X

def Controlled (R : ℕ) (F : ℤ → ℝ) : Prop :=
  ∃ (M : Finset ℕ) (f : ℕ → ℝ), M ⊆ Ico 1 R ∧ (∀ q ∈ M, |f q| ≤ 1) ∧ pulse M f = F

def Paired (X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ F G, Controlled (limit X) F ∧ Controlled (smoothLength X) G ∧
    normalize X (F*G) = V

lemma smooth_ok (hu : Shape u) (ht : 200000 ≤ log X) :
    Controlled (smoothLength X) (fun n => Bsum u (smoothLength X) n.natAbs) := by
  let R := smoothLength X
  refine ⟨Ico 1 R,fun q => u (log q / log R),Subset.refl _,fun _ _ => hu.abs _,?_⟩
  funext n
  have hr : 2 ≤ R := smooth_low ht
  have hR : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hm : Ico 1 R ⊆ Icc 1 R := Ico_subset_Icc_self
  change pulse (Ico 1 R) (fun q => u (log q / log R)) n = Bsum u R n.natAbs
  unfold Bsum pulse
  symm
  refine Eq.trans (sum_subset hm ?_).symm ?_
  · intro q hq hn
    have he : q = R := by rw [mem_Icc] at hq; rw [mem_Ico] at hn; omega
    rw [he,div_self (log_pos hR).ne',hu.top _ le_rfl,mul_zero,zero_div]
  · exact sum_congr rfl fun _ _ => by unfold wave; ring

lemma upper_lt (hj : j < 124) (ht : 200000 ≤ log X) : upper j X < limit X := by
  have h0 : 0 ≤ log X := log_natCast_nonneg _
  have he : (upper j X:ℝ) < (limit X:ℝ) := by
    refine (cutoff_le _ _).trans_lt (lt_of_le_of_lt ?_
      (ceiling_bounds ht (by norm_num : (0:ℝ) ≤ 0.4983)).2.1)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [top hj]) h0)
  exact_mod_cast he

theorem row_paired (hu : Shape u) (hj : j < 124) (ht : 200000 ≤ log X) :
    Paired X (normalize X (rowSeries u j X)) := by
  refine ⟨marked (chosen j (log X)) (rowWt X) (below j X) (upper j X),_,
    ⟨_,_,?_,fun _ h => tally_abs hj (by linarith) h,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d h
  rw [mem_Ioc] at h
  exact mem_Ico.mpr ⟨by omega,h.2.trans_lt (upper_lt hj ht)⟩

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowLevel -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def length (X : ℕ) := limit X * smoothLength X

theorem initial_paired (hu : Shape u) (ht : 200000 ≤ log X) :
    Paired X (normalize X (initial u X)) := by
  have h : firstLength X ≤ upper 0 X :=
    Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (size_mono (by decide : 435870 ≤ b 0)) (log_natCast_nonneg _)))
  refine ⟨pulse (Icc 1 (firstLength X)) (fun _ => 1),_,
    ⟨_,_,?_,fun _ _ => by simp,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d hd
  rw [mem_Icc] at hd
  exact mem_Ico.mpr ⟨hd.1,(hd.2.trans h).trans_lt (upper_lt (by decide : 0 < 124) ht)⟩

structure Large (X : ℕ) : Prop where
  pos : 1 ≤ X
  log : 200000 ≤ Real.log X
  lower : 2 ≤ limit X
  level : (length X:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)

theorem large : ∀ᶠ X : ℕ in atTop, Large X := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X hx ht
  change 200000 ≤ Real.log X at ht
  have h : 0 ≤ (0.4983:ℝ) := by norm_num
  refine ⟨hx,ht,(ceiling_bounds ht h).1,?_⟩
  have hy : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  rw [length,Nat.cast_mul]
  refine (mul_le_mul (ceiling_size hx ht h) (cutoff_size hx (size a)) (by positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num [size,a])

theorem Large.length_le (H : Large X) : length X ≤ X :=
  Nat.cast_le.mp (H.level.trans (Real.rpow_le_self_of_one_le
    (by exact_mod_cast H.pos : (1:ℝ) ≤ X) (by norm_num)))

theorem Large.lengths (H : Large X) :
    2 ≤ smoothLength X ∧ limit X ≤ length X ∧ smoothLength X ≤ length X := by
  have hs := smooth_low H.log
  have hl := H.lower
  exact ⟨hs,Nat.le_mul_of_pos_right _ (by omega),Nat.le_mul_of_pos_left _ (by omega)⟩

end
end Linnik2.Skew.Band.Willow.Mean
end

end

/- SedgeCharge -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def revenue (j i t : ℕ) (v T : ℝ) :=
  ∑ p ∈ batch i t T, mark p * part j v T p

lemma scan_hi (hn : n ∈ scan v T) : log n ≤ v*T :=
  (log_le_iff_le_exp (by exact_mod_cast scan_pos hn)).mpr
    ((in_win (by positivity)).mp hn).2

lemma charge {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (j : ℕ) (v T : ℝ) :
    (∑ p ∈ P, mark p * part j v T p) ≤ v*T * stock j v T := by
  simp only [stock,part,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  by_cases he : hit j T v n
  · simp only [he,and_true,ite_true]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      ((Willow.Mean.score_le hp (scan_pos hn)).trans (scan_hi hn)) (mu_nonneg n))
    rw [score,sum_mul]
    exact sum_congr rfl fun p _ => by split <;> simp
  simp [he]

lemma batch_disjoint (hT : 0 < T) (i : ℕ) :
    (legs i : Set ℕ).PairwiseDisjoint (fun t => batch i t T) := by
  intro t ht d hd hne
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨_,hl,hr,_⟩ := batch_info hT ht hp
  obtain ⟨_,hl',hr',_⟩ := batch_info hT hd hp'
  have ht' := (mem_Ico.mp ht).2
  have hd' := (mem_Ico.mp hd).2
  rcases lt_or_gt_of_ne hne with h|h
  · have hu : ((i-d:ℕ):ℝ)+1 ≤ (i-t:ℕ) := by exact_mod_cast (show i-d+1 ≤ i-t by omega)
    linarith only [hl,hr',hu]
  · have hu : ((i-t:ℕ):ℝ)+1 ≤ (i-d:ℕ) := by exact_mod_cast (show i-t+1 ≤ i-d by omega)
    linarith only [hl',hr,hu]

theorem budget (j : ℕ) (hT : 0 < T) (hv : cell i v) :
    (∑ t ∈ legs i, revenue j i t v T) ≤
      ((i:ℝ)+1) * 0.0005 * T * stock j v T := by
  rw [show (∑ t ∈ legs i, revenue j i t v T) =
    ∑ p ∈ (legs i).biUnion (fun t => batch i t T), mark p * part j v T p from
    (sum_biUnion (batch_disjoint hT i)).symm]
  refine (charge ?_ j v T).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2 hT.le) (stock_nn ..))
  intro p hp
  obtain ⟨t,ht,hp'⟩ := mem_biUnion.mp hp
  exact (batch_info hT ht hp').1

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeReserve -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def debit (C D : ℝ) := 3*C + D + 3
def coins (n : ℕ) (T : ℝ) := Willow.size n * (0.0005*T)

structure Ready (C D T : ℝ) : Prop where
  H : Harmonic C
  P : Distribution D
  low : 2*C ≤ 0.0005*T
  wide : D ≤ 0.0005*T

lemma Ready.pos (h : Ready C D T) : 0 < T := by linarith only [h.low,h.H.pos]

lemma Ready.safe (h : Ready C D T) : 0 ≤ debit C D := by
  unfold debit
  linarith only [h.P.pos,h.H.pos]

lemma lev_cost (hp : p.Prime) (hT : 0 < T) (hl : 0.0005 < lev T p) :
    mu p * (0.0005*T) ≤ 1 := by
  have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hg := Real.log_le_sub_one_of_pos hh
  have hb : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [mu_prime hp,one_div,inv_mul_le_iff₀ (sub_pos.mpr hb)]
  linarith only [hg,(lt_div_iff₀ hT).mp hl]

lemma Ready.share_le (h : Ready C D T) (hp : p.Prime) (hl : 0.0005 < lev T p) (v : ℝ) :
    share v T p ≤ 2 :=
  (share_bound h.H h.pos hp.pos v).trans
    ((mul_le_mul_of_nonneg_left (by linarith only [h.low] : _ ≤ 2*(0.0005*T)) (mu_nonneg _)).trans
      (by linarith only [lev_cost hp h.pos hl]))

lemma coins_full (T : ℝ) : coins full T = 0.0005*T := by
  norm_num [coins,Willow.size,full]

lemma coins_mono (hT : 0 < T) (hle : i ≤ k) : coins i T ≤ coins k T :=
  mul_le_mul_of_nonneg_right (Willow.size_mono hle) (by positivity)

lemma Ready.flow (h : Ready C D T) (i t : ℕ) :
    0.0005*T - D ≤ Band.flow (batch i t T) := by
  have hT := h.pos
  have he : ((i-t:ℕ):ℝ)*0.0005*T ≤ ((i-t:ℕ)+1:ℝ)*0.0005*T := by gcongr; linarith
  unfold batch
  linarith only [(abs_le.mp (h.P.err (by positivity) he)).1]

lemma Ready.bill (h : Ready C D T) (hr : u ≤ 0.0005*T) (a : ℕ) (x : ℝ)
    (hx' : (0.0005*T-D)*(u-a*debit C D - 2) ≤ x) :
    0.0005*T*(u-((a:ℝ)+1)*debit C D) ≤ x := by
  have he := mul_nonneg (show 0 ≤ D by linarith [h.P.pos])
    (show 0 ≤ 0.0005*T - u + a*debit C D + 2 by
      linarith [mul_nonneg (Nat.cast_nonneg a) h.safe,h.pos])
  have hf := mul_nonneg (show 0 ≤ 0.0005*T by linarith [h.pos])
    (show 0 ≤ debit C D - D - 2 by unfold debit;linarith [h.H.pos])
  linarith only [he,hf,hx']
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeChild -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def Paid (j : ℕ) (T K : ℝ) (i : ℕ) :=
  ∀ v : ℝ, cell i v → coins (value j i) T - ((i:ℝ)+1)*K ≤ stock j v T

lemma Ready.all (h : Ready C D T) (hv : 0.0005 ≤ v) :
    0.0005*T - debit C D ≤ pots v T := by
  unfold debit
  linarith only [(pots_bounds h.H h.pos hv).1,h.H.pos,h.P.pos]

lemma Ready.base (h : Ready C D T) (hj : j < 124) (hp : place j i) : Paid j T (debit C D) i := by
  intro v hv
  have hv' : 0.0005 ≤ v := by
    have h₁ : 1 ≤ i := by
      unfold place step at hp
      dsimp only at hp
      have h := Willow.row j hj
      unfold Willow.good at h
      omega
    have h₂ : (1:ℝ) ≤ i := by exact_mod_cast h₁
    linarith only [hv.1,h₂]
  have he : stock j v T = pots v T := by
    unfold stock pots
    exact sum_congr rfl fun n _ => ite_eq_left (covered.hit ⟨i,hp,hv⟩ T n)
  rw [he,value,pay,ite_eq_left hp,coins_full]
  linarith only [h.all hv',mul_nonneg (Nat.cast_nonneg i) h.safe]

lemma Ready.child (h : Ready C D T) (ht : t ∈ legs i) (hp : p ∈ batch i t T)
    (hv : cell i v) (ih : ∀ k < i, Paid j T (debit C D) k) :
    coins (branch j i t) T - (i:ℝ)*debit C D ≤ Sedge.child j T v p := by
  have hr := band_residual h.pos ht hp hv
  have hh := batch_info h.pos ht hp
  obtain ⟨h₂,h₁⟩ := mem_Ico.mp ht
  unfold Sedge.child
  split
  · have h₃ := coins_mono h.pos (branch_le j i t)
    rw [coins_full] at h₃
    have ha : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith only [h₃,h.all ((by norm_num : (0.0005:ℝ) ≤ 0.0005).trans hr.1),
      mul_le_mul_of_nonneg_right ha h.safe]
  next hn =>
    have hc : ¬ place j (i-t) := fun he =>
      hn ⟨i-t,he,hh.2.1.le,hh.2.2.1⟩
    rw [branch,ite_eq_right hc]
    have move (k : ℕ) (hk : k < i) (hc : cell k (v-lev T p))
        (hl : min (value j t) (value j (t-1)) ≤ value j k) :=
      (sub_le_sub (coins_mono h.pos hl) (mul_le_mul_of_nonneg_right
        (show (k:ℝ)+1 ≤ i by exact_mod_cast hk) h.safe)).trans (ih k hk _ hc)
    rcases hr.2 with ha|ha
    · exact move t h₁ ha (min_le_left ..)
    exact move (t-1) (by omega) ha (min_le_right ..)
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeLeg -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

lemma part_nn (j : ℕ) (v T : ℝ) (p : ℕ) : 0 ≤ part j v T p :=
  sum_nonneg fun _ _ => by split; exact mu_nonneg _; exact le_rfl

theorem Ready.leg (h : Ready C D T) (ht : t ∈ legs i) (hv : cell i v)
    (ih : ∀ k < i, Paid j T (debit C D) k) :
    0.0005*T*(coins (branch j i t) T - ((i:ℝ)+1)*debit C D) ≤ revenue j i t v T := by
  have h₁ := coins_mono h.pos (branch_le j i t)
  rw [coins_full] at h₁
  apply h.bill h₁
  let L := coins (branch j i t) T - (i:ℝ)*debit C D - 2
  by_cases hl : 0 ≤ L
  · refine (mul_le_mul_of_nonneg_right (h.flow i t) hl).trans ?_
    rw [Band.flow,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',_,_,hl'⟩ := batch_info h.pos ht hp
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (h.child ht hp hv ih) (h.share_le hp' hl' _)) (atom_nonneg _)).trans
        (lift hp' h.pos hl' v j)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.wide)
    (le_of_not_ge hl)) (sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (part_nn ..))

lemma recurrence_real (hi : i ≤ topIndex) (hp : ¬place j i) (T : ℝ) (hT : 0 < T) :
    ((i:ℝ)+1) * coins (value j i) T ≤ ∑ t ∈ legs i, coins (branch j i t) T := by
  have hh : ((i:ℝ)+1) * (value j i:ℝ) ≤ ∑ t ∈ legs i, (branch j i t : ℝ) := by
    rw [mul_comm]
    exact_mod_cast recurrence hi hp
  unfold coins Willow.size
  rw [←sum_mul,←Finset.sum_div,←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

lemma add_legs (hi : i ≤ topIndex) (hp : ¬place j i) (hT : 0 < T) (hK : 0 ≤ C) :
    ((i:ℝ)+1) * (coins (value j i) T - C) ≤
      ∑ t ∈ legs i, (coins (branch j i t) T - C) := by
  rw [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,legs,Nat.card_Ico]
  have hc : ((i-2:ℕ):ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (by omega : i-2 ≤ i+1)
  exact sub_le_sub (recurrence_real hi hp T hT) (mul_le_mul_of_nonneg_right hc hK)
end
end Linnik2.Skew.Band.Sedge

end

/- SedgePaid -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

theorem Ready.paid (h : Ready C D T) (hj : j < 124) (hi : i ≤ topIndex) :
    Paid j T (debit C D) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hp : place j i
    · exact h.base hj hp
    intro v hv
    have hT := h.pos
    apply le_of_mul_le_mul_left _ (show 0 < 0.0005*T*((i:ℝ)+1) by positivity)
    rw [mul_assoc]
    have hm := add_legs hi hp hT
      (mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) h.safe)
    refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 0.0005*T)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun t ht => h.leg ht hv (fun k hk => ih k hk (by omega))).trans ?_
    exact (budget j hT hv).trans_eq (by ring)

def edge (j : ℕ) := Willow.size (Willow.b j)

lemma edge_cell (j : ℕ) : cell (Willow.b j / step) (edge j) := by
  have h : (Willow.b j / step * step:ℕ) ≤ Willow.b j := Nat.div_mul_le_self _ _
  have h' : Willow.b j ≤ (Willow.b j / step + 1) * step := by unfold step; omega
  have hl : ((Willow.b j / step:ℕ):ℝ)*500 ≤ Willow.b j := by exact_mod_cast h
  have hr : (Willow.b j:ℝ) ≤ (((Willow.b j / step:ℕ):ℝ)+1)*500 := by exact_mod_cast h'
  unfold cell edge Willow.size
  constructor <;> linarith only [hl,hr]

lemma edge_ok (hj : j < 124) : Willow.b j / step ≤ topIndex := by
  unfold step topIndex Willow.b
  omega

lemma edge_size (hj : j < 124) : 0.43637 ≤ edge j ∧ edge j ≤ 0.4983 := by
  have hl := Willow.size_mono (show 436370 ≤ Willow.b j from Nat.le_add_right ..)
  exact ⟨(by norm_num [Willow.size] : 0.43637 ≤ Willow.size 436370).trans hl, Willow.top hj⟩

theorem Ready.win (h : Ready C D T) (hj : j < 124) :
    coins (gainAt j) T - 1001*debit C D ≤ stock j (edge j) T := by
  have hi := edge_ok hj
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (show ((Willow.b j / step:ℕ):ℝ)+1 ≤ 1001 by
      exact_mod_cast (show Willow.b j / step + 1 ≤ 1001 by unfold topIndex at hi; omega))
    h.safe) _).trans (h.paid hj hi _ (edge_cell j))

theorem harvest (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ j < 124,
      coins (gainAt j) T - ε*T ≤ stock j (edge j) T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  obtain ⟨D,hD⟩ := distribution_exists
  filter_upwards [eventually_ge_atTop (4000*C),eventually_ge_atTop (2000*D),
    eventually_ge_atTop (1001*debit C D/ε)] with T h₁ h₂ h₃
  have h : Ready C D T := ⟨hC,hD,by linarith,by linarith⟩
  intro j hj
  rw [mul_comm ε]
  exact (sub_le_sub_left ((div_le_iff₀ he).mp h₃) _).trans (h.win hj)

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeTint -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

variable {q : ℕ}
def colors : ℕ := 1000000000000000000
def tint (T : ℝ) (p : ℕ) := ⌊(colors:ℝ)*lev T p⌋₊
def fresh (T : ℝ) (n : ℕ) := Set.InjOn (tint T) (large T n)
def shade (c : ℕ) := (c:ℝ)/colors
def small : ℝ := 0.000000000000000001

lemma lev_nn (hT : 0 < T) (n : ℕ) : 0 ≤ lev T n :=
  div_nonneg (log_natCast_nonneg _) hT.le

lemma tint_le (hT : 0 < T) (p : ℕ) :
    shade (tint T p) ≤ lev T p ∧ lev T p < shade (tint T p) + small := by
  have hl : (⌊(colors:ℝ)*lev T p⌋₊:ℝ) ≤ colors*lev T p :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (lev_nn hT p))
  have hu := Nat.lt_floor_add_one ((colors:ℝ)*lev T p)
  unfold shade tint small
  norm_num only [colors,Nat.cast_ofNat] at *
  constructor <;> linarith only [hl,hu]

def bucket (T : ℝ) := primes (0.0005*T) T
def nearby (T : ℝ) (p : ℕ) :=
  (primes (log p-small*T) (log p+small*T)).filter (· ≠ p)

lemma same_tint (hT : 0 < T) (hpq : tint T p = tint T q) (hq : q.Prime) (hne : p ≠ q) :
    q ∈ nearby T p := by
  have ha := tint_le hT p
  rw [hpq] at ha
  have hb := tint_le hT q
  have hl : lev T p < lev T q + small := by linarith only [ha,hb]
  have hr : lev T q < lev T p + small := by linarith only [ha,hb]
  unfold lev at hl hr
  field_simp at hl hr
  rw [nearby,mem_filter,in_primes]
  exact ⟨⟨hq,by linarith only [hl],by linarith only [hr]⟩,hne.symm⟩

lemma large_bucket (hT : 0 < T) (hn : log n ≤ T) {p : ℕ} (he : p ∈ large T n) :
    p ∈ bucket T := by
  obtain ⟨hh,hp⟩ := mem_filter.mp he
  obtain ⟨he,hd,hne⟩ := Nat.mem_primeFactors.mp hh
  rw [bucket,in_primes]
  exact ⟨he,(lt_div_iff₀ hT).mp hp,
    (log_le_log (by exact_mod_cast he.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd))).trans hn⟩

lemma collision (hT : 0 < T) (hn : log n ≤ T) (hc : ¬ fresh T n) :
    ∃ p ∈ bucket T, ∃ q ∈ nearby T p, p*q ∣ n := by
  unfold fresh Set.InjOn at hc
  push Not at hc
  obtain ⟨p,hp,q,hq,he,hne⟩ := hc
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  obtain ⟨hq',hd',_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact ⟨p,large_bucket hT hn hp,q,same_tint hT he hq' hne,
    (Nat.coprime_primes hp' hq' |>.mpr hne).mul_dvd_of_dvd_of_dvd hd hd'⟩

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeCrowd -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

lemma mu_cost (hp : p.Prime) (h : 0.00025*T ≤ log p) :
    (0.00025*T) * mu p ≤ 2 * atom p := by
  rw [←mark_mul hp,←mul_assoc]
  refine mul_le_mul_of_nonneg_right (h.trans ?_) (mu_nonneg _)
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have he := mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ 2*(p-1:ℝ) by linarith only [hp'])
    (log_natCast_nonneg p)
  rw [mark,←mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ) < p)]
  linarith only [he]

lemma mu_range (H : Distribution D) (hT : 0 < T) (hl : 0.00025*T ≤ u) (hr : u ≤ v)
    {P : Finset ℕ} (hp : P ⊆ primes u v) :
    0.00025*T*(∑ p ∈ P, mu p) ≤ 2*(v-u+D) := by
  have hw := (abs_le.mp (H.err (by linarith : 0 ≤ u) hr)).2
  rw [mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg hp (fun p _ _ =>
    mul_nonneg (by positivity : 0 ≤ 0.00025*T) (mu_nonneg p))).trans ?_
  calc
    _ ≤ ∑ p ∈ primes u v, 2 * atom p := by
      refine sum_le_sum fun p he => ?_
      obtain ⟨hp',hb,_⟩ := in_primes.mp he
      exact mu_cost hp' (hl.trans hb.le)
    _ ≤ _ := by rw [←mul_sum]; unfold flow at hw; linarith only [hw]

lemma bucket_bound (H : Distribution D) (hT : 0 < T) (hd : D ≤ small*T) :
    ∑ p ∈ bucket T, mu p ≤ 10000 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 0.00025*T)
  have he := mu_range H hT (by linarith : 0.00025*T ≤ 0.0005*T)
    (by linarith : 0.0005*T ≤ T) (Subset.refl _)
  unfold bucket
  unfold small at hd
  linarith only [hd,hT,he]

lemma nearby_bound (H : Distribution D) (hT : 0 < T) (hd : D ≤ small*T)
    (hp : p ∈ bucket T) : ∑ q ∈ nearby T p, mu q ≤ 0.000000000000024 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 0.00025*T)
  have hp' := (in_primes.mp hp).2.1
  have he := mu_range H hT (by unfold small;linarith : 0.00025*T ≤ log p-small*T)
    (by unfold small;linarith : log p-small*T ≤ log p+small*T)
    (show nearby T p ⊆ primes _ _ from filter_subset _ _)
  unfold small at he hd
  linarith only [hd,he]
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeCollision -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def jam (v T : ℝ) := ∑ n ∈ scan v T, if fresh T n then 0 else mu n

def tap (n k : ℕ) := if k ∣ n then mu n else 0

lemma tap_nn (n k : ℕ) : 0 ≤ tap n k := by
  unfold tap
  split
  · exact mu_nonneg _
  · exact le_rfl

lemma jam_le (hT : 0 < T) (hv : v ≤ 1) :
    jam v T ≤ ∑ p ∈ bucket T, ∑ q ∈ nearby T p, share v T (p*q) := by
  change _ ≤ ∑ p ∈ bucket T, ∑ q ∈ nearby T p, ∑ n ∈ scan v T, tap n (p*q)
  have hh (p : ℕ) : (∑ q ∈ nearby T p, ∑ n ∈ scan v T, tap n (p*q)) =
      ∑ n ∈ scan v T, ∑ q ∈ nearby T p, tap n (p*q) := sum_comm
  simp_rw [hh]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have hp (p : ℕ) : 0 ≤ ∑ q ∈ nearby T p, tap n (p*q) :=
    sum_nonneg fun _ _ => tap_nn _ _
  split
  · exact sum_nonneg fun p _ => hp p
  next h =>
    obtain ⟨p,hp',q,hq,hd⟩ := collision hT
      ((scan_hi hn).trans (mul_le_of_le_one_left hT.le hv)) h
    refine le_trans ?_ (single_le_sum (fun p _ => hp p) hp')
    exact le_trans (le_of_eq (ite_eq_left (e:=0) (t:=mu n) hd).symm)
      (single_le_sum (f:=fun q => tap n (p*q)) (fun _ _ => tap_nn ..) hq)

theorem Ready.jam (h : Ready C D T) (hd : D ≤ small*T) (hv : v ≤ 1) :
    Sedge.jam v T ≤ 0.00000000024*T := by
  have hT := h.pos
  refine (jam_le hT hv).trans ?_
  have hs (p : ℕ) (hp : p ∈ bucket T) :
      (∑ q ∈ nearby T p, share v T (p*q)) ≤ mu p * (0.000000000000024*T) := by
    have h₁ := (in_primes.mp hp).1.pos
    calc
      _ ≤ ∑ q ∈ nearby T p, mu p * (mu q*T) := by
        refine sum_le_sum fun q hq => ?_
        have h₂ := (in_primes.mp (mem_filter.mp hq).1).1.pos
        rw [←mul_assoc]
        refine (share_bound h.H hT (Nat.mul_pos h₁ h₂) v).trans ?_
        exact mul_le_mul (mu_mul_le ..) (by linarith only [h.low,hT])
          (by linarith only [h.H.pos,hT]) (mul_nonneg (mu_nonneg _) (mu_nonneg _))
      _ ≤ _ := by
        rw [←mul_sum,←sum_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (nearby_bound h.P hT hd hp) hT.le) (mu_nonneg _)
  refine (sum_le_sum hs).trans ?_
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (bucket_bound h.P hT hd)
    (by positivity : 0 ≤ 0.000000000000024*T)).trans_eq (by ring)
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeCore -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def pad : ℝ := 0.000000001
def core (v T : ℝ) := win (exp ((v-0.0005+pad)*T)) (exp ((v-pad)*T))

def cleaned (j : ℕ) (T : ℝ) :=
  (core (edge j) T).filter (fun n => Squarefree n ∧ fresh T n ∧ hit j T (edge j) n)

lemma core_sub (hT : 0 < T) : core v T ⊆ scan v T := by
  unfold core scan win pad
  exact Ioc_subset_Ioc (Nat.floor_mono (exp_monotone (by linarith)))
    (Nat.floor_mono (exp_monotone (by linarith)))

lemma core_size (h : Harmonic C) (hT : 0 < T) (hv : 0.0005 ≤ v) :
    (0.0005-2*pad)*T - 2*C ≤ ∑ n ∈ core v T, mu n := by
  have hp : 1 ≤ exp ((v-0.0005+pad)*T) :=
    one_le_exp_iff.mpr (mul_nonneg (by unfold pad; linarith) hT.le)
  have hl : exp ((v-0.0005+pad)*T) ≤ exp ((v-pad)*T) :=
    exp_monotone (by unfold pad;linarith)
  have he := h.lower hp hl
  rw [←exp_sub,log_exp] at he
  exact le_trans (le_of_eq (by ring)) he

lemma cleanup (j : ℕ) (hT : 0 < T) :
    stock j (edge j) T + (∑ n ∈ core (edge j) T, mu n) ≤
      pots (edge j) T + jam (edge j) T + ∑ n ∈ cleaned j T, mu n := by
  let S := scan (edge j) T
  have h₁ : core (edge j) T ⊆ S := core_sub hT
  have h₂ : cleaned j T ⊆ S := (filter_subset ..).trans h₁
  have e {U : Finset ℕ} (hs : U ⊆ S) : S.filter (· ∈ U) = U :=
    Finset.ext fun n => by rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)
  rw [← e h₁,←e h₂,sum_filter,sum_filter]
  dsimp only [S]
  unfold stock pots jam
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hn := mu_nonneg n
  by_cases hq : Squarefree n
  · by_cases hf : fresh T n <;> by_cases hh : hit j T (edge j) n <;>
      by_cases hc : n ∈ core (edge j) T <;>
      simp [cleaned,hq,hf,hh,hc] <;> linarith only [hn]
  have he : mu n = 0 := by rw [mu,ite_eq_right hq]
  simp [he]

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeZone -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def zone (j : ℕ) (u : ℝ) := Willow.inner j u ∨ Willow.inner j (edge j - u)
lemma zone.flip (h : zone j u) : zone j (edge j-u) := by
  rw [zone,sub_sub_cancel]
  exact Or.symm h

lemma zone_bounds (hj : j < 124) (h : zone j u) : 0.0005 ≤ u ∧ u + 0.0005 ≤ edge j := by
  have hh := Willow.constraints hj
  unfold zone Willow.inner edge at *
  rcases h with (h|h)|(h|h) <;> constructor <;> linarith

lemma joined (he : Willow.y j = Willow.z j) (hw : 2*Willow.w j = Willow.b j)
    (hl : Willow.size (Willow.x j) ≤ u) (hr : Willow.size (Willow.x j) ≤ edge j-u) :
    zone j u := by
  have hm : 2*Willow.size (Willow.w j) = edge j := by
    unfold Willow.size edge
    rw [←hw]
    unfold Willow.size
    push_cast
    ring
  have test (v : ℝ) (a : Willow.size (Willow.x j) ≤ v) (b : 2*v ≤ edge j) : Willow.inner j v := by
    rcases le_total v (Willow.size (Willow.y j)) with h|h
    · exact Or.inl ⟨a,h⟩
    rw [he] at h
    exact Or.inr ⟨h,by linarith⟩
  rcases le_total (2*u) (edge j) with h|h
  · exact Or.inl (test _ hl h)
  exact Or.inr (test _ hr (by linarith))

lemma below_size {m n : ℕ} (h : m < n) :
    Willow.size m + 0.000001 ≤ Willow.size n := by
  have e := Willow.size_mono (show m+1 ≤ n from h)
  unfold Willow.size at *
  push_cast at *
  linarith only [e]

theorem zone_of_near (h : covered j v) (he : |u-v| ≤ pad) : zone j u := by
  obtain ⟨i,hp,h1,h2⟩ := h
  have hs : Willow.size (i*step) - pad ≤ u ∧ u ≤ Willow.size ((i+1)*step) + pad := by
    unfold Willow.size step
    rw [abs_le] at he
    push_cast
    constructor <;> linarith only [h1,h2,he]
  have hd (a b : ℕ) : Willow.size (a+b) = Willow.size a + Willow.size b := by
    unfold Willow.size; push_cast; ring
  unfold place at hp
  dsimp only at hp
  unfold pad at hs
  rcases hp with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨hy,l,r,hw⟩ <;>
    have hL := below_size l <;> have hR := below_size r <;> try simp only [hd] at hL hR
  · exact Or.inl (Or.inl ⟨by linarith,by linarith⟩)
  · exact Or.inl (Or.inr ⟨by linarith,by linarith⟩)
  · unfold zone edge Willow.inner
    exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  · unfold zone edge Willow.inner
    exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  · apply joined hy hw
    · linarith
    unfold edge;linarith
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeStamp -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

variable {M S : Finset ℕ}
def stamp (T : ℝ) (n : ℕ) := (large T n).image (tint T)
def indexSet := (Iic colors).powerset
def face (S : Finset ℕ) := ∑ c ∈ S, shade c

lemma large_gives (hp : p ∈ large T n) :
    p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ 0.0005 < lev T p := by
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primeFactors.mp h).1,(Nat.mem_primeFactors.mp h).2.1,
    (Nat.mem_primeFactors.mp h).2.2,h'⟩

lemma stamp_in (hT : 0 < T) (hn : log n ≤ T) : stamp T n ∈ indexSet := by
  rw [indexSet,mem_powerset]
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  have hl := (in_primes.mp (large_bucket hT hn hp)).2.2
  have he := (tint_le hT p).1.trans ((div_le_iff₀ hT).mpr
    (by simpa using hl : log p ≤ 1*T))
  rw [shade,div_le_iff₀ (by norm_num [colors]),one_mul] at he
  exact mem_Iic.mpr (by exact_mod_cast he)

lemma subset_primes (h : M ⊆ large T n) : M ⊆ n.primeFactors :=
  h.trans (filter_subset ..)

lemma logs_le (hT : 0 < T) (hn : 0 < n) (h : M ⊆ n.primeFactors) :
    ∑ p ∈ M, lev T p ≤ lev T n := by
  unfold lev
  rw [←sum_div]
  have hp (p) (e : p ∈ M) := (Nat.prime_of_mem_primeFactors (h e)).pos
  have he := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ id h).trans n.prod_primeFactors_dvd)
  rw [←log_prod (fun p e => Nat.cast_ne_zero.mpr (hp p e).ne'),←Nat.cast_prod]
  exact div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast prod_pos hp) (by exact_mod_cast he)) hT.le

lemma large_bound (hT : 0 < T) (hn : 0 < n) (hl : log n ≤ T) (h : M ⊆ large T n) :
    (M.card:ℝ) ≤ 2000 := by
  have hb : (∑ _p ∈ M, (0.0005:ℝ)) ≤ ∑ p ∈ M, lev T p :=
    sum_le_sum fun p hp => (large_gives (h hp)).2.2.2.le
  have ht := (hb.trans (logs_le hT hn (subset_primes h))).trans
    (show lev T n ≤ 1 from (div_le_iff₀ hT).mpr (by simpa))
  rw [sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

theorem round_face (hT : 0 < T) (hn : 0 < n) (hl : log n ≤ T) (hf : fresh T n)
    (h : M ⊆ large T n) : face (M.image (tint T)) ≤ ∑ p ∈ M, lev T p ∧
    (∑ p ∈ M, lev T p) ≤ face (M.image (tint T)) + pad := by
  rw [face,sum_image (hf.mono (show (M : Set ℕ) ⊆ large T n from h))]
  refine ⟨sum_le_sum (fun p _ => (tint_le hT p).1),?_⟩
  refine (sum_le_sum fun p (_ : p ∈ M) => (tint_le hT p).2.le).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold small pad
  linarith only [large_bound hT hn hl h]

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeChoice -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}
variable {M S A B : Finset ℕ} {q r : ℕ}

def viable (j : ℕ) (A : Finset ℕ) := ∃ S ⊆ A, zone j (face S)

def pick (j : ℕ) (A : Finset ℕ) :=
  if h : viable j A then Classical.choose h else ∅

lemma viable.ok (h : viable j A) :
    pick j A ⊆ A ∧ zone j (face (pick j A)) := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

lemma viable.of_hit (hT : 0 < T) (hn : 0 < n) (hl : log n ≤ T)
    (hf : fresh T n) (he : hit j T (edge j) n) : viable j (stamp T n) := by
  obtain ⟨M,hM,h⟩ := he
  have h₁ := round_face hT hn hl hf hM
  refine ⟨M.image (tint T),image_subset_image hM,?_⟩
  rcases h with h|h
  · exact zone_of_near h (abs_le.mpr ⟨by linarith [h₁,show 0 ≤ pad by unfold pad;norm_num],
      by linarith [h₁,show 0 ≤ pad by unfold pad;norm_num]⟩)
  have ha : 0 ≤ pad := by norm_num [pad]
  have hz : zone j (edge j - face (M.image (tint T))) :=
    zone_of_near h (abs_le.mpr ⟨by linarith,by linarith⟩)
  simpa only [sub_sub_cancel] using hz.flip

def cluster (j : ℕ) (T : ℝ) (A : Finset ℕ) :=
  (cleaned j T).filter (fun n => stamp T n = A)

lemma clean_data (hj : j < 124) (hT : 0 < T) (hn : n ∈ cleaned j T) :
    0 < n ∧ log n ≤ T ∧ stamp T n ∈ indexSet ∧ viable j (stamp T n) := by
  obtain ⟨hc,_,hf,he⟩ := mem_filter.mp hn
  have h := core_sub hT hc
  have l := (scan_hi h).trans (mul_le_of_le_one_left hT.le
    ((edge_size hj).2.trans (by norm_num)))
  exact ⟨scan_pos h,l,stamp_in hT l,viable.of_hit hT (scan_pos h) l hf he⟩

lemma cluster.data (hj : j < 124) (hT : 0 < T) (hn : n ∈ cluster j T A) :
    0 < n ∧ log n ≤ T ∧ A ∈ indexSet ∧ viable j A := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hn
  exact clean_data hj hT h

lemma clean_bounds (hT : 0 < T) (hn : n ∈ cleaned j T) :
    edge j - 0.0005 + pad < lev T n ∧ lev T n ≤ edge j - pad := by
  have hx := (mem_filter.mp hn).1
  have hp : 0 < (n:ℝ) := by exact_mod_cast scan_pos (core_sub hT hx)
  have ht := (in_win (by positivity)).mp hx
  rw [lev,lt_div_iff₀ hT,div_le_iff₀ hT,lt_log_iff_exp_lt hp,log_le_iff_le_exp hp]
  exact ht
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeParts -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}
variable {M S A B : Finset ℕ} {q r : ℕ}

def takeSet (T : ℝ) (S : Finset ℕ) (n : ℕ) :=
  (large T n).filter (fun p => tint T p ∈ S)

def restSet (T : ℝ) (S : Finset ℕ) (n : ℕ) := n.primeFactors \ takeSet T S n

def left (T : ℝ) (S : Finset ℕ) (n : ℕ) := Ram.mass (takeSet T S n)
def right (T : ℝ) (S : Finset ℕ) (n : ℕ) := Ram.mass (restSet T S n)

lemma take_small (T : ℝ) (S : Finset ℕ) (n : ℕ) : takeSet T S n ⊆ large T n :=
  filter_subset ..

lemma take_good (T : ℝ) (S : Finset ℕ) (n : ℕ) : Ram.Good (takeSet T S n) :=
  fun _ hp => (large_gives (take_small _ _ _ hp)).1

lemma rest_good (T : ℝ) (S : Finset ℕ) (n : ℕ) : Ram.Good (restSet T S n) :=
  fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

lemma left_pos (T : ℝ) (S : Finset ℕ) (n : ℕ) : 0 < left T S n := (take_good T S n).pos
lemma right_pos (T : ℝ) (S : Finset ℕ) (n : ℕ) : 0 < right T S n := (rest_good T S n).pos

lemma rejoin (hn : Squarefree n) (T : ℝ) (S : Finset ℕ) :
    left T S n * right T S n = n := by
  unfold left right restSet Ram.mass
  rw [mul_comm,prod_sdiff (subset_primes (take_small ..)),Nat.prod_primeFactors_of_squarefree hn]

lemma parts_free (T : ℝ) (S : Finset ℕ) (n m : ℕ) :
    (left T S n).Coprime (right T S m) := by
  rw [left,Ram.mass,Nat.coprime_prod_left_iff]
  intro p hp
  refine (rest_good T S m).coprime ?_ (take_good _ _ _ p hp)
  intro he
  obtain ⟨h,h'⟩ := mem_sdiff.mp he
  obtain ⟨hl,hs⟩ := mem_filter.mp hp
  exact h' (mem_filter.mpr ⟨mem_filter.mpr ⟨h,(mem_filter.mp hl).2⟩,hs⟩)

lemma take_stamp (h : S ⊆ stamp T n) : (takeSet T S n).image (tint T) = S := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  intro hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (h hp)
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hp⟩,rfl⟩

lemma stamp_mul (hn : 0 < n) (hm : 0 < m) (T : ℝ) :
    stamp T (n*m) = stamp T n ∪ stamp T m := by
  rw [stamp,large,Nat.primeFactors_mul hn.ne' hm.ne',filter_union,image_union]
  rfl

lemma left_stamp (h : S ⊆ stamp T n) : stamp T (left T S n) = S := by
  have he : (left T S n).primeFactors = takeSet T S n := Nat.primeFactors_prod (take_good T S n)
  rw [stamp,large,he,filter_eq_self.mpr (fun _ hp =>
    (large_gives (take_small _ _ _ hp)).2.2.2)]
  exact take_stamp h

end
end Linnik2.Skew.Band.Sedge

end

/- SedgeRows -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}
variable {M S A B : Finset ℕ} {q r : ℕ}

lemma retrieve (T : ℝ) (S : Finset ℕ) (n m : ℕ) :
    left T S (left T S n * right T S m) = left T S n := by
  have hl : (left T S n).primeFactors = takeSet T S n := Nat.primeFactors_prod (take_good T S n)
  have hr : (right T S m).primeFactors = restSet T S m := Nat.primeFactors_prod (rest_good T S m)
  apply congrArg Ram.mass
  rw [takeSet,large,Nat.primeFactors_mul (left_pos T S n).ne' (right_pos T S m).ne', hl,hr]
  ext p
  constructor
  · intro hp
    obtain ⟨ht,hs⟩ := mem_filter.mp hp
    obtain ⟨ha,hz⟩ := mem_filter.mp ht
    rcases mem_union.mp ha with he | he
    · exact he
    obtain ⟨hm,hk⟩ := mem_sdiff.mp he
    exact (hk (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hz⟩,hs⟩)).elim
  · intro hp
    obtain ⟨ht,hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_union.mpr (Or.inl hp),(mem_filter.mp ht).2⟩,hs⟩

def first (j : ℕ) (T : ℝ) (A : Finset ℕ) :=
  (cluster j T A).image (left T (pick j A))
def last (j : ℕ) (T : ℝ) (A : Finset ℕ) :=
  (cluster j T A).image (right T (pick j A))
def pairBlock (j : ℕ) (T : ℝ) (A : Finset ℕ) := first j T A ×ˢ last j T A
def combine (p : ℕ × ℕ) := p.1*p.2
def block (j : ℕ) (T : ℝ) (A : Finset ℕ) := (pairBlock j T A).image combine

lemma first_gives (hp : p ∈ first j T A) :
    ∃ n ∈ cluster j T A, left T (pick j A) n = p := mem_image.mp hp
lemma last_gives (hp : p ∈ last j T A) :
    ∃ n ∈ cluster j T A, right T (pick j A) n = p := mem_image.mp hp

lemma pair_free (hp : p ∈ first j T A) (hq : q ∈ last j T A) : p.Coprime q := by
  obtain ⟨n,_,rfl⟩ := first_gives hp
  obtain ⟨m,_,rfl⟩ := last_gives hq
  exact parts_free ..

lemma pair_inj (j : ℕ) (T : ℝ) (A : Finset ℕ) :
    Set.InjOn combine (pairBlock j T A) := by
  rintro ⟨p,q⟩ hx ⟨r,m⟩ hy he
  obtain ⟨n,_,rfl⟩ := first_gives (mem_product.mp hx).1
  obtain ⟨s,_,rfl⟩ := last_gives (mem_product.mp hx).2
  obtain ⟨k,_,rfl⟩ := first_gives (mem_product.mp hy).1
  obtain ⟨t,_,rfl⟩ := last_gives (mem_product.mp hy).2
  have hh := congrArg (left T (pick j A)) he
  simp only [combine,retrieve] at hh
  unfold combine at he
  simp only at he
  rw [hh] at he ⊢
  rw [Nat.eq_of_mul_eq_mul_left (left_pos ..) he]

lemma block_stamp (hj : j < 124) (hT : 0 < T) (hn : n ∈ block j T A) :
    stamp T n = A := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hn
  obtain ⟨k,hk,rfl⟩ := first_gives (mem_product.mp hpq).1
  obtain ⟨m,hm,rfl⟩ := last_gives (mem_product.mp hpq).2
  have hs := (cluster.data hj hT hk).2.2.2.ok.1
  have eq : stamp T (left T (pick j A) k) = stamp T (left T (pick j A) m) := by
    rw [left_stamp (by rw [(mem_filter.mp hk).2]; exact hs),
      left_stamp (by rw [(mem_filter.mp hm).2]; exact hs)]
  rw [combine,stamp_mul (left_pos ..) (right_pos ..),eq,←stamp_mul (left_pos ..) (right_pos ..),
    rejoin (mem_filter.mp (mem_filter.mp hm).1).2.1]
  exact (mem_filter.mp hm).2
end
end Linnik2.Skew.Band.Sedge

end

/- SedgeExtent -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}
variable {M S A B : Finset ℕ} {q r : ℕ}

def position (j : ℕ) (A : Finset ℕ) := face (pick j A)

lemma lev_mul (T : ℝ) (hp : 0 < p) (hq : 0 < q) :
    lev T (p*q) = lev T p + lev T q := by
  unfold lev
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]

lemma left_bounds (hj : j < 124) (hT : 0 < T) (hn : n ∈ cluster j T A) :
    position j A ≤ lev T (left T (pick j A) n) ∧
    lev T (left T (pick j A) n) ≤ position j A + pad := by
  obtain ⟨hp,hl,_,hs⟩ := cluster.data hj hT hn
  obtain ⟨hc,he⟩ := mem_filter.mp hn
  have hb := round_face hT hp hl (mem_filter.mp hc).2.2.1 (take_small T (pick j A) n)
  rw [take_stamp (by rw [he]; exact hs.ok.1)] at hb
  have heq : lev T (left T (pick j A) n) = ∑ p ∈ takeSet T (pick j A) n, lev T p := by
    unfold lev left Ram.mass
    rw [←sum_div,Nat.cast_prod,log_prod (fun p h => Nat.cast_ne_zero.mpr
      (take_good T (pick j A) n p h).ne_zero)]
  rw [heq]
  exact hb

lemma right_bounds (hj : j < 124) (hT : 0 < T) (hn : n ∈ cluster j T A) :
    edge j - 0.0005 - position j A < lev T (right T (pick j A) n) ∧
    lev T (right T (pick j A) n) ≤ edge j - position j A - pad := by
  have hl := left_bounds hj hT hn
  have hc := (mem_filter.mp hn).1
  have hh := clean_bounds hT hc
  have he := lev_mul T (left_pos T (pick j A) n) (right_pos T (pick j A) n)
  rw [rejoin (mem_filter.mp hc).2.1] at he
  constructor <;> linarith

lemma in_scan (hT : 0 < T) (hn : 0 < n) :
    n ∈ scan v T ↔ v-0.0005 < lev T n ∧ lev T n ≤ v := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [scan,in_win (exp_pos _).le,lev,lt_div_iff₀ hT,div_le_iff₀ hT,
    lt_log_iff_exp_lt hp,log_le_iff_le_exp hp]

theorem block_sub (hj : j < 124) (hT : 0 < T) :
    block j T A ⊆ scan (edge j) T := by
  intro n hn
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hn
  obtain ⟨k,hk,rfl⟩ := first_gives (mem_product.mp hpq).1
  obtain ⟨m,hm,rfl⟩ := last_gives (mem_product.mp hpq).2
  have hl := left_bounds hj hT hk
  have hr := right_bounds hj hT hm
  apply (in_scan hT (Nat.mul_pos (left_pos ..) (right_pos ..))).mpr
  rw [lev_mul T (left_pos ..) (right_pos ..)]
  constructor <;> linarith

end
end Linnik2.Skew.Band.Sedge

end

/- WillowCost -/
section
/- GramChi -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (tau)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma clean_chi (h : Squarefree q) (n : ℤ) : wave q n = Ram.chi q.primeFactors n := by
  rw [wave_factors h,Ram.chi]
  refine prod_congr rfl fun p hp => ?_
  simp only [Ram.c_val (Nat.prime_of_mem_primeFactors hp),aloc,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd]

lemma good_pf (q : ℕ) : Ram.Good q.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

lemma tau_pf (h : Squarefree q) : (2:ℝ)^q.primeFactors.card ≤ tau q := by
  have hs : q.primeFactors.powerset.image Ram.mass ⊆ q.divisors := by
    intro p hp
    obtain ⟨v,e,rfl⟩ := mem_image.mp hp
    exact Nat.mem_divisors.mpr ⟨(Ram.mass_dvd (mem_powerset.mp e)).trans
      (Nat.prod_primeFactors_dvd _),h.ne_zero⟩
  have hi : Set.InjOn Ram.mass q.primeFactors.powerset :=
    fun _ he _ hf => Ram.good_inj ((good_pf q).sub (mem_powerset.mp he))
      ((good_pf q).sub (mem_powerset.mp hf))
  have ht := card_le_card hs
  rw [card_image_of_injOn hi,card_powerset] at ht
  unfold tau
  exact_mod_cast ht

lemma cross_good (ha : Ram.Good A) (hb : Ram.Good B) : Ram.Good (A∪B) :=
  fun _ hp => (mem_union.mp hp).elim (ha _) (hb _)

lemma cross_cap (ha : Ram.Good A) (x : ℤ) :
    |Ram.chi A x * Ram.chi B x| ≤ |Ram.chi (A∪B) x| := by
  simp only [Ram.chi]
  rw [←prod_union_inter,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Ram.chi_cap (ha.sub inter_subset_left) x)

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramPair -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma cycle_uv (A B : Finset ℕ) :
    Ram.Cycle (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) :=
  ((Ram.chi_cycle A).extend (Ram.mass_dvd subset_union_left)).mul
    ((Ram.chi_cycle B).extend (Ram.mass_dvd subset_union_right))

lemma cross_uv (ha : Ram.Good A) (hb : Ram.Good B) :
    Ram.avg (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) =
      if A = B then Ram.wt 0 A else 0 := by
  have : NeZero (Ram.mass A*Ram.mass B) := ⟨(Nat.mul_pos ha.pos hb.pos).ne'⟩
  have h : Ram.mass (A∪B) ∣ Ram.mass A * Ram.mass B := by
    rw [Ram.mass,Ram.mass,Ram.mass,←prod_union_inter]
    exact dvd_mul_right _ _
  rw [←Ram.avg_dvd (cross_good ha hb).pos (cycle_uv A B) h,←Ram.cross ha hb 0]
  have he (i : ℤ) : Ram.chi B ((0:ℕ)-i) = Ram.chi B i := by
    simp only [Nat.cast_zero,zero_sub,Ram.chi]
    exact prod_congr rfl (fun _ e => Ram.c_sign (hb _ e) _)
  simp only [he]

theorem interval_uv (ha : Ram.Good A) (hb : Ram.Good B) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, Ram.chi A (w+i) * Ram.chi B (w+i)) -
      X * (if A = B then Ram.wt 0 A else 0)| ≤ 2 * 2^A.card * (2:ℝ)^B.card := by
  have hp := (cross_good ha hb).pos
  have : NeZero (Ram.mass (A∪B)) := ⟨hp.ne'⟩
  have h := Ram.interval_error (cycle_uv A B) X w
  rw [cross_uv ha hb] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Ram.avg_mono _
    (fun x => cross_cap (B:=B) ha x)) (by positivity)).trans ?_)
  rw [Ram.chi_abs (cross_good ha hb),mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))
    (by norm_num)

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramInterval -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma ram_zero (hq : Squarefree q) : Ram.wt 0 q.primeFactors = mu q := by
  rw [Ram.wt,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,←prod_inv_distrib]
  simp only [Ram.factor,dvd_zero,↓reduceIte,one_div]

lemma factors_eq (hq : Squarefree q) (hr : Squarefree r) :
    q.primeFactors = r.primeFactors ↔ q = r := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [←Nat.prod_primeFactors_of_squarefree hq,h,Nat.prod_primeFactors_of_squarefree hr]

lemma raw_gram (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, wave q (w+i) * wave r (w+i)) -
      X * (if q=r then mu q else 0)| ≤ 2 * tau q * tau r := by
  have h := tau_nonneg q
  have h' := tau_nonneg r
  by_cases hq : Squarefree q
  · by_cases hr : Squarefree r
    · have e := interval_uv (good_pf q) (good_pf r) X w
      rw [ram_zero hq] at e
      simp only [factors_eq hq hr] at e
      simp only [clean_chi hq,clean_chi hr]
      exact e.trans (mul_le_mul (mul_le_mul_of_nonneg_left (tau_pf hq) zero_le_two)
        (tau_pf hr) (by positivity) (by positivity))
    have ne : q ≠ r := by rintro rfl; exact hr hq
    simp only [wave_non hr,ne,Pi.zero_apply,mul_zero,sum_const_zero,↓reduceIte,sub_zero,abs_zero]
    positivity
  simp only [wave_non hq,Pi.zero_apply,zero_mul,sum_const_zero,mu,ite_eq_right hq,ite_self,
    mul_zero,sub_zero,abs_zero]
  positivity

lemma term_gram (f : ℕ → ℝ) (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, f q * wave q (w+i) * (f r * wave r (w+i))) -
      (if q=r then X * (mu q * f q ^ 2) else 0)| ≤
      2 * (|f q| * tau q) * (|f r| * tau r) := by
  simp_rw [mul_mul_mul_comm (f q) _ (f r),←mul_sum]
  have e : (if q=r then X * (mu q * f q ^ 2) else 0) =
      f q * f r * (X * (if q=r then mu q else 0)) := by
    split
    · rename_i hh; rw [hh];ring
    · ring
  rw [e,←mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (raw_gram q r X w) (by positivity)).trans_eq (by ring)

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramPulse -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg moment)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def worth (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q
def gram (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q^2

lemma pulse_gram (A : Finset ℕ) (f : ℕ → ℝ) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (∑ q ∈ A, |f q| * tau q)^2 := by
  have e (q) (hq : q ∈ A) :
      X * (mu q * f q ^ 2) = ∑ r ∈ A, if q=r then X * (mu q * f q ^ 2) else 0 := by
    simp [hq]
  rw [gram,mul_sum,sum_congr rfl e]
  simp only [pulse,sq (∑ _ ∈ _, _),sum_mul_sum]
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun r _ => (term_gram f q r X w).trans_eq (mul_assoc _ _ _)

theorem pulse_calc {C : ℝ} (hs : A ⊆ Icc 1 R) (hc : 0 ≤ C) (hf : ∀ q ∈ A, |f q| ≤ C)
    (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (C*(R*(1+log R)^2))^2 := by
  refine (pulse_gram _ _ _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (tau_nonneg _))) ?_ 2) zero_le_two)
  calc
    _ ≤ ∑ q ∈ A, C * tau q := sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (hf q h) (tau_nonneg q)
    _ ≤ ∑ q ∈ Icc 1 R, C * tau q :=
      sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => mul_nonneg hc (tau_nonneg q))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (by simpa using moment R 1) hc

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramTiny -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def rounding (C : ℝ) (R : ℕ) := 2 * (C*((R:ℝ)*(1+log R)^2))^2

lemma log_small : ∀ᶠ X : ℕ in atTop, (log X)^4 ≤ (X:ℝ)^(0.0001:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.0001)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hh.eventually_lt_const zero_lt_one] with X hx h
  simp only [Function.comp_apply, Real.rpow_natCast] at h
  exact ((div_lt_one (by positivity)).mp h).le

theorem tiny (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, rounding C (limit X) ≤ ε * X := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00328)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,log_small,h.eventually_ge_atTop (32*C^2/ε)] with X H hl hm
  have hp : 0 < (X:ℝ) := by exact_mod_cast H.pos
  have hr : 0 < (limit X:ℝ) := by exact_mod_cast (by have := H.lower;omega : 0 < limit X)
  have ha := log_le_log hr (Nat.cast_le.mpr (H.lengths.2.1.trans H.length_le))
  have hh : (1+log (limit X))^4 ≤ 16 * (log X)^4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
      (by linarith [H.log] : 1+log (limit X) ≤ 2*log X) 4).trans_eq (by ring)
  have hb : (limit X:ℝ) ≤ (X:ℝ)^(0.49831:ℝ) := by
    rw [show (0.49831:ℝ) = 0.4983 + 0.00001 by norm_num]
    exact ceiling_size H.pos H.log (by norm_num)
  have hc : 32*C^2 ≤ ε * (X:ℝ)^(0.00328:ℝ) := by
    rw [mul_comm ε];exact (div_le_iff₀ he).mp hm
  calc
    _ = 2*C^2*(limit X:ℝ)^2*(1+log (limit X))^4 := by unfold rounding;ring
    _ ≤ 2*C^2*((X:ℝ)^(0.49831:ℝ))^2*(16*(X:ℝ)^(0.0001:ℝ)) := by
      apply mul_le_mul _ (hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)
        (by positivity)
      gcongr
    _ = 32*C^2*((X:ℝ)^(0.99672:ℝ)) := by
      rw [← rpow_mul_natCast hp.le,show (0.99672:ℝ) = 0.49831*((2:ℕ):ℝ)+0.0001 by norm_num,
        rpow_add hp]
      ring
    _ ≤ ε * (X:ℝ)^(0.00328:ℝ) * (X:ℝ)^(0.99672:ℝ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hp,show (0.00328:ℝ)+0.99672 = 1 by norm_num,rpow_one]

end
end Linnik2.Skew.Band.Willow.Mean
end

end

/- WillowAdmit -/
section
/- RowBulk -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg fourth)
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.le (h : Controlled R F) (hr : R ≤ X) {n : ℤ} (hn : n ≠ 0) :
    |F n| ≤ tau n.natAbs * mass X := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  exact pulse_abs (hm.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr))) hf hn

lemma cheap : ∀ᶠ X : ℕ in atTop, mass X ≤ 2*log X := by
  obtain ⟨C,_,hc⟩ := mass_asymptotic
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop C] with X hx ht
  change C ≤ log X at ht
  linarith [(abs_le.mp (hc (by exact_mod_cast hx : (1:ℝ) ≤ X))).2]

lemma Paired.le (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) (n : ℤ) :
    |trim F n| ≤ tau n.natAbs ^ 2 * (4*log X) := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  have hp : 0 < log X := by linarith [H.log]
  have ht := tau_nonneg n.natAbs
  by_cases hn : n = 0
  · rw [trim,ite_eq_left hn,abs_zero]; positivity
  obtain ⟨_,hl,hs⟩ := H.lengths
  have hb := mul_le_mul_of_nonneg_left hc ht
  rw [trim,ite_eq_right hn,normalize,abs_div,abs_of_pos hp,Pi.mul_apply,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    ((hf.le (hl.trans H.length_le) hn).trans hb) ((hg.le (hs.trans H.length_le) hn).trans hb)
      (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

lemma Paired.bulk (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ 2 * ((5*X:ℕ)*(1+log (5*X:ℕ))^16 * (4*log X)^2) := by
  let g := fun n => tau n ^ 4 * (4*log X)^2
  have hg (n) : 0 ≤ g n := mul_nonneg (by positivity) (sq_nonneg _)
  have hz : g 0 = 0 := by simp [g,tau]
  refine le_trans (b:=∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have e := h.le H hc n
    exact (sq_le_sq' ((abs_le.mp e).1) (abs_le.mp e).2).trans_eq (by unfold g; ring)
  · refine (both_signs g hg hz X).trans ?_
    unfold g
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (fourth _) (sq_nonneg _)) zero_le_two

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowSmall -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem narrow {L : ℕ} {h : ℤ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hr : (R:ℝ) ≤ (X:ℝ)^(0.1265:ℝ))
    (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h L R R := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y := zero_lt_one.trans_le x
  refine ⟨hh,?_,ha,?_,?_,le_rfl,hL,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hL.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hr.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · refine (mul_self_le_mul_self (by positivity) hr).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hL hr (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.6248:ℝ))^3*((X:ℝ)^(0.1265:ℝ))^3*((X:ℝ)^(0.1265:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.6248:ℝ))*((X:ℝ)^(0.1265:ℝ))^4*((X:ℝ)^(0.1265:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ (X:ℝ)^(0.1265:ℝ)*((X:ℝ)^(0.1265:ℝ))^2 := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast y.le, ←Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hr hL (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowCross -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Short_extend {B : ℝ} (h : ShortPoly R B F) (hb : 0 ≤ B) (hr : R ≤ S) :
    ShortPoly S B F := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨_,(pad_series hr a).symm,fun q hq => ?_⟩
  split
  next he => exact ha q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,he⟩)
  next => rwa [abs_zero]

theorem cross (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {T L R : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.1265:ℝ) →
      2 ≤ R → R ≤ L → 1 ≤ T → (∀ d ∈ Icc 1 L, d ∣ T) →
      ∀ {B D : ℝ} {f g : ℤ → ℝ}, 0 ≤ B → 0 ≤ D → ShortPoly L B f → ShortPoly R D g →
      ‖gap w X T h f g‖ ≤ B * D * (K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := High.shifted w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X e hX
  rintro T L R h hh ha hL hR hr hl ht hm B D f g hB hD ⟨α,rfl,hα⟩ ⟨b,rfl,hb⟩
  let β (n : ℕ) := if n ≤ R then b n else 0
  have hz : ∀ n, R < n → β n = 0 := fun _ hn => ite_eq_right (not_le.mpr hn)
  rw [← pad_series hl b,gap_lift w hw hX ht hm,short_bilinear hr hl _ β hz]
  have hc := e (narrow hX hL hR hh ha) hB hD zero_le_one
    (fun q => α q) (fun a => β a) (fun l => if l = 1 then 1 else 0)
    (fun q hq => by simpa using hα q hq)
    (fun a ha' => by simpa [β,(mem_Icc.mp ha').2] using hb a ha')
    (fun _ _ => by split <;> simp)
  rw [mul_one] at hc
  exact hc

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowPoly -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.short (h : Controlled R F) {B : ℝ} (hb : Budget R B) (hr : 2 ≤ R) :
    ShortPoly R (B^3) F := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  have ha (x : ℝ) : |pack R M f x| ≤ 1 := by
    unfold pack
    split
    next he => exact hf _ he.2
    next => simp
  refine ⟨coef (pack R M f) R,?_,fun _ hq => hb.coefficient ha hq⟩
  funext n
  rw [←bsum_series _ hr (pack_zero _ _ _),pack_sum hr hm]

lemma Paired.short (h : Paired X F) (H : Large X) {B : ℝ} (hb : Budget X B) :
    ShortPoly (length X) (B^8) F := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  obtain ⟨hs,hl,hr⟩ := H.lengths
  obtain ⟨α,rfl,hα⟩ := hf.short (hb.smaller (hl.trans H.length_le)) H.lower
  obtain ⟨β,rfl,hβ⟩ := hg.short (hb.smaller (hr.trans H.length_le)) hs
  let c := prodCoef (limit X) (smoothLength X) α β
  refine ⟨fun q => c q / log X,?_,?_⟩
  · funext n
    rw [normalize,Pi.mul_apply,←prod_series,length]
    change series _ c n / _ = _
    simp only [series,sum_div]
    exact sum_congr rfl fun _ _ => by split <;> simp
  · intro q hq
    have h1 : 1 ≤ log X := by linarith [H.log]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le h1)]
    exact (div_le_self (abs_nonneg _) h1).trans
      (prod_cost (j:=3) (k:=3) hb (Icc_subset_Icc le_rfl H.length_le hq) hα hβ)

theorem coefficients :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ F, Paired X F →
      ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F := by
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/8) (by norm_num)
  refine ⟨D^8,one_le_pow₀ hD,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with X h hx
  intro F hf
  have e := hf.short h (hd X hx)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/8:ℝ)*(↑(8:ℕ):ℝ) = 0.000001 by norm_num] at e
  exact e

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowEnds -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem at_origin {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    |f 0| * |g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) := by
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : 0 ≤ D*(X:ℝ)^(0.000001:ℝ) := by positivity
  calc
    _ ≤ (L * (D*(X:ℝ)^(0.000001:ℝ))) * (h.natAbs * (D*(X:ℝ)^(0.000001:ℝ))) :=
      mul_le_mul (hf.eval h₁ _) (hg.eval_ne h₁ hh) (abs_nonneg _) (by positivity)
    _ ≤ ((X:ℝ)^(0.6248:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) *
        ((X:ℝ)^(0.0627:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) := by gcongr
    _ = D^2 * ((X:ℝ)^(0.6248:ℝ) * (X:ℝ)^(0.0627:ℝ) *
        (X:ℝ)^(0.000001:ℝ) * (X:ℝ)^(0.000001:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)) (sq_nonneg _)

theorem trim_large {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) :
    |realPair w X (trim f) g h - realPair w X f g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) ∧
    |realPair w X (trim f) (trim f) h - realPair w X f f h| ≤
      (D^2+D^2) * (X:ℝ)^(0.999999:ℝ) := by
  refine ⟨(trim_left hw _ _ _ _).trans (at_origin hX hL hd hf hg hh hsize),?_⟩
  rw [add_mul]
  exact (trim_double hw _ _ _).trans (add_le_add (at_origin hX hL hd hf hf hh hsize)
    (at_origin hX hL hd hf hf (neg_ne_zero.mpr hh) (by simpa using hsize)))

end
end Linnik2.Skew.Band.Willow.Mean
end

/- RowSignals -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def IsRow (u : ℝ → ℝ) (X : ℕ) (F : ℤ → ℝ) :=
  F = normalize X (initial u X) ∨ ∃ j < 124, F = normalize X (rowSeries u j X)

lemma IsRow.paired (h : IsRow u X F) (H : Large X) (hu : Shape u) : Paired X F := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact initial_paired hu H.log
  · exact row_paired hu hi H.log

theorem shifted_row (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      IsRow u X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := initial_gap hu w hw
  obtain ⟨D,hD,hd⟩ := row_gap hu w hw
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,large] with X e₁ e₂ H
  have h1 : 1 ≤ log X := by linarith [H.log]
  rintro T h F (rfl|⟨i,hi,rfl⟩) hh ha ht hm
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₁ hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity)))
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₂ hi hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity)))

end
end Linnik2.Skew.Band.Willow.Mean
end

end

/- WillowGain -/
section
/- GramProfile -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

def weight (j : ℕ) := slope (size (b j)) (size (width j))
def tick (j X q : ℕ) := tally (chosen j (log X)) (rowWt X) q
def profile : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j+1, X, q => if q ≤ below j X then profile j X q else weight j * tick j X q
def mask (j X : ℕ) := Icc 1 (below j X)
def layer (j X : ℕ) := Ioc (below j X) (upper j X)

theorem weight_ok (j : ℕ) : 0 ≤ weight j ∧ weight j ≤ 5 := by
  have h := size_mono (show 436370 ≤ b j from Nat.le_add_right _ _)
  have hl := size_nonneg (width j)
  have he : size 436370 = 0.43637 := by norm_num [size]
  have hp : 0 < size (b j)+size (width j) := by linarith
  rw [weight,slope]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma below_first (X : ℕ) : below 0 X = firstLength X := by
  norm_num [below,firstLength,b,size]

lemma below_step (X j : ℕ) : below (j+1) X = upper j X := by
  have h : size (b (j+1)) - size 500 = size (b j) := by
    unfold b size
    push_cast
    ring
  rw [below,upper,h]

lemma mask_cut (hj : j < 124) (hx : 1 ≤ X) :
    mask (j+1) X = mask j X ∪ layer j X := by
  have h := (bounds hj hx).1
  ext q
  simp only [mask,layer,below_step,mem_union,mem_Icc,mem_Ioc]
  omega

lemma split_step (hj : j < 124) (hx : 1 ≤ X) (f : ℕ → ℝ → ℝ) :
    (∑ q ∈ mask (j+1) X, f q (profile (j+1) X q)) =
    (∑ q ∈ mask j X, f q (profile j X q)) +
    ∑ q ∈ layer j X, f q (weight j * tick j X q) := by
  have hd : Disjoint (mask j X) (layer j X) := disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
  rw [mask_cut hj hx,sum_union hd]
  congr 1
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_left (mem_Icc.mp h).2]
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_right (mem_Ioc.mp h).1.not_ge]

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramProfit -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma tick_eq (j X q : ℕ) : weight j * tick j X q =
    (weight j / log X) * score (chosen j (log X)) q := by
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold tick tally score rowWt
  rw [sum_div]
  congr 1
  exact sum_congr rfl fun p _ => by split <;> simp

def reward (q : ℕ) (a : ℝ) := mu q * (2*a - a^2)

theorem reward_eq (hj : j ≤ 124) (hx : 1 ≤ X) :
    (∑ q ∈ mask j X, reward q (profile j X q)) / log X =
    baseGain (log X) + ∑ i ∈ range j, bandGain i (log X) := by
  induction j with
  | zero =>
    change (∑ q ∈ mask 0 X, reward q 1) / log X = _
    have e (q : ℕ) : reward q 1 = mu q := by unfold reward; ring
    simp only [mask,below_first,e,range_zero,sum_empty,add_zero]
    rfl
  | succ j ih =>
    rw [split_step hj hx,add_div,ih (by omega),sum_range_succ,←add_assoc]
    congr 1
    simp only [reward,tick_eq]
    rfl

theorem profile_gain (hx : 1 ≤ X) :
    (2*worth (mask 124 X) (profile 124 X) - gram (mask 124 X) (profile 124 X))/log X =
      totalGain (log X) := by
  rw [totalGain,←reward_eq le_rfl hx,worth,gram,mul_sum,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun q _ => by unfold reward; ring

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramRows -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma profile_abs (hj : j ≤ 124) (ht : 0 < log X) (hq : q ∈ mask j X) :
    |profile j X q| ≤ 5 := by
  induction j with
  | zero => norm_num [profile]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    rw [below_step] at hu
    rw [profile]
    split
    · next h => exact ih (by omega) (mem_Icc.mpr ⟨hl,h⟩)
    · next h =>
      rw [abs_mul,abs_of_nonneg (weight_ok j).1]
      exact (mul_le_of_le_one_right (weight_ok j).1 (tally_abs hj ht
        (mem_Ioc.mpr ⟨lt_of_not_ge h,hu⟩))).trans (weight_ok j).2

lemma mask_small (H : Large X) : mask 124 X ⊆ Icc 1 (limit X) := by
  have e : below 124 X = upper 123 X := below_step X 123
  exact Icc_subset_Icc le_rfl (e.le.trans (upper_lt (by decide) H.log).le)

def carrier (j X : ℕ) := pulse (mask j X) (profile j X)
def blend (j X : ℕ) (u : ℝ → ℝ) := normalize X (tagged (carrier j X) u (smoothLength X))

lemma blend_eq (hj : j ≤ 124) (hx : 1 ≤ X) (u : ℝ → ℝ) (n : ℤ) :
    blend j X u n = normalize X (initial u X) n +
      ∑ i ∈ range j, weight i * normalize X (rowSeries u i X) n := by
  induction j with
  | zero =>
    simp only [range_zero,sum_empty,add_zero,blend,carrier,mask,below_first]
    rfl
  | succ j ih =>
    rw [sum_range_succ,←add_assoc,←ih (by omega)]
    have e := split_step hj hx (fun q a => a * wave q n)
    simp only [blend,carrier,normalize,tagged,pulse,e,rowSeries,sieve,marked,layer,tick]
    simp only [mul_assoc,← mul_sum]
    ring

end
end Linnik2.Skew.Band.Willow.Mean
end

/- GramEval -/
section
namespace Linnik2.Skew.Band.Willow.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma pulse_prime {p : ℕ} (hp : p.Prime) (h : A ⊆ Ico 1 p) (f : ℕ → ℝ) :
    pulse A f p = worth A f := by
  apply sum_congr rfl
  intro q hq
  have ht := mem_Ico.mp (h hq)
  by_cases he : Squarefree q
  · have hn : Nat.Coprime q (p:ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        (Nat.le_of_dvd ht.1 hd).not_gt ht.2)).symm
    rw [wave_free he hn,mul_comm]
  rw [wave_non he,Pi.zero_apply,mu,ite_eq_right he,mul_zero,zero_mul]

lemma avg_eq [NeZero X] (F : ℤ → ℝ) :
    (𝔼 x : ZMod X, F x.val) = (∑ i ∈ range X, F i)/X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,Ram.residue_sum]

theorem eval_pulse (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ {A : Finset ℕ} {f : ℕ → ℝ},
    A ⊆ Icc 1 (limit X) → (∀ q ∈ A, |f q| ≤ C) →
      |(𝔼 x : ZMod X, pulse A f x.val ^ 2) - gram A f| ≤ ε := by
  filter_upwards [tiny C he] with X h
  intro _ A f hs hf
  have e := (pulse_calc hs hc hf X 0).trans h
  simp only [zero_add] at e
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  rw [avg_eq (fun x => pulse A f x^2),div_sub' hx.ne',abs_div,abs_of_pos hx,
    div_le_iff₀ hx]
  exact e

end
end Linnik2.Skew.Band.Willow.Mean
end

end

/- SedgeBox -/
section
namespace Linnik2.Skew.Band.Sedge
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}
variable {M S A B : Finset ℕ} {q r : ℕ}

variable {X : ℕ}

lemma in_ceiling (ht : 200000 ≤ T) (hp : 0 < p) (hu : 0 ≤ u) (hl : lev T p ≤ u + pad) :
    p ∈ Ico 1 (Willow.ceiling T u) := by
  have hh : 0 < T := by linarith
  have h : log p ≤ (u+0.000005)*T :=
    (div_le_iff₀ hh).mp (hl.trans (by unfold pad;linarith))
  have he := (exp_le_exp.mpr h).trans_lt (Willow.ceiling_bounds ht hu).2.1
  rw [exp_log (by positivity)] at he
  exact mem_Ico.mpr ⟨hp,by exact_mod_cast he⟩

lemma subs (hj : j < 124) (ht : 200000 ≤ T) (hz : zone j (position j A)) :
    first j T A ⊆ Ico 1 (Willow.ceiling T (position j A)) ∧
    last j T A ⊆ Ico 1 (Willow.ceiling T (edge j - position j A)) := by
  obtain ⟨hl,hr⟩ := zone_bounds hj hz
  have hT : 0 < T := by linarith
  constructor
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := first_gives hp
    exact in_ceiling ht (left_pos ..) (by linarith) (left_bounds hj hT hn).2
  intro q hq
  obtain ⟨n,hn,rfl⟩ := last_gives hq
  exact in_ceiling ht (right_pos ..) (by linarith) ((right_bounds hj hT hn).2.trans
    (by unfold pad;linarith))

theorem offers (hj : j < 124) (H : Willow.Mean.Large X) {h : ℤ} (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) (hz : zone j (position j A)) :
    ∃ R S : ℕ, High.Offers X h (Willow.smoothLength X) R S ∧ 2 ≤ R ∧ 2 ≤ S ∧
      first j (log X) A ⊆ Ico 1 R ∧ last j (log X) A ⊆ Ico 1 S := by
  obtain ⟨hl,hr⟩ := zone_bounds hj hz
  have hl' : 0 ≤ position j A := by linarith
  have hr' : 0 ≤ edge j - position j A := by linarith
  exact ⟨_,_,Willow.offer_both hj H.pos hh ha hz (Willow.ceiling_size H.pos H.log hl')
    (Willow.ceiling_size H.pos H.log hr') (Willow.cutoff_size H.pos _),
    (Willow.ceiling_bounds H.log hl').1,(Willow.ceiling_bounds H.log hr').1,subs hj H.log hz⟩

lemma layer_eq (j X : ℕ) : Willow.Mean.layer j X = scan (edge j) (log X) := by
  unfold Willow.Mean.layer Willow.below Willow.upper scan edge win Willow.cutoff
  rw [show Willow.size 500 = 0.0005 by norm_num [Willow.size] ]

lemma inside (hj : j < 124) (hT : 0 < log X) :
    block j (log X) A ⊆ Willow.Mean.layer j X := by
  rw [layer_eq]
  exact block_sub hj hT

end
end Linnik2.Skew.Band.Sedge

end
