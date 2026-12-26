import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup036
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup014

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalLine
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin

structure Pick where
  r : ℕ
  a : ZMod r
  unit : IsUnit a
  pos : 0<r

def Pick.ok (p : Pick) (z : ℕ) := eligibleMod z p.r

def shift (b : Bool) (d : ℕ) : ZMod d := if b then 2 else -2

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

theorem unit (hd : (2:ℕ).Coprime d) (b : Bool) : IsUnit (shift b d) := by
  have h : IsUnit ((2:ℕ):ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hd
  norm_num at h
  unfold shift
  split
  · exact h
  · exact h.neg

def live (D : ℕ) (w : ℕ → ℝ) :=
  (Icc 1 D).filter fun d => (2:ℕ).Coprime d ∧ w d≠0

def clear (p : Pick) (d : ℕ) := 0<d ∧ (2:ℕ).Coprime d ∧ p.r.Coprime d

def liftClass (p : Pick) (b : Bool) (w : ℕ → ℝ) (d : ℕ) (h : clear p d) :
    Prime.Line :=
  ⟨p.r*d,⟨(mul_pos p.pos h.1).ne'⟩,
    (ZMod.chineseRemainder h.2.2).symm (p.a,shift b d),
    IsUnit.map _ (Prod.isUnit_iff.mpr ⟨p.unit,unit h.2.1 b⟩),(w d:ℂ)⟩

def rowAt (p : Pick) (b : Bool) (w : ℕ → ℝ) (d : ℕ) : Prime.Line :=
  if h : clear p d then liftClass p b w d h else ⟨1,inferInstance,1,isUnit_one,0⟩

theorem valid (hp : p.ok z) (hw : bounded z D w M) (hd : d∈live D w) :
    clear p d := by
  obtain ⟨hd,ho,hn⟩ := mem_filter.mp hd
  exact ⟨(mem_Icc.mp hd).1,ho,hp.2.2 d ((hw.2 _ hd).2 hn)⟩

theorem modulus (b : Bool) (w : ℕ → ℝ) (h : clear p d) : (rowAt p b w d).q=p.r*d := by
  rw [rowAt,dite_eq_left h];rfl

theorem value (b : Bool) (w : ℕ → ℝ) (h : clear p d) : (rowAt p b w d).z=w d := by
  rw [rowAt,dite_eq_left h];rfl

theorem hit (b : Bool) (w : ℕ → ℝ) (h : clear p d) (n : ℕ) :
    (n:ZMod (rowAt p b w d).q)=(rowAt p b w d).a ↔
      (n:ZMod p.r)=p.a ∧ (n:ZMod d)=shift b d := by
  rw [rowAt,dite_eq_left h]
  let e := ZMod.chineseRemainder h.2.2
  change (n:ZMod (p.r*d))=e.symm (p.a,shift b d) ↔ _
  rw [←e.injective.eq_iff,e.apply_symm_apply,map_natCast,Prod.ext_iff]
  rfl
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalNorm
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

def totalWeight (D : ℕ) := 2*(D:ℝ)
def totalShare (D : ℕ) := 2*(harmonic D:ℝ)^2

structure Chosen (p : Pick) (X z D : ℕ) (w : ℕ → ℝ) : Prop where
  ok : p.ok z
  fields : bounded z D w 2
  fits : bank z*D≤X

variable (h : Chosen p X z D w)
namespace Chosen
include h

theorem clearAt (hd : d∈live D w) : clear p d := valid h.ok h.fields hd

theorem room (b : Bool) (hd : d∈live D w) :
    (rowAt p b w d).q ≤ X := by
  rw [modulus b w (h.clearAt hd)]
  exact (Nat.mul_le_mul h.ok.2.1 (mem_Icc.mp (mem_filter.mp hd).1).2).trans h.fits

theorem wt (b : Bool) (hd : d∈live D w) : ‖(rowAt p b w d).z‖ ≤ 2 := by
  rw [value b w (h.clearAt hd),Complex.norm_real,Real.norm_eq_abs]
  exact (h.fields.2 _ (mem_filter.mp hd).1).1

theorem mass (b : Bool) : ∑ d∈live D w, ‖(rowAt p b w d).z‖ ≤ totalWeight D := by
  apply (sum_le_sum (s:=live D w) (fun d hd => h.wt b hd)).trans
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun _ => (2:ℝ))
    (filter_subset _ (Icc 1 D)) (fun _ _ _ => by norm_num)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,totalWeight,mul_comm]

theorem share (b : Bool) (hd : d∈live D w) :
    Prime.share (rowAt p b w d) = ((w d:ℂ)*(1/(d.totient:ℂ)))/p.r.totient := by
  have hc := h.clearAt hd
  rw [Prime.share,value b w hc,modulus b w hc,Nat.totient_mul hc.2.2,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv];ring

theorem den (b : Bool) (hd : d∈live D w) :
    ‖Prime.share (rowAt p b w d)‖ ≤ 2*(1/(d.totient:ℝ)) := by
  rw [h.share b hd,norm_div,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    norm_one,Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr p.pos))).trans
    (mul_le_mul_of_nonneg_right (h.fields.2 _ (mem_filter.mp hd).1).1 (by positivity))

open OAI.LargePrimeGaps in
theorem small (b : Bool) : ∑ d∈live D w, ‖Prime.share (rowAt p b w d)‖ ≤ totalShare D := by
  refine (sum_le_sum (s:=live D w) (fun d hd => h.den b hd)).trans ?_
  rw [←mul_sum,totalShare]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ (Icc 1 D))
    (fun _ _ _ => by positivity)).trans (sum_totient_reciprocal_le D)

end Chosen
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalSeen
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

def raw (b : Bool) (D : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  if b then down D w n else realShift D w n

def experiment (b : Bool) (v : Weight) (D : ℕ) (w : ℕ → ℝ) : Trial :=
  ⟨fun n => v.coeff n * raw b D w n,fun y => v.model y * realMean D w⟩

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

theorem raw_sum (b : Bool) (D : ℕ) (w : ℕ → ℝ) (n : ℕ) :
    raw b D w n = ∑ d∈live D w, if (n:ZMod d)=shift b d then w d else 0 := by
  cases b
  · simp only [raw,Bool.false_eq_true,ite_false,realShift,live,sum_filter,shift]
    apply sum_congr rfl
    intro d _
    have he : (n:ZMod d)=-2 ↔ d∣n+2 := by
      rw [eq_neg_iff_add_eq_zero,←ZMod.natCast_eq_zero_iff]
      simp
    simp only [he]
    split_ifs <;> grind
  · simp only [raw,ite_true,down,live,sum_filter,shift]
    apply sum_congr rfl
    intro d _
    split_ifs <;> grind

theorem mean_sum (D : ℕ) (w : ℕ → ℝ) :
    realMean D w = ∑ d∈live D w,w d*(1/(d.totient:ℝ)) := by
  simp only [realMean,live,sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases he : w d=0 <;> simp [he]

variable (h : Chosen p X z D w)
namespace Chosen
include h

theorem predicts (b : Bool) : ∑ d∈live D w,Prime.share (rowAt p b w d) =
    (realMean D w:ℂ)/(p.r.totient:ℂ) := by
  rw [mean_sum,Complex.ofReal_sum,sum_div]
  exact sum_congr rfl fun d hd => by rw [h.share b hd];push_cast;rfl

theorem sees (b : Bool) (n : ℕ) :
    Prime.seen (live D w) (rowAt p b w) n =
      if (n:ZMod p.r)=p.a then (raw b D w n:ℂ) else 0 := by
  rw [Prime.seen,raw_sum,Complex.ofReal_sum]
  by_cases hn : (n:ZMod p.r)=p.a
  · rw [ite_eq_left hn]
    apply sum_congr rfl
    intro d hd
    simp only [hit b w (h.clearAt hd),value b w (h.clearAt hd)]
    simp [hn,apply_ite Complex.ofReal]
  · rw [ite_eq_right hn]
    apply sum_eq_zero
    intro d hd
    simp only [hit b w (h.clearAt hd)]
    simp [hn]

theorem actual_sum (b : Bool) (v : Weight) (y H : ℕ) :
    (∑ n∈interval y H,Prime.seen (live D w) (rowAt p b w) n * (v.coeff n:ℂ)) =
      ((∑ n∈(interval y H).filter (fun n : ℕ => (n:ZMod p.r)=p.a),
        (experiment b v D w).f n:ℝ):ℂ) := by
  rw [sum_filter,Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  rw [h.sees]
  simp only [experiment]
  split <;> simp [mul_comm]

end Chosen
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalSplit
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

def removed (v : Weight) (V : Finset ℕ) (R : ℕ → Prime.Line) (y H : ℕ) :=
  ∑ d∈V,Prime.share (R d)*delta v (1:DirichletCharacter ℂ (R d).q) y H

def middle (v : Weight) (V : Finset ℕ) (R : ℕ → Prime.Line) (y H : ℕ) :=
  ∑ n∈interval y H,Prime.modulation V R n * (v.coeff n:ℂ)

theorem split_main (v : Weight) (V : Finset ℕ) (R : ℕ → Prime.Line) (y H : ℕ) :
    middle v V R y H + removed v V R y H =
      (∑ n∈interval y H,Prime.seen V R n * (v.coeff n:ℂ)) -
        (∑ d∈V,Prime.share (R d)) * (v.model y:ℂ) := by
  have h : (∑ n∈interval y H,Prime.mainPart V R n * (v.coeff n:ℂ)) =
      ∑ d∈V,Prime.share (R d) * (∑ n∈interval y H,
        (1:DirichletCharacter ℂ (R d).q) (n:ZMod (R d).q) * (v.coeff n:ℂ)) := by
    simp only [Prime.mainPart,sum_mul,mul_assoc,mul_sum]
    rw [sum_comm]
  simp only [middle,Prime.modulation_eq,sub_mul,sum_sub_distrib,h,removed,delta,
    ite_true,mul_sub,sum_mul]
  abel

variable (h : Chosen p X z D w)
namespace Chosen
include h

theorem diff_eq (b : Bool) (v : Weight) (y H : ℕ) :
    (diff (experiment b v D w) y H p.r p.a:ℂ) =
      middle v (live D w) (rowAt p b w) y H + removed v (live D w) (rowAt p b w) y H := by
  rw [split_main,h.actual_sum,h.predicts,diff,Complex.ofReal_sub]
  congr 1
  simp only [experiment,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem removed_le (b : Bool) (v : Weight) {a H : ℕ} (hv : Regular X H a v) :
    ∑ T∈targets X, ‖removed v (live D w) (rowAt p b w) (offset H a T) H‖ ≤
       totalShare D * (2*price0 X H) := by
  have hp : 0≤2*price0 X H := by unfold price0;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.small b) hp)
  unfold removed
  apply (sum_le_sum (s:=targets X) (fun _ _ => norm_sum_le ..)).trans
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro d hd
  simp only [norm_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (hv _ (h.room b hd)) (norm_nonneg _)

end Chosen
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalSelect
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

def expense (g : Trial) (X H j : ℕ) (p : Pick) :=
  ∑ T∈targets X,|diff g (offset H j T) H p.r p.a|

def basic : Pick := ⟨1,1,isUnit_one,one_pos⟩

theorem select (g : Trial) (X z H j : ℕ) (E : ℝ) :
    ∃ p : Pick,(2≤z → p.ok z) ∧
      (expense g X H j p ≤ E → held (targets X) g z H (offset H j) E) := by
  by_cases hh : held (targets X) g z H (offset H j) E
  · refine ⟨basic,fun hz => ⟨one_pos,?_,fun _ _ => Nat.coprime_one_left _⟩,fun _ => hh⟩
    exact one_le_pow₀ (by omega : 1≤z)
  · unfold held at hh
    push Not at hh
    obtain ⟨r,hr,a,ha,h⟩ := hh
    exact ⟨⟨r,a,ha,hr.1⟩,fun _ => hr,fun he => False.elim (h.not_ge he)⟩

def meanCost (X H D : ℕ) := totalShare D * (2*price0 X H)

def residual (v : Weight) (p : Pick) (w : ℕ → ℝ) (σ : Bool) (X H D j : ℕ) :=
  ∑ T∈targets X,‖middle v (live D w) (rowAt p σ w) (offset H j T) H‖

theorem cost (h : Chosen p X z D w) (σ : Bool) {j : ℕ} (hv : Regular X H j v) :
    expense (experiment σ v D w) X H j p ≤ residual v p w σ X H D j + meanCost X H D := by
  apply le_trans _ (add_le_add (le_refl _) (h.removed_le σ v hv))
  unfold residual expense
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro T _
  rw [←Real.norm_eq_abs,←Complex.norm_real,h.diff_eq]
  exact norm_add_le ..

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}

theorem ScaleData.mean_small (h : ScaleData s X H Z D) (hl : Rate s L 1) :
    ∀ᶠ i in s.l, meanCost (X i) (H i) (D i) ≤ (H i:ℝ)*(L i/2) := by
  have he := ((h.divisor.harmonic.pow 2).smul (show (0:ℝ)<2 by norm_num)).mul
    (main_rate h.n h.length)
  exact (he.lt (h.length.rate.mul (hl.div (s.fixed (show (0:ℝ)<2 by norm_num))))
    (by norm_num [eta])).mono (fun _ h => h.le)

def Tested (s : Scale ι) (X H Z D : ι → ℕ) (v : ι → Weight) (j : ℕ)
    (σ : Bool) (W : ι → ℕ → ℝ) :=
  ∀ (P : ι → Pick) {L : ι → ℝ},Rate s L 1 → (∀ᶠ i in s.l,Chosen (P i) (X i) (Z i) (D i) (W i)) →
    ∀ᶠ i in s.l,residual (v i) (P i) (W i) σ (X i) (H i) (D i) j ≤ H i*L i

theorem ScaleData.delivery (h : ScaleData s X H Z D) (hl : Rate s L 1)
    (hr : ∀ᶠ i in s.l,Regular (X i) (H i) j (v i))
    (hw : ∀ᶠ i in s.l,bounded (Z i) (D i) (W i) 2)
    (ht : Tested s X H Z D v j σ W) :
    ∀ᶠ i in s.l,held (targets (X i)) (experiment σ (v i) (D i) (W i))
      (Z i) (H i) (offset (H i) j) (H i*L i) := by
  choose P hp he using fun i => select (experiment σ (v i) (D i) (W i)) (X i) (Z i)
    (H i) j (H i*L i)
  have hc : ∀ᶠ i in s.l,Chosen (P i) (X i) (Z i) (D i) (W i) := by
    filter_upwards [h.range,hw,h.fits] with i hi hv hu using ⟨hp i hi.1,hv,hu⟩
  have hh := ht P ((hl.div (s.fixed (show (0:ℝ)<2 by norm_num))).adjust (sub_zero _)) hc
  filter_upwards [hc,hh,h.mean_small hl,hr] with i hi h₁ h₂ h₃
  apply he
  exact (cost hi σ h₃).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalTests
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}

theorem ScaleData.params (h : ScaleData s X H Z D) :
    ∀ᶠ i in s.l,Params (D i) (Z i) := by
  have hv := (h.presieve.inc le_rfl).pow 300
  have hg := h.divisor.rate.grow d0_pos
  filter_upwards [h.range,(s.c 2).le h.divisor d0_pos,
    (Real.tendsto_log_atTop.comp hg).eventually_ge_atTop 1000000,
    hv.le h.divisor (by simpa using d0_pos)] with i hi hd hl hc
  apply parameters hi.1 hd hl
  have he := Real.log_le_log (by positivity : (0:ℝ)<(((Z i+1:ℕ)^300:ℕ):ℝ))
    (Nat.cast_le.mpr hc)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  linarith only [he]

structure Tests (s : Scale ι) (X H Z D : ι → ℕ) : Prop where
  main : Tested s X H Z D (fun i => vM (H i)) 0 false (fun i => mix (D i) (Z i))
  upper : Tested s X H Z D (fun i => vM (H i)) 0 false (fun i => cushion (D i) (Z i))
  switched : Tested s X H Z D (fun i => triples (3*X i) (D i) (H i)) 2 true
    (fun i => coefficients (row (D i)) true (Z i))

theorem Tests.ready (h : ScaleData s X H Z D) (hl : Rate s L 1) (ht : Tests s X H Z D) :
    ∀ᶠ i in s.l,Ready (X i) (H i) (Z i) (D i) (H i*L i) := by
  have h₁ := h.delivery hl (h.regular.mono fun _ h => h.1)
    (h.params.mono fun _ h => mix_bounded h) ht.main
  have h₂ := h.delivery hl (h.regular.mono fun _ h => h.1)
    (Eventually.of_forall fun i => coeff_bounded (base (D i)) true (Z i) (by norm_num)) ht.upper
  have h₃ := h.delivery hl (h.regular.mono fun _ h => h.2)
    (Eventually.of_forall fun i => coeff_bounded (row (D i)) true (Z i) (by norm_num)) ht.switched
  filter_upwards [h₁,h₂,h₃] with i h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

def Check : Prop := ∀ {s : Scale ℕ} {X H Z D : ℕ → ℕ},s.l=atTop →
    ScaleData s X H Z D → Tests s X H Z D

theorem result (h : Check) : ChenMoving.claim := by
  apply solution
  intro s X H Z L ht he hh hz hl hr
  have hs : ScaleData s X H Z (fun i => height (X i)) := ⟨he,hr,hh,hz,fun _ => rfl⟩
  exact (h ht hs).ready hs hl
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalPeak
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

def divisors (b : Bool) (D n : ℕ) :=
  (Icc 1 D).filter (fun d => (2:ℕ).Coprime d ∧ (n:ZMod d)=shift b d)

theorem divides {n : ℕ} (hn : 2≤n) (hd : d∈divisors b D n) :
    d∣if b then n-2 else n+2 := by
  have hh := (mem_filter.mp hd).2.2
  cases b
  · simp only [shift,Bool.false_eq_true,ite_false] at hh ⊢
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat,hh,neg_add_cancel]
  · simp only [shift,ite_true] at hh ⊢
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hn,Nat.cast_ofNat,hh,sub_self]

theorem raw_eq (b : Bool) (D : ℕ) (w : ℕ → ℝ) (n : ℕ) :
    raw b D w n = ∑ d∈divisors b D n,w d := by
  rw [raw_sum]
  simp only [live,divisors,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> grind

def price1 (X D : ℕ) := 2*(tau (3*X+2):ℝ) + totalShare D

variable (h : Chosen p X z D w)
namespace Chosen
include h

theorem raw_le (b : Bool) {n : ℕ} (hn : 2<n) (hu : n≤3*X) :
    |raw b D w n|≤2*(tau (3*X+2):ℝ) := by
  let m := if b then n-2 else n+2
  have hp : 0< m := by unfold m;split <;> omega
  have hh : divisors b D n⊆m.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨divides hn.le hd,hp.ne'⟩
  have hc := (card_le_card hh).trans (tau_bound (3*X+2) m (by unfold m;split <;> omega))
  rw [raw_eq]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum (s:=divisors b D n) (fun d hd => (h.fields.2 d (mem_filter.mp hd).1).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)

theorem mod_le (b : Bool) {n : ℕ} (hn : 2<n) (hu : n≤3*X) :
    ‖Prime.modulation (live D w) (rowAt p b w) n‖ ≤ price1 X D := by
  rw [Prime.modulation_eq]
  refine (norm_sub_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans (le_trans ?_ (h.small b))))
  · rw [h.sees]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact h.raw_le b hn hu
    · rw [norm_zero];positivity
  · apply sum_le_sum
    intro d _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

end Chosen
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalMarket
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}

def loc (X : ℕ) := (X:ℝ)/24
def Allowed (s : Scale ι) (X Z D : ι → ℕ) (P : ι → Pick) (W : ι → ℕ → ℝ) :=
  ∀ᶠ i in s.l,Chosen (P i) (X i) (Z i) (D i) (W i)

def Diffuse (s : Scale ι) (X D : ι → ℕ) (P : ι → Pick) (W : ι → ℕ → ℝ)
    (σ : Bool) (U : ι → Finset α) (n : ι → α → ℕ) (f : ι → α → ℂ) :=
  Prime.Target s U (fun i => live (D i) (W i)) (fun i => rowAt (P i) σ (W i))
    f n (fun i => loc (X i)) d0 0

def waveSum {α : Type*} (D : ℕ) (p : Pick) (w : ℕ → ℝ) (σ : Bool)
    (U : Finset α) (n : α → ℕ) (f : α → ℂ) (H T : ℕ) :=
  Mellin.Kernel.windows U (Prime.rows (live D w) (rowAt p σ w) f n) n H T

def InBox (X m : ℕ) := 2< m ∧ X≤3*m ∧ m≤3*X

theorem market (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W) (hl : Rate s L 1)
    (hr : Prime.Regular s U n f (fun i => 3*(X i:ℝ)))
    (hn : ∀ᶠ i in s.l,∀ a∈U i,InBox (X i) (n i a))
    (hm : Rate s M 1) (hf : ∀ᶠ i in s.l, ∑ a∈U i,‖f i a‖ ≤ M i)
    (hd : Diffuse s X D P W σ U n f) :
    ∀ᶠ i in s.l,∀ S : Finset ℕ,
      ∑ T∈S,‖waveSum (D i) (P i) (W i) σ (U i) (n i) (f i) (H i) T‖ < H i*L i := by
  have hz : Rate s (fun i => totalShare (D i)) 0 :=
    ((h.divisor.harmonic.pow 2).smul (show (0:ℝ)<2 by norm_num)).adjust (mul_zero _)
  have hw : Rate s (fun i => totalWeight (D i)) d0 :=
    h.divisor.rate.smul (by norm_num : (0:ℝ)<2)
  have hp : Rate s (fun i => price1 (X i) (D i)) 0 :=
    (((((s.c 3).mul h.n).add (s.c 2)).tau_rate.rate.smul
      (show (0:ℝ)<2 by norm_num)).add hz).adjust (max_self _)
  have ht := (hp.mul hm).adjust (zero_add _)
  refine Prime.short_sum hr ?_ hw hz ?_ ?_ ?_ h.length hl ht ?_ ?_ hd
  · filter_upwards [h.n.rate.pos] with i hi using div_pos hi (by norm_num)
  · filter_upwards [ha] with i hi d hd
    have hf := hi.room σ hd
    exact_mod_cast (show (rowAt (P i) σ (W i) d).q≤3*X i by omega)
  · exact ha.mono (fun _ h => h.mass σ)
  · exact ha.mono (fun _ h => h.small σ)
  · filter_upwards [hn] with i hi j hj
    rw [h.base]
    exact_mod_cast (hi j hj).2
  · filter_upwards [ha,hn,hf,hp.pos] with i hi hj hk h₀
    apply le_trans _ (mul_le_mul_of_nonneg_left hk h₀.le)
    rw [mul_sum]
    apply sum_le_sum
    intro a he
    rw [Prime.rows,norm_mul]
    exact mul_le_mul_of_nonneg_right (hi.mod_le σ (hj a he).1 (hj a he).2.2) (norm_nonneg _)
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalWindow
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin
variable {z r y H X D d : ℕ} {a : ZMod r} {p : Pick} {b : Bool} {w : ℕ → ℝ}
  {v : Weight} {M : ℝ}

def cut (X : ℕ) := (X+1)/2

theorem target_inv {T : ℕ} (ht : T∈targets X) : X≤T ∧ T≤2*X :=
  mem_Icc.mp (mem_filter.mp ht).1

theorem equivalent {T j : ℕ} (hs : sizes X H) (ht : T∈targets X) (n : ℕ) :
    T+j∈Ioc (n+H) (n+2*H) ↔ n∈interval (offset H j T) H := by
  have := hs.1
  have := hs.2.1
  have := target_inv ht
  rw [mem_Ioc,interval,mem_Ioc,offset,start]
  omega

theorem inside {T j n : ℕ} (hs : sizes X H) (ht : T∈targets X) (hj : j≤2)
    (hn : n∈interval (offset H j T) H) :
    n∈Ioc (cut X) (2*X) := by
  have := hs.1
  have := hs.2.1
  have := target_inv ht
  rw [interval,mem_Ioc,offset,start] at hn
  rw [mem_Ioc,cut]
  omega

theorem primes_eq (hs : sizes X H) (p : Pick) (w : ℕ → ℝ) (D : ℕ) {T : ℕ} (ht : T∈targets X) :
    middle (vM H) (live D w) (rowAt p false w) (offset H 0 T) H =
      waveSum D p w false (Ioc (cut X) X) id Prime.mangoldt H T +
      waveSum D p w false (Ioc X (2*X)) id Prime.mangoldt H T := by
  let r := rowAt p false w
  let F := fun n => Prime.modulation (live D w) r n * Prime.mangoldt n
  have he : interval (offset H 0 T) H =
      (Ioc (cut X) (2*X)).filter (fun n => T∈Ioc (n+H) (n+2*H)) := by
    ext n
    rw [mem_filter,←Nat.add_zero T,equivalent hs ht]
    exact ⟨fun h => ⟨inside hs ht (by norm_num) h,h⟩,And.right⟩
  change (∑ n∈interval (offset H 0 T) H,F n) =
    (∑ n∈Ioc (cut X) X,if T∈Ioc (n+H) (n+2*H) then F n else 0) +
    ∑ n∈Ioc X (2*X),if T∈Ioc (n+H) (n+2*H) then F n else 0
  have hu : Ioc (cut X) (2*X) = Ioc (cut X) X ∪ Ioc X (2*X) := by
    ext a;simp only [mem_union,mem_Ioc,cut];omega
  have hd : Disjoint (Ioc (cut X) X) (Ioc X (2*X)) := by
    rw [disjoint_left];simp only [mem_Ioc];omega
  rw [he,sum_filter,hu,sum_union hd]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalPrimeTest
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {l t : ι → ℕ}

def Band (X l t : ℕ) := 2≤l ∧ l≤t ∧ t≤2*l ∧ cut X≤l ∧ t≤2*X

def Need (s : Scale ι) (X Z D : ι → ℕ) (W : ι → ℕ → ℝ) :=
  ∀ (P : ι → Pick) (l t : ι → ℕ), Allowed s X Z D P W →
    (∀ᶠ i in s.l,Band (X i) (l i) (t i)) →
    Diffuse s X D P W false (fun i => Ioc (l i) (t i)) (fun _ => id) (fun _ => Prime.mangoldt)

theorem mass_limit {X l t : ℕ} (h : Band X l t) :
    ∑ n∈Ioc l t,‖Prime.mangoldt n‖ ≤ (3*(X:ℝ))*log (3*(X:ℝ)) := by
  obtain ⟨hl,ht,ha,hb,hc⟩ := h
  have hp : 0≤log (3*(X:ℝ)) := log_nonneg (by exact_mod_cast (show 1≤3*X by omega))
  apply le_trans (b:=∑ _∈Ioc l t,log (3*(X:ℝ)))
  · apply sum_le_sum
    intro n hn
    obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
    rw [Prime.mangoldt,Complex.norm_real,norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_le_log (Nat.cast_pos.mpr (by omega : 0<n))
      (by exact_mod_cast (show n≤3*X by omega)))
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    apply mul_le_mul_of_nonneg_right _ hp
    exact_mod_cast (show t-l≤3*X by omega)

theorem prime_layer (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (hl : Rate s L 1) (hb : ∀ᶠ i in s.l,Band (X i) (l i) (t i))
    (hn : Need s X Z D W) :
    ∀ᶠ i in s.l,∑ T∈targets (X i),
      ‖waveSum (D i) (P i) (W i) false (Ioc (l i) (t i)) id Prime.mangoldt (H i) T‖ < H i*L i := by
  have hq := h.n.rate.smul (by norm_num : (0:ℝ)<3)
  have he : ∀ᶠ i in s.l,2≤l i ∧ l i≤t i ∧ t i≤2*l i ∧ (t i:ℝ)≤3*X i := by
    filter_upwards [hb] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,by have := hi.2.2.2.2;exact_mod_cast (show t i≤3*X i by omega)⟩
  have hs : ∀ᶠ i in s.l,∀ n∈Ioc (l i) (t i),InBox (X i) n := by
    filter_upwards [hb] with i hi n hn
    simp only [Band,cut,InBox,mem_Ioc] at hi hn ⊢
    omega
  have hm := hq.log_base (by
    filter_upwards [h.n.pos] with i hi using by exact_mod_cast (show 2≤3*X i by omega))
  have ht := market h ha hl (Prime.vM_regular hq he) hs ((hq.mul hm).adjust (add_zero _))
    (hb.mono (fun _ e => mass_limit e)) (hn P l t ha hb)
  exact ht.mono fun i e => e (targets (X i))

theorem prime_test (h : ScaleData s X H Z D) (hn : Need s X Z D W) :
    Tested s X H Z D (fun i => vM (H i)) 0 false W := by
  intro P L hl ha
  have hL := (hl.div (s.fixed (by norm_num : (0:ℝ)<2))).adjust (sub_zero _)
  have h₁ : ∀ᶠ i in s.l,Band (X i) (cut (X i)) (X i) ∧ Band (X i) (X i) (2*X i) := by
    filter_upwards [h.grow.eventually_ge_atTop 8] with i hi
    unfold Band cut
    omega
  filter_upwards [h.range,prime_layer h ha hL (l:=fun i => cut (X i)) (t:=X)
    (h₁.mono fun _ h => h.1) hn,prime_layer h ha hL (l:=X) (t:=fun i => 2*X i)
    (h₁.mono fun _ h => h.2) hn] with i hs hx hy
  apply le_trans _ ((add_le_add hx.le hy.le).trans_eq (show H i * (L i/2)+H i*(L i/2)=_ by ring))
  rw [←sum_add_distrib]
  unfold residual
  apply sum_le_sum
  intro T ht
  rw [primes_eq hs.2 _ _ _ ht]
  exact norm_add_le ..
end Local
end ChenMoving.Tw
end
end
