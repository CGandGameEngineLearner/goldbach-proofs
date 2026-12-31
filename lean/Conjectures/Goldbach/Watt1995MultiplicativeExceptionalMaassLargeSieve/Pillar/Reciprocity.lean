import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Functionals
-- SPDX-License-Identifier: Apache-2.0

/-! ### LargeSieve -/

/- Adapted from the fleet's MovingKloosterman development for the ABL task
   (gb_gwx_bfi_kloosterman_acct1). The larger support and the closed integer
   bands here include the lower endpoints of the Watt sum. -/

/-! ### Column -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

def crowd (I : Finset ι) (z : ι → ℝ) (x : ℝ) := I.filter (fun i => z i = x)

def load (I : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ I, ((crowd I z (z i)).card:ℝ)

def extWeight (I : Finset ι) (z : ι → ℝ) (f : ι → ℂ) (x : ℝ) :=
  ∑ i ∈ crowd I z x, f i

def separated (I : Finset ι) (z : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, z i ≠ z j → ∀ m : ℤ, δ ≤ |z i-z j-m|

lemma crowd_eq (I : Finset ι) (z : ι → ℝ) (F : ι → ℂ) :
    (∑ x ∈ I.image z, extWeight I z F x) = ∑ i ∈ I, F i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem z hi) F

lemma load_eq (I : Finset ι) (z : ι → ℝ) :
    (∑ x ∈ I.image z, ((crowd I z x).card:ℝ)^2) = load I z := by
  have h := sum_fiberwise_of_maps_to' (s:=I) (t:=I.image z)
    (fun i hi => mem_image_of_mem z hi) (fun x => ((crowd I z x).card:ℝ))
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [sq,crowd] at h ⊢
  exact h

lemma ext_bound (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    (∑ x ∈ I.image z, ‖extWeight I z f x‖^2) ≤ B^2 * load I z := by
  rw [←load_eq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_pow,mul_comm B]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans ?_) 2
  exact (sum_le_sum (fun i hi => hf i (mem_filter.mp hi).1)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,crowd])

lemma ext_phase (I : Finset ι) (z : ι → ℝ) (f : ι → ℂ) (n : ℕ) :
    (∑ x ∈ I.image z, extWeight I z f x * eC (n*x)) =
      ∑ i ∈ I, f i * eC (n*z i) := by
  rw [← crowd_eq I z (fun i => f i*eC (n*z i))]
  refine sum_congr rfl fun x _ => ?_
  rw [extWeight,sum_mul]
  exact sum_congr rfl fun i hi => by dsimp only;rw [(mem_filter.mp hi).2]

end
end WattEnergy

/-! ### ColumnDual -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma phase_zero (x : ℝ) (n : ℕ) :
    sieveHalfPhase (2*(0+(n:ℝ))*x) = eC (n*x) := by
  unfold sieveHalfPhase eC
  push_cast
  congr 1
  ring

lemma from_dual (hδ : 0 < δ) {S : Finset ℝ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℤ, δ ≤ |x-y-m|)
    (F : ℝ → ℂ) (U : ℕ) :
    (∑ n ∈ range U, ‖∑ x ∈ S, F x * eC (n*x)‖ ^ 2) ≤
      ((U:ℝ)+1/δ) * ∑ x ∈ S, ‖F x‖^2 := by
  have hh : CircleSeparated (fun x : S => x.val) δ := by
    intro x y hn m
    exact hs x x.property y y.property (fun h => hn (Subtype.ext h)) m
  have h := sieve_dual_energy_bound _ _ hδ hh (fun x : S => F x) U 0
  simp only [phase_zero] at h
  have ht (n : ℕ) := sum_attach S (fun x => F x * eC (n*x))
  simpa only [← Finset.attach_eq_univ,ht,sum_attach S (fun x => ‖F x‖^2)] using h

theorem column_fixed (hδ : 0 < δ) (hs : separated I z δ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ B) (U : ℕ) :
    (∑ n ∈ range U, ‖∑ i ∈ I, f i * eC (n*z i)‖ ^ 2) ≤
      ((U:ℝ)+1/δ) * (B^2 * load I z) := by
  have hh : ∀ x ∈ I.image z, ∀ y ∈ I.image z, x ≠ y → ∀ m : ℤ, δ ≤ |x-y-m| := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hs i hi j hj
  simp_rw [←ext_phase I z f]
  exact (from_dual hδ hh _ _).trans (mul_le_mul_of_nonneg_left (ext_bound hf) (by positivity))

end
end WattEnergy

/-! ### ColumnMove -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {F : ℕ → ι → ℂ}

lemma column_telescope (hf : ∀ i ∈ I, F 0 i = 0) (z : ι → ℝ) (n : ℕ) :
    (∑ i ∈ I, F n i * eC (n*z i)) =
    ∑ u ∈ range n, ∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i) := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_mul,sum_range_sub (fun j => F j i),hf i hi,sub_zero]

lemma partial_sq (f : ℕ → ℂ) {n U : ℕ} (hn : n ≤ U) :
    ‖∑ i ∈ range n, f i‖^2 ≤ (U:ℝ) * ∑ i ∈ range U, ‖f i‖^2 := by
  have h := norm_sq_le (range n) (fun i => (1:ℂ)) f
  simp only [norm_one, one_pow,sum_const,nsmul_eq_mul,card_range,one_mul,mul_one] at h
  exact h.trans (mul_le_mul (Nat.cast_le.mpr hn)
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

lemma column_telescope_sq (hf : ∀ i ∈ I, F 0 i = 0) (z : ι → ℝ) (U : ℕ) :
    (∑ n ∈ Icc 1 U, ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
    (U:ℝ) * ∑ u ∈ range U, ∑ n ∈ range (U+1),
      ‖∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)‖^2 := by
  rw [sum_comm (s:=range U),mul_sum]
  have hs : Icc 1 U ⊆ range (U+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun n =>
    ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun n hn => ?_
  rw [column_telescope hf]
  exact partial_sq _ (Nat.le_of_lt_succ (mem_range.mp hn))

theorem column_move (hδ : 0 < δ) (hs : separated I z δ)
    (hf : ∀ i ∈ I, F 0 i = 0)
    (hb : ∀ u i, i ∈ I → ‖F (u+1) i - F u i‖ ≤ B/N) (hn : 0 < N) :
    (∑ n ∈ small N, ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
      (N+1+1/δ) * (B^2 * load I z) := by
  let U := ⌊N⌋₊
  have hu : (U:ℝ) ≤ N := Nat.floor_le hn.le
  have hl : 0 ≤ load I z := sum_nonneg fun i _ => Nat.cast_nonneg _
  refine (column_telescope_sq hf z U).trans ?_
  have h (u : ℕ) := column_fixed hδ hs (f:=fun i => F (u+1) i - F u i) (hb u) (U+1)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => h u)) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hu (mul_le_mul hu (mul_le_mul_of_nonneg_right
    (add_le_add_left (add_le_add_left hu _) _) (by positivity)) (by positivity) hn.le)
    (by positivity) hn.le).trans_eq ?_
  field_simp


end
end WattEnergy

/-! ### ColumnOsc -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma Smooth.stepN (hg : Smooth C D N R S W g) (c d r s n l : ℕ) :
    ‖g c d (↑((n+1)*l)) r s - g c d (↑(n*l)) r s‖ ≤ W 1 / (N/l) := by
  obtain ⟨hf,hv⟩ := hg.controlN c d r s
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hv x)
    (convex_univ (𝕜:=ℝ) (E:=ℝ)) (Set.mem_univ (↑(n*l):ℝ)) (Set.mem_univ (↑((n+1)*l):ℝ))
  refine hh.trans_eq ?_
  rw [add_mul,one_mul,Nat.cast_add,add_sub_cancel_left,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def pairs (C D : ℝ) (k u v r s : ℕ) :=
  ((active k u C) ×ˢ (residue k v D)).filter (fun i => (k*r*i.2).Coprime (s*i.1))

def argument (a : ℤ) (r s : ℕ) (i : ℕ × ℕ) :=
  (a:ℝ)*invVal (r*i.2) (s*i.1)/(↑(s*i.1):ℝ)

def freq (a : ℤ) (r s : ℕ) (i : ℕ × ℕ) := Int.fract (argument a r s i)

lemma osc_freq (a : ℤ) (r s n l : ℕ) (i : ℕ × ℕ) :
    osc (a * ↑(n*l)) (s*i.1) r i.2 = eC (n * freq (a*l) r s i) := by
  unfold osc freq
  apply eC_eq_of_int_sub (k:=n * ⌊argument (a*l) r s i⌋)
  rw [Int.fract]
  unfold argument
  push_cast
  ring

def entry (g : Weight) (r s l n : ℕ) (i : ℕ × ℕ) := g i.1 i.2 (↑(n*l)) r s

lemma kernel_pairs (hbox : OnBox C D N R S g) (a : ℤ) (k u v n r s l : ℕ) :
    kernel C D a k u v g (n*l) r s =
    ∑ i ∈ pairs C D k u v r s, entry g r s l n i * eC (n * freq (a*l) r s i) := by
  rw [kernel_active hbox,pairs,sum_filter,sum_product]
  simp only [entry,lineSum,osc_freq a r s n l (_, _)]


end
end WattEnergy

/-! ### ColumnRational -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b b' : ℕ × ℕ}

lemma pairs_mem (hb : b ∈ pairs C D k u v r s) :
    b.1 ∈ active k u C ∧ b.2 ∈ residue k v D ∧ (r*b.2).Coprime (s*b.1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hb
  rw [mul_assoc] at h'
  exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,(Nat.coprime_mul_iff_left.mp h').2⟩

lemma pairs_pos (hb : b ∈ pairs C D k u v r s) : 0 < b.1 :=
  (mem_Icc.mp (active_sub k u C (pairs_mem hb).1)).1

def numerator (a : ℤ) (r s : ℕ) (b : ℕ × ℕ) : ℤ :=
  a*invVal (r*b.2) (s*b.1) - (s:ℤ)*b.1*⌊argument a r s b⌋

lemma freq_num (hb : 0 < b.1) (hs : 0 < s) (a : ℤ) (r : ℕ) :
    freq a r s b * (s*b.1) = (numerator a r s b : ℝ) := by
  unfold freq Int.fract numerator argument
  push_cast
  field_simp

lemma freq_cong (hb : b ∈ pairs C D k u v r s) (hs : 0 < s) (a : ℤ) :
    ∃ z : ℤ, numerator a r s b * r * b.2 = a + ↑s*b.1*z := by
  have h := Int.natCast_modEq_iff.mpr
    (invVal_mul_modEq (Nat.mul_pos hs (pairs_pos hb)) (pairs_mem hb).2.2)
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h.symm
  push_cast at hz
  refine ⟨a*z-⌊argument a r s b⌋*r*b.2,?_⟩
  unfold numerator
  linear_combination a*hz

lemma freq_cross (hb : b ∈ pairs C D k u v r s) (hb' : b' ∈ pairs C D k u v r s)
    (hs : 0 < s) (he : freq a r s b' = freq a r s b) :
    ∃ z : ℤ, numerator a r s b * r * b'.2 * b'.1 = a*b.1 + ↑s*b.1*z*b'.1 := by
  have h : numerator a r s b * (b'.1:ℤ) = numerator a r s b' * (b.1:ℤ) := by
    have ht : (numerator a r s b:ℝ) * b'.1 = (numerator a r s b':ℝ) * b.1 := by
      rw [←freq_num (pairs_pos hb) hs,←freq_num (pairs_pos hb') hs,he]
      ring
    exact_mod_cast ht
  obtain ⟨z,hz⟩ := freq_cong hb' hs a
  exact ⟨z,by linear_combination (r:ℤ)*b'.2*h + (b.1:ℤ)*hz⟩


end
end WattEnergy

/-! ### ColumnSpace -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b b' : ℕ × ℕ}

lemma freq_near (hn : freq a r s b ≠ freq a r s b') (m : ℤ) :
    freq a r s b - freq a r s b' - (m:ℝ) ≠ 0 := by
  intro h
  have ht : |(m:ℝ)| < 1 := by
    unfold freq at h
    rw [abs_lt]
    constructor <;> linarith [Int.fract_nonneg (argument a r s b), Int.fract_lt_one (argument a r s b), Int.fract_nonneg (argument a r s b'), Int.fract_lt_one (argument a r s b')]
  have hm : m = 0 := by
    by_contra he
    have hs : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs he
    exact (not_lt.mpr hs) ht
  exact hn (by simpa [hm,sub_eq_zero] using h)

lemma freq_dist (hb : 0 < b.1) (hb' : 0 < b'.1) (hs : 0 < s)
    (hn : freq a r s b ≠ freq a r s b') (m : ℤ) :
    1 ≤ |freq a r s b - freq a r s b' - m| * ((s:ℝ)*b.1*b'.1) := by
  let Z : ℤ := numerator a r s b * b'.1 - numerator a r s b' * b.1 - m * s * b.1 * b'.1
  have he : (freq a r s b - freq a r s b' - m) * ((s:ℝ)*b.1*b'.1) = Z := by
    unfold Z
    push_cast
    rw [←freq_num hb hs,←freq_num hb' hs]
    ring
  have hz : Z ≠ 0 := by
    have h : (Z:ℝ) ≠ 0 := he ▸ mul_ne_zero (freq_near hn m) (by positivity)
    exact_mod_cast h
  have hu : (1:ℝ) ≤ |(Z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rwa [←he,abs_mul,abs_of_pos (show (0:ℝ)<s*b.1*b'.1 by positivity)] at hu

lemma pairs_upper (hb : b ∈ pairs C D k u v r s) (hc : 0 < C) :
    (b.1:ℝ) ≤ 2*C :=
  (Nat.cast_le.mpr (mem_Icc.mp (active_sub k u C (pairs_mem hb).1)).2).trans
    (Nat.floor_le (by positivity))

theorem freq_separated (hc : 0 < C) (hs : 0 < S) (hsm : s ∈ band S)
    (a : ℤ) (k u v r : ℕ) :
    separated (pairs C D k u v r s) (freq a r s) (1/(8*C^2*S)) := by
  intro b hb b' hb' hn m
  have h₁ := pairs_upper hb hc
  have h₂ := pairs_upper hb' hc
  have h₃ := band_range hs hsm
  have ht : (s:ℝ)*b.1*b'.1 ≤ 8*C^2*S :=
    (mul_le_mul (mul_le_mul h₃.2 h₁ (by positivity) (by positivity)) h₂
      (by positivity) (by positivity)).trans_eq (by ring)
  apply (div_le_iff₀ (by positivity : 0 < 8*C^2*S)).mpr
  exact (freq_dist (pairs_pos hb) (pairs_pos hb') (Nat.cast_pos.mp ((div_pos hs (by norm_num : (0:ℝ)<3)).trans h₃.1)) hn m).trans
     (mul_le_mul_of_nonneg_left ht (abs_nonneg _))


end
end WattEnergy

/-! ### ColumnEqual -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b y y' : ℕ × ℕ}

lemma match_div (hb : b ∈ pairs C D k u v r s) (hy : y ∈ pairs C D k u v r s)
    (hs : 0 < s) (he : freq a r s y = freq a r s b) :
    y.1 ∣ a.natAbs*b.1 := by
  obtain ⟨z,hz⟩ := freq_cross hb hy hs he
  have h : (y.1:ℤ) ∣ a*b.1 := by
    refine ⟨numerator a r s b * r * y.2 - ↑s*b.1*z,?_⟩
    linear_combination -hz
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

lemma match_sub (hb : b ∈ pairs C D k u v r s) (hy : y ∈ pairs C D k u v r s)
    (hy' : y' ∈ pairs C D k u v r s) (hs : 0 < s)
    (he : freq a r s y = freq a r s b) (he' : freq a r s y' = freq a r s b)
    (hey : y.1 = y'.1) :
    (↑(s*b.1):ℤ) ∣ a * ((y'.2:ℤ) - y.2) := by
  obtain ⟨z,hz⟩ := freq_cross hb hy hs he
  obtain ⟨z',hz'⟩ := freq_cross hb hy' hs he'
  obtain ⟨w,hw⟩ := freq_cong hb hs a
  rw [←hey] at hz'
  have hq : numerator a r s b * r * (↑y'.2 - ↑y.2) = ↑s*(b.1:ℤ)*(z'-z) := by
    apply mul_right_cancel₀ (show (y.1:ℤ) ≠ 0 by exact_mod_cast (pairs_pos hy).ne')
    linear_combination hz' - hz
  refine ⟨(z'-z)*b.2 - w*(↑y'.2 - ↑y.2),?_⟩
  rw [Nat.cast_mul]
  linear_combination (b.2:ℤ)*hq - ((y'.2:ℤ)-y.2)*hw

def per (h m : ℕ) := m / Nat.gcd m h

lemma congr_per (hm : 0 < m) (h : (m:ℤ) ∣ a*((j:ℤ)-i)) :
    i ≡ j [MOD per a.natAbs m] := by
  apply Nat.ModEq.cancel_left_div_gcd hm
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_mul,Nat.cast_mul,←mul_sub,←Int.natAbs_dvd_natAbs]
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h'

lemma per_eq (h : i ≡ j [MOD m]) (he : i / m = j / m) : i = j := by
  rw [←Nat.div_add_mod i m,he,show i % m=j % m from h,Nat.div_add_mod]


end
end WattEnergy

/-! ### ColumnCrowd -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b y y' : ℕ × ℕ}

def rank (h m : ℕ) (y : ℕ × ℕ) := (y.1, y.2/per h m)

lemma crowd_le (hb : b ∈ pairs C D k u v r s) (hs : 0 < s) (ha : a ≠ 0) :
    (crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card ≤
    (a.natAbs*b.1).divisors.card * (⌊2*D⌋₊/per a.natAbs (s*b.1) + 1) := by
  rw [←card_range (⌊2*D⌋₊/per a.natAbs (s*b.1) + 1),←card_product]
  refine card_le_card_of_injOn (rank a.natAbs (s*b.1)) ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hu := (mem_Icc.mp (mem_filter.mp (pairs_mem hy).2.1).1).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨match_div (y:=y) hb hy hs he,(Nat.mul_pos (Int.natAbs_pos.mpr ha) (pairs_pos hb)).ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu))⟩
  · intro y hy y' hy' h
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy',he'⟩ := mem_filter.mp hy'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (per_eq (congr_per (Nat.mul_pos hs (pairs_pos hb))
      (match_sub hb hy hy' hs he he' h₁)) h₂)

lemma per_bound (hm : 0 < m) (hd : 0 < D) (h : ℕ) :
    ((⌊2*D⌋₊/per h m:ℕ):ℝ) ≤ 2*D*gfac h m/m := by
  have hg := Nat.gcd_pos_of_pos_left h hm
  have hp : 0 < per h m := Nat.div_pos (Nat.gcd_le_left h hm) hg
  have he : (per h m:ℝ) * gfac h m = m := by
    unfold gfac per
    rw [Nat.gcd_comm h]
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m h)
  have hg' : 0 < gfac h m := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right h hm)
  refine Nat.cast_div_le.trans ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ 2*D)) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [←he]
  ring

theorem crowd_bound (hb : b ∈ pairs C D k u v r s) (hs : 0 < s)
    (ha : a ≠ 0) (hd : 0 < D) (ht : tau (a.natAbs*b.1) ≤ T) :
    ((crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card:ℝ) ≤
    T * (2*D*gfac a.natAbs (s*b.1)/(↑(s*b.1):ℝ) + 1) := by
  refine (Nat.cast_le.mpr (crowd_le hb hs ha)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul ht (add_le_add_left (per_bound (Nat.mul_pos hs (pairs_pos hb)) hd _) _)
    (by positivity) ((Nat.cast_nonneg _).trans ht)


end
end WattEnergy

/-! ### ColumnLoad -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b : ℕ × ℕ}

lemma tau_mul_active (ht : Allowance X T) (hc : 0 < C)
    (ha : 1 ≤ h) (hh : (h:ℝ) * (2*C) ≤ X) (hb : b ∈ pairs C D k u v r s) :
    tau (h*b.1) ≤ T := by
  apply ht.divisors _ (Nat.mul_pos ha (pairs_pos hb))
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (pairs_upper hb hc) (Nat.cast_nonneg _)).trans hh

def outlay (C D S T : ℝ) (h s c : ℕ) :=
  T * ((24*D/(S*C))*gfac h s*gfac h c + 1)

lemma crowd_outlay (ht : Allowance X T) (hc : 0 < C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (hsm : s ∈ band S)
    (hb : b ∈ pairs C D k u v r s) :
    ((crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card:ℝ) ≤
    outlay C D S T a.natAbs s b.1 := by
  have hs' := Nat.cast_pos.mp ((div_pos hs (by norm_num : (0:ℝ)<3)).trans (band_range hs hsm).1)
  have ha' := Int.natAbs_pos.mpr ha
  have hsc := (sc_range hc hs hsm (pairs_mem hb).1).1
  refine (crowd_bound hb hs' ha hd (tau_mul_active ht hc ha' hh hb)).trans ?_
  apply mul_le_mul_of_nonneg_left _ ht.pos.le
  apply add_le_add_left
  refine (div_le_div_of_nonneg_left (show 0 ≤ 2*D*gfac a.natAbs (s*b.1) by unfold gfac;positivity) (by positivity : 0 < S*C/12) hsc).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gcd_prod ha' s b.1) (by positivity : 0 ≤ 2*D)) (by positivity : 0 ≤ S*C/12)).trans_eq ?_
  ring

lemma load_one (ht : Allowance X T) (hc : 0 < C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (hsm : s ∈ band S)
    (k u v r : ℕ) :
    load (pairs C D k u v r s) (freq a r s) ≤
      ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T a.natAbs s c := by
  have h := ht.pos
  refine (sum_le_sum (fun b hb => crowd_outlay ht hc hd hs ha hh hsm
    (k:=k) (u:=u) (v:=v) (r:=r) hb)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans_eq (sum_product ..)
  intro i _ _
  unfold outlay gfac
  positivity


end
end WattEnergy

/-! ### ColumnSum -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma outlay_sum (h k u v : ℕ) (C D S T : ℝ) :
    (∑ s ∈ band S, ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T h s c) =
    ((residue k v D).card:ℝ) * (T * ((24*D/(S*C)) *
      (∑ s ∈ band S, gfac h s) * (∑ c ∈ active k u C, gfac h c) +
        (band S).card * ((active k u C).card:ℝ))) := by
  simp_rw [outlay,sum_const,nsmul_eq_mul,←mul_sum,sum_add_distrib]
  simp_rw [←mul_sum]
  rw [←sum_mul,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one]

lemma outlay_bound (hc : 0 < C) (hd : 0 < D) (hs : 0 < S) (h₁ : 1 ≤ T)
    (ha : 1 ≤ h) (ht : tau h ≤ T) (k u v : ℕ) :
    (∑ s ∈ band S, ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T h s c) ≤
      192 * T^3 * (C*D*S + D^2) := by
  rw [outlay_sum]
  have ht' := zero_le_one.trans h₁
  have hcost : 0 ≤ ∑ s ∈ band S, gfac h s := sum_nonneg fun _ _ => gcd_nn ..
  have hcost' : 0 ≤ ∑ c ∈ active k u C, gfac h c := sum_nonneg fun _ _ => gcd_nn ..
  have hd' : ((residue k v D).card:ℝ) ≤ 2*D := range_card (by positivity) (filter_subset _ _)
  have hh := mul_le_mul hd' (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (gcd_sum ha ht hs.le (band_sub S))
      (by positivity : 0 ≤ 24*D/(S*C))) (gcd_sum ha ht hc.le (active_sub k u C))
        hcost' (by positivity))
    (mul_le_mul (range_card (by positivity : 0 ≤ 2*S) (band_sub S))
      (range_card (by positivity : 0 ≤ 2*C) (active_sub k u C))
      (Nat.cast_nonneg _) (by positivity))) ht') (by positivity) (by positivity)
  refine hh.trans ?_
  have hl : T ≤ T^3 := by simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 3 by norm_num)
  have hr := mul_le_mul_of_nonneg_right (show 8*T ≤ 192*T^3 by linarith) (show 0 ≤ C*D*S by positivity)
  rw [show 24*D/(S*C)*(T*(2*S))*(T*(2*C)) = 96*D*T^2 by field_simp; ring]
  linarith

theorem load_sum (ht : Allowance X T) (hc : 1 ≤ C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (k u v r : ℕ) :
    (∑ s ∈ band S, load (pairs C D k u v r s) (freq a r s)) ≤
      192 * T^3 * (C*D*S + D^2) := by
  have hu := (le_mul_of_one_le_right (Nat.cast_nonneg a.natAbs)
    (by linarith : 1 ≤ 2*C)).trans hh
  have ha' := Int.natAbs_pos.mpr ha
  have hc' := one_pos.trans_le hc
  exact (sum_le_sum (fun s h => load_one ht hc' hd hs ha hh h k u v r)).trans
    (outlay_bound hc' hd hs ht.one ha' (ht.divisors _ ha' hu) k u v)


end
end WattEnergy

/-! ### ColumnPer -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma scale_l (e : Params C D N R S a k) (hl : l ∈ small N) :
    ((a*l:ℤ).natAbs:ℝ) * (2*C) ≤ 4*scale C D N R S a k := by
  obtain ⟨hc,hd,hn,hr,hs,ha,hk⟩ := e.basic
  have hD := e.hd
  have hR := e.hr
  have hS := e.hs
  have hh := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans (Nat.floor_le hn.le)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,scale]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg a.natAbs)) (by positivity : 0 ≤ 2*C)).trans ?_
  rw [show 4*((a.natAbs:ℝ)*k*C*D*N*R*S) =
    (a.natAbs:ℝ)*N*(2*C)*(2*k*D*R*S) by ring]
  refine le_mul_of_one_le_right (by positivity) ?_
  repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  norm_num

def indexed (l : ℕ) (b : Coef) : Coef := fun n r s => b (n*l) r s

theorem column_at (e : Params C D N R S a k)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g)
    (hl : l ∈ small N) (hsm : s ∈ band S) (u v r : ℕ) :
    ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      (N/l+1+8*C^2*S) * ((W 1)^2 * load (pairs C D k u v r s) (freq (a*l) r s)) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have hl' : 0 < l := (mem_Icc.mp hl).1
  have hh : ∀ i ∈ pairs C D k u v r s, entry g r s l 0 i = 0 := by
    intro i _
    simp only [entry,zero_mul,Nat.cast_zero]
    apply hbox
    exact .inr (.inr (.inr (.inr (.inl (by norm_num)))))
  have hu := column_move (by positivity) (freq_separated (D:=D) hc hs hsm (a*l) k u v r)
    hh (N:=N/l) (B:=W 1) (fun n i _ => hg.stepN i.1 i.2 r s n l) (by positivity)
  rw [one_div,one_div,inv_inv] at hu
  simp only [indexed,kernel_pairs hbox]
  exact hu

theorem column_line (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g)
    (hl : l ∈ small N) (u v r : ℕ) :
    ∑ s ∈ band S, ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      (N/l+1+8*C^2*S) * ((W 1)^2 * (192 * T^3 * (C*D*S + D^2))) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := load_sum ht e.hc hd hs (e.numerator hl).1 (scale_l e hl) k u v r
  refine (sum_le_sum (fun s h => column_at e hg hbox hl h u v r)).trans ?_
  simp_rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)) (by positivity)


end
end WattEnergy

/-! ### ColumnEnergy -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

def columnCost (C D N R S : ℝ) := (N+C^2*S)*R*(C*D*S+D^2)

lemma column_n (e : Params C D N R S a k) (hl : l ∈ small N) :
    N/l+1+8*C^2*S ≤ 8*(N/l+C^2*S) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hl
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hh : (l:ℝ) ≤ N := (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans e.hn))
  linarith [ (one_le_div hl').mpr hh ]

lemma column_w (ht : 1 ≤ T) (hw : ∀ j, 0 < W j) :
    3072 * (W 1)^2 * T^3 ≤ (192 * lineCost W * T^4)^2 := by
  have h := hw 1
  rw [mul_pow _ (T^4),←pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_right₀ ht (by norm_num)) (by positivity) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (show (3072:ℝ) ≤ 56^2 by norm_num) (sq_nonneg _)) ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold lineCost;linarith [hw 0]) 2

theorem column_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (u v : ℕ) :
    energy (N/l) R S (indexed l (kernel C D a k u v g)) ≤
      (192 * lineCost W * T^4)^2 * columnCost C D (N/l) R S := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := ht.pos
  have hw' := hw 1
  have h' := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have h (r : ℕ) := (column_line e ht hg hbox hl u v r).trans
    (mul_le_mul_of_nonneg_right (column_n e hl) (by positivity))
  unfold energy
  rw [sum_comm]
  refine (upper_sum h' (by positivity :
      0 ≤ 8*(N/l+C^2*S) * ((W 1)^2 * (192*T^3*(C*D*S+D^2))))
    (fun r _ => (sum_comm ..).le.trans (h r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (column_w ht.one hw)
    (show 0 ≤ columnCost C D (N/l) R S by unfold columnCost;positivity))
  unfold columnCost
  ring

theorem plain_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (u v : ℕ) :
    energy N R S (kernel C D a k u v g) ≤
      (192 * lineCost W * T^4)^2 * columnCost C D N R S := by
  have h : 1 ∈ small N := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa only [Nat.cast_one] using e.hn)⟩
  have he (b : Coef) : indexed 1 b = b := by funext i r s; simp only [indexed,mul_one]
  have H := column_energy e ht hg hbox hw h u v
  rw [Nat.cast_one,div_one,he] at H
  exact H


end
end WattEnergy

/-! ### Reciprocity -/

/- Adapted from the fleet's MovingKloosterman development for the ABL task
   (gb_gwx_bfi_kloosterman_acct1). The larger support and the closed integer
   bands here include the lower endpoints of the Watt sum. -/

/-! ### ReversePhase -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


variable {b : ℕ × ℕ}

def tilted (C : ℝ) (a : ℤ) (r s : ℕ) (b : ℕ × ℕ) :=
  if C/4 < (b.2:ℝ) then (a:ℝ)/((↑(r*b.1):ℝ)*↑(s*b.2)) else 0

def flipped (C D : ℝ) (k u v r s l : ℕ) (g : Weight) (n : ℕ) (b : ℕ × ℕ) :=
  if b.swap ∈ pairs C D k u v r s then entry g r s l n b.swap else 0

lemma rev_mem (hb : b ∈ pairs C D k u v r s) (hd : D/4 < b.2) :
    b.swap ∈ pairs D C 1 0 0 s r := by
  obtain ⟨hc,hb',hcop⟩ := pairs_mem hb
  have hd' : b.2 ∈ residue 1 0 D := mem_filter.mpr ⟨(mem_filter.mp hb').1,by omega⟩
  have hc' : b.1 ∈ residue 1 0 C := mem_filter.mpr ⟨active_sub k u C hc,by omega⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hd',hd⟩,hc'⟩,
    by simpa using hcop.symm⟩

lemma rev_phase (hb : b ∈ pairs C D k u v r s)
    (hr : 0 < r) (hs : 0 < s) (a : ℤ) (l n : ℕ) :
    eC (n*freq (a*l) r s b) =
      eC (n*(freq (-a*l) s r b.swap + tilted C (a*l) r s b.swap)) := by
  have hd : 1 ≤ b.2 := (mem_Icc.mp (mem_filter.mp (pairs_mem hb).2.1).1).1
  have hc := (mem_filter.mp (pairs_mem hb).1).2
  rw [mul_add,eC_add,←osc_freq a,←osc_freq (-a)]
  unfold osc
  rw [eC_reciprocity_two _ (Nat.mul_pos hr hd) (Nat.mul_pos hs (pairs_pos hb))
    (pairs_mem hb).2.2]
  rw [tilted,ite_eq_left (show C/4 < (b.swap.2:ℝ) from hc)]
  simp only [neg_mul,Prod.fst_swap,Prod.snd_swap]
  congr 1
  push_cast
  ring_nf

end
end WattEnergy

/-! ### ReverseStep -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma increment_sq (z : ι → ℝ) (F : ℕ → ι → ℂ) (I : Finset ι) (U : ℕ) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
    2 * (∑ n ∈ range (U+1), ‖∑ i ∈ I, F 0 i * eC (n*z i)‖^2) +
    2 * ((U:ℝ) * ∑ u ∈ range U, ∑ n ∈ range (U+1),
      ‖∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)‖^2) := by
  rw [sum_comm (s:=range U),mul_sum (s:=range (U+1)),mul_sum (s:=range (U+1))]
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  let x := ∑ i ∈ I, F 0 i * eC (n*z i)
  let y (u : ℕ) := ∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)
  have hy := partial_sq y (show n ≤ U from Nat.le_of_lt_succ (mem_range.mp hn))
  have he : (∑ i ∈ I, F n i * eC (n*z i)) = x + ∑ u ∈ range n, y u := by
    dsimp only [x,y]
    rw [sum_comm (s:=range n),←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [←sum_mul,sum_range_sub (fun j => F j i),←add_mul,add_sub_cancel]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  change (‖x‖ + ‖∑ u ∈ range n, y u‖)^2 ≤ 2 * ‖x‖^2 + 2 * ((U:ℝ) * ∑ u ∈ range U, ‖y u‖^2)
  nlinarith [sq_nonneg (‖x‖ - ‖∑ u ∈ range n, y u‖)]

lemma ce_step (w : ℝ) (n : ℕ) :
    ‖eC ((↑(n+1):ℝ)*w) - eC (n*w)‖ ≤ 8 * |w| := by
  refine (norm_eC_sub_le ..).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
  gcongr
  linarith [Real.pi_lt_four]

end
end WattEnergy

/-! ### ReverseBlock -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma near_short (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hU : U*K ≤ 1) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, f i * eC (n*(z i + w i))‖^2) ≤
      130 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) := by
  let G (n : ℕ) (i : ι) := f i * eC (n*w i)
  have he (n : ℕ) (i : ι) : f i * eC (n*(z i+w i)) = G n i * eC (n*z i) := by
    rw [mul_add,eC_add]; unfold G;ring
  have hh (i : ι) (hi : i ∈ I) : ‖G 0 i‖ ≤ B := by
    simp only [G,norm_mul,norm_eC,mul_one];exact hf i hi
  have hd (u : ℕ) (i : ι) (hi : i ∈ I) : ‖G (u+1) i-G u i‖ ≤ B*(8*K) := by
    rw [show G (u+1) i-G u i = f i *
      (eC ((↑(u+1):ℝ)*w i)-eC (u*w i)) by unfold G;ring,norm_mul]
    exact mul_le_mul (hf i hi) ((ce_step ..).trans (by gcongr;exact hw i hi)) (norm_nonneg _) hB
  simp_rw [he]
  refine (increment_sq z G I U).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (column_fixed hδ hs hh _) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => column_fixed hδ hs (hd i) (U+1))) (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hL : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := pow_le_pow_left₀ (by positivity) hU 2
  have ha := mul_le_mul_of_nonneg_right h (show 0 ≤ 128 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) by positivity)
  linarith only [ha]

lemma near_shift (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hU : U*K ≤ 1) (j : ℕ) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, f i * eC (↑(j+n)*(z i + w i))‖^2) ≤
      130 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) := by
  conv_lhs => simp only [Nat.cast_add,add_mul,eC_add,←mul_assoc]
  apply near_short hδ hs hw _ hB hK hU
  intro i hi
  simpa only [norm_mul,norm_eC,mul_one] using hf i hi

end
end WattEnergy

/-! ### ReverseChunks -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma chunk_cover (G : ℕ → ℝ) (hg : ∀ n, 0 ≤ G n) (hm : m ≤ h*(U+1))
    (hc : ∀ j, ∑ n ∈ range (U+1), G (j+n) ≤ X) :
    ∑ n ∈ range m, G n ≤ (↑h:ℝ)*X := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hg i)).trans ?_
  clear hm
  induction h with
  | zero => simp
  | succ v ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hc _)

lemma chunk_sizes (hX : 0 < X) (hK : 0 ≤ K) (hδ : 0 < δ) (hR : 1+K*X ≤ R) :
    ∃ H U : ℕ, ⌊X⌋₊ + 1 ≤ H*(U+1) ∧ (U:ℝ)*K ≤ 1 ∧
        (H:ℝ)*(U+1+1/δ) ≤ 2*(X+R*(1+1/δ)) := by
  have hR' : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans hR
  have hr := one_pos.trans_le hR'
  let U := ⌊X/R⌋₊
  let H := ⌈R⌉₊
  have hu : (U:ℝ)*R ≤ X := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have ht : X < (U+1:ℝ)*R := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hh : R ≤ (H:ℝ) := Nat.le_ceil _
  have hb : (H:ℝ) ≤ 2*R := by unfold H; linarith [Nat.ceil_lt_add_one hr.le]
  refine ⟨H,U,?_,?_,?_⟩
  · have h := (Nat.floor_le hX.le).trans_lt (ht.trans_le (mul_le_mul_of_nonneg_left hh (by positivity)))
    rw [mul_comm] at h
    apply Nat.succ_le_of_lt
    exact_mod_cast h
  · apply le_of_mul_le_mul_right _ hX
    rw [mul_assoc,one_mul]
    exact (mul_le_mul_of_nonneg_left (show K*X ≤ R by linarith) (Nat.cast_nonneg _)).trans hu
  · refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (U:ℝ)+1+1/δ)).trans ?_
    linarith only [hu]

end
end WattEnergy

/-! ### ReverseSieve -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem near_fixed (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hX : 0 < X) (hR : 1+K*X ≤ R) :
    (∑ n ∈ range (⌊X⌋₊+1), ‖∑ i ∈ I, f i * eC (n*(z i+w i))‖^2) ≤
      260 * (X+R*(1+1/δ)) * (B^2 * load I z) := by
  obtain ⟨H,U,hm,hu,hc⟩ := chunk_sizes hX hK hδ hR
  have hL : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine (chunk_cover (fun n : ℕ => ‖∑ i ∈ I, f i * eC (n*(z i+w i))‖^2) (fun _ => sq_nonneg _) hm
    (near_shift hδ hs hw hf hB hK hu)).trans ?_
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ 130 * (B^2 * load I z) by positivity)
  convert h using 1 <;> ring

theorem near_move (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, F 0 i = 0)
    (hb : ∀ u i, i ∈ I → ‖F (u+1) i - F u i‖ ≤ B/X)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hX : 0 < X) (hR : 1+K*X ≤ R) :
    (∑ n ∈ small X, ‖∑ i ∈ I, F n i * eC (n*(z i+w i))‖^2) ≤
      260 * (X+R*(1+1/δ)) * (B^2 * load I z) := by
  have hu := Nat.floor_le hX.le
  have hr := (show 0 ≤ 1 + K*X by positivity).trans hR
  have hl : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine (column_telescope_sq hf (fun i => z i + w i) ⌊X⌋₊).trans ?_
  have h (u : ℕ) := near_fixed hδ hs hw (f:=fun i => F (u+1) i - F u i)
    (hb u) (by positivity) hK hX hR
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => h u)) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_right hu (by positivity))
    (by positivity) hX.le).trans_eq ?_
  field_simp

end
end WattEnergy

/-! ### ReverseKernel -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem rev_kernel (hr : 0 < r) (hs : 0 < s) (hbox : OnBox C D N R S g)
    (a : ℤ) (k u v n l : ℕ) :
    indexed l (kernel C D a k u v g) n r s =
    ∑ b ∈ pairs D C 1 0 0 s r, flipped C D k u v r s l g n b *
      eC (n*(freq (-a*l) s r b + tilted C (a*l) r s b)) := by
  rw [indexed,kernel_pairs hbox]
  let P := pairs C D k u v r s
  let Q := pairs D C 1 0 0 s r
  rw [←sum_subset (filter_subset (fun b => D/4 < (b.2:ℝ)) P)
    (f:=fun b => entry g r s l n b * eC (n*freq (a*l) r s b)) (by
      intro b hb hh
      have h : (b.2:ℝ) ≤ D/4 := le_of_not_gt (fun h => hh (mem_filter.mpr ⟨hb,h⟩))
      rw [entry,hbox _ _ _ _ _ (.inr (.inr (.inl h))),zero_mul])]
  have hh : (P.filter (fun b => D/4 < (b.2:ℝ))).image Prod.swap =
      Q.filter (fun b => b.swap ∈ P) := by
    ext b
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨rev_mem hb hd,by simpa using hb⟩
    · intro h
      obtain ⟨hb,h⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨b.swap,mem_filter.mpr ⟨h,(mem_filter.mp (pairs_mem hb).1).2⟩,rfl⟩
  conv_rhs =>
    simp only [flipped,ite_mul,zero_mul,←sum_filter]
    rw [←hh,sum_image (fun i _ j _ he => Prod.swap_injective he)]
  refine sum_congr rfl fun b hb => ?_
  rw [rev_phase (mem_filter.mp hb).1 hr hs]
  rfl

end
end WattEnergy

/-! ### ReverseTilt -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def turn (C D N R S : ℝ) (a : ℤ) := 1 + (a.natAbs:ℝ)*N/(C*D*R*S/144)

lemma rev_tilt (e : Params C D N R S a k) (hm : r ∈ band R) (hs : s ∈ band S)
    (l : ℕ) (b : ℕ × ℕ) (hb : b ∈ pairs D C 1 0 0 s r) :
    |tilted C (a*l) r s b| ≤ ((a.natAbs:ℝ)*l)/(C*D*R*S/144) := by
  obtain ⟨hc,hd,hn,hr,hS,_⟩ := e.basic
  rw [tilted]
  split_ifs with h
  · have h1 := (sc_range hd hr hm (pairs_mem hb).1).1
    have h2 : S*C/12 ≤ (↑(s*b.2):ℝ) := by
      rw [Nat.cast_mul]
      exact (le_of_eq (by ring)).trans (mul_le_mul (band_range hS hs).1.le h.le (by positivity) (by positivity))
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(r*b.1):ℝ)*↑(s*b.2)),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (le_of_eq (by ring)).trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  · rw [abs_zero]; positivity

lemma rev_turn (e : Params C D N R S a k) (hl : l ∈ small N) :
    1 + ((a.natAbs:ℝ)*l)/(C*D*R*S/144)*(N/l) = turn C D N R S a := by
  have hl' : 0 < l := (mem_Icc.mp hl).1
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold turn
  field_simp

lemma flipped_step (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j)
    (k u v r s l n : ℕ) (b : ℕ × ℕ) (hn : 0 < N) :
    ‖flipped C D k u v r s l g (n+1) b - flipped C D k u v r s l g n b‖ ≤ W 1 / (N/l) := by
  unfold flipped
  split_ifs
  · exact hg.stepN ..
  · rw [sub_zero,norm_zero];have := hw 1;positivity

end
end WattEnergy

/-! ### ReverseAt -/

namespace WattEnergy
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
  have h₁ := Nat.cast_pos.mp ((div_pos hr (by norm_num : (0:ℝ)<3)).trans (band_range hr hm).1)
  have h₂ := Nat.cast_pos.mp ((div_pos hS (by norm_num : (0:ℝ)<3)).trans (band_range hS hs).1)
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
end WattEnergy

/-! ### ReverseTotal -/

namespace WattEnergy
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
      260 * revLength C D N R S a l * ((W 1)^2 * (192*T^3*(D*C*R+C^2))) := by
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
      99840 * (W 1)^2*T^3 * (revLength C D N R S a l * S * (D*C*R+C^2)) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := ht.pos
  have hu := length_pos e l
  have h := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  unfold energy
  simp_rw [sum_comm (s:=band R) (t:=band S)]
  rw [sum_comm]
  refine (upper_sum h (by positivity : 0 ≤ 260 * revLength C D N R S a l *
    ((W 1)^2 * (192*T^3*(D*C*R+C^2)))) (fun s hh =>
      (sum_comm ..).le.trans (rev_line e ht hg hbox hw hl hh u v))).trans_eq ?_
  ring

end
end WattEnergy

/-! ### Energy -/

/-! Bounds on the squared norms obtained by completion and the two large sieves. -/

noncomputable section
namespace WattSum
open Finset WattEnergy
open scoped Classical

variable {B : ℕ → ℝ} {T : ℝ}

lemma Regular.zero {f : ℝ → ℂ} (h : Regular B f) (x : ℝ) : ‖f x‖ ≤ B 0 := by
  simpa using (h 0).2 x

lemma reverse_const (hw : ∀ j, 0 < B j) (ht : 1 ≤ T) :
    99840 * (B 1)^2*T^3 ≤ (192 * lineCost B * T^4)^2 := by
  have h0 := hw 0
  have h1 := hw 1
  rw [mul_pow _ (T^4),←pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_right₀ ht (by norm_num)) (by positivity) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (show (99840:ℝ) ≤ 316^2 by norm_num) (sq_nonneg _)) ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold lineCost; linarith) 2

namespace Box
variable (p : Box)

def forward := expense p.cLen p.dLen p.nLen p.R p.S
def colsCost := columnCost p.cLen p.dLen p.nLen p.R p.S
def reverse :=
  revLength p.cLen p.dLen p.nLen p.R p.S 1 1 * p.S * (p.dLen*p.cLen*p.R+p.cLen^2)
def cheap := min (min p.forward p.colsCost) p.reverse

def loss (B : ℕ → ℝ) (T : ℝ) := 192 * lineCost (ctrl B) * T^4

lemma forward_pos : 0 < p.forward := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  rw [forward,expense,cLen,dLen,nLen_eq]
  positivity

lemma cols_pos : 0 < p.colsCost := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  rw [colsCost,columnCost,cLen,dLen,nLen_eq]
  positivity

lemma reverse_pos : 0 < p.reverse := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  unfold reverse revLength turn cLen dLen
  rw [nLen_eq]
  positivity

lemma cheap_pos : 0 < p.cheap := lt_min (lt_min p.forward_pos p.cols_pos) p.reverse_pos

lemma adm (a : Data B) (ht : Allowance (27*p.X) T) :
    Allowance (4*scale p.cLen p.dLen p.nLen p.R p.S a.sign 1) T := by
  rwa [scale_eq,←mul_assoc,show (4:ℝ)*(27/4) = 27 by norm_num]

lemma reverse_bound (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.inner a) ≤ (loss B T)^2 * p.reverse := by
  have h := p.param a
  have h₁ : 1 ∈ small p.nLen :=
    mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using h.hn)⟩
  have he (b : Coef) : indexed 1 b = b := by funext i r s; simp only [indexed,mul_one]
  have z := rev_sum h (p.adm a ht) (p.smooth a hB) (p.support a) (ctrl_pos hB) h₁ 0 0
  rw [Nat.cast_one,div_one,he,←p.inner_eq a] at z
  have hv : revLength p.cLen p.dLen p.nLen p.R p.S a.sign 1 =
      revLength p.cLen p.dLen p.nLen p.R p.S 1 1 := by
    unfold revLength turn; rw [a.abs,Int.natAbs_one]
  rw [hv] at z
  exact z.trans (mul_le_mul_of_nonneg_right (reverse_const (ctrl_pos hB) ht.one) p.reverse_pos.le)

theorem energy_bound (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.inner a) ≤ (loss B T)^2 * p.cheap := by
  rw [cheap,mul_min_of_nonneg _ _ (sq_nonneg _),mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine le_min (le_min ?_ ?_) (p.reverse_bound a hB ht)
  · rw [p.inner_eq a]
    exact kernel_energy (p.param a) (p.adm a ht) (p.smooth a hB) (p.support a) (ctrl_pos hB) 0 0
  · rw [p.inner_eq a]
    exact plain_energy (p.param a) (p.adm a ht) (p.smooth a hB) (p.support a) (ctrl_pos hB) 0 0

lemma gamma_bound (a : Data B) (ht : Allowance (27*p.X) T) (n : ℕ) (hn : n ∈ small p.nLen) :
    ‖p.gamma a n‖ ≤ T * (B 0)^2 := by
  have e := p.param a
  have hu := (e.numerator hn).2
  rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast,p.scale_eq,←mul_assoc,
      show (4:ℝ)*(27/4)=27 by norm_num] at hu
  have t := ht.divisors n (mem_Icc.mp hn).1 hu
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _u ∈ n.divisors, (B 0)^2 := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul,sq]
      exact mul_le_mul (a.rl.zero _) (a.rr.zero _) (norm_nonneg _) ((norm_nonneg _).trans (a.rl.zero 0))
    _ ≤ T * (B 0)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right t (sq_nonneg _)

def coeff (a : Data B) (w : Table) : Coef :=
  fun n r s => if r.Coprime s then w r s * p.gamma a n else 0

lemma form_eq (a : Data B) (w : Table) :
    p.form a w = ∑ n ∈ small p.nLen, ∑ r ∈ band p.R, ∑ s ∈ band p.S,
      p.coeff a w n r s * p.inner a n r s := by
  unfold form entry coeff
  rw [p.rows_band, sum_comm (s:=small p.nLen)]
  refine sum_congr rfl fun r _ => ?_
  rw [p.cols_band,sum_filter,sum_comm (s:=small p.nLen)]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : r.Coprime s
  · simp only [ite_eq_left h,small,nLen,mul_sum,mul_assoc]
  · simp only [ite_eq_right h,zero_mul,sum_const_zero]

lemma coeff_sq (a : Data B) (w : Table) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.coeff a w) ≤ 3*p.N * (p.mass w * (T*(B 0)^2)^2) := by
  rw [←p.nLen_eq]
  have hp := p.np
  have hcard : ((small p.nLen).card:ℝ) ≤ p.nLen :=
    range_card (by rw [nLen_eq]; positivity) (Subset.rfl)
  refine upper_sum hcard (mul_nonneg (p.mass_nn w) (sq_nonneg _)) (fun n hn => ?_)
  rw [mass,p.rows_band,sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [p.cols_band,sum_filter,sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases h : r.Coprime s
  · simp only [coeff,ite_eq_left h,norm_mul]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (p.gamma_bound a ht n hn) 2) (sq_nonneg _)
  · simp [coeff,h]

theorem form_sq (a : Data B) (w : Table) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    ‖p.form a w‖^2 ≤ 3*p.N * (p.mass w * (T*(B 0)^2)^2) * ((loss B T)^2 * p.cheap) := by
  rw [p.form_eq]
  exact (scalar_le ..).trans (mul_le_mul (p.coeff_sq a w ht) (p.energy_bound a hB ht)
    (energy_nn ..) ((energy_nn ..).trans (p.coeff_sq a w ht)))

end Box
end WattSum
end

/-! ### Uniform -/

/-! Uniform constants for the ranges covered by elementary completion. -/

noncomputable section
namespace WattSum
open Finset WattEnergy

variable {B : ℕ → ℝ} {T L ε : ℝ}

lemma Estimate.weaken {P Q : Box → Prop} (h : Estimate P) (hQ : ∀ p, Q p → P p) :
    Estimate Q := by
  intro ε he B hb
  obtain ⟨K,hK,h⟩ := h ε he B hb
  exact ⟨K,hK,fun p hp => h p (hQ p hp)⟩

lemma Box.bound.mono {p : Box} {a : Data B} {w : Table} {H K : ℝ}
    (h : p.bound H ε a w) (hle : H ≤ K) : p.bound K ε a w := by
  have := p.xp
  unfold Box.bound at *
  refine h.trans ?_
  gcongr

lemma Estimate.union {P Q : Box → Prop} (h : Estimate P) (k : Estimate Q) :
    Estimate (fun p => P p ∨ Q p) := by
  intro ε he B hb
  obtain ⟨K,hK,h⟩ := h ε he B hb
  obtain ⟨L,hL,k⟩ := k ε he B hb
  refine ⟨max K L,lt_max_of_lt_left hK,fun p hp a w => ?_⟩
  rcases hp with hp|hp
  · exact (h p hp a w).mono (le_max_left ..)
  · exact (k p hp a w).mono (le_max_right ..)

lemma admissible (he : 0 < ε) : ∃ H : ℝ, 0 < H ∧
    ∀ p : Box, ∃ T : ℝ, Allowance (27*p.X) T ∧ T^5 ≤ H * p.X^ε := by
  obtain ⟨K,hK,h⟩ := allowance_exists (show 0 < ε/2 by positivity)
  refine ⟨(K*((27:ℝ)/4)^(ε/2))^2,by positivity,fun p => ?_⟩
  have hx := p.xp
  obtain ⟨T,hT,heq⟩ := h (27/4*p.X) (one_le_mul_of_one_le_of_one_le (by norm_num) p.hX)
  rw [←mul_assoc,show (4:ℝ)*(27/4) = 27 by norm_num] at hT
  refine ⟨T,hT,?_⟩
  calc
    _ ≤ T^(4*2) := pow_le_pow_right₀ hT.one (by norm_num)
    _ = _ := by
      rw [pow_mul,heq,Real.mul_rpow (by norm_num) hx.le,←mul_assoc, mul_pow _ (p.X^_),
        sq (p.X^_),←Real.rpow_add hx,add_halves]

namespace Box
variable (p : Box)

def cst (B : ℕ → ℝ) (L : ℝ) :=
  Real.sqrt (3*L) * (B 0)^2 * (192 * lineCost (ctrl B))

lemma cst_pos (hB : ∀ j, 0 < B j) (hl : 0 < L) : 0 < cst B L := by
  have := hB 0
  have := lineCost_pos (ctrl_pos hB)
  unfold cst
  positivity

lemma extracting_energy (a : Data B) (w : Table) (hB : ∀ j, 0 < B j) (hl : 0 < L)
    (ht : Allowance (27*p.X) T)
    (h : energy p.nLen p.R p.S (p.inner a) ≤ (loss B T)^2 * (L*p.budget)) :
    ‖p.form a w‖ ≤ cst B L * T^5 * Real.sqrt (p.mass w) *
      Real.sqrt p.N * Real.sqrt p.budget := by
  have hm := p.mass_nn w
  have hn := p.np
  have hbb := p.budget_pos
  have h₁ := cst_pos hB hl
  have h₂ := one_pos.trans_le ht.one
  have hs : ‖p.form a w‖^2 ≤
      3*p.N * (p.mass w * (T*(B 0)^2)^2) * ((loss B T)^2 * (L*p.budget)) := by
    rw [p.form_eq]
    exact (scalar_le ..).trans (mul_le_mul (p.coeff_sq a w ht) h
      (energy_nn ..) ((energy_nn ..).trans (p.coeff_sq a w ht)))
  refine le_of_sq_le_sq (hs.trans_eq ?_) (by positivity)
  unfold loss cst
  simp only [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hn.le,Real.sq_sqrt hbb.le,
    Real.sq_sqrt (show 0 ≤ 3*L by positivity)]
  ring

end Box

theorem from_energy {P : Box → Prop} (hl : 0 < L)
    (hE : ∀ p : Box, P p → ∀ B : ℕ → ℝ, (∀ j, 0 < B j) → ∀ a : Data B, ∀ T,
      Allowance (27*p.X) T →
      energy p.nLen p.R p.S (p.inner a) ≤ (Box.loss B T)^2 * (L*p.budget)) :
    Estimate P := by
  intro ε he B hb
  obtain ⟨H,hH,h⟩ := admissible he
  refine ⟨Box.cst B L * H,mul_pos (Box.cst_pos hb hl) hH,fun p hp a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := h p
  refine (p.extracting_energy a w hb hl ht (hE p hp B hb a T ht)).trans ?_
  have := Box.cst_pos hb hl
  rw [mul_assoc (Box.cst B L) H]
  gcongr

theorem elementary (hl : 0 < L) :
    Estimate (fun p => p.cheap ≤ L*p.budget) :=
  from_energy hl fun p hp _ hb a _ ht =>
    (p.energy_bound a hb ht).trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

theorem cut (hl : 0 < L) :
    Issued ↔ Estimate (fun p => L*p.budget < p.cheap) := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),
    fun h => ((elementary hl).union h).weaken (fun _ _ => le_or_gt _ _)⟩

end WattSum
end

/-! ### Ranges -/

/-! An explicit reduction of the smooth multiplicative estimate. -/

noncomputable section
namespace WattSum
open WattEnergy
namespace Box
variable (p : Box)

def width := p.C * p.S * (p.C + p.D*p.R)
def length := p.penalty * (p.R*p.S + p.N)
def diagonal := p.D^2 * p.N * p.R

lemma width_pos : 0 < p.width := by
  have := p.cp
  have := p.sp
  have := p.rp
  have := p.dp
  unfold width
  positivity

lemma length_ge : p.R*p.S+p.N ≤ p.length := by
  have := p.np
  have := p.rp
  have := p.sp
  exact le_mul_of_one_le_left (by positivity) p.onePenalty

lemma N_le_length : p.N ≤ p.length :=
  (le_add_of_nonneg_left (mul_nonneg p.rp.le p.sp.le)).trans p.length_ge

lemma length_pos : 0 < p.length := p.np.trans_le p.N_le_length

lemma diag_pos : 0 < p.diagonal := mul_pos (mul_pos (pow_pos p.dp _) p.np) p.rp

lemma budget_eq : p.budget = p.diagonal + p.length*p.width := by
  unfold budget diagonal length width
  ring

lemma diag_le : p.diagonal ≤ p.budget := by
  rw [budget_eq]
  exact le_add_of_nonneg_right (mul_nonneg p.length_pos.le p.width_pos.le)

lemma off_le : p.length*p.width ≤ p.budget := by
  rw [budget_eq]
  exact le_add_of_nonneg_left p.diag_pos.le

lemma baseline_le : p.N*p.width ≤ p.budget :=
  (mul_le_mul_of_nonneg_right p.N_le_length p.width_pos.le).trans p.off_le

lemma forward_le (h : p.N*p.R*p.C^3*p.S^2 ≤ p.budget) :
    p.cheap ≤ 8300*p.budget := by
  refine (min_le_of_left_le (min_le_left ..)).trans ?_
  have he : p.forward = 27/4*p.diagonal + 81/8*(p.N*p.R*p.C^3*p.S^2) := by
    rw [forward,expense,nLen_eq,cLen,dLen,diagonal]
    ring
  rw [he]
  linarith only [h,p.diag_le,p.budget_pos]

lemma middle_le : p.N*p.R*(p.C*p.D*p.S+p.D^2) ≤ p.budget := by
  rw [budget_eq]
  calc
    _ ≤ p.diagonal + p.N*p.width := by
      have := mul_nonneg (mul_nonneg p.np.le (sq_nonneg p.C)) p.sp.le
      unfold diagonal width
      linarith only [this]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right p.N_le_length p.width_pos.le) _

lemma cols_le (h : p.C^2*p.S ≤ p.N) :
    p.cheap ≤ 8300*p.budget := by
  refine (min_le_of_left_le (min_le_right ..)).trans ?_
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  rw [colsCost,columnCost,cLen,dLen,nLen_eq]
  calc
    _ ≤ (6*p.N)*p.R*(3*(p.C*p.D*p.S+p.D^2)) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul_of_nonneg_right _ h₄.le
        linarith only [h,h₅]
      · linarith only [show 0 ≤ p.C*p.D*p.S by positivity,sq_nonneg p.D]
    _ = 18*(p.N*p.R*(p.C*p.D*p.S+p.D^2)) := by ring
    _ ≤ _ := by linarith only [p.middle_le,p.budget_pos]

lemma turn_le : turn p.cLen p.dLen p.nLen p.R p.S 1 =
    1 + 192*p.N/(p.C*p.D*p.R*p.S) := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  rw [turn,cLen,dLen,nLen_eq,Int.natAbs_one,Nat.cast_one]
  field_simp
  ring

lemma revLen : revLength p.cLen p.dLen p.nLen p.R p.S 1 1 ≤
    3*p.N + 19*(p.D^2*p.R) + 3648*(p.N*p.D/(p.C*p.S)) := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  rw [revLength,turn_le,nLen_eq,dLen,Nat.cast_one,div_one]
  calc
    _ ≤ 3*p.N + (1+192*p.N/(p.C*p.D*p.R*p.S))*(19*(p.D^2*p.R)) := by
      have hd : 1 ≤ p.D^2*p.R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.hd) p.hr
      gcongr
      linarith only [hd]
    _ = _ := by field_simp; ring

lemma tilt_le : p.N*p.D/(p.C*p.S)*p.width ≤ p.budget := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  calc
    _ = p.N*p.D*p.C + p.diagonal := by
      rw [width,diagonal]
      field_simp
    _ ≤ p.N*p.R*(p.C*p.D*p.S+p.D^2) := by
      have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le p.hr p.hs)
        (show 0 ≤ p.N*p.D*p.C by positivity)
      unfold diagonal
      linarith only [h]
    _ ≤ p.budget := p.middle_le

lemma reverse_le (h : p.D^2*p.R*p.width ≤ p.budget) :
    p.cheap ≤ 8300*p.budget := by
  refine (min_le_right ..).trans ?_
  have he : p.reverse = 9/4*(revLength p.cLen p.dLen p.nLen p.R p.S 1 1 * p.width) := by
    rw [reverse,width,cLen,dLen]
    ring
  rw [he]
  have h' := mul_le_mul_of_nonneg_right p.revLen p.width_pos.le
  linarith only [h',p.baseline_le,h,p.tilt_le,p.budget_pos]

/-- Parameters left over after the three estimates. -/
def Hard : Prop :=
  p.budget < p.N*p.R*p.C^3*p.S^2 ∧ p.N < p.C^2*p.S ∧
  p.budget < p.D^2*p.R*p.width

lemma cheap_or_hard : p.cheap ≤ 8300*p.budget ∨ p.Hard := by
  by_cases h : p.N*p.R*p.C^3*p.S^2 ≤ p.budget
  · exact .inl (p.forward_le h)
  by_cases hn : p.C^2*p.S ≤ p.N
  · exact .inl (p.cols_le hn)
  by_cases hd : p.D^2*p.R*p.width ≤ p.budget
  · exact .inl (p.reverse_le hd)
  exact .inr ⟨not_le.mp h,not_le.mp hn,not_le.mp hd⟩

lemma Hard.short_D {p : Box} (h : p.Hard) : p.D^2 < p.C^3*p.S^2 := by
  apply lt_of_mul_lt_mul_right _ (mul_nonneg p.np.le p.rp.le)
  have := p.diag_le.trans_lt h.1
  unfold diagonal at this
  linarith only [this]

lemma Hard.long_D {p : Box} (h : p.Hard) : p.length < p.D^2*p.R :=
  lt_of_mul_lt_mul_right (p.off_le.trans_lt h.2.2) p.width_pos.le

lemma Hard.long_C {p : Box} (h : p.Hard) :
    p.length * (p.C+p.D*p.R) < p.N*p.R*p.C^2*p.S := by
  apply lt_of_mul_lt_mul_right _ (mul_nonneg p.cp.le p.sp.le)
  have := p.off_le.trans_lt h.1
  unfold width at this
  linarith only [this]

end Box

theorem unrestricted_easy : Estimate (fun p => ¬p.Hard) :=
  (elementary (show (0:ℝ) < 8300 by norm_num)).weaken
    (fun p hp => p.cheap_or_hard.resolve_right hp)

theorem residual_iff : Issued ↔ Estimate Box.Hard := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),
    fun h => (h.union unrestricted_easy).weaken (fun p _ => Classical.em p.Hard)⟩

end WattSum
end

/-! ### Rear -/

/-! Completion after inverting the fraction. The discrete Abel step and the
    phase estimates are adapted from the ABL LongLens, LongApply and
    LongTranspose modules in gb_gwx_bfi_kloosterman_acct1. -/
namespace WattEnergy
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


def backLine (m k u s : ℕ) (A : ℤ) (C Y : ℝ) (G : ℝ → ℂ) :=
  ∑ c ∈ residue k u C, if (s*c).Coprime m then
    G c * (lens (C/4) Y c * osc A m s c) else 0

theorem back_weight (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k.Coprime m) (hc : 0 < C)
    {G : ℝ → ℂ} {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hf : Differentiable ℝ G) (hb : ∀ x, ‖G x‖ ≤ B₀) (hv : ∀ x, ‖deriv G x‖ ≤ B₁ / C)
    (u s : ℕ) (A : ℤ) (Y : ℝ) :
    ‖backLine m k u s A C Y G‖ ≤
    (B₀ + 2 * B₁) * ((1 + 2*(128*(|Y|/C))) *
       basic m A (2*C)) := by
  have ht := basic_nonneg hm A (by positivity : 0 ≤ 2*C)
  by_cases hh : s.Coprime m
  · let P (i : ℕ) := if (i+1) % k = u % k ∧ Nat.Coprime (i+1) m then osc A m s (i+1) else 0
    let H (i : ℕ) := lens (C/4) Y (i+1)
    have hu := Nat.floor_le (show (0:ℝ) ≤ 2*C by positivity)
    have hp : ∀ l ≤ ⌊2*C⌋₊, ‖∑ i ∈ range l, H i * P i‖ ≤
       (1 + 2*(128*(|Y|/C))) *
       basic m A (2*C) := by
      intro l hu'
      have hl' := (Nat.cast_le.mpr hu').trans hu
      refine discrete_abel hc (by positivity) (by positivity) hl' ?_ ?_ ?_
      · intro j hj
        unfold P
        rw [shift_filter m k u (osc A m s)]
        exact unweighted hm hk hkm hh ((Nat.cast_le.mpr hj).trans hl') u A
      · intro i
        exact (norm_eC _).le
      · intro i
        refine (lens_step (show 0 < C/4 by positivity) Y (i+1)).trans_eq ?_
        ring_nf
    refine le_trans (le_of_eq (congrArg norm ?_)) (abel hc h₁ (by positivity) hu hp hf hb hv)
    simp only [H,P,mul_ite,mul_zero]
    rw [shift_filter m k u (fun c => G c * (lens (C/4) Y c * osc A m s c))]
    simp only [backLine,residue,layer,sum_filter,Nat.coprime_mul_iff_left,ite_and,ite_eq_left hh]
  · simp only [backLine,Nat.coprime_mul_iff_left,hh,false_and,ite_false,sum_const_zero,norm_zero]
    positivity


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
    have hd' : (d:ℝ) ≤ D/4 := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨hd,h⟩))
    simp only [hbox _ d n r s (.inr (.inr (.inl hd'))),zero_mul,ite_self,sum_const_zero])]
  split_ifs with hh
  · refine sum_congr rfl fun d hd => sum_congr rfl fun c hc => ?_
    have hc' := (coprime_residue hu hc).symm
    have he : Nat.Coprime (k*r*d) (s*c) ↔ (s*c).Coprime (r*d) := by
      rw [mul_assoc,Nat.coprime_mul_iff_left]
      exact (and_iff_right (Nat.coprime_mul_iff_right.mpr ⟨hh,hc'⟩)).trans Nat.coprime_comm
    rw [if_congr he rfl rfl]
    split_ifs with he
    · by_cases he' : (c:ℝ) ≤ C/4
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


lemma angle_upper (e : Params C D N R S a k) (hn : n ∈ small N)
    (hr : r ∈ band R) (hs : s ∈ band S) (hd : d ∈ active k v D) :
    1 + 2*(128*(|angle a n r s d|/C)) ≤ 256 * turn C D N R S a := by
  obtain ⟨hc,hD,hN,hR,hS,_⟩ := e.basic
  have hu := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hN.le)
  have hh := (sc_range hD hR hr hd).1
  have hj := (band_range hS hs).1.le
  have ht : |angle a n r s d|/C ≤ a.natAbs*N/(C*D*R*S/144) := by
    rw [angle,abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(r*d):ℝ)*s),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.cast_mul,div_div]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
    rw [show C*D*R*S/144 = (R*D/12)*(S/3)*C/4 by ring]
    apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
    gcongr
  unfold turn
  linarith only [ht]

end
end WattEnergy

/-! ### Transpose -/

/-! Using one derivative in the modulus variable. -/
noncomputable section
namespace WattEnergy
open Finset
open scoped Classical

variable {a : ℤ} {n r s d : ℕ} {C D N R S T : ℝ} {W : ℕ → ℝ} {g : Weight}

def CRegular (C : ℝ) (W : ℕ → ℝ) (g : Weight) : Prop :=
  ∀ d n r s : ℝ, Differentiable ℝ (fun c => g c d n r s) ∧
    (∀ c, ‖g c d n r s‖ ≤ W 0) ∧
    ∀ c, ‖deriv (fun c => g c d n r s) c‖ ≤ W 1 / C

lemma turn_pos (e : Params C D N R S a 1) : 0 < turn C D N R S a := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold turn
  positivity

lemma rear_one (e : Params C D N R S a 1) (hn : n ∈ small N)
    (hr : r ∈ band R) (hs : s ∈ band S) (hd : d ∈ active 1 0 D)
    (hg : CRegular C W g) (hw : ∀ j, 0 < W j) :
    ‖rear C a 1 0 n r s d g‖ ≤
      lineCost W * (256 * turn C D N R S a) * basic (r*d) (-(a*n)) (2*C) := by
  have hp := (mem_Icc.mp (band_sub R hr)).1
  have hd₀ := (mem_Icc.mp (active_sub 1 0 D hd)).1
  obtain ⟨hf,hb,hv⟩ := hg d n r s
  have hc := e.basic.1
  have hq := back_weight (Nat.mul_pos hp hd₀) e.hk (Nat.coprime_one_left _) hc
    (hw 0).le (hw 1).le hf hb hv 0 s (-(a*n)) (angle a n r s d)
  have hv₀ := basic_nonneg (Nat.mul_pos hp hd₀) (-(a*n)) (by positivity : 0 ≤ 2*C)
  rw [mul_assoc (lineCost W)]
  exact hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (angle_upper e hn hr hs hd) hv₀) (lineCost_pos hw).le)

lemma turned_scale (e : Params C D N R S a 1) : 4 * (R*D) ≤ 4*scale C D N R S a 1 := by
  have e' : Params D C N S R a 1 := ⟨e.hd,e.hc,e.hn,e.hs,e.hr,e.ha,e.hk⟩
  refine e'.scale_lower.2.1.trans_eq ?_
  unfold scale
  ring

lemma rear_kernel (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hn : n ∈ small N) (hr : r ∈ band R) (hs : s ∈ band S)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j) :
    ‖kernel C D a 1 0 0 g n r s‖ ≤
      (lineCost W * (256 * turn C D N R S a) * (48*T^3)) * cost D C R (a*n:ℤ).natAbs r := by
  have hpr := (mem_Icc.mp (band_sub R hr)).1
  have hps := (mem_Icc.mp (band_sub S hs)).1
  obtain ⟨hc,hd,_,hR,_⟩ := e.basic
  obtain ⟨ha,hA⟩ := e.numerator hn
  have hl := lineCost_pos hw
  have ht' := turn_pos e
  have hq := basic_sum_le ht hd hR hc (neg_ne_zero.mpr ha)
    (by rw [Int.natAbs_neg]; exact hA) (turned_scale e) hr 1 0
  rw [Int.natAbs_neg] at hq
  rw [turn_kernel hpr hps (Nat.coprime_one_right _) hb,ite_eq_left (Nat.coprime_one_left _),
    mul_assoc _ (48*T^3)]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun _ h => rear_one e hn hr hs h hg hw

lemma rear_sq_sum (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hn : n ∈ small N) (hs : s ∈ band S) :
    ∑ r ∈ band R, ‖kernel C D a 1 0 0 g n r s‖^2 ≤
      (lineCost W * (256 * turn C D N R S a) * (48*T^3))^2 * (8*T*(C^2+D^3*R^2)) := by
  obtain ⟨hc,hd,_,hR,_⟩ := e.basic
  obtain ⟨ha,hA⟩ := e.numerator hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cost_sq_sum ht hd hR hc (Int.natAbs_pos.mpr ha) hA) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun r h => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (rear_kernel e ht hn h hs hg hb hw) 2

theorem rear_energy (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j) :
    energy N R S (kernel C D a 1 0 0 g) ≤
      (192 * lineCost W * T^4)^2 *
      ((256 * turn C D N R S a)^2 * expense D C N S R) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht0 := ht.pos
  have h := range_card hn.le (Subset.rfl : small N ⊆ Icc 1 ⌊N⌋₊)
  have h' := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  have hp : 0 ≤ (lineCost W * (256 * turn C D N R S a) * (48*T^3))^2 *
      (8*T*(C^2+D^3*R^2)) := by positivity
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*S) hp) ?_).trans ?_
  · intro n hnn
    rw [sum_comm]
    exact upper_sum h' hp fun _ hs' => rear_sq_sum e ht hg hb hw hnn hs'
  · unfold expense
    refine (le_mul_of_one_le_right (by positivity) ht.one).trans_eq ?_
    ring

end WattEnergy

namespace WattSum.Box
open WattEnergy
variable {B : ℕ → ℝ} {T : ℝ} (p : Box)

lemma smooth_c (a : Data B) (hB : ∀ j, 0 < B j) :
    CRegular p.cLen (ctrl B) (p.testFn a) := by
  intro d n r s
  obtain ⟨hd,hb⟩ := a.DZ ⌊r⌋₊ ⌊s⌋₊ (n/p.N) (d/p.D)
  obtain ⟨hd',hb'⟩ := rescale p.cp hd hb
  refine ⟨hd',fun c => (a.bound_test ..).trans ?_,fun c => (hb' c).trans ?_⟩
  · unfold ctrl; linarith [hB 0]
  · unfold ctrl cLen
    have := p.cp
    field_simp
    linarith [hB 1]

def reciprocal := (256 * turn p.cLen p.dLen p.nLen p.R p.S 1)^2 *
    expense p.dLen p.cLen p.nLen p.S p.R

theorem reciprocal_bound (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.inner a) ≤ (loss B T)^2 * p.reciprocal := by
  rw [p.inner_eq,reciprocal]
  have ht' := rear_energy (p.param a) (p.adm a ht) (p.smooth_c a hB) (p.support a) (ctrl_pos hB)
  simpa only [turn,a.abs,Int.natAbs_one,loss] using ht'

end WattSum.Box
end

/-! ### Tight -/

/-! In the range left by the forward estimates the reciprocal phase
    has uniformly bounded variation. -/

noncomputable section
namespace WattSum
open WattEnergy
namespace Box

variable {p : Box}

lemma Hard.short_n (h : p.Hard) : p.N < p.D^2*p.R := p.N_le_length.trans_lt h.long_D

lemma Hard.small_turn (h : p.Hard) : p.N ≤ p.C*p.D*p.R*p.S := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (p.C^2*p.S)*(p.D^2*p.R) := by
      rw [sq]
      exact mul_le_mul h.2.1.le h.short_n.le h₅.le (by positivity)
    _ ≤ (p.C^2*p.S)*(p.D^2*p.R)*(p.R*p.S) := le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le p.hr p.hs)
    _ = _ := by ring

lemma Hard.turn_bound (h : p.Hard) :
    turn p.cLen p.dLen p.nLen p.R p.S 1 ≤ 193 := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  rw [p.turn_le]
  apply le_trans (b:=1+192)
  · apply add_le_add_right
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left h.small_turn (by norm_num))
  · norm_num

lemma reciprocal_main (p : Box) : p.N*p.S*p.C^2 ≤ p.budget := by
  refine le_trans ?_ p.baseline_le
  unfold width
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  linarith only [show 0 ≤ p.N*p.C*p.S*p.D*p.R by positivity]

def turnK : ℝ := (256 * 193 : ℝ)^2 * 17

lemma turnK_pos : 0 < turnK := by unfold turnK; norm_num

lemma reciprocal_cost (h : p.Hard) (h' : p.N*p.S*p.D^3*p.R^2 ≤ p.budget) :
    p.reciprocal ≤ turnK * p.budget := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  have h₆ : 0 < p.cLen := by unfold cLen; positivity
  have h₇ : 0 < p.dLen := by unfold dLen; positivity
  have h₈ : 0 < p.nLen := by rw [nLen_eq]; positivity
  have h₉ : 0 < turn p.cLen p.dLen p.nLen p.R p.S 1 := by unfold turn; positivity
  rw [reciprocal,expense,turnK,mul_assoc _ 17]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
    exact h.turn_bound
  · rw [cLen,dLen,nLen_eq]
    linarith only [p.reciprocal_main,h',p.budget_pos]

def Tight (p : Box) : Prop := p.Hard ∧ p.budget < p.N*p.S*p.D^3*p.R^2

lemma Tight.short_C (h : p.Tight) : p.C^2 < p.D^3*p.R^2 := by
  apply lt_of_mul_lt_mul_left _ (mul_nonneg p.np.le p.sp.le)
  linarith only [p.reciprocal_main.trans_lt h.2]

lemma Tight.long_D (h : p.Tight) :
    p.length * (p.C+p.D*p.R) * p.C < p.N*p.D^3*p.R^2 := by
  apply lt_of_mul_lt_mul_right _ p.sp.le
  have := p.off_le.trans_lt h.2
  unfold width at this
  linarith only [this]

end Box

theorem reciprocal_estimate :
    Estimate (fun p => p.Hard ∧ p.N*p.S*p.D^3*p.R^2 ≤ p.budget) :=
  from_energy Box.turnK_pos fun p hp _ hb a _ ht =>
    (p.reciprocal_bound a hb ht).trans
      (mul_le_mul_of_nonneg_left (Box.reciprocal_cost hp.1 hp.2) (sq_nonneg _))

theorem complementary : Estimate (fun p => ¬p.Tight) := by
  refine (unrestricted_easy.union reciprocal_estimate).weaken ?_
  intro p hp
  by_cases h : p.Hard
  · exact .inr ⟨h,le_of_not_gt fun hh => hp ⟨h,hh⟩⟩
  · exact .inl h

theorem tight_iff : Issued ↔ Estimate Box.Tight := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),
    fun h => (h.union complementary).weaken (fun p _ => Classical.em p.Tight)⟩

end WattSum
end
