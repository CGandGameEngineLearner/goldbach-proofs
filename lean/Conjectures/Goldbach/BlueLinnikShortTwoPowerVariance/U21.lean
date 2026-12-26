import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U20
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger021 for the common LinnikFiveUnconditional environment.

/- HarpVolume -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}
open Skew (Budget)
variable {b₀ : ℝ}

lemma tau_mass (hp : Ram.Good A) (hb : Budget X b₀) (ha : Ram.mass A ≤ X) :
    (2:ℝ)^A.card ≤ b₀ := by
  have he : (Ram.mass A).primeFactors = A := Nat.primeFactors_prod hp
  have hh : Squarefree (Ram.mass A) := by
    have h := Nat.squarefree_prod_primeFactors (Ram.mass A)
    rw [he] at h
    exact h
  have ht := Skew.Band.Mean.tau_pf hh
  rw [he] at ht
  exact ht.trans (hb.short (mem_Icc.mpr ⟨hp.pos,ha⟩))

lemma active_le (hp : Ram.Good P) (h : Low P Q t β) :
    (P.powerset.filter (fun A => β A ≠ 0)).card ≤ Q := by
  let F := P.powerset.filter (fun A => β A ≠ 0)
  have hg : ∀ A ∈ F, Ram.Good A :=
    fun _ hA => hp.sub (mem_powerset.mp (mem_filter.mp hA).1)
  have hi : Set.InjOn Ram.mass ↑F := fun _ hA _ hB => Ram.good_inj (hg _ hA) (hg _ hB)
  have hs : F.image Ram.mass ⊆ range Q := by
    intro d hd
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (h.cutoff A (mem_filter.mp hA).2)
  rw [←card_image_of_injOn hi]
  exact (card_le_card hs).trans (card_range _).le

theorem Low.total_bound (h : Low P Q t β) (hp : Ram.Good P) (ht : 0 ≤ t)
    (hb : Budget X b₀) (hq : Q ≤ X) :
    total P β ≤ Q * (t*b₀^3) := by
  let F := P.powerset.filter (fun A => β A ≠ 0)
  have he : total P β = ∑ A ∈ F, |β A| * 2^A.card := by
    symm
    refine sum_subset (filter_subset _ _) fun A ha hn => ?_
    have hh : β A = 0 := by by_contra hs; exact hn (mem_filter.mpr ⟨ha,hs⟩)
    rw [hh,abs_zero,zero_mul]
  have hu := zero_le_one.trans hb.one
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (active_le hp h))
    (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨hs,ha⟩ := mem_filter.mp hA
  have hw := tau_mass (hp.sub (mem_powerset.mp hs)) hb ((h.cutoff _ ha).le.trans hq)
  refine (mul_le_mul_of_nonneg_right (h.height _ (mem_powerset.mp hs))
    (by positivity : (0:ℝ) ≤ 2^A.card)).trans ?_
  rw [mul_right_comm,←mul_pow,mul_comm t]
  apply mul_le_mul_of_nonneg_right _ ht
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hw 3)
  rw [←pow_mul,mul_comm A.card,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _


end
end Linnik2.Harp

end

/- HarpBound -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}
open Skew (Budget)
variable {b₀ : ℝ}

theorem compare_integer (hp : Ram.Good P) (hw : UnitOn P W)
    (hc : ∀ p ∈ P, Counts l p (δ p)) (ht : 0 ≤ t)
    (h : ∀ i, Low P Q t (η i)) (hb : Budget X b₀) (hq : Q ≤ X)
    (a : ℤ) (n : ℕ) :
    |(∑ i ∈ range n, region P η l W (a+i)) - n*middle η| ≤
      2*(Q*(t*b₀^3))^Fintype.card I +
      n * (t^Fintype.card I * (multiplier I P δ-1)) := by
  let v := full P η l W
  have hf := comparison hp hw hc ht (η:=η) (fun i => (h i).height)
  have he : (∏ i, total P (η i)) ≤ (Q*(t*b₀^3))^Fintype.card I := by
    rw [←card_univ,←prod_const]
    exact prod_le_prod₀ (fun i _ => total_nn _ _) (fun i _ => (h i).total_bound hp ht hb hq)
  refine (abs_sub_le _ (n*v) _).trans (add_le_add
    ((integer_gap hp hw η l a n).trans (mul_le_mul_of_nonneg_left he (by positivity))) ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

def bill (I : Type*) [Fintype I] (P : Finset ℕ) (δ : ℕ → ℝ) :=
  4^Fintype.card I * ∑ p ∈ P, tax p (δ p)

omit [DecidableEq I] in
lemma multiplier_bound (hc : ∀ p ∈ P, Counts l p (δ p)) :
    multiplier I P δ ≤ Real.exp (bill I P δ) := by
  rw [bill,mul_sum,Real.exp_sum,multiplier]
  refine prod_le_prod₀ (fun p h => add_nonneg zero_le_one
    (mul_nonneg (by positivity) (tax_nn (hc p h).1))) (fun p _ => ?_)
  rw [add_comm]
  exact Real.add_one_le_exp _


end
end Linnik2.Harp

end

/- HarpOffsets -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
open Sieve Sieve.Shell
variable {N : ℕ} [NeZero N] {D₀ : Band} {y₀ : I → ZMod N} {v₀ : I × I → ℤ} {u₀ : I → Bool}

def hits (v : I × I → ℤ) (p : ℕ) := ∑ j, flag p (v j)

def offsets (W a : ℤ) (y : I → ZMod N) (k : I → Bool) (i : I) :=
  a-W*shiftVal y k i

omit [NeZero N] in
lemma hits_counts (hw : IsUnit (W : ZMod p)) (a : ℤ) (y : I → ZMod N) (k : I → Bool) :
    Counts (offsets W a y k) p (hits (diff y k) p) := by
  refine ⟨sum_nonneg (fun _ _ => flag_nn _ _),fun i j hne hd => ?_⟩
  have he : (p:ℤ) ∣ diff y k (i,j) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
    rw [offsets,offsets,sub_sub_sub_cancel_left,←mul_sub,Int.cast_mul] at hd
    rw [diff,ite_eq_right hne]
    have hv := hw.mul_left_cancel
      (show (W:ZMod p) * ((↑(shiftVal y k j - shiftVal y k i)):ZMod p) =
       (W:ZMod p) * 0 from by rw [hd,mul_zero])
    rw [←neg_sub,Int.cast_neg,hv,neg_zero]
  exact le_trans (show 1 ≤ flag p (diff y k (i,j)) by rw [flag,ite_eq_left he])
    (single_le_sum (f:=fun j => flag p (diff y k j)) (fun _ _ => flag_nn _ _) (mem_univ _))

omit [DecidableEq I] in
lemma tax_sum (S : Band) (v : I × I → ℤ) :
    ∑ p ∈ S.support, tax p (hits v p) = 8*S.base + 2 * ∑ j, S.pairs (v j) := by
  have he (p : ℕ) : tax p (hits v p) =
      8*(p:ℝ)⁻¹^2 + 2 * ∑ i, flag p (v i)*(p:ℝ)⁻¹ := by
    rw [tax,hits,←sum_mul]
    ring
  simp only [he,sum_add_distrib,←mul_sum,Band.base]
  rw [sum_comm (s:=S.support)]
  simp only [Band.pairs,Wheel.marks,sum_filter,flag,ite_mul,one_mul,zero_mul]


end
end Linnik2.Harp

end

/- HarpTariff -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
open Sieve Sieve.Shell
variable {N : ℕ} [NeZero N] {D₀ : Band} {y₀ : I → ZMod N} {v₀ : I × I → ℤ} {u₀ : I → Bool}

lemma same_price (I : Type*) [Fintype I] [DecidableEq I] :
    (4:ℝ)^Fintype.card I = price I := by
  simp only [Shell.price,Slot,Fintype.card_finset,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_comm _ 2,pow_mul,show (2:ℝ)^2=4 by norm_num]

lemma bill_bound (S : Band) (v : I × I → ℤ) :
    bill I S.support (hits v) ≤ 2*friction I (Rings S.num) (S.flags v) := by
  rw [bill,same_price,tax_sum,friction,S.toll_id]
  have h : 0 ≤ price I := Nat.cast_nonneg _
  nlinarith only [mul_nonneg h S.base_nn]

open Real

lemma exp_bound {x y a b : ℝ} (h : x ≤ y+a)
    (hy : 0 ≤ y) (hu : y ≤ 1) (ha : 0 ≤ a) (hb : exp a - 1 ≤ b) :
    exp x - 1 ≤ exp 1 * (y+b) := by
  apply (sub_le_sub (exp_le_exp.mpr h) le_rfl).trans
  rw [exp_add]
  have he := mul_le_mul (exp_le_exp.mpr hu) hb (sub_nonneg.mpr (one_le_exp_iff.mpr ha))
    (exp_pos 1).le
  linarith only [he,Wheel.exp_tiny hy hu]

theorem cost [Nonempty I] (S : Band) (hn : 0 < n)
    (h : Wheel.Outside n.factorial S.support)
    (hd : drift I n ≤ 1) (v : I × I → ℤ)
    (hc : ∀ p ∈ S.support, Counts l p (hits v p)) :
    multiplier I S.support (hits v) - 1 ≤ exp 1 * (drift I n + S.loss I v) := by
  obtain ⟨j,hj⟩ := S.max_rate hn h v
  exact (sub_le_sub (multiplier_bound hc) le_rfl).trans
    (exp_bound ((bill_bound S v).trans hj) (by unfold drift Shell.price;positivity)
      hd (mul_nonneg (Nat.cast_nonneg _) (S.pairs_nn _))
      (show exp ((exponent I:ℝ)*S.pairs (v j))-1 ≤ S.loss I v from
        single_le_sum (f:=fun i => Wheel.energy (exponent I) (Wheel.marks S.support (v i)))
          (fun _ _ => Wheel.energy_nn _ _) (mem_univ j)))


end
end Linnik2.Harp

end

/- HarpStrip -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon (Tor)
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
open Sieve Sieve.Shell
variable {N : ℕ} [NeZero N] {D₀ : Band} {y₀ : I → ZMod N} {v₀ : I × I → ℤ} {u₀ : I → Bool}
open Skew (Budget)
variable {b₀ : ℝ}

def onClass (P : Finset ℕ) (β : Finset ℕ → ℝ) (a W : ℤ) (x : ZMod N) :=
  ensemble P β (a+W*x.val)

omit [Fintype I] [DecidableEq I] in
lemma offset_eq (a W : ℤ) (x : ZMod N) (y : I → ZMod N) (i : I) :
    a+W*(↑(x-y i).val:ℤ) =
    offsets W a y (wrap (fun j => (y j).val) x) i + W*x.val := by
  rw [offsets,shiftVal,wrap]
  by_cases he : x.val < (y i).val
  · have h := (y i).val_lt
    rw [wrap_val _ _ he,decide_eq_true he,ite_eq_left rfl,Int.natCast_sub (by omega),Int.natCast_add]
    ring
  · rw [ZMod.val_sub (not_lt.mp he),decide_eq_false he,ite_eq_right (by decide : ¬false=true),
      Int.natCast_sub (not_lt.mp he)]
    ring

lemma strip_sum (P : Finset ℕ) (β : Finset ℕ → ℝ) (a W : ℤ) (x : ZMod N)
    (y : I → ZMod N) :
    (∏ i, onClass P β a W (x-y i)) =
      ∑ k : I → Bool, zone (fun i => (y i).val) k x *
        region P (fun _ => β) (offsets W a y k) W x.val := by
  simp only [zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact prod_congr rfl fun i _ => by rw [onClass,offset_eq]


end
end Linnik2.Harp

end

/- HarpSeam -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon (Tor)
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
open Sieve Sieve.Shell
variable {N : ℕ} [NeZero N] {D₀ : Band} {y₀ : I → ZMod N} {v₀ : I × I → ℤ} {u₀ : I → Bool}
open Skew (Budget)
variable {b₀ : ℝ}

open Real
def rounding (I : Type*) [Fintype I] (Q N : ℕ) (B : ℝ) :=
  2*(Q*B^3)^Fintype.card I/(N:ℝ)

lemma cutdown {u v : ℝ} {m : ℕ}
    (hv : 0 ≤ v) (hm : m ≤ N) (hh : |t| ≤ u + m*v) :
    |t / N| ≤ u / N + v := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm v]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hv))

theorem zone_bound [Nonempty I] (S : Band) (hn : 0 < n)
    (ho : Wheel.Outside n.factorial S.support) (hd : drift I n ≤ 1)
    (h : Low S.support Q t β) (ht : 0 ≤ t)
    (hw : UnitOn S.support W) (hb : Budget X b₀) (hq : Q ≤ X)
    (a : ℤ) (y : I → ZMod N) (k : I → Bool) :
    |𝔼 x : ZMod N, zone (fun i => (y i).val) k x *
      region S.support (fun _ => β) (offsets W a y k) W x.val| ≤
    t^Fintype.card I * (rounding I Q N b₀ + exp 1 * (drift I n + S.loss I (diff y k))) := by
  obtain ⟨c,d,hd',he⟩ := zone_segment (n:=N) (fun i => (y i).val) k
  rw [he,segment_mean hd']
  have hc : ∀ p ∈ S.support, Counts (offsets W a y k) p (hits (diff y k) p) :=
    fun p hp => hits_counts (hw p hp) _ _ _
  have hf := compare_integer S.valid hw hc ht (fun _ => h) hb hq c (d-c)
  have hm : middle (fun _ : I => β) = 0 := by simp [middle,h.centered]
  rw [hm,mul_zero,sub_zero] at hf
  have hx := sub_nonneg.mpr (multiplier_one hc)
  have h₀ := cutdown (N:=N) (mul_nonneg (pow_nonneg ht _) hx)
    ((Nat.sub_le d c).trans hd') hf
  refine h₀.trans ?_
  rw [mul_add (t^_),rounding]
  exact add_le_add (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (cost S hn ho hd (diff y k) hc) (pow_nonneg ht _))


end
end Linnik2.Harp

end

/- HarpCyclic -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon (Tor)
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
open Sieve Sieve.Shell
variable {N : ℕ} [NeZero N] {D₀ : Band} {y₀ : I → ZMod N} {v₀ : I × I → ℤ} {u₀ : I → Bool}
open Skew (Budget)
variable {b₀ : ℝ}

theorem periodic_bound [Nonempty I] (S : Band) (hn : 0 < n)
    (ho : Wheel.Outside n.factorial S.support) (hd : drift I n ≤ 1)
    (h : Low S.support Q t β) (ht : 0 ≤ t)
    (hw : UnitOn S.support W) (hb : Budget X b₀) (hq : Q ≤ X)
    (a : ℤ) (y : I → ZMod N) :
    |𝔼 x : ZMod N, ∏ i, onClass S.support β a W (x-y i)| ≤
      ∑ k : I → Bool, t^Fintype.card I * (rounding I Q N b₀ +
        Real.exp 1 * (drift I n + S.loss I (diff y k))) := by
  simp_rw [strip_sum,partial_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
    zone_bound S hn ho hd h ht hw hb hq a y k)


end
end Linnik2.Harp

end

/- HarpGrid -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter Harp
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε t b₀ : ℝ}
variable {n Q X : ℕ} {W : ℤ} {β : Finset ℕ → ℝ}

def allowance (J : Type*) [Fintype J] [DecidableEq J] :=
  (Fintype.card (J → Bool):ℝ) * (1 + Real.exp 1 * (1 + Fintype.card (J × J)))

lemma allowance_pos (J : Type*) [Fintype J] [DecidableEq J] : 0 < allowance J := by
  have c : 0 < Fintype.card (J → Bool) := Fintype.card_pos
  unfold allowance; positivity

theorem Frame.truncated (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support)
    (hd : drift (Vertex I) n ≤ 1) (hd' : drift (Vertex I) n ≤ ε)
    (hl : Low S.support Q t β) (ht : 0 ≤ t)
    (hw : UnitOn S.support W) (hB : Skew.Budget X b₀) (hq : Q ≤ X)
    (hr : Harp.rounding (Vertex I) Q N b₀ ≤ ε) (a : ℤ) :
    volume (shifts N A) (onClass S.support β a W) ≤
      t^Fintype.card (Vertex I) * allowance (Vertex I) * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  have eqn := GridCS.expansion (shifts N A) (onClass S.support β a W + 1)
  simp only [add_sub_cancel_right,Sieve.centered,Pi.add_apply,Pi.one_apply] at eqn
  rw [eqn]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (periodic_bound S hn hs hd hl ht hw hB hq a
    (vertex (shifts N A) u v))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  rw [partial_sum,allowance,mul_left_comm, mul_assoc,←card_univ (α:=Vertex I → Bool),←nsmul_eq_mul,
    ←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty,←mul_expect,
    expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (t^_),add_mul,one_mul,mul_assoc (exp 1),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hr (mul_le_mul_of_nonneg_left
    (add_le_add hd' (h.loss_avg he hb v k)) (exp_pos _).le)) (pow_nonneg ht _)


end
end Linnik2.Cubes.Words

end

/- HarpSmall -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter Harp
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε t b₀ : ℝ}
variable {n Q X : ℕ} {W : ℤ} {β : Finset ℕ → ℝ}

open AP

lemma unit_wheel (B y : ℕ) : UnitOn (band B y).support (wheel B) := by
  intro p hp
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime]
  exact ((Nat.Prime.coprime_iff_not_dvd ((band B y).valid p hp)).mpr
    (mem_filter.mp hp).2).symm

omit [NeZero N] in
lemma low_round (J : Type*) [Fintype J] {z : ℕ} (hz : 1 ≤ z) (he : 0 < ε)
    (hu : 2/ε ≤ (z:ℝ)) (hb : 0 ≤ b₀) (hc : b₀ ≤ z)
    (hN : z^(2323*Fintype.card J+1) ≤ N) :
    Harp.rounding J (z^2320) N b₀ ≤ ε := by
  have p := pow_pos (show 0 < z from hz) (2323*Fintype.card J+1)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (p.trans_le hN)
  rw [Harp.rounding,div_le_iff₀ hn,Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hc 3)
      (by positivity : (0:ℝ) ≤ (z:ℝ)^2320)) (Fintype.card J)) zero_le_two) ?_
  rw [←pow_add,←pow_mul]
  have r := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hN) he.le
  rw [Nat.cast_pow,pow_succ,mul_comm _ (z:ℝ),←mul_assoc] at r
  have l := (div_le_iff₀ he).mp hu
  rw [mul_comm] at l
  exact (mul_le_mul_of_nonneg_right l (by positivity)).trans r

lemma vertices (I : Type*) [Fintype I] : Fintype.card (Vertex I) = 2^Fintype.card I := by
  simp [Vertex]


end
end Linnik2.Cubes.Words

end

/- HarpSupply -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter Harp
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε t b₀ : ℝ}
variable {n Q X : ℕ} {W : ℤ} {β : Finset ℕ → ℝ}

open AP
variable {y z C : ℕ} {σ R : ℝ}

structure Reserve (I : Type*) [Fintype I] (B M m N y z C : ℕ) : Prop where
  capacity : 2*N ≤ 2^(M^2)
  short : Fintype.card I*((m+1)*(C*2^(B*M))) < N
  width : y ≤ N
  depth : z^(2323*Fintype.card (Vertex I)+1) ≤ N

def Supply (I : Type*) [Fintype I] [DecidableEq I] (B M m y z : ℕ) (σ : ℝ) :=
  1 ≤ M ∧ ∀ (N : ℕ) [NeZero N] (C : ℕ), Reserve I B M m N y z C →
    ∀ d : I → Fin m → ℕ, Forms B C d → ∀ r : ℕ,
    ∀ (t : ℝ) (β : Finset ℕ → ℝ), Low (band B y).support (z^2320) t β → 0 ≤ t →
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N)
      (onClass (band B y).support β r (wheel B)) ≤ (t * σ)^(2^Fintype.card I)

theorem supply (I : Type*) [Fintype I] [DecidableEq I]
    (hm : 2*exponent (Vertex I) < m) (he : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∃ M₀ z₀ : ℕ, ∀ M ≥ M₀, ∀ z ≥ z₀,
      ∀ b₀ : ℝ, Skew.Budget (z^6000) b₀ → b₀ ≤ z → ∀ y,
      Supply I n.factorial M m y z σ := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := σ^(2^Fintype.card I) / allowance (Vertex I)
  have hp : 0 < δ := div_pos (pow_pos he _) (allowance_pos _)
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (a.and (eventually_ge_atTop 1))
  obtain ⟨z₀,hZ⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℕ)).and
    (lim.eventually (eventually_ge_atTop (2/δ))))
  refine ⟨M₀,z₀,?_⟩
  intro M hM₀ z hz₀ b₀ hB hc y
  obtain ⟨ha,hl⟩ := hM M hM₀
  obtain ⟨hz,hu⟩ := hZ z hz₀
  have : NeZero M := ⟨by omega⟩
  refine ⟨hl,?_⟩
  intro N _ C g d l r t β he ht
  have hcnt : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (g.width.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans
      g.capacity))
  have hq := pow_le_pow_right₀ hz (by decide : (2320:ℕ) ≤ 6000)
  have hf := frame y l g.short g.capacity
  refine (hf.truncated hp.le (ha _ (band_out _ _) hcnt) hn (band_out _ _)
    (le_min_iff.mp hd).2 (le_min_iff.mp hd).1 he ht (unit_wheel _ _) hB hq
    (low_round _ hz hp hu (zero_le_one.trans hB.one) hc g.depth) r).trans_eq ?_
  rw [mul_assoc,show allowance (Vertex I)*δ = σ^(2^Fintype.card I) from
    mul_div_cancel₀ _ (allowance_pos _).ne',mul_pow,vertices]


end
end Linnik2.Cubes.Words

end

/- HarpClass -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

theorem cut_probe [Nonempty I]
    (h : Supply I B M m y z σ) (hs : 0 ≤ σ) (hR : 0 < R) (g : Reserve I B M m N y z C)
    (hl : Low (band B y).support (z^2320) t β) (ht : 0 ≤ t)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, onClass (band B y).support β r (wheel B) x *
      ∏ i, probe M m B (d i) (u i) x| ≤ R^Fintype.card I * (t * σ) := by
  have : NeZero M := ⟨by have := h.1; omega⟩
  exact GridCS.test (mul_nonneg ht hs) hR (h.2 N C g d hd r t β hl ht) u hu

theorem cut_class [Nonempty I] [Nonempty J]
    (h : Supply I B M m y z σ) (hs : 0 ≤ σ) (hR : 0 < R) (g : Reserve I B M m N y z C)
    (hl : Low (band B y).support (z^2320) t β) (ht : 0 ≤ t)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, onClass (band B y).support β r (wheel B) x *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤ R^Fintype.card I * (t * σ) := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  apply (abs_expect_le _ _).trans
  refine expect_le univ_nonempty ?_
  intro w _
  exact cut_probe h hs hR g hl ht _ (hd w) (fun i => pull r (d i (w i)) (u i))
    (fun i _ => hu i _) r


end
end Linnik2.Cubes.Full

end

/- HarpGlobal -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem cut_period (hb : 0 < B)
    (h : Supply I B M m y z σ) (hs : 0 ≤ σ) (hR : 0 < R) (g : Reserve I B M m N y z C)
    (hl : Low (band B y).support (z^2320) t β) (ht : 0 ≤ t)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (omegaW B x * ensemble (band B y).support β x.val) *
      (v (x.val % wheel B) * ∏ i, batch M B (d i) (u i) x)| ≤
       R^Fintype.card I * (t * σ) := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  let D := R^Fintype.card I * (t * σ)
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [omegaW,lift_embed _ r.isLt,embed_id r.isLt,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt r.isLt,Nat.cast_add,Nat.cast_mul,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  apply mul_le_mul_of_nonneg_left _ (scale_nn _ _)
  simp only [mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (cut_class h hs hR g hl ht d hd u hu r.val)


end
end Linnik2.Cubes.Full

end

/- HarpDeep -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

variable [Nonempty I] [NeZero (wheel n.factorial)]

theorem low_dyads
    (h : Supply I n.factorial M m y z σ) (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Reserve I n.factorial M m N y z (n*2^n.factorial))
    (hl : Low (band n.factorial y).support (z^2320) t β) (ht : 0 ≤ t)
    (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k) (hc : ∀ i k, a i k ≤ n)
    (u : I → ZMod (wheel n.factorial*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel n.factorial, |v r| ≤ 1) :
    |𝔼 x, (omegaW n.factorial x * ensemble (band n.factorial y).support β x.val) *
      (v (x.val % wheel n.factorial) * ∏ i, dyads (M*n.factorial) (a i) (u i) x)| ≤
      R^Fintype.card I * (t * σ) := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  simp only [decompose]
  exact cut_period (Nat.factorial_pos n) h hs hR g hl ht _ (valid_labels a ha hc) u hu v hv


end
end Linnik2.Cubes.Full

end

/- RibbonVeil -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def veiled (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ) (c : ℕ → ℝ) :=
  𝔼 z, 𝔼 j, (c (b j) * h (κ z - b j)) * 𝔼 i, g (κ z - a i) * e (blade κ a b z i j)

theorem veil_four [Nonempty I] (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ)
    (v : ℤ → ℝ) (c : ℕ → ℝ) (hv : ∀ x, |v x| ≤ 1) (hc : ∀ x, |c x| ≤ 1) :
    (veiled κ a b e h (v*g) c)^4 ≤
      input κ b h 2 ^ 2 * input κ a g 4 * frame κ a b e := by
  have p : (veiled κ a b e h (v*g) c)^2 ≤ input κ b h 2 * stage κ a b e (v*g) := by
    refine (cs_pair (fun z j => c (b j) * h (κ z - b j)) (fun z j =>
      𝔼 i, (v*g) (κ z - a i) * e (blade κ a b z i j))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _)
    refine expect_le_expect fun z _ => expect_le_expect fun j _ => ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hc (b j)) 2)
  have q : input κ a (v*g) 4 ≤ input κ a g 4 := by
    refine expect_le_expect fun z _ => expect_le_expect fun i _ => ?_
    rw [Pi.mul_apply,mul_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [←(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (hv _)
  rw [show 4=2*2 by rfl,pow_mul,mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) p 2).trans ?_
  rw [mul_pow,stage_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have d := cs_pair (fun z (ij : I × I) => (v*g) (κ z-a ij.1)*(v*g) (κ z-a ij.2))
    (fun z ij => 𝔼 j, e (blade κ a b z ij.1 j) * e (blade κ a b z ij.2 j))
  simp only [←univ_product_univ,expect_product] at d
  exact d.trans (mul_le_mul_of_nonneg_right ((input_four κ a (v*g)).trans q)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _))


end
end Linnik2.Ribbon

end

/- RibbonMasks -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def Separates (f : ℤ → ℝ) :=
  ∃ W : ℕ, 0 < W ∧ ∃ (v : Fin W → ℤ → ℝ) (w : Fin W → ℕ → ℝ),
    (∀ i x, |v i x| ≤ 1) ∧ (∀ i b, |w i b| ≤ 1) ∧
    ∀ (x : ℤ) (b : ℕ), f (x-b) = 𝔼 i, v i x * w i b

lemma ave_sq [Nonempty I] (f : I → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, f i^2 := by
  have p := expect_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) f
  simpa only [one_pow,one_mul,expect_const univ_nonempty] using p

lemma ave_four [Nonempty I] (f : I → ℝ) : (𝔼 i, f i)^4 ≤ 𝔼 i, f i^4 := by
  rw [show 4=2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (ave_sq f) 2).trans ?_
  simpa only [pow_mul] using ave_sq (fun i => f i^2)

variable {f : ℤ → ℝ}

theorem Separates.four [Nonempty I] (hf : Separates f)
    (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ) :
    (anchored κ a b (f*e) h g)^4 ≤
      input κ b h 2 ^ 2 * input κ a g 4 * frame κ a b e := by
  obtain ⟨W,hw,v,w,hv,hc,eq⟩ := hf
  have : Nonempty (Fin W) := ⟨⟨0,hw⟩⟩
  have d : anchored κ a b (f*e) h g =
      𝔼 i, veiled κ a b e h (v i * g) (w i) := by
    unfold anchored veiled
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun z _ => ?_
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun j _ => ?_
    simp only [mul_expect]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply,blade,eq,expect_mul,mul_expect]
    exact expect_congr rfl fun _ _ => by ring
  rw [d]
  exact (ave_four _).trans (expect_le univ_nonempty fun i _ =>
    veil_four κ a b e h g (v i) (w i) (hv i) (hc i))


end
end Linnik2.Ribbon

end

/- RibbonPeriodic -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

def cloak (W : ℕ) (v : ℕ → ℝ) (x : ℤ) := v (x:ZMod W).val / W

theorem cloak_sep [NeZero W] {u : ℕ → ℝ} (hu : ∀ i < W, |u i| ≤ 1) :
    Separates (cloak W u) := by
  let r : ℤ → Fin W := fun x => ⟨(x:ZMod W).val,ZMod.val_lt _⟩
  let v (i : Fin W) (x : ℤ) : ℝ := if r x = i then 1 else 0
  let w (i : Fin W) (b : ℕ) := u ((↑i.val - b : ZMod W).val)
  refine ⟨W,NeZero.pos _,v,w,?_,fun _ _ => hu _ (ZMod.val_lt _),?_⟩
  · intro i x
    unfold v; split <;> simp
  intro x b
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,sum_eq_single (r x)]
  · simp only [cloak,w,v,↓reduceIte,one_mul,r,ZMod.natCast_zmod_val,Int.cast_sub,
      Int.cast_natCast]
  · intro i _ hi
    simp [v,Ne.symm hi]
  · simp


end
end Linnik2.Ribbon

end

/- RibbonTwist -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

theorem Separates.bilinear (hψ : Separates ψ) [Nonempty I] [Nonempty J] [Nonempty Z] (h g : ℤ → ℝ)
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 ≤ δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ C) (he : expands S c e) (hε : 0 ≤ ε) (hκ : quiet κ δ ε) :
    anchored κ (steps a k) (steps b l) (ψ*e) h g ^ 4 ≤
      input κ (steps b l) h 2 ^ 2 * input κ (steps a k) g 4 *
      (C ^ 4 * priceAll a b Q K H N k l δ ε) :=
  (hψ.four _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (frame_bound hq hs hK hd hδ ha hb ht hN hc he hε hκ)
    (mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => by positivity)))

theorem Separates.interval (hψ : Separates ψ) [Nonempty I] [Nonempty J]
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 < δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ C) (he : expands S c e)
    (hh : inside X h) (hg : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+l)*D + r*P ≤ M) :
    pointSum ((k+l)*D) X (steps a k) (steps b l) (ψ*e) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 *
      (C^4 * priceAll a b Q K H N k l δ ((1/(2*P*δ))^r)) * M := by
  have : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin P) := ⟨⟨0,hp⟩⟩
  have h₁ (i : Fin k → I) : steps a k i ≤ (k+l)*D :=
    (stepped ha).trans (Nat.mul_le_mul_right _ (Nat.le_add_right k l))
  have h₂ (i : Fin l → J) : steps b l i ≤ (k+l)*D :=
    (stepped hb).trans (Nat.mul_le_mul_right _ (Nat.le_add_left l k))
  have hA := hψ.bilinear h g hq hs hK hd.le hδ ha hb ht hN hc he
    (by positivity : 0 ≤ (1/(2*P*δ))^r) (pad_quiet hm hp hd (-↑(r*P:ℕ)) r)
  change anchored (flat M P r) _ _ _ _ _ ^ 4 ≤
    input (flat M P r) _ _ 2 ^ 2 * input (flat M P r) _ _ 4 * _ at hA
  rw [flat_blend hp h₁ h₂ hh hx,flat_input hp h₂ hh hx (by decide),
    flat_input hp h₁ hg hx (by decide)] at hA
  exact clear_range (by positivity) hA

theorem Separates.band (hψ : Separates ψ) [Nonempty I] [Nonempty J]
    (hF : F ⊆ Icc 1 L) (hC : 0 ≤ C) (hA : ∀ d ∈ F, |A d| ≤ C)
    (hq : 0 < Q) (hR : R ≤ 2*Q) (hK : cutDiv Q K)
    (hd : 0 < δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hh : inside X h) (hg : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+l)*D + r*P ≤ M) :
    pointSum ((k+l)*D) X (steps a k) (steps b l) (ψ * cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 *
      ((cap L C Q)^4 * priceAll a b Q K H N k l δ ((1/(2*P*δ))^r)) * M := by
  have h₁ : ∀ d ∈ F, 0 < d := fun _ hd => (mem_Icc.mp (hF hd)).1
  have hs : ∀ x ∈ segment F Q R, bands Q x := by
    intro x hx
    obtain ⟨_,hl,hu⟩ := (mem_segment h₁).mp hx
    exact ⟨hl,hu.le.trans hR⟩
  exact hψ.interval hq hs hK hd hδ ha hb ht hN
    (fun x hx => divCoeff_le hF hC hA hq (hs x hx).1)
    (cut_expands h₁ A Q R) hh hg hp hm hx


end
end Linnik2.Ribbon

end

/- RibbonSplit -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {B U₀ V₀ : ℝ} {i j : ℤ}
namespace Scale
variable (p : Scale B C Q K L)
include p
theorem twist (hψ : Separates ψ) [Nonempty I] [Nonempty J]
    (hF : F ⊆ Icc 1 L) (hA : ∀ d ∈ F, |A d| ≤ C)
    (hR : R ≤ 2*Q) (hK : cutDiv Q K)
    (hH : At B 625 H) (hn : At B 2500 N)
    (hd : 0 < δ) (hd' : At B (-9999) δ)
    (he : At B (-11000) ((1/(2*P*δ))^r))
    (hf : Drop B a N k) (hg : Drop B b N k)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+k)*D < N) (hN : N ≤ (H^2)^2)
    (hh : inside X h) (hv : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+k)*D + r*P ≤ M) :
    pointSum ((k+k)*D) X (steps a k) (steps b k) (ψ * cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 * B^(-385:ℤ) * M := by
  have hw : 0 ≤ mass X g 4 := sum_nonneg fun _ _ => by positivity
  exact (hψ.band hF p.Csize.1 hA p.qpos hR hK hd (p.small_delta hH hd') ha hb
    ht hN hh hv hp hm hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.drop_price hH hn hd' he hf hg).2 (by positivity))
        (by positivity))

end Scale

lemma Separates.slice (hψ : Separates ψ) (hz : Window z) (hx : z^10000 ≤ X)
    (hF : F ⊆ Icc 1 L) (hL : 0 < L) (hU : L ≤ z^6000) (hA : ∀ d ∈ F, |A d| ≤ z)
    (hl : z^2320 ≤ Q) (hu : Q ≤ z^2567) (ht : R ≤ 2*Q) (hK : cutDiv Q z)
    [Nonempty I] [Nonempty J]
    (hf : Drop z a (z^2500) k) (hg : Drop z b (z^2500) k)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D) (hD : (k+k)*D < z^2500)
    (hh : inside X h) (hv : inside X g) :
    pointSum ((k+k)*D) X (steps a k) (steps b k) (ψ * cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 * (z:ℝ)^(-385:ℤ) * (↑(11002*X:ℕ):ℝ) := by
  have hb₀ : 1 ≤ z := hz.pos
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz.pos
  have hx' : 0 < X := (pow_pos hz.pos 10000).trans_le hx
  have hu' : (k+k)*D < X :=
    hD.trans_le ((pow_le_pow_right₀ hb₀ (by decide : (2500:ℕ) ≤ 10000)).trans hx)
  have hd : At (z:ℝ) (-9999) (((z:ℝ)^9999)⁻¹) :=
    (At.inv_nat (le_refl ((z:ℝ)^9999)) hz').mono (by norm_num) (by exact_mod_cast hb₀)
  exact (hz.scale hl hu hU hL).twist hψ hF hA ht hK (same_base 625 z) (same_base 2500 z)
    (by positivity) hd (base_space hz hx) hf hg ha hb hD
    (by rw [←pow_mul,←pow_mul]) hh hv hx' (by positivity) (by omega)

lemma split_point (ψ : ℤ → ℝ) (a : I → ℕ) (b : J → ℕ)
    (h₀ : Q ≤ H) (h₁ : H ≤ R) :
    pointSum D X a b (ψ * cutPoly F A Q R) h g =
      pointSum D X a b (ψ * cutPoly F A Q H) h g +
      pointSum D X a b (ψ * cutPoly F A H R) h g := by
  simp only [pointSum,Pi.mul_apply,cut_join h₀ h₁,mul_add,add_mul,sum_add_distrib]


end
end Linnik2.Ribbon

end

/- RibbonMute -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}

def Muted (n X : ℕ) (e : ℤ → ℝ) := ∀ {ψ}, Separates ψ → QuietUpper n X (ψ * e)

theorem mute :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, (2^n)^2320 ≤ R → R ≤ (2^n)^2567 →
      ∀ L : ℕ, 0 < L → L ≤ (2^n)^6000 → ∀ {F : Finset ℕ}, F ⊆ Icc 1 L →
        ∀ {A : ℕ → ℝ}, (∀ d ∈ F, |A d| ≤ (2:ℝ)^n) →
        Muted n X (cutPoly F A ((2^n)^2320) R) := by
  filter_upwards [tall,stock,digit_drop,eventually_ge_atTop 256] with n ht hs hd hn
  intro X hx R hr hR L hl hL F hF A hA ψ hψ d q h₁ h₂ h₃ h₄ h g hh hg
  obtain ⟨B,hb,hB⟩ := hs
  have hp : 0 < 2496*n := by omega
  have : Nonempty (Fin (2496*n)) := ⟨⟨0,hp⟩⟩
  have hw : 0 ≤ mass X g 4 := sum_nonneg fun _ _ => by positivity
  have hz : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast;rfl
  rw [←hz] at hB
  simp_rw [←hz] at hA
  unfold savingBound
  refine band_sweep (fun i j => bigSum n d q X (ψ * cutPoly F A i j) h g)
    (fun _ _ _ h₀ h₁ => split_point ψ _ _ h₀ h₁) rfl hn (by positivity)
    (by positivity) (fun i j hi hj hij => ?_) hr hR
  have hu := hj.le.trans hR
  have hd' := hd d ((2^n)^2500) h₁
  have hq' := hd q ((2^n)^2500) h₃
  rw [←hz] at hd' hq'
  exact hψ.slice ht.1 hx hF hl hL hA hi hu hij (cut_stock ht.1 hb hB hu)
    hd' hq' (ramp h₂) (ramp h₄) (ramp_size ht.1 ht.2) hh hg

theorem square_mute :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, 2 ≤ R →
      (2^n)^2320 ≤ R*R+1 → R*R+1 ≤ (2^n)^2567 →
      ∀ Y : ℤ → ℝ, Controlled R Y →
        ∃ A : ℕ → ℝ, (fun t => Y t ^ 2) = divPoly (Icc 1 (R*R)) A ∧
          (∀ d ∈ Icc 1 (R*R), |A d| ≤ (2:ℝ)^n) ∧
          Muted n X (residual Y (Icc 1 (R*R)) A (2^n)) := by
  filter_upwards [mute,tall,stock] with n hu ht hs
  intro X hx R hr hl hR Y hY
  have h₁ : R*R ≤ ((2:ℕ)^n)^6000 := by
    have hu := pow_le_pow_right₀ (show 1 ≤ (2:ℕ)^n from ht.1.pos)
      (by decide : (2567:ℕ) ≤ 6000)
    exact le_trans (le_trans (Nat.le_succ _) hR) hu
  obtain ⟨B,hb,hB⟩ := hs
  obtain ⟨A,hA,hA'⟩ := square_coeff hr h₁ hb hY
  have h : ∀ d ∈ Icc 1 (R*R), |A d| ≤ (2:ℝ)^n := fun _ hd => (hA' _ hd).trans hB
  refine ⟨A,hA,h,?_⟩
  rw [residual_eq (Subset.refl _) hA ht.1.pos hl]
  exact hu X hx _ hl hR _ (by positivity) h₁ (Subset.refl _) h


end
end Linnik2.Ribbon

end

/- HarpMasked -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
theorem masked_bridge :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, 2 ≤ R →
      (2^n)^2320 ≤ R*R+1 → R*R+1 ≤ (2^n)^2567 →
      ∀ {P : Finset ℕ}, Ram.Good P → ∀ {ω}, Short P R ω →
      ∃ β, Low P ((2^n)^2320) (gram P ω ω) β ∧
        Muted n X (remainder P ω β) := by
  filter_upwards [square_mute,tall] with n hs ht
  intro X hx R hr hl hR P hp ω hw
  obtain ⟨γ,hg,h₀,hh⟩ := square hp hw.anti hw.nn
  obtain ⟨A,hA,_,h⟩ := hs X hx R hr hl hR _ (hw.control hp)
  have hq : 1 < ((2:ℕ)^n)^2320 :=
    lt_of_lt_of_le (by decide : 1 < 2) (ht.1.two.trans
      (le_self_pow₀ (show 1 ≤ (2:ℕ)^n from ht.1.pos) (by decide)))
  refine ⟨_,hh.clean_low (gram_nn hp ω) ((2^n)^2320),?_⟩
  have he := cut_eq hp (Subset.refl _) hq.le hl (hA.symm.trans hg.symm)
  have he' : Ribbon.residual (ensemble P ω) (Icc 1 (R*R)) A (2^n) =
      remainder P ω (clean ((2^n)^2320) γ) := by
    funext z
    rw [Ribbon.residual,he,clean_sum hq,h₀,remainder]
  rwa [he'] at h


end
end Linnik2.Harp

end

/- RibbonRandom -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

def signBit (b : Bool) : ℝ := if b then -1 else 1

lemma signBit_abs (b : Bool) : |signBit b| = 1 := by cases b <;> norm_num [signBit]

lemma signBit_negate (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> norm_num [signBit]

lemma signBit_diag [DecidableEq α₀] (i j : α₀) :
    (𝔼 r : α₀ → Bool, signBit (r i) * signBit (r j)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have t (r : α₀ → Bool) : signBit (r i) * signBit (r i) = 1 := by
      cases hi : r i <;> norm_num [signBit]
    simp only [t,expect_const univ_nonempty,↓reduceIte]
  let flip (r : α₀ → Bool) (k : α₀) := if k = i then !(r k) else r k
  have u : Function.Involutive flip := by
    intro r
    funext k
    by_cases e : k = i <;> simp [flip,e]
  let eqv : Equiv (α₀ → Bool) (α₀ → Bool) := ⟨flip,flip,u,u⟩
  let H (r : α₀ → Bool) := signBit (r i) * signBit (r j)
  have e : (𝔼 r, H r) = 𝔼 r, -H r := by
    refine Fintype.expect_equiv eqv _ _ fun r => ?_
    change H r = -H (flip r)
    simp [H,flip,Ne.symm h,signBit_negate]
  rw [expect_neg_distrib] at e
  simp only [h,↓reduceIte]
  change (𝔼 r, H r) = 0
  linarith only [e]


end
end Linnik2.Ribbon

end

/- RibbonCompare -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

def before (u v : ℕ) : ℝ := if u < v then 1 else 0

def firstDiff (u v : ℕ) : ℝ :=
  if u/2 = v/2 ∧ u % 2 = 0 ∧ v % 2 = 1 then 1 else 0

lemma before_step (u v : ℕ) :
    before u v = firstDiff u v + before (u/2) (v/2) := by
  unfold before firstDiff
  split_ifs <;> first | omega | norm_num

lemma before_sum {u v k : ℕ} (hu : u < 2^k) (hv : v < 2^k) :
    before u v = ∑ i : Fin k, firstDiff (u / 2^i.val) (v / 2^i.val) := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero] at hu hv
    have h : ¬u < v := by omega
    rw [Finset.sum_of_isEmpty]
    exact ite_eq_right h
  | succ k ih =>
    rw [Fin.sum_univ_succ,before_step]
    rw [pow_succ] at hu hv
    have eq := ih (u:=u/2) (v:=v/2) (by omega) (by omega)
    rw [eq]
    simp only [Fin.val_zero,pow_zero,Nat.div_one,Fin.val_succ,pow_succ',
      Nat.div_div_eq_div_mul]


end
end Linnik2.Ribbon

end

/- RibbonMark -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

abbrev SignSpace (k : ℕ) := Fin (2^k) → Bool

def rankIndex (k u : ℕ) : Fin (2^k) :=
  ⟨u / 2 % 2^k,Nat.mod_lt _ (by positivity)⟩

def mark (r : SignSpace k) (b u : ℕ) : ℝ :=
  if u % 2 = b then signBit (r (rankIndex k u)) else 0

lemma mark_le (r : SignSpace k) (b u : ℕ) : |mark r b u| ≤ 1 := by
  unfold mark
  split <;> simp [signBit_abs]

lemma mark_correlation {u v : ℕ} (hu : u < 2^k) (hv : v < 2^k) :
    (𝔼 r : SignSpace k, mark r 0 u * mark r 1 v) = firstDiff u v := by
  by_cases h : u % 2 = 0
  · by_cases t : v % 2 = 1
    · have he : rankIndex k u = rankIndex k v ↔ u/2 = v/2 := by
        rw [Fin.ext_iff]
        simp only [rankIndex,Nat.mod_eq_of_lt ((Nat.div_le_self u 2).trans_lt hu),
          Nat.mod_eq_of_lt ((Nat.div_le_self v 2).trans_lt hv)]
      simp only [mark,h,t,↓reduceIte,signBit_diag,he,firstDiff,and_true]
    · simp [mark,t,firstDiff]
  · simp [mark,h,firstDiff]

abbrev Judges (k : ℕ) := Fin k × SignSpace k

def rankMask (i : Judges k) (b u : ℕ) := mark i.2 b (u / 2^i.1.val)

lemma rank_le (i : Judges k) (b u : ℕ) : |rankMask i b u| ≤ 1 := mark_le _ _ _

lemma rank_compare {u v : ℕ} (hu : u < 2^k) (hv : v < 2^k) :
    (𝔼 i : Judges k, rankMask i 0 u * rankMask i 1 v) = before u v / k := by
  rw [←univ_product_univ,expect_product]
  simp only [rankMask,mark_correlation ((Nat.div_le_self u _).trans_lt hu)
    ((Nat.div_le_self v _).trans_lt hv)]
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,before_sum hu hv]


end
end Linnik2.Ribbon

end

/- RibbonHalf -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

def halfMask (X : ℕ) (x : ℤ) := before (x:ZMod (2*X)).val X

lemma half_decomp [NeZero X] (x : ℤ) (b : ℕ) :
    halfMask X (x-b) =
    before (x:ZMod (2*X)).val ((b:ZMod (2*X)).val+X) -
    before (x:ZMod (2*X)).val (b:ZMod (2*X)).val +
    before ((x:ZMod (2*X)).val+2*X) ((b:ZMod (2*X)).val+X) := by
  rw [halfMask, Int.cast_sub, Int.cast_natCast]
  have h := (b:ZMod (2*X)).val_lt
  by_cases e : (x:ZMod (2*X)).val < (b:ZMod (2*X)).val
  · rw [Sieve.wrap_val _ _ e]
    unfold before
    split_ifs <;> first | omega | norm_num
  · rw [ZMod.val_sub (not_lt.mp e)]
    unfold before
    split_ifs <;> first | omega | norm_num

def topMask (X k : ℕ) (i : Fin 3 × Judges k) (x : ℤ) :=
  let u := (x:ZMod (2*X)).val
  rankMask i.2 0 (if i.1.val = 2 then u+2*X else u)

def botMask (X k : ℕ) (i : Fin 3 × Judges k) (b : ℕ) :=
  let v := (b:ZMod (2*X)).val
  if i.1.val = 1 then -rankMask i.2 1 v else rankMask i.2 1 (v+X)

lemma top_le (i : Fin 3 × Judges k) (x : ℤ) : |topMask X k i x| ≤ 1 :=
  rank_le _ _ _

lemma bot_le (i : Fin 3 × Judges k) (b : ℕ) : |botMask X k i b| ≤ 1 := by
  simp only [botMask]
  split
  · rw [abs_neg]; exact rank_le _ _ _
  · exact rank_le _ _ _


end
end Linnik2.Ribbon

end

/- RibbonGate -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

lemma half_expect [NeZero X] (hk : 4*X ≤ 2^k) (x : ℤ) (b : ℕ) :
    (𝔼 i : Fin 3 × Judges k, topMask X k i x * botMask X k i b) =
      halfMask X (x-b)/(3*k) := by
  let u := (x:ZMod (2*X)).val
  let v := (b:ZMod (2*X)).val
  have hu : u < 2*X := ZMod.val_lt _
  have hv : v < 2*X := ZMod.val_lt _
  have hu₀ : u < 2^k := by omega
  have hu₁ : u+2*X < 2^k := by omega
  have hv₀ : v < 2^k := by omega
  have hv₁ : v+X < 2^k := by omega
  rw [←univ_product_univ,expect_product,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,Fin.sum_univ_three,half_decomp]
  have e₁ := rank_compare hu₀ hv₁
  have e₂ := rank_compare hu₀ hv₀
  have e₃ := rank_compare hu₁ hv₁
  norm_num only [topMask,botMask,Fin.val_zero,Fin.val_one,Fin.val_ofNat,↓reduceIte,
    show (2:Fin 3).val = 2 from rfl,Nat.reduceMod,mul_neg,expect_neg_distrib]
  rw [e₁,e₂,e₃]
  dsimp only [u,v]
  ring


end
end Linnik2.Ribbon

end

/- RibbonSepProd -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

theorem Separates.mixture {f : ℤ → ℝ} [Nonempty α₀]
    (v : α₀ → ℤ → ℝ) (w : α₀ → ℕ → ℝ)
    (hv : ∀ i x, |v i x| ≤ 1) (hw : ∀ i b, |w i b| ≤ 1)
    (he : ∀ (x : ℤ) (b : ℕ), f (x-b) = 𝔼 i, v i x * w i b) : Separates f := by
  let ι := Fintype.equivFin α₀
  refine ⟨Fintype.card α₀,Fintype.card_pos,v ∘ ι.symm,w ∘ ι.symm,
    fun _ => hv _,fun _ => hw _,?_⟩
  intro x b
  rw [he]
  exact Fintype.expect_equiv ι _ _ fun i => by simp

lemma pair_le_one {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s*t| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans ht

theorem Separates.mul {f : ℤ → ℝ} (hf : Separates f) (he : Separates ψ) :
    Separates (f*ψ) := by
  obtain ⟨n,hn,v,w,hv,hw,h₁⟩ := hf
  obtain ⟨m,hm,u,a,hu,ha,h₂⟩ := he
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine Separates.mixture (fun i : Fin n × Fin m => v i.1 * u i.2)
    (fun i => w i.1 * a i.2) (fun _ _ => pair_le_one (hv _ _) (hu _ _))
    (fun _ _ => pair_le_one (hw _ _) (ha _ _)) ?_
  intro x b
  rw [Pi.mul_apply,h₁,h₂,←univ_product_univ,expect_product,expect_mul]
  refine expect_congr rfl fun i _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun j _ => by simp only [Pi.mul_apply]; ring


end
end Linnik2.Ribbon

end

/- RibbonPort -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable {α₀ α₁ α₂ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]

def portal (X k : ℕ) (x : ℤ) : ℝ := halfMask X x/(3*k)

variable [NeZero X]

theorem portal_sep (hk : 4*X ≤ 2^k) : Separates (portal X k) := by
  have e : 0 < X := NeZero.pos _
  have hl : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this,pow_zero] at hk
    omega
  have : Nonempty (Fin k) := ⟨⟨0,hl⟩⟩
  exact Separates.mixture (topMask X k) (botMask X k) top_le bot_le
    (fun x b => (half_expect hk x b).symm)

omit [NeZero X] in
lemma half_in (j : ℕ) (hj : j < X) : halfMask X j = 1 := by
  rw [halfMask,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega : j < 2*X),before,
    ite_eq_left hj]

lemma half_out {x : ℤ} (hx : -(X:ℤ) ≤ x) (hl : x < 0) : halfMask X x = 0 := by
  have e : ((x:ZMod (2*X)).val:ℤ) = x + ↑(2*X:ℕ) := by
    rw [ZMod.val_intCast,←Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  exact ite_eq_right (by omega : ¬ (x:ZMod (2*X)).val < X)


end
end Linnik2.Ribbon

end

/- RibbonCopies -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

def copies (p : ZMod X → ℝ) (x : ℤ) : ℝ :=
  if x ∈ Ico (0:ℤ) (↑(2*X:ℕ):ℤ) then p x else 0

omit [NeZero X] in
lemma copies_in (p : ZMod X → ℝ) : inside (2*X) (copies p) := by
  intro i hi
  by_contra h
  exact hi (by rw [copies,ite_eq_right (mt mem_Ico.mp h)])

lemma stretch (p : ℤ → ℝ) (s : ℤ) :
    (∑ y : ZMod X, p (s+y.val)) = ∑ j ∈ Ico s (s+↑X), p j := by
  refine sum_bij (fun y _ => s+y.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    have := ZMod.val_lt y
    rw [mem_Ico]
    omega
  · intro x _ y _ h
    exact ZMod.val_injective X (Int.ofNat_inj.mp (add_left_cancel h))
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  refine ⟨(↑(j-s).toNat : ZMod X),mem_univ _,?_⟩
  rw [ZMod.val_natCast_of_lt (by omega : (j-s).toNat < X)]
  omega

lemma copies_at (p : ZMod X → ℝ) (i : ZMod X) {j : ℕ} (hj : j ≤ X) :
    copies p (↑j + i.val) = p (↑j + i) := by
  have e := i.val_lt
  rw [copies,ite_eq_left (mem_Ico.mpr ⟨by omega,by omega⟩)]
  simp


end
end Linnik2.Ribbon

end

/- RibbonCopyMass -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

lemma copies_mass (p : ZMod X → ℝ) (r : ℕ) :
    mass (2*X) (copies p) r = 2*∑ i, p i ^ r := by
  have ha := stretch (X:=X) (fun j => copies p j^r) 0
  have hb := stretch (X:=X) (fun j => copies p j^r) X
  have e₀ (i : ZMod X) : copies p i.val = p i := by
    simpa using copies_at p i (Nat.zero_le X)
  have e₁ (i : ZMod X) : copies p (↑X+i.val) = p i := by
    simpa only [ZMod.natCast_self,zero_add] using copies_at p i (Nat.le_refl X)
  simp only [e₀,zero_add] at ha
  simp only [e₁] at hb
  rw [mass,show (↑(2*X:ℕ):ℤ) = ↑X+↑X by omega,←Ico_union_Ico_eq_Ico (by omega : (0:ℤ) ≤ X)
    (by omega : (X:ℤ) ≤ ↑X+↑X),sum_union (Ico_disjoint_Ico_consecutive _ _ _),
    ←ha,←hb,two_mul]

def cyclicAvg (a : I → ℕ) (p : ZMod X → ℝ) (x : ZMod X) : ℝ :=
  𝔼 i, p (x+a i)

lemma copies_avg (ha : ∀ i, a i ≤ X) (p : ZMod X → ℝ) (x : ZMod X) :
    (𝔼 i, copies p (↑x.val+a i)) = cyclicAvg a p x := by
  refine expect_congr rfl fun i _ => ?_
  rw [add_comm,copies_at p x (ha i),add_comm]


end
end Linnik2.Ribbon

end

/- RibbonFerry -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

lemma trim_span (hD : D ≤ X) {f : ℤ → ℝ} (hf : ∀ x, halfMask X x = 0 → f x = 0) :
    (∑ x ∈ span D (2*X), f x) = ∑ i : ZMod X, f i.val := by
  have hh := stretch (X:=X) f 0
  simp only [zero_add] at hh
  rw [hh]
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨hu,hv⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  intro x hx hu
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  apply hf
  rw [mem_Ico] at hu
  by_cases e : x < 0
  · exact half_out (by omega) e
  have h : ((x:ZMod (2*X)).val:ℤ) = x := by
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega) hr]
  exact ite_eq_right (by omega : ¬ (x:ZMod (2*X)).val < X)

def dressed (X k W : ℕ) (v : ℕ → ℝ) := portal X k * cloak W v

lemma dressed_at [NeZero W] (v : ℕ → ℝ) (i : ZMod X) :
    dressed X k W v i.val = v (i.val % W) / (3*k*W) := by
  rw [dressed,Pi.mul_apply,portal,half_in _ i.val_lt,cloak,Int.cast_natCast,ZMod.val_natCast]
  ring


end
end Linnik2.Ribbon

end

/- RibbonSpin -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

variable [NeZero W] {u₀ : ℕ → ℝ}

theorem dressed_sep (hk : 4*X ≤ 2^k) (hu : ∀ i < W, |u₀ i| ≤ 1) :
    Separates (dressed X k W u₀) :=
  (portal_sep hk).mul (cloak_sep hu)

theorem point_cyclic (hD : D ≤ X) (ha : ∀ i, a i ≤ X) (hb : ∀ i, b i ≤ X)
    (v : ℕ → ℝ) (p q₀ : ZMod X → ℝ) (e : ℤ → ℝ) :
    pointSum D (2*X) a b (dressed X k W v * e) (copies p) (copies q₀) =
      (∑ i : ZMod X, (v (i.val % W) * e i.val) *
        (cyclicAvg a p i * cyclicAvg b q₀ i)) / (3*k*W) := by
  rw [pointSum,trim_span hD,Finset.sum_div]
  · refine sum_congr rfl fun i _ => ?_
    rw [Pi.mul_apply,dressed_at (k:=k) (W:=W) v i,copies_avg ha,copies_avg hb]
    ring
  intro t h
  simp only [Pi.mul_apply,dressed,portal,h,zero_div,zero_mul]

lemma masses {u₀ : ℝ}
    (h : (∑ i, p i ^ 2) ^ 2 * (∑ i, q₀ i ^ 4) ≤ (X:ℝ)^3*u₀) :
    (2*∑ i, p i ^ 2) ^ 2 * (2*∑ i, q₀ i ^ 4) ≤ (↑(2*X:ℕ):ℝ)^3*u₀ := by
  push_cast
  convert mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8 by norm_num) using 1 <;> ring


end
end Linnik2.Ribbon

end

/- RibbonLoop -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

omit [NeZero X] in
lemma dyad_bound (hl : reach n ≤ X) (hd : d ≤ 2^n) (i : Fin (64*n) → Fin (2496*n)) :
    dyad n d i ≤ X :=
  (stepped (ramp hd)).trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hl)

omit [NeZero X] in
lemma unmask {s : ℝ} (hk : 0 < k) (hw : 0 < W)
    (h : |s / (3*k*W)| ≤ (↑(2*X:ℕ):ℝ)/(2:ℝ)^n) :
    |s/X| ≤ 6*k*W/(2:ℝ)^n := by
  have hp : (0:ℝ) < 3*k*W := by positivity
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [abs_div,Nat.abs_cast]
  by_cases hx : X = 0
  · subst X
    rw [Nat.cast_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < X)]
  exact h.trans_eq (by ring)

theorem Muted.loop [NeZero W] (he : Muted n (2*X) e)
    (hz : 11002 ≤ (2:ℕ)^n) (hl : reach n ≤ X) (hk : 4*X ≤ 2^k) (hk' : 0 < k)
    (hd : 0 < d) (hd' : d ≤ 2^n) (hq : 0 < q) (hq' : q ≤ 2^n)
    {u₀ : ℕ → ℝ} (hu : ∀ i < W, |u₀ i| ≤ 1)
    (hs : (∑ i, p i ^ 2) ^ 2 * (∑ i, q₀ i ^ 4) ≤ (X:ℝ)^3*((2:ℝ)^n)^376) :
    |𝔼 i, (u₀ (i.val % W) * e i.val) *
      (cyclicAvg (dyad n d) p i * cyclicAvg (dyad n q) q₀ i)| ≤ 6*k*W/(2:ℝ)^n := by
  have hM := masses hs
  rw [←copies_mass p,←copies_mass q₀] at hM
  have hp := (he (dressed_sep hk hu)).small hz hd hd' hq hq' (copies_in p) (copies_in q₀) hM
  rw [bigSum,point_cyclic hl (dyad_bound hl hd') (dyad_bound hl hq') _ _ _ _] at hp
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  exact unmask hk' (NeZero.pos _) hp


end
end Linnik2.Ribbon

end

/- RibbonPilot -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {ψ : ℤ → ℝ}

variable [NeZero X] {p q₀ : ZMod X → ℝ}

open Filter Topology

def Looped (n X W : ℕ) [NeZero X] (ε : ℝ) (e : ℤ → ℝ) :=
  ∀ {d q : ℕ}, 0 < d → d ≤ 2^n → 0 < q → q ≤ 2^n →
    ∀ {p g : ZMod X → ℝ} {v : ℕ → ℝ}, (∀ i < W, |v i| ≤ 1) →
      (∑ i, p i ^ 2) ^ 2 * (∑ i, g i ^ 4) ≤ (X:ℝ)^3*((2:ℝ)^n)^376 →
      |𝔼 i, (v (i.val % W) * e i.val) *
        (cyclicAvg (dyad n d) p i * cyclicAvg (dyad n q) g i)| ≤ ε

lemma loop_cost (W : ℕ) :
    Tendsto (fun n : ℕ => 6*↑(12000*n:ℕ)*W/(2:ℝ)^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).const_mul
    (72000*(W:ℝ))
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  push_cast
  ring

omit [NeZero X] in
lemma scale_cut (h : X ≤ (2^n)^11000) (hp : 1 ≤ n) : 4*X ≤ 2^(12000*n) := by
  refine le_trans (Nat.mul_le_mul_left 4 h) ?_
  have e : 4 = (2:ℕ)^2 := by decide
  rw [e,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem loops (W : ℕ) [NeZero W] (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : ℕ) [NeZero X], (2^n)^10000 ≤ X → X ≤ (2^n)^11000 →
      ∀ {e : ℤ → ℝ}, Muted n (2*X) e → Looped n X W ε e := by
  filter_upwards [tall,eventually_ge_atTop 11002,
    (loop_cost W).eventually (gt_mem_nhds he)] with n ht hn hp
  intro X _ hX hX' e hh d q hd hd' hq hq' p g v hv hs
  have hu := pow_le_pow_right₀ (show 1 ≤ (2:ℕ)^n from ht.1.pos)
    (by decide : (2500:ℕ) ≤ 10000)
  have hl : reach n ≤ X := (ramp_size ht.1 ht.2).le.trans (hu.trans hX)
  exact (hh.loop (by omega) hl (scale_cut hX' (by omega)) (by omega) hd hd' hq hq'
    hv hs).trans (le_of_lt hp)


end
end Linnik2.Ribbon

end

/- HarpDuet -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

abbrev sourceBand (n y : ℕ) := (band n.factorial y).support

theorem low_duo (h : Supply Bool n.factorial M m y z σ)
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Reserve Bool n.factorial M m N y z (n*2^n.factorial))
    (hl : Low (sourceBand n y) (z^2320) G β) (ht : 0 ≤ G)
    (s t : Input n N m R) (a b : Dom n N)
    (hv : ∀ i < wheel n.factorial, |v i| ≤ 1) :
    |𝔼 x, (omegaW n.factorial x * ensemble (sourceBand n y) β x.val) *
      (v (x.val % wheel n.factorial) * (s.run M (x+a) * t.run M (x+b)))| ≤ R^2 * (G * σ) := by
  let d := fun i : Bool => if i then t.a else s.a
  let u := fun i : Bool => if i then translate b t.u else translate a s.u
  have p : ∀ i k, 0 < d i k := by intro i k;unfold d;split;exact t.pos k;exact s.pos k
  have c : ∀ i k, d i k ≤ n := by intro i k;unfold d;split;exact t.cap k;exact s.cap k
  have q : ∀ i x, |u i x| ≤ R := by intro i x;unfold u;split;exact t.bnd _;exact s.bnd _
  have l := low_dyads h hs hR g hl ht d p c u q v hv
  simp only [d,u,Fintype.card_bool] at l
  simp only [Input.run,shift_dyads]
  exact (show _ by
    simpa only [Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm] using l)


end
end Linnik2.Cubes.Full

end

/- HarpWide -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

def WidePair (k X : ℕ) [NeZero X] (f : ZMod X → ℝ) :=
  ∃ d q : ℕ, 0 < d ∧ d ≤ 2^k ∧ 0 < q ∧ q ≤ 2^k ∧
    ∃ p g : ZMod X → ℝ, (∑ i, p i ^ 2) ^ 2 * (∑ i, g i ^ 4) ≤ (X:ℝ)^3*((2:ℝ)^k)^376 ∧
      ∀ x, f x = cyclicAvg (dyad k d) p x * cyclicAvg (dyad k q) g x

def wheelFilter (B : ℕ) (v : ℕ → ℝ) (r : ℕ) := if (wheel B).Coprime r then v r else 0

theorem WidePair.reduce (h : WidePair k (wheel n.factorial*N) f)
    {e : ℤ → ℝ} (he : Looped k (wheel n.factorial*N) (wheel n.factorial) ε e)
    (hv : ∀ i < wheel n.factorial, |v i| ≤ 1) :
    |𝔼 x : Dom n N, (omegaW n.factorial x * e x.val) *
      (v (x.val % wheel n.factorial) * f x)| ≤ residueMass n.factorial * ε := by
  obtain ⟨d,q,hd,hD,hq,hQ,p,g,hs,a⟩ := h
  have hu : ∀ i < wheel n.factorial, |wheelFilter n.factorial v i| ≤ 1 := by
    intro i hi
    rw [wheelFilter]
    split
    · exact hv i hi
    · simp
  have hp := zero_le_one.trans (residue_ge n.factorial)
  have b := mul_le_mul_of_nonneg_left (he hd hD hq hQ hu hs) hp
  rw [←abs_of_nonneg hp,←abs_mul,mul_expect,abs_of_nonneg hp] at b
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl ?_))) b
  intro x _
  rw [omegaW,lift,scale,wheelFilter,a]
  split <;> ring


end
end Linnik2.Cubes.Full

end

/- HarpTotal -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

theorem combine_square
    (h : Supply Bool n.factorial M m y (2^k) σ)
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Reserve Bool n.factorial M m N y (2^k) (n*2^n.factorial))
    (hl : Low (sourceBand n y) ((2^k)^2320) (gram (sourceBand n y) ω ω) β)
    (he : Looped k (wheel n.factorial*N) (wheel n.factorial) ε
      (remainder (sourceBand n y) ω β))
    (s t : Input n N m R) (a b : Dom n N)
    (hw : WidePair k (wheel n.factorial*N) (fun x => s.run M (x+a) * t.run M (x+b)))
    (hv : ∀ i < wheel n.factorial, |v i| ≤ 1) :
    |𝔼 x : Dom n N, (omegaW n.factorial x *
      (ensemble (sourceBand n y) ω x.val ^ 2 - gram (sourceBand n y) ω ω)) *
      (v (x.val % wheel n.factorial) * (s.run M (x+a) * t.run M (x+b)))| ≤
      R^2 * (gram (sourceBand n y) ω ω * σ) + residueMass n.factorial * ε := by
  have ht := gram_nn (P:=sourceBand n y) (band n.factorial y).valid ω
  have p := low_duo h hs hR g hl ht s t a b hv
  have q := hw.reduce he hv
  refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans (add_le_add p q))
  rw [←expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  unfold remainder
  ring


end
end Linnik2.Cubes.Full

end

/- HarpReady -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

def Passage (n k y N : ℕ) [NeZero N] [NeZero (wheel n.factorial)] (ε : ℝ) :=
  ∀ Y : ℕ, 2 ≤ Y → (2^k)^2320 ≤ Y*Y+1 → Y*Y+1 ≤ (2^k)^2567 →
    ∀ {ω}, Short (sourceBand n y) Y ω →
      ∃ β, Low (sourceBand n y) ((2^k)^2320) (gram (sourceBand n y) ω ω) β ∧
        Looped k (wheel n.factorial*N) (wheel n.factorial) ε (remainder (sourceBand n y) ω β)

theorem passage (n : ℕ) [NeZero (wheel n.factorial)] (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      (2^k)^10000 ≤ wheel n.factorial*N → wheel n.factorial*N ≤ (2^k)^11000 →
      ∀ y, Passage n k y N ε := by
  filter_upwards [masked_bridge,loops (wheel n.factorial) he] with k f g
  intro N _ hX hX' y Y hY hl hu ω hw
  have hp : Ram.Good (sourceBand n y) := (band n.factorial y).valid
  obtain ⟨β,hb,hh⟩ := f (2*(wheel n.factorial*N))
    (hX.trans (Nat.le_mul_of_pos_left _ (by decide))) Y hY hl hu hp hw
  exact ⟨β,hb,g _ hX hX' hh⟩

theorem low_supply (hm : 2*exponent (Vertex Bool) < m) (he : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∃ M₀ k₀ : ℕ, ∀ M ≥ M₀, ∀ k ≥ k₀, ∀ y,
      Supply Bool n.factorial M m y (2^k) σ := by
  filter_upwards [supply Bool hm he] with n h
  obtain ⟨M₀,z₀,hz⟩ := h
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp (stock.and (eventually_ge_atTop z₀))
  refine ⟨M₀,k₀,?_⟩
  intro M hM k hl
  obtain ⟨⟨b,hb,hB⟩,ht⟩ := hk k hl
  have e : b ≤ (2:ℝ)^k := (le_self_pow₀ hb.one (by decide : 8 ≠ 0)).trans hB
  exact hz M hM (2^k) (ht.trans (Nat.lt_two_pow_self (n:=k)).le) b hb (by push_cast; exact e)


end
end Linnik2.Cubes.Full

end

/- HarpGain -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

lemma gram_one {P : Finset ℕ} (hP : Ram.Good P) (h : ω ∅ = 1) :
    1 ≤ gram P ω ω := by
  induction P using Finset.induction_on with
  | empty => simp [gram,Ram.wt,h]
  | @insert p P hp ih =>
    have hg : Ram.Good P := fun q hq => hP q (mem_insert_of_mem hq)
    rw [split_gram hp]
    exact (ih hg).trans (le_add_of_nonneg_right (mul_nonneg
      (fall_size (hP _ (mem_insert_self _ _))).1 (gram_nn hg _)))

lemma charge_two {D : ℝ} (hG : 1 ≤ G) (hR : 0 < R) (hd : 0 < D) (he : 0 < ε) :
    R^2 * (G * (ε/(2*R^2))) + D * (ε/(2*D)) ≤ G*ε := by
  have h₁ : R^2 * (G * (ε/(2*R^2))) = G * (ε/2) := by field_simp
  have h₂ : D * (ε/(2*D)) = ε/2 := by field_simp
  rw [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_right hG he.le]

lemma cutoff1283 (z : ℕ) (hz : 2 ≤ z) :
    2 ≤ z^1283 ∧ z^2320 ≤ z^1283*z^1283+1 ∧ z^1283*z^1283+1 ≤ z^2567 := by
  have h : 1 ≤ z := by omega
  have e : 0 < z^2566 := pow_pos (by omega) _
  have t : z^1283*z^1283 = z^2566 := by
    rw [←pow_add,show (1283:ℕ)+1283=2566 from rfl]
  rw [t]
  refine ⟨hz.trans (le_self_pow₀ h (by decide)),?_,?_⟩
  · exact (pow_le_pow_right₀ h (by decide : (2320:ℕ) ≤ 2566)).trans (Nat.le_succ _)
  rw [show (2567:ℕ) = 2566+1 from rfl,pow_succ z 2566]
  have move (u : ℕ) (hu : 0 < u) : u+1 ≤ u*z :=
    le_trans (by omega : u+1 ≤ u*2) (Nat.mul_le_mul_left _ hz)
  exact move _ e


end
end Linnik2.Cubes.Full

end

/- HarpGauge -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon
variable [NeZero (wheel n.factorial)]
variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

open Linnik2.Skew.Band.Mean (span_grows)
open Half (fits dilation deep_count)
variable {X : ℕ}

def gauge (X : ℕ) := Nat.log 2 X / 10000

def outer (X : ℕ) := ((2:ℕ)^gauge X)^1283

lemma gauge_grows : Tendsto gauge atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(10000*j))] with X h
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  unfold gauge
  omega

lemma gauge_lower (hx : 0 < X) : ((2:ℕ)^gauge X)^10000 ≤ X := by
  rw [←pow_mul]
  exact (pow_le_pow_right₀ (by decide) (Nat.div_mul_le_self (Nat.log 2 X) 10000)).trans
    (Nat.pow_log_le_self 2 hx.ne')

lemma gauge_upper (hx : 10 ≤ gauge X) : X ≤ ((2:ℕ)^gauge X)^11000 := by
  rw [←pow_mul]
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
  exact pow_le_pow_right₀ (by decide) (by unfold gauge at *; omega)

lemma reserve_depth {W N z : ℕ} (hw : 0 < W) (h : W ≤ z) (ht : z^10000 ≤ W*N) :
    z^1283 ≤ N ∧ z^(2323*Fintype.card (Vertex Bool)+1) ≤ N := by
  have he : 1 ≤ z := hw.trans_le h
  have t : z^9293 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hw
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [←pow_succ']
    exact (pow_le_pow_right₀ he (by decide : (9293:ℕ)+1 ≤ 10000)).trans ht
  rw [vertices,Fintype.card_bool]
  exact ⟨(pow_le_pow_right₀ he (by decide : (1283:ℕ) ≤ 9293)).trans t,
    (pow_le_pow_right₀ he (by decide : (2323:ℕ)*2^2+1 ≤ 9293)).trans t⟩


end
end Linnik2.Cubes.Full

end

/- HarpCross -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon

variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

open Linnik2.Skew.Band.Mean (span_grows)
open Half (fits dilation deep_count)
variable {X : ℕ}

def Crosses (n N M m k y : ℕ) [NeZero N] (R ε : ℝ) :=
  ∀ {ω}, Short (sourceBand n y) y ω → ω ∅ = 1 →
  ∀ (s t : Input n N m R) (a b : Dom n N),
    WidePair k (wheel n.factorial*N) (fun x => s.run M (x+a) * t.run M (x+b)) →
  ∀ {v : ℕ → ℝ}, (∀ i < wheel n.factorial, |v i| ≤ 1) →
    |𝔼 x : Dom n N, (omegaW n.factorial x *
      (ensemble (sourceBand n y) ω x.val ^ 2 - gram (sourceBand n y) ω ω)) *
      (v (x.val % wheel n.factorial) * (s.run M (x+a) * t.run M (x+b)))| ≤
      gram (sourceBand n y) ω ω * ε

theorem crossed (hR : 0 < R) (he : 0 < ε)
    (hk : 0 < k) (hy : y = (2^k)^1283)
    (h : Supply Bool n.factorial M m y (2^k) (ε/(2*R^2)))
    (g : Reserve Bool n.factorial M m N y (2^k) (n*2^n.factorial))
    (hp : Passage n k y N (ε/(2*residueMass n.factorial))) :
    Crosses n N M m k y R ε := by
  intro ω hw hw₀ s t a b hu v hv
  have hz : 2 ≤ (2:ℕ)^k := le_self_pow₀ (by decide) hk.ne'
  obtain ⟨h₀,h₁,h₂⟩ := cutoff1283 _ hz
  rw [←hy] at h₀ h₁ h₂
  obtain ⟨β,hl,hd⟩ := hp y h₀ h₁ h₂ hw
  have hg := gram_one (P:=sourceBand n y) (band n.factorial y).valid hw₀
  exact (combine_square h (by positivity) hR g hl hd s t a b hu hv).trans
    (charge_two hg hR (zero_lt_one.trans_le (residue_ge _)) he)


end
end Linnik2.Cubes.Full

end

/- HarpAsymptotic -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon

variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

open Linnik2.Skew.Band.Mean (span_grows)
open Half (fits dilation deep_count)
variable {X : ℕ}

def innerSpan (n N : ℕ) := Skew.Band.Mean.span n.factorial (wheel n.factorial*N)
def totalX (n N : ℕ) := wheel n.factorial*N

/-- Square transfer at exponent 1283/10000, for products in the specified
two families. The length parameter for the sieve is rounded down using
the dyadic base defined by gauge. -/
theorem transfer1283 (hm : 16384 < m) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Crosses n N (innerSpan n N) m (gauge (totalX n N)) (outer (totalX n N)) R ε := by
  have e : 2*exponent (Vertex Bool) < m := deep_count.trans_lt hm
  filter_upwards [low_supply e (by positivity : 0 < ε/(2*R^2))] with n h
  obtain ⟨M₀,k₀,h⟩ := h
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := dilation hw
  have lim := gauge_grows.comp ht
  have hD : 0 < residueMass n.factorial := zero_lt_one.trans_le (residue_ge _)
  obtain ⟨k₁,hp⟩ := eventually_atTop.mp
    (passage n (by positivity : 0 < ε/(2*residueMass n.factorial)))
  filter_upwards [fits hw hb (n*2^n.factorial) m,
    ht.eventually ((span_grows hb).eventually_ge_atTop M₀),
    lim.eventually_ge_atTop k₀,lim.eventually_ge_atTop 10,
    lim.eventually_ge_atTop (wheel n.factorial),
    lim.eventually_ge_atTop k₁]
    with N hN h₁ h₂ h₃ h₄ h₅
  intro _
  have g : 10 ≤ gauge (wheel n.factorial*N) := h₃
  have hX := gauge_lower (Nat.mul_pos hw (NeZero.pos N))
  have hh := reserve_depth (N:=N) (z:=2^gauge (wheel n.factorial*N)) hw (le_trans (show wheel n.factorial ≤ gauge (wheel n.factorial*N) from h₄)
    (gauge (wheel n.factorial*N)).lt_two_pow_self.le) hX
  unfold outer totalX innerSpan
  intro ω hw'
  exact crossed hR he (show 0 < gauge (wheel n.factorial*N) by omega) rfl
    (h _ h₁ (gauge (wheel n.factorial*N)) h₂ _)
    ⟨hN.capacity,hN.short,hh.1,hh.2⟩ (hp (gauge (wheel n.factorial*N)) h₅ N hX (gauge_upper g) _) hw'


end
end Linnik2.Cubes.Full

end

/- HarpHard -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter

def hard (P : Finset ℕ) (y : ℕ) (A : Finset ℕ) : ℝ :=
  if A ⊆ P ∧ Ram.mass A ≤ y then 1 else 0

lemma hard_short (hp : Ram.Good P) {y : ℕ} (hy : y < R) :
    Short P R (hard P y) := by
  constructor
  · intro A B h
    unfold hard
    split
    next e =>
      have hl : Ram.mass A ≤ Ram.mass B :=
        Nat.le_of_dvd (hp.sub e.1).pos (Ram.mass_dvd h)
      rw [ite_eq_left (And.intro (h.trans e.1) (hl.trans e.2))]
    split <;> norm_num
  · intro A; unfold hard; split <;> norm_num
  · intro A; unfold hard; split <;> norm_num
  intro A _ h
  by_contra! e
  exact h (ite_eq_right (fun a => (hy.trans_le e).not_ge a.2))

lemma hard_zero {y : ℕ} (hy : 0 < y) : hard P y ∅ = 1 :=
  ite_eq_left ⟨empty_subset _,by simpa [Ram.mass] using (show 1 ≤ y from hy)⟩

lemma hard_gram (hp : Ram.Good P) (y : ℕ) :
    gram P (hard P y) (hard P y) = ensemble P (hard P y) 1 := by
  refine sum_congr rfl fun A hA => ?_
  have he : Ram.wt 0 A = Ram.chi A 1 := by
    refine prod_congr rfl fun p h => ?_
    have h₁ := hp _ (mem_powerset.mp hA h)
    have h₂ : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast h₁.not_dvd_one
    rw [prime_cut h₁,ite_eq_right h₂,Ram.factor,ite_eq_left (dvd_zero _)]
  rw [he]
  unfold hard
  split <;> simp


end
end Linnik2.Harp

end

/- HarpClean -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Cubes Cubes.AP Cubes.Full Sieve Sieve.Shell
variable {u₀ y₀ B₀ : ℕ}

lemma moduli {P : Finset ℕ} (hP : P = (band B₀ u₀).support) (hy : y₀ ≤ u₀) :
    (P.powerset.filter fun A => Ram.mass A ≤ y₀).image Ram.mass = cleanSet B₀ y₀ := by
  subst P
  have hp : Ram.Good (band B₀ u₀).support := (band B₀ u₀).valid
  ext d
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hb⟩ := mem_filter.mp ha
    have hl := mem_powerset.mp hs
    have hg := hp.sub hl
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg.pos,hb⟩,?_,?_⟩
    · have he : (Ram.mass A).primeFactors = A := Nat.primeFactors_prod hg
      have ht := Nat.squarefree_prod_primeFactors (Ram.mass A)
      rwa [he] at ht
    exact Nat.coprime_prod_left_iff.mpr fun p h => (hg p h).coprime_iff_not_dvd.mpr
      (mem_filter.mp (hl h)).2
  intro h
  obtain ⟨ha,hq,hc⟩ := mem_filter.mp h
  obtain ⟨hd,hu⟩ := mem_Icc.mp ha
  have he : Ram.mass d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hq
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr ?_,he.le.trans hu⟩,he⟩
  intro p h
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp h
  exact mem_filter.mpr ⟨in_primes.mpr
    ⟨hpr,Nat.cast_le.mpr (((Nat.le_of_dvd hd hpd).trans hu).trans hy)⟩,
      hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpd hc)⟩

lemma clear_eq (B₀ : ℕ) (hy : y₀ ≤ u₀) (z : ℤ) :
    clear B₀ y₀ z =
      ensemble (band B₀ u₀).support (hard (band B₀ u₀).support y₀) z := by
  have hp : Ram.Good (band B₀ u₀).support := (band B₀ u₀).valid
  let P := (band B₀ u₀).support
  let D := P.powerset.filter fun A => Ram.mass A ≤ y₀
  have hv : ∀ A ∈ D, Ram.Good A := fun _ hA =>
    hp.sub (mem_powerset.mp (mem_filter.mp hA).1)
  have hi : Set.InjOn Ram.mass ↑D := fun _ hx _ hy => Ram.good_inj (hv _ hx) (hv _ hy)
  rw [clear,pulse,←moduli rfl hy,sum_image hi,ensemble]
  refine (sum_congr rfl ?_).trans (sum_subset (filter_subset _ _) ?_)
  · intro A hA
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
    rw [wave_mass (hv A hA),hard,ite_eq_left ⟨mem_powerset.mp h₁,h₂⟩]
  intro A hA hn
  have h : ¬ (A ⊆ P ∧ Ram.mass A ≤ y₀) := fun e => hn (mem_filter.mpr ⟨hA,e.2⟩)
  rw [hard,ite_eq_right h,zero_mul]


end
end Linnik2.Harp

end

/- HarpRestore -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon

variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

open Linnik2.Skew.Band.Mean (span_grows)
open Half (fits dilation deep_count)
variable {X : ℕ}

open Half (sharp normalized box den clean_one)
variable {l : ℕ}

def coeffs (n y l : ℕ) := hard (sourceBand n y) l
def norm (n y l : ℕ) := gram (sourceBand n y) (coeffs n y l) (coeffs n y l)

lemma norm_harmonic (n : ℕ) (h : l ≤ y) :
    norm n y l = TZPS.sqfHarmonic (wheel n.factorial) l := by
  rw [norm,coeffs,hard_gram (P:=sourceBand n y) (band n.factorial y).valid,
    sourceBand,←clear_eq _ h,clean_one]

lemma norm_pos (n y : ℕ) (hl : 0 < l) : 0 < norm n y l :=
  zero_lt_one.trans_le (gram_one (P:=sourceBand n y) (band n.factorial y).valid
    (hard_zero hl))

lemma restored (h : l ≤ y) (hl : 0 < l) (x : Dom n N) :
    norm n y l * (sharp n.factorial l x - omegaW n.factorial x) =
      omegaW n.factorial x * (ensemble (sourceBand n y) (coeffs n y l) x.val ^ 2 -
        norm n y l) := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (classes (wheel n.factorial) N).surjective x
  have hp := norm_pos n y hl
  rw [show (classes (wheel n.factorial) N) (i,t) = embed (wheel n.factorial) i.val t from rfl]
  rw [sharp,omegaW,lift_embed _ i.isLt,lift_embed _ i.isLt,embed_id i.isLt,
    steep_eq,←norm_harmonic n h,clear_eq _ h]
  unfold coeffs sourceBand
  field_simp


end
end Linnik2.Cubes.Full

end

/- HarpSharp -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Harp
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R t : ℝ} {β : Finset ℕ → ℝ}

open Coupling Ribbon

variable {k d q L Y : ℕ} {ε G : ℝ} {ω : Finset ℕ → ℝ} {v : ℕ → ℝ}
variable {s₀ t₀ : Input n N m R} {f : Dom n N → ℝ}

open Linnik2.Skew.Band.Mean (span_grows)
open Half (fits dilation deep_count)
variable {X : ℕ}

open Half (sharp normalized box den clean_one)
variable {l : ℕ}

theorem Crosses.testSharp (hc : Crosses n N M m k y R ε) (hl : 0 < l) (h : l < y)
    (s t : Input n N m R) (a b : Dom n N)
    (hw : WidePair k (wheel n.factorial*N) (fun x => s.run M (x+a) * t.run M (x+b)))
    (hv : ∀ i < wheel n.factorial, |v i| ≤ 1) :
    |𝔼 x : Dom n N, (sharp n.factorial l x - omegaW n.factorial x) *
      (v (x.val % wheel n.factorial) * (s.run M (x+a) * t.run M (x+b)))| ≤ ε := by
  have hp := norm_pos n y hl
  apply (mul_le_mul_iff_right₀ hp).mp
  conv_lhs => rw [←abs_of_pos hp,←abs_mul,mul_expect]
  have hlm : Short (sourceBand n y) y (coeffs n y l) := hard_short (band n.factorial y).valid h
  have he : coeffs n y l ∅ = 1 := hard_zero hl
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl ?_))) (hc hlm he s t a b hw hv)
  intro x _
  rw [←mul_assoc,restored h.le hl]
  rfl


end
end Linnik2.Cubes.Full

end

/- PlaidLayer -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G] [Fintype G]

variable {f g h w : G → ℝ} {a : I → J → G} {b c : J → G} {σ ε : ℝ}

def mingle (f g : G → ℝ) (t x : G) : ℝ := f x * g (x+t)

omit [Fintype G] in
lemma mingle_self (f : G → ℝ) (t : G) : mingle f f t = germ f t := rfl

def plate (a : I → J → G) (z v : I → J) (f : G → ℝ) (x : G) :=
  corners univ (fun t => f (x-offset a t)) z v

omit [Fintype J] [Fintype G] in
lemma plate_mingle (a : I → J → G) (z v : I → J) (f g : G → ℝ) (d x : G) :
    plate a z v (mingle f g d) x = plate a z v f x * plate a z v g (x+d) := by
  simp only [plate,corners,mingle,prod_mul_distrib,sub_add_eq_add_sub]

def streak (a : I → J → G) (b : J → G) (f : G → ℝ) (s : G × (I → J) × (I → J)) :=
  𝔼 j, plate a s.2.1 s.2.2 f (s.1-b j)

lemma expand_mixed (a : I → J → G) (b : J → G) (f g : G → ℝ) :
    (𝔼 u, 𝔼 t, volume a (mingle f g (b t-b u))) =
    𝔼 s, streak a b f s * streak a b g s := by
  have he (u t : J) :
      volume a (mingle f g (b t-b u)) =
      𝔼 s : G × (I → J) × (I → J), plate a s.2.1 s.2.2 f (s.1-b t) *
        plate a s.2.1 s.2.2 g (s.1-b u) := by
    change (𝔼 x, 𝔼 v, 𝔼 z, plate a z v (mingle f g (b t-b u)) x) = _
    rw [←univ_product_univ,expect_product]
    refine Fintype.expect_equiv (Equiv.addRight (b t)) _ _ fun x => ?_
    rw [←univ_product_univ,expect_product,expect_comm]
    simp only [Equiv.coe_addRight,add_sub_cancel_right,plate_mingle,←add_sub_assoc]
  simp only [he]
  rw [expect_comm]
  conv_lhs =>
    arg 2
    ext t
    rw [expect_comm]
  rw [expect_comm]
  simp only [streak,←mul_expect,←expect_mul]


end
end Linnik2.GridCS

end

/- PlaidColumns -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G] [Fintype G]

variable {f g h w : G → ℝ} {a : I → J → G} {b c : J → G} {σ ε : ℝ}

lemma mean_streak (a : I → J → G) (b : J → G) (f : G → ℝ) :
    (𝔼 s, streak a b f s ^ 2) = volume (extend b a) f := by
  simp only [sq,←expand_mixed,mingle_self,joined_volume]

lemma mix_le (a : I → J → G) (b : J → G) (f g : G → ℝ) :
    (𝔼 u, 𝔼 t, volume a (mingle f g (b t-b u)))^2 ≤
      volume (extend b a) f * volume (extend b a) g := by
  rw [expand_mixed,←mean_streak,←mean_streak a b g]
  exact expect_mul_sq_le_sq_mul_sq ..

def squareWeight (f g h w : G → ℝ) (d e : G) :=
  mingle (mingle f g d) (mingle h w d) e

def spreadCost (a : I → J → G) (b c : J → G) (f g h w : G → ℝ) :=
  𝔼 u, 𝔼 t, 𝔼 i, 𝔼 j, volume a (squareWeight f g h w (b t-b u) (c j-c i))

def fringe (a : I → J → G) (b c : J → G) (f g : G → ℝ)
    (v : J × J × G × (I → J) × (I → J)) :=
  streak a c (mingle f g (b v.2.1-b v.1)) v.2.2

lemma spread_le (a : I → J → G) (b c : J → G) (f g h w : G → ℝ) :
    spreadCost a b c f g h w ^ 2 ≤
    (𝔼 u, 𝔼 t, volume (extend c a) (mingle f g (b t-b u))) *
    (𝔼 u, 𝔼 t, volume (extend c a) (mingle h w (b t-b u))) := by
  have hb := expect_mul_sq_le_sq_mul_sq univ (fringe a b c f g) (fringe a b c h w)
  simp only [←univ_product_univ (α:=J),expect_product,fringe,mean_streak] at hb
  simpa only [spreadCost,squareWeight,expand_mixed] using hb


end
end Linnik2.GridCS

end

/- PlaidFourth -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G] [Fintype G]

variable {f g h w : G → ℝ} {a : I → J → G} {b c : J → G} {σ ε : ℝ}

variable [Nonempty J] [Nonempty I]

lemma square_prices (a : I → J → G) (b c : J → G) (f g h w : G → ℝ) :
    spreadCost a b c f g h w ^ 4 ≤
    let A := extend b (extend c a)
    (volume A f * volume A g) * (volume A h * volume A w) := by
  let A := extend c a
  rw [show 4=2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (spread_le a b c f g h w) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul (mix_le A b f g) (mix_le A b h w) (sq_nonneg _) (mul_nonneg
    (vol_nn ..) (vol_nn ..))

lemma mean_price_four (hs : 0 < σ) (a : I → J → G) (b c : J → G) (f g h w : G → ℝ)
    (hc : let A := extend b (extend c a)
          (volume A f * volume A g) * (volume A h * volume A w) ≤ (σ^(2^Fintype.card I))^4) :
    (𝔼 u, 𝔼 t, 𝔼 i, 𝔼 j, priceAt a σ
      (squareWeight f g h w (b t-b u) (c j-c i))) ≤ 2*σ := by
  have hv : spreadCost a b c f g h w ≤ σ^(2^Fintype.card I) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    exact (square_prices a b c f g h w).trans hc
  unfold spreadCost at hv
  simp only [priceAt,splitCredit,expect_add_distrib,expect_const univ_nonempty,div_eq_mul_inv,
    ←expect_mul]
  rw [two_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_)
  have he : 0 < 2^Fintype.card I := by positivity
  rw [←div_eq_mul_inv,div_eq_iff (by positivity),←pow_succ',Nat.sub_add_cancel he]


end
end Linnik2.GridCS

end

/- PlaidSites -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G] [Fintype G]

variable {f g h w : G → ℝ} {a : I → J → G} {b c : J → G} {σ ε : ℝ}

abbrev Site := Bool × Bool
abbrev Motif := {S : Finset Site // S.Nonempty}

lemma sites_count : Fintype.card Site = 4 := by decide

instance : Nonempty Motif := ⟨⟨univ,univ_nonempty⟩⟩

def post (d e : G) (i : Site) : G :=
  (if i.1 then 0 else e) + (if i.2 then 0 else d)

def stamp (v : Site → G → ℝ) (d e x : G) := ∏ i, v i (x+post d e i)

def layer (S : Finset Site) (f : G → ℝ) (i : Site) : G → ℝ :=
  if i ∈ S then f else 1

omit [Fintype G] in
lemma stamped (v : Site → G → ℝ) (d e : G) :
    stamp v d e = squareWeight (v (true,true)) (v (true,false))
      (v (false,true)) (v (false,false)) d e := by
  ext x
  simp [stamp,Fintype.prod_prod_type,post,squareWeight,mingle,add_assoc]

omit [Fintype G] in
lemma layer_stamp (S : Finset Site) (f : G → ℝ) (d e x : G) :
    stamp (layer S f) d e x = ∏ i ∈ S, f (x+post d e i) := by
  unfold stamp
  rw [←prod_subset (subset_univ S) (fun i _ hi => by simp [layer,hi])]
  exact prod_congr rfl fun _ hi => by simp [layer,hi]

variable [Nonempty J]

lemma volume_one (a : I → J → G) : volume a 1 = 1 := by
  simp only [volume,corners,Pi.one_apply,prod_const_one,expect_const univ_nonempty]

variable [Nonempty I]

lemma layer_volume (a : I → J → G) (f : G → ℝ) (S : Motif) (hf : volume a f ≤ 1) :
    (volume a (layer S.val f (true,true)) * volume a (layer S.val f (true,false))) *
    (volume a (layer S.val f (false,true)) * volume a (layer S.val f (false,false))) ≤
    volume a f := by
  have h : (∏ i, volume a (layer S.val f i)) = (volume a f)^S.val.card := by
    rw [←prod_subset (subset_univ S.val) (fun i _ hi => by simp [layer,hi,volume_one]),
      ←prod_const]
    exact prod_congr rfl fun _ hi => by simp [layer,hi]
  rw [Fintype.prod_prod_type,Fintype.prod_bool,Fintype.prod_bool,Fintype.prod_bool] at h
  rw [h]
  exact pow_le_of_le_one (vol_nn ..) hf (card_pos.mpr S.property).ne'


end
end Linnik2.GridCS

end

/- PlaidMean -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G] [Fintype G]

variable {f g h w : G → ℝ} {a : I → J → G} {b c : J → G} {σ ε : ℝ}

variable [Nonempty J] [Nonempty I]

lemma stamp_price (hs : 0 < σ) (hu : σ ≤ 1) (a : I → J → G) (b c : J → G)
    (f : G → ℝ) (S : Motif)
    (hc : volume (extend b (extend c a)) f ≤ σ^(2^Fintype.card I*4)) :
    (𝔼 u, 𝔼 t, 𝔼 i, 𝔼 j, priceAt a σ (stamp (layer S.val f) (b t-b u) (c j-c i))) ≤
      2*σ := by
  simp only [stamped]
  apply mean_price_four hs
  have h := hc.trans (pow_le_one₀ hs.le hu)
  rw [pow_mul] at hc
  exact (layer_volume _ _ S h).trans hc

omit [Fintype G] in
lemma stamp_expand (V : G → ℝ) (d e x : G) :
    (∏ i, (V (x+post d e i)+1)) = ∑ S ∈ (univ : Finset Site).powerset,
      (2:ℝ)^(4-S.card)*stamp (layer S (V-1)) d e x := by
  have h (i : Site) : V (x+post d e i)+1 = (V-1) (x+post d e i)+2 := by
    rw [Pi.sub_apply,Pi.one_apply];ring
  simp only [h,prod_add]
  apply sum_congr rfl
  intro S hs
  rw [prod_const,card_sdiff_of_subset (mem_powerset.mp hs),card_univ,sites_count,
    layer_stamp,mul_comm]


end
end Linnik2.GridCS

end

/- QuiltCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

variable (S : Motif)

variable {V : ℕ → ZMod N → ℝ} {b : Fin m → ℕ}
variable {d : I → J → Fin m → ℕ}

def sheet (B : ℕ) (V : ℕ → ZMod N → ℝ) (δ η : ZMod N) :=
  rebase B (fun r => stamp (layer S.val (V r-1)) δ η)

def quiltCost (M B : ℕ) (d : I → J → Fin m → ℕ) (V : ℕ → ZMod N → ℝ)
    (σ : ℝ) (δ η : ZMod N) :=
  𝔼 r : Fin (wheel B), scale B r.val * 𝔼 z : I → J, priceAt
    (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
    (stamp (layer S.val (V r.val-1)) δ η)

variable [NeZero M] [Nonempty I]

lemma quiltCost_nn (hs : 0 < σ) (δ η : ZMod N) :
    0 ≤ quiltCost S M B d V σ δ η :=
  expect_nonneg fun _ _ => mul_nonneg (scale_nn ..) (expect_nonneg fun _ _ =>
    (price_neutral hs _ _).1)

theorem quilt_many (hs : 0 < σ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1) (r : ℕ) (δ η : ZMod N) :
    |𝔼 x : ZMod N, stamp (layer S.val (V r-1)) δ η x *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
    𝔼 z : I → J, priceAt (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
      (stamp (layer S.val (V r-1)) δ η) := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le_expect fun z _ => ?_)
  exact (price_neutral hs _ _).2 (fun i => pull r (d i (z i)) (u i)) (fun i _ => hu i _)

variable [NeZero (wheel B)]

theorem quilt_trial (hs : 0 < σ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) (δ η : ZMod N) :
    |𝔼 x, sheet S B V δ η x * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ quiltCost S M B d V σ δ η := by
  rw [classes_avg]
  refine (abs_expect_le ..).trans (expect_le_expect fun r _ => ?_)
  simp only [sheet,rebase,lift_embed _ r.isLt,embed_id r.isLt,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt r.isLt,mul_assoc,mul_left_comm _ (v _),←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  rw [mul_left_comm |v r.val|]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
      (quilt_many S (M:=M) (V:=V) hs hd u hu r.val δ η)) (scale_nn ..)


end
end Linnik2.Cubes.Full.Half

end

/- QuiltMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

variable {V : ℕ → ZMod N → ℝ} {b c : Fin m → ℕ}
variable {d : I → J → Fin m → ℕ}
variable [NeZero M] [Nonempty J] [Nonempty I]

abbrev Mat (M k : ℕ) := Twins M k × Twins M k


theorem quilt_mean (S : Motif) (hu : σ ≤ 1) (hb : 0 < B) (hs : 0 < σ)
    (hc : Covers (Option (Option I)) B M m N V (σ ^ (2^Fintype.card I*4)))
    (hg : Fintype.card (Option (Option I))*((m+1)*(C*2^(B*M))) < N)
    (hd : ∀ z : I → J, Forms B C (GridCS.extend b (GridCS.extend c fun i => d i (z i)))) :
    (𝔼 v : Mat M m, quiltCost S M B d V σ (spacing B b v.1) (spacing B c v.2)) ≤ 2*σ := by
  have h (r : ℕ) (z : I → J) :
      (𝔼 v : Mat M m, priceAt
        (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
        (stamp (layer S.val (V r-1)) (spacing B b v.1) (spacing B c v.2))) ≤ 2*σ := by
    rw [←univ_product_univ,expect_product,←univ_product_univ,expect_product]
    simp only [expect_product,spacing]
    apply stamp_price hs hu
    rw [leaps_more,leaps_more]
    exact hc.2 C _ (hd z) hg r
  unfold quiltCost
  rw [expect_comm]
  have he : (𝔼 r : Fin (wheel B), scale B r.val * (2*σ)) = 2*σ := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine (expect_le_expect ?_).trans_eq he
  intro i _
  rw [←mul_expect,expect_comm]
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun z _ => h i.val z) (scale_nn ..)



end
end Linnik2.Cubes.Full.Half

end

/- QuiltCloth -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

def cloth (B : ℕ) (Z : ZMod (wheel B*N) → ℝ) (t u : ZMod N) (S : Finset GridCS.Site)
    (x : ZMod (wheel B*N)) :=
  omegaW B x * ∏ i ∈ S, (Z (x+up (wheel B) (post t u i)) / residueMass B - 1)

lemma cloth_eq [NeZero (wheel B)] (V : ℕ → ZMod N → ℝ) (t u : ZMod N) (S : Motif) :
    cloth B (rebase B V) t u S.val = sheet S B V t u := by
  funext z
  obtain ⟨⟨r,x⟩,rfl⟩ := (classes (wheel B) N).surjective z
  change cloth B _ _ _ _ (embed _ r.val x) = sheet _ _ _ _ _ (embed _ r.val x)
  have hp : 0 < residueMass B := zero_lt_one.trans_le (residue_ge _)
  simp only [cloth,up_add,sheet,rebase,omegaW,lift_embed _ r.isLt,
    layer_stamp,Pi.sub_apply,Pi.one_apply]
  unfold scale
  split
  · apply congrArg (_ * ·)
    refine prod_congr rfl fun i _ => ?_
    rw [mul_div_cancel_left₀ _ hp.ne']
  simp only [zero_mul]

abbrev MatSlot (n N k : ℕ) := Mat (seats n N) k

def clothAt (n N : ℕ) (ℓ ℓ' : Fin k → ℕ) (Z : Dom n N → ℝ)
    (z : MatSlot n N k) (S : Finset GridCS.Site) : Dom n N → ℝ :=
  cloth n.factorial Z (moving n ℓ z.1) (moving n ℓ' z.2) S

def allSites : Motif := ⟨univ,univ_nonempty⟩


end
end Linnik2.Cubes.Full.Half

end

/- QuiltLabels -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

def Priced {A : Type*} [Fintype A] (ε : ℝ) (P : A → ℝ) :=
  (∀ i, 0 ≤ P i) ∧ (𝔼 i, P i) ≤ ε

theorem Serves.quilts (S : Motif) (he' : ε ≤ 1) [Nonempty I] (hY : Serves (Option (Option I)) Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Option (Option I))) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ ℓ' : Fin k → ℕ, Side n ℓ → Side n ℓ' →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Priced ε ρ ∧ ∀ z : MatSlot n N k,
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, clothAt n N ℓ ℓ' (Y n N) z S.val x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ρ z := by
  have hs := half_pos he
  filter_upwards [hY.volume k hk _ (pow_pos hs (2^Fintype.card I*4))] with n hn
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit (Option (Option I)) hw hb (n*2^n.factorial) k, hn] with N hN hvol
  intro _ ℓ ℓ' hℓ hℓ' a ha hc
  obtain ⟨V,eq,hh⟩ := hvol
  let : NeZero (seats n N) := ⟨(show 0 < seats n N from hh.1).ne'⟩
  let D := fun i => multiLabels (b:=b) (m:=k) d (a i)
  have hD := valid_multi hd h a ha hc
  refine ⟨fun z => quiltCost S (seats n N) n.factorial D V (ε/2) (moving n ℓ z.1) (moving n ℓ' z.2),⟨?_,?_⟩,?_⟩
  · exact fun z => quiltCost_nn S hs _ _
  · exact (quilt_mean (d:=D) (b:=ℓ) (c:=ℓ') S (by linarith) hb hs hh hN.2 (fun z => side_join hℓ (side_join hℓ' (hD z)))).trans_eq
      (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  intro z u hu v hv hv'
  have hf := quilt_trial S (V:=V) (M:=seats n N) hs hD u hu
    (fun j => v ↑j) (fun j _ => cube.mp hv _) (moving n ℓ z.1) (moving n ℓ' z.2)
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
  simp only [clothAt,eq,cloth_eq,strideDepth,split_multi,h,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltFamily -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}

def Pinned (n N b d : ℕ) [NeZero N] (ℓ ℓ' : Fin k → ℕ)
    (Z : Dom n N → ℝ) (a : I → Fin k → ℕ) (ρ : MatSlot n N k → ℝ) :=
  ∀ z, ∀ S : Motif, ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, clothAt n N ℓ ℓ' Z z S.val x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ρ z

theorem Serves.pin [Nonempty I] (hY : Serves (Option (Option I)) Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Option (Option I))) < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ ℓ' : Fin k → ℕ, Side n ℓ → Side n ℓ' →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Priced ε ρ ∧ Pinned n N b d ℓ ℓ' (Y n N) a ρ := by
  let δ := ε / (Fintype.card Motif:ℝ)
  have hp : 0 < δ := by unfold δ; positivity
  have h₁ : 1 ≤ (Fintype.card Motif:ℝ) := by exact_mod_cast Fintype.card_pos
  have h₂ : δ ≤ 1 := (div_le_self he.le h₁).trans he'
  filter_upwards [eventually_all.mpr (fun S => hY.quilts S h₂ hd hk hp)] with n hn
  intro b hb
  filter_upwards [eventually_all.mpr (fun S => hn S b hb)] with N hN
  intro _ ℓ ℓ' hℓ hℓ' a ha hc
  choose ρ hρ H using fun S => hN S ℓ ℓ' hℓ hℓ' a ha hc
  refine ⟨fun z => ∑ S, ρ S z, ⟨fun z => sum_nonneg (fun S _ => (hρ S).1 z),?_⟩,?_⟩
  · rw [expect_sum_comm]
    refine (sum_le_sum (fun S _ => (hρ S).2)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  · intro z S u hu v hv hv'
    exact (H S z u hu v hv hv').trans (single_le_sum (f:=fun T => ρ T z)
      (fun T _ => (hρ T).1 z) (mem_univ S))


end
end Linnik2.Cubes.Full.Half

end

/- QuiltCover -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}

def quiltRow (n N : ℕ) (ℓ ℓ' : Fin k → ℕ) (Z : Dom n N → ℝ)
    (z : MatSlot n N k) (x : Dom n N) (i : GridCS.Site) :=
  Z (x+up (wheel n.factorial)
    (post (moving n ℓ z.1) (moving n ℓ' z.2) i)) / residueMass n.factorial

def screen (n N : ℕ) (ℓ ℓ' : Fin k → ℕ) (Z : Dom n N → ℝ)
    (z : MatSlot n N k) (x : Dom n N) :=
  omegaW n.factorial x * ∏ i, (quiltRow n N ℓ ℓ' Z z x i + 1)

omit [NeZero N] in
lemma screen_eq (z : MatSlot n N k) (x : Dom n N) :
    screen n N ℓ ℓ' Z z x = ∑ S ∈ (univ : Finset GridCS.Site).powerset,
      (2:ℝ)^(4-S.card) * clothAt n N ℓ ℓ' Z z S x := by
  let v := quiltRow n N ℓ ℓ' Z z x
  have e (i) : v i + 1 = (v i - 1)+2 := by ring
  unfold screen
  change _ * ∏ i, (v i+1) = _
  simp only [e,Finset.prod_add,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_const,card_sdiff_of_subset (mem_powerset.mp hS),card_univ,sites_count]
  change _ = _ * (_ * ∏ i ∈ S, (v i - 1))
  ring

omit [NeZero N] in
lemma cloth_empty (z : MatSlot n N k) :
    clothAt n N ℓ ℓ' Z z ∅ = omegaW n.factorial := by
  ext x
  simp only [clothAt,cloth,prod_empty,mul_one]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltBudget -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

lemma screen_test (z : MatSlot n N k)
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (h₀ : Model.pair (omegaW n.factorial) F ≤ δ)
    (h₁ : ∀ S : Motif, Model.pair (clothAt n N ℓ ℓ' Z z S.val) F ≤ ε) :
    Model.pair (screen n N ℓ ℓ' Z z) F ≤ 256*(δ+ε) := by
  have h (S : Finset GridCS.Site) :
      Model.pair (clothAt n N ℓ ℓ' Z z S) F ≤ δ+ε := by
    rcases S.eq_empty_or_nonempty with rfl|hp
    · rw [cloth_empty]
      exact h₀.trans (le_add_of_nonneg_right he)
    exact (h₁ ⟨S,hp⟩).trans (le_add_of_nonneg_left hd)
  unfold Model.pair
  simp only [screen_eq,sum_mul,mul_assoc,expect_sum_comm,←mul_expect]
  refine (sum_le_sum (g:=fun _ => 16*(δ+ε)) ?_).trans_eq ?_
  · intro S _
    have hc : (2:ℝ)^(4-S.card) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le 4 S.card)).trans_eq
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left (h S) (by positivity : 0 ≤ (2:ℝ)^(4-S.card))).trans
      (mul_le_mul_of_nonneg_right hc (add_nonneg hd he))
  rw [sum_const,card_powerset,card_univ,sites_count,nsmul_eq_mul]
  norm_num
  ring


end
end Linnik2.Cubes.Full.Half

end

/- QuiltBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

omit [NeZero N] in
theorem screen_major (z : MatSlot n N k) (S : Finset GridCS.Site)
    (hz : ∀ x, 0 ≤ Z x) (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x) (x : Dom n N) :
    |clothAt n N ℓ ℓ' Z z S x| ≤ D^4 * screen n N ℓ ℓ' Z' z x := by
  have hp : 0 < residueMass n.factorial := zero_lt_one.trans_le (residue_ge _)
  let a := quiltRow n N ℓ ℓ' Z z x
  let b := quiltRow n N ℓ ℓ' Z' z x
  have ha (i) : 0 ≤ a i := div_nonneg (hz _) hp.le
  have hh (i) : a i ≤ D*b i := by
    unfold a b quiltRow
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hu _) hp.le
  have hb (i) : 0 ≤ b i :=
    nonneg_of_mul_nonneg_right ((ha i).trans (hh i)) (zero_lt_one.trans_le hD)
  change |omegaW n.factorial x * ∏ i ∈ S, (a i-1)| ≤ _ * (_ * ∏ i, (b i+1))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ omegaW n.factorial x from scale_nn ..),
    mul_left_comm (D^4),abs_prod]
  apply mul_le_mul_of_nonneg_left _ (scale_nn ..)
  have he : (∏ i, D*(b i+1)) = D^4 * ∏ i, (b i+1) := by
    rw [prod_mul_distrib,prod_const,card_univ,sites_count]
  rw [←he]
  refine (prod_le_prod₀ (s:=S) (f:=fun i => |a i-1|) (g:=fun i => D*(b i+1))
    (fun _ _ => abs_nonneg _) ?_).trans ?_
  · intro i _
    rw [mul_add,mul_one]
    exact
      (abs_sub (a i) 1).trans (add_le_add (by rw [abs_of_nonneg (ha i)];exact hh i)
        (by rw [abs_one];exact hD))
  · refine prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
      (fun i _ => mul_nonneg (zero_le_one.trans hD) (add_nonneg (hb i) zero_le_one)) (fun i _ _ => ?_)
    exact one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_left (hb _))


end
end Linnik2.Cubes.Full.Half

end
