import Conjectures.BenGreen.InverseSieveExceptions.SievePart015

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- LeafSlope
/-!
The numerical Lipschitz constant fits into the available first-step regularity budget.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

def variation (m : ℕ) (v : ℝ) := m + 32 + (1+v)*(16+m)

lemma variation_cap {t : ℕ} (h : Calibration k t m z) (hv : |(j:ℝ)| ≤ Real.exp (101*z)) :
    variation m |(j:ℝ)| ≤ Kcap k 0 z := by
  have h₁ : (m:ℝ)+32 ≤ Real.exp (40*z) := small (by linarith [h.mil,h.unit])
  have h₂ : 16+(m:ℝ) ≤ Real.exp (40*z) := small (by linarith [h.mil,h.unit])
  have h₃ := times (plus (one (by linarith only [h.unit])) hv) h₂ (by positivity)
  have h₄ := plus (up h₁ (show 40*z ≤ 101*z+1+40*z by linarith [h.unit])) h₃
  exact up h₄ (by rw [Nat.cast_zero];linarith [h.unit,arch_ge k (zero_le_one.trans h.unit)])

lemma part_close (hl : 0 < L) (ht : 0 ≤ τ) (h : Near r r' τ)
    (hx : |x-x'| ≤ L*τ) (hy : |y-y'| ≤ L*τ) :
    ‖smoothPart bnd ha he L X u gs w j r x y -
      smoothPart bnd ha he L X u gs w j r' x' y'‖ ≤ variation m |(j:ℝ)| * τ := by
  unfold smoothPart
  refine (norm_diff_prod (prod_1 full_unit (prod_1 (pulse_norm ..) (pulse_norm ..)))
    amplitude_norm).trans ?_
  rw [variation,add_mul,add_mul,mul_assoc (1+|(j:ℝ)|)]
  refine add_le_add ?_ (amplitude_diff.trans
    (mul_le_mul_of_nonneg_left (ratio_motion hl ht h hx hy) (by positivity)))
  refine (norm_diff_prod full_unit (prod_1 (pulse_norm ..) (pulse_norm ..))).trans
    (add_le_add (full_motion h) ?_)
  refine (norm_diff_prod (pulse_norm ..) (pulse_norm ..)).trans ?_
  exact (add_le_add (pulse_close hl hx) (pulse_close hl hy)).trans_eq (by ring)

lemma code_close {t : ℕ} (hh : Calibration k t m z)
    (hl : 0 < L) (ht : 0 ≤ τ) (h : Near r r' τ)
    (hx : |x-x'| ≤ L*τ) (hy : |y-y'| ≤ L*τ) :
    ‖code bnd ha he L X z u gs w j r x y -
      code bnd ha he L X z u gs w j r' x' y'‖ ≤ Kcap k 0 z * τ := by
  unfold code
  split
  next hg =>
    exact (part_close hl ht h hx hy).trans (mul_le_mul_of_nonneg_right (variation_cap hh hg.2) ht)
  rw [sub_zero,norm_zero]
  exact mul_nonneg (Real.exp_pos _).le ht

end Leaf
end
end Inverse47

-- LeafSeed
/-!
The initial stage has no latent or past labels. The only nontrivial data are the exterior draw and the smooth test.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Stage
variable {Γ : Finset Giant} {d : Survey S Γ a b m}

def recipe (S : Finset ℤ) (bnd : Arithmetic.Band) (ha : BulkRange a b)
    (he : m = n+n) (L : ℕ) (X z u : ℝ) (gs : List RoundBox) (w : (pool (swell gs)).Ω) :
    Recipe S a b 0 m PrimeBox.nil.Ω where
  draw := PrimeBox.nil.prior
  parts _ := ()
  scale _ := 1
  test _ j := code bnd ha he L X z u gs w (frequencyRoot 0 j).val

def seed (S : Finset ℤ) (bnd : Arithmetic.Band) (ha : BulkRange a b)
    (he : m = n+n) (L : ℕ) (X z u : ℝ) (gs : List RoundBox) :
    Stage S a b 0 m PrimeBox.nil PrimeBox.nil (pool (swell gs)) where
  W _ w := recipe S bnd ha he L X z u gs w

lemma seed_account : (seed S bnd ha he L X z u gs).Accounted := by
  intro p w
  refine ⟨rfl,fun h => ?_,fun h => ?_⟩
  · rw [nil_values];rfl
  · rw [nil_total];exact le_rfl

lemma seed_regular {t : ℕ} (hh : Calibration k t m z) (hl : 0 < d.L) :
    (seed S bnd ha he d.L X z u gs).Regular d (start k z u) := by
  intro p w
  exact ⟨(Real.exp_pos _).le,fun _ _ _ _ _ => code_unit,
    fun _ _ _ _ _ _ _ _ _ ht h hx hy => code_close hh hl ht h hx hy⟩

lemma code_info (h : code bnd ha he L X z u gs w j r x y ≠ 0) :
    (pool (swell gs)).clean w ∧ |(j:ℝ)| ≤ Real.exp (101*z) ∧
    fullWeight gs u ha he (w,r) ≠ 0 ∧ pulse L x ≠ 0 ∧ pulse L y ≠ 0 := by
  rw [code] at h
  split at h
  next hg =>
    refine ⟨hg.1,hg.2,?_,?_,?_⟩ <;> intro h₀ <;>
      simp only [smoothPart,h₀,Complex.ofReal_zero,mul_zero,zero_mul,ne_eq,not_true_eq_false] at h
  exact (h rfl).elim

lemma base_nil (P : PrimeBox) (p : PrimeBox.nil.Ω) (y : P.Ω) :
    Stage.base PrimeBox.nil P p y = P.values y := by rw [Stage.base,nil_values,empty_union]

lemma live_nil (P : PrimeBox) (p : PrimeBox.nil.Ω) (y : P.Ω) :
    Stage.live a b PrimeBox.nil P p y = P.values y ∪ primeBand a b := by
  rw [Stage.live,base_nil,nil_values,sdiff_empty]

end Leaf
end
end Inverse47

-- SeedChecked
/-!
Check all four initial stage conditions. Structural cleanliness is imposed only on the exterior labels and bulk multiplicities stay inside the packet sum.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open Stage PrimeBox Sweep
variable {Γ : Finset Giant} {d : Survey S Γ a b m} {s : ℝ}

lemma nil_clean (p : PrimeBox.nil.Ω) : PrimeBox.nil.clean p :=
  (PrimeBox.nil.clean_card p).mpr (by rw [nil_values,card_empty,nil_count])

lemma seed_structured (hr : Ranged k z s (smallBox m ha (swell gs))) (hn : d.N = treeRange k z) :
    (seed S bnd ha he L X z u gs).Structured d := by
  rintro p w h ⟨j,r,x,y,hv⟩
  change code bnd ha he L X z u gs w (frequencyRoot 0 j).val r x y ≠ 0 at hv
  have hc := (code_info hv).1
  rw [clean_add,base_nil,nil_values]
  refine ⟨⟨nil_clean p,hc,disjoint_empty_left _⟩,⟨?_,trivial,rfl⟩⟩
  rw [Arranged]
  refine ⟨(pool (swell gs)).primes _,?_⟩
  intro q hq
  rw [hn]
  exact (hr (w,r) q (by rw [values_add]; exact mem_union_left _ hq)).1

lemma window_bound (hl : 0 < L) (h : pulse L x ≠ 0) : |x| ≤ L := by
  obtain ⟨hp,hu,_⟩ := pulse_support hl h
  rw [abs_of_pos hp];exact hu.le

lemma seed_tuned {t : ℕ} (hp : Prepared k t z s A gs) (hl : 0 < d.L) :
    (seed S bnd ha he d.L X z u gs).Tuned d (start k z u) (swell gs) := by
  intro p w i j r x y hv
  change code bnd ha he d.L X z u gs w (frequencyRoot 0 j).val r x y ≠ 0 at hv
  obtain ⟨_,hj,hw,hx,hy⟩ := code_info hv
  obtain ⟨hc,hr⟩ := full_support ha he hp hw
  refine ⟨window_bound hl hx,window_bound hl hy,hj,?_,hc⟩
  rw [spentPrice,price,nil_total,Nat.cast_one,Real.log_one,zero_add]
  exact hr

theorem seed_checked {t : ℕ} (hh : Calibration k t m z) (hl : 0 < d.L)
    (hr : Ranged k z s (smallBox m ha (swell gs))) (hn : d.N = treeRange k z)
    (hp : Prepared k t z s A gs) :
    Checked d (start k z u) (swell gs) (seed S bnd ha he d.L X z u gs) :=
  ⟨seed_account,seed_structured hr hn,seed_tuned hp hl,seed_regular hh hl⟩

end Leaf
end
end Inverse47

-- SeedTerm
/-!
At level zero the proper tree tests coprimality of the large pair and the leaf frequency cutoff. Every product over dormant primes is empty.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

lemma cop_int {p q : ℕ} : IsCoprime (p:ℤ) q ↔ p.Coprime q := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]

lemma cop_frequency (hg : High g H) (hn : N ≤ H) (j : freqSet N) :
    IsCoprime (g.size:ℤ) j.val := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  obtain ⟨hj,hk⟩ := freqSet_mem.mp j.property
  have h₀ := hk.trans hn
  have hx := height_prime hg
  exact Nat.Coprime.symm ((ZMod.isUnit_iff_coprime _ _).mp (giant_unit _
    (Int.natAbs_pos.mpr hj) (h₀.trans_lt hx.1) (h₀.trans_lt hx.2)))

lemma term_zero (o : Assignment (freqSet N) 0 m) (h₁ : High g H) (h₂ : High g' H)
    (hn : N ≤ H) (hp : primeList (C ∪ bulkValues r)) (hs : massOf (C ∪ bulkValues r) ≤ H) :
    o.term V A C g.size g'.size (bulkInt ∘ r) =
      if g.size.Coprime g'.size ∧ (frequencyRoot 0 o.freq).val.natAbs ≤ V then 1 else 0 := by
  have h (x : Giant) (hg : High x H) := high_input hg hp hs
  have he : ProperTree (freqSet N) V 0 o.freq o.parts C (o.leaf (bulkInt ∘ r))
      g.size g'.size ↔ g.size.Coprime g'.size ∧ (frequencyRoot 0 o.freq).val.natAbs ≤ V := by
    rw [ProperTree,IntegerTree]
    exact ⟨fun hv => ⟨cop_int.mp hv.1.xy,hv.2.1⟩,
      fun hv => ⟨sample_clear o (h g h₁) (h g' h₂) (cop_int.mpr hv.1),hv.2,
        cop_frequency h₁ hn _,cop_frequency h₂ hn _⟩⟩
  simp only [Assignment.term,he,viewProd,dormant,prod_empty]

lemma small_values (w : (pool gs).Ω) (r : Bulk a b 0 m) :
    (smallBox m ha gs).values (w,r) = (pool gs).values w ∪ bulkValues r :=
  PrimeBox.values_add _ _ _ _

end Leaf
end
end Inverse47

-- SeedCoeff
/-!
Evaluate the packet coefficient at the first leaf by collapsing the trivial frequency fibre and the empty latent law.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

lemma level_coeff (F : Packet S a b 0 m PrimeBox.nil.Ω) (l : S) (p q : ℕ) :
    F.coeffAt d C l r p q = F.summand d C () l r p q := by
  have hh (h : PrimeBox.nil.Ω) : (∑ j : FrequencyTree S 0,
        if frequencyRoot 0 j = l then F.summand d C h j r p q else 0) =
      F.summand d C () l r p q := by
    cases h
    change (∑ j : S, if j = l then F.summand d C () j r p q else 0) = _
    simp
  rw [Packet.coeffAt]
  simp_rw [hh,Law.integral_const]

lemma seed_coeff {d : Survey (freqSet N) Γ a b m} (l : freqSet N)
    (h₁ : High g H) (h₂ : High g' H) (hn : N ≤ H)
    (hp : primeList (C ∪ bulkValues r)) (hs : massOf (C ∪ bulkValues r) ≤ H) :
    (recipe (freqSet N) bnd ha he L X z u gs w).pack.coeffAt d C l r g.size g'.size =
    if Function.Injective r then
      code bnd ha he L X z u gs w l.val r g.size g'.size *
        (if g.size.Coprime g'.size ∧ l.val.natAbs ≤ d.V then 1 else 0)
    else 0 := by
  rw [level_coeff,Packet.summand,term_zero _ h₁ h₂ hn hp hs]
  change (if Function.Injective r then ((1:ℕ):ℂ) * _ else 0) = _
  rw [Nat.cast_one,one_mul]
  rfl

lemma freq_leaf : j.natAbs ≤ cut x ↔ |(j:ℝ)| ≤ Real.exp x := by
  rw [cut,Nat.le_floor_iff (Real.exp_pos _).le,Nat.cast_natAbs,Int.cast_abs]

lemma active_full (hh : C ⊆ J) {D : Finset ℕ} (hd : C ⊆ D) {δ : ℝ} :
    fullFT A δ g g' C J j = fullFT A δ g g' C D j := by
  rw [fullFT,fullFT,active_congr (fun p hp => iff_of_true (hh hp) (hd hp))]

end Leaf
end
end Inverse47

-- TrueProfile
/-!
On genuine draws the giant window equals one and the clipped logarithms recover the exact archimedean profile.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

variable {p q : Γ}

def width (ha : BulkRange a b) (w : (pool (swell gs)).Ω)
    (r : Bulk a b 0 m) (g g' : Giant) : ℝ :=
  extent g g' (smallBox m ha (swell gs)) (w,r)

def Flat (L : ℕ) (g : Giant) := (L:ℝ) ≤ 8*g.size ∧ 2*(g.size:ℝ) ≤ L

lemma true_log (h : Flat L g) (h' : Flat L g') :
    logRatio L X ((pool (swell gs)).price w) r g.size g'.size =
      Real.log (width ha w r g g') - Real.log X := by
  let R := (pool (swell gs)).total w
  have ht : (smallBox m ha (swell gs)).total (w,r) = R * bulkNat r :=
    PrimeBox.total_add _ _ _ _
  have hu := Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < R from (pool (swell gs)).total_pos w)
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr (bulkNat_pos r)
  have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos g)
  have h₂ := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos g')
  rw [logRatio,lowLog_eq h.1,lowLog_eq h'.1,width,extent,ht,Nat.cast_mul g.size,
    Nat.cast_mul g'.size,Nat.cast_mul R,Real.log_mul h₁.ne' (by positivity),
    Real.log_mul h₂.ne' (by positivity),Real.log_mul hu.ne' hv.ne',add_assoc]
  rfl

structure Visible (X z : ℝ) (ha : BulkRange a b) (he : m = n+n) (u : ℝ)
    (w : (pool (swell gs)).Ω) (r : Bulk a b 0 m) (g g' : Giant) : Prop where
  pos : 0 < X
  lower : fullWeight gs u ha he (w,r) ≠ 0 → X ≤ width ha w r g g'
  upper : fullWeight gs u ha he (w,r) ≠ 0 →
    9 * width ha w r g g' ≤ Real.exp (101*z)*X

lemma actual_part (hL : 0 < L) (h : Flat L g) (h' : Flat L g')
    (hv : Visible X z ha he u w r g g') :
    smoothPart bnd ha he L X u gs w j r g.size g'.size =
      (fullWeight gs u ha he (w,r):ℂ) * bnd.profile X (width ha w r g g') j := by
  rw [smoothPart,pulse_full hL h.1 h.2,pulse_full hL h'.1 h'.2,Complex.ofReal_one,
    one_mul,mul_one,profileAt,true_log (ha:=ha) h h']
  by_cases hw : fullWeight gs u ha he (w,r) = 0
  · rw [hw,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [amplitude_eq hv.pos (hv.lower hw)]

end Leaf
end
end Inverse47

-- TrueCoeff
/-!
Combine the three filters in the packet. The explicit frequency cutoff drops out by compact support.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

variable {p q : Γ}

lemma proper_list (ha : BulkRange a b) (hd : Disjoint ((pool (swell gs)).values w)
    (primeBand a b)) :
    Distinct g g' (smallBox m ha (swell gs)) (w,r) ↔
      g.size.Coprime g'.size ∧ (pool (swell gs)).clean w ∧ Function.Injective r := by
  have hc := hd.mono_right (bulkValues_sub r)
  rw [Distinct,clean_add,stack_clean,stack_values,and_iff_left hc]

lemma gated (hL : 0 < L) (h : Flat L g) (h' : Flat L g')
    (hv : Visible X z ha he u w r g g')
    (hd : Disjoint ((pool (swell gs)).values w) (primeBand a b)) :
    (if Function.Injective r then
      code bnd ha he L X z u gs w j r g.size g'.size *
        (if g.size.Coprime g'.size ∧ j.natAbs ≤ cut (101*z) then 1 else 0) else 0) =
    if Distinct g g' (smallBox m ha (swell gs)) (w,r) then
      (fullWeight gs u ha he (w,r):ℂ) * bnd.profile X (width ha w r g g') j else 0 := by
  simp only [proper_list ha hd,freq_leaf,code,actual_part hL h h' hv]
  by_cases hj : |(j:ℝ)| ≤ Real.exp (101*z)
  · by_cases hq : g.size.Coprime g'.size <;>
      by_cases hc : (pool (swell gs)).clean w <;>
      by_cases hi : Function.Injective r <;> simp [hj,hq,hc,hi]
  have hz : (fullWeight gs u ha he (w,r):ℂ) * bnd.profile X (width ha w r g g') j = 0 := by
    by_cases h₀ : fullWeight gs u ha he (w,r) = 0
    · rw [h₀,Complex.ofReal_zero,zero_mul]
    exact mul_eq_zero_of_right _ (bnd.profile_zero hv.pos (hv.lower h₀)
      ((hv.upper h₀).trans_lt (mul_lt_mul_of_pos_right (lt_of_not_ge hj) hv.pos)))
  simp [hj,hz]

lemma actual_coeff {d : Survey (freqSet N) Γ a b m} (l : freqSet N)
    (h₁ : High g H) (h₂ : High g' H) (hn : N ≤ H)
    (hs : massOf ((pool (swell gs)).values w ∪ bulkValues r) ≤ H)
    (hL : 0 < L) (h : Flat L g) (h' : Flat L g')
    (hv : Visible X z ha he u w r g g') (ht : d.V = cut (101*z))
    (hd : Disjoint ((pool (swell gs)).values w) (primeBand a b)) :
    (recipe (freqSet N) bnd ha he L X z u gs w).pack.coeffAt d
      ((pool (swell gs)).values w) l r g.size g'.size =
    if Distinct g g' (smallBox m ha (swell gs)) (w,r) then
      (fullWeight gs u ha he (w,r):ℂ) * bnd.profile X (width ha w r g g') l.val else 0 := by
  have hp := (smallBox m ha (swell gs)).primes (w,r)
  rw [small_values] at hp
  rw [seed_coeff l h₁ h₂ hn hp hs,ht,gated hL h h' hv hd]

end Leaf
end
end Inverse47

-- InitialModes
/-!
Compute the sum over all modes for one fixed draw, using precisely the active set from that draw.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

variable {p q : Γ}

def modes (F : Stage S a b 0 m PrimeBox.nil PrimeBox.nil P) (d : Survey S Γ a b m)
    (w : P.Ω) (l : S) (p : Γ) (r : Bulk a b 0 m) (q : Γ) :=
  (F.W () w).pack.mode d (P.values w) (P.values w ∪ primeBand a b) l p r q

lemma fixed_modes {d : Survey (freqSet N) Γ a b m}
    (h₁ : High p.val H) (h₂ : High q.val H) (hn : N ≤ H)
    (hs : massOf ((pool (swell gs)).values w ∪ bulkValues r) ≤ H)
    (hL : 0 < d.L) (h : Flat d.L p.val) (h' : Flat d.L q.val)
    (hv : Visible d.X z ha he u w r p.val q.val) (ht : d.V = cut (101*z))
    (hd : Disjoint ((pool (swell gs)).values w) (primeBand a b)) :
    (∑ l, modes (seed (freqSet N) bnd ha he d.L d.X z u gs) d w l p r q) =
    bnd.series d.A (lightCut d.X) d.X N (allValues (smallBox m ha (swell gs)))
      (applyWeights (fullWeight gs u ha he)) ((w,r),p,q) := by
  let M := smallBox m ha (swell gs)
  have hJ : (pool (swell gs)).values w ∪ bulkValues r ⊆ allValues M := by
    rw [← small_values (ha:=ha)];exact covers _ _
  have he' := union_subset_union (Subset.refl ((pool (swell gs)).values w)) (bulkValues_sub r)
  simp only [modes,seed,Packet.mode,actual_coeff _ h₁ h₂ hn hs hL h h' hv ht hd,
    Arithmetic.Band.series,applyWeights,span,width]
  rw [small_values (ha:=ha) w r]
  split
  next =>
    simp only [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [active_full he' hJ]
    ring
  next =>
    simp only [mul_zero,sum_const_zero]

end Leaf
end
end Inverse47

-- InitialAverage
/-!
Reindex the finite averages to the actual order of sampling of the initial recipe.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open PrimeBox Sweep Stage
variable {C J : Finset ℕ} {g g' : Giant} {Γ : Finset Giant} {N V H : ℕ}
    {d : Survey S Γ a b m}

variable {p q : Γ}

lemma commute {B T I : Type} [Fintype B] [Fintype T] [Fintype I] (μ : Law B) (ν : Law T)
    (f : I → T → B → T → ℂ) :
    (∑ i, ν.integral (fun p => μ.integral (fun r => ν.integral (f i p r)))) =
      (μ.prod (ν.prod ν)).integral (fun z => ∑ i, f i z.2.1 z.1 z.2.2) := by
  rw [Law.integral_sum _ (fun i (z : B × T × T) => f i z.2.1 z.1 z.2.2)]
  refine sum_congr rfl fun i _ => ?_
  rw [ν.integral_comm μ,Law.prod_integral]
  exact congrArg μ.integral (funext fun r => (Law.prod_integral ν ν
    (fun z => f i z.1 r z.2)).symm)

lemma collection (F : Stage S a b 0 m PrimeBox.nil PrimeBox.nil (pool gs))
    (d : Survey S Γ a b m) :
    F.value d =
    (draws (smallBox m d.band gs) d.ν).integral (fun z =>
      ∑ l, modes F d z.1.1 l z.2.1 z.1.2 z.2.2) := by
  let f := fun (z : (pool gs).Ω) => (F.W () z).pack.eta d ((pool gs).values z)
    ((pool gs).values z ∪ primeBand a b)
  have he : F.value d = (pool gs).prior.integral f := by
    have hh (p : PrimeBox.nil.Ω) :
        ((pool gs).prior.integral fun w => (F.W p w).pack.eta d (base PrimeBox.nil (pool gs) p w)
        (live a b PrimeBox.nil (pool gs) p w)) = (pool gs).prior.integral f := by
      cases p
      simp only [base_nil,live_nil,f]
    rw [Stage.value]
    simp_rw [hh,Law.integral_const]
  rw [he]
  change _ = (((pool gs).prior.prod (bulkDraws (Slots 0 m) d.band)).prod
    (d.ν.prod d.ν)).integral (fun z => ∑ l, modes F d z.1.1 l z.2.1 z.1.2 z.2.2)
  rw [Law.prod_integral,Law.prod_integral]
  refine congrArg (pool gs).prior.integral (funext fun y => ?_)
  exact (commute (bulkDraws (Slots 0 m) d.band) d.ν (modes F d y)).trans
    (Law.prod_integral _ _ _)

end Leaf
end
end Inverse47

-- SeedRealized
/-!
The weighted Fourier sum with the proved lower bound is exactly the value of the checked starting stage.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
open RoundBox Rates Arithmetic
variable {Γ : Finset Giant} {k t m X : ℕ} {z s G D K : ℝ} {U J : Finset ℕ}
    {A : MasksFamily} {ν : Law Γ} {gs : List RoundBox} {c : Scale} {T : PrimeBox}
    {η : T.Ω → ℝ} {b : Arithmetic.Band}

open OpeningWeights
variable {n l : ℕ} {x : ℝ} {Z : Fin k → Finset ℕ}
variable (p : Plan k t m z s X D K) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90) (hs : Sieved X U A) (hm : MixAt X U A)

open Leaf
variable (he : m = n+n)
  (hgi : PairCell (balance (Real.log X) z x gs) t Γ ν)
  (hci : |2*balance (Real.log X) z x gs - Real.log X| ≤ s^90)
  (hp : Placed k t k z s x A gs)

namespace Plan
include p hgi hp

lemma visible_at {w : (pool (swell gs)).Ω} {r : Bulk (bulkLo s) (bulkHi s) 0 m}
    (y y' : Γ) : Leaf.Visible X z p.env.band he x w r y.val y'.val := by
  let R : Tuple (smallBox m p.env.band (swell gs)) Γ := ((w,r),y,y')
  have hx : 0 < (X:ℝ) :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp p.env.Lpos)
  have ht := product_near (he:=he) (r:=R) p.env.data hgi hp
  exact ⟨hx,fun h => (CalibrationBounds.ratio_lower p.env.data hx (span_pos R) (ht h)).1,
    fun h => CalibrationBounds.ratio_upper p.env.data hx (span_pos R) (ht h)⟩

include hs hm hci

lemma seed_value :
    let d := p.run hgi hci hs hm
    (seed (freqSet (treeRange k z)) b p.env.band he d.L X z x gs).value d =
      cleanSum b A X k z ν p.env.band he gs x := by
  let d := p.run hgi hci hs hm
  have hr : Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) (swell gs) :=
    hp.ready.roster rfl rfl rfl
  have hk : (swell gs).length = k := by rw [swell,List.length_map,hp.depth]
  have hn := (p.ready hgi hci hs hm).small_count hr hk
  have h₁ := labels_range p.env hr rfl
  have h₂ := (p.env.central hci).1
  dsimp only
  rw [collection]
  refine congrArg (draws (smallBox m p.env.band (swell gs)) ν).integral ?_
  funext ⟨⟨w,r⟩,y,y'⟩
  have hs' := ((smallBox m p.env.band (swell gs)).mass_le (w,r)).trans
    (total_range p.env h₁ hn (w,r))
  rw [small_values] at hs'
  exact fixed_modes (d:=d) (bnd:=b) (he:=he) (p:=y) (q:=y')
    (hgi.high p.env hci y.property) (hgi.high p.env hci y'.property)
    (below_height p.env).le hs' (hgi.window_pos h₂) (hgi.plateau h₂ y)
    (hgi.plateau h₂ y') (p.visible_at he hgi hp y y') rfl
    ((hr.outers p.env.data).avoid w)

end Plan
end
end Inverse47

-- Opened
/-!
The explicit lower bound contradicts the iterated spectral estimate once both numbers of draws are even.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
open RoundBox Rates Arithmetic
variable {Γ : Finset Giant} {k t m X : ℕ} {z s G D K : ℝ} {U J : Finset ℕ}
    {A : MasksFamily} {ν : Law Γ} {gs : List RoundBox} {c : Scale} {T : PrimeBox}
    {η : T.Ω → ℝ} {b : Arithmetic.Band}

open OpeningWeights
variable {n l : ℕ} {x : ℝ} {Z : Fin k → Finset ℕ}
variable (p : Plan k t m z s X D K) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90) (hs : Sieved X U A) (hm : MixAt X U A)

namespace Plan
include p hs hm
lemma opening (he : m=n+n) (ht : t=l+l) (hf : Real.exp (-z) ≤ b.c)
    (hz : Supply k (Real.log X) A (smallMoment k) Z) : Opening p hs hm := by
  obtain ⟨x,gs,Γ,ν,hgi,hci,hp,hl⟩ := p.initial_series hs hm he ht hf hz
  let d := p.run hgi hci hs hm
  have hr : Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) (swell gs) :=
    hp.ready.roster rfl rfl rfl
  have hh : 0 < d.L := hgi.window_pos (p.env.central hci).1
  refine ⟨_,Γ,ν,hgi,hci,swell gs,start k z x,
    Leaf.seed _ b p.env.band he d.L X z x gs,?_,hr,hp.located p.env.data,?_,?_⟩
  · rw [swell,List.length_map,hp.depth]
  · exact Leaf.seed_checked p.env.data hh (labels_range p.env hr rfl) rfl hp.ready
  · exact hl.trans_eq (congrArg norm (p.seed_value hs hm he hgi hci hp).symm)
end Plan
end
end Inverse47

-- EventualPlan
/-!
The explicit powers used to tune the sieve have even slot counts and leave enough space under the fixed positive archimedean lower bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann Filter RoundBox Rates
variable {k : ℕ}
theorem even_plan (hk : Deep k) (b : Arithmetic.Band) :
    ∀ᶠ X : ℕ in atTop, ∃ t m : ℕ, ∃ z s D K : ℝ, Plan k t m z s X D K ∧
      (∃ l, t = l+l) ∧ (∃ n, m = n+n) ∧ Real.exp (-z) ≤ b.c := by
  obtain ⟨K,hK,hc⟩ := actualClassControl
  have hr := charge_room (510*(2:ℝ)^k) (by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hr
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (choose_ambient hk),ht'.eventually (eventually_ge_atTop B),
    ht'.eventually (eventually_ge_atTop K),
    ht'.eventually (eventually_ge_atTop (-Real.log b.c))] with X h h₁ h₂ h₃
  let L := Real.log (X:ℝ)
  let Z := scaleAt k L
  let s := rootLog L
  change Ambient k (rounds L) (slotsAt k L) Z s L at h
  have hz : B ≤ Z := by
    change B ≤ Real.log L at h₁
    linarith only [h₁,h.round.1,h.data.ample'',h.data.t_one,h.data.mil]
  obtain ⟨D,hD⟩ := hB Z hz
  have he : (treeRange k Z:ℝ) ≤ Real.exp (510*(2:ℝ)^k*Z) := by
    rw [mul_assoc];exact cut_upper _
  obtain ⟨hf,hg⟩ := hD _ he
  have hw : K ≤ Real.exp (s^72) :=
    Rates.exp_ge ((le_trans (show K ≤ Real.log L from h₂) h.ell_le).trans
      (h.pow_ge (by decide)))
  refine ⟨rounds L,slotsAt k L,Z,s,D,K,⟨h,hf,hg,hc,hK,hw⟩,
    ⟨⌊Real.log L⌋₊,by rw [rounds,two_mul]⟩,⟨k^4*⌊Real.log L⌋₊,by rw [slotsAt,rounds,two_mul,mul_add]⟩,?_⟩
  change -Real.log b.c ≤ Real.log L at h₃
  rw [←Real.le_log_iff_exp_le b.pos]
  linarith only [h₃,h.round.1,h.data.ample'',h.data.t_one,h.data.mil]

end
end Inverse47

-- Complete
/-!
The inverse sieve with finitely many exceptional elements. Pass from the quantitative contradiction to one fixed quadratic polynomial.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann Filter RoundBox Rates

theorem completed_transfer : TransferGoal := by
  obtain ⟨b⟩ := Arithmetic.band_exists
  obtain ⟨k,hk⟩ := deep_exists
  have hk' : 0 < k := (Nat.cast_pos (α:=ℝ)).mp (by linarith [hk.size])
  refine ⟨k,hk',smallMoment k,smallMoment_pos _,?_⟩
  filter_upwards [even_plan hk b] with X hp U A hu hm P hP
  obtain ⟨t,m,z,s,D,K,p,⟨l,ht⟩,⟨n,he⟩,hf⟩ := hp
  obtain ⟨G,Γ,ν,hg,hc,gs,c,F,he',hr,hl,hf',h₁⟩ := p.opening hu hm he ht hf hP
  exact h₁.not_ge ((p.ready hg hc hu hm).estimate he' hr hl hf')

theorem inverse_sieve : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  via_transfer completed_transfer

end
end Inverse47

