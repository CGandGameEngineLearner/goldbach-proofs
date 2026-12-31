import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Frames
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Multipliers
-- SPDX-License-Identifier: Apache-2.0

/-! ### FiniteExpand -/

/-! Explicit positive columns for any pair of batches in the congruence system. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
variable {L : Level} {s t : ℕ} {B W D : ℝ} {U V : Strip} {i j r l : Bool}
    {a : Batch U i} {b : Batch V j} {h : (s:ZMod L.k)*t=1}

open WattProduct.Index

def arch (k w : ℕ) (i j : Bool) (m n : ℤ) (F H : Amplitude) : ℂ :=
  (∫ y, (col k w).smooth i j m n F H y) / (w:ℂ)

def item (k w s : ℕ) (i j : Bool) (m n : ℤ) (F H : Amplitude) : ℂ :=
  normK k w s m n * arch k w i j m n F H

def slice (a : Batch U i) (b : Batch V j) (k w s : ℕ) : ℂ :=
  ∑ m ∈ a.S, ∑ n ∈ b.S, item k w s i j (a.ν m) (b.ν n) (a.F m) (b.F n)

def pieces (a : Batch U i) (b : Batch V j) (L : Level) (s : ℕ) (W : ℝ) :=
  ∑ v ∈ block W, slice a b L.k (L.q*v) s

def pair (a : Batch U i) (b : Batch V j) (L : Level) (s t : ℕ) (W : ℝ) : ℝ :=
  (pieces a b L s W).re + (pieces b a L t W).re

lemma into_room (h : (s:ZMod L.k)*t=1) (a : Batch U i) (hB : U.cover ≤ B) :
    Packet (room L s t h B) a.signal :=
  ⟨a.regular,(packet L a hB).outside⟩

lemma mode_into (h : (s:ZMod L.k)*t=1) {F : Amplitude} {K : ℝ}
    (hf : U.Good i F K) (hB : U.cover ≤ B) (m : ℤ) :
    Packet (room L s t h B) (mode i m F) :=
  ⟨hf.regular m,(mode_packet L hf hB m).outside⟩

theorem unfold_batch (h : (s:ZMod L.k)*t=1) (r l : Bool) (a : Batch U i) (b : Batch V j) {B : ℝ} (ha : U.cover ≤ B) (w : ℝ) :
    (room L s t h B).slice r l w a.signal b.signal =
    ∑ m ∈ a.S, ∑ n ∈ b.S, (room L s t h B).slice r l w (a.term m) (b.term n) := by
  have he (g : Chart) (p : Motion) : a.signal g * conj (b.signal (p.move g)) =
      ∑ m ∈ a.S, ∑ n ∈ b.S, a.term m g * conj (b.term n (p.move g)) := by
    simp only [Batch.signal,Batch.term,map_sum,sum_mul,mul_sum]
    exact sum_comm
  have hi (p : Motion) (m : ℕ) (hm : m ∈ a.S) (n : ℕ) (hn : n ∈ b.S) : Integrable
      (fun g => a.term m g * conj (b.term n (p.move g))) :=
    ((mode_packet L (a.good m hm) ha _).mul (((b.good n hn).regular _).comp p).star).int
  simp only [Room.slice,he]
  rw [sum_comm (s:=a.S)]
  calc
    _ = ∑ p ∈ (room L s t h B).fibre r l w, ∑ m ∈ a.S, ∑ n ∈ b.S,
        ∫ g, a.term m g * conj (b.term n (p.move g)) := by
      refine sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ (hi p m hm)]
      exact sum_congr rfl fun m hm => integral_finsetSum _ (hi p m hm)
    _ = _ := by
      simp_rw [sum_comm (s:=a.S) (t:=b.S)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm


theorem slice_eq (h : (s:ZMod L.k)*t=1) (r l : Bool) (a : Batch U i) (b : Batch V j)
    (ha : U.cover ≤ B) (hb : V.cover ≤ B) {v : ℕ} (hv : 0 < v) :
    (room L s t h B).slice r l (L.size v) a.signal b.signal =
    slice a b L.k (L.q*v) (relay s t r l) := by
  have hp := Nat.mul_pos L.qp hv
  have hs : Selects (col L.k (L.q*v)) (relay s t r l) (system L s t h) r l :=
    select_channel hp (dvd_mul_right ..) rfl
  rw [unfold_batch h r l _ _ ha,←(member_id L hv).1,slice]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [Batch.term,Batch.term,tagged_slice hs (a.good m hm).axis (b.good n hn).axis
    (mode_into h (a.good m hm) ha _) (mode_into h (b.good n hn) hb _),
    item,normK,arch,col_c hp (L.div.trans ((dvd_mul_right ..).trans (dvd_mul_right ..)))]
  push_cast
  simp only [div_eq_mul_inv,mul_pow]
  ring

end MovingPlane.Hecke
end

/-! ### FiniteCut -/

/-! Separating the two signs of the lower left entry for a pair of batches. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
variable {L : Level} {s t : ℕ} {B W : ℝ} {U V : Strip} {i j : Bool}

lemma channel_member {p : Motion} (hp : p ∈ channel L s) (hs : |p.c| ≤ W)
    (hn : p.c ≠ 0) : |p.c| ∈ (block W).image L.size := by
  obtain ⟨a,b,c,d,h,⟨v,rfl⟩,_⟩ := hp
  have he : |p.c| = L.size v.natAbs := by
    rw [Level.size,((Level.straight_coord ..).mp h).2.2.1,Int.cast_mul,Int.cast_natCast,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  rw [he] at hs ⊢
  apply mem_image_of_mem
  rw [mem_block]
  have hz : v ≠ 0 := fun hz => hn (by rw [((Level.straight_coord ..).mp h).2.2.1,hz]; simp)
  rw [Level.size,Nat.cast_mul] at hs
  exact ⟨Int.natAbs_pos.mpr hz,(le_mul_of_one_le_left (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ L.q by exact_mod_cast L.qp)).trans hs⟩

theorem decompose_pair (h : (s:ZMod L.k)*t=1) (a : Batch U i) (b : Batch V j)
    (ha : U.cover ≤ B) (hb : V.cover ≤ B) (hw : 2*B^2 ≤ W) :
    (room L s t h B).corr false true a.signal b.signal =
      (room L s t h B).slice false true 0 a.signal b.signal +
        (pieces a b L s W + conj (pieces b a L t W)) := by
  let Z := (block W).image L.size
  let Y := Z.image Neg.neg
  have hx (x : ℝ) (h : x ∈ Z) : 0 < x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact Nat.cast_pos.mpr (Nat.mul_pos L.qp (mem_block.mp hv).1)
  have hy (x : ℝ) (h : x ∈ Y) : x < 0 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact neg_neg_of_pos (hx _ hv)
  have hd : Disjoint Z Y := disjoint_left.mpr fun x hv hw => (hx _ hv).not_ge (hy _ hw).le
  have hz : (0:ℝ) ∉ Z ∪ Y := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (lt_irrefl _) (hx _ h)
    exact (lt_irrefl _) (hy _ h)
  rw [Room.cut (into_room h a ha) b.regular (insert 0 (Z ∪ Y))]
  · rw [sum_insert hz,sum_union hd,show Y=Z.image Neg.neg from rfl,sum_image neg_injective.injOn]
    simp_rw [Room.neg_slice,←map_sum,show Z = (block W).image L.size from rfl,
      sum_image L.size_injective.injOn]
    congr 2
    · exact sum_congr rfl fun v hv => slice_eq h false true a b ha hb (mem_block.mp hv).1
    exact congrArg _ (sum_congr rfl fun v hv => slice_eq h true false b a hb ha (mem_block.mp hv).1)
  intro p hp g hf hh
  by_cases hc : p.c=0
  · exact mem_insert.mpr (.inl hc)
  have ha' : g ∈ slab B := by_contra fun h' => hf ((into_room h a ha).outside g h')
  have hb' : p.move g ∈ slab B := by_contra fun h' => hh ((into_room h b hb).outside _ h')
  have hu : |p.c| ∈ Z := channel_member (L:=L) (s:=s) hp ((small_motion ha' hb').2.2.1.trans hw) hc
  refine mem_insert.mpr (.inr (mem_union.mpr ?_))
  rcases lt_or_gt_of_ne hc with h'|h'
  · rw [abs_of_neg h'] at hu
    exact Or.inr (mem_image.mpr ⟨-p.c,hu,neg_neg _⟩)
  exact Or.inl (by rwa [abs_of_pos h'] at hu)

end MovingPlane.Hecke
end

/-! ### IndexFilter -/

/-! The extra squarefree divisibility filter is precisely another change of level. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {U : Strip} {A : ℕ+} {s : Finset ℕ} (a : Batch U i)

def extra (L : Level) (d : ℕ+) : ℕ+ :=
  ⟨d.val / d.val.gcd L.q, Nat.div_pos (Nat.le_of_dvd d.pos (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ d.pos)⟩

lemma extra_dvd (L : Level) (d : ℕ+) : (extra L d).val ∣ d.val :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

lemma extra_iff (L : Level) (d : ℕ+) (v : ℕ) :
    d.val ∣ L.q*v ↔ (extra L d).val ∣ v := by
  let g := d.val.gcd L.q
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ d.pos
  have hd : g * (extra L d).val = d.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hq : g * (L.q/g) = L.q := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have h : (extra L d).val.Coprime (L.q/g) := Nat.coprime_div_gcd_div_gcd hp
  have he : d.val ∣ L.q*v ↔ (extra L d).val ∣ (L.q/g)*v := by
    conv_rhs => rw [←Nat.mul_dvd_mul_iff_left hp,hd,←mul_assoc,hq]
  rw [he]
  exact ⟨h.dvd_of_dvd_mul_left,fun hv => dvd_mul_of_dvd_right hv _⟩

lemma filter_sum (d : ℕ+) (W : ℝ) (f : ℕ → ℂ) :
    (∑ v ∈ block W with d.val ∣ v, f v) = ∑ t ∈ block (W/d.val), f (d.val*t) := by
  have hp : (0:ℝ) < d.val := Nat.cast_pos.mpr d.pos
  have he (t : ℕ) : t ∈ block (W/d.val) ↔ d.val*t ∈ block W := by
    rw [mem_block,mem_block,le_div_iff₀ hp,Nat.cast_mul,mul_comm (d.val:ℝ)]
    exact and_congr (Nat.mul_pos_iff_of_pos_left d.pos).symm Iff.rfl
  symm
  refine sum_bij (fun t _ => d.val*t) (fun t ht =>
    mem_filter.mpr ⟨(he t).mp ht,dvd_mul_right ..⟩)
    (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left d.pos) ?_ (fun _ _ => rfl)
  intro v hv
  obtain ⟨hv,⟨t,rfl⟩⟩ := mem_filter.mp hv
  exact ⟨t,(he t).mpr hv,rfl⟩

def stage (L : Level) (s : Finset ℕ) := raise L (extra L (scale s))

lemma filter_off (L : Level) (hB : U.cover ≤ B) (s : Finset ℕ) (W : ℝ) :
    (∑ v ∈ block W with (scale s).val ∣ L.q*v, entry a L.k (L.q*v)) =
      off a (stage L s) B (W/(extra L (scale s)).val) := by
  simp_rw [extra_iff L (scale s)]
  rw [filter_sum (extra L (scale s)) W (fun v => entry a L.k (L.q*v)),entry_off _ _ hB]
  simp only [stage,raise_q,mul_assoc]
  rfl

end WattProduct.Index
end

/-! ### IndexOff -/

/-! Exact signed off-diagonal expansion in the reduced batches. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {U : Strip} {A : ℕ+} {s : Finset ℕ} (a : Batch U i)

lemma extra_le (L : Level) (hs : s ∈ choices A) :
    ((extra L (scale s)).val:ℝ) ≤ A.val := by
  exact_mod_cast Nat.le_of_dvd A.pos (dvd_trans (extra_dvd L _) (scale_dvd hs))

lemma window_le (L : Level) (hs : s ∈ choices A) (U : Strip) :
    4*(shrink A U).area ≤ 4*U.area / (extra L (scale s)).val := by
  rw [area,←mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) U.area_pos.le)
    (Nat.cast_pos.mpr (extra L (scale s)).pos) (extra_le L hs)

lemma level_dvd (L : Level) (v : ℕ) : L.k ∣ L.q*v :=
  dvd_trans (dvd_trans L.div (dvd_mul_right ..)) (dvd_mul_right ..)

theorem scale_off (L : Level) (hB : U.cover ≤ B) (hD : (shrink A U).cover ≤ D) (W : ℝ) :
    off (higher A a) (raise L A) B W =
      A.val * ∑ s ∈ choices A, (weight A s:ℂ) *
        off (lower A a) (stage L s) D (W/(extra L (scale s)).val) := by
  rw [entry_off _ _ hB]
  simp_rw [←filter_off (lower A a) L hD, sum_filter, mul_sum]
  rw [sum_comm (s:=choices A)]
  refine sum_congr rfl fun v hv => ?_
  rw [raise_q,show L.q * A.val * v = A.val*(L.q*v) by ring,
    show (raise L A).k=L.k from rfl,scale_entry a A (Nat.mul_pos L.qp (mem_block.mp hv).1)
      (level_dvd L v)]
  simp only [allowance,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    mul_sum,sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,mul_assoc]

end WattProduct.Index
end

/-! ### IndexEnergy -/

/-! A full geometric norm bound at the raised level, including the zero slice. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

open WattEnergy
variable {U : Strip} {A : ℕ+} {s : Finset ℕ} (a : Batch U i)

def gram (L : Level) (B : ℝ) := ‖(flat L B).corr i i a.signal a.signal‖

lemma gram_nn (L : Level) (B : ℝ) : 0 ≤ gram a L B := norm_nonneg _

lemma gram_eq (L : Level) (hB : U.cover ≤ B) {W : ℝ} (hW : 4*U.area ≤ W) :
    gram a L B = (zero a L B).re + 2*(off a L B W).re := by
  have h := congrArg Complex.re (decompose a L hB hW)
  simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at h
  rw [two_mul]
  exact h

lemma high (L : Level) (hB : U.cover ≤ B) (A : ℕ+) :
    gram (higher A a) (raise L A) B ≤
      30*U.area*a.power + 2*(off (higher A a) (raise L A) B (4*U.area)).re := by
  rw [gram_eq _ _ hB le_rfl]
  exact add_le_add_left (Complex.re_le_norm _ |>.trans (zero_le (higher A a) _ _)) _

lemma low (L : Level) (hD : (shrink A U).cover ≤ D) (hs : s ∈ choices A) :
    2 * (off (lower A a) (stage L s) D (4*U.area/(extra L (scale s)).val)).re ≤
      gram (lower A a) (stage L s) D + 30*(shrink A U).area*a.power := by
  rw [gram_eq _ _ hD (window_le L hs U)]
  have h := (Complex.abs_re_le_norm _).trans (zero_le (lower A a) (stage L s) D)
  have he : (lower A a).power = a.power := rfl
  rw [he] at h
  linarith [(abs_le.mp h).1]

lemma weight_area (A : ℕ+) :
    (A.val:ℝ) * ∑ s ∈ choices A, weight A s * (30*(shrink A U).area*a.power) =
      30*U.area*a.power := by
  rw [←sum_mul,weight_one,one_mul,area]
  have hA : (A.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  field_simp

theorem scale_gram (L : Level) (hB : U.cover ≤ B) (hD : (shrink A U).cover ≤ D) :
    gram (higher A a) (raise L A) B ≤
      60*U.area*a.power + A.val * ∑ s ∈ choices A,
        weight A s * gram (lower A a) (stage L s) D := by
  apply (high a L hB A).trans
  rw [scale_off a L hB hD]
  simp only [←Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.re_sum]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s:=choices A) fun s hs =>
    mul_le_mul_of_nonneg_left (low a L hD hs) (weight_nn A s)) (Nat.cast_nonneg (α:=ℝ) A.val)
  simp only [mul_add,sum_add_distrib,weight_area] at h
  simp_rw [mul_left_comm (weight A _) 2,←mul_sum] at h
  linarith

end WattProduct.Index
end

/-! ### FiniteStable -/

/-! Intrinsic Gram norm with a diagonal reserve, independent of the auxiliary box. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
variable {L : Level} {s t : ℕ} {B W D : ℝ} {U V : Strip} {i j r l : Bool}
    {a : Batch U i} {b : Batch V j} {h : (s:ZMod L.k)*t=1}

open WattProduct.Index

lemma slab_le (h : B ≤ D) : slab B ⊆ slab D :=
  fun _ hx => ⟨hx.1.trans h,hx.2⟩

lemma space_le (L : Level) (i : Bool) (h : B ≤ D) :
    (flat L B).active i i ⊆ (flat L D).active i i := by
  intro x hx
  obtain ⟨hx,g,hg,hy⟩ := ((flat L B).mem_active.mp hx)
  exact (flat L D).mem_active.mpr ⟨hx,g,slab_le h hg,slab_le h hy⟩

lemma gram_stable (a : Batch U i) (L : Level) (hb : U.cover ≤ B) :
    gram a L U.cover = gram a L B := by
  rw [gram,gram,Room.corr_eq (packet L a le_rfl) a.regular,
    Room.corr_eq (packet L a hb) a.regular]
  congr 1
  refine sum_subset (space_le L i hb) ?_
  intro x hx hn
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun g => ?_
  by_cases hf : a.signal g = 0
  · simp [hf]
  have hh : a.signal (x.move g) = 0 := by
    by_contra he
    have h₁ := a.active hf
    have h₂ := a.active he
    exact hn ((flat L U.cover).mem_active.mpr
      ⟨((flat L B).mem_active.mp hx).1,g,⟨h₁.norm_le,h₁.2.1.1⟩,h₂.norm_le,h₂.2.1.1⟩)
  simp [hh]

def reserve (a : Batch U i) := 30*U.area*a.power
def total (a : Batch U i) (L : Level) := gram a L U.cover + reserve a

lemma reserve_nn (a : Batch U i) : 0 ≤ reserve a :=
  mul_nonneg (mul_nonneg (by norm_num) U.area_pos.le) a.nn
lemma total_nn (a : Batch U i) (L : Level) : 0 ≤ total a L := add_nonneg (gram_nn ..) (reserve_nn _)

lemma gram_le (a : Batch U i) (L : Level) (hb : U.cover ≤ B) :
    gram a L B ≤ total a L := by
  rw [total,gram_stable a L hb]
  exact le_add_of_nonneg_right (reserve_nn _)

end MovingPlane.Hecke
end

/-! ### FiniteCauchy -/

/-! A uniform bound on the two signed collections and a comparison on the diagonal. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
variable {L : Level} {s t : ℕ} {B W D : ℝ} {U V : Strip} {i j r l : Bool}
    {a : Batch U i} {b : Batch V j} {h : (s:ZMod L.k)*t=1}

open WattProduct.Index Filter

lemma reserve_le (a : Batch U i) (L : Level) : reserve a ≤ total a L :=
  le_add_of_nonneg_left (gram_nn ..)

lemma pair_bound (h : (s:ZMod L.k)*t=1) (a : Batch U i) (b : Batch V j) :
    ∀ᶠ W in atTop, |pair a b L s t W| ≤ 2 * (Real.sqrt (total a L) * Real.sqrt (total b L)) := by
  let B := max U.cover V.cover
  have ha : U.cover ≤ B := le_max_left ..
  have hb : V.cover ≤ B := le_max_right ..
  let E := room L s t h B
  have hp := into_room h a ha
  have hq := into_room h b hb
  have h₁ := Room.cauchy hp hq false true
  rw [internal_corr h B false i,internal_corr h B true j] at h₁
  have h₁' := h₁.trans (mul_le_mul (Real.sqrt_le_sqrt (gram_le a L ha))
    (Real.sqrt_le_sqrt (gram_le b L hb)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := floor_cs hp hq false true
  rw [internal_zero h B false a,internal_zero h B true b] at h₂
  have h₂' := h₂.trans (mul_le_mul
    (Real.sqrt_le_sqrt ((zero_le a L B).trans (reserve_le a L)))
    (Real.sqrt_le_sqrt ((zero_le b L B).trans (reserve_le b L)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  filter_upwards [eventually_ge_atTop (2*B^2)] with W hw
  have hh := congrArg Complex.re (decompose_pair h a b ha hb hw)
  simp only [Complex.add_re,Complex.conj_re] at hh
  have h₃ := abs_le.mp ((Complex.abs_re_le_norm _).trans h₁')
  have h₄ := abs_le.mp ((Complex.abs_re_le_norm _).trans h₂')
  unfold pair
  exact abs_le.mpr (by constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2,hh])

lemma pair_self (a : Batch U i) (L : Level) :
    ∀ᶠ W in atTop, pair a a L 1 1 W ≤ total a L ∧
      total a L ≤ pair a a L 1 1 W + 2*reserve a := by
  have hu : ((1:ℕ):ZMod L.k)*(1:ℕ)=1 := by simp
  filter_upwards [eventually_ge_atTop (2*U.cover^2)] with W hw
  have hh := decompose_pair hu a a le_rfl le_rfl hw
  have hr : (room L 1 1 hu U.cover).active false true = (flat L U.cover).active i i := by
    ext x
    rw [Room.mem_active,Room.mem_active]
    change (x ∈ channel L 1 ∧ _) ↔ _
    rw [channel_one]
    rfl
  have hc : (room L 1 1 hu U.cover).corr false true a.signal a.signal =
      (flat L U.cover).corr i i a.signal a.signal := by simp only [Room.corr,Room.orbit,hr]
  have hz : (room L 1 1 hu U.cover).slice false true 0 a.signal a.signal = zero a L U.cover := by
    simp only [Room.slice,Room.fibre,hr,zero]
  rw [hc,hz,corr_norm a L le_rfl] at hh
  have hh' := congrArg Complex.re hh
  simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at hh'
  have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (zero_le a L U.cover))
  unfold total gram pair reserve
  constructor <;> linarith only [hb.1,hb.2,hh']

end MovingPlane.Hecke
end

/-! ### FiniteScale -/

/-! Dilating a frequency packet and extracting its modes divisible by a prime. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

open WattProduct.Index
variable {U : Strip} {i : Bool} (A : ℕ+)

def stretch (U : Strip) : Strip where
  P := U.P*root A
  W := U.W*root A
  hp := mul_pos U.hp (root_pos A)
  hw := mul_pos U.hw (root_pos A)

lemma size (U : Strip) : (stretch A U).area = A.val*U.area := by
  simp only [Strip.area,stretch]
  rw [mul_mul_mul_comm,←sq,root_sq,mul_comm]

lemma stretch_good (h : 2*U.W ≤ U.P) : 2*(stretch A U).W ≤ (stretch A U).P := by
  simp only [stretch,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (root_pos A).le

lemma stock_iff (x : Row) :
    (stretch A U).stock i x ↔ U.stock i ((root A)⁻¹ • x) := by
  simp only [Strip.stock,stretch,lead_smul,side_smul,abs_div,abs_of_pos (root_pos A),
    inv_mul_eq_div,le_div_iff₀ (root_pos A),div_le_iff₀ (root_pos A),←mul_assoc]

def lengthen (F : Amplitude) : Amplitude := fun t x => F ((root A)⁻¹ • t) x

lemma lengthen_good {F : Amplitude} {K : ℝ} (h : U.Good i F K) :
    (stretch A U).Good i (lengthen A F) K := by
  refine ⟨h.meas.comp ((measurable_fst.const_smul (root A)⁻¹).prodMk measurable_snd),
    fun _ _ => h.bound ..,fun t x he => ?_⟩
  rw [stock_iff]
  exact h.active _ _ he

def grow (a : Batch U i) : Batch (stretch A U) i where
  S := a.S
  ν n := A.val*a.ν n
  F n := lengthen A (a.F n)
  K := a.K
  inj := (higher A a).inj
  good _ h := lengthen_good A (a.good _ h)

def drop (a : Batch U i) : Batch (shrink A U) i where
  S := a.S.filter (fun n => (A.val:ℤ) ∣ a.ν n)
  ν n := a.ν n / A.val
  F n := reduce A (a.F n)
  K := a.K
  inj := by
    intro m hm n hn he
    apply a.inj (mem_filter.mp hm).1 (mem_filter.mp hn).1
    rw [←Int.mul_ediv_cancel' (mem_filter.mp hm).2,
      ←Int.mul_ediv_cancel' (mem_filter.mp hn).2,show a.ν m/A.val = a.ν n/A.val from he]
  good _ h := reduce_good A (a.good _ (mem_filter.mp h).1)

lemma grow_power (a : Batch U i) : (grow A a).power = a.power := rfl

lemma drop_power (a : Batch U i) : (drop A a).power ≤ a.power :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

lemma grow_reserve (a : Batch U i) : reserve (grow A a) = A.val*reserve a := by
  rw [reserve,reserve,grow_power,size]
  ring

lemma root_mul (D : ℕ+) : root (A*D) = root A*root D := by
  simp only [root,PNat.mul_coe,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]

lemma lengthen_one (F : Amplitude) : lengthen 1 F = F := by
  funext t x
  simp [lengthen,root]

lemma reduce_lengthen (D : ℕ+) (F : Amplitude) :
    reduce A (lengthen (A*D) F) = lengthen D F := by
  funext t x
  simp only [reduce,lengthen,root_mul,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ (root_pos A).ne']

end MovingPlane.Hecke
end

/-! ### FiniteSlide -/

/-! A determinant-one change of variables between two smooth column integrals. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i j : Bool} {m n : ℤ} {w k s t : ℕ} (A : ℕ+)

def motion : Motion := ⟨(root A)⁻¹,0,0,root A,by simp [(root_pos A).ne']⟩

lemma motion_apply (y : Chart) : (motion A).move y =
    ((root A)⁻¹ • y.1,root A • y.2) := by simp [Motion.move,motion]

lemma motion_index (J : Column) (y : Chart) :
    J.index ((motion A).move y) = J.index y := by
  rw [Column.index,Column.index,←disc,Motion.disc_move]; rfl

lemma motion_delta (i : Bool) (c : ℝ) (y : Chart) :
    (A.val:ℝ) * delta i c ((motion A).move y) = delta i c y := by
  have ha := (root_pos A).ne'
  simp only [delta,motion_apply,lead_smul,←root_sq A]
  rw [←mul_div_assoc,show c*(root A*lead i y.2) = root A*(c*lead i y.2) by ring,
    show root A^2*((root A)⁻¹*lead i y.1) = root A * lead i y.1 by field_simp,
    mul_div_mul_left _ _ ha]

lemma motion_offset (i : Bool) (c : ℝ) (y : Chart) :
    offset i c ((motion A).move y) = A.val * offset i c y := by
  have ha := (root_pos A).ne'
  simp only [offset,motion_apply,lead_smul,←root_sq A]
  rw [show c*((root A)⁻¹*lead i y.1) = (c*lead i y.1)/root A by ring,
    div_div_eq_mul_div,←mul_div_assoc]
  ring

lemma lengthen_move (F : Amplitude) (x : Row) (z : ℝ) :
    lengthen A F (root A • x) z = F x z := by
  rw [lengthen,inv_smul_smul₀ (root_pos A).ne']

lemma reduce_move (F : Amplitude) (x : Row) (z : ℝ) :
    reduce A F ((root A)⁻¹ • x) z = F x z := by
  rw [reduce,smul_inv_smul₀ (root_pos A).ne']

lemma slide_smooth (J : Column) (i j : Bool) (m n : ℤ) (F H : Amplitude) (y : Chart) :
    J.smooth i j (A.val*m) n (lengthen A F) (reduce A H) ((motion A).move y) =
    J.smooth i j m (A.val*n) F H y := by
  rw [Column.smooth,Column.smooth,motion_index,motion_delta' A,motion_offset,motion_apply,
    lengthen_move,reduce_move,Int.cast_mul,Int.cast_natCast,mul_assoc (A.val:ℝ),mul_left_comm (n:ℝ)]
where
  motion_delta' (A : ℕ+) : -(↑(A.val*m:ℤ):ℝ) * delta i J.c ((motion A).move y) =
      -(m:ℝ)*delta i J.c y := by
    rw [Int.cast_mul,Int.cast_natCast,neg_mul,neg_mul (m:ℝ),mul_comm (A.val:ℝ),mul_assoc,
      motion_delta]

lemma arch_slide (k w : ℕ) (i j : Bool) (m n : ℤ) (F H : Amplitude) :
    arch k w i j m (A.val*n) F H =
    arch k w i j (A.val*m) n (lengthen A F) (reduce A H) := by
  rw [arch,arch,←(motion A).invariant ((col k w).smooth i j (A.val*m) n _ _)]
  simp_rw [slide_smooth]

end MovingPlane.Hecke
end

/-! ### FiniteArch -/

/-! Moving the row dilation to either side and changing the modulus by the same prime. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i j : Bool} {m n : ℤ} {w k s t : ℕ} (A : ℕ+)

lemma lengthen_mul (D : ℕ+) (F : Amplitude) :
    lengthen A (lengthen D F) = lengthen (A*D) F := by
  funext x z
  simp only [lengthen,smul_smul,root_mul,mul_inv_rev]

lemma lengthen_reduce (F : Amplitude) : reduce A (lengthen A F) = F := by
  funext x z
  exact lengthen_move A F x z

lemma arch_left (k w : ℕ) (i j : Bool) (m n : ℤ) (F H : Amplitude) :
    arch k w i j (A.val*m) (A.val*n) (lengthen A F) (lengthen A H) =
    arch k w i j ((A*A).val*m) n (lengthen (A*A) F) H := by
  rw [arch_slide A,lengthen_mul,lengthen_reduce,PNat.mul_coe,Nat.cast_mul,mul_assoc]

lemma arch_right (k w : ℕ) (i j : Bool) (m n : ℤ) (F H : Amplitude) :
    arch k w i j (A.val*m) (A.val*n) (lengthen A F) (lengthen A H) =
    arch k w i j m ((A*A).val*n) F (lengthen (A*A) H) := by
  rw [PNat.mul_coe,Nat.cast_mul,mul_assoc,arch_slide A k w i j m (A.val*n),reduce_lengthen]

theorem arch_reduce {e : ℕ} (hw : 0 < w) (hk : k ∣ A.val*w) (he : e ∣ w)
    (i j : Bool) (m n : ℤ) (F H : Amplitude) :
    arch k (A.val*w) i j (A.val*m) (A.val*n) F H =
      (A.val:ℂ)*arch e w i j m n (reduce A F) (reduce A H) := by
  have hh : (col k (A.val*w)).c = A.val*(col e w).c := by
    rw [col_c (Nat.mul_pos A.pos hw) hk,col_c hw he,Nat.cast_mul]
  rw [arch,arch,rescale_int A hh,Nat.cast_mul]
  have hA : (A.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have hW : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  field_simp

lemma arch_down (D : ℕ+) (hw : 0 < w) (hk : k ∣ w) (i j : Bool)
    (m n : ℤ) (F H : Amplitude) :
    arch k (A.val*w) i j ((A*D).val*m) ((A*D).val*n) (lengthen (A*D) F) (lengthen (A*D) H) =
      (A.val:ℂ)*arch k w i j (D.val*m) (D.val*n) (lengthen D F) (lengthen D H) := by
  rw [PNat.mul_coe,Nat.cast_mul,mul_assoc,mul_assoc,arch_reduce A hw
    (hk.trans (dvd_mul_left ..)) hk,reduce_lengthen,reduce_lengthen]

lemma arch_drop_right (D : ℕ+) (hw : 0 < w) (hk : k ∣ w) (i j : Bool)
    (m n : ℤ) (hn : (A.val:ℤ) ∣ n) (F H : Amplitude) :
    arch k (A.val*w) i j ((A*D).val*m) n (lengthen (A*D) F) H =
      (A.val:ℂ)*arch k w i j (D.val*m) (n/A.val) (lengthen D F) (reduce A H) := by
  rw [←reduce_lengthen A D F,←arch_reduce A hw (hk.trans (dvd_mul_left ..)) hk,
    Int.mul_ediv_cancel' hn,PNat.mul_coe,Nat.cast_mul,mul_assoc]

lemma arch_drop_left (D : ℕ+) (hw : 0 < w) (hk : k ∣ w) (i j : Bool)
    (m n : ℤ) (hm : (A.val:ℤ) ∣ m) (F H : Amplitude) :
    arch k (A.val*w) i j m ((A*D).val*n) F (lengthen (A*D) H) =
      (A.val:ℂ)*arch k w i j (m/A.val) (D.val*n) (reduce A F) (lengthen D H) := by
  rw [←reduce_lengthen A D H,←arch_reduce A hw (hk.trans (dvd_mul_left ..)) hk,
    Int.mul_ediv_cancel' hm,PNat.mul_coe,Nat.cast_mul,mul_assoc]

end MovingPlane.Hecke
end

/-! ### FiniteMirror -/

/-! Inversion of units exchanges the two residue orientations. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

variable {J : Column} {t : ℕ}

lemma tag_mirror (hr : J.R=1) (h : (s:ZMod J.k)*t=1) (m n : ℤ) :
    tag J t n m = tag J s m n := by
  have hi {s t : ℕ} (h : (s:ZMod J.k)*t=1) (x : (ZMod J.n)ˣ) (hx : x ∈ sel J t) :
      x⁻¹ ∈ sel J s := by
    have ht := (mem_filter.mp hx).2
    have he : J.proj x = (s:ZMod J.k) := by
      have ht' : IsUnit (t:ZMod J.k) := ⟨⟨t,s, (mul_comm ..).trans h,h⟩,rfl⟩
      apply ht'.mul_right_inj.mp
      rw [ht,mul_comm,h]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [←he,←map_mul,x.mul_inv,map_one]
  refine sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) (hi h) (hi ((mul_comm _ _).trans h))
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro x _
  simp only [Column.arithmetic,Column.top,hr,Nat.cast_one,ZMod.inv_one,one_mul,inv_inv,add_comm]

lemma norm_mirror (hw : 0 < w) (hk : k ∣ w) (hst : (s:ZMod k)*t=1) (m n : ℤ) :
    normK k w t n m = normK k w s m n := by
  unfold normK
  rw [col,dite_eq_left (show 0 < w ∧ k ∣ w from ⟨hw,hk⟩)]
  exact congrArg (· / (w:ℂ)) (tag_mirror rfl hst _ _)

end MovingPlane.Hecke
end

/-! ### FiniteRoles -/

/-! Two orientations of the arithmetic identity with positive dilation factors. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i j : Bool} {m n : ℤ} {w k s t : ℕ} (A : ℕ+)

variable (D : ℕ+) {j : ℕ}
lemma tag_plain (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (h : ¬A.val ∣ w) (m n : ℤ) :
    normK k w 1 ((A*D).val*m) ((A*D).val*n) =
      normK k w (A*D).val (((A*D)*(A*D)).val*m) n := by
  have he : (A*D).val=A.val^(j+1) := by rw [pow_succ',PNat.mul_coe,hd]
  rw [PNat.mul_coe (A*D),Nat.cast_mul,mul_assoc,he]
  exact tag_simple hw hk hp h (j+1) m n

lemma tag_double (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (m n : ℤ) :
    normK k (A.val*w) 1 ((A*D).val*m) ((A*D).val*n) =
      normK k (A.val*w) (A*D).val (((A*D)*(A*D)).val*m) n +
      normK k w 1 (D.val*m) (D.val*n) -
      if (A.val:ℤ) ∣ n then normK k w (A*D).val ((D*(A*D)).val*m) (n/A.val) else 0 := by
  have he : (A*D).val=A.val^(j+1) := by rw [pow_succ',PNat.mul_coe,hd]
  rw [PNat.mul_coe (A*D),Nat.cast_mul,mul_assoc,PNat.mul_coe D,Nat.cast_mul,mul_assoc,he,hd]
  exact tag_compound hw hk hp j m n

lemma comm_norm (hw : 0 < w) (hk : k ∣ w) (m n : ℤ) :
    normK k w 1 n m = normK k w 1 m n :=
  norm_mirror hw hk (by simp) _ _

lemma tag_both (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (ht : ((A*D).val:ZMod k)*t=1) (m n : ℤ) :
    normK k (A.val*w) 1 ((A*D).val*m) ((A*D).val*n) =
      normK k (A.val*w) t m (((A*D)*(A*D)).val*n) +
      normK k w 1 (D.val*m) (D.val*n) -
      if (A.val:ℤ) ∣ m then normK k w t (m/A.val) ((D*(A*D)).val*n) else 0 := by
  have hw' := Nat.mul_pos A.pos hw
  have hk' := hk.trans (dvd_mul_left w A.val)
  rw [norm_mirror hw' hk' ht,norm_mirror hw hk ht,comm_norm hw' hk',comm_norm hw hk]
  exact tag_double A D hp hd hw hk n m

end MovingPlane.Hecke
end

/-! ### FiniteEntries -/

/-! A complete local identity including the archimedean integrals. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

lemma item_plain (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (h : ¬A.val ∣ w) (m n : ℤ) (F H : Amplitude) :
    item k w 1 i b ((A*D).val*m) ((A*D).val*n) (lengthen (A*D) F) (lengthen (A*D) H) =
      item k w (A*D).val i b (((A*D)*(A*D)).val*m) n (lengthen ((A*D)*(A*D)) F) H := by
  rw [item,item,tag_plain A D hp hd hw hk h,arch_left]

lemma item_mirror (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (ht : ((A*D).val:ZMod k)*t=1) (h : ¬A.val ∣ w) (m n : ℤ) (F H : Amplitude) :
    item k w 1 i b ((A*D).val*m) ((A*D).val*n) (lengthen (A*D) F) (lengthen (A*D) H) =
      item k w t i b m (((A*D)*(A*D)).val*n) F (lengthen ((A*D)*(A*D)) H) := by
  rw [item,item,comm_norm hw hk,tag_plain A D hp hd hw hk h,norm_mirror hw hk ht,arch_right]

lemma item_left (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (m n : ℤ) (F H : Amplitude) :
    item k (A.val*w) 1 i b ((A*D).val*m) ((A*D).val*n) (lengthen (A*D) F) (lengthen (A*D) H) =
      item k (A.val*w) (A*D).val i b (((A*D)*(A*D)).val*m) n (lengthen ((A*D)*(A*D)) F) H +
      A.val * item k w 1 i b (D.val*m) (D.val*n) (lengthen D F) (lengthen D H) -
      if (A.val:ℤ) ∣ n then A.val * item k w (A*D).val i b
        ((D*(A*D)).val*m) (n/A.val) (lengthen (D*(A*D)) F) (reduce A H) else 0 := by
  unfold item
  rw [tag_double A D hp hd hw hk,sub_mul,add_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [arch_left]
    rw [arch_down A D hw hk,mul_left_comm]
  split
  next hn =>
    rw [arch_left, mul_assoc A D (A*D), arch_drop_right A (D*(A*D)) hw hk _ _ _ _ hn,
      mul_left_comm]
  rw [zero_mul]

lemma item_right (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (ht : ((A*D).val:ZMod k)*t=1) (m n : ℤ) (F H : Amplitude) :
    item k (A.val*w) 1 i b ((A*D).val*m) ((A*D).val*n) (lengthen (A*D) F) (lengthen (A*D) H) =
      item k (A.val*w) t i b m (((A*D)*(A*D)).val*n) F (lengthen ((A*D)*(A*D)) H) +
      A.val * item k w 1 i b (D.val*m) (D.val*n) (lengthen D F) (lengthen D H) -
      if (A.val:ℤ) ∣ m then A.val * item k w t i b
        (m/A.val) ((D*(A*D)).val*n) (reduce A F) (lengthen (D*(A*D)) H) else 0 := by
  unfold item
  rw [tag_both A D hp hd hw hk ht,sub_mul,add_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [arch_right]
    rw [arch_down A D hw hk,mul_left_comm]
  split
  next hm =>
    rw [arch_right, mul_assoc A D (A*D), arch_drop_left A (D*(A*D)) hw hk _ _ _ _ hm,
      mul_left_comm]
  rw [zero_mul]

end MovingPlane.Hecke
end

/-! ### FiniteSums -/

/-! Summing the local relation over the two frequency indices. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

variable {U : Strip} (a : Batch U i)

lemma plain_slices (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (ht : ((A*D).val:ZMod k)*t=1) (h : ¬A.val ∣ w) :
    slice (grow (A*D) a) (grow (A*D) a) k w 1 =
      slice (grow ((A*D)*(A*D)) a) a k w (A*D).val ∧
    slice (grow (A*D) a) (grow (A*D) a) k w 1 =
      slice a (grow ((A*D)*(A*D)) a) k w t := by
  constructor
  · exact sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
      item_plain A D hp hd hw hk h (a.ν m) (a.ν n) (a.F m) (a.F n)
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
    item_mirror A D hp hd hw hk ht h (a.ν m) (a.ν n) (a.F m) (a.F n)

lemma left_slices (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w) :
    slice (grow (A*D) a) (grow (A*D) a) k (A.val*w) 1 =
      slice (grow ((A*D)*(A*D)) a) a k (A.val*w) (A*D).val +
      A.val*slice (grow D a) (grow D a) k w 1 -
      A.val*slice (grow (D*(A*D)) a) (drop A a) k w (A*D).val := by
  simp only [slice,grow,drop,sum_filter,mul_sum,mul_ite,mul_zero,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
    item_left A D hp hd hw hk (a.ν m) (a.ν n) (a.F m) (a.F n)

lemma right_slices (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (hw : 0 < w) (hk : k ∣ w)
    (ht : ((A*D).val:ZMod k)*t=1) :
    slice (grow (A*D) a) (grow (A*D) a) k (A.val*w) 1 =
      slice a (grow ((A*D)*(A*D)) a) k (A.val*w) t +
      A.val*slice (grow D a) (grow D a) k w 1 -
      A.val*slice (drop A a) (grow (D*(A*D)) a) k w t := by
  simp only [slice,grow,drop,sum_filter,mul_sum,mul_ite,mul_zero,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [←sum_const_zero (s:=a.S),←sum_ite_irrel,←sum_sub_distrib]
  exact sum_congr rfl fun n _ =>
    item_right A D hp hd hw hk ht (a.ν m) (a.ν n) (a.F m) (a.F n)

end MovingPlane.Hecke
end

/-! ### FinitePieces -/

/-! Combining the two parts of the modulus sum at an unramified prime. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

variable {L : Level} {U : Strip} (a : Batch U i)

lemma split_prime (W : ℝ) (X Y Z T : ℕ → ℂ)
    (h₁ : ∀ v, 0 < v → ¬A.val ∣ v → X v = Y v)
    (h₂ : ∀ v, 0 < v → X (A.val*v) = Y (A.val*v) + A.val*Z v - A.val*T v) :
    ∑ v ∈ block W, X v = ∑ v ∈ block W, Y v +
      A.val*(∑ v ∈ block (W/A.val), Z v) - A.val*(∑ v ∈ block (W/A.val), T v) := by
  have hi : ∑ v ∈ block W, (X v-Y v) =
      A.val*(∑ v ∈ block (W/A.val), Z v) - A.val*(∑ v ∈ block (W/A.val), T v) := by
    rw [←sum_filter_of_ne (p:=fun v => A.val ∣ v)]
    · rw [filter_sum,mul_sum,mul_sum,←sum_sub_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [h₂ _ (mem_block.mp hv).1]
      ring
    intro v hv he
    exact by_contra fun h => he (sub_eq_zero.mpr (h₁ _ (mem_block.mp hv).1 h))
  rw [sum_sub_distrib] at hi
  linear_combination hi

theorem left_pieces (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (h : A.val.Coprime L.q)
    (ht : ((A*D).val:ZMod L.k)*t=1) (W : ℝ) :
    pieces (grow (A*D) a) (grow (A*D) a) L 1 W =
      pieces (grow ((A*D)*(A*D)) a) a L (A*D).val W +
      A.val*pieces (grow D a) (grow D a) L 1 (W/A.val) -
      A.val*pieces (grow (D*(A*D)) a) (drop A a) L (A*D).val (W/A.val) := by
  unfold pieces
  apply split_prime
  · intro v hv h₁
    exact (plain_slices A D a hp hd (Nat.mul_pos L.qp hv) (level_dvd L v) ht
      (fun hh => h₁ (h.dvd_of_dvd_mul_left hh))).1
  intro v hv
  rw [mul_left_comm L.q A.val]
  exact left_slices A D a hp hd (Nat.mul_pos L.qp hv) (level_dvd L v)

theorem right_pieces (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (h : A.val.Coprime L.q)
    (ht : ((A*D).val:ZMod L.k)*t=1) (W : ℝ) :
    pieces (grow (A*D) a) (grow (A*D) a) L 1 W =
      pieces a (grow ((A*D)*(A*D)) a) L t W +
      A.val*pieces (grow D a) (grow D a) L 1 (W/A.val) -
      A.val*pieces (drop A a) (grow (D*(A*D)) a) L t (W/A.val) := by
  unfold pieces
  apply split_prime
  · intro v hv h₁
    exact (plain_slices A D a hp hd (Nat.mul_pos L.qp hv) (level_dvd L v) ht
      (fun hh => h₁ (h.dvd_of_dvd_mul_left hh))).2
  intro v hv
  rw [mul_left_comm L.q A.val]
  exact right_slices A D a hp hd (Nat.mul_pos L.qp hv) (level_dvd L v) ht

end MovingPlane.Hecke
end

/-! ### FiniteRecurrence -/

/-! A positive prime-power recurrence at an unramified prime for arbitrary amplitudes. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

open Filter
variable {L : Level} {U : Strip} (a : Batch U i)

lemma inverse_label (h : A.val.Coprime L.q) (hd : D.val=A.val^j) :
    ∃ t : ℕ, ((A*D).val:ZMod L.k)*t=1 := by
  have : NeZero L.k := ⟨L.kp.ne'⟩
  have hc : (A*D).val.Coprime L.k := by
    rw [PNat.mul_coe,hd,←pow_succ']
    exact (h.pow_left _).coprime_dvd_right (L.div.trans (dvd_mul_right ..))
  exact ⟨(((A*D).val:ZMod L.k)⁻¹).val,by
    rw [ZMod.natCast_zmod_val,ZMod.coe_mul_inv_eq_one _ hc]⟩

theorem pair_step (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (h : A.val.Coprime L.q)
    (ht : ((A*D).val:ZMod L.k)*t=1) (W : ℝ) :
    pair (grow (A*D) a) (grow (A*D) a) L 1 1 W =
      pair (grow ((A*D)*(A*D)) a) a L (A*D).val t W +
      A.val*pair (grow D a) (grow D a) L 1 1 (W/A.val) -
      A.val*pair (grow (D*(A*D)) a) (drop A a) L (A*D).val t (W/A.val) := by
  have h₁ := congrArg Complex.re (left_pieces A D a hp hd h ht W)
  have h₂ := congrArg Complex.re (right_pieces A D a hp hd h ht W)
  simp only [Complex.add_re,Complex.sub_re,←Complex.ofReal_natCast,Complex.re_ofReal_mul] at h₁ h₂
  unfold pair
  linarith only [h₁,h₂]

lemma large_div (A : ℕ+) {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ x in atTop, P (x/A.val) :=
  (tendsto_id.atTop_div_const (Nat.cast_pos.mpr A.pos : (0:ℝ) < A.val)).eventually h

theorem total_step (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (h : A.val.Coprime L.q) :
    total (grow (A*D) a) L ≤ A.val*total (grow D a) L +
      2*reserve (grow (A*D) a) +
      2*(Real.sqrt (total (grow ((A*D)*(A*D)) a) L)*Real.sqrt (total a L)) +
      A.val*(2*(Real.sqrt (total (grow (D*(A*D)) a) L)*Real.sqrt (total (drop A a) L))) := by
  obtain ⟨t,ht⟩ := inverse_label A D h hd
  obtain ⟨W,hW,hX,hY,hZ⟩ := ((pair_self (grow (A*D) a) L).and
    ((large_div A (pair_self (grow D a) L)).and
      ((pair_bound ht (grow ((A*D)*(A*D)) a) a).and
        (large_div A (pair_bound ht (grow (D*(A*D)) a) (drop A a)))))).exists
  have h₁ := hW.2
  rw [pair_step A D a hp hd h ht W] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hX.1 (Nat.cast_nonneg (α:=ℝ) A.val)
  have h₃ := le_trans (le_abs_self _) hY
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hZ).1 (Nat.cast_nonneg (α:=ℝ) A.val)
  linarith only [h₁,h₂,h₃,h₄]

end MovingPlane.Hecke
end

/-! ### FiniteNormalize -/

/-! Area-normalized local growth and the one-prime correction. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

variable {L : Level} {U V : Strip} (a : Batch U i)

def gain (a : Batch U i) (L : Level) (A : ℕ+) := total (grow A a) L / A.val
def tax (a : Batch U i) (L : Level) (A : ℕ+) := (A.val:ℝ) * total (drop A a) L

lemma gain_nn (L : Level) : 0 ≤ gain a L A :=
  div_nonneg (total_nn ..) (Nat.cast_nonneg _)
lemma tax_nn (L : Level) : 0 ≤ tax a L A :=
  mul_nonneg (Nat.cast_nonneg _) (total_nn ..)

lemma gain_def (L : Level) : total (grow A a) L = A.val * gain a L A :=
  (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr A.pos.ne')).symm

lemma total_congr (L : Level) {b : Batch V i} (hs : a.signal = b.signal)
    (hr : reserve a = reserve b) : total a L = total b L := by
  unfold total
  rw [hr,gram_stable a L (le_max_left U.cover V.cover),
    gram_stable b L (le_max_right U.cover V.cover),gram,gram,hs]

lemma gain_one (L : Level) : gain a L 1 = total a L := by
  have hs : (grow 1 a).signal = a.signal := by
    funext g
    simp [Batch.signal,grow,lengthen_one]
  have hr : reserve (grow 1 a) = reserve a := by simp [grow_reserve]
  rw [gain,total_congr _ L hs hr,PNat.one_coe,Nat.cast_one,div_one]

lemma gain_root (L : Level) :
    Real.sqrt (total (grow (A*A) a) L) = A.val * Real.sqrt (gain a L (A*A)) := by
  rw [gain_def,PNat.mul_coe,Nat.cast_mul,←sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)]

lemma tax_root (L : Level) :
    Real.sqrt (total (grow (D*(A*D)) a) L) * Real.sqrt (total (drop A a) L) =
      D.val * (Real.sqrt (gain a L (D*(A*D))) * Real.sqrt (tax a L A)) := by
  rw [←Real.sqrt_mul (total_nn ..),←Real.sqrt_mul (gain_nn ..),gain_def,
    PNat.mul_coe,PNat.mul_coe,Nat.cast_mul,Nat.cast_mul,tax]
  rw [show (D.val:ℝ)*(A.val*D.val)*gain a L (D*(A*D))*total (drop A a) L =
    (D.val:ℝ)^2*(gain a L (D*(A*D))*((A.val:ℝ)*total (drop A a) L)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

theorem gain_step (hp : Nat.Prime A.val) (hd : D.val=A.val^j) (h : A.val.Coprime L.q) :
    gain a L (A*D) ≤ gain a L D + 2*reserve a +
      2*(Real.sqrt (gain a L ((A*D)*(A*D)))*Real.sqrt (total a L)) +
      2*(Real.sqrt (gain a L (D*(A*D)))*Real.sqrt (tax a L A)) := by
  have hh := total_step A D a hp hd h
  rw [gain_root,tax_root,grow_reserve,gain_def,gain_def] at hh
  rw [gain,div_le_iff₀ (Nat.cast_pos.mpr (A*D).pos)]
  rw [gain_def]
  simp only [PNat.mul_coe,Nat.cast_mul] at hh ⊢
  exact hh.trans_eq (by ring)

end MovingPlane.Hecke
end

/-! ### FiniteLadder -/

/-! A doubling recurrence removes arbitrary constants in bounds for large powers. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open Filter
open scoped Topology
variable {f : ℕ → ℝ} {T K R α : ℝ}

structure Ladder (f : ℕ → ℝ) (T : ℝ) : Prop where
  nn : ∀ n, 0 ≤ f n
  base : f 0 ≤ T
  step : ∀ n : ℕ, f (n+1) ≤ f n + 2*T +
    2*(Real.sqrt (f (2*(n+1)))*Real.sqrt T) +
    2*(Real.sqrt (f (n+(n+1)))*Real.sqrt T)

def Runs (f : ℕ → ℝ) (T R K : ℝ) :=
  ∀ n : ℕ, f n ≤ K*((n:ℝ)+1)^2*(R^n*T)

def Growth (f : ℕ → ℝ) (R : ℝ) :=
  ∀ r : ℝ, R < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C*r^n

lemma Ladder.tnn (h : Ladder f T) : 0 ≤ T := (h.nn 0).trans h.base

lemma root_run (h : Ladder f T) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hb : Runs f T R K) {j n : ℕ} (hjn : j ≤ 2*(n+1)) :
    Real.sqrt (f j)*Real.sqrt T ≤ Real.sqrt K*(2*(n:ℝ)+3)*(R^(n+1)*T) := by
  have ht := h.tnn
  have hr' := one_pos.trans_le hr
  have hj : (j:ℝ)+1 ≤ 2*(n:ℝ)+3 := by
    have hn : (j:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast hjn
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (h.nn _),Real.sq_sqrt ht,mul_pow,mul_pow,
    Real.sq_sqrt hk,mul_pow,←pow_mul,mul_comm (n+1)]
  refine (mul_le_mul_of_nonneg_right (hb j) ht).trans ?_
  rw [mul_assoc (K*_),mul_assoc (R^j),←sq]
  gcongr

lemma weak_root (hk : 64 ≤ K) : 2+4*Real.sqrt (K+1) ≤ K := by
  have hh : 0 ≤ K+1 := by linarith
  nlinarith only [hk,Real.sq_sqrt hh,sq_nonneg (Real.sqrt (K+1)-4)]

lemma improve_constant (h : Ladder f T) (hr : 1 ≤ R) (hk : 64 ≤ K)
    (hb : Runs f T R (K+1)) : Runs f T R K := by
  have ht := h.tnn
  have hr' := one_pos.trans_le hr
  have hk' : 1 ≤ K := by linarith
  have hh : 0 ≤ K+1 := by linarith
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow,mul_one,pow_zero,one_mul]
    exact h.base.trans (le_mul_of_one_le_left ht hk')
  | succ n ih =>
    rw [Nat.cast_succ]
    let Y := R^(n+1)*T
    have hy : 0 ≤ Y := by unfold Y; positivity
    have hy' : T ≤ Y := le_mul_of_one_le_left ht (one_le_pow₀ hr)
    have h₀ : f n ≤ K*((n:ℝ)+1)^2*Y := by
      exact ih.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hr (Nat.le_succ _)) ht) (by positivity))
    have h₁ := root_run h hr hh hb (n:=n) (j:=2*(n+1)) le_rfl
    have h₂ := root_run h hr hh hb (n:=n) (j:=n+(n+1)) (by omega)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (weak_root hk) (show 0 ≤ 2*(n:ℝ)+3 by positivity)) hy
    have h₄ : 0 ≤ (n:ℝ)*Y := by positivity
    unfold Y at *
    linarith only [h.step n,h₀,h₁,h₂,h₃,h₄,hy,hy']

end MovingPlane.Hecke
end

/-! ### FiniteUniform -/

/-! Uniform growth up to and including the limiting exponent. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open Filter
open scoped Topology
variable {f : ℕ → ℝ} {T K R α : ℝ}

lemma Ladder.lower (h : Ladder f T) (hr : 1 ≤ R) (n : ℕ)
    (hb : Runs f T R (64+n)) : Runs f T R 64 := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    apply ih
    rw [Nat.cast_succ,←add_assoc] at hb
    exact improve_constant h hr (le_add_of_nonneg_right (Nat.cast_nonneg _)) hb

lemma Ladder.finite (h : Ladder f T) (hr : 1 ≤ R) (_hK : 0 ≤ K)
    (hb : ∀ n, f n ≤ K*R^n) : Runs f T R 64 := by
  have ht := h.tnn
  rcases ht.eq_or_lt with hz|hp
  · intro n
    rw [←hz,mul_zero,mul_zero]
    induction n with
    | zero => exact h.base.trans_eq hz.symm
    | succ n ih =>
      have hs := h.step n
      rw [←hz,Real.sqrt_zero] at hs
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (K/T)
  have h₀ : K ≤ n*T := (div_le_iff₀ hp).mp hn.le
  have hr' := one_pos.trans_le hr
  apply h.lower hr n
  intro j
  have h₁ : (n:ℝ) ≤ (64+n)*((j:ℝ)+1)^2 := (le_add_of_nonneg_left (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_left (by positivity))))
  refine (hb j).trans ((mul_le_mul_of_nonneg_right (h₀.trans
    (mul_le_mul_of_nonneg_right h₁ ht)) (by positivity)).trans_eq ?_)
  ring

theorem Ladder.uniform (h : Ladder f T) (hr : 1 ≤ R) (hg : Growth f R) :
    Runs f T R 64 := by
  intro j
  have ht : Tendsto (fun r : ℝ => 64*((j:ℝ)+1)^2*(r^j*T)) (𝓝[>] R)
      (𝓝 (64*((j:ℝ)+1)^2*(R^j*T))) :=
    (show Continuous (fun r : ℝ => 64*((j:ℝ)+1)^2*(r^j*T)) by fun_prop).continuousWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hrr
  obtain ⟨K,hK,hb⟩ := hg r hrr
  exact h.finite (hr.trans (le_of_lt hrr)) hK hb j

end MovingPlane.Hecke
end

/-! ### FinitePowers -/

/-! A pointwise uniform prime-power estimate from an asymptotic growth exponent. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

variable {L : Level} {U : Strip} (a : Batch U i) {A : ℕ+} {α : ℝ}

def trail (a : Batch U i) (L : Level) (A : ℕ+) (j : ℕ) := gain a L (A^j)

lemma prime_ladder (hp : Nat.Prime A.val) (h : A.val.Coprime L.q) :
    Ladder (trail a L A) (total a L + tax a L A) := by
  have ht := total_nn a L
  have hx := tax_nn A a L
  have hh : total a L ≤ total a L + tax a L A := le_add_of_nonneg_right hx
  have hh' : tax a L A ≤ total a L + tax a L A := le_add_of_nonneg_left ht
  refine ⟨fun n => gain_nn ..,?_,?_⟩
  · rwa [trail,pow_zero,gain_one]
  intro n
  unfold trail
  rw [two_mul (n+1),pow_add A (n+1),pow_add A n (n+1),pow_succ']
  have h₀ := gain_step A (A^n) a hp (PNat.pow_coe ..) h
  refine h₀.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_)
  · exact mul_le_mul_of_nonneg_left ((reserve_le a L).trans hh) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh)
      (Real.sqrt_nonneg _)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh')
    (Real.sqrt_nonneg _)) (by norm_num)

theorem prime_power (hp : Nat.Prime A.val) (h : A.val.Coprime L.q) (hα : 0 ≤ α)
    (hg : Growth (trail a L A) ((A.val:ℝ)^α)) (j : ℕ) :
    gain a L (A^j) ≤ 64*((j:ℝ)+1)^2*((↑(A^j).val:ℝ)^α *
      (total a L + tax a L A)) := by
  have hp' : 1 ≤ (A.val:ℝ) := by exact_mod_cast A.pos
  have h₁ := (prime_ladder a hp h).uniform (Real.one_le_rpow hp' hα) hg j
  rw [PNat.pow_coe,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (j:ℝ),Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact h₁

end MovingPlane.Hecke
end

/-! ### FiniteSparse -/

/-! Pointwise square-root growth of energy from the sparse Weil bound. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

open WattEnergy
variable {L : Level} {U : Strip} {a : Batch U i} {M Z T : ℝ} {g : ℕ}

lemma grow_sparse (ha : a.Sparse g M) : (grow A a).Sparse (A.val*g) M := by
  intro m hm
  have hh := ha m hm
  refine ⟨hh.1,hh.2.1,?_⟩
  change Int.natAbs (A.val*a.ν m : ℤ) = _
  rw [Int.natAbs_mul,Int.natAbs_natCast,hh.2.2,mul_assoc]

lemma cost_sqrt (U : Strip) (L : Level) (g : ℕ) (hm : 0 ≤ M) :
    (stretch A U).cost L g M ≤ (1+M*Real.sqrt U.area)*Real.sqrt A.val := by
  have ha : 1 ≤ (A.val:ℝ) := by exact_mod_cast A.pos
  have hq : 1 ≤ (L.q:ℝ) := by exact_mod_cast L.qp
  have hp := one_pos.trans_le hq
  have ht : Real.sqrt (gfac L.q g) ≤ L.q :=
    Real.sqrt_le_iff.mpr ⟨hp.le,(Nat.cast_le.mpr (Nat.gcd_le_left _ L.qp)).trans
      (le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0))⟩
  rw [Strip.cost,add_mul,one_mul,size,Real.sqrt_mul (Nat.cast_nonneg _)]
  refine add_le_add (Real.one_le_sqrt.mpr ha) ((min_le_right ..).trans ?_)
  rw [div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm)
    (by positivity)).trans_eq (by ring)

def coarse (a : Batch U i) (M : ℝ) :=
  750*U.area*a.power*(1+M*Real.sqrt U.area)

lemma coarse_nn (a : Batch U i) (hm : 0 ≤ M) : 0 ≤ coarse a M := by
  have := U.area_pos
  have := a.nn
  unfold coarse
  positivity

lemma sparse_bound (ha : a.Sparse g M) (hg : 0 < g) (hm : 0 ≤ M)
    (hZ : (g:ℝ) ≤ Z) (hU : U.area ≤ Z)
    (ht : Allowance (4*(Z*A.val)) T) (L : Level) :
    gain a L A ≤ coarse a M * (T^4 * Real.sqrt A.val) := by
  have hs : (↑(A.val*g):ℝ) ≤ 4*(Z*A.val) := by
    rw [Nat.cast_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg _)).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg ((Nat.cast_nonneg _).trans hZ)
      (Nat.cast_nonneg _)) (by norm_num)
  have hu : 4*(stretch A U).area ≤ 4*(Z*A.val) := by
    rw [size,mul_comm (A.val:ℝ)]
    gcongr
  have ht' := ht.pos
  have hu' := U.area_pos
  have hb := a.nn
  have he := A.pos
  have hh := (grow_sparse A ha).sieve L 0 hm le_rfl ht (Nat.mul_pos he hg) hs hu
  have h₁ := pow_le_pow_right₀ ht.one (by decide : 3 ≤ 4)
  have h₂ := mul_le_mul_of_nonneg_left (cost_sqrt A U L (A.val*g) hm)
    (show 0 ≤ 720*(stretch A U).area*T^3*(grow A a).power from by
      have := (stretch A U).area_pos
      rw [grow_power]
      positivity)
  rw [gain,div_le_iff₀ (Nat.cast_pos.mpr A.pos),total,grow_reserve,gram,
    same_corr (L:=L) rfl 0]
  refine (add_le_add_left (hh.trans h₂) _).trans ?_
  rw [size,grow_power,coarse,reserve]
  have h₃ : 1 ≤ (1+M*Real.sqrt U.area)*Real.sqrt A.val := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (Real.one_le_sqrt.mpr (by exact_mod_cast A.pos))
  have h₄ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht.one (n:=4)) h₃
  have hf := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 30*(A.val:ℝ)*U.area*a.power)
  have hk := mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 720*(A.val:ℝ)*U.area*a.power*((1+M*Real.sqrt U.area)*Real.sqrt A.val))
  linarith only [hf,hk]

end MovingPlane.Hecke
end

/-! ### FiniteGrowth -/

/-! A uniform unramified prime-power estimate, losing a fourth root before squaring. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i b : Bool} {j w k t : ℕ} (A D : ℕ+)

open WattEnergy Filter
open scoped Topology
variable {L : Level} {U : Strip} {a : Batch U i} {M Z : ℝ} {g : ℕ}

lemma exponent (A : ℕ+) {r : ℝ} (hr : (A.val:ℝ)^((1:ℝ)/2) < r) :
    ∃ δ : ℝ, 0 < δ ∧ (A.val:ℝ)^δ * Real.sqrt A.val < r := by
  have hp : 0 < (A.val:ℝ) := Nat.cast_pos.mpr A.pos
  have hc : Continuous (fun x : ℝ => (A.val:ℝ)^x * Real.sqrt A.val) := by fun_prop
  have he : (A.val:ℝ)^(0:ℝ)*Real.sqrt A.val < r := by rwa [Real.rpow_zero,one_mul,Real.sqrt_eq_rpow]
  have hv := (hc.tendsto 0).eventually (gt_mem_nhds he)
  have hj : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hj.and (hv.filter_mono nhdsWithin_le_nhds)).exists

theorem sparse_growth (ha : a.Sparse g M) (hg : 0 < g) (hm : 0 ≤ M) (L : Level) :
    Growth (trail a L A) ((A.val:ℝ)^((1:ℝ)/2)) := by
  intro r hr
  obtain ⟨δ,hδ,h⟩ := exponent A hr
  obtain ⟨K,hK,hb⟩ := allowance_exists hδ
  let Z := max U.area g
  have hu : U.area ≤ Z := le_max_left ..
  have hz : (g:ℝ) ≤ Z := le_max_right ..
  have h₁ : 1 ≤ Z := (show 1 ≤ (g:ℝ) by exact_mod_cast hg).trans hz
  have hp := one_pos.trans_le h₁
  have ha' := coarse_nn a hm
  refine ⟨coarse a M * (K*Z^δ),by positivity,fun n => ?_⟩
  obtain ⟨T,ht,ht'⟩ := hb (Z*(A^n).val)
    (one_le_mul_of_one_le_of_one_le h₁ (by exact_mod_cast (A^n).pos))
  refine (sparse_bound (A^n) ha hg hm hz hu ht L).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h.le n) (by positivity))
  rw [ht',Real.mul_rpow hp.le (Nat.cast_nonneg _),PNat.pow_coe,Nat.cast_pow,
    ←Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (n:ℝ),Real.rpow_mul_natCast
      (Nat.cast_nonneg _),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (Nat.cast_nonneg _),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (Nat.cast_nonneg _),mul_pow]
  ring

theorem sparse_prime {A : ℕ+} (ha : a.Sparse g M) (hg : 0 < g) (hm : 0 ≤ M)
    (hp : Nat.Prime A.val) (h : A.val.Coprime L.q) (j : ℕ) :
    gain a L (A^j) ≤ 64*((j:ℝ)+1)^2*(Real.sqrt (A^j).val *
      (total a L + tax a L A)) := by
  rw [Real.sqrt_eq_rpow]
  exact prime_power a hp h (by norm_num) (sparse_growth A ha hg hm L) j

end MovingPlane.Hecke
end
