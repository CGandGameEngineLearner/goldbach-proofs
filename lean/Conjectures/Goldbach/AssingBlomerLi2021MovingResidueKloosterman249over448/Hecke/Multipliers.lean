import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Chart
-- SPDX-License-Identifier: Apache-2.0

/-! ### IndexCoset -/

/-! Partition the diagonal orbit by cosets of a smaller congruence subgroup. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

def coset (H : Level) (p : Motion) := {v : Motion | v*p⁻¹ ∈ H.straight}

lemma coset_eq (H : Level) (p v : Motion) :
    coset H v = coset H p ↔ v*p⁻¹ ∈ H.straight := by
  constructor
  · intro h
    have he : v ∈ coset H v := by simp [coset,H.straight_one]
    rwa [h] at he
  intro hv
  ext u
  change u*v⁻¹ ∈ H.straight ↔ u*p⁻¹ ∈ H.straight
  constructor
  · intro h
    simpa [mul_assoc] using Level.straight_mul h hv
  · intro h
    simpa [mul_assoc] using Level.straight_mul h (Level.straight_inv hv)

structure IndexBound (L H : Level) (D : ℝ) : Prop where
  sub : H.straight ⊆ L.straight
  rank : ∀ s : Finset Motion, (∀ p ∈ s, p ∈ L.straight) → ((s.image (coset H)).card:ℝ) ≤ D

def hits (L : Level) (B : ℝ) (k i : Bool) (g : Chart) :=
  ((flat L B).active k i).filter fun p => p.move g ∈ slab B

lemma mem_hits (hg : g ∈ slab B) :
    p ∈ hits L B k i g ↔ p ∈ L.straight ∧ p.move g ∈ slab B := by
  rw [hits,mem_filter,Room.mem_active]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,g,hg,h.2⟩,h.2⟩⟩

lemma orbit_hits (hf : Packet (flat L B) f) (k i : Bool) (g : Chart) :
    (flat L B).orbit k i f g = ∑ p ∈ hits L B k i g, f (p.move g) :=
  (sum_filter_of_ne fun _ _ h => by_contra fun he => h (hf.outside _ he)).symm

def fiber (H : Level) (s : Finset Motion) (w : Set Motion) :=
  s.filter fun u => coset H u = w

lemma orbit_fiber (h : IndexBound L H D) (hf : Packet (flat H B) f)
    (hg : g ∈ slab B) (hp : p ∈ hits L B k i g) :
    (flat H B).orbit i i f (p.move g) =
      ∑ u ∈ fiber H (hits L B k i g) (coset H p), f (u.move g) := by
  rw [orbit_hits hf]
  obtain ⟨hp,hp'⟩ := (mem_hits hg).mp hp
  apply sum_nbij' (fun u => u*p) (fun u => u*p⁻¹)
  · intro u hu
    obtain ⟨hu,hy⟩ := (mem_hits hp').mp hu
    rw [fiber,mem_filter,mem_hits hg,coset_eq,mul_inv_cancel_right,Motion.move_mul]
    exact ⟨⟨Level.straight_mul (h.sub hu) hp,hy⟩,hu⟩
  · intro u hu
    rw [fiber,mem_filter,mem_hits hg,coset_eq] at hu
    rw [mem_hits hp',Motion.move_mul,Motion.inv_move]
    exact ⟨hu.2,hu.1.2⟩
  · intro u _; simp
  · intro u _; simp
  · intro u _; rw [Motion.move_mul]

end WattProduct.Index
end

/-! ### IndexResidues -/

/-! The lower row gives a projective class modulo the relative level. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

open Motion

def raise (L : Level) (A : ℕ+) : Level :=
  ⟨L.k,L.r,L.s*A.val,L.kp,L.rp,Nat.mul_pos L.sp A.pos,L.div⟩

lemma raise_q (L : Level) (A : ℕ+) : (raise L A).q = L.q * A.val :=
  (mul_assoc ..).symm

lemma raise_sub (L : Level) (A : ℕ+) : (raise L A).straight ⊆ L.straight := by
  rintro p ⟨a,b,c,d,h,hc,ha,hd⟩
  refine ⟨a,b,c,d,h,?_,ha,hd⟩
  rw [raise_q,Nat.cast_mul] at hc
  exact dvd_trans (dvd_mul_right ..) hc

lemma raise_mem (hp : p ∈ L.straight) (A : ℕ+) (h : ((raise L A).q:ℤ) ∣ ⌊p.c⌋) :
    p ∈ (raise L A).straight := by
  obtain ⟨a,b,c,d,hp,_,ha,hd⟩ := hp
  rw [((Level.straight_coord ..).mp hp).2.2.1,Int.floor_intCast] at h
  exact ⟨a,b,c,d,hp,h,ha,hd⟩

def first (L : Level) (p : Motion) := ⌊p.c⌋/(L.q:ℤ)
def last (p : Motion) := ⌊p.d⌋

lemma bottom (hp : p ∈ L.straight) :
    p.c = (L.q:ℝ)*(first L p:ℝ) ∧ p.d = (last p:ℝ) := by
  obtain ⟨a,b,c,d,hp,hc,_,_⟩ := hp
  obtain ⟨_,_,he,hf⟩ := (Level.straight_coord ..).mp hp
  rw [last,first,he,hf,Int.floor_intCast,Int.floor_intCast]
  exact ⟨by exact_mod_cast (Int.mul_ediv_cancel' hc).symm,rfl⟩

lemma primitive (hp : p ∈ L.straight) :
    ∃ a b : ℤ, a * last p + b * first L p = 1 := by
  obtain ⟨a,b,c,d,hp,hc,_,_⟩ := hp
  obtain ⟨_,_,he,hf⟩ := (Level.straight_coord ..).mp hp
  refine ⟨a,-b*(L.q:ℤ),?_⟩
  rw [last,first,he,hf,Int.floor_intCast,Int.floor_intCast,mul_assoc,
    Int.mul_ediv_cancel' hc,neg_mul,←sub_eq_add_neg]
  exact Level.straight_det hp

def code (L : Level) (A : ℕ+) (p : Motion) (x : (ZMod A)ˣ) : ZMod A × ZMod A :=
  ((first L p:ZMod A) * (x:ZMod A), (last p:ZMod A)*(x:ZMod A))

lemma code_inj (hp : p ∈ L.straight) (A : ℕ+) : Function.Injective (code L A p) := by
  obtain ⟨a,b,he⟩ := primitive hp
  have hr : (a:ZMod A)*last p + (b:ZMod A)*first L p = 1 := by
    rw [←Int.cast_mul,←Int.cast_mul,←Int.cast_add,he,Int.cast_one]
  intro x y hx
  obtain ⟨hx,hy⟩ := Prod.mk.inj hx
  apply Units.ext
  calc
    _ = (a:ZMod A)*(last p*(x:ZMod A)) + b*(first L p*(x:ZMod A)) := by
      rw [←mul_assoc,←mul_assoc,←add_mul,hr,one_mul]
    _ = _ := by rw [hx,hy,←mul_assoc,←mul_assoc,←add_mul,hr,one_mul]

lemma code_coset (hp : p ∈ L.straight) (hv : v ∈ L.straight)
    {A : ℕ+} {x y : (ZMod A)ˣ} (he : code L A p x = code L A v y) :
    coset (raise L A) p = coset (raise L A) v := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  let z := first L p * last v - last p * first L v
  have hz : (A.val:ℤ) ∣ z := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply x.isUnit.mul_right_cancel
    rw [zero_mul]
    dsimp only [z]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_mul,
      mul_right_comm (first L p:ZMod A),mul_right_comm (last p:ZMod A),hx,hy]
    ring
  rw [coset_eq]
  refine raise_mem (Level.straight_mul hp (Level.straight_inv hv)) A ?_
  have hc : (p*v⁻¹).c = ((L.q:ℤ)*z:ℤ) := by
    rw [mul_c,inv_a,inv_c,(bottom hp).1,(bottom hp).2,(bottom hv).1,(bottom hv).2]
    unfold z; push_cast; ring
  rw [hc,Int.floor_intCast,raise_q,Nat.cast_mul]
  exact mul_dvd_mul_left _ hz

end WattProduct.Index
end

/-! ### IndexMass -/

/-! An index bound for the diagonal energy, before integration. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

def transfer (H : Level) (B : ℝ) (i : Bool) (f : Chart → ℂ) (g : Chart) :=
  f g * conj ((flat H B).orbit i i f g)

lemma transfer_packet (hf : Packet (flat L B) f) (H : Level) (i : Bool) :
    Packet (flat L B) (transfer H B i f) :=
  hf.mul ((flat H B).regular_orbit i i hf.toRegular).star

lemma coset_total (H : Level) (s : Finset Motion) (F : Motion → ℂ) :
    (∑ v ∈ s.image (coset H), ∑ u ∈ fiber H s v, F u) = ∑ u ∈ s, F u :=
  sum_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem (coset H) hu) F

lemma transfer_eq (h : IndexBound L H D) (hf : Packet (flat L B) f)
    (hg : g ∈ slab B) (k i : Bool) :
    ((flat L B).orbit k i (transfer H B i f) g).re =
      ∑ w ∈ (hits L B k i g).image (coset H),
        ‖∑ p ∈ fiber H (hits L B k i g) w, f (p.move g)‖^2 := by
  have hf' : Packet (flat H B) f := ⟨hf.toRegular,hf.outside⟩
  rw [orbit_hits (transfer_packet hf H i),←coset_total H (hits L B k i g),Complex.re_sum]
  refine sum_congr rfl fun w _ => ?_
  let I := fiber H (hits L B k i g) w
  let z := ∑ u ∈ I, f (u.move g)
  have he (p : Motion) (hp : p ∈ I) :
      transfer H B i f (p.move g) = f (p.move g) * conj z := by
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [transfer,orbit_fiber h hf' hg hp,hp']
  rw [sum_congr rfl he,←sum_mul]
  change (z * conj z).re = ‖z‖^2
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

lemma transfer_bound (h : IndexBound L H D) (hf : Packet (flat L B) f)
    (hg : g ∈ slab B) (k i : Bool) :
    ‖(flat L B).orbit k i f g‖^2 ≤
      D * ((flat L B).orbit k i (transfer H B i f) g).re := by
  rw [transfer_eq h hf hg,orbit_hits hf,←coset_total H (hits L B k i g)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  exact h.rank _ fun p hp => ((mem_hits hg).mp hp).1

def part (L H : Level) (B : ℝ) (k i : Bool) (f : Chart → ℂ) (g : Chart) :=
  ((flat L B).share k g * (flat L B).orbit k i (transfer H B i f) g).re

lemma part_int (hf : Packet (flat L B) f) (H : Level) (k i : Bool) :
    Integrable (part L H B k i f) :=
  (((flat L B).packet_share k).mul ((flat L B).regular_orbit k i
    (transfer_packet hf H i).toRegular)).int.re

lemma energy_le (h : IndexBound L H D) (hf : Packet (flat L B) f)
    (k i : Bool) (g : Chart) :
    (flat L B).energy k i f g ≤ D * part L H B k i f g := by
  rw [Room.energy,Room.pair_norm,←sq,part,Room.share,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_left_comm D]
  by_cases hg : g ∈ slab B
  · exact mul_le_mul_of_nonneg_left (transfer_bound h hf hg k i) (Room.weight_nn ..)
  rw [Room.weight,Set.indicator_of_notMem (show g ∉ (flat L B).box from hg)]
  simp

end WattProduct.Index
end

/-! ### IndexCompare -/

/-! Comparison of Gram norms under restriction to a congruence subgroup. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

lemma refold (hf : Packet (flat L B) f) (H : Level) (i : Bool) :
    (∑ k : Bool, ∫ g, (flat L B).share k g *
      (flat L B).orbit k i (transfer H B i f) g) = (flat H B).corr i i f f := by
  simp_rw [Room.reverse ((flat L B).packet_share _) (transfer_packet hf H i)]
  rw [←integral_finsetSum _ fun k _ =>
    ((transfer_packet hf H i).mul ((flat L B).regular_orbit i k
      ((flat L B).packet_share k).toRegular)).int]
  unfold Room.corr
  apply integral_congr_ae
  refine .of_forall fun g => ?_
  dsimp only
  rw [←mul_sum]
  by_cases hg : g ∈ (flat L B).box
  · rw [(flat L B).share_total i hg,mul_one]
    rfl
  rw [(transfer_packet hf H i).outside g hg,zero_mul,hf.outside g hg,zero_mul]

lemma part_total (hf : Packet (flat L B) f) (H : Level) (i : Bool) :
    (∑ k : Bool, ∫ g, part L H B k i f g) = ((flat H B).corr i i f f).re := by
  rw [←refold hf,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  exact integral_re ((((flat L B).packet_share k).mul ((flat L B).regular_orbit k i
    (transfer_packet hf H i).toRegular)).int)

/-- The mass at a level is controlled by that at a higher level
    times the cardinality of a system of right cosets. -/
theorem comparison (h : IndexBound L H D) (hf : Packet (flat L B) f) (i : Bool) :
    ‖(flat L B).corr i i f f‖ ≤ D * ‖(flat H B).corr i i f f‖ := by
  have hd : 0 ≤ D := by
    simpa only [image_empty,card_empty,Nat.cast_zero] using h.rank ∅ (by simp)
  rw [Room.diagonal hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hd)
  rw [←part_total hf,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←integral_const_mul]
  exact integral_mono (Room.energy_int hf k i) ((part_int hf H k i).const_mul D)
    (energy_le h hf k i)

end WattProduct.Index
end

/-! ### IndexRaise -/

/-! A relative-level bound uniform in both the level and the multiplier. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

open WattEnergy

lemma count (L : Level) (A : ℕ+) (s : Finset Motion) (hs : ∀ p ∈ s, p ∈ L.straight) :
    (s.image (coset (raise L A))).card * A.val.totient ≤ A.val * A.val := by
  let R := s.image (coset (raise L A))
  have hr (w : R) : ∃ p ∈ s, coset (raise L A) p = w.val := mem_image.mp w.property
  choose p hp he using hr
  let f := fun z : R × (ZMod A)ˣ => code L A (p z.1) z.2
  have hin : Function.Injective f := by
    rintro ⟨w,x⟩ ⟨w',x'⟩ hh
    have hww : w = w' := Subtype.ext <|
      (he w).symm.trans ((code_coset (hs _ (hp w)) (hs _ (hp w')) hh).trans (he w'))
    subst w'
    have hxx := code_inj (hs _ (hp w)) A hh
    exact Prod.ext rfl hxx
  have h := Fintype.card_le_of_injective f hin
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card_units_eq_totient,ZMod.card,
    Fintype.card_coe] at h
  exact h

lemma totient_large (A : ℕ+) :
    A.val ≤ A.val.divisors.card * A.val.totient := by
  calc
    _ = ∑ d ∈ A.val.divisors, d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _d ∈ A.val.divisors, A.val.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr A.pos)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem raise_bound (L : Level) (A : ℕ+) :
    IndexBound L (raise L A) ((A.val:ℝ)*tau A) := by
  refine ⟨raise_sub ..,fun s hs => ?_⟩
  have h := (count L A s hs).trans (Nat.mul_le_mul_left _ (totient_large A))
  rw [←mul_assoc] at h
  unfold tau
  exact_mod_cast le_of_mul_le_mul_right h (Nat.totient_pos.mpr A.pos)

theorem raise_corr (hf : Packet (flat L B) f) (i : Bool) (A : ℕ+) :
    ‖(flat L B).corr i i f f‖ ≤ (A.val:ℝ)*tau A * ‖(flat (raise L A) B).corr i i f f‖ :=
  comparison (raise_bound L A) hf i

end WattProduct.Index
end

/-! ### IndexStrip -/

/-! Rescaling both row variables and the frequencies of a batch. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {U : Strip} (A : ℕ+)

def root := Real.sqrt A.val
lemma root_pos : 0 < root A := Real.sqrt_pos.mpr (Nat.cast_pos.mpr A.pos)
lemma root_sq : root A ^ 2 = (A.val:ℝ) := Real.sq_sqrt (by positivity)

def shrink (U : Strip) : Strip where
  P := U.P/root A
  W := U.W/root A
  hp := div_pos U.hp (root_pos A)
  hw := div_pos U.hw (root_pos A)

lemma area (U : Strip) : (shrink A U).area = U.area / A.val := by
  simp only [Strip.area,shrink,div_mul_div_comm,←sq,root_sq]

lemma lead_smul (c : ℝ) (x : Row) : lead i (c • x) = c*lead i x := by cases i <;> rfl
lemma side_smul (c : ℝ) (x : Row) : side i (c • x) = c*side i x := by cases i <;> rfl

lemma stock_iff (x : Row) :
    (shrink A U).stock i x ↔ U.stock i (root A • x) := by
  simp only [Strip.stock,shrink,lead_smul,side_smul,abs_mul,abs_of_pos (root_pos A),
    ←mul_div_assoc,div_le_iff₀ (root_pos A),le_div_iff₀ (root_pos A),mul_comm (root A)]

def reduce (F : Amplitude) : Amplitude := fun t x => F (root A • t) x

lemma reduce_good {F : Amplitude} {K : ℝ} (h : U.Good i F K) :
    (shrink A U).Good i (reduce A F) K := by
  refine ⟨h.meas.comp ((measurable_fst.const_smul (root A)).prodMk measurable_snd),
    fun _ _ => h.bound ..,fun t x he => ?_⟩
  rw [stock_iff]
  exact h.active _ _ he

def lower (a : Batch U i) : Batch (shrink A U) i where
  S := a.S
  ν := a.ν
  F n := reduce A (a.F n)
  K := a.K
  inj := a.inj
  good _ h := reduce_good A (a.good _ h)

def higher (a : Batch U i) : Batch U i where
  S := a.S
  ν n := A.val*a.ν n
  F := a.F
  K := a.K
  inj := fun _ hx _ hy he => a.inj hx hy (mul_left_cancel₀ (Int.natCast_ne_zero.mpr A.pos.ne') he)
  good := a.good

end WattProduct.Index
end

/-! ### IndexPhase -/

/-! Exact phase and Jacobian for the rescaled smooth integral. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable (A : ℕ+) {J G : Column}
lemma rescale_index (he : G.c = A.val * J.c) (y : Chart) :
    G.index (root A • y) = J.index y := by
  have h : wedge (root A • y.1) (root A • y.2) = A.val * wedge y.1 y.2 := by
    simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,←root_sq A]
    ring
  rw [Column.index,Prod.smul_fst,Prod.smul_snd,h,he,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr A.pos.ne' : (A.val:ℝ) ≠ 0)]
  rfl

lemma rescale_lead (w x y : ℝ) :
    (A.val:ℝ)*(root A*x/(A.val*w*(root A*y))) = x/(w*y) := by
  rw [←mul_div_assoc,show (A.val:ℝ)*w*(root A*y) = (A.val*root A)*(w*y) by ring,
    ←mul_assoc,mul_div_mul_left]
  exact (mul_pos (Nat.cast_pos.mpr A.pos) (root_pos A)).ne'

lemma rescale_smooth (he : G.c = A.val * J.c) (m n : ℤ) (F H : Amplitude) (y : Chart) :
    G.smooth i k (A.val*m) (A.val*n) F H (root A • y) =
    J.smooth i k m n (reduce A F) (reduce A H) y := by
  simp only [Column.smooth,rescale_index A he,reduce,Prod.smul_fst,Prod.smul_snd,
    delta,offset,he,lead_smul,Int.cast_mul,Int.cast_natCast]
  rw [neg_mul, mul_comm (A.val:ℝ) (m:ℝ), mul_comm (A.val:ℝ) (n:ℝ), mul_assoc (m:ℝ),
    mul_assoc (n:ℝ),rescale_lead,rescale_lead,neg_mul]

lemma rescale_int (he : G.c = A.val * J.c) (m n : ℤ) (F H : Amplitude) :
    (∫ y, G.smooth i k (A.val*m) (A.val*n) F H y) =
    (A.val:ℂ)^2 * ∫ y, J.smooth i k m n (reduce A F) (reduce A H) y := by
  have : (volume : Measure Chart).IsAddHaarMeasure := by
    have : (volume : Measure Row).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure Row) (volume : Measure Row)
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure Chart)
    (G.smooth i k (A.val*m) (A.val*n) F H) (root A) (hR:=(root_pos A).le)
  have hd : Module.finrank ℝ Chart = 2 * 2 := by
    simp [Chart,Row,Module.finrank_prod]
  simp only [rescale_smooth A he,hd,pow_mul,root_sq,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast] at hh
  rw [hh,mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr A.pos.ne'))]

end WattProduct.Index
end

/-! ### IndexWeights -/

/-! The probability weights on squarefree extra level divisors. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {A : ℕ+} {s : Finset ℕ} {n : ℕ}

def choices (A : ℕ+) := A.val.primeFactors.powerset
def scale (s : Finset ℕ) : ℕ+ := ⟨max 1 (∏ p ∈ s, p),one_pos.trans_le (le_max_left ..)⟩
def weight (A : ℕ+) (s : Finset ℕ) :=
  (∏ p ∈ s, (p:ℝ)⁻¹) * (∏ p ∈ A.val.primeFactors \ s, (1-(p:ℝ)⁻¹))

lemma choice_prime (hs : s ∈ choices A) : ∀ p ∈ s, Nat.Prime p :=
  fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)

lemma scale_eq (hs : s ∈ choices A) : (scale s).val = ∏ p ∈ s, p :=
  max_eq_right (show 0 < ∏ p ∈ s, p from prod_pos fun p hp => (choice_prime hs p hp).pos)

lemma scale_dvd (hs : s ∈ choices A) : (scale s).val ∣ A.val := by
  rw [scale_eq hs]
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)) (Nat.prod_primeFactors_dvd _)

lemma scale_iff (hs : s ∈ choices A) (hn : 0 < n) :
    (scale s).val ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  rw [scale_eq hs]
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) h,fun h => ?_⟩
  have h' : s ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨choice_prime hs p hp,h p hp,hn.ne'⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ h') (Nat.prod_primeFactors_dvd _)

lemma choices_le (A : ℕ+) : (choices A).card ≤ A.val.divisors.card := by
  refine card_le_card_of_injOn (fun s => (scale s).val) (fun s hs =>
    Nat.mem_divisors.mpr ⟨scale_dvd hs,A.pos.ne'⟩) ?_
  intro s hs t ht he
  change (scale s).val = (scale t).val at he
  rw [scale_eq hs,scale_eq ht] at he
  rw [←Nat.primeFactors_prod (choice_prime hs),he,Nat.primeFactors_prod (choice_prime ht)]

lemma piece_unit {p : ℕ} (hp : p ∈ A.val.primeFactors) :
    1-(p:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast
    (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp))),sub_le_self _ (by positivity)⟩

lemma weight_nn (A : ℕ+) (s : Finset ℕ) : 0 ≤ weight A s :=
  mul_nonneg (prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun _ hp => (piece_unit (A:=A) (mem_sdiff.mp hp).1).1)

lemma weight_le (hs : s ∈ choices A) :
    weight A s * (scale s).val ≤ 1 := by
  have hp : (0:ℝ) < (scale s).val := Nat.cast_pos.mpr (scale s).pos
  have he : (∏ p ∈ s, (p:ℝ)⁻¹) = ((scale s).val:ℝ)⁻¹ := by
    rw [scale_eq hs,Nat.cast_prod,prod_inv_distrib]
  rw [weight,he,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul]
  exact Finset.prod_le_one₀ (fun p hp => (piece_unit (A:=A) (mem_sdiff.mp hp).1).1)
    (fun p hp => (piece_unit (A:=A) (mem_sdiff.mp hp).1).2)

def allowance (A : ℕ+) (n : ℕ) :=
  ∑ s ∈ choices A, if (scale s).val ∣ n then weight A s else 0

lemma allowance_prod (A : ℕ+) (hn : 0 < n) :
    allowance A n =
      ∏ p ∈ A.val.primeFactors, ((if p ∣ n then (p:ℝ)⁻¹ else 0)+(1-(p:ℝ)⁻¹)) := by
  rw [prod_add]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_ite_zero,ite_mul,zero_mul,weight,if_congr (scale_iff (A:=A) hs hn) rfl rfl]

end WattProduct.Index
end

/-! ### IndexTotient -/

/-! The relative totient is the mean of the squarefree divisibility filters. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {A : ℕ+} {n : ℕ}

lemma allowance_factors (A : ℕ+) (hn : 0 < n) :
    allowance A n = ∏ p ∈ ((A.val*n).primeFactors \ n.primeFactors), (1-(p:ℝ)⁻¹) := by
  have he : (A.val*n).primeFactors \ n.primeFactors =
      A.val.primeFactors.filter (fun p => ¬ p ∣ n) := by
    rw [Nat.primeFactors_mul A.pos.ne' hn.ne']
    ext p
    simp only [mem_sdiff,mem_union,mem_filter,Nat.mem_primeFactors]
    have hne := hn.ne'
    tauto
  rw [he,prod_filter,allowance_prod A hn]
  refine prod_congr rfl fun p hp => ?_
  by_cases h : p ∣ n <;> simp [h]

lemma totient_real (n : ℕ) :
    (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa using h

lemma lift_totient (A : ℕ+) (hn : 0 < n) :
    ((A.val*n).totient:ℝ) = A.val * allowance A n * (n.totient:ℝ) := by
  have hs : n.primeFactors ⊆ (A.val*n).primeFactors := by
    rw [Nat.primeFactors_mul A.pos.ne' hn.ne']
    exact subset_union_right
  rw [totient_real,totient_real,allowance_factors _ hn,Nat.cast_mul,
    ← prod_sdiff (f:=fun p : ℕ => 1-(p:ℝ)⁻¹) hs]
  ring

lemma weight_one (A : ℕ+) : ∑ s ∈ choices A, weight A s = 1 := by
  have he : (A.val*A.val).primeFactors = A.val.primeFactors := by
    rw [Nat.primeFactors_mul A.pos.ne' A.pos.ne',union_idempotent]
  calc
    _ = allowance A A.val := sum_congr rfl fun s hs => (ite_eq_left (scale_dvd hs)).symm
    _ = 1 := by
      rw [allowance_factors A A.pos,he,sdiff_self]
      exact prod_empty

end WattProduct.Index
end

/-! ### IndexMap -/

/-! Pushing the uniform distribution of units to a divisor modulus. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {w a n : ℕ} [NeZero w] [NeZero n]

lemma uniform_units (hd : w ∣ n) (f : (ZMod w)ˣ → ℂ) :
    (w.totient:ℂ) * ∑ x : (ZMod n)ˣ, f (ZMod.unitsMap hd x) =
    (n.totient:ℂ) * ∑ y : (ZMod w)ˣ, f y := by
  let u := ZMod.unitsMap hd
  have he (y : (ZMod w)ˣ) : ∑ x, f (y * u x) = ∑ x, f (u x) := by
    obtain ⟨z,rfl⟩ := ZMod.unitsMap_surjective hd y
    have hh : ∑ x, f (u (z*x)) = ∑ x, f (u x) :=
      Equiv.sum_comp (Equiv.mulLeft z) (fun x => f (u x))
    simp only [map_mul] at hh
    exact hh
  have hg (x : (ZMod n)ˣ) : ∑ y, f (y * u x) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.mulRight (u x)) f
  have hh := sum_comm (s:=univ) (t:=univ) (f:=fun y x => f (y * u x))
  simp only [he,hg,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul] at hh
  exact hh

lemma transport_osc (A : ℕ+) [NeZero (A.val*w)] (z : ZMod (A.val*w)) :
    ZMod.stdAddChar ((A.val:ZMod (A.val*w))*z) =
    ZMod.stdAddChar (ZMod.castHom (dvd_mul_left w A.val) (ZMod w) z) := by
  have hA : (A.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have he : (↑((A.val:ℤ)*z.val):ℝ)/(↑(A.val*w):ℝ) = (↑(z.val:ℤ):ℝ)/w := by
    push_cast
    rw [mul_div_mul_left _ _ hA]
  have hu := congrArg osc he
  rw [osc_mod,osc_mod] at hu
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at hu
  rw [hu,←map_natCast (ZMod.castHom (dvd_mul_left w A.val) (ZMod w)) z.val,
    ZMod.natCast_zmod_val]

def summand (hd : a ∣ w) (m j : ℤ) (x : (ZMod w)ˣ) : ℂ :=
  if ZMod.castHom hd (ZMod a) (x:ZMod w) = 1 then
    ZMod.stdAddChar ((m:ZMod w)*(x:ZMod w)+(j:ZMod w)*(↑x⁻¹:ZMod w)) else 0

end WattProduct.Index
end

/-! ### IndexKloosterman -/

/-! Scaling both entries of the straight Kloosterman column at raised level. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {w a : ℕ}

lemma col_sum [NeZero w] (hd : a ∣ w) (m j : ℤ) :
    (col a w).kloosterman m j = ∑ x, summand hd m j x := by
  rw [col,dite_eq_left (show 0 < w ∧ a ∣ w from ⟨NeZero.pos _,hd⟩),
    Column.kloosterman,Column.residues,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  change (if ZMod.castHom hd (ZMod a) (x:ZMod w) = 1 then
    ZMod.stdAddChar ((m:ZMod w)*(x:ZMod w)+(j:ZMod w)*((↑(1:ℕ):ZMod w)⁻¹*(↑x⁻¹:ZMod w)))
    else 0) = _
  simp [summand]
  rfl

lemma lift_summand [NeZero w] (A : ℕ+) [NeZero (A.val*w)] (hd : a ∣ w) (m j : ℤ)
    (x : (ZMod (A.val*w))ˣ) :
    summand (hd.trans (dvd_mul_left w A.val)) (A.val*m) (A.val*j) x =
    summand hd m j (ZMod.unitsMap (dvd_mul_left w A.val) x) := by
  let u := ZMod.unitsMap (dvd_mul_left w A.val)
  let h := ZMod.castHom (dvd_mul_left w A.val) (ZMod w)
  have hu (x : (ZMod (A.val*w))ˣ) : (u x:ZMod w) = h x := rfl
  have he : ZMod.castHom (hd.trans (dvd_mul_left w A.val)) (ZMod a) x =
      ZMod.castHom hd (ZMod a) (u x:ZMod w) := by
    rw [hu,←RingHom.comp_apply,ZMod.castHom_comp]
  unfold summand
  rw [he]
  refine if_congr Iff.rfl ?_ rfl
  simp only [Int.cast_mul,Int.cast_natCast,mul_assoc,←mul_add,transport_osc,map_add,map_mul,
    map_intCast,←map_inv,hu,h,u]

theorem lift_kl (A : ℕ+) (hw : 0 < w) (hd : a ∣ w) (m j : ℤ) :
    (col a (A.val*w)).kloosterman (A.val*m) (A.val*j) =
    A.val * (allowance A w:ℂ) * (col a w).kloosterman m j := by
  have : NeZero w := ⟨hw.ne'⟩
  have : NeZero (A.val*w) := ⟨(Nat.mul_pos A.pos hw).ne'⟩
  have hc := congrArg (fun x : ℝ => (x:ℂ)) (lift_totient A hw)
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast] at hc
  rw [col_sum (hd.trans (dvd_mul_left w A.val)),col_sum hd]
  simp_rw [lift_summand A hd m j]
  apply mul_left_cancel₀ (show (w.totient:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr hw).ne')
  rw [uniform_units (dvd_mul_left w A.val) (summand hd m j),hc]
  ring

end WattProduct.Index
end

/-! ### IndexEntry -/

/-! A single rescaled slice depends on the original modulus through a totient ratio. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

variable {U : Strip} {w j : ℕ} (a : Batch U i)

def entry (j w : ℕ) : ℂ :=
  let J := col j w
  ∑ m ∈ a.S, ∑ n ∈ a.S, (((J.c^2)⁻¹:ℝ):ℂ) *
    (J.kloosterman (a.ν m) (a.ν n) * ∫ y, J.smooth i i (a.ν m) (a.ν n) (a.F m) (a.F n) y)

lemma col_c (hw : 0 < w) (hd : j ∣ w) : (col j w).c = w := by
  rw [col,dite_eq_left (show 0 < w ∧ j ∣ w from ⟨hw,hd⟩)]
  simp [Column.c,Column.T]

lemma entry_eq (L : Level) (hB : U.cover ≤ B) (hw : 0 < w) :
    (flat L B).slice i i (L.size w) a.signal a.signal = entry a L.k (L.q*w) := by
  have hl : (col L.k (L.q*w)).Identifies (same L) i i := by
    rw [col_eq L (Nat.mul_pos L.qp hw) (dvd_mul_right ..)]
    cases i
    · exact Level.diagonal_id (0 : ZMod L.k) false _ _
    exact Level.diagonal_id (0 : ZMod L.k) true _ _
  rw [←(member_id L hw).1,formula a a L hB hB hl]
  rfl

lemma entry_off (L : Level) (hB : U.cover ≤ B) (W : ℝ) :
    off a L B W = ∑ v ∈ block W, entry a L.k (L.q*v) :=
  sum_congr rfl fun _ hv => entry_eq _ _ hB (mem_block.mp hv).1

theorem scale_entry (A : ℕ+) (hw : 0 < w) (hd : j ∣ w) :
    entry (higher A a) j (A.val*w) =
      A.val * (allowance A w:ℂ) * entry (lower A a) j w := by
  have he : (col j (A.val*w)).c = A.val * (col j w).c := by
    rw [col_c (Nat.mul_pos A.pos hw) (hd.trans (dvd_mul_left ..)),col_c hw hd,Nat.cast_mul]
  simp only [entry,higher,lower,mul_sum]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [lift_kl A hw hd,rescale_int A he,he]
  have hA : (A.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have hc : ((col j w).c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (col j w).cp.ne'
  push_cast
  field_simp

end WattProduct.Index
end
