import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup029
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup027
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup030
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup002

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwClasses
section
noncomputable section
open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

variable (v : Weight)

theorem classes {q : ℕ} [NeZero q] {V : Finset (ZMod q)}
    (hv : ∀ a ∈ V, IsUnit a) (y H : ℕ) :
    |sumValue v ((interval y H).filter (fun n : ℕ => (n:ZMod q) ∈ V)) -
      V.card * ((v.model y)/q.totient)| ≤ V.card * error v q y H := by
  let I := (interval y H).filter (fun n : ℕ => (n:ZMod q) ∈ V)
  let S := fun a : ZMod q => (interval y H).filter fun n : ℕ => (n:ZMod q)=a
  have h (n : ℕ) (hn : n∈I) : (n:ZMod q) ∈ V := (mem_filter.mp hn).2
  have he : sumValue v I = ∑ a ∈ V, sumValue v (S a) := by
    rw [sumValue,←sum_fiberwise_of_maps_to h]
    apply sum_congr rfl
    intro a ha
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [I,S,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ha⟩,h.2⟩⟩
  rw [he,←nsmul_eq_mul,←sum_const,←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => unit_class v (hv a ha) y H)

theorem crt_box (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime) (hu : ∀ p ∈ s,∀ a ∈ R p,IsUnit a)
    {d : ℕ} (hd : (2:ℕ).Coprime d) (hc : (∏ p ∈ s, p).Coprime d) :
    ∃ V : Finset (ZMod ((∏ p ∈ s,p)*d)), (∀ a ∈ V, IsUnit a) ∧
      V.card = (∏ p ∈ s, (R p).card) ∧
      ∀ n : ℕ, (n:ZMod ((∏ p ∈ s,p)*d)) ∈ V ↔ (n:ZMod d)=2 ∧ ∀ p ∈ s,(n:ZMod p) ∈ R p := by
  let r := ∏ i : s, i.val
  have hr : r = ∏ p ∈ s, p := s.prod_attach id
  rw [←hr] at hc ⊢
  have hp : Pairwise (fun i j : s => Nat.Coprime i.val j.val) :=
    fun i j h => (Nat.coprime_primes (hs _ i.property) (hs _ j.property)).mpr
      (fun e => h (Subtype.ext e))
  let e := (ZMod.chineseRemainder hc).trans (RingEquiv.prodCongr
    (ZMod.prodEquivPi (fun i : s => i.val) hp) (RingEquiv.refl (ZMod d)))
  let b := (Fintype.piFinset fun i : s => R i.val) ×ˢ {(2:ZMod d)}
  refine ⟨b.map e.symm.toEquiv.toEmbedding,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    change IsUnit (e.symm v)
    apply IsUnit.map
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    rw [Prod.isUnit_iff]
    refine ⟨Pi.isUnit_iff.mpr (fun i => hu _ i.property _ (Fintype.mem_piFinset.mp h₁ i)),?_⟩
    rw [mem_singleton.mp h₂]
    have h : IsUnit ((2:ℕ):ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hd
    simpa using h
  · rw [card_map,card_product,card_singleton,mul_one,Fintype.card_piFinset]
    exact s.prod_attach (fun p => (R p).card)
  · intro n
    have he : (n:ZMod (r*d)) ∈ b.map e.symm.toEquiv.toEmbedding ↔ e (n:ZMod (r*d))∈b := by
      constructor
      · intro h
        obtain ⟨x,hx,he'⟩ := mem_map.mp h
        change e.symm x=(n:ZMod (r*d)) at he'
        rwa [←he',e.apply_symm_apply]
      · exact fun h => mem_map.mpr ⟨_,h,e.symm_apply_apply _⟩
    rw [he,map_natCast,mem_product,Fintype.mem_piFinset,mem_singleton]
    change (∀ i : s,(n:ZMod i.val) ∈ R i.val) ∧ (n:ZMod d) = 2 ↔ _
    rw [Subtype.forall,and_comm]

def crosses (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ) (y H d : ℕ) :=
  (interval y H).filter fun n : ℕ => (n:ZMod d)=2 ∧ ∀ p ∈ s,(n:ZMod p) ∈ R p

theorem crosses_estimate (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime) (hu : ∀ p ∈ s,∀ a ∈ R p, IsUnit a)
    {d : ℕ} (hd : (2:ℕ).Coprime d) (hd₀ : 0<d) (hc : (∏ p ∈ s, p).Coprime d)
    (y H : ℕ) :
    |sumValue v (crosses R s y H d) - ((v.model y)/d.totient) * (∏ p ∈ s,mass R p)| ≤
      ((∏ p ∈ s,p:ℕ):ℝ) * error v ((∏ p ∈ s,p)*d) y H := by
  obtain ⟨V,hV,hcard,hmem⟩ := crt_box R s hs hu hd hc
  have hpos : NeZero ((∏ p ∈ s,p)*d) :=
    ⟨(Nat.mul_pos (prod_pos (fun p hp => (hs p hp).pos)) hd₀).ne'⟩
  have he : crosses R s y H d = (interval y H).filter (fun n : ℕ => (n:ZMod ((∏ p ∈ s,p)*d)) ∈ V) := by
    ext n
    simp only [crosses,mem_filter,hmem]
  have ht : V.card ≤ ∏ p ∈ s,p := by
    rw [hcard]
    apply prod_le_prod
    intro p hp
    have : NeZero p := ⟨(hs p hp).ne_zero⟩
    simpa only [ZMod.card] using card_le_univ (R p)
  have hm : ((v.model y)/d.totient) * (∏ p ∈ s,mass R p) =
      V.card * ((v.model y)/((∏ p ∈ s,p)*d).totient) := by
    unfold mass
    rw [Nat.totient_mul hc,totient_primes s hs,Nat.cast_mul,Nat.cast_prod,
      hcard,Nat.cast_prod,prod_div_distrib]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [he,hm]
  exact (classes v hV y H).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (error_nonneg v ..))

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwBox
section
noncomputable section
open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

def down (D : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => (2:ℕ).Coprime d ∧ (m:ZMod d)=2),w d

variable (v : Weight)

def curve (D : ℕ) (w : ℕ → ℝ) (n : ℕ) := v.coeff n * down D w n

theorem open_profile (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (y H D : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ (interval y H).filter (fun n : ℕ => ∀ p ∈ s,(n:ZMod p) ∈ R p), curve v D w n) =
      ∑ d ∈ (Icc 1 D).filter (fun d => (2:ℕ).Coprime d), w d * sumValue v (crosses R s y H d) := by
  simp only [curve,down,crosses,sumValue,sum_filter]
  have hi (P : Prop) [Decidable P] (S : Finset ℕ) (f : ℕ → ℝ) :
      (if P then ∑ a ∈ S, f a else 0) = ∑ a ∈ S, if P then f a else 0 := by
    by_cases h : P <;> simp [h]
  simp only [mul_sum,hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro n _
  split_ifs <;> grind

theorem single_budget {Q D r : ℕ} (hr : 0<r) (hq : r*D≤Q) (y H : ℕ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => (2:ℕ).Coprime d), error v (r*d) y H) ≤ budget v Q y H := by
  have hi : Set.InjOn (fun d => r*d) (↑((Icc 1 D).filter fun d => (2:ℕ).Coprime d):Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he
  rw [←sum_image (f:=fun q => error v q y H) hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => error_nonneg v ..)
  intro t ht
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  obtain ⟨hd,hd'⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨Nat.mul_pos hr hd,(Nat.mul_le_mul_left r hd').trans hq⟩

theorem curve_estimate (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    {z D W Q : ℕ} {w : ℕ → ℝ} {M : ℝ} (hw : bounded z D w M) (hq : W*D≤Q)
    (hs : ∀ p ∈ s,p.Prime ∧ p≤z) (hu : ∀ p ∈ s,∀ a ∈ R p,IsUnit a)
    (hr : ∏ p ∈ s,p ≤ W) (y H : ℕ) :
    |(∑ n ∈ (interval y H).filter (fun n : ℕ => ∀ p ∈ s,(n:ZMod p) ∈ R p), curve v D w n) -
      (v.model y * realMean D w) * ∏ p ∈ s,mass R p| ≤ M * W * budget v Q y H := by
  let r := ∏ p ∈ s,p
  have hr₀ : 0<r := prod_pos fun _ hp => (hs _ hp).1.pos
  have hM := hw.1
  rw [open_profile v,realMean,mul_sum,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_budget v hr₀ ((Nat.mul_le_mul_right D hr).trans hq) y H) (by positivity : 0≤M*W))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hz := error_nonneg v (r*d) y H
  by_cases hne : w d=0
  · simp only [hne,zero_mul,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) hz
  obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
  have hc : r.Coprime d := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hw.2 d hd₁).2 hne p (hs p hp).1 (hs p hp).2
  have he := crosses_estimate v R s (fun p hp => (hs p hp).1) hu hd₂ (mem_Icc.mp hd₁).1 hc y H
  rw [show w d * sumValue v (crosses R s y H d) - v.model y * (w d * (1/(d.totient:ℝ))) * (∏ p ∈ s,mass R p) =
    w d * (sumValue v (crosses R s y H d) - v.model y/(d.totient:ℝ) * (∏ p ∈ s,mass R p)) by ring,abs_mul]
  rw [mul_assoc M]
  exact mul_le_mul (hw.2 d hd₁).1 (he.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hr) hz)) (abs_nonneg _) hM

open FareyBrun ErdosStraus.BrunHooley
variable {m : ℕ}

def expansion (M : ℝ) (W Q y H : ℕ) := M * W * W * budget v Q y H

theorem box_estimate (R : (p : ℕ) → Finset (ZMod p)) (P : Fin m → Finset ℕ)
    (k : Fin m → ℕ) {z D W Q : ℕ} {w : ℕ → ℝ} {M : ℝ}
    (hw : bounded z D w M) (hq : W*D≤Q)
    (hp : ∀ j p, p ∈ P j → p.Prime ∧ p≤z)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hu : ∀ p, p.Prime → p≤z → ∀ a ∈ R p,IsUnit a)
    (hr : ∀ f ∈ choices P k, selectedProduct f ≤ W) (y H : ℕ) :
    |(∑ n ∈ interval y H, curve v D w n * FareyBrun.box P (indicator R n) k) -
      (v.model y * realMean D w) * FareyBrun.box P (mass R) k| ≤ expansion v M W Q y H := by
  have hc := choices_card_le_of_product_le P (fun j p h => (hp j p h).1) hd k W hr
  rw [box_sums,FareyBrun.box,prod_truncation_eq_sum_choices,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _f ∈ choices P k, M * W * budget v Q y H)
  · apply sum_le_sum
    intro f hf
    have hs (p) (h : p∈selected f) : p.Prime ∧ p≤z := by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp h
      exact hp j p ((mem_choices.mp hf j).1 h)
    have he := curve_estimate v R (selected f) hw hq hs
      (fun p h => hu p (hs p h).1 (hs p h).2) (hr f hf) y H
    have hprod : (∏ p ∈ selected f, mass R p) = ∏ j, ∏ p ∈ f j, mass R p := by
      apply prod_biUnion
      intro i _ j _ hij
      exact (hd hij).mono (mem_choices.mp hf i).1 (mem_choices.mp hf j).1
    rw [hprod] at he
    rw [mul_left_comm (v.model y*realMean D w) (sign f),←mul_sub,abs_mul,abs_sign,one_mul]
    exact he
  · have hM := hw.1
    have ha := budget_nonneg v Q y H
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity :
      0 ≤ M * W * budget v Q y H)).trans_eq (by unfold expansion;ring)

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwUpper
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open BrunCut RoughModel

def shifted (T p : ℕ) := ((forbidden T p).image (· + 2)).erase 0

theorem shifted_mass (T : ℕ) : mass (shifted T)=mass (omitted T) := by
  funext p
  have h₀ : (0:ZMod p)∈forbidden T p := mem_insert_self ..
  have h₁ : (0:ZMod p)∈(forbidden T p).image (· + 2) :=
    mem_image.mpr ⟨-2,by simp [forbidden],neg_add_cancel _⟩
  have he : (shifted T p).card = (omitted T p).card := by
    rw [shifted,omitted,card_erase_of_mem h₁,card_erase_of_mem h₀,card_image_of_injective]
    exact fun _ _ h => add_right_cancel h
  unfold mass
  rw [he]

theorem shifted_ok {T : ℕ} (ht : T % 6=4) (z : ℕ) : AP.admissible z (shifted T) := by
  constructor
  · intro p hp _ a ha
    have : Fact p.Prime := ⟨hp⟩
    exact isUnit_iff_ne_zero.mpr (mem_erase.mp ha).1
  rw [shifted_mass]
  exact (omitted_ok ht z).2

theorem shifted_clean {T n z : ℕ} (hn : n ≤ T) (hc : Clean z n)
    (hc' : Clean z (n+2)) (hp : Clean z (T-n)) (hp' : Clean z (T-n+2)) :
    clean z (shifted T) (n+2) := by
  rw [clean,primes_eq]
  intro p h hbad
  obtain ⟨a,ha,he⟩ := mem_image.mp (mem_erase.mp hbad).2
  rw [Nat.cast_add,Nat.cast_ofNat] at he
  have eq : a=(n:ZMod p) := add_right_cancel he
  subst a
  simp only [forbidden,mem_insert,mem_singleton] at ha
  rcases ha with h₀ | h₀ | h₀ | h₀
  · exact hc p h ((ZMod.natCast_eq_zero_iff n p).mp h₀)
  · apply hc' p h
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat,h₀,neg_add_cancel]
  · apply hp p h
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hn,h₀,sub_self]
  · apply hp' p h
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sub hn,Nat.cast_ofNat,h₀]
    ring

theorem down_row {z m : ℕ} (r : Row) (hz : 2≤z) (hd : 2≤r.D) (hs : r.stop≤r.D)
    (hm : 4 ≤ m) :
    ind ((r.modulus z).Coprime (m-2)) ≤ down r.D (coefficients r true z) m := by
  have h := (r.shift_bounds hz hd hs (m-4)).2
  rw [show m-4+2=m-2 by omega] at h
  apply h.trans_eq
  unfold Row.shift realShift down
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  rw [mem_filter,mem_filter,show m-4+2=m-2 by omega,←ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (by omega),Nat.cast_ofNat,sub_eq_zero]

def eligible (z T D y H : ℕ) :=
  (interval y H).filter fun m => clean z (shifted T) m ∧ (m-2).Prime ∧ D < m-2

theorem upper (v : Weight) {z Q T y H : ℕ} (r : Row) (hz : 2≤z)
    (hd : 2≤r.D) (hs : r.stop≤r.D) (hT : T % 6=4) (hq : bank z*r.D≤Q)
    (hy : 3≤y) (hv : ∀ n,0≤v.coeff n) {U : ℝ} (hU : 0≤U) (hμ : v.model y * r.mean true z ≤ U) :
    (∑ m∈eligible z T r.D y H,v.coeff m) ≤ U * (257/256 * volume z (omitted T)) +
      expansion v 1 (bank z) Q y H := by
  have hr := shifted_ok hT z
  let w := coefficients r true z
  have h := box_estimate v (shifted T) (parts z) (evenCut z) (coeff_bounded r true z (le_refl 1)) hq
    (parts_prime z) (parts_disjoint hz) hr.1 (bank_support hz (evenCut z) (fun j => Nat.le_succ _)) y H
  rw [shifted_mass,coeff_mean _ _ hz] at h
  have hm := model hz (omitted_ok hT z)
  apply le_trans (b:=∑ m∈interval y H,curve v r.D w m * hi z (indicator (shifted T) m))
  · rw [eligible,sum_filter]
    apply sum_le_sum
    intro m hmem
    have hy' := (mem_Ioc.mp hmem).1
    have hu := down_row r hz hd hs (m:=m) (by omega)
    have hv' := (indicator_bounds hz (shifted T) m).2
    have hn : 0≤down r.D w m := le_trans (by unfold ind; split <;> norm_num) hu
    have hn' : 0≤hi z (indicator (shifted T) m) := le_trans (by split <;> norm_num) hv'
    have hc := hv m
    unfold curve
    split
    · next he =>
      have hh : (m-2).Coprime (r.modulus z) := by
        apply r.coprime_of_factors (by omega)
        intro p hp
        have hr' := he.2.1
        have hp := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hr').mp (Nat.dvd_of_mem_primeFactors hp)
        exact Or.inr (hp.symm ▸ hs.trans he.2.2.le)
      rw [ind,ite_eq_left hh.symm] at hu
      rw [ite_eq_left he.1] at hv'
      exact (le_mul_of_one_le_right hc hu).trans (le_mul_of_one_le_right (mul_nonneg hc hn) hv')
    · exact mul_nonneg (mul_nonneg hc hn) hn'
  · apply (sub_le_iff_le_add'.mp (abs_le.mp h).2).trans
    exact add_le_add (mul_le_mul hμ hm.2.2.1 (hm.1.trans hm.2.1) hU) le_rfl

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwPoint
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open BrunCut RoughModel

theorem pivot_le {D : ℕ} (hd : 2≤D) : pivot D≤cap D :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
    (by norm_num : (2:ℝ)/3≤692/1000))

theorem base_le {D : ℕ} (hd : 2≤D) : (base D).stop≤pivot D :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
    (by norm_num : (1:ℝ)/4≤2/3))

def filtered (D z T H : ℕ) := (Sw.candidates z (start T H) H T).filter (fun n => 0<score D z n)

def triples (B D H : ℕ) := tripleWeight B (base D).stop (pivot D) H

theorem filtered_spec {X H z T D n : ℕ} (hr : region X H) (hw : z≤H) (ht : T∈Icc X (2*X))
    (hd : 2*D≤X) (hn : n∈filtered D z T H) :
    (start T H<n ∧ n ≤ start T H+H ∧ n+2≤3*X) ∧ 3<n ∧ z<n ∧ n≤T ∧ D<n ∧
    T-n ∈ Ioc H (2*H) ∧ clean z (omitted T) n ∧ 0<score D z n := by
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  obtain ⟨hn,hc⟩ := mem_filter.mp hn
  obtain ⟨hL,hU⟩ := mem_Ioc.mp hn
  obtain ⟨hX,hX'⟩ := mem_Icc.mp ht
  obtain ⟨_,hR,_⟩ := hr
  unfold start at hL hU ⊢
  rw [mem_Ioc]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,hc,hp⟩

theorem score_support {D z n : ℕ} (hp : 0<score D z n) :
    ((base D).modulus z).Coprime (n+2) := by
  by_contra hc
  rw [score,ite_eq_right hc] at hp
  exact (lt_irrefl _) hp

theorem score_factor {D z n : ℕ} (hd : 2≤D) (hc : Clean z (n+2)) (ht : 0<score D z n) :
    ∀ p∈(n+2).primeFactors,(base D).stop≤p ∧ (p<pivot D → p∈(early D).filter (·∣n+2)) := by
  intro p hp
  obtain ⟨hpr,hpd,hp₀⟩ := Nat.mem_primeFactors.mp hp
  have hpz : z<p := lt_of_not_ge fun H => hc p (Nat.mem_primesLE.mpr ⟨H,hpr⟩) hpd
  have ha : (base D).stop ≤ p := by
    by_contra! h'
    have hd := (Nat.mem_primeFactors.mp (((base D).factors z p).mpr ⟨hpz,h',hpr⟩)).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hd,hpd⟩) (score_support ht)
  exact ⟨ha,fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,h.trans_le (pivot_le hd)⟩,hpr⟩,h⟩,hpd⟩⟩

theorem score_charge {D z B n : ℕ} (H : ℕ) (h : Params D z)
    (hB : B<(base D).stop * (pivot D)^3) (hn : n+2≤B)
    (hc : Clean z (n+2)) (ht : 0<score D z n) (hs : Squarefree (n+2)) (hp : n.Prime) :
    score D z n ≤ (if IsChen n then 1 else 0) + (triples B D H).coeff (n+2) / 4 := by
  have ho := base_le h.two
  have ha := h.floor
  split
  · exact (score_cap ..).trans (le_add_of_nonneg_right
      (div_nonneg (triple_nonneg ..) (by norm_num)))
  next hbad =>
    have hl : 2< (n+2).primeFactorsList.length := by
      by_contra! ht
      exact hbad ⟨hp,ht⟩
    rw [zero_add,score,ite_eq_left (score_support ht)]
    exact three_cost H hs ho (by omega) hn (hn.trans_lt hB) hl (score_factor h.two hc ht)

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APCost
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

open FareyBrun

theorem cell_cost {z : ℕ} (hz : 2≤z) :
    3+2*(blockCount z:ℝ) ≤ 10*(z:ℝ) := by
  have hz' : (2:ℝ)≤z := by exact_mod_cast hz
  have h₂ := Real.log_two_gt_d9
  have hx : 0<Real.log 2 := by linarith only [h₂]
  have hlog : Real.log z/Real.log 2 ≤ 2*(z:ℝ) := by
    apply (div_le_iff₀ hx).mpr
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<z by positivity)
    linarith only [hh,hz',mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg z)]
  have hh := Nat.ceil_lt_add_one (div_nonneg (Real.log_natCast_nonneg z) hx.le)
  unfold blockCount
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hh,hlog,hz']

def gap : ℝ := 1/1000
def tiny : ℝ := 1/100000000
def limit (X : ℕ) := powerFloor X (13/40)
def reach (X z : ℕ) := bank z * limit X

theorem reach_le {X z : ℕ} (hx : 1≤X) (hz : (z:ℝ) ≤ (X:ℝ)^tiny) :
    (reach X z:ℝ) ≤ (X:ℝ)^(1/3-4*gap) := by
  have h₀ : (0:ℝ)<X := Nat.cast_pos.mpr hx
  rw [reach,bank,Nat.cast_mul,Nat.cast_pow]
  have hd : (limit X:ℝ) ≤ (X:ℝ)^(13/40:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((X:ℝ)^tiny)^(8*(128+2):ℕ) * (X:ℝ)^(13/40:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _) hd (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast h₀.le,←Real.rpow_add h₀]
      apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx)
      norm_num [tiny,gap]

theorem cost_le {X z Q y H : ℕ} (hx : 1≤X) (hz : 2≤z)
    (hsmall : (z:ℝ) ≤ (X:ℝ)^tiny) (he : allError Q y H ≤ (H:ℝ)*(X:ℝ)^(-gap)) :
    expense z Q y H ≤ 20*(H:ℝ)*(X:ℝ)^(-(gap/2)) := by
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr hx
  have hh : 0≤allError Q y H := allError_nonneg ..
  have hm : (z:ℝ)*(bank z:ℝ)*(bank z:ℝ)*(X:ℝ)^(-gap) ≤ (X:ℝ)^(-(gap/2)) := by
    unfold bank
    rw [Nat.cast_pow]
    let U := (X:ℝ)^tiny
    have hl : (z:ℝ)^(8*(128+2):ℕ) ≤ U^(8*(128+2):ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall _
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul hsmall hl (by positivity) (by positivity)) hl (by positivity) (by unfold U; positivity))
      (by positivity))
    unfold U
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx)
    norm_num [tiny,gap]
  unfold expense unrollError
  calc
    _ ≤ 10*(z:ℝ)*(2*(bank z:ℝ)*(bank z:ℝ)*((H:ℝ)*(X:ℝ)^(-gap))) :=
      mul_le_mul (cell_cost hz) (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H)]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APLevel
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

theorem log_large : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem level_le {X : ℕ} (hx : 1≤X) : limit X≤X := by
  have hd : (limit X:ℝ) ≤ (X:ℝ)^(13/40:ℝ) := Nat.floor_le (by positivity)
  exact Nat.cast_le.mp (hd.trans ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx)
    (by norm_num : (13:ℝ)/40≤1)).trans_eq (Real.rpow_one _)))

structure level_ok (X D : ℕ) : Prop where
  big : 16 ≤ X
  size : 2 ≤ D
  top : D ≤ X
  cost : (32/100)*Real.log X ≤ Real.log D
  large : Real.log (3*X:ℕ) ≤ (31/10)*Real.log D
  square : ((3*X:ℕ):ℝ)^(1/16:ℝ) ≤ ((row D).stop-1:ℕ)

theorem level_eventually : ∀ᶠ X : ℕ in atTop, level_ok X (limit X) := by
  filter_upwards [log_large.eventually_ge_atTop 1000,eventually_ge_atTop (16:ℕ)] with X h hx
  change 1000 ≤ Real.log X at h
  have hp : (0:ℝ)<X := by positivity
  let D := limit X
  have hD : (X:ℝ)^(13/40:ℝ) < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hg := Real.log_le_log (Real.rpow_pos_of_pos hp _) hD.le
  rw [Real.log_rpow hp] at hg
  have hd : 2≤D := by
    by_contra! hn
    have h' := Real.log_le_log (show 0<(D:ℝ)+1 by positivity)
      (show (D:ℝ)+1≤2 by have : (D:ℝ) ≤ 1 := by exact_mod_cast (show D≤1 by omega)
                         linarith)
    linarith only [hg,h,h',Real.log_two_lt_d9]
  have hd₀ : 0<(D:ℝ) := by positivity
  have hd₁ : 1≤(D:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hj := Real.log_le_log (show 0<(D:ℝ)+1 by positivity)
      (show (D:ℝ)+1≤2*(D:ℝ) by linarith only [hd₁])
  rw [Real.log_mul (by norm_num) hd₀.ne'] at hj
  have hb : Real.log (3*X:ℕ) = Real.log 3 + Real.log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
  have hm : (32/100)*Real.log X ≤ Real.log D := by linarith only [h,hg,hj,Real.log_two_lt_d9]
  have hc : Real.log (3*X:ℕ) ≤ (31/10)*Real.log D := by
    linarith only [h,hg,hj,hb,Real.log_two_lt_d9,Real.log_three_lt_d9]
  refine ⟨hx,hd,level_le (by omega),hm,hc,?_⟩
  let v := (row D).stop
  have hv : (D:ℝ)^(1/3:ℝ)≤v := Nat.le_ceil _
  have hv' : 2≤v := by
    have hlt := Real.one_lt_rpow (show (1:ℝ)<D by exact_mod_cast hd)
      (by norm_num : (0:ℝ)<1/3)
    exact Nat.lt_of_succ_le (Nat.succ_le_of_lt (Nat.one_lt_cast.mp (hlt.trans_le hv)))
  have hv₂ : (v:ℝ) ≤ 2*((v-1:ℕ):ℝ) := by exact_mod_cast (show v ≤ 2*(v-1) by omega)
  have hv₀ : 0<((v-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he := Real.log_le_log (Real.rpow_pos_of_pos hd₀ _) (hv.trans hv₂)
  rw [Real.log_rpow hd₀,Real.log_mul (by norm_num) hv₀.ne'] at he
  apply (Real.log_le_log_iff (by positivity) hv₀).mp
  rw [Real.log_rpow (by positivity)]
  linarith only [hm,h,hc,he,Real.log_two_lt_d9]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APCut
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

def suitable (q : ℕ) := 0<rankAlpha q ∧ 2*rankAlpha q≤tiny

theorem eventually_suitable : ∀ᶠ q : ℕ in atTop, suitable q := by
  filter_upwards [eventually_ge_atTop (1000:ℕ)] with q h
  have hq : (1000:ℝ) ≤ q := by exact_mod_cast h
  unfold suitable rankAlpha tiny
  refine ⟨by positivity,?_⟩
  have hm := pow_le_pow_left₀ (by norm_num) hq 3
  field_simp
  linarith only [hm]

theorem scale_top : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [scale_region,eventually_ge_atTop (M^2)] with X hr hx
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hx.trans (region_left hr))

theorem cut_top {q : ℕ} (hq : suitable q) : Tendsto (fun X => smallCut (3*scale X) q) atTop atTop := by
  have hh : Tendsto (fun X => 3*scale X) atTop atTop :=
    tendsto_atTop.mpr fun M => (scale_top.eventually_ge_atTop M).mono fun X h => show M≤3*scale X by omega
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (mul_pos (by norm_num) hq.1)).comp
    (tendsto_natCast_atTop_atTop.comp hh))

structure cut_ok (X H D z : ℕ) (r : ℝ) : Prop where
  small : (z:ℝ)≤(X:ℝ)^tiny
  pos : 2≤z
  size : z≤H
  cost : 3*Real.log (z+1:ℕ) ≤ Real.log D / 100
  floor : (z+1)^3 ≤ D
  ratio : r*Real.log X ≤ Real.log (z+1:ℕ)

theorem cut_bounds {X H D q : ℕ} (hq : suitable q) (hr : region X H) (hx : level_ok X D)
    (hpos : 2 ≤ smallCut (3*H) q) : cut_ok X H D (smallCut (3*H) q) (rankAlpha q) := by
  let z := smallCut (3*H) q
  have hz : (z:ℝ)≤((3*H:ℕ):ℝ)^(2*rankAlpha q) := Nat.floor_le (by positivity)
  have h₀ := hr.1
  have h₁ := hr.2.1
  have h₂ := region_left hr
  have h₃ := hx.big
  have hr' := hq.1
  have hp : 0<(X:ℝ) := by positivity
  have hxx : 1≤(X:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hsm := (hz.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show 3*H≤X by omega)) (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le hxx hq.2)
  have hh : z≤H := by
    have h' : (z:ℝ)≤(H:ℝ) := by
      apply hsm.trans
      apply le_trans (Real.rpow_le_rpow hp.le (show (X:ℝ)≤(H:ℝ)^2 by exact_mod_cast h₂)
        (by unfold tiny; positivity))
      rw [←Real.rpow_natCast_mul (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤H))
        (by norm_num [tiny] : (2:ℕ)*tiny ≤ 1)).trans_eq (Real.rpow_one _)
    exact Nat.cast_le.mp h'
  have hz₀ : 0<(z:ℝ) := Nat.cast_pos.mpr (by change 2≤z at hpos; omega)
  have hlog := Real.log_le_log hz₀ hsm
  rw [Real.log_rpow hp] at hlog
  have hl := Real.log_le_log (show (0:ℝ)<(z+1:ℕ) by positivity)
    (show ((z+1:ℕ):ℝ) ≤ (z:ℝ)^2 by
      change 2≤z at hpos
      exact_mod_cast (show z+1≤z^2 by nlinarith))
  rw [Real.log_pow] at hl
  have hd := hx.size
  have hc := Real.log_natCast_nonneg X
  have hv : 3*Real.log (z+1:ℕ) ≤ Real.log D/100 := by
    unfold tiny at hlog
    push_cast at hl
    push_cast
    linarith only [hlog,hl,hc,hx.cost]
  refine ⟨hsm,hpos,hh,hv,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [hv,Real.log_natCast_nonneg D]
  · have hf : ((3*H:ℕ):ℝ)^(2*rankAlpha q) < ((z+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hg := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hf.le
    rw [Real.log_rpow (by positivity)] at hg
    have he := Real.log_le_log hp (show (X:ℝ) ≤ ((3*H:ℕ):ℝ)^2 by
      exact_mod_cast (h₂.trans (Nat.pow_le_pow_left (show H≤3*H by omega) 2)))
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith only [mul_le_mul_of_nonneg_left he hr'.le,hg]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APMean
section
noncomputable section
open Finset Filter
open scoped Classical
namespace ChenMoving.AP

theorem absorb {X Y : ℕ} {u : ℝ} (hx : 1≤X) (hy : 1≤Y) (hy' : Y≤X) (hu : 0<u) :
    (Real.log (16*(3*(Y:ℝ)))+4)^4 ≤ (Real.log 48+4+1/(u/4))^4 * (X:ℝ)^u := by
  have hx' : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hy₁ : (1:ℝ) ≤ Y := Nat.one_le_cast.mpr hy
  have hp := zero_lt_one.trans_le hx'
  have hm : 1 ≤ (X:ℝ)^(u/4) := Real.one_le_rpow hx' (by positivity)
  have ha : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
  have hl := Real.log_le_rpow_div hp.le (by positivity : 0<u/4)
  have h : Real.log (16*(3*(Y:ℝ)))+4 ≤ (Real.log 48+4+1/(u/4))*(X:ℝ)^(u/4) := by
    calc
      _ ≤ Real.log (48*(X:ℝ))+4 := add_le_add_left (Real.log_le_log (by positivity) (by linarith [(Nat.cast_le.mpr hy' : (Y:ℝ)≤X)])) _
      _ = Real.log 48 + 4 + Real.log (X:ℝ) := by rw [Real.log_mul (by norm_num) hp.ne'];ring
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hm) (hl.trans_eq (by ring))
  apply (pow_le_pow_left₀ (by have hz := Real.log_nonneg (by linarith : 1≤16*(3*(Y:ℝ)));positivity) h 4).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast hp.le, show u/4*(↑(4:ℕ):ℝ)=u by push_cast;ring]

def exceptional (X H Q : ℕ) (u : ℝ) := (Icc X (2*X)).filter fun t =>
  (H:ℝ)*(X:ℝ)^(-u) < allError Q (start t H) H

theorem transfer {X H Q : ℕ} {u C : ℝ} (hx : 1≤X) (h : sizes X H) (hc : 0≤C)
    (hq : (Q:ℝ)≤(X:ℝ)^(1/3-4*u))
    (hinc : ∀ Y, X≤2*Y → Y≤X → ∀ q, 0<q → q≤Q → ∀ χ : DirichletCharacter ℂ q,
      (∑ y ∈ Ico Y (2*Y), ‖excess χ y H‖^2) ≤ C * (X:ℝ) * H * (X:ℝ)^u) :
    ((exceptional X H Q u).card : ℝ) ≤ 8*C*(X:ℝ)^(1-5*u) := by
  have hh := h.1
  have hbig := h.2.1
  let P := fun y => (H:ℝ)*(X:ℝ)^(-u) < allError Q y H
  have hd (Y : ℕ) (hy : X≤2*Y) (hy' : Y≤X) :
      (((Ico Y (2*Y)).filter P).card:ℝ) ≤ 4*C*(X:ℝ)^(1-5*u) := by
    have ha : 0<(H:ℝ)*(X:ℝ)^(-u) := by positivity
    exact (almost_everywhere ha (allError_sq (hinc Y hy hy'))).trans (budget_power hx h hc hq)
  apply le_trans (Nat.cast_le.mpr (pullback h P))
  rw [Nat.cast_add]
  exact (add_le_add (hd (start X H) (by unfold start;omega) (by unfold start;omega))
    (hd X (by omega) le_rfl)).trans_eq (by ring)

end ChenMoving.AP
end
end
