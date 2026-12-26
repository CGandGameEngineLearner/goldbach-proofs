import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup001
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APBudget
section
noncomputable section
open Finset
open scoped Classical
namespace ChenMoving.AP

def allError (Q y H : ℕ) := ∑ q ∈ Icc 1 Q, discrepancy q y H

theorem allError_nonneg (Q y H) : 0 ≤ allError Q y H :=
  sum_nonneg fun _ _ => discrepancy_nonneg ..

theorem average_sq {ι : Type*} (s : Finset ι) (v : ι → ℝ) (I : Finset ℕ)
    (f : ι → ℕ → ℝ) {B : ℝ} (h : ∀ a ∈ s, (∑ y ∈ I, (f a y)^2) ≤ B) :
    (∑ y ∈ I,(∑ a ∈ s, v a * f a y)^2) ≤
      (∑ a ∈ s, (v a)^2) * (s.card * B) := by
  apply (sum_le_sum (fun y _ => sum_mul_sq_le_sq_mul_sq s v fun a => f a y)).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum h

theorem discrepancy_sq {I : Finset ℕ} {q H : ℕ} [NeZero q] {B : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q, (∑ y ∈ I, ‖excess χ y H‖^2) ≤ B) :
    (∑ y ∈ I, (discrepancy q y H)^2) ≤ B := by
  have hq : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hs := average_sq univ (fun _ => 1) I (fun χ y => ‖excess χ y H‖) (B:=B) (fun χ _ => h χ)
  simp only [one_mul,one_pow,sum_const,card_univ,character_count,nsmul_eq_mul,mul_one] at hs
  simp_rw [discrepancy_eq,div_pow]
  rw [←sum_div,div_le_iff₀ (sq_pos_of_pos hq)]
  exact hs.trans_eq (by ring)

theorem allError_sq {I : Finset ℕ} {Q H : ℕ} {B : ℝ}
    (h : ∀ q : ℕ, 0<q → q≤Q → ∀ χ : DirichletCharacter ℂ q, (∑ y ∈ I, ‖excess χ y H‖^2) ≤ B) :
    (∑ y ∈ I,(allError Q y H)^2) ≤ (Q:ℝ)^2*B := by
  have hd (q) (hq : q∈Icc 1 Q) : (∑ y ∈ I, (discrepancy q y H)^2) ≤ B := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    exact discrepancy_sq (h q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
  have hs := average_sq _ (fun _ => 1) I (fun q y => discrepancy q y H) hd
  simp only [one_mul,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at hs
  exact hs.trans_eq (by ring)

theorem almost_everywhere {I : Finset ℕ} {Q H : ℕ} {A B : ℝ} (ha : 0<A)
    (h : (∑ y ∈ I,(allError Q y H)^2) ≤ B) :
    ((I.filter (fun y => A<allError Q y H)).card:ℝ) ≤ B/A^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ha),←nsmul_eq_mul,←sum_const]
  apply le_trans _ h
  apply (sum_le_sum (g:=fun y => (allError Q y H)^2) (fun _ hy =>
    pow_le_pow_left₀ ha.le (mem_filter.mp hy).2.le 2)).trans
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

/-- A budget for the progression errors of the product moduli r*d. -/
theorem multiples {Q D W y H : ℕ} (hq : D*W≤Q) :
    (∑ d ∈ Icc 1 D, ∑ r ∈ Icc 1 W, discrepancy (r*d) y H) ≤ (W:ℝ)*allError Q y H := by
  rw [sum_comm]
  have hw : (W:ℝ)*allError Q y H = ∑ _r ∈ Icc 1 W, allError Q y H := by simp
  rw [hw]
  apply sum_le_sum
  intro r hr
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  have hi : Set.InjOn (fun d => r*d) (↑(Icc 1 D):Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he
  rw [←sum_image (f:=fun q => discrepancy q y H) hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => discrepancy_nonneg ..)
  intro t ht
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  exact mem_Icc.mpr ⟨Nat.mul_pos hr hd,
    (Nat.mul_le_mul hr' hd').trans ((Nat.mul_comm ..).le.trans hq)⟩

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APClasses
section
noncomputable section
open Finset ArithmeticFunction
open scoped Classical
namespace ChenMoving.AP

theorem classes {q : ℕ} [NeZero q] {V : Finset (ZMod q)}
    (hv : ∀ a ∈ V, IsUnit a) (y H : ℕ) :
    |total ((interval y H).filter (fun n : ℕ => (n:ZMod q) ∈ V)) -
      V.card * ((H:ℝ)/q.totient)| ≤ V.card * discrepancy q y H := by
  let I := (interval y H).filter (fun n : ℕ => (n:ZMod q) ∈ V)
  let S := fun a : ZMod q => (interval y H).filter fun n : ℕ => (n:ZMod q)=a
  have h (n : ℕ) (hn : n∈I) : (n:ZMod q) ∈ V := (mem_filter.mp hn).2
  have he : total I = ∑ a ∈ V, total (S a) := by
    rw [total,←sum_fiberwise_of_maps_to h]
    apply sum_congr rfl
    intro a ha
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [I,S,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ha⟩,h.2⟩⟩
  rw [he,←nsmul_eq_mul,←sum_const,←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => unit_class (hv a ha) y H)

theorem totient_primes (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) :
    (∏ p ∈ s,p).totient = ∏ p ∈ s,p.totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs' : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    have hc : (∏ a ∈ s,a).Coprime p := Nat.coprime_prod_left_iff.mpr fun a ha =>
      (Nat.coprime_primes (hs' a ha) (hs p (mem_insert_self ..))).mpr (fun e => hp (e ▸ ha))
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul hc.symm,ih hs']

def mass (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) := ((R p).card:ℝ) / p.totient

theorem crt_box (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime) (hu : ∀ p ∈ s,∀ a ∈ R p,IsUnit a)
    {d : ℕ} (hd : (2:ℕ).Coprime d) (hc : (∏ p ∈ s, p).Coprime d) :
    ∃ V : Finset (ZMod ((∏ p ∈ s,p)*d)), (∀ a ∈ V, IsUnit a) ∧
      V.card = (∏ p ∈ s, (R p).card) ∧
      ∀ n : ℕ, (n:ZMod ((∏ p ∈ s,p)*d)) ∈ V ↔ d∣n+2 ∧ ∀ p ∈ s,(n:ZMod p) ∈ R p := by
  let r := ∏ i : s, i.val
  have hr : r = ∏ p ∈ s, p := s.prod_attach id
  rw [←hr] at hc ⊢
  have hp : Pairwise (fun i j : s => Nat.Coprime i.val j.val) :=
    fun i j h => (Nat.coprime_primes (hs _ i.property) (hs _ j.property)).mpr
      (fun e => h (Subtype.ext e))
  let e := (ZMod.chineseRemainder hc).trans (RingEquiv.prodCongr
    (ZMod.prodEquivPi (fun i : s => i.val) hp) (RingEquiv.refl (ZMod d)))
  let b := (Fintype.piFinset fun i : s => R i.val) ×ˢ {(-2:ZMod d)}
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
    simpa using h.neg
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
    change (∀ i : s,(n:ZMod i.val) ∈ R i.val) ∧ (n:ZMod d) = -2 ↔ _
    rw [Subtype.forall,and_comm,←add_eq_zero_iff_eq_neg]
    simp only [←Nat.cast_ofNat (R:=ZMod d) (n:=2),←Nat.cast_add,ZMod.natCast_eq_zero_iff]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APHits
section
noncomputable section
open Finset ArithmeticFunction
open scoped Classical
namespace ChenMoving.AP

def hits (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ) (y H d : ℕ) :=
  (interval y H).filter fun n : ℕ => d∣n+2 ∧ ∀ p ∈ s,(n:ZMod p) ∈ R p

theorem hits_estimate (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime) (hu : ∀ p ∈ s,∀ a ∈ R p, IsUnit a)
    {d : ℕ} (hd : (2:ℕ).Coprime d) (hd₀ : 0<d) (hc : (∏ p ∈ s, p).Coprime d)
    (y H : ℕ) :
    |total (hits R s y H d) - ((H:ℝ)/d.totient) * (∏ p ∈ s,mass R p)| ≤
      ((∏ p ∈ s,p:ℕ):ℝ) * discrepancy ((∏ p ∈ s,p)*d) y H := by
  obtain ⟨V,hV,hcard,hmem⟩ := crt_box R s hs hu hd hc
  have hpos : NeZero ((∏ p ∈ s,p)*d) :=
    ⟨(Nat.mul_pos (prod_pos (fun p hp => (hs p hp).pos)) hd₀).ne'⟩
  have he : hits R s y H d = (interval y H).filter (fun n : ℕ => (n:ZMod ((∏ p ∈ s,p)*d)) ∈ V) := by
    ext n
    simp only [hits,mem_filter,hmem]
  have ht : V.card ≤ ∏ p ∈ s,p := by
    rw [hcard]
    apply prod_le_prod
    intro p hp
    have : NeZero p := ⟨(hs p hp).ne_zero⟩
    simpa only [ZMod.card] using card_le_univ (R p)
  have hm : ((H:ℝ)/d.totient) * (∏ p ∈ s,mass R p) =
      V.card * ((H:ℝ)/((∏ p ∈ s,p)*d).totient) := by
    unfold mass
    rw [Nat.totient_mul hc,totient_primes s hs,Nat.cast_mul,Nat.cast_prod,
      hcard,Nat.cast_prod,prod_div_distrib]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [he,hm]
  exact (classes hV y H).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (discrepancy_nonneg ..))

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APShift
section
noncomputable section
open Finset ArithmeticFunction ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

def bounded (z D : ℕ) (w : ℕ → ℝ) (M : ℝ) :=
  0≤M ∧ ∀ d ∈ Icc 1 D, |w d|≤M ∧ (w d≠0 → ∀ p, p.Prime → p≤z → p.Coprime d)

def profile (D : ℕ) (w : ℕ → ℝ) (n : ℕ) := vonMangoldt n * realShift D w n

theorem open_profile (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (y H D : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ (interval y H).filter (fun n : ℕ => ∀ p ∈ s,(n:ZMod p) ∈ R p), profile D w n) =
      ∑ d ∈ (Icc 1 D).filter (fun d => (2:ℕ).Coprime d), w d * total (hits R s y H d) := by
  simp only [profile,realShift,hits,total,sum_filter]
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
    (∑ d ∈ (Icc 1 D).filter (fun d => (2:ℕ).Coprime d), discrepancy (r*d) y H) ≤ allError Q y H := by
  have hi : Set.InjOn (fun d => r*d) (↑((Icc 1 D).filter fun d => (2:ℕ).Coprime d):Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he
  rw [←sum_image (f:=fun q => discrepancy q y H) hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => discrepancy_nonneg ..)
  intro t ht
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  obtain ⟨hd,hd'⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨Nat.mul_pos hr hd,(Nat.mul_le_mul_left r hd').trans hq⟩

theorem profile_estimate (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    {z D W Q : ℕ} {w : ℕ → ℝ} {M : ℝ} (hw : bounded z D w M) (hq : W*D≤Q)
    (hs : ∀ p ∈ s,p.Prime ∧ p≤z) (hu : ∀ p ∈ s,∀ a ∈ R p,IsUnit a)
    (hr : ∏ p ∈ s,p ≤ W) (y H : ℕ) :
    |(∑ n ∈ (interval y H).filter (fun n : ℕ => ∀ p ∈ s,(n:ZMod p) ∈ R p), profile D w n) -
      (H * realMean D w) * ∏ p ∈ s,mass R p| ≤ M * W * allError Q y H := by
  let r := ∏ p ∈ s,p
  have hr₀ : 0<r := prod_pos fun _ hp => (hs _ hp).1.pos
  have hM := hw.1
  rw [open_profile,realMean,mul_sum,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_budget hr₀ ((Nat.mul_le_mul_right D hr).trans hq) y H) (by positivity : 0≤M*W))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hz := discrepancy_nonneg (r*d) y H
  by_cases hne : w d=0
  · simp only [hne,zero_mul,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) hz
  obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
  have hc : r.Coprime d := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hw.2 d hd₁).2 hne p (hs p hp).1 (hs p hp).2
  have he := hits_estimate R s (fun p hp => (hs p hp).1) hu hd₂ (mem_Icc.mp hd₁).1 hc y H
  rw [show w d * total (hits R s y H d) - H * (w d * (1/(d.totient:ℝ))) * (∏ p ∈ s,mass R p) =
    w d * (total (hits R s y H d) - H/(d.totient:ℝ) * (∏ p ∈ s,mass R p)) by ring,abs_mul]
  rw [mul_assoc M]
  exact mul_le_mul (hw.2 d hd₁).1 (he.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hr) hz)) (abs_nonneg _) hM

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APBox
section
noncomputable section
open Finset ArithmeticFunction ChenSquareSample.SieveFourier
open ErdosStraus.BrunHooley
open scoped Classical
namespace ChenMoving.AP

def indicator (R : (p : ℕ) → Finset (ZMod p)) (n p : ℕ) : ℝ :=
  @ite ℝ ((n:ZMod p) ∈ R p) (Classical.propDecidable _) 1 0

variable {m : ℕ}

theorem selected_indicator (R : (p : ℕ) → Finset (ZMod p)) (n : ℕ) (f : Fin m → Finset ℕ) :
    ∏ j, ∏ p ∈ f j, indicator R n p =
      if ∀ p ∈ selected f, (n:ZMod p) ∈ R p then 1 else 0 := by
  have h : (∀ j p, p ∈ f j → (n:ZMod p) ∈ R p) ↔ ∀ p ∈ selected f, (n:ZMod p) ∈ R p := by
    simp only [selected,mem_biUnion,mem_univ,true_and]
    grind
  refine (product_hit_indicator f (fun p => (n:ZMod p) ∈ R p)).trans ?_
  split_ifs <;> tauto

theorem box_sums (R : (p : ℕ) → Finset (ZMod p)) (P : Fin m → Finset ℕ)
    (k : Fin m → ℕ) (S : Finset ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ S, F n * FareyBrun.box P (indicator R n) k) =
      ∑ f ∈ choices P k, sign f *
        ∑ n ∈ S.filter (fun n : ℕ => ∀ p ∈ selected f, (n:ZMod p) ∈ R p), F n := by
  simp only [FareyBrun.box,prod_truncation_eq_sum_choices,mul_sum,selected_indicator]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  split <;> ring

def unrollError (M : ℝ) (W Q y H : ℕ) := M * W * W * allError Q y H

theorem box_estimate (R : (p : ℕ) → Finset (ZMod p)) (P : Fin m → Finset ℕ)
    (k : Fin m → ℕ) {z D W Q : ℕ} {w : ℕ → ℝ} {M : ℝ}
    (hw : bounded z D w M) (hq : W*D≤Q)
    (hp : ∀ j p, p ∈ P j → p.Prime ∧ p≤z)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hu : ∀ p, p.Prime → p≤z → ∀ a ∈ R p,IsUnit a)
    (hr : ∀ f ∈ choices P k, selectedProduct f ≤ W) (y H : ℕ) :
    |(∑ n ∈ interval y H, profile D w n * FareyBrun.box P (indicator R n) k) -
      (H * realMean D w) * FareyBrun.box P (mass R) k| ≤ unrollError M W Q y H := by
  have hc := choices_card_le_of_product_le P (fun j p h => (hp j p h).1) hd k W hr
  rw [box_sums,FareyBrun.box,prod_truncation_eq_sum_choices,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _f ∈ choices P k, M * W * allError Q y H)
  · apply sum_le_sum
    intro f hf
    have hs (p) (h : p∈selected f) : p.Prime ∧ p≤z := by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp h
      exact hp j p ((mem_choices.mp hf j).1 h)
    have he := profile_estimate R (selected f) hw hq hs
      (fun p h => hu p (hs p h).1 (hs p h).2) (hr f hf) y H
    have hprod : (∏ p ∈ selected f, mass R p) = ∏ j, ∏ p ∈ f j, mass R p := by
      apply prod_biUnion
      intro i _ j _ hij
      exact (hd hij).mono (mem_choices.mp hf i).1 (mem_choices.mp hf j).1
    rw [hprod] at he
    rw [mul_left_comm (H*realMean D w) (sign f),←mul_sub,abs_mul,abs_sign,one_mul]
    exact he
  · have hM := hw.1
    have ha := allError_nonneg Q y H
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity :
      0 ≤ M * W * allError Q y H)).trans_eq (by unfold unrollError;ring)
end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APTail
section
/- Fixed-rank Brun tail adapted from ChenSquareSample.RoughModel,
   chth1z, Apache-2.0. The last dyadic comparison is sharpened. -/
noncomputable section
open Finset ErdosStraus.BrunHooley
open scoped Classical
namespace ChenMoving.AP
private theorem euler_from_mass (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 4/5) :
    Real.exp (-5 * ∑ p ∈ P, w p) ≤ ∏ p ∈ P, (1-w p) := by
  rw [mul_sum,Real.exp_sum]
  apply fareyProdLe (fun _ _ => (Real.exp_pos _).le)
  intro p hp
  obtain ⟨hw0,hw1⟩ := hw p hp
  have hpos : 0 < 1-w p := by linarith
  have hi : (1-w p)⁻¹ ≤ 5 := by
    rw [← one_div,div_le_iff₀ hpos]
    linarith
  apply (Real.le_log_iff_exp_le hpos).mp
  have hh := mul_le_mul_of_nonneg_left hi hw0
  have hid := mul_inv_cancel₀ hpos.ne'
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  nlinarith

set_option maxRecDepth 4096 in
theorem fixed_rank_tail {m : ℕ} (P : Fin m → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 4/5)
    (hm : ∀ j, (∑ p ∈ P j, w p) ≤ 16) :
    (∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2*FareyBrun.rank 128 j.val+1) /
      ((2*FareyBrun.rank 128 j.val+1).factorial:ℝ)) /
        (∏ p ∈ P j, (1-w p))) ≤ 1/1024 := by
  let d (j : ℕ) := 2*FareyBrun.rank 128 j+1
  let t (i : ℕ) := (32:ℝ)^i / i.factorial
  have row (j : Fin m) : ((∑ p ∈ P j, w p)^(d j.val) /
      ((d j.val).factorial:ℝ)) / (∏ p ∈ P j, (1-w p)) ≤
      (Real.exp 80 / 2^256) * t (d j.val) := by
    have hV : Real.exp (-80) ≤ ∏ p ∈ P j, (1-w p) :=
      (Real.exp_le_exp.mpr (by linarith [hm j])).trans (euler_from_mass _ _ (hw j))
    have hS := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => (hw j p hp).1)) (hm j) (d j.val))
      (by positivity : (0:ℝ) ≤ (d j.val).factorial)
    apply (div_le_div₀ (by positivity : (0:ℝ) ≤ 16^(d j.val) / ((d j.val).factorial:ℝ))
      hS (Real.exp_pos (-80)) hV).trans
    have hd : 256 ≤ d j.val := by dsimp [d,FareyBrun.rank]; omega
    have h2 : (2:ℝ)^256 ≤ 2^(d j.val) := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [t]
    rw [show (32:ℝ) = 2*16 by norm_num,mul_pow,Real.exp_neg,div_inv_eq_mul]
    have hf : (0:ℝ) < (d j.val).factorial := by positivity
    have hc : (0:ℝ) < 2^256 := by positivity
    field_simp [hf.ne',hc.ne']
    exact h2
  have hsum : ∑ j : Fin m, t (d j.val) ≤ Real.exp 32 := by
    let g (i : ℕ) := t (2*i+3)
    have total := factorial_odd_tail_sum_le_exp (128+m) 32 (by norm_num)
    change ∑ j : Fin (128+m), g j.val ≤ Real.exp 32 at total
    rw [Fin.sum_univ_eq_sum_range g (128+m),sum_range_add] at total
    have hn : 0 ≤ ∑ i ∈ range 128, g i := sum_nonneg fun i _ => by dsimp [g,t]; positivity
    have he (j : ℕ) : t (d j) = g (128+j) := by rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => g (128+j)) m]
    linarith
  apply (sum_le_sum (s := univ) (fun j _ => row j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Real.exp 80 / 2^256)).trans
  have h112 : Real.exp 112 ≤ (4:ℝ)^112 := by
    rw [show (112:ℝ) = (112:ℕ)*1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp 112 / 2^256 := by
      rw [show (112:ℝ) = 80+32 by norm_num,Real.exp_add]
      ring
    _ ≤ (4:ℝ)^112 / 2^256 := div_le_div_of_nonneg_right h112 (by positivity)
    _ ≤ 1/1024 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<1024)).mpr
      rw [one_mul,show (4:ℝ) = 2^2 by norm_num,show (1024:ℝ) = 2^10 by norm_num,
        ← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide : 2*112+10 ≤ 256)

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APBase
section
noncomputable section
open Finset FareyBrun ErdosStraus.BrunHooley
open scoped Classical
namespace ChenMoving.AP

abbrev Cells (z : ℕ) := Fin (blockCount z)
def parts (z : ℕ) (j : Cells z) := blocks 1 z j.val
def cut (z : ℕ) (j : Cells z) := rank 128 j.val
def evenCut (z : ℕ) (j : Cells z) := 2*cut z j
def bank (z : ℕ) := z^(8*(128+2))
def volume (z : ℕ) (R : (p : ℕ) → Finset (ZMod p)) :=
  ∏ p ∈ primes z, (1 - mass R p)
def clean (z : ℕ) (R : (p : ℕ) → Finset (ZMod p)) (n : ℕ) :=
  ∀ p ∈ primes z, (n:ZMod p) ∉ R p
def admissible (z : ℕ) (R : (p : ℕ) → Finset (ZMod p)) :=
  (∀ p, p.Prime → p≤z → ∀ a ∈ R p, IsUnit a) ∧
  (∀ p, p.Prime → p≤z → mass R p ≤ 4/(p:ℝ) ∧ mass R p ≤ 4/5)

theorem parts_prime (z : ℕ) (j : Cells z) (p : ℕ) (h : p ∈ parts z j) :
    p.Prime ∧ p≤z := by
  have hm : p ∈ primes z := (mem_filter.mp (mem_filter.mp h).1).1
  exact ⟨(mem_filter.mp hm).2,(mem_Icc.mp (mem_filter.mp hm).1).2⟩

theorem parts_disjoint {z : ℕ} (hz : 2≤z) :
    Pairwise (fun i j => Disjoint (parts z i) (parts z j)) :=
  block_disjoint 1 z hz

theorem parts_cover {z : ℕ} (hz : 2≤z) : univ.biUnion (parts z) = primes z := by
  apply (block_cover 1 z hz).trans
  unfold good
  apply filter_true_of_mem
  intro p hp
  exact (mem_filter.mp hp).2.not_dvd_one

theorem bank_support {z : ℕ} (hz : 2≤z)
    (k : Cells z → ℕ) (hk : ∀ j,k j ≤ evenCut z j + 1) :
    ∀ f ∈ choices (parts z) k, selectedProduct f ≤ bank z := by
  intro f hf
  have HH := rank_support 128 (parts z) (parts_disjoint hz) (z:=(z:ℝ))
    (by exact_mod_cast (by omega : 1≤z)) (fun j p h => (mem_filter.mp h).2.2) k hk hf
  unfold bank
  exact_mod_cast HH

theorem model {z : ℕ} (hz : 2≤z) {R : (p : ℕ) → Finset (ZMod p)} (hr : admissible z R) :
    0 ≤ volume z R ∧ volume z R ≤ box (parts z) (mass R) (evenCut z) ∧
    box (parts z) (mass R) (evenCut z) ≤ 257/256 * volume z R ∧
    255/256 * volume z R ≤ lower (parts z) (mass R) (cut z) := by
  let P := parts z
  let w := mass R
  have h1 (j) (p : ℕ) (hp : p ∈ P j) : 0≤w p ∧ w p ≤ 4/5 :=
    ⟨by unfold w mass; positivity,(hr.2 p (parts_prime z j p hp).1 (parts_prime z j p hp).2).2⟩
  have hw (j) (p : ℕ) (hp : p ∈ P j) : 0≤w p ∧ w p<1 :=
    ⟨(h1 j p hp).1,(h1 j p hp).2.trans_lt (by norm_num)⟩
  have hm (j) : ∑ p ∈ P j, w p ≤ 16 := by
    calc
      _ ≤ ∑ p ∈ P j, 2*(2/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        exact (hr.2 p (parts_prime z j p hp).1 (parts_prime z j p hp).2).1.trans_eq (by ring)
      _ ≤ 16 := by rw [←mul_sum]; dsimp only [P,parts]; linarith only [block_mass 1 z j.val hz]
  have he : volume z R = ∏ j, ∏ p ∈ P j, (1-w p) := by
    rw [volume,←parts_cover hz,prod_biUnion]
    exact (parts_disjoint hz).set_pairwise _
  have hv : 0≤volume z R := by
    rw [he]
    exact prod_nonneg fun j _ => prod_nonneg fun p hp => sub_nonneg.mpr (hw j p hp).2.le
  have ht := fixed_rank_tail P w h1 hm
  have hexp : Real.exp (1/1024) ≤ 257/256 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/1024<1)).trans
      (by norm_num)
  refine ⟨hv,?_,?_,?_⟩
  · rw [he]
    exact product_even_truncations_ge_product P w (fun j p h => ⟨(hw j p h).1,(hw j p h).2.le⟩) (cut z)
  · apply (product_truncation_upper P w hw (cut z)).trans
    rw [← he,mul_comm (volume z R)]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht).trans hexp) hv
  · apply le_trans _ (lower_model P (cut z) w hw _ ht)
    rw [←he,mul_comm (volume z R)]
    exact mul_le_mul_of_nonneg_right (by linarith) hv

theorem indicator_bounds {z : ℕ} (hz : 2≤z) (R : (p : ℕ) → Finset (ZMod p)) (n : ℕ) :
    lower (parts z) (indicator R n) (cut z) ≤ (if clean z R n then 1 else 0) ∧
    (if clean z R n then 1 else 0) ≤ box (parts z) (indicator R n) (evenCut z) := by
  let hit := fun p => (n:ZMod p) ∈ R p
  have he : (∀ j p, p ∈ parts z j → ¬hit p) ↔ clean z R n := by
    simp only [clean,←parts_cover hz,mem_biUnion,mem_univ,true_and,hit]
    grind
  let : DecidablePred hit := fun _ => Classical.propDecidable _
  have he' : (if ∀ j p, p ∈ parts z j → ¬hit p then (1:ℝ) else 0) = if clean z R n then 1 else 0 := by
    split_ifs <;> tauto
  have hl := lower_indicator (parts z) hit (cut z)
  have hu := sift_indicator_le_weight (parts z) hit (cut z)
  exact ⟨hl.trans_eq (by split_ifs <;> tauto), le_trans (by split_ifs <;> simp_all) hu⟩

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APVector
section
noncomputable section
open Finset FareyBrun ChenSquareSample.SieveFourier ArithmeticFunction
open scoped Classical
namespace ChenMoving.AP

def hi (z : ℕ) (v : ℕ → ℝ) := box (parts z) v (evenCut z)
def lo (z : ℕ) (v : ℕ → ℝ) := lower (parts z) v (cut z)

theorem approximations {z D Q : ℕ} {R : (p : ℕ) → Finset (ZMod p)}
    {w : ℕ → ℝ} {M : ℝ} (hz : 2≤z) (hr : admissible z R)
    (hw : bounded z D w M) (hq : bank z*D≤Q) (y H : ℕ) :
    let E := unrollError M (bank z) Q y H
    let X := H * realMean D w
    |(∑ n ∈ interval y H, profile D w n * hi z (indicator R n)) - X * hi z (mass R)| ≤ E ∧
    X * lo z (mass R) - (1+2*(blockCount z:ℝ))*E ≤
      ∑ n ∈ interval y H, profile D w n * lo z (indicator R n) := by
  intro E X
  let k := evenCut z
  let v := fun j => Function.update k j (k j+1)
  let emp := fun l : Cells z → ℕ =>
    ∑ n ∈ interval y H, profile D w n * box (parts z) (indicator R n) l
  let modl := fun l => X * box (parts z) (mass R) l
  have hbox (l) (hl : ∀ j, l j ≤ k j+1) : |emp l-modl l| ≤ E :=
    box_estimate R (parts z) l hw hq (parts_prime z) (parts_disjoint hz) hr.1
      (bank_support hz l hl) y H
  have h₀ := hbox k (fun j => Nat.le_succ _)
  refine ⟨h₀,?_⟩
  have h₁ (j : Cells z) : |emp (v j)-modl (v j)| ≤ E := by
    apply hbox
    intro i
    by_cases hi : i=j
    · subst i;simp [v]
    · simp [v,Function.update_of_ne hi]
  have hh (j : Cells z) : emp k - emp (v j) ≤ (modl k - modl (v j)) + 2*E := by
    linarith only [(abs_le.mp h₀).2,(abs_le.mp (h₁ j)).1]
  have hs := sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [sum_add_distrib] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul,Cells,Fintype.card_fin] at hs
  unfold lo lower
  dsimp only
  conv_rhs =>
    simp only [mul_sub,mul_sum]
    rw [sum_sub_distrib,sum_comm]
  simp_rw [sum_sub_distrib (s:=interval y H)]
  rw [mul_sub,mul_sum]
  simp_rw [mul_sub]
  change modl k - (∑ j, (modl k - modl (v j))) - _ ≤
    emp k - (∑ j, (emp k - emp (v j)))
  linarith only [hs,(abs_le.mp h₀).1]

theorem sandwich {a b c l u v : ℝ} (h₀ : 0≤c) (h₁ : a≤c) (h₂ : c≤b)
    (hl : l≤v) (hu : v≤u) (hv : 0≤v) :
    l*b - u*b + u*a ≤ v*c := by
  have h₃ := mul_le_mul_of_nonneg_right hl (h₀.trans h₂)
  have h₄ := mul_le_mul_of_nonpos_right hu (sub_nonpos.mpr (h₁.trans h₂))
  have h₅ := mul_le_mul_of_nonneg_left h₁ hv
  linarith only [h₃,h₄,h₅]

open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates in
theorem lo_le_hi {z : ℕ} {R : (p : ℕ) → Finset (ZMod p)}
    (hr : admissible z R) : lo z (mass R) ≤ hi z (mass R) := by
  unfold lo hi evenCut
  rw [lower_as_error]
  apply sub_le_self
  refine sum_nonneg (fun j _ => mul_nonneg (elementary_nonneg _ _ ?_ _) (prod_nonneg ?_))
  · intro p _
    unfold mass
    positivity
  · intro i _
    apply even_truncation_nonneg
    intro p hp
    obtain ⟨hp,hle⟩ := parts_prime z i p hp
    exact ⟨by unfold mass; positivity,(hr.2 p hp hle).2.trans (by norm_num)⟩

theorem main_bound {z : ℕ} {R : (p : ℕ) → Finset (ZMod p)}
    (hz : 2≤z) (hr : admissible z R)
    {L U V : ℝ} (hl : 0≤L) (hv : 0≤V) (hu : U≤V) :
    (L-V/128) * volume z R ≤ L * hi z (mass R) - U * hi z (mass R) + U * lo z (mass R) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := model hz hr
  have hd := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (lo_le_hi hr))
  unfold hi lo at hd ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ hl, mul_le_mul_of_nonneg_left h₂ hv,hd,
    mul_le_mul_of_nonneg_left h₃ hv]

theorem vector_lower {z D Q : ℕ} {R : (p : ℕ) → Finset (ZMod p)}
    {l u : ℕ → ℝ} {M : ℝ} (hz : 2≤z) (hr : admissible z R)
    (hl : bounded z D l M) (hu : bounded z D u M) (hq : bank z*D≤Q) (y H : ℕ)
    (v : ℕ → ℝ)
    (hv : ∀ n ∈ interval y H, 0≤v n ∧ realShift D l n ≤ v n ∧ v n ≤ realShift D u n)
    (hl₀ : 0≤realMean D l) {V : ℝ} (hv₀ : 0≤V) (hu₀ : realMean D u ≤ V) :
    H * (realMean D l - V/128) * volume z R -
      (3+2*(blockCount z:ℝ)) * unrollError M (bank z) Q y H ≤
    ∑ n ∈ (interval y H).filter (clean z R), vonMangoldt n * v n := by
  have hh := approximations hz hr hl hq y H
  have hh' := approximations hz hr hu hq y H
  let F := fun n => profile D l n * hi z (indicator R n) - profile D u n * hi z (indicator R n) +
    profile D u n * lo z (indicator R n)
  rw [sum_filter]
  apply le_trans (b:=∑ n ∈ interval y H, F n)
  · unfold F
    rw [sum_add_distrib,sum_sub_distrib]
    have hm := main_bound hz hr (mul_nonneg (Nat.cast_nonneg H) hl₀) (mul_nonneg (Nat.cast_nonneg H) hv₀)
      (mul_le_mul_of_nonneg_left hu₀ (Nat.cast_nonneg H))
    linarith only [hm,(abs_le.mp hh.1).1,(abs_le.mp hh'.1).2,hh'.2]
  · apply sum_le_sum
    intro n hn
    obtain ⟨h₀,h₁,h₂⟩ := hv n hn
    obtain ⟨ha,hb⟩ := indicator_bounds hz R n
    have hs := sandwich (by split <;> norm_num) ha hb h₁ h₂ h₀
    have he := mul_le_mul_of_nonneg_left hs (vonMangoldt_nonneg (n:=n))
    unfold F profile hi lo
    split_ifs at he ⊢ <;> linarith only [he]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Cross
section
/- An asymmetric version of the Chen minorant. It applies to a weight on
   the other summand at any distance from the small dyadic block.
   The budget calculation adapts ChenSquareSample.ChenMinor.pair_margin
   from the verified Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open scoped Classical
namespace ChenMoving

def usable (B w : ℕ) (g : ℕ → ℝ) :=
  (∀ n, 0 ≤ g n ∧ g n ≤ Real.log B) ∧ (∀ n, g n ≠ 0 → Clean w n ∧ Clean w (n+2))

def covered (N T w : ℕ) (a : ℝ) (g : ℕ → ℝ) :=
  a/64 * Real.log (3*N:ℕ) * (3*N:ℕ) * density (forbidden T) w ≤
    pairValue T (roughWeight (2*N) w) g

def missing (N T : ℕ) (g : ℕ → ℝ) :=
  ¬ ∃ p ∈ Ioc N (2*N), IsChen p ∧ g (T-p) ≠ 0

theorem margin {N B T w z b K D : ℕ} (C C₀ G a δ α m : ℝ)
    (hB : 2*N+2≤B) (hBN : B=3*N) (hz : 0<z) (hL : 0≤Real.log B) (hC : 0≤C)
    (hG : 1≤G) (ha : 0≤a) (hδ : 0≤δ)
    (hM : a*Real.log B≤ m) (hV : 0≤density (forbidden T) w)
    (hS : (∑ n ∈ partners B T w,errorWeight w b K δ n)≤C₀*(B:ℝ)*density (forbidden T) w*((δ+18/(2:ℝ)^K)/α^D))
    (hQ : ((B/z:ℕ):ℝ)≤a^2/(256*(G+1))*(B:ℝ)*density (forbidden T) w)
    (hsmall : G*(16*C^3)*C₀*((δ+18/(2:ℝ)^K)/α^D)≤a^2/256)
    (g : ℕ → ℝ) (hg : usable B w g) (hcov : covered N T w a g) :
    a^2/128*(Real.log B)^2*B*density (forbidden T) w+
      pairValue T (onBlock N (debit B z w b K C δ)) g ≤
      pairValue T (fun n => m*roughWeight (2*N) w n) g := by
  let L := Real.log B
  let V := density (forbidden T) w
  let S := ∑ n ∈ partners B T w,errorWeight w b K δ n
  let E := (δ+18/(2:ℝ)^K)/α^D
  have hG' : 0 ≤ G := zero_le_one.trans hG
  have hdeb := debit_pair N B T z w b K C δ (G*L) g hB hz hC hδ hL (fun n =>
    ⟨(hg.1 n).1,(hg.1 n).2.trans (le_mul_of_one_le_left hL hG)⟩) hg.2
  have hS' : S≤C₀*(B:ℝ)*V*E := hS
  have hbase : 0≤L^2*(B:ℝ)*V := mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hV
  have hser : G*L*(16*C^3*L*S)≤(a^2/256)*(L^2*(B:ℝ)*V) := by
    calc
      _ ≤ G*L*(16*C^3*L*(C₀*(B:ℝ)*V*E)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS' (by unfold L;positivity)) (mul_nonneg hG' hL)
      _ = (G*(16*C^3)*C₀*E)*(L^2*(B:ℝ)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hbase
  have hfrac : G*(a^2/(256*(G+1)))≤a^2/256 := by
    have hpos : 0<G+1 := by linarith only [hG]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg a]
  have hsq : G*L*(L*((B/z:ℕ):ℝ))≤(a^2/256)*(L^2*(B:ℝ)*V) := by
    calc
      _ ≤ G*L*(L*(a^2/(256*(G+1))*(B:ℝ)*V)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ hL) (mul_nonneg hG' hL)
      _ = (G*(a^2/(256*(G+1))))*(L^2*(B:ℝ)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hbase
  change pairValue T _ g ≤ G*L*(16*C^3*L*S+L*((B/z:ℕ):ℝ)) at hdeb
  rw [mul_add] at hdeb
  have hcov' : a/64 * L * B * V ≤ pairValue T (roughWeight (2*N) w) g := by
    dsimp only [L,V]; rw [hBN]; exact hcov
  have hmain := mul_le_mul hM hcov' (show 0 ≤ a/64 * L * B * V by
    unfold L V; positivity) ((mul_nonneg ha hL).trans hM)
  have he : pairValue T (fun n => m*roughWeight (2*N) w n) g =
      m * pairValue T (roughWeight (2*N) w) g := by
    simp only [pairValue,mul_sum,mul_assoc]
  rw [he]
  change a^2/128 * L^2 * B * V + _ ≤ _
  change a*L* _ ≤ _ at hmain
  linarith only [hdeb,hmain,hser,hsq]

theorem detected {B N T w : ℕ} {g u v f : ℕ → ℝ} {M : ℝ}
    (hg : usable B w g) (hmiss : missing N T g)
    (hlower : ∀ n, f n + u n - v n ≤ onBlock N (genuine B w) n)
    (hbase : M + pairValue T v g ≤ pairValue T f g) :
    M ≤ |pairValue T u g| := by
  have he : pairValue T f g + pairValue T u g - pairValue T v g ≤ 0 := by
    rw [pairValue,pairValue,pairValue,← sum_add_distrib,← sum_sub_distrib]
    apply sum_nonpos
    intro p _
    rw [← add_mul,← sub_mul]
    refine (mul_le_mul_of_nonneg_right (hlower p) (hg.1 _).1).trans ?_
    by_cases h : g (T-p) = 0
    · rw [h,mul_zero]
    by_cases hp : p ∈ Ioc N (2*N)
    · have hz : genuine B w p = 0 := by
        by_contra hn
        exact hmiss ⟨p,hp,(genuine_support hn).2.1,h⟩
      rw [onBlock,ite_eq_left hp,hz,zero_mul]
    · rw [onBlock,ite_eq_right hp,zero_mul]
  exact (show M ≤ -pairValue T u g by linarith only [he,hbase]).trans (neg_le_abs _)

end ChenMoving
end
end
