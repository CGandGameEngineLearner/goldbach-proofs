import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel
import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Lift
import Conjectures.TwinPrimes.OddtwinHatLayerDensity
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Model
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalSplit

noncomputable section

open Finset
open scoped BigOperators Classical Polynomial
open MinimalCell DswCubicOT.AsymmetricRough DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

namespace OddtwinSevenDiscardedCellsCore

private lemma ite_eq_ite_of_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q]
    {a b c d : α} (hpq : p ↔ q) (ha : p → a = c) (hb : ¬p → b = d) :
    (if p then a else b) = (if q then c else d) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (hpq.mp h), ha h]
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hpq.mpr hq)), hb h]

private lemma ite_le_ite_of_iff {p q : Prop} [Decidable p] [Decidable q]
    {a b c d : ℝ} (hpq : p ↔ q) (ha : p → a ≤ c) (hb : ¬p → b ≤ d) :
    (if p then a else b) ≤ (if q then c else d) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (hpq.mp h)]; exact ha h
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hpq.mpr hq))]; exact hb h

private lemma ite_eq_left_any {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left h

private lemma ite_eq_right_any {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right h

private lemma emp_eq_empRaw {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    Hat.emp κ n s h f g = empRaw κ n s h f g := by
  have henc : ∀ x : Fin n → F, Hat.enc n x = TubeSieve.enc n x := fun _ => rfl
  have htyp : ∀ P : Polynomial F, Hat.typ P = TubeSieve.shape P := fun _ => rfl
  have hsing : Hat.sing h = TubeSieve.series h := by
    unfold Hat.sing TubeSieve.series FqtShort.orderF
    rfl
  dsimp only [Hat.emp, empRaw, Hat.y]
  rw [hsing]
  simp only [henc, htyp]

private lemma emp_swap {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ)
    (hh : Hat.good n s h) :
    Hat.emp κ n s h f g = Hat.emp κ n s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) g f := by
  have hp : 3 ≤ ringChar F := by
    have h2l := (CharP.char_is_prime F (ringChar F)).two_le
    have hne : ringChar F ≠ 2 := by
      intro heq
      apply h2
      have hz := CharP.cast_eq_zero F (ringChar F)
      rw [heq] at hz
      simpa using hz
    omega
  rw [emp_eq_empRaw, emp_eq_empRaw]
  exact empRaw_inverse hp κ n s h f g hh

private lemma R_le_inv {l v : ℕ} (hl : 0 < l) (hv : 0 < v) :
    HatDensity.R l v ≤ 1 / (l : ℝ) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  by_cases h1 : v ≤ l
  · rw [HatDensity.low hv h1]; positivity
  · by_cases h2 : v ≤ 2 * l + 1
    · have hu := HatDensity.unit (by omega : l < v) h2
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
      have hR : HatDensity.R l v = 1 / (v : ℝ) := (eq_div_iff hv_pos.ne').mpr (by rwa [mul_comm])
      rw [hR]
      exact div_le_div_of_nonneg_left zero_le_one hl_pos (by exact_mod_cast (show l ≤ v by omega))
    · refine (HatDensity.cap hl (by omega : 2 * l ≤ v)).trans ?_
      exact div_le_div_of_nonneg_right (by norm_num [HatDensity.C]) hl_pos.le

private lemma ceil_sub_one_lt_iff {L : ℝ} {n x : ℕ} (hL : 0 < L) (hn : 0 < n) :
    L ≤ (x : ℝ) / (n : ℝ) ↔ ⌈L * (n : ℝ)⌉₊ - 1 < x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hceil_pos : 1 ≤ ⌈L * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hL hn_pos)
  rw [le_div_iff₀ hn_pos, ← Nat.ceil_le]
  omega

private lemma sum_R_Ico_le_pos {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a < b) {n : ℕ}
    (hn : 0 < n) (hLn : 2 ≤ L * (n : ℝ)) (hba : 1 ≤ (b - a) * (n : ℝ)) :
    (∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
      HatLayers.P v (fun s => if ∀ j ∈ s, L ≤ (j : ℝ) / (n : ℝ) then 1 else 0)) ≤
      (4 / L) * (b - a) := by
  let l : ℕ := ⌈L * (n : ℝ)⌉₊ - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hl_ge : L * (n : ℝ) / 2 ≤ (l : ℝ) := by
    have h1 : L * (n : ℝ) ≤ (⌈L * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hc1 : 1 ≤ ⌈L * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have h2 : (l : ℝ) = (⌈L * (n : ℝ)⌉₊ : ℝ) - 1 := by
      dsimp only [l]; rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have hl_pos : 0 < l := by
    exact_mod_cast (show (0 : ℝ) < (l : ℝ) by linarith)
  have hsub : (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b) ⊆
      Finset.Icc ⌈a * (n : ℝ)⌉₊ ⌊b * (n : ℝ)⌋₊ := by
    intro v hv
    have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((le_div_iff₀ hn_pos).mp hlo),
      Nat.le_floor ((div_lt_iff₀ hn_pos).mp hhi).le⟩
  have hcard : (((Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b)).card : ℝ) ≤
      2 * (b - a) * (n : ℝ) := by
    have hc1 : (((Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b)).card : ℝ) ≤
        ((Finset.Icc ⌈a * (n : ℝ)⌉₊ ⌊b * (n : ℝ)⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hc2 : ((Finset.Icc ⌈a * (n : ℝ)⌉₊ ⌊b * (n : ℝ)⌋₊).card : ℝ) ≤ (b - a) * (n : ℝ) + 1 := by
      rw [Nat.card_Icc]
      by_cases hle : ⌈a * (n : ℝ)⌉₊ ≤ ⌊b * (n : ℝ)⌋₊ + 1
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        have hf : (⌊b * (n : ℝ)⌋₊ : ℝ) ≤ b * (n : ℝ) :=
          Nat.floor_le (mul_nonneg (ha.trans hab).le hn_pos.le)
        have hc : a * (n : ℝ) ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        linarith
      · have hz : ⌊b * (n : ℝ)⌋₊ + 1 - ⌈a * (n : ℝ)⌉₊ = 0 := by omega
        rw [hz, Nat.cast_zero]; linarith
    linarith
  have hterm : ∀ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
      HatLayers.P v (fun s => if ∀ j ∈ s, L ≤ (j : ℝ) / (n : ℝ) then 1 else 0) ≤
        2 / (L * (n : ℝ)) := by
    intro v hv
    have hv_pos : 0 < v := by
      by_contra hv0
      have hz : v = 0 := by omega
      subst hz
      have hlo := (Finset.mem_filter.mp hv).2.1
      simp only [Nat.cast_zero, zero_div] at hlo
      linarith
    have heq : HatLayers.P v (fun s => if ∀ j ∈ s, L ≤ (j : ℝ) / (n : ℝ) then 1 else 0) =
        HatDensity.R l v := by
      unfold HatDensity.R HatLayers.P HatDensity.rgh
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      exact if_congr (forall₂_congr fun j _ => ceil_sub_one_lt_iff hL hn) rfl rfl
    rw [heq]
    refine (R_le_inv hl_pos hv_pos).trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hl_pos) (mul_pos hL hn_pos)]
    linarith
  calc (∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
          HatLayers.P v (fun s => if ∀ j ∈ s, L ≤ (j : ℝ) / (n : ℝ) then 1 else 0))
      ≤ ∑ _v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
          (2 / (L * (n : ℝ))) := Finset.sum_le_sum hterm
    _ = (((Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b)).card : ℝ) *
          (2 / (L * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (b - a) * (n : ℝ)) * (2 / (L * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 / L) * (b - a) := by
        have hLn_ne : L ≠ 0 := hL.ne'
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hLn_ne, hn_ne]; ring

private def simpleSub (I : Set ℝ) (c cut : ℝ) : Hat.Mark :=
  fun n {_} [_] deg S =>
    if (∀ x ∈ S, cut ≤ (deg x : ℝ) / n) ∧ (∑ x ∈ S, (deg x : ℝ) / n) ∈ I
    then (∑ x ∈ S, (deg x : ℝ) / n) - c else 0

private lemma simpleSub_valid {a b c cut : ℝ} :
    Hat.Valid a b (simpleSub (Set.Ico a b) c cut) := by
  constructor
  · intro n ι η _ _ f deg S hf
    simp only [simpleSub, Function.comp_apply, Finset.forall_mem_image, Finset.sum_image hf.injOn]
  · intro n ι _ deg S hn
    unfold simpleSub at hn
    split at hn
    next h => exact ⟨h.2.1, h.2.2.le⟩
    next => exact (hn rfl).elim

private lemma simpleSub_bound {a b c cut : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |simpleSub (Set.Ico a b) c cut n deg S| ≤ 1 := by
  unfold simpleSub
  split
  next h => rw [abs_le]; constructor <;> linarith [h.2.1, h.2.2]
  next => norm_num

private lemma Z_simpleSub_bound {a b c cut : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (m : Multiset ℕ) :
    |Hat.Z (simpleSub (Set.Ico a b) c cut) n m| ≤ (2 : ℝ) ^ m.card := by
  unfold Hat.Z
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S : Finset ↥(EightSecondProof.mLabels m),
        |simpleSub (Set.Ico a b) c cut n (fun x => x.1.1) S * (-1 : ℝ) ^ Sᶜ.card|
      ≤ ∑ _S : Finset ↥(EightSecondProof.mLabels m), (1 : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        exact simpleSub_bound ha0 hb1 hc0 hc1 n _ S
    _ = (2 : ℝ) ^ m.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
          EightSecondProof.card_mLabels, nsmul_eq_mul, mul_one]
        norm_cast

private lemma Z_simpleSub_zero_eq_Zc {a b c : ℝ} (hb : b < 1 / 2) (n : ℕ) :
    Hat.Z (simpleSub (Set.Ico a b) c 0) n = FruitG1.PrimeBand.Zc n c (Set.Ico a b) := by
  funext m
  unfold Hat.Z simpleSub FruitG1.PrimeBand.Zc EightSecondProof.mLabels partLabels partWeight
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  have h0 : ∀ x ∈ S, (0 : ℝ) ≤ (x.1.1 : ℝ) / n := fun _ _ => by positivity
  by_cases hm : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
  · have hne : (∑ x ∈ S, (x.1.1 : ℝ) / n) ≠ 1 / 2 := (hm.2.trans hb).ne
    rw [ite_eq_left ⟨h0, hm⟩, ite_eq_left hm, ite_eq_right hne, one_mul]
  · rw [ite_eq_right (fun h => hm h.2), ite_eq_right hm, zero_mul]

private def markSub (J : Set ℝ) (d₀ cut h gap : ℝ) : Hat.Mark :=
  fun n {_} [_] deg S => ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ W ∈ S.powerset,
    if ((∀ x ∈ U, cut ≤ (deg x : ℝ) / n) ∧ (∑ x ∈ U, (deg x : ℝ) / n) ∈ J) ∧
        Disjoint V U ∧ Disjoint W U ∧ U ∪ V ∪ W = S then
      ((∑ x ∈ U, (deg x : ℝ) / n) - d₀) * Hat.ramp h gap (∑ x ∈ V, (deg x : ℝ) / n) *
        Hat.ramp h gap (∑ x ∈ W, (deg x : ℝ) / n) * (-1 : ℝ) ^ (V ∩ W).card
    else 0

private def pieceSub (J : Set ℝ) (d₀ cut h gap : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(EightSecondProof.mLabels m),
    if (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J then
      (Hat.mass n m U - d₀) * (-1 : ℝ) ^ Uᶜ.card *
        Hat.P h gap n m U * Hat.P h gap n m U
    else 0

private lemma bound_powerset {ι : Type} {S : Finset ι} {g : Finset ι → ℝ} {B : ℝ}
    (h : ∀ U, |g U| ≤ B) : |∑ U ∈ S.powerset, g U| ≤ (2 : ℝ) ^ S.card * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun U _ => h U).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]

private lemma markSub_bound {l e d₀ cut h gap : ℝ} (hl0 : 0 ≤ l) (he1 : e ≤ 1)
    (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1) (hg : 0 < gap) (n : ℕ)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |markSub (Set.Ico l e) d₀ cut h gap n deg S| ≤ (8 : ℝ) ^ S.card := by
  have h8 : (8 : ℝ) ^ S.card = 2 ^ S.card * (2 ^ S.card * (2 ^ S.card * 1)) := by
    rw [mul_one, ← mul_pow, ← mul_pow]; norm_num
  rw [h8, markSub]
  refine bound_powerset fun U => bound_powerset fun V => bound_powerset fun W => ?_
  split
  next hv =>
    have hrV := Hat.ramp_bound h gap (∑ x ∈ V, (deg x : ℝ) / n) hg
    have hrW := Hat.ramp_bound h gap (∑ x ∈ W, (deg x : ℝ) / n) hg
    have hdU : |(∑ x ∈ U, (deg x : ℝ) / n) - d₀| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hv.1.2.1, hv.1.2.2]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul,
      abs_of_nonneg hrV.1, abs_of_nonneg hrW.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hrV.1) hrW.2).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hrV.2).trans hdU)
  next => norm_num

private lemma markSub_valid {l e d₀ cut h gap : ℝ} (_hh : 0 < h) (_hg : 0 < gap) :
    Hat.Valid l (e + 2 * h) (markSub (Set.Ico l e) d₀ cut h gap) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hi := Finset.image_injective hf
    unfold markSub
    rw [Finset.powerset_image, Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun W _ => ?_
    simp only [Function.comp_apply, Finset.sum_image hf.injOn, Finset.forall_mem_image,
      Finset.disjoint_image hf, ← Finset.image_union, Finset.image_inj hf,
      ← Finset.image_inter V W hf, Finset.card_image_of_injective _ hf]
  · intro n ι _ deg S hnz
    have hsum (A B : Finset ι) :
        (∑ x ∈ A ∪ B, (deg x : ℝ) / n) ≤
          (∑ x ∈ A, (deg x : ℝ) / n) + ∑ x ∈ B, (deg x : ℝ) / n := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    by_contra hout
    apply hnz
    unfold markSub
    refine Finset.sum_eq_zero fun U hu => Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun W _ => ?_
    split
    next hv =>
      obtain ⟨⟨_, hU⟩, _, _, hS⟩ := hv
      by_cases hV : h ≤ ∑ x ∈ V, (deg x : ℝ) / n
      · rw [show Hat.ramp h gap (∑ x ∈ V, (deg x : ℝ) / n) = 0 by
          simp [Hat.ramp, max_eq_right (sub_nonpos.mpr hV)], mul_zero, zero_mul, zero_mul]
      by_cases hW : h ≤ ∑ x ∈ W, (deg x : ℝ) / n
      · rw [show Hat.ramp h gap (∑ x ∈ W, (deg x : ℝ) / n) = 0 by
          simp [Hat.ramp, max_eq_right (sub_nonpos.mpr hW)], mul_zero, zero_mul]
      exfalso
      apply hout
      constructor
      · exact hU.1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hu)
          (fun _ _ _ => by positivity))
      · rw [← hS]
        linarith only [hsum U V, hsum (U ∪ V) W, hU.2, lt_of_not_ge hV, lt_of_not_ge hW]
    next => rfl

private lemma overlap_sign_sub {α : Type} [DecidableEq α] [Fintype α] {U V W : Finset α}
    (hv : Disjoint V U) (hw : Disjoint W U) :
    (-1 : ℝ) ^ Uᶜ.card * (-1 : ℝ) ^ V.card * (-1 : ℝ) ^ W.card =
      (-1 : ℝ) ^ (V ∩ W).card * (-1 : ℝ) ^ (U ∪ V ∪ W)ᶜ.card := by
  have hc : (U ∪ V ∪ W).card = U.card + (V ∪ W).card := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hv.symm, hw.symm⟩)]
  have h1 := Finset.card_add_card_compl U
  have h2 := Finset.card_add_card_compl (U ∪ V ∪ W)
  have h3 := Finset.card_union_add_card_inter V W
  have hex : Uᶜ.card + V.card + W.card = (V ∩ W).card + (U ∪ V ∪ W)ᶜ.card + 2 * (V ∪ W).card := by omega
  rw [← pow_add, ← pow_add, hex, pow_add, pow_add, pow_mul]
  norm_num

private lemma ite_sum_zero_sub {α : Type} [Fintype α] (p : Prop) [Decidable p] (f : α → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases hp : p <;> simp [hp]

private def tripleSub (J : Set ℝ) (d₀ cut h gap : ℝ) (n : ℕ) (m : Multiset ℕ)
    (U V W : Finset ↥(EightSecondProof.mLabels m)) : ℝ :=
  if ((∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J) ∧ Disjoint V U ∧ Disjoint W U then
    (Hat.mass n m U - d₀) * Hat.ramp h gap (Hat.mass n m V) *
      Hat.ramp h gap (Hat.mass n m W) * (-1 : ℝ) ^ (V ∩ W).card
  else 0

private lemma group_by_union_sub (J : Set ℝ) (d₀ cut h gap : ℝ) (n : ℕ) (m : Multiset ℕ)
    (f : Finset ↥(EightSecondProof.mLabels m) → ℝ) :
    (∑ S, markSub J d₀ cut h gap n (fun x => x.1.1) S * f S) =
      ∑ U, ∑ V, ∑ W, tripleSub J d₀ cut h gap n m U V W * f (U ∪ V ∪ W) := by
  have hexp (S : Finset ↥(EightSecondProof.mLabels m)) :
      markSub J d₀ cut h gap n (fun x => x.1.1) S =
        ∑ U, ∑ V, ∑ W, if U ∪ V ∪ W = S then tripleSub J d₀ cut h gap n m U V W else 0 := by
    have hp : S.powerset = Finset.univ.filter (fun t => t ⊆ S) := by ext t; simp
    simp only [markSub, hp, Finset.sum_filter, ite_sum_zero_sub]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ =>
      Finset.sum_congr rfl fun W _ => ?_
    by_cases heq : U ∪ V ∪ W = S
    · have hu : U ⊆ S := heq ▸ Finset.subset_union_left.trans Finset.subset_union_left
      have hv : V ⊆ S := heq ▸ Finset.subset_union_right.trans Finset.subset_union_left
      have hw : W ⊆ S := heq ▸ Finset.subset_union_right
      simp only [hu, hv, hw, heq, tripleSub, Hat.mass, and_true, ↓reduceIte]
      exact if_congr Iff.rfl rfl rfl
    · simp only [heq, and_false, ↓reduceIte, ite_self]
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun W _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma pieceSub_eq (J : Set ℝ) (d₀ cut h gap : ℝ) (n : ℕ) (m : Multiset ℕ) :
    pieceSub J d₀ cut h gap n m = Hat.Z (markSub J d₀ cut h gap) n m := by
  unfold Hat.Z
  rw [group_by_union_sub]
  unfold pieceSub
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hu : (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J
  · rw [if_pos hu, mul_assoc]
    unfold Hat.P
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun W _ => ?_
    by_cases hv : Disjoint V U
    · by_cases hw : Disjoint W U
      · rw [if_pos hv, if_pos hw, tripleSub, if_pos ⟨hu, hv, hw⟩,
          mul_assoc _ ((-1 : ℝ) ^ (V ∩ W).card), ← overlap_sign_sub hv hw]
        ring
      · simp only [tripleSub, hw, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [tripleSub, hv, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
  · simp only [tripleSub, hu, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma markSub_clipped_bound {l e d₀ cut h gap : ℝ} (hl0 : 0 ≤ l) (he1 : e ≤ 1)
    (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1) (hg : 0 < gap) (K : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |Hat.Z (Hat.clip (markSub (Set.Ico l e) d₀ cut h gap) K) n m| ≤ (8 : ℝ) ^ m.card := by
  let f (S : Finset ↥(EightSecondProof.mLabels m)) := if (8 : ℝ) ^ S.card ≤ K then (-1 : ℝ) ^ Sᶜ.card else 0
  have hf (S : Finset ↥(EightSecondProof.mLabels m)) : |f S| ≤ 1 := by
    unfold f; split <;> simp [abs_pow]
  have hsum : Hat.Z (Hat.clip (markSub (Set.Ico l e) d₀ cut h gap) K) n m =
      ∑ U, ∑ V, ∑ W, tripleSub (Set.Ico l e) d₀ cut h gap n m U V W * f (U ∪ V ∪ W) := by
    rw [← group_by_union_sub]
    unfold Hat.Z Hat.clip
    exact Finset.sum_congr rfl fun S _ => by simp [f, ite_mul, mul_ite]
  have hcount : (∑ _U : Finset ↥(EightSecondProof.mLabels m),
      ∑ _V : Finset ↥(EightSecondProof.mLabels m),
      ∑ _W : Finset ↥(EightSecondProof.mLabels m), (1 : ℝ)) = (8 : ℝ) ^ m.card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
      EightSecondProof.card_mLabels, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [hsum, ← hcount]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans ?_
  unfold tripleSub
  split
  next hv =>
    have hr (r t : ℝ) : |Hat.ramp r gap t| ≤ 1 := by
      obtain ⟨hr0, hr1⟩ := Hat.ramp_bound r gap t hg
      rwa [abs_of_nonneg hr0]
    have hdU : |Hat.mass n m U - d₀| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hv.1.2.1, hv.1.2.2]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hr _ _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hr _ _)).trans hdU)
  next => simp

private lemma pieceSub_bound {l e d₀ cut h gap : ℝ} (hl0 : 0 ≤ l) (he1 : e ≤ 1)
    (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1) (hg : 0 < gap) (n : ℕ) (m : Multiset ℕ) :
    |pieceSub (Set.Ico l e) d₀ cut h gap n m| ≤ (8 : ℝ) ^ m.card := by
  have hP (U : Finset ↥(EightSecondProof.mLabels m)) : |Hat.P h gap n m U| ≤ (2 : ℝ) ^ m.card := by
    unfold Hat.P
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ V : Finset ↥(EightSecondProof.mLabels m),
          |if Disjoint V U then (-1 : ℝ) ^ V.card * Hat.ramp h gap (Hat.mass n m V) else 0|
        ≤ ∑ _V : Finset ↥(EightSecondProof.mLabels m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun V _ => ?_
          split
          · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Hat.ramp_bound h gap _ hg).1]
            exact (Hat.ramp_bound h gap _ hg).2
          · norm_num
      _ = (2 : ℝ) ^ m.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
            EightSecondProof.card_mLabels, nsmul_eq_mul, mul_one]
          norm_cast
  unfold pieceSub
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ U : Finset ↥(EightSecondProof.mLabels m), _
      ≤ ∑ _U : Finset ↥(EightSecondProof.mLabels m), ((2 : ℝ) ^ m.card * (2 : ℝ) ^ m.card) := by
        refine Finset.sum_le_sum fun U _ => ?_
        split
        next hv =>
          have hdU : |Hat.mass n m U - d₀| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hv.2.1, hv.2.2]
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          calc |Hat.mass n m U - d₀| * |Hat.P h gap n m U| * |Hat.P h gap n m U|
              ≤ 1 * (2 : ℝ) ^ m.card * (2 : ℝ) ^ m.card :=
                mul_le_mul (mul_le_mul hdU (hP U) (abs_nonneg _) zero_le_one)
                  (hP U) (abs_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ m.card * (2 : ℝ) ^ m.card := by ring
        next => positivity
    _ = (8 : ℝ) ^ m.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
          EightSecondProof.card_mLabels, nsmul_eq_mul]
        have : (((2 ^ m.card : ℕ) : ℝ)) * ((2 : ℝ) ^ m.card * (2 : ℝ) ^ m.card) = (8 : ℝ) ^ m.card := by
          push_cast; rw [← mul_pow, ← mul_pow]; norm_num
        exact this

private lemma pieceSub_eq_plain_of_rough (J : Set ℝ) (d₀ cut h : ℝ)
    (hh : 0 < h) (hcut : h < cut) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ x ∈ m, h ≤ (x : ℝ) / n) :
    pieceSub J d₀ cut h h n m = Hat.Z (simpleSub J d₀ cut) n m := by
  have hp1 (U : Finset ↥(EightSecondProof.mLabels m)) : Hat.P h h n m U = 1 := by
    unfold Hat.P
    rw [Finset.sum_eq_single (∅ : Finset ↥(EightSecondProof.mLabels m))]
    · simp [Hat.mass, Hat.ramp, max_eq_left hh.le, div_self hh.ne']
    · intro V _ hV
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hV
      have hx_mem : x.1.1 ∈ m := Multiset.count_pos.mp
        (by have := (EightSecondProof.mem_mLabels m x.1).mp x.2; omega)
      have hmass : (x.1.1 : ℝ) / n ≤ Hat.mass n m V :=
        Finset.single_le_sum (f := fun y : ↥(EightSecondProof.mLabels m) => (y.1.1 : ℝ) / n)
          (fun _ _ => by positivity) hx
      have ht : h ≤ Hat.mass n m V := (hm x.1.1 hx_mem).trans hmass
      simp [Hat.ramp, max_eq_right (sub_nonpos.mpr ht)]
    · simp
  unfold pieceSub Hat.Z simpleSub
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hp1 U, mul_one, mul_one]
  dsimp only [Hat.mass]
  by_cases hu : (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ (∑ x ∈ U, (x.1.1 : ℝ) / n) ∈ J
  · simp only [div_eq_mul_inv, mul_comm] at hu ⊢
    split_ifs <;> first | ring | simp_all
  · simp only [div_eq_mul_inv, mul_comm] at hu ⊢
    split_ifs <;> first | ring | simp_all

private def indMark (I : Set ℝ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if (∀ x ∈ m, cut ≤ (x : ℝ) / n) ∧ (m.sum : ℝ) / n ∈ I then 1 else 0

private def PXSub (I : Set ℝ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(EightSecondProof.mLabels m),
    if (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m S ∈ I then (1 : ℝ) else 0

private def gateSub (d₀ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ x ∈ m, d₀ ≤ (x : ℝ) / n then (1 : ℝ) else 0

private def pieceSqSub (J : Set ℝ) (cut h : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  HatBox.bundle (indMark J cut n) (HatBox.probe h h n) (HatBox.probe h h n) m

private lemma pieceSqSub_eq (J : Set ℝ) (cut h : ℝ) (n : ℕ) (m : Multiset ℕ) :
    pieceSqSub J cut h n m =
      ∑ U : Finset ↥(EightSecondProof.mLabels m),
        if (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J then
          (Hat.P h h n m U) ^ 2
        else 0 := by
  unfold pieceSqSub HatBox.bundle
  let U_all : Finset ↥(TPLowSq.marks m) := Finset.univ
  have he := HatLayers.as_fin (TPLowSq.len m) U_all
    (fun a z => indMark J cut n a *
      (RemainderLift.tr (HatBox.probe h h n) z * RemainderLift.tr (HatBox.probe h h n) z))
  rw [TPLowSq.stored, show U_all.powerset = Finset.univ by
    ext S; exact iff_of_true (Finset.mem_powerset.mpr (Finset.subset_univ S)) (Finset.mem_univ S)] at he
  have hmark_eq : OddtwinHalfOddPeelingProof.mMark m
      (fun a z => indMark J cut n a *
        (RemainderLift.tr (HatBox.probe h h n) z * RemainderLift.tr (HatBox.probe h h n) z)) =
      HatLayers.mark m
      (fun a z => indMark J cut n a *
        (RemainderLift.tr (HatBox.probe h h n) z * RemainderLift.tr (HatBox.probe h h n) z)) := rfl
  rw [hmark_eq, ← he]
  have htr_all : ∀ U : Finset ↥(TPLowSq.marks m),
      RemainderLift.tr (HatBox.probe h h n) ((U_all \ U).val.map (TPLowSq.len m)) =
        Hat.P h h n m U := fun U => by
    change RemainderLift.tr (HatBox.probe h h n) ((Finset.univ \ U).val.map (TPLowSq.len m)) = _
    rw [HatBox.tr_eq]
    unfold Hat.P Hat.ramp Hat.mass
    refine Finset.sum_congr rfl fun V _ => ?_
    split_ifs <;> first | rfl | contradiction
  change (∑ U : Finset ↥(TPLowSq.marks m), _) = ∑ U : Finset ↥(TPLowSq.marks m), _
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [htr_all U, ← sq]
  have hcond : (∀ x ∈ U.val.map (TPLowSq.len m), cut ≤ (x : ℝ) / n) ↔
      (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) := by
    constructor
    · intro H x hx; exact H x.1.1 (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro H j hj; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hj; exact H x hx
  have hsum : ((U.val.map (TPLowSq.len m)).sum : ℝ) / n = Hat.mass n m U :=
    (HatLayers.mass_map n (TPLowSq.len m) U).symm
  unfold indMark
  have hiff : ((∀ x ∈ U.val.map (TPLowSq.len m), cut ≤ (x : ℝ) / n) ∧
      ((U.val.map (TPLowSq.len m)).sum : ℝ) / n ∈ J) ↔
      ((∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J) :=
    and_congr hcond (by rw [hsum])
  by_cases hu : (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m U ∈ J
  · rw [ite_eq_left (hiff.mpr hu), one_mul]; symm
    convert ite_eq_left hu using 0
    all_goals first | exact Classical.propDecidable _ | exact Iff.rfl
  · rw [ite_eq_right (fun h => hu (hiff.mp h)), zero_mul]; symm
    convert ite_eq_right hu using 0
    all_goals first | exact Classical.propDecidable _ | exact Iff.rfl

private lemma pieceSub_abs_le_pieceSqSub {l e d₀ cut h : ℝ} (hl0 : 0 ≤ l) (he1 : e ≤ 1)
    (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1) (n : ℕ) (m : Multiset ℕ) :
    |pieceSub (Set.Ico l e) d₀ cut h h n m| ≤ pieceSqSub (Set.Ico l e) cut h n m := by
  rw [pieceSqSub_eq]
  unfold pieceSub
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  split
  next hu =>
    have hdU : |Hat.mass n m U - d₀| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hu.2.1, hu.2.2]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      mul_assoc, ← sq, sq_abs]
    calc |Hat.mass n m U - d₀| * (Hat.P h h n m U) ^ 2
        ≤ 1 * (Hat.P h h n m U) ^ 2 := mul_le_mul_of_nonneg_right hdU (sq_nonneg _)
      _ = (Hat.P h h n m U) ^ 2 := one_mul _
  next => simp

private lemma simpleSub_abs_le_PXSub {a b c cut : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (m : Multiset ℕ) :
    |Hat.Z (simpleSub (Set.Ico a b) c cut) n m| ≤ PXSub (Set.Ico a b) cut n m := by
  unfold Hat.Z simpleSub PXSub
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine le_trans ?_ (by convert le_rfl : (if (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m S ∈ Set.Ico a b then (1 : ℝ) else 0) ≤ _)
  calc |simpleSub (Set.Ico a b) c cut n (fun x => x.1.1) S * (-1 : ℝ) ^ Sᶜ.card|
      = |simpleSub (Set.Ico a b) c cut n (fun x => x.1.1) S| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    _ ≤ if (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m S ∈ Set.Ico a b then 1 else 0 := by
        unfold simpleSub Hat.mass
        dsimp only
        by_cases hs : (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) ∧ (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
        · rw [ite_eq_left hs, ite_eq_left hs, abs_le]
          constructor <;> linarith [hs.2.1, hs.2.2, ha0, hb1, hc0, hc1]
        · rw [ite_eq_right hs, ite_eq_right hs, abs_zero]

private lemma PXSub_nn (I : Set ℝ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) :
    0 ≤ PXSub I cut n m :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma pieceSqSub_nn (J : Set ℝ) (cut h : ℝ) (n : ℕ) (m : Multiset ℕ) :
    0 ≤ pieceSqSub J cut h n m := by
  rw [pieceSqSub_eq]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma gateSub_nn (d₀ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    0 ≤ gateSub d₀ n m := by
  unfold gateSub; split_ifs <;> norm_num

private lemma PXSub_gate_bound (I : Set ℝ) (cut d₀ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |PXSub I cut n m * gateSub d₀ n m| ≤ 1 * (2 : ℝ) ^ m.card := by
  rw [one_mul, abs_mul, abs_of_nonneg (PXSub_nn I cut n m), abs_of_nonneg (gateSub_nn d₀ n m)]
  have hg1 : gateSub d₀ n m ≤ 1 := by unfold gateSub; split_ifs <;> norm_num
  have hpx : PXSub I cut n m ≤ (2 : ℝ) ^ m.card := by
    unfold PXSub
    calc ∑ S : Finset ↥(EightSecondProof.mLabels m), _
        ≤ ∑ _S : Finset ↥(EightSecondProof.mLabels m), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (2 : ℝ) ^ m.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
            EightSecondProof.card_mLabels, nsmul_eq_mul, mul_one]
          norm_cast
  exact (mul_le_of_le_one_right (PXSub_nn I cut n m) hg1).trans hpx

private lemma model_PXSub_gate_le {a b cut d₀ : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 19 / 40) (hcut : 0 < cut) (hd0 : 0 < d₀)
    {n : ℕ} (hn : 0 < n) (hcut_n : 2 ≤ cut * (n : ℝ)) (hd_n : 2 ≤ d₀ * (n : ℝ))
    (hba : 1 ≤ (b - a) * (n : ℝ)) (y : ℕ) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
      ((n : ℝ) * TPLowSq.weight p.parts) * (PXSub (Set.Ico a b) cut n p.parts * gateSub d₀ n p.parts)) ≤
      (16 / (cut * d₀)) * (b - a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let f1 (x : Multiset ℕ) : ℝ :=
    if (∀ j ∈ x, cut ≤ (j : ℝ) / n) ∧ (x.sum : ℝ) / n ∈ Set.Ico a b then 1 else 0
  let f2 (z : Multiset ℕ) : ℝ := if ∀ j ∈ z, d₀ ≤ (j : ℝ) / n then 1 else 0
  have hpoint (m : Multiset ℕ) :
      PXSub (Set.Ico a b) cut n m * gateSub d₀ n m ≤ HatLayers.mark m (fun x z => f1 x * f2 z) := by
    let U_all : Finset ↥(TPLowSq.marks m) := Finset.univ
    have he := HatLayers.as_fin (TPLowSq.len m) U_all (fun x z => f1 x * f2 z)
    rw [TPLowSq.stored, show U_all.powerset = Finset.univ by
      ext S; exact iff_of_true (Finset.mem_powerset.mpr (Finset.subset_univ S)) (Finset.mem_univ S)] at he
    rw [← he]
    unfold PXSub gateSub
    rw [Finset.sum_mul]
    change (∑ S : Finset ↥(TPLowSq.marks m), _) ≤ ∑ S : Finset ↥(TPLowSq.marks m), _
    refine Finset.sum_le_sum fun S _ => ?_
    have hf1_eq : f1 (S.val.map (TPLowSq.len m)) =
        if (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n m S ∈ Set.Ico a b then 1 else 0 := by
      have hc : (∀ j ∈ S.val.map (TPLowSq.len m), cut ≤ (j : ℝ) / n) ↔
          (∀ x ∈ S, cut ≤ (x.1.1 : ℝ) / n) := by
        constructor
        · intro H x hx; exact H x.1.1 (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
        · intro H j hj; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hj; exact H x hx
      have hs : ((S.val.map (TPLowSq.len m)).sum : ℝ) / n = Hat.mass n m S :=
        (HatLayers.mass_map n (TPLowSq.len m) S).symm
      dsimp only [f1]
      exact ite_eq_ite_of_iff (and_congr hc (by rw [hs])) (fun _ => rfl) (fun _ => rfl)
    rw [hf1_eq]
    by_cases hg : ∀ x ∈ m, d₀ ≤ (x : ℝ) / n
    · have hf2 : f2 ((U_all \ S).val.map (TPLowSq.len m)) = 1 := by
        refine ite_eq_left fun j hj => ?_
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hj
        exact hg x.1.1 (Multiset.count_pos.mp (by have := (EightSecondProof.mem_mLabels m x.1).mp x.2; omega))
      rw [ite_eq_left hg, mul_one, hf2, mul_one]
      convert le_rfl; exact Iff.rfl
    · rw [ite_eq_right hg, mul_zero]
      exact mul_nonneg (by split_ifs <;> norm_num) (by dsimp only [f2]; split_ifs <;> norm_num)
  have hstep1 :
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
        ((n : ℝ) * TPLowSq.weight p.parts) * (PXSub (Set.Ico a b) cut n p.parts * gateSub d₀ n p.parts)) ≤
      (n : ℝ) * HatLayers.P n (fun m => HatLayers.mark m (fun x z => f1 x * f2 z)) := by
    calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
              ((n : ℝ) * TPLowSq.weight p.parts) * HatLayers.mark p.parts (fun x z => f1 x * f2 z) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpoint p.parts)
              (mul_nonneg hn_pos.le (TPLowSq.weight_nonneg _))
      _ ≤ ∑ p : Nat.Partition n,
            ((n : ℝ) * TPLowSq.weight p.parts) * HatLayers.mark p.parts (fun x z => f1 x * f2 z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
              mul_nonneg (mul_nonneg hn_pos.le (TPLowSq.weight_nonneg _))
                (Multiset.sum_nonneg fun z hz => by
                  obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hz
                  exact mul_nonneg (by dsimp only [f1]; split_ifs <;> norm_num)
                    (by dsimp only [f2]; split_ifs <;> norm_num))
      _ = (n : ℝ) * HatLayers.P n (fun m => HatLayers.mark m (fun x z => f1 x * f2 z)) := by
            unfold HatLayers.P; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
  refine hstep1.trans ?_
  rw [HatLayers.factor, HatLayers.conv, Finset.mul_sum]
  let ld : ℕ := ⌈d₀ * (n : ℝ)⌉₊ - 1
  have hld_ge : d₀ * (n : ℝ) / 2 ≤ (ld : ℝ) := by
    have h1 : d₀ * (n : ℝ) ≤ (⌈d₀ * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hc1 : 1 ≤ ⌈d₀ * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have h2 : (ld : ℝ) = (⌈d₀ * (n : ℝ)⌉₊ : ℝ) - 1 := by
      dsimp only [ld]; rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have hld_pos : 0 < ld := by exact_mod_cast (show (0 : ℝ) < (ld : ℝ) by linarith)
  have hterm : ∀ v ∈ Finset.range (n + 1),
      (n : ℝ) * HatLayers.pair v (n - v) (fun x z => f1 x * f2 z) ≤
        if (v : ℝ) / (n : ℝ) ∈ Set.Ico a b then
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) * (4 / d₀)
        else 0 := by
    intro v hv
    have hv_le : v ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hpair_eq : HatLayers.pair v (n - v) (fun x z => f1 x * f2 z) =
        HatLayers.P v f1 * HatLayers.P (n - v) f2 := by
      unfold HatLayers.pair HatLayers.P
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair_eq]
    by_cases hmem : (v : ℝ) / (n : ℝ) ∈ Set.Ico a b
    · rw [if_pos hmem]
      have hf1_v : HatLayers.P v f1 =
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) := by
        unfold HatLayers.P f1
        refine Finset.sum_congr rfl fun p _ => by simp only [p.parts_sum, hmem, and_true]
      rw [hf1_v]
      have hnv_pos : 0 < n - v := by
        have hlt : (v : ℝ) < b * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmem.2
        have hbn : b * (n : ℝ) < (n : ℝ) := by nlinarith
        have hv_lt : v < n := by exact_mod_cast hlt.trans hbn
        omega
      have hf2_nv : HatLayers.P (n - v) f2 = HatDensity.R ld (n - v) := by
        unfold HatLayers.P HatDensity.R HatDensity.rgh f2
        refine Finset.sum_congr rfl fun p _ => by
          congr 1; exact if_congr (forall₂_congr fun j _ => ceil_sub_one_lt_iff hd0 hn) rfl rfl
      have hR_le : (n : ℝ) * HatLayers.P (n - v) f2 ≤ 4 / d₀ := by
        rw [hf2_nv]
        calc (n : ℝ) * HatDensity.R ld (n - v)
            ≤ (n : ℝ) * (1 / (ld : ℝ)) := mul_le_mul_of_nonneg_left (R_le_inv hld_pos hnv_pos) hn_pos.le
          _ ≤ (n : ℝ) * (2 / (d₀ * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
              rw [div_le_div_iff₀ (by exact_mod_cast hld_pos) (mul_pos hd0 hn_pos)]
              linarith
          _ = 2 / d₀ := by field_simp [hd0.ne', hn_pos.ne']
          _ ≤ 4 / d₀ := div_le_div_of_nonneg_right (by norm_num) hd0.le
      have hP_nn : 0 ≤ HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (TPLowSq.weight_nonneg _) (by dsimp only; split_ifs <;> norm_num)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hR_le hP_nn
    · rw [if_neg hmem]
      have hf1_0 : HatLayers.P v f1 = 0 := by
        unfold HatLayers.P f1
        refine Finset.sum_eq_zero fun p _ => by simp only [p.parts_sum, hmem, and_false, ite_false, mul_zero]
      rw [hf1_0, zero_mul, mul_zero]
  calc (∑ v ∈ Finset.range (n + 1), (n : ℝ) * HatLayers.pair v (n - v) (fun x z => f1 x * f2 z))
      ≤ ∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) * (4 / d₀) := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum hterm
    _ = (∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico a b),
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0)) * (4 / d₀) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((4 / cut) * (b - a)) * (4 / d₀) :=
        mul_le_mul_of_nonneg_right (sum_R_Ico_le_pos hcut ha hab hn hcut_n hba) (by positivity)
    _ = (16 / (cut * d₀)) * (b - a) := by ring

private lemma model_pieceSqSub_le {l e cut h : ℝ} (hl : 0 < l) (hle : l < e)
    (he : e ≤ 19 / 40) (hcut : 0 < cut) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (hcut_n : 2 ≤ cut * (n : ℝ)) (hel : 1 ≤ (e - l) * (n : ℝ)) (y : ℕ) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
      ((n : ℝ) * TPLowSq.weight p.parts) * pieceSqSub (Set.Ico l e) cut h n p.parts) ≤
      (4 / (cut * h)) * (e - l) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let f1 (x : Multiset ℕ) : ℝ := indMark (Set.Ico l e) cut n x
  let a1 : Fin 1 → ℝ := fun _ => 1
  have hp_eq (s : Multiset ℕ) :
      pieceSqSub (Set.Ico l e) cut h n s =
        HatLayers.mark s (fun x z => f1 x * (TPLowSq.A z (HatLayers.funRamp n h a1)) ^ 2) := by
    rw [pieceSqSub_eq]
    let U_all : Finset ↥(TPLowSq.marks s) := Finset.univ
    have he' := HatLayers.as_fin (TPLowSq.len s) U_all
      (fun x z => f1 x * (TPLowSq.A z (HatLayers.funRamp n h a1)) ^ 2)
    rw [TPLowSq.stored, show U_all.powerset = Finset.univ by
      ext S; exact iff_of_true (Finset.mem_powerset.mpr (Finset.subset_univ S)) (Finset.mem_univ S)] at he'
    rw [← he']
    change (∑ U : Finset ↥(TPLowSq.marks s), _) = ∑ U : Finset ↥(TPLowSq.marks s), _
    refine Finset.sum_congr rfl fun U _ => ?_
    have hpeel := HatLayers.peel_id n h (TPLowSq.len s) U a1
    have hpeel1 : HatLayers.peel n h (TPLowSq.len s) U 0 = Hat.P h h n s U := by
      unfold HatLayers.peel HatLayers.ramp Hat.P Hat.ramp
      refine Finset.sum_congr rfl fun V _ => ?_
      simp only [Nat.cast_zero, zero_add, one_mul, HatLayers.mass, Hat.mass]
      split_ifs <;> first | rfl | contradiction
    rw [Fin.sum_univ_one] at hpeel
    dsimp only [a1] at hpeel
    change (1 : ℝ) * HatLayers.peel n h (TPLowSq.len s) U 0 = _ at hpeel
    rw [one_mul, hpeel1] at hpeel
    have hcomp_eq : Uᶜ = U_all \ U := by ext x; simp [U_all]
    rw [hcomp_eq] at hpeel
    rw [← hpeel]
    have hc : (∀ j ∈ U.val.map (TPLowSq.len s), cut ≤ (j : ℝ) / n) ↔
        (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) := by
      constructor
      · intro H x hx; exact H x.1.1 (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro H j hj; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hj; exact H x hx
    have hs : ((U.val.map (TPLowSq.len s)).sum : ℝ) / n = Hat.mass n s U :=
      (HatLayers.mass_map n (TPLowSq.len s) U).symm
    unfold f1 indMark
    have hiff : ((∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n s U ∈ Set.Ico l e) ↔
        ((∀ j ∈ U.val.map (TPLowSq.len s), cut ≤ (j : ℝ) / n) ∧
          ((U.val.map (TPLowSq.len s)).sum : ℝ) / n ∈ Set.Ico l e) :=
      and_congr hc.symm (by rw [hs])
    by_cases hu : (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ Hat.mass n s U ∈ Set.Ico l e
    · rw [ite_eq_left (hiff.mp hu), one_mul]
      convert ite_eq_left hu using 0
      all_goals first | exact Classical.propDecidable _ | exact Iff.rfl
    · rw [ite_eq_right (fun h => hu (hiff.mpr h)), zero_mul]
      convert ite_eq_right hu using 0
      all_goals first | exact Classical.propDecidable _ | exact Iff.rfl
  have hstep1 :
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y < j),
        ((n : ℝ) * TPLowSq.weight p.parts) * pieceSqSub (Set.Ico l e) cut h n p.parts) ≤
      (n : ℝ) * HatLayers.P n (pieceSqSub (Set.Ico l e) cut h n) := by
    calc _ ≤ ∑ p : Nat.Partition n,
              ((n : ℝ) * TPLowSq.weight p.parts) * pieceSqSub (Set.Ico l e) cut h n p.parts :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
              mul_nonneg (mul_nonneg hn_pos.le (TPLowSq.weight_nonneg _)) (pieceSqSub_nn _ _ _ _ _)
      _ = (n : ℝ) * HatLayers.P n (pieceSqSub (Set.Ico l e) cut h n) := by
            unfold HatLayers.P; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
  refine hstep1.trans ?_
  rw [show pieceSqSub (Set.Ico l e) cut h n = _ from funext hp_eq,
    HatLayers.factor, HatLayers.conv, Finset.mul_sum]
  have hterm : ∀ v ∈ Finset.range (n + 1),
      (n : ℝ) * HatLayers.pair v (n - v) (fun x z => f1 x * (TPLowSq.A z (HatLayers.funRamp n h a1)) ^ 2) ≤
        if (v : ℝ) / (n : ℝ) ∈ Set.Ico l e then
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) * (1 / h)
        else 0 := by
    intro v hv
    have hpair_eq : HatLayers.pair v (n - v) (fun x z => f1 x * (TPLowSq.A z (HatLayers.funRamp n h a1)) ^ 2) =
        HatLayers.P v f1 * TPLowSq.E (n - v) (HatLayers.funRamp n h a1) := by
      unfold HatLayers.pair HatLayers.P TPLowSq.E
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair_eq]
    by_cases hmem : (v : ℝ) / (n : ℝ) ∈ Set.Ico l e
    · rw [if_pos hmem]
      have hf1_v : HatLayers.P v f1 =
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) := by
        unfold HatLayers.P f1 indMark
        refine Finset.sum_congr rfl fun p _ => by simp only [p.parts_sum, hmem, and_true]
      rw [hf1_v]
      have hnv_pos : 0 < n - v := by
        have hlt : (v : ℝ) < e * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmem.2
        have hen : e * (n : ℝ) < (n : ℝ) := by nlinarith
        have hv_lt : v < n := by exact_mod_cast hlt.trans hen
        omega
      have hen_le := HatLayers.energy hn hh a1 (n - v) hnv_pos
      rw [Fin.sum_univ_one] at hen_le
      dsimp only [a1] at hen_le
      rw [one_pow] at hen_le
      have hP_nn : 0 ≤ HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (TPLowSq.weight_nonneg _) (by dsimp only; split_ifs <;> norm_num)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hen_le hP_nn
    · rw [if_neg hmem]
      have hf1_0 : HatLayers.P v f1 = 0 := by
        unfold HatLayers.P f1 indMark
        refine Finset.sum_eq_zero fun p _ => by simp only [p.parts_sum, hmem, and_false, ite_false, mul_zero]
      rw [hf1_0, zero_mul, mul_zero]
  calc (∑ v ∈ Finset.range (n + 1),
          (n : ℝ) * HatLayers.pair v (n - v) (fun x z => f1 x * (TPLowSq.A z (HatLayers.funRamp n h a1)) ^ 2))
      ≤ ∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico l e),
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0) * (1 / h) := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum hterm
    _ = (∑ v ∈ (Finset.range (n + 1)).filter (fun v : ℕ => (v : ℝ) / (n : ℝ) ∈ Set.Ico l e),
          HatLayers.P v (fun s => if ∀ j ∈ s, cut ≤ (j : ℝ) / (n : ℝ) then 1 else 0)) * (1 / h) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((4 / cut) * (e - l)) * (1 / h) :=
        mul_le_mul_of_nonneg_right (sum_R_Ico_le_pos hcut hl hle hn hcut_n hel) (by positivity)
    _ = (4 / (cut * h)) * (e - l) := by ring

private lemma emp_pointwise_le {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : h ≠ 0)
    (f g F' G' : Multiset ℕ → ℝ)
    (hF : ∀ m, |f m| ≤ F' m) (hG : ∀ m, |g m| ≤ G' m) :
    |Hat.emp κ n s h f g| ≤ Hat.emp κ n s h F' G' := by
  have hp_ne : ringChar F ≠ 2 := by
    intro heq; apply h2
    have hz := CharP.cast_eq_zero F (ringChar F); rw [heq] at hz; simpa using hz
  have ho : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hp_ne)
  have hs_pos : 0 < Hat.sing h := by
    rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
    exact TubeSieve.sing_pos ho hh
  have hpre : 0 ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * Hat.sing h) := by positivity
  unfold Hat.emp
  rw [abs_mul, abs_of_nonneg hpre]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)) hpre
  dsimp only
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul (hF _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hF _))
  · simp

private lemma emp_sub_bound_strip (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {a b l e c d cutX cutY hh d₀ : ℝ}
    (ha : 1 / 3 ≤ a) (hab : a < b) (hb : b ≤ 19 / 40)
    (hl : 1 / 3 ≤ l) (hle : l < e) (he : e ≤ 19 / 40)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hcutX_pos : 0 < cutX) (hcutX_l : cutX < l) (hcutX_e : cutX + 2 * e < 1)
    (hcutY_pos : 0 < cutY) (hcutY_a : cutY < a) (hcutY_b : cutY + 2 * b < 1)
    (hh_pos : 0 < hh) (hh_lt : hh < cutY) (hR_lt : e + 2 * hh < 1 / 2)
    (hd0_pos : 0 < d₀) (hd0_lt : d₀ < l) (hd0_sum : d₀ + 2 * (e + 2 * hh) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, Hat.good (F := F) n s h →
        |Hat.emp κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico a b))
          (FruitG1.PrimeBand.Zc n d (Set.Ico l e))| ≤
          (64 / (cutX * d₀ * cutY * hh)) * (b - a) * (e - l) + ε := by
  have hp_ne : ringChar F ≠ 2 := by
    intro heq; apply h2
    have hz := CharP.cast_eq_zero F (ringChar F); rw [heq] at hz; simpa using hz
  have hp3 : 3 ≤ ringChar F := by have := (CharP.char_is_prime F (ringChar F)).two_le; omega
  have hq3 : 3 ≤ Fintype.card F := by
    have hdvd : ringChar F ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = ringChar F := CharP.eq F (CharP.addOrderOf_one F) inferInstance
      rw [← hord]; exact addOrderOf_dvd_card
    exact hp3.trans (Nat.le_of_dvd Fintype.card_pos hdvd)
  have ha0 : 0 ≤ a := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hl0 : 0 ≤ l := by linarith
  have he1 : e ≤ 1 := by linarith
  have hb_half : b < 1 / 2 := by linarith
  have he_half : e < 1 / 2 := by linarith
  let f := fun n => Hat.Z (simpleSub (Set.Ico a b) c cutX) n
  let g := fun n => Hat.Z (simpleSub (Set.Ico l e) d cutY) n
  let f0 := fun n m => FruitG1.PrimeBand.Zc n c (Set.Ico a b) m - f n m
  let g0 := fun n m => FruitG1.PrimeBand.Zc n d (Set.Ico l e) m - g n m
  let pc := fun n => pieceSub (Set.Ico l e) d cutY hh hh n
  let gp := fun n m => g n m - pc n m
  let fg_off := fun n m => f n m * (1 - gateSub d₀ n m)
  let fg_on := fun n m => f n m * gateSub d₀ n m
  let px_on := fun n m => PXSub (Set.Ico a b) cutX n m * gateSub d₀ n m
  let sq := fun n => pieceSqSub (Set.Ico l e) cutY hh n
  -- Term 1: emp(f0, Zc_J)
  have hv1 : Hat.Vanish (F := F) (fun κ n s h =>
      Hat.emp κ n s h (f0 n) (Hat.Z (simpleSub (Set.Ico l e) d 0) n)) :=
    Hat.peel F h2 cutX l e hcutX_pos hcutX_l hle hcutX_e f0 (simpleSub (Set.Ico l e) d 0)
      simpleSub_valid
      (fun n m hm => by
        dsimp only [f0, f]
        rw [← Z_simpleSub_zero_eq_Zc hb_half n]
        have heq : Hat.Z (simpleSub (Set.Ico a b) c 0) n m = Hat.Z (simpleSub (Set.Ico a b) c cutX) n m := by
          unfold Hat.Z simpleSub
          refine Finset.sum_congr rfl fun S _ => ?_
          have h0 : ∀ x ∈ S, (0 : ℝ) ≤ (x.1.1 : ℝ) / n := fun _ _ => by positivity
          have hc' : ∀ x ∈ S, cutX ≤ (x.1.1 : ℝ) / n := fun x _ => hm x.1.1
            (Multiset.count_pos.mp (by have := (EightSecondProof.mem_mLabels m x.1).mp x.2; omega))
          dsimp only [simpleSub]
          by_cases hm' : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
          · exact congrArg (· * (-1 : ℝ) ^ Sᶜ.card) (by rw [ite_eq_left ⟨h0, hm'⟩, ite_eq_left ⟨hc', hm'⟩])
          · exact congrArg (· * (-1 : ℝ) ^ Sᶜ.card) (by rw [ite_eq_right (fun t => hm' t.2), ite_eq_right (fun t => hm' t.2)])
        linarith)
      (Or.inr ⟨fun n m => by
        dsimp only [f0, f]
        rw [← Z_simpleSub_zero_eq_Zc hb_half n]
        have h1 := Z_simpleSub_bound ha0 hb1 hc.1 hc.2 (cut := 0) n m
        have h2' := Z_simpleSub_bound ha0 hb1 hc.1 hc.2 (cut := cutX) n m
        have h8 : (2 : ℝ) ^ m.card ≤ (8 : ℝ) ^ m.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hp8 : (0 : ℝ) ≤ (8 : ℝ) ^ m.card := by positivity
        exact (abs_sub _ _).trans (by linarith),
        simpleSub_bound hl0 he1 hd.1 hd.2⟩)
  -- Term 2: emp(g0, f)
  have hv2 : Hat.Vanish (F := F) (fun κ n s h => Hat.emp κ n s h (g0 n) (f n)) :=
    Hat.peel F h2 cutY a b hcutY_pos hcutY_a hab hcutY_b g0 (simpleSub (Set.Ico a b) c cutX)
      simpleSub_valid
      (fun n m hm => by
        dsimp only [g0, g]
        rw [← Z_simpleSub_zero_eq_Zc he_half n]
        have heq : Hat.Z (simpleSub (Set.Ico l e) d 0) n m = Hat.Z (simpleSub (Set.Ico l e) d cutY) n m := by
          unfold Hat.Z
          refine Finset.sum_congr rfl fun S _ => ?_
          have h0 : ∀ x ∈ S, (0 : ℝ) ≤ (x.1.1 : ℝ) / n := fun _ _ => by positivity
          have hc' : ∀ x ∈ S, cutY ≤ (x.1.1 : ℝ) / n := fun x _ => hm x.1.1
            (Multiset.count_pos.mp (by have := (EightSecondProof.mem_mLabels m x.1).mp x.2; omega))
          dsimp only [simpleSub]
          by_cases hm' : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico l e
          · exact congrArg (· * (-1 : ℝ) ^ Sᶜ.card) (by rw [ite_eq_left ⟨h0, hm'⟩, ite_eq_left ⟨hc', hm'⟩])
          · exact congrArg (· * (-1 : ℝ) ^ Sᶜ.card) (by rw [ite_eq_right (fun t => hm' t.2), ite_eq_right (fun t => hm' t.2)])
        linarith)
      (Or.inr ⟨fun n m => by
        dsimp only [g0, g]
        rw [← Z_simpleSub_zero_eq_Zc he_half n]
        have h1 := Z_simpleSub_bound hl0 he1 hd.1 hd.2 (cut := 0) n m
        have h2' := Z_simpleSub_bound hl0 he1 hd.1 hd.2 (cut := cutY) n m
        have h8 : (2 : ℝ) ^ m.card ≤ (8 : ℝ) ^ m.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hp8 : (0 : ℝ) ≤ (8 : ℝ) ^ m.card := by positivity
        exact (abs_sub _ _).trans (by linarith),
        simpleSub_bound ha0 hb1 hc.1 hc.2⟩)
  -- Term 3: emp(gp, f)
  have hv3 : Hat.Vanish (F := F) (fun κ n s h => Hat.emp κ n s h (gp n) (f n)) :=
    Hat.peel F h2 hh a b hh_pos (hh_lt.trans hcutY_a) hab (by linarith) gp (simpleSub (Set.Ico a b) c cutX)
      simpleSub_valid
      (fun n m hm => by
        dsimp only [gp, g, pc]
        rw [pieceSub_eq_plain_of_rough _ _ _ _ hh_pos hh_lt n m hm, sub_self])
      (Or.inr ⟨fun n m => by
        dsimp only [gp, g, pc]
        have h1 := Z_simpleSub_bound hl0 he1 hd.1 hd.2 (cut := cutY) n m
        have h2' := pieceSub_bound (cut := cutY) (h := hh) hl0 he1 hd.1 hd.2 hh_pos n m
        have h8 : (2 : ℝ) ^ m.card ≤ (8 : ℝ) ^ m.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hp8 : (0 : ℝ) ≤ (8 : ℝ) ^ m.card := by positivity
        exact (abs_sub _ _).trans (by linarith),
        simpleSub_bound ha0 hb1 hc.1 hc.2⟩)
  -- Term 4: emp(fg_off, pc)
  have hv4 : Hat.Vanish (F := F) (fun κ n s h =>
      Hat.emp κ n s h (fg_off n) (Hat.Z (markSub (Set.Ico l e) d cutY hh hh) n)) :=
    Hat.peel F h2 d₀ l (e + 2 * hh) hd0_pos hd0_lt (by linarith) hd0_sum
      fg_off (markSub (Set.Ico l e) d cutY hh hh)
      (markSub_valid hh_pos hh_pos)
      (fun n m hm => by dsimp only [fg_off, gateSub]; rw [if_pos hm, sub_self, mul_zero])
      (Or.inl ⟨fun n m => by
        dsimp only [fg_off, gateSub]
        by_cases h0 : ∀ x ∈ m, d₀ ≤ (x : ℝ) / n
        · rw [if_pos h0, sub_self, mul_zero, abs_zero]; positivity
        · rw [if_neg h0, sub_zero, mul_one]
          exact (Z_simpleSub_bound ha0 hb1 hc.1 hc.2 n m).trans (by linarith [pow_pos (by norm_num : (0:ℝ)<2) m.card]),
        markSub_bound hl0 he1 hd.1 hd.2 hh_pos,
        markSub_clipped_bound hl0 he1 hd.1 hd.2 hh_pos⟩)
  -- Term 5: HatBox.vanishBundle for (sq, px_on)
  have hsq_high : ∀ (n : ℕ) (m : Multiset ℕ), e + 2 * hh < (m.sum : ℝ) / n →
      RemainderLift.tr (sq n) m = 0 := fun n m hm =>
    HatBox.bundle_high n (indMark (Set.Ico l e) cutY n) (HatBox.probe hh hh n) (HatBox.probe hh hh n)
      e hh
      (fun m' hnz => by
        unfold indMark at hnz; split at hnz
        next h' => exact h'.2.2.le
        next => exact (hnz rfl).elim)
      (fun m' hnz => HatBox.probe_sup le_rfl hh n m' hnz)
      (fun m' hnz => HatBox.probe_sup le_rfl hh n m' hnz)
      m (by linarith)
  have hsq_bd : ∀ (n : ℕ) (m : Multiset ℕ), |RemainderLift.tr (sq n) m| ≤ (8 : ℝ) ^ m.card :=
    fun n m => HatBox.bundle_bd _ _ _
      (fun _ => by unfold indMark; split_ifs <;> norm_num)
      (HatBox.probe_bd hh hh hh_pos n)
      (HatBox.probe_bd hh hh hh_pos n) m
  have hv5 := HatBox.vanishBundle (F := F) hq3 (R := e + 2 * hh) (C := 1)
    (by linarith) hR_lt zero_le_one sq px_on hsq_high hsq_bd (PXSub_gate_bound _ _ _ )
  obtain ⟨k1, hk1, H1⟩ := hv1 (ε / 5) (by positivity)
  obtain ⟨k2, hk2, H2⟩ := Hat.van_flip F h2 g0 f hv2 (ε / 5) (by positivity)
  obtain ⟨k3, hk3, H3⟩ := Hat.van_flip F h2 gp f hv3 (ε / 5) (by positivity)
  obtain ⟨k4, hk4, H4⟩ := hv4 (ε / 5) (by positivity)
  obtain ⟨k5, hk5, H5⟩ := hv5 (ε / 5) (by positivity)
  refine ⟨min (min (min k1 k2) (min k3 k4)) (min k5 (1 / 2)), by positivity, fun κ hκ0 hκk => ?_⟩
  have hκ1 : κ ≤ k1 := hκk.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ2 : κ ≤ k2 := hκk.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ3 : κ ≤ k3 := hκk.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hκ4 : κ ≤ k4 := hκk.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hκ5 : κ ≤ k5 := hκk.trans ((min_le_right _ _).trans (min_le_left _ _))
  let N_big : ℕ := max 1 (max (max ⌈2 / cutX⌉₊ ⌈2 / cutY⌉₊)
    (max ⌈2 / d₀⌉₊ (max ⌈1 / (b - a)⌉₊ ⌈1 / (e - l)⌉₊)))
  filter_upwards [H1 κ hκ0 hκ1, H2 κ hκ0 hκ2, H3 κ hκ0 hκ3, H4 κ hκ0 hκ4, H5 κ hκ0 hκ5,
    Filter.eventually_ge_atTop N_big] with n hn1 hn2 hn3 hn4 hn5 hnN
  have hn_pos : 0 < n := (le_max_left 1 _).trans hnN
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hget : ∀ {t : ℝ}, 0 < t → ⌈t⌉₊ ≤ n → t ≤ (n : ℝ) := fun ht hle =>
    (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hcutX_n : 2 ≤ cutX * (n : ℝ) := by
    have h1 := hget (by positivity) ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right 1 _)).trans hnN)
    linarith [(div_le_iff₀ hcutX_pos).mp h1]
  have hcutY_n : 2 ≤ cutY * (n : ℝ) := by
    have h1 := hget (by positivity) ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right 1 _)).trans hnN)
    linarith [(div_le_iff₀ hcutY_pos).mp h1]
  have hd0_n : 2 ≤ d₀ * (n : ℝ) := by
    have h1 := hget (by positivity) ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hnN)
    linarith [(div_le_iff₀ hd0_pos).mp h1]
  have hba_n : 1 ≤ (b - a) * (n : ℝ) := by
    have h1 := hget (by positivity) (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hnN)
    linarith [(div_le_iff₀ (sub_pos.mpr hab)).mp h1]
  have hel_n : 1 ≤ (e - l) * (n : ℝ) := by
    have h1 := hget (by positivity) (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hnN)
    linarith [(div_le_iff₀ (sub_pos.mpr hle)).mp h1]
  intro s h hgood
  have hdecomp :
      Hat.emp κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico a b)) (FruitG1.PrimeBand.Zc n d (Set.Ico l e)) =
        Hat.emp κ n s h (f0 n) (Hat.Z (simpleSub (Set.Ico l e) d 0) n) +
        Hat.emp κ n s h (f n) (g0 n) +
        Hat.emp κ n s h (f n) (gp n) +
        Hat.emp κ n s h (fg_off n) (Hat.Z (markSub (Set.Ico l e) d cutY hh hh) n) +
        Hat.emp κ n s h (fg_on n) (pc n) := by
    rw [← Z_simpleSub_zero_eq_Zc he_half n, show Hat.Z (markSub (Set.Ico l e) d cutY hh hh) n = pc n from
      (funext (pieceSub_eq _ _ _ _ _ n)).symm]
    dsimp only [Hat.emp]
    simp only [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    split
    · dsimp only [f0, g0, gp, fg_off, fg_on]
      rw [Z_simpleSub_zero_eq_Zc he_half n]; ring
    · ring
  rw [hdecomp]
  have ht5 : |Hat.emp κ n s h (fg_on n) (pc n)| ≤
      (64 / (cutX * d₀ * cutY * hh)) * (b - a) * (e - l) + ε / 5 := by
    have hpt : |Hat.emp κ n s h (fg_on n) (pc n)| ≤ Hat.emp κ n s h (px_on n) (sq n) :=
      emp_pointwise_le h2 κ n s h hgood.1 _ _ _ _
        (fun m => by
          dsimp only [fg_on, px_on]
          rw [abs_mul, abs_of_nonneg (gateSub_nn d₀ n m)]
          exact mul_le_mul_of_nonneg_right (simpleSub_abs_le_PXSub ha0 hb1 hc.1 hc.2 n m) (gateSub_nn d₀ n m))
        (fun m => pieceSub_abs_le_pieceSqSub hl0 he1 hd.1 hd.2 n m)
    have hsw : Hat.emp κ n s h (px_on n) (sq n) =
        empRaw κ n s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) (sq n) (px_on n) := by
      rw [emp_swap h2 κ n s h _ _ hgood, emp_eq_empRaw]
    have hgood' : (-Polynomial.C ((s : F)⁻¹) * h) ∈ DswCubicOT.admissibleShift F n s⁻¹ := by
      have hg := MinimalCell.good_inverse s h hgood
      exact ⟨hg.1, hg.2⟩
    have h5' := hn5 s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) hgood'
    have hmod_le : modelMeasure κ n (sq n) * modelMeasure κ n (px_on n) ≤
        (64 / (cutX * d₀ * cutY * hh)) * (b - a) * (e - l) := by
      rw [← MinimalCell.model_bridge, ← MinimalCell.model_bridge]
      have h1 := model_pieceSqSub_le (by linarith) hle he hcutY_pos hh_pos hn_pos hcutY_n hel_n
        (roughCutoff κ n)
      have h2' := model_PXSub_gate_le (by linarith) hab hb hcutX_pos hd0_pos hn_pos hcutX_n hd0_n hba_n
        (roughCutoff κ n)
      have hnn1 : 0 ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => ∀ j ∈ p.parts, roughCutoff κ n < j),
          ((n : ℝ) * ∏ j ∈ p.parts.toFinset,
            ((j : ℝ) ^ (p.parts.count j) * ((p.parts.count j).factorial : ℝ))⁻¹) * sq n p.parts :=
        Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg hn_posR.le (TPLowSq.weight_nonneg _)) (pieceSqSub_nn _ _ _ _ _)
      have hnn2 : 0 ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => ∀ j ∈ p.parts, roughCutoff κ n < j),
          ((n : ℝ) * ∏ j ∈ p.parts.toFinset,
            ((j : ℝ) ^ (p.parts.count j) * ((p.parts.count j).factorial : ℝ))⁻¹) * px_on n p.parts :=
        Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg hn_posR.le (TPLowSq.weight_nonneg _))
          (mul_nonneg (PXSub_nn _ _ _ _) (gateSub_nn _ _ _))
      calc _ ≤ ((4 / (cutY * hh)) * (e - l)) * ((16 / (cutX * d₀)) * (b - a)) :=
            mul_le_mul h1 h2' hnn2 (by positivity)
        _ = (64 / (cutX * d₀ * cutY * hh)) * (b - a) * (e - l) := by ring
    refine hpt.trans ?_
    rw [hsw]
    have hsub := (abs_le.mp h5').2
    linarith
  have h1' := hn1 s h hgood
  have h2' := hn2 s h hgood
  have h3' := hn3 s h hgood
  have h4' := hn4 s h hgood
  have htri : ∀ x1 x2 x3 x4 x5 : ℝ, |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| :=
    fun x1 x2 x3 x4 x5 =>
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  exact (htri _ _ _ _ _).trans (by linarith [h1', h2', h3', h4', ht5])

def stripConst (i j : ℕ) : ℝ :=
  let A : ℝ := (7200 - 2 * (j + 1) : ℕ)
  let B : ℝ := (7200 - 2 * (i + 1) : ℕ)
  let ξ : ℝ := min (A / (2 * 7200)) ((6 * B - A) / (12 * 7200))
  let cutX : ℝ := A / 7200 - ξ
  let cutY : ℝ := B / 7200 - ξ
  let hh : ℝ := cutX / 8
  let d₀ : ℝ := cutX / 2
  64 / (cutX * d₀ * cutY * hh)

theorem stripConst_pos {i j : ℕ} (hi : i < 3420) (hji : j ≤ i) (h8j : 8 * j ≥ 3 * 7200) : 0 < stripConst i j := by
  unfold stripConst
  have hA : (360 : ℝ) ≤ ((7200 - 2 * (j + 1) : ℕ) : ℝ) := by exact_mod_cast (show 360 ≤ 7200 - 2 * (j + 1) by omega)
  have hB : (360 : ℝ) ≤ ((7200 - 2 * (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 360 ≤ 7200 - 2 * (i + 1) by omega)
  have h6BA : ((7200 - 2 * (j + 1) : ℕ) : ℝ) < 6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 7200 - 2 * (j + 1) < 6 * (7200 - 2 * (i + 1)) by omega)
  have hξ_le : min (((7200 - 2 * (j + 1) : ℕ) : ℝ) / (2 * 7200))
      ((6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) - ((7200 - 2 * (j + 1) : ℕ) : ℝ)) / (12 * 7200)) ≤
      ((7200 - 2 * (j + 1) : ℕ) : ℝ) / (2 * 7200) := min_le_left _ _
  have hξ_le2 : min (((7200 - 2 * (j + 1) : ℕ) : ℝ) / (2 * 7200))
      ((6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) - ((7200 - 2 * (j + 1) : ℕ) : ℝ)) / (12 * 7200)) ≤
      (6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) - ((7200 - 2 * (j + 1) : ℕ) : ℝ)) / (12 * 7200) := min_le_right _ _
  have hcutX : 0 < ((7200 - 2 * (j + 1) : ℕ) : ℝ) / 7200 -
      min (((7200 - 2 * (j + 1) : ℕ) : ℝ) / (2 * 7200))
        ((6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) - ((7200 - 2 * (j + 1) : ℕ) : ℝ)) / (12 * 7200)) := by linarith
  have hcutY : 0 < ((7200 - 2 * (i + 1) : ℕ) : ℝ) / 7200 -
      min (((7200 - 2 * (j + 1) : ℕ) : ℝ) / (2 * 7200))
        ((6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) - ((7200 - 2 * (j + 1) : ℕ) : ℝ)) / (12 * 7200)) := by linarith
  positivity

theorem thin_strip_bound (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420) (h8j : 8 * j ≥ 3 * 7200)
    {a b l e c d : ℝ}
    (ha_lo : (i : ℝ) / 7200 ≤ a) (hab : a < b) (hb_hi : b ≤ (i + 1 : ℝ) / 7200)
    (hl_lo : (j : ℝ) / 7200 ≤ l) (hle : l < e) (he_hi : e ≤ (j + 1 : ℝ) / 7200)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, Hat.good (F := F) n s h →
        |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico a b))
          (FruitG1.PrimeBand.Zc n d (Set.Ico l e))| ≤
          stripConst i j * (b - a) * (e - l) + ε := by
  let A : ℝ := (7200 - 2 * (j + 1) : ℕ)
  let B : ℝ := (7200 - 2 * (i + 1) : ℕ)
  let ξ : ℝ := min (A / (2 * 7200)) ((6 * B - A) / (12 * 7200))
  let cutX : ℝ := A / 7200 - ξ
  let cutY : ℝ := B / 7200 - ξ
  let hh : ℝ := cutX / 8
  let d₀ : ℝ := cutX / 2
  have hA_eq : A = 7200 - 2 * ((j : ℝ) + 1) := by
    dsimp only [A]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hB_eq : B = 7200 - 2 * ((i : ℝ) + 1) := by
    dsimp only [B]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hjR : (2700 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2700 ≤ j by omega)
  have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hiR : (i : ℝ) ≤ 3419 := by exact_mod_cast (show i ≤ 3419 by omega)
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have h6BA : A < 6 * B := by linarith
  have hξ_pos : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξ_1 : ξ ≤ A / (2 * 7200) := min_le_left _ _
  have hξ_2 : ξ ≤ (6 * B - A) / (12 * 7200) := min_le_right _ _
  have hcutX_pos : 0 < cutX := by dsimp only [cutX]; linarith
  have hcutY_pos : 0 < cutY := by dsimp only [cutY]; linarith
  have hcutX_l : cutX < l := by dsimp only [cutX]; linarith
  have hcutX_e : cutX + 2 * e < 1 := by dsimp only [cutX]; linarith
  have hcutY_a : cutY < a := by dsimp only [cutY]; linarith
  have hcutY_b : cutY + 2 * b < 1 := by dsimp only [cutY]; linarith
  have hh_pos : 0 < hh := by dsimp only [hh]; linarith
  have hh_lt : hh < cutY := by dsimp only [hh, cutX, cutY]; linarith
  have hR_lt : e + 2 * hh < 1 / 2 := by dsimp only [hh, cutX]; linarith
  have hd0_pos : 0 < d₀ := by dsimp only [d₀]; linarith
  have hd0_lt : d₀ < l := by dsimp only [d₀]; linarith
  have hd0_sum : d₀ + 2 * (e + 2 * hh) < 1 := by dsimp only [d₀, hh]; linarith
  have ha13 : 1 / 3 ≤ a := by linarith
  have hb19 : b ≤ 19 / 40 := by linarith
  have hl13 : 1 / 3 ≤ l := by linarith
  have he19 : e ≤ 19 / 40 := by linarith
  obtain ⟨k_e, hk_e, H_e⟩ := emp_sub_bound_strip F h2 ha13 hab hb19 hl13 hle he19 hc hd
    hcutX_pos hcutX_l hcutX_e hcutY_pos hcutY_a hcutY_b hh_pos hh_lt hR_lt hd0_pos hd0_lt hd0_sum
    (ε := ε / 2) (by positivity)
  obtain ⟨k₁, hk₁, mod₁⟩ := OddtwinFourMarginCellProof.model_bound_on_box a b c
    (by linarith) hab hb19 hc.1 hc.2 (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₂, hk₂, mod₂⟩ := OddtwinFourMarginCellProof.model_bound_on_box l e d
    (by linarith) hle (by linarith) hd.1 hd.2 (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨min (min k₁ k₂) k_e, by positivity, fun κ hκ0 hκk => ?_⟩
  have hκ1 : κ ≤ k₁ := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ2 : κ ≤ k₂ := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκe : κ ≤ k_e := hκk.trans (min_le_right _ _)
  filter_upwards [H_e κ hκ0 hκe, mod₁ κ hκ0 hκ1, mod₂ κ hκ0 hκ2] with n hn hm1 hm2
  intro s h hgood
  have h1 := hn s h hgood
  have h2_emp : |Hat.emp κ n s h (FruitG1.PrimeBand.Zc n d (Set.Ico l e))
      (FruitG1.PrimeBand.Zc n c (Set.Ico a b))| ≤ stripConst i j * (b - a) * (e - l) + ε / 2 := by
    rw [emp_swap h2 κ n s h _ _ hgood]
    exact hn s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) (MinimalCell.good_inverse s h hgood)
  have hZc_eq (a' b' c' : ℝ) (n' : ℕ) :
      FruitG1.PrimeBand.Zc n' c' (Set.Ico a' b') = OddtwinFourMarginCellProof.ZcBox n' a' b' c' := by
    funext m
    unfold FruitG1.PrimeBand.Zc OddtwinFourMarginCellProof.ZcBox
      partLabels partWeight OddtwinFourMarginCellProof.mLabels
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only
    split_ifs <;> rfl
  have hmod : |Hat.model κ n (FruitG1.PrimeBand.Zc n c (Set.Ico a b)) *
      Hat.model κ n (FruitG1.PrimeBand.Zc n d (Set.Ico l e))| ≤ ε / 2 := by
    rw [hZc_eq, hZc_eq, abs_mul]
    have hm1' : |Hat.model κ n (OddtwinFourMarginCellProof.ZcBox n a b c)| ≤ Real.sqrt (ε / 2) := hm1
    have hm2' : |Hat.model κ n (OddtwinFourMarginCellProof.ZcBox n l e d)| ≤ Real.sqrt (ε / 2) := hm2
    exact (mul_le_mul hm1' hm2' (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, Real.sq_sqrt (by positivity)])
  have hst_eq : 64 / (cutX * d₀ * cutY * hh) = stripConst i j := rfl
  rw [hst_eq] at h1
  unfold Hat.D Hat.dir
  rw [mul_comm (Hat.model κ n (FruitG1.PrimeBand.Zc n d (Set.Ico l e)))]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2_emp
  have hm' := abs_le.mp hmod
  exact abs_le.mpr (by constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hm'.1, hm'.2])

end OddtwinSevenDiscardedCellsCore
