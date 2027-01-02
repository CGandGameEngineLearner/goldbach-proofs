import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.Bo5

/-
Finite Fourier truncation, `wordMat` strong limit, uniform operator/free tail bounds,
and complete proof of Conjunct 2 (`conjunct2_bo5`, Eq. (Bo5)).
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

private lemma unitU_apply_of_card_ne_b5t {l : ℕ} (s : ℝ) {A B : Q l} (h : A.card ≠ B.card) :
    unitU l s A B = 0 := by
  unfold unitU; rw [ex_apply]
  have hz : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) *
      (((Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) • H l) ^ n) A B = 0 := fun n => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, H_pow_card_eq_zero h, mul_zero, mul_zero]
  simp_rw [hz]; exact tsum_zero

private lemma op_zero_apply_of_card_ne_b5t {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card + 1) :
    op l 0 g A B = 0 := by
  unfold op; rw [ite_eq_left rfl]; exact create_zero_of_card_ne g h

private lemma op_one_apply_of_card_ne_b5t {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card + 1 ≠ B.card) :
    op l 1 g A B = 0 := by
  unfold op; rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
  exact ann_zero_of_card_ne g h

private lemma op_two_apply_of_card_ne_b5t {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card) :
    op l 2 g A B = 0 := by
  unfold op; rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
  exact dens_zero_of_card_ne g h

private lemma op_zero_apply_block_b5t {l p : ℕ} (g : Tor3 → ℂ)
    (A : FerroSpinGap.HSec l (p + 1)) (B : FerroSpinGap.HSec l p) :
    op l 0 g A.1 B.1 = createSec l p g A B := by
  unfold op; rw [ite_eq_left rfl]; exact create_block_eq g A B

private lemma op_one_apply_block_b5t {l p : ℕ} (g : Tor3 → ℂ)
    (A : FerroSpinGap.HSec l p) (B : FerroSpinGap.HSec l (p + 1)) :
    op l 1 g A.1 B.1 = annSec l p g A B := by
  unfold op; rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
  exact ann_block_eq g A B

private lemma op_two_apply_block_b5t {l p : ℕ} (g : Tor3 → ℂ)
    (A B : FerroSpinGap.HSec l p) :
    op l 2 g A.1 B.1 = densSec l p g A B := by
  unfold op; rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
  exact dens_block_eq g A B

private lemma w_nonneg_b5t (sel : Bool) (t b : ℝ) (a : O) : 0 ≤ w sel t b a := by
  unfold w; cases sel <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Real.exp_nonneg _
  · split_ifs <;> positivity

private lemma summable_shift_of_inj (φ : K → O) (hφ_inj : Function.Injective φ)
    (F : K → ℝ) (hF0 : ∀ k, 0 ≤ F k) (hFs : Summable F) :
    ∃ G0 : O → ℝ, (∀ k, G0 (φ k) = F k) ∧ (∀ a, (∀ k, φ k ≠ a) → G0 a = 0) ∧
      Summable G0 ∧ ∑' a : O, G0 a = ∑' k : K, F k := by
  let G0 : O → ℝ := fun a => if hex : ∃ k : K, φ k = a then F (Classical.choose hex) else 0
  have hG0_eq : ∀ k : K, G0 (φ k) = F k := fun k => by
    dsimp only [G0]
    have hex : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    rw [dite_eq_left hex, hφ_inj (Classical.choose_spec hex)]
  have hG0_zero : ∀ a : O, (∀ k : K, φ k ≠ a) → G0 a = 0 := fun a hno => by
    dsimp only [G0]; exact dite_eq_right fun ⟨k, hk⟩ => hno k hk
  have hG0_nn : ∀ a : O, 0 ≤ G0 a := fun a => by
    dsimp only [G0]
    by_cases hex : ∃ k, φ k = a
    · rw [dite_eq_left hex]; exact hF0 _
    · change (0 : ℝ) ≤ if hex' : ∃ k, φ k = a then F (Classical.choose hex') else 0
      rw [dite_eq_right hex]
  have hG0_s : Summable G0 := by
    refine summable_of_sum_le (c := ∑' k : K, F k) hG0_nn fun s => ?_
    let P : O → Prop := fun a => ∃ k : K, φ k = a
    let sf : Finset O := s.filter P
    have hP : ∀ a ∈ sf, ∃ k : K, φ k = a := fun a ha => (Finset.mem_filter.mp ha).2
    let sK : Finset K := sf.attach.image fun a => Classical.choose (hP a.1 a.2)
    have hsub_eq : ∑ a ∈ s, G0 a = ∑ a ∈ sf, G0 a :=
      (Finset.sum_subset (Finset.filter_subset P s) fun a ha hnot =>
        hG0_zero a fun k hk => hnot (Finset.mem_filter.mpr ⟨ha, k, hk⟩)).symm
    have hbij : ∑ a ∈ sf, G0 a = ∑ k ∈ sK, F k := by
      rw [← Finset.sum_attach sf G0]; symm
      refine Finset.sum_bij (fun k hk => ⟨φ k, by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hk
        have hspec := Classical.choose_spec (hP a.1 a.2)
        rw [← ha, hspec]; exact a.2⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ he => hφ_inj (congrArg Subtype.val he))
        (fun a _ => ⟨Classical.choose (hP a.1 a.2),
          Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩,
          Subtype.ext (Classical.choose_spec (hP a.1 a.2))⟩)
        (fun k _ => (hG0_eq k).symm)
    exact (hsub_eq.trans hbij).le.trans (hFs.sum_le_tsum sK fun k _ => hF0 k)
  have hts : ∑' a : O, G0 a = ∑' k : K, F k := by
    have h1 : ∑' k : K, G0 (φ k) = ∑' a : O, G0 a :=
      hφ_inj.tsum_eq fun a hne => by
        by_contra h; exact hne (hG0_zero a fun k hk => h ⟨k, hk⟩)
    exact h1.symm.trans (tsum_congr hG0_eq)
  exact ⟨G0, hG0_eq, hG0_zero, hG0_s, hts⟩

private lemma summable_prod_fst_of_nonneg {α β : Type*} {f : α × β → ℝ}
    (hf : ∀ p, 0 ≤ f p) (hs : Summable f) : Summable (fun a : α => ∑' b : β, f (a, b)) :=
  ((summable_prod_of_nonneg hf).mp hs).2

private lemma summable_graph_nonneg {α β : Type*} (φ : β → α) (F : β → ℝ)
    (hF0 : ∀ b, 0 ≤ F b) (hFs : Summable F) :
    Summable (fun p : α × β => if p.1 = φ p.2 then F p.2 else 0) :=
  summable_of_sum_le (c := ∑' b : β, F b) (fun _ => by split_ifs <;> [exact hF0 _; exact le_rfl]) fun s => by
    let s2 := s.image Prod.snd
    calc ∑ p ∈ s, (if p.1 = φ p.2 then F p.2 else 0)
        ≤ ∑ b ∈ s2, F b := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s2) (g := Prod.snd)
            (fun p hp => Finset.mem_image_of_mem _ hp)]
          refine Finset.sum_le_sum fun b _ => ?_
          have hle1 : (s.filter fun p => p.2 = b ∧ p.1 = φ b).card ≤ 1 :=
            Finset.card_le_one.mpr fun p1 hp1 p2 hp2 =>
              Prod.ext ((Finset.mem_filter.mp hp1).2.2.trans (Finset.mem_filter.mp hp2).2.2.symm)
                ((Finset.mem_filter.mp hp1).2.1.trans (Finset.mem_filter.mp hp2).2.1.symm)
          calc ∑ p ∈ s.filter (fun p => p.2 = b), (if p.1 = φ p.2 then F p.2 else 0)
              = ∑ p ∈ s.filter (fun p => p.2 = b), (if p.1 = φ b then F b else 0) :=
                Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            _ = ∑ p ∈ (s.filter fun p => p.2 = b).filter (fun p => p.1 = φ b), F b :=
                (Finset.sum_filter _ _).symm
            _ = (((s.filter fun p => p.2 = b).filter (fun p => p.1 = φ b)).card : ℝ) * F b := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * F b := mul_le_mul_of_nonneg_right (by
                rw [Finset.filter_filter]; exact_mod_cast hle1) (hF0 b)
            _ = F b := one_mul _
      _ ≤ ∑' b : β, F b := hFs.sum_le_tsum s2 fun b _ => hF0 b

private lemma sum_embedSec_mul_b5t {l p : ℕ} (f : Q l → ℂ) (v : FerroSpinGap.HSec l p → ℂ) :
    ∑ B : Q l, f B * embedSec l p v B = ∑ B : FerroSpinGap.HSec l p, f B.1 * v B := by
  have hrw : ∀ B : Q l, f B * embedSec l p v B =
      if B.card = p then (if h : B.card = p then f B * v ⟨B, h⟩ else 0) else 0 := fun B => by
    unfold embedSec; by_cases h : B.card = p
    · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h, mul_zero]
  simp_rw [hrw]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun B : Q l => B.card = p)]
  exact Finset.sum_bij (fun B hB => ⟨B, (Finset.mem_filter.mp hB).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun B _ => ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
    (fun B hB => by rw [dite_eq_left (Finset.mem_filter.mp hB).2])

private lemma integral_finset_sum_b5t {ι : Type*} (μ : MeasureTheory.Measure Tor3)
    (s : Finset ι) (f : ι → Tor3 → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    have hint_s : MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
      have hgen : ∀ (t : Finset ι), (∀ i ∈ t, MeasureTheory.Integrable (f i) μ) →
          MeasureTheory.Integrable (fun x => ∑ i ∈ t, f i x) μ := fun t ht => by
        induction t using Finset.induction with
        | empty => simp
        | insert b t hb iht =>
          have h1 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x :=
            funext fun x => Finset.sum_insert hb
          rw [h1]
          exact (ht b (Finset.mem_insert_self _ _)).add
            (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
      exact hgen s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self _ _)) hint_s,
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_eMode_b5t (q : K) :
    Continuous (fun x : Tor3 =>
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (q i : ℝ) * x i : ℝ) : ℂ))) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ?_)))
  have hs : ∀ s : Finset (Fin 3), Continuous (fun x : Tor3 => ∑ i ∈ s, (q i : ℝ) * x i) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      rw [show (fun x : Tor3 => ∑ r ∈ insert i s, (q r : ℝ) * x r) =
        fun x => (q i : ℝ) * x i + ∑ r ∈ s, (q r : ℝ) * x r from funext fun _ => Finset.sum_insert hi]
      exact (continuous_const.mul (continuous_apply i)).add ih
  exact hs Finset.univ

/-! ### Finite Fourier truncation & `wordMat` strong limit -/

def truncFun (S : Finset K) (g : Tor3 → ℂ) (x : Tor3) : ℂ :=
  ∑ m ∈ S, hat g m * eMode m x

lemma norm_sub_truncFun_le {g : Tor3 → ℂ} (hg : smoothPer g) (S : Finset K) (x : Tor3) :
    ‖g x - truncFun S g x‖ ≤ ∑' m : K, if m ∈ S then 0 else ‖hat g m‖ := by
  have hs := summable_hat hg
  have hinv : ∑' m : K, hat g m * eMode m x = g x := (fourier_inversion_smoothPer hg x).tsum_eq
  have hsub : g x - truncFun S g x = ∑' m : K, if m ∈ S then 0 else hat g m * eMode m x := by
    rw [← hinv]; unfold truncFun
    have hsplit : ∑' m : K, hat g m * eMode m x =
        (∑ m ∈ S, hat g m * eMode m x) + ∑' m : K, if m ∈ S then 0 else hat g m * eMode m x := by
      have h1 : ∀ m : K, hat g m * eMode m x =
          (if m ∈ S then hat g m * eMode m x else 0) + (if m ∈ S then 0 else hat g m * eMode m x) :=
        fun m => by by_cases hm : m ∈ S <;> simp [hm]
      have ha : Summable (fun m : K => if m ∈ S then hat g m * eMode m x else 0) :=
        summable_of_ne_finset_zero fun m hm => ite_eq_right hm
      have hb : Summable (fun m : K => if m ∈ S then 0 else hat g m * eMode m x) :=
        hs.of_norm_bounded fun m => by split_ifs <;> simp [norm_eMode]
      conv_lhs => rw [show (fun m : K => hat g m * eMode m x) = fun m => (if m ∈ S then hat g m * eMode m x else 0) +
          (if m ∈ S then 0 else hat g m * eMode m x) from funext h1]
      rw [ha.tsum_add hb]
      have hts : (∑' m : K, if m ∈ S then hat g m * eMode m x else 0) = ∑ m ∈ S, hat g m * eMode m x := by
        rw [tsum_eq_sum (s := S) fun m hm => ite_eq_right hm]
        exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
      rw [hts]
    rw [hsplit]; ring
  rw [hsub]
  have hbd : ∀ m : K, ‖if m ∈ S then (0 : ℂ) else hat g m * eMode m x‖ = if m ∈ S then 0 else ‖hat g m‖ :=
    fun m => by split_ifs <;> simp [norm_eMode]
  have hsb : Summable (fun m : K => if m ∈ S then (0 : ℝ) else ‖hat g m‖) :=
    hs.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  exact (norm_tsum_le_tsum_norm (hsb.congr fun m => (hbd m).symm)).trans_eq (tsum_congr hbd)

lemma norm_truncFun_le {g : Tor3 → ℂ} (hg : smoothPer g) (S : Finset K) (x : Tor3) :
    ‖truncFun S g x‖ ≤ ∑' m : K, ‖hat g m‖ := by
  have hs := summable_hat hg
  calc ‖∑ m ∈ S, hat g m * eMode m x‖
      ≤ ∑ m ∈ S, ‖hat g m‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => by simp [norm_eMode]))
    _ ≤ ∑' m : K, ‖hat g m‖ := hs.sum_le_tsum S fun _ _ => norm_nonneg _

lemma norm_smoothPer_le {g : Tor3 → ℂ} (hg : smoothPer g) (x : Tor3) :
    ‖g x‖ ≤ ∑' m : K, ‖hat g m‖ := by
  have hs := summable_hat hg
  rw [← (fourier_inversion_smoothPer hg x).tsum_eq]
  have hbd : ∀ m : K, ‖hat g m * eMode m x‖ = ‖hat g m‖ := fun m => by rw [norm_mul, norm_eMode, mul_one]
  exact (norm_tsum_le_tsum_norm (hs.congr fun m => (hbd m).symm)).trans_eq (tsum_congr hbd)

lemma freeOp_number_row_le (j : Fin 3) (g : Tor3 → ℂ) (a d : O) (hne : freeOp j g a d ≠ 0) :
    number a ≤ number d + 1 := by
  match j with
  | 0 =>
    unfold freeOp ac at hne; simp only [↓reduceIte] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hk with heq
    · rw [heq, number_add, number_single]
    · exact absurd rfl hk
  | 1 =>
    unfold freeOp ac at hne; simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (star_ne_zero.mp hne)
    split_ifs at hk with heq
    · have := congrArg number heq; rw [number_add, number_single] at this; omega
    · exact absurd rfl hk
  | 2 =>
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    unfold freeOp at hne; simp only [h20, h21, ↓reduceIte] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h0, hh0, hkh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    split_ifs at hkh with heq
    · have hpos : 1 ≤ d h0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh0)
      have ha : d = (d - Finsupp.single h0 1) + Finsupp.single h0 1 := by
        ext u; by_cases hu : u = h0 <;> simp [hu]; omega
      have hs := congrArg number ha; rw [number_add, number_single] at hs
      rw [heq, number_add, number_single]; omega
    · exact absurd rfl hkh

lemma stepMat_trunc_psi_approx (j : Fin 3) (S : Finset K) {g : Tor3 → ℂ} (s : ℝ)
    {time : ℕ → ℝ} (htime : Filter.Tendsto time Filter.atTop (nhds s)) (d : O) :
    ∃ T : Finset O,
      (∀ a ∈ T, number a ≤ number d + 1) ∧
      (∀ a : O, a ∉ T → freeOp j (truncFun S g) a d = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (stepMat l j (truncFun S g) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
          ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ)) *
            freeOp j (truncFun S g) a d) • embedSec l (number a) (psi l a rfl)))
        Filter.atTop (nhds 0) := by
  choose Tm hTm_zero hTm_lim using fun m : K => stepMat_eMode_psi_approx j m s htime d rfl
  let T : Finset O := S.biUnion fun m => (Tm m).image Subtype.val
  let coef : K → ℂ := fun m => if j = 1 then star (hat g m) else hat g m
  refine ⟨T, fun a ha => by
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm; exact x.2, fun a ha => by
    unfold truncFun; rw [freeOp_linear_comb]
    refine Finset.sum_eq_zero fun m hm => mul_eq_zero_of_right _ (hTm_zero m a fun x hx heq => ha ?_)
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨x, hx, heq⟩⟩, ?_⟩
  have hlim_bd : Filter.Tendsto (fun l : ℕ => ∑ m ∈ S, ‖coef m‖ *
      fullNorm (stepMat l j (eMode m) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
        ∑ x ∈ Tm m, (Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
          freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl)))
      Filter.atTop (nhds 0) := by
    have hs_ind : ∀ R : Finset K, Filter.Tendsto (fun l : ℕ => ∑ m ∈ R, ‖coef m‖ *
        fullNorm (stepMat l j (eMode m) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
          ∑ x ∈ Tm m, (Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
            freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl)))
        Filter.atTop (nhds 0) := fun R => by
      let termFn : K → ℕ → ℝ := fun m l => ‖coef m‖ *
        fullNorm (stepMat l j (eMode m) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
          ∑ x ∈ Tm m, (Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
            freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl))
      induction R using Finset.induction with
      | empty => simp
      | insert a R ha ih =>
        have h1 : (fun l => ∑ m ∈ insert a R, termFn m l) = fun l => termFn a l + ∑ m ∈ R, termFn m l :=
          funext fun l => Finset.sum_insert ha
        change Filter.Tendsto (fun l => ∑ m ∈ insert a R, termFn m l) Filter.atTop (nhds 0)
        rw [h1]
        simpa [termFn] using ((hTm_lim a).const_mul ‖coef a‖).add ih
    exact hs_ind S
  refine squeeze_zero (fun _ => fullNorm_nonneg _) (fun l => ?_) hlim_bd
  have hrew : stepMat l j (truncFun S g) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
      ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ)) *
        freeOp j (truncFun S g) a d) • embedSec l (number a) (psi l a rfl) =
      ∑ m ∈ S, coef m • (stepMat l j (eMode m) (time l) *ᵥ embedSec l (number d) (psi l d rfl) -
        ∑ x ∈ Tm m, (Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
          freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl)) := by
    unfold truncFun; rw [stepMat_linear_comb, Matrix.sum_mulVec]
    have h1 : ∀ m ∈ S, (coef m • stepMat l j (eMode m) (time l)) *ᵥ embedSec l (number d) (psi l d rfl) =
        coef m • (stepMat l j (eMode m) (time l) *ᵥ embedSec l (number d) (psi l d rfl)) :=
      fun _ _ => Matrix.smul_mulVec _ _ _
    have h2 : ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ)) *
        freeOp j (fun x => ∑ m ∈ S, hat g m * eMode m x) a d) • embedSec l (number a) (psi l a rfl) =
        ∑ m ∈ S, coef m • ∑ x ∈ Tm m, (Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
          freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl) := by
      simp_rw [freeOp_linear_comb, Finset.mul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.smul_sum]; symm
      calc ∑ x ∈ Tm m, coef m • ((Complex.exp (Complex.I * ((s * (energy x.1 - energy d) : ℝ) : ℂ)) *
              freeOp j (eMode m) x.1 d) • embedSec l (number x.1) (psi l x.1 rfl))
          = ∑ a ∈ (Tm m).image Subtype.val,
              (Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ)) *
                (coef m * freeOp j (eMode m) a d)) • embedSec l (number a) (psi l a rfl) :=
            Finset.sum_bij (fun x _ => x.1) (fun x hx => Finset.mem_image_of_mem _ hx)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun a ha => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; exact ⟨x, hx, rfl⟩)
              (fun _ _ => by rw [smul_smul]; congr 1; ring)
        _ = ∑ a ∈ T,
              (Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ)) *
                (coef m * freeOp j (eMode m) a d)) • embedSec l (number a) (psi l a rfl) :=
            Finset.sum_subset
              (fun a ha => Finset.mem_biUnion.mpr ⟨m, hm, ha⟩)
              (fun a _ ha => by
                have hz : freeOp j (eMode m) a d = 0 := hTm_zero m a fun x hx he =>
                  ha (Finset.mem_image.mpr ⟨x, hx, he⟩)
                simp [hz])
        _ = _ := Finset.sum_congr rfl fun _ _ => by congr 1
    rw [Finset.sum_congr rfl h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (smul_sub _ _ _).symm
  rw [hrew]
  refine (fullNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by rw [fullNorm_smul])

lemma wordMat_trunc_psi_approx : ∀ (q : ℕ) (kind : Fin q → Fin 3) (g : Fin q → Tor3 → ℂ)
    (Mg : Fin q → ℝ) (hMg : ∀ j, 0 ≤ Mg j) (hg : ∀ j x, ‖g j x‖ ≤ Mg j)
    (S : Fin q → Finset K) (s : Fin q → ℝ) (time : ℕ → Fin q → ℝ)
    (htime : ∀ j, Filter.Tendsto (fun l => time l j) Filter.atTop (nhds (s j)))
    (a0 : O)
    (hg_eq : ∀ j, ∃ h : Tor3 → ℂ, g j = truncFun (S j) h),
    ∃ T : Finset (Fin (q + 1) → O),
      (∀ a ∈ T, a (Fin.last q) = a0) ∧
      (∀ a : Fin (q + 1) → O, a (Fin.last q) = a0 → a ∉ T →
        ∏ j : Fin q, freeOp (kind j) (g j) (a j.castSucc) (a j.succ) = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (wordMat l kind g (time l) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
          ∑ a ∈ T, (∏ j : Fin q,
            Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
              freeOp (kind j) (g j) (a j.castSucc) (a j.succ)) •
            embedSec l (number (a 0)) (psi l (a 0) rfl)))
        Filter.atTop (nhds 0) := by
  intro q
  induction q with
  | zero =>
    intro kind g Mg hMg hg S s time htime a0 _
    refine ⟨{fun _ => a0}, by simp, fun a ha hnot => by
      exfalso; apply hnot; simp only [Finset.mem_singleton]
      funext i; fin_cases i; exact ha, ?_⟩
    simp [wordMat, fullNorm, fullNormSq]
  | succ q ih =>
    intro kind g Mg hMg hg S s time htime a0 hg_eq
    obtain ⟨T1, hT1_last, hT1_zero, hT1_lim⟩ := ih (kind ∘ Fin.succ) (g ∘ Fin.succ) (Mg ∘ Fin.succ)
      (fun j => hMg j.succ) (fun j => hg j.succ) (S ∘ Fin.succ) (s ∘ Fin.succ)
      (fun l => time l ∘ Fin.succ) (fun j => htime j.succ) a0 (fun j => hg_eq j.succ)
    have hstep0 : ∀ d : O, ∃ T0 : Finset O,
        (∀ a : O, a ∉ T0 → freeOp (kind 0) (g 0) a d = 0) ∧
        Filter.Tendsto (fun l : ℕ =>
          fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l (number d) (psi l d rfl) -
            ∑ a ∈ T0, (Complex.exp (Complex.I * ((s 0 * (energy a - energy d) : ℝ) : ℂ)) *
              freeOp (kind 0) (g 0) a d) • embedSec l (number a) (psi l a rfl)))
          Filter.atTop (nhds 0) := fun d => by
      obtain ⟨h, he⟩ := hg_eq 0
      rw [he]; obtain ⟨T0, _, hz, hl⟩ := stepMat_trunc_psi_approx (kind 0) (S 0) (s 0) (htime 0) d
      exact ⟨T0, hz, hl⟩
    choose T0 hT0_zero hT0_lim using fun tl : Fin (q + 1) → O => hstep0 (tl 0)
    let T : Finset (Fin (q + 2) → O) :=
      T1.biUnion fun tl => (T0 tl).image fun a => Fin.cons a tl
    have hT_last : ∀ a ∈ T, a (Fin.last (q + 1)) = a0 := fun a ha => by
      obtain ⟨tl, htl, h⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
      rw [← Fin.succ_last, Fin.cons_succ]; exact hT1_last tl htl
    refine ⟨T, hT_last, fun a hlast hnot => by
      rw [Fin.prod_univ_succ]
      by_cases htl : (a ∘ Fin.succ) ∈ T1
      · have h0 : a 0 ∉ T0 (a ∘ Fin.succ) := fun hm => hnot (Finset.mem_biUnion.mpr
          ⟨a ∘ Fin.succ, htl, Finset.mem_image.mpr ⟨a 0, hm, by funext i; cases i using Fin.cases <;> rfl⟩⟩)
        exact mul_eq_zero_of_left (hT0_zero (a ∘ Fin.succ) (a 0) h0) _
      · exact mul_eq_zero_of_right _ (hT1_zero (a ∘ Fin.succ) (by simpa [Fin.succ_last] using hlast) htl), ?_⟩
    let cTail : (Fin (q + 1) → O) → ℂ := fun tl =>
      ∏ j : Fin q, Complex.exp (Complex.I * ((s j.succ * (energy (tl j.castSucc) - energy (tl j.succ)) : ℝ) : ℂ)) *
        freeOp (kind j.succ) (g j.succ) (tl j.castSucc) (tl j.succ)
    have hlim_bd : Filter.Tendsto (fun l : ℕ =>
        Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)) *
          fullNorm (wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
            ∑ tl ∈ T1, cTail tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) +
        ∑ tl ∈ T1, ‖cTail tl‖ *
          fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l (number (tl 0)) (psi l (tl 0) rfl) -
            ∑ x ∈ T0 tl, (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
              freeOp (kind 0) (g 0) x (tl 0)) • embedSec l (number x) (psi l x rfl)))
        Filter.atTop (nhds 0) := by
      have ht1 := hT1_lim.const_mul (Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)))
      have ht2 : ∀ R : Finset (Fin (q + 1) → O), Filter.Tendsto (fun l : ℕ => ∑ tl ∈ R, ‖cTail tl‖ *
          fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l (number (tl 0)) (psi l (tl 0) rfl) -
            ∑ x ∈ T0 tl, (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
              freeOp (kind 0) (g 0) x (tl 0)) • embedSec l (number x) (psi l x rfl)))
          Filter.atTop (nhds 0) := fun R => by
        let termFn : (Fin (q + 1) → O) → ℕ → ℝ := fun tl l => ‖cTail tl‖ *
          fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l (number (tl 0)) (psi l (tl 0) rfl) -
            ∑ x ∈ T0 tl, (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
              freeOp (kind 0) (g 0) x (tl 0)) • embedSec l (number x) (psi l x rfl))
        induction R using Finset.induction with
        | empty => simp
        | insert a R ha ih =>
          have h1 : (fun l => ∑ tl ∈ insert a R, termFn tl l) = fun l => termFn a l + ∑ tl ∈ R, termFn tl l :=
            funext fun l => Finset.sum_insert ha
          change Filter.Tendsto (fun l => ∑ tl ∈ insert a R, termFn tl l) Filter.atTop (nhds 0)
          rw [h1]
          simpa [termFn] using ((hT0_lim a).const_mul ‖cTail a‖).add ih
      have h1 := ht1.add (ht2 T1)
      rw [mul_zero, add_zero] at h1
      exact h1
    refine squeeze_zero (fun _ => fullNorm_nonneg _) (fun l => ?_) hlim_bd
    have hsplit_w : wordMat l kind g (time l) =
        stepMat l (kind 0) (g 0) (time l 0) * wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) := by
      unfold wordMat; rw [List.ofFn_succ, List.prod_cons]; rfl
    have hsum_rew : ∑ a ∈ T, (∏ j : Fin (q + 1),
        Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
          freeOp (kind j) (g j) (a j.castSucc) (a j.succ)) • embedSec l (number (a 0)) (psi l (a 0) rfl) =
        ∑ tl ∈ T1, cTail tl • ∑ x ∈ T0 tl,
          (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
            freeOp (kind 0) (g 0) x (tl 0)) • embedSec l (number x) (psi l x rfl) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun tl _ => ?_
        rw [Finset.sum_image (fun x1 _ x2 _ he => by simpa using congrFun he 0), Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fin.prod_univ_succ, smul_smul]; congr 1
        simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_succ]
        have htail_eq : ∏ j : Fin q,
            Complex.exp (Complex.I * ((s j.succ * (energy ((Fin.cons (α := fun _ => O) x tl) j.succ.castSucc) - energy ((Fin.cons (α := fun _ => O) x tl) j.succ.succ)) : ℝ) : ℂ)) *
              freeOp (kind j.succ) (g j.succ) ((Fin.cons (α := fun _ => O) x tl) j.succ.castSucc) ((Fin.cons (α := fun _ => O) x tl) j.succ.succ) =
            cTail tl := Finset.prod_congr rfl fun j _ => by
          rw [show (Fin.cons (α := fun _ => O) x tl) j.succ.castSucc = tl j.castSucc by
                rw [← Fin.succ_castSucc, Fin.cons_succ],
              show (Fin.cons (α := fun _ => O) x tl) j.succ.succ = tl j.succ from Fin.cons_succ _ _ _]
        have h0_eq : (Fin.cons (α := fun _ => O) x tl) (Fin.succ 0) = tl 0 := Fin.cons_succ _ _ _
        change (Complex.exp (Complex.I * ((s 0 * (energy x - energy ((Fin.cons (α := fun _ => O) x tl) 1)) : ℝ) : ℂ)) *
            freeOp (kind 0) (g 0) x ((Fin.cons (α := fun _ => O) x tl) 1)) *
            (∏ j : Fin q,
              Complex.exp (Complex.I * ((s j.succ * (energy ((Fin.cons (α := fun _ => O) x tl) j.succ.castSucc) - energy ((Fin.cons (α := fun _ => O) x tl) j.succ.succ)) : ℝ) : ℂ)) *
                freeOp (kind j.succ) (g j.succ) ((Fin.cons (α := fun _ => O) x tl) j.succ.castSucc) ((Fin.cons (α := fun _ => O) x tl) j.succ.succ)) =
            cTail tl * (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
              freeOp (kind 0) (g 0) x (tl 0))
        rw [htail_eq, show (Fin.cons (α := fun _ => O) x tl) 1 = tl 0 from h0_eq, mul_comm]
      · intro tl1 _ tl2 _ hne
        exact Finset.disjoint_left.mpr fun a ha1 ha2 => by
          obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨x2, _, heq⟩ := Finset.mem_image.mp ha2
          apply hne; funext i; have := congrFun heq i.succ; simpa using this.symm
    have hstep_bd : fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ
        (wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
          ∑ tl ∈ T1, cTail tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl))) ≤
        Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)) *
          fullNorm (wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
            ∑ tl ∈ T1, cTail tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) := by
      set vec := wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
        ∑ tl ∈ T1, cTail tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)
      have hsupp : ∀ A : Q l, number a0 + q < A.card → vec A = 0 := fun A hA => by
        dsimp [vec]; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        obtain ⟨p1, _, hp1, he1, _⟩ := wordMat_norm_le q l (kind ∘ Fin.succ) (g ∘ Fin.succ) (Mg ∘ Fin.succ)
          (fun j => hMg j.succ) (fun j => hg j.succ) (time l ∘ Fin.succ) (number a0) (psi l a0 rfl)
        rw [he1]; simp only [embedSec, dite_eq_right (by omega : A.card ≠ p1), zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun tl htl => ?_
        by_cases hc : cTail tl = 0
        · simp [hc]
        · have htl_num : number (tl 0) ≤ number a0 + q := by
            have hstep : ∀ (r : ℕ) (f' : Fin r → Tor3 → ℂ) (k' : Fin r → Fin 3) (b : Fin (r + 1) → O),
                (∏ j : Fin r, freeOp (k' j) (f' j) (b j.castSucc) (b j.succ)) ≠ 0 →
                number (b 0) ≤ number (b (Fin.last r)) + r := by
              intro r; induction r with
              | zero => intro _ _ b _; simp
              | succ r ihr =>
                intro f' k' b hne'
                rw [Fin.prod_univ_succ] at hne'
                have h0 := freeOp_number_row_le (k' 0) (f' 0) (b 0) (b 1) (mul_ne_zero_iff.mp hne').1
                have h1 := ihr (f' ∘ Fin.succ) (k' ∘ Fin.succ) (b ∘ Fin.succ) (mul_ne_zero_iff.mp hne').2
                have hlast : (b ∘ Fin.succ) (Fin.last r) = b (Fin.last (r + 1)) := by
                  simp [Function.comp_apply, Fin.succ_last]
                rw [hlast] at h1; change number (b 1) ≤ number (b (Fin.last (r + 1))) + r at h1; omega
            have hprod_ne : ∏ j : Fin q, freeOp (kind j.succ) (g j.succ) (tl j.castSucc) (tl j.succ) ≠ 0 := by
              intro hz; apply hc; dsimp [cTail]; rw [Finset.prod_mul_distrib, hz, mul_zero]
            have := hstep q (g ∘ Fin.succ) (kind ∘ Fin.succ) tl hprod_ne
            rwa [hT1_last tl htl] at this
          simp [dite_eq_right (by omega : A.card ≠ number (tl 0))]
      let proj : (k : ℕ) → FerroSpinGap.HSec l k → ℂ := fun k A => vec A.1
      have hdecomp : vec = ∑ k ∈ Finset.range (number a0 + q + 1), embedSec l k (proj k) := by
        funext A; simp only [Finset.sum_apply, embedSec, proj]
        by_cases hA : A.card ≤ number a0 + q
        · rw [Finset.sum_eq_single A.card (fun k _ hk => dite_eq_right (Ne.symm hk))
            (fun hm => absurd (Finset.mem_range.mpr (by omega)) hm), dite_eq_left rfl]
        · rw [hsupp A (by omega)]; symm; exact Finset.sum_eq_zero fun k hk =>
            dite_eq_right (by have := Finset.mem_range.mp hk; omega)
      have hnorm_orth : fullNormSq vec = ∑ k ∈ Finset.range (number a0 + q + 1), secNormSq (proj k) := by
        unfold fullNormSq secNormSq
        calc ∑ A : Q l, ‖vec A‖ ^ 2
            = ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card < number a0 + q + 1), ‖vec A‖ ^ 2 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun A _ hA => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hA
                rw [hsupp A (by omega), norm_zero, zero_pow two_ne_zero]
          _ = ∑ k ∈ Finset.range (number a0 + q + 1), ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = k), ‖vec A‖ ^ 2 := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun A : Q l => A.card < number a0 + q + 1)
                (t := Finset.range (number a0 + q + 1)) (g := Finset.card)
                (fun A hA => Finset.mem_range.mpr (Finset.mem_filter.mp hA).2)]
              refine Finset.sum_congr rfl fun k hk => ?_
              congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have := Finset.mem_range.mp hk; omega
          _ = _ := Finset.sum_congr rfl fun k _ =>
              Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
                (fun _ _ => rfl)
      have hdisj : ∀ k1 k2 : ℕ, k1 ≠ k2 → ∀ A : Q l,
          (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k1 (proj k1)) A = 0 ∨
          (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k2 (proj k2)) A = 0 := fun k1 k2 hne A => by
        have hvan : ∀ (k p' : ℕ), A.card ≠ p' →
            (∀ B : Q l, B.card ≠ p' → (op l (kind 0) (g 0) *ᵥ embedSec l k (unitSec l k (-time l 0) *ᵥ proj k)) B = 0) →
            (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A = 0 := fun k p' hAp hB => by
          unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
          change ∑ B : Q l, unitU l (time l 0) A B *
            (op l (kind 0) (g 0) *ᵥ embedSec l k (unitSec l k (-time l 0) *ᵥ proj k)) B = 0
          refine Finset.sum_eq_zero fun B _ => ?_
          by_cases hBp : B.card = p'
          · rw [unitU_apply_of_card_ne_b5t (time l 0) (by rw [hBp]; exact hAp), zero_mul]
          · rw [hB B hBp, mul_zero]
        have hk_cases : kind 0 = 0 ∨ kind 0 = 1 ∨ kind 0 = 2 := by
          have := (kind 0).isLt; rcases hval : (kind 0).val with _ | _ | _ | n
          · left; exact Fin.ext hval
          · right; left; exact Fin.ext hval
          · right; right; exact Fin.ext hval
          · omega
        rcases hk_cases with hk | hk | hk
        · have hsupp_op : ∀ (k : ℕ) (B : Q l), B.card ≠ k + 1 →
              (op l 0 (g 0) *ᵥ embedSec l k (unitSec l k (-time l 0) *ᵥ proj k)) B = 0 := fun k B hB => by
            simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]
            exact Finset.sum_eq_zero fun C _ => by
              rw [op_zero_apply_of_card_ne_b5t (g 0) (by rw [C.2]; exact hB), zero_mul]
          by_cases hA1 : A.card = k1 + 1
          · right; exact hvan k2 (k2 + 1) (by omega) (by rw [hk]; exact hsupp_op k2)
          · left; exact hvan k1 (k1 + 1) hA1 (by rw [hk]; exact hsupp_op k1)
        · have hsupp_op0 : ∀ B : Q l,
              (op l 1 (g 0) *ᵥ embedSec l 0 (unitSec l 0 (-time l 0) *ᵥ proj 0)) B = 0 := fun B => by
            simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]
            exact Finset.sum_eq_zero fun C _ => by
              rw [op_one_apply_of_card_ne_b5t (g 0) (by rw [C.2]; omega), zero_mul]
          by_cases hk1 : k1 = 0
          · left; subst hk1; unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec, hk]
            have hz : op l 1 (g 0) *ᵥ embedSec l 0 (unitSec l 0 (-time l 0) *ᵥ proj 0) = 0 := funext hsupp_op0
            rw [hz, Matrix.mulVec_zero]; rfl
          · by_cases hk2 : k2 = 0
            · right; subst hk2; unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec, hk]
              have hz : op l 1 (g 0) *ᵥ embedSec l 0 (unitSec l 0 (-time l 0) *ᵥ proj 0) = 0 := funext hsupp_op0
              rw [hz, Matrix.mulVec_zero]; rfl
            · have hsupp_op : ∀ (k : ℕ), k ≠ 0 → ∀ B : Q l, B.card ≠ k - 1 →
                  (op l 1 (g 0) *ᵥ embedSec l k (unitSec l k (-time l 0) *ᵥ proj k)) B = 0 := fun k hkn B hB => by
                simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]
                exact Finset.sum_eq_zero fun C _ => by
                  rw [op_one_apply_of_card_ne_b5t (g 0) (by rw [C.2]; omega), zero_mul]
              by_cases hA1 : A.card = k1 - 1
              · right; exact hvan k2 (k2 - 1) (by omega) (by rw [hk]; exact hsupp_op k2 hk2)
              · left; exact hvan k1 (k1 - 1) hA1 (by rw [hk]; exact hsupp_op k1 hk1)
        · have hsupp_op : ∀ (k : ℕ) (B : Q l), B.card ≠ k →
              (op l 2 (g 0) *ᵥ embedSec l k (unitSec l k (-time l 0) *ᵥ proj k)) B = 0 := fun k B hB => by
            simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]
            exact Finset.sum_eq_zero fun C _ => by
              rw [op_two_apply_of_card_ne_b5t (g 0) (by rw [C.2]; exact hB), zero_mul]
          by_cases hA1 : A.card = k1
          · right; exact hvan k2 k2 (by omega) (by rw [hk]; exact hsupp_op k2)
          · left; exact hvan k1 k1 hA1 (by rw [hk]; exact hsupp_op k1)
      have hsq : fullNormSq (stepMat l (kind 0) (g 0) (time l 0) *ᵥ vec) ≤
          (Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ))) ^ 2 * fullNormSq vec := by
        rw [hnorm_orth, hdecomp, Matrix.mulVec_sum, Finset.mul_sum]
        have hdisj_sum : ∀ A : Q l,
            ‖∑ k ∈ Finset.range (number a0 + q + 1), (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A‖ ^ 2 =
            ∑ k ∈ Finset.range (number a0 + q + 1), ‖(stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A‖ ^ 2 :=
          fun A => by
            by_cases hex : ∃ k ∈ Finset.range (number a0 + q + 1),
                (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A ≠ 0
            · obtain ⟨k0, hk0, hne0⟩ := hex
              have hall : ∀ k ∈ Finset.range (number a0 + q + 1), k ≠ k0 →
                  (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A = 0 :=
                fun k _ hne => (hdisj k k0 hne A).resolve_right hne0
              rw [Finset.sum_eq_single k0 (fun k hk hne => hall k hk hne) (fun h => absurd hk0 h),
                  Finset.sum_eq_single k0 (fun k hk hne => by rw [hall k hk hne, norm_zero, zero_pow two_ne_zero])
                    (fun h => absurd hk0 h)]
            · push Not at hex
              rw [Finset.sum_eq_zero fun k hk => hex k hk, norm_zero, zero_pow two_ne_zero]
              symm; exact Finset.sum_eq_zero fun k hk => by rw [hex k hk, norm_zero, zero_pow two_ne_zero]
        unfold fullNormSq; simp_rw [Finset.sum_apply, hdisj_sum]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : (k : ℝ) ≤ ((number a0 + q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have hstep_k : fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) ≤
            Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)) * secNorm (proj k) := by
          unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
          let uk := unitSec l k (-time l 0) *ᵥ proj k
          have h1 : fullNorm (unitU l (time l 0) *ᵥ (op l (kind 0) (g 0) *ᵥ embedSec l k uk)) ≤
              Mg 0 * (1 + (k : ℝ)) * secNorm uk :=
            (fullNorm_unitU_mulVec (time l 0) (op l (kind 0) (g 0) *ᵥ embedSec l k uk)).trans
              (op_mulVec_embedSec_norm_le (kind 0) (hMg 0) (hg 0) uk)
          have hre : (Complex.I * ((-time l 0 * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
            rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; norm_num
          have h2 : secNorm uk ≤ secNorm (proj k) := secMat_mulVec_norm_le_of_re_nonpos hre (proj k)
          have h3 : Mg 0 * (1 + (k : ℝ)) ≤ Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (hMg 0)
          exact h1.trans (mul_le_mul h3 h2 (secNorm_nonneg _) (mul_nonneg (hMg 0) (by positivity)))
        calc ∑ A : Q l, ‖(stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) A‖ ^ 2
            = fullNorm (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l k (proj k)) ^ 2 := by
              unfold fullNorm fullNormSq; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          _ ≤ (Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ)) * secNorm (proj k)) ^ 2 :=
              pow_le_pow_left₀ (fullNorm_nonneg _) hstep_k 2
          _ = (Mg 0 * (1 + ((number a0 + q : ℕ) : ℝ))) ^ 2 * secNormSq (proj k) := by
              rw [mul_pow, secNorm_sq]
      unfold fullNorm; rw [← Real.sqrt_sq (mul_nonneg (hMg 0) (by positivity)),
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hsplit : wordMat l kind g (time l) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
        ∑ a ∈ T, (∏ j : Fin (q + 1),
          Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
            freeOp (kind j) (g j) (a j.castSucc) (a j.succ)) • embedSec l (number (a 0)) (psi l (a 0) rfl) =
        stepMat l (kind 0) (g 0) (time l 0) *ᵥ
          (wordMat l (kind ∘ Fin.succ) (g ∘ Fin.succ) (time l ∘ Fin.succ) *ᵥ embedSec l (number a0) (psi l a0 rfl) -
            ∑ tl ∈ T1, cTail tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) +
        ∑ tl ∈ T1, cTail tl • (stepMat l (kind 0) (g 0) (time l 0) *ᵥ embedSec l (number (tl 0)) (psi l (tl 0) rfl) -
          ∑ x ∈ T0 tl, (Complex.exp (Complex.I * ((s 0 * (energy x - energy (tl 0)) : ℝ) : ℂ)) *
            freeOp (kind 0) (g 0) x (tl 0)) • embedSec l (number x) (psi l x rfl)) := by
      rw [hsplit_w, ← Matrix.mulVec_mulVec, hsum_rew, Matrix.mulVec_sub, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]; abel
    rw [hsplit]
    exact (fullNorm_add_le _ _).trans (add_le_add hstep_bd
      ((fullNorm_sum_le _ _).trans (Finset.sum_le_sum fun tl _ => by rw [fullNorm_smul])))

lemma wordMat_diff_norm_le : ∀ (q : ℕ) (l : ℕ) (kind : Fin q → Fin 3)
    (f g : Fin q → Tor3 → ℂ) (M δ : Fin q → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hδ : ∀ j, 0 ≤ δ j)
    (hf : ∀ j x, ‖f j x‖ ≤ M j) (hg : ∀ j x, ‖g j x‖ ≤ M j)
    (hfg : ∀ j x, ‖f j x - g j x‖ ≤ δ j)
    (time : Fin q → ℝ) (p : ℕ) (v : FerroSpinGap.HSec l p → ℂ),
    fullNorm (wordMat l kind f time *ᵥ embedSec l p v - wordMat l kind g time *ᵥ embedSec l p v) ≤
      (∑ j : Fin q, δ j * ∏ k ∈ Finset.univ.erase j, M k) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by
  intro q
  induction q with
  | zero => intro l kind f g M δ _ _ _ _ _ time p v; simp [wordMat, fullNorm, fullNormSq]
  | succ q ih =>
    intro l kind f g M δ hM hδ hf hg hfg time p v
    have hdet : ∀ (r : ℕ) (k' : Fin r → Fin 3) (f1 f2 : Fin r → Tor3 → ℂ) (t' : Fin r → ℝ) (p0 : ℕ) (v0 : FerroSpinGap.HSec l p0 → ℂ),
        ∃ p1 : ℕ, p1 ≤ p0 + r ∧
          (∃ w1, wordMat l k' f1 t' *ᵥ embedSec l p0 v0 = embedSec l p1 w1) ∧
          (∃ w2, wordMat l k' f2 t' *ᵥ embedSec l p0 v0 = embedSec l p1 w2) := by
      intro r; induction r with
      | zero => intro _ _ _ _ p0 v0; exact ⟨p0, by omega, ⟨v0, by simp [wordMat]⟩, ⟨v0, by simp [wordMat]⟩⟩
      | succ r ihr =>
        intro k' f1 f2 t' p0 v0
        obtain ⟨p1, hp1, ⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := ihr (k' ∘ Fin.succ) (f1 ∘ Fin.succ) (f2 ∘ Fin.succ) (t' ∘ Fin.succ) p0 v0
        have hsp : ∀ h, wordMat l k' h t' = stepMat l (k' 0) (h 0) (t' 0) * wordMat l (k' ∘ Fin.succ) (h ∘ Fin.succ) (t' ∘ Fin.succ) :=
          fun h => by unfold wordMat; rw [List.ofFn_succ, List.prod_cons]; rfl
        let p2 : ℕ := match k' 0 with | 0 => p1 + 1 | 1 => p1.pred | 2 => p1
        have hop_p2 : ∀ (h : Tor3 → ℂ) (u : FerroSpinGap.HSec l p1 → ℂ),
            ∃ u', op l (k' 0) h *ᵥ embedSec l p1 u = embedSec l p2 u' := fun h u => by
          have hk_cases : k' 0 = 0 ∨ k' 0 = 1 ∨ k' 0 = 2 := by
            have := (k' 0).isLt; rcases hval : (k' 0).val with _ | _ | _ | n
            · left; exact Fin.ext hval
            · right; left; exact Fin.ext hval
            · right; right; exact Fin.ext hval
            · omega
          rcases hk_cases with hk | hk | hk
          · have hp2_eq : p2 = p1 + 1 := by dsimp [p2]; rw [hk]
            rw [hk, hp2_eq]
            refine ⟨createSec l p1 h *ᵥ u, ?_⟩
            funext A; simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]; unfold embedSec
            by_cases hA : A.card = p1 + 1
            · rw [dite_eq_left hA]; exact Finset.sum_congr rfl fun B _ =>
                congrArg (· * u B) (op_zero_apply_block_b5t h ⟨A, hA⟩ B)
            · rw [dite_eq_right hA]; exact Finset.sum_eq_zero fun B _ => by
                rw [op_zero_apply_of_card_ne_b5t h (by rw [B.2]; exact hA), zero_mul]
          · have hp2_eq : p2 = p1.pred := by dsimp [p2]; rw [hk]
            rw [hk, hp2_eq]
            cases p1 with
            | zero =>
              refine ⟨0, ?_⟩
              funext A; simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]; unfold embedSec
              have hz : ∑ B : FerroSpinGap.HSec l 0, op l 1 h A B.1 * u B = 0 :=
                Finset.sum_eq_zero fun B _ => by
                  rw [op_one_apply_of_card_ne_b5t h (by rw [B.2]; omega), zero_mul]
              rw [hz]; split_ifs <;> rfl
            | succ r' =>
              refine ⟨annSec l r' h *ᵥ u, ?_⟩
              funext A; simp only [Matrix.mulVec, dotProduct, Nat.pred_succ]; rw [sum_embedSec_mul_b5t]; unfold embedSec
              by_cases hA : A.card = r'
              · rw [dite_eq_left hA]; exact Finset.sum_congr rfl fun B _ =>
                  congrArg (· * u B) (op_one_apply_block_b5t h ⟨A, hA⟩ B)
              · rw [dite_eq_right hA]; exact Finset.sum_eq_zero fun B _ => by
                  rw [op_one_apply_of_card_ne_b5t h (by rw [B.2]; omega), zero_mul]
          · have hp2_eq : p2 = p1 := by dsimp [p2]; rw [hk]
            rw [hk, hp2_eq]
            refine ⟨densSec l p1 h *ᵥ u, ?_⟩
            funext A; simp only [Matrix.mulVec, dotProduct]; rw [sum_embedSec_mul_b5t]; unfold embedSec
            by_cases hA : A.card = p1
            · rw [dite_eq_left hA]; exact Finset.sum_congr rfl fun B _ =>
                congrArg (· * u B) (op_two_apply_block_b5t h ⟨A, hA⟩ B)
            · rw [dite_eq_right hA]; exact Finset.sum_eq_zero fun B _ => by
                rw [op_two_apply_of_card_ne_b5t h (by rw [B.2]; exact hA), zero_mul]
        obtain ⟨u1, hu1⟩ := hop_p2 (f1 0) (unitSec l p1 (-t' 0) *ᵥ w1)
        obtain ⟨u2, hu2⟩ := hop_p2 (f2 0) (unitSec l p1 (-t' 0) *ᵥ w2)
        have hp2_le : p2 ≤ p0 + (r + 1) := by
          have hk_cases : k' 0 = 0 ∨ k' 0 = 1 ∨ k' 0 = 2 := by
            have := (k' 0).isLt; rcases hval : (k' 0).val with _ | _ | _ | n
            · left; exact Fin.ext hval
            · right; left; exact Fin.ext hval
            · right; right; exact Fin.ext hval
            · omega
          rcases hk_cases with hk | hk | hk
          · have : p2 = p1 + 1 := by dsimp [p2]; rw [hk]
            omega
          · have : p2 = p1.pred := by dsimp [p2]; rw [hk]
            cases p1 <;> simp_all <;> omega
          · have : p2 = p1 := by dsimp [p2]; rw [hk]
            omega
        refine ⟨p2, hp2_le,
          ⟨unitSec l p2 (t' 0) *ᵥ u1, ?_⟩, ⟨unitSec l p2 (t' 0) *ᵥ u2, ?_⟩⟩
        · rw [hsp f1, ← Matrix.mulVec_mulVec, hw1]; unfold stepMat
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec, hu1, unitU_mulVec_embedSec]
        · rw [hsp f2, ← Matrix.mulVec_mulVec, hw2]; unfold stepMat
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec, hu2, unitU_mulVec_embedSec]
    obtain ⟨p1, hp1, ⟨wf, hwf⟩, ⟨wg, hwg⟩⟩ := hdet q (kind ∘ Fin.succ) (f ∘ Fin.succ) (g ∘ Fin.succ) (time ∘ Fin.succ) p v
    have hsp : ∀ h, wordMat l kind h time = stepMat l (kind 0) (h 0) (time 0) * wordMat l (kind ∘ Fin.succ) (h ∘ Fin.succ) (time ∘ Fin.succ) :=
      fun h => by unfold wordMat; rw [List.ofFn_succ, List.prod_cons]; rfl
    have hsub_emb : embedSec l p1 wf - embedSec l p1 wg = embedSec l p1 (wf - wg) := by
      funext A; simp only [embedSec, Pi.sub_apply]; split_ifs <;> ring
    have htel : wordMat l kind f time *ᵥ embedSec l p v - wordMat l kind g time *ᵥ embedSec l p v =
        stepMat l (kind 0) (f 0 - g 0) (time 0) *ᵥ embedSec l p1 wf +
        stepMat l (kind 0) (g 0) (time 0) *ᵥ embedSec l p1 (wf - wg) := by
      rw [hsp f, hsp g, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hwf, hwg,
        ← hsub_emb, Matrix.mulVec_sub, ← stepMat_sub_mulVec_embedSec]; abel
    rw [htel]
    have hwf_bd : secNorm wf ≤ (∏ k : Fin q, M k.succ) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by
      obtain ⟨_, _, _, hwf', hbd⟩ := wordMat_norm_le q l (kind ∘ Fin.succ) (f ∘ Fin.succ) (M ∘ Fin.succ)
        (fun j => hM j.succ) (fun j => hf j.succ) (time ∘ Fin.succ) p v
      rwa [hwf, fullNorm_embedSec] at hbd
    have hdiff_bd : secNorm (wf - wg) ≤
        (∑ j : Fin q, δ j.succ * ∏ k ∈ Finset.univ.erase j, M k.succ) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by
      have hih := ih l (kind ∘ Fin.succ) (f ∘ Fin.succ) (g ∘ Fin.succ) (M ∘ Fin.succ) (δ ∘ Fin.succ)
        (fun j => hM j.succ) (fun j => hδ j.succ) (fun j => hf j.succ) (fun j => hg j.succ)
        (fun j => hfg j.succ) (time ∘ Fin.succ) p v
      rwa [hwf, hwg, hsub_emb, fullNorm_embedSec] at hih
    have hst : ∀ (h : Tor3 → ℂ) (B : ℝ), 0 ≤ B → (∀ x, ‖h x‖ ≤ B) → ∀ u : FerroSpinGap.HSec l p1 → ℂ,
        fullNorm (stepMat l (kind 0) h (time 0) *ᵥ embedSec l p1 u) ≤
          B * (1 + (p : ℝ) + (q : ℝ)) * secNorm u := fun h B hB hh u => by
      unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
      let u' := unitSec l p1 (-time 0) *ᵥ u
      have h1 : fullNorm (unitU l (time 0) *ᵥ (op l (kind 0) h *ᵥ embedSec l p1 u')) ≤
          B * (1 + (p1 : ℝ)) * secNorm u' :=
        (fullNorm_unitU_mulVec (time 0) (op l (kind 0) h *ᵥ embedSec l p1 u')).trans
          (op_mulVec_embedSec_norm_le (kind 0) hB hh u')
      have hre : (Complex.I * ((-time 0 * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; norm_num
      have h2 : secNorm u' ≤ secNorm u := secMat_mulVec_norm_le_of_re_nonpos hre u
      have h3 : B * (1 + (p1 : ℝ)) ≤ B * (1 + (p : ℝ) + (q : ℝ)) := by
        have hcast : (p1 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by exact_mod_cast hp1
        exact mul_le_mul_of_nonneg_left (by linarith) hB
      exact h1.trans (mul_le_mul h3 h2 (secNorm_nonneg _) (mul_nonneg hB (by positivity)))
    have hsum_eq : ∑ j : Fin (q + 1), δ j * ∏ k ∈ Finset.univ.erase j, M k =
        δ 0 * (∏ k : Fin q, M k.succ) + M 0 * ∑ j : Fin q, δ j.succ * ∏ k ∈ Finset.univ.erase j, M k.succ := by
      rw [Fin.sum_univ_succ]; congr 1
      · congr 1
        refine Finset.prod_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1)
          (fun _ _ => Finset.mem_univ _)
          (fun k1 hk1 k2 hk2 h => by have := congrArg Fin.succ h; rwa [Fin.succ_pred, Fin.succ_pred] at this)
          (fun k _ => ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩, Fin.pred_succ k⟩)
          (fun k hk => by rw [Fin.succ_pred])
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have hpr : ∏ k ∈ Finset.univ.erase j.succ, M k = M 0 * ∏ k ∈ Finset.univ.erase j, M k.succ := by
          rw [← Finset.mul_prod_erase (Finset.univ.erase j.succ) M
            (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩)]
          congr 1
          refine Finset.prod_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1)
            (fun k hk => Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              (by rw [← Fin.succ_pred k (Finset.mem_erase.mp hk).1, he]), Finset.mem_univ _⟩)
            (fun k1 hk1 k2 hk2 h => by have := congrArg Fin.succ h; rwa [Fin.succ_pred, Fin.succ_pred] at this)
            (fun k hk => ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_erase.mpr
              ⟨fun he => (Finset.mem_erase.mp hk).1 (Fin.succ_injective _ he), Finset.mem_univ _⟩⟩, Fin.pred_succ k⟩)
            (fun k hk => by rw [Fin.succ_pred])
        rw [hpr]; ring
    have hpow_le : (1 + (p : ℝ) + (q : ℝ)) * (1 + (p : ℝ) + (q : ℝ)) ^ q ≤ (1 + (p : ℝ) + ((q + 1 : ℕ) : ℝ)) ^ (q + 1) := by
      rw [← pow_succ']; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) (q + 1)
    have hsum_nn : 0 ≤ ∑ j : Fin (q + 1), δ j * ∏ k ∈ Finset.univ.erase j, M k :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hδ j) (Finset.prod_nonneg fun k _ => hM k)
    calc fullNorm _
        ≤ δ 0 * (1 + (p : ℝ) + (q : ℝ)) * secNorm wf + M 0 * (1 + (p : ℝ) + (q : ℝ)) * secNorm (wf - wg) :=
          (fullNorm_add_le _ _).trans (add_le_add (hst _ _ (hδ 0) (hfg 0) wf) (hst _ _ (hM 0) (hg 0) (wf - wg)))
      _ ≤ δ 0 * (1 + (p : ℝ) + (q : ℝ)) * ((∏ k : Fin q, M k.succ) * (1 + (p : ℝ) + (q : ℝ)) ^ q * secNorm v) +
          M 0 * (1 + (p : ℝ) + (q : ℝ)) * ((∑ j : Fin q, δ j.succ * ∏ k ∈ Finset.univ.erase j, M k.succ) * (1 + (p : ℝ) + (q : ℝ)) ^ q * secNorm v) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hwf_bd (mul_nonneg (hδ 0) (by positivity)))
            (mul_le_mul_of_nonneg_left hdiff_bd (mul_nonneg (hM 0) (by positivity)))
      _ = (∑ j : Fin (q + 1), δ j * ∏ k ∈ Finset.univ.erase j, M k) *
            ((1 + (p : ℝ) + (q : ℝ)) * (1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by rw [hsum_eq]; ring
      _ ≤ (∑ j : Fin (q + 1), δ j * ∏ k ∈ Finset.univ.erase j, M k) *
            (1 + (p : ℝ) + ((q + 1 : ℕ) : ℝ)) ^ (q + 1) * secNorm v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hsum_nn) (secNorm_nonneg v)

lemma hat_sub_truncFun {g : Tor3 → ℂ} (hg : smoothPer g) (S : Finset K) (k : K) :
    hat (g - truncFun S g) k = if k ∈ S then 0 else hat g k := by
  have hc_box : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
    rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
      ext y; simp [Pi.le_def]]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hce : ∀ q : K, Continuous (fun x : Tor3 =>
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (q i : ℝ) * x i : ℝ) : ℂ))) := continuous_eMode_b5t
  have hcek : Continuous (fun x : Tor3 =>
      Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))) :=
    (hce (-k)).congr fun x => by
      congr 1; push_cast; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Pi.neg_apply]; push_cast; ring
  have hcont_t : Continuous (truncFun S g) := by
    unfold truncFun
    have hs : ∀ R : Finset K, Continuous (fun x : Tor3 => ∑ m ∈ R, hat g m * eMode m x) := fun R => by
      induction R using Finset.induction with
      | empty => simpa using continuous_const
      | insert a R ha ih =>
        rw [show (fun x : Tor3 => ∑ m ∈ insert a R, hat g m * eMode m x) =
          fun x => hat g a * eMode a x + ∑ m ∈ R, hat g m * eMode m x from funext fun _ => Finset.sum_insert ha]
        exact (continuous_const.mul (hce a)).add ih
    exact hs S
  unfold hat
  rw [show (fun x : Tor3 => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (g - truncFun S g) x) =
      fun x : Tor3 =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * g x -
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * truncFun S g x
      from funext fun _ => mul_sub _ _ _]
  rw [MeasureTheory.integral_sub (f := fun x : Tor3 =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * g x)
      (g := fun x : Tor3 =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * truncFun S g x)
      ((hcek.mul hg.1.continuous).continuousOn.integrableOn_compact hc_box)
      ((hcek.mul hcont_t).continuousOn.integrableOn_compact hc_box)]
  have htr : ∫ x in Set.Icc (0 : Tor3) (fun _ => 1),
      Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * truncFun S g x =
      if k ∈ S then hat g k else 0 := by
    unfold truncFun
    rw [show (fun x : Tor3 => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) *
        ∑ m ∈ S, hat g m * eMode m x) =
      fun x : Tor3 => ∑ m ∈ S, Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) *
        (hat g m * eMode m x) from funext fun _ => Finset.mul_sum _ _ _]
    rw [integral_finset_sum_b5t _ S (fun m x =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (hat g m * eMode m x))
      fun m _ => (hcek.mul (continuous_const.mul (hce m))).continuousOn.integrableOn_compact hc_box]
    have hm : ∀ m ∈ S, ∫ x in Set.Icc (0 : Tor3) (fun _ => 1),
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (hat g m * eMode m x) =
        if k = m then hat g m else 0 := fun m _ => by
      simp_rw [show ∀ x : Tor3,
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (hat g m * eMode m x) =
        hat g m * (Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * eMode m x)
        from fun _ => by ring]
      rw [MeasureTheory.integral_const_mul]; change hat g m * hat (eMode m) k = _; rw [hat_eMode]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hm]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, Finset.sum_eq_single k (fun m _ hm => ite_eq_right hm.symm) (fun h => absurd hk h), ite_eq_left rfl]
    · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun m hm => ite_eq_right fun he : k = m => hk (he ▸ hm)
  rw [htr]; split_ifs <;> simp [hat]

lemma freeOp_sub_eq (j : Fin 3) {g1 g2 : Tor3 → ℂ} (hg1 : smoothPer g1) (hg2 : smoothPer g2) (a d : O) :
    freeOp j g1 a d - freeOp j g2 a d = freeOp j (g1 - g2) a d := by
  have hc_box : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
    rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
      ext y; simp [Pi.le_def]]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hhat_sub : ∀ k : K, hat (g1 - g2) k = hat g1 k - hat g2 k := fun k => by
    have hce : Continuous (fun x : Tor3 =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))) :=
      (continuous_eMode_b5t (-k)).congr fun x => by
        congr 1; push_cast; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Pi.neg_apply]; push_cast; ring
    unfold hat
    rw [show (fun x : Tor3 => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (g1 - g2) x) =
        fun x : Tor3 =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * g1 x -
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * g2 x
        from funext fun _ => mul_sub _ _ _]
    exact MeasureTheory.integral_sub ((hce.mul hg1.1.continuous).continuousOn.integrableOn_compact hc_box)
      ((hce.mul hg2.1.continuous).continuousOn.integrableOn_compact hc_box)
  match j with
  | 0 =>
    unfold freeOp ac; simp only [↓reduceIte, hhat_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  | 1 =>
    unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hhat_sub, ← star_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  | 2 =>
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    unfold freeOp; simp only [h20, h21, ↓reduceIte, hhat_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring

lemma smoothPer_truncFun (S : Finset K) (g : Tor3 → ℂ) : smoothPer (truncFun S g) := by
  constructor
  · unfold truncFun
    have hce : ∀ m : K, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x : Tor3 => hat g m * eMode m x) := fun m => by
      have hlin : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x : Tor3 => ∑ i : Fin 3, (m i : ℝ) * x i) := by
        have hs : ∀ R : Finset (Fin 3), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ))
            (fun x : Tor3 => ∑ i ∈ R, (m i : ℝ) * x i) := fun R => by
          induction R using Finset.induction with
          | empty => simpa using contDiff_const
          | insert i R hi ih =>
            rw [show (fun x : Tor3 => ∑ r ∈ insert i R, (m r : ℝ) * x r) =
              fun x => (m i : ℝ) * x i + ∑ r ∈ R, (m r : ℝ) * x r from funext fun _ => Finset.sum_insert hi]
            have hproj : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x : Tor3 => x i) :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
            exact (contDiff_const.mul hproj).add ih
        exact hs Finset.univ
      exact contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlin))))
    have hsum : ∀ R : Finset K, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x : Tor3 => ∑ m ∈ R, hat g m * eMode m x) :=
      fun R => by
        induction R using Finset.induction with
        | empty => simpa using contDiff_const
        | insert a R ha ih =>
          rw [show (fun x : Tor3 => ∑ m ∈ insert a R, hat g m * eMode m x) =
            fun x => hat g a * eMode a x + ∑ m ∈ R, hat g m * eMode m x from funext fun _ => Finset.sum_insert ha]
          exact (hce a).add ih
    exact hsum S
  · intro x k; unfold truncFun
    refine Finset.sum_congr rfl fun m _ => congrArg (hat g m * ·) ?_
    unfold eMode
    have hsum_r : ∑ i : Fin 3, (m i : ℝ) * (x i + (k i : ℝ)) =
        (∑ i : Fin 3, (m i : ℝ) * x i) + ((∑ i : Fin 3, m i * k i : ℤ) : ℝ) := by
      rw [Int.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    have hexp_eq : Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * (x i + (k i : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * x i : ℝ) : ℂ) +
        ((∑ i : Fin 3, m i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsum_r]
      simp only [mul_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma freeOp_col_tsum_le (j : Fin 3) {g : Tor3 → ℂ} (hg_sum : Summable (fun k : K => ‖hat g k‖)) (d : O) :
    Summable (fun a : O => ‖freeOp j g a d‖) ∧
    ∑' a : O, ‖freeOp j g a d‖ ≤ (∑' k : K, ‖hat g k‖) * (1 + (number d : ℝ)) ^ 2 := by
  have hsqrt_le : ∀ n : ℕ, Real.sqrt (n : ℝ) ≤ (n : ℝ) := fun n =>
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by
      cases n with
      | zero => norm_num
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith⟩
  have hle_num : ∀ k : K, d k ≤ number d := fun k => by
    by_cases hk : k ∈ d.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
    · rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _
  match j with
  | 0 =>
    let F : K → ℝ := fun k => ‖hat g k‖ * Real.sqrt ((d k : ℝ) + 1)
    have hF0 : ∀ k : K, 0 ≤ F k := fun k => mul_nonneg (norm_nonneg (hat g k)) (Real.sqrt_nonneg ((d k : ℝ) + 1))
    have hFs : Summable F := (hg_sum.mul_right (1 + (number d : ℝ))).of_nonneg_of_le hF0 fun k =>
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by
        have h1 : (d k : ℝ) ≤ (number d : ℝ) := by exact_mod_cast hle_num k
        nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]⟩) (norm_nonneg _)
    let φ : K → O := fun k => d + Finsupp.single k 1
    have hφ_inj : Function.Injective φ := fun k1 k2 he => by
      by_contra hne
      have h1 := Finsupp.ext_iff.mp (add_left_cancel he) k1
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      omega
    obtain ⟨G0, hG0_eq, hG0_zero, hG0_s, hG0_ts⟩ := summable_shift_of_inj φ hφ_inj F hF0 hFs
    have hbd : ∀ a : O, ‖freeOp 0 g a d‖ ≤ G0 a := fun a => by
      by_cases hex : ∃ k : K, φ k = a
      · obtain ⟨k0, rfl⟩ := hex
        rw [hG0_eq k0]
        unfold freeOp ac; simp only [↓reduceIte]
        have hsum_eq : ∑ k ∈ (φ k0).support,
            (if φ k0 = d + Finsupp.single k 1 then hat g k * (Real.sqrt ((d k : ℝ) + 1) : ℂ) else 0) =
            hat g k0 * (Real.sqrt ((d k0 : ℝ) + 1) : ℂ) := by
          rw [Finset.sum_eq_single k0]
          · rw [ite_eq_left rfl]
          · intro k _ hne; exact ite_eq_right fun he => hne (hφ_inj he.symm)
          · intro hc; exact absurd (by rw [Finsupp.mem_support_iff]; dsimp only [φ]; simp) hc
        rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [hG0_zero a fun k hk => hex ⟨k, hk⟩]
        unfold freeOp ac; simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun k _ => ite_eq_right fun he => hex ⟨k, he.symm⟩, norm_zero]
    have hsum_a : Summable (fun a : O => ‖freeOp 0 g a d‖) :=
      hG0_s.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    refine ⟨hsum_a, ?_⟩
    calc ∑' a : O, ‖freeOp 0 g a d‖
        ≤ ∑' a : O, G0 a := hsum_a.tsum_le_tsum hbd hG0_s
      _ = ∑' k : K, F k := hG0_ts
      _ ≤ (∑' k : K, ‖hat g k‖) * (1 + (number d : ℝ)) ^ 2 := by
          have hstep : ∀ k : K, F k ≤ ‖hat g k‖ * (1 + (number d : ℝ)) ^ 2 := fun k => by
            have h1 : Real.sqrt ((d k : ℝ) + 1) ≤ 1 + (number d : ℝ) :=
              Real.sqrt_le_iff.mpr ⟨by positivity, by
                have : (d k : ℝ) ≤ (number d : ℝ) := by exact_mod_cast hle_num k
                nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]⟩
            have h2 : 1 + (number d : ℝ) ≤ (1 + (number d : ℝ)) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]
            exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg (hat g k))
          exact (hFs.tsum_le_tsum hstep (hg_sum.mul_right ((1 + (number d : ℝ)) ^ 2))).trans_eq tsum_mul_right
  | 1 =>
    let S0 : Finset O := d.support.image fun k => d - Finsupp.single k 1
    have hzero : ∀ a : O, a ∉ S0 → freeOp 1 g a d = 0 := fun a ha => by
      unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, star_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      apply ite_eq_right; intro heq
      apply ha; refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      ext u
      have hu := Finsupp.ext_iff.mp heq u
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hu ⊢
      omega
    have hsa : Summable (fun a : O => ‖freeOp 1 g a d‖) :=
      summable_of_ne_finset_zero fun a ha => by rw [hzero a ha, norm_zero]
    refine ⟨hsa, ?_⟩
    rw [tsum_eq_sum fun a ha => by rw [hzero a ha, norm_zero]]
    calc ∑ a ∈ S0, ‖freeOp 1 g a d‖
        ≤ ∑ k ∈ d.support, ‖hat g k‖ * Real.sqrt (d k : ℝ) := by
          refine (Finset.sum_image_le_of_nonneg fun _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun k hk => ?_)
          unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, norm_star]
          have hpos : 1 ≤ d k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
          rw [Finset.sum_eq_single k]
          · have heq : d = (d - Finsupp.single k 1) + Finsupp.single k 1 := by
              ext u; by_cases hu : u = k <;> simp [hu]; omega
            rw [ite_eq_left heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            have : ((d - Finsupp.single k 1 : O) k : ℝ) + 1 = (d k : ℝ) := by
              have := Finsupp.ext_iff.mp heq k
              simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; exact_mod_cast this.symm
            rw [this]
          · intro h _ hne; apply ite_eq_right; intro heq
            have := Finsupp.ext_iff.mp heq h
            simp [Finsupp.single_eq_of_ne hne] at this
          · intro hc; exact absurd hk hc
      _ ≤ (∑ k ∈ d.support, ‖hat g k‖) * (1 + (number d : ℝ)) ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 : Real.sqrt (d k : ℝ) ≤ (number d : ℝ) :=
            (hsqrt_le (d k)).trans (by exact_mod_cast hle_num k)
          nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]
      _ ≤ (∑' k : K, ‖hat g k‖) * (1 + (number d : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (hg_sum.sum_le_tsum d.support fun _ _ => norm_nonneg _) (sq_nonneg _)
  | 2 =>
    let wt : K → K → ℝ := fun h k => ‖hat g (k - h)‖ * Real.sqrt (d h : ℝ) *
      Real.sqrt (((d - Finsupp.single h 1 : O) k : ℝ) + 1)
    have hwt0 : ∀ h k : K, 0 ≤ wt h k := fun h k => by dsimp only [wt]; positivity
    have hwt_s : ∀ h ∈ d.support, Summable (wt h) := fun h _ =>
      ((hg_sum.comp_injective (fun k1 k2 he => sub_left_inj.mp he)).mul_right
        ((number d : ℝ) * (1 + (number d : ℝ)))).of_nonneg_of_le (hwt0 h) fun k => by
        dsimp only [wt]; rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((hsqrt_le (d h)).trans (by exact_mod_cast hle_num h))
          (Real.sqrt_le_iff.mpr ⟨by positivity, by
            have : ((d - Finsupp.single h 1 : O) k : ℝ) ≤ (number d : ℝ) := by
              exact_mod_cast (Nat.sub_le (d k) _).trans (hle_num k)
            nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]⟩) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)
    let φ2 : K → K → O := fun h k => d - Finsupp.single h 1 + Finsupp.single k 1
    have hφ2_inj : ∀ h : K, Function.Injective (φ2 h) := fun h k1 k2 he => by
      by_contra hne
      have h1 := Finsupp.ext_iff.mp (add_left_cancel he) k1
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      omega
    have hG2_ex : ∀ h ∈ d.support, ∃ Gh : O → ℝ,
        (∀ k, Gh (φ2 h k) = wt h k) ∧ (∀ a, (∀ k, φ2 h k ≠ a) → Gh a = 0) ∧
        Summable Gh ∧ ∑' a : O, Gh a = ∑' k : K, wt h k := fun h hh =>
      summable_shift_of_inj (φ2 h) (hφ2_inj h) (wt h) (hwt0 h) (hwt_s h hh)
    let Gh : K → O → ℝ := fun h =>
      if hh : h ∈ d.support then Classical.choose (hG2_ex h hh) else fun _ => 0
    have hGh_eq : ∀ h ∈ d.support, ∀ k : K, Gh h (φ2 h k) = wt h k := fun h hh k => by
      dsimp only [Gh]; rw [dite_eq_left hh]; exact (Classical.choose_spec (hG2_ex h hh)).1 k
    have hGh_zero : ∀ h ∈ d.support, ∀ a : O, (∀ k : K, φ2 h k ≠ a) → Gh h a = 0 := fun h hh a hno => by
      dsimp only [Gh]; rw [dite_eq_left hh]; exact (Classical.choose_spec (hG2_ex h hh)).2.1 a hno
    have hGh_s : ∀ h ∈ d.support, Summable (Gh h) := fun h hh => by
      dsimp only [Gh]; rw [dite_eq_left hh]; exact (Classical.choose_spec (hG2_ex h hh)).2.2.1
    have hGh_ts : ∀ h ∈ d.support, ∑' a : O, Gh h a = ∑' k : K, wt h k := fun h hh => by
      dsimp only [Gh]; rw [dite_eq_left hh]; exact (Classical.choose_spec (hG2_ex h hh)).2.2.2
    let rhs : O → ℝ := fun a => ∑ h ∈ d.support, Gh h a
    have hbd : ∀ a : O, ‖freeOp 2 g a d‖ ≤ rhs a := fun a => by
      have h20 : ¬ ((2 : Fin 3) = 0) := by decide
      have h21 : ¬ ((2 : Fin 3) = 1) := by decide
      unfold freeOp; simp only [h20, h21, ↓reduceIte]
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
      by_cases hex : ∃ k : K, φ2 h k = a
      · obtain ⟨k0, rfl⟩ := hex
        rw [hGh_eq h hh k0]
        have hsum_eq : ∑ k ∈ (φ2 h k0).support,
            (if φ2 h k0 = d - Finsupp.single h 1 + Finsupp.single k 1 then
              hat g (k - h) * (Real.sqrt (d h : ℝ) : ℂ) * (Real.sqrt (((d - Finsupp.single h 1 : O) k : ℝ) + 1) : ℂ)
              else 0) =
            hat g (k0 - h) * (Real.sqrt (d h : ℝ) : ℂ) * (Real.sqrt (((d - Finsupp.single h 1 : O) k0 : ℝ) + 1) : ℂ) := by
          rw [Finset.sum_eq_single k0]
          · exact ite_eq_left rfl
          · intro k _ hne; exact ite_eq_right fun he => hne (hφ2_inj h he.symm)
          · intro hc; exact absurd (by rw [Finsupp.mem_support_iff]; dsimp only [φ2]; simp) hc
        rw [hsum_eq]; dsimp only [wt]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), le_refl]
      · rw [hGh_zero h hh a fun k hk => hex ⟨k, hk⟩]
        rw [Finset.sum_eq_zero fun k _ => ite_eq_right fun he => hex ⟨k, he.symm⟩, norm_zero]
    have hrhs_s : Summable rhs := summable_sum hGh_s
    have hsum_a : Summable (fun a : O => ‖freeOp 2 g a d‖) :=
      hrhs_s.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    refine ⟨hsum_a, ?_⟩
    calc ∑' a : O, ‖freeOp 2 g a d‖
        ≤ ∑' a : O, rhs a := hsum_a.tsum_le_tsum hbd hrhs_s
      _ = ∑ h ∈ d.support, ∑' a : O, Gh h a := Summable.tsum_finsetSum hGh_s
      _ = ∑ h ∈ d.support, ∑' k : K, wt h k := Finset.sum_congr rfl hGh_ts
      _ ≤ ∑ h ∈ d.support, (∑' k : K, ‖hat g k‖) * ((d h : ℝ) * (1 + (number d : ℝ))) :=
          Finset.sum_le_sum fun h hh => by
            calc ∑' k : K, wt h k
                ≤ ∑' k : K, ‖hat g (k - h)‖ * ((d h : ℝ) * (1 + (number d : ℝ))) :=
                  (hwt_s h hh).tsum_le_tsum (fun k => by
                    dsimp only [wt]; rw [mul_assoc]
                    refine mul_le_mul_of_nonneg_left (mul_le_mul (hsqrt_le (d h))
                      (Real.sqrt_le_iff.mpr ⟨by positivity, by
                        have : ((d - Finsupp.single h 1 : O) k : ℝ) ≤ (number d : ℝ) := by
                          exact_mod_cast (Nat.sub_le (d k) _).trans (hle_num k)
                        nlinarith [Nat.cast_nonneg (α := ℝ) (number d)]⟩) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
                    ((hg_sum.comp_injective (fun k1 k2 he => sub_left_inj.mp he)).mul_right _)
              _ = (∑' k : K, ‖hat g (k - h)‖) * ((d h : ℝ) * (1 + (number d : ℝ))) := tsum_mul_right
              _ = _ := by
                  have hsh : ∑' k : K, ‖hat g (k - h)‖ = ∑' k : K, ‖hat g k‖ :=
                    (Equiv.subRight h).tsum_eq fun k : K => ‖hat g k‖
                  rw [hsh]
      _ = (∑' k : K, ‖hat g k‖) * ((number d : ℝ) * (1 + (number d : ℝ))) := by
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.sum_mul]; congr 1; unfold number Finsupp.sum; push_cast; rfl
      _ ≤ (∑' k : K, ‖hat g k‖) * (1 + (number d : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) (number d)])
            (tsum_nonneg fun _ => norm_nonneg _)

lemma free_col_prod_bound : ∀ (r : ℕ) (k' : Fin r → Fin 3) (h' : Fin r → Tor3 → ℂ)
    (_hh' : ∀ j, Summable (fun k : K => ‖hat (h' j) k‖)) (d : O),
    Summable (fun tl : Fin r → O =>
      ∏ j : Fin r, ‖freeOp (k' j) (h' j) ((Fin.snoc (α := fun _ => O) tl d) j.castSucc) ((Fin.snoc (α := fun _ => O) tl d) j.succ)‖) ∧
    (∑' tl : Fin r → O,
      ∏ j : Fin r, ‖freeOp (k' j) (h' j) ((Fin.snoc (α := fun _ => O) tl d) j.castSucc) ((Fin.snoc (α := fun _ => O) tl d) j.succ)‖) ≤
      (∏ j : Fin r, ∑' k : K, ‖hat (h' j) k‖) * (1 + (number d : ℝ) + (r : ℝ)) ^ (2 * r) := by
  intro r
  induction r with
  | zero => intro _ _ _ _; exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ r ihr =>
    intro k' h' hh' d
    let e : (Fin (r + 1) → O) ≃ (O × (Fin r → O)) :=
      { toFun := fun tl => (tl (Fin.last r), fun j => tl j.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun tl => Fin.snoc_init_self tl
        right_inv := fun ⟨d1, tl⟩ => Prod.ext
          (by dsimp only; exact Fin.snoc_last (α := fun _ => O) d1 tl)
          (funext fun j => by dsimp only; exact Fin.snoc_castSucc (α := fun _ => O) d1 tl j) }
    have hfac : ∀ p : O × (Fin r → O),
        ∏ j : Fin (r + 1), ‖freeOp (k' j) (h' j)
          ((Fin.snoc (α := fun _ => O) (e.symm p) d) j.castSucc) ((Fin.snoc (α := fun _ => O) (e.symm p) d) j.succ)‖ =
        ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) p.1 d‖ *
          ∏ j : Fin r, ‖freeOp (k' j.castSucc) (h' j.castSucc)
            ((Fin.snoc (α := fun _ => O) p.2 p.1) j.castSucc) ((Fin.snoc (α := fun _ => O) p.2 p.1) j.succ)‖ := fun ⟨d1, tl⟩ => by
      rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
      · change ‖freeOp (k' (Fin.last r)) (h' (Fin.last r))
            ((Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) (Fin.last r).castSucc)
            ((Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) (Fin.last r).succ)‖ = _
        rw [Fin.snoc_castSucc (α := fun _ => O), Fin.snoc_last (α := fun _ => O), Fin.succ_last, Fin.snoc_last (α := fun _ => O)]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) j.castSucc.castSucc =
            (Fin.snoc (α := fun _ => O) tl d1) j.castSucc :=
          Fin.snoc_castSucc (α := fun _ => O) d (Fin.snoc (α := fun _ => O) tl d1) j.castSucc
        have h2 : (Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) j.castSucc.succ =
            (Fin.snoc (α := fun _ => O) tl d1) j.succ := by
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc (α := fun _ => O)]
        change ‖freeOp (k' j.castSucc) (h' j.castSucc)
            ((Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) j.castSucc.castSucc)
            ((Fin.snoc (α := fun _ => O) (Fin.snoc (α := fun _ => O) tl d1) d) j.castSucc.succ)‖ = _
        rw [h1, h2]
    have hpr_s := freeOp_col_tsum_le (k' (Fin.last r)) (hh' (Fin.last r)) d
    let P_r := (∏ j : Fin r, ∑' k : K, ‖hat (h' j.castSucc) k‖) * (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * r)
    have hrow_bd : ∀ d1 : O,
        ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d‖ *
          (∑' tl : Fin r → O, ∏ j : Fin r, ‖freeOp (k' j.castSucc) (h' j.castSucc)
            ((Fin.snoc (α := fun _ => O) tl d1) j.castSucc) ((Fin.snoc (α := fun _ => O) tl d1) j.succ)‖) ≤
        ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d‖ * P_r := fun d1 => by
      by_cases hz : freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d = 0
      · simp [hz]
      · have hle := freeOp_number_row_le (k' (Fin.last r)) (h' (Fin.last r)) d1 d hz
        exact mul_le_mul_of_nonneg_left ((ihr (k' ∘ Fin.castSucc) (h' ∘ Fin.castSucc)
          (fun j => hh' j.castSucc) d1).2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by
              have : (number d1 : ℝ) ≤ (number d : ℝ) + 1 := by exact_mod_cast hle
              push_cast; linarith) (2 * r))
            (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _))) (norm_nonneg _)
    let fPair : O × (Fin r → O) → ℝ := fun p =>
      ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) p.1 d‖ *
        ∏ j : Fin r, ‖freeOp (k' j.castSucc) (h' j.castSucc)
          ((Fin.snoc (α := fun _ => O) p.2 p.1) j.castSucc) ((Fin.snoc (α := fun _ => O) p.2 p.1) j.succ)‖
    have hfPair_nn : ∀ p : O × (Fin r → O), 0 ≤ fPair p := fun _ =>
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hfPair_row : ∀ d1 : O, Summable (fun tl : Fin r → O => fPair (d1, tl)) := fun d1 =>
      (ihr (k' ∘ Fin.castSucc) (h' ∘ Fin.castSucc) (fun j => hh' j.castSucc) d1).1.mul_left
        ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d‖
    have hfPair_col : Summable (fun d1 : O => ∑' tl : Fin r → O, fPair (d1, tl)) :=
      (hpr_s.1.mul_right P_r).of_nonneg_of_le
        (fun d1 => tsum_nonneg fun tl => hfPair_nn (d1, tl))
        fun d1 => by dsimp only [fPair]; rw [tsum_mul_left]; exact hrow_bd d1
    have hsum_pair : Summable fPair :=
      (summable_prod_of_nonneg (f := fPair) hfPair_nn).mpr ⟨hfPair_row, hfPair_col⟩
    have hts_s : Summable (fun tl : Fin (r + 1) → O =>
        ∏ j : Fin (r + 1), ‖freeOp (k' j) (h' j) ((Fin.snoc (α := fun _ => O) tl d) j.castSucc) ((Fin.snoc (α := fun _ => O) tl d) j.succ)‖) :=
      e.symm.summable_iff.mp (hsum_pair.congr fun p => (hfac p).symm)
    refine ⟨hts_s, ?_⟩
    rw [← e.symm.tsum_eq, tsum_congr hfac, hsum_pair.tsum_prod]
    calc ∑' d1 : O, ∑' tl : Fin r → O, fPair (d1, tl)
        ≤ ∑' d1 : O, ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d‖ * P_r :=
          (summable_prod_fst_of_nonneg hfPair_nn hsum_pair).tsum_le_tsum
            (fun d1 => by dsimp only [fPair]; rw [tsum_mul_left]; exact hrow_bd d1) (hpr_s.1.mul_right P_r)
      _ = (∑' d1 : O, ‖freeOp (k' (Fin.last r)) (h' (Fin.last r)) d1 d‖) * P_r := tsum_mul_right
      _ ≤ ((∑' k : K, ‖hat (h' (Fin.last r)) k‖) * (1 + (number d : ℝ)) ^ 2) * P_r :=
          mul_le_mul_of_nonneg_right hpr_s.2 (mul_nonneg (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _) (by positivity))
      _ ≤ (∏ j : Fin (r + 1), ∑' k : K, ‖hat (h' j) k‖) * (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * (r + 1)) := by
          rw [Fin.prod_univ_castSucc]
          have hpow : (1 + (number d : ℝ)) ^ 2 * (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * r) ≤
              (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * (r + 1)) := by
            rw [show 2 * (r + 1) = 2 + 2 * r by ring, pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2) (by positivity)
          dsimp [P_r]
          calc ((∑' k : K, ‖hat (h' (Fin.last r)) k‖) * (1 + (number d : ℝ)) ^ 2) *
                ((∏ j : Fin r, ∑' k : K, ‖hat (h' j.castSucc) k‖) * (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * r))
              = ((∏ j : Fin r, ∑' k : K, ‖hat (h' j.castSucc) k‖) * ∑' k : K, ‖hat (h' (Fin.last r)) k‖) *
                  ((1 + (number d : ℝ)) ^ 2 * (1 + (number d : ℝ) + ((r + 1 : ℕ) : ℝ)) ^ (2 * r)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg
                (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))

lemma summable_w_mul_pow (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (M : ℕ) :
    Summable (fun a : O => w sel t b a * (1 + (number a : ℝ)) ^ M) := by
  have hw2 := (summable_w_and_z_eq sel (half_pos ht) (half_pos hb)).1
  let c0 : ℝ := min (t * Real.pi ^ 2) (b / 2)
  have hc0 : 0 < c0 := lt_min (by positivity) (half_pos hb)
  have hdec : ∀ a : O, w sel t b a ≤ Real.exp (-c0 * (number a : ℝ)) * w sel (t / 2) (b / 2) a := fun a => by
    cases sel with
    | false =>
      unfold w; simp only [Bool.false_eq_true, ↓reduceIte, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hE := energy_nonneg a; have hc : c0 ≤ b / 2 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (number a)]
    | true =>
      unfold w; simp only [↓reduceIte]
      by_cases h0 : a 0 = 0
      · simp only [h0, ↓reduceIte, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hE : 2 * Real.pi ^ 2 * (number a : ℝ) ≤ energy a := by
          unfold energy number Finsupp.sum; rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : k ≠ 0 := fun he => (Finsupp.mem_support_iff.mp hk) (he ▸ h0)
          have hnorm : (1 : ℝ) ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
            have : ∃ i : Fin 3, k i ≠ 0 := by by_contra h; push Not at h; exact hk0 (funext h)
            obtain ⟨i, hi⟩ := this
            have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
              have hz : (1 : ℤ) ≤ (k i) ^ 2 := by rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
              exact_mod_cast hz
            exact h1.trans (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))
          change 2 * Real.pi ^ 2 * (a k : ℝ) ≤ (a k : ℝ) * eps k
          unfold eps
          have hpi : 0 ≤ 2 * Real.pi ^ 2 := by positivity
          calc 2 * Real.pi ^ 2 * (a k : ℝ) = (a k : ℝ) * (2 * Real.pi ^ 2 * 1) := by ring
            _ ≤ (a k : ℝ) * (2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hpi) (Nat.cast_nonneg _)
        have hc : c0 ≤ t * Real.pi ^ 2 := min_le_left _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) (number a)]
      · simp [h0]
  let K0 : ℝ := (M.factorial : ℝ) * Real.exp c0 / c0 ^ M
  refine (hw2.mul_left K0).of_nonneg_of_le
    (fun a => mul_nonneg (w_nonneg_b5t sel t b a) (by positivity)) fun a => ?_
  have hpoly : (1 + (number a : ℝ)) ^ M * Real.exp (-c0 * (number a : ℝ)) ≤ K0 := by
    have htay := Real.pow_div_factorial_le_exp (c0 * (1 + (number a : ℝ))) (by positivity) M
    have hfac_pos : 0 < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have hmul : (c0 * (1 + (number a : ℝ))) ^ M ≤ (M.factorial : ℝ) * Real.exp (c0 * (1 + (number a : ℝ))) := by
      have := (div_le_iff₀ hfac_pos).mp htay; linarith
    rw [mul_pow] at hmul
    have h1 : (1 + (number a : ℝ)) ^ M ≤ (M.factorial : ℝ) * Real.exp (c0 * (1 + (number a : ℝ))) / c0 ^ M :=
      (le_div_iff₀ (pow_pos hc0 M)).mpr (by linarith)
    calc (1 + (number a : ℝ)) ^ M * Real.exp (-c0 * (number a : ℝ))
        ≤ (M.factorial : ℝ) * Real.exp (c0 * (1 + (number a : ℝ))) / c0 ^ M * Real.exp (-c0 * (number a : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = K0 := by
          dsimp [K0]; rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
          rw [show c0 * (1 + (number a : ℝ)) + -c0 * (number a : ℝ) = c0 by ring]
  calc w sel t b a * (1 + (number a : ℝ)) ^ M
      ≤ (Real.exp (-c0 * (number a : ℝ)) * w sel (t / 2) (b / 2) a) * (1 + (number a : ℝ)) ^ M :=
        mul_le_mul_of_nonneg_right (hdec a) (by positivity)
    _ = ((1 + (number a : ℝ)) ^ M * Real.exp (-c0 * (number a : ℝ))) * w sel (t / 2) (b / 2) a := by ring
    _ ≤ K0 * w sel (t / 2) (b / 2) a := mul_le_mul_of_nonneg_right hpoly (w_nonneg_b5t sel _ _ a)

lemma free_term_gen_bound (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {q : ℕ} (kind : Fin q → Fin 3) (h : Fin q → Tor3 → ℂ)
    (hh : ∀ j, Summable (fun k : K => ‖hat (h j) k‖)) :
    let B : ℝ := (∏ j : Fin q, ∑' k : K, ‖hat (h j) k‖) *
      ∑' a0 : O, (w sel t b a0 / z sel t b) * (1 + (number a0 : ℝ) + (q : ℝ)) ^ (2 * q)
    Summable (fun a : Fin (q + 1) → O =>
      if a (Fin.last q) = a 0 then
        (w sel t b (a 0) / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) (a j.castSucc) (a j.succ)‖
      else 0) ∧
    (∑' a : Fin (q + 1) → O,
      if a (Fin.last q) = a 0 then
        (w sel t b (a 0) / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) (a j.castSucc) (a j.succ)‖
      else 0) ≤ B := by
  have hz_pos : 0 < z sel t b := (summable_w_and_z_eq sel ht hb).2.2
  let eAll : (Fin (q + 1) → O) ≃ (O × (Fin q → O)) :=
    { toFun := fun a => (a (Fin.last q), fun j => a j.castSucc)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun a => Fin.snoc_init_self a
      right_inv := fun ⟨d, tl⟩ => Prod.ext
        (by dsimp only; exact Fin.snoc_last (α := fun _ => O) d tl)
        (funext fun j => by dsimp only; exact Fin.snoc_castSucc (α := fun _ => O) d tl j) }
  have hsum_w : Summable (fun a0 : O => (w sel t b a0 / z sel t b) * (1 + (number a0 : ℝ) + (q : ℝ)) ^ (2 * q)) := by
    have hs := (summable_w_mul_pow sel ht hb (2 * q)).mul_left ((1 + (q : ℝ)) ^ (2 * q) / z sel t b)
    refine hs.of_nonneg_of_le (fun a0 => mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le) (by positivity)) fun a0 => ?_
    have hle : 1 + (number a0 : ℝ) + (q : ℝ) ≤ (1 + (q : ℝ)) * (1 + (number a0 : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (number a0), Nat.cast_nonneg (α := ℝ) q]
    calc (w sel t b a0 / z sel t b) * (1 + (number a0 : ℝ) + (q : ℝ)) ^ (2 * q)
        ≤ (w sel t b a0 / z sel t b) * ((1 + (q : ℝ)) * (1 + (number a0 : ℝ))) ^ (2 * q) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
      _ = _ := by rw [mul_pow]; ring
  let G : O × (Fin q → O) → ℝ := fun ⟨d, tl⟩ =>
    (w sel t b d / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) ((Fin.snoc (α := fun _ => O) tl d) j.castSucc) ((Fin.snoc (α := fun _ => O) tl d) j.succ)‖
  have hG_s : Summable G :=
    (summable_prod_of_nonneg fun ⟨_, _⟩ => mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mpr
      ⟨fun d => (free_col_prod_bound q kind h hh d).1.mul_left _,
       (hsum_w.mul_left (∏ j : Fin q, ∑' k : K, ‖hat (h j) k‖)).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun d => by
          rw [tsum_mul_left]
          calc (w sel t b d / z sel t b) * ∑' tl, _
              ≤ (w sel t b d / z sel t b) * ((∏ j : Fin q, ∑' k : K, ‖hat (h j) k‖) * (1 + (number d : ℝ) + (q : ℝ)) ^ (2 * q)) :=
                mul_le_mul_of_nonneg_left (free_col_prod_bound q kind h hh d).2 (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
            _ = _ := by ring⟩
  have hle_G : ∀ a : Fin (q + 1) → O,
      (if a (Fin.last q) = a 0 then
        (w sel t b (a 0) / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) (a j.castSucc) (a j.succ)‖
      else 0) ≤ G (eAll a) := fun a => by
    split_ifs with heq
    · change (w sel t b (a 0) / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) (a j.castSucc) (a j.succ)‖ ≤
          (w sel t b (a (Fin.last q)) / z sel t b) *
            ∏ j : Fin q, ‖freeOp (kind j) (h j) ((Fin.snoc (α := fun _ => O) (fun j => a j.castSucc) (a (Fin.last q))) j.castSucc)
              ((Fin.snoc (α := fun _ => O) (fun j => a j.castSucc) (a (Fin.last q))) j.succ)‖
      have hsnoc : Fin.snoc (α := fun _ => O) (fun j => a j.castSucc) (a (Fin.last q)) = a :=
        Fin.snoc_init_self a
      rw [hsnoc, heq]
    · exact mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hs_lhs : Summable (fun a : Fin (q + 1) → O =>
      if a (Fin.last q) = a 0 then
        (w sel t b (a 0) / z sel t b) * ∏ j : Fin q, ‖freeOp (kind j) (h j) (a j.castSucc) (a j.succ)‖
      else 0) :=
    (eAll.summable_iff.mpr hG_s).of_nonneg_of_le
      (fun a => by split_ifs <;> [exact mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _); exact le_rfl])
      hle_G
  refine ⟨hs_lhs, (hs_lhs.tsum_le_tsum hle_G (eAll.summable_iff.mpr hG_s)).trans ?_⟩
  rw [eAll.tsum_eq G, hG_s.tsum_prod]
  calc ∑' d : O, ∑' tl : Fin q → O, G (d, tl)
      ≤ ∑' d : O, (∏ j : Fin q, ∑' k : K, ‖hat (h j) k‖) * ((w sel t b d / z sel t b) * (1 + (number d : ℝ) + (q : ℝ)) ^ (2 * q)) :=
        (summable_prod_fst_of_nonneg
          (fun ⟨_, _⟩ => mul_nonneg (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hG_s).tsum_le_tsum (fun d => by
          dsimp [G]; rw [tsum_mul_left]
          calc (w sel t b d / z sel t b) * ∑' tl, _
              ≤ (w sel t b d / z sel t b) * ((∏ j : Fin q, ∑' k : K, ‖hat (h j) k‖) * (1 + (number d : ℝ) + (q : ℝ)) ^ (2 * q)) :=
                mul_le_mul_of_nonneg_left (free_col_prod_bound q kind h hh d).2 (div_nonneg (w_nonneg_b5t _ _ _ _) hz_pos.le)
            _ = _ := by ring) (hsum_w.mul_left _)
    _ = _ := tsum_mul_left

end FerroDQSTL
