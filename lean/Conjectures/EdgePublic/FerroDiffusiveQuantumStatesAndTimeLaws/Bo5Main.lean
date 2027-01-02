import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.Bo5Trunc

/-
Complete proof of Conjunct 2 (`conjunct2_bo5`, Eq. (Bo5)).
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

private lemma w_nonneg_b5m (sel : Bool) (t b : ℝ) (a : O) : 0 ≤ w sel t b a := by
  unfold w; cases sel <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Real.exp_nonneg _
  · split_ifs <;> positivity

private lemma summable_prod_fst_b5m {α β : Type*} {f : α × β → ℝ}
    (hf : ∀ p, 0 ≤ f p) (hs : Summable f) : Summable (fun a : α => ∑' b : β, f (a, b)) :=
  ((summable_prod_of_nonneg hf).mp hs).2

private def secBlock {l : ℕ} (p : ℕ) (W : M l) :
    Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  fun X Y => W X.1 Y.1

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma secInner_sub_left {l p : ℕ} (u1 u2 w : FerroSpinGap.HSec l p → ℂ) :
    secInner (u1 - u2) w = secInner u1 w - secInner u2 w := by
  unfold secInner; simp_rw [Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

private lemma secInner_add_right {l p : ℕ} (u w1 w2 : FerroSpinGap.HSec l p → ℂ) :
    secInner u (w1 + w2) = secInner u w1 + secInner u w2 := by
  unfold secInner; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma secInner_sub_right {l p : ℕ} (u w1 w2 : FerroSpinGap.HSec l p → ℂ) :
    secInner u (w1 - w2) = secInner u w1 - secInner u w2 := by
  unfold secInner; simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma secInner_decomp_err {l p : ℕ} (W : M l)
    (va vb pa pb : FerroSpinGap.HSec l p → ℂ) (tgt : Q l → ℂ) :
    secInner va (fun A => (W *ᵥ embedSec l p vb) A.1) - secInner pa (fun A => tgt A.1) =
    secInner (va - pa) (fun A => (W *ᵥ embedSec l p vb) A.1) +
    secInner pa (fun A => (W *ᵥ embedSec l p (vb - pb)) A.1) +
    secInner pa (fun A => (W *ᵥ embedSec l p pb - tgt) A.1) := by
  have hemb_sub : embedSec l p (vb - pb) = embedSec l p vb - embedSec l p pb := by
    funext A; simp only [embedSec, Pi.sub_apply]; split_ifs <;> ring
  rw [secInner_sub_left, add_assoc, ← secInner_add_right]
  have hsum_eq : (fun A : FerroSpinGap.HSec l p =>
      (W *ᵥ embedSec l p (vb - pb)) A.1 + (W *ᵥ embedSec l p pb - tgt) A.1) =
      fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p vb) A.1 - tgt A.1 := by
    funext A; simp only [hemb_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
  change secInner va _ - secInner pa _ =
    (secInner va _ - secInner pa _) + secInner pa (fun A => (W *ᵥ embedSec l p (vb - pb)) A.1 + (W *ᵥ embedSec l p pb - tgt) A.1)
  rw [hsum_eq, show (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p vb) A.1 - tgt A.1) =
    (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p vb) A.1) - (fun A : FerroSpinGap.HSec l p => tgt A.1) from rfl,
    secInner_sub_right]; ring

private lemma summable_fiber_sum {α : Type*} (f : α → ℝ) (idx : α → ℕ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun p : ℕ => ∑' a : {a : α // idx a = p}, f a.1) := by
  refine summable_of_sum_le (c := ∑' a, f a) (fun _ => tsum_nonneg fun _ => hf0 _) fun s => ?_
  have hsum_eq : ∀ t : Finset ℕ,
      ∑ p ∈ t, (∑' a : {a : α // idx a = p}, f a.1) =
      ∑' a : α, if idx a ∈ t then f a else 0 := fun t => by
    induction t using Finset.induction with
    | empty => simp
    | insert p t hp ih =>
      rw [Finset.sum_insert hp, ih]
      have hfib : (∑' a : {a : α // idx a = p}, f a.1) = ∑' a : α, if idx a = p then f a else 0 := by
        have h := Subtype.val_injective (p := fun a : α => idx a = p) |>.tsum_eq
          (f := fun a : α => if idx a = p then f a else 0)
          fun a hne => by
            by_contra hc; apply hne
            have hne' : idx a ≠ p := fun he => hc ⟨⟨a, he⟩, rfl⟩
            exact ite_eq_right hne'
        exact (tsum_congr fun a => (ite_eq_left a.2).symm).trans h
      rw [hfib]
      have ha : Summable (fun a : α => if idx a = p then f a else 0) :=
        hf.of_nonneg_of_le (fun a => by split_ifs <;> [exact hf0 a; exact le_rfl])
          (fun a => by split_ifs <;> [exact le_rfl; exact hf0 a])
      have hb : Summable (fun a : α => if idx a ∈ t then f a else 0) :=
        hf.of_nonneg_of_le (fun a => by split_ifs <;> [exact hf0 a; exact le_rfl])
          (fun a => by split_ifs <;> [exact le_rfl; exact hf0 a])
      rw [← ha.tsum_add hb]
      refine tsum_congr fun a => ?_
      by_cases h1 : idx a = p
      · have h2 : idx a ∉ t := fun hm => hp (h1 ▸ hm)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Finset.mem_insert.mpr (Or.inl h1)), add_zero]
      · by_cases h2 : idx a ∈ t
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Finset.mem_insert_of_mem h2), zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp [h1, h2]), add_zero]
  rw [hsum_eq s]
  have hs_sub : Summable (fun a : α => if idx a ∈ s then f a else 0) :=
    hf.of_nonneg_of_le (fun a => by split_ifs <;> [exact hf0 a; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact hf0 a])
  exact hs_sub.tsum_le_tsum (fun a => by split_ifs <;> [exact le_rfl; exact hf0 a]) hf

private lemma tendsto_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun l => ∑ i ∈ s, f i l) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun l => ∑ i ∈ insert a s, f i l) = fun l => f a l + ∑ i ∈ s, f i l :=
      funext fun l => Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_r {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun l => ∑ i ∈ s, f i l) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun l => ∑ i ∈ insert a s, f i l) = fun l => f a l + ∑ i ∈ s, f i l :=
      funext fun l => Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_tail_norm {α : Type*} [NormedAddCommGroup α] {u : ℕ → α} (hu : Summable u) :
    Filter.Tendsto (fun P : ℕ => ‖(∑' p : ℕ, u p) - ∑ p ∈ Finset.range P, u p‖)
      Filter.atTop (nhds 0) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hu.hasSum.tendsto_sum_nat
  exact h.congr fun P => norm_sub_rev _ _

private lemma secNorm_le_fullNorm {l p : ℕ} (w : Q l → ℂ) :
    secNorm (fun A : FerroSpinGap.HSec l p => w A.1) ≤ fullNorm w := by
  refine Real.sqrt_le_sqrt ?_
  unfold secNormSq fullNormSq
  calc ∑ A : FerroSpinGap.HSec l p, ‖w A.1‖ ^ 2
      = ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), ‖w A‖ ^ 2 :=
        Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private lemma embedSec_psi_eq_rfl {l p : ℕ} (b' : O) (hb' : number b' = p) :
    embedSec l p (psi l b' hb') = embedSec l (number b') (psi l b' rfl) := by
  cases hb'; rfl

private lemma psi_embed_inner_tendsto {p : ℕ} (a c : O) (ha : number a = p) :
    Filter.Tendsto (fun l : ℕ =>
      secInner (psi l a ha) (fun A => embedSec l (number c) (psi l c rfl) A.1))
      Filter.atTop (nhds (if c = a then (1 : ℂ) else 0)) := by
  have hR_at : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
    simp_rw [V_eq_R_pow]; exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hR_at
  by_cases hnum : number c = p
  · let M1 := c.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
    let M2 := a.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
    have hL0 : ∀ l ≥ M1 + M2 + 1, ∀ k1 ∈ c.support, ∀ k2 ∈ a.support, ∀ i : Fin 3,
        (k1 i - k2 i).natAbs < l + 3 := fun l hl k1 hk1 k2 hk2 i => by
      have h1 := (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
      have h2 := (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
      omega
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨M1 + M2 + 1, fun l hl => ?_⟩)
      ((tendsto_const_nhds (x := psiNormSqBound p)).div_atTop hV_at))
    have hrew : secInner (psi l a ha) (fun A => embedSec l (number c) (psi l c rfl) A.1) =
        secInner (psi l a ha) (psi l c hnum) := by
      unfold secInner; refine Finset.sum_congr rfl fun A _ => ?_; congr 1
      dsimp only [embedSec]; rw [dite_eq_left (A.2.trans hnum.symm)]
      cases hnum; rfl
    rw [hrew]
    have hbd := psi_inner_eq l a c ha hnum (fun k1 hk1 k2 hk2 i => by
      have := hL0 l hl k2 hk2 k1 hk1 i
      rwa [show (k1 i - k2 i).natAbs = (k2 i - k1 i).natAbs by rw [← Int.natAbs_neg]; congr 1; ring])
    by_cases he : c = a
    · rw [ite_eq_left he]; rw [ite_eq_left he.symm] at hbd; exact hbd
    · rw [ite_eq_right he]; rw [ite_eq_right (Ne.symm he)] at hbd; exact hbd
  · have hne : c ≠ a := fun he => hnum (by rw [he, ha])
    simp_rw [ite_eq_right hne]
    have hz : ∀ l, secInner (psi l a ha) (fun A => embedSec l (number c) (psi l c rfl) A.1) = 0 :=
      fun l => Finset.sum_eq_zero fun A _ => by
        dsimp only [embedSec]; rw [dite_eq_right (by rw [A.2]; exact Ne.symm hnum), mul_zero]
    simp_rw [hz]; exact tendsto_const_nhds

private lemma word_sec_inner_tendsto (sel : Bool) {q : ℕ} (kind : Fin q → Fin 3)
    (g : Fin q → Tor3 → ℂ) (Mg : Fin q → ℝ) (hMg : ∀ j, 0 ≤ Mg j) (hg : ∀ j x, ‖g j x‖ ≤ Mg j)
    (S : Fin q → Finset K) (s : Fin q → ℝ) (time : ℕ → Fin q → ℝ)
    (_htime : ∀ j, Filter.Tendsto (fun l => time l j) Filter.atTop (nhds (s j)))
    (_hg_eq : ∀ j, ∃ h : Tor3 → ℂ, g j = truncFun (S j) h)
    {p : ℕ} (a b' : O) (ha : keepOcc sel p a) (hb' : keepOcc sel p b')
    (T : Finset (Fin (q + 1) → O))
    (hT_lim : Filter.Tendsto (fun l : ℕ =>
      fullNorm (wordMat l kind g (time l) *ᵥ embedSec l (number b') (psi l b' rfl) -
        ∑ tl ∈ T, (∏ j : Fin q,
          Complex.exp (Complex.I * ((s j * (energy (tl j.castSucc) - energy (tl j.succ)) : ℝ) : ℂ)) *
            freeOp (kind j) (g j) (tl j.castSucc) (tl j.succ)) •
          embedSec l (number (tl 0)) (psi l (tl 0) rfl)))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun l : ℕ =>
      secInner (vVec sel l p a ha.1)
        (fun A => (wordMat l kind g (time l) *ᵥ embedSec l p (vVec sel l p b' hb'.1)) A.1))
      Filter.atTop (nhds (∑ tl ∈ T, if tl 0 = a then
        ∏ j : Fin q,
          Complex.exp (Complex.I * ((s j * (energy (tl j.castSucc) - energy (tl j.succ)) : ℝ) : ℂ)) *
            freeOp (kind j) (g j) (tl j.castSucc) (tl j.succ) else 0)) := by
  let cT : (Fin (q + 1) → O) → ℂ := fun tl =>
    ∏ j : Fin q,
      Complex.exp (Complex.I * ((s j * (energy (tl j.castSucc) - energy (tl j.succ)) : ℝ) : ℂ)) *
        freeOp (kind j) (g j) (tl j.castSucc) (tl j.succ)
  let Cw : ℝ := (∏ j : Fin q, Mg j) * (1 + (p : ℝ) + (q : ℝ)) ^ q
  have hCw_nn : 0 ≤ Cw := mul_nonneg (Finset.prod_nonneg fun j _ => hMg j) (by positivity)
  have hpsi_a := tendsto_secNorm_psi p a ha.1
  have hpsi_b := tendsto_secNorm_psi p b' hb'.1
  have hva := tendsto_vVec_sub_psi sel p a ha
  have hvb := tendsto_vVec_sub_psi sel p b' hb'
  have hlim_sum : Filter.Tendsto (fun l : ℕ =>
      secInner (psi l a ha.1) (fun A => (∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) A.1))
      Filter.atTop (nhds (∑ tl ∈ T, if tl 0 = a then cT tl else 0)) := by
    have hrew : ∀ l, secInner (psi l a ha.1) (fun A => (∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) A.1) =
        ∑ tl ∈ T, cT tl * secInner (psi l a ha.1) (fun A => embedSec l (number (tl 0)) (psi l (tl 0) rfl) A.1) :=
      fun l => by
        unfold secInner
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun tl _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hrew]
    have hlim_eq : (∑ tl ∈ T, if tl 0 = a then cT tl else 0) =
        ∑ tl ∈ T, cT tl * (if tl 0 = a then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun tl _ => by split_ifs <;> simp
    rw [hlim_eq]
    exact tendsto_finset_sum_c T _ _ fun tl _ => (psi_embed_inner_tendsto a (tl 0) ha.1).const_mul (cT tl)
  have hdiff_lim : Filter.Tendsto (fun l : ℕ =>
      secInner (vVec sel l p a ha.1) (fun A => (wordMat l kind g (time l) *ᵥ embedSec l p (vVec sel l p b' hb'.1)) A.1) -
      secInner (psi l a ha.1) (fun A => (∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) A.1))
      Filter.atTop (nhds 0) := by
    let bd : ℕ → ℝ := fun l =>
      secNorm (vVec sel l p a ha.1 - psi l a ha.1) * (Cw * 3) +
      2 * (Cw * secNorm (vVec sel l p b' hb'.1 - psi l b' hb'.1)) +
      2 * fullNorm (wordMat l kind g (time l) *ᵥ embedSec l (number b') (psi l b' rfl) -
        ∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl))
    have hbd_lim : Filter.Tendsto bd Filter.atTop (nhds 0) := by
      have h123 := ((hva.mul_const (Cw * 3)).add ((hvb.const_mul Cw).const_mul 2)).add (hT_lim.const_mul 2)
      rw [show (0 * (Cw * 3) + 2 * (Cw * 0) + 2 * 0 : ℝ) = 0 by ring] at h123
      exact h123
    have hev : ∀ᶠ l : ℕ in Filter.atTop,
        ‖secInner (vVec sel l p a ha.1) (fun A => (wordMat l kind g (time l) *ᵥ embedSec l p (vVec sel l p b' hb'.1)) A.1) -
         secInner (psi l a ha.1) (fun A => (∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)) A.1) - 0‖ ≤ bd l :=
      ((hpsi_a.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
        ((hpsi_b.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
          ((hva.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
            (hvb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))))).mono
        fun l ⟨hpa, hpb, _, hvdb⟩ => by
          let W := wordMat l kind g (time l)
          let va := vVec sel l p a ha.1
          let vb := vVec sel l p b' hb'.1
          let pa := psi l a ha.1
          let pb := psi l b' hb'.1
          let tgt := ∑ tl ∈ T, cT tl • embedSec l (number (tl 0)) (psi l (tl 0) rfl)
          rw [sub_zero, secInner_decomp_err W va vb pa pb tgt]
          have hvb_n : secNorm vb ≤ 3 := by
            have := secNorm_add_le (vb - pb) pb; rw [sub_add_cancel] at this; linarith
          have hpa_n : secNorm pa ≤ 2 := hpa.le
          have hWvb : secNorm (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p vb) A.1) ≤ Cw * 3 := by
            obtain ⟨_, _, _, _, hbd⟩ := wordMat_norm_le q l kind g Mg hMg hg (time l) p vb
            exact (secNorm_le_fullNorm _).trans (hbd.trans (mul_le_mul_of_nonneg_left hvb_n hCw_nn))
          have hWdiff : secNorm (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p (vb - pb)) A.1) ≤ Cw * secNorm (vb - pb) := by
            obtain ⟨_, _, _, _, hbd⟩ := wordMat_norm_le q l kind g Mg hMg hg (time l) p (vb - pb)
            exact (secNorm_le_fullNorm _).trans hbd
          have hWerr : secNorm (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p pb - tgt) A.1) ≤
              fullNorm (W *ᵥ embedSec l (number b') (psi l b' rfl) - tgt) := by
            rw [← embedSec_psi_eq_rfl b' hb'.1]; exact secNorm_le_fullNorm _
          have ht1 : ‖secInner (va - pa) (fun A => (W *ᵥ embedSec l p vb) A.1)‖ ≤ secNorm (va - pa) * (Cw * 3) :=
            (secInner_norm_le _ _).trans (mul_le_mul_of_nonneg_left hWvb (secNorm_nonneg _))
          have ht2 : ‖secInner pa (fun A => (W *ᵥ embedSec l p (vb - pb)) A.1)‖ ≤ 2 * (Cw * secNorm (vb - pb)) :=
            (secInner_norm_le _ _).trans (mul_le_mul hpa_n hWdiff (secNorm_nonneg _) (by norm_num))
          have ht3 : ‖secInner pa (fun A => (W *ᵥ embedSec l p pb - tgt) A.1)‖ ≤
              2 * fullNorm (W *ᵥ embedSec l (number b') (psi l b' rfl) - tgt) :=
            (secInner_norm_le _ _).trans (mul_le_mul hpa_n hWerr (secNorm_nonneg _) (by norm_num))
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev hbd_lim)
  have hres := hdiff_lim.add hlim_sum
  rw [zero_add] at hres
  exact hres.congr fun l => sub_add_cancel _ _

private lemma free_sector_col_le (sel : Bool) {q : ℕ} (kind : Fin q → Fin 3)
    (f g : Fin q → Tor3 → ℂ) (hf : ∀ j, smoothPer (f j)) (hg : ∀ j, smoothPer (g j))
    (hhat_le : ∀ j m, ‖hat (g j) m‖ ≤ ‖hat (f j) m‖) (p : ℕ) (a0 : {a : O // keepOcc sel p a}) :
    Summable (fun tl : Fin q → O => ∏ j : Fin q,
      ‖freeOp (kind j) (g j) ((Fin.snoc (α := fun _ => O) tl a0.1) j.castSucc)
        ((Fin.snoc (α := fun _ => O) tl a0.1) j.succ)‖) ∧
    (∑' tl : Fin q → O, ∏ j : Fin q,
      ‖freeOp (kind j) (g j) ((Fin.snoc (α := fun _ => O) tl a0.1) j.castSucc)
        ((Fin.snoc (α := fun _ => O) tl a0.1) j.succ)‖) ≤
    (∏ j : Fin q, ∑' k : K, ‖hat (f j) k‖) * (1 + (p : ℝ) + (q : ℝ)) ^ (2 * q) := by
  have hb := free_col_prod_bound q kind g (fun j => summable_hat (hg j)) a0.1
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [a0.2.1]
  refine mul_le_mul_of_nonneg_right (prod_le_prod_nn Finset.univ _ _
    (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
    (fun j _ => (summable_hat (hg j)).tsum_le_tsum (hhat_le j) (summable_hat (hf j)))) (by positivity)

private lemma free_sector_tail_sum_le {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (sel : Bool)
    {q : ℕ} (kind : Fin q → Fin 3) (g : Fin q → Tor3 → ℂ) (s : Fin q → ℝ)
    (p : ℕ) (Aset : Finset {a : O // keepOcc sel p a})
    (wt : {a0 : O // keepOcc sel p a0} → ℝ)
    (hwt_nn : ∀ a0, 0 ≤ wt a0)
    (hwt_eq : ∀ a0, a0 ∉ Aset → wt a0 = w sel t b a0.1 / Zcont sel t b)
    (termG : (Fin (q + 1) → O) → ℂ)
    (htermG_def : ∀ a, termG a = if a (Fin.last q) = a 0 then
      ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) * ∏ j : Fin q,
        Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
          freeOp (kind j) (g j) (a j.castSucc) (a j.succ) else 0)
    (Gp : {a0 : O // keepOcc sel p a0} × (Fin q → O) → ℝ)
    (hGp_def : ∀ a0 tl, Gp (a0, tl) = wt a0 * ∏ j : Fin q,
      ‖freeOp (kind j) (g j) ((Fin.snoc (α := fun _ => O) tl a0.1) j.castSucc)
        ((Fin.snoc (α := fun _ => O) tl a0.1) j.succ)‖)
    (hGp_nn : ∀ x, 0 ≤ Gp x) (hGp_s : Summable Gp)
    (htermG_s : Summable (fun a => ‖termG a‖)) :
    (∑' a : {a : Fin (q + 1) → O // number (a 0) = p},
      if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) ≤
    ∑' x : {a0 : O // keepOcc sel p a0} × (Fin q → O), Gp x := by
  have ⟨_, hz_eq, _⟩ := summable_w_and_z_eq sel ht hb
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  have hs_tail : Summable (fun a : {a : Fin (q + 1) → O // number (a 0) = p} =>
      if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) := by
    refine (htermG_s.comp_injective (Subtype.val_injective (p := fun a : Fin (q + 1) → O => number (a 0) = p))).of_nonneg_of_le
      (fun a => ?_) (fun a => ?_)
    · by_cases h : ∃ hk : keepOcc sel p (a.1 0), ⟨a.1 0, hk⟩ ∈ Aset <;> simp [h]
    · by_cases h : ∃ hk : keepOcc sel p (a.1 0), ⟨a.1 0, hk⟩ ∈ Aset <;> simp [h]
  have hsnoc_eq : ∀ (a : Fin (q + 1) → O), a (Fin.last q) = a 0 →
      Fin.snoc (α := fun _ => O) (fun j : Fin q => a j.castSucc) (a 0) = a := fun a hlast => by
    funext i; refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last (α := fun _ => O), hlast]
    · intro j; exact Fin.snoc_castSucc (α := fun _ => O) _ _ j
  refine hs_tail.tsum_le_of_sum_le fun F => ?_
  let Sgood := F.filter fun a => ¬(∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset) ∧
    a.1 (Fin.last q) = a.1 0 ∧ keepOcc sel p (a.1 0)
  have hfilt : ∑ a ∈ F, (if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) =
      ∑ a ∈ Sgood, (if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a haF haS => ?_
    have hnotS : ¬(¬(∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset) ∧
        a.1 (Fin.last q) = a.1 0 ∧ keepOcc sel p (a.1 0)) := fun hc => haS (Finset.mem_filter.mpr ⟨haF, hc⟩)
    by_cases h1 : ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset
    · exact ite_eq_left h1
    · rw [ite_eq_right h1, htermG_def]
      by_cases h2 : a.1 (Fin.last q) = a.1 0
      · rw [ite_eq_left h2]
        have h3 : ¬ keepOcc sel p (a.1 0) := fun hk => hnotS ⟨h1, h2, hk⟩
        have hw0 : w sel t b (a.1 0) = 0 := by
          cases sel with
          | false => exact absurd ⟨a.2, Or.inl rfl⟩ h3
          | true =>
            have hne0 : a.1 0 0 ≠ 0 := fun h0 => h3 ⟨a.2, Or.inr h0⟩
            simp [w, hne0]
        simp [hw0]
      · rw [ite_eq_right h2, norm_zero]
  rw [hfilt]
  let φ : {a // a ∈ Sgood} → {a0 : O // keepOcc sel p a0} × (Fin q → O) :=
    fun a => (⟨a.1.1 0, (Finset.mem_filter.mp a.2).2.2.2⟩, fun j => a.1.1 j.castSucc)
  have hφ_inj : Set.InjOn φ ↑Sgood.attach := fun a1 _ a2 _ he => by
    have h1 : a1.1.1 0 = a2.1.1 0 := congrArg (fun x : {a0 : O // keepOcc sel p a0} × (Fin q → O) => x.1.1) he
    have h2 : ∀ j : Fin q, a1.1.1 j.castSucc = a2.1.1 j.castSucc :=
      fun j => congrFun (congrArg Prod.snd he) j
    have hfn : a1.1.1 = a2.1.1 := funext fun i => Fin.lastCases
      (by rw [(Finset.mem_filter.mp a1.2).2.2.1, (Finset.mem_filter.mp a2.2).2.2.1, h1]) h2 i
    exact Subtype.ext (Subtype.ext hfn)
  calc ∑ a ∈ Sgood, (if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖)
      = ∑ a ∈ Sgood.attach, (if ∃ h : keepOcc sel p (a.1.1 0), ⟨a.1.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1.1‖) :=
        (Finset.sum_attach Sgood _).symm
    _ ≤ ∑ a ∈ Sgood.attach, Gp (φ a) := Finset.sum_le_sum fun a _ => by
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp a.2).2
        rw [ite_eq_right h1, htermG_def, ite_eq_left h2, hGp_def,
          hwt_eq ⟨a.1.1 0, h3⟩ (fun hm => h1 ⟨h3, hm⟩), hsnoc_eq a.1.1 h2,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_eq,
          abs_of_nonneg (div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le), norm_prod]
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
          (div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le)
        rw [norm_mul, show ‖Complex.exp (Complex.I * ((s j * (energy (a.1.1 j.castSucc) - energy (a.1.1 j.succ)) : ℝ) : ℂ))‖ = 1 by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul]
    _ = ∑ x ∈ Sgood.attach.image φ, Gp x := (Finset.sum_image hφ_inj).symm
    _ ≤ ∑' x, Gp x := hGp_s.sum_le_tsum _ fun x _ => hGp_nn x

private lemma free_sector_prod_step {α β : Type*} {wt : α → ℝ} {F : α → β → ℝ} {Kg : ℝ}
    (hwt_nn : ∀ a, 0 ≤ wt a) (hwt_s : Summable wt)
    (hF_nn : ∀ a b, 0 ≤ F a b) (hF_s : ∀ a, Summable (F a))
    (hF_le : ∀ a, (∑' b, F a b) ≤ Kg) :
    Summable (fun x : α × β => wt x.1 * F x.1 x.2) ∧
    (∑' x : α × β, wt x.1 * F x.1 x.2) ≤ Kg * ∑' a, wt a := by
  have hnn : ∀ x : α × β, 0 ≤ wt x.1 * F x.1 x.2 := fun x => mul_nonneg (hwt_nn x.1) (hF_nn x.1 x.2)
  have hs : Summable (fun x : α × β => wt x.1 * F x.1 x.2) :=
    (summable_prod_of_nonneg hnn).mpr
      ⟨fun a => (hF_s a).mul_left (wt a),
       (hwt_s.mul_right Kg).of_nonneg_of_le (fun a => tsum_nonneg fun b => hnn (a, b))
         fun a => by dsimp only; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hF_le a) (hwt_nn a)⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  calc ∑' a : α, ∑' b : β, wt a * F a b
      ≤ ∑' a : α, wt a * Kg :=
        (summable_prod_fst_b5m hnn hs).tsum_le_tsum
          (fun a => by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hF_le a) (hwt_nn a))
          (hwt_s.mul_right Kg)
    _ = Kg * ∑' a : α, wt a := by rw [tsum_mul_right, mul_comm]

private lemma norm_add5_le (e1 e2 e3 e4 e5 : ℂ) :
    ‖e1 + e2 + e3 + e4 + e5‖ ≤ ‖e1‖ + ‖e2‖ + ‖e3‖ + ‖e4‖ + ‖e5‖ := by
  have h1 := norm_add_le (e1 + e2 + e3 + e4) e5
  have h2 := norm_add_le (e1 + e2 + e3) e4
  have h3 := norm_add_le (e1 + e2) e3
  have h4 := norm_add_le e1 e2
  linarith

private lemma free_sector_tail_le {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (sel : Bool)
    {q : ℕ} (kind : Fin q → Fin 3) (g : Fin q → Tor3 → ℂ) (s : Fin q → ℝ)
    (p : ℕ) (Aset : Finset {a : O // keepOcc sel p a}) (Kg : ℝ)
    (F : {a0 : O // keepOcc sel p a0} → (Fin q → O) → ℝ)
    (hF_nn : ∀ a0 tl, 0 ≤ F a0 tl)
    (hF_def : ∀ a0 tl, F a0 tl = ∏ j : Fin q,
      ‖freeOp (kind j) (g j) ((Fin.snoc (α := fun _ => O) tl a0.1) j.castSucc)
        ((Fin.snoc (α := fun _ => O) tl a0.1) j.succ)‖)
    (hcol_s : ∀ a0, Summable (F a0))
    (hcol_le : ∀ a0, (∑' tl : Fin q → O, F a0 tl) ≤ Kg)
    (hws_p : Summable (fun a0 : {a : O // keepOcc sel p a} => w sel t b a0.1 / Zcont sel t b))
    (termG : (Fin (q + 1) → O) → ℂ)
    (htermG_def : ∀ a, termG a = if a (Fin.last q) = a 0 then
      ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) * ∏ j : Fin q,
        Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
          freeOp (kind j) (g j) (a j.castSucc) (a j.succ) else 0)
    (htermG_s : Summable (fun a => ‖termG a‖)) :
    (∑' a : {a : Fin (q + 1) → O // number (a 0) = p},
      if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) ≤
    Kg * ∑' a0 : {a : O // keepOcc sel p a}, if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b := by
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  let wt : {a0 : O // keepOcc sel p a0} → ℝ := fun a0 => if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b
  have hwt_nn : ∀ a0, 0 ≤ wt a0 := fun a0 => by
    dsimp [wt]; split_ifs
    · exact le_rfl
    · exact div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le
  have hwt_s : Summable wt := hws_p.of_nonneg_of_le hwt_nn fun a0 => by
    dsimp [wt]; split_ifs
    · exact div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le
    · exact le_rfl
  obtain ⟨hGp_s, hGp_le⟩ := free_sector_prod_step hwt_nn hwt_s hF_nn hcol_s hcol_le
  exact (free_sector_tail_sum_le ht hb sel kind g s p Aset wt hwt_nn
    (fun _ hm => ite_eq_right hm) termG htermG_def (fun x => wt x.1 * F x.1 x.2)
    (fun a0 tl => by dsimp only; rw [hF_def]) (fun x => mul_nonneg (hwt_nn x.1) (hF_nn x.1 x.2))
    hGp_s htermG_s).trans hGp_le

private lemma spec_proj_diff_le {t b : ℝ} (ht : 0 < t) (sel : Bool) (l p : ℕ)
    (W : M l) (Cg η_p δ : ℝ) (hCg_nn : 0 ≤ Cg) (hδ : 0 < δ) (hηp_pos : 0 < η_p)
    (hηp1 : η_p ≤ 1) (hηp2 : η_p ≤ (δ / (30 * (1 + Cg))) ^ 2)
    (hW_bd : ∀ v : FerroSpinGap.HSec l p → ℂ,
      secNorm (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p v) A.1) ≤ Cg * secNorm v)
    (Aset : Finset {a : O // keepOcc sel p a})
    (hres_le : (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) -
      2 * (∑ a ∈ Aset, (secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1)).re) +
      (∑ a ∈ Aset, ∑ b' ∈ Aset, (secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
        secInner (vVec sel l p a.1 a.2.1) (vVec sel l p b'.1 b'.2.1)).re) ≤ 2 * η_p) :
    ‖(∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A) -
      (∑ a ∈ Aset, ∑ b' ∈ Aset,
        secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
          secInner (vVec sel l p a.1 a.2.1) (fun A => (W *ᵥ embedSec l p (vVec sel l p b'.1 b'.2.1)) A.1))‖ ≤
    δ / 5 := by
  obtain ⟨n, μ, u, hμ, horth, hmat, htr⟩ := rhoSec_spectral sel ht l p
  let vA : {a : O // keepOcc sel p a} → FerroSpinGap.HSec l p → ℂ := fun a => vVec sel l p a.1 a.2.1
  let Pu : Fin n → FerroSpinGap.HSec l p → ℂ := fun i A => ∑ a ∈ Aset, secInner (vA a) (u i) * vA a A
  let wR : Fin n → FerroSpinGap.HSec l p → ℂ := fun i A => u i A - Pu i A
  have hu_normSq : ∀ i, secNormSq (u i) = 1 := fun i => by
    unfold secNormSq
    have h1 : (secInner (u i) (u i)).re = 1 := by simpa using congrArg Complex.re (horth i i)
    rw [← h1]; unfold secInner; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hu_norm : ∀ i, secNorm (u i) = 1 := fun i => by unfold secNorm; rw [hu_normSq i, Real.sqrt_one]
  have hsum_mu_le : ∑ i : Fin n, μ i ≤ 1 := by
    rw [htr]
    have h1 := congrArg Complex.re (trace_rho_eq_one (b := b) sel ht l)
    simp only [Matrix.trace, Matrix.diag_apply, Complex.one_re, Complex.re_sum] at h1
    have hnn : ∀ A : Q l, 0 ≤ (rho sel t b l A A).re := fun A => by
      obtain ⟨m, ν, e, hν, _, hm, _⟩ := rhoSec_spectral sel ht l A.card
      have heq := congrArg Complex.re (hm ⟨A, rfl⟩ ⟨A, rfl⟩)
      dsimp [rhoSec] at heq; rw [heq, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have hterm : (ν j : ℂ) * e j ⟨A, rfl⟩ * (starRingEnd ℂ) (e j ⟨A, rfl⟩) =
          ((ν j * ‖e j ⟨A, rfl⟩‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hterm, Complex.ofReal_re]; exact mul_nonneg (hν j) (sq_nonneg _)
    calc ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re
        = ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re :=
          Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
      _ ≤ ∑ A : Q l, (rho sel t b l A A).re := Finset.sum_le_univ_sum_of_nonneg hnn
      _ = 1 := h1
  have hwR_sq : ∑ i : Fin n, μ i * secNormSq (wR i) ≤ 2 * η_p := by
    rw [sum_mu_res_normSq_eq μ u (rhoSec sel t b l p) hmat htr hu_normSq Aset vA]
    exact hres_le
  have htr_rew : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A =
      ∑ i : Fin n, (μ i : ℂ) * secInner (u i) (fun A => (W *ᵥ embedSec l p (u i)) A.1) := by
    have hstep1 : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A =
        ∑ A : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
          (∑ i : Fin n, (μ i : ℂ) * u i A * star (u i C)) * W C.1 A.1 :=
      Finset.sum_congr rfl fun A _ => by
        simp only [Matrix.mul_apply, secBlock]
        exact Finset.sum_congr rfl fun C _ => congrArg (· * W C.1 A.1) (hmat A C)
    have hstep2 : ∀ (i : Fin n) (C : FerroSpinGap.HSec l p),
        ∑ A : FerroSpinGap.HSec l p, W C.1 A.1 * u i A = (W *ᵥ embedSec l p (u i)) C.1 := fun i C => by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Q l => A.card = p)]
      have hz_not : ∑ A ∈ Finset.univ.filter (fun A : Q l => ¬ A.card = p), W C.1 A * embedSec l p (u i) A = 0 :=
        Finset.sum_eq_zero fun A hA => by
          dsimp only [embedSec]; rw [dite_eq_right (Finset.mem_filter.mp hA).2, mul_zero]
      rw [hz_not, add_zero]
      exact (Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
        (fun A hA => by dsimp only [embedSec]; rw [dite_eq_left (Finset.mem_filter.mp hA).2])).symm
    rw [hstep1]
    calc ∑ A, ∑ C, (∑ i, (μ i : ℂ) * u i A * star (u i C)) * W C.1 A.1
        = ∑ A, ∑ C, ∑ i, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) :=
          Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ C, ∑ A, ∑ i, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) := Finset.sum_comm
      _ = ∑ C, ∑ i, ∑ A, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ C, ∑ A, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) := Finset.sum_comm
      _ = ∑ i, (μ i : ℂ) * secInner (u i) (fun C => (W *ᵥ embedSec l p (u i)) C.1) :=
          Finset.sum_congr rfl fun i _ => by
            unfold secInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
            dsimp only; rw [← hstep2 i C, Finset.mul_sum, Finset.mul_sum]
  have hmain_rew : (∑ a ∈ Aset, ∑ b' ∈ Aset,
        secInner (vA b') (rhoSec sel t b l p *ᵥ vA a) *
          secInner (vA a) (fun A => (W *ᵥ embedSec l p (vA b')) A.1)) =
      ∑ i : Fin n, (μ i : ℂ) * secInner (Pu i) (fun A => (W *ᵥ embedSec l p (Pu i)) A.1) := by
    have hq : ∀ a b' : {a : O // keepOcc sel p a},
        secInner (vA b') (rhoSec sel t b l p *ᵥ vA a) =
        ∑ i : Fin n, (μ i : ℂ) * secInner (vA b') (u i) * secInner (u i) (vA a) := fun a b' => by
      symm; unfold secInner
      have hrhs : ∑ A, star (vA b' A) * (rhoSec sel t b l p *ᵥ vA a) A =
          ∑ A, ∑ B, ∑ i, star (vA b' A) * (((μ i : ℂ) * u i A * star (u i B)) * vA a B) :=
        Finset.sum_congr rfl fun A _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [hmat A B, Finset.sum_mul, Finset.mul_sum]
      rw [hrhs]
      calc ∑ i, (μ i : ℂ) * (∑ A, star (vA b' A) * u i A) * (∑ B, star (u i B) * vA a B)
          = ∑ i, ∑ A, ∑ B, star (vA b' A) * (((μ i : ℂ) * u i A * star (u i B)) * vA a B) :=
            Finset.sum_congr rfl fun i _ => by
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring
        _ = ∑ A, ∑ i, ∑ B, star (vA b' A) * (((μ i : ℂ) * u i A * star (u i B)) * vA a B) := Finset.sum_comm
        _ = ∑ A, ∑ B, ∑ i, star (vA b' A) * (((μ i : ℂ) * u i A * star (u i B)) * vA a B) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hW_Pu : ∀ (i : Fin n) (A : FerroSpinGap.HSec l p),
        (W *ᵥ embedSec l p (Pu i)) A.1 = ∑ b' ∈ Aset, secInner (vA b') (u i) * (W *ᵥ embedSec l p (vA b')) A.1 :=
      fun i A => by
        have hif : ∀ b' : Q l, W A.1 b' * embedSec l p (Pu i) b' =
            ∑ x ∈ Aset, secInner (vA x) (u i) * (W A.1 b' * embedSec l p (vA x) b') := fun b' => by
          dsimp only [embedSec]
          by_cases h : b'.card = p
          · rw [dite_eq_left h]; dsimp only [Pu]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [dite_eq_left h]; ring
          · rw [dite_eq_right h, mul_zero]; symm
            exact Finset.sum_eq_zero fun x _ => by rw [dite_eq_right h, mul_zero, mul_zero]
        simp only [Matrix.mulVec, dotProduct, hif]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hconj : ∀ (i : Fin n) (a : {a : O // keepOcc sel p a}),
        star (secInner (vA a) (u i)) = secInner (u i) (vA a) := fun i a => by
      unfold secInner; simp only [Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hlhs : ∑ a ∈ Aset, ∑ b' ∈ Aset,
          secInner (vA b') (rhoSec sel t b l p *ᵥ vA a) *
            secInner (vA a) (fun A => (W *ᵥ embedSec l p (vA b')) A.1) =
        ∑ i : Fin n, ∑ a ∈ Aset, ∑ b' ∈ Aset,
          (μ i : ℂ) * (secInner (vA b') (u i) * secInner (u i) (vA a) *
            secInner (vA a) (fun A => (W *ᵥ embedSec l p (vA b')) A.1)) := by
      calc _ = ∑ a ∈ Aset, ∑ b' ∈ Aset, ∑ i : Fin n,
              (μ i : ℂ) * (secInner (vA b') (u i) * secInner (u i) (vA a) *
                secInner (vA a) (fun A => (W *ᵥ embedSec l p (vA b')) A.1)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by
              rw [hq a b', Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ a ∈ Aset, ∑ i : Fin n, ∑ b' ∈ Aset, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a ∈ Aset, ∑ b' ∈ Aset, _ := Finset.sum_comm
    rw [hlhs]; refine Finset.sum_congr rfl fun i _ => ?_
    unfold secInner; rw [Finset.mul_sum]
    calc ∑ a ∈ Aset, ∑ b' ∈ Aset,
            (μ i : ℂ) * (secInner (vA b') (u i) * secInner (u i) (vA a) *
              ∑ A : FerroSpinGap.HSec l p, star (vA a A) * (W *ᵥ embedSec l p (vA b')) A.1)
        = ∑ a ∈ Aset, ∑ A : FerroSpinGap.HSec l p, ∑ b' ∈ Aset,
            (μ i : ℂ) * (star (secInner (vA a) (u i)) * star (vA a A) *
              (secInner (vA b') (u i) * (W *ᵥ embedSec l p (vA b')) A.1)) :=
          Finset.sum_congr rfl fun a _ => by
            calc _ = ∑ b' ∈ Aset, ∑ A : FerroSpinGap.HSec l p,
                    (μ i : ℂ) * (star (secInner (vA a) (u i)) * star (vA a A) *
                      (secInner (vA b') (u i) * (W *ᵥ embedSec l p (vA b')) A.1)) :=
                  Finset.sum_congr rfl fun b' _ => by
                    rw [hconj i a, Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun A _ => by ring
              _ = _ := Finset.sum_comm
      _ = ∑ A : FerroSpinGap.HSec l p, ∑ a ∈ Aset, ∑ b' ∈ Aset, _ := Finset.sum_comm
      _ = ∑ A : FerroSpinGap.HSec l p, (μ i : ℂ) * (star (Pu i A) * (W *ᵥ embedSec l p (Pu i)) A.1) :=
          Finset.sum_congr rfl fun A _ => by
            rw [hW_Pu i A]; dsimp only [Pu]
            rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_mul, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b' _ => by ring
  rw [htr_rew, hmain_rew, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ i : Fin n,
      ‖(μ i : ℂ) * secInner (u i) (fun A => (W *ᵥ embedSec l p (u i)) A.1) -
        (μ i : ℂ) * secInner (Pu i) (fun A => (W *ᵥ embedSec l p (Pu i)) A.1)‖ ≤
      Cg * (2 * (μ i * secNorm (wR i)) + μ i * secNormSq (wR i)) := fun i => by
    have hsp : secInner (u i) (fun A => (W *ᵥ embedSec l p (u i)) A.1) -
        secInner (Pu i) (fun A => (W *ᵥ embedSec l p (Pu i)) A.1) =
        secInner (wR i) (fun A => (W *ᵥ embedSec l p (u i)) A.1) +
        secInner (Pu i) (fun A => (W *ᵥ embedSec l p (wR i)) A.1) := by
      have heq : embedSec l p (wR i) = embedSec l p (u i) - embedSec l p (Pu i) := by
        funext A; simp only [wR, embedSec, Pi.sub_apply]; split_ifs <;> ring
      rw [heq]; unfold secInner; simp_rw [wR, Matrix.mulVec_sub, Pi.sub_apply, star_sub, sub_mul, mul_sub,
        Finset.sum_sub_distrib]; ring
    have hPu_n : secNorm (Pu i) ≤ 1 + secNorm (wR i) := by
      have he : Pu i = u i + (-wR i) := by funext A; dsimp [wR]; ring
      rw [he]
      have hneg : secNorm (-wR i) = secNorm (wR i) := by unfold secNorm secNormSq; simp [Pi.neg_apply]
      exact (secNorm_add_le _ _).trans (by rw [hu_norm i, hneg])
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), hsp]
    have h1 : ‖secInner (wR i) (fun A => (W *ᵥ embedSec l p (u i)) A.1)‖ ≤ Cg * secNorm (wR i) :=
      (secInner_norm_le _ _).trans (by
        have := hW_bd (u i); rw [hu_norm i, mul_one] at this
        nlinarith [secNorm_nonneg (wR i)])
    have h2 : ‖secInner (Pu i) (fun A => (W *ᵥ embedSec l p (wR i)) A.1)‖ ≤
        Cg * (secNorm (wR i) + secNormSq (wR i)) :=
      (secInner_norm_le _ _).trans (by
        calc secNorm (Pu i) * secNorm (fun A => (W *ᵥ embedSec l p (wR i)) A.1)
            ≤ (1 + secNorm (wR i)) * (Cg * secNorm (wR i)) :=
              mul_le_mul hPu_n (hW_bd (wR i)) (secNorm_nonneg _) (by linarith [secNorm_nonneg (wR i)])
          _ = Cg * (secNorm (wR i) + secNormSq (wR i)) := by rw [← secNorm_sq]; ring)
    have := (norm_add_le _ _).trans (add_le_add h1 h2)
    nlinarith [hμ i]
  have hcs : ∑ i : Fin n, μ i * secNorm (wR i) ≤ Real.sqrt (2 * η_p) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => Real.sqrt (μ i))
      (fun i : Fin n => Real.sqrt (μ i) * secNorm (wR i))
    have hl : ∑ i : Fin n, Real.sqrt (μ i) * (Real.sqrt (μ i) * secNorm (wR i)) =
        ∑ i : Fin n, μ i * secNorm (wR i) := Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hμ i)]
    have hr1 : ∑ i : Fin n, Real.sqrt (μ i) ^ 2 = ∑ i : Fin n, μ i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hμ i)
    have hr2 : ∑ i : Fin n, (Real.sqrt (μ i) * secNorm (wR i)) ^ 2 = ∑ i : Fin n, μ i * secNormSq (wR i) :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hμ i), secNorm_sq]
    rw [hl, hr1, hr2] at h
    exact Real.le_sqrt_of_sq_le (h.trans (by
      calc (∑ i : Fin n, μ i) * ∑ i : Fin n, μ i * secNormSq (wR i)
          ≤ 1 * (2 * η_p) := mul_le_mul hsum_mu_le hwR_sq
            (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (secNormSq_nonneg (wR i))) zero_le_one
        _ = 2 * η_p := one_mul _))
  have hsqrt_le : Real.sqrt (2 * η_p) ≤ 2 * (δ / (30 * (1 + Cg))) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]; linarith
  have h2η_le : 2 * η_p ≤ 2 * (δ / (30 * (1 + Cg))) := by
    have hs : Real.sqrt η_p ≤ δ / (30 * (1 + Cg)) := Real.sqrt_le_iff.mpr ⟨by positivity, hηp2⟩
    have : η_p ≤ Real.sqrt η_p := by
      have := Real.sqrt_le_sqrt hηp1; rw [Real.sqrt_one] at this
      nlinarith [Real.sq_sqrt hηp_pos.le, Real.sqrt_nonneg η_p]
    linarith
  calc ‖∑ i : Fin n, _‖
      ≤ ∑ i : Fin n, Cg * (2 * (μ i * secNorm (wR i)) + μ i * secNormSq (wR i)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm_bd i)
    _ = Cg * (2 * (∑ i : Fin n, μ i * secNorm (wR i)) + ∑ i : Fin n, μ i * secNormSq (wR i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ Cg * (2 * Real.sqrt (2 * η_p) + 2 * η_p) :=
        mul_le_mul_of_nonneg_left (by linarith) hCg_nn
    _ ≤ Cg * (6 * (δ / (30 * (1 + Cg)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hCg_nn
    _ ≤ δ / 5 := by
        have : Cg * (6 * (δ / (30 * (1 + Cg)))) = 6 * Cg * δ / (30 * (1 + Cg)) := by ring
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hCg_nn, hδ]

lemma conjunct2_bo5 {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (sel : Bool) :
    Summable (w sel t b) ∧ 0 < z sel t b ∧
    ∀ (q : ℕ) (kind : Fin q → Fin 3) (f : Fin q → Tor3 → ℂ),
      (∀ j, smoothPer (f j)) → ∀ (time : ℕ → Fin q → ℝ) (s : Fin q → ℝ),
      (∀ j, Filter.Tendsto (fun l => time l j) Filter.atTop (nhds (s j))) →
      let term := fun a : Fin (q + 1) → O => if a (Fin.last q) = a 0 then
        ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) * ∏ j : Fin q,
          Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
            freeOp (kind j) (f j) (a j.castSucc) (a j.succ) else 0
      Summable (fun a => ‖term a‖) ∧
      Filter.Tendsto (fun l : ℕ => Matrix.trace (rho sel t b l * wordMat l kind f (time l)))
        Filter.atTop (nhds (∑' a : Fin (q + 1) → O, term a)) := by
  have ⟨hw_sum, hz_eq, hz_pos⟩ := summable_w_and_z_eq sel ht hb
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  refine ⟨hw_sum, hz_pos, fun q kind f hf time s htime => ?_⟩
  intro term
  have hterm_s : Summable (fun a => ‖term a‖) := summable_norm_free_term sel ht hb kind f hf s
  refine ⟨hterm_s, ?_⟩
  cases q with
  | zero =>
    have htr_lhs : ∀ l, Matrix.trace (rho sel t b l * wordMat l kind f (time l)) = 1 := fun l => by
      simp [wordMat, trace_rho_eq_one sel ht l]
    have htr_rhs : ∑' a : Fin 1 → O, term a = 1 := by
      have heq : ∀ a : Fin 1 → O, term a = ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) := fun a => by
        dsimp [term]; simp
      rw [tsum_congr heq]
      let e1 : (Fin 1 → O) ≃ O := Equiv.funUnique (Fin 1) O
      have h1 : (∑' a : Fin 1 → O, ((w sel t b (a 0) / z sel t b : ℝ) : ℂ)) =
          ∑' a : Fin 1 → O, ((w sel t b (e1 a) / z sel t b : ℝ) : ℂ) := rfl
      rw [h1, e1.tsum_eq fun a => ((w sel t b a / z sel t b : ℝ) : ℂ), ← Complex.ofReal_tsum, tsum_div_const]
      change ((z sel t b / z sel t b : ℝ) : ℂ) = 1
      rw [div_self hz_pos.ne']; simp
    simp_rw [htr_lhs, htr_rhs]; exact tendsto_const_nhds
  | succ q' =>
    let q := q' + 1
    have htr_split : ∀ (l : ℕ) (W : M l),
        Matrix.trace (rho sel t b l * W) =
        ∑ p ∈ Finset.range (V l + 1),
          ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A := fun l W => by
      have hrho_zero : ∀ A B : Q l, A.card ≠ B.card → rho sel t b l A B = 0 := fun A B hne => by
        unfold rho; simp only [Matrix.of_apply]
        cases sel with
        | true => simp [hne]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, div_eq_zero_iff]; left
          have hz : heat l t A B = 0 := by
            unfold heat; rw [ex_apply]
            have h0 : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) *
                ((((-t * R l ^ 2 : ℝ) : ℂ) • H l) ^ n) A B = 0 := fun n => by
              rw [smul_pow, Matrix.smul_apply, smul_eq_mul, H_pow_card_eq_zero hne, mul_zero, mul_zero]
            simp_rw [h0]; exact tsum_zero
          rw [hz, mul_zero]
      rw [Matrix.trace]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1)) (g := Finset.card)
        (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by have := Finset.card_le_univ A; rwa [card_X] at this)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
        fun A hA => ?_
      have hAp : A.card = p := (Finset.mem_filter.mp hA).2
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Q l => B.card = p)]
      have hz_not : ∑ B ∈ Finset.univ.filter (fun B : Q l => ¬ B.card = p), rho sel t b l A B * W B A = 0 :=
        Finset.sum_eq_zero fun B hB => by
          have hne : A.card ≠ B.card := by rw [hAp]; exact Ne.symm (Finset.mem_filter.mp hB).2
          rw [hrho_zero A B hne, zero_mul]
      rw [hz_not, add_zero]
      exact Finset.sum_bij (fun B hB => ⟨B, (Finset.mem_filter.mp hB).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun B _ => ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
        (fun _ _ => rfl)
    have htr_sec_bd : ∀ (l p : ℕ) (W : M l) (B : ℝ), 0 ≤ B →
        (∀ v : FerroSpinGap.HSec l p → ℂ, fullNorm (W *ᵥ embedSec l p v) ≤ B * secNorm v) →
        ‖∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A‖ ≤
          B * ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := fun l p W B _ hW => by
      obtain ⟨n, μ, u, hμ, horth, hmat, htr⟩ := rhoSec_spectral sel ht l p
      have hrew : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A =
          ∑ i : Fin n, (μ i : ℂ) * secInner (u i) (fun A => (W *ᵥ embedSec l p (u i)) A.1) := by
        have hstep1 : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p W) A A =
            ∑ A : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
              (∑ i : Fin n, (μ i : ℂ) * u i A * star (u i C)) * W C.1 A.1 :=
          Finset.sum_congr rfl fun A _ => by
            simp only [Matrix.mul_apply, secBlock]
            exact Finset.sum_congr rfl fun C _ => congrArg (· * W C.1 A.1) (hmat A C)
        have hstep2 : ∀ (i : Fin n) (C : FerroSpinGap.HSec l p),
            ∑ A : FerroSpinGap.HSec l p, W C.1 A.1 * u i A = (W *ᵥ embedSec l p (u i)) C.1 := fun i C => by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Q l => A.card = p)]
          have hz_not : ∑ A ∈ Finset.univ.filter (fun A : Q l => ¬ A.card = p), W C.1 A * embedSec l p (u i) A = 0 :=
            Finset.sum_eq_zero fun A hA => by
              dsimp only [embedSec]; rw [dite_eq_right (Finset.mem_filter.mp hA).2, mul_zero]
          rw [hz_not, add_zero]
          exact (Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
            (fun A hA => by dsimp only [embedSec]; rw [dite_eq_left (Finset.mem_filter.mp hA).2])).symm
        rw [hstep1]
        calc ∑ A, ∑ C, (∑ i, (μ i : ℂ) * u i A * star (u i C)) * W C.1 A.1
            = ∑ A, ∑ C, ∑ i, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) :=
              Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ C, ∑ A, ∑ i, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) := Finset.sum_comm
          _ = ∑ C, ∑ i, ∑ A, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i, ∑ C, ∑ A, (μ i : ℂ) * (star (u i C) * (W C.1 A.1 * u i A)) := Finset.sum_comm
          _ = ∑ i, (μ i : ℂ) * ∑ C, star (u i C) * (W *ᵥ embedSec l p (u i)) C.1 :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
                rw [← hstep2 i C, Finset.mul_sum, Finset.mul_sum]
      rw [hrew, ← htr, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), mul_comm B (μ i)]
      refine mul_le_mul_of_nonneg_left ?_ (hμ i)
      have hn1 : secNorm (u i) = 1 := by
        unfold secNorm secNormSq
        have hre1 : (secInner (u i) (u i)).re = 1 := by
          have := congrArg Complex.re (horth i i)
          simpa using this
        have hsq1 : ∑ A : FerroSpinGap.HSec l p, ‖u i A‖ ^ 2 = (secInner (u i) (u i)).re := by
          unfold secInner; rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hsq1, hre1, Real.sqrt_one]
      have hsec_le : secNorm (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p (u i)) A.1) ≤ B := by
        have hle : secNormSq (fun A : FerroSpinGap.HSec l p => (W *ᵥ embedSec l p (u i)) A.1) ≤
            fullNormSq (W *ᵥ embedSec l p (u i)) := by
          unfold secNormSq fullNormSq
          calc ∑ A : FerroSpinGap.HSec l p, ‖(W *ᵥ embedSec l p (u i)) A.1‖ ^ 2
              = ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), ‖(W *ᵥ embedSec l p (u i)) A‖ ^ 2 :=
                Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        exact (Real.sqrt_le_sqrt hle).trans (by simpa [fullNorm, hn1] using hW (u i))
      exact (secInner_norm_le _ _).trans (by rw [hn1, one_mul]; exact hsec_le)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Mf : Fin q → ℝ := fun j => ∑' k : K, ‖hat (f j) k‖
    have hMf_nn : ∀ j, 0 ≤ Mf j := fun j => tsum_nonneg fun _ => norm_nonneg _
    have hMf_bd : ∀ j x, ‖f j x‖ ≤ Mf j := fun j x => norm_smoothPer_le (hf j) x
    let Cw0 : ℝ := ∑' a0 : O, (w sel t b a0 / z sel t b) * (1 + (number a0 : ℝ) + (q : ℝ)) ^ (2 * q)
    have hCw0_nn : 0 ≤ Cw0 := tsum_nonneg fun a0 => mul_nonneg (div_nonneg (w_nonneg_b5m _ _ _ _) hz_pos.le) (by positivity)
    obtain ⟨cT, CT, hcT, hCT, Ltail, hLtail⟩ := trace_rho_sector_tail sel ht hb q
    let Sprod : ℝ := ∑ j : Fin q, ∏ k ∈ Finset.univ.erase j, Mf k
    have hSprod_nn : 0 ≤ Sprod := Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun k _ => hMf_nn k
    let Ktr : ℝ := (1 + (q : ℝ)) ^ q * ∏ j : Fin q, Mf j
    have hKtr_nn : 0 ≤ Ktr := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hMf_nn _)
    let η_f : ℝ := ε / (6 * (1 + Sprod) * (1 + Cw0 + (1 + (q : ℝ)) ^ q * CT))
    have hη_pos : 0 < η_f := by positivity
    have hchoose_S : ∀ j : Fin q, ∃ S : Finset K, (∑' k : K, if k ∈ S then 0 else ‖hat (f j) k‖) ≤ η_f := fun j => by
      have hs := summable_hat (hf j)
      obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hs.hasSum.eventually (Ioo_mem_nhds
        (show (∑' k, ‖hat (f j) k‖) - η_f < ∑' k, ‖hat (f j) k‖ by linarith)
        (show ∑' k, ‖hat (f j) k‖ < (∑' k, ‖hat (f j) k‖) + η_f by linarith)))
      refine ⟨S, ?_⟩
      have hsplit : ∑' k : K, ‖hat (f j) k‖ = (∑ k ∈ S, ‖hat (f j) k‖) + ∑' k : K, if k ∈ S then 0 else ‖hat (f j) k‖ := by
        have h1 : ∀ k : K, ‖hat (f j) k‖ = (if k ∈ S then ‖hat (f j) k‖ else 0) + (if k ∈ S then 0 else ‖hat (f j) k‖) :=
          fun k => by split_ifs <;> simp
        have ha : Summable (fun k : K => if k ∈ S then ‖hat (f j) k‖ else 0) :=
          summable_of_ne_finset_zero fun k hk => ite_eq_right hk
        have hb' : Summable (fun k : K => if k ∈ S then 0 else ‖hat (f j) k‖) :=
          hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        conv_lhs => rw [show (fun k : K => ‖hat (f j) k‖) = fun k =>
            (if k ∈ S then ‖hat (f j) k‖ else 0) + (if k ∈ S then 0 else ‖hat (f j) k‖) from funext h1]
        rw [ha.tsum_add hb']
        have hts : (∑' k : K, if k ∈ S then ‖hat (f j) k‖ else 0) = ∑ k ∈ S, ‖hat (f j) k‖ := by
          rw [tsum_eq_sum (s := S) fun k hk => ite_eq_right hk]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
        rw [hts]
      linarith [(hS S le_rfl).1]
    choose S hS_tail using hchoose_S
    let g : Fin q → Tor3 → ℂ := fun j => truncFun (S j) (f j)
    let termG : (Fin (q + 1) → O) → ℂ := fun a => if a (Fin.last q) = a 0 then
      ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) * ∏ j : Fin q,
        Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
          freeOp (kind j) (g j) (a j.castSucc) (a j.succ) else 0
    have hg_sm : ∀ j, smoothPer (g j) := fun j => smoothPer_truncFun (S j) (f j)
    have hMg_bd : ∀ j x, ‖g j x‖ ≤ Mf j := fun j x => norm_truncFun_le (hf j) (S j) x
    have htermG_s : Summable (fun a => ‖termG a‖) := summable_norm_free_term sel ht hb kind g hg_sm s
    -- (1) Free truncation error `≤ ε / 6`
    have hfree_diff : ‖(∑' a, term a) - (∑' a, termG a)‖ ≤ ε / 6 := by
      let hj_s : Fin q → Fin q → Tor3 → ℂ := fun j k => if k = j then f k - g k else if k.val < j.val then g k else f k
      have htel_f : ∀ a : Fin (q + 1) → O, ‖term a - termG a‖ ≤
          ∑ j : Fin q, if a (Fin.last q) = a 0 then
            (w sel t b (a 0) / z sel t b) * ∏ k : Fin q, ‖freeOp (kind k) (hj_s j k) (a k.castSucc) (a k.succ)‖
          else 0 := fun a => by
        dsimp [term, termG]; split_ifs with he
        · have hw0 : 0 ≤ w sel t b (a 0) / z sel t b :=
            div_nonneg (w_nonneg_b5m sel t b (a 0)) hz_pos.le
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hw0
          have hprod_tel : ∀ (r : ℕ) (x y : Fin r → ℂ),
              ‖(∏ k : Fin r, x k) - (∏ k : Fin r, y k)‖ ≤
              ∑ j : Fin r, ∏ k : Fin r, ‖if k = j then x k - y k else if k.val < j.val then y k else x k‖ := by
            intro r; induction r with
            | zero => intro _ _; simp
            | succ r ihr =>
              intro x y
              rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
              rw [show x 0 * ∏ k : Fin r, x k.succ - y 0 * ∏ k : Fin r, y k.succ =
                (x 0 - y 0) * ∏ k : Fin r, x k.succ + y 0 * ((∏ k : Fin r, x k.succ) - ∏ k : Fin r, y k.succ) by ring]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, norm_prod, Fin.prod_univ_succ]; simp
              · rw [norm_mul]
                refine (mul_le_mul_of_nonneg_left (ihr (x ∘ Fin.succ) (y ∘ Fin.succ)) (norm_nonneg _)).trans_eq ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Fin.prod_univ_succ, ite_eq_right (Fin.succ_ne_zero j).symm,
                  ite_eq_left (show (0 : Fin (r + 1)).val < j.succ.val by simp)]
                congr 1; refine Finset.prod_congr rfl fun k _ => ?_
                simp only [Fin.succ_inj, Fin.val_succ, Nat.add_lt_add_iff_right, Function.comp_apply]
          have h1 := hprod_tel q
            (fun k => Complex.exp (Complex.I * ((s k * (energy (a k.castSucc) - energy (a k.succ)) : ℝ) : ℂ)) * freeOp (kind k) (f k) (a k.castSucc) (a k.succ))
            (fun k => Complex.exp (Complex.I * ((s k * (energy (a k.castSucc) - energy (a k.succ)) : ℝ) : ℂ)) * freeOp (kind k) (g k) (a k.castSucc) (a k.succ))
          have hexp : ∀ k : Fin q,
              ‖Complex.exp (Complex.I * ((s k * (energy (a k.castSucc) - energy (a k.succ)) : ℝ) : ℂ))‖ = 1 :=
            fun k => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          refine h1.trans (Finset.sum_le_sum fun j _ => le_of_eq (Finset.prod_congr rfl fun k _ => ?_))
          dsimp [hj_s]
          by_cases hkj : k = j
          · subst hkj; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_sub, norm_mul, hexp k, one_mul,
              freeOp_sub_eq _ (hf k) (hg_sm k)]
          · rw [ite_eq_right hkj, ite_eq_right hkj]
            by_cases hlt : k.val < j.val
            · rw [ite_eq_left hlt, ite_eq_left hlt, norm_mul, hexp k, one_mul]
            · rw [ite_eq_right hlt, ite_eq_right hlt, norm_mul, hexp k, one_mul]
        · simp
      have hhat_g_le : ∀ (k : Fin q) (m : K), ‖hat (g k) m‖ ≤ ‖hat (f k) m‖ := fun k m => by
        have h1 := hat_sub_truncFun (hf k) (S k) m
        have hsub : hat (f k) m - hat (g k) m = hat (f k - g k) m := by
          have := freeOp_sub_eq 0 (hf k) (hg_sm k) (Finsupp.single m 1) 0
          unfold freeOp ac at this; simp at this; exact this
        rw [← hsub] at h1; split_ifs at h1 with hm
        · rw [sub_eq_zero.mp h1]
        · have : hat (g k) m = 0 := sub_eq_self.mp h1; simp [this]
      have hhj_sum : ∀ j k : Fin q, Summable (fun m : K => ‖hat (hj_s j k) m‖) := fun j k => by
        dsimp [hj_s]; split_ifs
        · exact (summable_hat (hf k)).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
            rw [hat_sub_truncFun (hf k) (S k) m]; split_ifs <;> [simp; exact le_rfl]
        · exact summable_hat (hg_sm k)
        · exact summable_hat (hf k)
      have hhj_bd : ∀ j : Fin q, (∏ k : Fin q, ∑' m : K, ‖hat (hj_s j k) m‖) ≤ η_f * ∏ k ∈ Finset.univ.erase j, Mf k := fun j => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hj1 : (∑' m : K, ‖hat (hj_s j j) m‖) ≤ η_f := by
          dsimp only [hj_s]; rw [ite_eq_left rfl]
          have : (fun m : K => ‖hat (f j - g j) m‖) = fun m => if m ∈ S j then 0 else ‖hat (f j) m‖ :=
            funext fun m => by rw [hat_sub_truncFun (hf j) (S j) m]; by_cases hm : m ∈ S j <;> simp [hm]
          rw [this]; exact hS_tail j
        have hj2 : ∏ k ∈ Finset.univ.erase j, (∑' m : K, ‖hat (hj_s j k) m‖) ≤
            ∏ k ∈ Finset.univ.erase j, Mf k :=
          prod_le_prod_nn _ _ _ (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) fun k hk => by
            have hne : k ≠ j := (Finset.mem_erase.mp hk).1
            dsimp only [hj_s]; rw [ite_eq_right hne]; split_ifs
            · exact (summable_hat (hg_sm k)).tsum_le_tsum (hhat_g_le k) (summable_hat (hf k))
            · exact le_rfl
        exact mul_le_mul hj1 hj2 (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _) hη_pos.le
      rw [← hterm_s.of_norm.tsum_sub htermG_s.of_norm]
      have hs_each : ∀ j : Fin q, Summable (fun a : Fin (q + 1) → O =>
          if a (Fin.last q) = a 0 then
            (w sel t b (a 0) / z sel t b) * ∏ k : Fin q, ‖freeOp (kind k) (hj_s j k) (a k.castSucc) (a k.succ)‖
          else 0) := fun j => (free_term_gen_bound sel ht hb kind (hj_s j) (hhj_sum j)).1
      calc ‖∑' a, (term a - termG a)‖
          ≤ ∑' a, ‖term a - termG a‖ := norm_tsum_le_tsum_norm (hterm_s.of_norm.sub htermG_s.of_norm).norm
        _ ≤ ∑' a, ∑ j : Fin q, _ :=
            (hterm_s.of_norm.sub htermG_s.of_norm).norm.tsum_le_tsum htel_f (summable_sum fun j _ => hs_each j)
        _ = ∑ j : Fin q, ∑' a, _ := Summable.tsum_finsetSum fun j _ => hs_each j
        _ ≤ ∑ j : Fin q, (η_f * ∏ k ∈ Finset.univ.erase j, Mf k) * Cw0 :=
            Finset.sum_le_sum fun j _ => (free_term_gen_bound sel ht hb kind (hj_s j) (hhj_sum j)).2.trans
              (mul_le_mul_of_nonneg_right (hhj_bd j) hCw0_nn)
        _ = η_f * Sprod * Cw0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ε / 6 := by
            have hden_pos : 0 < 6 * (1 + Sprod) * (1 + Cw0 + (1 + (q : ℝ)) ^ q * CT) := by positivity
            have hnum_le : Sprod * Cw0 ≤ (1 + Sprod) * (1 + Cw0 + (1 + (q : ℝ)) ^ q * CT) :=
              mul_le_mul (by linarith) (by
                have hnn : 0 ≤ (1 + (q : ℝ)) ^ q * CT := mul_nonneg (pow_nonneg (by positivity) q) hCT.le
                linarith) hCw0_nn (by linarith)
            dsimp only [η_f]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num)]
            have hm := mul_le_mul_of_nonneg_left hnum_le hε.le
            linarith
    -- (2) Lattice truncation error `≤ ε / 6` for `l ≥ Ltail`
    have hlat_diff : ∀ l ≥ Ltail,
        ‖Matrix.trace (rho sel t b l * wordMat l kind f (time l)) -
          Matrix.trace (rho sel t b l * wordMat l kind g (time l))‖ ≤ ε / 6 := fun l hl => by
      have hsub : Matrix.trace (rho sel t b l * wordMat l kind f (time l)) -
          Matrix.trace (rho sel t b l * wordMat l kind g (time l)) =
          ∑ p ∈ Finset.range (V l + 1),
            ∑ A : FerroSpinGap.HSec l p,
              (rhoSec sel t b l p * secBlock p (wordMat l kind f (time l) - wordMat l kind g (time l))) A A := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub, htr_split]
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Finset.range (V l + 1), _
          ≤ ∑ p ∈ Finset.range (V l + 1),
              (η_f * Sprod * (1 + (q : ℝ)) ^ q) * ((1 + (p : ℝ)) ^ q *
                ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re) :=
            Finset.sum_le_sum fun p _ => by
              have hW := htr_sec_bd l p (wordMat l kind f (time l) - wordMat l kind g (time l))
                ((η_f * Sprod) * (1 + (p : ℝ) + (q : ℝ)) ^ q) (by positivity) fun v => by
                  rw [Matrix.sub_mulVec]
                  exact (wordMat_diff_norm_le q l kind f g Mf (fun _ => η_f) hMf_nn (fun _ => hη_pos.le)
                    hMf_bd hMg_bd (fun j x => (norm_sub_truncFun_le (hf j) (S j) x).trans (hS_tail j))
                    (time l) p v).trans_eq (by rw [← Finset.mul_sum])
              have hpow : (1 + (p : ℝ) + (q : ℝ)) ^ q ≤ (1 + (q : ℝ)) ^ q * (1 + (p : ℝ)) ^ q := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]) q
              have hre_eq : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re =
                  ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re :=
                Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
              have htr_nn : 0 ≤ ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := by
                obtain ⟨n, μ, _, hμ, _, _, htr⟩ := rhoSec_spectral sel ht l p
                rw [← htr]; exact Finset.sum_nonneg fun i _ => hμ i
              calc _ ≤ (η_f * Sprod) * (1 + (p : ℝ) + (q : ℝ)) ^ q * ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := hW
                _ ≤ (η_f * Sprod) * ((1 + (q : ℝ)) ^ q * (1 + (p : ℝ)) ^ q) * ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg hη_pos.le hSprod_nn)) htr_nn
                _ = _ := by rw [hre_eq]; ring
        _ = (η_f * Sprod * (1 + (q : ℝ)) ^ q) *
              ∑ p ∈ Finset.range (V l + 1), (1 + (p : ℝ)) ^ q *
                ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (η_f * Sprod * (1 + (q : ℝ)) ^ q) * CT := by
            have h0 := hLtail l hl 0
            rw [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)] at h0
            simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
            exact mul_le_mul_of_nonneg_left h0 (by positivity)
        _ ≤ ε / 6 := by
            have hden_pos : 0 < 6 * (1 + Sprod) * (1 + Cw0 + (1 + (q : ℝ)) ^ q * CT) := by positivity
            have hqp_nn : 0 ≤ (1 + (q : ℝ)) ^ q * CT := mul_nonneg (pow_nonneg (by positivity) q) hCT.le
            have hnum_le : Sprod * ((1 + (q : ℝ)) ^ q * CT) ≤
                (1 + Sprod) * (1 + Cw0 + (1 + (q : ℝ)) ^ q * CT) :=
              mul_le_mul (by linarith) (by linarith) hqp_nn (by linarith)
            dsimp only [η_f]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num)]
            have hm := mul_le_mul_of_nonneg_left hnum_le hε.le
            linarith
    -- (3) Choose `P0` so both high-particle tails `≤ ε / 6`!
    have hCT_lim : Filter.Tendsto (fun P : ℕ => Ktr * (CT * Real.exp (-cT * P))) Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun P : ℕ => -cT * (P : ℝ)) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hcT)).congr
          fun P => (neg_mul cT (P : ℝ)).symm
      have he : Filter.Tendsto (fun P : ℕ => Real.exp (-cT * (P : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa using (he.const_mul CT).const_mul Ktr
    let wT : ℕ → ℝ := fun p => ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, ‖termG a.1‖
    have hwT_s : Summable wT :=
      summable_fiber_sum (fun a => ‖termG a‖) (fun a => number (a 0)) (fun _ => norm_nonneg _) htermG_s
    have hfree_sum_eq : ∑' a : Fin (q + 1) → O, termG a = ∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1 := by
      let eAll' : (Σ p : ℕ, {a : Fin (q + 1) → O // number (a 0) = p}) ≃ (Fin (q + 1) → O) :=
        { toFun := fun ⟨_, a⟩ => a.1
          invFun := fun a => ⟨number (a 0), ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, ⟨_, hap⟩⟩ => Sigma.ext hap (by cases hap; rfl)
          right_inv := fun _ => rfl }
      rw [← eAll'.tsum_eq]
      exact (Summable.tsum_sigma' (fun _ => htermG_s.of_norm.comp_injective Subtype.val_injective)
        (eAll'.summable_iff.mpr htermG_s.of_norm))
    have hfree_sec_s : Summable (fun p : ℕ => ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) :=
      hwT_s.of_norm_bounded fun p => norm_tsum_le_tsum_norm (htermG_s.comp_injective Subtype.val_injective)
    have hfree_tail_lim : Filter.Tendsto (fun P : ℕ =>
        ‖(∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) -
          ∑ p ∈ Finset.range P, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1‖)
        Filter.atTop (nhds 0) :=
      tendsto_tail_norm hfree_sec_s
    obtain ⟨P1, hP1⟩ := Filter.eventually_atTop.mp (hCT_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 6)))
    obtain ⟨P2, hP2⟩ := Filter.eventually_atTop.mp (hfree_tail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 6)))
    let P0 : ℕ := max P1 P2
    have hlat_tail : ∀ l ≥ Ltail,
        ‖∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P0 ≤ p),
          ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A‖ ≤
        ε / 6 := fun l hl => by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P0 ≤ p),
              Ktr * ((1 + (p : ℝ)) ^ q * ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re) :=
            Finset.sum_le_sum fun p _ => by
              have hW := htr_sec_bd l p (wordMat l kind g (time l))
                ((∏ j : Fin q, Mf j) * (1 + (p : ℝ) + (q : ℝ)) ^ q) (by positivity) fun v => by
                  obtain ⟨_, _, _, _, hbd⟩ := wordMat_norm_le q l kind g Mf hMf_nn hMg_bd (time l) p v
                  exact hbd
              have hpow : (1 + (p : ℝ) + (q : ℝ)) ^ q ≤ (1 + (q : ℝ)) ^ q * (1 + (p : ℝ)) ^ q := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]) q
              have hre_eq : ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re =
                  ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re :=
                Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
              have htr_nn : 0 ≤ ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := by
                obtain ⟨n, μ, _, hμ, _, _, htr⟩ := rhoSec_spectral sel ht l p
                rw [← htr]; exact Finset.sum_nonneg fun i _ => hμ i
              calc _ ≤ (∏ j : Fin q, Mf j) * (1 + (p : ℝ) + (q : ℝ)) ^ q * ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := hW
                _ ≤ (∏ j : Fin q, Mf j) * ((1 + (q : ℝ)) ^ q * (1 + (p : ℝ)) ^ q) * ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Finset.prod_nonneg fun _ _ => hMf_nn _)) htr_nn
                _ = _ := by dsimp [Ktr]; rw [hre_eq]; ring
        _ = Ktr * ∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P0 ≤ p),
              (1 + (p : ℝ)) ^ q * ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Ktr * (CT * Real.exp (-cT * P0)) := mul_le_mul_of_nonneg_left (hLtail l hl P0) hKtr_nn
        _ ≤ ε / 6 := (hP1 P0 (le_max_left _ _)).le
    -- (4) Fixed-sector convergence for each `p < P0`!
    have hlow_lim : ∀ p ∈ Finset.range P0,
        Filter.Tendsto (fun l : ℕ =>
          ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A)
          Filter.atTop (nhds (∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1)) := fun p _ => by
      rw [Metric.tendsto_atTop]; intro δ hδ
      let Cg : ℝ := (∏ j : Fin q, Mf j) * (1 + (p : ℝ) + (q : ℝ)) ^ q
      let Kg : ℝ := (∏ j : Fin q, Mf j) * (1 + (p : ℝ) + (q : ℝ)) ^ (2 * q)
      have hCg_nn : 0 ≤ Cg := mul_nonneg (Finset.prod_nonneg fun _ _ => hMf_nn _) (by positivity)
      have hKg_nn : 0 ≤ Kg := mul_nonneg (Finset.prod_nonneg fun _ _ => hMf_nn _) (by positivity)
      let η_p : ℝ := min (δ / (5 * (1 + Kg))) (min 1 ((δ / (30 * (1 + Cg))) ^ 2))
      have hηp_pos : 0 < η_p := lt_min (by positivity) (lt_min one_pos (by positivity))
      have hws_p : Summable (fun a0 : {a : O // keepOcc sel p a} => w sel t b a0.1 / Zcont sel t b) :=
        (hw_sum.div_const (Zcont sel t b)).comp_injective Subtype.val_injective
      obtain ⟨Aset, hAset⟩ := Filter.eventually_atTop.mp (hws_p.hasSum.eventually (Ioo_mem_nhds
        (show (∑' a0 : {a : O // keepOcc sel p a}, w sel t b a0.1 / Zcont sel t b) - η_p <
          ∑' a0 : {a : O // keepOcc sel p a}, w sel t b a0.1 / Zcont sel t b by linarith)
        (show (∑' a0 : {a : O // keepOcc sel p a}, w sel t b a0.1 / Zcont sel t b) <
          (∑' a0 : {a : O // keepOcc sel p a}, w sel t b a0.1 / Zcont sel t b) + η_p by linarith)))
      have hA_tail : (∑' a0 : {a : O // keepOcc sel p a}, if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b) ≤ η_p := by
        have hsplit : ∑' a0 : {a : O // keepOcc sel p a}, w sel t b a0.1 / Zcont sel t b =
            (∑ a0 ∈ Aset, w sel t b a0.1 / Zcont sel t b) +
            ∑' a0 : {a : O // keepOcc sel p a}, if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b := by
          have ha : Summable (fun a0 : {a : O // keepOcc sel p a} => if a0 ∈ Aset then w sel t b a0.1 / Zcont sel t b else 0) :=
            summable_of_ne_finset_zero fun _ h => ite_eq_right h
          have hb' : Summable (fun a0 : {a : O // keepOcc sel p a} => if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b) :=
            hws_p.of_nonneg_of_le (fun a0 => by split_ifs <;> [exact le_rfl; exact div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le])
              fun a0 => by split_ifs <;> [exact div_nonneg (w_nonneg_b5m _ _ _ _) hZ_pos.le; exact le_rfl]
          conv_lhs =>
            rw [show (fun a0 : {a : O // keepOcc sel p a} => w sel t b a0.1 / Zcont sel t b) = fun a0 =>
                (if a0 ∈ Aset then w sel t b a0.1 / Zcont sel t b else 0) +
                (if a0 ∈ Aset then 0 else w sel t b a0.1 / Zcont sel t b) from
              funext fun a0 => by split_ifs <;> simp, ha.tsum_add hb']
          congr 1; exact (tsum_eq_sum (s := Aset) fun _ h => ite_eq_right h).trans (Finset.sum_congr rfl fun _ h => ite_eq_left h)
        linarith [(hAset Aset le_rfl).1]
      -- Free truncated sum for `a0 ∈ Aset` via `wordMat_trunc_psi_approx`!
      choose Ta hTa_last hTa_zero hTa_lim using fun a0 : {a : O // keepOcc sel p a} =>
        wordMat_trunc_psi_approx q kind g Mf hMf_nn hMg_bd S s time htime a0.1 (fun j => ⟨f j, rfl⟩)
      let cT : (Fin (q + 1) → O) → ℂ := fun tl =>
        ∏ j : Fin q,
          Complex.exp (Complex.I * ((s j * (energy (tl j.castSucc) - energy (tl j.succ)) : ℝ) : ℂ)) *
            freeOp (kind j) (g j) (tl j.castSucc) (tl j.succ)
      let mainLim : ℂ := ∑ a ∈ Aset, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) *
        ∑ tl ∈ Ta a, if tl 0 = a.1 then cT tl else 0
      -- Show `mainLim = ∑'_{x : number (x 0) = p, x 0 ∈ Aset} termG x`, so distance to full sector `≤ Kg * η_p ≤ δ / 5`!
      have hfree_p_diff : ‖(∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) - mainLim‖ ≤ δ / 5 := by
        have hmain_eq : mainLim = ∑' a : {a : Fin (q + 1) → O // number (a 0) = p},
            if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then termG a.1 else 0 := by
          let sFin : Finset {a : Fin (q + 1) → O // number (a 0) = p} :=
            Aset.biUnion fun a0 => ((Ta a0).filter fun tl => tl 0 = a0.1).attach.image fun tl =>
              ⟨tl.1, by rw [(Finset.mem_filter.mp tl.2).2, a0.2.1]⟩
          rw [tsum_eq_sum (s := sFin) fun a ha => by
            split_ifs with hkeep
            · obtain ⟨hk, hmem⟩ := hkeep
              dsimp [termG]; split_ifs with hlast
              · have hnot : a.1 ∉ Ta ⟨a.1 0, hk⟩ := fun hm => ha (Finset.mem_biUnion.mpr
                  ⟨⟨a.1 0, hk⟩, hmem, Finset.mem_image.mpr
                    ⟨⟨a.1, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)
                have hz := hTa_zero ⟨a.1 0, hk⟩ a.1 hlast hnot
                rw [Finset.prod_mul_distrib, hz, mul_zero, mul_zero]
              · rfl
            · rfl]
          dsimp [mainLim]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun a0 ha0 => ?_
            have hinj : Set.InjOn (fun tl : {tl // tl ∈ (Ta a0).filter fun tl => tl 0 = a0.1} =>
                (⟨tl.1, by rw [(Finset.mem_filter.mp tl.2).2, a0.2.1]⟩ : {a : Fin (q + 1) → O // number (a 0) = p}))
                ↑((Ta a0).filter fun tl => tl 0 = a0.1).attach :=
              fun x1 _ x2 _ he => Subtype.ext (congrArg (Subtype.val : {a : Fin (q + 1) → O // number (a 0) = p} → _) he)
            rw [Finset.sum_image hinj]
            rw [Finset.mul_sum]
            rw [show (∑ i ∈ Ta a0, ((w sel t b a0.1 / Zcont sel t b : ℝ) : ℂ) * if i 0 = a0.1 then cT i else 0) =
              ∑ tl ∈ (Ta a0).filter (fun tl => tl 0 = a0.1), ((w sel t b a0.1 / Zcont sel t b : ℝ) : ℂ) * cT tl by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
            rw [← Finset.sum_attach ((Ta a0).filter fun tl => tl 0 = a0.1)
              (fun tl => ((w sel t b a0.1 / Zcont sel t b : ℝ) : ℂ) * cT tl)]
            refine Finset.sum_congr rfl fun tl _ => ?_
            have ht0 : tl.1 0 = a0.1 := (Finset.mem_filter.mp tl.2).2
            have htl : tl.1 (Fin.last q) = a0.1 := hTa_last a0 tl.1 (Finset.mem_filter.mp tl.2).1
            have hk_tl : keepOcc sel p (tl.1 0) := by rw [ht0]; exact a0.2
            have hmem_ex : ∃ h : keepOcc sel p (tl.1 0), (⟨tl.1 0, h⟩ : {a : O // keepOcc sel p a}) ∈ Aset :=
              ⟨hk_tl, by
                have hsub : (⟨tl.1 0, hk_tl⟩ : {a : O // keepOcc sel p a}) = a0 := Subtype.ext ht0
                rwa [hsub]⟩
            rw [ite_eq_left hmem_ex]; dsimp [termG]; rw [ite_eq_left (htl.trans ht0.symm), ht0, hz_eq]
          · intro a1 _ a2 _ hne
            exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
              obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hx1
              obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp hx2
              apply hne; apply Subtype.ext
              have h1 : t1.1 0 = a1.1 := (Finset.mem_filter.mp t1.2).2
              have h2 : t2.1 0 = a2.1 := (Finset.mem_filter.mp t2.2).2
              have hx := congrFun (congrArg Subtype.val heq) 0
              exact h1.symm.trans (hx.symm.trans h2)
        have hsub_eq : (∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) - mainLim =
            ∑' a : {a : Fin (q + 1) → O // number (a 0) = p},
              if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then 0 else termG a.1 := by
          have hs1 : Summable (fun a : {a : Fin (q + 1) → O // number (a 0) = p} => termG a.1) :=
            htermG_s.of_norm.comp_injective Subtype.val_injective
          have hs2 : Summable (fun a : {a : Fin (q + 1) → O // number (a 0) = p} =>
              if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then termG a.1 else 0) :=
            (htermG_s.comp_injective Subtype.val_injective).of_norm_bounded fun a => by
              split_ifs <;> [exact le_rfl; exact by rw [norm_zero]; exact norm_nonneg _]
          rw [hmain_eq, ← hs1.tsum_sub hs2]
          exact tsum_congr fun a => by split_ifs <;> simp
        rw [hsub_eq]
        have hs_tail : Summable (fun a : {a : Fin (q + 1) → O // number (a 0) = p} =>
            if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖) := by
          refine (htermG_s.comp_injective Subtype.val_injective).of_nonneg_of_le (fun a => ?_) (fun a => ?_)
          · by_cases h : ∃ hk : keepOcc sel p (a.1 0), ⟨a.1 0, hk⟩ ∈ Aset <;> simp [h]
          · by_cases h : ∃ hk : keepOcc sel p (a.1 0), ⟨a.1 0, hk⟩ ∈ Aset <;> simp [h]
        have hhat_g_le' : ∀ j m, ‖hat (g j) m‖ ≤ ‖hat (f j) m‖ := fun j m => by
          have h1 := hat_sub_truncFun (hf j) (S j) m
          have hsub : hat (f j) m - hat (g j) m = hat (f j - g j) m := by
            have := freeOp_sub_eq 0 (hf j) (hg_sm j) (Finsupp.single m 1) 0
            unfold freeOp ac at this; simp at this; exact this
          rw [← hsub] at h1; split_ifs at h1 with hm
          · rw [sub_eq_zero.mp h1]
          · have : hat (g j) m = 0 := sub_eq_self.mp h1; simp [this]
        have hcol_pair := fun a0 : {a : O // keepOcc sel p a} =>
          free_sector_col_le sel kind f g hf hg_sm hhat_g_le' p a0
        have hbound_n := free_sector_tail_le ht hb sel kind g s p Aset Kg
          (fun a0 tl => ∏ j : Fin q,
            ‖freeOp (kind j) (g j) ((Fin.snoc (α := fun _ => O) tl a0.1) j.castSucc)
              ((Fin.snoc (α := fun _ => O) tl a0.1) j.succ)‖)
          (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) (fun _ _ => rfl)
          (fun a0 => (hcol_pair a0).1) (fun a0 => (hcol_pair a0).2) hws_p termG (fun _ => rfl) htermG_s
        calc ‖∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, _‖
            ≤ ∑' a : {a : Fin (q + 1) → O // number (a 0) = p},
                if ∃ h : keepOcc sel p (a.1 0), ⟨a.1 0, h⟩ ∈ Aset then (0 : ℝ) else ‖termG a.1‖ :=
              (norm_tsum_le_tsum_norm (hs_tail.congr fun a => by split_ifs <;> simp)).trans_eq
                (tsum_congr fun a => by split_ifs <;> simp)
          _ ≤ Kg * η_p := hbound_n.trans (mul_le_mul_of_nonneg_left hA_tail hKg_nn)
          _ ≤ δ / 5 := by
              have hle := min_le_left (δ / (5 * (1 + Kg))) (min 1 ((δ / (30 * (1 + Cg))) ^ 2))
              have := mul_le_mul_of_nonneg_left hle hKg_nn
              have h1 : Kg * (δ / (5 * (1 + Kg))) ≤ δ / 5 := by
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hKg_nn, hδ]
              exact this.trans h1
      -- Main finite sum convergence `Main(l) → mainLim`!
      let mainL : ℕ → ℂ := fun l =>
        ∑ a ∈ Aset, ∑ b' ∈ Aset,
          secInner (vVec sel l p b' b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a a.2.1) *
            secInner (vVec sel l p a a.2.1) (fun A => (wordMat l kind g (time l) *ᵥ embedSec l p (vVec sel l p b' b'.2.1)) A.1)
      have hmain_lim : Filter.Tendsto mainL Filter.atTop (nhds mainLim) := by
        have hlim_eq : mainLim = ∑ a ∈ Aset, ∑ b' ∈ Aset,
            (if b' = a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
              (∑ tl ∈ Ta b', if tl 0 = a.1 then cT tl else 0) :=
          Finset.sum_congr rfl fun a ha => by
            rw [Finset.sum_eq_single a (fun b' _ hne => by simp [hne]) (fun h => absurd ha h)]; simp
        rw [hlim_eq]
        exact tendsto_finset_sum_c Aset _ _ fun a _ =>
          tendsto_finset_sum_c Aset _ _ fun b' _ => by
            have h1 := tendsto_vVec_rhoSec_vVec sel ht hb p b'.1 a.1 b'.2 a.2
            have h1' : Filter.Tendsto (fun l => secInner (vVec sel l p b' b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a a.2.1))
                Filter.atTop (nhds (if b' = a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0)) := by
              by_cases hba : b' = a
              · subst hba; simpa using h1
              · have hne : b'.1 ≠ a.1 := fun h => hba (Subtype.ext h)
                simpa [hba, hne] using h1
            have h2 := word_sec_inner_tendsto sel kind g Mf hMf_nn hMg_bd S s time htime (fun j => ⟨f j, rfl⟩)
              a.1 b'.1 a.2 b'.2 (Ta b') (hTa_lim b')
            exact h1'.mul h2
      have hres_lim := sector_proj_residual_tendsto sel ht hb p Aset
      rw [sub_div, ← tsum_div_const, Finset.sum_div] at hres_lim
      have hA_lt : (∑' a : {a : O // keepOcc sel p a}, w sel t b a.1 / Zcont sel t b) -
          ∑ a ∈ Aset, w sel t b a.1 / Zcont sel t b < 2 * η_p := by
        have h1 := (hAset Aset le_rfl).1; dsimp only at h1; linarith
      obtain ⟨Lres, hLres⟩ := Filter.eventually_atTop.mp (hres_lim.eventually (Iio_mem_nhds hA_lt))
      obtain ⟨Lmain, hLmain⟩ := Metric.tendsto_atTop.mp hmain_lim (δ / 5) (by linarith)
      refine ⟨max Lres Lmain, fun l hl => ?_⟩
      have hres_le : (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) -
          2 * (∑ a ∈ Aset, (secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1)).re) +
          (∑ a ∈ Aset, ∑ b' ∈ Aset, (secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
            secInner (vVec sel l p a.1 a.2.1) (vVec sel l p b'.1 b'.2.1)).re) ≤ 2 * η_p :=
        (hLres l ((le_max_left _ _).trans hl)).le
      have hmain_d : ‖mainL l - mainLim‖ < δ / 5 := by
        simpa [dist_eq_norm] using hLmain l ((le_max_right _ _).trans hl)
      have hW_bd_l : ∀ v : FerroSpinGap.HSec l p → ℂ,
          secNorm (fun A : FerroSpinGap.HSec l p => (wordMat l kind g (time l) *ᵥ embedSec l p v) A.1) ≤ Cg * secNorm v :=
        fun v => by
          obtain ⟨_, _, _, _, hbd⟩ := wordMat_norm_le q l kind g Mf hMf_nn hMg_bd (time l) p v
          exact (secNorm_le_fullNorm _).trans hbd
      have hspec_d := spec_proj_diff_le ht sel l p (wordMat l kind g (time l)) Cg η_p δ hCg_nn hδ hηp_pos
        ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
        hW_bd_l Aset hres_le
      rw [dist_eq_norm]
      have h3' : ‖mainLim - ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1‖ ≤ δ / 5 := by
        rw [norm_sub_rev]; exact hfree_p_diff
      have htot := (norm_add_le
        ((∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) - mainL l +
          (mainL l - mainLim))
        (mainLim - ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1)).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hspec_d hmain_d.le)) h3')
      rw [show (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) -
        ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1 =
        ((∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) - mainL l) +
        (mainL l - mainLim) +
        (mainLim - ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) by ring]
      linarith
    -- Assemble all 5 pieces: `ε/6 + ε/6 + ε/6 + ε/6 + ε/6 = 5ε/6 < ε`!
    have hlow_sum_lim : Filter.Tendsto (fun l : ℕ =>
        ∑ p ∈ Finset.range P0, ∑ A : FerroSpinGap.HSec l p,
          (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A)
        Filter.atTop (nhds (∑ p ∈ Finset.range P0,
          ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1)) :=
      tendsto_finset_sum_c (Finset.range P0) _ _ hlow_lim
    obtain ⟨Llow, hLlow⟩ := Metric.tendsto_atTop.mp hlow_sum_lim (ε / 6) (by linarith)
    have hV_ge : ∃ LV : ℕ, ∀ l ≥ LV, P0 ≤ V l + 1 := ⟨P0, fun l hl => by
      unfold V; have h1 : l + 3 ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) (l + 3); omega⟩
    obtain ⟨LV, hLV⟩ := hV_ge
    refine ⟨max (max Ltail Llow) LV, fun l hl => ?_⟩
    have hl_tail : Ltail ≤ l := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
    have hl_low : Llow ≤ l := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
    have hl_V : P0 ≤ V l + 1 := hLV l ((le_max_right _ _).trans hl)
    have hsplit_g : Matrix.trace (rho sel t b l * wordMat l kind g (time l)) =
        (∑ p ∈ Finset.range P0, ∑ A : FerroSpinGap.HSec l p,
          (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) +
        (∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P0 ≤ p), ∑ A : FerroSpinGap.HSec l p,
          (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) := by
      rw [htr_split l (wordMat l kind g (time l))]
      have hf := Finset.sum_filter_add_sum_filter_not (Finset.range (V l + 1)) (fun p => P0 ≤ p)
        (fun p => ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A)
      rw [← hf, add_comm]
      refine congrArg (· + _) (Finset.sum_congr ?_ fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_range, not_le]; omega
    rw [dist_eq_norm]
    have h1 := hlat_diff l hl_tail
    have h2 := hlat_tail l hl_tail
    have h3 : ‖(∑ p ∈ Finset.range P0, ∑ A : FerroSpinGap.HSec l p,
        (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) -
        ∑ p ∈ Finset.range P0, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1‖ < ε / 6 := by
      simpa [dist_eq_norm] using hLlow l hl_low
    have h4 : ‖(∑ p ∈ Finset.range P0, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) -
        ∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1‖ ≤ ε / 6 := by
      rw [norm_sub_rev]; exact (hP2 P0 (le_max_right _ _)).le
    have h5 : ‖(∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) -
        ∑' a, term a‖ ≤ ε / 6 := by
      rw [norm_sub_rev, ← hfree_sum_eq]; exact hfree_diff
    let e1 := Matrix.trace (rho sel t b l * wordMat l kind f (time l)) -
        Matrix.trace (rho sel t b l * wordMat l kind g (time l))
    let e2 := ∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P0 ≤ p), ∑ A : FerroSpinGap.HSec l p,
        (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A
    let e3 := (∑ p ∈ Finset.range P0, ∑ A : FerroSpinGap.HSec l p,
        (rhoSec sel t b l p * secBlock p (wordMat l kind g (time l))) A A) -
        ∑ p ∈ Finset.range P0, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1
    let e4 := (∑ p ∈ Finset.range P0, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) -
        ∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1
    let e5 := (∑' p : ℕ, ∑' a : {a : Fin (q + 1) → O // number (a 0) = p}, termG a.1) - ∑' a, term a
    have hsum_e : Matrix.trace (rho sel t b l * wordMat l kind f (time l)) - ∑' a, term a =
        e1 + e2 + e3 + e4 + e5 := by dsimp only [e1, e2, e3, e4, e5]; rw [hsplit_g]; ring
    have htri := norm_add5_le e1 e2 e3 e4 e5
    rw [hsum_e]; linarith [h1, h2, h3, h4, h5, htri]

end FerroDQSTL
