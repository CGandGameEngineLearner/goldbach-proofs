import Mathlib

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open scoped ENNReal

abbrev V (n : ℕ) := Fin n → ℝ
def gap : ℝ := 41 / 2500
def top : ℝ := 53 / 200
def marginal : ℝ := 249 / 1000
def cap (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then 777 / 5000
  else if m = 2 then 794 / 5000
  else if m = 3 then 875 / 5000
  else if m = 4 then 917 / 5000
  else if m = 5 then 953 / 5000
  else if m = 6 then 983 / 5000
  else if m = 7 then 1016 / 5000
  else if m = 8 then 1042 / 5000
  else if m = 9 then 1063 / 5000
  else 1081 / 5000

variable {n : ℕ}
def total (x : V n) : ℝ := ∑ i, x i
def large (x : V n) : Finset (Fin n) := Finset.univ.filter (fun i => gap < x i)
def big (x : V n) : ℝ := ∑ i ∈ large x, x i
def box (n : ℕ) : Set (V n) := Icc 0 1
def T (n : ℕ) : Set (V n) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ total x ∈ Ico 0 top ∧ big x ≤ cap (large x).card}
def R (n : ℕ) : Set (V n × ℝ × ℝ) :=
  {q | total q.1 ≤ marginal ∧ total q.1 + q.2.1 ∈ Icc 0 top ∧ total q.1 + q.2.2 ∈ Icc 0 top}
def B (n : ℕ) : Set (V n) := {x | total x ≤ marginal}
def append (x : V n) (y : ℝ) : V (n+1) := Fin.snoc x y
def trunc (P : V n → ℝ) : V n → ℝ := (T n).indicator P
def I (P : V n → ℝ) := ∫ x in T n, P x ^ 2
def J (P : V (n+1) → ℝ) := ∫ q in R n, P (append q.1 q.2.1) * P (append q.1 q.2.2)
def Jsq (P : V (n+1) → ℝ) := ∫ x in B n, (∫ y, P (append x y)) ^ 2

@[simp] lemma append_castSucc (x : V n) (y : ℝ) (i : Fin n) :
    append x y i.castSucc = x i := Fin.snoc_castSucc _ _ _
@[simp] lemma append_last (x : V n) (y : ℝ) :
    append x y (Fin.last n) = y := Fin.snoc_last _ _
@[simp] lemma total_append (x : V n) (y : ℝ) :
    total (append x y) = total x + y := by
  rw [total, Fin.sum_univ_castSucc]
  simp [total]
lemma big_sum (x : V n) : big x = ∑ i, if gap < x i then x i else 0 := by
  rw [big, large, Finset.sum_filter]
lemma card_sum (x : V n) : (large x).card = ∑ i, if gap < x i then 1 else 0 := by
  rw [large, Finset.card_filter]
lemma box_iff (x : V n) : x ∈ box n ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  simp [box, Pi.le_def, forall_and]
lemma T_sub_box : T n ⊆ box n := fun x h => (box_iff x).2 h.1
lemma total_cont : Continuous (total (n:=n)) := by unfold total; fun_prop
lemma big_meas : Measurable (big (n:=n)) := by
  simp_rw [show (big (n:=n)) = fun x => ∑ i, if gap < x i then x i else 0 from funext big_sum]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      (measurable_pi_apply i) measurable_const)
lemma count_meas : Measurable (fun x : V n => (large x).card) := by
  simp_rw [card_sum]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const)
lemma T_meas : MeasurableSet (T n) := by
  have hc : Measurable cap := measurable_from_top
  have hb : MeasurableSet {x : V n | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    simp_rw [← box_iff]
    exact measurableSet_Icc
  exact hb.inter ((total_cont.measurable measurableSet_Ico).inter
    (measurableSet_le big_meas (hc.comp count_meas)))
lemma B_meas : MeasurableSet (B n) :=
  measurableSet_le total_cont.measurable measurable_const
lemma T_perm (σ : Equiv.Perm (Fin n)) (x : V n) : x ∘ σ ∈ T n ↔ x ∈ T n := by
  have hi : (∀ i, (x ∘ σ) i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 :=
    by change (∀ i, x (σ i) ∈ Icc (0 : ℝ) 1) ↔ _; exact σ.forall_congr_right (q:=fun i => x i ∈ Icc (0 : ℝ) 1)
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  have hb : big (x ∘ σ) = big x := by
    rw [big_sum, big_sum]
    exact Equiv.sum_comp σ (fun i => if gap < x i then x i else 0)
  have hc : (large (x ∘ σ)).card = (large x).card := by
    rw [card_sum, card_sum]
    exact Equiv.sum_comp σ (fun i => if gap < x i then (1 : ℕ) else 0)
  simp only [T, mem_ofPred_eq, hi, ht, hb, hc]
lemma trunc_perm {P : V n → ℝ} (hs : ∀ σ : Equiv.Perm (Fin n), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (x : V n) : trunc P (x ∘ σ) = trunc P x := by
  classical
  simp only [trunc, indicator_apply, T_perm, hs]
lemma trunc_zero (P : V n → ℝ) (x : V n) (h : x ∉ T n) : trunc P x = 0 :=
  indicator_of_notMem h _
lemma trunc_mem {P : V n → ℝ} (hp : Continuous P) :
    MemLp (trunc P) 2 (volume.restrict (T n)) := by
  have ht : volume (T n) < ∞ :=
    (measure_mono T_sub_box).trans_lt isCompact_Icc.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (T n)) := ⟨by simpa using ht⟩
  obtain ⟨C,hC⟩ := (show IsCompact (box n) from isCompact_Icc).exists_bound_of_continuousOn
    hp.continuousOn
  apply MemLp.of_bound (hp.measurable.indicator T_meas).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) (T_meas (n:=n))] with x hx
  simp only [indicator_of_mem hx]
  exact hC x (T_sub_box hx)
lemma I_trunc (P : V n → ℝ) : I (trunc P) = I P := by
  apply setIntegral_congr_fun T_meas
  intro x hx
  simp only [trunc, indicator_of_mem hx]
lemma continuous_append {α : Type*} [TopologicalSpace α] {x : α → V n} {y : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun a => append (x a) (y a)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [append_last]; exact hy
  | cast i => simp only [append_castSucc]; exact (continuous_apply i).comp hx

lemma append_T_bounds {x : V n} {y : ℝ} (h : append x y ∈ T (n+1)) :
    x ∈ box n ∧ y ∈ Icc (0 : ℝ) 1 ∧ total x + y ∈ Icc 0 top := by
  refine ⟨(box_iff x).2 (fun i => ?_), ?_, ?_⟩
  · simpa using h.1 i.castSucc
  · simpa using h.1 (Fin.last n)
  · simpa using Ico_subset_Icc_self h.2.1

def active (n : ℕ) : Set (V n × ℝ × ℝ) :=
  {q | q.1 ∈ B n ∧ append q.1 q.2.1 ∈ T (n+1) ∧ append q.1 q.2.2 ∈ T (n+1)}

lemma active_meas : MeasurableSet (active n) := by
  have h₁ : Continuous (fun q : V n × ℝ × ℝ => append q.1 q.2.1) :=
    continuous_append continuous_fst (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun q : V n × ℝ × ℝ => append q.1 q.2.2) :=
    continuous_append continuous_fst (continuous_snd.comp continuous_snd)
  exact (measurable_fst B_meas).inter ((h₁.measurable T_meas).inter (h₂.measurable T_meas))

lemma active_sub : active n ⊆ R n := by
  intro q h
  exact ⟨h.1, (append_T_bounds h.2.1).2.2, (append_T_bounds h.2.2).2.2⟩

lemma active_bound : active n ⊆ box n ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro q h
  exact ⟨(append_T_bounds h.2.1).1, (append_T_bounds h.2.1).2.1,
    (append_T_bounds h.2.2).2.1⟩

lemma J_eq_Jsq {P : V (n+1) → ℝ} (hp : Continuous P) :
    J (trunc P) = Jsq (trunc P) := by
  classical
  let f := fun q : V n × ℝ × ℝ => P (append q.1 q.2.1) * P (append q.1 q.2.2)
  let g := (active n).indicator f
  have hf : Continuous f :=
    (hp.comp (continuous_append continuous_fst (continuous_fst.comp continuous_snd))).mul
      (hp.comp (continuous_append continuous_fst (continuous_snd.comp continuous_snd)))
  have hk : IsCompact (box n ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hg : Integrable g volume :=
    (integrable_indicator_iff active_meas).mpr
      ((hf.continuousOn.integrableOn_compact hk).mono_set active_bound)
  have hpt (q : V n × ℝ × ℝ) :
      g q = if q.1 ∈ B n then
        trunc P (append q.1 q.2.1) * trunc P (append q.1 q.2.2) else 0 := by
    simp only [g, f, active, trunc, indicator_apply, mem_ofPred_eq]
    split_ifs <;> simp_all only [and_true, and_false, false_and, not_true_eq_false,
      not_false_eq_true, zero_mul, mul_zero]
  calc
    J (trunc P) = ∫ q in R n, g q := by
      have hr : MeasurableSet (R n) := by
        have hm : Measurable (fun q : V n × ℝ × ℝ => total q.1) :=
          total_cont.measurable.comp measurable_fst
        exact (measurableSet_le hm measurable_const).inter
          (((hm.add measurable_snd.fst) measurableSet_Icc).inter
            ((hm.add measurable_snd.snd) measurableSet_Icc))
      apply setIntegral_congr_fun hr
      intro q hq
      exact (show g q = _ from (hpt q).trans (ite_eq_left (show q.1 ∈ B n from hq.1))).symm
    _ = ∫ q, g q := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => indicator_of_notMem (mt (fun h => active_sub h) hq) _)
    _ = ∫ x : V n, ∫ z : ℝ × ℝ, g (x,z) :=
      integral_prod g (μ:=volume) (ν:=volume) hg
    _ = Jsq (trunc P) := by
      unfold Jsq
      rw [← integral_indicator B_meas]
      apply integral_congr_ae
      filter_upwards with x
      simp only [hpt, indicator_apply]
      by_cases hx : x ∈ B n
      · simp only [hx, ite_true, sq]
        exact integral_prod_mul (μ:=volume) (ν:=volume)
          (fun y : ℝ => trunc P (append x y)) (fun y : ℝ => trunc P (append x y))
      · simp [hx]

end Bgp212
end
end

section
/-! Group a symmetric integral by the number of coordinates above a threshold.
The partition is exact even on the threshold. The last coordinate of the
function in the squared marginal is kept fixed by every index permutation. -/
noncomputable section
namespace SubP
open MeasureTheory Set
variable {n : ℕ}

def first (n k : ℕ) := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)

lemma first_card {k : ℕ} (hk : k ≤ n) : (first n k).card = k := by
  rcases hk.eq_or_lt with rfl|h
  · have hu : first k k = Finset.univ := by
      ext i
      simp [first]
    simp [hu]
  · have hi : first n k = Finset.Iio (⟨k,h⟩ : Fin n) := by
      ext i
      simp [first, Fin.lt_def]
    rw [hi, Fin.card_Iio]

def slice (δ : ℝ) (D : Set (Fin n → ℝ)) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ D ∧ ∀ i, δ < x i ↔ i ∈ s}

lemma measurable_slice (δ : ℝ) {D : Set (Fin n → ℝ)} (hd : MeasurableSet D)
    (s : Finset (Fin n)) : MeasurableSet (slice δ D s) := by
  have hs : slice δ D s = D ∩ ⋂ i, {x : Fin n → ℝ | δ < x i ↔ i ∈ s} := by
    ext x
    simp [slice]
  rw [hs]
  refine hd.inter (MeasurableSet.iInter fun i => ?_)
  have h : MeasurableSet {x : Fin n → ℝ | δ < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  by_cases hi : i ∈ s
  · simpa only [hi, iff_true] using h
  · simpa only [hi, iff_false, Set.compl_ofPred] using h.compl

lemma integral_slice_eq (δ : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → ℝ, x ∘ σ ∈ D ↔ x ∈ D)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x)
    {s t : Finset (Fin n)} (hst : s.card = t.card) :
    ∫ x in slice δ D s, f x = ∫ x in slice δ D t, f x := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq t s hst.symm
  have hm (i : Fin n) : σ i ∈ s ↔ i ∈ t := by
    rw [← hσ]
    exact Finset.mem_map' σ.toEmbedding
  let e := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _)
  have heq (x : Fin n → ℝ) : e x = x ∘ σ := rfl
  have hpre : e ⁻¹' slice δ D t = slice δ D s := by
    ext x
    change e x ∈ slice δ D t ↔ _
    rw [heq]
    simp only [slice, mem_ofPred_eq, hD, Function.comp_apply]
    refine and_congr_right fun _ => ⟨fun g i => ?_, fun g i => (g (σ i)).trans (hm i)⟩
    simpa only [σ.apply_symm_apply] using (g (σ.symm i)).trans (hm (σ.symm i)).symm
  have h := he.setIntegral_preimage_emb e.measurableEmbedding f (slice δ D t)
  simpa only [hpre, heq, hf] using h

theorem integral_by_count (δ : ℝ) {D : Set (Fin n → ℝ)} (hd : MeasurableSet D)
    (hD : ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → ℝ, x ∘ σ ∈ D ↔ x ∈ D)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x)
    (hi : IntegrableOn f D) :
    ∫ x in D, f x = ∑ k ∈ Finset.range (n+1),
      (n.choose k : ℝ) * ∫ x in slice δ D (first n k), f x := by
  have hu : (⋃ s, slice δ D s) = D := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hx,_⟩ => hx, fun hx =>
      ⟨Finset.univ.filter (fun i => δ < x i),hx,fun i => by simp⟩⟩
  have hdis : Pairwise (Function.onFun Disjoint (slice δ D)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro x hs ht
    exact hst (Finset.ext (fun i => (hs.2 i).symm.trans (ht.2 i)))
  have hsum := integral_iUnion_fintype (measurable_slice δ hd) hdis
    (fun s => hi.mono_set (show slice δ D s ⊆ D from fun _ h => h.1))
  rw [hu] at hsum
  rw [hsum, ← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    _ = ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∫ x in slice δ D (first n k), f x := by
      apply Finset.sum_congr rfl
      intro s hs
      exact integral_slice_eq δ hD hf ((Finset.mem_powersetCard_univ.mp hs).trans (first_card hk').symm)
    _ = _ := by simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

def fixLast (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.snoc (α:=fun _ => Fin (n+1)) (fun i => (σ i).castSucc) (Fin.last n)
  invFun := Fin.snoc (α:=fun _ => Fin (n+1)) (fun i => (σ.symm i).castSucc) (Fin.last n)
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

lemma snoc_precomp (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (y : ℝ) :
    Fin.snoc (α:=fun _ => ℝ) (x ∘ σ) y =
      Fin.snoc (α:=fun _ => ℝ) x y ∘ (fixLast σ) := by
  funext i
  cases i using Fin.lastCases <;> simp [fixLast]

theorem j_by_count (δ b : ℝ) {F : (Fin (n+1) → ℝ) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, F (x ∘ σ) = F x)
    (hi : IntegrableOn (fun x : Fin n → ℝ => (∫ y : ℝ, F (Fin.snoc x y)) ^ 2)
      {x | ∑ i, x i ≤ b}) :
    ∫ x : Fin n → ℝ in {x | ∑ i, x i ≤ b}, (∫ y : ℝ, F (Fin.snoc x y)) ^ 2 =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        ∫ x in slice δ {x | ∑ i, x i ≤ b} (first n k), (∫ y : ℝ, F (Fin.snoc x y)) ^ 2 := by
  refine integral_by_count δ (measurableSet_le (by fun_prop) measurable_const) ?_ ?_ hi
  · intro σ x
    change (∑ i, x (σ i)) ≤ b ↔ (∑ i, x i) ≤ b
    rw [Equiv.sum_comp σ x]
  · intro σ x
    simp only [snoc_precomp, hs]



end SubP
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

lemma cap_succ (k : ℕ) (hk : k ≠ 0) : cap (k+1) ≤ cap k + gap := by
  by_cases h : k ≤ 9
  · interval_cases k <;> norm_num [cap,gap] at *
  · have hz : ∀ i : ℕ, i ≤ 9 → k ≠ i ∧ k+1 ≠ i := by omega
    simp only [cap, (hz 0 (by decide)).1, (hz 0 (by decide)).2, (hz 1 (by decide)).1,
      (hz 1 (by decide)).2, (hz 2 (by decide)).1, (hz 2 (by decide)).2, (hz 3 (by decide)).1,
      (hz 3 (by decide)).2, (hz 4 (by decide)).1, (hz 4 (by decide)).2, (hz 5 (by decide)).1,
      (hz 5 (by decide)).2, (hz 6 (by decide)).1, (hz 6 (by decide)).2, (hz 7 (by decide)).1,
      (hz 7 (by decide)).2, (hz 8 (by decide)).1, (hz 8 (by decide)).2, (hz 9 (by decide)).1,
      (hz 9 (by decide)).2, ite_false]
    norm_num [gap]
lemma big_append (x : V n) (y : ℝ) :
    big (append x y) = big x + if gap < y then y else 0 := by
  rw [big_sum, Fin.sum_univ_castSucc, big_sum]
  simp
lemma card_append (x : V n) (y : ℝ) :
    (large (append x y)).card = (large x).card + if gap < y then 1 else 0 := by
  rw [card_sum, Fin.sum_univ_castSucc, card_sum]
  simp
def maxCap (x : V n) : ℝ := max gap (cap ((large x).card+1) - big x)
def width (x : V n) : ℝ := min (top - total x) (maxCap x)
lemma big_append_iff (x : V n) (y : ℝ) :
    big (append x y) ≤ cap (large (append x y)).card ↔
    big x ≤ cap (large x).card ∧ y ≤ maxCap x := by
  rw [big_append, card_append, maxCap, le_max_iff]
  by_cases hy : gap < y
  · simp only [hy, ite_true, not_le.mpr hy, false_or]
    refine ⟨fun h => ⟨?_, by linarith⟩, fun h => by linarith [h.2]⟩
    by_cases hz : (large x).card = 0
    · rw [big, hz, Finset.card_eq_zero.mp hz]
      simp [cap]
    · linarith [cap_succ _ hz]
  · simp [hy, le_of_not_gt hy]

lemma append_mem_iff (x : V n) (y : ℝ) : append x y ∈ T (n+1) ↔
    x ∈ T n ∧ 0 ≤ y ∧ y < top - total x ∧ y ≤ maxCap x := by
  have ht : top ≤ 1 := by norm_num [top]
  constructor
  · intro h
    obtain ⟨hx,hy,_⟩ := append_T_bounds h
    have hx' := (box_iff x).1 hx
    have hs : 0 ≤ total x := Finset.sum_nonneg (fun i _ => (hx' i).1)
    have ht' := h.2.1.2
    rw [total_append] at ht'
    obtain ⟨hc,hz⟩ := (big_append_iff x y).mp h.2.2
    exact ⟨⟨hx',⟨hs,by linarith [hy.1]⟩,hc⟩,hy.1,by linarith,hz⟩
  · rintro ⟨h,hy,hu,hz⟩
    refine ⟨?_, ?_, (big_append_iff x y).mpr ⟨h.2.2,hz⟩⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [append_last]; exact ⟨hy,by linarith [h.2.1.1]⟩
      | cast i => rw [append_castSucc]; exact h.1 i
    · rw [total_append]
      exact ⟨add_nonneg h.2.1.1 hy,by linarith⟩

lemma marginal_integral (P : V (n+1) → ℝ) (x : V n) :
    (∫ y, trunc P (append x y)) =
    (T n).indicator (fun z => ∫ y in Icc 0 (width z), P (append z y)) x := by
  classical
  by_cases hx : x ∈ T n
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
    have ha : ∀ᵐ y : ℝ, y ≠ top - total x := by
      rw [ae_iff]
      simp
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    have hy' : y < top - total x ↔ y ≤ top - total x := ⟨le_of_lt,fun h => lt_of_le_of_ne h hy⟩
    simp only [trunc, indicator_apply, append_mem_iff, hx, true_and,
      mem_Icc, width, le_min_iff, hy']
  · rw [indicator_of_notMem hx]
    simp [trunc, append_mem_iff, hx]

def Q (P : V (n+1) → ℝ) (x : V n) := ∫ y in Icc 0 (width x), P (append x y)
def M (P : V (n+1) → ℝ) := ∫ x in B n ∩ T n, (Q P x)^2
theorem J_trunc {P : V (n+1) → ℝ} (hp : Continuous P) :
    J (trunc P) = M P := by
  rw [J_eq_Jsq hp, Jsq, M, ← setIntegral_indicator T_meas]
  apply integral_congr_ae
  filter_upwards with x
  rw [marginal_integral]
  classical
  by_cases hx : x ∈ T n <;> simp [hx, Q]

end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open Set
variable {n : ℕ}
private def flatten (s t : Finset (Fin n)) (h : Disjoint s t) :
    ((↥s ⊕ ↥t) ⊕ ↥((s ∪ t)ᶜ : Finset (Fin n))) ≃ Fin n := by
  let q := ((s : Set (Fin n)) ∪ (t : Set (Fin n)))
  let a : (↥s ⊕ ↥t) ≃ ↥q := (Equiv.Set.union (Finset.disjoint_coe.mpr h)).symm
  let c : ↥((s ∪ t)ᶜ : Finset (Fin n)) ≃ ↥(qᶜ) := Equiv.cast (congrArg (fun z : Set (Fin n) => ↥z)
    (show ↑((s ∪ t)ᶜ : Finset (Fin n)) = qᶜ by rw [Finset.coe_compl, Finset.coe_union]))
  exact (a.sumCongr c).trans (Equiv.Set.sumCompl q)
private lemma flatL {s t : Finset (Fin n)} (h : Disjoint s t) (i : s) :
    flatten s t h (.inl (.inl i)) = i.val := by
  let H := Finset.disjoint_coe.mpr h
  let j : ↥((s : Set (Fin n)) ∪ (t : Set (Fin n))) := ⟨i.val,Or.inl i.property⟩
  have he : (Equiv.Set.union H).symm (.inl i) = j :=
    (Equiv.symm_apply_eq _).mpr (Equiv.Set.union_apply_left H (a:=j) i.property).symm
  simp only [flatten, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, he,
    Equiv.Set.sumCompl_apply_inl]
  rfl
private lemma flatR {s t : Finset (Fin n)} (h : Disjoint s t) (i : t) :
    flatten s t h (.inl (.inr i)) = i.val := by
  let H := Finset.disjoint_coe.mpr h
  let j : ↥((s : Set (Fin n)) ∪ (t : Set (Fin n))) := ⟨i.val,Or.inr i.property⟩
  have he : (Equiv.Set.union H).symm (.inr i) = j :=
    (Equiv.symm_apply_eq _).mpr (Equiv.Set.union_apply_right H (a:=j) i.property).symm
  simp only [flatten, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, he,
    Equiv.Set.sumCompl_apply_inl]
  rfl
private lemma map_eq {s t : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (e : ↥s ≃ ↥t) (h : ∀ i : s, σ i.val = (e i).val) :
    s.map σ.toEmbedding = t := by
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change σ j ∈ t
    rw [show σ j = _ from h ⟨j,hj⟩]
    exact (e _).property
  · intro hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact ⟨j.val,j.property,(h j).trans (congrArg Subtype.val hj)⟩
lemma same_card_relabel {s t s' t' : Finset (Fin n)} (h : Disjoint s t) (h' : Disjoint s' t')
    (hs : s.card = s'.card) (ht : t.card = t'.card) :
    ∃ σ : Equiv.Perm (Fin n), s.map σ.toEmbedding = s' ∧ t.map σ.toEmbedding = t' := by
  have hc : ((s ∪ t)ᶜ : Finset (Fin n)).card = ((s' ∪ t')ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint h,
      Finset.card_union_of_disjoint h',hs,ht]
  let e := ((Finset.equivOfCardEq hs).sumCongr (Finset.equivOfCardEq ht)).sumCongr
    (Finset.equivOfCardEq hc)
  let σ := (flatten s t h).symm.trans (e.trans (flatten s' t' h'))
  refine ⟨σ,map_eq (Finset.equivOfCardEq hs) ?_, map_eq (Finset.equivOfCardEq ht) ?_⟩
  · intro i
    have hi := congrArg σ (flatL h i)
    rw [← hi]
    simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact flatL h' _
  · intro i
    have hi := congrArg σ (flatR h i)
    rw [← hi]
    simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact flatR h' _

end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open Set
variable {n : ℕ}

/-- The entry k encodes the strictly positive exponent k+1. -/
def mono : List ℕ → ℕ → V n → ℝ
  | [], _, _ => 1
  | e::es, i, x => if h : i < n then x ⟨i,h⟩ ^ (e+1) * mono es (i+1) x else 0

def repeats (a : List ℕ) := ∏ j ∈ a.toFinset, (a.count j).factorial
def symm (a : List ℕ) (x : V n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), mono a 0 (x ∘ σ)) /
  (((n-a.length).factorial : ℝ) * repeats a)

lemma symm_nil (x : V n) : symm [] x = 1 := by
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  simp [symm, mono, repeats, Fintype.card_perm, hp.ne']
lemma symm_zero (e : ℕ) (es : List ℕ) :
    symm (e::es) (0 : V n) = 0 := by
  simp [symm, mono]
lemma symm_perm (a : List ℕ) (σ : Equiv.Perm (Fin n)) (x : V n) :
    symm a (x ∘ σ) = symm a x := by
  unfold symm
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => mono a 0 (x ∘ τ))
lemma mono_cont (a : List ℕ) (i : ℕ) : Continuous (mono (n:=n) a i) := by
  induction a generalizing i with
  | nil => exact continuous_const
  | cons e es ih =>
    by_cases h : i<n
    · simp only [show mono (n:=n) (e::es) i =
        fun x => x ⟨i,h⟩ ^ (e+1) * mono es (i+1) x by ext; simp [mono,h]]
      exact ((continuous_apply _).pow _).mul (ih _)
    · have hm : mono (n:=n) (e::es) i = fun _ => 0 := by ext; simp [mono,h]
      rw [hm]
      exact continuous_const
lemma symm_cont (a : List ℕ) : Continuous (symm (n:=n) a) := by
  unfold symm
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun σ _ => (mono_cont a 0).comp
    (show Continuous (fun x : V n => x ∘ σ) from continuous_pi (fun i => continuous_apply (σ i))))

structure Term where
  pow : ℕ
  shape : List ℕ
  coeff : ℤ

def ev (t : Term) (x : V n) : ℝ :=
  (t.coeff : ℝ) * (1325 - 5000 * total x) ^ t.pow * symm t.shape (fun i => 5000 * x i)
def ev0 (t : Term) : ℤ := if t.shape = [] then t.coeff * 1325 ^ t.pow else 0
def poly (p : List Term) (x : V n) : ℝ := (p.map (fun t => ev t x)).sum
def poly0 (p : List Term) : ℤ := (p.map ev0).sum
def blocks (ps : List (List Term)) (x : V n) : ℝ := (ps.map (fun p => poly p x)).sum
def blocks0 (ps : List (List Term)) : ℤ := (ps.map poly0).sum

lemma ev_cont (t : Term) : Continuous (ev (n:=n) t) := by
  apply Continuous.mul
  · exact continuous_const.mul ((continuous_const.sub (continuous_const.mul total_cont)).pow _)
  · exact (symm_cont t.shape).comp
      (show Continuous (fun x : V n => fun i => 5000 * x i) by fun_prop)
lemma ev_perm (t : Term) (σ : Equiv.Perm (Fin n)) (x : V n) : ev t (x ∘ σ) = ev t x := by
  have hs : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  unfold ev
  rw [hs]
  exact congrArg (_ * ·) (symm_perm t.shape σ (fun i => 5000 * x i))
lemma ev_zero (t : Term) : ev t (0 : V n) = (ev0 t : ℝ) := by
  have hz : (fun i => 5000 * (0 : V n) i) = (0 : V n) := by ext; simp
  unfold ev ev0
  rw [hz]
  cases hh : t.shape with
  | nil => simp [total,symm_nil]
  | cons e es => simp [symm_zero]

lemma poly_cont (p : List Term) : Continuous (poly (n:=n) p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih => exact (ev_cont t).add ih
lemma poly_perm (p : List Term) (σ : Equiv.Perm (Fin n)) (x : V n) :
    poly p (x ∘ σ) = poly p x := by simp [poly, ev_perm]
lemma poly_zero (p : List Term) : poly p (0 : V n) = (poly0 p : ℝ) := by
  induction p with
  | nil => simp [poly,poly0]
  | cons t p ih =>
    change ev t (0 : V n) + poly p 0 = ((ev0 t + poly0 p : ℤ) : ℝ)
    rw [ev_zero,ih,Int.cast_add]
lemma blocks_cont (ps : List (List Term)) : Continuous (blocks (n:=n) ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih => exact (poly_cont p).add ih
lemma blocks_perm (ps : List (List Term)) (σ : Equiv.Perm (Fin n)) (x : V n) :
    blocks ps (x ∘ σ) = blocks ps x := by simp [blocks, poly_perm]
lemma blocks_zero (ps : List (List Term)) : blocks ps (0 : V n) = (blocks0 ps : ℝ) := by
  induction ps with
  | nil => simp [blocks,blocks0]
  | cons p ps ih =>
    change poly p (0 : V n) + blocks ps 0 = ((poly0 p + blocks0 ps : ℤ) : ℝ)
    rw [poly_zero,ih,Int.cast_add]



end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set Filter Topology
variable {n : ℕ}

theorem I_pos {P : V n → ℝ} (hp : Continuous P) (h0 : P 0 ≠ 0) : 0 < I P := by
  let U : Set (V n) := {x | P x ≠ 0} ∩ {x | total x < top}
  have hu : IsOpen U := (isOpen_ne_fun hp continuous_const).inter
    (isOpen_lt total_cont continuous_const)
  have hU : (0 : V n) ∈ U := ⟨h0, by simp [total,top]⟩
  let C : ℝ → V n := fun y _ => y
  have hc : Continuous C := by unfold C; fun_prop
  have he : ∀ᶠ y in 𝓝[>] (0:ℝ), C y ∈ U ∧ y ∈ Ioo 0 gap := by
    have h1 : ∀ᶠ y in 𝓝[>] (0:ℝ), C y ∈ U :=
      mem_nhdsWithin_of_mem_nhds ((hu.preimage hc).mem_nhds hU)
    have h2 : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
    have h3 : ∀ᶠ y in 𝓝[>] (0:ℝ), y < gap :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (show (0:ℝ) < gap by norm_num [gap]))
    exact h1.and (h2.and h3)
  obtain ⟨y,hy,hg⟩ := he.exists
  let W := U ∩ ⋂ i : Fin n, {x : V n | x i ∈ Ioo 0 gap}
  have hw : IsOpen W := hu.inter (isOpen_iInter_of_finite
    (fun i => isOpen_Ioo.preimage (continuous_apply i)))
  have hW : W.Nonempty := ⟨C y,hy,mem_iInter.mpr (fun _ => hg)⟩
  have hint : IntegrableOn (fun x => P x ^ 2) (T n) volume :=
    ((hp.pow 2).continuousOn.integrableOn_compact
      (show IsCompact (box n) from isCompact_Icc)).mono_set T_sub_box
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall
    (fun x => sq_nonneg (P x))) hint).mpr
  apply (hw.measure_pos volume hW).trans_le
  apply measure_mono
  rintro x ⟨⟨hpx,htx⟩,hx⟩
  have hh : ∀ i, x i ∈ Ioo 0 gap := mem_iInter.mp hx
  have hz : large x = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    (not_lt_of_ge (hh i).2.le) (Finset.mem_filter.mp hi).2
  exact ⟨pow_ne_zero _ hpx,fun i => ⟨(hh i).1.le,(hh i).2.le.trans (by norm_num [gap])⟩,
    ⟨Finset.sum_nonneg (fun i _ => (hh i).1.le),htx⟩, by simp [big,hz,cap]⟩


end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open Set MeasureTheory
abbrev FinMask212 (n : ℕ) := Finset (Fin n)
variable {n : ℕ}
def mass (s : FinMask212 n) (x : V n) := ∑ i ∈ s, x i
def stratum (D : Set (V n)) (s : FinMask212 n) : Set (V n) :=
  {x | x ∈ D ∧ x ∈ box n ∧ total x ∈ Ico 0 top ∧ s ⊆ large x ∧ mass s x ≤ cap s.card}
def strata (D : Set (V n)) (s t : FinMask212 n) : Set (V n) :=
  {x | x ∈ stratum D s ∧ t ⊆ large x}
def moment (D : Set (V n)) (F : FinMask212 n → V n → ℝ) (s t : FinMask212 n) : ℝ :=
  ∫ x in strata D s t, F s x
def signed (D : Set (V n)) (F : FinMask212 n → V n → ℝ) : ℝ :=
  ∑ s : FinMask212 n, ∑ t ∈ sᶜ.powerset, (-1 : ℝ)^t.card * moment D F s t

lemma mass_cont (s : FinMask212 n) : Continuous (mass s) := by unfold mass; fun_prop
lemma large_subset_meas (s : FinMask212 n) : MeasurableSet {x : V n | s ⊆ large x} := by
  have h : {x : V n | s ⊆ large x} =
      ⋂ i : s, {x : V n | gap < x i.val} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,large,Finset.subset_iff,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h i => h i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i.val)
lemma strata_meas {D : Set (V n)} (hd : MeasurableSet D) (s t : FinMask212 n) :
    MeasurableSet (strata D s t) := by
  have hs : MeasurableSet (stratum D s) :=
    hd.inter (measurableSet_Icc.inter ((total_cont.measurable measurableSet_Ico).inter
      ((large_subset_meas s).inter (measurableSet_le (mass_cont s).measurable measurable_const))))
  exact hs.inter (large_subset_meas t)

lemma alt_powerset (s : FinMask212 n) :
    (∑ t ∈ s.powerset, (-1 : ℝ)^t.card) = if s = ∅ then 1 else 0 := by
  have h := congrArg (fun r : ℤ => (r : ℝ))
    (Finset.sum_powerset_neg_one_pow_card (x:=s))
  simpa using h
lemma signed_row (D : Set (V n)) (F : FinMask212 n → V n → ℝ) (x : V n) (s : FinMask212 n) :
    (∑ t ∈ sᶜ.powerset, (-1 : ℝ)^t.card * (strata D s t).indicator (F s) x) =
      if s = large x then (D ∩ T n).indicator (fun z => F (large z) z) x else 0 := by
  classical
  have hf : sᶜ.powerset.filter (fun t => t ⊆ large x) = (large x \ s).powerset := by
    ext t
    rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powerset]
    constructor
    · rintro ⟨h₁,h₂⟩ i hi
      exact Finset.mem_sdiff.mpr ⟨h₂ hi, Finset.mem_compl.mp (h₁ hi)⟩
    · intro h
      exact ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (h hi)).2,
        fun i hi => (Finset.mem_sdiff.mp (h hi)).1⟩
  have hc : ∀ t : FinMask212 n,
      (-1 : ℝ)^t.card * (strata D s t).indicator (F s) x =
      if t ⊆ large x then (-1 : ℝ)^t.card * (stratum D s).indicator (F s) x else 0 := by
    intro t
    by_cases ht : t ⊆ large x <;> simp [strata,indicator_apply,ht]
  simp_rw [hc]
  rw [← Finset.sum_filter, hf, ← Finset.sum_mul, alt_powerset]
  simp only [Finset.sdiff_eq_empty_iff_subset]
  by_cases h : s = large x
  · subst s
    have he : x ∈ stratum D (large x) ↔ x ∈ D ∩ T n := by
      simp only [stratum,T,box_iff,mass,big,mem_ofPred_eq,mem_inter_iff,Finset.Subset.refl,true_and]
    simp [indicator_apply,he]
  · rw [ite_eq_right h]
    by_cases hs : large x ⊆ s
    · have hx : x ∉ stratum D s := fun hx => h (Finset.Subset.antisymm hx.2.2.2.1 hs)
      rw [indicator_of_notMem hx,mul_zero]
    · simp [hs]
lemma signed_point (D : Set (V n)) (F : FinMask212 n → V n → ℝ) (x : V n) :
    (∑ s : FinMask212 n, ∑ t ∈ sᶜ.powerset,
      (-1 : ℝ)^t.card * (strata D s t).indicator (F s) x) =
      (D ∩ T n).indicator (fun z => F (large z) z) x := by
  simp_rw [signed_row]
  simp
theorem signed_eq {D : Set (V n)} (hd : MeasurableSet D)
    {F : FinMask212 n → V n → ℝ} (hf : ∀ s, Continuous (F s)) :
    (∫ x in D ∩ T n, F (large x) x) = signed D F := by
  let G := fun (s t : FinMask212 n) (x : V n) => (-1 : ℝ)^t.card * (strata D s t).indicator (F s) x
  have hg (s t : FinMask212 n) : Integrable (G s t) volume := by
    apply Integrable.const_mul
    apply (integrable_indicator_iff (strata_meas hd s t)).mpr
    exact ((hf s).continuousOn.integrableOn_compact
      (show IsCompact (box n) from isCompact_Icc)).mono_set (fun _ h => h.1.2.1)
  rw [← integral_indicator (hd.inter T_meas)]
  calc
    _ = ∫ x, ∑ s : FinMask212 n, ∑ t ∈ sᶜ.powerset, G s t x :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => (signed_point D F x).symm))
    _ = signed D F := by
      rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hg s t))]
      apply Finset.sum_congr rfl
      intro s _
      rw [integral_finsetSum _ (fun t _ => hg s t)]
      apply Finset.sum_congr rfl
      intro t _
      rw [show G s t = fun x => (-1 : ℝ)^t.card * (strata D s t).indicator (F s) x from rfl,
        integral_const_mul, integral_indicator (strata_meas hd s t)]
      rfl

def wS (s : FinMask212 n) (x : V n) := min (top-total x) (max gap (cap (s.card+1) - mass s x))
def qS (P : V (n+1) → ℝ) (s : FinMask212 n) (x : V n) :=
  ∫ y in (0 : ℝ)..wS s x, P (append x y)
lemma qS_cont {P : V (n+1) → ℝ} (hp : Continuous P) (s : FinMask212 n) : Continuous (qS P s) := by
  have hw : Continuous (wS s) := (continuous_const.sub total_cont).min
    (continuous_const.max (continuous_const.sub (mass_cont s)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x y => P (append x y)) (hp.comp (continuous_append continuous_fst continuous_snd)) hw
lemma qS_eq (P : V (n+1) → ℝ) {x : V n} (hx : x ∈ T n) : qS P (large x) x = Q P x := by
  have h : 0 ≤ wS (large x) x := le_min (sub_nonneg.mpr hx.2.1.2.le)
    (le_max_of_le_left (by norm_num [gap]))
  rw [qS, intervalIntegral.integral_of_le h, Q, integral_Icc_eq_integral_Ioc]
  rfl
theorem I_signed {P : V n → ℝ} (hp : Continuous P) :
    I P = signed univ (fun _ x => P x ^ 2) := by
  rw [← signed_eq (F:=fun _ x => P x ^ 2) MeasurableSet.univ (fun _ => hp.pow 2), univ_inter]
  rfl
theorem M_signed {P : V (n+1) → ℝ} (hp : Continuous P) :
    M P = signed (B n) (fun s x => qS P s x ^ 2) := by
  rw [← signed_eq (F:=fun s x => qS P s x ^ 2) B_meas (fun s => (qS_cont hp s).pow 2)]
  apply setIntegral_congr_fun (B_meas.inter T_meas)
  intro x hx
  simp only [qS_eq P hx.2]


end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open Set MeasureTheory

theorem solve {P : V (44+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (44+1)), ∀ x, P (x ∘ σ) = P x)
    (hi : 0 < I P) (hj : I P < 45 * M P) : (by
  classical
  exact
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let large (k : ℕ) (t : Fin k → ℝ) : Finset (Fin k) :=
      {i ∈ Finset.univ | δ < t i}
    let stratum (k : ℕ) (j : Fin n) : Set (Fin k → ℝ) :=
      {t | (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i, t i) ∈ Set.Ico (A j.castSucc + ε) (A j.succ + ε) ∧
        ∑ i ∈ large k t, t i ≤ B j (large k t).card}
    let T (k : ℕ) : Set (Fin k → ℝ) :=
      ⋃ j : Fin n, stratum k j
    let Iint (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
      ∫ t in T k, F t ^ 2
    let Jregion (m : ℕ) (j j' : Fin n) : Set ((Fin m → ℝ) × ℝ × ℝ) :=
      {q | (∑ i, q.1 i) ≤ max (A j.succ - ε) (A j'.succ - ε) ∧
        (∑ i, q.1 i) + q.2.1 ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε) ∧
        (∑ i, q.1 i) + q.2.2 ∈ Set.Icc (A j'.castSucc + ε) (A j'.succ + ε)}
    let Jint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n,
        ∫ q in Jregion m j j', F (Fin.snoc q.1 q.2.1) * F (Fin.snoc q.1 q.2.2)
    let Kregion (m : ℕ) (j j' : Fin n) : Set (Fin (m + 1) → ℝ) :=
      {t | max (A j.succ - ε) (A j'.succ - ε) < ∑ i, Fin.init t i ∧
        (∑ i, t i) ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε)}
    let Kint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n, ∫ t in Kregion m j j', F t ^ 2
    ∃ F : (Fin (44 + 1) → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (44 + 1))) (t : Fin (44 + 1) → ℝ), F (t ∘ σ) = F t) ∧
      MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (T (44 + 1))) ∧
      (∀ t, t ∉ T (44 + 1) → F t = 0) ∧
      0 < Iint (44 + 1) F ∧
      Iint (44 + 1) F < (44 + 1 : ℝ) * (1 - 0) * Jint 44 F - (44 + 1 : ℝ) * 0 * Kint 44 F) := by
  classical
  have hu {α : Type} (s : Fin 1 → Set α) : (⋃ i, s i) = s 0 := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => (Subsingleton.elim i (0:Fin 1)) ▸ h, fun h => ⟨0,h⟩⟩
  simp only [hu, Fin.sum_univ_one,
    Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Nat.zero_add, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, sub_add_cancel, max_self, mul_one, mul_zero, sub_zero]
  rw [show (53 / 200 : ℝ) - 1 / 125 - 1 / 125 = marginal by norm_num [marginal]]
  refine ⟨trunc P, trunc_perm hs, trunc_mem hp, trunc_zero P, ?_, ?_⟩
  · change 0 < I (trunc P)
    rwa [I_trunc]
  · change I (trunc P) < (44+1 : ℝ) * J (trunc P)
    rw [I_trunc, J_trunc hp, show (44+1 : ℝ) = 45 by norm_num]
    exact hj


end Bgp212
end
end

section
/-! The 14 outer strata for the frozen certificate. Each integral selects the
first k coordinates as the large ones. The binomial factor counts their placements. -/
noncomputable section
namespace SubP
open MeasureTheory Set Bgp212
variable {n : ℕ}

lemma large_eq {D : Set (V n)} {s : Finset (Fin n)} {x : V n} (h : x ∈ slice gap D s) :
    large x = s := by
  ext i
  simp only [large, Finset.mem_filter, Finset.mem_univ, true_and, h.2 i]

lemma card_bound {x : V n} (hx : x ∈ T n) : (large x).card < 14 := by
  by_contra! h
  have hbig : ((large x).card : ℝ) * gap ≤ big x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, big]
    apply Finset.sum_le_sum
    intro i hi
    exact le_of_lt (Finset.mem_filter.mp hi).2
  have hc : cap (large x).card = 1081 / 5000 := by
    unfold cap
    split_ifs <;> first | rfl | omega
  have h14 : (14 : ℝ) ≤ (large x).card := by exact_mod_cast h
  have hb := hx.2.2
  rw [hc] at hb
  unfold gap at hbig
  linarith

lemma sum_by_14 (hn : 13 ≤ n) {D : Set (V n)} (hd : MeasurableSet D) (hsub : D ⊆ T n)
    (hD : ∀ σ : Equiv.Perm (Fin n), ∀ x : V n, x ∘ σ ∈ D ↔ x ∈ D)
    {f : V n → ℝ} (hf : ∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x)
    (hi : IntegrableOn f D) :
    ∫ x in D, f x = ∑ k ∈ Finset.range 14,
      (n.choose k : ℝ) * ∫ x in slice gap D (first n k), f x := by
  rw [integral_by_count gap hd hD hf hi]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k hkn hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hkn)
  have hempty : slice gap D (first n k) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hb := card_bound (hsub hx.1)
    rw [large_eq hx, first_card hk'] at hb
    exact hk (Finset.mem_range.mpr hb)
  simp [hempty]

theorem I_by_14 (hn : 13 ≤ n) {P : V n → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin n), ∀ x, P (x ∘ σ) = P x) :
    I P = ∑ k ∈ Finset.range 14, (n.choose k : ℝ) *
      ∫ x in slice gap (T n) (first n k), P x ^ 2 := by
  refine sum_by_14 hn T_meas (Set.Subset.rfl) T_perm (f:=fun x => P x ^ 2)
    (fun σ x => by simp only [hs]) ?_
  exact ((hp.pow 2).continuousOn.integrableOn_compact
    (show IsCompact (box n) from isCompact_Icc)).mono_set T_sub_box

lemma Q_perm {P : V (n+1) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (x : V n) : Q P (x ∘ σ) = Q P x := by
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  have hb : big (x ∘ σ) = big x := by
    rw [big_sum, big_sum]
    exact Equiv.sum_comp σ (fun i => if gap < x i then x i else 0)
  have hc : (large (x ∘ σ)).card = (large x).card := by
    rw [card_sum, card_sum]
    exact Equiv.sum_comp σ (fun i => if gap < x i then (1 : ℕ) else 0)
  simp only [Q, width, maxCap, ht, hb, hc, Bgp212.append, snoc_precomp, hs]

lemma Q_sq_integrable {P : V (n+1) → ℝ} (hp : Continuous P) :
    IntegrableOn (fun x => Q P x ^ 2) (B n ∩ T n) := by
  classical
  let f := fun q : V n × ℝ × ℝ => P (Bgp212.append q.1 q.2.1) * P (Bgp212.append q.1 q.2.2)
  have hf : Continuous f :=
    (hp.comp (continuous_append continuous_fst (continuous_fst.comp continuous_snd))).mul
      (hp.comp (continuous_append continuous_fst (continuous_snd.comp continuous_snd)))
  have hk : IsCompact (box n ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hg : Integrable ((active n).indicator f)
      ((volume : Measure (V n)).prod (volume : Measure (ℝ × ℝ))) :=
    (integrable_indicator_iff active_meas).mpr
      ((hf.continuousOn.integrableOn_compact hk).mono_set active_bound)
  refine hg.integral_prod_left.integrableOn.congr_fun ?_ (B_meas.inter T_meas)
  intro x hx
  have hm : (∫ y, trunc P (Bgp212.append x y)) = Q P x := by
    rw [marginal_integral, indicator_of_mem hx.2]
    rfl
  change (∫ z : ℝ × ℝ, (active n).indicator f (x,z)) = Q P x ^ 2
  rw [← hm, sq, ← integral_prod_mul (μ:=volume) (ν:=volume)]
  apply integral_congr_ae
  filter_upwards with z
  have hx' : x ∈ B n := hx.1
  simp only [active, f, trunc, indicator_apply, mem_ofPred_eq, hx', true_and]
  split_ifs <;> simp_all only [and_true, and_false, not_true_eq_false,
    not_false_eq_true, zero_mul, mul_zero]

theorem M_by_14 (hn : 13 ≤ n) {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    M P = ∑ k ∈ Finset.range 14, (n.choose k : ℝ) *
      ∫ x in slice gap (B n ∩ T n) (first n k), Q P x ^ 2 := by
  refine sum_by_14 hn (B_meas.inter T_meas) inter_subset_right ?_
    (f:=fun x => Q P x ^ 2) (fun σ x => by simp only [Q_perm hs]) (Q_sq_integrable hp)
  intro σ x
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  simp only [mem_inter_iff, B, mem_ofPred_eq, ht, T_perm]

theorem J_by_14 (hn : 13 ≤ n) {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    J (trunc P) = ∑ k ∈ Finset.range 14, (n.choose k : ℝ) *
      ∫ x in slice gap (B n ∩ T n) (first n k), Q P x ^ 2 := by
  rw [J_trunc hp, M_by_14 hn hp hs]




end SubP
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

def liftMap (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun j => (σ j).castSucc) i
def liftPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := liftMap σ
  invFun := liftMap σ.symm
  left_inv i := by cases i using Fin.lastCases <;> simp [liftMap]
  right_inv i := by cases i using Fin.lastCases <;> simp [liftMap]
lemma append_comp (x : V n) (y : ℝ) (σ : Equiv.Perm (Fin n)) :
    append (x ∘ σ) y = append x y ∘ liftPerm σ := by
  ext i
  cases i using Fin.lastCases <;> simp [liftPerm,liftMap]
lemma mass_comp (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) (x : V n) :
    mass s (x ∘ σ) = mass (s.map σ.toEmbedding) x := by
  rw [mass, mass, Finset.sum_map]
  rfl
lemma qS_comp {P : V (n+1) → ℝ} (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) (x : V n) :
    qS P s (x ∘ σ) = qS P (s.map σ.toEmbedding) x := by
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  simp only [qS,wS,mass_comp,ht,Finset.card_map,append_comp,hs]
lemma large_comp (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) (x : V n) :
    s ⊆ large (x ∘ σ) ↔ s.map σ.toEmbedding ⊆ large x := by
  constructor
  · rintro h i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (h hj)).2⟩
  · intro h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (h (Finset.mem_map.mpr ⟨i,hi,rfl⟩))).2⟩

def InvD (D : Set (V n)) := ∀ σ : Equiv.Perm (Fin n), ∀ x, x ∘ σ ∈ D ↔ x ∈ D
def InvF (F : FinMask212 n → V n → ℝ) := ∀ σ : Equiv.Perm (Fin n), ∀ s x,
  F s (x ∘ σ) = F (s.map σ.toEmbedding) x
lemma strata_comp {D : Set (V n)} (hd : InvD D) (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) (x : V n) :
    x ∘ σ ∈ strata D s t ↔ x ∈ strata D (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  have hb : x ∘ σ ∈ box n ↔ x ∈ box n := by
    rw [box_iff,box_iff]
    exact σ.forall_congr_right (q:=fun i => x i ∈ Icc (0 : ℝ) 1)
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  simp only [strata,stratum,mem_ofPred_eq,hd σ x,hb,ht,mass_comp,large_comp,Finset.card_map]
lemma moment_comp {D : Set (V n)} (hd : InvD D) {F : FinMask212 n → V n → ℝ} (hf : InvF F)
    (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) :
    moment D F s t = moment D F (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he : ∀ x : V n, e x = x ∘ σ := by
    intro x
    ext i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    change e x (σ.symm j) = x (σ (σ.symm j))
    rw [σ.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => ℝ) σ.symm x j
  have hp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ σ.symm
  have hset : e ⁻¹' strata D s t = strata D (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
    ext x
    rw [mem_preimage,he,strata_comp hd]
  have h := hp.setIntegral_preimage_emb e.measurableEmbedding (F s) (strata D s t)
  rw [hset] at h
  simp only [he,hf σ s] at h
  exact h.symm
lemma moment_card {D : Set (V n)} (hd : InvD D) {F : FinMask212 n → V n → ℝ} (hf : InvF F)
    {s t s' t' : FinMask212 n} (h : Disjoint s t) (h' : Disjoint s' t')
    (hs : s.card = s'.card) (ht : t.card = t'.card) :
    moment D F s t = moment D F s' t' := by
  obtain ⟨σ,rfl,rfl⟩ := same_card_relabel h h' hs ht
  exact moment_comp hd hf σ s t

end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

-- The first block and its cardinality proof are adapted from SubP.JSlices.
def head (n k : ℕ) := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)
lemma head_card {k : ℕ} (hk : k ≤ n) : (head n k).card = k := by
  rcases hk.eq_or_lt with rfl|h
  · have hu : head k k = Finset.univ := by ext i; simp [head]
    simp [hu]
  · have hi : head n k = Finset.Iio (⟨k,h⟩ : Fin n) := by ext i; simp [head, Fin.lt_def]
    rw [hi, Fin.card_Iio]
def tail (n a b : ℕ) := head n (a+b) \ head n a
lemma head_subset (n a b : ℕ) : head n a ⊆ head n (a+b) := by
  intro i hi
  simp only [head, Finset.mem_filter,Finset.mem_univ,true_and] at *
  omega
lemma tail_card {a b : ℕ} (h : a+b ≤ n) : (tail n a b).card = b := by
  rw [tail, Finset.card_sdiff_of_subset (head_subset n a b), head_card h,
    head_card (show a ≤ n by omega)]
  omega
lemma head_disj (n a b : ℕ) : Disjoint (head n a) (tail n a b) :=
  Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
def item (D : Set (V n)) (F : FinMask212 n → V n → ℝ) (a b : ℕ) : ℝ :=
  moment D F (head n a) (tail n a b)
def mult (n a b : ℕ) : ℤ := ↑(n.choose a) * ↑((n-a).choose b) * (-1)^b
def grouped (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n-a+1), (mult n a b : ℝ)*f a b
def compact (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range 14, ∑ b ∈ Finset.range (17-a), (mult n a b : ℝ)*f a b

lemma signed_grouped {D : Set (V n)} (hd : InvD D) {F : FinMask212 n → V n → ℝ} (hf : InvF F) :
    signed D F = grouped n (item D F) := by
  let g := fun a b => (-1 : ℝ)^b * item D F a b
  let r := fun a => ∑ b ∈ Finset.range (n-a+1), ((n-a).choose b : ℝ) * g a b
  have hr (s : FinMask212 n) :
      (∑ t ∈ sᶜ.powerset, (-1 : ℝ)^t.card * moment D F s t) = r s.card := by
    calc
      _ = ∑ t ∈ sᶜ.powerset, g s.card t.card := by
        apply Finset.sum_congr rfl
        intro t ht
        have hd' : Disjoint s t :=
          Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp
            (Finset.mem_powerset.mp ht hj)) hi)
        have hab : s.card+t.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hd']
          simpa using Finset.card_le_univ (s ∪ t)
        exact congrArg (_ * ·) (moment_card hd hf hd' (head_disj n s.card t.card)
          (head_card (by omega)).symm (tail_card hab).symm)
      _ = r s.card := by
        rw [Finset.sum_powerset_apply_card (g s.card)]
        simp only [r,Finset.card_compl,Fintype.card_fin,nsmul_eq_mul]
  unfold signed
  simp_rw [hr]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card r, Finset.card_univ,Fintype.card_fin]
  unfold grouped
  apply Finset.sum_congr rfl
  intro a _
  rw [nsmul_eq_mul]
  unfold r
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold g mult
  push_cast
  ring

lemma mass_lb {x : V n} {s : FinMask212 n} (hs : s ⊆ large x) :
    (s.card : ℝ) * gap ≤ mass s x := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, mass]
  exact Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp (hs hi)).2.le)

lemma strata_bounds {D : Set (V n)} {x : V n} {s t : FinMask212 n}
    (hst : Disjoint s t) (hx : x ∈ strata D s t) :
    s.card < 14 ∧ s.card+t.card < 17 := by
  obtain ⟨⟨_,hb,ht,hs,hc⟩,hy⟩ := hx
  constructor
  · by_contra! hh
    have h14 : (14 : ℝ) ≤ s.card := by exact_mod_cast hh
    have hcap : cap s.card = 1081 / 5000 := by unfold cap; split_ifs <;> first | rfl | omega
    have hbig := mass_lb hs
    rw [hcap] at hc
    unfold gap at hbig
    linarith
  · by_contra! hh
    have h17 : (17 : ℝ) ≤ ((s ∪ t).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hst]; exact_mod_cast hh
    have hu := mass_lb (Finset.union_subset hs hy)
    have ht' : mass (s ∪ t) x ≤ total x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => ((box_iff x).mp hb i).1)
    have hlt := ht.2
    unfold top at hlt
    unfold gap at hu
    linarith

lemma item_zero (D : Set (V n)) (F : FinMask212 n → V n → ℝ) {a b : ℕ}
    (h : a+b ≤ n) (hz : 14 ≤ a ∨ 17 ≤ a+b) : item D F a b = 0 := by
  have hempty : strata D (head n a) (tail n a b) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have ht := strata_bounds (head_disj n a b) hx
    rw [head_card (by omega),tail_card h] at ht
    omega
  simp [item,moment,hempty]

theorem signed_compact (hn : 16 ≤ n) {D : Set (V n)} (hd : InvD D)
    {F : FinMask212 n → V n → ℝ} (hf : InvF F) :
    signed D F = compact n (item D F) := by
  rw [signed_grouped hd hf,grouped,compact]
  symm
  trans ∑ a ∈ Finset.range 14, ∑ b ∈ Finset.range (n-a+1),
    (mult n a b : ℝ) * item D F a b
  · apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_range] at ha
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro b hb hz
    simp only [Finset.mem_range] at hb hz
    rw [item_zero D F (by omega) (Or.inr (by omega)),mul_zero]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro a ha hz
    simp only [Finset.mem_range] at ha hz
    apply Finset.sum_eq_zero
    intro b hb
    simp only [Finset.mem_range] at hb
    rw [item_zero D F (by omega) (Or.inl (by omega)),mul_zero]

def cellI (P : V n → ℝ) := item univ (fun _ x => P x ^ 2)
def cellM (P : V (n+1) → ℝ) := item (B n) (fun s x => qS P s x ^ 2)
theorem I_compact (hn : 16 ≤ n) {P : V n → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin n), ∀ x, P (x ∘ σ) = P x) :
    I P = compact n (cellI P) := by
  rw [I_signed hp]
  exact signed_compact hn (fun _ _ => Iff.rfl) (fun σ _ x => congrArg (· ^ 2) (hs σ x))
theorem M_compact (hn : 16 ≤ n) {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    M P = compact n (cellM P) := by
  rw [M_signed hp]
  apply signed_compact hn
  · intro σ x
    have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
    simp only [B,mem_ofPred_eq,ht]
  · exact fun σ s x => congrArg (· ^ 2) (qS_comp hs σ s x)


end Bgp212
end
end
