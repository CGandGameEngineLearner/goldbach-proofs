import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity
import Conjectures.EdgePublic.TothAdditiveCorrelation
import Conjectures.EdgePublic.TothSpectralMultiplicity
import Conjectures.EdgePublic.TothPdInfiniteMultiplicityUnitaryModel.Part2

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Classical BigOperators RealInnerProductSpace

namespace TothUnitaryModel

def goodSet (S : ℕ → Set ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 2 ∩ ⋂ m : ℕ, ⋃ k : ℕ, {s | m ≤ k ∧ s ∈ S k}

lemma measurableSet_goodSet {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k)) :
    MeasurableSet (goodSet S) :=
  measurableSet_Icc.inter (MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun k => by
      by_cases h : m ≤ k
      · have heq : {s : ℝ | m ≤ k ∧ s ∈ S k} = S k := by ext s; simp [h]
        rw [heq]; exact hS k
      · have heq : {s : ℝ | m ≤ k ∧ s ∈ S k} = ∅ := by ext s; simp [h]
        rw [heq]; exact MeasurableSet.empty)

lemma mem_goodSet_iff {S : ℕ → Set ℝ} {s : ℝ} :
    s ∈ goodSet S ↔ s ∈ Set.Icc (0 : ℝ) 2 ∧ {k : ℕ | s ∈ S k}.Infinite := by
  constructor
  · rintro ⟨hI, hinf⟩
    refine ⟨hI, ?_⟩
    rw [Set.infinite_iff_exists_gt]
    intro m
    obtain ⟨k, hmk, hsk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hinf (m + 1))
    exact ⟨k, hsk, by omega⟩
  · rintro ⟨hI, hinf⟩
    refine ⟨hI, Set.mem_iInter.mpr fun m => ?_⟩
    obtain ⟨k, hsk, hmk⟩ := (Set.infinite_iff_exists_gt.mp hinf) m
    exact Set.mem_iUnion.mpr ⟨k, by omega, hsk⟩

def idxOf (S : ℕ → Set ℝ) (s : ℝ) (n : ℕ) : ℕ :=
  Nat.nth (fun k => s ∈ S k) n

lemma idxOf_eq_iff {S : ℕ → Set ℝ} {s : ℝ} (hs : {k : ℕ | s ∈ S k}.Infinite) (n m : ℕ) :
    idxOf S s n = m ↔ s ∈ S m ∧ (∑ k ∈ Finset.range m, if s ∈ S k then 1 else 0) = n := by
  unfold idxOf
  have hcount : Nat.count (fun k => s ∈ S k) m = ∑ k ∈ Finset.range m, if s ∈ S k then 1 else 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hcount]
  constructor
  · intro heq
    subst heq
    exact ⟨Nat.nth_mem_of_infinite hs n, Nat.count_nth_of_infinite hs n⟩
  · rintro ⟨hsm, hcnt⟩
    rw [← hcnt]
    exact Nat.nth_count hsm

lemma measurableSet_idxOf_eq {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k)) (n m : ℕ) :
    MeasurableSet (goodSet S ∩ {s | idxOf S s n = m}) := by
  have heq : goodSet S ∩ {s | idxOf S s n = m} =
      goodSet S ∩ (S m ∩ {s | (∑ k ∈ Finset.range m, if s ∈ S k then (1 : ℕ) else 0) = n}) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hi⟩; exact ⟨hg, (idxOf_eq_iff (mem_goodSet_iff.mp hg).2 n m).mp hi⟩
    · rintro ⟨hg, h⟩; exact ⟨hg, (idxOf_eq_iff (mem_goodSet_iff.mp hg).2 n m).mpr h⟩
  rw [heq]
  have hsum_m : Measurable (fun s : ℝ => ∑ k ∈ Finset.range m, if s ∈ S k then (1 : ℕ) else 0) :=
    Finset.measurable_sum _ fun k _ => Measurable.ite (hS k) measurable_const measurable_const
  exact (measurableSet_goodSet hS).inter ((hS m).inter (hsum_m (measurableSet_singleton n)))

lemma idxOf_bijective {S : ℕ → Set ℝ} {s : ℝ} (hs : {k : ℕ | s ∈ S k}.Infinite) :
    (∀ n, s ∈ S (idxOf S s n)) ∧
    Function.Injective (idxOf S s) ∧
    (∀ k, s ∈ S k → ∃ n, idxOf S s n = k) :=
  ⟨fun n => Nat.nth_mem_of_infinite hs n,
   Nat.nth_injective hs,
   fun k hsk => ⟨Nat.count (fun j => s ∈ S j) k, Nat.nth_count hsk⟩⟩

lemma measurable_prod_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α × ℕ → β} (hf : ∀ n : ℕ, Measurable fun a => f (a, n)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ n : ℕ, ((fun a => f (a, n)) ⁻¹' s) ×ˢ {n} := by
    ext ⟨a, n⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hf n hs).prod (measurableSet_singleton n)

lemma measurable_reindex {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (g : ℕ → ℝ → ℝ) (hg : ∀ k, Measurable (g k)) :
    Measurable (fun z : ℝ × ℕ => if z.1 ∈ goodSet S then g (idxOf S z.1 z.2) z.1 else 0) := by
  have hn : ∀ n : ℕ, Measurable (fun s : ℝ => if s ∈ goodSet S then g (idxOf S s n) s else 0) := by
    intro n
    have heq : (fun s : ℝ => if s ∈ goodSet S then g (idxOf S s n) s else 0) =
        fun s => ∑' m : ℕ, if s ∈ goodSet S ∩ {t | idxOf S t n = m} then g m s else 0 := by
      funext s
      by_cases hs : s ∈ goodSet S
      · rw [ite_eq_left hs, tsum_eq_single (idxOf S s n)]
        · rw [ite_eq_left ⟨hs, rfl⟩]
        · intro m hm; rw [ite_eq_right (fun h => hm h.2.symm)]
      · rw [ite_eq_right hs]
        simp [ite_eq_right (fun h : s ∈ goodSet S ∧ idxOf S s _ = _ => hs h.1)]
    rw [heq]
    refine Measurable.tsum fun m => Measurable.ite (measurableSet_idxOf_eq hS n m) (hg m) measurable_const
  exact measurable_prod_nat hn

lemma measurable_reindex_inv {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    {h : ℝ → ℕ → ℝ} (hh : Measurable fun z : ℝ × ℕ => h z.1 z.2) (k : ℕ) :
    Measurable (fun s : ℝ => if s ∈ goodSet S ∩ S k then h s (Nat.count (fun j => s ∈ S j) k) else 0) := by
  have heq : (fun s : ℝ => if s ∈ goodSet S ∩ S k then h s (Nat.count (fun j => s ∈ S j) k) else 0) =
      fun s => if s ∈ goodSet S ∩ S k then
        ∑' n : ℕ, if (∑ j ∈ Finset.range k, if s ∈ S j then (1 : ℕ) else 0) = n then h s n else 0
      else 0 := by
    funext s
    by_cases hs : s ∈ goodSet S ∩ S k
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hcount : Nat.count (fun j => s ∈ S j) k = ∑ j ∈ Finset.range k, if s ∈ S j then 1 else 0 := by
        rw [Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hcount, tsum_eq_single (∑ j ∈ Finset.range k, if s ∈ S j then 1 else 0)]
      · rw [ite_eq_left rfl]
      · intro n hn; rw [ite_eq_right (Ne.symm hn)]
    · rw [ite_eq_right hs, ite_eq_right hs]
  rw [heq]
  have hcnt_m : Measurable (fun s : ℝ => ∑ j ∈ Finset.range k, if s ∈ S j then (1 : ℕ) else 0) :=
    Finset.measurable_sum _ fun j _ => Measurable.ite (hS j) measurable_const measurable_const
  refine Measurable.ite ((measurableSet_goodSet hS).inter (hS k)) ?_ measurable_const
  refine Measurable.tsum fun n => ?_
  have hhn : Measurable (fun s : ℝ => h s n) := hh.comp (measurable_id.prodMk measurable_const)
  exact Measurable.ite (hcnt_m (measurableSet_singleton n)) hhn measurable_const

lemma reindex_tsum_sq_eq {S : ℕ → Set ℝ} {s : ℝ} (hs : s ∈ goodSet S)
    (g : ℕ → ℝ → ℝ) (hg_zero : ∀ k, s ∉ S k → g k s = 0) :
    (∑' n : ℕ, ENNReal.ofReal ((g (idxOf S s n) s) ^ 2)) =
    ∑' k : ℕ, ENNReal.ofReal ((g k s) ^ 2) := by
  have hinf := (mem_goodSet_iff.mp hs).2
  obtain ⟨hmem, hinj, hsurj⟩ := idxOf_bijective hinf
  let e : ℕ ≃ {k : ℕ | s ∈ S k} := Equiv.ofBijective (fun n => ⟨idxOf S s n, hmem n⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h),
     fun ⟨k, hk⟩ => by obtain ⟨n, hn⟩ := hsurj k hk; exact ⟨n, Subtype.ext hn⟩⟩
  calc ∑' n : ℕ, ENNReal.ofReal ((g (idxOf S s n) s) ^ 2)
      = ∑' k : {k : ℕ | s ∈ S k}, ENNReal.ofReal ((g k.1 s) ^ 2) :=
        e.tsum_eq (fun k : {k : ℕ | s ∈ S k} => ENNReal.ofReal ((g k.1 s) ^ 2))
    _ = ∑' k : ℕ, ENNReal.ofReal ((g k s) ^ 2) := by
        rw [tsum_subtype (s := {k : ℕ | s ∈ S k}) (f := fun k => ENNReal.ofReal ((g k s) ^ 2))]
        refine tsum_congr fun k => ?_
        by_cases hk : s ∈ S k
        · rw [Set.indicator_of_mem (show k ∈ {j : ℕ | s ∈ S j} from hk)]
        · rw [Set.indicator_of_notMem (show k ∉ {j : ℕ | s ∈ S j} from hk), hg_zero k hk]; simp

lemma reindex_inv_tsum_sq_eq {S : ℕ → Set ℝ} {s : ℝ} (hs : s ∈ goodSet S)
    (h : ℝ → ℕ → ℝ) :
    (∑' k : ℕ, ENNReal.ofReal (((if s ∈ goodSet S ∩ S k then h s (Nat.count (fun j => s ∈ S j) k) else 0)) ^ 2)) =
    ∑' n : ℕ, ENNReal.ofReal ((h s n) ^ 2) := by
  have hinf := (mem_goodSet_iff.mp hs).2
  let g : ℕ → ℝ → ℝ := fun k t => if t ∈ goodSet S ∩ S k then h t (Nat.count (fun j => t ∈ S j) k) else 0
  rw [← reindex_tsum_sq_eq hs g (fun k hk => by simp [g, hk])]
  refine tsum_congr fun n => ?_
  have hmem := (idxOf_bijective hinf).1 n
  have hcnt : Nat.count (fun j => s ∈ S j) (idxOf S s n) = n := Nat.count_nth_of_infinite hinf n
  simp [g, hs, hmem, hcnt]

lemma reindex_L2_norm_eq {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (hgood_ae : ∀ᵐ s ∂lam2, s ∈ goodSet S)
    (g : ℕ → ℝ → ℝ) (hg_m : ∀ k, Measurable (g k))
    (hg_zero : ∀ k s, s ∉ S k → g k s = 0)
    (hfin : (∑' k : ℕ, ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂lam2) ≠ ⊤) :
    let β : ℝ → ℕ → ℝ := fun s n => if s ∈ goodSet S then g (idxOf S s n) s else 0
    (∀ n, IntervalIntegrable (fun s => (β s n) ^ 2) volume 0 2) ∧
    Summable (fun n => ∫ s in (0 : ℝ)..2, (β s n) ^ 2) ∧
    (∑' n, ∫ s in (0 : ℝ)..2, (β s n) ^ 2) = ∑' k, ∫ s, (g k s) ^ 2 ∂lam2 := by
  intro β
  have hβ_m : ∀ n, Measurable (fun s => β s n) := fun n =>
    (measurable_reindex hS g hg_m).comp (measurable_id.prodMk measurable_const)
  have htonelli : (∑' n : ℕ, ∫⁻ s, ENNReal.ofReal ((β s n) ^ 2) ∂lam2) =
      ∑' k : ℕ, ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂lam2 := by
    rw [← lintegral_tsum (f := fun n s => ENNReal.ofReal ((β s n) ^ 2))
          (fun n => (ENNReal.measurable_ofReal.comp ((hβ_m n).pow_const 2)).aemeasurable),
      ← lintegral_tsum (f := fun k s => ENNReal.ofReal ((g k s) ^ 2))
          (fun k => (ENNReal.measurable_ofReal.comp ((hg_m k).pow_const 2)).aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood_ae] with s hs
    simp only [β, ite_eq_left hs]
    exact reindex_tsum_sq_eq hs g (fun k hk => hg_zero k s hk)
  have hlint_lt : ∀ n, ∫⁻ s, ENNReal.ofReal ((β s n) ^ 2) ∂lam2 < ⊤ := fun n =>
    lt_of_le_of_lt (le_tsum (f := fun n => ∫⁻ s, ENNReal.ofReal ((β s n) ^ 2) ∂lam2) n)
      (lt_top_iff_ne_top.mpr (htonelli.symm ▸ hfin))
  have hint_n : ∀ n, Integrable (fun s => (β s n) ^ 2) lam2 := fun n => by
    refine ⟨((hβ_m n).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa [Real.eNorm_of_nonneg (sq_nonneg _)] using hlint_lt n
  have hint_k : ∀ k, Integrable (fun s => (g k s) ^ 2) lam2 := fun k => by
    refine ⟨((hg_m k).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlt := lt_of_le_of_lt (le_tsum (f := fun k => ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂lam2) k)
      (lt_top_iff_ne_top.mpr hfin)
    simpa [Real.eNorm_of_nonneg (sq_nonneg _)] using hlt
  have hEq_n : ∀ n, ∫ s in (0 : ℝ)..2, (β s n) ^ 2 = (∫⁻ s, ENNReal.ofReal ((β s n) ^ 2) ∂lam2).toReal := fun n => by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((hβ_m n).pow_const 2).aestronglyMeasurable]
  have hEq_k : ∀ k, ∫ s, (g k s) ^ 2 ∂lam2 = (∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂lam2).toReal := fun k =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((hg_m k).pow_const 2).aestronglyMeasurable
  refine ⟨fun n => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      have hI : IntegrableOn (fun s => (β s n) ^ 2) (Set.Icc (0 : ℝ) 2) volume := hint_n n
      exact hI.mono_set Set.Ioc_subset_Icc_self, ?_, ?_⟩
  · simp_rw [hEq_n]
    exact ENNReal.summable_toReal (htonelli.symm ▸ hfin)
  · simp_rw [hEq_n, hEq_k]
    rw [← ENNReal.tsum_toReal_eq (fun n => (hlint_lt n).ne),
      ← ENNReal.tsum_toReal_eq (fun k => (lt_of_le_of_lt (le_tsum (f := fun k => ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂lam2) k)
        (lt_top_iff_ne_top.mpr hfin)).ne),
      htonelli]

lemma measurable_tsum_real {α : Type*} [MeasurableSpace α]
    {a : ℕ → α → ℝ} (ha : ∀ n, Measurable (a n)) :
    Measurable (fun x => ∑' n, a n x) := by
  let posS : α → ENNReal := fun x => ∑' n : ℕ, ENNReal.ofReal (max 0 (a n x))
  let negS : α → ENNReal := fun x => ∑' n : ℕ, ENNReal.ofReal (max 0 (-a n x))
  have hpos_m : Measurable posS := by
    rw [show posS = fun x => ⨆ s : Finset ℕ, ∑ n ∈ s, ENNReal.ofReal (max 0 (a n x)) from
      funext fun _ => tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ =>
      ENNReal.measurable_ofReal.comp (measurable_const.max (ha n))
  have hneg_m : Measurable negS := by
    rw [show negS = fun x => ⨆ s : Finset ℕ, ∑ n ∈ s, ENNReal.ofReal (max 0 (-a n x)) from
      funext fun _ => tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ =>
      ENNReal.measurable_ofReal.comp (measurable_const.max (ha n).neg)
  have hS : MeasurableSet {x : α | Summable (fun n => a n x)} := by
    have heq : {x : α | Summable (fun n => a n x)} = {x : α | posS x < ⊤ ∧ negS x < ⊤} := by
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hs
        have ha' : Summable (fun n => |a n x|) := summable_abs_iff.mpr hs
        refine ⟨lt_of_le_of_lt (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (le_abs_self _))) ?_,
                lt_of_le_of_lt (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))) ?_⟩
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ha']; exact ENNReal.ofReal_lt_top
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ha']; exact ENNReal.ofReal_lt_top
      · rintro ⟨hp, hn⟩
        have hsp : Summable (fun n => max 0 (a n x)) :=
          (ENNReal.summable_toReal hp.ne).congr fun n => ENNReal.toReal_ofReal (le_max_left _ _)
        have hsn : Summable (fun n => max 0 (-a n x)) :=
          (ENNReal.summable_toReal hn.ne).congr fun n => ENNReal.toReal_ofReal (le_max_left _ _)
        exact (hsp.sub hsn).congr fun n => by
          by_cases h : 0 ≤ a n x
          · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [heq]
    exact (measurableSet_lt hpos_m measurable_const).inter (measurableSet_lt hneg_m measurable_const)
  have heq_f : (fun x => ∑' n, a n x) =
      fun x => if Summable (fun n => a n x) then (posS x).toReal - (negS x).toReal else 0 := by
    funext x
    by_cases hx : Summable (fun n => a n x)
    · rw [ite_eq_left hx]
      have ha' : Summable (fun n => |a n x|) := summable_abs_iff.mpr hx
      have hsp : Summable (fun n => max 0 (a n x)) :=
        Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun n => max_le (abs_nonneg _) (le_abs_self _)) ha'
      have hsn : Summable (fun n => max 0 (-a n x)) :=
        Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun n => max_le (abs_nonneg _) (neg_le_abs _)) ha'
      have hpos_eq : (posS x).toReal = ∑' n, max 0 (a n x) := by
        dsimp only [posS]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_left _ _) hsp,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_left _ _)]
      have hneg_eq : (negS x).toReal = ∑' n, max 0 (-a n x) := by
        dsimp only [negS]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_left _ _) hsn,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_left _ _)]
      rw [hpos_eq, hneg_eq, ← hsp.tsum_sub hsn]
      refine tsum_congr fun n => ?_
      by_cases h : 0 ≤ a n x
      · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [ite_eq_right hx, tsum_eq_zero_of_not_summable hx]
  rw [heq_f]
  exact Measurable.ite hS ((ENNReal.measurable_toReal.comp hpos_m).sub (ENNReal.measurable_toReal.comp hneg_m)) measurable_const

lemma measurable_kernel_on_simplex {f : RefreshPath.Y → ℝ} (hf : Measurable f) :
    Measurable (fun x : RefreshPath.simplex => RefreshPath.kernel f x.1) := by
  unfold RefreshPath.kernel
  refine measurable_tsum_real fun i => measurable_tsum_real fun j => ?_
  have hw : Measurable (fun x : RefreshPath.simplex => x.1 i * x.1 j) :=
    ((measurable_pi_apply i).comp continuous_subtype_val.measurable).mul
      ((measurable_pi_apply j).comp continuous_subtype_val.measurable)
  refine hw.mul ?_
  by_cases hij : i = j
  · subst j
    have heq : (fun x : RefreshPath.simplex => RefreshPath.payoff f x.1 i i) =
        fun x => ∫ t in Set.Ioc (0 : ℝ) 1, f (RefreshPath.rank (RefreshPath.cut x.1 i (RefreshPath.clip t))) := by
      funext x
      rw [RefreshPath.payoff, ite_eq_left rfl, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [RefreshPath.clip_eq ⟨ht.1.le, ht.2⟩]
    rw [heq]
    have hcomp : Measurable (fun p : RefreshPath.simplex × ℝ =>
        f (RefreshPath.rank (RefreshPath.cut p.1.1 i (RefreshPath.clip p.2)))) :=
      hf.comp (RefreshPath.cut_cont i).measurable
    exact hcomp.stronglyMeasurable.integral_prod_right.measurable
  · have heq : (fun x : RefreshPath.simplex => RefreshPath.payoff f x.1 i j) =
        fun x => f (RefreshPath.rank (RefreshPath.join x.1 i j)) := by
      funext x; rw [RefreshPath.payoff, ite_eq_right hij]
    rw [heq]
    exact hf.comp (RefreshPath.join_cont hij).measurable

lemma aestronglyMeasurable_kernel {μ_P : Measure RefreshPath.Y}
    (hP_mem : ∀ᵐ x ∂μ_P, x ∈ RefreshPath.simplex)
    {f : RefreshPath.Y → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (RefreshPath.kernel f) μ_P := by
  have hm : Measurable (fun x : RefreshPath.Y => RefreshPath.kernel f (TothP3.toSimplex x).1) :=
    (measurable_kernel_on_simplex hf).comp TothP3.measurable_toSimplex
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hP_mem] with x hx
  rw [TothP3.toSimplex_val_of_mem hx]

lemma exists_countable_dense_centered {μ_P : Measure RefreshPath.Y} [IsProbabilityMeasure μ_P]
    (hP_state : ∀ᵐ x ∂μ_P, RefreshPath.State x) :
    ∃ d : ℕ → TothP3.centeredSubspace μ_P, Dense (Set.range d) := by
  let Idx := Σ m : ℕ, Fin m → {b : ℕ // 2 ≤ b}
  let gen : Idx → TothP3.centeredSubspace μ_P := fun p =>
    TothP3.centerSimplexLin μ_P
      ⟨fun x => TothP3.powSumMonY (fun j => (p.2 j).1) x.1,
       TothP3.powSumMonY_continuous_simplex (fun j => (p.2 j).2)⟩
  let Qspan : Set (TothP3.centeredSubspace μ_P) :=
    Set.range fun f : Idx →₀ ℚ => f.sum fun p q => (q : ℝ) • gen p
  have hcount : Qspan.Countable := Set.countable_range _
  have hne : Qspan.Nonempty := ⟨0, ⟨0, by simp⟩⟩
  have hdense : Dense Qspan := by
    have hD := TothP3.densePolySubmodule_dense hP_state
    intro w
    refine closure_minimal ?_ isClosed_closure (hD w)
    intro y hy
    obtain ⟨h, hh, rfl⟩ := hy
    obtain ⟨M, c, m, b, hb, hrepr⟩ := TothP3.powSumSubalg_repr hh
    have hlin : TothP3.centerSimplexLin μ_P h =
        ∑ r : Fin M, c r • gen ⟨m r, fun j => ⟨b r j, hb r j⟩⟩ := by
      have hh_eq : h = ∑ r : Fin M, c r • (⟨fun x => TothP3.powSumMonY (b r) x.1,
          TothP3.powSumMonY_continuous_simplex (hb r)⟩ : C(RefreshPath.simplex, ℝ)) := by
        ext x; simpa [ContinuousMap.sum_apply, ContinuousMap.smul_apply] using hrepr x
      rw [hh_eq, map_sum]
      refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
    rw [hlin]
    have hmem_term : ∀ (s : Finset (Fin M)),
        (∑ r ∈ s, c r • gen ⟨m r, fun j => ⟨b r j, hb r j⟩⟩) ∈ closure Qspan := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using subset_closure (Set.mem_range.mpr ⟨0, by simp⟩)
      | @insert r s hrs ih =>
        rw [Finset.sum_insert hrs]
        have hr_mem : c r • gen ⟨m r, fun j => ⟨b r j, hb r j⟩⟩ ∈ closure Qspan := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let v := gen ⟨m r, fun j => ⟨b r j, hb r j⟩⟩
          set δ : ℝ := ε / (1 + ‖v‖)
          obtain ⟨q, hq⟩ := exists_rat_btwn (show c r - δ < c r + δ by linarith [show 0 < δ by positivity])
          refine ⟨(q : ℝ) • v, Set.mem_range.mpr ⟨Finsupp.single ⟨m r, fun j => ⟨b r j, hb r j⟩⟩ q, by simp [v]⟩, ?_⟩
          change dist (c r • v) ((q : ℝ) • v) < ε
          rw [dist_eq_norm, show c r • v - (q : ℝ) • v = (c r - (q : ℝ)) • v from (sub_smul _ _ _).symm,
            norm_smul, Real.norm_eq_abs]
          have hq_abs : |c r - (q : ℝ)| < δ := abs_lt.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
          by_cases hv : ‖v‖ = 0
          · simpa [hv] using hε
          · calc |c r - (q : ℝ)| * ‖v‖
                < δ * ‖v‖ := mul_lt_mul_of_pos_right hq_abs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
              _ ≤ δ * (1 + ‖v‖) := by nlinarith [show 0 < δ by positivity]
              _ = ε := div_mul_cancel₀ ε (by positivity)
        have hsum_cl : ∀ a ∈ closure Qspan, ∀ b ∈ closure Qspan, a + b ∈ closure Qspan := by
          intro a ha b hb
          rw [Metric.mem_closure_iff] at ha hb ⊢
          intro ε hε
          obtain ⟨x, ⟨fx, rfl⟩, hx⟩ := ha (ε / 2) (by linarith)
          obtain ⟨y, ⟨fy, rfl⟩, hy⟩ := hb (ε / 2) (by linarith)
          refine ⟨(fx + fy).sum fun p q => (q : ℝ) • gen p, ⟨fx + fy, rfl⟩, ?_⟩
          have hsum_eq : ((fx + fy).sum fun p q => (q : ℝ) • gen p) =
              (fx.sum fun p q => (q : ℝ) • gen p) + (fy.sum fun p q => (q : ℝ) • gen p) :=
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ q₁ q₂ => by push_cast; rw [add_smul])
          rw [dist_eq_norm] at hx hy ⊢
          rw [hsum_eq]
          have htri : ‖(a + b) - ((fx.sum fun p q => (q : ℝ) • gen p) + (fy.sum fun p q => (q : ℝ) • gen p))‖ ≤
              ‖a - fx.sum fun p q => (q : ℝ) • gen p‖ + ‖b - fy.sum fun p q => (q : ℝ) • gen p‖ := by
            have : (a + b) - ((fx.sum fun p q => (q : ℝ) • gen p) + (fy.sum fun p q => (q : ℝ) • gen p)) =
                (a - fx.sum fun p q => (q : ℝ) • gen p) + (b - fy.sum fun p q => (q : ℝ) • gen p) := by abel
            rw [this]; exact norm_add_le _ _
          linarith
        exact hsum_cl _ hr_mem _ ih
    exact hmem_term Finset.univ
  haveI : Encodable Qspan := hcount.toEncodable
  haveI : Nonempty Qspan := hne.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat Qspan
  refine ⟨fun n => (e n).1, fun w => ?_⟩
  have hrange : Set.range (fun n => (e n).1) = Qspan := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact (e n).2
    · intro hx; obtain ⟨n, hn⟩ := he ⟨x, hx⟩; exact ⟨n, congrArg Subtype.val hn⟩
  rw [hrange]
  exact hdense w

lemma exists_linear_extension_sub {α β : Type*} [AddCommGroup α] [Module ℝ α]
    [AddCommGroup β] [Module ℝ β]
    (M : Submodule ℝ α) (L₀ : M →ₗ[ℝ] β) :
    ∃ L : α →ₗ[ℝ] β, ∀ x : M, L x.1 = L₀ x := by
  obtain ⟨N, hMN⟩ := Submodule.exists_isCompl M
  let P : α →ₗ[ℝ] M := Submodule.linearProjOfIsCompl M N hMN
  refine ⟨L₀.comp P, fun x => ?_⟩
  dsimp only [LinearMap.comp_apply, P]
  exact congrArg L₀ (Submodule.projectionOnto_apply_left hMN x)

lemma isClosed_centeredSubspace (μ_P : Measure RefreshPath.Y) [IsFiniteMeasure μ_P] :
    IsClosed (TothP3.centeredSubspace μ_P : Set (Lp ℝ 2 μ_P)) := by
  let φ : Lp ℝ 2 μ_P →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ x, (u : RefreshPath.Y → ℝ) x ∂μ_P
        map_add' := fun u v => by
          rw [integral_congr_ae (Lp.coeFn_add u v)]
          exact integral_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two)
        map_smul' := fun c u => by
          rw [integral_congr_ae (Lp.coeFn_smul c u), RingHom.id_apply]
          exact integral_const_mul c _ }
      ((μ_P Set.univ).toReal ^ ((1 : ℝ) / 2))
      (fun u => by
        rw [Real.norm_eq_abs]
        calc |∫ x, (u : RefreshPath.Y → ℝ) x ∂μ_P|
            ≤ ∫ x, ‖(u : RefreshPath.Y → ℝ) x‖ ∂μ_P := norm_integral_le_integral_norm _
          _ = (eLpNorm (u : RefreshPath.Y → ℝ) 1 μ_P).toReal := by
              have h := (Lp.memLp u).integrable one_le_two
              rw [integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable,
                eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]
          _ ≤ (eLpNorm (u : RefreshPath.Y → ℝ) 2 μ_P * (μ_P Set.univ) ^ ((1 : ℝ) - 1 / 2)).toReal := by
              have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
                (by norm_num) (Lp.aestronglyMeasurable u)
              have hne : eLpNorm (u : RefreshPath.Y → ℝ) 2 μ_P * (μ_P Set.univ) ^ ((1 : ℝ) - 1 / 2) ≠ ⊤ :=
                ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
                  (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ_P Set.univ))
              refine ENNReal.toReal_mono hne ?_
              simpa [one_div] using hle
          _ = (μ_P Set.univ).toReal ^ ((1 : ℝ) / 2) * ‖u‖ := by
              rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow,
                show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_comm])
  have heq : (TothP3.centeredSubspace μ_P : Set (Lp ℝ 2 μ_P)) = φ ⁻¹' {0} := rfl
  rw [heq]
  exact isClosed_singleton.preimage φ.continuous

lemma spec_one_sub_of_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T₀ : H →L[ℝ] H) (u : H) (w : ℝ → ℝ) (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2))
    (hmom : ∀ n : ℕ, ⟪u, (T₀ ^ n) u⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s) :
    ∀ n : ℕ, ⟪u, ((ContinuousLinearMap.id ℝ H - T₀) ^ n) u⟫ =
      ∫ s in (0 : ℝ)..2, s ^ n * w s := by
  intro n
  have hpoly : ∀ p : ℝ[X], ⟪u, (Polynomial.aeval T₀ p) u⟫ =
      ∫ s in (0 : ℝ)..2, p.eval (1 - s) * w s := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right, hp, hq,
        Polynomial.eval_add, add_mul]
      have hint : ∀ r : ℝ[X], IntervalIntegrable (fun s => r.eval (1 - s) * w s) volume 0 2 := fun r => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        have hc : Continuous (fun s : ℝ => r.eval (1 - s)) :=
          r.continuous.comp (continuous_const.sub continuous_id)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
        exact (hw_int.mono_set Set.Ioc_subset_Icc_self).bdd_mul hc.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hM s ⟨hs.1.le, hs.2⟩)
      exact (intervalIntegral.integral_add (hint p) (hint q)).symm
    | monomial k c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self,
        inner_smul_right, hmom k, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, intervalIntegral.integral_const_mul]
  have h := hpoly ((1 - X : ℝ[X]) ^ n)
  have hL : Polynomial.aeval T₀ ((1 - X : ℝ[X]) ^ n) = (ContinuousLinearMap.id ℝ H - T₀) ^ n := by
    simp [map_pow, map_sub, map_one, Polynomial.aeval_X]; rfl
  have hR : ∀ s : ℝ, ((1 - X : ℝ[X]) ^ n).eval (1 - s) = s ^ n := fun s => by
    simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [hL] at h
  rw [h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [hR s]

lemma exp_neg_one_sub_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T₀ : H →L[ℝ] H) (hnorm : ‖T₀‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (x y : H) :
    (∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) * ⟪x, ((ContinuousLinearMap.id ℝ H - T₀) ^ n) y⟫) =
    Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ⟪x, (T₀ ^ k) y⟫ := by
  have hbinom : ∀ n : ℕ, (ContinuousLinearMap.id ℝ H - T₀) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) • (T₀ ^ k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (((n.choose k : ℝ) * (-1 : ℝ) ^ k) • (T₀ ^ k)) * (ContinuousLinearMap.id ℝ H - T₀) =
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) • (T₀ ^ k) +
          ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) := by
        intro k _
        rw [mul_sub, smul_mul_assoc, show T₀ ^ k * ContinuousLinearMap.id ℝ H = T₀ ^ k from mul_one _,
          smul_mul_assoc, ← pow_succ, sub_eq_add_neg, ← neg_smul, pow_succ]
        congr 1; ring_nf
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsplit1 : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) • (T₀ ^ k) =
          (1 : H →L[ℝ] H) + ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hsplit2 : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) =
          ∑ k ∈ Finset.range n, ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
          ((-1 : ℝ) ^ (n + 1)) • (T₀ ^ (n + 1)) := by
        rw [Finset.sum_range_succ]; simp
      have hsplitR : ∑ k ∈ Finset.range (n + 2), (((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k) • (T₀ ^ k) =
          (1 : H →L[ℝ] H) +
          ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
          ((-1 : ℝ) ^ (n + 1)) • (T₀ ^ (n + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp; abel
      rw [hsplit1, hsplit2, hsplitR]
      have hmid :
          ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
          ∑ k ∈ Finset.range n, ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) =
          ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← add_smul]; congr 1
        have hc : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ n k
        rw [hc]; ring
      calc ((1 : H →L[ℝ] H) + ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1))) +
            (∑ k ∈ Finset.range n, ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
              ((-1 : ℝ) ^ (n + 1)) • (T₀ ^ (n + 1)))
          = (1 : H →L[ℝ] H) +
            (∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
              ∑ k ∈ Finset.range n, ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1))) +
            ((-1 : ℝ) ^ (n + 1)) • (T₀ ^ (n + 1)) := by abel
        _ = (1 : H →L[ℝ] H) +
            ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) • (T₀ ^ (k + 1)) +
            ((-1 : ℝ) ^ (n + 1)) • (T₀ ^ (n + 1)) := by rw [hmid]
  have hf_sum : Summable (fun j : ℕ => ‖(-t) ^ j / (j.factorial : ℝ)‖) :=
    (Real.summable_pow_div_factorial (-t)).norm
  have hg_sum : Summable (fun k : ℕ => ‖t ^ k / (k.factorial : ℝ) * ⟪x, (T₀ ^ k) y⟫‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((Real.summable_pow_div_factorial t).mul_right (‖x‖ * ‖y‖))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg ht,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ))]
    have hcs : |⟪x, (T₀ ^ k) y⟫| ≤ ‖x‖ * ‖y‖ := by
      calc |⟪x, (T₀ ^ k) y⟫| ≤ ‖x‖ * ‖(T₀ ^ k) y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_left (by simpa using opNorm_pow_le T₀ zero_le_one hnorm k y) (norm_nonneg x)
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hexp_eq : Real.exp (-t) = ∑' j : ℕ, (-t) ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hmul_eq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg_sum hf_sum
  rw [hexp_eq, mul_comm, hmul_eq]
  refine tsum_congr fun n => ?_
  have hinner_b : ⟪x, ((ContinuousLinearMap.id ℝ H - T₀) ^ n) y⟫ =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * ⟪x, (T₀ ^ k) y⟫ := by
    rw [hbinom n, ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, inner_smul_right]
  rw [hinner_b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hkn
      linarith
    have hr : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
      exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hr
  have hpow : (-t) ^ (n - k) * t ^ k = (-t) ^ n * (-1 : ℝ) ^ k := by
    have h1 : (-t) ^ n = (-t) ^ (n - k) * (-t) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [h1, show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k from by rw [← mul_pow]; ring_nf]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (-t) ^ (n - k) * t ^ k
        = (-t) ^ (n - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * t ^ k := by rw [hsq]; ring
      _ = (-t) ^ (n - k) * ((-1 : ℝ) ^ k * t ^ k) * (-1 : ℝ) ^ k := by ring
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  rw [hch]
  calc (-t) ^ n / (n.factorial : ℝ) * ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) * (-1 : ℝ) ^ k * ⟪x, (T₀ ^ k) y⟫)
      = ((-t) ^ n * (-1 : ℝ) ^ k) / ((n - k).factorial : ℝ) / (k.factorial : ℝ) * ⟪x, (T₀ ^ k) y⟫ := by
        field_simp [hfact_ne, hk_ne, hnk_ne]
    _ = ((-t) ^ (n - k) * t ^ k) / ((n - k).factorial : ℝ) / (k.factorial : ℝ) * ⟪x, (T₀ ^ k) y⟫ := by
        rw [hpow]
    _ = (t ^ k / (k.factorial : ℝ) * ⟪x, (T₀ ^ k) y⟫) * ((-t) ^ (n - k) / ((n - k).factorial : ℝ)) := by
        ring

lemma kernel_iterate_bound_state {f : RefreshPath.Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x, RefreshPath.State x → |f x| ≤ C)
    (k : ℕ) :
    ∀ x, RefreshPath.State x → |(RefreshPath.kernel^[k] f) x| ≤ C := by
  induction k with
  | zero => exact hbd
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hpay : ∀ i j : ℕ, |RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j| ≤ C := by
      intro i j
      unfold RefreshPath.payoff
      split_ifs with hij
      · rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => ?_).trans (by norm_num)
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        exact ih _ (RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨ht.1.le, ht.2⟩)
          (RefreshPath.cut_sum hx.2.2 i t))
      · exact ih _ (RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j)
          (RefreshPath.join_sum hx.2.2 hij))
    unfold RefreshPath.kernel
    have hterm_bd : ∀ i j : ℕ,
        ‖x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j‖ ≤ x i * C * x j := fun i j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hx.2.1 i), abs_of_nonneg (hx.2.1 j)]
      calc x i * x j * |RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j|
          ≤ x i * x j * C := mul_le_mul_of_nonneg_left (hpay i j) (mul_nonneg (hx.2.1 i) (hx.2.1 j))
        _ = x i * C * x j := by ring
    have hinner_s : ∀ i : ℕ, Summable (fun j : ℕ => x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j) :=
      fun i => Summable.of_norm_bounded (g := fun j => x i * C * x j) (hx.2.2.summable.mul_left _) (hterm_bd i)
    have hinner_bd : ∀ i : ℕ, |∑' j : ℕ, x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j| ≤ x i * C := by
      intro i
      rw [← Real.norm_eq_abs]
      calc ‖∑' j : ℕ, x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j‖
          ≤ ∑' j : ℕ, ‖x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j‖ :=
            norm_tsum_le_tsum_norm (hinner_s i).norm
        _ ≤ ∑' j : ℕ, x i * C * x j := (hinner_s i).norm.tsum_le_tsum (hterm_bd i) (hx.2.2.summable.mul_left _)
        _ = x i * C * ∑' j : ℕ, x j := tsum_mul_left
        _ = x i * C := by rw [hx.2.2.tsum_eq, mul_one]
    have houter_s : Summable (fun i : ℕ => |∑' j : ℕ, x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hinner_bd (hx.2.2.summable.mul_right C)
    rw [← Real.norm_eq_abs]
    calc ‖∑' i : ℕ, ∑' j : ℕ, x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j‖
        ≤ ∑' i : ℕ, ‖∑' j : ℕ, x i * x j * RefreshPath.payoff (RefreshPath.kernel^[k] f) x i j‖ :=
          norm_tsum_le_tsum_norm houter_s
      _ ≤ ∑' i : ℕ, x i * C := houter_s.tsum_le_tsum hinner_bd (hx.2.2.summable.mul_right C)
      _ = (∑' i : ℕ, x i) * C := tsum_mul_right
      _ = C := by rw [hx.2.2.tsum_eq, one_mul]

lemma kernel_iterate_sub_const_ae {μ_P : Measure RefreshPath.Y} [IsProbabilityMeasure μ_P]
    (hP_state : ∀ᵐ x ∂μ_P, RefreshPath.State x)
    (hstat : (TothP3.μ_joint μ_P).map Prod.snd = μ_P)
    (T_K : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P)
    (hT_ker : ∀ (f : RefreshPath.Y → ℝ), Measurable f → ∀ (hf : MemLp f 2 μ_P),
      (T_K (hf.toLp f) : RefreshPath.Y → ℝ) =ᵐ[μ_P] RefreshPath.kernel f)
    {f : RefreshPath.Y → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 μ_P) (c : ℝ) (k : ℕ) :
    RefreshPath.kernel^[k] (fun y => f y - c) =ᵐ[μ_P] fun y => RefreshPath.kernel^[k] f y - c := by
  have hc_mem : MemLp (fun _ : RefreshPath.Y => c) 2 μ_P := memLp_const c
  have hsub_mem : MemLp (fun y => f y - c) 2 μ_P := hf2.sub hc_mem
  have hT_c : T_K (hc_mem.toLp (fun _ => c)) = hc_mem.toLp (fun _ => c) := by
    apply Lp.ext
    filter_upwards [hT_ker (fun _ => c) measurable_const hc_mem, hP_state, hc_mem.coeFn_toLp] with x h1 hx h2
    rw [h1, TothP3.kernel_const c hx, h2]
  have hT_pow_c : ∀ m : ℕ, (T_K ^ m) (hc_mem.toLp (fun _ => c)) = hc_mem.toLp (fun _ => c) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; change T_K ((T_K ^ m) _) = _; rw [ih, hT_c]
  have htoLp_sub : hsub_mem.toLp (fun y => f y - c) = hf2.toLp f - hc_mem.toLp (fun _ => c) := by
    apply Lp.ext
    filter_upwards [hsub_mem.coeFn_toLp, Lp.coeFn_sub (hf2.toLp f) (hc_mem.toLp _),
      hf2.coeFn_toLp, hc_mem.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have h1 := TothP3.T_K_pow_apply_ae hP_state hstat T_K hT_ker (hfm.sub measurable_const) hsub_mem k
  change (T_K ^ k) (hsub_mem.toLp (fun y => f y - c)) =ᵐ[μ_P] RefreshPath.kernel^[k] (fun y => f y - c) at h1
  have h2 := TothP3.T_K_pow_apply_ae hP_state hstat T_K hT_ker hfm hf2 k
  rw [htoLp_sub, map_sub, hT_pow_c k] at h1
  filter_upwards [h1, h2, Lp.coeFn_sub ((T_K ^ k) (hf2.toLp f)) (hc_mem.toLp _), hc_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
  rw [← hx1, hx3, Pi.sub_apply, hx2, hx4]

end TothUnitaryModel
