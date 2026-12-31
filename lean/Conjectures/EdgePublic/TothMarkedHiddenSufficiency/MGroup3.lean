import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup2

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
open Filter Topology

private abbrev Space (m : ℕ) := (Fin m → ℝ) × (ℕ → ℝ)

private def box (m : ℕ) : Set (Space m) :=
  (Set.univ.pi fun _ : Fin m => Set.Icc (0:ℝ) 1) ×ˢ
  (Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) 1)

private lemma close_eval {p : ℕ → Space m × Space m} {z : Space m × Space m}
    {φ : ℕ → ℕ} (hm : StrictMono φ) (ht : Tendsto (p ∘ φ) atTop (𝓝 z))
    (g : Space m → ℝ) (hg : Continuous g)
    (hb : ∀ n, |g (p n).1 - g (p n).2| ≤ 1/((n:ℝ)+1)) : g z.1 = g z.2 := by
  have h := (((hg.comp continuous_fst).sub (hg.comp continuous_snd)).abs).continuousAt.tendsto.comp ht
  have h' : |g z.1 - g z.2| ≤ 0 :=
    le_of_tendsto_of_tendsto' h (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop)
      (fun i => hb (φ i))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h')

theorem exists_mod (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ)
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ModTest f ε L := by
  by_contra hn
  unfold ModTest at hn
  push Not at hn
  have haux (n : ℕ) : ∃ z : Space m × Space m, z ∈ box m ×ˢ box m ∧
      (∀ i, |z.1.1 i - z.2.1 i| ≤ 1/((n:ℝ)+1)) ∧
      (∀ j, |z.1.2 j - z.2.2 j| ≤ 1/((n:ℝ)+1)) ∧
      ε ≤ |Function.uncurry f z.1 - Function.uncurry f z.2| := by
    obtain ⟨a,b,x,y,ha,hb',hx,hy,r,hr,h₁,h₂,h₃⟩ := hn (2*((n:ℝ)+1)) (by positivity)
    have hr' : r ≤ 1/((n:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_sub (f a x) (f b y), hb a x, hb b y]
    exact ⟨((a,x),(b,y)), ⟨⟨fun i _ => ha i, fun j _ => hx j⟩, fun i _ => hb' i, fun j _ => hy j⟩,
      fun i => (h₁ i).trans hr', fun j => (h₂ j).trans hr',
      (le_add_of_nonneg_right (by positivity)).trans h₃.le⟩
  choose p hp h₁ h₂ h₃ using haux
  have hK : IsCompact (box m) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨z,_,φ,hφ,ht⟩ := (hK.prod hK).tendsto_subseq hp
  have he : z.1 = z.2 := by
    apply Prod.ext
    · exact funext fun i => close_eval hφ ht (fun x => x.1 i)
        ((continuous_apply i).comp continuous_fst) (fun n => h₁ n i)
    · exact funext fun i => close_eval hφ ht (fun x => x.2 i)
        ((continuous_apply i).comp continuous_snd) (fun n => h₂ n i)
  have hl : ε ≤ |Function.uncurry f z.1 - Function.uncurry f z.2| :=
    ge_of_tendsto' ((((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs).continuousAt.tendsto.comp ht)
      (fun n => h₃ (φ n))
  rw [he, sub_self, abs_zero] at hl
  exact hε.not_ge hl

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι] {q : Fin (m+1) → ℝ}

lemma pw_sum (ι : Type) [Fintype ι] (hs : ∑ i, q i = 1) :
    ∑ c : ι → Fin (m+1), pw q c = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (_ : ι) i => q i)]
  simp [hs]

lemma pw_nonneg (hq : ∀ i, 0 ≤ q i) (c : ι → Fin (m+1)) : 0 ≤ pw q c :=
  prod_nonneg (fun _ _ => hq _)

lemma q_mem (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (i : Fin (m+1)) :
    q i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hq _, (single_le_sum (fun j _ => hq j) (mem_univ i)).trans_eq hs⟩

lemma pw_le (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (c : ι → Fin (m+1)) :
    pw q c ≤ 1 :=
  (single_le_sum (fun c _ => pw_nonneg hq c) (mem_univ c)).trans_eq (pw_sum ι hs)

private lemma color_cross (hs : ∑ i, q i = 1)
    (h : Fin (m+1) → ℝ) (hc : ∑ i, q i * h i = 0)
    (i k : ι) :
    ∑ c : ι → Fin (m+1), pw q c * (h (c i) * h (c k)) =
      if i = k then (∑ v, q v * (h v)^2) else 0 := by
  let F (u : ι) (v : Fin (m+1)) := q v * ((if u = i then h v else 1) *
    (if u = k then h v else 1))
  have he : ∑ c : ι → Fin (m+1), pw q c * (h (c i) * h (c k)) =
      ∏ u, ∑ v, F u v := by
    rw [Fintype.prod_sum F]
    refine sum_congr rfl fun c _ => ?_
    simp only [F, prod_mul_distrib, pw]
    rw [prod_ite_eq' univ i (fun u => h (c u)), prod_ite_eq' univ k (fun u => h (c u))]
    simp
  rw [he]
  split
  next hik =>
    subst k
    rw [prod_eq_single i]
    · simp [F, pow_two]
    · intro u _ hu
      simp [F, hu, hs]
    · simp
  next hik =>
    exact prod_eq_zero (mem_univ i) (by simp [F, hik, hc])

private lemma color_second (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (h : Fin (m+1) → ℝ) (hc : ∑ i, q i * h i = 0) (hb : ∀ i, |h i| ≤ 1)
    (w : ι → ℝ) :
    ∑ c : ι → Fin (m+1), pw q c * (∑ i, w i * h (c i))^2 ≤ ∑ i, w i ^ 2 := by
  have hv : ∑ v, q v * (h v)^2 ≤ 1 := by
    refine le_trans (b := ∑ v, q v) (sum_le_sum fun v _ => ?_) hs.le
    exact mul_le_of_le_one_right (hq v) (by simpa using
      (pow_le_pow_left₀ (abs_nonneg _) (hb v) 2))
  simp_rw [sq (∑ i, _), sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ k, (w i * w k) * (if i = k then ∑ v, q v * (h v)^2 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      rw [← color_cross hs h hc i k, mul_sum]
      exact sum_congr rfl (fun c _ => by ring)
    _ ≤ _ := by
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) hv

lemma color_variance (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w : ι → ℝ) (j : Fin (m+1)) :
    ∑ c : ι → Fin (m+1), pw q c * |bucket w c j - q j * ∑ i, w i| ≤
      Real.sqrt (∑ i, w i ^ 2) := by
  let h := fun v : Fin (m+1) => (if v = j then (1:ℝ) else 0) - q j
  have hc : ∑ i, q i * h i = 0 := by
    simp [h, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, hs]
  have hb (v : Fin (m+1)) : |h v| ≤ 1 := by
    obtain ⟨hp, h1⟩ := q_mem hq hs j
    unfold h
    split <;> rw [abs_le] <;> constructor <;> linarith
  let Z (c : ι → Fin (m+1)) := ∑ i, w i * h (c i)
  have he (c : ι → Fin (m+1)) : bucket w c j - q j * ∑ i, w i = Z c := by
    simp [Z, h, bucket, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, mul_comm (q j)]
  simp_rw [he]
  apply Real.le_sqrt_of_sq_le
  have h1 (c : ι → Fin (m+1)) : Real.sqrt (pw q c) * (Real.sqrt (pw q c) * |Z c|) =
      pw q c * |Z c| := by rw [← mul_assoc, Real.mul_self_sqrt (pw_nonneg hq c)]
  have h2 (c : ι → Fin (m+1)) : Real.sqrt (pw q c) ^ 2 = pw q c :=
    Real.sq_sqrt (pw_nonneg hq c)
  have H := sum_mul_sq_le_sq_mul_sq univ (fun c => Real.sqrt (pw q c))
    (fun c => Real.sqrt (pw q c) * |Z c|)
  simp only [h1, mul_pow, h2, sq_abs, pw_sum ι hs, one_mul] at H
  exact H.trans (color_second hq hs h hc hb w)

def spread (q : Fin (m+1) → ℝ) (w : ι → ℝ) (c : ι → Fin (m+1)) : ℝ :=
  ∑ j, |bucket w c j - q j * ∑ i, w i|

lemma spread_le (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (w : ι → ℝ) :
    ∑ c : ι → Fin (m+1), pw q c * spread q w c ≤
      ((m:ℝ)+1) * Real.sqrt (∑ i, w i ^ 2) := by
  simp only [spread, mul_sum _ _ (pw q _)]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun j _ => color_variance hq hs w j)) ?_
  simp

lemma bucket_error (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w : ι → ℝ) (η : ℝ) (c : ι → Fin (m+1)) (j : Fin (m+1)) :
    |bucket w c j - η * q j| ≤ spread q w c + |(∑ i, w i)-η| := by
  have he := abs_sub_le (bucket w c j) (q j * ∑ i, w i) (η * q j)
  refine he.trans (add_le_add ?_ ?_)
  · exact single_le_sum (f := fun l => |bucket w c l - q l * ∑ i, w i|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
  · rw [mul_comm η, ← mul_sub, abs_mul, abs_of_nonneg (hq j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (q_mem hq hs j).2

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι]

lemma card_ordin (c : ι → Fin (m+1)) :
    Fintype.card (BOrd c) = ∏ i, (BLen c i).factorial := by
  unfold BOrd
  rw [Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  unfold BLen
  rw [Fintype.card_equiv ((Fintype.equivFin (A c i.castSucc)).symm), Fintype.card_fin]

lemma pos_ordin (c : ι → Fin (m+1)) : 0 < (Fintype.card (BOrd c) : ℝ) := by
  rw [card_ordin]
  exact_mod_cast prod_pos (fun i _ => Nat.factorial_pos (BLen c i))

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ}

lemma int_pw (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1) (c : ι → Fin (m+1)) :
    Integrable (fun w => pw (q w) c) κ := by
  have h : Measurable fun w => pw (q w) c := by
    unfold pw
    exact Finset.measurable_prod _ (fun i _ => (measurable_pi_apply (c i)).comp hq)
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pw_nonneg (hs w).1 c)]
  exact pw_le (hs w).1 (hs w).2 c

omit [IsProbabilityMeasure κ] in
lemma integral_pw
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    (c : ι → Fin (m+1)) :
    (∫ w, pw (q w) c ∂κ) = (m.factorial:ℝ) *
      ((Fintype.card (BOrd c) : ℝ) * (N c).factorial) /
        ((m + Fintype.card ι).factorial:ℝ) := by
  let k := fun j => Fintype.card (A c j)
  have he (w : W) : pw (q w) c = ∏ j, (q w j)^(k j) := by
    simpa only [pw, k, A, prod_const, card_univ] using (Fintype.prod_fiberwise' c (q w)).symm
  have hc : ∑ j, k j = Fintype.card ι := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
    rw [Fintype.card_sigma] at h
    exact h
  simp_rw [he]
  rw [hM k, hc, Fin.prod_univ_castSucc, card_ordin, Nat.cast_prod]
  rfl

theorem colorCard (ι : Type) [Fintype ι]
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ)) :
    Fintype.card (BData ι m) = (m+Fintype.card ι).factorial := by
  have hn : (∑ c : ι → Fin (m+1), ∫ w, pw (q w) c ∂κ) = 1 := by
    rw [← integral_finsetSum _ (fun c _ => int_pw hq hs c)]
    simp [pw_sum ι (hs _).2]
  simp_rw [integral_pw hM] at hn
  rw [← sum_div, div_eq_iff (by positivity), one_mul] at hn
  unfold BData
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hn

def orderAvg (Z : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℝ)
    (c : ι → Fin (m+1)) :=
  (1 / (Fintype.card (BOrd c) : ℝ)) * ∑ o, unifK (N c) (Z c o)

lemma colorReweight (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    (Z : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℝ) :
    (1 / ((m+Fintype.card ι).factorial:ℝ)) *
      (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Equiv.Perm (Fin (N c)), Z c o ρ) =
     (∫ w, ∑ c, pw (q w) c * orderAvg Z c ∂κ) / (m.factorial:ℝ) := by
  rw [integral_finsetSum _ (fun c _ => (int_pw hq hs c).mul_const (orderAvg Z c)),
    mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_mul_const, integral_pw hM, orderAvg]
  simp only [unifK, ← mul_sum]
  have ht := pos_ordin c
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hn : 0 < ((N c).factorial:ℝ) := by positivity
  field_simp

end
end Mark783
