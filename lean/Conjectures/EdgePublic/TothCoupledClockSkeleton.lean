import Mathlib
import Conjectures.EdgePublic.TothQuantitativePrefixLaw


namespace Usha414

lemma cubeApprox (f : (ℕ → ℝ) → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : (ℕ → ℝ) → ℝ) (L : ℝ), 0 ≤ L ∧ Measurable g ∧ (∀ x, |g x| ≤ M) ∧
      (∀ x y (r : ℝ), (∀ i, |x i - y i| ≤ r) → |g x - g y| ≤ L * r) ∧
      ∀ x : ℕ → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → |f x - g x| ≤ ε := by
  let S := {x : ℕ → ℝ | ∀ i, x i ∈ Set.Icc (0:ℝ) 1}
  have hc : IsCompact S := isCompact_pi_infinite (s := fun _ : ℕ => Set.Icc (0:ℝ) 1)
    (fun _ => isCompact_Icc)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let A : Set C(S, ℝ) := {F | ∃ (g : (ℕ → ℝ) → ℝ) (L : ℝ),
    Continuous g ∧ 0 ≤ L ∧ (∀ x : S, F x = g x.val) ∧
      ∀ x y : ℕ → ℝ, ∀ r : ℝ, (∀ i, |x i-y i| ≤ r) → |g x-g y| ≤ L*r}
  have cst (c : ℝ) : ContinuousMap.const S c ∈ A :=
    ⟨fun _ => c, 0, continuous_const, le_rfl, fun _ => rfl, by simp⟩
  have sep : A.SeparatesPointsStrongly := by
    intro v x y
    by_cases he : x = y
    · subst y
      exact ⟨_, cst (v x), rfl, rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h => he (Subtype.ext h))
    let a := (v x - v y) / (x.val i - y.val i)
    let g (t : ℕ → ℝ) := v y + a * (t i - y.val i)
    have hg : Continuous g := by unfold g; fun_prop
    refine ⟨⟨fun t => g t.val, hg.comp continuous_subtype_val⟩,
      ⟨g, |a|, hg, abs_nonneg _, fun _ => rfl, ?_⟩, ?_, ?_⟩
    · intro s t r hr
      rw [show g s - g t = a * (s i - t i) by unfold g; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
    · change g x.val = v x
      unfold g a
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
      ring
    · change g y.val = v y
      simp [g]
  have hmin : ∀ F ∈ A, ∀ G ∈ A, F ⊓ G ∈ A := by
    rintro F ⟨u,L,hu,hL,hF,bu⟩ G ⟨v,K,hv,hK,hG,bv⟩
    refine ⟨fun t => min (u t) (v t), max L K, hu.min hv, hL.trans (le_max_left _ _), ?_, ?_⟩
    · intro t
      change min (F t) (G t) = _
      rw [hF,hG]
    · intro s t r hr
      have h := (abs_nonneg _).trans (hr 0)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
        ((bu s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h))
        ((bv s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)))
  have hmax : ∀ F ∈ A, ∀ G ∈ A, F ⊔ G ∈ A := by
    rintro F ⟨u,L,hu,hL,hF,bu⟩ G ⟨v,K,hv,hK,hG,bv⟩
    refine ⟨fun t => max (u t) (v t), max L K, hu.max hv, hL.trans (le_max_left _ _), ?_, ?_⟩
    · intro t
      change max (F t) (G t) = _
      rw [hF,hG]
    · intro s t r hr
      have h := (abs_nonneg _).trans (hr 0)
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        ((bu s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h))
        ((bv s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)))
  let F : C(S, ℝ) := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  have hd : F ∈ closure A := by
    rw [ContinuousMap.sublattice_closure_eq_top A ⟨_,cst 0⟩ hmin hmax sep]
    exact Set.mem_univ _
  obtain ⟨G,⟨g,L,hg,hL,hG,hb⟩,hdist⟩ := Metric.mem_closure_iff.mp hd ε hε
  let clamp (v : ℝ) := max (min v M) (-M)
  have hcl (a b : ℝ) : |clamp a-clamp b| ≤ |a-b| :=
    (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_min_sub_min_le_max a M b M).trans (by simp))
  refine ⟨fun t => clamp (g t), L, hL, ?_, ?_, ?_, ?_⟩
  · exact ((hg.min continuous_const).max continuous_const).measurable
  · intro x
    have hm := (abs_nonneg _).trans (hM x)
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  · exact fun x y r hr => (hcl _ _).trans (hb x y r hr)
  · intro x hx
    have hfix : clamp (f x) = f x :=
      (congrArg (fun y => max y (-M)) (min_eq_left (abs_le.mp (hM x)).2)).trans
        (max_eq_left (abs_le.mp (hM x)).1)
    rw [← hfix]
    refine (hcl _ _).trans ?_
    have hs := (ContinuousMap.dist_lt_iff hε).mp hdist ⟨x,hx⟩
    rw [hG, Real.dist_eq] at hs
    exact hs.le

end Usha414

namespace Usha414

open Filter Topology Usha411
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel CycleWindowQ14 LocalRateAndBoxQ3 WindowParamsQ31 PoissonInsertion
open NearestArcPrep NearestArcTail SparsityBootstrapBase SparsityBootstrap BoxVarianceQ5
open scoped Classical

lemma zLim : Tendsto Z_fn atTop atTop := by
  have ht : Tendsto (fun t : ℝ => Real.exp 1 + t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℝ => t)
      (fun _ => le_add_of_nonneg_left (Real.exp_pos _).le) tendsto_id
  have hL := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ht)
  apply tendsto_atTop_mono' atTop _ (hL.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with t ht
  exact Z_fn_ge_half_sqrt_log ht

noncomputable def fixedHit {d l : ℕ} (m k : ℕ) (x y : X d l) (σ : Equiv.Perm (X d l)) : ℝ :=
  if hasFirstHit d l σ x y m k then 1 else 0

lemma fixedHitNonneg {d l : ℕ} (m k : ℕ) (x y : X d l) (σ : Equiv.Perm (X d l)) :
    0 ≤ fixedHit m k x y σ := by
  unfold fixedHit
  split <;> norm_num

lemma fixedHitOne {d l m t k : ℕ} (ht : t ≤ k) (x y : X d l)
    (σ : Equiv.Perm (X d l)) (h : lamBrief σ m x y) (h' : ¬lamBrief σ t x y) :
    fixedHit m k x y σ = 1 := by
  have hex : ∃ j, 0 < j ∧ ((σ : X d l → X d l)^[j]) x = y := by
    by_contra hh
    exact h' fun j hj _ hj' => hh ⟨j,hj,hj'⟩
  have hj := Nat.find_spec hex
  have hlt : m < Nat.find hex := lt_of_not_ge fun he => h _ hj.1 he hj.2
  have hle : Nat.find hex ≤ t :=
    le_of_not_gt fun he => h' fun j hpos hsmall hxy =>
      Nat.find_min hex (hsmall.trans_lt he) ⟨hpos,hxy⟩
  exact ite_eq_left ⟨_,hlt.le,hle.trans ht,hj.2,fun j hj' hj'' hxy => Nat.find_min hex hj'' ⟨hj',hxy⟩⟩

lemma fixedCompare {d l m t k : ℕ} (hmt : m ≤ t) (ht : t ≤ k)
    (i : Fin d) (σ : Equiv.Perm (X d l)) :
    let y := eVecT d (l+3) i
    let diff := (if isEffEdge d l m σ (0,i) then (1:ℝ) else 0) -
      (if isEffEdge d l t σ (0,i) then 1 else 0)
    0 ≤ diff ∧ diff ≤ fixedHit m k 0 0 σ + fixedHit m k y y σ +
        fixedHit m k 0 y σ + fixedHit m k y 0 σ := by
  intro y diff
  have h1 := fixedHitNonneg m k 0 0 σ
  have h2 := fixedHitNonneg m k y y σ
  have h3 := fixedHitNonneg m k 0 y σ
  have h4 := fixedHitNonneg m k y 0 σ
  have hn := add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
  by_cases ht' : isEffEdge d l t σ (0,i)
  · have hm : isEffEdge d l m σ (0,i) :=
      ⟨hmt.trans_lt ht'.1,hmt.trans_lt ht'.2.1,
        fun j hj hj' => ht'.2.2 j hj (hj'.trans hmt)⟩
    simpa only [diff,ite_eq_left ht',ite_eq_left hm,sub_self,le_refl,true_and] using hn
  by_cases hm : isEffEdge d l m σ (0,i)
  · unfold diff
    rw [ite_eq_left hm,ite_eq_right ht',sub_zero]
    refine ⟨zero_le_one,?_⟩
    obtain ⟨a,b,c,e⟩ := (lamEff i σ).mp hm
    by_cases ha : lamBrief σ t 0 0
    · by_cases hb : lamBrief σ t y y
      · by_cases hc : lamBrief σ t 0 y
        · have he : ¬lamBrief σ t y 0 := fun hu => ht' ((lamEff i σ).mpr ⟨ha,hb,hc,hu⟩)
          rw [fixedHitOne ht y 0 σ e he]
          linarith only [h1,h2,h3]
        · rw [fixedHitOne ht 0 y σ c hc]
          linarith only [h1,h2,h4]
      · rw [fixedHitOne ht y y σ b hb]
        linarith only [h1,h3,h4]
    · rw [fixedHitOne ht 0 0 σ a ha]
      linarith only [h2,h3,h4]
  · simpa only [diff,ite_eq_right ht',ite_eq_right hm,sub_self,le_refl,true_and] using hn


lemma fixedPrices {d l m k : ℕ} (hd : 1 ≤ d) (i : Fin d) (hm : 1 ≤ m)
    (hma : m ≤ a_loc l) (hak : a_loc l ≤ k) {s R : ℝ} (hs : 1 ≤ s)
    (hw : ∀ x : X d l, avg d l s
      (fun σ => if m ≤ len d l σ x ∧ len d l σ x ≤ k then (1:ℝ) else 0) ≤ R) :
    |pLong d l k s - pLong d l m s| ≤ R ∧
    |lambda_L d l hd s - avg d l s
      (fun σ => if isEffEdge d l m σ (0,i) then (1:ℝ) else 0)| ≤
      (16*(d:ℝ)+6) * R + 8 * Real.exp (-(m:ℝ)) := by
  have hs0 := zero_le_one.trans hs
  have hmk := hma.trans hak
  constructor
  · have hmono : pLong d l k s ≤ pLong d l m s := by
      apply avg_mono d l s hs0
      intro σ
      split_ifs <;> norm_num; omega
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hmono)]
    unfold pLong
    rw [← avg_sub]
    refine le_trans ?_ (hw 0)
    apply avg_mono d l s hs0
    intro σ
    split_ifs <;> norm_num; omega
  let y := eVecT d (l+3) i
  have self : ∀ x : X d l, avg d l s (fixedHit m k x x) ≤ R := by
    intro x
    unfold fixedHit
    simpa only [hasFirstHit_self_iff _ _ hm] using hw x
  have W : 0 ≤ avg d l s (fun σ =>
      if m ≤ len d l σ 0 ∧ len d l σ 0 ≤ k then (1:ℝ) else 0) :=
    avg_nonneg _ _ hs0 fun _ => by split <;> norm_num
  have bound :
      (8 * (d : ℝ) + 2 / s) *
        avg d l s (fun σ => if m ≤ len d l σ 0 ∧ len d l σ 0 ≤ k then (1:ℝ) else 0) +
      4 / s * Real.exp (-(m:ℝ)) ≤
        (8 * (d:ℝ) + 2) * R + 4 * Real.exp (-(m:ℝ)) := by
    exact add_le_add (mul_le_mul (add_le_add_right (div_le_self (by norm_num) hs) _)
      (hw 0) W (by positivity))
      (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hs) (Real.exp_pos _).le)
  have left : avg d l s (fixedHit m k 0 y) ≤
      (8 * (d:ℝ) + 2) * R + 4 * Real.exp (-(m:ℝ)) := by
    unfold fixedHit
    simpa only [y,zero_add] using
      (prob_nn_firstHit_le_Q28 hs hm (0 : X d l) i).trans bound
  have right : avg d l s (fixedHit m k y 0) ≤
      (8 * (d:ℝ) + 2) * R + 4 * Real.exp (-(m:ℝ)) := by
    unfold fixedHit
    simpa only [y,zero_add] using
      (prob_nn_firstHit_rev_le_Q28 hs hm (0 : X d l) i).trans bound
  rw [lamRotate hd i,abs_sub_comm,← avg_sub]
  have hu := fixedCompare (l:=l) hma hak i
  rw [abs_of_nonneg (avg_nonneg d l hs0 (fun σ => (hu σ).1))]
  refine (avg_mono d l s hs0 _ _ (fun σ => (hu σ).2)).trans ?_
  rw [avg_add,avg_add,avg_add]
  exact (add_le_add (add_le_add (add_le_add (self 0) (self y)) left) right).trans_eq (by ring)

lemma fixedWindows {d : ℕ} (hd : 3 ≤ d) (M : ℝ) (m : ℕ) (hm : 4 ≤ m) :
    ∀ᶠ l : ℕ in atTop, ∀ s : ℝ, 1 < s → β₀_Q5 d ≤ s → s ≤ M →
      let k := ⌊Real.sqrt (V d l : ℝ)⌋₊
      m ≤ a_loc l ∧ a_loc l ≤ k ∧
      ∀ x : X d l, avg d l s
        (fun σ => if m ≤ len d l σ x ∧ len d l σ x ≤ k then (1:ℝ) else 0) ≤
        |C_win_up_cov d M| * (Φ_fn d m + 1/((l+3:ℕ):ℝ)) := by
  let B := 4 * (B_boot d M * (k_boot d M:ℝ))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (m^(8*d)),
    eventually_ge_atTop (L₀_Q5 d M),eventually_ge_atTop ⌈B⌉₊] with l hl hml hlM hlB
  intro s hs hb hsM k
  obtain ⟨ha,hroot,hbig⟩ := etaCut hd hl
  have hsmall : m ≤ a_loc l := by
    by_contra! hma
    have hleft : (a_loc l + 1)^(8*d) ≤ l :=
      (Nat.pow_le_pow_left hma _).trans hml
    have hr : l ≤ V d l :=
      (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega : d ≠ 0) _)
    exact (hbig.trans_le hleft).not_ge hr
  have hak : a_loc l ≤ k := ha.trans (Nat.le_floor hroot)
  refine ⟨hsmall,hak,?_⟩
  intro x
  have hmk := hsmall.trans hak
  have hV : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk : (k:ℝ) ≤ Real.sqrt (V d l : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hkpos : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkv : k ≤ V d l := by
    have one : 1 ≤ (V d l:ℝ) := by exact_mod_cast V_pos d l
    exact Nat.cast_le.mp (hk.trans ((Real.sqrt_le_left hV.le).mpr (le_self_pow₀ one (by decide))))
  have hprod : ∀ c : ℝ, c ≤ Real.sqrt (V d l:ℝ) → c*(k:ℝ) ≤ V d l :=
    fun _ hc => (mul_le_mul hc hk hkpos.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hV.le)
  have hq : B_boot d s * (k_boot d s:ℝ) / (V d l:ℝ) ≤ 1/(4*(k:ℝ)) := by
    rw [div_le_div_iff₀ hV (by positivity),one_mul,mul_left_comm,← mul_assoc]
    apply hprod
    have hs0 := zero_lt_one.trans hs
    have hB : 0 ≤ B_boot d M := div_nonneg (zero_le_one.trans (C0_boot_ge_one d))
      (p_boot_pos (hs0.trans_le hsM)).le
    refine le_trans (b:=B) ?_ ((Nat.le_ceil B).trans
      ((Nat.cast_le.mpr (show ⌈B⌉₊ ≤ l+3 by omega)).trans hroot))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (B_boot_mono_cov d hs0 hsM)
      (Nat.cast_le.mpr (k_boot_mono_cov d hs0 hsM)) (Nat.cast_nonneg _) hB) (by norm_num)
  have hsize : L₀_Q5 d s ≤ l+3 := (L₀_Q5_mono_cov d hs.le hsM).trans (by omega)
  refine (prob_cycle_window_le hd hb hsize hm hmk hkv hq x).trans ?_
  apply mul_le_mul ((C_win_le_up_cov hd ((sixteen_le_β₀_Q5 d).trans hb) hsM).trans (le_abs_self _))
    (add_le_add_right _ _) (add_nonneg (Φ_fn_pos d (Nat.cast_nonneg _)).le (by positivity))
    (abs_nonneg _)
  rw [div_le_div_iff₀ hV (by positivity),one_mul,mul_comm]
  exact hprod _ hroot

lemma fixedCut {d : ℕ} (hd : 3 ≤ d) (M : ℝ) (i : Fin d) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ l : ℕ in atTop, ∀ s : ℝ, 1 < s → β₀_Q5 d ≤ s → s ≤ M →
      |eta_L d l s - pLong d l m s| ≤ ε ∧
      |lambda_L d l (by omega) s - avg d l s
        (fun σ => if isEffEdge d l m σ (0,i) then (1:ℝ) else 0)| ≤ ε := by
  let D := |C_win_up_cov d M|
  let A := 16*(d:ℝ)+6
  have c : Tendsto (fun m : ℕ => Φ_fn d m) atTop (𝓝 0) := by
    have h3 : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold Φ_fn
    rw [show 2 - (d:ℝ) = -((d:ℝ) - 2) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp (zLim.comp tendsto_natCast_atTop_atTop)
  have e : Tendsto (fun m : ℕ => Real.exp (-(m:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ce := ((c.const_mul D).const_mul A).add (e.const_mul 8)
  rw [mul_zero,mul_zero,mul_zero,zero_add] at ce
  obtain ⟨m,hm,hmε⟩ := ((eventually_ge_atTop 4).and (ce.eventually_lt_const hε)).exists
  have r : Tendsto (fun l : ℕ => 1/((l+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_iff_nat 3).mpr tendsto_id))
  have lim := (((r.const_add (Φ_fn d m)).const_mul D).const_mul A).add_const
    (8*Real.exp (-(m:ℝ)))
  rw [add_zero] at lim
  refine ⟨m,?_⟩
  filter_upwards [fixedWindows hd M m hm,lim.eventually_lt_const hmε] with l hw hprice
  intro s hs hb hsM
  obtain ⟨hma,hak,hw'⟩ := hw s hs hb hsM
  obtain ⟨hp,hlam⟩ := fixedPrices (by omega : 1 ≤ d) i (by omega : 1 ≤ m) hma hak hs.le hw'
  refine ⟨hp.trans (le_trans ?_ hprice.le),hlam.trans hprice.le⟩
  have hA : 1 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hD : 0 ≤ D := abs_nonneg _
  have hc := Φ_fn_pos d (Nat.cast_nonneg m)
  exact (le_mul_of_one_le_left (mul_nonneg hD (add_nonneg hc.le (by positivity))) hA).trans
    (le_add_of_nonneg_right (by positivity))

end Usha414

namespace Usha414

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel NearestArcPrep PoissonInsertion LocalRateAndBoxQ3 BallDecouplingQ31
open Finset
open scoped Classical

noncomputable def ftEdges {d l : ℕ} (v : X d l) : Finset (E d l) :=
  (touchSet d l v).image (edgeEnum d l)

lemma ftNet {d l n : ℕ} (v : X d l) (w : Fin n → E d l)
    (hw : ∀ i, w i ∉ ftEdges v) : net d l n w v = v := by
  have h (i : Fin n) : step d l (w i) v = v := by
    have ht : ¬edgeTouch d l (w i) v := by
      intro h
      apply hw i
      obtain ⟨j,hj⟩ := (edgeEnum d l).surjective (w i)
      exact mem_image.mpr ⟨j,mem_touchSet.mpr (hj.symm ▸ h),hj⟩
    exact Equiv.swap_apply_of_ne_of_ne (fun a => ht (Or.inl a)) (fun a => ht (Or.inr a))
  unfold net
  induction List.finRange n with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,h]

lemma ftObs {d l m : ℕ} (x y : X d l)
    (P : Equiv.Perm (X d l) → Prop) [DecidablePred P]
    (ho : ∀ σ τ : Equiv.Perm (X d l),
      (∀ j ≤ m, (σ : X d l → X d l)^[j] x = (τ : X d l → X d l)^[j] x) →
      (∀ j ≤ m, (σ : X d l → X d l)^[j] y = (τ : X d l → X d l)^[j] y) → (P σ ↔ P τ))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |avg d l s (fun σ => if P σ then (1:ℝ) else 0) -
      avg d l t (fun σ => if P σ then (1:ℝ) else 0)| ≤ 4*(d:ℝ)*m*|s-t| := by
  let f (σ : Equiv.Perm (X d l)) : ℝ := if P σ then 1 else 0
  have inc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |avg d l b f - avg d l a f| ≤ 4*(d:ℝ)*m*(b-a) := by
    have hu := sub_nonneg.mpr hab
    rw [show avg d l b f = avg d l (a+(b-a)) f by rw [add_sub_cancel]]
    rw [avg_split_right d l ha hu, ← avg_sub]
    refine (avg_abs_le d l ha _).trans
      ((avg_mono d l a ha _ (fun _ => 4*(d:ℝ)*m*(b-a)) ?_).trans_eq (avg_const _ _ _ _))
    intro σ
    let U (v : X d l) (j : ℕ) := ftEdges ((σ : X d l → X d l)^[j] v)
    let S := (range m).biUnion (fun j => U x j ∪ U y j)
    have hcard : (S.card : ℝ) ≤ 4*(d:ℝ)*m := by
      have hU (v j) : (U v j).card ≤ 2*d :=
        card_image_le.trans (card_touchSet_le d l _)
      have hc : S.card ≤ 4*d*m := by
        refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _j ∈ range m, (2*d + 2*d) := sum_le_sum fun j _ =>
            (card_union_le _ _).trans (Nat.add_le_add (hU x j) (hU y j))
          _ = _ := by simp; ring
      exact_mod_cast hc
    rw [← avg_const d l (b-a) (f σ), ← avg_sub]
    refine (avg_abs_le d l hu _).trans ?_
    rw [avg_eq_seqAvg]
    refine le_trans ?_ ((seqAvg_not_avoid_le S hu).trans
      (mul_le_mul_of_nonneg_right hcard hu))
    apply seqAvg_le_seqAvg d l hu zero_le_one
    · intro n w; unfold f; split_ifs <;> norm_num
    · intro n w; split_ifs <;> norm_num
    intro n w
    split_ifs with havoid
    · have avoid := (subseqIn_eq_nil_iff S n w).mp havoid
      have hfix (v : X d l) (hv : ∀ j, U v j ⊆ U x j ∪ U y j) (j : ℕ) (hj : j ≤ m) :
          ((σ * net d l n w : Equiv.Perm (X d l)) : X d l → X d l)^[j] v =
            (σ : X d l → X d l)^[j] v := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega),
            Equiv.Perm.mul_apply]
          exact congrArg σ (ftNet _ w fun i hi =>
            avoid i (mem_biUnion.mpr ⟨j,mem_range.mpr hj,hv j hi⟩))
      have hh := ho (σ * net d l n w) σ
        (hfix x (fun _ => subset_union_left)) (hfix y (fun _ => subset_union_right))
      simp only [f,hh,sub_self,abs_zero,le_refl]
    · unfold f; split_ifs <;> norm_num
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr h)]
    exact inc s t hs h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact inc t s ht h

lemma ftBrief {d l m : ℕ} {x : X d l} {σ τ : Equiv.Perm (X d l)}
    (h : ∀ j ≤ m, (σ : X d l → X d l)^[j] x = (τ : X d l → X d l)^[j] x)
    (y : X d l) : Usha411.lamBrief σ m x y ↔ Usha411.lamBrief τ m x y := by
  unfold Usha411.lamBrief
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [h j hj]

lemma fixTime {d : ℕ} (l m : ℕ) (i : Fin d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |pLong d l m s - pLong d l m t| ≤ 4*(d:ℝ)*m*|s-t| ∧
    |avg d l s (fun σ => if isEffEdge d l m σ (0,i) then (1:ℝ) else 0) -
      avg d l t (fun σ => if isEffEdge d l m σ (0,i) then (1:ℝ) else 0)| ≤
      4*(d:ℝ)*m*|s-t| := by
  constructor
  · refine ftObs (d := d) (l := l) (m := m) 0 0 (fun σ => m < len d l σ 0) ?_ hs ht
    intro σ τ hx _
    rw [lt_len_iff_iter_ne,lt_len_iff_iter_ne]
    exact ftBrief hx 0
  · refine ftObs (d := d) (l := l) (m := m) 0 (eVecT d (l+3) i)
      (fun σ => isEffEdge d l m σ (0,i)) ?_ hs ht
    intro σ τ hx hy
    rw [Usha411.lamEff,Usha411.lamEff,ftBrief hx,ftBrief hy,ftBrief hx,ftBrief hy]

end Usha414

namespace Usha414

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LocalRateAndBoxQ3 BoxVarianceQ5 BallDecouplingQ31
open Filter Topology
open scoped Classical

lemma shiftTriangle {x y X Y r ε : ℝ} (hx : |x-X| ≤ ε/3)
    (hy : |y-Y| ≤ ε/3) (hd : |X-Y| ≤ r) (hr : r < ε/3) : |x-y| < ε := by
  rw [abs_sub_comm] at hy
  linarith only [hx,hy,hd,hr,abs_sub_le x X y, abs_sub_le X Y y]

section


lemma paramShift {d : ℕ} (hd : 3 ≤ d) (M : ℝ) (i : Fin d) (β : ℝ) (hb : 1 < β)
    (hb0 : β₀_Q5 d ≤ β) (hM : β < M) (s : ℕ → ℝ) (hs : ∀ l, 0 ≤ s l)
    (ht : Tendsto s atTop (𝓝 β)) (he : ∀ᶠ l in atTop, β₀_Q5 d ≤ s l) :
    Tendsto (fun l => eta_L d l (s l) - eta_L d l β) atTop (𝓝 0) ∧
    Tendsto (fun l => lambda_L d l (by omega) (s l) - lambda_L d l (by omega) β) atTop (𝓝 0) := by
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ l in atTop, |eta_L d l (s l) - eta_L d l β| < ε ∧
      |lambda_L d l (by omega) (s l) - lambda_L d l (by omega) β| < ε := by
    have hε' : 0 < ε/3 := by positivity
    obtain ⟨m,hm⟩ := fixedCut hd M i (ε/3) hε'
    have hsmall : Tendsto (fun l => 4*(d:ℝ)*m*|s l-β|) atTop (𝓝 0) := by
      simpa using ((ht.sub_const β).abs.const_mul (4*(d:ℝ)*m))
    filter_upwards [hm, he, ht.eventually (lt_mem_nhds hb), ht.eventually (gt_mem_nhds hM),
      hsmall.eventually (gt_mem_nhds hε')] with l hcut hlo h1 hup hsm
    obtain ⟨h₁,h₂⟩ := hcut (s l) h1 hlo hup.le
    obtain ⟨h₃,h₄⟩ := hcut β hb hb0 hM.le
    obtain ⟨h₅,h₆⟩ := fixTime l m i (hs l) (zero_le_one.trans hb.le)
    exact ⟨shiftTriangle h₁ h₃ h₅ hsm, shiftTriangle h₂ h₄ h₆ hsm⟩
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε => (h ε hε).mono fun l hl => ?_
    simpa only [Real.dist_eq, sub_zero] using hl.1
  · refine Metric.tendsto_nhds.mpr fun ε hε => (h ε hε).mono fun l hl => ?_
    simpa only [Real.dist_eq, sub_zero] using hl.2

end

end Usha414

namespace Usha414

open MeasureTheory RefreshPath
open scoped Classical

def Col (u : Y → ℝ) : Prop :=
    Measurable (fun x : {x : Y // State x} => u x.val) ∧ ∀ x, State x → |u x| ≤ 1

lemma colCut {u : Y → ℝ} (hu : Col u) (i : ℕ) :
    Measurable (fun p : {x : Y // State x} × ℝ => u (rank (cut p.1.val i (clip p.2)))) := by
  let toS : {x : Y // State x} → simplex := fun x => ⟨x.val, state_mem x.property⟩
  have hS : Continuous toS := continuous_subtype_val.subtype_mk _
  have hp : Continuous (fun p : {x : Y // State x} × ℝ => (toS p.1,p.2)) :=
    (hS.comp continuous_fst).prodMk continuous_snd
  have h := (cut_cont i).comp hp
  exact hu.1.comp (h.measurable.subtype_mk
    (h := fun p => rank_state (cut_nn p.1.property.2.1 i (clip_mem p.2))
      (cut_sum p.1.property.2.2 i (clip p.2))))

lemma colPay {u : Y → ℝ} (hu : Col u) (i j : ℕ) :
    Measurable (fun x : {x : Y // State x} => payoff u x.val i j) := by
  by_cases hij : i = j
  · subst j
    simp only [payoff_diag, intervalIntegral.integral_of_le zero_le_one]
    exact ((colCut hu i).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0:ℝ) 1))).measurable
  · simp only [payoff, ite_eq_right hij]
    have h : Continuous (fun x : {x : Y // State x} => rank (join x.val i j)) :=
      (join_cont hij).comp (show Continuous (fun x : {x : Y // State x} =>
        (⟨x.val,state_mem x.property⟩ : simplex)) from continuous_subtype_val.subtype_mk _)
    exact hu.1.comp (h.measurable.subtype_mk
      (h := fun x => rank_state (join_nn x.property.2.1 i j) (join_sum x.property.2.2 hij)))

lemma colStep {u : Y → ℝ} (hu : Col u) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Col (op p u) := by
  have hk : Measurable (fun x : {x : Y // State x} => kernel u x.val) := by
    have hi (i : ℕ) : Measurable (fun x : {x : Y // State x} => x.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    exact Measurable.tsum fun i => Measurable.tsum fun j =>
      ((hi i).mul (hi j)).mul (colPay hu i j)
  exact ⟨(measurable_const.mul hu.1).add (measurable_const.mul hk),
    fun x hx => Usha411.prefixMix hp hp' (hu.2 _ hx) (TothMixing.K_bound_state hu.2 hx)⟩

lemma colIntegrable {u : Y → ℝ} (hu : Col u) {Θ : Type} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsFiniteMeasure ν] {P : Θ → Y} (hP : Measurable P)
    (hst : ∀ᵐ θ ∂ν, State (P θ)) : Integrable (fun θ => u (P θ)) ν := by
  have hm := hu.1.dite (measurable_const (a := (0:ℝ))) TothMixing.measurableSet_state
  have ha : AEMeasurable (fun θ => u (P θ)) ν := by
    apply (hm.comp hP).aemeasurable.congr
    filter_upwards [hst] with θ hθ
    exact dite_eq_left (show P θ ∈ {x | State x} from hθ)
  exact Integrable.of_bound ha.aestronglyMeasurable 1 (hst.mono fun θ hθ =>
    (Real.norm_eq_abs _).trans_le (hu.2 _ hθ))

lemma colMean {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsFiniteMeasure ν]
    (hν : ν.real Set.univ = 1) {F G : Θ → ℝ} (hf : Integrable F ν) (hg : Integrable G ν)
    {ε : ℝ} (h : ∀ᵐ x ∂ν, |F x-G x| ≤ ε) :
    |(∫ x, F x ∂ν) - ∫ x, G x ∂ν| ≤ ε := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (h.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)).trans_eq (by rw [hν,mul_one])

lemma colDiag {u : Y → ℝ} (hu : Col u) {x : Y} (hx : State x) (i : ℕ) :
    Integrable (fun t => u (rank (cut x i (clip t))))
      (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  have hsm : Measurable (fun _ : ℝ => (⟨x,hx⟩ : {x : Y // State x})) := measurable_const
  have hm := (colCut hu i).comp (hsm.prodMk measurable_id)
  have h : Measurable (fun t => u (rank (cut x i (clip t)))) := hm
  exact Integrable.of_bound h.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t =>
    (Real.norm_eq_abs _).trans_le (hu.2 _
      (rank_state (cut_nn hx.2.1 i (clip_mem t)) (cut_sum hx.2.2 i (clip t)))))

lemma colDiff {u v : Y → ℝ} (hu : Col u) (hv : Col v) {ε : ℝ}
    (he : ∀ x, State x → |u x-v x| ≤ ε) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : Y) (hx : State x) : |op p u x-op p v x| ≤ ε := by
  refine Usha411.prefixMixDiff hp hp' (he x hx) ?_
  rw [kernel_eq,kernel_eq,← pair_sub (state_mem hx) (TothMixing.payoff_bound_state hu.2 hx)
    (TothMixing.payoff_bound_state hv.2 hx)]
  apply pair_bound (state_mem hx)
  intro i j
  by_cases hij : i = j
  · subst j
    rw [payoff_diag,payoff_diag, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    apply colMean _ (colDiag hu hx i) (colDiag hv hx i)
    · exact Filter.Eventually.of_forall fun t => he _
        (rank_state (cut_nn hx.2.1 i (clip_mem t)) (cut_sum hx.2.2 i (clip t)))
    · simp [Measure.real]
  · simp only [payoff, ite_eq_right hij]
    exact he _ (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))

noncomputable def colFold {I : Type} (p η : ℝ) (f : I → Y → ℝ) (l : List I) : Y → ℝ :=
  l.foldr (fun j (u : Y → ℝ) x => f j (fun i => η*x i) * op p u x) (fun _ => 1)

lemma colOK {I : Type} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (η : ℝ)
    {f : I → Y → ℝ} (hf : ∀ j, Measurable (f j) ∧ ∀ x, |f j x| ≤ 1)
    (l : List I) : Col (colFold p η f l) := by
  induction l with
  | nil => exact ⟨measurable_const,fun _ _ => abs_one.le⟩
  | cons j t ih =>
    have hu := colStep ih hp hp'
    have hm : Measurable (fun x : {x : Y // State x} => fun i => η*x.val i) :=
      Measurable.of_eval fun i => measurable_const.mul
        ((measurable_pi_apply i).comp measurable_subtype_coe)
    refine ⟨((hf j).1.comp hm).mul hu.1,?_⟩
    intro x hx
    change |f j _ * op p (colFold p η f t) x| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hf j).2 _)).trans (hu.2 _ hx)

lemma colFoldDiff {I : Type} {p η ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1) {f g : I → Y → ℝ}
    (hf : ∀ j, Measurable (f j) ∧ ∀ x, |f j x| ≤ 1)
    (hg : ∀ j, Measurable (g j) ∧ ∀ x, |g j x| ≤ 1)
    (hd : ∀ j x, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → |f j x-g j x| ≤ ε)
    (l : List I) (x : Y) (hx : State x) :
    |colFold p η f l x-colFold p η g l x| ≤ (l.length:ℝ)*ε := by
  induction l generalizing x with
  | nil => simp [colFold]
  | cons j t ih =>
    let u := op p (colFold p η f t) x
    let v := op p (colFold p η g t) x
    let z := fun i => η*x i
    have hF := colOK hp hp' η hf t
    have hG := colOK hp hp' η hg t
    have hb : |u| ≤ 1 := (colStep hF hp hp').2 x hx
    have hi : |u-v| ≤ (t.length:ℝ)*ε := colDiff hF hG ih hp hp' _ hx
    have hz : |f j z - g j z| ≤ ε := hd j z fun i =>
      ⟨mul_nonneg he (hx.2.1 i),
        (mul_le_of_le_one_left (hx.2.1 i) he').trans (unit (state_mem hx) i)⟩
    change |f j z * u - g j z * v| ≤ _
    rw [show f j z * u - g j z * v = g j z * (u-v) + (f j z - g j z)*u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ((hg j).2 _)).trans hi)
      ((mul_le_of_le_one_right (abs_nonneg _) hb).trans hz)

noncomputable def idealMean {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    (P : Θ → Y) (lam η : ℝ) (n : ℕ) (f : Fin (n+1) → Y → ℝ) : ℝ :=
  ∫ θ, colFold lam η f (List.finRange (n+1)) (P θ) ∂ν

lemma idealDiff {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (P : Θ → Y) (hP : Measurable P) (hst : ∀ᵐ θ ∂ν, State (P θ))
    (lam η : ℝ) (hl : 0 ≤ lam) (hl' : lam ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1)
    (n : ℕ) (f g : Fin (n+1) → Y → ℝ) (ε : ℝ)
    (hf : ∀ j, Measurable (f j) ∧ ∀ x, |f j x| ≤ 1)
    (hg : ∀ j, Measurable (g j) ∧ ∀ x, |g j x| ≤ 1)
    (hd : ∀ j x, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → |f j x-g j x| ≤ ε) :
    |idealMean ν P lam η n f - idealMean ν P lam η n g| ≤ ((n:ℝ)+1)*ε := by
  let l := List.finRange (n+1)
  refine colMean (by simp) (colIntegrable (colOK hl hl' η hf l) hP hst)
    (colIntegrable (colOK hl hl' η hg l) hP hst) ?_
  exact hst.mono fun θ hθ => (colFoldDiff hl hl' he he' hf hg hd l _ hθ).trans_eq
    (by simp [l])

lemma colScale (u : Y → ℝ) (p c : ℝ) (x : Y) :
    op p (fun z => c*u z) x = c * op p u x := by
  have h (i j) : payoff (fun z => c*u z) x i j = c * payoff u x i j := by
    unfold payoff
    split
    · exact intervalIntegral.integral_const_mul _ _
    · rfl
  have hc : kernel (fun z => c*u z) x = c * kernel u x := by
    unfold kernel
    simp only [h, mul_left_comm (x _ * x _) c, tsum_mul_left]
  rw [op,op,hc]
  ring

lemma colFoldScale {I : Type} (lam η : ℝ) (f : I → Y → ℝ) (a : ℝ) (l : List I) :
    colFold lam η (fun j x => a*f j x) l = fun x => a^l.length * colFold lam η f l x := by
  induction l with
  | nil => simp [colFold]
  | cons j l ih =>
    funext x
    change a * f j (fun k => η*x k) * op lam (colFold lam η (fun i z => a*f i z) l) x =
      a^(j::l).length * (f j (fun k => η*x k) * op lam (colFold lam η f l) x)
    rw [ih,colScale,List.length_cons,pow_succ]
    ring

lemma idealScale {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (P : Θ → Y)
    (lam η : ℝ) (n : ℕ) (f : Fin (n+1) → Y → ℝ) (a : ℝ) :
    idealMean ν P lam η n (fun j x => a*f j x) = a^(n+1) * idealMean ν P lam η n f := by
  unfold idealMean
  simp only [colFoldScale, List.length_finRange, integral_const_mul]

end Usha414

namespace Usha414

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion
open Finset MeasureTheory Filter Topology
open RefreshPath (Y State)

noncomputable def joint (d l n : ℕ) (s : ℝ) (f : Fin (n+1) → Y → ℝ) : ℝ :=
  avg d l s (fun σ =>
    (∑ e : Fin n → E d l, ∏ j : Fin (n+1), f j (ranks d l
      ((((List.finRange n).take j.val).map (fun i => step d l (e i))).reverse.prod*σ))) /
      ((d:ℝ)*V d l)^n)

lemma jointScale (d l n : ℕ) (s : ℝ) (f : Fin (n+1) → Y → ℝ) (a : ℝ) :
    joint d l n s (fun j x => a*f j x) = a^(n+1) * joint d l n s f := by
  unfold joint
  rw [← avg_mul_const]
  apply congrArg (avg d l s)
  funext σ
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_sum, mul_div_assoc]

lemma jointCube {d l : ℕ} (σ : Equiv.Perm (X d l)) (i : ℕ) :
    ranks d l σ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold ranks
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr ?_⟩
  exact Nat.cast_le.mpr (Finset.sup_le fun j hj => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))

lemma jointDiff {d l n : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (f g : Fin (n+1) → Y → ℝ) (ε : ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (hg : ∀ j x, |g j x| ≤ 1)
    (h : ∀ j x, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → |f j x - g j x| ≤ ε) :
    |joint d l n s f - joint d l n s g| ≤ ((n:ℝ)+1)*ε := by
  unfold joint
  rw [← avg_sub]
  refine (avg_abs_le d l hs _).trans ((avg_mono d l s hs _
    (fun _ => ((n:ℝ)+1)*ε) ?_).trans_eq (avg_const _ _ _ _))
  intro σ
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos
    (by positivity : 0 < ((d:ℝ)*V d l)^n), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun _ => ((n:ℝ)+1)*ε) ?_).trans_eq ?_)
  · intro e _
    refine (Usha411.prefDiff _ _ (fun j => hf j _) (fun j => hg j _)).trans ?_
    exact (sum_le_sum (g := fun _ => ε) (fun j _ => h j _ (jointCube _))).trans_eq (by simp)
  · rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,card_E,nsmul_eq_mul]
    push_cast
    ring

lemma contJoint {d : ℕ} (hd : 3 ≤ d) (s : ℕ → ℝ) (hs : ∀ l, 0 ≤ s l)
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (P : Θ → Y) (hP : Measurable P) (hst : ∀ᵐ θ ∂ν, State (P θ))
    (lam η : ℝ) (hl : 0 ≤ lam) (hl' : lam ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1)
    (n : ℕ)
    (htest : ∀ (f : Fin (n+1) → Y → ℝ) (c : Fin (n+1) → ℝ), (∑ j, c j) ≤ 1 →
      (∀ j, 0 ≤ c j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
       ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ c j*r) →
      Tendsto (fun l => joint d l n (s l) f) atTop (𝓝 (idealMean ν P lam η n f)))
    (f : Fin (n+1) → Y → ℝ) (hf : ∀ j, Continuous (f j) ∧ ∀ x, |f j x| ≤ 1) :
    Tendsto (fun l => joint d l n (s l) f) atTop (𝓝 (idealMean ν P lam η n f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/4) / ((n:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : ((n:ℝ)+1)*δ = ε/4 := mul_div_cancel₀ _ (by positivity)
  choose g L hL hgm hgb hgl ha using
    (fun j => cubeApprox (f j) (hf j).1 1 (hf j).2 δ hδ)
  let A := 1 / (1 + ∑ j, L j)
  have hnn : 0 ≤ ∑ j, L j := sum_nonneg fun i _ => hL i
  have hp : 0 < A := by unfold A; positivity
  have hu : A ≤ 1 := (div_le_one (by positivity : 0 < 1 + ∑ j, L j)).mpr
    (le_add_of_nonneg_right hnn)
  have hb : (∑ j, A * L j) ≤ 1 := by
    rw [← mul_sum]
    unfold A
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  have scaled := htest (fun j x => A*g j x) (fun j => A*L j) hb (by
    intro j
    refine ⟨mul_nonneg hp.le (hL j), measurable_const.mul (hgm j), ?_, ?_⟩
    · intro x
      rw [abs_mul, abs_of_pos hp]
      exact (mul_le_of_le_one_right hp.le (hgb j x)).trans hu
    · intro x y r hr
      rw [← mul_sub, abs_mul, abs_of_pos hp, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgl j x y r hr) hp.le)
  simp only [jointScale, idealScale] at scaled
  have hconv := scaled.const_mul (A^(n+1))⁻¹
  simp only [inv_mul_cancel_left₀ (pow_ne_zero (n+1) hp.ne')] at hconv
  have hi := idealDiff ν P hP hst lam η hl hl' he he' n f g δ
    (fun j => ⟨(hf j).1.measurable, (hf j).2⟩) (fun j => ⟨hgm j,hgb j⟩) ha
  rw [abs_sub_comm, hδ'] at hi
  filter_upwards [Metric.tendsto_nhds.mp hconv (ε/4) (by positivity)] with l ht
  rw [Real.dist_eq] at ht ⊢
  have hj := jointDiff (l := l) hd (hs l) f g δ (fun j => (hf j).2) hgb ha
  rw [hδ'] at hj
  exact (abs_sub_le _ (joint d l n (s l) g) _).trans_lt
    ((add_le_add hj ((abs_sub_le _ (idealMean ν P lam η n g) _).trans
      (add_le_add ht.le hi))).trans_lt (by linarith only [hε]))

end Usha414

namespace Usha414

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Usha411
open scoped Classical

lemma volumeDecay (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun l => (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) atTop (𝓝 0) := by
  have ht : Tendsto (fun l => (V d l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop (n := d) (by omega)).comp (tendsto_add_atTop_nat 3))
  exact (tendsto_rpow_neg_atTop (chi_exp_pos hd)).comp (zLim.comp ht)


lemma enoughSteps {n : ℕ} {s P R : ℝ} (hs : 0 < s) (hb : 1/s ≤ P*R)
    (h : 4*(n:ℝ)*(P*R) < 1) : (n:ℝ) ≤ s/4 := by
  have h' := (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 4*n by positivity)).trans h.le
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hs, one_mul] at h'
  linarith only [h']

lemma combine {J B A I P L T R s w x y e u v g m z : ℝ} (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hJ : |J-B| ≤ (14*P+30)*w/s)
    (hB : |B-A| ≤ w*(|e-u|+2*|g-m|))
    (hA : |A-I| ≤ 27*w/s)
    (hη : |x-v| ≤ T*R) (hp : |v-u| ≤ L*R) (hlam : |y-m| ≤ L*R)
    (hball : |g-z| ≤ 1/s) (hr : 1/s ≤ P*R) :
    |J-I| ≤ ((14*P+59)*P+T+3*L)*w*R + w*(|e-x|+2*|z-y|) := by
  have he := (abs_sub_le e x u).trans (add_le_add (le_refl _)
    ((abs_sub_le x v u).trans (add_le_add hη hp)))
  have hg := (abs_sub_le g z m).trans (add_le_add hball
    ((abs_sub_le z y m).trans (add_le_add (le_refl _) hlam)))
  have hu := (abs_sub_le J B I).trans (add_le_add hJ
    ((abs_sub_le B A I).trans (add_le_add (hB.trans
      (mul_le_mul_of_nonneg_left (add_le_add he
        (mul_le_mul_of_nonneg_left hg (by norm_num))) hw)) hA)))
  apply hu.trans
  calc
    _ = (14*P+59)*w*(1/s) + (T+3*L)*w*R + w*(|e-x|+2*|z-y|) := by ring
    _ ≤ (14*P+59)*w*(P*R) + (T+3*L)*w*R + w*(|e-x|+2*|z-y|) :=
      (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hr (by positivity)) _) _)
    _ = _ := by ring

end Usha414

section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Usha411
open scoped Classical
open Usha414

theorem Conjectures.EdgePublic.TothCoupledClockSkeleton : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let H := fun (t : ℝ) (f : Y → ℝ) (x : Y) =>
 Real.exp (-t) * ∑' j : ℕ, t^j / (j.factorial : ℝ) * (K^[j] f) x
let mean := fun (f : Y → ℝ) => ∫ θ, f (P θ) ∂ν
let cov := fun (t : ℝ) (f g : Y → ℝ) =>
 mean (fun x => (f x-mean f)*(H t g x-mean g))

let joint := fun (l n : ℕ) (s : ℝ) (f : Fin (n+1) → Y → ℝ) =>
 avg l s (fun σ =>
 ((∑ e : Fin n → E l, ∏ j : Fin (n+1), f j (ranks l
  ((((List.finRange n).take j.val).map (fun i => step l (e i))).reverse.prod*σ))) /
  ((d:ℝ)*V l)^n))
let ideal := fun (n : ℕ) (f : Fin (n+1) → Y → ℝ) =>
 mean ((List.finRange (n+1)).foldr (fun j (u : Y → ℝ) => fun x =>
 f j (fun k => η*x k)*((1-lam)*u x+lam*K u x)) (fun _ => 1))

∀ (s : ℕ → ℝ), (∀ l, 0 ≤ s l) → Filter.Tendsto s Filter.atTop (nhds β) →
∀ (n : ℕ) (f : Fin (n+1) → Y → ℝ),
 (∀ j, Continuous (f j) ∧ ∀ x, |f j x| ≤ 1) →
 Filter.Tendsto (fun l => joint l n (s l) f) Filter.atTop (nhds (ideal n f)))) := by


  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hb' : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b+1,by linarith,?_⟩
  intro β hbβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hp quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
    X₁ E₁ V₁ st₁ net₁ avg₁ len₁ above₁ ranks₁
    Θ ms ν hν U P hU hP hu hlaw hP' Y₁ sort K H mean cov joint₀ ideal
    s hs ht n f₀ hf₀
  have hβ : 1 < β := by linarith
  have hβb : b < β := by linarith
  have hb0 : β₀_Q5 d ≤ β := by linarith only [hb,hbβ]
  have he : 0 ≤ η := ENNReal.toReal_nonneg
  have he' : η ≤ 1 := measureReal_le_one
  have hl : 0 ≤ lam := ENNReal.toReal_nonneg
  have hl' : lam ≤ 1 := measureReal_le_one
  refine Usha414.contJoint hd s hs ν P hP (RefreshPath.initial_states hu hlaw hP')
    lam η hl hl' he he' n ?_ f₀ hf₀
  intro f a ha hf
  have hbl (j) : bl (f j) := by
    have hj : a j ≤ 1 := (Finset.single_le_sum (f := a)
      (fun i _ => (hf i).1) (Finset.mem_univ j)).trans ha
    exact ⟨(hf j).2.2.1,fun x y r h =>
      ((hf j).2.2.2 x y r h).trans (mul_le_of_le_one_left ((abs_nonneg _).trans (h 0)) hj)⟩
  let M := β+1
  have hM : β < M := lt_add_one _
  obtain ⟨P₀,c,N₀,hP₀,hc,_,hsp⟩ := hw (hβb.trans hM)
  obtain ⟨L,hL,N₁,hla⟩ := lambdaRate hd M
  obtain ⟨T,hT,N₂,het⟩ := etaWindow hd M
  have hgt := ht.eventually (lt_mem_nhds hβb)
  obtain ⟨heta,hlam⟩ := paramShift hd M i β hβ hb0 hM s hs ht
    (hgt.mono fun _ hb' => by linarith only [hb,hb'])
  let R := fun l => Z_fn (V d l : ℝ) ^ (-chi_exp d)
  let w := 1+(n:ℝ)
  have hdec : Tendsto R atTop (𝓝 0) := volumeDecay d hd
  have hdec' := (hdec.const_mul P₀).const_mul (4*(n:ℝ))
  simp only [mul_zero] at hdec'
  have lim := (hdec.const_mul (((14*P₀+59)*P₀+T+3*L)*w)).add
    ((heta.abs.add (hlam.abs.const_mul 2)).const_mul w)
  simp only [abs_zero,mul_zero,add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [eventually_ge_atTop (N₀+N₁+N₂), hgt,
    ht.eventually_lt_const hM, hdec'.eventually_lt_const zero_lt_one]
    with l hN hbS hSM hsmall
  rw [Real.dist_eq]
  have spec := hsp l (s l) (by omega) hbS.le hSM.le
  have hk : 0 < Real.sqrt (k_param d l : ℝ) :=
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (by have := spec.hk_ge16; omega))
  have hn := enoughSteps (n := n) hk spec.hinv_sqrt_k hsmall
  obtain ⟨hla',heta'⟩ := hla l β (by omega) hβ hb0 hM.le Ω μ bells hr hm hp π hπ hpath i
  have hj := jointPrefix hd (hs l) spec hn f a ha hf
  have hh := changeFold (k := k_param d l) (by have := spec.hk_ge16; omega)
    _ lam _ η (hc.le.trans spec.hlam_lo) spec.hlam_hi hl hl'
    ((by norm_num : (0:ℝ) ≤ 1/4).trans spec.heta_lo) spec.heta_hi he he' f hbl
  have hi := prefixIdeal _ spec.hk_ge16 lam hl hl' η he he' n hn f a ha hf
    Θ ν U P hU hP hu hlaw hP'
  exact Usha414.combine (by positivity : 0 ≤ 1+(n:ℝ)) hP₀.le hj hh hi
    (het l β (by omega) hβ hb0 hM.le) heta' hla' (topBall spec (hs l)) spec.hinv_sqrt_k

end
