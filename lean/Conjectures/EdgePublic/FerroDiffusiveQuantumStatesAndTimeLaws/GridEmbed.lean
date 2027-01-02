import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.SectorOps

/-
Continuum L²([0,1]^{3p}) embedding `J_l : (HSec l p → ℂ) → (Cp p → ℂ)`:
- Exact cell volumes and boundary measure zero
- Exact isometry `∫ star (J_l u) * J_l v = secInner u v`
- Continuum symmetric plane waves `Phi α` with exact orthonormality
- Strong L² convergence `∫ ‖J_l (psi l α) - Phi α‖² → 0`
- Expansion of the free kernel `freeKernel` in the `Phi α` basis
- Spectral expansion of `actual` in the `J_l (b_j)` basis (for both `sel = true` and `sel = false`)
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

abbrev Cp (p : ℕ) := Fin p → Fin 3 → ℝ

def box (p : ℕ) : Set (Cp p) := Set.Icc (0 : Cp p) (fun _ _ => 1)

def mc (p : ℕ) : MeasureTheory.Measure (Cp p) := MeasureTheory.volume.restrict (box p)

def sites (p l : ℕ) (x : Cp p) : Fin p → X l :=
  fun j i => ((⌊R l * x j i⌋ : ℤ) : ZMod (l + 3))

def state (p l : ℕ) (x : Cp p) : Q l :=
  (Finset.univ : Finset (Fin p)).image (sites p l x)

def J_l {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) (x : Cp p) : ℂ :=
  if h : (state p l x).card = p then
    (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * u ⟨state p l x, h⟩
  else 0

def Phi {p : ℕ} (α : O) (hα : number α = p) (x : Cp p) : ℂ :=
  (Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) : ℂ)⁻¹ *
    ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)

def openBox (p : ℕ) : Set (Cp p) := Set.univ.pi fun _ : Fin p => Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) 1

def cell (p l : ℕ) (u : Fin p → X l) : Set (Cp p) :=
  Set.univ.pi fun j : Fin p => Set.univ.pi fun i : Fin 3 =>
    Set.Ico (((u j i).val : ℝ) / R l) ((((u j i).val : ℝ) + 1) / R l)

lemma volume_box (p : ℕ) : MeasureTheory.volume (box p) = 1 := by
  have heq : box p = Set.univ.pi fun _ : Fin p => Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
    ext x; simp [box, Pi.le_def]
  rw [heq, show (MeasureTheory.volume : MeasureTheory.Measure (Cp p)) =
      MeasureTheory.Measure.pi fun _ : Fin p => (MeasureTheory.volume : MeasureTheory.Measure Tor3) from rfl,
    MeasureTheory.Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
      MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
    MeasureTheory.Measure.pi_pi]
  simp [Real.volume_Icc]

lemma isFiniteMeasure_mc (p : ℕ) : MeasureTheory.IsFiniteMeasure (mc p) :=
  ⟨by simp [mc, volume_box]⟩

lemma openBox_subset_box (p : ℕ) : openBox p ⊆ box p := fun _ hx =>
  ⟨fun j i => (hx j (Set.mem_univ _) i (Set.mem_univ _)).1,
   fun j i => (hx j (Set.mem_univ _) i (Set.mem_univ _)).2.le⟩

lemma mc_box_diff_openBox (p : ℕ) : mc p (box p \ openBox p) = 0 := by
  have hsub : box p \ openBox p ⊆
      ⋃ j : Fin p, ⋃ i : Fin 3, box p ∩ {x : Cp p | x j i = 1} := fun x ⟨hxb, hxo⟩ => by
    simp only [openBox, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico, not_forall] at hxo
    obtain ⟨j, i, hni⟩ := hxo
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, hxb, le_antisymm (hxb.2 j i) (not_lt.mp fun hl => hni ⟨hxb.1 j i, hl⟩)⟩⟩
  rw [mc, MeasureTheory.Measure.restrict_apply' (by simp [box, measurableSet_Icc])]
  have hinter : (box p \ openBox p) ∩ box p = box p \ openBox p := Set.inter_eq_left.mpr Set.sdiff_subset
  rw [hinter]
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun j =>
    MeasureTheory.measure_iUnion_null fun i => ?_)
  have hsub3 : (box p ∩ {x : Cp p | x j i = 1}) ⊆
      Set.univ.pi fun j' : Fin p => Set.univ.pi fun i' : Fin 3 =>
        if j' = j ∧ i' = i then {(1 : ℝ)} else Set.Icc (0 : ℝ) 1 := fun x ⟨hxb, hx⟩ => by
    intro j' _ i' _; dsimp only; split_ifs with h
    · rw [h.1, h.2]; exact hx
    · exact ⟨hxb.1 j' i', hxb.2 j' i'⟩
  refine MeasureTheory.measure_mono_null hsub3 ?_
  rw [show (MeasureTheory.volume : MeasureTheory.Measure (Cp p)) =
      MeasureTheory.Measure.pi fun _ : Fin p => (MeasureTheory.volume : MeasureTheory.Measure Tor3) from rfl,
    MeasureTheory.Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
      MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
    MeasureTheory.Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma mc_compl_openBox (p : ℕ) : mc p (openBox p)ᶜ = 0 := by
  have h1 : mc p (box p \ openBox p) = 0 := mc_box_diff_openBox p
  have h2 : mc p (openBox p)ᶜ = mc p (box p \ openBox p) := by
    rw [mc, MeasureTheory.Measure.restrict_apply' (by simp [box, measurableSet_Icc]),
      MeasureTheory.Measure.restrict_apply' (by simp [box, measurableSet_Icc])]
    congr 1; ext x; simp [and_comm]
  rw [h2, h1]

lemma cell_subset_openBox (p l : ℕ) (u : Fin p → X l) : cell p l u ⊆ openBox p := fun x hx => by
  intro j _ i _
  have h := hx j (Set.mem_univ _) i (Set.mem_univ _)
  have hlt : ((u j i).val : ℝ) + 1 ≤ R l := by
    have : (u j i).val + 1 ≤ l + 3 := Nat.succ_le_of_lt (ZMod.val_lt (u j i))
    unfold R; exact_mod_cast this
  exact ⟨(div_nonneg (Nat.cast_nonneg _) (R_pos l).le).trans h.1,
    h.2.trans_le ((div_le_one (R_pos l)).mpr hlt)⟩

lemma mem_cell_iff {p l : ℕ} {x : Cp p} (hx : x ∈ openBox p) (u : Fin p → X l) :
    x ∈ cell p l u ↔ sites p l x = u := by
  constructor
  · intro h; funext j i
    have hij := h j (Set.mem_univ _) i (Set.mem_univ _)
    have hfl : ⌊R l * x j i⌋ = ((u j i).val : ℤ) := by
      rw [Int.floor_eq_iff]; constructor
      · have := (div_le_iff₀ (R_pos l)).mp hij.1; rw [mul_comm] at this; exact_mod_cast this
      · have := (lt_div_iff₀ (R_pos l)).mp hij.2; rw [mul_comm] at this; exact_mod_cast this
    simp only [sites, hfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro h; subst h; intro j _ i _
    have h0 : 0 ≤ R l * x j i := mul_nonneg (R_pos l).le (hx j (Set.mem_univ _) i (Set.mem_univ _)).1
    have hlt : R l * x j i < R l := by
      have := (hx j (Set.mem_univ _) i (Set.mem_univ _)).2; nlinarith [R_pos l]
    have hfl_nn : 0 ≤ ⌊R l * x j i⌋ := Int.floor_nonneg.mpr h0
    have hfl_lt : ⌊R l * x j i⌋ < (l + 3 : ℤ) := by
      have : ⌊R l * x j i⌋ < ⌈R l⌉ := by
        exact_mod_cast (Int.floor_le (R l * x j i)).trans_lt (hlt.trans_le (Int.le_ceil _))
      have hc : (⌈R l⌉ : ℤ) = (l + 3 : ℤ) := by
        unfold R; exact_mod_cast Int.ceil_natCast (l + 3)
      omega
    have hval : (sites p l x j i).val = ⌊R l * x j i⌋.toNat := by
      unfold sites
      rw [show (⌊R l * x j i⌋ : ZMod (l + 3)) = ((⌊R l * x j i⌋.toNat : ℕ) : ZMod (l + 3)) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]]
      exact ZMod.val_natCast_of_lt (by omega)
    have hvr : ((sites p l x j i).val : ℝ) = (⌊R l * x j i⌋ : ℝ) := by
      rw [hval]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    show x j i ∈ Set.Ico (((sites p l x j i).val : ℝ) / R l) ((((sites p l x j i).val : ℝ) + 1) / R l)
    rw [hvr]
    exact ⟨(div_le_iff₀ (R_pos l)).mpr (by linarith [Int.floor_le (R l * x j i)]),
      (lt_div_iff₀ (R_pos l)).mpr (by linarith [Int.lt_floor_add_one (R l * x j i)])⟩

lemma measurableSet_cell (p l : ℕ) (u : Fin p → X l) : MeasurableSet (cell p l u) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_cell (p l : ℕ) (u : Fin p → X l) :
    MeasureTheory.volume (cell p l u) = ENNReal.ofReal ((V l : ℝ) ^ p)⁻¹ := by
  rw [cell, show (MeasureTheory.volume : MeasureTheory.Measure (Cp p)) =
      MeasureTheory.Measure.pi fun _ : Fin p => (MeasureTheory.volume : MeasureTheory.Measure Tor3) from rfl,
    MeasureTheory.Measure.pi_pi]
  have h1 : ∀ j : Fin p,
      (MeasureTheory.volume : MeasureTheory.Measure Tor3)
        (Set.univ.pi fun i : Fin 3 => Set.Ico (((u j i).val : ℝ) / R l) ((((u j i).val : ℝ) + 1) / R l)) =
      ENNReal.ofReal ((V l : ℝ)⁻¹) := fun j => by
    rw [show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
        MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
      MeasureTheory.Measure.pi_pi]
    have hlen : ∀ i : Fin 3,
        MeasureTheory.volume (Set.Ico (((u j i).val : ℝ) / R l) ((((u j i).val : ℝ) + 1) / R l)) =
        ENNReal.ofReal ((R l)⁻¹) := fun i => by
      rw [Real.volume_Ico]; congr 1; field_simp [(R_pos l).ne']; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), V_eq_R_pow, inv_pow]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

lemma integral_mc_eq_sum_cells (p l : ℕ) (g : Cp p → ℂ)
    (hconst : ∀ u : Fin p → X l, ∀ x ∈ cell p l u, g x = g (fun j => sample (u j))) :
    ∫ x, g x ∂mc p =
      (((V l : ℝ) ^ p : ℝ)⁻¹ : ℂ) * ∑ u : Fin p → X l, g (fun j => sample (u j)) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have hae : (fun x => g x) =ᵐ[mc p]
      fun x => ∑ u : Fin p → X l, (cell p l u).indicator (fun _ => g (fun j => sample (u j))) x := by
    filter_upwards [MeasureTheory.ae_iff.mpr (by rw [show {a | a ∉ openBox p} = (openBox p)ᶜ from rfl]; exact mc_compl_openBox p)] with x hx
    rw [Finset.sum_eq_single (sites p l x)]
    · rw [Set.indicator_of_mem ((mem_cell_iff hx _).mpr rfl)]
      exact hconst _ x ((mem_cell_iff hx _).mpr rfl)
    · intro u _ hne
      exact Set.indicator_of_notMem (fun hm => hne ((mem_cell_iff hx u).mp hm).symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint_sum : ∀ (s : Finset (Fin p → X l)),
      ∫ x, ∑ u ∈ s, (cell p l u).indicator (fun _ => g (fun j => sample (u j))) x ∂mc p =
      ∑ u ∈ s, ∫ x, (cell p l u).indicator (fun _ => g (fun j => sample (u j))) x ∂mc p := by
    have hgo : ∀ (t : Finset (Fin p → X l)),
        MeasureTheory.Integrable (fun x => ∑ u ∈ t, (cell p l u).indicator (fun _ => g (fun j => sample (u j))) x) (mc p) := by
      intro t; induction t using Finset.induction with
      | empty => simp
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact ((MeasureTheory.integrable_const _).indicator (measurableSet_cell p l b)).add iht
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ((MeasureTheory.integrable_const _).indicator (measurableSet_cell p l a)) (hgo s), ih]
  rw [MeasureTheory.integral_congr_ae hae, hint_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MeasureTheory.integral_indicator (measurableSet_cell p l u),
    MeasureTheory.setIntegral_const, Complex.real_smul, MeasureTheory.Measure.real,
    mc, MeasureTheory.Measure.restrict_apply (measurableSet_cell p l u),
    Set.inter_eq_left.mpr ((cell_subset_openBox p l u).trans (openBox_subset_box p)),
    volume_cell, ENNReal.toReal_ofReal (by positivity)]
  push_cast; rfl

lemma J_l_memLp {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) :
    MeasureTheory.MemLp (J_l u) 2 (mc p) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have hae : J_l u =ᵐ[mc p] fun x =>
      ∑ w : Fin p → X l, (cell p l w).indicator
        (fun _ => if h : (Finset.univ.image w).card = p then
          (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * u ⟨Finset.univ.image w, h⟩ else 0) x := by
    filter_upwards [MeasureTheory.ae_iff.mpr (by rw [show {a | a ∉ openBox p} = (openBox p)ᶜ from rfl]; exact mc_compl_openBox p)] with x hx
    rw [Finset.sum_eq_single (sites p l x)]
    · rw [Set.indicator_of_mem ((mem_cell_iff hx _).mpr rfl)]; rfl
    · intro w _ hne; exact Set.indicator_of_notMem (fun hm => hne ((mem_cell_iff hx w).mp hm).symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (MeasureTheory.memLp_congr_ae hae).mpr ?_
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x => ∑ w : Fin p → X l, (cell p l w).indicator
        (fun _ => if h : (Finset.univ.image w).card = p then
          (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * u ⟨Finset.univ.image w, h⟩ else 0) x) (mc p) :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun w _ =>
      (measurable_const.indicator (measurableSet_cell p l w)).aestronglyMeasurable)
  let B : ℝ := Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) * ∑ A : FerroSpinGap.HSec l p, ‖u A‖
  refine MeasureTheory.MemLp.of_bound hmeas B (Filter.Eventually.of_forall fun x => ?_)
  refine (norm_sum_le _ _).trans ?_
  by_cases hx : x ∈ openBox p
  · rw [Finset.sum_eq_single (sites p l x)]
    · rw [Set.indicator_of_mem ((mem_cell_iff hx _).mpr rfl)]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (Real.sqrt_nonneg _)
      · simp; positivity
    · intro w _ hne; rw [Set.indicator_of_notMem (fun hm => hne ((mem_cell_iff hx w).mp hm).symm), norm_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun w _ => by
      rw [Set.indicator_of_notMem (fun hm => hx (cell_subset_openBox p l w hm)), norm_zero]]
    positivity

lemma J_l_isometry {l p : ℕ} (u v : FerroSpinGap.HSec l p → ℂ) :
    ∫ x, star (J_l u x) * J_l v x ∂mc p = secInner u v := by
  have hconst : ∀ w : Fin p → X l, ∀ x ∈ cell p l w,
      star (J_l u x) * J_l v x =
      star (J_l u (fun j => sample (w j))) * J_l v (fun j => sample (w j)) := fun w x hx => by
    have hsw : sites p l x = w := (mem_cell_iff (cell_subset_openBox p l w hx) w).mp hx
    have hss : sites p l (fun j => sample (w j)) = w := by
      have hm : (fun j => sample (w j)) ∈ openBox p := fun j _ i _ => by
        unfold sample
        have hlt : ((w j i).val : ℝ) < R l := by unfold R; exact_mod_cast ZMod.val_lt (w j i)
        exact ⟨div_nonneg (Nat.cast_nonneg _) (R_pos l).le, (div_lt_one (R_pos l)).mpr hlt⟩
      exact (mem_cell_iff hm w).mp fun j _ i _ => by
        unfold sample; exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (R_pos l)⟩
    simp only [J_l, state, hsw, hss]
  rw [integral_mc_eq_sum_cells p l _ hconst]
  have hrew : ∀ w : Fin p → X l,
      star (J_l u (fun j => sample (w j))) * J_l v (fun j => sample (w j)) =
      if h : (Finset.univ.image w).card = p then
        (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) *
          (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩)
      else 0 := fun w => by
    have hss : sites p l (fun j => sample (w j)) = w := by
      have hm : (fun j => sample (w j)) ∈ openBox p := fun j _ i _ => by
        unfold sample
        exact ⟨div_nonneg (Nat.cast_nonneg _) (R_pos l).le, (div_lt_one (R_pos l)).mpr (by unfold R; exact_mod_cast ZMod.val_lt (w j i))⟩
      exact (mem_cell_iff hm w).mp fun j _ i _ => by
        unfold sample; exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (R_pos l)⟩
    simp only [J_l, state, hss]
    split_ifs with h
    · have hst : star (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) =
          (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) *
          (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) =
          (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rw [star_mul, hst,
        show (star (u ⟨Finset.univ.image w, h⟩) * (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ)) *
          ((Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * v ⟨Finset.univ.image w, h⟩) =
          ((Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) *
            (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ)) *
          (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩) by ring, hsq]
    · simp
  simp_rw [hrew]
  have hsum_fib : ∑ w : Fin p → X l,
      (if h : (Finset.univ.image w).card = p then
        (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) *
          (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩)
       else 0) =
      ∑ A : FerroSpinGap.HSec l p,
        ∑ _w ∈ (Finset.univ : Finset (Fin p → X l)).filter (fun w => Finset.univ.image w = A.1),
          (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) * (star (u A) * v A) := by
    have hfilt : ∑ w : Fin p → X l,
        (if h : (Finset.univ.image w).card = p then
          (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) *
            (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩)
         else 0) =
        ∑ w ∈ (Finset.univ : Finset (Fin p → X l)).filter (fun w => (Finset.univ.image w).card = p),
          (if h : (Finset.univ.image w).card = p then
            (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) *
              (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩)
           else 0) :=
      (Finset.sum_filter_of_ne fun w _ hne => by by_contra hc; simp [hc] at hne).symm
    rw [hfilt]
    have := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun w : Fin p → X l => (Finset.univ.image w).card = p)
      (t := (Finset.univ : Finset (FerroSpinGap.HSec l p)).image Subtype.val)
      (g := fun w : Fin p → X l => Finset.univ.image w)
      (fun w hw => Finset.mem_image.mpr ⟨⟨Finset.univ.image w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun w => if h : (Finset.univ.image w).card = p then
          (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) * (star (u ⟨Finset.univ.image w, h⟩) * v ⟨Finset.univ.image w, h⟩) else 0)
    rw [← this, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_bij (fun w _ => w)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h => h)
      (fun w hw => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.mp hw).2, A.2]⟩, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      (fun w hw => by
        have hA : Finset.univ.image w = A.1 := (Finset.mem_filter.mp hw).2
        simp only [hA, A.2, ↓reduceDIte])
  rw [hsum_fib]
  have hfib_card : ∀ A : FerroSpinGap.HSec l p,
      ((Finset.univ : Finset (Fin p → X l)).filter (fun w => Finset.univ.image w = A.1)).card = p.factorial :=
    fun A => by
      have heq_c : Fintype.card (Fin p) = Fintype.card A.1 := by rw [Fintype.card_fin, Fintype.card_coe, A.2]
      let e0 : Fin p ≃ A.1 := Fintype.equivOfCardEq heq_c
      let x0 : Fin p → X l := fun r => (e0 r).1
      have hx0i : Function.Injective x0 := fun r1 r2 h => e0.injective (Subtype.ext h)
      have hx0m : Finset.univ.image x0 = A.1 := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, x0]; constructor
        · rintro ⟨r, rfl⟩; exact (e0 r).2
        · intro ha; exact ⟨e0.symm ⟨a, ha⟩, by simp⟩
      have h := Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
        (t := (Finset.univ : Finset (Fin p → X l)).filter (fun w => Finset.univ.image w = A.1))
        (fun τ _ => x0 ∘ τ)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨r, rfl⟩; exact hx0m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · intro ha; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hx0m.symm ▸ ha); exact ⟨τ.symm r, by simp⟩⟩)
        (fun τ1 _ τ2 _ heq => Equiv.ext fun r => hx0i (congrFun heq r))
        (fun w hw => by
          have hwm : Finset.univ.image w = A.1 := (Finset.mem_filter.mp hw).2
          have hsurj : Function.Surjective (fun r : Fin p => (⟨w r, hwm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ : A.1)) :=
            fun ⟨a, ha⟩ => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hwm.symm ▸ ha); exact ⟨r, rfl⟩
          have hbij : Function.Bijective (fun r : Fin p => (⟨w r, hwm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ : A.1)) :=
            (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, heq_c⟩
          let ew : Fin p ≃ A.1 := Equiv.ofBijective _ hbij
          exact ⟨ew.trans e0.symm, Finset.mem_univ _, funext fun r => by
            change (e0 (e0.symm (ew r))).1 = w r; simp [ew, Equiv.ofBijective_apply]⟩)
      rw [← h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp_rw [Finset.sum_const, hfib_card, nsmul_eq_mul]
  rw [Finset.mul_sum]; unfold secInner
  refine Finset.sum_congr rfl fun A _ => ?_
  have hv : ((l : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (l : ℝ) + 3 ≠ 0 by positivity)
  have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  unfold V; push_cast; field_simp [hv, hf]

/-! ### Continuum plane waves `Phi α`, orthonormality, and `L²` convergence `J_l (psi α) → Phi α` -/

lemma continuous_Phi {p : ℕ} (α : O) (hα : number α = p) : Continuous (Phi α hα) := by
  have hsum_r : ∀ (s : Finset (Fin 3)) (f : Fin 3 → Cp p → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s f hf; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [h]; exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hsum_c : ∀ (s : Finset (Equiv.Perm (Fin p))) (f : Equiv.Perm (Fin p) → Cp p → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s f hf; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [h]; exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hprod_c : ∀ (s : Finset (Fin p)) (f : Fin p → Cp p → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∏ i ∈ s, f i x) := by
    intro s f hf; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
        funext fun x => Finset.prod_insert ha
      rw [h]; exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  unfold Phi
  refine continuous_const.mul (hsum_c Finset.univ
    (fun τ x => ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)) fun τ _ =>
    hprod_c Finset.univ
      (fun r x => eMode (occTuple α ((τ r).cast hα.symm)) (x r)) fun r _ => ?_)
  unfold eMode
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (hsum_r Finset.univ
      (fun i x => (occTuple α ((τ r).cast hα.symm) i : ℝ) * x r i) fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (continuous_apply r))))))

lemma norm_Phi_le {p : ℕ} (α : O) (hα : number α = p) (x : Cp p) :
    ‖Phi α hα x‖ ≤ Real.sqrt (p.factorial : ℝ) := by
  unfold Phi
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : ‖∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)‖ ≤
      (p.factorial : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun τ _ =>
      (norm_prod _ _).le.trans (le_of_eq (Finset.prod_eq_one fun r _ => norm_eMode _ _))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]))
  have hd : Real.sqrt (p.factorial : ℝ) ≤ Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast occFact_pos α))
  have hp : 0 < Real.sqrt (p.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos p)
  calc (Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)))⁻¹ * _
      ≤ (Real.sqrt (p.factorial : ℝ))⁻¹ * (p.factorial : ℝ) :=
        mul_le_mul (inv_anti₀ hp hd) hs (norm_nonneg _) (by positivity)
    _ = Real.sqrt (p.factorial : ℝ) := by
        rw [inv_mul_eq_div, div_eq_iff hp.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma Phi_memLp {p : ℕ} (α : O) (hα : number α = p) : MeasureTheory.MemLp (Phi α hα) 2 (mc p) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  exact MeasureTheory.MemLp.of_bound (continuous_Phi α hα).aestronglyMeasurable
    (Real.sqrt (p.factorial : ℝ)) (Filter.Eventually.of_forall (norm_Phi_le α hα))

lemma integral_eMode_unit_cube (m : K) :
    ∫ x in Set.Icc (0 : Tor3) (fun _ => 1), eMode m x = if m = 0 then 1 else 0 := by
  have hfac : ∀ x : Tor3, eMode m x =
      ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * x i : ℝ) : ℂ)) := fun x => by
    unfold eMode; rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hfac]
  rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
      ext y; simp [Pi.le_def],
    show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
      MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
    MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (s : ℝ) =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * s : ℝ) : ℂ)))]
  have h1d : ∀ k : ℤ,
      ∫ s in Set.Icc (0 : ℝ) 1, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * s : ℝ) : ℂ)) =
      if k = 0 then 1 else 0 := fun k => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right hk]
      let c : ℂ := Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)
      have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (by positivity) (by exact_mod_cast hk)))
      have heq : (∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * s : ℝ) : ℂ))) =
          ∫ s in (0 : ℝ)..1, Complex.exp (c * s) :=
        intervalIntegral.integral_congr fun s _ => by dsimp [c]; congr 1; push_cast; ring
      rw [heq, show ∫ s in (0 : ℝ)..1, Complex.exp (c * s) = (Complex.exp c - 1) / c by
        simpa [mul_one, mul_zero, Complex.exp_zero] using integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc]
      have he1 : Complex.exp c = 1 := by
        dsimp [c]; rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [he1, sub_self, zero_div]
  simp_rw [h1d]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    have hne : ∃ i : Fin 3, m i ≠ 0 := by by_contra h; push Not at h; exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private lemma continuous_prod_eMode {p : ℕ} (k : Fin p → K) :
    Continuous (fun x : Cp p => ∏ r : Fin p, eMode (k r) (x r)) := by
  have hce : ∀ (m : K) (r : Fin p), Continuous (fun x : Cp p => eMode m (x r)) := fun m r => by
    unfold eMode
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ?_)))
    have hsum : ∀ (s : Finset (Fin 3)), Continuous (fun x : Cp p => ∑ i ∈ s, (m i : ℝ) * x r i) := fun s => by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h : (fun x : Cp p => ∑ i ∈ insert a s, (m i : ℝ) * x r i) =
            fun x => (m a : ℝ) * x r a + ∑ i ∈ s, (m i : ℝ) * x r i := funext fun _ => Finset.sum_insert ha
        rw [h]
        exact Continuous.add (continuous_const.mul ((continuous_apply a).comp (continuous_apply r))) ih
    exact hsum Finset.univ
  have hcp : ∀ (s : Finset (Fin p)), Continuous (fun x : Cp p => ∏ r ∈ s, eMode (k r) (x r)) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h : (fun x : Cp p => ∏ r ∈ insert a s, eMode (k r) (x r)) =
          fun x => eMode (k a) (x a) * ∏ r ∈ s, eMode (k r) (x r) :=
        funext fun _ => Finset.prod_insert ha
      rw [h]; exact (hce (k a) a).mul ih
  exact hcp Finset.univ

private lemma integral_prod_eMode {p : ℕ} (k : Fin p → K) :
    ∫ x, ∏ r : Fin p, eMode (k r) (x r) ∂mc p = if ∀ r : Fin p, k r = 0 then 1 else 0 := by
  have hmc_eq : mc p = MeasureTheory.Measure.pi fun _ : Fin p =>
      (MeasureTheory.volume : MeasureTheory.Measure Tor3).restrict (Set.Icc (0 : Tor3) (fun _ => 1)) := by
    unfold mc box
    rw [show Set.Icc (0 : Cp p) (fun _ _ => 1) = Set.univ.pi fun _ : Fin p => Set.Icc (0 : Tor3) (fun _ => 1) by
        ext x; simp [Pi.le_def],
      show (MeasureTheory.volume : MeasureTheory.Measure (Cp p)) =
        MeasureTheory.Measure.pi fun _ : Fin p => (MeasureTheory.volume : MeasureTheory.Measure Tor3) from rfl,
      MeasureTheory.Measure.restrict_pi_pi]
  rw [hmc_eq, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (r : Fin p) (y : Tor3) => eMode (k r) y)]
  simp_rw [integral_eMode_unit_cube]
  by_cases hall : ∀ r : Fin p, k r = 0
  · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun r _ => ite_eq_left (hall r)
  · rw [ite_eq_right hall]; push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)

private lemma integral_sum_perm_c {p : ℕ} (s : Finset (Equiv.Perm (Fin p)))
    (f : Equiv.Perm (Fin p) → Cp p → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) (mc p)) :
    ∫ x, ∑ i ∈ s, f i x ∂mc p = ∑ i ∈ s, ∫ x, f i x ∂mc p := by
  have hgo : ∀ t : Finset (Equiv.Perm (Fin p)), (∀ i ∈ t, MeasureTheory.Integrable (f i) (mc p)) →
      MeasureTheory.Integrable (fun x => ∑ i ∈ t, f i x) (mc p) := by
    intro t ht; induction t using Finset.induction with
    | empty => simp
    | insert b t hb iht =>
      simp_rw [Finset.sum_insert hb]
      exact (ht b (Finset.mem_insert_self _ _)).add (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self _ _)) (hgo s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma Phi_orthonormal {p : ℕ} (α β : O) (hα : number α = p) (hβ : number β = p) :
    ∫ x, star (Phi α hα x) * Phi β hβ x ∂mc p = if α = β then 1 else 0 := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  let cα : ℝ := Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ))
  let cβ : ℝ := Real.sqrt ((p.factorial : ℝ) * (occFact β : ℝ))
  have hexp : ∀ x : Cp p, star (Phi α hα x) * Phi β hβ x =
      ((cα * cβ : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin p),
        ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm) - occTuple α ((τ r).cast hα.symm)) (x r) :=
    fun x => by
      change star ((cα : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)) *
          ((cβ : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm)) (x r)) = _
      rw [star_mul, star_inv₀, show star (cα : ℂ) = (cα : ℂ) by rw [Complex.star_def, Complex.conj_ofReal], star_sum,
        show (∑ τ : Equiv.Perm (Fin p), star (∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r))) * (cα : ℂ)⁻¹ *
            ((cβ : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm)) (x r)) =
          ((cα * cβ : ℝ) : ℂ)⁻¹ *
            ((∑ τ : Equiv.Perm (Fin p), star (∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r))) *
              ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm)) (x r)) by
          push_cast; rw [mul_inv]; ring]
      congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ => ?_
      unfold eMode; rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      congr 1; push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Int.cast_sub]; ring
  have h1 : ∫ x, star (Phi α hα x) * Phi β hβ x ∂mc p =
      ((cα * cβ : ℝ) : ℂ)⁻¹ * ∫ x, ∑ τ : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin p),
        ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm) - occTuple α ((τ r).cast hα.symm)) (x r) ∂mc p := by
    simp_rw [hexp]; exact MeasureTheory.integral_const_mul _ _
  rw [h1]
  have hint_prod : ∀ τ σ : Equiv.Perm (Fin p),
      MeasureTheory.Integrable (fun x : Cp p =>
        ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm) - occTuple α ((τ r).cast hα.symm)) (x r)) (mc p) :=
    fun τ σ => (MeasureTheory.integrable_const (1 : ℝ)).mono'
      (continuous_prod_eMode _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ =>
        (norm_prod _ _).le.trans (le_of_eq (Finset.prod_eq_one fun _ _ => norm_eMode _ _)))
  have hint_tau : ∀ τ : Equiv.Perm (Fin p),
      MeasureTheory.Integrable (fun x => ∑ σ : Equiv.Perm (Fin p),
        ∏ r : Fin p, eMode (occTuple β ((σ r).cast hβ.symm) - occTuple α ((τ r).cast hα.symm)) (x r)) (mc p) := by
    intro τ; induction (Finset.univ : Finset (Equiv.Perm (Fin p))) using Finset.induction with
    | empty => simp
    | insert b s hb ih => simp_rw [Finset.sum_insert hb]; exact (hint_prod τ b).add ih
  rw [integral_sum_perm_c Finset.univ _ fun τ _ => hint_tau τ]
  rw [Finset.sum_congr rfl fun τ _ => integral_sum_perm_c Finset.univ _ fun σ _ => hint_prod τ σ]
  simp_rw [integral_prod_eMode, sub_eq_zero, eq_comm (b := occTuple α _)]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_eq := card_perm_comp_occTuple α β (hα.trans hβ.symm)
  have hbij : (Finset.univ.filter fun q : Equiv.Perm (Fin p) × Equiv.Perm (Fin p) =>
        ∀ r : Fin p, occTuple α ((q.1 r).cast hα.symm) = occTuple β ((q.2 r).cast hβ.symm)).card =
      (Finset.univ.filter fun q : Equiv.Perm (Fin (number α)) × Equiv.Perm (Fin (number β)) =>
        ∀ r : Fin (number α), occTuple α (q.1 r) = occTuple β (q.2 (r.cast (hα.trans hβ.symm)))).card := by
    let ea : Equiv.Perm (Fin p) ≃ Equiv.Perm (Fin (number α)) := Equiv.permCongr (finCongr hα.symm)
    let eb : Equiv.Perm (Fin p) ≃ Equiv.Perm (Fin (number β)) := Equiv.permCongr (finCongr hβ.symm)
    exact Finset.card_bij (fun q _ => (ea q.1, eb q.2))
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
        have := (Finset.mem_filter.mp hq).2 (r.cast hα)
        simpa [ea, eb, Equiv.permCongr_apply] using this⟩)
      (fun q1 q2 _ _ heq => Prod.ext (ea.injective (congrArg Prod.fst heq)) (eb.injective (congrArg Prod.snd heq)))
      (fun q hq => ⟨(ea.symm q.1, eb.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
        have := (Finset.mem_filter.mp hq).2 (r.cast hα.symm)
        simpa [ea, eb, Equiv.permCongr_apply] using this⟩, by simp⟩)
  rw [hbij, hcard_eq, hα]
  by_cases hab : α = β
  · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsq : cα * cβ = (p.factorial : ℝ) * (occFact α : ℝ) :=
      Real.mul_self_sqrt (by have := occFact_pos α; positivity)
    rw [hsq]; push_cast
    have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    have ho : (occFact α : ℂ) ≠ 0 := by exact_mod_cast (occFact_pos α).ne'
    exact inv_mul_cancel₀ (mul_ne_zero hf ho)
  · simp [hab]

lemma J_l_psi_L2_tendsto {p : ℕ} (α : O) (hα : number α = p) :
    Filter.Tendsto (fun l : ℕ => ∫ x, ‖J_l (psi l α hα) x - Phi α hα x‖ ^ 2 ∂mc p)
      Filter.atTop (nhds 0) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  let bd : ℕ → ℝ := fun l =>
    (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2 +
    4 * (p.factorial : ℝ) * ((p : ℝ) ^ 2 / (V l : ℝ))
  have hlim : Filter.Tendsto bd Filter.atTop (nhds 0) := by
    have hR : Filter.Tendsto R Filter.atTop Filter.atTop := by
      unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hV : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
      simp_rw [V_eq_R_pow]; exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hR
    have ht1 : Filter.Tendsto (fun l => (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hR).pow 2
    have ht2 : Filter.Tendsto (fun l => 4 * (p.factorial : ℝ) * ((p : ℝ) ^ 2 / (V l : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hV).const_mul (4 * (p.factorial : ℝ))
    simpa [bd] using ht1.add ht2
  refine squeeze_zero (fun l => MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (fun l => ?_) hlim
  -- Split `openBox p` into injective cells (pointwise Lipschitz error `≤ 2 p! p π kMax / R`)
  -- and non-injective cells (measure `≤ p² / V`, pointwise norm² `≤ 4 p!`)!
  let nonInj : Set (Cp p) := ⋃ w ∈ (Finset.univ.filter fun w : Fin p → X l => ¬ Function.Injective w), cell p l w
  have hmeas_nonInj : MeasurableSet nonInj :=
    Finset.measurableSet_biUnion _ fun w _ => measurableSet_cell p l w
  have hmc_nonInj : (mc p nonInj).toReal ≤ (p : ℝ) ^ 2 / (V l : ℝ) := by
    have hle_e : mc p nonInj ≤ ENNReal.ofReal ((p : ℝ) ^ 2 / (V l : ℝ)) := by
      refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
      have hcell : ∀ w : Fin p → X l, mc p (cell p l w) = ENNReal.ofReal ((V l : ℝ) ^ p)⁻¹ := fun w => by
        rw [mc, MeasureTheory.Measure.restrict_apply (measurableSet_cell p l w),
          Set.inter_eq_left.mpr ((cell_subset_openBox p l w).trans (openBox_subset_box p)), volume_cell]
      simp_rw [hcell, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      cases p with
      | zero =>
        have : (Finset.univ.filter fun w : Fin 0 → X l => ¬ Function.Injective w) = ∅ := by
          ext w; simp [Function.Injective]
        rw [this]; simp
      | succ q =>
        have hcnt : ((Finset.univ.filter fun w : Fin (q + 1) → X l => ¬ Function.Injective w).card : ℝ) ≤
            ((q + 1 : ℕ) : ℝ) ^ 2 * (V l : ℝ) ^ q := by
          have hsub : (Finset.univ.filter fun w : Fin (q + 1) → X l => ¬ Function.Injective w) ⊆
              Finset.univ.biUnion fun ij : {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2} =>
                Finset.univ.filter fun w : Fin (q + 1) → X l => w ij.1.1 = w ij.1.2 := fun w hw => by
            have hni := (Finset.mem_filter.mp hw).2; unfold Function.Injective at hni; push Not at hni
            obtain ⟨i, j, hij, hne⟩ := hni
            exact Finset.mem_biUnion.mpr ⟨⟨(i, j), hne⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
          have hp_card : ∀ ij : {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2},
              (Finset.univ.filter fun w : Fin (q + 1) → X l => w ij.1.1 = w ij.1.2).card = V l ^ q := fun ⟨⟨i, j⟩, hne⟩ => by
            let e : {w : Fin (q + 1) → X l // w i = w j} ≃ ({r : Fin (q + 1) // r ≠ j} → X l) :=
              { toFun := fun w r => w.1 r.1
                invFun := fun f => ⟨fun r => if hr : r = j then f ⟨i, hne⟩ else f ⟨r, hr⟩, by simp [hne]⟩
                left_inv := fun ⟨w, hw⟩ => Subtype.ext (funext fun r => by by_cases hr : r = j <;> simp [hr, hw])
                right_inv := fun f => funext fun ⟨r, hr⟩ => by simp [hr] }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_X]
            congr 1; rw [Fintype.card_subtype_compl,
              show Fintype.card {x : Fin (q + 1) // x = j} = 1 from
                Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩,
              Fintype.card_fin]; omega
          have hnat : (Finset.univ.filter fun w : Fin (q + 1) → X l => ¬ Function.Injective w).card ≤
              (q + 1) ^ 2 * V l ^ q :=
            ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans (by
              simp_rw [hp_card]; rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
              exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])))
          exact_mod_cast hnat
        calc _ ≤ (((q + 1 : ℕ) : ℝ) ^ 2 * (V l : ℝ) ^ q) * ((V l : ℝ) ^ (q + 1))⁻¹ :=
              mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = ((q + 1 : ℕ) : ℝ) ^ 2 / (V l : ℝ) := by
              rw [pow_succ]; have hv : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'; field_simp [hv]; rw [pow_succ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hpt_bd : ∀ x ∈ openBox p,
      ‖J_l (psi l α hα) x - Phi α hα x‖ ^ 2 ≤
      (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2 +
      nonInj.indicator (fun _ => 4 * (p.factorial : ℝ)) x := fun x hx => by
    by_cases hni : Function.Injective (sites p l x)
    · have hcard : (state p l x).card = p := by
        unfold state; rw [Finset.card_image_of_injective _ hni, Finset.card_univ, Fintype.card_fin]
      -- Match `J_l (psi α) x` directly with `(p! * occFact α)^{-1/2} ∑_τ ∏_r eMode (k_α(τ r)) (sample (sites x r))`!
      have hJ_eq : J_l (psi l α hα) x =
          (Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) : ℂ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (sample (sites p l x r)) := by
        simp only [J_l, hcard, ↓reduceDIte, psi]
        have hsc : (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) *
            (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ =
            (Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]; congr 1
          have h1 : Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) =
              Real.sqrt ((V l : ℝ) ^ p) / Real.sqrt (p.factorial : ℝ) := Real.sqrt_div (by positivity) _
          have h2 : Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) =
              Real.sqrt ((V l : ℝ) ^ p) * Real.sqrt (occFact α : ℝ) := Real.sqrt_mul (by positivity) _
          have h3 : Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) =
              Real.sqrt (p.factorial : ℝ) * Real.sqrt (occFact α : ℝ) := Real.sqrt_mul (Nat.cast_nonneg _) _
          rw [h1, h2, h3, mul_inv, mul_inv]
          have hv : Real.sqrt ((V l : ℝ) ^ p) ≠ 0 := (Real.sqrt_pos.mpr (by have := V_real_pos l; positivity)).ne'
          field_simp [hv]
        rw [← mul_assoc, hsc]; congr 1
        have hmem_of_eq : ∀ {δ : Type _} {s t : Finset δ} {a : δ}, s = t → a ∈ s → a ∈ t := by
          rintro _ _ _ _ rfl h; exact h
        let ex : Fin p ≃ state p l x := Equiv.ofBijective
          (fun r => ⟨sites p l x r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
          ⟨fun r1 r2 h => hni (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨r, rfl⟩⟩
        let mkE : ∀ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = state p l x},
            Fin p ≃ state p l x := fun y => Equiv.ofBijective
          (fun r => ⟨y.1 r, hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩)
          ⟨fun r1 r2 h => y.2.1 (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm hu); exact ⟨r, rfl⟩⟩
        refine Finset.sum_bij
          (fun y _ => ex.trans (mkE y).symm)
          (fun _ _ => Finset.mem_univ _)
          (fun y1 _ y2 _ heq => Subtype.ext (funext fun r => by
            have h1 := congrArg (fun τ : Equiv.Perm (Fin p) => τ.symm r) heq
            have h2 := congrArg (fun s : Fin p => (ex s).1) h1
            have hval : ∀ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = state p l x},
                (ex ((ex.trans (mkE y).symm).symm r)).1 = y.1 r := fun y => by
              change (ex (ex.symm (mkE y r))).1 = y.1 r; rw [Equiv.apply_symm_apply]; rfl
            rw [hval y1, hval y2] at h2; exact h2))
          (fun τ _ =>
            let yτ : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = state p l x} :=
              ⟨fun r => sites p l x (τ.symm r), hni.comp τ.symm.injective, by
                ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, state]; constructor
                · rintro ⟨r, rfl⟩; exact ⟨τ.symm r, rfl⟩
                · rintro ⟨r, rfl⟩; exact ⟨τ r, by simp⟩⟩
            ⟨yτ, Finset.mem_univ _, Equiv.ext fun r => by
              rw [Equiv.trans_apply]; apply (mkE yτ).injective; rw [Equiv.apply_symm_apply]
              apply Subtype.ext; change sites p l x r = sites p l x (τ.symm (τ r)); simp⟩)
          (fun y _ => by
            let τ : Equiv.Perm (Fin p) := ex.trans (mkE y).symm
            rw [← Equiv.prod_comp τ]
            refine Finset.prod_congr rfl fun r _ => ?_
            have hxy : y.1 (τ r) = sites p l x r := by
              change (mkE y ((mkE y).symm (ex r))).1 = (ex r).1; rw [Equiv.apply_symm_apply]
            rw [hxy]; rfl)
      have hdiff_bd : ‖J_l (psi l α hα) x - Phi α hα x‖ ≤
          2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l := by
        rw [hJ_eq]; unfold Phi; rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.sum_sub_distrib]
        have hden_ge : 1 ≤ Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (p.factorial : ℝ) * (occFact α : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.factorial_pos p) (occFact_pos α)
          simpa using Real.sqrt_le_sqrt h1
        have hterm_bd : ∀ τ : Equiv.Perm (Fin p),
            ‖(∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (sample (sites p l x r))) -
              ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)‖ ≤
            2 * (p : ℝ) * Real.pi * kMax α / R l := fun τ => by
          have hrat : (∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (sample (sites p l x r))) -
              ∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r) =
              (∏ r : Fin p, eMode (occTuple α ((τ r).cast hα.symm)) (x r)) *
              (∏ r : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                (occTuple α ((τ r).cast hα.symm) i : ℝ) * (sample (sites p l x r) i - x r i) : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]; congr 1
            refine Finset.prod_congr rfl fun r _ => ?_
            unfold eMode; rw [← Complex.exp_add]; congr 1; push_cast
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hrat, norm_mul, show ‖∏ r : Fin p, eMode _ (x r)‖ = 1 by
            rw [norm_prod]; exact Finset.prod_eq_one fun _ _ => norm_eMode _ _, one_mul,
            norm_sub_rev]
          rw [← Complex.exp_sum, show (1 : ℂ) - Complex.exp _ = 1 - Complex.exp (Complex.I *
            ((2 * Real.pi * ∑ r : Fin p, ∑ i : Fin 3,
              (occTuple α ((τ r).cast hα.symm) i : ℝ) * (sample (sites p l x r) i - x r i) : ℝ) : ℂ)) by
              congr 1; congr 1; push_cast; simp_rw [Finset.mul_sum]]
          refine (norm_one_sub_exp_I_le _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hcoord : ∀ r : Fin p, ∀ i : Fin 3, |sample (sites p l x r) i - x r i| ≤ (R l)⁻¹ := fun r i => by
            have hcell := (mem_cell_iff hx (sites p l x)).mpr rfl r (Set.mem_univ _) i (Set.mem_univ _)
            unfold sample; rw [abs_le]; constructor
            · have : (((sites p l x r i).val : ℝ) + 1) / R l = ((sites p l x r i).val : ℝ) / R l + (R l)⁻¹ := by
                field_simp [(R_pos l).ne']
              linarith [hcell.2]
            · linarith [hcell.1, inv_pos.mpr (R_pos l)]
          have hs : |∑ r : Fin p, ∑ i : Fin 3, (occTuple α ((τ r).cast hα.symm) i : ℝ) * (sample (sites p l x r) i - x r i)| ≤
              (p : ℝ) * kMax α / R l := by
            calc _ ≤ ∑ r : Fin p, ∑ i : Fin 3, |(occTuple α ((τ r).cast hα.symm) i : ℝ)| * |sample (sites p l x r) i - x r i| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
                    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _)))
              _ ≤ ∑ r : Fin p, (∑ i : Fin 3, |(occTuple α ((τ r).cast hα.symm) i : ℝ)|) * (R l)⁻¹ :=
                  Finset.sum_le_sum fun r _ => by
                    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ =>
                      mul_le_mul_of_nonneg_left (hcoord r i) (abs_nonneg _)
              _ ≤ ∑ _r : Fin p, kMax α * (R l)⁻¹ := Finset.sum_le_sum fun r _ =>
                  mul_le_mul_of_nonneg_right
                    (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun i _ => abs_nonneg (m i : ℝ))
                      (occTuple_mem_support α _)) (by positivity)
              _ = (p : ℝ) * kMax α / R l := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]; ring
          calc 2 * Real.pi * _ ≤ 2 * Real.pi * ((p : ℝ) * kMax α / R l) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ = _ := by ring
        calc (Real.sqrt ((p.factorial : ℝ) * (occFact α : ℝ)))⁻¹ * _
            ≤ 1 * ∑ τ : Equiv.Perm (Fin p), (2 * (p : ℝ) * Real.pi * kMax α / R l) :=
              mul_le_mul (inv_le_one_of_one_le₀ hden_ge)
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => hterm_bd τ))
                (norm_nonneg _) zero_le_one
          _ = 2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l := by
              rw [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
      refine (pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2).trans ?_
      linarith [Set.indicator_nonneg (s := nonInj) (f := fun _ => 4 * (p.factorial : ℝ)) (fun _ _ => by positivity) x]
    · have hmem : x ∈ nonInj := Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩) ((mem_cell_iff hx _).mpr rfl)
      have hcard_ne : (state p l x).card ≠ p := by
        unfold state; intro hc
        have hlt : (Finset.univ.image (sites p l x)).card < (Finset.univ : Finset (Fin p)).card := by
          by_contra hge
          have heq := le_antisymm Finset.card_image_le (not_lt.mp hge)
          exact hni (fun a b h => Finset.injOn_of_card_image_eq heq
            (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) h)
        rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
      have hJ0 : J_l (psi l α hα) x = 0 := by simp [J_l, hcard_ne]
      rw [hJ0, zero_sub, norm_neg, Set.indicator_of_mem hmem]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_Phi_le α hα x) 2
      rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
      linarith [sq_nonneg (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l), Nat.cast_nonneg (α := ℝ) p.factorial]
  have hint_lhs : MeasureTheory.Integrable (fun x => ‖J_l (psi l α hα) x - Phi α hα x‖ ^ 2) (mc p) :=
    ((J_l_memLp (psi l α hα)).sub (Phi_memLp α hα)).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (Filter.Eventually.of_forall fun x => by simp)
  have hint_rhs : MeasureTheory.Integrable (fun x =>
      (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2 +
      nonInj.indicator (fun _ => 4 * (p.factorial : ℝ)) x) (mc p) :=
    (MeasureTheory.integrable_const _).add ((MeasureTheory.integrable_const _).indicator hmeas_nonInj)
  calc ∫ x, ‖J_l (psi l α hα) x - Phi α hα x‖ ^ 2 ∂mc p
      ≤ ∫ x, ((2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2 +
          nonInj.indicator (fun _ => 4 * (p.factorial : ℝ)) x) ∂mc p :=
        MeasureTheory.integral_mono_ae hint_lhs hint_rhs
          (by filter_upwards [MeasureTheory.ae_iff.mpr (by rw [show {a | a ∉ openBox p} = (openBox p)ᶜ from rfl]; exact mc_compl_openBox p)] with x hx; exact hpt_bd x hx)
    _ = (2 * (p.factorial : ℝ) * (p : ℝ) * Real.pi * kMax α / R l) ^ 2 +
        4 * (p.factorial : ℝ) * (mc p nonInj).toReal := by
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)
            ((MeasureTheory.integrable_const _).indicator hmeas_nonInj),
          MeasureTheory.integral_const, MeasureTheory.integral_indicator hmeas_nonInj,
          MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul, MeasureTheory.Measure.real,
          MeasureTheory.Measure.real, mc, MeasureTheory.Measure.restrict_apply_univ, volume_box]
        simp only [ENNReal.toReal_one, one_mul]; ring
    _ ≤ bd l := by
        dsimp [bd]
        linarith [mul_le_mul_of_nonneg_left hmc_nonInj (by positivity : (0 : ℝ) ≤ 4 * (p.factorial : ℝ))]

end FerroDQSTL