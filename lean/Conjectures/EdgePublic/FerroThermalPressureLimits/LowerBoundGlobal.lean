import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundFock
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundBox

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 4: Global Multi-Box Tensor Product Lower Bound -/

/-- Equal-as-possible partition of `[0, n)` into `m` contiguous intervals `[eqPartLo n m k, eqPartHi n m k)`. -/
def eqPartLo (n m k : ℕ) : ℕ := (n * k) / m
def eqPartHi (n m k : ℕ) : ℕ := (n * (k + 1)) / m

lemma eqPartLo_zero (n m : ℕ) : eqPartLo n m 0 = 0 := by simp [eqPartLo]

lemma eqPartLo_last (n m : ℕ) (hm : 0 < m) : eqPartLo n m m = n := by
  simp [eqPartLo, Nat.mul_div_cancel n hm]

lemma eqPartLo_mono (n m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : eqPartLo n m k₁ ≤ eqPartLo n m k₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_left n hk)

lemma eqPartHi_le (n m k : ℕ) (hm : 0 < m) (hk : k < m) : eqPartHi n m k ≤ n :=
  (eqPartLo_mono n m hk).trans_eq (eqPartLo_last n m hm)

lemma eqPartHi_sub_eqPartLo_bounds (n m k : ℕ) (hm : 0 < m) :
    ((n : ℝ) / (m : ℝ) - 1 ≤ ((eqPartHi n m k - eqPartLo n m k : ℕ) : ℝ)) ∧
    (((eqPartHi n m k - eqPartLo n m k : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : eqPartLo n m k ≤ eqPartHi n m k := eqPartLo_mono n m (Nat.le_succ k)
  rw [Nat.cast_sub hle]
  have h1 : (eqPartLo n m k : ℝ) * m ≤ (n : ℝ) * k := by
    exact_mod_cast Nat.div_mul_le_self (n * k) m
  have h2 : (n : ℝ) * k < ((eqPartLo n m k : ℝ) + 1) * m := by
    have := Nat.lt_div_mul_add hm (a := n * k)
    have hr : ((n * k : ℕ) : ℝ) < ((n * k / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
    dsimp [eqPartLo]; push_cast at hr ⊢; linarith
  have h3 : (eqPartHi n m k : ℝ) * m ≤ (n : ℝ) * (k + 1) := by
    have := Nat.div_mul_le_self (n * (k + 1)) m
    exact_mod_cast this
  have h4 : (n : ℝ) * (k + 1) < ((eqPartHi n m k : ℝ) + 1) * m := by
    have := Nat.lt_div_mul_add hm (a := n * (k + 1))
    have hr : ((n * (k + 1) : ℕ) : ℝ) < ((n * (k + 1) / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
    dsimp [eqPartHi]; push_cast at hr ⊢; linarith
  constructor
  · have : (n : ℝ) - m ≤ ((eqPartHi n m k : ℝ) - (eqPartLo n m k : ℝ)) * m := by linarith
    calc (n : ℝ) / m - 1 = ((n : ℝ) - m) / m := by field_simp [hm_pos.ne']
      _ ≤ _ := (div_le_iff₀ hm_pos).mpr this
  · have : ((eqPartHi n m k : ℝ) - (eqPartLo n m k : ℝ)) * m ≤ (n : ℝ) + m := by linarith
    calc ((eqPartHi n m k : ℝ) - (eqPartLo n m k : ℝ))
        ≤ ((n : ℝ) + m) / m := (le_div_iff₀ hm_pos).mpr this
      _ = (n : ℝ) / m + 1 := by field_simp [hm_pos.ne']

lemma eqPart_cover_unique (n m : ℕ) (hm : 0 < m) (x : ℕ) (hx : x < n) :
    ∃! k : ℕ, k < m ∧ eqPartLo n m k ≤ x ∧ x < eqPartHi n m k := by
  have hfind : ∃ k, k < m ∧ eqPartLo n m k ≤ x ∧ x < eqPartHi n m k := by
    set S := (Finset.range m).filter (fun k => eqPartLo n m k ≤ x)
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, by rw [eqPartLo_zero]; exact Nat.zero_le x⟩⟩
    set k := S.max' hne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hk_lt : k < m := Finset.mem_range.mp hk_mem.1
    refine ⟨k, hk_lt, hk_mem.2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlast : k + 1 = m
    · have : eqPartLo n m (k + 1) = n := by rw [hlast, eqPartLo_last n m hm]
      change eqPartLo n m (k + 1) ≤ x at hge; omega
    · have hk1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' S (k + 1) hk1; omega
  rcases hfind with ⟨k, hk1, hk2, hk3⟩
  refine ⟨k, ⟨hk1, hk2, hk3⟩, fun k' ⟨_, hk'2, hk'3⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : eqPartHi n m k' ≤ eqPartLo n m k := eqPartLo_mono n m hlt; omega
  · have h1 : eqPartHi n m k ≤ eqPartLo n m k' := eqPartLo_mono n m hgt; omega

/-- Equal-partition box `idx : Fin 3 → Fin m` of `ferroX l`. -/
def eqBox (l m : ℕ) (idx : Fin 3 → Fin m) : Finset (ferroX l) :=
  boxSet l (fun i => eqPartLo (l + 3) m (idx i).val) (fun i => eqPartHi (l + 3) m (idx i).val)

def eqInnerBox (l m : ℕ) (idx : Fin 3 → Fin m) : Finset (ferroX l) :=
  boxSet l (fun i => eqPartLo (l + 3) m (idx i).val + 1) (fun i => eqPartHi (l + 3) m (idx i).val - 1)

def eqBoxEdges (l m : ℕ) (idx : Fin 3 → Fin m) : Finset (ferroE l) :=
  boxEdges l (fun i => eqPartLo (l + 3) m (idx i).val) (fun i => eqPartHi (l + 3) m (idx i).val)

lemma eqBox_disjoint {l m : ℕ} (hm : 0 < m) {i₁ i₂ : Fin 3 → Fin m} (hne : i₁ ≠ i₂) :
    Disjoint (eqBox l m i₁) (eqBox l m i₂) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [eqBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  apply hne; ext j
  exact (eqPart_cover_unique (l + 3) m hm (x j).val (ZMod.val_lt (x j))).unique ⟨(i₁ j).isLt, hx1 j⟩ ⟨(i₂ j).isLt, hx2 j⟩

lemma eqBox_cover (l m : ℕ) (hm : 0 < m) :
    (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBox l m) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, eqBox, boxSet, Finset.mem_filter]
  choose k hk _ using fun j : Fin 3 => eqPart_cover_unique (l + 3) m hm (x j).val (ZMod.val_lt (x j))
  exact ⟨fun j => ⟨k j, (hk j).1⟩, fun j => (hk j).2⟩

/-- Product tensor state over the partition `eqBox l m idx` of `univX l`. -/
noncomputable def tensorState {l m : ℕ} (hm : 0 < m)
    (ψ : ∀ idx : Fin 3 → Fin m, EuclideanSpace ℝ (eqBox l m idx → Bool)) :
    EuclideanSpace ℝ (univX l → Bool) :=
  WithLp.toLp 2 fun η =>
    ∏ idx : Fin 3 → Fin m, (ψ idx).ofLp (fun x => η ⟨x.1, Finset.mem_univ x.1⟩)

lemma tensorState_inner {l m : ℕ} (hm : 0 < m)
    (ψ₁ ψ₂ : ∀ idx : Fin 3 → Fin m, EuclideanSpace ℝ (eqBox l m idx → Bool)) :
    inner ℝ (tensorState hm ψ₁) (tensorState hm ψ₂) =
      ∏ idx : Fin 3 → Fin m, inner ℝ (ψ₁ idx) (ψ₂ idx) := by
  let e_part : (univX l → Bool) ≃ (∀ idx : Fin 3 → Fin m, eqBox l m idx → Bool) :=
    { toFun := fun η idx x => η ⟨x.1, Finset.mem_univ x.1⟩
      invFun := fun f x =>
        let idx := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm]; exact Finset.mem_univ x.1))
        f idx ⟨x.1, (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm]; exact Finset.mem_univ x.1))).2⟩
      left_inv := fun η => rfl
      right_inv := fun f => funext fun idx => funext fun x => by
        dsimp only
        set idx' := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm]; exact Finset.mem_univ x.1))
        have hx' : x.1 ∈ eqBox l m idx' :=
          (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm]; exact Finset.mem_univ x.1))).2
        have heq : idx' = idx := by
          by_contra hne; exact Finset.disjoint_left.mp (eqBox_disjoint hm hne) hx' x.2
        have hc : ∀ {j₁ j₂ : Fin 3 → Fin m}, j₁ = j₂ → ∀ (h1 : x.1 ∈ eqBox l m j₁) (h2 : x.1 ∈ eqBox l m j₂),
            f j₁ ⟨x.1, h1⟩ = f j₂ ⟨x.1, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hc heq hx' x.2 }
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  rw [Fintype.sum_equiv e_part _ (fun f => ∏ idx : Fin 3 → Fin m, (ψ₂ idx).ofLp (f idx) * (ψ₁ idx).ofLp (f idx)) fun η => by
    dsimp [tensorState, e_part]; rw [← Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum fun idx (g : eqBox l m idx → Bool) => (ψ₂ idx).ofLp g * (ψ₁ idx).ofLp g]
  refine Finset.prod_congr rfl fun idx _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]

lemma tensorState_mem_secSub {l m : ℕ} (hm : 0 < m)
    {p : (Fin 3 → Fin m) → ℕ}
    {ψ : ∀ idx : Fin 3 → Fin m, EuclideanSpace ℝ (eqBox l m idx → Bool)}
    (hψ : ∀ idx, ψ idx ∈ secSub (eqBox l m idx) (p idx)) :
    tensorState hm ψ ∈ secSub (univX l) (∑ idx : Fin 3 → Fin m, p idx) := by
  intro η hne
  change (∏ idx : Fin 3 → Fin m, (ψ idx).ofLp (fun x => η ⟨x.1, Finset.mem_univ x.1⟩)) = 0
  by_contra hprod
  have hall : ∀ idx, downCount (eqBox l m idx) (fun x => η ⟨x.1, Finset.mem_univ x.1⟩) = p idx := fun idx => by
    by_contra hbad
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ idx) (hψ idx _ hbad))
  apply hne
  have hsum_dc : downCount (univX l) η = ∑ idx : Fin 3 → Fin m, downCount (eqBox l m idx) (fun x => η ⟨x.1, Finset.mem_univ x.1⟩) := by
    unfold downCount
    have hbij : (Finset.univ.filter fun x : univX l => η x = false).image Subtype.val =
        (Finset.univ : Finset (Fin 3 → Fin m)).biUnion fun idx =>
          ((Finset.univ.filter fun x : eqBox l m idx => η ⟨x.1, Finset.mem_univ x.1⟩ = false).image Subtype.val) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨y, hy⟩, hf, rfl⟩
        have hmem : y ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBox l m) := by rw [eqBox_cover l m hm]; exact Finset.mem_univ y
        rcases Finset.mem_biUnion.mp hmem with ⟨idx, _, hidx⟩
        exact ⟨idx, ⟨y, hidx⟩, hf, rfl⟩
      · rintro ⟨idx, ⟨y, _⟩, hf, rfl⟩
        exact ⟨⟨y, Finset.mem_univ y⟩, hf, rfl⟩
    have hc1 := congr_arg Finset.card hbij
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_biUnion] at hc1
    · rw [hc1]; exact Finset.sum_congr rfl fun idx _ => Finset.card_image_of_injective _ Subtype.val_injective
    · intro i₁ _ i₂ _ hne_i; change Disjoint _ _; rw [Finset.disjoint_left]
      intro y hy1 hy2; simp only [Finset.mem_image] at hy1 hy2
      rcases hy1 with ⟨⟨y₁, hy₁⟩, _, rfl⟩; rcases hy2 with ⟨⟨y₂, hy₂⟩, _, heq⟩; subst heq
      exact Finset.disjoint_left.mp (eqBox_disjoint hm hne_i) hy₁ hy₂
  rw [hsum_dc]; exact Finset.sum_congr rfl fun idx _ => hall idx

/-- Exact additivity of `graphEnergy` for tensor product states supported in the strict interiors `eqInnerBox`. -/
lemma tensorState_energy {l m : ℕ} (hm : 2 ≤ m)
    (ψ : ∀ idx : Fin 3 → Fin m, EuclideanSpace ℝ (eqBox l m idx → Bool))
    (hnorm : ∀ idx, ‖ψ idx‖ = 1)
    (hsupp : ∀ idx, supportedIn (eqBox l m idx) (eqInnerBox l m idx) (ψ idx))
    (E_box : ∀ idx : Fin 3 → Fin m, Finset (eqBox l m idx × eqBox l m idx))
    (hE_eq : ∀ idx, E_box idx = (eqBoxEdges l m idx).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val (by omega) (idx j).isLt) he).1⟩,
       ⟨ferroTip e, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val (by omega) (idx j).isLt) he).2⟩)) :
    graphEnergy (univX l) (univEdges l) (tensorState (by omega : 0 < m) ψ) =
      ∑ idx : Fin 3 → Fin m, graphEnergy (eqBox l m idx) (E_box idx) (ψ idx) := by
  have hm_pos : 0 < m := by omega
  have : NeZero (l + 3) := ⟨by omega⟩
  have hΨ_supp : ∀ η : univX l → Bool, (tensorState hm_pos ψ).ofLp η ≠ 0 →
      ∀ (x : univX l), (∀ idx : Fin 3 → Fin m, x.1 ∉ eqInnerBox l m idx) → η x = true := by
    intro η hne x hxout
    by_contra hf
    have hfx : η x = false := by cases h : η x <;> simp_all
    have hcov : x.1 ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBox l m) := by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hcov with ⟨idx, _, hidx⟩
    apply hne
    change (∏ j, (ψ j).ofLp _) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ idx) (hsupp idx _ ⟨⟨x.1, hidx⟩, hxout idx, hfx⟩)
  -- Split `univEdges l` into `∑ idx, eqBoxEdges l m idx` + cross-box edges!
  have hswap_zero : ∀ e : ferroE l,
      (∀ idx, e ∉ eqBoxEdges l m idx) →
      dotProduct (tensorState hm_pos ψ).ofLp
        ((edgeHB (univX l) ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec (tensorState hm_pos ψ).ofLp) = 0 := by
    intro e he_out
    have hboth : (∀ idx, e.1 ∉ eqInnerBox l m idx) ∧ (∀ idx, ferroTip e ∉ eqInnerBox l m idx) := by
      have hcov1 : e.1 ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBox l m) := by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hcov1 with ⟨idx, _, hidx⟩
      have hbound_e : eqPartHi (l + 3) m (idx e.2).val ≤ (e.1 e.2).val + 1 := by
        by_contra hlt; push Not at hlt
        exact he_out idx (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hidx, hlt⟩)
      have hmem1 := (Finset.mem_filter.mp hidx).2 e.2
      have hnot_in1 : ∀ j, e.1 ∉ eqInnerBox l m j := fun j hj => by
        have hsub : eqInnerBox l m j ⊆ eqBox l m j := fun y hy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun i => by
            have hyi : eqPartLo (l + 3) m (j i).val + 1 ≤ (y i).val ∧ (y i).val < eqPartHi (l + 3) m (j i).val - 1 :=
              (Finset.mem_filter.mp hy).2 i
            exact ⟨Nat.le_trans (Nat.le_succ _) hyi.1, Nat.lt_of_lt_of_le hyi.2 (Nat.sub_le _ _)⟩⟩
        have hjeq : j = idx := by
          by_contra hne; exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) (hsub hj) hidx
        subst hjeq
        have hji : eqPartLo (l + 3) m (j e.2).val + 1 ≤ (e.1 e.2).val ∧ (e.1 e.2).val < eqPartHi (l + 3) m (j e.2).val - 1 :=
          (Finset.mem_filter.mp hj).2 e.2
        omega
      have hnot_in2 : ∀ j, ferroTip e ∉ eqInnerBox l m j := fun j hj => by
        have htip_val : (ferroTip e e.2).val = ((e.1 e.2).val + 1) % (l + 3) := by
          simp only [ferroTip, ↓reduceIte, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3)]
        have hj_e : eqPartLo (l + 3) m (j e.2).val + 1 ≤ (ferroTip e e.2).val ∧
            (ferroTip e e.2).val < eqPartHi (l + 3) m (j e.2).val - 1 :=
          (Finset.mem_filter.mp hj).2 e.2
        have hj_lt := eqPartHi_le (l + 3) m (j e.2).val hm_pos (j e.2).isLt
        have hmem1' : eqPartLo (l + 3) m (idx e.2).val ≤ (e.1 e.2).val ∧ (e.1 e.2).val < eqPartHi (l + 3) m (idx e.2).val := hmem1
        by_cases hwrap : (e.1 e.2).val + 1 = l + 3
        · rw [hwrap, Nat.mod_self] at htip_val; omega
        · have hlt_R : (e.1 e.2).val + 1 < l + 3 := by have := ZMod.val_lt (e.1 e.2); omega
          rw [Nat.mod_eq_of_lt hlt_R] at htip_val
          have heq_d : (j e.2).val = (idx e.2).val + 1 := by
            have hhi_eq : eqPartHi (l + 3) m (idx e.2).val = eqPartLo (l + 3) m ((idx e.2).val + 1) := rfl
            have hbound_e' : (e.1 e.2).val + 1 = eqPartHi (l + 3) m (idx e.2).val := by omega
            have h1 : eqPartLo (l + 3) m (j e.2).val ≤ eqPartLo (l + 3) m ((idx e.2).val + 1) := by omega
            have h2 : eqPartLo (l + 3) m ((idx e.2).val + 1) < eqPartHi (l + 3) m (j e.2).val := by omega
            by_contra hne_v
            by_cases heq_same : (j e.2).val = (idx e.2).val
            · rw [heq_same] at hj_e; omega
            · rcases lt_or_gt_of_ne hne_v with hlt_v | hgt_v
              · have hlt_v' : (j e.2).val < (idx e.2).val := by omega
                have hm1 : eqPartHi (l + 3) m (j e.2).val ≤ eqPartLo (l + 3) m (idx e.2).val :=
                  eqPartLo_mono (l + 3) m hlt_v'
                omega
              · have hm1 : eqPartLo (l + 3) m ((idx e.2).val + 1) ≤ eqPartLo (l + 3) m (j e.2).val :=
                  eqPartLo_mono (l + 3) m hgt_v.le
                omega
          have hhi_eq : eqPartHi (l + 3) m (idx e.2).val = eqPartLo (l + 3) m (j e.2).val := by rw [heq_d]; rfl
          omega
      exact ⟨hnot_in1, hnot_in2⟩
    rw [edgeHB_quad_eq]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η _ => ?_)
    have hsw : ∀ (s : univX l → Bool), (tensorState hm_pos ψ).ofLp s ≠ 0 →
        s ⟨e.1, Finset.mem_univ _⟩ = true ∧ s ⟨ferroTip e, Finset.mem_univ _⟩ = true := fun s hs =>
      ⟨hΨ_supp s hs _ hboth.1, hΨ_supp s hs _ hboth.2⟩
    by_cases h1 : (tensorState hm_pos ψ).ofLp η = 0
    · by_cases h2 : (tensorState hm_pos ψ).ofLp (η ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩) = 0
      · rw [h1, h2, sub_self, zero_pow (by norm_num)]
      · exfalso; obtain ⟨ht1, ht2⟩ := hsw _ h2
        have hfix : η ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩ = η := by
          ext z; simp only [Function.comp, Equiv.swap_apply_def]
          simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at ht1 ht2
          split_ifs with hz1 hz2
          · subst hz1; rw [ht1, ht2]
          · subst hz2; rw [ht1, ht2]
          · rfl
        rw [hfix] at h2; exact h2 h1
    · obtain ⟨ht1, ht2⟩ := hsw η h1
      have hfix : η ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩ = η := by
        ext z; simp only [Function.comp, Equiv.swap_apply_def]
        split_ifs with hz1 hz2
        · subst hz1; rw [ht1, ht2]
        · subst hz2; rw [ht1, ht2]
        · rfl
      rw [hfix, sub_self, zero_pow (by norm_num)]
  have hinternal : ∀ (idx : Fin 3 → Fin m) (e : ferroE l) (he : e ∈ eqBoxEdges l m idx),
      dotProduct (tensorState hm_pos ψ).ofLp
        ((edgeHB (univX l) ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec (tensorState hm_pos ψ).ofLp) =
      dotProduct (ψ idx).ofLp
        ((edgeHB (eqBox l m idx)
          ⟨e.1, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).1⟩
          ⟨ferroTip e, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).2⟩).mulVec (ψ idx).ofLp) := by
    intro idx e he
    have he1 := (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).1
    have he2 := (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).2
    rw [edgeHB_quad_eq, edgeHB_quad_eq]; congr 1
    let e_part : (univX l → Bool) ≃ (∀ j : Fin 3 → Fin m, eqBox l m j → Bool) :=
      { toFun := fun η j x => η ⟨x.1, Finset.mem_univ x.1⟩
        invFun := fun f x =>
          let j := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))
          f j ⟨x.1, (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))).2⟩
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun j => funext fun x => by
          dsimp only
          set j' := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))
          have hx' := (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))).2
          have heq : j' = j := by by_contra hne; exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) hx' x.2
          have hc : ∀ {j₁ j₂ : Fin 3 → Fin m}, j₁ = j₂ → ∀ (h1 : x.1 ∈ eqBox l m j₁) (h2 : x.1 ∈ eqBox l m j₂),
              f j₁ ⟨x.1, h1⟩ = f j₂ ⟨x.1, h2⟩ := by rintro _ _ rfl _ _; rfl
          exact hc heq hx' x.2 }
    rw [Fintype.sum_equiv e_part _ (fun f =>
      ((ψ idx).ofLp (f idx) - (ψ idx).ofLp (f idx ∘ Equiv.swap ⟨e.1, he1⟩ ⟨ferroTip e, he2⟩)) ^ 2 *
      ∏ j ∈ Finset.univ.erase idx, (ψ j).ofLp (f j) ^ 2) fun η => by
      have h1 : (tensorState hm_pos ψ).ofLp η =
          (ψ idx).ofLp (e_part η idx) * ∏ j ∈ Finset.univ.erase idx, (ψ j).ofLp (e_part η j) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)).symm
      have h2 : (tensorState hm_pos ψ).ofLp (η ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩) =
          (ψ idx).ofLp (e_part η idx ∘ Equiv.swap ⟨e.1, he1⟩ ⟨ferroTip e, he2⟩) *
          ∏ j ∈ Finset.univ.erase idx, (ψ j).ofLp (e_part η j) := by
        change (∏ j, (ψ j).ofLp _) = _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        congr 1
        · apply congr_arg (ψ idx).ofLp; funext ⟨z, hz⟩
          simp only [Function.comp, Equiv.swap_apply_def, e_part]
          by_cases hzx : z = e.1
          · subst hzx; simp
          · by_cases hzy : z = ferroTip e
            · subst hzy
              have hyx : (⟨ferroTip e, hz⟩ : eqBox l m idx) ≠ ⟨e.1, he1⟩ := fun h => hzx (congr_arg Subtype.val h)
              have hyx' : (⟨ferroTip e, Finset.mem_univ _⟩ : univX l) ≠ ⟨e.1, Finset.mem_univ _⟩ := fun h => hzx (congr_arg Subtype.val h)
              simp [hyx, hyx']
            · have hx1 : (⟨z, Finset.mem_univ _⟩ : univX l) ≠ ⟨e.1, Finset.mem_univ _⟩ := fun h => hzx (congr_arg Subtype.val h)
              have hx2 : (⟨z, Finset.mem_univ _⟩ : univX l) ≠ ⟨ferroTip e, Finset.mem_univ _⟩ := fun h => hzy (congr_arg Subtype.val h)
              have hx1' : (⟨z, hz⟩ : eqBox l m idx) ≠ ⟨e.1, he1⟩ := fun h => hzx (congr_arg Subtype.val h)
              have hx2' : (⟨z, hz⟩ : eqBox l m idx) ≠ ⟨ferroTip e, he2⟩ := fun h => hzy (congr_arg Subtype.val h)
              simp [hx1, hx2, hx1', hx2']
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne_j : j ≠ idx := (Finset.mem_erase.mp hj).1
          apply congr_arg (ψ j).ofLp; funext ⟨z, hz⟩
          simp only [Function.comp, Equiv.swap_apply_def, e_part]
          have h1' : (⟨z, Finset.mem_univ _⟩ : univX l) ≠ ⟨e.1, Finset.mem_univ _⟩ := fun h =>
            Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne_j) hz (by have := congr_arg Subtype.val h; dsimp at this; rwa [this])
          have h2' : (⟨z, Finset.mem_univ _⟩ : univX l) ≠ ⟨ferroTip e, Finset.mem_univ _⟩ := fun h =>
            Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne_j) hz (by have := congr_arg Subtype.val h; dsimp at this; rwa [this])
          simp [h1', h2']
      rw [h1, h2]
      set P : ℝ := ∏ j ∈ Finset.univ.erase idx, (ψ j).ofLp (e_part η j)
      have hPsq : P ^ 2 = ∏ j ∈ Finset.univ.erase idx, (ψ j).ofLp (e_part η j) ^ 2 :=
        (Finset.prod_pow _ _ _).symm
      rw [← hPsq]; ring]
    let e_split : (∀ j : Fin 3 → Fin m, eqBox l m j → Bool) ≃
        (eqBox l m idx → Bool) × (∀ j : {j : Fin 3 → Fin m // j ≠ idx}, eqBox l m j.1 → Bool) :=
      { toFun := fun f => (f idx, fun j => f j.1)
        invFun := fun ⟨g, h⟩ j => if hj : j = idx then hj ▸ g else h ⟨j, hj⟩
        left_inv := fun f => funext fun j => by
          by_cases hj : j = idx
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨g, h⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    rw [Fintype.sum_equiv e_split _ (fun ⟨g, h⟩ =>
      ((ψ idx).ofLp g - (ψ idx).ofLp (g ∘ Equiv.swap ⟨e.1, he1⟩ ⟨ferroTip e, he2⟩)) ^ 2 *
      ∏ j : {j : Fin 3 → Fin m // j ≠ idx}, (ψ j.1).ofLp (h j) ^ 2) fun f => by
      congr 1; exact Finset.prod_subtype (Finset.univ.erase idx) (fun j => by simp) fun j => (ψ j).ofLp (f j) ^ 2]
    rw [Fintype.sum_prod_type]
    have hprod_one : ∑ h : (∀ j : {j : Fin 3 → Fin m // j ≠ idx}, eqBox l m j.1 → Bool),
        ∏ j : {j : Fin 3 → Fin m // j ≠ idx}, (ψ j.1).ofLp (h j) ^ 2 = 1 := by
      rw [← Fintype.prod_sum fun (j : {j : Fin 3 → Fin m // j ≠ idx}) (g : eqBox l m j.1 → Bool) => (ψ j.1).ofLp g ^ 2]
      refine Finset.prod_eq_one fun j _ => ?_
      have hsq := congr_arg (· ^ 2) (hnorm j.1)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp_rw [← Finset.mul_sum, hprod_one, mul_one]
  -- Assemble the full sum!
  unfold graphEnergy graphHB
  simp_rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [univEdges, Finset.sum_image (fun e₁ _ e₂ _ h =>
    ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))]
  have hdisj_e : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin m)) : Set (Fin 3 → Fin m)) (eqBoxEdges l m) := by
    intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hbi_eq : ∑ e : ferroE l, dotProduct (tensorState hm_pos ψ).ofLp
        ((edgeHB (univX l) ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec (tensorState hm_pos ψ).ofLp) =
      ∑ e ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBoxEdges l m),
        dotProduct (tensorState hm_pos ψ).ofLp
          ((edgeHB (univX l) ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec (tensorState hm_pos ψ).ofLp) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
    exact hswap_zero e fun idx hidx => hnot (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
  rw [hbi_eq, Finset.sum_biUnion hdisj_e]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [hE_eq idx, Finset.sum_image (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h =>
    Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))),
    ← Finset.sum_attach (eqBoxEdges l m idx)]
  exact Finset.sum_congr rfl fun ⟨e, he⟩ _ => hinternal idx e he

private lemma product_box_sbp_lower {l m N_max : ℕ} (hm_ge2 : 2 ≤ m) {b β : ℝ} (hb : 0 < b) (hβ_pos : 0 < β)
    (E_box : ∀ idx : Fin 3 → Fin m, Finset (eqBox l m idx × eqBox l m idx))
    (hE_eq : ∀ idx, E_box idx = (eqBoxEdges l m idx).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val (by omega) (idx j).isLt) he).1⟩,
       ⟨ferroTip e, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val (by omega) (idx j).isLt) he).2⟩))
    (hN_card : ∀ idx : Fin 3 → Fin m, N_max ≤ (eqBox l m idx).card / 4)
    (d : (Fin 3 → Fin m) → Fin (N_max + 1) → ℕ)
    (u : ∀ idx : Fin 3 → Fin m, ∀ p : Fin (N_max + 1), Fin (d idx p) → EuclideanSpace ℝ (eqBox l m idx → Bool))
    (hu_orth : ∀ idx p, Orthonormal ℝ (u idx p))
    (hu_sec : ∀ idx p j, u idx p j ∈ secSub (eqBox l m idx) p.val)
    (hu_supp : ∀ idx p j, supportedIn (eqBox l m idx) (eqInnerBox l m idx) (u idx p j))
    (S_box : ℝ) (hS_nn : 0 ≤ S_box)
    (hu_lb : ∀ idx : Fin 3 → Fin m, S_box ≤
      ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
        ∑ j : Fin (d idx p), Real.exp (-β * graphEnergy (eqBox l m idx) (E_box idx) (u idx p j))) :
    (1 - Real.exp (-b)) * S_box ^ (m ^ 3) ≤
      ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p := by
  have hm_pos : 0 < m := by omega
  let Ω := ∀ idx : Fin 3 → Fin m, Σ p : Fin (N_max + 1), Fin (d idx p)
  let Ψ : Ω → EuclideanSpace ℝ (univX l → Bool) := fun ω => tensorState hm_pos (fun idx => u idx (ω idx).1 (ω idx).2)
  have hΨ_orth : Orthonormal ℝ Ψ := by
    rw [orthonormal_iff_ite]; intro ω₁ ω₂
    change inner ℝ (tensorState hm_pos _) (tensorState hm_pos _) = _
    rw [tensorState_inner]
    by_cases h : ω₁ = ω₂
    · subst h; rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun idx _ => by
        simpa using orthonormal_iff_ite.mp (hu_orth idx (ω₁ idx).1) (ω₁ idx).2 (ω₁ idx).2
    · rw [ite_eq_right h]
      have hex : ∃ idx, ω₁ idx ≠ ω₂ idx := by by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨idx, hidx⟩
      refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
      cases h1 : ω₁ idx with | mk p₁ j₁ =>
      cases h2 : ω₂ idx with | mk p₂ j₂ =>
      simp only [h1, h2] at hidx
      by_cases hp : p₁ = p₂
      · subst hp
        have hj : j₁ ≠ j₂ := fun hj => hidx (by subst hj; rfl)
        simpa [hj] using orthonormal_iff_ite.mp (hu_orth idx p₁) j₁ j₂
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]
        refine Finset.sum_eq_zero fun η _ => ?_
        by_cases hdc : downCount (eqBox l m idx) η = p₁.val
        · rw [hu_sec idx p₂ j₂ η (by rw [hdc]; exact fun heq => hp (Fin.ext heq)), zero_mul]
        · rw [hu_sec idx p₁ j₁ η hdc, mul_zero]
  let pTot : Ω → ℕ := fun ω => ∑ idx : Fin 3 → Fin m, (ω idx).1.val
  set N : ℕ := ferroV l / 4
  have hpTot_le : ∀ ω : Ω, pTot ω ≤ N := fun ω => by
    have h1 : 4 * pTot ω ≤ ∑ idx : Fin 3 → Fin m, (eqBox l m idx).card := by
      dsimp only [pTot]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun idx _ => ?_
      have := hN_card idx; have := (ω idx).1.isLt; omega
    have h2 : ∑ idx : Fin 3 → Fin m, (eqBox l m idx).card = ferroV l := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin m)) : Set (Fin 3 → Fin m)) (eqBox l m) :=
        fun _ _ _ _ hne => eqBox_disjoint hm_pos hne
      rw [← Finset.card_biUnion hdisj, eqBox_cover l m hm_pos, Finset.card_univ, card_ferroX]
    omega
  have hΨ_E : ∀ ω : Ω, graphEnergy (univX l) (univEdges l) (Ψ ω) =
      ∑ idx : Fin 3 → Fin m, graphEnergy (eqBox l m idx) (E_box idx) (u idx (ω idx).1 (ω idx).2) := fun ω =>
    tensorState_energy hm_ge2 _ (fun idx => (hu_orth idx (ω idx).1).1 (ω idx).2) (fun idx => hu_supp idx (ω idx).1 (ω idx).2) E_box hE_eq
  have htrace_lb : ∑ ω : Ω, Real.exp (-b * (pTot ω : ℝ) - β * graphEnergy (univX l) (univEdges l) (Ψ ω)) ≤
      ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) * ferroBg l β (ferroFix p) := by
    have hsplit : ∑ ω : Ω, Real.exp (-b * (pTot ω : ℝ) - β * graphEnergy (univX l) (univEdges l) (Ψ ω)) =
        ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) *
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => pTot ω = p),
            Real.exp (-β * graphEnergy (univX l) (univEdges l) (Ψ ω)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := pTot)
        (fun ω _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hpTot_le ω)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2, ← Real.exp_add]; congr 1; ring
    rw [hsplit]; refine Finset.sum_le_sum fun p _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [ferroBg_fix_eq_subTrace]
    let S_p := Finset.univ.filter (fun ω : Ω => pTot ω = p)
    let eS : Fin S_p.card ≃ S_p := (Fintype.equivFinOfCardEq (by simp)).symm
    let v_p : Fin S_p.card → EuclideanSpace ℝ (univX l → Bool) := fun i => Ψ (eS i).1
    have hv_orth : Orthonormal ℝ v_p := hΨ_orth.comp (fun i => (eS i).1) fun i j h => eS.injective (Subtype.ext h)
    have hv_mem : ∀ i, v_p i ∈ secSub (univX l) p := fun i => by
      have hp_eq : pTot (eS i).1 = p := (Finset.mem_filter.mp (eS i).2).2
      have h1 := tensorState_mem_secSub hm_pos (fun idx => hu_sec idx ((eS i).1 idx).1 ((eS i).1 idx).2)
      rwa [show ∑ idx, ((eS i).1 idx).1.val = p from hp_eq] at h1
    have hsum_eq : ∑ ω ∈ S_p, Real.exp (-β * graphEnergy (univX l) (univEdges l) (Ψ ω)) =
        ∑ i : Fin S_p.card, Real.exp (-β * dotProduct (v_p i).ofLp ((graphHB (univX l) (univEdges l)).mulVec (v_p i).ofLp)) := by
      rw [← Finset.sum_coe_sort S_p, ← Fintype.sum_equiv eS _ (fun ω => Real.exp (-β * graphEnergy (univX l) (univEdges l) (Ψ ω.1))) fun _ => rfl]
      rfl
    rw [hsum_eq]
    exact sum_exp_quad_le_subTrace (graphHB_isHermitian _ _) (secSub (univX l) p)
      (fun _ => graphHB_preserves_secSub _ _ p) (fun i => ⟨v_p i, hv_mem i⟩)
      (by rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp hv_orth i j) hβ_pos.le
  have hsbp : (1 - Real.exp (-b)) * ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) * ferroBg l β (ferroFix p) ≤
      ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p := by
    let T : ℕ → ℝ := fun p => ferroBg l β (ferroFix p)
    have hT_nn : ∀ p, 0 ≤ T p := fun p => by dsimp [T]; rw [ferroBg_fix_eq_subTrace]; exact subTrace_nonneg _ _ _ _ _
    have hgen : ∀ n : ℕ,
        (1 - Real.exp (-b)) * ∑ p ∈ Finset.range n, Real.exp (-b * (p : ℝ)) * T p ≤
        ∑ p ∈ Finset.range (n + 1), Real.exp (-b * (p : ℝ)) * (T p - if p = 0 then 0 else T (p - 1)) -
          Real.exp (-b * (n : ℝ)) * T n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ (n := n + 1)]
        have hstep : Real.exp (-b * ((n + 1 : ℕ) : ℝ)) = Real.exp (-b) * Real.exp (-b * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep]
        have : (1 - Real.exp (-b)) * (Real.exp (-b * (n : ℝ)) * T n) =
            Real.exp (-b * (n : ℝ)) * T n - Real.exp (-b) * Real.exp (-b * (n : ℝ)) * T n := by ring
        linarith
    have h1 := hgen N
    have hlast : (1 - Real.exp (-b)) * (Real.exp (-b * (N : ℝ)) * T N) ≤ Real.exp (-b * (N : ℝ)) * T N := by
      have := mul_nonneg (Real.exp_pos (-b)).le (mul_nonneg (Real.exp_pos (-b * (N : ℝ))).le (hT_nn N))
      linarith
    have heq_W : ∀ p, ferroW l β p = T p - if p = 0 then 0 else T (p - 1) := fun p => by
      cases p <;> simp [ferroW, T]
    have hsum_eq_W : ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p =
        ∑ p ∈ Finset.range N, Real.exp (-b * (p : ℝ)) * (T p - if p = 0 then 0 else T (p - 1)) +
        Real.exp (-b * (N : ℝ)) * (T N - if N = 0 then 0 else T (N - 1)) := by
      simp_rw [heq_W]; rw [Finset.sum_range_succ]
    have hsum_eq_T : ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) * ferroBg l β (ferroFix p) =
        ∑ p ∈ Finset.range N, Real.exp (-b * (p : ℝ)) * T p + Real.exp (-b * (N : ℝ)) * T N :=
      Finset.sum_range_succ _ N
    rw [hsum_eq_W, hsum_eq_T, mul_add]
    have h1' : (1 - Real.exp (-b)) * ∑ p ∈ Finset.range N, Real.exp (-b * (p : ℝ)) * T p ≤
        ∑ p ∈ Finset.range N, Real.exp (-b * (p : ℝ)) * (T p - if p = 0 then 0 else T (p - 1)) +
        Real.exp (-b * (N : ℝ)) * (T N - if N = 0 then 0 else T (N - 1)) - Real.exp (-b * (N : ℝ)) * T N := by
      rwa [Finset.sum_range_succ] at h1
    linarith [h1', hlast]
  have hfactor_Ω : S_box ^ (m ^ 3) ≤
      ∑ ω : Ω, Real.exp (-b * (pTot ω : ℝ) - β * graphEnergy (univX l) (univEdges l) (Ψ ω)) := by
    have hrhs_eq : ∑ ω : Ω, Real.exp (-b * (pTot ω : ℝ) - β * graphEnergy (univX l) (univEdges l) (Ψ ω)) =
        ∏ idx : Fin 3 → Fin m, ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
          ∑ j : Fin (d idx p), Real.exp (-β * graphEnergy (eqBox l m idx) (E_box idx) (u idx p j)) := by
      have hterm : ∀ ω : Ω, Real.exp (-b * (pTot ω : ℝ) - β * graphEnergy (univX l) (univEdges l) (Ψ ω)) =
          ∏ idx : Fin 3 → Fin m, Real.exp (-b * ((ω idx).1.val : ℝ) - β * graphEnergy (eqBox l m idx) (E_box idx) (u idx (ω idx).1 (ω idx).2)) := fun ω => by
        rw [← Real.exp_sum]; congr 1
        dsimp only [pTot]; rw [hΨ_E ω, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun idx (q : Σ p : Fin (N_max + 1), Fin (d idx p)) =>
        Real.exp (-b * (q.1.val : ℝ) - β * graphEnergy (eqBox l m idx) (E_box idx) (u idx q.1 q.2))]
      refine Finset.prod_congr rfl fun idx _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hrhs_eq]
    have hcard : (Finset.univ : Finset (Fin 3 → Fin m)).card = m ^ 3 := by simp
    calc S_box ^ (m ^ 3) = ∏ _idx : Fin 3 → Fin m, S_box := by rw [Finset.prod_const, hcard]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hS_nn) (fun idx _ => hu_lb idx)
  have h1mb_nn : 0 ≤ 1 - Real.exp (-b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_left (hfactor_Ω.trans htrace_lb) h1mb_nn).trans hsbp

/-- Global Dirichlet-Fock lower bound on `∑_{p ≤ V_l / 4} e^{-b p} W_l(β, p)` for `b > 0`. -/
theorem ferroF_lower_bound {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 16 ≤ B0 ∧
        ∀ (l : ℕ) (β : ℝ), B0 ≤ β →
          10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β ≤ (l : ℝ) + 3 →
          (1 / 4 : ℝ) * (1 - Real.exp (-b)) *
            Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) ≤
          ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p := by
  have hP_pos : 0 < pressP b := pressP_pos hb.le
  by_cases hε_big : pressP b ≤ ε
  · refine ⟨1, le_rfl, fun _ _ => ⟨16, le_rfl, fun l β _ _ => ?_⟩⟩
    have hlhs : (1 / 4 : ℝ) * (1 - Real.exp (-b)) *
        Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) ≤ 1 := by
      have h1 : Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      have h2 : 1 - Real.exp (-b) ≤ 1 := by linarith [Real.exp_pos (-b)]
      have h3 : 0 ≤ 1 - Real.exp (-b) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -b ≤ 0)]
      nlinarith [Real.exp_pos ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε))]
    have hrhs : (1 : ℝ) ≤ ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p := by
      have h0 : (0 : ℕ) ∈ Finset.range (ferroV l / 4 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      refine le_trans ?_ (Finset.single_le_sum (fun p hp => mul_nonneg (Real.exp_pos _).le
        (ferroW_nonneg l β (by have := Finset.mem_range.mp hp; omega))) h0)
      simp [ferroW_zero]
    exact hlhs.trans hrhs
  push Not at hε_big
  obtain ⟨K1, hK1_ge, hbox_thm⟩ := single_box_dirichlet_fock hb (show 0 < ε / 4 by linarith)
  obtain ⟨K2, hK2_gt⟩ := exists_nat_gt (max (4 * (Real.log 2 + 1) / ε) (12 * (pressP b + 1) / ε))
  refine ⟨max K1 (max K2 2), le_trans hK1_ge (le_max_left _ _), fun K hK => ?_⟩
  have hK_ge1 : K1 ≤ K := (le_max_left _ _).trans hK
  have hK_ge2 : K2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_ge2' : 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2'
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlog_bd : Real.log 2 + 1 ≤ (K : ℝ) ^ 3 * (ε / 4) := by
    have h1 : 4 * (Real.log 2 + 1) / ε ≤ (K : ℝ) :=
      ((le_max_left _ _).trans hK2_gt.le).trans (by exact_mod_cast hK_ge2)
    have h2 : Real.log 2 + 1 ≤ (K : ℝ) * (ε / 4) := by linarith [(div_le_iff₀ hε).mp h1]
    have h3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by
      calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
        _ ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK_pos.le
        _ = (K : ℝ) ^ 3 := by ring
    nlinarith [hε]
  have hratio_bd : pressP b - ε ≤ ((K : ℝ) / ((K : ℝ) + 1)) ^ 3 * (pressP b - ε / 2) := by
    have h1 : 12 * (pressP b + 1) / ε ≤ (K : ℝ) :=
      ((le_max_right _ _).trans hK2_gt.le).trans (by exact_mod_cast hK_ge2)
    have h2 : 3 * (pressP b + 1) ≤ (K : ℝ) * (ε / 4) := by linarith [(div_le_iff₀ hε).mp h1]
    have hcube : 1 - 3 / ((K : ℝ) + 1) ≤ ((K : ℝ) / ((K : ℝ) + 1)) ^ 3 := by
      have heq : (K : ℝ) / ((K : ℝ) + 1) = 1 - 1 / ((K : ℝ) + 1) := by
        field_simp [show (K : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [heq]
      set t : ℝ := 1 / ((K : ℝ) + 1)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h3 : 3 * t = 3 / ((K : ℝ) + 1) := by dsimp [t]; ring
      rw [← h3]
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
    by_cases hneg : pressP b - ε / 2 ≤ 0
    · have hlt1 : ((K : ℝ) / ((K : ℝ) + 1)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      nlinarith [hε]
    · push Not at hneg
      have h3 : (3 / ((K : ℝ) + 1)) * (pressP b - ε / 2) ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [h2, hε]
      nlinarith [hcube, h3]
  obtain ⟨N_max, B1, _, hsingle⟩ := hbox_thm K hK_ge1
  refine ⟨max B1 16, le_max_right _ _, fun l β hβ hR_big => ?_⟩
  have hB1 : B1 ≤ β := (le_max_left _ _).trans hβ
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt β := by nlinarith [Real.sq_sqrt hβ_pos.le]
  set R : ℝ := (l : ℝ) + 3
  set m : ℕ := ⌊R / (((K : ℝ) + 1 / 2) * Real.sqrt β)⌋₊
  have hm_ge2 : 2 ≤ m := by
    have hq : (2 : ℝ) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (((K : ℝ) + 1 / 2) * Real.sqrt β)
          = (2 * ((K : ℝ) + 1 / 2)) * Real.sqrt β := by ring
        _ ≤ (10 * ((K : ℝ) + 1) ^ 2) * Real.sqrt β := mul_le_mul_of_nonneg_right (by nlinarith [hK_r]) hsqrt_pos.le
        _ ≤ R := hR_big
    exact Nat.le_floor hq
  have hm_pos : 0 < m := by omega
  have hRm_bounds : ((K : ℝ) + 1 / 2) * Real.sqrt β ≤ R / (m : ℝ) ∧
      R / (m : ℝ) ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β := by
    have hm_le : (m : ℝ) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := Nat.floor_le (by positivity)
    have hm_gt : R / (((K : ℝ) + 1 / 2) * Real.sqrt β) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))]
    constructor
    · rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1 / 2) * Real.sqrt β)).mp hm_le
      linarith
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
      have h1 : (K : ℝ) + 1 / 2 ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hR_big, hK_r, hsqrt_pos]
      have h2 : 10 * ((K : ℝ) + 1) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hR_big, hK_r, hsqrt_pos]
      have h3 : (1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) ≤ (m : ℝ) := by
        have hpos_d : (0 : ℝ) < 10 * ((K : ℝ) + 1) := by positivity
        have : 1 ≤ (1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
          rw [one_div, inv_mul_eq_div, one_le_div hpos_d]; exact h2
        linarith
      have h4 : (K : ℝ) + 1 / 2 ≤ ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) := by
        have hne : (K : ℝ) + 1 ≠ 0 := by linarith
        have hsub : ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) - ((K : ℝ) + 1 / 2) =
          (2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) / (10 * ((K : ℝ) + 1)) := by field_simp [hne]; ring
        linarith [div_nonneg (by linarith : 0 ≤ 2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) (by positivity : (0 : ℝ) ≤ 10 * ((K : ℝ) + 1))]
      calc R = ((K : ℝ) + 1 / 2) * Real.sqrt β * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
              field_simp [show ((K : ℝ) + 1 / 2) * Real.sqrt β ≠ 0 by positivity]
        _ ≤ (((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1)))) * Real.sqrt β *
              (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hsqrt_pos.le) (by positivity)
        _ = ((K : ℝ) + 7 / 10) * Real.sqrt β *
              ((1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))) := by ring
        _ ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β * (m : ℝ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlo : ∀ (idx : Fin 3 → Fin m) (j : Fin 3),
      (K : ℝ) * Real.sqrt β ≤ ((eqPartHi (l + 3) m (idx j).val - eqPartLo (l + 3) m (idx j).val : ℕ) : ℝ) := fun idx j => by
    have hb1 := (eqPartHi_sub_eqPartLo_bounds (l + 3) m (idx j).val hm_pos).1
    have hR_eq : ((l + 3 : ℕ) : ℝ) = R := by push_cast; rfl
    rw [hR_eq] at hb1; nlinarith [hRm_bounds.1, hsqrt_ge4]
  have hhi : ∀ (idx : Fin 3 → Fin m) (j : Fin 3),
      ((eqPartHi (l + 3) m (idx j).val - eqPartLo (l + 3) m (idx j).val : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β := fun idx j => by
    have hb2 := (eqPartHi_sub_eqPartLo_bounds (l + 3) m (idx j).val hm_pos).2
    have hR_eq : ((l + 3 : ℕ) : ℝ) = R := by push_cast; rfl
    rw [hR_eq] at hb2; nlinarith [hRm_bounds.2, hsqrt_ge4]
  let E_box (idx : Fin 3 → Fin m) : Finset (eqBox l m idx × eqBox l m idx) :=
    (eqBoxEdges l m idx).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).1⟩,
       ⟨ferroTip e, (boxEdges_subset_endpoints (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt) he).2⟩)
  have hbox_data : ∀ idx : Fin 3 → Fin m,
      N_max ≤ (eqBox l m idx).card / 4 ∧
      ∃ (d : Fin (N_max + 1) → ℕ) (u : ∀ p : Fin (N_max + 1), Fin (d p) → EuclideanSpace ℝ (eqBox l m idx → Bool)),
        (∀ p, Orthonormal ℝ (u p)) ∧
        (∀ p j, u p j ∈ secSub (eqBox l m idx) p.val) ∧
        (∀ p j, supportedIn (eqBox l m idx) (eqInnerBox l m idx) (u p j)) ∧
        (1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε / 4)) ≤
          ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
            ∑ j : Fin (d p), Real.exp (-β * graphEnergy (eqBox l m idx) (E_box idx) (u p j)) := fun idx =>
    hsingle l (fun j => eqPartLo (l + 3) m (idx j).val) (fun j => eqPartHi (l + 3) m (idx j).val)
      (fun j => eqPartHi_le (l + 3) m (idx j).val hm_pos (idx j).isLt)
      (E_box idx) rfl β hB1 (hlo idx) (hhi idx)
  choose hN_card d u hu_orth hu_sec hu_supp hu_lb using hbox_data
  have hmain_sbp := product_box_sbp_lower hm_ge2 hb hβ_pos E_box (fun _ => rfl) hN_card d u hu_orth hu_sec hu_supp
    ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε / 4))) (by positivity) hu_lb
  have hprod_ge : Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) ≤
      ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε / 4))) ^ (m ^ 3) := by
    have h12 : (1 / 2 : ℝ) * Real.exp (-1) = Real.exp (-(Real.log 2 + 1)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [h12, ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hQ_eq : (ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) = (R / Real.sqrt β) ^ 3 := by
      have hV : (ferroV l : ℝ) = R ^ 3 := by dsimp [ferroV, R]; push_cast; rfl
      rw [hV, div_pow, show (Real.sqrt β) ^ 3 = β ^ ((3 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; congr 1; norm_num,
        show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv]
    rw [hQ_eq]
    have hdiv_eq : R / (((K : ℝ) + 1 / 2) * Real.sqrt β) = (R / Real.sqrt β) / ((K : ℝ) + 1 / 2) :=
      by field_simp [hsqrt_pos.ne']
    have h1 : (R / Real.sqrt β) / ((K : ℝ) + 1 / 2) - 1 < (m : ℝ) := by
      have hlt : R / (((K : ℝ) + 1 / 2) * Real.sqrt β) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hdiv_eq] at hlt; linarith only [hlt]
    have h2 : 10 * ((K : ℝ) + 1) ≤ (R / Real.sqrt β) / ((K : ℝ) + 1 / 2) := by
      rw [le_div_iff₀ (by linarith only [hK_pos]), le_div_iff₀ hsqrt_pos]
      have hstep : 10 * ((K : ℝ) + 1) * ((K : ℝ) + 1 / 2) ≤ 10 * ((K : ℝ) + 1) ^ 2 := by nlinarith only [hK_r]
      calc 10 * ((K : ℝ) + 1) * ((K : ℝ) + 1 / 2) * Real.sqrt β
          ≤ 10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β := mul_le_mul_of_nonneg_right hstep hsqrt_pos.le
        _ ≤ R := hR_big
    have h3 : (1 / ((K : ℝ) + 1)) * (R / Real.sqrt β) ≤ (m : ℝ) := by
      have hpos_d : (0 : ℝ) < 10 * ((K : ℝ) + 1) := by positivity
      have hm_low : (1 - 1 / (10 * ((K : ℝ) + 1))) * ((R / Real.sqrt β) / ((K : ℝ) + 1 / 2)) ≤ (m : ℝ) := by
        have : 1 ≤ (1 / (10 * ((K : ℝ) + 1))) * ((R / Real.sqrt β) / ((K : ℝ) + 1 / 2)) := by
          rw [one_div, inv_mul_eq_div, one_le_div hpos_d]; exact h2
        linarith
      have hstep : 1 / ((K : ℝ) + 1) ≤ (1 - 1 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 1 / 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hne : (K : ℝ) + 1 ≠ 0 := by linarith
        have : ((K : ℝ) + 1) * (1 - 1 / (10 * ((K : ℝ) + 1))) = (K : ℝ) + 9 / 10 := by field_simp [hne]; ring
        linarith
      calc (1 / ((K : ℝ) + 1)) * (R / Real.sqrt β)
          ≤ ((1 - 1 / (10 * ((K : ℝ) + 1))) / ((K : ℝ) + 1 / 2)) * (R / Real.sqrt β) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (1 - 1 / (10 * ((K : ℝ) + 1))) * ((R / Real.sqrt β) / ((K : ℝ) + 1 / 2)) := by ring
        _ ≤ (m : ℝ) := hm_low
    have hmK_ge : ((K : ℝ) / ((K : ℝ) + 1)) * (R / Real.sqrt β) ≤ (m : ℝ) * (K : ℝ) := by
      calc ((K : ℝ) / ((K : ℝ) + 1)) * (R / Real.sqrt β)
          = (K : ℝ) * ((1 / ((K : ℝ) + 1)) * (R / Real.sqrt β)) := by ring
        _ ≤ (K : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left h3 hK_pos.le
        _ = (m : ℝ) * (K : ℝ) := mul_comm _ _
    have hcube_mK : ((K : ℝ) / ((K : ℝ) + 1)) ^ 3 * (R / Real.sqrt β) ^ 3 ≤ (m : ℝ) ^ 3 * (K : ℝ) ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity) hmK_ge 3
      rw [mul_pow, mul_pow] at hp; exact hp
    have hpos_m3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    calc (R / Real.sqrt β) ^ 3 * (pressP b - ε)
        ≤ (R / Real.sqrt β) ^ 3 * (((K : ℝ) / ((K : ℝ) + 1)) ^ 3 * (pressP b - ε / 2)) :=
          mul_le_mul_of_nonneg_left hratio_bd (by positivity)
      _ = (((K : ℝ) / ((K : ℝ) + 1)) ^ 3 * (R / Real.sqrt β) ^ 3) * (pressP b - ε / 2) := by ring
      _ ≤ ((m : ℝ) ^ 3 * (K : ℝ) ^ 3) * (pressP b - ε / 2) :=
          mul_le_mul_of_nonneg_right hcube_mK (by linarith only [hε_big, hε])
      _ = (m : ℝ) ^ 3 * ((K : ℝ) ^ 3 * (pressP b - ε / 2)) := by ring
      _ ≤ (m : ℝ) ^ 3 * (-(Real.log 2 + 1) + (K : ℝ) ^ 3 * (pressP b - ε / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlog_bd]) hpos_m3
      _ = ((m ^ 3 : ℕ) : ℝ) * (-(Real.log 2 + 1) + (K : ℝ) ^ 3 * (pressP b - ε / 4)) := by push_cast; rfl
  have h1mb_nn : 0 ≤ 1 - Real.exp (-b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le))
  have h14 : (1 / 4 : ℝ) * (1 - Real.exp (-b)) * Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) ≤
      (1 - Real.exp (-b)) * Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) := by
    have hpos : 0 ≤ (1 - Real.exp (-b)) * Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) :=
      mul_nonneg h1mb_nn (Real.exp_pos _).le
    linarith only [hpos]
  calc (1 / 4 : ℝ) * (1 - Real.exp (-b)) * Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε))
      ≤ (1 - Real.exp (-b)) * Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b - ε)) := h14
    _ ≤ (1 - Real.exp (-b)) * ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε / 4))) ^ (m ^ 3) :=
        mul_le_mul_of_nonneg_left hprod_ge h1mb_nn
    _ ≤ ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p := hmain_sbp

end Conjectures.EdgePublic.FerroThermalPressureLimits
