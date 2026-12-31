import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundFock

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 3: Single-Box Dirichlet Fock Lower Bound -/

/-- Support condition: vector vanishes on any configuration having a down-spin outside `C ⊆ B`. -/
def supportedIn {α : Type*} [DecidableEq α] (B C : Finset α) (v : EuclideanSpace ℝ (B → Bool)) : Prop :=
  ∀ η : B → Bool, (∃ x : B, x.1 ∉ C ∧ η x = false) → v.ofLp η = 0

lemma permVec_supportedIn {α : Type*} [DecidableEq α] {B C : Finset α} {p : ℕ}
    {φ : Fin p → B → ℝ} (hsupp : ∀ k (x : B), x.1 ∉ C → φ k x = 0) :
    supportedIn B C (permVec B φ) := by
  intro η ⟨x, hxC, hxf⟩
  change (if h : (downSet B η).card = p then _ else 0) = 0
  split_ifs with h
  · refine Finset.sum_eq_zero fun π _ => ?_
    have hx_mem : x ∈ downSet B η := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxf⟩
    let k0 := Finset.equivFinOfCardEq h ⟨x, hx_mem⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    have hfk : ((Finset.equivFinOfCardEq h).symm k0).1 = x :=
      congr_arg Subtype.val ((Finset.equivFinOfCardEq h).symm_apply_apply ⟨x, hx_mem⟩)
    rw [hfk]; exact hsupp (π k0) x hxC
  · rfl

lemma supportedIn_sum {α ι : Type*} [DecidableEq α] {B C : Finset α} (s : Finset ι)
    (c : ι → ℝ) (v : ι → EuclideanSpace ℝ (B → Bool)) (hv : ∀ j ∈ s, supportedIn B C (v j)) :
    supportedIn B C (∑ j ∈ s, c j • v j) := by
  intro η hη
  have : (∑ j ∈ s, c j • v j).ofLp η = ∑ j ∈ s, c j * (v j).ofLp η := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [this]; exact Finset.sum_eq_zero fun j hj => by rw [hv j hj η hη, mul_zero]

/-- Cardinality of the stabilizer `{τ : Perm (Fin p) | idx ∘ τ = idx}` equals `∏ a, (card {k | idx k = a})!`. -/
lemma card_stabilizer_eq_prod_factorial {p r : ℕ} (idx : Fin p → Fin r) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin p) => idx ∘ τ = idx).card =
      ∏ a : Fin r, (Finset.univ.filter fun k : Fin p => idx k = a).card.factorial := by
  let stab := Finset.univ.filter fun τ : Equiv.Perm (Fin p) => idx ∘ τ = idx
  let fiber (a : Fin r) := Finset.univ.filter fun k : Fin p => idx k = a
  let e_stab : {τ : Equiv.Perm (Fin p) // τ ∈ stab} ≃ ∀ a : Fin r, Equiv.Perm (fiber a) :=
    { toFun := fun ⟨τ, hτ⟩ a =>
        have hfix : ∀ k, idx (τ k) = idx k := fun k => congr_fun (Finset.mem_filter.mp hτ).2 k
        have hfix_inv : ∀ k, idx (τ.symm k) = idx k := fun k => by
          have := hfix (τ.symm k); rw [τ.apply_symm_apply] at this; exact this.symm
        { toFun := fun ⟨k, hk⟩ => ⟨τ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfix k).trans (Finset.mem_filter.mp hk).2⟩⟩
          invFun := fun ⟨k, hk⟩ => ⟨τ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfix_inv k).trans (Finset.mem_filter.mp hk).2⟩⟩
          left_inv := fun ⟨k, _⟩ => Subtype.ext (τ.symm_apply_apply k)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (τ.apply_symm_apply k) }
      invFun := fun g =>
        ⟨{ toFun := fun k => (g (idx k) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
           invFun := fun k => ((g (idx k)).symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
           left_inv := fun k => by
             dsimp only
             let y := g (idx k) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
             have hidx : idx y.1 = idx k := (Finset.mem_filter.mp y.2).2
             have hsub : ∀ (a₁ a₂ : Fin r) (h : a₁ = a₂) (h1 : idx y.1 = a₁) (h2 : idx y.1 = a₂),
                 ((g a₁).symm ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 =
                 ((g a₂).symm ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 := by
               rintro a _ rfl _ _; rfl
             have hstep := hsub (idx y.1) (idx k) hidx rfl hidx
             have hback : ((g (idx k)).symm ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩).1 = k :=
               congr_arg Subtype.val ((g (idx k)).symm_apply_apply ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
             exact hstep.trans hback
           right_inv := fun k => by
             dsimp only
             let y := (g (idx k)).symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
             have hidx : idx y.1 = idx k := (Finset.mem_filter.mp y.2).2
             have hsub : ∀ (a₁ a₂ : Fin r) (h : a₁ = a₂) (h1 : idx y.1 = a₁) (h2 : idx y.1 = a₂),
                 (g a₁ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 =
                 (g a₂ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 := by
               rintro a _ rfl _ _; rfl
             have hstep := hsub (idx y.1) (idx k) hidx rfl hidx
             have hback : (g (idx k) ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩).1 = k :=
               congr_arg Subtype.val ((g (idx k)).apply_symm_apply ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
             exact hstep.trans hback },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun k =>
           (Finset.mem_filter.mp (g (idx k) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2⟩⟩
      left_inv := fun ⟨τ, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
      right_inv := fun g => funext fun a => Equiv.ext fun ⟨k, hk⟩ => by
        have ha : idx k = a := (Finset.mem_filter.mp hk).2
        subst ha; exact Subtype.ext rfl }
  have hc_s : stab.card = Fintype.card {τ : Equiv.Perm (Fin p) // τ ∈ stab} := (Fintype.card_coe stab).symm
  change stab.card = _
  rw [hc_s, Fintype.card_congr e_stab, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.card_perm, Fintype.card_coe]

/-- Canonical mode-assignment function `occToIdx n : Fin (∑ a, n a) → Fin r` whose fiber over `a` has size `n a`. -/
def occToIdx {r : ℕ} (n : Fin r → ℕ) : Fin (∑ a : Fin r, n a) → Fin r :=
  fun k => (finSigmaFinEquiv.symm k).1

lemma card_fiber_occToIdx {r : ℕ} (n : Fin r → ℕ) (a : Fin r) :
    (Finset.univ.filter fun k : Fin (∑ b : Fin r, n b) => occToIdx n k = a).card = n a := by
  let e : {k : Fin (∑ b : Fin r, n b) // occToIdx n k = a} ≃ Fin (n a) :=
    { toFun := fun ⟨k, hk⟩ =>
        have h1 : (finSigmaFinEquiv.symm k).1 = a := hk
        ⟨(finSigmaFinEquiv.symm k).2.val, h1 ▸ (finSigmaFinEquiv.symm k).2.isLt⟩
      invFun := fun j => ⟨finSigmaFinEquiv ⟨a, j⟩, by
        change (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).1 = a
        rw [Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨k, hk⟩ => Subtype.ext (by
        dsimp only
        have h1 : (finSigmaFinEquiv.symm k).1 = a := hk
        have hmk : ∀ (s : Σ b : Fin r, Fin (n b)) (hs : s.1 = a),
            (⟨a, ⟨s.2.val, hs ▸ s.2.isLt⟩⟩ : Σ b : Fin r, Fin (n b)) = s := by
          rintro ⟨b, j⟩ rfl; rfl
        rw [hmk _ h1, finSigmaFinEquiv.apply_symm_apply])
      right_inv := fun j => Fin.ext (by
        dsimp only
        have h := Equiv.symm_apply_apply finSigmaFinEquiv (⟨a, j⟩ : Σ b : Fin r, Fin (n b))
        have h2 := congr_arg (fun p : Σ b : Fin r, Fin (n b) => p.2.val) h
        exact h2) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

lemma perm_overlap_eq_ite {r p : ℕ} {n₁ n₂ : Fin r → ℕ}
    (hp₁ : ∑ a : Fin r, n₁ a = p) (hp₂ : ∑ a : Fin r, n₂ a = p) :
    let idx₁ : Fin p → Fin r := fun k => occToIdx n₁ (finCongr hp₁.symm k)
    let idx₂ : Fin p → Fin r := fun k => occToIdx n₂ (finCongr hp₂.symm k)
    (∑ π : Equiv.Perm (Fin p), if idx₁ ∘ π = idx₂ then (1 : ℝ) else 0) =
      if n₁ = n₂ then ((∏ a : Fin r, (n₁ a).factorial) : ℝ) else 0 := by
  intro idx₁ idx₂
  by_cases hn : n₁ = n₂
  · subst hn; rw [ite_eq_left rfl]
    have hidx : idx₂ = idx₁ := by ext k; rfl
    rw [hidx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.univ.filter fun π : Equiv.Perm (Fin p) => idx₁ ∘ π = idx₁).card =
        ∏ a : Fin r, (n₁ a).factorial := by
      rw [card_stabilizer_eq_prod_factorial]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← card_fiber_occToIdx n₁ a]
      congr 1
      refine Finset.card_bij (fun k _ => finCongr hp₁.symm k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => (finCongr hp₁.symm).injective h)
        (fun k' hk' => ⟨finCongr hp₁ k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [idx₁] using (Finset.mem_filter.mp hk').2⟩, by simp⟩)
    exact_mod_cast hc
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun π _ => ite_eq_right fun heq => hn ?_
    ext a
    rw [← card_fiber_occToIdx n₁ a, ← card_fiber_occToIdx n₂ a]
    refine Finset.card_bij (fun k _ => finCongr hp₂.symm (π.symm (finCongr hp₁ k)))
      (fun k hk => by
        have h := congr_fun heq (π.symm (finCongr hp₁ k))
        simp only [Function.comp, Equiv.apply_symm_apply, idx₁, idx₂] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm.trans (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => (finCongr hp₁).injective (π.symm.injective ((finCongr hp₂.symm).injective h)))
      (fun k' hk' => ⟨finCongr hp₁.symm (π (finCongr hp₂ k')),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := congr_fun heq (finCongr hp₂ k')
          simp only [Function.comp, idx₁, idx₂] at h
          simpa using h.trans (Finset.mem_filter.mp hk').2⟩, by simp⟩)

private lemma boxSet_card_eq (l : ℕ) (a c : Fin 3 → ℕ) (hc : ∀ i, c i ≤ l + 3) :
    (boxSet l a c).card = ∏ i : Fin 3, (c i - a i) := by
  have : NeZero (l + 3) := ⟨by omega⟩
  let φ : (∀ i : Fin 3, Fin (c i - a i)) ≃ boxSet l a c :=
    { toFun := fun t => ⟨fun i => ((a i + (t i).val : ℕ) : ZMod (l + 3)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          have hv := ZMod.val_natCast_of_lt (by have := hc i; have := (t i).isLt; omega : a i + (t i).val < l + 3)
          rw [hv]; exact ⟨by omega, by have := (t i).isLt; omega⟩⟩⟩
      invFun := fun x i => ⟨(x.1 i).val - a i, by have hx := (Finset.mem_filter.mp x.2).2 i; omega⟩
      left_inv := fun t => funext fun i => Fin.ext (by
        have hv := ZMod.val_natCast_of_lt (by have := hc i; have := (t i).isLt; omega : a i + (t i).val < l + 3)
        dsimp only; rw [hv]; omega)
      right_inv := fun x => Subtype.ext (funext fun i => by
        have hx := (Finset.mem_filter.mp x.2).2 i
        dsimp only; rw [show a i + ((x.1 i).val - a i) = (x.1 i).val by omega, ZMod.natCast_zmod_val]) }
  rw [← Fintype.card_coe, Fintype.card_congr φ.symm, Fintype.card_pi]
  exact Finset.prod_congr rfl fun _ _ => Fintype.card_fin _

private lemma box_fock_sector_basis {α : Type*} [Fintype α] [DecidableEq α]
    (B C : Finset α) (E_B : Finset (B × B))
    {R M0 N_max r_occ : ℕ} (hM0_1 : 1 ≤ M0) (_hN_def : N_max = R * M0) (hr_def : r_occ = M0 ^ R)
    (χ : Fin R → B → ℝ) (lam : Fin R → ℝ)
    (hχ_orth : ∀ a₁ a₂ : Fin R, ∑ x : B, χ a₁ x * χ a₂ x = if a₁ = a₂ then 1 else 0)
    (hχ_supp : ∀ a (x : B), x.1 ∉ C → χ a x = 0)
    (hχ_energy : ∀ q : Fin R, (1 / 2 : ℝ) * ∑ e ∈ E_B, (χ q e.1 - χ q e.2) ^ 2 = lam q)
    (hlam_nn : ∀ a : Fin R, 0 ≤ lam a) (hlam_le6 : ∀ a : Fin R, lam a ≤ 6)
    {M_sup δ β : ℝ} (hM_sup_nn : 0 ≤ M_sup) (hβ_pos : 0 < β) (hβ1 : 1 ≤ β) (hδ_nn : 0 ≤ δ)
    (hχ_bd : ∀ a (x : B), |χ a x| ≤ M_sup)
    (hB_Msup : (B.card : ℝ) * M_sup ^ 2 ≤ 64)
    (hM_δ : ∀ (m : ℕ), 1 ≤ m → m ≤ N_max →
      (m.factorial : ℝ) * (m : ℝ) ^ 2 * (64 : ℝ) ^ m * M_sup ^ 2 ≤ δ)
    (hδ_bound : δ * (1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2) ≤ 1 / β)
    (p : Fin (N_max + 1)) :
    let occP : Finset (Fin R → Fin M0) := Finset.univ.filter fun n => ∑ a : Fin R, (n a).val = p.val
    let eP : Fin occP.card ≃ occP := (Fintype.equivFinOfCardEq (Fintype.card_coe occP)).symm
    ∃ u : Fin occP.card → EuclideanSpace ℝ (B → Bool),
      Orthonormal ℝ u ∧
      (∀ j, u j ∈ secSub B p.val) ∧
      (∀ j, supportedIn B C (u j)) ∧
      (∀ j, graphEnergy B E_B (u j) ≤ (∑ a : Fin R, (((eP j).1 a).val : ℝ) * lam a) + 1 / β) := by
  intro occP eP
  have hδ_small : 16 * ((r_occ : ℝ) + 1) ^ 2 * δ ≤ 1 := by
    have h1 : 16 * ((r_occ : ℝ) + 1) ^ 2 ≤ 1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2 := by
      have hr : (1 : ℝ) ≤ ((r_occ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r_occ])
      have hn : (1 : ℝ) ≤ ((N_max : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N_max])
      have hr4 : ((r_occ : ℝ) + 1) ^ 2 ≤ ((r_occ : ℝ) + 1) ^ 4 := by
        calc ((r_occ : ℝ) + 1) ^ 2 = ((r_occ : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
          _ ≤ ((r_occ : ℝ) + 1) ^ 2 * ((r_occ : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
          _ = ((r_occ : ℝ) + 1) ^ 4 := by ring
      calc 16 * ((r_occ : ℝ) + 1) ^ 2
          ≤ 1000 * ((r_occ : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ ≤ 1000 * ((r_occ : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left hr4 (by norm_num)
        _ = (1000 * ((r_occ : ℝ) + 1) ^ 4) * 1 := (mul_one _).symm
        _ ≤ (1000 * ((r_occ : ℝ) + 1) ^ 4) * ((N_max : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hn (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 hδ_nn).trans (by rw [mul_comm]; exact hδ_bound.trans ((div_le_one hβ_pos).mpr hβ1))
  have hd_le : occP.card ≤ r_occ := (Finset.card_le_univ _).trans_eq (by simp [hr_def])
  by_cases hp0 : p.val = 0
  · let η0 : B → Bool := fun _ => true
    have hv0_sec : singleVec η0 ∈ secSub B p.val := fun ζ hζ => by
      have hne : ζ ≠ η0 := fun h => hζ (by rw [h, hp0]; unfold downCount; simp [η0])
      simp [singleVec_apply, hne]
    have hv0_supp : supportedIn B C (singleVec η0) := fun ζ ⟨x, _, hxf⟩ => by
      have hne : ζ ≠ η0 := fun h => by rw [h] at hxf; simp [η0] at hxf
      simp [singleVec_apply, hne]
    have hv0_E : graphEnergy B E_B (singleVec η0) = 0 := by
      unfold graphEnergy graphHB; rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [edgeHB_quad_eq]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ζ _ => ?_)
      by_cases hζ : ζ = η0
      · subst hζ; have : η0 ∘ Equiv.swap e.1 e.2 = η0 := rfl; rw [this, sub_self, zero_pow (by norm_num)]
      · have hne2 : ζ ∘ Equiv.swap e.1 e.2 ≠ η0 := fun h => hζ (by ext x; have := congr_fun h (Equiv.swap e.1 e.2 x); simpa using this)
        simp [singleVec_apply, hζ, hne2]
    refine ⟨fun _ => singleVec η0, ⟨fun _ => norm_singleVec η0, fun j₁ j₂ hne => ?_⟩,
      fun _ => hv0_sec, fun _ => hv0_supp, fun j => by
        rw [hv0_E]
        exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (hlam_nn a)) (by positivity)⟩
    exfalso; apply hne
    have hn1 : (eP j₁).1 = fun _ => ⟨0, hM0_1⟩ := funext fun a => Fin.ext
      (Finset.sum_eq_zero_iff.mp ((Finset.mem_filter.mp (eP j₁).2).2.trans hp0) a (Finset.mem_univ a))
    have hn2 : (eP j₂).1 = fun _ => ⟨0, hM0_1⟩ := funext fun a => Fin.ext
      (Finset.sum_eq_zero_iff.mp ((Finset.mem_filter.mp (eP j₂).2).2.trans hp0) a (Finset.mem_univ a))
    exact eP.injective (Subtype.ext (hn1.trans hn2.symm))
  · have hp_pos : 1 ≤ p.val := by omega
    let nOf (j : Fin occP.card) : Fin R → ℕ := fun a => ((eP j).1 a).val
    have hsumOf (j : Fin occP.card) : ∑ a : Fin R, nOf j a = p.val := (Finset.mem_filter.mp (eP j).2).2
    let idxOf (j : Fin occP.card) : Fin p.val → Fin R := fun k => occToIdx (nOf j) (finCongr (hsumOf j).symm k)
    let GOf (j : Fin occP.card) : ℝ := ((∏ a : Fin R, (nOf j a).factorial) : ℝ)
    have hG_ge1 : ∀ j, 1 ≤ GOf j := fun j => by
      dsimp [GOf]; exact_mod_cast Finset.prod_pos fun a _ => Nat.factorial_pos (nOf j a)
    let v : Fin occP.card → EuclideanSpace ℝ (B → Bool) :=
      fun j => (Real.sqrt (GOf j))⁻¹ • permVec B (χ ∘ idxOf j)
    have hgram : ∀ i j : Fin occP.card, |inner ℝ (v i) (v j) - (if i = j then 1 else 0)| ≤ δ := by
      intro i j
      have hsq_pos : 0 < Real.sqrt (GOf i) * Real.sqrt (GOf j) := by
        have := hG_ge1 i; have := hG_ge1 j; positivity
      have hmain : ∑ π : Equiv.Perm (Fin p.val), ∏ k : Fin p.val, ∑ x : B, (χ ∘ idxOf i) (π k) x * (χ ∘ idxOf j) k x =
          if i = j then GOf i else 0 := by
        have h1 : ∀ π : Equiv.Perm (Fin p.val),
            ∏ k : Fin p.val, ∑ x : B, (χ ∘ idxOf i) (π k) x * (χ ∘ idxOf j) k x =
            if idxOf i ∘ π = idxOf j then 1 else 0 := fun π => by
          simp_rw [Function.comp_apply, hχ_orth]
          by_cases h : idxOf i ∘ π = idxOf j
          · rw [ite_eq_left h]; exact Finset.prod_eq_one fun k _ => ite_eq_left (congr_fun h k)
          · rw [ite_eq_right h]
            have hex : ∃ k, idxOf i (π k) ≠ idxOf j k := by by_contra hall; push Not at hall; exact h (funext hall)
            rcases hex with ⟨k, hk⟩; exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
        simp_rw [h1]
        rw [perm_overlap_eq_ite (hsumOf i) (hsumOf j)]
        by_cases h : i = j
        · subst h; simp [GOf]
        · rw [ite_eq_right h, ite_eq_right fun hn => h (eP.injective (Subtype.ext (funext fun a => Fin.ext (congr_fun hn a))))]
      have hscale : inner ℝ (v i) (v j) - (if i = j then 1 else 0) =
          (Real.sqrt (GOf i) * Real.sqrt (GOf j))⁻¹ *
            (inner ℝ (permVec B (χ ∘ idxOf i)) (permVec B (χ ∘ idxOf j)) - (if i = j then GOf i else 0)) := by
        dsimp only [v]
        rw [real_inner_smul_left, real_inner_smul_right, mul_sub,
          show (Real.sqrt (GOf i))⁻¹ * ((Real.sqrt (GOf j))⁻¹ * inner ℝ (permVec B (χ ∘ idxOf i)) (permVec B (χ ∘ idxOf j))) =
            (Real.sqrt (GOf i) * Real.sqrt (GOf j))⁻¹ * inner ℝ (permVec B (χ ∘ idxOf i)) (permVec B (χ ∘ idxOf j)) by ring]
        congr 1; split_ifs with h
        · subst h; rw [← sq, Real.sq_sqrt (by linarith [hG_ge1 i]), inv_mul_cancel₀ (by linarith [hG_ge1 i])]
        · simp
      rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr hsq_pos), ← hmain]
      have happrox := inner_permVec_approx B (χ ∘ idxOf i) (χ ∘ idxOf j) hM_sup_nn (fun _ x => hχ_bd _ x) (fun _ x => hχ_bd _ x)
      have hinv_le1 : (Real.sqrt (GOf i) * Real.sqrt (GOf j))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (hG_ge1 i)) (Real.one_le_sqrt.mpr (hG_ge1 j)))
      have hpN : p.val ≤ N_max := Nat.le_of_lt_succ p.isLt
      have hBM_bd : (B.card : ℝ) ^ (p.val - 1) * M_sup ^ (2 * p.val) ≤ (64 : ℝ) ^ p.val * M_sup ^ 2 := by
        rw [show 2 * p.val = 2 * (p.val - 1) + 2 by omega, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) hB_Msup _).trans (pow_le_pow_right₀ (by norm_num) (by omega : p.val - 1 ≤ p.val)))
          (sq_nonneg _)
      calc _ ≤ 1 * ((p.val.factorial : ℝ) * (p.val : ℝ) ^ 2 * ((B.card : ℝ) ^ (p.val - 1) * M_sup ^ (2 * p.val))) := by
            rw [show (p.val.factorial : ℝ) * (p.val : ℝ) ^ 2 * ((B.card : ℝ) ^ (p.val - 1) * M_sup ^ (2 * p.val)) =
              (p.val.factorial : ℝ) * (p.val : ℝ) ^ 2 * (B.card : ℝ) ^ (p.val - 1) * M_sup ^ (2 * p.val) by ring]
            exact mul_le_mul hinv_le1 happrox (abs_nonneg _) (by positivity)
        _ ≤ (p.val.factorial : ℝ) * (p.val : ℝ) ^ 2 * ((64 : ℝ) ^ p.val * M_sup ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hBM_bd (by positivity)
        _ = (p.val.factorial : ℝ) * (p.val : ℝ) ^ 2 * (64 : ℝ) ^ p.val * M_sup ^ 2 := by ring
        _ ≤ δ := hM_δ p.val hp_pos hpN
    have hsmall_p : 16 * ((occP.card : ℝ) + 1) ^ 2 * δ ≤ 1 := by
      have hd_r : (occP.card : ℝ) + 1 ≤ (r_occ : ℝ) + 1 := by linarith [show (occP.card : ℝ) ≤ (r_occ : ℝ) by exact_mod_cast hd_le]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_r 2) (by norm_num)) hδ_nn).trans hδ_small
    obtain ⟨u, coeff, horth, hrep, hcoeff_bd⟩ := gram_schmidt_approx v hδ_nn hsmall_p hgram
    refine ⟨u, horth, ?_, ?_, ?_⟩
    · intro k; rw [hrep k]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (permVec_mem_secSub B _))
    · intro k; rw [hrep k]; refine supportedIn_sum _ _ _ fun j _ => ?_
      intro η hη; change (Real.sqrt (GOf j))⁻¹ * (permVec B (χ ∘ idxOf j)).ofLp η = 0
      rw [permVec_supportedIn (φ := χ ∘ idxOf j) (fun _ x hx => hχ_supp _ x hx) η hη, mul_zero]
    · intro k
      let EOf (j : Fin occP.card) : ℝ := ∑ a : Fin R, (nOf j a : ℝ) * lam a
      have hE_eq_sum : ∀ j : Fin occP.card, ∑ m : Fin p.val, lam (idxOf j m) = EOf j := fun j => by
        rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf j) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hconst : ∑ m ∈ Finset.univ.filter (fun m : Fin p.val => idxOf j m = a), lam (idxOf j m) =
            ((Finset.univ.filter fun m : Fin p.val => idxOf j m = a).card : ℝ) * lam a := by
          calc _ = ∑ _m ∈ Finset.univ.filter (fun m : Fin p.val => idxOf j m = a), lam a :=
                Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]; congr 1
        have hcf : (Finset.univ.filter fun m : Fin p.val => idxOf j m = a).card = nOf j a := by
          rw [← card_fiber_occToIdx (nOf j) a]
          refine Finset.card_bij (fun m _ => finCongr (hsumOf j).symm m)
            (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
            (fun _ _ _ _ h => (finCongr (hsumOf j).symm).injective h)
            (fun m' hm' => ⟨finCongr (hsumOf j) m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [idxOf] using (Finset.mem_filter.mp hm').2⟩, by simp⟩)
        exact_mod_cast hcf
      have hEv_le : ∀ j : Fin occP.card, graphEnergy B E_B (v j) ≤ EOf j := fun j => by
        dsimp only [v]
        have hsq : graphEnergy B E_B ((Real.sqrt (GOf j))⁻¹ • permVec B (χ ∘ idxOf j)) =
            (GOf j)⁻¹ * graphEnergy B E_B (permVec B (χ ∘ idxOf j)) := by
          have h1 := sqrt_graphEnergy_smul B E_B (Real.sqrt (GOf j))⁻¹ (permVec B (χ ∘ idxOf j))
          have h2 := congr_arg (· ^ 2) h1
          rw [Real.sq_sqrt (graphEnergy_nonneg _ _ _), mul_pow,
            abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hG_ge1 j]))),
            inv_pow, Real.sq_sqrt (by linarith [hG_ge1 j]), Real.sq_sqrt (graphEnergy_nonneg _ _ _)] at h2
          exact h2
        rw [hsq]
        have hpe := graphEnergy_permVec_le B E_B χ (idxOf j) hχ_orth
        have hstab_eq : ((Finset.univ.filter fun τ : Equiv.Perm (Fin p.val) => idxOf j ∘ τ = idxOf j).card : ℝ) = GOf j := by
          dsimp [GOf]; rw [card_stabilizer_eq_prod_factorial, Nat.cast_prod]
          refine Finset.prod_congr rfl fun a _ => congr_arg (fun m : ℕ => (m.factorial : ℝ)) ?_
          rw [← card_fiber_occToIdx (nOf j) a]
          refine Finset.card_bij (fun m _ => finCongr (hsumOf j).symm m)
            (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
            (fun _ _ _ _ h => (finCongr (hsumOf j).symm).injective h)
            (fun m' hm' => ⟨finCongr (hsumOf j) m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [idxOf] using (Finset.mem_filter.mp hm').2⟩, by simp⟩)
        dsimp only at hpe; rw [hstab_eq] at hpe
        simp_rw [hχ_energy] at hpe
        rw [hE_eq_sum j] at hpe
        calc (GOf j)⁻¹ * graphEnergy B E_B (permVec B (χ ∘ idxOf j))
            ≤ (GOf j)⁻¹ * (GOf j * EOf j) := mul_le_mul_of_nonneg_left hpe (by positivity)
          _ = EOf j := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hG_ge1 j]), one_mul]
      have hE_nn : ∀ j, 0 ≤ EOf j := fun j => Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (hlam_nn a)
      have hE_max : ∀ j, EOf j ≤ 6 * (N_max : ℝ) := fun j => by
        calc EOf j ≤ ∑ a : Fin R, (nOf j a : ℝ) * 6 := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hlam_le6 a) (Nat.cast_nonneg _)
          _ = 6 * (∑ a : Fin R, (nOf j a : ℝ)) := by rw [← Finset.sum_mul, mul_comm]
          _ = 6 * (p.val : ℝ) := by congr 1; exact_mod_cast hsumOf j
          _ ≤ 6 * (N_max : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ p.isLt) (by norm_num)
      set S6 := Real.sqrt (6 * (N_max : ℝ))
      have hS6_nn : 0 ≤ S6 := Real.sqrt_nonneg _
      have hsqrt_u : Real.sqrt (graphEnergy B E_B (u k)) ≤
          Real.sqrt (EOf k) + 16 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ := by
        rw [hrep k]
        refine (sqrt_graphEnergy_sum_le B E_B Finset.univ (coeff k) v).trans ?_
        have hd1 : (occP.card : ℝ) + 1 ≤ (r_occ : ℝ) + 1 := by linarith [show (occP.card : ℝ) ≤ (r_occ : ℝ) by exact_mod_cast hd_le]
        have hdiag_le : |coeff k k| * Real.sqrt (graphEnergy B E_B (v k)) ≤
            (1 + 8 * ((occP.card : ℝ) + 1) * δ) * Real.sqrt (EOf k) :=
          mul_le_mul (by
            have := hcoeff_bd k k; rw [ite_eq_left rfl] at this
            have hnn : 0 ≤ 8 * ((occP.card : ℝ) + 1) * δ := by positivity
            exact abs_le.mpr ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩)
            (Real.sqrt_le_sqrt (hEv_le k)) (Real.sqrt_nonneg _) (by positivity)
        have hoff_le : ∑ j ∈ Finset.univ.erase k, |coeff k j| * Real.sqrt (graphEnergy B E_B (v j)) ≤
            (occP.card : ℝ) * (8 * ((occP.card : ℝ) + 1) * δ * S6) := by
          calc _ ≤ ∑ _j ∈ Finset.univ.erase k, (8 * ((occP.card : ℝ) + 1) * δ * S6) :=
                Finset.sum_le_sum fun j hj => mul_le_mul
                  (by have := hcoeff_bd k j; rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1), sub_zero] at this; exact this)
                  (Real.sqrt_le_sqrt ((hEv_le j).trans (hE_max j))) (Real.sqrt_nonneg _) (by positivity)
            _ = ((Finset.univ.erase k).card : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (occP.card : ℝ) * _ := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) (by positivity)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hEk_le : Real.sqrt (EOf k) ≤ S6 := Real.sqrt_le_sqrt (hE_max k)
        have hterm1 : 8 * ((occP.card : ℝ) + 1) * δ * Real.sqrt (EOf k) ≤ 8 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ := by
          have h1 : (occP.card : ℝ) + 1 ≤ ((r_occ : ℝ) + 1) ^ 2 := by
            have : (1 : ℝ) ≤ (r_occ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r_occ]
            exact hd1.trans (by nlinarith)
          calc 8 * ((occP.card : ℝ) + 1) * δ * Real.sqrt (EOf k)
              = 8 * ((occP.card : ℝ) + 1) * Real.sqrt (EOf k) * δ := by ring
            _ ≤ 8 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hEk_le (Real.sqrt_nonneg _) (by positivity)) hδ_nn
        have hterm2 : (occP.card : ℝ) * (8 * ((occP.card : ℝ) + 1) * δ * S6) ≤ 8 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ := by
          have hprod : (occP.card : ℝ) * ((occP.card : ℝ) + 1) ≤ ((r_occ : ℝ) + 1) ^ 2 := by
            calc (occP.card : ℝ) * ((occP.card : ℝ) + 1)
                ≤ ((r_occ : ℝ) + 1) * ((r_occ : ℝ) + 1) := mul_le_mul (by linarith) hd1 (by positivity) (by positivity)
              _ = ((r_occ : ℝ) + 1) ^ 2 := (sq _).symm
          calc (occP.card : ℝ) * (8 * ((occP.card : ℝ) + 1) * δ * S6)
              = 8 * ((occP.card : ℝ) * ((occP.card : ℝ) + 1)) * S6 * δ := by ring
            _ ≤ 8 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hS6_nn) hδ_nn
        linarith
      set ηE : ℝ := 16 * ((r_occ : ℝ) + 1) ^ 2 * S6 * δ
      have hηE_nn : 0 ≤ ηE := by positivity
      have hηE_le : (2 * S6 + 1) * ηE ≤ 1 / β := by
        have hsq6 : S6 ≤ 3 * ((N_max : ℝ) + 1) := by
          have h1 : 6 * (N_max : ℝ) ≤ (3 * ((N_max : ℝ) + 1)) ^ 2 := by
            have := Nat.cast_nonneg (α := ℝ) N_max; nlinarith
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
        have hfac_le : (2 * S6 + 1) * (16 * ((r_occ : ℝ) + 1) ^ 2 * S6) ≤
            1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2 := by
          have hr1 : (1 : ℝ) ≤ ((r_occ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r_occ])
          have hr4 : ((r_occ : ℝ) + 1) ^ 2 ≤ ((r_occ : ℝ) + 1) ^ 4 := by
            calc ((r_occ : ℝ) + 1) ^ 2 = ((r_occ : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
              _ ≤ ((r_occ : ℝ) + 1) ^ 2 * ((r_occ : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hr1 (sq_nonneg _)
              _ = ((r_occ : ℝ) + 1) ^ 4 := by ring
          have hN2 : (2 * S6 + 1) * S6 ≤ 21 * ((N_max : ℝ) + 1) ^ 2 := by
            have h2s : 2 * S6 + 1 ≤ 7 * ((N_max : ℝ) + 1) := by linarith [hsq6, Nat.cast_nonneg (α := ℝ) N_max]
            calc (2 * S6 + 1) * S6 ≤ (7 * ((N_max : ℝ) + 1)) * (3 * ((N_max : ℝ) + 1)) :=
                  mul_le_mul h2s hsq6 hS6_nn (by positivity)
              _ = 21 * ((N_max : ℝ) + 1) ^ 2 := by ring
          calc (2 * S6 + 1) * (16 * ((r_occ : ℝ) + 1) ^ 2 * S6)
              = 16 * ((r_occ : ℝ) + 1) ^ 2 * ((2 * S6 + 1) * S6) := by ring
            _ ≤ 16 * ((r_occ : ℝ) + 1) ^ 4 * (21 * ((N_max : ℝ) + 1) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr4 (by norm_num)) hN2 (by positivity) (by positivity)
            _ = 336 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2 := by ring
            _ ≤ 1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg _)
        calc (2 * S6 + 1) * ηE
            = ((2 * S6 + 1) * (16 * ((r_occ : ℝ) + 1) ^ 2 * S6)) * δ := by dsimp [ηE]; ring
          _ ≤ (1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2) * δ := mul_le_mul_of_nonneg_right hfac_le hδ_nn
          _ ≤ 1 / β := by rw [mul_comm]; exact hδ_bound
      have hηE_le1 : ηE ≤ 1 := by
        have h1 : ηE ≤ (2 * S6 + 1) * ηE := by
          calc ηE = 1 * ηE := (one_mul _).symm
            _ ≤ (2 * S6 + 1) * ηE := mul_le_mul_of_nonneg_right (by linarith) hηE_nn
        exact h1.trans (hηE_le.trans ((div_le_one hβ_pos).mpr hβ1))
      have hsq_u := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_u 2
      rw [Real.sq_sqrt (graphEnergy_nonneg _ _ _), add_sq, Real.sq_sqrt (hE_nn k)] at hsq_u
      have hEk_le : Real.sqrt (EOf k) ≤ S6 := Real.sqrt_le_sqrt (hE_max k)
      have hrem : 2 * Real.sqrt (EOf k) * ηE + ηE ^ 2 ≤ (2 * S6 + 1) * ηE := by
        calc 2 * Real.sqrt (EOf k) * ηE + ηE ^ 2
            ≤ 2 * S6 * ηE + 1 * ηE := add_le_add (mul_le_mul_of_nonneg_right (by linarith) hηE_nn)
                (by rw [sq]; exact mul_le_mul_of_nonneg_right hηE_le1 hηE_nn)
          _ = (2 * S6 + 1) * ηE := by ring
      linarith [hsq_u, hrem, hηE_le]

private lemma box_dirichlet_geom_lb {K R M0 N_max : ℕ} {b ε β : ℝ}
    (hb : 0 < b) (hβ_pos : 0 < β) (hN_def : N_max = R * M0)
    (htrunc_ge : (1 / 2 : ℝ) ≤ (1 - Real.exp (-(M0 : ℝ) * b)) ^ R)
    (lam : Fin R → ℝ) (hlam_nn : ∀ a, 0 ≤ lam a)
    (hsum_lb : (K : ℝ) ^ 3 * (pressP b - ε) ≤ ∑ a : Fin R, -Real.log (1 - Real.exp (-b - β * lam a)))
    {B : Type*} [Fintype B] {d : Fin (N_max + 1) → ℕ}
    (eP : ∀ p : Fin (N_max + 1), Fin (d p) ≃ (Finset.univ.filter fun n : Fin R → Fin M0 => ∑ a : Fin R, (n a).val = p.val))
    (E : ∀ p : Fin (N_max + 1), Fin (d p) → ℝ)
    (hE_le : ∀ p j, E p j ≤ (∑ a : Fin R, (((eP p j).1 a).val : ℝ) * lam a) + 1 / β) :
    (1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε)) ≤
      ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
        ∑ j : Fin (d p), Real.exp (-β * E p j) := by
  let occP (p : Fin (N_max + 1)) : Finset (Fin R → Fin M0) :=
    Finset.univ.filter fun n => ∑ a : Fin R, (n a).val = p.val
  have hprod_sum : Real.exp (-1) * ∑ n : Fin R → Fin M0,
      Real.exp (∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a))) ≤
      ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
        ∑ j : Fin (d p), Real.exp (-β * E p j) := by
    calc Real.exp (-1) * ∑ n : Fin R → Fin M0, Real.exp (∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a)))
        = ∑ n : Fin R → Fin M0, Real.exp (-b * ((∑ a : Fin R, (n a).val : ℕ) : ℝ)) *
            Real.exp (-β * ((∑ a : Fin R, ((n a).val : ℝ) * lam a) + 1 / β)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Real.exp_add, ← Real.exp_add]; congr 1
          rw [Nat.cast_sum, Finset.mul_sum, show -β * ((∑ a : Fin R, ((n a).val : ℝ) * lam a) + 1 / β) =
            -1 + ∑ a : Fin R, -(β * ((n a).val : ℝ) * lam a) by
              field_simp [hβ_pos.ne']; rw [Finset.mul_sum, Finset.sum_neg_distrib]; ring]
          rw [show ∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a)) =
              ∑ i : Fin R, -b * ((n i).val : ℝ) + ∑ a : Fin R, -(β * ((n a).val : ℝ) * lam a) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          ring
      _ = ∑ p : Fin (N_max + 1), ∑ n ∈ occP p,
            Real.exp (-b * (p.val : ℝ)) * Real.exp (-β * ((∑ a : Fin R, ((n a).val : ℝ) * lam a) + 1 / β)) := by
          let gSum : (Fin R → Fin M0) → Fin (N_max + 1) := fun n => ⟨∑ a : Fin R, (n a).val, by
            have hle : ∑ a : Fin R, (n a).val ≤ ∑ _a : Fin R, M0 := Finset.sum_le_sum fun a _ => (n a).isLt.le
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
            omega⟩
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (N_max + 1))))
            (g := gSum) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hfilt : Finset.univ.filter (fun n : Fin R → Fin M0 => gSum n = p) = occP p := by
            ext n; simp [gSum, occP, Fin.ext_iff]
          rw [hfilt]; exact Finset.sum_congr rfl fun n hn => by
            rw [show ∑ a : Fin R, (n a).val = p.val from (Finset.mem_filter.mp hn).2]
      _ ≤ ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
            ∑ j : Fin (d p), Real.exp (-β * E p j) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← Finset.sum_coe_sort (occP p), ← Fintype.sum_equiv (eP p) _ (fun n => Real.exp (-β * ((∑ a : Fin R, ((n.1 a).val : ℝ) * lam a) + 1 / β))) fun _ => rfl]
          exact Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (by nlinarith [hE_le p j, hβ_pos])
  have hgeom_lb : (1 / 2 : ℝ) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε)) ≤
      ∑ n : Fin R → Fin M0, Real.exp (∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a))) := by
    have hfac : ∑ n : Fin R → Fin M0, Real.exp (∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a))) =
        ∏ a : Fin R, ∑ m : Fin M0, Real.exp (-((m.val : ℝ) * (b + β * lam a))) := by
      simp_rw [Real.exp_sum]; exact (Fintype.prod_sum fun a (m : Fin M0) => Real.exp (-((m.val : ℝ) * (b + β * lam a)))).symm
    rw [hfac]
    have h1d : ∀ a : Fin R, (1 - Real.exp (-(M0 : ℝ) * b)) * (1 - Real.exp (-b - β * lam a))⁻¹ ≤
        ∑ m : Fin M0, Real.exp (-((m.val : ℝ) * (b + β * lam a))) := fun a => by
      set x := Real.exp (-b - β * lam a)
      have hx_pos : 0 < x := Real.exp_pos _
      have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hb, hβ_pos, hlam_nn a])
      have hgeom : ∑ m : Fin M0, Real.exp (-((m.val : ℝ) * (b + β * lam a))) = (1 - x ^ M0) / (1 - x) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => Real.exp (-((m : ℝ) * (b + β * lam a)))) M0]
        have heq : ∑ m ∈ Finset.range M0, Real.exp (-((m : ℝ) * (b + β * lam a))) = ∑ m ∈ Finset.range M0, x ^ m :=
          Finset.sum_congr rfl fun m _ => by dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq, geom_sum_eq hx_lt.ne]; field_simp [(sub_ne_zero.mpr hx_lt.ne), (sub_ne_zero.mpr hx_lt.ne')]; ring
      rw [hgeom, mul_comm, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : x ^ M0 ≤ Real.exp (-(M0 : ℝ) * b) := by
        dsimp [x]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hbl : 0 ≤ β * lam a := mul_nonneg hβ_pos.le (hlam_nn a)
        have hm := mul_le_mul_of_nonneg_left (show -b - β * lam a ≤ -b by linarith) (Nat.cast_nonneg (α := ℝ) M0)
        linarith
      linarith
    have hprod_ge : (1 - Real.exp (-(M0 : ℝ) * b)) ^ R *
        ∏ a : Fin R, (1 - Real.exp (-b - β * lam a))⁻¹ ≤
        ∏ a : Fin R, ∑ m : Fin M0, Real.exp (-((m.val : ℝ) * (b + β * lam a))) := by
      rw [show (1 - Real.exp (-(M0 : ℝ) * b)) ^ R = ∏ _a : Fin R, (1 - Real.exp (-(M0 : ℝ) * b)) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun a _ => ?_) (fun a _ => h1d a)
      have h1 : 0 ≤ 1 - Real.exp (-(M0 : ℝ) * b) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M0) hb.le]))
      have h2 : 0 ≤ (1 - Real.exp (-b - β * lam a))⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hβ_pos.le (hlam_nn a)])))
      exact mul_nonneg h1 h2
    have hlog_eq : ∏ a : Fin R, (1 - Real.exp (-b - β * lam a))⁻¹ =
        Real.exp (∑ a : Fin R, -Real.log (1 - Real.exp (-b - β * lam a))) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun a _ => ?_
      have hpos : 0 < 1 - Real.exp (-b - β * lam a) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_nonneg hβ_pos.le (hlam_nn a)]))
      rw [Real.exp_neg, Real.exp_log hpos]
    calc (1 / 2 : ℝ) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε))
        ≤ (1 - Real.exp (-(M0 : ℝ) * b)) ^ R * Real.exp (∑ a : Fin R, -Real.log (1 - Real.exp (-b - β * lam a))) :=
            mul_le_mul htrunc_ge (Real.exp_le_exp.mpr hsum_lb) (by positivity) (by positivity)
      _ = (1 - Real.exp (-(M0 : ℝ) * b)) ^ R * ∏ a : Fin R, (1 - Real.exp (-b - β * lam a))⁻¹ := by rw [← hlog_eq]
      _ ≤ _ := hprod_ge
  calc (1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε))
      = Real.exp (-1) * ((1 / 2 : ℝ) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε))) := by ring
    _ ≤ Real.exp (-1) * ∑ n : Fin R → Fin M0, Real.exp (∑ a : Fin R, -(((n a).val : ℝ) * (b + β * lam a))) :=
          mul_le_mul_of_nonneg_left hgeom_lb (Real.exp_pos _).le
    _ ≤ _ := hprod_sum

private lemma dirichlet_mode_props {l r0 R : ℕ} {a c : Fin 3 → ℕ} (hc : ∀ i, c i ≤ l + 3)
    (hhab : ∀ i, a i + 2 < c i) (hL'_ge_r0 : ∀ i, r0 < c i - 1 - (a i + 1))
    (hside_ratio : ∀ i : Fin 3, c i - a i ≤ 2 * (c i - 1 - (a i + 1) + 1))
    {K : ℕ} {β : ℝ} (hK1 : 1 ≤ (K : ℝ)) (hsqrt_pos : 0 < Real.sqrt β)
    (hL'_half : ∀ i : Fin 3, (K : ℝ) * Real.sqrt β / 2 ≤ ((c i - 1 - (a i + 1) : ℕ) : ℝ) + 1)
    (hcard_B_eq : (boxSet l a c).card = ∏ i : Fin 3, (c i - a i))
    (E_B : Finset (boxSet l a c × boxSet l a c))
    (hE_eq : E_B = (boxEdges l a c).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hc he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hc he).2⟩))
    (eR : Fin R ≃ (Fin 3 → Fin r0)) :
    let B := boxSet l a c
    let c_lo : Fin 3 → ℕ := fun i => a i + 1
    let c_hi : Fin 3 → ℕ := fun i => c i - 1
    let C := boxSet l c_lo c_hi
    let χ : Fin R → B → ℝ := fun q x => dirPhiBox c_lo c_hi (fun i => (eR q i).val) x.1
    let lam : Fin R → ℝ := fun q =>
      ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR q i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)))
    let M_sup : ℝ := ∏ i : Fin 3, Real.sqrt (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))
    (∀ a₁ a₂ : Fin R, ∑ x : B, χ a₁ x * χ a₂ x = if a₁ = a₂ then 1 else 0) ∧
    (∀ q (x : B), x.1 ∉ C → χ q x = 0) ∧
    (∀ q : Fin R, (1 / 2 : ℝ) * ∑ e ∈ E_B, (χ q e.1 - χ q e.2) ^ 2 = lam q) ∧
    (∀ q : Fin R, 0 ≤ lam q) ∧
    (∀ q : Fin R, lam q ≤ 6) ∧
    0 ≤ M_sup ∧
    (∀ q (x : B), |χ q x| ≤ M_sup) ∧
    (B.card : ℝ) * M_sup ^ 2 ≤ 64 ∧
    M_sup ^ 2 ≤ (4 / ((K : ℝ) * Real.sqrt β)) ^ 3 := by
  intro B c_lo c_hi C χ lam M_sup
  have hc_hi_le : ∀ i : Fin 3, c_hi i ≤ l + 3 := fun i => by dsimp [c_hi]; have := hc i; omega
  have hM_sq : M_sup ^ 2 = ∏ i : Fin 3, (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)) := by
    dsimp [M_sup]; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _, fun q x => dirPhiBox_abs_le c_lo c_hi _ x.1, ?_, ?_⟩
  · intro a₁ a₂
    have hC_sub : C ⊆ B := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i => by
      have hi := (Finset.mem_filter.mp hx).2 i; dsimp [c_lo, c_hi] at hi; omega⟩
    have hsum_eq : ∑ x : B, χ a₁ x * χ a₂ x =
        ∑ x ∈ C, dirPhiBox c_lo c_hi (fun i => (eR a₁ i).val) x * dirPhiBox c_lo c_hi (fun i => (eR a₂ i).val) x := by
      rw [Finset.sum_coe_sort B (fun x => dirPhiBox c_lo c_hi (fun i => (eR a₁ i).val) x * dirPhiBox c_lo c_hi (fun i => (eR a₂ i).val) x)]
      symm; refine Finset.sum_subset hC_sub fun x _ hnot => ?_
      have hcond : ¬ ∀ i : Fin 3, c_lo i ≤ (x i).val ∧ (x i).val < c_hi i := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      simp [dirPhiBox, hcond]
    rw [hsum_eq, dirPhiBox_orthonormal hc_hi_le
      (fun i => lt_trans (eR a₁ i).isLt (hL'_ge_r0 i))
      (fun i => lt_trans (eR a₂ i).isLt (hL'_ge_r0 i))]
    by_cases h : a₁ = a₂
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun heq => h (eR.injective (funext fun i => Fin.ext (congr_fun heq i)))]
  · intro q x hx
    have hcond : ¬ ∀ i : Fin 3, c_lo i ≤ (x.1 i).val ∧ (x.1 i).val < c_hi i := fun h =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, h⟩)
    simp [χ, dirPhiBox, hcond]
  · intro q
    rw [hE_eq, Finset.sum_image (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h =>
      Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h))))]
    have h1 := dirPhiBox_energy hc hhab (fun i => lt_trans (eR q i).isLt (hL'_ge_r0 i))
    have hsum : ∑ e ∈ (boxEdges l a c).attach,
        (χ q ⟨e.1.1, (boxEdges_subset_endpoints hc e.2).1⟩ - χ q ⟨ferroTip e.1, (boxEdges_subset_endpoints hc e.2).2⟩) ^ 2 =
        ∑ e ∈ boxEdges l a c,
          (dirPhiBox c_lo c_hi (fun i => (eR q i).val) e.1 - dirPhiBox c_lo c_hi (fun i => (eR q i).val) (ferroTip e)) ^ 2 :=
      Finset.sum_attach (boxEdges l a c)
        (fun e => (dirPhiBox c_lo c_hi (fun i => (eR q i).val) e.1 - dirPhiBox c_lo c_hi (fun i => (eR q i).val) (ferroTip e)) ^ 2)
    rw [hsum, h1]; ring
  · exact fun _ => Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  · intro q; calc lam q ≤ ∑ _i : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [Real.neg_one_le_cos (Real.pi * (((eR q i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))]
      _ = 6 := by norm_num
  · rw [hcard_B_eq, Nat.cast_prod, hM_sq, ← Finset.prod_mul_distrib]
    calc ∏ i : Fin 3, ((c i - a i : ℕ) : ℝ) * (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))
        ≤ ∏ _i : Fin 3, (4 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
            have h1r : ((c i - a i : ℕ) : ℝ) ≤ 2 * (((c_hi i - c_lo i : ℕ) : ℝ) + 1) := by exact_mod_cast hside_ratio i
            rw [show ((c i - a i : ℕ) : ℝ) * (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)) =
              ((c i - a i : ℕ) : ℝ) * 2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1) by ring, div_le_iff₀ (by positivity)]
            linarith
      _ = 64 := by norm_num
  · rw [hM_sq]
    calc ∏ i : Fin 3, (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))
        ≤ ∏ _i : Fin 3, (4 / ((K : ℝ) * Real.sqrt β)) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
            have := hL'_half i
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ = (4 / ((K : ℝ) * Real.sqrt β)) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma dirichlet_sum_mono_box {r0 R M_base : ℕ} {b β : ℝ} (hb : 0 < b) (hβ_pos : 0 < β)
    (eR : Fin R ≃ (Fin 3 → Fin r0)) (c_lo c_hi : Fin 3 → ℕ)
    (hM_base_le : ∀ i : Fin 3, M_base ≤ c_hi i - c_lo i)
    (hr_le : r0 ≤ M_base + 1) :
    (∑ q : Fin 3 → Fin r0, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
        (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M_base : ℝ) + 1)))))) ≤
      ∑ a : Fin R, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
        (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))))) := by
  let gIso : (Fin 3 → Fin r0) → ℝ := fun q =>
    -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M_base : ℝ) + 1)))))
  have heq : ∑ q : Fin 3 → Fin r0, gIso q = ∑ a : Fin R, gIso (eR a) :=
    (Fintype.sum_equiv eR (fun a => gIso (eR a)) gIso (fun _ => rfl)).symm
  rw [show (∑ q : Fin 3 → Fin r0, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M_base : ℝ) + 1)))))) = ∑ a : Fin R, gIso (eR a) from heq]
  refine Finset.sum_le_sum fun a _ => ?_
  have hle_lam : (∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)))) ≤
      ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / ((M_base : ℝ) + 1))) :=
    Finset.sum_le_sum fun i _ => by
      have hθ_le : Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1) ≤
          Real.pi * (((eR a i).val : ℝ) + 1) / ((M_base : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ (hM_base_le i))
      have hri : ((eR a i).val : ℝ) + 1 ≤ (M_base : ℝ) + 1 := by
        exact_mod_cast (eR a i).isLt.trans_le hr_le
      have hθ_pi : Real.pi * (((eR a i).val : ℝ) + 1) / ((M_base : ℝ) + 1) ≤ Real.pi :=
        (div_le_iff₀ (by positivity)).mpr (by have := mul_le_mul_of_nonneg_left hri Real.pi_pos.le; linarith)
      have hcos := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hθ_le.trans hθ_pi⟩ ⟨by positivity, hθ_pi⟩ hθ_le
      linarith
  have hnn' : 0 ≤ ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))) :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  exact neg_le_neg (Real.log_le_log
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_nonneg hβ_pos.le hnn'])))
    (by
      have := Real.exp_le_exp.mpr (show -b - β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / ((M_base : ℝ) + 1))) ≤
          -b - β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))) by
        linarith [mul_le_mul_of_nonneg_left hle_lam hβ_pos.le])
      linarith))

/-- Single-box Dirichlet Fock-state lower bound:
for any box `B = boxSet l a c` with side lengths in `[K √β, (K+1) √β]`, there exist orthonormal
vectors in `secSub B p` (`p ≤ N_max ≤ |B|/4`) supported strictly in `C = boxSet l (a+1) (c-1)`
satisfying `∑_{p ≤ N_max} e^{-b p} ∑_j e^{-β * graphEnergy B E_B (u p j)} ≥ (1/2) e^{-1} e^{K^3 (pressP b - ε)}`. -/
theorem single_box_dirichlet_fock {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ N_max : ℕ, ∃ B0 : ℝ, 1 ≤ B0 ∧
        ∀ (l : ℕ) (a c : Fin 3 → ℕ) (hc : ∀ i, c i ≤ l + 3)
          (E_B : Finset (boxSet l a c × boxSet l a c))
          (hE_eq : E_B = (boxEdges l a c).attach.image fun ⟨e, he⟩ =>
            (⟨e.1, (boxEdges_subset_endpoints hc he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hc he).2⟩))
          (β : ℝ) (hβ : B0 ≤ β)
          (hlo : ∀ i : Fin 3, (K : ℝ) * Real.sqrt β ≤ ((c i - a i : ℕ) : ℝ))
          (hhi : ∀ i : Fin 3, ((c i - a i : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β),
          let B := boxSet l a c
          let C := boxSet l (fun i => a i + 1) (fun i => c i - 1)
          N_max ≤ B.card / 4 ∧
          ∃ (d : Fin (N_max + 1) → ℕ) (u : ∀ p : Fin (N_max + 1), Fin (d p) → EuclideanSpace ℝ (B → Bool)),
            (∀ p, Orthonormal ℝ (u p)) ∧
            (∀ p j, u p j ∈ secSub B p.val) ∧
            (∀ p j, supportedIn B C (u p j)) ∧
            (1 / 2 : ℝ) * Real.exp (-1) * Real.exp ((K : ℝ) ^ 3 * (pressP b - ε)) ≤
              ∑ p : Fin (N_max + 1), Real.exp (-b * (p.val : ℝ)) *
                ∑ j : Fin (d p), Real.exp (-β * graphEnergy B E_B (u p j)) := by
  obtain ⟨K0, hK0_ge, hdir⟩ := dirichlet_log_sum_lb hb hε
  refine ⟨K0, hK0_ge, fun K hK => ?_⟩
  obtain ⟨r0, hr0_1, B1, _, hdir_K⟩ := hdir K hK
  set R : ℕ := r0 ^ 3
  have hR_pos : 0 < R := pow_pos (by omega) 3
  obtain ⟨M0, hM0_gt⟩ := exists_nat_gt ((Real.log (2 * (R : ℝ)) + 1) / b)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
  have hM0_1 : 1 ≤ M0 := by
    have hlog_nn : 0 ≤ Real.log (2 * (R : ℝ)) := Real.log_nonneg (by linarith)
    have : 0 < M0 := by exact_mod_cast lt_of_lt_of_le (div_pos (by linarith) hb) hM0_gt.le
    omega
  have htrunc_ge : (1 / 2 : ℝ) ≤ (1 - Real.exp (-(M0 : ℝ) * b)) ^ R := by
    have hexp_le : Real.exp (-(M0 : ℝ) * b) ≤ 1 / (2 * (R : ℝ)) := by
      have h1 : Real.log (2 * (R : ℝ)) ≤ (M0 : ℝ) * b := by linarith [(div_lt_iff₀ hb).mp hM0_gt]
      rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (R : ℝ)), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hle1 : Real.exp (-(M0 : ℝ) * b) ≤ 1 :=
      hexp_le.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hbern : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x ≤ 1 → 1 - (n : ℝ) * x ≤ (1 - x) ^ n := fun x n hx0 hx1 => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]; push_cast
        have hstep : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have : 1 - ((n : ℝ) + 1) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) n]
        linarith
    have hmul : (R : ℝ) * Real.exp (-(M0 : ℝ) * b) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by field_simp [(Nat.cast_pos.mpr hR_pos).ne'])
    linarith [hbern (Real.exp (-(M0 : ℝ) * b)) R (Real.exp_pos _).le hle1, hmul]
  set N_max : ℕ := R * M0
  set r_occ : ℕ := M0 ^ R
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  set C_gs : ℝ := (N_max.factorial : ℝ) * (N_max : ℝ) ^ 2 * (64 : ℝ) ^ N_max * (4 / (K : ℝ)) ^ 3 *
    (1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2)
  set B0 : ℝ := max (max B1 16) (max ((4 * (N_max : ℝ) + 2 * (r0 : ℝ) + 16) ^ 2) (C_gs ^ 2 + 1))
  refine ⟨N_max, B0, le_trans (by norm_num) ((le_max_right _ _).trans (le_max_left _ _)),
    fun l a c hc E_B hE_eq β hβ hlo _ => ?_⟩
  have hB1_le : B1 ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ_pos : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt β := by nlinarith [Real.sq_sqrt hβ_pos.le]
  have hsqrt_geN : 4 * (N_max : ℝ) + 2 * (r0 : ℝ) + 16 ≤ Real.sqrt β := by
    have h1 : (4 * (N_max : ℝ) + 2 * (r0 : ℝ) + 16) ^ 2 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
    nlinarith [Real.sq_sqrt hβ_pos.le, Nat.cast_nonneg (α := ℝ) N_max, Nat.cast_nonneg (α := ℝ) r0]
  have hsqrt_geC : C_gs ≤ Real.sqrt β := by
    have h1 : C_gs ^ 2 ≤ β := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hβ)]
    nlinarith [Real.sq_sqrt hβ_pos.le, (show 0 ≤ C_gs by positivity)]
  let B := boxSet l a c
  let c_lo : Fin 3 → ℕ := fun i => a i + 1
  let c_hi : Fin 3 → ℕ := fun i => c i - 1
  let C := boxSet l c_lo c_hi
  have hside_ge : ∀ i : Fin 3, 4 * N_max + 2 * r0 + 16 ≤ c i - a i := fun i => by
    have : (4 * (N_max : ℝ) + 2 * (r0 : ℝ) + 16) ≤ ((c i - a i : ℕ) : ℝ) := by nlinarith [hlo i, hsqrt_geN, hK1]
    exact_mod_cast this
  have hhab : ∀ i : Fin 3, a i + 2 < c i := fun i => by have := hside_ge i; omega
  have hL'_eq : ∀ i : Fin 3, c_hi i - c_lo i = c i - a i - 2 := fun i => by
    have := hhab i; dsimp [c_lo, c_hi]; omega
  have hL'_ge_r0 : ∀ i : Fin 3, r0 < c_hi i - c_lo i := fun i => by
    have := hside_ge i; rw [hL'_eq i]; omega
  have hL'_ge_real : ∀ i : Fin 3, (K : ℝ) * Real.sqrt β - 2 ≤ ((c_hi i - c_lo i : ℕ) : ℝ) := fun i => by
    rw [hL'_eq i, Nat.cast_sub (by have := hhab i; omega : 2 ≤ c i - a i)]; push_cast; linarith [hlo i]
  have hL'_half : ∀ i : Fin 3, (K : ℝ) * Real.sqrt β / 2 ≤ ((c_hi i - c_lo i : ℕ) : ℝ) + 1 := fun i => by
    nlinarith [hL'_ge_real i, hK1, hsqrt_ge4]
  have hc_hi_le : ∀ i : Fin 3, c_hi i ≤ l + 3 := fun i => by dsimp [c_hi]; have := hc i; omega
  have hcard_B_eq : B.card = ∏ i : Fin 3, (c i - a i) := boxSet_card_eq l a c hc
  have hcard_B : N_max ≤ B.card / 4 := by
    have hprod_lb : (4 * N_max + 2 * r0 + 16) ^ 3 ≤ B.card := by
      rw [hcard_B_eq]
      calc (4 * N_max + 2 * r0 + 16) ^ 3 = ∏ _i : Fin 3, (4 * N_max + 2 * r0 + 16) := by simp
        _ ≤ ∏ i : Fin 3, (c i - a i) := by gcongr with i _; exact hside_ge i
    have hbase : 1 ≤ 4 * N_max + 2 * r0 + 16 := by omega
    have hpow_ge : 4 * N_max + 2 * r0 + 16 ≤ (4 * N_max + 2 * r0 + 16) ^ 3 :=
      le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right hbase (by norm_num))
    omega
  refine ⟨hcard_B, ?_⟩
  have hcard_mode : Fintype.card (Fin 3 → Fin r0) = R := by simp [R]
  let eR : Fin R ≃ (Fin 3 → Fin r0) := (Fintype.equivFinOfCardEq hcard_mode).symm
  let χ : Fin R → B → ℝ := fun a x => dirPhiBox c_lo c_hi (fun i => (eR a i).val) x.1
  let lam : Fin R → ℝ := fun a =>
    ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((eR a i).val : ℝ) + 1) / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)))
  set M_sup : ℝ := ∏ i : Fin 3, Real.sqrt (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1))
  obtain ⟨hχ_orth, hχ_supp, hχ_energy, hlam_nn, hlam_le6, hM_sup_nn, hχ_bd, hB_Msup, hM_sup_sq_le⟩ :=
    dirichlet_mode_props hc hhab hL'_ge_r0 (fun i => by have := hside_ge i; rw [hL'_eq i]; omega)
      hK1 hsqrt_pos hL'_half hcard_B_eq E_B hE_eq eR
  set δ : ℝ := (N_max.factorial : ℝ) * (N_max : ℝ) ^ 2 * (64 : ℝ) ^ N_max * (4 / ((K : ℝ) * Real.sqrt β)) ^ 3
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_C : δ * (1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2) = C_gs / (β * Real.sqrt β) := by
    dsimp only [δ, C_gs]
    have hsq : (Real.sqrt β) ^ 3 = β * Real.sqrt β := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hβ_pos.le]
    rw [div_pow, mul_pow, div_pow, hsq]; field_simp [hK_pos.ne', hβ_pos.ne', hsqrt_pos.ne']
  have hδ_bound : δ * (1000 * ((r_occ : ℝ) + 1) ^ 4 * ((N_max : ℝ) + 1) ^ 2) ≤ 1 / β := by
    rw [hδ_C, div_le_div_iff₀ (mul_pos hβ_pos hsqrt_pos) hβ_pos]
    calc C_gs * β ≤ Real.sqrt β * β := mul_le_mul_of_nonneg_right hsqrt_geC hβ_pos.le
      _ = 1 * (β * Real.sqrt β) := by ring
  have hM_δ : ∀ m : ℕ, 1 ≤ m → m ≤ N_max →
      (m.factorial : ℝ) * (m : ℝ) ^ 2 * (64 : ℝ) ^ m * M_sup ^ 2 ≤ δ := fun m _ hmN => by
    dsimp only [δ]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le hmN)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmN) 2) (by positivity) (by positivity))
        (pow_le_pow_right₀ (by norm_num) hmN) (by positivity) (by positivity))
      hM_sup_sq_le (sq_nonneg _) (by positivity)
  let occP (p : Fin (N_max + 1)) : Finset (Fin R → Fin M0) :=
    Finset.univ.filter fun n => ∑ a : Fin R, (n a).val = p.val
  let d : Fin (N_max + 1) → ℕ := fun p => (occP p).card
  let eP (p : Fin (N_max + 1)) : Fin (d p) ≃ occP p := (Fintype.equivFinOfCardEq (Fintype.card_coe (occP p))).symm
  have hsector : ∀ p : Fin (N_max + 1),
      ∃ u : Fin (d p) → EuclideanSpace ℝ (B → Bool),
        Orthonormal ℝ u ∧
        (∀ j, u j ∈ secSub B p.val) ∧
        (∀ j, supportedIn B C (u j)) ∧
        (∀ j, graphEnergy B E_B (u j) ≤ (∑ a : Fin R, (((eP p j).1 a).val : ℝ) * lam a) + 1 / β) :=
    fun p => box_fock_sector_basis B C E_B hM0_1 rfl rfl χ lam hχ_orth hχ_supp hχ_energy
      hlam_nn hlam_le6 hM_sup_nn hβ_pos (by linarith) hδ_nn hχ_bd hB_Msup hM_δ hδ_bound p
  choose u hu_orth hu_sec hu_supp hu_E using hsector
  refine ⟨d, u, hu_orth, hu_sec, hu_supp, ?_⟩
  let M_base : ℕ := ⌊(K : ℝ) * Real.sqrt β⌋₊ - 2
  have hfl_ge : 4 ≤ ⌊(K : ℝ) * Real.sqrt β⌋₊ := Nat.le_floor (by
    calc (4 : ℝ) = 1 * 4 := by norm_num
      _ ≤ (K : ℝ) * Real.sqrt β := mul_le_mul hK1 hsqrt_ge4 (by norm_num) (by positivity))
  have hM_base_lb : (K : ℝ) * Real.sqrt β - 3 ≤ (M_base : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((K : ℝ) * Real.sqrt β)
    dsimp [M_base]; rw [Nat.cast_sub (by omega : 2 ≤ ⌊(K : ℝ) * Real.sqrt β⌋₊)]; push_cast; linarith
  have hM_base_le : ∀ i : Fin 3, M_base ≤ c_hi i - c_lo i := fun i => by
    have hfl : (⌊(K : ℝ) * Real.sqrt β⌋₊ : ℝ) ≤ (K : ℝ) * Real.sqrt β := Nat.floor_le (by positivity)
    have hsub_le : (M_base : ℝ) ≤ (⌊(K : ℝ) * Real.sqrt β⌋₊ : ℝ) - 2 := by
      dsimp [M_base]; rw [Nat.cast_sub (by omega : 2 ≤ ⌊(K : ℝ) * Real.sqrt β⌋₊)]; push_cast; rfl
    exact_mod_cast (by linarith [hL'_ge_real i] : (M_base : ℝ) ≤ ((c_hi i - c_lo i : ℕ) : ℝ))
  have hsum_lb : (K : ℝ) ^ 3 * (pressP b - ε) ≤ ∑ a : Fin R, -Real.log (1 - Real.exp (-b - β * lam a)) :=
    (hdir_K β hB1_le M_base hM_base_lb).trans
      (dirichlet_sum_mono_box hb hβ_pos eR c_lo c_hi hM_base_le (by
        have h2 : (2 * (r0 : ℝ) + 16) ≤ (K : ℝ) * Real.sqrt β := by
          calc 2 * (r0 : ℝ) + 16 ≤ Real.sqrt β := by linarith [hsqrt_geN, Nat.cast_nonneg (α := ℝ) N_max]
            _ = 1 * Real.sqrt β := (one_mul _).symm
            _ ≤ (K : ℝ) * Real.sqrt β := mul_le_mul_of_nonneg_right hK1 hsqrt_pos.le
        exact_mod_cast (by linarith [hM_base_lb, h2] : (r0 : ℝ) ≤ (M_base : ℝ) + 1)))
  exact box_dirichlet_geom_lb (B := B) hb hβ_pos rfl htrunc_ge lam hlam_nn hsum_lb eP
    (fun p j => graphEnergy B E_B (u p j)) hu_E

end Conjectures.EdgePublic.FerroThermalPressureLimits
