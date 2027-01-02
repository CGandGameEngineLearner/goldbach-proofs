import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.GoodRootArrow

/-
Auxiliary combinatorial, stabilizer, coset-averaging, bad-root union-bound,
and conditional-resampling contraction lemmas for GoodRootDecoupling.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology
open scoped Classical

lemma V_ge_27 (l : ℕ) : 27 ≤ V l := by
  unfold V
  have h : 3 ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simpa using h

lemma card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
    Finset.filter_union_filter_not_eq]

lemma V_tendsto_atTop : Tendsto (fun l : ℕ => (V l : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun l => ?_) tendsto_natCast_atTop_atTop
  have h : l ≤ V l := by
    unfold V
    have h1 : l ≤ l + 3 := by omega
    have h2 : 1 ≤ (l + 3) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast h

lemma inv_V_tendsto_zero : Tendsto (fun l : ℕ => (1 : ℝ) / (V l : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop V_tendsto_atTop

lemma trunc_err_tendsto_zero {b : ℕ} (hb : b ≤ 4) :
    Tendsto (fun l : ℕ =>
      ((V l : ℝ) + 1) * (((V l).descFactorial b : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)))
      atTop (nhds 0) := by
  have hdom : Tendsto (fun l : ℕ => (2 : ℝ) / (V l : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop V_tendsto_atTop
  refine squeeze_zero (fun l => by positivity) (fun l => ?_) hdom
  have hV1 : (1 : ℝ) ≤ (V l : ℝ) := by
    have := V_ge_27 l
    exact_mod_cast (by omega : 1 ≤ V l)
  have hVpos : (0 : ℝ) < (V l : ℝ) := by positivity
  have hdesc : (((V l).descFactorial b : ℕ) : ℝ) ≤ (V l : ℝ) ^ b := by
    exact_mod_cast Nat.descFactorial_le_pow (V l) b
  have hpow : (V l : ℝ) ^ b ≤ (V l : ℝ) ^ 4 :=
    pow_le_pow_right₀ hV1 hb
  have h1 : (V l : ℝ) + 1 ≤ 2 * (V l : ℝ) := by linarith
  have h2 : ((V l : ℝ) + 1) * (((V l).descFactorial b : ℕ) : ℝ) ≤ 2 * (V l : ℝ) ^ 5 := by
    calc ((V l : ℝ) + 1) * (((V l).descFactorial b : ℕ) : ℝ)
        ≤ (2 * (V l : ℝ)) * (V l : ℝ) ^ 4 :=
          mul_le_mul h1 (hdesc.trans hpow) (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (V l : ℝ) ^ 5 := by ring
  have h3 : (2 * (V l : ℝ) ^ 5) * (V l : ℝ) ^ (-(10 : ℤ)) = 2 / (V l : ℝ) ^ 5 := by
    rw [zpow_neg]
    have hpow10 : (V l : ℝ) ^ (10 : ℤ) = (V l : ℝ) ^ (10 : ℕ) := by norm_cast
    rw [hpow10]
    field_simp [hVpos.ne']
  have h4 : 2 / (V l : ℝ) ^ 5 ≤ 2 / (V l : ℝ) := by
    have hV5 : (V l : ℝ) ≤ (V l : ℝ) ^ 5 := by
      have : (V l : ℝ) ^ 1 ≤ (V l : ℝ) ^ 5 := pow_le_pow_right₀ hV1 (by omega)
      simpa using this
    exact div_le_div_of_nonneg_left (by norm_num) hVpos hV5
  calc ((V l : ℝ) + 1) * (((V l).descFactorial b : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ))
      ≤ (2 * (V l : ℝ) ^ 5) * (V l : ℝ) ^ (-(10 : ℤ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 / (V l : ℝ) ^ 5 := h3
    _ ≤ 2 / (V l : ℝ) := h4

lemma Q2_prob_conj {l : ℕ} (γ σ : Equiv.Perm (X l)) :
    Q2_prob l (γ * σ * γ⁻¹) = Q2_prob l σ := by
  unfold Q2_prob
  rw [wt0_conj]

lemma Q2_prob_pos (l : ℕ) (σ : Equiv.Perm (X l)) : 0 < Q2_prob l σ := by
  unfold Q2_prob
  exact div_pos (wt0_pos σ) (by positivity)

lemma sum_Q2_conj_equiv {l : ℕ} (τ : Equiv.Perm (X l)) (f : Equiv.Perm (X l) → ℝ) :
    (∑ π : Equiv.Perm (X l), Q2_prob l π * f (τ⁻¹ * π * τ)) =
      ∑ π : Equiv.Perm (X l), Q2_prob l π * f π := by
  let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
    { toFun := fun π => τ⁻¹ * π * τ
      invFun := fun π => τ * π * τ⁻¹
      left_inv := fun π => by dsimp only; group
      right_inv := fun π => by dsimp only; group }
  refine Fintype.sum_equiv eqv _ _ fun π => ?_
  dsimp only [eqv, Equiv.coe_fn_mk]
  have hq : Q2_prob l (τ⁻¹ * π * τ) = Q2_prob l π := by
    simpa only [inv_inv] using Q2_prob_conj τ⁻¹ π
  rw [hq]

lemma sum_pull_const_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (c : ℝ) (a : α → ℝ) (F : α → β → γ → ℝ) :
    (∑ x : α, ∑ y : β, c * a x * ∑ z : γ, F x y z) =
      c * ∑ z : γ, ∑ y : β, ∑ x : α, a x * F x y z := by
  have h1 : (∑ x : α, ∑ y : β, c * a x * ∑ z : γ, F x y z) =
      c * ∑ x : α, ∑ y : β, ∑ z : γ, a x * F x y z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [h1]
  congr 1
  rw [Finset.sum_comm]
  have h2 : (∑ y : β, ∑ x : α, ∑ z : γ, a x * F x y z) =
      ∑ y : β, ∑ z : γ, ∑ x : α, a x * F x y z :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h2, Finset.sum_comm]

lemma sum_pull_const_swap5 {α β γ₁ γ₂ γ₃ : Type*}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (c : ℝ) (a : α → ℝ) (F : α → β → γ₁ → γ₂ → γ₃ → ℝ) :
    (∑ x : α, ∑ y : β, c * a x * ∑ z₁ : γ₁, ∑ z₂ : γ₂, ∑ z₃ : γ₃, F x y z₁ z₂ z₃) =
      c * ∑ y : β, ∑ z₁ : γ₁, ∑ z₂ : γ₂, ∑ z₃ : γ₃, ∑ x : α, a x * F x y z₁ z₂ z₃ := by
  have h1 : (∑ x : α, ∑ y : β, c * a x * ∑ z₁ : γ₁, ∑ z₂ : γ₂, ∑ z₃ : γ₃, F x y z₁ z₂ z₃) =
      c * ∑ x : α, ∑ y : β, ∑ z₁ : γ₁, ∑ z₂ : γ₂, ∑ z₃ : γ₃, a x * F x y z₁ z₂ z₃ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun z₃ _ => by ring
  rw [h1]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  exact Finset.sum_comm

lemma stab_card_eq_factorial {l b : ℕ} (r : Fin b ↪ X l) :
    Fintype.card (stab r) = (V l - b).factorial := by
  let R : Finset (X l) := Finset.univ.image r
  have hRcard : R.card = b := by
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl : Fintype.card {x : X l // x ∉ R} = V l - b := by
    rw [Fintype.card_subtype_compl, card_X l, Fintype.card_coe, hRcard]
  let eqv : stab r ≃ Equiv.Perm {x : X l // x ∉ R} :=
    { toFun := fun γ =>
        Equiv.Perm.subtypePerm γ.1 fun x => by
          constructor
          · intro hgx hxR
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxR
            have h1 : γ.1 x = x := by rw [← hi]; exact γ.2 i
            have hmem : γ.1 x ∈ R := by rw [h1]; exact hxR
            exact hgx hmem
          · intro hx hgxR
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hgxR
            have h1 : γ.1 (r i) = r i := γ.2 i
            have h2 : x = r i := γ.1.injective (hi.symm.trans h1.symm)
            exact hx (h2 ▸ Finset.mem_image_of_mem r (Finset.mem_univ i))
      invFun := fun σ =>
        let toF : X l → X l := fun x => if hx : x ∈ R then x else (σ ⟨x, hx⟩).1
        let invF : X l → X l := fun x => if hx : x ∈ R then x else (σ.symm ⟨x, hx⟩).1
        ⟨{ toFun := toF
           invFun := invF
           left_inv := fun x => by
             dsimp only [toF, invF]
             by_cases hx : x ∈ R
             · simp [hx]
             · simp only [hx, dite_false]
               have hnot : (σ ⟨x, hx⟩).1 ∉ R := (σ ⟨x, hx⟩).2
               simp only [hnot, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
           right_inv := fun x => by
             dsimp only [toF, invF]
             by_cases hx : x ∈ R
             · simp [hx]
             · simp only [hx, dite_false]
               have hnot : (σ.symm ⟨x, hx⟩).1 ∉ R := (σ.symm ⟨x, hx⟩).2
               simp only [hnot, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply] },
         fun i => by
           have hiR : r i ∈ R := Finset.mem_image_of_mem r (Finset.mem_univ i)
           change (if hx : r i ∈ R then r i else _) = r i
           simp [hiR]⟩
      left_inv := fun γ => by
        apply Subtype.ext
        refine Equiv.ext fun x => ?_
        by_cases hx : x ∈ R
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          change (if h : r i ∈ R then r i else _) = γ.1 (r i)
          simp only [hx, dite_true]
          exact (γ.2 i).symm
        · change (if h : x ∈ R then _ else γ.1 x) = γ.1 x
          simp [hx]
      right_inv := fun σ => by
        refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        change (if h : x ∈ R then _ else (σ ⟨x, h⟩).1) = (σ ⟨x, hx⟩).1
        simp [hx] }
  rw [Fintype.card_congr eqv, Fintype.card_perm, hcompl]

lemma stab_card_mul_descFactorial {l b : ℕ} (hb : b ≤ V l) (r : Fin b ↪ X l) :
    Fintype.card (stab r) * (V l).descFactorial b = Fintype.card (Equiv.Perm (X l)) := by
  rw [stab_card_eq_factorial r, Fintype.card_perm, card_X l,
    Nat.factorial_mul_descFactorial hb]

lemma exists_perm_comp_eq {l b : ℕ} (u r : Fin b ↪ X l) :
    ∃ τ : Equiv.Perm (X l), ∀ i : Fin b, τ (u i) = r i := by
  let U : Finset (X l) := Finset.univ.image u
  let R : Finset (X l) := Finset.univ.image r
  have hUcard : U.card = b := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
  have hRcard : R.card = b := by
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl : Fintype.card {x : X l // x ∉ U} = Fintype.card {x : X l // x ∉ R} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, card_X l,
      Fintype.card_coe, Fintype.card_coe, hUcard, hRcard]
  let eCompl : {x : X l // x ∉ U} ≃ {x : X l // x ∉ R} := Fintype.equivOfCardEq hcompl
  let toF : X l → X l := fun x =>
    if hx : x ∈ U then r (Classical.choose (Finset.mem_image.mp hx)) else (eCompl ⟨x, hx⟩).1
  let invF : X l → X l := fun y =>
    if hy : y ∈ R then u (Classical.choose (Finset.mem_image.mp hy)) else (eCompl.symm ⟨y, hy⟩).1
  refine ⟨{ toFun := toF
            invFun := invF
            left_inv := fun x => by
              dsimp only [toF, invF]
              by_cases hx : x ∈ U
              · simp only [hx, dite_true]
                have hspec := (Classical.choose_spec (Finset.mem_image.mp hx)).2
                have hmemR : r (Classical.choose (Finset.mem_image.mp hx)) ∈ R :=
                  Finset.mem_image_of_mem r (Finset.mem_univ _)
                simp only [hmemR, dite_true]
                have hspecR := (Classical.choose_spec (Finset.mem_image.mp hmemR)).2
                have hi : Classical.choose (Finset.mem_image.mp hmemR) =
                    Classical.choose (Finset.mem_image.mp hx) := r.injective hspecR
                rw [hi, hspec]
              · simp only [hx, dite_false]
                have hnot : (eCompl ⟨x, hx⟩).1 ∉ R := (eCompl ⟨x, hx⟩).2
                simp only [hnot, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
            right_inv := fun y => by
              dsimp only [toF, invF]
              by_cases hy : y ∈ R
              · simp only [hy, dite_true]
                have hspec := (Classical.choose_spec (Finset.mem_image.mp hy)).2
                have hmemU : u (Classical.choose (Finset.mem_image.mp hy)) ∈ U :=
                  Finset.mem_image_of_mem u (Finset.mem_univ _)
                simp only [hmemU, dite_true]
                have hspecU := (Classical.choose_spec (Finset.mem_image.mp hmemU)).2
                have hi : Classical.choose (Finset.mem_image.mp hmemU) =
                    Classical.choose (Finset.mem_image.mp hy) := u.injective hspecU
                rw [hi, hspec]
              · simp only [hy, dite_false]
                have hnot : (eCompl.symm ⟨y, hy⟩).1 ∉ U := (eCompl.symm ⟨y, hy⟩).2
                simp only [hnot, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply] },
    fun i => by
      have hiU : u i ∈ U := Finset.mem_image_of_mem u (Finset.mem_univ i)
      change toF (u i) = r i
      simp only [toF, hiU, dite_true]
      have hspec := (Classical.choose_spec (Finset.mem_image.mp hiU)).2
      rw [u.injective hspec]⟩

/-- Chosen permutation mapping injective tuple u to injective tuple r. -/
def choosePerm {l b : ℕ} (u r : Fin b ↪ X l) : Equiv.Perm (X l) :=
  Classical.choose (exists_perm_comp_eq u r)

lemma choosePerm_spec {l b : ℕ} (u r : Fin b ↪ X l) (i : Fin b) :
    choosePerm u r (u i) = r i :=
  Classical.choose_spec (exists_perm_comp_eq u r) i

lemma coset_sum_conjAvg {l b : ℕ} (u r : Fin b ↪ X l)
    (f : Equiv.Perm (X l) → ℝ) (π τ : Equiv.Perm (X l))
    (hτ : ∀ i : Fin b, τ (u i) = r i) :
    (∑ γ : Equiv.Perm (X l), if ∀ i : Fin b, γ (u i) = r i then f (γ⁻¹ * π * γ) else 0) =
      (Fintype.card (stab u) : ℝ) * conjAvg u f (τ⁻¹ * π * τ) := by
  unfold conjAvg
  have hpos : (0 : ℝ) < (Fintype.card (stab u) : ℝ) := by positivity
  rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun γ hγ => ⟨γ⁻¹ * τ, fun i => by
    rw [Equiv.Perm.mul_apply, hτ i]
    have hγi := (Finset.mem_filter.mp hγ).2 i
    have := congrArg (⇑γ⁻¹) hγi
    simpa using this.symm⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro γ₁ _ γ₂ _ h
    have h1 : γ₁⁻¹ * τ = γ₂⁻¹ * τ := congrArg Subtype.val h
    have h2 : γ₁⁻¹ = γ₂⁻¹ := mul_right_cancel h1
    exact inv_injective h2
  · intro s _
    refine ⟨τ * s.1⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
    · rw [Equiv.Perm.mul_apply]
      have hs : s.1⁻¹ (u i) = u i := (stab u).inv_mem s.2 i
      rw [hs, hτ i]
    · apply Subtype.ext
      change (τ * s.1⁻¹)⁻¹ * τ = s.1
      group
  · intro γ _
    dsimp only
    have hconj : γ⁻¹ * π * γ = (γ⁻¹ * τ) * (τ⁻¹ * π * τ) * (γ⁻¹ * τ)⁻¹ := by group
    rw [hconj]

/-! ### Bad-root probability union bound -/

lemma badRootProb_le {l b : ℕ} (K : ℕ) (π : Equiv.Perm (X l)) :
    1 - ((Finset.univ.filter (fun r : Fin b → X l => goodRoots K π r)).card : ℝ) /
          (V l : ℝ) ^ b ≤
      (b : ℝ) * shortCycleMass l (2 * K) π +
        ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by
  have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  have htot : (Finset.univ.filter (fun r : Fin b → X l => goodRoots K π r)).card +
      (Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card = (V l) ^ b := by
    rw [card_filter_add_not, Finset.card_univ, Fintype.card_fun,
      card_X l, Fintype.card_fin]
  have hsub_eq : 1 - ((Finset.univ.filter (fun r : Fin b → X l => goodRoots K π r)).card : ℝ) /
        (V l : ℝ) ^ b =
      ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) /
        (V l : ℝ) ^ b := by
    have htotR : ((Finset.univ.filter (fun r : Fin b → X l => goodRoots K π r)).card : ℝ) +
        ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) =
        (V l : ℝ) ^ b := by exact_mod_cast htot
    have hpow : (V l : ℝ) ^ b ≠ 0 := (pow_pos hVpos b).ne'
    field_simp [hpow]
    linarith
  rw [hsub_eq]
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · have hempty : Finset.univ.filter (fun r : Fin 0 → X l => ¬ goodRoots K π r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      exact (Finset.mem_filter.mp hr).2 ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [hempty]
    simp
  · let Bad1 : Fin b → Finset (Fin b → X l) := fun i =>
      Finset.univ.filter fun r => len π (r i) ≤ 2 * K
    let Off : Finset (Fin b × Fin b) :=
      Finset.univ.filter fun p : Fin b × Fin b => p.1 ≠ p.2
    let Bad2 : (Fin b × Fin b) × ℕ → Finset (Fin b → X l) := fun q =>
      Finset.univ.filter fun r => (π ^ q.2) (r q.1.1) = r q.1.2
    have hsubset : Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r) ⊆
        (Finset.univ.biUnion Bad1) ∪ ((Off ×ˢ Finset.range (2 * K + 1)).biUnion Bad2) := by
      intro r hr
      have hng : ¬ goodRoots K π r := (Finset.mem_filter.mp hr).2
      unfold goodRoots at hng
      by_cases hinj : Function.Injective r
      · have hex : ∃ i j : Fin b, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * K ∧ (π ^ d) (r i) = r j := by
          by_contra hall
          push Not at hall
          exact hng ⟨hinj, hall⟩
        obtain ⟨i, j, d, hd1, hd2, hpow⟩ := hex
        by_cases hij : i = j
        · subst hij
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          have hdvd : len π (r i) ∣ d := by
            have := (zpow_apply_eq_self_iff π (r i) (d : ℤ)).mp (by simpa using hpow)
            simpa using this
          exact (Nat.le_of_dvd (by omega) hdvd).trans hd2
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨((i, j), d), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
              Finset.mem_range.mpr (by omega)⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpow⟩⟩)
      · have hex : ∃ i j : Fin b, i ≠ j ∧ r i = r j := by
          by_contra hall
          push Not at hall
          exact hinj fun i j hij => by
            by_contra hne
            exact hall i j hne hij
        obtain ⟨i, j, hij, hrij⟩ := hex
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨((i, j), 0), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
            Finset.mem_range.mpr (by omega)⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simpa using hrij⟩⟩)
    have hcard_bad1 : ∀ i : Fin b,
        (Bad1 i).card = (Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card * (V l) ^ (b - 1) := by
      intro i
      let eqv := Equiv.piSplitAt i (fun _ : Fin b => X l)
      have h1 : (Bad1 i).card =
          (Finset.univ.filter (fun p : X l × ({k : Fin b // k ≠ i} → X l) => len π p.1 ≤ 2 * K)).card := by
        refine Finset.card_bij (fun r _ => eqv r) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
        · intro r₁ _ r₂ _ h; exact eqv.injective h
        · intro p hp
          refine ⟨eqv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply p⟩
          have hfst : (eqv (eqv.symm p)).1 = p.1 := congrArg Prod.fst (eqv.apply_symm_apply p)
          change len π (eqv (eqv.symm p)).1 ≤ 2 * K
          rw [hfst]
          exact (Finset.mem_filter.mp hp).2
      rw [h1]
      have hprod : Finset.univ.filter (fun p : X l × ({k : Fin b // k ≠ i} → X l) => len π p.1 ≤ 2 * K) =
          (Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)) ×ˢ Finset.univ := by
        ext p; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, card_X l,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard_bad2 : ∀ q ∈ Off ×ˢ Finset.range (2 * K + 1),
        (Bad2 q).card = (V l) ^ (b - 1) := by
      intro ⟨⟨i, j⟩, d⟩ hq
      have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
      let eqv := Equiv.piSplitAt j (fun _ : Fin b => X l)
      have h1 : (Bad2 ((i, j), d)).card =
          Fintype.card ({k : Fin b // k ≠ j} → X l) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun r _ => (eqv r).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ h
          apply eqv.injective
          apply Prod.ext
          · have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            have hi : r₁ i = r₂ i := congrFun h ⟨i, hij⟩
            change r₁ j = r₂ j
            rw [← h1, ← h2, hi]
          · exact h
        · intro f _
          let r : Fin b → X l := eqv.symm ((π ^ d) (f ⟨i, hij⟩), f)
          have hr_eq : eqv r = ((π ^ d) (f ⟨i, hij⟩), f) := eqv.apply_symm_apply _
          have hrj : r j = (π ^ d) (f ⟨i, hij⟩) := congrArg Prod.fst hr_eq
          have hri : r i = f ⟨i, hij⟩ := congrFun (congrArg Prod.snd hr_eq) ⟨i, hij⟩
          refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hri, hrj]⟩,
            congrArg Prod.snd hr_eq⟩
      rw [h1, Fintype.card_fun, card_X l, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    have hcard_off : Off.card = b * (b - 1) := by
      have h1 : Off.card + (Finset.univ.filter (fun p : Fin b × Fin b => p.1 = p.2)).card =
          b * b := by
        have hcomp := card_filter_add_not
          (Finset.univ : Finset (Fin b × Fin b)) (fun p : Fin b × Fin b => p.1 = p.2)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcomp
        change Off.card + _ = _
        have : Off = Finset.univ.filter (fun p : Fin b × Fin b => ¬ p.1 = p.2) := rfl
        rw [this]
        omega
      have hdiag : (Finset.univ.filter (fun p : Fin b × Fin b => p.1 = p.2)).card = b := by
        have heq : Finset.univ.filter (fun p : Fin b × Fin b => p.1 = p.2) =
            Finset.univ.image (fun i : Fin b => (i, i)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨x, by simp [h]⟩, fun ⟨i, hi⟩ => by
            have h1 := congrArg Prod.fst hi
            have h2 := congrArg Prod.snd hi
            exact h1.symm.trans h2⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag] at h1
      have hmul : b * (b - 1) + b = b * b := by
        cases b with
        | zero => simp
        | succ m => simp [Nat.mul_succ, add_comm]
      omega
    have hle_nat : (Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card ≤
        b * (Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card * (V l) ^ (b - 1) +
        b * (b - 1) * (2 * K + 1) * (V l) ^ (b - 1) := by
      calc (Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card
          ≤ ((Finset.univ.biUnion Bad1) ∪ ((Off ×ˢ Finset.range (2 * K + 1)).biUnion Bad2)).card :=
            Finset.card_le_card hsubset
        _ ≤ (Finset.univ.biUnion Bad1).card +
            ((Off ×ˢ Finset.range (2 * K + 1)).biUnion Bad2).card := Finset.card_union_le _ _
        _ ≤ (∑ i : Fin b, (Bad1 i).card) +
            ∑ q ∈ Off ×ˢ Finset.range (2 * K + 1), (Bad2 q).card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ = b * ((Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card * (V l) ^ (b - 1)) +
            (Off ×ˢ Finset.range (2 * K + 1)).card * (V l) ^ (b - 1) := by
            rw [Finset.sum_congr rfl (fun i _ => hcard_bad1 i), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              Finset.sum_congr rfl hcard_bad2, Finset.sum_const, smul_eq_mul]
        _ = b * (Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card * (V l) ^ (b - 1) +
            b * (b - 1) * (2 * K + 1) * (V l) ^ (b - 1) := by
            rw [Finset.card_product, hcard_off, Finset.card_range]
            ring
    have hle_real : ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) ≤
        ((b : ℝ) * ((Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card : ℝ) +
          ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ)) * (V l : ℝ) ^ (b - 1) := by
      have hcast : ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) ≤
          ((b * (Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card * (V l) ^ (b - 1) +
            b * (b - 1) * (2 * K + 1) * (V l) ^ (b - 1) : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      push_cast at hcast ⊢
      linarith
    have hpow_split : (V l : ℝ) ^ b = (V l : ℝ) * (V l : ℝ) ^ (b - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hbpos]
    have hmass : shortCycleMass l (2 * K) π =
        ((Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card : ℝ) / (V l : ℝ) := by
      unfold shortCycleMass
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    rw [hmass, hpow_split]
    have hpow_pos : (0 : ℝ) < (V l : ℝ) ^ (b - 1) := pow_pos hVpos (b - 1)
    calc ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) /
            ((V l : ℝ) * (V l : ℝ) ^ (b - 1))
        ≤ (((b : ℝ) * ((Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card : ℝ) +
            ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ)) * (V l : ℝ) ^ (b - 1)) /
            ((V l : ℝ) * (V l : ℝ) ^ (b - 1)) :=
          div_le_div_of_nonneg_right hle_real (mul_pos hVpos hpow_pos).le
      _ = (b : ℝ) * (((Finset.univ.filter (fun x : X l => len π x ≤ 2 * K)).card : ℝ) / (V l : ℝ)) +
            ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by
          field_simp [hVpos.ne', hpow_pos.ne']

/-! ### Generic conditional-resampling contraction lemma (Ar9) -/

lemma good_part_decoupling_of_approx {l b : ℕ} (B : ℝ) (hB : 0 ≤ B) (K : ℕ)
    (μ : Equiv.Perm (X l) → (Fin b → X l) → ℝ)
    (hμ_nonneg : ∀ π r, 0 ≤ μ π r)
    (hμ_marg : ∀ π, (∑ r : Fin b → X l, μ π r) = Ferro_conj l B π)
    (ψ : Equiv.Perm (X l) → ℝ) (ε : ℝ)
    (happrox : ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l,
      |(if goodRoots K π r then μ π r else 0) -
        (if goodRoots K π r then ψ π * Q2_prob l π / (V l : ℝ) ^ b else 0)| ≤ ε) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l,
      |(if goodRoots K π r then μ π r else 0) -
        (∑ r' : Fin b → X l, if goodRoots K π r' then μ π r' else 0) / (V l : ℝ) ^ b|) ≤
      2 * ε + 2 * (b : ℝ) * av0 l B (shortCycleMass l (2 * K)) +
        2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by
  let μg : Equiv.Perm (X l) → (Fin b → X l) → ℝ := fun π r =>
    if goodRoots K π r then μ π r else 0
  let ν : Equiv.Perm (X l) → (Fin b → X l) → ℝ := fun π r =>
    if goodRoots K π r then ψ π * Q2_prob l π / (V l : ℝ) ^ b else 0
  let Ng : Equiv.Perm (X l) → ℕ := fun π =>
    (Finset.univ.filter (fun r : Fin b → X l => goodRoots K π r)).card
  let M : Equiv.Perm (X l) → ℝ := fun π => ∑ r : Fin b → X l, μg π r
  let T : (Equiv.Perm (X l) → (Fin b → X l) → ℝ) → Equiv.Perm (X l) → (Fin b → X l) → ℝ :=
    fun α π r =>
      if Ng π = 0 then 0
      else if goodRoots K π r then (∑ r' : Fin b → X l, α π r') / (Ng π : ℝ) else 0
  have hT_fix_ν : ∀ π r, T ν π r = ν π r := by
    intro π r
    by_cases hNg : Ng π = 0
    · simp only [T, hNg, ite_true]
      have hng : ¬ goodRoots K π r := by
        intro hg
        have : r ∈ Finset.univ.filter (fun r' : Fin b → X l => goodRoots K π r') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hg⟩
        exact absurd (Finset.card_eq_zero.mp hNg ▸ this) (Finset.notMem_empty r)
      simp [ν, hng]
    · simp only [T, hNg, ite_false]
      have hsum_ν : (∑ r' : Fin b → X l, ν π r') =
          (Ng π : ℝ) * (ψ π * Q2_prob l π / (V l : ℝ) ^ b) := by
        simp only [ν]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_ν]
      have hNg_pos : (0 : ℝ) < (Ng π : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNg
      by_cases hg : goodRoots K π r
      · simp only [ν, hg, ite_true]
        field_simp [hNg_pos.ne']
      · simp [ν, hg]
  have hT_sub : ∀ π r, T μg π r - T ν π r = T (fun π' r' => μg π' r' - ν π' r') π r := by
    intro π r
    by_cases hNg : Ng π = 0
    · simp [T, hNg]
    · by_cases hg : goodRoots K π r
      · simp only [T, hNg, hg, ite_false, ite_true, Finset.sum_sub_distrib, sub_div]
      · simp [T, hNg, hg]
  have hT_contr : (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l,
      |T (fun π' r' => μg π' r' - ν π' r') π r|) ≤
      ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - ν π r| := by
    refine Finset.sum_le_sum fun π _ => ?_
    by_cases hNg : Ng π = 0
    · simp only [T, hNg, ite_true, abs_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hNg_pos : (0 : ℝ) < (Ng π : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNg
      have h1 : (∑ r : Fin b → X l, |T (fun π' r' => μg π' r' - ν π' r') π r|) =
          |∑ r' : Fin b → X l, (μg π r' - ν π r')| := by
        simp only [T, hNg, ite_false]
        have h2 : ∀ r : Fin b → X l,
            |if goodRoots K π r then (∑ r' : Fin b → X l, (μg π r' - ν π r')) / (Ng π : ℝ) else 0| =
            if goodRoots K π r then |∑ r' : Fin b → X l, (μg π r' - ν π r')| / (Ng π : ℝ) else 0 := by
          intro r
          by_cases hg : goodRoots K π r
          · simp [hg, abs_div, abs_of_pos hNg_pos]
          · simp [hg]
        simp_rw [h2]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (Ng π : ℝ) * (|∑ r' : Fin b → X l, (μg π r' - ν π r')| / (Ng π : ℝ)) = _
        field_simp [hNg_pos.ne']
      rw [h1]
      exact Finset.abs_sum_le_sum_abs _ _
  have hstep1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - T μg π r|) ≤ 2 * ε := by
    calc ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - T μg π r|
        ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, (|μg π r - ν π r| + |T μg π r - T ν π r|) := by
          refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => ?_
          rw [hT_fix_ν π r]
          calc |μg π r - T μg π r| = |(μg π r - ν π r) + (ν π r - T μg π r)| := by ring_nf
            _ ≤ |μg π r - ν π r| + |ν π r - T μg π r| := abs_add_le _ _
            _ = |μg π r - ν π r| + |T μg π r - ν π r| := by rw [abs_sub_comm (ν π r)]
      _ = (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - ν π r|) +
          (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |T (fun π' r' => μg π' r' - ν π' r') π r|) := by
          simp_rw [Finset.sum_add_distrib, hT_sub]
      _ ≤ ε + ε := by exact add_le_add happrox (hT_contr.trans happrox)
      _ = 2 * ε := by ring
  have hstep2_pt : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin b → X l, |T μg π r - M π / (V l : ℝ) ^ b|) =
        2 * M π * (1 - (Ng π : ℝ) / (V l : ℝ) ^ b) := by
    intro π
    have hVpos : (0 : ℝ) < (V l : ℝ) ^ b := pow_pos (by exact_mod_cast V_pos l) b
    have hMnonneg : 0 ≤ M π := Finset.sum_nonneg fun r _ => by
      dsimp only [μg]; split_ifs
      · exact hμ_nonneg π r
      · exact le_rfl
    by_cases hNg : Ng π = 0
    · have hM0 : M π = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hng : ¬ goodRoots K π r := by
          intro hg
          have : r ∈ Finset.univ.filter (fun r' : Fin b → X l => goodRoots K π r') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hg⟩
          exact absurd (Finset.card_eq_zero.mp hNg ▸ this) (Finset.notMem_empty r)
        simp [μg, hng]
      simp [T, hNg, hM0]
    · have hNg_pos : (0 : ℝ) < (Ng π : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNg
      have hNg_le : (Ng π : ℝ) ≤ (V l : ℝ) ^ b := by
        have h1 : Ng π ≤ (Finset.univ : Finset (Fin b → X l)).card := Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hge : M π / (V l : ℝ) ^ b ≤ M π / (Ng π : ℝ) :=
        div_le_div_of_nonneg_left hMnonneg hNg_pos hNg_le
      have hterm : ∀ r : Fin b → X l,
          |T μg π r - M π / (V l : ℝ) ^ b| =
            if goodRoots K π r then M π / (Ng π : ℝ) - M π / (V l : ℝ) ^ b
            else M π / (V l : ℝ) ^ b := by
        intro r
        by_cases hg : goodRoots K π r
        · simp only [T, hNg, hg, ite_false, ite_true]
          exact abs_of_nonneg (sub_nonneg.mpr hge)
        · simp only [T, hNg, hg, ite_false, zero_sub, abs_neg]
          exact abs_of_nonneg (div_nonneg hMnonneg hVpos.le)
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hbad_card : ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) =
          (V l : ℝ) ^ b - (Ng π : ℝ) := by
        have hsum := card_filter_add_not
          (Finset.univ : Finset (Fin b → X l)) (fun r => goodRoots K π r)
        rw [Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin] at hsum
        have hsumR : (Ng π : ℝ) +
            ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) =
            (V l : ℝ) ^ b := by exact_mod_cast hsum
        linarith
      change (Ng π : ℝ) * (M π / (Ng π : ℝ) - M π / (V l : ℝ) ^ b) +
          ((Finset.univ.filter (fun r : Fin b → X l => ¬ goodRoots K π r)).card : ℝ) *
            (M π / (V l : ℝ) ^ b) = _
      rw [hbad_card]
      field_simp [hNg_pos.ne', hVpos.ne']
      ring
  have hstep2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |T μg π r - M π / (V l : ℝ) ^ b|) ≤
      2 * (b : ℝ) * av0 l B (shortCycleMass l (2 * K)) +
        2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by
    simp_rw [hstep2_pt]
    have hle_each : ∀ π : Equiv.Perm (X l),
        2 * M π * (1 - (Ng π : ℝ) / (V l : ℝ) ^ b) ≤
          2 * Ferro_conj l B π *
            ((b : ℝ) * shortCycleMass l (2 * K) π +
              ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ)) := by
      intro π
      have hM_le : M π ≤ Ferro_conj l B π := by
        rw [← hμ_marg π]
        refine Finset.sum_le_sum fun r _ => ?_
        dsimp only [μg]; split_ifs
        · exact le_rfl
        · exact hμ_nonneg π r
      have hM_nonneg : 0 ≤ M π := Finset.sum_nonneg fun r _ => by
        dsimp only [μg]; split_ifs
        · exact hμ_nonneg π r
        · exact le_rfl
      have hprob_nonneg : 0 ≤ 1 - (Ng π : ℝ) / (V l : ℝ) ^ b := by
        have h1 : Ng π ≤ (Finset.univ : Finset (Fin b → X l)).card := Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin] at h1
        have h2 : (Ng π : ℝ) ≤ (V l : ℝ) ^ b := by exact_mod_cast h1
        have hVpos : (0 : ℝ) < (V l : ℝ) ^ b := pow_pos (by exact_mod_cast V_pos l) b
        rw [sub_nonneg, div_le_one hVpos]
        exact h2
      have hbd := badRootProb_le (b := b) K π
      have hF_nonneg : 0 ≤ Ferro_conj l B π := Ferro_conj_nonneg l hB π
      calc 2 * M π * (1 - (Ng π : ℝ) / (V l : ℝ) ^ b)
          ≤ 2 * Ferro_conj l B π * (1 - (Ng π : ℝ) / (V l : ℝ) ^ b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hprob_nonneg
        _ ≤ 2 * Ferro_conj l B π *
              ((b : ℝ) * shortCycleMass l (2 * K) π +
                ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (mul_nonneg (by norm_num) hF_nonneg)
    calc ∑ π : Equiv.Perm (X l), 2 * M π * (1 - (Ng π : ℝ) / (V l : ℝ) ^ b)
        ≤ ∑ π : Equiv.Perm (X l),
            2 * Ferro_conj l B π *
              ((b : ℝ) * shortCycleMass l (2 * K) π +
                ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ)) :=
          Finset.sum_le_sum fun π _ => hle_each π
      _ = 2 * (b : ℝ) * (∑ π : Equiv.Perm (X l), Ferro_conj l B π * shortCycleMass l (2 * K) π) +
          (2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ)) *
            (∑ π : Equiv.Perm (X l), Ferro_conj l B π) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun π _ => by ring
      _ = 2 * (b : ℝ) * av0 l B (shortCycleMass l (2 * K)) +
          2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by
          rw [Ferro_conj_avg_eq l (shortCycleMass l (2 * K)) (fun γ σ => shortCycleMass_conj γ σ),
            Ferro_conj_sum_eq_one l hB, mul_one]
  calc ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - M π / (V l : ℝ) ^ b|
      ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l,
          (|μg π r - T μg π r| + |T μg π r - M π / (V l : ℝ) ^ b|) := by
        refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => ?_
        calc |μg π r - M π / (V l : ℝ) ^ b|
            = |(μg π r - T μg π r) + (T μg π r - M π / (V l : ℝ) ^ b)| := by ring_nf
          _ ≤ |μg π r - T μg π r| + |T μg π r - M π / (V l : ℝ) ^ b| := abs_add_le _ _
    _ = (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |μg π r - T μg π r|) +
        (∑ π : Equiv.Perm (X l), ∑ r : Fin b → X l, |T μg π r - M π / (V l : ℝ) ^ b|) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ 2 * ε + (2 * (b : ℝ) * av0 l B (shortCycleMass l (2 * K)) +
          2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ)) := by
        exact add_le_add hstep1 hstep2
    _ = 2 * ε + 2 * (b : ℝ) * av0 l B (shortCycleMass l (2 * K)) +
          2 * ((b * (b - 1) * (2 * K + 1) : ℕ) : ℝ) / (V l : ℝ) := by ring

/-! ### Shared rewriting helpers for m = 1 and m = 2 good-root approximations -/

lemma sum_goodRoots_eq_sum_emb {l b : ℕ} (K : ℕ) (π : Equiv.Perm (X l))
    (f g : (Fin b → X l) → ℝ) :
    (∑ r : Fin b → X l,
      |(if goodRoots K π r then f r else 0) - (if goodRoots K π r then g r else 0)|) =
    ∑ r : Fin b ↪ X l, if goodRoots K π r then |f r - g r| else 0 := by
  have hfilt : (∑ r : Fin b → X l,
        |(if goodRoots K π r then f r else 0) - (if goodRoots K π r then g r else 0)|) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin b → X l => Function.Injective r),
        if goodRoots K π r then |f r - g r| else 0 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun r : Fin b → X l => Function.Injective r) Finset.univ)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : goodRoots K π r <;> simp [hg]
    · intro r _ hr
      have hni : ¬ Function.Injective r := fun hi =>
        hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩)
      have hng : ¬ goodRoots K π r := fun hg => hni hg.1
      simp [hng]
  rw [hfilt]
  refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ _ r₂ _ h; exact congrArg DFunLike.coe h
  · intro r _
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.injective⟩, rfl⟩
  · intro _ _; rfl

lemma trunc_single_le {l b : ℕ} (hb : b ≤ V l) (v : ℝ)
    (g_fn : (Fin b ↪ X l) → Equiv.Perm (X l) → (Equiv.Perm (X l) → ℝ))
    (hgbnd : ∀ W_choice : (Fin b ↪ X l) → Equiv.Perm (X l),
      (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
        ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
          Q2_prob l π *
            |conjAvg r (fun σ => L_heat l v (σ * W_choice r)) π - g_fn r (W_choice r) π|
        ≤ (V l : ℝ) ^ (-(10 : ℤ)))
    (u : Fin b ↪ X l) (W : Equiv.Perm (X l)) :
    (∑ π : Equiv.Perm (X l), Q2_prob l π *
      |conjAvg u (fun σ => L_heat l v (σ * W)) π - g_fn u W π|) ≤
    (((V l).descFactorial b : ℕ) : ℝ) * (V l : ℝ) ^ (-(10 : ℤ)) := by
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial b : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hb
  have hbd := hgbnd (fun _ => W)
  have hsingle : (∑ π : Equiv.Perm (X l), Q2_prob l π *
        |conjAvg u (fun σ => L_heat l v (σ * W)) π - g_fn u W π|) ≤
      ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π *
        |conjAvg r (fun σ => L_heat l v (σ * W)) π - g_fn r W π| :=
    Finset.single_le_sum
      (f := fun r : Fin b ↪ X l => ∑ π : Equiv.Perm (X l), Q2_prob l π *
        |conjAvg r (fun σ => L_heat l v (σ * W)) π - g_fn r W π|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Q2_prob_nonneg l _) (abs_nonneg _))
      (Finset.mem_univ u)
  have hmul : (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
      (∑ π : Equiv.Perm (X l), Q2_prob l π *
        |conjAvg u (fun σ => L_heat l v (σ * W)) π - g_fn u W π|) ≤
      (V l : ℝ) ^ (-(10 : ℤ)) :=
    (mul_le_mul_of_nonneg_left hsingle (div_nonneg zero_le_one hdesc_pos.le)).trans hbd
  have hres := mul_le_mul_of_nonneg_left hmul hdesc_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hdesc_pos.ne', one_mul] at hres

def edgeEmb {l : ℕ} (e : E l) : Fin 2 ↪ X l :=
  ⟨![e.1, tip e], fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm (tip_ne_fst e)
    · exact absurd hij (tip_ne_fst e)
    · rfl⟩

lemma unforcedLaw1_eq_conjAvg {l : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (π : Equiv.Perm (X l)) (r : Fin 2 ↪ X l) :
    unforcedLaw1 l B π r =
      (((V l : ℝ) + 1) /
        (bg l B wt0 * (((V l).descFactorial 2 : ℕ) : ℝ) * (Fintype.card (E l) : ℝ))) *
        Q2_prob l π *
        ∑ e : E l, conjAvg (edgeEmb e) (L_heat l B)
          ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) := by
  have h2leV : 2 ≤ V l := by have := V_ge_27 l; omega
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h2leV
  have hE_pos : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  have hbg_pos : (0 : ℝ) < bg l B wt0 := bg_wt0_pos l hB
  unfold unforcedLaw1
  have hinner : ∀ e : E l,
      (∑ γ : Equiv.Perm (X l),
        if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) =
      ((Fintype.card (stab (edgeEmb e)) : ℝ) / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        conjAvg (edgeEmb e) (L_heat l B)
          ((choosePerm (edgeEmb e) r)⁻¹ * π * choosePerm (edgeEmb e) r) := by
    intro e
    have hcond : ∀ γ : Equiv.Perm (X l),
        (γ e.1 = r 0 ∧ γ (tip e) = r 1) ↔ (∀ i : Fin 2, γ (edgeEmb e i) = r i) := fun γ => by
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
      · intro hall
        exact ⟨hall 0, hall 1⟩
    have h1 : (∑ γ : Equiv.Perm (X l),
          if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) =
        ∑ γ : Equiv.Perm (X l),
          if ∀ i : Fin 2, γ (edgeEmb e i) = r i then p0 l B (γ⁻¹ * π * γ) else 0 :=
      Finset.sum_congr rfl fun γ _ => ite_congr (propext (hcond γ)) (fun _ => rfl) (fun _ => rfl)
    rw [h1, coset_sum_conjAvg (edgeEmb e) r (p0 l B) π (choosePerm (edgeEmb e) r)
      (choosePerm_spec (edgeEmb e) r)]
    unfold conjAvg L_heat
    simp_rw [← Finset.mul_sum]
    have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
    field_simp [hS.ne']
  simp_rw [hinner]
  have hstab_rat : ∀ e : E l,
      (Fintype.card (stab (edgeEmb e)) : ℝ) / (Fintype.card (Equiv.Perm (X l)) : ℝ) =
        1 / (((V l).descFactorial 2 : ℕ) : ℝ) := fun e => by
    have hmul : (Fintype.card (stab (edgeEmb e)) : ℝ) * (((V l).descFactorial 2 : ℕ) : ℝ) =
        (Fintype.card (Equiv.Perm (X l)) : ℝ) := by
      exact_mod_cast stab_card_mul_descFactorial h2leV (edgeEmb e)
    have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
    rw [div_eq_div_iff hS.ne' hdesc_pos.ne', one_mul, hmul]
  simp_rw [hstab_rat, ← Finset.mul_sum]
  unfold Q2_prob
  have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  have hV1 : (0 : ℝ) < (V l : ℝ) + 1 := by positivity
  field_simp [hS.ne', hV1.ne', hbg_pos.ne', hdesc_pos.ne', hE_pos.ne']

def pairTuple {l : ℕ} (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)) : Fin 4 → X l :=
  ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]

def pairTermL {l : ℕ} (B Δ : ℝ) (e₁ e₂ : E l) (A₂ π : Equiv.Perm (X l)) (r : Fin 4 ↪ X l) : ℝ :=
  if hu : Function.Injective (pairTuple e₁ e₂ A₂) then
    p0 l Δ A₂ * conjAvg (⟨pairTuple e₁ e₂ A₂, hu⟩ : Fin 4 ↪ X l)
      (fun σ => L_heat l (B - Δ) (σ * A₂⁻¹))
      ((choosePerm ⟨pairTuple e₁ e₂ A₂, hu⟩ r)⁻¹ * π * choosePerm ⟨pairTuple e₁ e₂ A₂, hu⟩ r)
  else 0

lemma unforcedLaw2_gap_eq_conjAvg {l : ℕ} {B Δ : ℝ} (hB : 0 ≤ B)
    (π : Equiv.Perm (X l)) (r : Fin 4 ↪ X l) :
    unforcedLaw2_gap l B Δ π r =
      (((V l : ℝ) + 1) /
        (bg l B wt0 * (((V l).descFactorial 4 : ℕ) : ℝ) * (Fintype.card (E l) : ℝ) ^ 2)) *
        Q2_prob l π *
        ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), pairTermL B Δ e₁ e₂ A₂ π r := by
  have h4leV : 4 ≤ V l := by have := V_ge_27 l; omega
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h4leV
  have hE_pos : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  have hbg_pos : (0 : ℝ) < bg l B wt0 := bg_wt0_pos l hB
  unfold unforcedLaw2_gap
  have hinner : ∀ (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)),
      (∑ γ : Equiv.Perm (X l),
        if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
        then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
      (1 / (((V l).descFactorial 4 : ℕ) : ℝ)) * pairTermL B Δ e₁ e₂ A₂ π r := by
    intro e₁ e₂ A₂
    have hcond : ∀ γ : Equiv.Perm (X l),
        (γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3) ↔
        (∀ i : Fin 4, γ (pairTuple e₁ e₂ A₂ i) = r i) := fun γ => by
      constructor
      · rintro ⟨h0, h1, h2, h3⟩ i
        fin_cases i <;> assumption
      · intro hall
        exact ⟨hall 0, hall 1, hall 2, hall 3⟩
    by_cases hu : Function.Injective (pairTuple e₁ e₂ A₂)
    · let u : Fin 4 ↪ X l := ⟨pairTuple e₁ e₂ A₂, hu⟩
      have h1 : (∑ γ : Equiv.Perm (X l),
            if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
          p0 l Δ A₂ * ∑ γ : Equiv.Perm (X l),
            if ∀ i : Fin 4, γ (u i) = r i then p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        by_cases hc : ∀ i : Fin 4, γ (u i) = r i
        · rw [ite_eq_left ((hcond γ).mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt (hcond γ).mp hc), ite_eq_right hc, mul_zero]
      rw [h1, coset_sum_conjAvg u r (fun σ => p0 l (B - Δ) (σ * A₂⁻¹)) π (choosePerm u r)
        (choosePerm_spec u r)]
      unfold pairTermL
      rw [dite_eq_left hu]
      have hstab_rat : (Fintype.card (stab u) : ℝ) / (Fintype.card (Equiv.Perm (X l)) : ℝ) =
          1 / (((V l).descFactorial 4 : ℕ) : ℝ) := by
        have hmul : (Fintype.card (stab u) : ℝ) * (((V l).descFactorial 4 : ℕ) : ℝ) =
            (Fintype.card (Equiv.Perm (X l)) : ℝ) := by
          exact_mod_cast stab_card_mul_descFactorial h4leV u
        have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
        rw [div_eq_div_iff hS.ne' hdesc_pos.ne', one_mul, hmul]
      unfold conjAvg L_heat
      simp_rw [← Finset.mul_sum]
      have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
      have hst : (0 : ℝ) < (Fintype.card (stab u) : ℝ) := by positivity
      calc p0 l Δ A₂ * ((Fintype.card (stab u) : ℝ) *
            (1 / (Fintype.card (stab u) : ℝ) *
              ∑ γ : stab u, p0 l (B - Δ) (γ.1 * ((choosePerm u r)⁻¹ * π * choosePerm u r) * γ.1⁻¹ * A₂⁻¹)))
          = p0 l Δ A₂ * ((Fintype.card (stab u) : ℝ) / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
            ((1 / (Fintype.card (stab u) : ℝ)) * ((Fintype.card (Equiv.Perm (X l)) : ℝ) *
              ∑ γ : stab u, p0 l (B - Δ) (γ.1 * ((choosePerm u r)⁻¹ * π * choosePerm u r) * γ.1⁻¹ * A₂⁻¹))) := by
            field_simp [hS.ne', hst.ne']
        _ = 1 / (((V l).descFactorial 4 : ℕ) : ℝ) *
            (p0 l Δ A₂ * (1 / (Fintype.card (stab u) : ℝ) *
              ((Fintype.card (Equiv.Perm (X l)) : ℝ) *
                ∑ γ : stab u, p0 l (B - Δ) (γ.1 * ((choosePerm u r)⁻¹ * π * choosePerm u r) * γ.1⁻¹ * A₂⁻¹)))) := by
            rw [hstab_rat]; ring
    · unfold pairTermL
      rw [dite_eq_right hu, mul_zero]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hnot : ¬ (γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧
          γ (A₂⁻¹ (tip e₂)) = r 3) := by
        intro h
        have hall := (hcond γ).mp h
        apply hu
        intro i j hij
        have hrij : r i = r j := by rw [← hall i, ← hall j, hij]
        exact r.injective hrij
      rw [ite_eq_right hnot]
  simp_rw [hinner, ← Finset.mul_sum]
  unfold Q2_prob
  have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  have hV1 : (0 : ℝ) < (V l : ℝ) + 1 := by positivity
  field_simp [hS.ne', hV1.ne', hbg_pos.ne', hdesc_pos.ne', hE_pos.ne']

end FerroBridge
