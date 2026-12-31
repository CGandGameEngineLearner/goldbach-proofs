import Conjectures.EdgePublic.FerroSpinGapUniformSectors.Core

open scoped BigOperators Real ComplexConjugate Matrix

namespace FerroSpinGap

/-! ### Part 2: Many-body `State`, `actAll`, Hopf-coordinate projection `P_S`, and Case 2 upper bound -/

private lemma int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hboth : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨intervalIntegrable_const, by simp⟩
    | @insert i t hi ih =>
      intro ht
      rcases ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)) with ⟨hint, heq⟩
      have h1 := ht i (Finset.mem_insert_self i t)
      constructor
      · exact (h1.add hint).congr fun x _ => (Finset.sum_insert hi).symm
      · rw [intervalIntegral.integral_congr fun x _ => Finset.sum_insert hi,
          intervalIntegral.integral_add h1 hint, heq, Finset.sum_insert hi]
  exact (hboth s hf).2

private lemma cont_int_last (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a b : ℝ) :
    Continuous (fun q : ℝ × ℝ => ∫ γ in a..b, F q.1 q.2 γ) := by
  have hc : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (γ : ℝ) => F p.1 p.2 γ)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b

private lemma cont_int_mid (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a b c d : ℝ) :
    Continuous (fun α : ℝ => ∫ β in a..b, ∫ γ in c..d, F α β γ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (cont_int_last F hF c d) a b

private lemma cont_int_last_fixed (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (α a b : ℝ) :
    Continuous (fun β : ℝ => ∫ γ in a..b, F α β γ) :=
  (cont_int_last F hF a b).comp (continuous_const.prodMk continuous_id)

private lemma swap_int_rect (F : ℝ → ℝ → ℂ) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hF : Continuous (fun q : ℝ × ℝ => F q.1 q.2)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (c * Complex.exp (c * (t : ℂ))) (t : ℂ) := by
    have hm : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := ((hasDerivAt_id (t : ℂ)).const_mul c).congr_deriv (mul_one c)
    exact (HasDerivAt.comp (t : ℂ) (Complex.hasDerivAt_exp (c * (t : ℂ))) hm).congr_deriv (mul_comm _ _)
  exact hexp.comp_ofReal

private lemma star_intervalIntegral {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    star (∫ x in a..b, g x) = ∫ x in a..b, star (g x) :=
  (ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap hg).symm

abbrev State (l : ℕ) := Finset (X l) → ℂ

def ind {l : ℕ} (A : Finset (X l)) (x : X l) : Fin 2 := if x ∈ A then 1 else 0

noncomputable def cinner {l : ℕ} (ψ φ : State l) : ℂ :=
  ∑ A : Finset (X l), star (ψ A) * φ A

lemma cinner_add_right {l : ℕ} (ψ φ₁ φ₂ : State l) :
    cinner ψ (φ₁ + φ₂) = cinner ψ φ₁ + cinner ψ φ₂ := by
  simp [cinner, mul_add, Finset.sum_add_distrib]

lemma cinner_smul_right {l : ℕ} (ψ φ : State l) (c : ℂ) :
    cinner ψ (c • φ) = c * cinner ψ φ := by
  simp only [cinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _; ring

lemma cinner_conj_symm {l : ℕ} (ψ φ : State l) :
    star (cinner ψ φ) = cinner φ ψ := by
  simp only [cinner, star_sum, star_mul', star_star, mul_comm]

noncomputable def prodState {l : ℕ} (v : X l → Fin 2 → ℂ) : State l :=
  fun A => ∏ x : X l, v x (ind A x)

lemma sum_finset_prod {l : ℕ} (f : X l → Fin 2 → ℂ) :
    ∑ A : Finset (X l), ∏ x : X l, f x (ind A x) = ∏ x : X l, (f x 0 + f x 1) := by
  have hr : ∏ x : X l, (f x 0 + f x 1) = ∑ g : X l → Fin 2, ∏ x : X l, f x (g x) := by
    rw [show (∏ x : X l, (f x 0 + f x 1)) = ∏ x : X l, ∑ i : Fin 2, f x i from
      Finset.prod_congr rfl fun x _ => (Fin.sum_univ_two (f x)).symm, Fintype.prod_sum]
  rw [hr]
  exact Fintype.sum_equiv
    { toFun := fun A x => ind A x
      invFun := fun g => Finset.univ.filter (fun x => g x = 1)
      left_inv := fun A => by ext x; simp [ind]
      right_inv := fun g => by
        funext x; simp only [ind, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize g x = hx; fin_cases hx <;> simp }
    (fun A => ∏ x : X l, f x (ind A x))
    (fun g => ∏ x : X l, f x (g x))
    (fun _ => rfl)

lemma cinner_prodState {l : ℕ} (v w : X l → Fin 2 → ℂ) :
    cinner (prodState v) (prodState w) =
      ∏ x : X l, (star (v x 0) * w x 0 + star (v x 1) * w x 1) := by
  unfold cinner prodState
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  exact sum_finset_prod (fun x i => star (v x i) * w x i)

noncomputable def swapState {l : ℕ} (x y : X l) (ψ : State l) : State l :=
  fun A => ψ (A.image (Equiv.swap x y))

lemma cinner_swapState_prodState {l : ℕ} (x y : X l) (hxy : x ≠ y) (v w : X l → Fin 2 → ℂ) :
    cinner (prodState v) (swapState x y (prodState w)) =
      (star (v x 0) * w y 0 + star (v x 1) * w y 1) *
      (star (v y 0) * w x 0 + star (v y 1) * w x 1) *
      ∏ z ∈ (Finset.univ.erase x).erase y, (star (v z 0) * w z 0 + star (v z 1) * w z 1) := by
  unfold cinner swapState prodState
  let w' : X l → Fin 2 → ℂ := fun z => w (Equiv.swap x y z)
  have hprod : ∀ A : Finset (X l),
      ∏ z : X l, w z (ind (A.image (Equiv.swap x y)) z) = ∏ z : X l, w' z (ind A z) := by
    intro A
    refine Fintype.prod_equiv (Equiv.swap x y) _ _ ?_
    intro z
    have hmem : z ∈ A.image (Equiv.swap x y) ↔ Equiv.swap x y z ∈ A := by
      rw [Finset.mem_image]; constructor
      · rintro ⟨a, ha, h⟩; rw [← h, Equiv.swap_apply_self]; exact ha
      · intro hz; exact ⟨Equiv.swap x y z, hz, Equiv.swap_apply_self x y z⟩
    simp only [w', ind, hmem, Equiv.swap_apply_self]
  simp_rw [hprod, star_prod, ← Finset.prod_mul_distrib]
  rw [sum_finset_prod (fun z i => star (v z i) * w' z i)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  simp only [w', Equiv.swap_apply_left, Equiv.swap_apply_right, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl; intro z hz
  have hzy := (Finset.mem_erase.mp hz).1
  have hzx := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

noncomputable def actAll {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State l) : State l :=
  fun A => ∑ B : Finset (X l), (∏ x : X l, g (ind A x) (ind B x)) * ψ B

lemma actAll_one {l : ℕ} (ψ : State l) : actAll (1 : Matrix (Fin 2) (Fin 2) ℂ) ψ = ψ := by
  ext A; unfold actAll
  rw [Finset.sum_eq_single A]
  · simp [Matrix.one_apply]
  · intro B _ hBA
    have hex : ∃ x : X l, ind A x ≠ ind B x := by
      by_contra h; push_neg at h; apply hBA; ext x
      have hx := h x; simp only [ind] at hx
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2] at hx ⊢
    rcases hex with ⟨x, hx⟩
    have h0 : ∏ y : X l, (1 : Matrix (Fin 2) (Fin 2) ℂ) (ind A y) (ind B y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Matrix.one_apply, hx])
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ A)).elim

lemma actAll_mul {l : ℕ} (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State l) :
    actAll g₁ (actAll g₂ ψ) = actAll (g₁ * g₂) ψ := by
  ext A; simp only [actAll, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro C _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_finset_prod (fun x k => g₁ (ind A x) k * g₂ k (ind C x))]
  apply Finset.prod_congr rfl; intro x _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma actAll_prodState {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (v : X l → Fin 2 → ℂ) :
    actAll g (prodState v) = prodState (fun x => g.mulVec (v x)) := by
  ext A; unfold actAll prodState
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_finset_prod (fun x k => g (ind A x) k * v x k)]
  apply Finset.prod_congr rfl; intro x _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma cinner_actAll {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ φ : State l) :
    cinner (actAll g ψ) φ = cinner ψ (actAll gᴴ φ) := by
  simp only [cinner, actAll, star_sum, star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro B _
  apply Finset.sum_congr rfl; intro A _
  have hconj : ∏ x : X l, star (g (ind A x) (ind B x)) = ∏ x : X l, gᴴ (ind B x) (ind A x) :=
    Finset.prod_congr rfl fun _ _ => rfl
  rw [hconj]; ring

lemma actAll_swapState {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (x y : X l) (ψ : State l) :
    actAll g (swapState x y ψ) = swapState x y (actAll g ψ) := by
  ext A; unfold actAll swapState
  refine Fintype.sum_equiv
    { toFun := fun B => B.image (Equiv.swap x y)
      invFun := fun B => B.image (Equiv.swap x y)
      left_inv := fun B => by
        ext z; rw [Finset.mem_image]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
          rwa [Equiv.swap_apply_self]
        · intro hz; exact ⟨Equiv.swap x y z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, Equiv.swap_apply_self x y z⟩
      right_inv := fun B => by
        ext z; rw [Finset.mem_image]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
          rwa [Equiv.swap_apply_self]
        · intro hz; exact ⟨Equiv.swap x y z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, Equiv.swap_apply_self x y z⟩ }
    _ _ ?_
  intro B
  apply congrArg (· * ψ (B.image (Equiv.swap x y)))
  refine Fintype.prod_equiv (Equiv.swap x y) _ _ ?_
  intro z
  have hmem : ∀ S : Finset (X l), Equiv.swap x y z ∈ S.image (Equiv.swap x y) ↔ z ∈ S := fun S => by
    rw [Finset.mem_image]; constructor
    · rintro ⟨a, ha, h⟩; exact (Equiv.swap x y).injective h ▸ ha
    · intro hz; exact ⟨z, hz, rfl⟩
  have hB : Equiv.swap x y z ∈ B.image (Equiv.swap x y) ↔ z ∈ B := hmem B
  dsimp only [Equiv.coe_fn_mk]
  simp only [ind, hmem A, hB]

noncomputable def HState (l : ℕ) (ψ : State l) : State l :=
  fun A => (1 / 2 : ℂ) * ∑ e : E l, (ψ A - swapState e.1 (tip e) ψ A)

lemma actAll_HState {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State l) :
    actAll g (HState l ψ) = HState l (actAll g ψ) := by
  ext A
  simp only [actAll, HState]
  have h1 : ∑ B : Finset (X l), (∏ x : X l, g (ind A x) (ind B x)) *
      ((1 / 2 : ℂ) * ∑ e : E l, (ψ B - swapState e.1 (tip e) ψ B)) =
      (1 / 2 : ℂ) * ∑ e : E l, ∑ B : Finset (X l),
        (∏ x : X l, g (ind A x) (ind B x)) * (ψ B - swapState e.1 (tip e) ψ B) := by
    calc _ = ∑ B : Finset (X l), (1 / 2 : ℂ) * ∑ e : E l,
              (∏ x : X l, g (ind A x) (ind B x)) * (ψ B - swapState e.1 (tip e) ψ B) := by
            apply Finset.sum_congr rfl; intro B _
            rw [← mul_assoc, mul_comm _ (1 / 2 : ℂ), mul_assoc, Finset.mul_sum]
      _ = (1 / 2 : ℂ) * ∑ B : Finset (X l), ∑ e : E l,
              (∏ x : X l, g (ind A x) (ind B x)) * (ψ B - swapState e.1 (tip e) ψ B) := by
            rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  rw [h1]; apply congrArg ((1 / 2 : ℂ) * ·)
  apply Finset.sum_congr rfl; intro e _
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · rfl
  · exact congr_fun (actAll_swapState g e.1 (tip e) ψ) A

lemma actAll_upper {l : ℕ} (t : ℂ) (ψ : State l) (A : Finset (X l)) :
    actAll !![1, t; 0, 1] ψ A =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => A ⊆ B), t ^ (B \ A).card * ψ B := by
  unfold actAll
  have hfac : ∀ B : Finset (X l),
      ∏ x : X l, (!![(1 : ℂ), t; 0, 1]) (ind A x) (ind B x) =
        if A ⊆ B then t ^ (B \ A).card else 0 := by
    intro B
    by_cases hsub : A ⊆ B
    · rw [if_pos hsub]
      calc ∏ x : X l, (!![(1 : ℂ), t; 0, 1]) (ind A x) (ind B x)
          = ∏ x : X l, if x ∈ B \ A then t else 1 := by
              apply Finset.prod_congr rfl; intro x _
              by_cases hxA : x ∈ A
              · have hxB : x ∈ B := hsub hxA; simp [ind, hxA, hxB, Finset.mem_sdiff]
              · by_cases hxB : x ∈ B <;> simp [ind, hxA, hxB, Finset.mem_sdiff]
        _ = t ^ (B \ A).card := by
              rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨x, hxA, hxB⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [ind, hxA, hxB])
  simp_rw [hfac, ite_mul, zero_mul, ← Finset.sum_filter]

lemma actAll_lower {l : ℕ} (t : ℂ) (ψ : State l) (A : Finset (X l)) :
    actAll !![1, 0; t, 1] ψ A =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => B ⊆ A), t ^ (A \ B).card * ψ B := by
  unfold actAll
  have hfac : ∀ B : Finset (X l),
      ∏ x : X l, (!![(1 : ℂ), 0; t, 1]) (ind A x) (ind B x) =
        if B ⊆ A then t ^ (A \ B).card else 0 := by
    intro B
    by_cases hsub : B ⊆ A
    · rw [if_pos hsub]
      calc ∏ x : X l, (!![(1 : ℂ), 0; t, 1]) (ind A x) (ind B x)
          = ∏ x : X l, if x ∈ A \ B then t else 1 := by
              apply Finset.prod_congr rfl; intro x _
              by_cases hxB : x ∈ B
              · have hxA : x ∈ A := hsub hxB; simp [ind, hxA, hxB, Finset.mem_sdiff]
              · by_cases hxA : x ∈ A <;> simp [ind, hxA, hxB, Finset.mem_sdiff]
        _ = t ^ (A \ B).card := by
              rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨x, hxB, hxA⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [ind, hxA, hxB])
  simp_rw [hfac, ite_mul, zero_mul, ← Finset.sum_filter]

lemma actAll_diag {l : ℕ} (a : ℂ) (ha : a ≠ 0) (ψ : State l) (A : Finset (X l)) :
    actAll !![a, 0; 0, a⁻¹] ψ A = a ^ (V l - A.card) * (a⁻¹) ^ A.card * ψ A := by
  unfold actAll
  rw [Finset.sum_eq_single A]
  · congr 1
    calc ∏ x : X l, (!![a, 0; 0, a⁻¹]) (ind A x) (ind A x)
        = (∏ x ∈ Aᶜ, a) * (∏ x ∈ A, a⁻¹) := by
            rw [← Finset.prod_compl_mul_prod A]
            congr 1
            · exact Finset.prod_congr rfl fun x hx => by simp [ind, Finset.mem_compl.mp hx]
            · exact Finset.prod_congr rfl fun x hx => by simp [ind, hx]
      _ = a ^ (V l - A.card) * (a⁻¹) ^ A.card := by
            simp [Finset.card_compl, card_X]
  · intro B _ hBA
    have hex : ∃ x : X l, ind A x ≠ ind B x := by
      by_contra h; push_neg at h; apply hBA; ext x
      have hx := h x; simp only [ind] at hx
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2] at hx ⊢
    rcases hex with ⟨x, hx⟩
    have h0 : ∏ y : X l, (!![a, 0; 0, a⁻¹]) (ind A y) (ind B y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by
        generalize ha : ind A x = i1 at hx; generalize hb : ind B x = i2 at hx
        fin_cases i1 <;> fin_cases i2 <;> simp_all)
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ A)).elim

lemma actAll_highest_weight {l p : ℕ} (hp : 2 * p ≤ V l) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) (ha : g 0 0 ≠ 0)
    (ψ : State l)
    (hsupp : ∀ B : Finset (X l), B.card ≠ p → ψ B = 0)
    (hker : ∀ (q : ℕ) (hq : p = q + 1) (C : Finset (X l)), C.card = q →
      ∑ x ∈ Cᶜ, ψ (insert x C) = 0)
    (A : Finset (X l)) (hA : A.card = p) :
    actAll g ψ A = (g 0 0) ^ (V l - 2 * p) * ψ A := by
  set a := g 0 0; set b := g 0 1 / a; set c := g 1 0 / a
  have hgauss : g = !![1, 0; c, 1] * !![a, 0; 0, a⁻¹] * !![1, b; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, mul_zero,
        one_mul, mul_one, add_zero, zero_add]
    · rfl
    · dsimp only [a, b]; exact (mul_div_cancel₀ _ ha).symm
    · dsimp only [a, c]; exact (div_mul_cancel₀ _ ha).symm
    · dsimp only [a, b, c]
      have h1 : g 1 0 / g 0 0 * g 0 0 = g 1 0 := div_mul_cancel₀ _ ha
      rw [h1]
      have h2 : g 1 0 * (g 0 1 / g 0 0) + (g 0 0)⁻¹ = (g 0 1 * g 1 0 + 1) / g 0 0 := by
        field_simp [ha]
      rw [h2, eq_div_iff ha]; linear_combination hdet
  rw [hgauss, ← actAll_mul, ← actAll_mul, actAll_lower]
  set φ := actAll !![a, 0; 0, a⁻¹] (actAll !![1, b; 0, 1] ψ)
  have hup_zero_aux : ∀ k : ℕ, ∀ C : Finset (X l), p - C.card = k → C.card < p →
      ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), ψ B = 0 := by
    intro k
    induction k with
    | zero => intro C hk hC; omega
    | succ m ih =>
      intro C hk hC
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hq : p = C.card + 1 := by omega
        have hkerC := hker C.card hq C rfl
        have hsum_eq : ∑ x ∈ Cᶜ, ψ (insert x C) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), ψ B := by
          refine Finset.sum_bij (fun x _ => insert x C) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x hx; simp [Finset.mem_filter, Finset.subset_insert,
              Finset.card_insert_of_notMem (Finset.mem_compl.mp hx), hq]
          · intro x₁ hx₁ x₂ hx₂ heq
            have hmem : x₁ ∈ insert x₂ C := heq ▸ Finset.mem_insert_self x₁ C
            exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_compl.mp hx₁)
          · intro B hB
            rcases (Finset.mem_filter.mp hB).2 with ⟨hCB, hBp⟩
            have hsd : (B \ C).card = 1 := by
              have := Finset.card_sdiff_add_card_eq_card hCB; omega
            rcases Finset.card_eq_one.mp hsd with ⟨x, hx⟩
            have hxB : x ∈ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
            have hxC : x ∉ C := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
            refine ⟨x, Finset.mem_compl.mpr hxC, ?_⟩
            ext z; simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hzC)
              · exact hxB
              · exact hCB hzC
            · intro hzB
              by_cases hzC : z ∈ C
              · exact Or.inr hzC
              · exact Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hzB, hzC⟩))
        rw [← hsum_eq, hkerC]
      · have hdouble :
            ∑ x ∈ Cᶜ, ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => insert x C ⊆ B ∧ B.card = p), ψ B =
              ((m + 1 : ℕ) : ℂ) * ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), ψ B := by
          have hzero_x : ∀ x ∈ Cᶜ,
              ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => insert x C ⊆ B ∧ B.card = p), ψ B =
                ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p),
                  if x ∈ B then ψ B else 0 := by
            intro x _
            rw [← Finset.sum_filter]; congr 1; ext B
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff]
            tauto
          rw [Finset.sum_congr rfl hzero_x, Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro B hB
          rcases (Finset.mem_filter.mp hB).2 with ⟨hCB, hBp⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have : Cᶜ.filter (fun x => x ∈ B) = B \ C := by ext x; simp [Finset.mem_sdiff, and_comm]
          rw [this]
          have := Finset.card_sdiff_add_card_eq_card hCB
          omega
        have hLHS0 : ∑ x ∈ Cᶜ, ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => insert x C ⊆ B ∧ B.card = p), ψ B = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hxc : (insert x C).card = C.card + 1 := Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)
          exact ih (insert x C) (by omega) (by omega)
        rw [hLHS0] at hdouble
        have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact (mul_eq_zero.mp hdouble.symm).resolve_left hne
  have hup_zero : ∀ C : Finset (X l), C.card < p →
      ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), ψ B = 0 :=
    fun C hC => hup_zero_aux (p - C.card) C rfl hC
  have hφ_sub : ∀ C : Finset (X l), C ⊆ A → C ≠ A → φ C = 0 := by
    intro C hCA hne
    have hClt : C.card < p := hA ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCA, hne⟩)
    simp only [φ, actAll_diag a ha, actAll_upper]
    suffices h : ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B), b ^ (B \ C).card * ψ B = 0 by
      rw [h, mul_zero]
    calc ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B), b ^ (B \ C).card * ψ B
        = ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), b ^ (p - C.card) * ψ B := by
            rw [show Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p) =
                (Finset.univ.filter (fun B : Finset (X l) => C ⊆ B)).filter (fun B => B.card = p) by
              ext B; simp [Finset.mem_filter]]
            rw [← Finset.sum_subset (Finset.filter_subset (fun B : Finset (X l) => B.card = p) (Finset.univ.filter (fun B : Finset (X l) => C ⊆ B)))]
            · apply Finset.sum_congr rfl; intro B hB
              have hCB : C ⊆ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
              have hBp : B.card = p := (Finset.mem_filter.mp hB).2
              have := Finset.card_sdiff_add_card_eq_card hCB
              rw [show (B \ C).card = p - C.card by omega]
            · intro B hB hnot
              have hne_p : B.card ≠ p := fun h => hnot (Finset.mem_filter.mpr ⟨hB, h⟩)
              rw [hsupp B hne_p, mul_zero]
      _ = b ^ (p - C.card) * ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => C ⊆ B ∧ B.card = p), ψ B := by
            rw [← Finset.mul_sum]
      _ = 0 := by rw [hup_zero C hClt, mul_zero]
  rw [Finset.sum_eq_single A]
  · simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, φ, actAll_diag a ha, actAll_upper]
    have hupA : ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => A ⊆ B), b ^ (B \ A).card * ψ B = ψ A := by
      rw [Finset.sum_eq_single A]
      · simp
      · intro B hB hBA
        have hAB := (Finset.mem_filter.mp hB).2
        have hne : B.card ≠ p := by
          intro heq; exact hBA (Finset.eq_of_subset_of_card_le hAB (by omega)).symm
        rw [hsupp B hne, mul_zero]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ A, subset_rfl⟩)).elim
    rw [hupA, hA]
    apply congrArg (· * ψ A)
    have hsplit : V l - p = (V l - 2 * p) + p := by omega
    have h1 : a ^ (V l - p) * a⁻¹ ^ p = a ^ (V l - 2 * p) := by
      rw [hsplit, pow_add]
      calc a ^ (V l - 2 * p) * a ^ p * a⁻¹ ^ p
          = a ^ (V l - 2 * p) * (a ^ p * a⁻¹ ^ p) := mul_assoc _ _ _
        _ = a ^ (V l - 2 * p) * (a * a⁻¹) ^ p := by rw [← mul_pow]
        _ = a ^ (V l - 2 * p) := by rw [mul_inv_cancel₀ ha, one_pow, mul_one]
    rw [h1]
  · intro C hC hCA
    rw [hφ_sub C (Finset.mem_filter.mp hC).2 hCA, mul_zero]
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ A, subset_rfl⟩)).elim

/-! ### Hopf-coordinate `SU(2)` projection `projS` -/

noncomputable def su2 (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos α : ℂ) * Complex.exp (Complex.I * β),
     -(Real.sin α : ℂ) * Complex.exp (-Complex.I * γ);
     (Real.sin α : ℂ) * Complex.exp (Complex.I * γ),
     (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)]

lemma su2_det (α β γ : ℝ) : su2 α β γ 0 0 * su2 α β γ 1 1 - su2 α β γ 0 1 * su2 α β γ 1 0 = 1 := by
  simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 : Complex.exp (Complex.I * β) * Complex.exp (-Complex.I * β) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-Complex.I * γ) * Complex.exp (Complex.I * γ) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  linear_combination (Real.cos α : ℂ) ^ 2 * h1 + (Real.sin α : ℂ) ^ 2 * h2 + hcs

lemma su2_conjTranspose (α β γ : ℝ) : (su2 α β γ)ᴴ = su2 α (-β) (γ + Real.pi) := by
  have he_p : ∀ x : ℝ, Complex.exp (Complex.I * ((x + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * x) := fun x => by
    rw [show Complex.I * ((x + Real.pi : ℝ) : ℂ) = Complex.I * x + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he_m : ∀ x : ℝ, Complex.exp (-Complex.I * ((x + Real.pi : ℝ) : ℂ)) = -Complex.exp (-Complex.I * x) := fun x => by
    rw [show -Complex.I * ((x + Real.pi : ℝ) : ℂ) = -Complex.I * x - Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, su2, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, star_mul', star_neg,
      Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, he_p, he_m] <;>
    (try rw [show -(Complex.I * ((γ : ℂ) + Real.pi)) = -Complex.I * ((γ + Real.pi : ℝ) : ℂ) by push_cast; ring, he_m]) <;>
    (try rw [show -Complex.I * ((γ : ℂ) + Real.pi) = -Complex.I * ((γ + Real.pi : ℝ) : ℂ) by push_cast; ring, he_m]) <;>
    (try rw [show Complex.I * ((γ : ℂ) + Real.pi) = Complex.I * ((γ + Real.pi : ℝ) : ℂ) by push_cast; ring, he_p]) <;>
    (try rw [show -(Complex.I * ((γ + Real.pi : ℝ) : ℂ)) = -Complex.I * ((γ + Real.pi : ℝ) : ℂ) by ring, he_m]) <;>
    ring

lemma su2_periodic_beta (α β γ : ℝ) : su2 α (β + 2 * Real.pi) γ = su2 α β γ := by
  have he1 : Complex.exp (Complex.I * ((β + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * β) := by
    rw [show Complex.I * ((β + 2 * Real.pi : ℝ) : ℂ) = Complex.I * β + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he2 : Complex.exp (-Complex.I * ((β + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-Complex.I * β) := by
    rw [show -Complex.I * ((β + 2 * Real.pi : ℝ) : ℂ) = -Complex.I * β - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, he1, he2]

lemma su2_periodic_gamma (α β γ : ℝ) : su2 α β (γ + 2 * Real.pi) = su2 α β γ := by
  have he1 : Complex.exp (Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * γ) := by
    rw [show Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * γ + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he2 : Complex.exp (-Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-Complex.I * γ) := by
    rw [show -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) = -Complex.I * γ - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, he1, he2]

lemma su2_shift_phase (α β γ t : ℝ) :
    su2 α (β + t) (γ - t) = !![Complex.exp (Complex.I * t), 0; 0, Complex.exp (-Complex.I * t)] * su2 α β γ := by
  have h1 : Complex.exp (Complex.I * ((β + t : ℝ) : ℂ)) = Complex.exp (Complex.I * t) * Complex.exp (Complex.I * β) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((γ - t : ℝ) : ℂ)) = Complex.exp (Complex.I * t) * Complex.exp (-Complex.I * γ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : Complex.exp (Complex.I * ((γ - t : ℝ) : ℂ)) = Complex.exp (-Complex.I * t) * Complex.exp (Complex.I * γ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : Complex.exp (-Complex.I * ((β + t : ℝ) : ℂ)) = Complex.exp (-Complex.I * t) * Complex.exp (-Complex.I * β) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, h1, h2, h3, h4] <;> ring

lemma su2_shift_pi (α β γ : ℝ) : su2 α (β + Real.pi) (γ + Real.pi) = -su2 α β γ := by
  have he_p : ∀ x : ℝ, Complex.exp (Complex.I * ((x + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * x) := fun x => by
    rw [show Complex.I * ((x + Real.pi : ℝ) : ℂ) = Complex.I * x + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he_m : ∀ x : ℝ, Complex.exp (-Complex.I * ((x + Real.pi : ℝ) : ℂ)) = -Complex.exp (-Complex.I * x) := fun x => by
    rw [show -Complex.I * ((x + Real.pi : ℝ) : ℂ) = -Complex.I * x - Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, he_p, he_m] <;> ring

noncomputable def hopfInt (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
    ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi),
        ∫ γ in (0 : ℝ)..(2 * Real.pi), f α β γ

noncomputable def projS (l p : ℕ) (ψ : State l) : State l :=
  fun A => ((V l - 2 * p + 1 : ℕ) : ℂ) *
    hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A)

lemma hopfInt_one : hopfInt (fun _ _ _ => (1 : ℂ)) = 1 := by
  unfold hopfInt
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hs : ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) = 1 := by
    have h1 : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) = 1 := by
      have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α := by
        intro α _
        have := ((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2
        exact this.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, mul_zero, Real.cos_zero]; norm_num
    rw [show (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ)) =
        ((∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) : ℝ) : ℂ) from
      intervalIntegral.integral_ofReal, h1]; simp
  rw [show (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * 1))) =
      ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) by
    rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro α _; push_cast; ring]
  rw [hs, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp [hpi]; norm_num

lemma projS_continuous_integrand {l p : ℕ} (ψ : State l) (A : Finset (X l)) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V l - 2 * p) * actAll (su2 q.1 q.2.1 q.2.2) ψ A) := by
  unfold su2 actAll
  fun_prop

lemma projS_supp {l p : ℕ} (hp : 2 * p ≤ V l) (ψ : State l) (A : Finset (X l)) (hA : A.card ≠ p) :
    projS l p ψ A = 0 := by
  unfold projS hopfInt
  set t : ℝ := Real.pi / (2 * (V l : ℝ))
  have hper_b : ∀ α γ : ℝ, Function.Periodic
      (fun β => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) (2 * Real.pi) := by
    intro α γ β; simp [su2_periodic_beta]
  have hper_g : ∀ α β : ℝ, Function.Periodic
      (fun γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) (2 * Real.pi) := by
    intro α β γ; simp [su2_periodic_gamma]
  set I := ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi),
        ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A
  have hshift : I = Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) * I := by
    have hinner : ∀ α : ℝ,
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) =
        Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) := by
      intro α
      let f : ℝ → ℝ → ℂ := fun β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A
      have hf_eq : ∀ β γ : ℝ, f (β + t) (γ - t) =
          Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) * f β γ := by
        intro β γ
        simp only [f, su2_shift_phase]
        have hdiag_a : star ((!![Complex.exp (Complex.I * t), 0; 0, Complex.exp (-Complex.I * t)] * su2 α β γ) 0 0) =
            Complex.exp (-Complex.I * t) * star (su2 α β γ 0 0) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, star_mul', Complex.star_def, ← Complex.exp_conj]
        have hact : actAll (!![Complex.exp (Complex.I * t), 0; 0, Complex.exp (-Complex.I * t)] * su2 α β γ) ψ A =
            Complex.exp (Complex.I * t * ((V l : ℂ) - 2 * (A.card : ℂ))) * actAll (su2 α β γ) ψ A := by
          rw [← actAll_mul, show (Complex.exp (-Complex.I * t) : ℂ) = (Complex.exp (Complex.I * t))⁻¹ by
            rw [← Complex.exp_neg]; congr 1; ring]
          rw [actAll_diag (Complex.exp (Complex.I * t)) (Complex.exp_ne_zero _)]
          congr 1
          rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hle : A.card ≤ V l := by have := Finset.card_le_univ A; rwa [card_X] at this
          rw [Nat.cast_sub hle]; ring
        rw [hdiag_a, mul_pow, hact, ← Complex.exp_nat_mul]
        calc Complex.exp ((V l - 2 * p : ℕ) * (-Complex.I * t)) * star (su2 α β γ 0 0) ^ (V l - 2 * p) *
              (Complex.exp (Complex.I * t * ((V l : ℂ) - 2 * (A.card : ℂ))) * actAll (su2 α β γ) ψ A)
            = (Complex.exp ((V l - 2 * p : ℕ) * (-Complex.I * t)) *
                Complex.exp (Complex.I * t * ((V l : ℂ) - 2 * (A.card : ℂ)))) *
              (star (su2 α β γ 0 0) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) := by ring
          _ = Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) *
              (star (su2 α β γ 0 0) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) := by
              congr 1; rw [← Complex.exp_add]; congr 1
              rw [Nat.cast_sub hp]; push_cast; ring
      have hsh1 : ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f β γ =
          ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f (β + t) (γ - t) := by
        have hbg : ∀ β : ℝ, ∫ γ in (0 : ℝ)..(2 * Real.pi), f (β + t) (γ - t) =
            ∫ γ in (0 : ℝ)..(2 * Real.pi), f (β + t) γ := by
          intro β
          rw [intervalIntegral.integral_comp_sub_right (f (β + t)) t]
          have hp := (hper_g α (β + t)).intervalIntegral_add_eq (-t) 0
          simpa only [zero_add, zero_sub, add_comm (-t), ← sub_eq_add_neg] using hp
        simp_rw [hbg]
        rw [intervalIntegral.integral_comp_add_right (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), f β γ) t]
        have hper_int : Function.Periodic (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), f β γ) (2 * Real.pi) := by
          intro β; apply intervalIntegral.integral_congr; intro γ _; exact hper_b α γ β
        have hp := hper_int.intervalIntegral_add_eq t 0
        simpa only [zero_add, add_comm t] using hp.symm
      calc ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f β γ
          = ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f (β + t) (γ - t) := hsh1
        _ = Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) *
            ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f β γ := by
            simp_rw [hf_eq, intervalIntegral.integral_const_mul]
    calc I = ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
            (Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) *
              ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
                (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) := by
          apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [← hinner α]
      _ = Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) * I := by
            rw [show I = ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
                ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
                  (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A from rfl,
              ← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr; intro α _; ring
  have hexp_ne : Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ))) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have him := congr_arg Complex.im hn
    have hV : (0 : ℝ) < V l := V_real_pos l
    have h1 : (((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ) / (V l : ℝ) = 2 * (n : ℝ) := by
      have hl : Complex.I * (t : ℂ) * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ)) =
          (((t * (2 * ((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hl] at hn
      have him' := congr_arg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_im, Complex.intCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him'
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [t] at him'
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have : Real.pi * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ) / (V l : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have hVne : (V l : ℝ) ≠ 0 := hV.ne'
        have h2V : (2 * (V l : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hVne
        have hrew : Real.pi / (2 * (V l : ℝ)) * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ)) =
            Real.pi * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ) / (V l : ℝ) := by field_simp [hVne]
        push_cast at hrew him' ⊢
        rw [hrew] at him'
        exact him'
      have hVne : (V l : ℝ) ≠ 0 := hV.ne'
      have hpine : Real.pi ≠ 0 := hpi.ne'
      have hdiv : Real.pi * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ) / (V l : ℝ) / Real.pi = (n : ℝ) * (2 * Real.pi) / Real.pi :=
        congr_arg (· / Real.pi) this
      field_simp [hVne, hpine] at hdiv ⊢; push_cast at hdiv ⊢; linarith
    have hAle : A.card ≤ V l := by have := Finset.card_le_univ A; rwa [card_X] at this
    have hlt1 : |(((p : ℤ) - (A.card : ℤ) : ℤ) : ℝ) / (V l : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hV, div_le_one hV, abs_le]
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have : (p : ℝ) ≤ V l := by exact_mod_cast (by omega : p ≤ V l)
      have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have : (A.card : ℝ) ≤ V l := by exact_mod_cast hAle
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hp_le : (p : ℝ) ≤ V l := by exact_mod_cast (by omega : p ≤ V l)
      have hA_nn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have hA_le : (A.card : ℝ) ≤ V l := by exact_mod_cast hAle
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      constructor <;> linarith only [hp_nn, hp_le, hA_nn, hA_le]
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt1
    have hn0 : n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hn0] at h1; simp only [Int.cast_zero, mul_zero, div_eq_zero_iff] at h1
    have hsub0 := h1.resolve_right hV.ne'
    have heq_z : (p : ℤ) = (A.card : ℤ) := by
      have h0 : ((p : ℤ) - (A.card : ℤ) : ℝ) = 0 := by exact_mod_cast hsub0
      have h0z : ((p : ℤ) - (A.card : ℤ)) = 0 := by exact_mod_cast h0
      omega
    exact hA (by omega)
  have hI0 : I = 0 := by
    have : (1 - Complex.exp (Complex.I * t * (2 * (((p : ℤ) - (A.card : ℤ) : ℤ) : ℂ)))) * I = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hexp_ne.symm)
  simp [I] at hI0 ⊢; rw [hI0]; simp

lemma projS_isHermitian (l p : ℕ) (ψ φ : State l) :
    cinner (projS l p ψ) φ = cinner ψ (projS l p φ) := by
  have hterm : ∀ A B : Finset (X l),
      star (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
        (∏ x : X l, su2 α β γ (ind A x) (ind B x)))) =
      hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
        (∏ x : X l, su2 α β γ (ind B x) (ind A x))) := by
    intro A B
    let f : ℝ → ℝ → ℝ → ℂ := fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
      (∏ x : X l, su2 α β γ (ind B x) (ind A x))
    have hconj : ∀ α β γ : ℝ,
        star ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * (∏ x : X l, su2 α β γ (ind A x) (ind B x))) =
          f α (-β) (γ + Real.pi) := by
      intro α β γ
      have hsu := su2_conjTranspose α β γ
      have h00 : star (star (su2 α β γ 0 0)) = star (su2 α (-β) (γ + Real.pi) 0 0) := by
        have := congr_fun (congr_fun hsu 0) 0
        exact congr_arg star this
      have hprod : star (∏ x : X l, su2 α β γ (ind A x) (ind B x)) =
          ∏ x : X l, su2 α (-β) (γ + Real.pi) (ind B x) (ind A x) := by
        rw [star_prod]; apply Finset.prod_congr rfl; intro x _
        have := congr_fun (congr_fun hsu (ind B x)) (ind A x)
        simpa [Matrix.conjTranspose_apply] using this
      rw [star_mul', star_pow, h00, hprod]
    have hper_b : ∀ α γ, Function.Periodic (fun β => f α β γ) (2 * Real.pi) := by
      intro α γ β; simp [f, su2_periodic_beta]
    have hper_g : ∀ α β, Function.Periodic (fun γ => f α β γ) (2 * Real.pi) := by
      intro α β γ; simp [f, su2_periodic_gamma]
    unfold hopfInt
    have hcont_k : Continuous (fun q : ℝ × ℝ × ℝ =>
        (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V l - 2 * p) * ∏ x : X l, su2 q.1 q.2.1 q.2.2 (ind A x) (ind B x)) := by
      unfold su2; fun_prop
    let K : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * ∏ x : X l, su2 α β γ (ind A x) (ind B x)
    have hc1 := cont_int_last K hcont_k 0 (2 * Real.pi)
    have hc2 := cont_int_mid K hcont_k 0 (2 * Real.pi) 0 (2 * Real.pi)
    have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hstar_a : star (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), K α β γ) =
        ∫ α in (0 : ℝ)..(Real.pi / 2), star ((Real.sin (2 * α) : ℂ) *
          ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), K α β γ) :=
      star_intervalIntegral ((hsin_c.mul hc2).intervalIntegrable _ _)
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    change ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
        star (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
          ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), K α β γ) = _
    rw [hstar_a]
    apply congrArg (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ·)
    apply intervalIntegral.integral_congr; intro α _
    dsimp only
    rw [star_mul', show star (Real.sin (2 * α) : ℂ) = (Real.sin (2 * α) : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
      star_intervalIntegral (g := fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), K α β γ)
        ((cont_int_last_fixed K hcont_k α 0 (2 * Real.pi)).intervalIntegrable _ _)]
    apply congrArg ((Real.sin (2 * α) : ℂ) * ·)
    rw [show (∫ β in (0 : ℝ)..(2 * Real.pi), star (∫ γ in (0 : ℝ)..(2 * Real.pi), K α β γ)) =
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), f α (-β) (γ + Real.pi) by
      apply intervalIntegral.integral_congr; intro β _; dsimp only
      rw [star_intervalIntegral (g := fun γ => K α β γ)
        ((Continuous.comp (g := fun q : ℝ × ℝ × ℝ => K q.1 q.2.1 q.2.2)
          (f := fun γ : ℝ => (α, β, γ)) hcont_k
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr; intro γ _; exact hconj α β γ]
    have hg : ∀ β : ℝ, ∫ γ in (0 : ℝ)..(2 * Real.pi), f α (-β) (γ + Real.pi) =
        ∫ γ in (0 : ℝ)..(2 * Real.pi), f α (-β) γ := by
      intro β
      rw [intervalIntegral.integral_comp_add_right (f α (-β)) Real.pi]
      simpa only [zero_add, add_comm (2 * Real.pi) Real.pi] using (hper_g α (-β)).intervalIntegral_add_eq Real.pi 0
    simp_rw [hg]
    rw [intervalIntegral.integral_comp_neg (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), f α β γ)]
    have hper_int : Function.Periodic (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), f α β γ) (2 * Real.pi) := by
      intro β; apply intervalIntegral.integral_congr; intro γ _; exact hper_b α γ β
    simpa only [zero_add, neg_add_cancel, neg_zero, f, Complex.star_def] using (hper_int.intervalIntegral_add_eq (-(2 * Real.pi)) 0)
  have hlin : ∀ (F : Finset (X l) → ℝ → ℝ → ℝ → ℂ),
      (∀ B, Continuous (fun q : ℝ × ℝ × ℝ => F B q.1 q.2.1 q.2.2)) →
      ∑ B : Finset (X l), hopfInt (F B) = hopfInt (fun α β γ => ∑ B : Finset (X l), F B α β γ) := by
    intro F hcont
    unfold hopfInt; rw [← Finset.mul_sum]; congr 1
    rw [← int_finset_sum]
    · congr 1; funext α; rw [← Finset.mul_sum]; congr 1
      rw [← int_finset_sum]
      · congr 1; funext β
        rw [← int_finset_sum]
        intro B _
        exact ((hcont B).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      · intro B _
        have hc : Continuous (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), F B α β γ) :=
          cont_int_last_fixed (F B) (hcont B) α 0 (2 * Real.pi)
        exact hc.intervalIntegrable _ _
    · intro B _
      have hc2 : Continuous (fun α => ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F B α β γ) :=
        cont_int_mid (F B) (hcont B) 0 (2 * Real.pi) 0 (2 * Real.pi)
      have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) := Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      exact (hsin_c.mul hc2).intervalIntegrable _ _
  have hmul : ∀ c : ℂ, ∀ F : ℝ → ℝ → ℝ → ℂ, c * hopfInt F = hopfInt (fun α β γ => c * F α β γ) := by
    intro c F; unfold hopfInt
    rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext α
    rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext β
    rw [← intervalIntegral.integral_const_mul]
  -- Expand both sides as ∑ A, ∑ B, star (ψ B) * φ A * hopfInt (kernel B A)
  have hL : cinner (projS l p ψ) φ =
      ((V l - 2 * p + 1 : ℕ) : ℂ) * ∑ A : Finset (X l), ∑ B : Finset (X l),
        star (ψ B) * φ A * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
          ∏ x : X l, su2 α β γ (ind B x) (ind A x)) := by
    unfold cinner projS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro A _
    have hnat : star ((V l - 2 * p + 1 : ℕ) : ℂ) = ((V l - 2 * p + 1 : ℕ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_natCast]
    rw [star_mul', hnat, mul_assoc, mul_comm _ (φ A), ← mul_assoc, mul_assoc ((V l - 2 * p + 1 : ℕ) : ℂ)]
    apply congrArg (((V l - 2 * p + 1 : ℕ) : ℂ) * ·)
    have hact_lin : hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) =
        ∑ B : Finset (X l), ψ B * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
          ∏ x : X l, su2 α β γ (ind A x) (ind B x)) := by
      calc _ = hopfInt (fun α β γ => ∑ B : Finset (X l), ψ B *
                ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * ∏ x : X l, su2 α β γ (ind A x) (ind B x))) := by
              congr 1; funext α β γ; unfold actAll; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B _; ring
        _ = ∑ B : Finset (X l), hopfInt (fun α β γ => ψ B *
                ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * ∏ x : X l, su2 α β γ (ind A x) (ind B x))) :=
              (hlin _ (fun B => by unfold su2; fun_prop)).symm
        _ = _ := Finset.sum_congr rfl fun B _ => (hmul _ _).symm
    rw [hact_lin, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro B _
    rw [star_mul', hterm A B]; ring
  have hR : cinner ψ (projS l p φ) =
      ((V l - 2 * p + 1 : ℕ) : ℂ) * ∑ A : Finset (X l), ∑ B : Finset (X l),
        star (ψ B) * φ A * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
          ∏ x : X l, su2 α β γ (ind B x) (ind A x)) := by
    unfold cinner projS
    simp_rw [mul_left_comm (star (ψ _)) ((V l - 2 * p + 1 : ℕ) : ℂ), ← Finset.mul_sum]
    congr 1
    calc ∑ B : Finset (X l), star (ψ B) *
            hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) φ B)
        = ∑ B : Finset (X l), star (ψ B) *
            ∑ A : Finset (X l), hopfInt (fun α β γ => φ A * ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
              ∏ x : X l, su2 α β γ (ind B x) (ind A x))) := by
            apply Finset.sum_congr rfl; intro B _; congr 1
            rw [hlin _ (fun A => by unfold su2; fun_prop)]
            congr 1; funext α β γ; unfold actAll; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro A _; ring
      _ = ∑ B : Finset (X l), ∑ A : Finset (X l),
            star (ψ B) * φ A * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
              ∏ x : X l, su2 α β γ (ind B x) (ind A x)) := by
            apply Finset.sum_congr rfl; intro B _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro A _; rw [← hmul]; ring
      _ = _ := Finset.sum_comm
  rw [hL, hR]

private lemma cont_su2_entry (i j : Fin 2) :
    Continuous (fun q : ℝ × ℝ × ℝ => su2 q.1 q.2.1 q.2.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp only [su2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_actAll_su2 {l : ℕ} (ψ : State l) (A : Finset (X l)) :
    Continuous (fun q : ℝ × ℝ × ℝ => actAll (su2 q.1 q.2.1 q.2.2) ψ A) := by
  unfold actAll
  refine cont_sum _ _ fun B _ => Continuous.mul ?_ continuous_const
  exact cont_prod _ _ fun x _ => cont_su2_entry (ind A x) (ind B x)

private lemma cont_dAct_su2 {l : ℕ} (M : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j : Fin 2, Continuous (fun q : ℝ × ℝ × ℝ => M q.1 q.2.1 q.2.2 i j))
    (ψ : State l) (C : Finset (X l)) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      ∑ B : Finset (X l),
        (∑ x : X l, M q.1 q.2.1 q.2.2 (ind C x) (ind B x) *
          ∏ y ∈ Finset.univ.erase x, su2 q.1 q.2.1 q.2.2 (ind C y) (ind B y)) * ψ B) := by
  refine cont_sum _ _ fun B _ => Continuous.mul ?_ continuous_const
  refine cont_sum _ _ fun x _ => Continuous.mul (hM _ _) ?_
  exact cont_prod _ _ fun y _ => cont_su2_entry (ind C y) (ind B y)

private lemma hopf_box_add (F₁ F₂ : ℝ → ℝ → ℝ → ℂ)
    (hc1 : Continuous (fun q : ℝ × ℝ × ℝ => F₁ q.1 q.2.1 q.2.2))
    (hc2 : Continuous (fun q : ℝ × ℝ × ℝ => F₂ q.1 q.2.1 q.2.2)) :
    (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ γ in (0 : ℝ)..(2 * Real.pi), (F₁ α β γ + F₂ α β γ)) =
    (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ γ in (0 : ℝ)..(2 * Real.pi), F₁ α β γ) +
    (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ γ in (0 : ℝ)..(2 * Real.pi), F₂ α β γ) := by
  have hi1_γ : ∀ α β, IntervalIntegrable (fun γ : ℝ => F₁ α β γ) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun α β => (Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F₁ q.1 q.2.1 q.2.2)
      (f := fun γ : ℝ => (α, β, γ)) hc1 (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hi2_γ : ∀ α β, IntervalIntegrable (fun γ : ℝ => F₂ α β γ) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun α β => (Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F₂ q.1 q.2.1 q.2.2)
      (f := fun γ : ℝ => (α, β, γ)) hc2 (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have h1 : ∀ α β, ∫ γ in (0 : ℝ)..(2 * Real.pi), (F₁ α β γ + F₂ α β γ) =
      (∫ γ in (0 : ℝ)..(2 * Real.pi), F₁ α β γ) + (∫ γ in (0 : ℝ)..(2 * Real.pi), F₂ α β γ) :=
    fun α β => intervalIntegral.integral_add (hi1_γ α β) (hi2_γ α β)
  have h2 : ∀ α, ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), (F₁ α β γ + F₂ α β γ) =
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₁ α β γ) +
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₂ α β γ) := fun α => by
    rw [intervalIntegral.integral_congr fun β _ => h1 α β]
    exact intervalIntegral.integral_add
      ((cont_int_last_fixed F₁ hc1 α 0 (2 * Real.pi)).intervalIntegrable _ _)
      ((cont_int_last_fixed F₂ hc2 α 0 (2 * Real.pi)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr fun α _ => h2 α]
  exact intervalIntegral.integral_add
    ((cont_int_mid F₁ hc1 0 (2 * Real.pi) 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((cont_int_mid F₂ hc2 0 (2 * Real.pi) 0 (2 * Real.pi)).intervalIntegrable _ _)

private lemma hopf_raw_sub (F₁ F₂ : ℝ → ℝ → ℝ → ℂ)
    (hc1 : Continuous (fun q : ℝ × ℝ × ℝ => F₁ q.1 q.2.1 q.2.2))
    (hc2 : Continuous (fun q : ℝ × ℝ × ℝ => F₂ q.1 q.2.1 q.2.2)) :
    (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₁ α β γ) -
    (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₂ α β γ) =
    ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), (F₁ α β γ - F₂ α β γ) := by
  have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hi1_α : IntervalIntegrable
      (fun α : ℝ => (Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₁ α β γ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (hsin_c.mul (cont_int_mid F₁ hc1 0 (2 * Real.pi) 0 (2 * Real.pi))).intervalIntegrable _ _
  have hi2_α : IntervalIntegrable
      (fun α : ℝ => (Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F₂ α β γ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (hsin_c.mul (cont_int_mid F₂ hc2 0 (2 * Real.pi) 0 (2 * Real.pi))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1_α hi2_α]
  apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [← mul_sub]; apply congrArg ((Real.sin (2 * α) : ℂ) * ·)
  rw [← intervalIntegral.integral_sub
    ((cont_int_last_fixed F₁ hc1 α 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((cont_int_last_fixed F₂ hc2 α 0 (2 * Real.pi)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr; intro β _; dsimp only
  exact (intervalIntegral.integral_sub
    ((Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F₁ q.1 q.2.1 q.2.2) (f := fun γ : ℝ => (α, β, γ))
      hc1 (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F₂ q.1 q.2.1 q.2.2) (f := fun γ : ℝ => (α, β, γ))
      hc2 (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)).symm

private lemma hopf_raw_sum_pull {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℂ)
    (hc : ∀ i ∈ s, Continuous (fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2)) :
    ∑ i ∈ s, (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F i α β γ) =
    ∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin (2 * α) : ℂ) * ∑ i ∈ s, F i α β γ := by
  have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← int_finset_sum]
  · apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [← Finset.mul_sum]
    rw [← int_finset_sum]
    · rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro β _; dsimp only
      rw [← int_finset_sum]
      · rw [← intervalIntegral.integral_const_mul]
      · intro i hi
        exact (Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2) (f := fun γ : ℝ => (α, β, γ))
          (hc i hi) (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    · intro i hi
      exact (cont_int_last_fixed (F i) (hc i hi) α 0 (2 * Real.pi)).intervalIntegrable _ _
  · intro i hi
    exact (hsin_c.mul (cont_int_mid (F i) (hc i hi) 0 (2 * Real.pi) 0 (2 * Real.pi))).intervalIntegrable _ _

lemma projS_HState (l p : ℕ) (ψ : State l) :
    projS l p (HState l ψ) = HState l (projS l p ψ) := by
  ext A
  unfold projS HState
  simp only [actAll_HState]
  have hswap_lin : ∀ (F : ℝ → ℝ → ℝ → ℂ),
      (1 / 2 : ℂ) * hopfInt F = hopfInt (fun α β γ => (1 / 2 : ℂ) * F α β γ) := by
    intro F; unfold hopfInt
    rw [← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext α
    rw [← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext β
    rw [← intervalIntegral.integral_const_mul]
  have hfun_eq : (fun α β γ => (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
      (1 / 2 * ∑ e : E l, (actAll (su2 α β γ) ψ A - swapState e.1 (tip e) (actAll (su2 α β γ) ψ) A))) =
      (fun α β γ => (1 / 2 : ℂ) * ∑ e : E l,
        ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A -
         (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e))))) := by
    funext α β γ
    simp only [swapState, Finset.mul_sum, mul_sub]
    apply Finset.sum_congr rfl; intro e _; ring
  unfold hopfInt
  have hstep1 :
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
            (1 / 2 * ∑ e : E l, (actAll (su2 α β γ) ψ A - swapState e.1 (tip e) (actAll (su2 α β γ) ψ) A)) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (1 / 2 : ℂ) * ∑ e : E l,
            ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A -
             (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e)))) := by
    apply intervalIntegral.integral_congr; intro α _; apply congrArg ((Real.sin (2 * α) : ℂ) * ·)
    apply intervalIntegral.integral_congr; intro β _
    apply intervalIntegral.integral_congr; intro γ _; exact congr_fun (congr_fun (congr_fun hfun_eq α) β) γ
  have hRHS_eq : ((V l - 2 * p + 1 : ℕ) : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) *
            (1 / 2 * ∑ e : E l, (actAll (su2 α β γ) ψ A - swapState e.1 (tip e) (actAll (su2 α β γ) ψ) A))) =
      ((V l - 2 * p + 1 : ℕ) : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (1 / 2 : ℂ) * ∑ e : E l,
            ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A -
             (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e))))) :=
    congrArg (fun z => ((V l - 2 * p + 1 : ℕ) : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * z)) hstep1
  have hstep0 : ∀ α β γ : ℝ,
      actAll (su2 α β γ) (fun A => (1 / 2 : ℂ) * ∑ e : E l, (ψ A - swapState e.1 (tip e) ψ A)) A =
        (1 / 2 : ℂ) * ∑ e : E l, (actAll (su2 α β γ) ψ A - swapState e.1 (tip e) (actAll (su2 α β γ) ψ) A) :=
    fun α β γ => by
      have h := congr_fun (actAll_HState (su2 α β γ) ψ) A
      unfold HState at h; exact h
  dsimp only
  simp_rw [hstep0]
  rw [hRHS_eq]
  have hpull_half : ∀ F : ℝ → ℝ → ℝ → ℂ,
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℂ) * F α β γ =
      (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ := by
    intro F
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro α _
    dsimp only
    rw [← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]; apply congrArg ((Real.sin (2 * α) : ℂ) * ·)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro β _
    exact intervalIntegral.integral_const_mul (1 / 2 : ℂ) _
  rw [hpull_half, mul_left_comm ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) (1 / 2 : ℂ),
    mul_left_comm ((V l - 2 * p + 1 : ℕ) : ℂ) (1 / 2 : ℂ)]
  apply congrArg ((1 / 2 : ℂ) * ·)
  simp_rw [swapState, ← mul_sub]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  apply congrArg (((V l - 2 * p + 1 : ℕ) : ℂ) * ·)
  apply congrArg (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ·)
  have hcA : Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V l - 2 * p) * actAll (su2 q.1 q.2.1 q.2.2) ψ A) :=
    ((cont_su2_entry 0 0).star.pow (V l - 2 * p)).mul (cont_actAll_su2 ψ A)
  have hcS : ∀ e : E l, Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V l - 2 * p) * actAll (su2 q.1 q.2.1 q.2.2) ψ (A.image (Equiv.swap e.1 (tip e)))) :=
    fun e => ((cont_su2_entry 0 0).star.pow (V l - 2 * p)).mul (cont_actAll_su2 ψ _)
  have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hsub_i : ∀ e : E l,
      (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) -
      (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e)))) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          ((star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A -
           (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e)))) :=
    fun e => hopf_raw_sub _ _ hcA (hcS e)
  simp_rw [hsub_i]
  rw [hopf_raw_sum_pull Finset.univ
    (fun e α β γ =>
      (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A -
      (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ (A.image (Equiv.swap e.1 (tip e))))
    (fun e _ => hcA.sub (hcS e))]
  apply intervalIntegral.integral_congr; intro α _; dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro β _; dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro γ _; dsimp only
  apply congrArg ((Real.sin (2 * α) : ℂ) * ·)
  apply Finset.sum_congr rfl; intro e _; ring

lemma projS_self_on_K {l p : ℕ} (hp : 2 * p ≤ V l) (ψ : State l)
    (hsupp : ∀ B : Finset (X l), B.card ≠ p → ψ B = 0)
    (hker : ∀ (q : ℕ) (hq : p = q + 1) (C : Finset (X l)), C.card = q →
      ∑ x ∈ Cᶜ, ψ (insert x C) = 0) :
    projS l p ψ = ψ := by
  ext A
  by_cases hA : A.card = p
  · unfold projS hopfInt
    have hpt : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ β γ : ℝ,
        (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A =
          ((Real.cos α : ℂ) ^ (2 * (V l - 2 * p))) * ψ A := by
      intro α hα β γ
      have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
      have ha_ne : su2 α β γ 0 0 ≠ 0 := by
        simp only [su2, Matrix.of_apply, Matrix.cons_val_zero]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcos_pos.ne') (Complex.exp_ne_zero _)
      rw [actAll_highest_weight hp (su2 α β γ) (su2_det α β γ) ha_ne ψ hsupp hker A hA,
        ← mul_assoc, ← mul_pow]
      apply congrArg (· * ψ A)
      have hnorm : star (su2 α β γ 0 0) * su2 α β γ 0 0 = (Real.cos α : ℂ) ^ 2 := by
        simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', Complex.star_def,
          Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hce : Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have hce' : Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) = 1 := hce
        rw [show (Real.cos α : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) *
            ((Real.cos α : ℂ) * Complex.exp (Complex.I * (β : ℂ))) =
            (Real.cos α : ℂ) ^ 2 * (Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (β : ℂ))) by ring,
          hce', mul_one]
      rw [hnorm]
      exact (pow_mul (Real.cos α : ℂ) 2 (V l - 2 * p)).symm
    have hI : ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A =
        (4 * Real.pi ^ 2 : ℂ) * ((V l - 2 * p + 1 : ℕ) : ℂ)⁻¹ * ψ A := by
      have hα_eq : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
          (Real.sin (2 * α) : ℂ) * (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
            (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) =
          ((4 * Real.pi ^ 2 : ℝ) : ℂ) * ψ A * ((Real.sin (2 * α) * Real.cos α ^ (2 * (V l - 2 * p)) : ℝ) : ℂ) := by
        intro α hα
        simp_rw [hpt α hα, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        have h4 : ((4 * Real.pi ^ 2 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) := by push_cast; ring
        rw [h4]; push_cast; ring
      have hreal_int : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) * Real.cos α ^ (2 * (V l - 2 * p)) =
          ((V l - 2 * p + 1 : ℕ) : ℝ)⁻¹ := by
        set S2 : ℕ := V l - 2 * p
        have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt (fun x => -Real.cos x ^ (2 * S2 + 2) / ((S2 + 1 : ℕ) : ℝ))
              (Real.sin (2 * α) * Real.cos α ^ (2 * S2)) α := by
          intro α _
          have h1 := ((Real.hasDerivAt_cos α).pow (2 * S2 + 2)).neg.div_const ((S2 + 1 : ℕ) : ℝ)
          convert h1 using 1
          have hsin : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
          have hs1 : ((S2 + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero S2
          have hpow : Real.cos α ^ (2 * S2 + 1) = Real.cos α * Real.cos α ^ (2 * S2) := pow_succ' _ _
          rw [hsin, show (2 * S2 + 2 - 1 : ℕ) = 2 * S2 + 1 by omega, hpow]
          push_cast; field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        rw [Real.cos_pi_div_two, Real.cos_zero, zero_pow (by omega), one_pow]; simp [neg_div]
      have hae : ∀ᵐ α ∂MeasureTheory.volume, α ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) →
          (Real.sin (2 * α) : ℂ) * (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
            (star (su2 α β γ 0 0)) ^ (V l - 2 * p) * actAll (su2 α β γ) ψ A) =
          ((4 * Real.pi ^ 2 : ℝ) : ℂ) * ψ A * ((Real.sin (2 * α) * Real.cos α ^ (2 * (V l - 2 * p)) : ℝ) : ℂ) := by
        rw [MeasureTheory.ae_iff]
        refine MeasureTheory.measure_mono_null (fun α hα => ?_) ((Set.to_countable ({0, Real.pi / 2} : Set ℝ)).measure_zero _)
        simp only [Set.mem_setOf_eq, Classical.not_imp] at hα
        have hmem := Set.uIoc_subset_uIcc hα.1
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
        by_contra hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        exact hα.2 (hα_eq α ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), lt_of_le_of_ne hmem.2 hne.2⟩)
      rw [intervalIntegral.integral_congr_ae hae]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hreal_int]
      push_cast; ring
    rw [hI]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hV : ((V l - 2 * p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (V l - 2 * p)
    push_cast at hV ⊢; field_simp [hpi, hV]
  · rw [projS_supp hp ψ A hA, hsupp A hA]



/-! ### `S_+ (projS l p ψ) = 0` via Hopf-coordinate integration by parts -/

lemma hasDerivAt_su2_alpha (α β γ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun a => su2 a β γ i j)
      ((!![-(Real.sin α : ℂ) * Complex.exp (Complex.I * β),
           -(Real.cos α : ℂ) * Complex.exp (-Complex.I * γ);
           (Real.cos α : ℂ) * Complex.exp (Complex.I * γ),
           -(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)]) i j) α := by
  fin_cases i <;> fin_cases j <;> simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · simpa using (((Real.hasDerivAt_cos α).ofReal_comp).mul_const _)
  · simpa using (((Real.hasDerivAt_sin α).ofReal_comp).neg.mul_const _)
  · simpa using (((Real.hasDerivAt_sin α).ofReal_comp).mul_const _)
  · simpa using (((Real.hasDerivAt_cos α).ofReal_comp).mul_const _)

lemma hasDerivAt_su2_beta (α β γ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun b => su2 α b γ i j)
      ((!![Complex.I * (Real.cos α : ℂ) * Complex.exp (Complex.I * β), 0;
           0, -Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)]) i j) β := by
  fin_cases i <;> fin_cases j <;> simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact ((hasDerivAt_cexp_const_mul Complex.I β).const_mul (Real.cos α : ℂ)).congr_deriv (by ring)
  · exact hasDerivAt_const β _
  · exact hasDerivAt_const β _
  · exact ((hasDerivAt_cexp_const_mul (-Complex.I) β).const_mul (Real.cos α : ℂ)).congr_deriv (by ring)

lemma hasDerivAt_su2_gamma (α β γ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun g => su2 α β g i j)
      ((!![0, Complex.I * (Real.sin α : ℂ) * Complex.exp (-Complex.I * γ);
           Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * γ), 0]) i j) γ := by
  fin_cases i <;> fin_cases j <;> simp only [su2, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact hasDerivAt_const γ _
  · exact ((hasDerivAt_cexp_const_mul (-Complex.I) γ).const_mul (-(Real.sin α : ℂ))).congr_deriv (by ring)
  · exact ((hasDerivAt_cexp_const_mul Complex.I γ).const_mul (Real.sin α : ℂ)).congr_deriv (by ring)
  · exact hasDerivAt_const γ _

noncomputable def Eplus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

noncomputable def actSiteEplus {l : ℕ} (x : X l) (φ : State l) : State l :=
  fun A => if x ∈ A then 0 else φ (insert x A)

lemma actSiteEplus_actAll {l : ℕ} (x : X l) (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State l) (A : Finset (X l)) :
    actSiteEplus x (actAll g ψ) A =
      ∑ B : Finset (X l),
        ((Eplus * g) (ind A x) (ind B x) * ∏ y ∈ Finset.univ.erase x, g (ind A y) (ind B y)) * ψ B := by
  unfold actSiteEplus actAll
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; intro B _
    have : (Eplus * g) (ind A x) (ind B x) = 0 := by
      simp [ind, hxA, Eplus, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, zero_mul, zero_mul]
  · simp only [hxA, ↓reduceIte]
    calc ∑ B : Finset (X l), (∏ y : X l, g (ind (insert x A) y) (ind B y)) * ψ B
        = ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => x ∈ B),
            (g 1 1 * ∏ y ∈ Finset.univ.erase x, g (ind A y) (ind B y)) * ψ B +
          ∑ B ∈ Finset.univ.filter (fun B : Finset (X l) => x ∉ B),
            (g 1 0 * ∏ y ∈ Finset.univ.erase x, g (ind A y) (ind B y)) * ψ B := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset (X l) => x ∈ B)]
            apply congrArg₂ (· + ·)
            · apply Finset.sum_congr rfl; intro B hB; congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
              apply congrArg₂ (· * ·)
              · simp [ind, (Finset.mem_filter.mp hB).2]
              · apply Finset.prod_congr rfl; intro y hy
                simp [ind, (Finset.mem_erase.mp hy).1]
            · apply Finset.sum_congr rfl; intro B hB; congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
              apply congrArg₂ (· * ·)
              · simp [ind, (Finset.mem_filter.mp hB).2]
              · apply Finset.prod_congr rfl; intro y hy
                simp [ind, (Finset.mem_erase.mp hy).1]
      _ = ∑ B : Finset (X l),
            ((Eplus * g) (ind A x) (ind B x) * ∏ y ∈ Finset.univ.erase x, g (ind A y) (ind B y)) * ψ B := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset (X l) => x ∈ B)]
            apply congrArg₂ (· + ·)
            · apply Finset.sum_congr rfl; intro B hB; congr 2
              have hxB := (Finset.mem_filter.mp hB).2
              simp [ind, hxA, hxB, Eplus, Matrix.mul_apply, Fin.sum_univ_two]
            · apply Finset.sum_congr rfl; intro B hB; congr 2
              have hxB := (Finset.mem_filter.mp hB).2
              simp [ind, hxA, hxB, Eplus, Matrix.mul_apply, Fin.sum_univ_two]

lemma hasDerivAt_actAll {l : ℕ} (g : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (g' : Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) (hd : ∀ i j, HasDerivAt (fun s => g s i j) (g' i j) t)
    (ψ : State l) (A : Finset (X l)) :
    HasDerivAt (fun s => actAll (g s) ψ A)
      (∑ B : Finset (X l),
        (∑ x : X l, g' (ind A x) (ind B x) * ∏ y ∈ Finset.univ.erase x, g t (ind A y) (ind B y)) * ψ B) t := by
  unfold actAll
  refine HasDerivAt.fun_sum fun B _ => ?_
  have hp := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun x s => g s (ind A x) (ind B x))
    (f' := fun x => g' (ind A x) (ind B x))
    (fun x _ => hd (ind A x) (ind B x))
  exact ((hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp only [Finset.prod_apply])).mul_const (ψ B)).congr_deriv (by
    apply congrArg (· * ψ B); apply Finset.sum_congr rfl; intro x _; simp only [smul_eq_mul]; exact mul_comm _ _)

lemma projS_ker {l q : ℕ} (hq : 2 * (q + 1) ≤ V l) (ψ : State l) (C : Finset (X l)) (hC : C.card = q) :
    ∑ x ∈ Cᶜ, projS l (q + 1) ψ (insert x C) = 0 := by
  set S2 : ℕ := V l - 2 * (q + 1)
  let G : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    (star (su2 α β γ 0 0)) ^ S2 * actAll (su2 α β γ) ψ C
  let Fa : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    -(Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * (γ - β))
  let Fb : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    -Complex.I * (Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))
  let Fg : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    -Complex.I * (Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))
  have hsu_lin : ∀ α β γ : ℝ, ∀ i j : Fin 2,
      Fa α β γ * (!![-(Real.sin α : ℂ) * Complex.exp (Complex.I * β),
           -(Real.cos α : ℂ) * Complex.exp (-Complex.I * γ);
           (Real.cos α : ℂ) * Complex.exp (Complex.I * γ),
           -(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)] i j) +
      Fb α β γ * (!![Complex.I * (Real.cos α : ℂ) * Complex.exp (Complex.I * β), 0;
           0, -Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)] i j) +
      Fg α β γ * (!![0, Complex.I * (Real.sin α : ℂ) * Complex.exp (-Complex.I * γ);
           Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * γ), 0] i j) =
      (Real.sin (2 * α) : ℂ) * (Eplus * su2 α β γ) i j := by
    intro α β γ i j
    have he1 : Complex.exp (Complex.I * (γ - β)) * Complex.exp (Complex.I * β) = Complex.exp (Complex.I * γ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (Complex.I * (γ - β)) * Complex.exp (-Complex.I * γ) = Complex.exp (-Complex.I * β) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he3 : Complex.exp (Complex.I * (γ - β)) * Complex.exp (Complex.I * γ) =
        Complex.exp (Complex.I * (γ - β)) * Complex.exp (Complex.I * γ) := rfl
    have hsin2 : (Real.sin (2 * α) : ℂ) = 2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
      exact_mod_cast Real.sin_two_mul α
    fin_cases i <;> fin_cases j <;>
      simp only [Fa, Fb, Fg, Eplus, su2, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hsin2, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    · have he1' : Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (Complex.I * β) = Complex.exp (Complex.I * γ) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_sub]
      have hl : (-(Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (-(Real.sin α : ℂ) * Complex.exp (Complex.I * β)) +
          (-Complex.I * (Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (Complex.I * (Real.cos α : ℂ) * Complex.exp (Complex.I * β)) =
          ((1 - Complex.I ^ 2) * (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ)) *
            (Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (Complex.I * β)) := by ring
      rw [hl, Complex.I_sq, he1']; ring
    · have he2' : Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (-Complex.I * γ) = Complex.exp (-Complex.I * β) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_sub]
      have hl : (-(Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (-(Real.cos α : ℂ) * Complex.exp (-Complex.I * γ)) +
          (-Complex.I * (Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (Complex.I * (Real.sin α : ℂ) * Complex.exp (-Complex.I * γ)) =
          ((1 - Complex.I ^ 2) * (Real.sin α : ℂ) * (Real.cos α : ℂ) ^ 2) *
            (Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (-Complex.I * γ)) := by ring
      rw [hl, Complex.I_sq, he2']; ring
    · rw [mul_sub]
      have hl : (-(Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * γ - Complex.I * β)) *
            ((Real.cos α : ℂ) * Complex.exp (Complex.I * γ)) +
          (-Complex.I * (Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * γ)) =
          (-(1 + Complex.I ^ 2) * (Real.sin α : ℂ) * (Real.cos α : ℂ) ^ 2) *
            (Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (Complex.I * γ)) := by ring
      rw [hl, Complex.I_sq]; ring
    · rw [mul_sub]
      have hl : (-(Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (-(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)) +
          (-Complex.I * (Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * γ - Complex.I * β)) *
            (-Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)) =
          ((1 + Complex.I ^ 2) * (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ)) *
            (Complex.exp (Complex.I * γ - Complex.I * β) * Complex.exp (-Complex.I * β)) := by ring
      rw [hl, Complex.I_sq]; ring
  -- Pointwise identity: ∂_α(Fa*G) + ∂_β(Fb*G) + ∂_γ(Fg*G) = sin(2α) * (a*)^{S2} * ∑_{x ∉ C} actAll u ψ (insert x C)
  have hdiv_zero : ∀ α β γ : ℝ,
      (-(Real.cos α ^ 2 - Real.sin α ^ 2 : ℂ) * Complex.exp (Complex.I * (γ - β))) +
      (-(Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) +
      ((Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) = 0 := by
    intro α β γ; ring
  have ha_zero : ∀ α β γ : ℝ,
      Fa α β γ * (-(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)) +
      Fb α β γ * (-Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)) = 0 := by
    intro α β γ; simp only [Fa, Fb]
    linear_combination (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ) * Complex.exp (Complex.I * (γ - β)) * Complex.exp (-Complex.I * β) * (by simp [Complex.I_sq] : Complex.I ^ 2 + 1 = 0)
  -- Explicit continuous derivatives Da, Db, Dg
  let ga' : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun α β γ =>
    !![-(Real.sin α : ℂ) * Complex.exp (Complex.I * β),
       -(Real.cos α : ℂ) * Complex.exp (-Complex.I * γ);
       (Real.cos α : ℂ) * Complex.exp (Complex.I * γ),
       -(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)]
  let gb' : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun α β _ =>
    !![Complex.I * (Real.cos α : ℂ) * Complex.exp (Complex.I * β), 0;
       0, -Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)]
  let gg' : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun α _ γ =>
    !![0, Complex.I * (Real.sin α : ℂ) * Complex.exp (-Complex.I * γ);
       Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * γ), 0]
  let dAct : (ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) → ℝ → ℝ → ℝ → ℂ := fun M α β γ =>
    ∑ B : Finset (X l),
      (∑ x : X l, M α β γ (ind C x) (ind B x) *
        ∏ y ∈ Finset.univ.erase x, su2 α β γ (ind C y) (ind B y)) * ψ B
  let Da : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    (-(Real.cos α ^ 2 - Real.sin α ^ 2 : ℂ) * Complex.exp (Complex.I * (γ - β))) * G α β γ +
    Fa α β γ * ((S2 : ℂ) * (star (su2 α β γ 0 0)) ^ (S2 - 1) * (-(Real.sin α : ℂ) * Complex.exp (-Complex.I * β)) * actAll (su2 α β γ) ψ C +
      (star (su2 α β γ 0 0)) ^ S2 * dAct ga' α β γ)
  let Db : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    (-(Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) * G α β γ +
    Fb α β γ * ((S2 : ℂ) * (star (su2 α β γ 0 0)) ^ (S2 - 1) * (-Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)) * actAll (su2 α β γ) ψ C +
      (star (su2 α β γ 0 0)) ^ S2 * dAct gb' α β γ)
  let Dg : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    ((Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) * G α β γ +
    Fg α β γ * ((star (su2 α β γ 0 0)) ^ S2 * dAct gg' α β γ)
  have hDa_hd : ∀ α β γ, HasDerivAt (fun a => Fa a β γ * G a β γ) (Da α β γ) α := by
    intro α β γ
    have hFa_d : HasDerivAt (fun a => Fa a β γ)
        (-(Real.cos α ^ 2 - Real.sin α ^ 2 : ℂ) * Complex.exp (Complex.I * (γ - β))) α := by
      have hsc : HasDerivAt (fun a => -(Real.sin a : ℂ) * (Real.cos a : ℂ))
          (-((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2)) α :=
        (((Real.hasDerivAt_sin α).ofReal_comp).fun_neg.fun_mul
          ((Real.hasDerivAt_cos α).ofReal_comp)).congr_deriv (by simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg]; ring)
      simpa [Fa] using hsc.mul_const _
    have ha_eq : ∀ a : ℝ, star (su2 a β γ 0 0) = (Real.cos a : ℂ) * Complex.exp (-Complex.I * β) := fun a => by
      simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', Complex.star_def,
        ← Complex.ofReal_cos, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul, mul_comm]
    have ha_da : HasDerivAt (fun a => (star (su2 a β γ 0 0)) ^ S2)
        ((S2 : ℂ) * (star (su2 α β γ 0 0)) ^ (S2 - 1) * (-(Real.sin α : ℂ) * Complex.exp (-Complex.I * β))) α := by
      have h1 := ((Real.hasDerivAt_cos α).ofReal_comp).mul_const (Complex.exp (-Complex.I * β))
      have h2 := (h1.fun_pow S2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => by
        show (star (su2 a β γ 0 0)) ^ S2 = ((Real.cos a : ℂ) * Complex.exp (-Complex.I * β)) ^ S2
        rw [ha_eq a])
      exact h2.congr_deriv (by rw [ha_eq α]; push_cast; ring)
    have hact_da := hasDerivAt_actAll (fun a => su2 a β γ) (ga' α β γ) α (hasDerivAt_su2_alpha α β γ) ψ C
    exact hFa_d.fun_mul (ha_da.fun_mul hact_da)
  have hDb_hd : ∀ α β γ, HasDerivAt (fun b => Fb α b γ * G α b γ) (Db α β γ) β := by
    intro α β γ
    have hFb_d : HasDerivAt (fun b => Fb α b γ)
        (-(Real.sin α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) β := by
      have h1 : HasDerivAt (fun b : ℝ => Complex.I * ((γ : ℂ) - (b : ℂ))) (-Complex.I) β :=
        (((hasDerivAt_const β (γ : ℂ)).fun_sub (hasDerivAt_id β).ofReal_comp).const_mul Complex.I).congr_deriv (by simp)
      have h2 := ((Complex.hasDerivAt_exp _).comp β h1).const_mul (-Complex.I * (Real.sin α : ℂ) ^ 2)
      convert h2 using 1; dsimp [Fb]; ring_nf; rw [Complex.I_sq]; ring
    have ha_eq : ∀ b : ℝ, star (su2 α b γ 0 0) = (Real.cos α : ℂ) * Complex.exp (-Complex.I * b) := fun b => by
      simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', Complex.star_def,
        ← Complex.ofReal_cos, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul, mul_comm]
    have ha_db : HasDerivAt (fun b => (star (su2 α b γ 0 0)) ^ S2)
        ((S2 : ℂ) * (star (su2 α β γ 0 0)) ^ (S2 - 1) * (-Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β))) β := by
      have h1 : HasDerivAt (fun b : ℝ => (Real.cos α : ℂ) * Complex.exp (-Complex.I * b))
          (-Complex.I * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β)) β :=
        ((hasDerivAt_cexp_const_mul (-Complex.I) β).const_mul (Real.cos α : ℂ)).congr_deriv (by ring)
      have h2 := (h1.fun_pow S2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => by
        show (star (su2 α b γ 0 0)) ^ S2 = ((Real.cos α : ℂ) * Complex.exp (-Complex.I * b)) ^ S2
        rw [ha_eq b])
      exact h2.congr_deriv (by rw [ha_eq β])
    have hact_db := hasDerivAt_actAll (fun b => su2 α b γ) (gb' α β γ) β (hasDerivAt_su2_beta α β γ) ψ C
    exact hFb_d.fun_mul (ha_db.fun_mul hact_db)
  have hDg_hd : ∀ α β γ, HasDerivAt (fun g => Fg α β g * G α β g) (Dg α β γ) γ := by
    intro α β γ
    have hFg_d : HasDerivAt (fun g => Fg α β g)
        ((Real.cos α : ℂ) ^ 2 * Complex.exp (Complex.I * (γ - β))) γ := by
      have h1 : HasDerivAt (fun g : ℝ => Complex.I * ((g : ℂ) - (β : ℂ))) Complex.I γ :=
        (((hasDerivAt_id γ).ofReal_comp.fun_sub (hasDerivAt_const γ (β : ℂ))).const_mul Complex.I).congr_deriv (by simp)
      have h2 := ((Complex.hasDerivAt_exp _).comp γ h1).const_mul (-Complex.I * (Real.cos α : ℂ) ^ 2)
      convert h2 using 1; dsimp [Fg]; ring_nf; rw [Complex.I_sq]; ring
    have ha_eq : ∀ g : ℝ, star (su2 α β g 0 0) = (Real.cos α : ℂ) * Complex.exp (-Complex.I * β) := fun g => by
      simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', Complex.star_def,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul, mul_comm]
    have ha_const : HasDerivAt (fun g => (star (su2 α β g 0 0)) ^ S2) 0 γ := by
      simp_rw [ha_eq]; exact hasDerivAt_const γ _
    have hact_dg := hasDerivAt_actAll (fun g => su2 α β g) (gg' α β γ) γ (hasDerivAt_su2_gamma α β γ) ψ C
    exact (hFg_d.fun_mul (ha_const.fun_mul hact_dg)).congr_deriv (by dsimp only [Dg, G]; ring)
  have hderiv_id : ∀ α β γ : ℝ,
      Da α β γ + Db α β γ + Dg α β γ =
        (Real.sin (2 * α) : ℂ) * (star (su2 α β γ 0 0)) ^ S2 *
          ∑ x ∈ Cᶜ, actAll (su2 α β γ) ψ (insert x C) := by
    intro α β γ
    have hact_comb :
        Fa α β γ * dAct ga' α β γ + Fb α β γ * dAct gb' α β γ + Fg α β γ * dAct gg' α β γ =
        (Real.sin (2 * α) : ℂ) * ∑ x ∈ Cᶜ, actAll (su2 α β γ) ψ (insert x C) := by
      simp only [dAct, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      conv_rhs => arg 2; rw [show (∑ x ∈ Cᶜ, actAll (su2 α β γ) ψ (insert x C)) =
          ∑ x : X l, actSiteEplus x (actAll (su2 α β γ) ψ) C by
        unfold actSiteEplus
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)]
      simp_rw [actSiteEplus_actAll]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro B _
      have hl_eq :
          Fa α β γ * ((∑ x : X l, ga' α β γ (ind C x) (ind B x) * ∏ y ∈ Finset.univ.erase x, su2 α β γ (ind C y) (ind B y)) * ψ B) +
          Fb α β γ * ((∑ x : X l, gb' α β γ (ind C x) (ind B x) * ∏ y ∈ Finset.univ.erase x, su2 α β γ (ind C y) (ind B y)) * ψ B) +
          Fg α β γ * ((∑ x : X l, gg' α β γ (ind C x) (ind B x) * ∏ y ∈ Finset.univ.erase x, su2 α β γ (ind C y) (ind B y)) * ψ B) =
          (∑ x : X l, (Fa α β γ * ga' α β γ (ind C x) (ind B x) + Fb α β γ * gb' α β γ (ind C x) (ind B x) + Fg α β γ * gg' α β γ (ind C x) (ind B x)) *
            ∏ y ∈ Finset.univ.erase x, su2 α β γ (ind C y) (ind B y)) * ψ B := by
        simp_rw [← mul_assoc]
        rw [← add_mul, ← add_mul]; apply congrArg (· * ψ B)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hl_eq, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [hsu_lin α β γ (ind C x) (ind B x)]; ring
    dsimp only [Da, Db, Dg]
    linear_combination (hdiv_zero α β γ) * G α β γ +
      (S2 : ℂ) * (star (su2 α β γ 0 0)) ^ (S2 - 1) * actAll (su2 α β γ) ψ C * (ha_zero α β γ) +
      (star (su2 α β γ 0 0)) ^ S2 * hact_comb
  have hG_cont : Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) :=
    ((cont_su2_entry 0 0).star.pow S2).mul (cont_actAll_su2 ψ C)
  have hga_cont : ∀ i j : Fin 2, Continuous (fun q : ℝ × ℝ × ℝ => ga' q.1 q.2.1 q.2.2 i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [ga', Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hgb_cont : ∀ i j : Fin 2, Continuous (fun q : ℝ × ℝ × ℝ => gb' q.1 q.2.1 q.2.2 i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [gb', Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hgg_cont : ∀ i j : Fin 2, Continuous (fun q : ℝ × ℝ × ℝ => gg' q.1 q.2.1 q.2.2 i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [gg', Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hFa_cont : Continuous (fun q : ℝ × ℝ × ℝ => Fa q.1 q.2.1 q.2.2) := by dsimp [Fa]; fun_prop
  have hFb_cont : Continuous (fun q : ℝ × ℝ × ℝ => Fb q.1 q.2.1 q.2.2) := by dsimp [Fb]; fun_prop
  have hFg_cont : Continuous (fun q : ℝ × ℝ × ℝ => Fg q.1 q.2.1 q.2.2) := by dsimp [Fg]; fun_prop
  have hDa_cont : Continuous (fun q : ℝ × ℝ × ℝ => Da q.1 q.2.1 q.2.2) :=
    ((by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ =>
        -((Real.cos q.1 : ℂ) ^ 2 - (Real.sin q.1 : ℂ) ^ 2) * Complex.exp (Complex.I * (q.2.2 - q.2.1)))).mul hG_cont).add
      (hFa_cont.mul (((continuous_const.mul ((cont_su2_entry 0 0).star.pow (S2 - 1))).mul
        (by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ => -(Real.sin q.1 : ℂ) * Complex.exp (-Complex.I * q.2.1)))).mul
        (cont_actAll_su2 ψ C) |>.add (((cont_su2_entry 0 0).star.pow S2).mul (cont_dAct_su2 ga' hga_cont ψ C))))
  have hDb_cont : Continuous (fun q : ℝ × ℝ × ℝ => Db q.1 q.2.1 q.2.2) :=
    ((by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ =>
        -(Real.sin q.1 : ℂ) ^ 2 * Complex.exp (Complex.I * (q.2.2 - q.2.1)))).mul hG_cont).add
      (hFb_cont.mul (((continuous_const.mul ((cont_su2_entry 0 0).star.pow (S2 - 1))).mul
        (by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ => -Complex.I * (Real.cos q.1 : ℂ) * Complex.exp (-Complex.I * q.2.1)))).mul
        (cont_actAll_su2 ψ C) |>.add (((cont_su2_entry 0 0).star.pow S2).mul (cont_dAct_su2 gb' hgb_cont ψ C))))
  have hDg_cont : Continuous (fun q : ℝ × ℝ × ℝ => Dg q.1 q.2.1 q.2.2) :=
    ((by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ =>
        (Real.cos q.1 : ℂ) ^ 2 * Complex.exp (Complex.I * (q.2.2 - q.2.1)))).mul hG_cont).add
      (hFg_cont.mul (((cont_su2_entry 0 0).star.pow S2).mul (cont_dAct_su2 gg' hgg_cont ψ C)))
  have hDa_0 : (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), Da α β γ) = 0 := by
    have hsw1 := swap_int_rect (fun α β => ∫ γ in (0 : ℝ)..(2 * Real.pi), Da α β γ)
      0 (Real.pi / 2) 0 (2 * Real.pi) (by positivity) (by positivity) (cont_int_last Da hDa_cont 0 (2 * Real.pi))
    have hinner0 : ∀ β : ℝ, (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), Da α β γ) = 0 := by
      intro β
      have hDa_b : Continuous (fun q : ℝ × ℝ => Da q.1 β q.2) :=
        Continuous.comp (g := fun q : ℝ × ℝ × ℝ => Da q.1 q.2.1 q.2.2)
          (f := fun q : ℝ × ℝ => (q.1, β, q.2)) hDa_cont
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      rw [swap_int_rect (fun α γ => Da α β γ) 0 (Real.pi / 2) 0 (2 * Real.pi) (by positivity) (by positivity) hDa_b]
      have h0 : ∀ γ : ℝ, ∫ α in (0 : ℝ)..(Real.pi / 2), Da α β γ = 0 := by
        intro γ
        have hc : Continuous (fun α : ℝ => Da α β γ) :=
          Continuous.comp (g := fun q : ℝ × ℝ × ℝ => Da q.1 q.2.1 q.2.2)
            (f := fun α : ℝ => (α, β, γ)) hDa_cont
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hDa_hd α β γ) (hc.intervalIntegrable _ _)]
        simp [Fa, Real.sin_zero, Real.cos_pi_div_two]
      simp_rw [h0, intervalIntegral.integral_zero]
    rw [hsw1]
    exact (intervalIntegral.integral_congr fun β _ => hinner0 β).trans intervalIntegral.integral_zero
  have hDb_0 : (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), Db α β γ) = 0 := by
    have h0a : ∀ α : ℝ, (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), Db α β γ) = 0 := by
      intro α
      have hDb_a : Continuous (fun q : ℝ × ℝ => Db α q.1 q.2) :=
        Continuous.comp (g := fun q : ℝ × ℝ × ℝ => Db q.1 q.2.1 q.2.2)
          (f := fun q : ℝ × ℝ => (α, q.1, q.2)) hDb_cont
          (continuous_const.prodMk continuous_id)
      have hsw := swap_int_rect (fun β γ => Db α β γ) 0 (2 * Real.pi) 0 (2 * Real.pi) (by positivity) (by positivity) hDb_a
      rw [hsw]
      have hinner : ∀ γ : ℝ, ∫ β in (0 : ℝ)..(2 * Real.pi), Db α β γ = 0 := by
        intro γ
        have hc : Continuous (fun β : ℝ => Db α β γ) :=
          Continuous.comp (g := fun q : ℝ × ℝ × ℝ => Db q.1 q.2.1 q.2.2)
            (f := fun β : ℝ => (α, β, γ)) hDb_cont
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ => hDb_hd α β γ) (hc.intervalIntegrable _ _)]
        have hper : Fb α (2 * Real.pi) γ * G α (2 * Real.pi) γ = Fb α 0 γ * G α 0 γ := by
          have hG : G α (2 * Real.pi) γ = G α 0 γ := by
            dsimp only [G]; rw [show su2 α (2 * Real.pi) γ = su2 α 0 γ by simpa using su2_periodic_beta α 0 γ]
          have hF : Fb α (2 * Real.pi) γ = Fb α 0 γ := by
            dsimp only [Fb]; apply congrArg (-Complex.I * (Real.sin α : ℂ) ^ 2 * ·)
            rw [show Complex.I * ((γ : ℂ) - ((2 * Real.pi : ℝ) : ℂ)) =
              Complex.I * ((γ : ℂ) - ((0 : ℝ) : ℂ)) - 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
          rw [hF, hG]
        rw [hper, sub_self]
      simp_rw [hinner, intervalIntegral.integral_zero]
    simp_rw [h0a, intervalIntegral.integral_zero]
  have hDg_0 : (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), Dg α β γ) = 0 := by
    have h0 : ∀ α β : ℝ, ∫ γ in (0 : ℝ)..(2 * Real.pi), Dg α β γ = 0 := by
      intro α β
      have hc : Continuous (fun γ : ℝ => Dg α β γ) :=
        Continuous.comp (g := fun q : ℝ × ℝ × ℝ => Dg q.1 q.2.1 q.2.2)
          (f := fun γ : ℝ => (α, β, γ)) hDg_cont
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun γ _ => hDg_hd α β γ) (hc.intervalIntegrable _ _)]
      have hper : Fg α β (2 * Real.pi) * G α β (2 * Real.pi) = Fg α β 0 * G α β 0 := by
        have hG : G α β (2 * Real.pi) = G α β 0 := by
          dsimp only [G]; rw [show su2 α β (2 * Real.pi) = su2 α β 0 by simpa using su2_periodic_gamma α β 0]
        have hF : Fg α β (2 * Real.pi) = Fg α β 0 := by
          dsimp only [Fg]; apply congrArg (-Complex.I * (Real.cos α : ℂ) ^ 2 * ·)
          rw [show Complex.I * (((2 * Real.pi : ℝ) : ℂ) - (β : ℂ)) =
            Complex.I * (((0 : ℝ) : ℂ) - (β : ℂ)) + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hF, hG]
      rw [hper, sub_self]
    simp_rw [h0, intervalIntegral.integral_zero]
  -- Combine via linearity of hopfInt!
  have hsum0 : (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      (Da α β γ + Db α β γ + Dg α β γ)) = 0 := by
    rw [hopf_box_add (fun α β γ => Da α β γ + Db α β γ) Dg (hDa_cont.add hDb_cont) hDg_cont,
        hopf_box_add Da Db hDa_cont hDb_cont, hDa_0, hDb_0, hDg_0, add_zero, add_zero]
  simp_rw [hderiv_id] at hsum0
  have hprod_c : ∀ x : X l, Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ S2 * actAll (su2 q.1 q.2.1 q.2.2) ψ (insert x C)) :=
    fun x => ((cont_su2_entry 0 0).star.pow S2).mul (cont_actAll_su2 ψ (insert x C))
  have hsum_eq : ∑ x ∈ Cᶜ, projS l (q + 1) ψ (insert x C) =
      ((V l - 2 * (q + 1) + 1 : ℕ) : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
        ∑ x ∈ Cᶜ, ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
          ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
            (star (su2 α β γ 0 0)) ^ S2 * actAll (su2 α β γ) ψ (insert x C)) := by
    unfold projS hopfInt; rw [Finset.mul_sum, Finset.mul_sum]
  rw [hsum_eq, hopf_raw_sum_pull Cᶜ _ (fun x _ => hprod_c x)]
  have hpull_eq : (∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin (2 * α) : ℂ) * ∑ x ∈ Cᶜ, (star (su2 α β γ 0 0)) ^ S2 * actAll (su2 α β γ) ψ (insert x C)) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin (2 * α) : ℂ) * (star (su2 α β γ 0 0)) ^ S2 * ∑ x ∈ Cᶜ, actAll (su2 α β γ) ψ (insert x C) := by
    apply intervalIntegral.integral_congr; intro α _; dsimp only
    apply intervalIntegral.integral_congr; intro β _; dsimp only
    apply intervalIntegral.integral_congr; intro γ _; dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hpull_eq, hsum0, mul_zero, mul_zero]

/-! ### Case 2 upper bound: `(l + 3) ^ 11 < p ^ 4` and `2 * p ≤ V l` -/

lemma abs_arctan_sub_self_le (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 / 3 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.arctan t ∧ t - Real.arctan t ≤ t ^ 3 / 3 := by
    intro t ht
    constructor
    · have hmono : MonotoneOn (fun x => x - Real.arctan x) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ((differentiable_id.sub Real.differentiable_arctan).differentiableOn) ?_
        intro x _
        have hd : HasDerivAt (fun x => x - Real.arctan x) (1 - (1 + x ^ 2)⁻¹) x := by
          exact ((hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x)).congr_deriv (by simp [one_div])
        rw [hd.deriv]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        linarith
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      simpa using this
    · have hmono : MonotoneOn (fun x => x ^ 3 / 3 - (x - Real.arctan x)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ((((differentiable_id.pow 3).div_const 3).sub (differentiable_id.sub Real.differentiable_arctan)).differentiableOn) ?_
        intro x _
        have hd : HasDerivAt (fun x => x ^ 3 / 3 - (x - Real.arctan x)) (x ^ 2 - (1 - (1 + x ^ 2)⁻¹)) x := by
          have h1 := ((hasDerivAt_pow 3 x).div_const 3).fun_sub ((hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x))
          exact h1.congr_deriv (by norm_num)
        rw [hd.deriv]
        have hpos' : 0 < 1 + x ^ 2 := by positivity
        have hx2 : 1 + x ^ 2 ≠ 0 := hpos'.ne'
        field_simp [hx2]; nlinarith [sq_nonneg x]
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.arctan_zero, sub_zero] at this
      linarith
  by_cases hu : 0 ≤ u
  · rcases hpos u hu with ⟨h1, h2⟩
    rw [abs_of_nonneg hu, abs_le]; constructor <;> linarith
  · push_neg at hu
    rcases hpos (-u) (by linarith) with ⟨h1, h2⟩
    rw [Real.arctan_neg] at h1 h2
    rw [abs_of_neg hu, abs_le]; constructor <;> linarith

lemma complex_eq_norm_mul_exp_arctan (x y : ℝ) (hx : 0 < x) :
    (x : ℂ) + Complex.I * (y : ℂ) =
      (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) * Complex.exp (Complex.I * (Real.arctan (y / x) : ℂ)) := by
  have hcos : Real.cos (Real.arctan (y / x)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Real.cos_arctan, show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp
  have hsin : Real.sin (Real.arctan (y / x)) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Real.sin_arctan, show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [show Complex.I * (Real.arctan (y / x) : ℂ) = ((Real.arctan (y / x) : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; field_simp [show (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) ≠ 0 by exact_mod_cast hr.ne']

lemma sum_sin_zmod_zero (l : ℕ) (γ : ℝ) :
    ∑ k : ZMod (l + 3), Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l) = 0 := by
  have hsum : ∑ k : ZMod (l + 3), Complex.exp (Complex.I * ((γ - 2 * Real.pi * (k.val : ℝ) / R l) : ℝ)) = 0 := by
    rw [show (fun k : ZMod (l + 3) => Complex.exp (Complex.I * ((γ - 2 * Real.pi * (k.val : ℝ) / R l) : ℝ))) =
        (fun k : ZMod (l + 3) => Complex.exp (Complex.I * γ) * (Complex.exp (-2 * Real.pi * Complex.I / R l)) ^ k.val) by
      funext k; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring]
    rw [← Finset.mul_sum]
    set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I / R l)
    have hω_ne : ω ≠ 1 := by
      intro h; rw [Complex.exp_eq_one_iff] at h; rcases h with ⟨n, hn⟩
      rw [show (-2 * Real.pi * Complex.I / R l : ℂ) = ((-2 * Real.pi / R l : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
      have him := congr_arg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_im, Complex.intCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
      have h1 : -(1 : ℝ) / R l = (n : ℝ) := by
        have hpi := Real.pi_pos; have hR := R_pos l; field_simp at him ⊢; nlinarith
      have hR := R_ge_three l
      have hlt1 : -1 < -(1 : ℝ) / R l := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hlt2 : -(1 : ℝ) / R l < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
      have hn1 : (-1 : ℤ) < n := by exact_mod_cast (h1 ▸ hlt1)
      have hn2 : n < (0 : ℤ) := by exact_mod_cast (h1 ▸ hlt2)
      omega
    have hpow : ω ^ (l + 3) = 1 := by
      rw [← Complex.exp_nat_mul, show ((l + 3 : ℕ) : ℂ) * (-2 * Real.pi * Complex.I / R l) = -(2 * Real.pi * Complex.I) by
        unfold R; push_cast; have : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + 2)
        field_simp [this]]
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have hgeom : ∑ k : ZMod (l + 3), ω ^ k.val = ∑ j ∈ Finset.range (l + 3), ω ^ j :=
      Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
        (fun _ _ _ _ h => ZMod.val_injective _ h)
        (fun j hj => ⟨(j : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [hgeom, geom_sum_eq hω_ne, hpow, sub_self, zero_div, mul_zero]
  have him := congr_arg Complex.im hsum
  simp only [Complex.im_sum, Complex.zero_im] at him
  convert him using 1; apply Finset.sum_congr rfl; intro k _
  rw [show Complex.I * ((γ - 2 * Real.pi * (k.val : ℝ) / R l : ℝ) : ℂ) =
      ((γ - 2 * Real.pi * (k.val : ℝ) / R l : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

lemma sum_sin_sq_zmod (l : ℕ) (γ : ℝ) :
    ∑ k : ZMod (l + 3), (Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 = R l / 2 := by
  have hcos : ∑ k : ZMod (l + 3), Real.cos (2 * γ - 4 * Real.pi * (k.val : ℝ) / R l) = 0 := by
    have hsum : ∑ k : ZMod (l + 3), Complex.exp (Complex.I * ((2 * γ - 4 * Real.pi * (k.val : ℝ) / R l) : ℝ)) = 0 := by
      rw [show (fun k : ZMod (l + 3) => Complex.exp (Complex.I * ((2 * γ - 4 * Real.pi * (k.val : ℝ) / R l) : ℝ))) =
          (fun k : ZMod (l + 3) => Complex.exp (Complex.I * (2 * γ)) * (Complex.exp (-4 * Real.pi * Complex.I / R l)) ^ k.val) by
        funext k; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring]
      rw [← Finset.mul_sum]
      set ω : ℂ := Complex.exp (-4 * Real.pi * Complex.I / R l)
      have hω_ne : ω ≠ 1 := by
        intro h; rw [Complex.exp_eq_one_iff] at h; rcases h with ⟨n, hn⟩
        rw [show (-4 * Real.pi * Complex.I / R l : ℂ) = ((-4 * Real.pi / R l : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
        have him := congr_arg Complex.im hn
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_im, Complex.intCast_re,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : -(2 : ℝ) / R l = (n : ℝ) := by
          have hpi := Real.pi_pos; have hR := R_pos l; field_simp at him ⊢; nlinarith
        have hR := R_ge_three l
        have hlt1 : -1 < -(2 : ℝ) / R l := by rw [lt_div_iff₀ (by linarith)]; linarith
        have hlt2 : -(2 : ℝ) / R l < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
        have hn1 : (-1 : ℤ) < n := by exact_mod_cast (h1 ▸ hlt1)
        have hn2 : n < (0 : ℤ) := by exact_mod_cast (h1 ▸ hlt2)
        omega
      have hpow : ω ^ (l + 3) = 1 := by
        rw [← Complex.exp_nat_mul, show ((l + 3 : ℕ) : ℂ) * (-4 * Real.pi * Complex.I / R l) = -(2 * (2 * Real.pi * Complex.I)) by
          unfold R; push_cast; have : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + 2)
          field_simp [this]; ring]
        rw [Complex.exp_neg, show (2 * (2 * Real.pi * Complex.I) : ℂ) = (2 : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
      have hgeom : ∑ k : ZMod (l + 3), ω ^ k.val = ∑ j ∈ Finset.range (l + 3), ω ^ j :=
        Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
          (fun _ _ _ _ h => ZMod.val_injective _ h)
          (fun j hj => ⟨(j : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
          (fun _ _ => rfl)
      rw [hgeom, geom_sum_eq hω_ne, hpow, sub_self, zero_div, mul_zero]
    have hre := congr_arg Complex.re hsum
    simp only [Complex.re_sum, Complex.zero_re] at hre
    convert hre using 1; apply Finset.sum_congr rfl; intro k _
    rw [show Complex.I * ((2 * γ - 4 * Real.pi * (k.val : ℝ) / R l : ℝ) : ℂ) =
        ((2 * γ - 4 * Real.pi * (k.val : ℝ) / R l : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, sub_self]
  have htrig : ∀ k : ZMod (l + 3),
      (Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 =
        (1 - Real.cos (2 * γ - 4 * Real.pi * (k.val : ℝ) / R l)) / 2 := by
    intro k
    have := Real.cos_two_mul (γ - 2 * Real.pi * (k.val : ℝ) / R l)
    rw [show 2 * (γ - 2 * Real.pi * (k.val : ℝ) / R l) = 2 * γ - 4 * Real.pi * (k.val : ℝ) / R l by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (γ - 2 * Real.pi * (k.val : ℝ) / R l)]
  simp_rw [htrig, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hcos, zero_div, sub_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  unfold R; push_cast; ring

end FerroSpinGap
