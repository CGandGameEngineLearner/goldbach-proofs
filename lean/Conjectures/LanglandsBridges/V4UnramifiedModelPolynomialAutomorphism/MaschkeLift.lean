import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.NewtonAndSmooth

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

section Maschke

/-- Helper: `(unitOneAdd ht A).val = 1 + t • A`. -/
lemma mat_unitOneAdd_val {O : Type} [CommRing O] [IsLocalRing O] {m : ℕ}
    {t : O} (ht : t ∈ maximalIdeal O) (A : Matrix (Fin m) (Fin m) O) :
    (unitOneAdd ht A).val = 1 + t • A := rfl

/-- Helper: `(1 + π^l • X) * (1 + π^l • Y) ≡ 1 + π^l • (X + Y) mod π^(l+1)`. -/
lemma mat_lin_mul {O : Type} [CommRing O] {m l : ℕ} (hl : 1 ≤ l) {π : O}
    (X Y : Matrix (Fin m) (Fin m) O) :
    MatCong (π ^ (l + 1)) ((1 + π ^ l • X) * (1 + π ^ l • Y)) (1 + π ^ l • (X + Y)) := by
  intro i j
  have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by
    rw [← pow_mul]; exact pow_dvd_pow π (by omega)
  have heq : ((1 + π ^ l • X) * (1 + π ^ l • Y)) i j - (1 + π ^ l • (X + Y)) i j =
      (π ^ l) ^ 2 * (X * Y) i j := by
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, sq]
    ring
  rw [heq]
  exact dvd_mul_of_dvd_left hsq _

/-- Maschke lifting of a homomorphism from a finite group `Γ` (with `|Γ|` a unit in `O`)
into a `π`-adically complete matrix group with infinitesimal lifting torsor `gLie`. -/
theorem maschke_lift_hom
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {Γ : Type} [Group Γ] [Fintype Γ] (hΓu : IsUnit (Fintype.card Γ : O))
    {m : ℕ} {π : O} (hπ : Irreducible π)
    (Gmem : ℕ → (Matrix (Fin m) (Fin m) O)ˣ → Prop)
    (gLie : Matrix (Fin m) (Fin m) O → Prop)
    (hG_mul : ∀ l x y, Gmem l x → Gmem l y → Gmem l (x * y))
    (hG_inv : ∀ l x, Gmem l x → Gmem l x⁻¹)
    (hG_mod : ∀ l x y, MatCong (π ^ l) x.val y.val → Gmem l x → Gmem l y)
    (hLie_zero : gLie 0)
    (hLie_add : ∀ a b, gLie a → gLie b → gLie (a + b))
    (hLie_smul : ∀ (c : O) a, gLie a → gLie (c • a))
    (hLift : ∀ l, 1 ≤ l → ∀ x, Gmem l x →
      ∃ x', Gmem (l + 1) x' ∧ MatCong (π ^ l) x'.val x.val)
    (hTang_of : ∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O),
      Gmem (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A) →
      gLie A)
    (hTang_to : ∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O), gLie A →
      Gmem (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A))
    (ρ₁ : Γ → (Matrix (Fin m) (Fin m) O)ˣ)
    (hρ₁_mem : ∀ γ, Gmem 1 (ρ₁ γ))
    (hρ₁_hom : ∀ γ₁ γ₂, MatCong π (ρ₁ (γ₁ * γ₂)).val ((ρ₁ γ₁ * ρ₁ γ₂).val)) :
    ∃ ρ : Γ →* (Matrix (Fin m) (Fin m) O)ˣ,
      (∀ γ l, 1 ≤ l → Gmem l (ρ γ)) ∧
      (∀ γ, MatCong π (ρ γ).val (ρ₁ γ).val) := by
  classical
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hmax : maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  have hpow_mem : ∀ l, 1 ≤ l → π ^ l ∈ maximalIdeal O := fun l hl => by
    rw [hmax, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)
  let invN : O := ↑(hΓu.unit⁻¹)
  have hinvN : invN * (Fintype.card Γ : O) = 1 := by simpa [invN] using hΓu.val_inv_mul
  have hstep : ∀ (l : ℕ) (hl : 1 ≤ l) (ρ : Γ → (Matrix (Fin m) (Fin m) O)ˣ),
      (∀ γ, Gmem l (ρ γ)) →
      (∀ γ₁ γ₂, MatCong (π ^ l) (ρ (γ₁ * γ₂)).val (ρ γ₁ * ρ γ₂).val) →
      ∃ ρ' : Γ → (Matrix (Fin m) (Fin m) O)ˣ,
        (∀ γ, Gmem (l + 1) (ρ' γ)) ∧
        (∀ γ₁ γ₂, MatCong (π ^ (l + 1)) (ρ' (γ₁ * γ₂)).val (ρ' γ₁ * ρ' γ₂).val) ∧
        (∀ γ, MatCong (π ^ l) (ρ' γ).val (ρ γ).val) := by
    intro l hl ρ hmem hhom
    choose σ hσ_mem hσ_mod using fun γ => hLift l hl (ρ γ) (hmem γ)
    have hσ_hom : ∀ γ₁ γ₂, MatCong (π ^ l) ((σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹).val) 1 := by
      intro γ₁ γ₂
      have h1 : MatCong (π ^ l) (σ γ₁ * σ γ₂).val (ρ γ₁ * ρ γ₂).val :=
        (hσ_mod γ₁).mul (hσ_mod γ₂)
      have h2 : MatCong (π ^ l) (ρ γ₁ * ρ γ₂).val (σ (γ₁ * γ₂)).val :=
        (hhom γ₁ γ₂).symm.trans (hσ_mod (γ₁ * γ₂)).symm
      have h3 := (h1.trans h2).mul (MatCong.refl (π ^ l) (σ (γ₁ * γ₂))⁻¹.val)
      simpa [Units.val_mul, mul_assoc] using h3
    have hc_ex : ∀ γ₁ γ₂, ∃ C : Matrix (Fin m) (Fin m) O,
        (σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹).val = 1 + π ^ l • C ∧ gLie C := by
      intro γ₁ γ₂
      obtain ⟨C, hC⟩ := mat_extract_quot (hσ_hom γ₁ γ₂)
      refine ⟨C, hC, hTang_of l hl C ?_⟩
      apply hG_mod (l + 1) (σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹) _
      · rw [mat_unitOneAdd_val, hC]; exact MatCong.refl _ _
      · exact hG_mul _ _ _ (hG_mul _ _ _ (hσ_mem γ₁) (hσ_mem γ₂)) (hG_inv _ _ (hσ_mem _))
    choose c hc_eq hc_lie using hc_ex
    have hcocyc : ∀ γ₁ γ₂ γ₃, MatCong π
        (c γ₁ γ₂ + c (γ₁ * γ₂) γ₃)
        ((σ γ₁).val * c γ₂ γ₃ * (σ γ₁).inv + c γ₁ (γ₂ * γ₃)) := by
      intro γ₁ γ₂ γ₃
      have hL : MatCong (π ^ (l + 1))
          ((σ γ₁ * σ γ₂ * σ γ₃).val)
          ((1 + π ^ l • (c γ₁ γ₂ + c (γ₁ * γ₂) γ₃)) * (σ (γ₁ * γ₂ * γ₃)).val) := by
        have e1 : (σ γ₁ * σ γ₂).val = (1 + π ^ l • c γ₁ γ₂) * (σ (γ₁ * γ₂)).val := by
          rw [← hc_eq γ₁ γ₂]; simp [mul_assoc]
        have e2 : (σ (γ₁ * γ₂) * σ γ₃).val =
            (1 + π ^ l • c (γ₁ * γ₂) γ₃) * (σ (γ₁ * γ₂ * γ₃)).val := by
          rw [← hc_eq (γ₁ * γ₂) γ₃]; simp [mul_assoc]
        have h1 : (σ γ₁ * σ γ₂ * σ γ₃).val =
            (1 + π ^ l • c γ₁ γ₂) * (1 + π ^ l • c (γ₁ * γ₂) γ₃) * (σ (γ₁ * γ₂ * γ₃)).val := by
          change (σ γ₁ * σ γ₂).val * (σ γ₃).val = _
          rw [e1, mul_assoc, ← Units.val_mul, e2, ← mul_assoc]
        rw [h1]
        exact (mat_lin_mul hl _ _).mul (MatCong.refl _ _)
      have hR : MatCong (π ^ (l + 1))
          ((σ γ₁ * σ γ₂ * σ γ₃).val)
          ((1 + π ^ l • ((σ γ₁).val * c γ₂ γ₃ * (σ γ₁).inv + c γ₁ (γ₂ * γ₃))) *
            (σ (γ₁ * γ₂ * γ₃)).val) := by
        have e1 : (σ γ₂ * σ γ₃).val = (1 + π ^ l • c γ₂ γ₃) * (σ (γ₂ * γ₃)).val := by
          rw [← hc_eq γ₂ γ₃]; simp [mul_assoc]
        have e2 : (σ γ₁ * σ (γ₂ * γ₃)).val =
            (1 + π ^ l • c γ₁ (γ₂ * γ₃)) * (σ (γ₁ * (γ₂ * γ₃))).val := by
          rw [← hc_eq γ₁ (γ₂ * γ₃)]; simp [mul_assoc]
        have econj : (σ γ₁).val * (1 + π ^ l • c γ₂ γ₃) =
            (1 + π ^ l • ((σ γ₁).val * c γ₂ γ₃ * (σ γ₁).inv)) * (σ γ₁).val := by
          simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, (σ γ₁).inv_val]
        have h1 : (σ γ₁ * σ γ₂ * σ γ₃).val =
            (1 + π ^ l • ((σ γ₁).val * c γ₂ γ₃ * (σ γ₁).inv)) *
            (1 + π ^ l • c γ₁ (γ₂ * γ₃)) * (σ (γ₁ * γ₂ * γ₃)).val := by
          rw [show σ γ₁ * σ γ₂ * σ γ₃ = σ γ₁ * (σ γ₂ * σ γ₃) from mul_assoc _ _ _]
          change (σ γ₁).val * (σ γ₂ * σ γ₃).val = _
          rw [e1, ← mul_assoc, econj, mul_assoc, ← Units.val_mul, e2, mul_assoc γ₁ γ₂ γ₃, ← mul_assoc]
        rw [h1]
        exact (mat_lin_mul hl _ _).mul (MatCong.refl _ _)
      have hmid := (hL.symm.trans hR).mul (MatCong.refl _ (σ (γ₁ * γ₂ * γ₃))⁻¹.val)
      have hmid' : MatCong (π ^ (l + 1))
          (1 + π ^ l • (c γ₁ γ₂ + c (γ₁ * γ₂) γ₃))
          (1 + π ^ l • ((σ γ₁).val * c γ₂ γ₃ * (σ γ₁).inv + c γ₁ (γ₂ * γ₃))) := by
        simpa [mul_assoc, (σ _).val_inv] using hmid
      exact mat_cancel_pow hπ0 hmid'
    let b : Γ → Matrix (Fin m) (Fin m) O := fun γ => invN • ∑ δ : Γ, c γ δ
    have hLie_sum : ∀ (S : Finset Γ) (f : Γ → Matrix (Fin m) (Fin m) O),
        (∀ δ ∈ S, gLie (f δ)) → gLie (∑ δ ∈ S, f δ) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simpa using hLie_zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hLie_add _ _ (hf a (Finset.mem_insert_self _ _))
          (ih fun δ hδ => hf δ (Finset.mem_insert_of_mem hδ))
    have hb_lie : ∀ γ, gLie (b γ) := fun γ =>
      hLie_smul _ _ (hLie_sum _ _ fun δ _ => hc_lie γ δ)
    let ρ' : Γ → (Matrix (Fin m) (Fin m) O)ˣ :=
      fun γ => unitOneAdd (hpow_mem l hl) (-b γ) * σ γ
    refine ⟨ρ', ?_, ?_, ?_⟩
    · intro γ
      refine hG_mul _ _ _ (hTang_to l hl (-b γ) ?_) (hσ_mem γ)
      have h1 : gLie ((-1 : O) • b γ) := hLie_smul (-1 : O) (b γ) (hb_lie γ)
      rwa [neg_one_smul] at h1
    · intro γ₁ γ₂
      have hcb : MatCong π (c γ₁ γ₂ + b (γ₁ * γ₂))
          (b γ₁ + (σ γ₁).val * b γ₂ * (σ γ₁).inv) := by
        have hsum_eq : MatCong π
            (∑ δ : Γ, (c γ₁ γ₂ + c (γ₁ * γ₂) δ))
            (∑ δ : Γ, ((σ γ₁).val * c γ₂ δ * (σ γ₁).inv + c γ₁ (γ₂ * δ))) := by
          intro i j
          simp only [Matrix.sum_apply, ← Finset.sum_sub_distrib]
          exact Finset.dvd_sum fun δ _ => hcocyc γ₁ γ₂ δ i j
        have hLsum : (∑ δ : Γ, (c γ₁ γ₂ + c (γ₁ * γ₂) δ)) =
            (Fintype.card Γ : O) • c γ₁ γ₂ + ∑ δ : Γ, c (γ₁ * γ₂) δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            ← Nat.cast_smul_eq_nsmul O]
        have hRsum : (∑ δ : Γ, ((σ γ₁).val * c γ₂ δ * (σ γ₁).inv + c γ₁ (γ₂ * δ))) =
            (σ γ₁).val * (∑ δ : Γ, c γ₂ δ) * (σ γ₁).inv + ∑ δ : Γ, c γ₁ δ := by
          rw [Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul]
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft γ₂) _ _ (fun _ => rfl)
        rw [hLsum, hRsum] at hsum_eq
        have hsc := hsum_eq.smul invN
        have hsimplL : invN • ((Fintype.card Γ : O) • c γ₁ γ₂ + ∑ δ : Γ, c (γ₁ * γ₂) δ) =
            c γ₁ γ₂ + b (γ₁ * γ₂) := by
          rw [smul_add, smul_smul, hinvN, one_smul]
        have hsimplR : invN • ((σ γ₁).val * (∑ δ : Γ, c γ₂ δ) * (σ γ₁).inv + ∑ δ : Γ, c γ₁ δ) =
            (σ γ₁).val * b γ₂ * (σ γ₁).inv + b γ₁ := by
          rw [smul_add, Matrix.mul_smul, Matrix.smul_mul]
        rw [hsimplL, hsimplR, add_comm ((σ γ₁).val * b γ₂ * (σ γ₁).inv)] at hsc
        exact hsc
      have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow π (by omega)
      have hprod_id : (ρ' γ₁ * ρ' γ₂ * (ρ' (γ₁ * γ₂))⁻¹).val =
          (1 + π ^ l • (-b γ₁)) *
          ((σ γ₁).val * (1 + π ^ l • (-b γ₂)) * (σ γ₁).inv) *
          (1 + π ^ l • c γ₁ γ₂) *
          (unitOneAdd (hpow_mem l hl) (-b (γ₁ * γ₂))).inv := by
        have hsub : (ρ' γ₁ * ρ' γ₂ * (ρ' (γ₁ * γ₂))⁻¹).val =
            (unitOneAdd (hpow_mem l hl) (-b γ₁)).val *
            ((σ γ₁).val * (unitOneAdd (hpow_mem l hl) (-b γ₂)).val * (σ γ₁).inv) *
            ((σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹).val) *
            (unitOneAdd (hpow_mem l hl) (-b (γ₁ * γ₂))).inv := by
          dsimp only [ρ']
          simp only [mul_inv_rev, Units.val_mul, mul_assoc, (σ γ₁).inv_val, one_mul]
          simp [mul_assoc]
        rw [hsub, mat_unitOneAdd_val, mat_unitOneAdd_val, hc_eq γ₁ γ₂]
      have h1 : MatCong (π ^ (l + 1)) (unitOneAdd (hpow_mem l hl) (-b (γ₁ * γ₂))).inv
          (1 + π ^ l • b (γ₁ * γ₂)) := by
        intro i j
        have hd := dvd_trans hsq (unitOneAdd_inv_dvd (hpow_mem l hl) (-b (γ₁ * γ₂)) i j)
        simpa [smul_neg, sub_neg_eq_add] using hd
      have h2 : (σ γ₁).val * (1 + π ^ l • (-b γ₂)) * (σ γ₁).inv =
          1 + π ^ l • (-((σ γ₁).val * b γ₂ * (σ γ₁).inv)) := by
        simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, (σ γ₁).val_inv]
      have hexp : MatCong (π ^ (l + 1))
          ((ρ' γ₁ * ρ' γ₂ * (ρ' (γ₁ * γ₂))⁻¹).val)
          (1 + π ^ l • (-b γ₁ + -((σ γ₁).val * b γ₂ * (σ γ₁).inv) + c γ₁ γ₂ + b (γ₁ * γ₂))) := by
        rw [hprod_id, h2]
        have hs1 := (mat_lin_mul (π := π) hl (-b γ₁) (-((σ γ₁).val * b γ₂ * (σ γ₁).inv))).mul
          (MatCong.refl _ (1 + π ^ l • c γ₁ γ₂))
        have hs2 := hs1.trans (mat_lin_mul (π := π) hl _ (c γ₁ γ₂))
        exact (hs2.mul h1).trans (mat_lin_mul (π := π) hl _ (b (γ₁ * γ₂)))
      have hzero : MatCong (π ^ (l + 1))
          (1 + π ^ l • (-b γ₁ + -((σ γ₁).val * b γ₂ * (σ γ₁).inv) + c γ₁ γ₂ + b (γ₁ * γ₂))) 1 := by
        intro i j
        obtain ⟨r, hr⟩ := hcb i j
        have heq : (1 + π ^ l • (-b γ₁ + -((σ γ₁).val * b γ₂ * (σ γ₁).inv) +
              c γ₁ γ₂ + b (γ₁ * γ₂))) i j - (1 : Matrix (Fin m) (Fin m) O) i j =
            π ^ l * ((c γ₁ γ₂ + b (γ₁ * γ₂)) i j - (b γ₁ + (σ γ₁).val * b γ₂ * (σ γ₁).inv) i j) := by
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]; ring
        rw [heq, hr, pow_succ]
        exact ⟨r, by ring⟩
      have htot := (hexp.trans hzero).mul (MatCong.refl _ (ρ' (γ₁ * γ₂)).val)
      simpa [mul_assoc, (ρ' _).inv_val] using htot.symm
    · intro γ
      have h1 : MatCong (π ^ l) (unitOneAdd (hpow_mem l hl) (-b γ)).val 1 := by
        intro i j
        rw [mat_unitOneAdd_val]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
        exact dvd_mul_right _ _
      simpa [ρ', one_mul] using h1.mul (hσ_mod γ)
  let seq : ∀ l : ℕ, {ρ : Γ → (Matrix (Fin m) (Fin m) O)ˣ //
      (∀ γ, Gmem (l + 1) (ρ γ)) ∧
      (∀ γ₁ γ₂, MatCong (π ^ (l + 1)) (ρ (γ₁ * γ₂)).val (ρ γ₁ * ρ γ₂).val)} :=
    Nat.rec ⟨ρ₁, by simpa using hρ₁_mem, by simpa using hρ₁_hom⟩ fun l prev =>
      let ex := hstep (l + 1) (Nat.succ_pos l) prev.1 prev.2.1 prev.2.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.1⟩
  have hdiff : ∀ l γ, MatCong (π ^ (l + 1)) ((seq (l + 1)).1 γ).val ((seq l).1 γ).val :=
    fun l γ => (Classical.choose_spec (hstep (l + 1) (Nat.succ_pos l) (seq l).1
      (seq l).2.1 (seq l).2.2)).2.2 γ
  have hmod : ∀ l₁ l₂ γ, l₁ ≤ l₂ →
      MatCong (π ^ (l₁ + 1)) ((seq l₂).1 γ).val ((seq l₁).1 γ).val := by
    intro l₁ l₂ γ h
    induction h with
    | refl => exact MatCong.refl _ _
    | @step l₂ h ih =>
      exact (MatCong.of_dvd (pow_dvd_pow π (Nat.add_le_add_right h 1)) (hdiff l₂ γ)).trans ih
  have hex : ∀ γ i j, ∃ a : O, ∀ l, π ^ (l + 1) ∣ a - ((seq l).1 γ).val i j :=
    fun γ i j => dvr_cauchy_limit hπ (fun l => ((seq l).1 γ).val i j) (fun l => hdiff l γ i j)
  choose lim hlim using hex
  have hunit : ∀ γ, IsUnit (Matrix.of (lim γ)).det := by
    intro γ
    rw [isUnit_iff_res_ne]
    have hm : (residue O).mapMatrix (Matrix.of (lim γ)) =
        (residue O).mapMatrix (ρ₁ γ).val := by
      ext i j
      apply sub_eq_zero.mp
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [← map_sub]
      change Ideal.Quotient.mk (maximalIdeal O) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hmax, Ideal.mem_span_singleton]
      have h0 : (seq 0).1 = ρ₁ := rfl
      have hlim0 := hlim γ i j 0
      rw [h0, pow_one] at hlim0
      exact hlim0
    rw [RingHom.map_det, hm, ← RingHom.map_det]
    have hu : IsUnit (ρ₁ γ).val.det := (Matrix.isUnit_iff_isUnit_det _).mp (ρ₁ γ).isUnit
    exact (isUnit_iff_res_ne _).mp hu
  let ρval : Γ → (Matrix (Fin m) (Fin m) O)ˣ := fun γ =>
    { val := Matrix.of (lim γ)
      inv := (Matrix.of (lim γ))⁻¹
      val_inv := Matrix.mul_nonsing_inv _ (hunit γ)
      inv_val := Matrix.nonsing_inv_mul _ (hunit γ) }
  have hρ_mod : ∀ γ l, MatCong (π ^ (l + 1)) (ρval γ).val ((seq l).1 γ).val :=
    fun γ l i j => hlim γ i j l
  have hρ_hom : ∀ γ₁ γ₂, ρval (γ₁ * γ₂) = ρval γ₁ * ρval γ₂ := by
    intro γ₁ γ₂
    apply Units.ext; ext i j; apply sub_eq_zero.mp
    exact dvr_eq_zero_of_forall_pow_dvd hπ fun n =>
      dvd_trans (pow_dvd_pow π (Nat.le_succ n))
        (((hρ_mod (γ₁ * γ₂) n).trans ((seq n).2.2 γ₁ γ₂ |>.trans
          ((hρ_mod γ₁ n).mul (hρ_mod γ₂ n)).symm)) i j)
  refine ⟨⟨⟨ρval, by
      have h1 := hρ_hom 1 1; rw [mul_one] at h1
      have := congrArg (fun x => x * (ρval 1)⁻¹) h1
      simpa [mul_assoc] using this.symm⟩, hρ_hom⟩, ?_, ?_⟩
  · intro γ l hl
    have : l = (l - 1) + 1 := by omega
    rw [this]
    exact hG_mod ((l - 1) + 1) _ _ (hρ_mod γ (l - 1)).symm ((seq (l - 1)).2.1 γ)
  · intro γ
    have h0 : MatCong π (ρval γ).val ((seq 0).1 γ).val := by simpa using hρ_mod γ 0
    exact h0

/-- Maschke conjugacy of two lifts of the same finite-group homomorphism (`|Γ|` a unit in `O`). -/
theorem maschke_conj_lifts
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {Γ : Type} [Group Γ] [Fintype Γ] (hΓu : IsUnit (Fintype.card Γ : O))
    {m : ℕ} {π : O} (hπ : Irreducible π)
    (Gmem : ℕ → (Matrix (Fin m) (Fin m) O)ˣ → Prop)
    (gLie : Matrix (Fin m) (Fin m) O → Prop)
    (hG_one : ∀ l, Gmem l 1)
    (hG_mul : ∀ l x y, Gmem l x → Gmem l y → Gmem l (x * y))
    (hG_inv : ∀ l x, Gmem l x → Gmem l x⁻¹)
    (hG_mod : ∀ l x y, MatCong (π ^ l) x.val y.val → Gmem l x → Gmem l y)
    (hLie_zero : gLie 0)
    (hLie_add : ∀ a b, gLie a → gLie b → gLie (a + b))
    (hLie_smul : ∀ (c : O) a, gLie a → gLie (c • a))
    (hLift : ∀ l, 1 ≤ l → ∀ x, Gmem l x →
      ∃ x', Gmem (l + 1) x' ∧ MatCong (π ^ l) x'.val x.val)
    (hTang_of : ∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O),
      Gmem (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A) →
      gLie A)
    (hTang_to : ∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O), gLie A →
      Gmem (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A))
    (ρ₁ ρ₂ : Γ →* (Matrix (Fin m) (Fin m) O)ˣ)
    (hρ₁_mem : ∀ γ l, 1 ≤ l → Gmem l (ρ₁ γ))
    (hρ₂_mem : ∀ γ l, 1 ≤ l → Gmem l (ρ₂ γ))
    (hagree : ∀ γ, MatCong π (ρ₁ γ).val (ρ₂ γ).val) :
    ∃ u : (Matrix (Fin m) (Fin m) O)ˣ,
      (∀ l, 1 ≤ l → Gmem l u) ∧
      MatCong π u.val 1 ∧
      ∀ γ, u * ρ₂ γ * u⁻¹ = ρ₁ γ := by
  classical
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hmax : maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  have hpow_mem : ∀ l, 1 ≤ l → π ^ l ∈ maximalIdeal O := fun l hl => by
    rw [hmax, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)
  let invN : O := ↑(hΓu.unit⁻¹)
  have hinvN : invN * (Fintype.card Γ : O) = 1 := by simpa [invN] using hΓu.val_inv_mul
  have hstep : ∀ (l : ℕ) (hl : 1 ≤ l) (u : (Matrix (Fin m) (Fin m) O)ˣ),
      Gmem l u → MatCong π u.val 1 →
      (∀ γ, MatCong (π ^ l) (u * ρ₂ γ * u⁻¹).val (ρ₁ γ).val) →
      ∃ u' : (Matrix (Fin m) (Fin m) O)ˣ,
        Gmem (l + 1) u' ∧ MatCong (π ^ l) u'.val u.val ∧
        (∀ γ, MatCong (π ^ (l + 1)) (u' * ρ₂ γ * u'⁻¹).val (ρ₁ γ).val) := by
    intro l hl u hu h1 hconj
    obtain ⟨v, hv_mem, hv_mod⟩ := hLift l hl u hu
    have hc_base : ∀ γ, MatCong (π ^ l) ((ρ₁ γ * (v * ρ₂ γ * v⁻¹)⁻¹).val) 1 := by
      intro γ
      have hvv : MatCong (π ^ l) (v * ρ₂ γ * v⁻¹).val (ρ₁ γ).val :=
        (((hv_mod.mul (MatCong.refl _ _)).mul hv_mod.inv_unit)).trans (hconj γ)
      have h := hvv.symm.mul (MatCong.refl _ (v * ρ₂ γ * v⁻¹)⁻¹.val)
      simpa [mul_assoc, (v * ρ₂ γ * v⁻¹).val_inv] using h
    have hc_ex : ∀ γ, ∃ C : Matrix (Fin m) (Fin m) O,
        (ρ₁ γ * (v * ρ₂ γ * v⁻¹)⁻¹).val = 1 + π ^ l • C ∧ gLie C := by
      intro γ
      obtain ⟨C, hC⟩ := mat_extract_quot (hc_base γ)
      refine ⟨C, hC, hTang_of l hl C ?_⟩
      apply hG_mod (l + 1) (ρ₁ γ * (v * ρ₂ γ * v⁻¹)⁻¹) _
      · rw [mat_unitOneAdd_val, hC]; exact MatCong.refl _ _
      · exact hG_mul _ _ _ (hρ₁_mem γ _ (by omega))
          (hG_inv _ _ (hG_mul _ _ _ (hG_mul _ _ _ hv_mem (hρ₂_mem γ _ (by omega))) (hG_inv _ _ hv_mem)))
    choose c hc_eq hc_lie using hc_ex
    have hcocyc : ∀ γ₁ γ₂, MatCong π (c (γ₁ * γ₂))
        (c γ₁ + (ρ₁ γ₁).val * c γ₂ * (ρ₁ γ₁).inv) := by
      intro γ₁ γ₂
      let w := fun γ => v * ρ₂ γ * v⁻¹
      have hw_mul : w (γ₁ * γ₂) = w γ₁ * w γ₂ := by simp [w, map_mul, mul_assoc]
      have heq_clean : (ρ₁ (γ₁ * γ₂) * (w (γ₁ * γ₂))⁻¹).val =
          (1 + π ^ l • ((ρ₁ γ₁).val * c γ₂ * (ρ₁ γ₁).inv)) * (1 + π ^ l • c γ₁) := by
        rw [map_mul, hw_mul, mul_inv_rev]
        have econj : (ρ₁ γ₁).val * (1 + π ^ l • c γ₂) * (ρ₁ γ₁).inv =
            1 + π ^ l • ((ρ₁ γ₁).val * c γ₂ * (ρ₁ γ₁).inv) := by
          simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, (ρ₁ γ₁).val_inv]
        rw [← econj, ← hc_eq γ₂, ← hc_eq γ₁]
        have hg : ρ₁ γ₁ * ρ₁ γ₂ * ((w γ₂)⁻¹ * (w γ₁)⁻¹) =
            ρ₁ γ₁ * (ρ₁ γ₂ * (w γ₂)⁻¹) * (ρ₁ γ₁)⁻¹ * (ρ₁ γ₁ * (w γ₁)⁻¹) := by group
        exact congrArg Units.val hg
      have hmid : MatCong (π ^ (l + 1)) (1 + π ^ l • c (γ₁ * γ₂))
          (1 + π ^ l • ((ρ₁ γ₁).val * c γ₂ * (ρ₁ γ₁).inv + c γ₁)) := by
        rw [← hc_eq (γ₁ * γ₂), heq_clean]
        exact mat_lin_mul hl _ _
      have := mat_cancel_pow hπ0 hmid
      rwa [add_comm] at this
    let b : Matrix (Fin m) (Fin m) O := invN • ∑ δ : Γ, c δ
    have hb_lie : gLie b := by
      apply hLie_smul
      induction (Finset.univ : Finset Γ) using Finset.induction_on with
      | empty => simpa using hLie_zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact hLie_add _ _ (hc_lie a) ih
    have hcb : ∀ γ, MatCong π b (c γ + (ρ₁ γ).val * b * (ρ₁ γ).inv) := by
      intro γ
      have hsum : MatCong π (∑ δ : Γ, c (γ * δ))
          (∑ δ : Γ, (c γ + (ρ₁ γ).val * c δ * (ρ₁ γ).inv)) := by
        intro i j
        simp only [Matrix.sum_apply, ← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun δ _ => hcocyc γ δ i j
      have hL : (∑ δ : Γ, c (γ * δ)) = ∑ δ : Γ, c δ :=
        Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun _ => rfl)
      have hR : (∑ δ : Γ, (c γ + (ρ₁ γ).val * c δ * (ρ₁ γ).inv)) =
          (Fintype.card Γ : O) • c γ + (ρ₁ γ).val * (∑ δ : Γ, c δ) * (ρ₁ γ).inv := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Matrix.mul_sum, Matrix.sum_mul, ← Nat.cast_smul_eq_nsmul O]
      rw [hL, hR] at hsum
      have hsc := hsum.smul invN
      rw [smul_add, smul_smul, hinvN, one_smul] at hsc
      have heqR : invN • ((ρ₁ γ).val * (∑ δ : Γ, c δ) * (ρ₁ γ).inv) =
          (ρ₁ γ).val * (invN • ∑ δ : Γ, c δ) * (ρ₁ γ).inv := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [heqR] at hsc
      exact hsc
    let u' := unitOneAdd (hpow_mem l hl) b * v
    refine ⟨u', hG_mul _ _ _ (hTang_to l hl b hb_lie) hv_mem, ?_, ?_⟩
    · have hu1 : MatCong (π ^ l) (unitOneAdd (hpow_mem l hl) b).val 1 := by
        intro i j; rw [mat_unitOneAdd_val]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
        exact dvd_mul_right _ _
      simpa [u', one_mul] using hu1.mul hv_mod
    · intro γ
      have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow π (by omega)
      have hinv_b : MatCong (π ^ (l + 1)) (unitOneAdd (hpow_mem l hl) b).inv
          (1 + π ^ l • (-b)) := by
        intro i j
        have := dvd_trans hsq (unitOneAdd_inv_dvd (hpow_mem l hl) b i j)
        simpa [smul_neg, sub_eq_add_neg] using this
      have hc_inv : MatCong (π ^ (l + 1)) (v * ρ₂ γ * v⁻¹ * (ρ₁ γ)⁻¹).val
          (1 + π ^ l • (-c γ)) := by
        have heu : (v * ρ₂ γ * v⁻¹ * (ρ₁ γ)⁻¹) = (unitOneAdd (hpow_mem l hl) (c γ))⁻¹ := by
          apply Units.ext
          have he : unitOneAdd (hpow_mem l hl) (c γ) = ρ₁ γ * (v * ρ₂ γ * v⁻¹)⁻¹ :=
            Units.ext (hc_eq γ).symm
          rw [he, mul_inv_rev, inv_inv]
        rw [heu]
        intro i j
        have := dvd_trans hsq (unitOneAdd_inv_dvd (hpow_mem l hl) (c γ) i j)
        simpa [smul_neg, sub_eq_add_neg] using this
      have hprod : (u' * ρ₂ γ * u'⁻¹ * (ρ₁ γ)⁻¹).val =
          (unitOneAdd (hpow_mem l hl) b).val *
          (v * ρ₂ γ * v⁻¹ * (ρ₁ γ)⁻¹).val *
          ((ρ₁ γ).val * (unitOneAdd (hpow_mem l hl) b).inv * (ρ₁ γ).inv) := by
        have hg : u' * ρ₂ γ * u'⁻¹ * (ρ₁ γ)⁻¹ =
            unitOneAdd (hpow_mem l hl) b *
            (v * ρ₂ γ * v⁻¹ * (ρ₁ γ)⁻¹) *
            (ρ₁ γ * (unitOneAdd (hpow_mem l hl) b)⁻¹ * (ρ₁ γ)⁻¹) := by
          dsimp only [u']; group
        exact congrArg Units.val hg
      have hright : MatCong (π ^ (l + 1))
          ((ρ₁ γ).val * (unitOneAdd (hpow_mem l hl) b).inv * (ρ₁ γ).inv)
          (1 + π ^ l • (-((ρ₁ γ).val * b * (ρ₁ γ).inv))) := by
        have h := ((MatCong.refl _ (ρ₁ γ).val).mul hinv_b).mul (MatCong.refl _ (ρ₁ γ).inv)
        have heq : (ρ₁ γ).val * (1 + π ^ l • (-b)) * (ρ₁ γ).inv =
            1 + π ^ l • (-((ρ₁ γ).val * b * (ρ₁ γ).inv)) := by
          simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, (ρ₁ γ).val_inv]
        rwa [heq] at h
      have hexp : MatCong (π ^ (l + 1)) (u' * ρ₂ γ * u'⁻¹ * (ρ₁ γ)⁻¹).val
          (1 + π ^ l • (b + -c γ + -((ρ₁ γ).val * b * (ρ₁ γ).inv))) := by
        rw [hprod]
        have hs1 := ((MatCong.refl _ (1 + π ^ l • b)).mul hc_inv).trans (mat_lin_mul hl b (-c γ))
        exact (hs1.mul hright).trans (mat_lin_mul hl _ _)
      have hzero : MatCong (π ^ (l + 1))
          (1 + π ^ l • (b + -c γ + -((ρ₁ γ).val * b * (ρ₁ γ).inv))) 1 := by
        intro i j
        obtain ⟨r, hr⟩ := hcb γ i j
        have heq : (1 + π ^ l • (b + -c γ + -((ρ₁ γ).val * b * (ρ₁ γ).inv))) i j -
              (1 : Matrix (Fin m) (Fin m) O) i j =
            π ^ l * (b i j - (c γ + (ρ₁ γ).val * b * (ρ₁ γ).inv) i j) := by
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]; ring
        rw [heq, hr, pow_succ]
        exact ⟨r, by ring⟩
      have htot := (hexp.trans hzero).mul (MatCong.refl _ (ρ₁ γ).val)
      simpa [mul_assoc, (ρ₁ γ).inv_val] using htot
  let seq : ∀ l : ℕ, {u : (Matrix (Fin m) (Fin m) O)ˣ //
      Gmem (l + 1) u ∧ MatCong π u.val 1 ∧
      ∀ γ, MatCong (π ^ (l + 1)) (u * ρ₂ γ * u⁻¹).val (ρ₁ γ).val} :=
    Nat.rec ⟨1, hG_one 1, MatCong.refl _ _, fun γ => by simpa using (hagree γ).symm⟩ fun l prev =>
      let ex := hstep (l + 1) (Nat.succ_pos l) prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
      let u' := Classical.choose ex
      have hsp := Classical.choose_spec ex
      ⟨u', hsp.1, (MatCong.of_dvd (dvd_pow_self π (Nat.succ_ne_zero l)) hsp.2.1).trans prev.2.2.1,
        hsp.2.2⟩
  have hdiff : ∀ l, MatCong (π ^ (l + 1)) (seq (l + 1)).1.val (seq l).1.val :=
    fun l => (Classical.choose_spec (hstep (l + 1) (Nat.succ_pos l) (seq l).1
      (seq l).2.1 (seq l).2.2.1 (seq l).2.2.2)).2.1
  have hmod : ∀ l₁ l₂, l₁ ≤ l₂ → MatCong (π ^ (l₁ + 1)) (seq l₂).1.val (seq l₁).1.val := by
    intro l₁ l₂ h
    induction h with
    | refl => exact MatCong.refl _ _
    | @step l₂ h ih =>
      exact (MatCong.of_dvd (pow_dvd_pow π (Nat.add_le_add_right h 1)) (hdiff l₂)).trans ih
  have hex : ∀ i j, ∃ a : O, ∀ l, π ^ (l + 1) ∣ a - (seq l).1.val i j :=
    fun i j => dvr_cauchy_limit hπ (fun l => (seq l).1.val i j) (fun l => hdiff l i j)
  choose lim hlim using hex
  have hdet : IsUnit (Matrix.of lim).det := by
    rw [isUnit_iff_res_ne]
    have hm : (residue O).mapMatrix (Matrix.of lim) = 1 := by
      ext i j
      apply sub_eq_zero.mp
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [show (1 : Matrix (Fin m) (Fin m) (ResidueField O)) i j =
        residue O ((1 : Matrix (Fin m) (Fin m) O) i j) by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij], ← map_sub]
      change Ideal.Quotient.mk (maximalIdeal O) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hmax, Ideal.mem_span_singleton]
      have h0 : (seq 0).1 = 1 := rfl
      have hlim0 := hlim i j 0
      rw [h0, pow_one] at hlim0
      exact hlim0
    rw [RingHom.map_det, hm, Matrix.det_one]
    exact one_ne_zero
  let u : (Matrix (Fin m) (Fin m) O)ˣ :=
    { val := Matrix.of lim
      inv := (Matrix.of lim)⁻¹
      val_inv := Matrix.mul_nonsing_inv _ hdet
      inv_val := Matrix.nonsing_inv_mul _ hdet }
  have hu_mod : ∀ l, MatCong (π ^ (l + 1)) u.val (seq l).1.val := fun l i j => hlim i j l
  refine ⟨u, ?_, by
    have h0 : MatCong π u.val (seq 0).1.val := by simpa using hu_mod 0
    exact h0, ?_⟩
  · intro l hl
    have : l = (l - 1) + 1 := by omega
    rw [this]
    exact hG_mod _ _ _ (hu_mod (l - 1)).symm (seq (l - 1)).2.1
  · intro γ
    apply Units.ext; ext i j; apply sub_eq_zero.mp
    exact dvr_eq_zero_of_forall_pow_dvd hπ fun n =>
      dvd_trans (pow_dvd_pow π (Nat.le_succ n))
        ((((hu_mod n).mul (MatCong.refl _ _)).mul (hu_mod n).inv_unit |>.trans
          ((seq n).2.2.2 γ)) i j)

/-- 10-line Nakayama criterion: if `J` is an ideal of `O[σ]` with `O[σ]/J` torsion-free over `O`,
and `f_1, ..., f_c ∈ J` satisfy `s * g - ∑ a_i * f_i ∈ (π)` for every `g ∈ J` with `s(x₀) ≢ 0 mod π`,
then `J` equals `(f_1, ..., f_c)` in the localization at `m_{x₀}`! -/
theorem eval_zero_of_span_mod_pi
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {σ : Type} [Finite σ] {π : O} (hπ : Irreducible π)
    (J : Ideal (MvPolynomial σ O))
    (hJ_tf : ∀ g : MvPolynomial σ O, (C π : MvPolynomial σ O) * g ∈ J → g ∈ J)
    {c : ℕ} (f : Fin c → MvPolynomial σ O) (hf : ∀ i, f i ∈ J)
    (x₀ : σ → O)
    (hmod_gen : ∀ g ∈ J, ∃ (s : MvPolynomial σ O) (a : Fin c → MvPolynomial σ O)
      (h : MvPolynomial σ O),
      ¬ π ∣ eval x₀ s ∧ s * g - ∑ i : Fin c, a i * f i = C π * h)
    (x : σ → O) (hdx : ∀ j, π ∣ x j - x₀ j) (hfx : ∀ i, eval x (f i) = 0) :
    ∀ g ∈ J, eval x g = 0 := by
  classical
  let m₀ : Ideal (MvPolynomial σ O) := RingHom.ker ((residue O).comp (eval x₀))
  haveI : m₀.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime m₀
  let ι : MvPolynomial σ O →+* S := algebraMap _ S
  let J' : Ideal S := Ideal.map ι J
  let I' : Ideal S := Ideal.span (Set.range (fun i => ι (f i)))
  let Q := Submodule.map (Submodule.mkQ I') J'
  have hfg : Q.FG := (IsNoetherian.noetherian J').map _
  have hπ_jac : ι (C π) ∈ Ideal.jacobson ⊥ := by
    rw [Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj m₀.primeCompl y
    have hmem_m0 : C π ∈ m₀ := by
      change residue O (eval x₀ (C π)) = 0
      rw [eval_C]
      change Ideal.Quotient.mk (maximalIdeal O) π = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    have hnot : b.1 + a * C π ∉ m₀ := fun hm =>
      b.2 (by simpa using m₀.sub_mem hm (m₀.mul_mem_left a hmem_m0))
    have h1u : IsUnit (ι (b.1 + a * C π)) :=
      IsLocalization.map_units S (⟨b.1 + a * C π, hnot⟩ : m₀.primeCompl)
    have heq : (y * ι (C π) + 1) * ι b.1 = ι (b.1 + a * C π) := by
      rw [add_mul, one_mul, mul_right_comm, hab, map_add, map_mul, add_comm]
    have h2 : (y * ι (C π) + 1) * (ι b.1 * ↑(h1u.unit⁻¹)) = 1 := by
      rw [← mul_assoc, heq]
      simpa only [IsUnit.unit_spec] using Units.mul_inv h1u.unit
    exact ⟨ι b.1 * ↑(h1u.unit⁻¹), by rw [Ideal.mem_bot]; linear_combination h2⟩
  have hQ_sub : Q ≤ Ideal.span {ι (C π)} • Q := by
    intro q hq
    obtain ⟨g', hg', rfl⟩ := hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg'
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨s, a, h, hs, hsh⟩ := hmod_gen g hg
      have hs_not : s ∉ m₀ := by
        intro hmem
        apply hs
        change Ideal.Quotient.mk (maximalIdeal O) (eval x₀ s) = 0 at hmem
        rwa [Ideal.Quotient.eq_zero_iff_mem, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      have hsu : IsUnit (ι s) := IsLocalization.map_units S (⟨s, hs_not⟩ : m₀.primeCompl)
      have hhJ : h ∈ J := by
        apply hJ_tf
        rw [← hsh]
        exact J.sub_mem (J.mul_mem_left s hg) (J.sum_mem fun i _ => J.mul_mem_left (a i) (hf i))
      have heq_S : ι s * ι g - ∑ i : Fin c, ι (a i) * ι (f i) = ι (C π) * ι h := by
        simpa [map_sub, map_mul, map_sum] using congrArg ι hsh
      have hmk : Submodule.mkQ I' (ι s * ι g) = Submodule.mkQ I' (ι (C π) * ι h) := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have : ι s * ι g - ι (C π) * ι h = ∑ i : Fin c, ι (a i) * ι (f i) := by
          linear_combination heq_S
        rw [this]
        exact I'.sum_mem fun i _ => I'.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
      have hmk' : ι s • Submodule.mkQ I' (ι g) = ι (C π) • Submodule.mkQ I' (ι h) := by
        change Submodule.mkQ I' (ι s • ι g) = Submodule.mkQ I' (ι (C π) • ι h) at hmk
        rwa [map_smul, map_smul] at hmk
      have hfin : Submodule.mkQ I' (ι g) =
          ι (C π) • (↑(hsu.unit⁻¹) • Submodule.mkQ I' (ι h)) := by
        have := congrArg (fun z => (↑(hsu.unit⁻¹) : S) • z) hmk'
        rw [smul_smul, show (↑(hsu.unit⁻¹) : S) * ι s = 1 from by simpa using hsu.val_inv_mul,
          one_smul, smul_comm] at this
        exact this
      rw [hfin]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl)
        (Q.smul_mem _ ⟨ι h, Ideal.mem_map_of_mem ι hhJ, rfl⟩)
    · simp
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul]; exact Submodule.smul_mem _ r ha
  have hQ_bot : Q = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ Q hfg hQ_sub (by
      rw [Ideal.span_singleton_le_iff_mem]; exact hπ_jac)
  have hlift_ev : ∀ s ∉ m₀, IsUnit (eval x s) := by
    intro s hs
    rw [isUnit_iff_res_ne]
    intro h0
    apply hs
    change residue O (eval x₀ s) = 0
    have hdiff : residue O (eval x₀ s - eval x s) = 0 := by
      change Ideal.Quotient.mk (maximalIdeal O) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
      have hd := mv_eval_sub_dvd s x₀ x π hdx
      exact dvd_neg.mp (by simpa [neg_sub] using hd)
    rw [map_sub, h0, sub_zero] at hdiff
    exact hdiff
  let evS : S →+* O := IsLocalization.lift (M := m₀.primeCompl) (g := eval x)
    (fun ⟨s, hs⟩ => hlift_ev s hs)
  intro g hg
  have hmemQ : Submodule.mkQ I' (ι g) ∈ Q := ⟨ι g, Ideal.mem_map_of_mem ι hg, rfl⟩
  rw [hQ_bot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmemQ
  have hzero_I : I' ≤ RingHom.ker evS :=
    Ideal.span_le.mpr fun _ ⟨i, hi⟩ => by
      subst hi
      change evS (ι (f i)) = 0
      rw [IsLocalization.lift_eq]
      exact hfx i
  have h0g : evS (ι g) = 0 := hzero_I hmemQ
  rwa [IsLocalization.lift_eq] at h0g

end Maschke

end
end V4UMPA
