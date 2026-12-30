import Mathlib

theorem Conjectures.LanglandsBridges.ThetaTrivialLineCentralizer : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [CharZero k] [Group Γ] [Fintype I] [DecidableEq I]
      (B : Matrix I I k) (ρ : Γ →* (Matrix I I k)ˣ),
      IsUnit B → B.transpose = B →
      (∀ g, (ρ g).val.transpose * B * (ρ g).val = B ∧ (ρ g).val.det = 1) →
      (∀ x : I → k, (∀ g, (ρ g).val.mulVec x = x) → x = 0) →
      let C := {A : Matrix I I k | A.transpose * B * A = B ∧ ∀ g, Commute A (ρ g).val}
      let add := fun (A : Matrix I I k) (d : k) =>
        Matrix.fromBlocks A 0 0 (!![d] : Matrix (Fin 1) (Fin 1) k)
      let D := {M : Matrix (I ⊕ Fin 1) (I ⊕ Fin 1) k |
        M.transpose * add B 1 * M = add B 1 ∧ ∀ g, Commute M (add (ρ g).val 1)}
      D = {M | ∃ A ∈ C, ∃ d : k, d^2 = 1 ∧ M = add A d} ∧
        (C.Finite → D.Finite ∧ D.ncard = 2 * C.ncard) ∧
        ∀ g, (add (ρ g).val 1).det = 1) := by
  classical
  intro k Γ I _ _ _ _ _ B ρ _hB _hBsym hρ hfix C add D
  have h1 : (!![(1 : k)] : Matrix (Fin 1) (Fin 1) k) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hD_eq : D = {M | ∃ A ∈ C, ∃ d : k, d ^ 2 = 1 ∧ M = add A d} := by
    ext M
    constructor
    · rintro ⟨hMB, hMC⟩
      let A := M.toBlocks₁₁
      let b := M.toBlocks₁₂
      let c := M.toBlocks₂₁
      let E := M.toBlocks₂₂
      have hM : M = Matrix.fromBlocks A b c E := (Matrix.fromBlocks_toBlocks M).symm
      have hA_comm : ∀ g, Commute A (ρ g).val := by
        intro g
        have hg := hMC g
        change M * add (ρ g).val 1 = add (ρ g).val 1 * M at hg
        rw [hM] at hg
        have h11 := congr_arg Matrix.toBlocks₁₁ hg
        simpa [add, Commute, SemiconjBy, Matrix.fromBlocks_multiply] using h11
      have hb : b = 0 := by
        have hx : (fun i => b i 0) = 0 := by
          apply hfix
          intro g
          have hg := hMC g
          change M * add (ρ g).val 1 = add (ρ g).val 1 * M at hg
          rw [hM] at hg
          have h12 := congr_arg Matrix.toBlocks₁₂ hg
          simp only [add, h1, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂,
            Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one, Matrix.zero_mul] at h12
          ext i
          have hi := congr_fun (congr_fun h12.symm i) 0
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
        ext i j
        fin_cases j
        exact congr_fun hx i
      rw [hM, hb] at hMB
      change (Matrix.fromBlocks A 0 c E).transpose * add B 1 * Matrix.fromBlocks A 0 c E = add B 1 at hMB
      simp only [add, h1, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
        Matrix.mul_one] at hMB
      let d : k := E 0 0
      have hE : E = !![d] := by
        ext i j
        fin_cases i
        fin_cases j
        rfl
      have hd : d ^ 2 = 1 := by
        have h22 := congr_arg Matrix.toBlocks₂₂ hMB
        have h00 := congr_fun (congr_fun h22 0) 0
        simpa [hE, pow_two, Matrix.mul_apply, Matrix.transpose_apply] using h00
      have hd_ne : d ≠ 0 := by
        intro h0
        simp [h0] at hd
      have hc : c = 0 := by
        have h21 := congr_arg Matrix.toBlocks₂₁ hMB
        simp only [Matrix.toBlocks_fromBlocks₂₁] at h21
        ext i j
        fin_cases i
        have hij := congr_fun (congr_fun h21 0) j
        have hmul : d * c 0 j = 0 := by
          simpa [hE, Matrix.mul_apply, Matrix.transpose_apply] using hij
        exact (mul_eq_zero.mp hmul).resolve_left hd_ne
      have hAB : A.transpose * B * A = B := by
        have h11 := congr_arg Matrix.toBlocks₁₁ hMB
        simpa [hc] using h11
      exact ⟨A, ⟨hAB, hA_comm⟩, d, hd, by rw [hM, hb, hc, hE]⟩
    · rintro ⟨A, ⟨hAB, hAC⟩, d, hd, rfl⟩
      constructor
      · have hdd : (!![d] : Matrix (Fin 1) (Fin 1) k).transpose * !![d] = 1 := by
          ext i j
          fin_cases i
          fin_cases j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hd
        simpa [add, h1, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hAB] using hdd
      · intro g
        change add A d * add (ρ g).val 1 = add (ρ g).val 1 * add A d
        have hg : A * (ρ g).val = (ρ g).val * A := hAC g
        simp [add, h1, Matrix.fromBlocks_multiply, hg]
  refine ⟨hD_eq, ?_, ?_⟩
  · intro hCfin
    let S : Set k := {1, -1}
    let f : Matrix I I k × k → Matrix (I ⊕ Fin 1) (I ⊕ Fin 1) k := fun p => add p.1 p.2
    have hD_img : D = f '' (C ×ˢ S) := by
      rw [hD_eq]
      ext M
      constructor
      · rintro ⟨A, hA, d, hd, rfl⟩
        refine ⟨(A, d), ⟨hA, ?_⟩, rfl⟩
        have hds : d = 1 ∨ d = -1 := sq_eq_one_iff.mp hd
        simpa [S] using hds
      · rintro ⟨⟨A, d⟩, ⟨hA, hdS⟩, rfl⟩
        refine ⟨A, hA, d, ?_, rfl⟩
        have hds : d = 1 ∨ d = -1 := by simpa [S] using hdS
        exact sq_eq_one_iff.mpr hds
    have hSfin : S.Finite := by
      change ({(1 : k), -1} : Set k).Finite
      exact Set.toFinite _
    have hfin : D.Finite := by
      rw [hD_img]
      exact (hCfin.prod hSfin).image f
    have hinj : Function.Injective f := by
      rintro ⟨A₁, d₁⟩ ⟨A₂, d₂⟩ h
      have h11 := congr_arg Matrix.toBlocks₁₁ h
      have h22 := congr_arg (fun M => M.toBlocks₂₂ 0 0) h
      simp only [f, add, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
        Matrix.of_apply, Matrix.cons_val_zero] at h11 h22
      exact Prod.ext h11 h22
    have hne : (1 : k) ≠ -1 := by norm_num
    have hS_card : S.ncard = 2 := by
      change ({(1 : k), -1} : Set k).ncard = 2
      rw [Set.ncard_pair hne]
    refine ⟨hfin, ?_⟩
    rw [hD_img, Set.ncard_image_of_injective _ hinj, Set.ncard_prod, hS_card, mul_comm]
  · intro g
    simp [add, (hρ g).2]
