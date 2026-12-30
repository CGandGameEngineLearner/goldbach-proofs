import Mathlib

theorem Conjectures.LanglandsBridges.ClassicalCayleyCommutant : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [CharZero k] [Group Γ] [Fintype I] [DecidableEq I]
      (B : Matrix I I k) (ρ : Γ →* (Matrix I I k)ˣ) (χ : Γ → kˣ),
      IsUnit B → (B.transpose = B ∨ B.transpose = -B) →
      (∀ g, (ρ g).val.transpose * B * (ρ g).val = (χ g).val • B) →
      let C := fun A : Matrix I I k => ∀ g, Commute A (ρ g).val
      {A : Matrix I I k | C A ∧ A.transpose * B * A = B}.Finite →
      (∀ A, C A → A.transpose * B = B * A) ∧
        (∀ A D, C A → C D → Commute A D) ∧
        ∀ P, C P → P * P = P →
          ∀ x : I → k, P.mulVec x = x →
            (∀ y : I → k, P.mulVec y = y → dotProduct x (B.mulVec y) = 0) → x = 0) := by
  classical
  intro k Γ I _ _ _ _ _ B ρ χ hB hsym hρ C hfin
  let uB : (Matrix I I k)ˣ := hB.unit
  let Bi : Matrix I I k := uB.inv
  have hBiB : Bi * B = 1 := uB.inv_val
  have hBBi : B * Bi = 1 := uB.val_inv
  have hBiT : Bi.transpose * B.transpose = 1 := by
    rw [← Matrix.transpose_mul, hBBi, Matrix.transpose_one]
  have hBBiT : B.transpose * Bi.transpose = 1 := by
    rw [← Matrix.transpose_mul, hBiB, Matrix.transpose_one]
  let adj : Matrix I I k → Matrix I I k := fun A => Bi * A.transpose * B
  have hB_adj : ∀ A, B * adj A = A.transpose * B := fun A => by
    simp [adj, ← Matrix.mul_assoc, hBBi]
  have hadj_mul : ∀ A D, adj (A * D) = adj D * adj A := fun A D => by
    simp only [adj, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B Bi, hBBi, Matrix.one_mul]
  have hadj_C : ∀ {A}, C A → C (adj A) := by
    intro A hA g
    have hcomm : A * (ρ g).val = (ρ g).val * A := hA g
    have htr : (ρ g).val.transpose * A.transpose = A.transpose * (ρ g).val.transpose := by
      have := congrArg Matrix.transpose hcomm
      simpa [Matrix.transpose_mul] using this
    have hstep : (ρ g).val.transpose * A.transpose * B * (ρ g).val =
        (χ g).val • (A.transpose * B) := by
      calc (ρ g).val.transpose * A.transpose * B * (ρ g).val
          = A.transpose * ((ρ g).val.transpose * B * (ρ g).val) := by
              simp [Matrix.mul_assoc, htr]
        _ = A.transpose * ((χ g).val • B) := by rw [hρ g]
        _ = (χ g).val • (A.transpose * B) := by simp
    have hinvg : (ρ g).val * (ρ g).inv = 1 := (ρ g).val_inv
    have hBρ : (ρ g).val.transpose * B = (χ g).val • (B * (ρ g).inv) := by
      have := congrArg (fun M => M * (ρ g).inv) (hρ g)
      simpa [Matrix.mul_assoc, hinvg] using this
    have h1 : (χ g).val • (B * (ρ g).inv * adj A * (ρ g).val) =
        (χ g).val • (A.transpose * B) := by
      calc (χ g).val • (B * (ρ g).inv * adj A * (ρ g).val)
          = (χ g).val • (B * (ρ g).inv) * (adj A * (ρ g).val) := by
              simp [Matrix.mul_assoc]
        _ = (ρ g).val.transpose * B * (adj A * (ρ g).val) := by rw [← hBρ]
        _ = (ρ g).val.transpose * (B * adj A) * (ρ g).val := by simp [Matrix.mul_assoc]
        _ = (ρ g).val.transpose * A.transpose * B * (ρ g).val := by
              rw [hB_adj A]; simp [Matrix.mul_assoc]
        _ = (χ g).val • (A.transpose * B) := hstep
    have h2 : B * (ρ g).inv * adj A * (ρ g).val = A.transpose * B := by
      have hne : (χ g).val ≠ 0 := (χ g).ne_zero
      simpa [hne] using congrArg (fun M => (χ g).val⁻¹ • M) h1
    have h3 : (ρ g).inv * adj A * (ρ g).val = adj A := by
      have := congrArg (fun M => Bi * M) h2
      simpa [adj, ← Matrix.mul_assoc, hBiB] using this
    change adj A * (ρ g).val = (ρ g).val * adj A
    have := congrArg (fun M => (ρ g).val * M) h3
    simpa [← Matrix.mul_assoc, hinvg] using this
  have hskew_zero : ∀ K : Matrix I I k, C K → K.transpose * B = -B * K → K = 0 := by
    intro K hKC hKskew
    by_contra hK0
    let Mpoly : Matrix I I (Polynomial k) := 1 + (Polynomial.X : Polynomial k) • K.map Polynomial.C
    let p : Polynomial k := Mpoly.det
    have hp0 : p.eval 0 = 1 := by
      have heval : (Polynomial.evalRingHom (0 : k)).mapMatrix Mpoly = (1 : Matrix I I k) := by
        ext i j
        by_cases h : i = j <;> simp [Mpoly, Matrix.one_apply, h]
      calc p.eval 0 = (Polynomial.evalRingHom 0) p := rfl
        _ = ((Polynomial.evalRingHom 0).mapMatrix Mpoly).det := by
              simp [p, RingHom.map_det]
        _ = (1 : Matrix I I k).det := by rw [heval]
        _ = 1 := Matrix.det_one
    have hpne : p ≠ 0 := by
      intro hpz
      rw [hpz, Polynomial.eval_zero] at hp0
      exact zero_ne_one hp0
    have heval_t : ∀ t : k, (1 + t • K).det = p.eval t := by
      intro t
      have heval : (Polynomial.evalRingHom t).mapMatrix Mpoly = 1 + t • K := by
        ext i j
        by_cases h : i = j <;> simp [Mpoly, Matrix.one_apply, h] <;> ring
      calc (1 + t • K).det
          = ((Polynomial.evalRingHom t).mapMatrix Mpoly).det := by
              rw [heval]
        _ = (Polynomial.evalRingHom t) p := by simp [p, RingHom.map_det]
        _ = p.eval t := rfl
    let S : Set k := {t : k | (1 + t • K).det ≠ 0}
    have hSc_fin : Sᶜ.Finite := by
      refine (p.roots.toFinset.finite_toSet).subset ?_
      intro t ht
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, heval_t t] at ht
      simp [Polynomial.mem_roots hpne, ht]
    have hS_inf : S.Infinite := by
      have huniv : (Set.univ : Set k).Infinite := Set.infinite_univ
      rw [← Set.compl_union_self S] at huniv
      exact (huniv.sdiff hSc_fin).mono (by intro t ht; exact ht.1.resolve_left ht.2)
    let U : k → Matrix I I k := fun t => (1 - t • K) * (1 + t • K)⁻¹
    have hU_mem : ∀ t ∈ S, C (U t) ∧ (U t).transpose * B * U t = B := by
      intro t ht
      have hdet : IsUnit (1 + t • K).det := isUnit_iff_ne_zero.mpr ht
      have hMMi : (1 + t • K) * (1 + t • K)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
      have hMiM : (1 + t • K)⁻¹ * (1 + t • K) = 1 := Matrix.nonsing_inv_mul _ hdet
      have hcomm_MN : (1 + t • K) * (1 - t • K) = (1 - t • K) * (1 + t • K) := by
        simp [mul_sub, sub_mul, add_mul, mul_add]
        module
      constructor
      · intro g
        have hKg : K * (ρ g).val = (ρ g).val * K := hKC g
        have hMg : (1 + t • K) * (ρ g).val = (ρ g).val * (1 + t • K) := by
          simp [add_mul, mul_add, hKg]
        have hNg : (1 - t • K) * (ρ g).val = (ρ g).val * (1 - t • K) := by
          simp [sub_mul, mul_sub, hKg]
        have hMig : (1 + t • K)⁻¹ * (ρ g).val = (ρ g).val * (1 + t • K)⁻¹ := by
          calc (1 + t • K)⁻¹ * (ρ g).val
              = (1 + t • K)⁻¹ * ((ρ g).val * (1 + t • K)) * (1 + t • K)⁻¹ := by
                  simp [Matrix.mul_assoc, hMMi]
            _ = (1 + t • K)⁻¹ * ((1 + t • K) * (ρ g).val) * (1 + t • K)⁻¹ := by rw [← hMg]
            _ = (ρ g).val * (1 + t • K)⁻¹ := by simp [← Matrix.mul_assoc, hMiM]
        change (1 - t • K) * (1 + t • K)⁻¹ * (ρ g).val =
          (ρ g).val * ((1 - t • K) * (1 + t • K)⁻¹)
        calc (1 - t • K) * (1 + t • K)⁻¹ * (ρ g).val
            = (1 - t • K) * ((ρ g).val * (1 + t • K)⁻¹) := by simp [Matrix.mul_assoc, hMig]
          _ = (ρ g).val * ((1 - t • K) * (1 + t • K)⁻¹) := by simp [← Matrix.mul_assoc, hNg]
      · have hNTB : (1 - t • K).transpose * B = B * (1 + t • K) := by
          simp [Matrix.transpose_sub, Matrix.transpose_smul, sub_mul, mul_add, hKskew,
            sub_neg_eq_add]
        have hMTB : (1 + t • K).transpose * B = B * (1 - t • K) := by
          simp [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_sub, hKskew]
          module
        have hMiMT : (1 + t • K)⁻¹.transpose * (1 + t • K).transpose = 1 := by
          rw [← Matrix.transpose_mul, hMMi, Matrix.transpose_one]
        change ((1 - t • K) * (1 + t • K)⁻¹).transpose * B * ((1 - t • K) * (1 + t • K)⁻¹) = B
        calc ((1 - t • K) * (1 + t • K)⁻¹).transpose * B * ((1 - t • K) * (1 + t • K)⁻¹)
            = (1 + t • K)⁻¹.transpose * ((1 - t • K).transpose * B) * (1 - t • K) * (1 + t • K)⁻¹ := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (1 + t • K)⁻¹.transpose * B * ((1 + t • K) * (1 - t • K)) * (1 + t • K)⁻¹ := by
                rw [hNTB]; simp [Matrix.mul_assoc]
          _ = (1 + t • K)⁻¹.transpose * B * ((1 - t • K) * (1 + t • K)) * (1 + t • K)⁻¹ := by
                rw [hcomm_MN]
          _ = (1 + t • K)⁻¹.transpose * (B * (1 - t • K)) * ((1 + t • K) * (1 + t • K)⁻¹) := by
                simp [Matrix.mul_assoc]
          _ = (1 + t • K)⁻¹.transpose * (1 + t • K).transpose * B := by
                rw [hMMi, Matrix.mul_one, ← hMTB, Matrix.mul_assoc]
          _ = B := by rw [hMiMT, Matrix.one_mul]
    have hU_inj : Set.InjOn U S := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hd₁ : IsUnit (1 + t₁ • K).det := isUnit_iff_ne_zero.mpr ht₁
      have hd₂ : IsUnit (1 + t₂ • K).det := isUnit_iff_ne_zero.mpr ht₂
      have hcomm₁ : (1 + t₁ • K) * (1 - t₁ • K) = (1 - t₁ • K) * (1 + t₁ • K) := by
        simp [mul_sub, sub_mul, add_mul, mul_add]
        module
      have hmul : (1 - t₁ • K) * (1 + t₂ • K) = (1 + t₁ • K) * (1 - t₂ • K) := by
        have h := congrArg (fun M => (1 + t₁ • K) * M * (1 + t₂ • K)) heq
        have hL : (1 + t₁ • K) * U t₁ * (1 + t₂ • K) = (1 - t₁ • K) * (1 + t₂ • K) := by
          simp only [U]
          calc (1 + t₁ • K) * ((1 - t₁ • K) * (1 + t₁ • K)⁻¹) * (1 + t₂ • K)
              = ((1 + t₁ • K) * (1 - t₁ • K)) * (1 + t₁ • K)⁻¹ * (1 + t₂ • K) := by
                  simp [Matrix.mul_assoc]
            _ = (1 - t₁ • K) * ((1 + t₁ • K) * (1 + t₁ • K)⁻¹) * (1 + t₂ • K) := by
                  rw [hcomm₁]; simp [Matrix.mul_assoc]
            _ = (1 - t₁ • K) * (1 + t₂ • K) := by
                  rw [Matrix.mul_nonsing_inv _ hd₁, Matrix.mul_one]
        have hR : (1 + t₁ • K) * U t₂ * (1 + t₂ • K) = (1 + t₁ • K) * (1 - t₂ • K) := by
          simp only [U]
          calc (1 + t₁ • K) * ((1 - t₂ • K) * (1 + t₂ • K)⁻¹) * (1 + t₂ • K)
              = (1 + t₁ • K) * (1 - t₂ • K) * ((1 + t₂ • K)⁻¹ * (1 + t₂ • K)) := by
                  simp [Matrix.mul_assoc]
            _ = (1 + t₁ • K) * (1 - t₂ • K) := by
                  rw [Matrix.nonsing_inv_mul _ hd₂, Matrix.mul_one]
        rwa [hL, hR] at h
      have hsub : ((2 : k) * (t₂ - t₁)) • K = 0 := by
        have h0 : (1 - t₁ • K) * (1 + t₂ • K) - (1 + t₁ • K) * (1 - t₂ • K) = 0 :=
          sub_eq_zero.mpr hmul
        rw [← h0]
        simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one,
          smul_mul_assoc, mul_smul_comm]
        module
      have hcoef : (2 : k) * (t₂ - t₁) = 0 := (smul_eq_zero.mp hsub).resolve_right hK0
      have h2 : (2 : k) ≠ 0 := two_ne_zero
      have hdiff : t₂ - t₁ = 0 := (mul_eq_zero.mp hcoef).resolve_left h2
      exact (sub_eq_zero.mp hdiff).symm
    have hUS_fin : (U '' S).Finite := hfin.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact hU_mem t ht)
    exact (hS_inf.image hU_inj) hUS_fin
  have hadj_self : ∀ A, C A → adj A = A := by
    intro A hA
    have hadj_TB : (adj A).transpose * B = B * A := by
      rcases hsym with hBT | hBT
      · have hBiT' : Bi.transpose = Bi := by
          calc Bi.transpose = Bi.transpose * 1 := by simp
            _ = Bi.transpose * (B * Bi) := by rw [hBBi]
            _ = Bi.transpose * B.transpose * Bi := by rw [hBT, ← Matrix.mul_assoc]
            _ = Bi := by rw [hBiT, Matrix.one_mul]
        calc (adj A).transpose * B
            = B.transpose * A * Bi.transpose * B := by simp [adj, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = B * A * Bi * B := by rw [hBT, hBiT']
          _ = B * A := by simp [Matrix.mul_assoc, hBiB]
      · have hBiT' : Bi.transpose = -Bi := by
          calc Bi.transpose = Bi.transpose * 1 := by simp
            _ = Bi.transpose * (B * Bi) := by rw [hBBi]
            _ = -(Bi.transpose * B.transpose * Bi) := by
                  conv_lhs => rw [show B = -B.transpose by rw [hBT, neg_neg]]
                  simp [← Matrix.mul_assoc]
            _ = -Bi := by rw [hBiT, Matrix.one_mul]
        calc (adj A).transpose * B
            = B.transpose * A * Bi.transpose * B := by simp [adj, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (-B) * A * (-Bi) * B := by rw [hBT, hBiT']
          _ = B * A * (Bi * B) := by simp [Matrix.mul_assoc]
          _ = B * A := by rw [hBiB, Matrix.mul_one]
    have hK0 : A - adj A = 0 := hskew_zero (A - adj A)
      (fun g => by
        change (A - adj A) * (ρ g).val = (ρ g).val * (A - adj A)
        simp [sub_mul, mul_sub, show A * (ρ g).val = (ρ g).val * A from hA g,
          show adj A * (ρ g).val = (ρ g).val * adj A from hadj_C hA g])
      (by
        rw [Matrix.transpose_sub, sub_mul, hadj_TB, ← hB_adj A]
        simp [mul_sub, neg_mul]
        abel)
    exact (sub_eq_zero.mp hK0).symm
  have hself : ∀ A, C A → A.transpose * B = B * A := by
    intro A hA
    rw [← hB_adj A, hadj_self A hA]
  refine ⟨hself, ?_, ?_⟩
  · intro A D hA hD
    have hAD : C (A * D) := fun g => (hA g).mul_left (hD g)
    change A * D = D * A
    calc A * D = adj (A * D) := (hadj_self (A * D) hAD).symm
      _ = adj D * adj A := hadj_mul A D
      _ = D * A := by rw [hadj_self D hD, hadj_self A hA]
  · intro P hPC hPP x hx horth
    funext i
    let z : I → k := Bi.mulVec (Pi.single i 1)
    let y : I → k := P.mulVec z
    have hPy : P.mulVec y = y := by
      simp only [y, Matrix.mulVec_mulVec, hPP]
    have h0 : dotProduct x (B.mulVec y) = 0 := horth y hPy
    have hcalc : dotProduct x (B.mulVec y) = x i := by
      calc dotProduct x (B.mulVec y)
          = dotProduct x ((B * P).mulVec z) := by simp [y, Matrix.mulVec_mulVec]
        _ = dotProduct x ((P.transpose * B).mulVec z) := by rw [hself P hPC]
        _ = dotProduct x (P.transpose.mulVec (B.mulVec z)) := by simp [Matrix.mulVec_mulVec]
        _ = dotProduct (P.mulVec x) (B.mulVec z) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = dotProduct x (B.mulVec z) := by rw [hx]
        _ = dotProduct x ((B * Bi).mulVec (Pi.single i 1)) := by
              rw [show B.mulVec z = (B * Bi).mulVec (Pi.single i 1) from
                Matrix.mulVec_mulVec (Pi.single i 1) B Bi]
        _ = dotProduct x (Pi.single i 1) := by rw [hBBi, Matrix.one_mulVec]
        _ = x i := by simp
    exact hcalc.symm.trans h0
