import Mathlib

set_option maxHeartbeats 400000 in
theorem AC.coeffComp : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let I := Fin n
    let M := Matrix I I k
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    ∀ (G H : Subgroup Mˣ) (σ : D) (f : G →* H) (a : Γ → H) (ρ : Γ → G),
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle G σ ρ →
    (∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ g ∈ W, ∀ i j, (ρ g).val.val i j ∈ A) →
    (∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ g ∈ W, ∀ i j, (a g).val.val i j ∈ A) →
    ∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ g ∈ W, ∀ i j, (f (ρ g) * a g).val.val i j ∈ A) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed
    action ss twistSS cocycle G H σ f a ρ hf hρ h1 h2
  obtain ⟨A, ha, hA⟩ := h1
  obtain ⟨L, hl, hL⟩ := h2
  have he : (1 : Γ) ∈ W := ⟨0, Or.inl (by intro x _; rw [pow_zero, pow_one]; rfl)⟩
  have cancel (x : Mˣ) : x.inv * x.val = 1 := Units.inv_mul x
  have hunit : (ρ 1).val.val = 1 := by
    have h := hρ 1 he 1 he
    have hn : act σ 1 (ρ 1).val.val = (ρ 1).val.val := by
      ext i j
      simp only [act, inv_one, map_one, Matrix.of_apply]
      rfl
    rw [one_mul, hn] at h
    have hh := congrArg (fun y : M => (ρ 1).val.inv * y) h
    rw [← mul_assoc, cancel, one_mul] at hh
    exact hh.symm
  have hW (g : Γ) (hg : g ∈ W) : g⁻¹ ∈ W := by
    obtain ⟨d, h⟩ := hg
    exact ⟨d, h.elim (fun e => Or.inr (by rw [inv_inv]; exact e)) Or.inl⟩
  have hinv (g : Γ) (hg : g ∈ W) : (ρ g).val.inv = act σ g (ρ g⁻¹).val.val := by
    have hv := hW g hg
    have h := hρ g hg _ hv
    rw [mul_inv_cancel, hunit] at h
    have hh := congrArg (fun y : M => (ρ g).val.inv * y) h
    rw [mul_one, ← mul_assoc, cancel, one_mul] at hh
    exact hh
  choose b hb using hf
  have hfg : A.FG := Subalgebra.fg_of_fg_toSubmodule
    (Module.Finite.iff_fg (N := A.toSubmodule) |>.mp ha)
  have lfg : L.FG := Subalgebra.fg_of_fg_toSubmodule
    (Module.Finite.iff_fg (N := L.toSubmodule) |>.mp hl)
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨t, ht⟩ := lfg
  let C : Set k := ⋃ i, ⋃ j, ((b i j).coeffs : Set k)
  have hc : C.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (b i j).coeffs.finite_toSet
  let S := (↑s : Set k) ∪ (↑t : Set k) ∪ C
  let R := Algebra.adjoin (Padic l) S
  have hAR : A ≤ R := by
    rw [← hs]
    exact Algebra.adjoin_mono (fun _ h => Or.inl (Or.inl h))
  have hLR : L ≤ R := by
    rw [← ht]
    exact Algebra.adjoin_mono (fun _ h => Or.inl (Or.inr h))
  refine ⟨R, Algebra.finite_adjoin_of_finite_of_isIntegral
    ((s.finite_toSet.union t.finite_toSet).union hc)
    (fun z _ => Algebra.IsIntegral.isIntegral z), ?_⟩
  intro g hg i j
  have hco (z : Bool × I × I) : coord (ρ g).val z ∈ R := by
    dsimp only [coord]
    split
    · exact hAR (hA g hg _ _)
    rw [hinv g hg]
    have hv := hW g hg
    exact hAR (hA g⁻¹ hv (σ g⁻¹ z.2.1) (σ g⁻¹ z.2.2))
  change ((f (ρ g)).val.val * (a g).val.val) i j ∈ R
  rw [Matrix.mul_apply]
  refine R.sum_mem fun u _ => R.mul_mem ?_ (hLR (hL g hg u j))
  rw [hb]
  apply MvPolynomial.eval_mem _ hco
  intro m hm
  apply Algebra.subset_adjoin
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
    ⟨u, MvPolynomial.mem_coeffs_iff.mpr ⟨m, hm, rfl⟩⟩⟩)
