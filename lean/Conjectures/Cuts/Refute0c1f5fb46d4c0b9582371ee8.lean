import Mathlib
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Example

noncomputable section
open LocalTau AT2 AT2.Ex
local instance locDec : DecidableEq LocalTau.F := LocalTau.decF
local instance locDvr : IsDiscreteValuationRing LocalTau.Ainf := LocalTau.dvr
local instance locFrac : IsFractionRing LocalTau.Ainf LocalTau.F := LocalTau.frac
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4096 in

theorem Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8 : ¬ (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (n : ℕ), 1 ≤ n →
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  {/- 逐处取整 -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- 乘法封闭 -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- 乘法单位 -/one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩
   /- 加法封闭 -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- 加法单位 -/zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
   /- 取负封闭 -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin n) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let scalarGL : Aˣ →* G :=
  { toFun := fun z => Units.mk (Matrix.diagonal (fun _ : Fin n => (z : A))) (Matrix.diagonal (fun _ : Fin n => z.inv))
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.val_inv)
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.inv_val)
    map_one' := by apply Units.ext; exact Matrix.diagonal_one
    map_mul' := fun a b => by apply Units.ext; exact (Matrix.diagonal_mul_diagonal (fun _ : Fin n => (a : A)) (fun _ : Fin n => (b : A))).symm }
let U : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, j < i → u.val i j = 0) }
let U_F : Subgroup U := G_F.comap U.subtype
let U_O : Subgroup U := K0.comap U.subtype
∀ (ω : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω a : ℂ)‖ = 1) →
let isCuspAt : Subgroup G → (G → ℂ) → Prop := fun K f =>
  K ≤ K0 ∧ (K.subgroupOf K0).FiniteIndex ∧
  (∀ γ ∈ G_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z : Aˣ, ∀ g : G, f (scalarGL z * g) = (ω z : ℂ) * f g) ∧
  (∀ r : ℕ, 1 ≤ r → r < n →
    let N_r : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, i ≠ j → ¬ (i.1 < r ∧ r ≤ j.1) → u.val i j = 0) }
    let N_rF : Subgroup N_r := G_F.comap N_r.subtype
    ∀ g : G,
      let H_g : Subgroup N_r := N_rF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N_r.subtype)
      ∀ S : Finset (N_r ⧸ H_g), (∀ x : N_r ⧸ H_g, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let isSmoothCusp : (G → ℂ) → Prop := fun f => ∃ K : Subgroup G, isCuspAt K f
let rAct : G → (G → ℂ) → (G → ℂ) := fun h f g => f (g * h)
(∀ (ψ : AddChar A ℂ),
  (∀ x : F, ψ (diagEmb x) = 1) →
  (∃ a : Aˣ, ∀ y ∈ O_A, ψ ((a : A) * y) = 1) →
  (∃ x : A, ψ x ≠ 1) →
  let ψU : U → ℂ := fun u =>
    Finset.prod Finset.univ (fun i : Fin (n - 1) =>
      ψ (u.1.val ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩))
  ∃ W : (G → ℂ) → G → ℂ,
    (∀ f : G → ℂ, isSmoothCusp f → ∀ g : G,
      ∃ (U0 : Subgroup U) (S : Finset U),
        U0 ≤ U_O ∧ (U0.subgroupOf U_O).FiniteIndex ∧
        (∀ u : U, ∀ γ ∈ U_F, u⁻¹ * γ * u ∈ U0 → γ = 1) ∧
        (∀ u : U, ∀ u0 ∈ U0, f ((u * u0).1 * g) * star (ψU (u * u0)) = f (u.1 * g) * star (ψU u)) ∧
        (∀ u : U, ∃! s ∈ S, ∃ γ ∈ U_F, ∃ u0 ∈ U0, u = γ * s * u0) ∧
        W f g = ((S.card : ℂ)⁻¹) * Finset.sum S (fun s => f (s.1 * g) * star (ψU s))) ∧
    (∀ f : G → ℂ, isSmoothCusp f → (∃ g : G, f g ≠ 0) → ∃ g : G, W f g ≠ 0) ∧
    (∀ f₁ f₂ : G → ℂ, isSmoothCusp f₁ → isSmoothCusp f₂ → W f₁ = W f₂ → f₁ = f₂)) ∧
(∀ (V₁ V₂ : Submodule ℂ (G → ℂ)),
  (∀ f ∈ V₁, isSmoothCusp f) → (∀ f ∈ V₂, isSmoothCusp f) →
  (∀ h : G, ∀ f ∈ V₁, rAct h f ∈ V₁) → (∀ h : G, ∀ f ∈ V₂, rAct h f ∈ V₂) →
  (Nontrivial V₁ ∧ ∀ W : Submodule ℂ (G → ℂ), W ≤ V₁ → (∀ h : G, ∀ f ∈ W, rAct h f ∈ W) → W = ⊥ ∨ W = V₁) →
  (Nontrivial V₂ ∧ ∀ W : Submodule ℂ (G → ℂ), W ≤ V₂ → (∀ h : G, ∀ f ∈ W, rAct h f ∈ W) → W = ⊥ ∨ W = V₂) →
  ∀ (Sbad : Finset FinP) (φ₁ : G → ℂ) (φ₂ : G → ℂ),
    φ₁ ∈ V₁ → φ₁ ≠ 0 → φ₂ ∈ V₂ → φ₂ ≠ 0 →
    (∀ v : FinP, v ∉ Sbad →
      let Gv := Matrix.GeneralLinearGroup (Fin n) (v.adicCompletion F)
      let Kv : Subgroup Gv := (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range
      ∀ (ιv : Gv →* G),
        (∀ (x : Gv) (i j : Fin n),
          ((ιv x).val i j).1 v = x.val i j ∧
          (∀ v' : FinP, v' ≠ v → ((ιv x).val i j).1 v' = if i = j then 1 else 0) ∧
          (∀ w : InfP, ((ιv x).val i j).2 w = if i = j then 1 else 0)) →
        (∀ h ∈ Kv, rAct (ιv h) φ₁ = φ₁ ∧ rAct (ιv h) φ₂ = φ₂) ∧
        ∀ (ker : Gv → ℂ),
          (∀ k₁ ∈ Kv, ∀ k₂ ∈ Kv, ∀ x : Gv, ker (k₁ * x * k₂) = ker x) →
          Set.Finite { c : Gv ⧸ Kv | ker (Quotient.out c) ≠ 0 } →
          ∃ c : ℂ,
            (∀ g : G, (∑' x : Gv ⧸ Kv, ker (Quotient.out x) * φ₁ (g * ιv (Quotient.out x))) = c * φ₁ g) ∧
            (∀ g : G, (∑' x : Gv ⧸ Kv, ker (Quotient.out x) * φ₂ (g * ιv (Quotient.out x))) = c * φ₂ g)) →
    V₁ = V₂)) := by
  intro claim
  have h := (claim k F Ainf regular 2 (by decide) (1 : Aˣ →* ℂˣ)
    (by intro a; simp)).2
  apply M.distinct C
  refine h (Cyc M.p) (Cyc (M.twist C).p) ?_ ?_ (stable_cyc _) (stable_cyc _)
    M.irreducible (M.twist C).irreducible {v0} M.p (M.twist C).p
    (cyc_mem _) M.p_ne (cyc_mem _) (M.twist C).p_ne ?_
  · exact cusp M rfl rfl flips
  · exact cusp (M.twist C) rfl rfl (M.twist_flips C flips unip)
  · intro v hv _Gv _Kv ι hι
    have hn : v ≠ v0 := by simpa only [Finset.mem_singleton] using hv
    have hg : M.Good (LocalHecke.Kv v) ι :=
      ⟨LocalHecke.kv_tau hn ι hι, LocalHecke.kv_conj ι hι⟩
    exact M.hecke_twist C hg (fun x => trivial_infty _ (fun i j => (hι x i j).2.2))

end
