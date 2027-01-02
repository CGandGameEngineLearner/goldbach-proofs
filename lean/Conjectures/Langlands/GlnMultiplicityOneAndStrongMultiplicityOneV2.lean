import Conjectures.Langlands.GlnMultiplicityOneAndStrongMultiplicityOneV2.Hecke

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

open LanglandsAutomorphic.GodementJacquetCS.Whittaker
variable {v : HeightOneSpectrum R} {ψ : AddChar (Adele R S F) ℂ} {d B : (Adele R S F)ˣ}
    {f g : Gr (Adele R S F) n → ℂ} {y z : Gr (Adele R S F) n}
    {M : UMean (Adele R S F) n 0}

theorem good_of_frozen (T : Finset (HeightOneSpectrum R)) (φ₁ φ₂ : Gr (Adele R S F) n → ℂ)
    (h : ∀ v : HeightOneSpectrum R, v ∉ T →
      let Gv := Matrix.GeneralLinearGroup (Fin n) (v.adicCompletion F)
      let Kv : Subgroup Gv := (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range
      ∀ (ιv : Gv →* Gr (Adele R S F) n),
        (∀ (x : Gv) (i j : Fin n),
          ((ιv x).val i j).1 v = x.val i j ∧
          (∀ v' : HeightOneSpectrum R, v' ≠ v → ((ιv x).val i j).1 v' = if i = j then 1 else 0) ∧
          (∀ w : HeightOneSpectrum S, ((ιv x).val i j).2 w = if i = j then 1 else 0)) →
        (∀ a ∈ Kv, right (ιv a) φ₁ = φ₁ ∧ right (ιv a) φ₂ = φ₂) ∧
        ∀ (ker : Gv → ℂ),
          (∀ k₁ ∈ Kv, ∀ k₂ ∈ Kv, ∀ x : Gv, ker (k₁ * x * k₂) = ker x) →
          Set.Finite { c : Gv ⧸ Kv | ker (Quotient.out c) ≠ 0 } →
          ∃ c : ℂ,
            (∀ g, (∑' x : Gv ⧸ Kv, ker (Quotient.out x) * φ₁ (g * ιv (Quotient.out x))) = c * φ₁ g) ∧
            (∀ g, (∑' x : Gv ⧸ Kv, ker (Quotient.out x) * φ₂ (g * ιv (Quotient.out x))) = c * φ₂ g)) :
    Good φ₁ φ₂ := by
  unfold Good
  filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
  have hh := h v hv (insertAt S v) (by
    intro x i j
    refine ⟨gl_entry i j (at_self (S := S) x),fun p hp => ?_,fun w => ?_⟩
    · exact (gl_entry i j (at_away (S := S) x p hp)).trans Matrix.one_apply
    exact (gl_entry i j (at_inf (S := S) x w)).trans Matrix.one_apply)
  unfold Local.Common
  rw [← Local.compact_eq]
  exact hh
end
end GlobalGL

open GlobalGL AdelicHN IsDedekindDomain

set_option maxHeartbeats 4800000 in
theorem Conjectures.Langlands.GlnMultiplicityOneAndStrongMultiplicityOneV2 :
∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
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
  {/- elements -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- products -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- identity -/one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩
   /- addition -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- zero     -/zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
   /- negation -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin n) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let IsOpenK : Subgroup G → Prop := fun K =>
  K ≤ K0 ∧ ∃ (S : Finset FinP) (m : ℕ), 1 ≤ m ∧
    ∀ g : G, g ∈ K0 →
      (∀ v ∈ S, ∀ i j : Fin n, Valued.v ((g.val i j).1 v - (if i = j then 1 else 0)) ≤ WithZero.coe (Multiplicative.ofAdd (-(m : ℤ)))) →
      (∀ w : InfP, ∀ i j : Fin n, Valued.v ((g.val i j).2 w - (if i = j then 1 else 0)) ≤ WithZero.coe (Multiplicative.ofAdd (-(m : ℤ)))) →
      g ∈ K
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
  IsOpenK K ∧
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
        U0 ≤ U_O ∧ (∃ K : Subgroup G, IsOpenK K ∧ K.comap U.subtype ≤ U0) ∧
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
    V₁ = V₂) := by
  intro k _ _ F _ _ _ _ _ _ Ainf _ _ dec hs n hn Afin FinP InfP A O G K0 IsOpenK diagEmb G_F scalarGL U U_F U_O ω hω isCuspAt isSmoothCusp rAct
  have hinf := infFinite Ainf hs
  have hv := weight_pos k F Ainf hs
  have : Nonempty (HeightOneSpectrum Ainf) := by
    by_contra! no
    simp [delta] at hv
  have : Infinite F := Infinite.of_injective _ (FunctionField.algebraMap_injective k F)
  have : Infinite (HeightOneSpectrum Afin) := by
    apply finite_places k
    intro a b hab
    apply FunctionField.algebraMap_injective k F
    rw [IsScalarTower.algebraMap_apply (Polynomial k) Afin F a,
      IsScalarTower.algebraMap_apply (Polynomial k) Afin F b,hab]
  let _ : Module k A := Module.compHom A
    (diagEmb.comp ((algebraMap (Polynomial k) F).comp Polynomial.C))
  obtain ⟨L⟩ := adeleLattice (principal_zero k F Ainf hs) hv (fin_residues k F)
    (inf_residues k F Ainf hs) (polynomial_part k F Ainf hs)
  have cusp (f) (hf : isSmoothCusp f) : Cuspidal O diagEmb f := by
    obtain ⟨K,hk,ha,hr,_,hz⟩ := hf
    exact cusp_from_level L ((open_at_iff K).mp hk) ha hr hz
  constructor
  · intro ψ ht hb hne ψU
    obtain ⟨d,hd⟩ := hb
    have h : Rational diagEmb ψ d O := by
      refine ⟨ht,fun x hx => ?_⟩
      obtain ⟨a,ha,rfl⟩ := tub.mp hx
      exact hd a ha
    have hψ : ψ ≠ 0 := AddChar.ne_zero_iff.mpr hne
    obtain ⟨M⟩ := tower_mean (A := A) (n := n) (r := 0) k
    refine ⟨coeff M ψ,fun f hf g => ?_,?_,?_⟩
    · have hh := realization (cusp f hf).invariant (cusp f hf).smooth h L g M
      dsimp only at hh
      rw [UC.full] at hh
      obtain ⟨U₀,S,hu,⟨K,hk,hk'⟩,h₁,h₂,h₃,h₄⟩ := hh
      exact ⟨U₀,S,hu,⟨K,(open_at_iff K).mpr hk,hk'⟩,h₁,h₂,h₃,h₄⟩
    · rintro f hf ⟨g,hg⟩
      obtain ⟨v,_,e⟩ := detection k hn L (cusp f hf) h hψ M g hg
      exact ⟨v*g,e⟩
    exact fun f f' hf hf' => injective_coeff k hn L h hψ M (cusp f hf) (cusp f' hf')
  intro V W cv cw sv sw iv iw T f g hf nf hg ng he
  exact strong k hn L (fun a ha => cusp a (cv a ha)) (fun a ha => cusp a (cw a ha))
    sv sw iv iw hf nf hg ng (good_of_frozen T f g he)
