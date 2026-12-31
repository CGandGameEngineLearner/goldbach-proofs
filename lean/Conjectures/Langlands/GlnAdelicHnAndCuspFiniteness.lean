import Conjectures.Langlands.GlnAdelicHnAndCuspFiniteness.Lattices

open AdelicHN

set_option maxHeartbeats 1600000 in
theorem Conjectures.Langlands.GlnAdelicHnAndCuspFiniteness : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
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
  {/- integral -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
  /- products -/ mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
  /- identity -/ one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩
  /- addition -/ add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
  /- zero     -/ zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
  /- negation -/ neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin n) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let scalarGL : Aˣ →* G :=
  { toFun := fun z => Units.mk (Matrix.diagonal (fun _ : Fin n => (z : A))) (Matrix.diagonal (fun _ : Fin n => z.inv))
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.val_inv)
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.inv_val)
    map_one' := by
      apply Units.ext
      exact Matrix.diagonal_one
    map_mul' := fun a b => by
      apply Units.ext
      exact (Matrix.diagonal_mul_diagonal (fun _ : Fin n => (a : A)) (fun _ : Fin n => (b : A))).symm }
let Z_A : Subgroup G := scalarGL.range
let resDegFin : FinP → ℕ := fun v => Nat.log (Fintype.card k) (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log (Fintype.card k) (Nat.card (Ainf ⧸ w.asIdeal))
∃! (degOf : G → Submodule F (Fin n → F) → ℤ),
  (∀ (g : G) (W : Submodule F (Fin n → F)) (d : ℕ) (b : Module.Basis (Fin d) F W),
    ∀ (Bfin : ∀ v : FinP, Matrix.GeneralLinearGroup (Fin d) (v.adicCompletion F))
      (Binf : ∀ w : InfP, Matrix.GeneralLinearGroup (Fin d) (w.adicCompletion F))
      (cfin : FinP → ℤ) (cinf : InfP → ℤ),
      (∀ v : FinP, ∀ y : Fin d → v.adicCompletion F,
        (∃ u : Fin n → v.adicCompletionIntegers F,
          Matrix.mulVec (g.val.map (fun a : A => a.1 v)) (fun i => (u i : v.adicCompletion F)) =
            fun i => Finset.sum Finset.univ (fun j : Fin d => (Matrix.mulVec (Bfin v).val y j) * algebraMap F (v.adicCompletion F) ((b j).1 i))) ↔
        (∀ j : Fin d, y j ∈ v.adicCompletionIntegers F)) →
      (∀ w : InfP, ∀ y : Fin d → w.adicCompletion F,
        (∃ u : Fin n → w.adicCompletionIntegers F,
          Matrix.mulVec (g.val.map (fun a : A => a.2 w)) (fun i => (u i : w.adicCompletion F)) =
            fun i => Finset.sum Finset.univ (fun j : Fin d => (Matrix.mulVec (Binf w).val y j) * algebraMap F (w.adicCompletion F) ((b j).1 i))) ↔
        (∀ j : Fin d, y j ∈ w.adicCompletionIntegers F)) →
      (∀ v : FinP, Valued.v (Matrix.det (Bfin v).val) = WithZero.exp (-(cfin v))) →
      (∀ w : InfP, Valued.v (Matrix.det (Binf w).val) = WithZero.exp (-(cinf w))) →
      degOf g W = -(∑' v : FinP, (resDegFin v : ℤ) * cfin v) - (∑' w : InfP, (resDegInf w : ℤ) * cinf w)) ∧
  (∀ (g : G),
    ∃! (flag : List (Submodule F (Fin n → F))),
      flag.head? = some ⊥ ∧ flag.getLast? = some ⊤ ∧
      (∀ i : ℕ, ∀ h : i + 1 < flag.length, flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h) < flag[i + 1]'h) ∧
      (∀ i : ℕ, ∀ h1 : i + 1 < flag.length, ∀ h2 : i + 2 < flag.length,
        let U := flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h1)
        let V := flag[i + 1]'h1
        let W := flag[i + 2]'h2
        ((degOf g V - degOf g U : ℚ) / ((Module.finrank F V - Module.finrank F U : ℕ) : ℚ)) >
        ((degOf g W - degOf g V : ℚ) / ((Module.finrank F W - Module.finrank F V : ℕ) : ℚ))) ∧
      (∀ i : ℕ, ∀ h1 : i + 1 < flag.length,
        let U := flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h1)
        let V := flag[i + 1]'h1
        ∀ X : Submodule F (Fin n → F), U < X → X ≤ V →
          ((degOf g X - degOf g U : ℚ) / ((Module.finrank F X - Module.finrank F U : ℕ) : ℚ)) ≤
          ((degOf g V - degOf g U : ℚ) / ((Module.finrank F V - Module.finrank F U : ℕ) : ℚ)))) ∧
  (∀ (D : ℤ) (B : ℚ),
    ∃ S : Finset G, ∀ g : G, degOf g ⊤ = D →
      (∀ W : Submodule F (Fin n → F), ⊥ < W → W < ⊤ →
        ((degOf g W : ℚ) / (Module.finrank F W : ℚ)) - ((degOf g ⊤ : ℚ) / (n : ℚ)) ≤ B) →
      ∃ γ ∈ G_F, ∃ s ∈ S, ∃ h ∈ K0, g = γ * s * h) ∧
  (∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
    ∀ (ω : Aˣ →* ℂˣ),
    let isCusp : (G → ℂ) → Prop := fun f =>
      (∀ γ ∈ G_F, ∀ g : G, f (γ * g) = f g) ∧
      (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
      (∀ z : Aˣ, ∀ g : G, f (scalarGL z * g) = (ω z : ℂ) * f g) ∧
      (∀ r : ℕ, 1 ≤ r → r < n →
        let N_r : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, i ≠ j → ¬ (i.1 < r ∧ r ≤ j.1) → u.val i j = 0) }
        let N_rF : Subgroup N_r := G_F.comap N_r.subtype
        ∀ g : G,
          let H_g : Subgroup N_r := N_rF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N_r.subtype)
          ∀ S : Finset (N_r ⧸ H_g), (∀ x : N_r ⧸ H_g, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
    (∃ B_fin : Finset G, ∀ f : G → ℂ, isCusp f → ∀ g : G, f g ≠ 0 → ∃ γ ∈ G_F, ∃ z ∈ Z_A, ∃ b ∈ B_fin, ∃ h ∈ K, g = γ * z * b * h) ∧
    (∃ m : ℕ, ∃ basis : Fin m → (G → ℂ), (∀ i, isCusp (basis i)) ∧
      ∀ f : G → ℂ, isCusp f → ∃ c : Fin m → ℂ, ∀ g : G, f g = Finset.sum Finset.univ (fun i => c i * basis i g)))) := by
  intro k _ _ F _ _ _ _ _ _ Ainf _ _ dec hs n hn Afin FinP InfP A O G K0 diagEmb G_F scalarGL Z_A q t
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have := infFinite Ainf hs
  have hp := principal_zero k F Ainf hs
  let D : G → Space F n → ℤ := degree q t
  have : Infinite F := Infinite.of_injective _ (FunctionField.algebraMap_injective k F)
  have hpart : partProperty Afin Ainf F := polynomial_part k F Ainf hs
  obtain ⟨u,hu⟩ := uniformScale_exists (R := Afin) (S := Ainf) (F := F)
  have hf : frameProperty n u D := lattice_reduction q t n hp (weight_pos k F Ainf hs)
    (fin_residues k F) (inf_residues k F Ainf hs) hpart hu
  obtain ⟨d,S,a,C,ha,hdata,hz,hkill⟩ :=
    reduction_of_frame hpart hu D hf scalarGL (fun _ => Units.ext rfl)
  refine ⟨D,⟨degree_spec q t hp,fun g => filtration (D g) (supermodular q t hp g)
    (degree_bdd q t hp g), bounded_cover_of_frame G_F K0 d D S a C ha hdata,?_⟩,
    fun E h => degreeUnique q t (degree_spec q t hp) h.1⟩
  intro K hk hidx ω
  obtain ⟨c,hc,hgap⟩ := hkill K hk hidx
  have cover : ∀ g : G, ∃ m : Fin n → ℤ, Monotone m ∧
      ∃ γ ∈ G_F, ∃ b ∈ S, ∃ k ∈ K0, g = γ * d m * b * k := by
    intro g
    obtain ⟨m,hm,_,_,ht⟩ := hdata g
    exact ⟨m,hm,ht⟩
  exact cusp_of_reduction G_F K0 K scalarGL ω hidx
    (reduction_of_gap G_F K0 K scalarGL d hz S cover c hc hgap)
