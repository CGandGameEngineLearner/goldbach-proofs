-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 669cd8b3d0d8f4e550f7170fb2eb79be8f43a1ddf88fe3ebc7769fb242583949.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryCellC
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Local

open V4UMPA

/-- Conjugating a prime, reductive matrix subgroup preserves primality of `vanIdeal` and reductivity. -/
private lemma conj_prime_and_red {E : Type} [Field E] {n : ℕ}
    (bE : (Matrix (Fin n) (Fin n) E)ˣ)
    (G₁E P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP_eq : P = G₁E.map (MulAut.conj bE).toMonoidHom)
    (hG₁_irr : ∀ a b, a * b ∈ vanIdeal G₁E → a ∈ vanIdeal G₁E ∨ b ∈ vanIdeal G₁E)
    (hG₁_red : ∀ N : Subgroup G₁E, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) :
    (vanIdeal P).IsPrime ∧
    (∀ N : Subgroup P, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) := by
  have hP_prime : (vanIdeal P).IsPrime := by
    refine ⟨fun h1 => one_ne_zero (by
      have h0 : MvPolynomial.eval (matPt (1 : (Matrix (Fin n) (Fin n) E)ˣ))
          (1 : MvPolynomial (Bool × Fin n × Fin n) E) = 0 :=
        (h1 ▸ Submodule.mem_top : (1 : MvPolynomial (Bool × Fin n × Fin n) E) ∈ vanIdeal P) 1 P.one_mem
      rwa [map_one] at h0), fun {a b} hab => ?_⟩
    have hconj : ∀ q : MvPolynomial (Bool × Fin n × Fin n) E,
        q ∈ vanIdeal P ↔ conjPoly bE q ∈ vanIdeal G₁E := fun q =>
      ⟨fun hq z hz => by
        have h := eval₂_conjPoly (RingHom.id E) bE z q
        rw [show MvPolynomial.eval (matPt z) (conjPoly bE q) =
          MvPolynomial.eval₂ (RingHom.id E) (matPt z) (conjPoly bE q) from rfl, h]
        exact hq _ (by rw [hP_eq]; exact ⟨z, hz, rfl⟩),
       fun hq y hy => by
        rw [hP_eq] at hy; obtain ⟨z, hz, rfl⟩ := hy
        have h := eval₂_conjPoly (RingHom.id E) bE z q
        exact h.symm.trans (hq z hz)⟩
    have hmul : conjPoly bE a * conjPoly bE b ∈ vanIdeal G₁E := by
      have : conjPoly bE (a * b) = conjPoly bE a * conjPoly bE b := map_mul (MvPolynomial.bind₁ _) a b
      rw [← this]; exact (hconj _).mp hab
    rcases hG₁_irr _ _ hmul with ha | hb
    · exact Or.inl ((hconj a).mpr ha)
    · exact Or.inr ((hconj b).mpr hb)
  have hP_red : ∀ N : Subgroup P, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥ := by
    intro N hN hnil
    let e_P : G₁E ≃* P := (MulEquiv.subgroupMap (MulAut.conj bE) G₁E).trans (MulEquiv.subgroupCongr hP_eq.symm)
    let N₁ : Subgroup G₁E := N.comap e_P.toMonoidHom
    have hN₁_norm : N₁.Normal := Subgroup.Normal.comap hN e_P.toMonoidHom
    have hN₁_nil : ∀ g ∈ N₁, (g.val.val - 1) ^ n = 0 := fun g hg => by
      have h := hnil (e_P g) hg
      have hmat : ((e_P g).val.val - 1) = bE.val * (g.val.val - 1) * bE.inv := by
        change bE.val * g.val.val * bE.inv - 1 = _
        have h1 : bE.val * 1 * bE.inv = 1 := by rw [Matrix.mul_one, bE.val_inv]
        rw [Matrix.mul_sub, Matrix.sub_mul, h1]
      have hpow : ∀ k0 : ℕ, (bE.val * (g.val.val - 1) * bE.inv) ^ k0 =
          bE.val * (g.val.val - 1) ^ k0 * bE.inv := fun k0 => by
        induction k0 with
        | zero => simp
        | succ k0 ih =>
          rw [pow_succ, ih, pow_succ]
          calc bE.val * (g.val.val - 1) ^ k0 * bE.inv * (bE.val * (g.val.val - 1) * bE.inv)
              = bE.val * (g.val.val - 1) ^ k0 * (bE.inv * bE.val) * (g.val.val - 1) * bE.inv := by
                simp only [Matrix.mul_assoc]
            _ = bE.val * ((g.val.val - 1) ^ k0 * (g.val.val - 1)) * bE.inv := by
                rw [bE.inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmat, hpow n] at h
      have := congrArg (fun X => bE.inv * X * bE.val) h
      simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, ← Matrix.mul_assoc bE.inv,
        bE.inv_val, Matrix.one_mul, Matrix.mul_one] using this
    have hbot : N₁ = ⊥ := hG₁_red N₁ hN₁_norm hN₁_nil
    ext x; constructor
    · intro hx
      have hmem : e_P.symm x ∈ N₁ := by change e_P (e_P.symm x) ∈ N; rwa [MulEquiv.apply_symm_apply]
      have h1 : e_P.symm x = 1 := by rwa [hbot, Subgroup.mem_bot] at hmem
      have : x = 1 := by rw [← e_P.apply_symm_apply x, h1, map_one]
      exact Subgroup.mem_bot.mpr this
    · rintro rfl; exact N.one_mem
  exact ⟨hP_prime, hP_red⟩

/-- Steps 4-5 of Domino 1 factored out so the entry theorem runs well under 200k heartbeats. -/
private lemma run_step45_d1
    {p n m r : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hg : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (matPt x) f = 0)
    (hirr : ∀ f h, (∀ g ∈ G, MvPolynomial.eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (matPt g) f = 0) ∨ (∀ g ∈ G, MvPolynomial.eval (matPt g) h = 0))
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hH : ∀ x, x ∈ H ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion | ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)})
    (ι_B : AlgebraicClosure (ZMod p) →+* AlgebraicClosure F)
    (G₀ : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (b₁ : (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (G₁E P : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hP_eq_S : ∀ z, z ∈ P ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt z) f = 0)
    (hP_eq_G1 : P = G₁E.map (MulAut.conj (um ((IAN.inc V).comp ι_B) b₁)).toMonoidHom)
    (hM_G₁E : SatakeData.model G₁E w₁ R₀)
    (hvan_G : vanIdeal G = Ideal.map (MvPolynomial.map ι_B) (vanIdeal G₀))
    (hvan_P_G : vanIdeal P = Ideal.map (MvPolynomial.map (IAN.inc V)) (vanIdeal G))
    (π : ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hπ_irr : Irreducible π)
    (hO_dvr : IsDiscreteValuationRing ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hO_comp : IsAdicComplete (IsLocalRing.maximalIdeal ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hπ_ne : π.val.val ≠ 0)
    (hπ_lt : Valued.v (R := V.valuation.Completion) π.val.val < 1)
    (hval_D_int : ∀ x : Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x))),
      x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0)
    (hval_D_nat : ∀ x : Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x))),
      x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))) ^ k0 * x ∈
        ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
          (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype).toSubring)
    (hcof : ∀ γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀, 0 < γ →
      ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ)
    (ρ : H →* (Matrix (Fin m) (Fin m) (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))))ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m)
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype).subtype (matPt (ρ x)) f = 0)
    (hf_fwd : ∀ i : Bool × Fin m × Fin m, ∃ f : MvPolynomial (Bool × Fin n × Fin n) V.valuation.Completion,
      ∀ x : H, (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype (matPt (ρ x) i) = MvPolynomial.eval (matPt x.val) f)
    (hf_bwd : ∀ i : Bool × Fin n × Fin n, ∃ f : MvPolynomial (Bool × Fin m × Fin m) V.valuation.Completion,
      ∀ x : H, matPt x.val i = MvPolynomial.eval (fun z => (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype (matPt (ρ x) z)) f) :
    let E := V.valuation.Completion
    let D := Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))
    let O := (Valued.v (R := E)).valuationSubring.comap D.subtype
    ∃ (hHP : H ≤ P)
      (hP_cl : ∀ g : (Matrix (Fin n) (Fin n) E)ˣ, (∀ q ∈ vanIdeal P, MvPolynomial.eval (matPt g) q = 0) → g ∈ P)
      (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
      (φ : P ≃* G₂')
      (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
      (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E),
      (∀ y, y ∈ G₂' ↔ ∀ q ∈ J, MvPolynomial.eval₂ (D.subtype.comp O.subtype) (matPt y) q = 0) ∧
      (∀ x : H, (φ ⟨x.val, hHP x.2⟩).val = Units.map D.subtype.mapMatrix.toMonoidHom (ρ x)) ∧
      (∀ x : P, ∀ i, matPt (φ x).val i = MvPolynomial.eval (matPt x.val) (f_E i)) ∧
      (∀ y : G₂', ∀ i, matPt (φ.symm y).val i = MvPolynomial.eval (matPt y.val) (h_E i)) ∧
      (∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
        (∀ x : H, MvPolynomial.eval (fun z => D.subtype (matPt (ρ x) z)) f = 0) → f ∈ vanIdeal G₂') ∧
      (∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', MvPolynomial.eval (matPt y) f = 0) → y ∈ G₂') ∧
      (∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂') ∧
      (∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥) := by
  intro E D O
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_ringHom (algebraMap F (AlgebraicClosure F)).injective p
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  let bE := um ((IAN.inc V).comp ι_B) b₁
  have hP_cl : ∀ g : (Matrix (Fin n) (Fin n) E)ˣ, (∀ q ∈ vanIdeal P, MvPolynomial.eval (matPt g) q = 0) → g ∈ P := by
    intro g hg; rw [hP_eq_S]; intro q hq
    have hm : MvPolynomial.map (Int.castRingHom E) q ∈ vanIdeal P := fun z hz => by
      rw [MvPolynomial.eval_map]; exact (hP_eq_S z).mp hz q hq
    have h0 := hg _ hm
    rw [MvPolynomial.eval_map] at h0
    exact h0
  obtain ⟨hP_prime, hP_red⟩ := conj_prime_and_red bE G₁E P hP_eq_G1 hM_G₁E.1 hM_G₁E.2.2.1
  have hP_irr : ∀ a b, a * b ∈ vanIdeal P → a ∈ vanIdeal P ∨ b ∈ vanIdeal P := fun a b hab =>
    hP_prime.mem_or_mem hab
  have hdense_P : vanIdeal H = vanIdeal P :=
    rational_dense_of_descent V S G σ ι_B G₀ P H hg hirr ho hs hP_eq_S hH
      hvan_G hvan_P_G hP_prime hπ_irr hO_dvr hO_comp hπ_ne hπ_lt hval_D_int hcof
  have hHP : H ≤ P := fun x hx => (hP_eq_S x).mpr ((hH x).mp hx).1
  let π' : O := ⟨⟨π.val.val, π.val.2⟩, π.2⟩
  obtain ⟨G₂', φ, f_E, h_E, hG₂_cut, hφ_H, hφ_f, hφ_h, hG₂_dense, hG₂_cl, hG₂_irr, hG₂_red⟩ :=
    build_G2_and_iso D.subtype O.toSubring π' (fun h0 => hπ_ne (congrArg Subtype.val h0)) hval_D_nat P H hHP hP_cl hP_irr hP_red hdense_P
      ρ J hJ_iff hf_fwd hf_bwd
  exact ⟨hHP, hP_cl, G₂', φ, f_E, h_E, hG₂_cut, hφ_H, hφ_f, hφ_h, hG₂_dense, hG₂_cl, hG₂_irr, hG₂_red⟩

private lemma rw_hOL_ext {p t q : ℕ} {E : Type} [Field E] [CharP E p]
    (OE : ValuationSubring E) (D : Subfield E) (π : OE.comap D.subtype)
    (hq : q = p ^ t)
    (h : ∀ (d : ℕ), 0 < d →
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (IsLocalRing.maximalIdeal OL) OL ∧
        Nat.card (IsLocalRing.ResidueField OL) = q ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0)) :
    ∀ (d : ℕ), 0 < d →
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (IsLocalRing.maximalIdeal OL) OL ∧
        Nat.card (IsLocalRing.ResidueField OL) = (p ^ t) ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0) := by
  subst hq; exact h

/-- Steps 6-8 of Domino 1 factored out so each declaration runs well under 200k heartbeats. -/
private lemma run_step678_d1
    {p t n m r : ℕ} [Fact p.Prime] (ht_pos : 0 < t)
    {E Γ₀ : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D : Subfield E) (κ : Type) [Field κ] [CharP κ p]
    (hq_eq : Nat.card κ = p ^ t)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (k₁_to_O : finSubfieldA E p t →+* OE.comap D.subtype)
    (hk₁_val : ∀ z : finSubfieldA E p t, (k₁_to_O z).val.val = z.1)
    (e_K0 : constClosure E p t ≃+* AlgebraicClosure κ)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ =
        algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : AlgebraicClosure κ),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (he_K0_fwd : ∀ (d : ℕ) (_hd : 0 < d) (x : constClosure E p t),
      x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x)
    (red_OE : OE →+* AlgebraicClosure κ)
    (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (π : OE.comap D.subtype) (hπ_irr : Irreducible π) (hπ_lt : Valued.v (R := E) π.val.val < 1)
    (hdigit_O : ∀ x : OE.comap D.subtype, ∃ (c : finSubfieldA E p t) (r0 : OE.comap D.subtype), x = k₁_to_O c + π * r0)
    (red : OE.comap D.subtype →+* AlgebraicClosure κ)
    (hredO_ker : ∀ x : OE.comap D.subtype, red x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA E p t, red (k₁_to_O z) = algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = red x)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (hOL_ext' : ∀ (d : ℕ), 0 < d →
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (IsLocalRing.maximalIdeal OL) OL ∧
        Nat.card (IsLocalRing.ResidueField OL) = (p ^ t) ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (ι_E : AlgebraicClosure (ZMod p) →+* E)
    (G₀ : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (b₁ : (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (G₁E P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP_eq_G1 : P = G₁E.map (MulAut.conj (um ι_E b₁)).toMonoidHom)
    (hP_cl : ∀ g : (Matrix (Fin n) (Fin n) E)ˣ, (∀ q ∈ vanIdeal P, MvPolynomial.eval (matPt g) q = 0) → g ∈ P)
    (hM_G₁ : SatakeData.model (G₀.map (MulAut.conj b₁⁻¹).toMonoidHom) w₁ R₀)
    (hM_G₁E : SatakeData.model G₁E w₁ R₀)
    (hG₁_to_E : ∀ g ∈ G₀.map (MulAut.conj b₁⁻¹).toMonoidHom, um ι_E g ∈ G₁E)
    (hvan_G₁E : vanIdeal G₁E = Ideal.map (MvPolynomial.map ι_E) (vanIdeal (G₀.map (MulAut.conj b₁⁻¹).toMonoidHom)))
    {H : Type} [Monoid H] (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) (AlgebraicClosure κ)))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J)
    (hfib_prime : fiber.IsPrime)
    (R : Subgroup (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (matPt y) f = 0)
    (hR_red : ∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1) ^ m = 0) → N = ⊥)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q ∈ J, MvPolynomial.eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q = 0)
    (hG₂_dense : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ x : H, MvPolynomial.eval (fun z => D.subtype (matPt (ρ x) z)) f = 0) → f ∈ vanIdeal G₂')
    (hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', MvPolynomial.eval (matPt y) f = 0) → y ∈ G₂')
    (hG₂_irr : ∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂')
    (hG₂_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥)
    (φ : P ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hφ_f : ∀ x : P, ∀ i, matPt (φ x).val i = MvPolynomial.eval (matPt x.val) (f_E i))
    (hφ_h : ∀ y : G₂', ∀ i, matPt (φ.symm y).val i = MvPolynomial.eval (matPt y.val) (h_E i)) :
    ∃ (e : P ≃* P) (d₂ : ℕ) (_ : 0 < d₂),
      let L₂ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₂) = x})
      let OL₂ := OE.comap L₂.subtype
      let inclL₂ := L₂.subtype.comp OL₂.subtype
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e z).val i = MvPolynomial.eval (matPt z.val) b) ∧
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e.symm z).val i = MvPolynomial.eval (matPt z.val) b) ∧
      ∃ (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂)
        (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂),
        (∀ x : P, ∀ i, matPt (e x).val i = MvPolynomial.eval₂ inclL₂ (matPt (φ x).val) (f i)) ∧
        (∀ x : P, ∀ i, matPt (φ x).val i = MvPolynomial.eval₂ inclL₂ (matPt (e x).val) (h i)) := by
  subst hval_OE
  let bE := um ι_E b₁
  haveI : fiber.IsPrime := hfib_prime
  obtain ⟨d₁, hd₁_pos, r₂, w₂, R₂_pairs, b₂_k, u_c₁, G₂'', R₂', c, cols, g_OL₁, D_kd₁,
    hG₂''_eq, hR₂'_eq, hu_c₁_red, hR₂_data, hM_G₂'', hM_R₂', hJ₂_E, hvan_R₂',
    hg_mem₁, hD_span₁, hD_one₁, hjac_one₁⟩ :=
    lift_torus_and_match_root_datum ht_pos _ D κ hq_eq e_k₁_κ k₁_to_O hk₁_val e_K0
      he_K0_k1 he_K0_symm he_K0_fwd red_OE hred_OE_ker hred_OE_surj π hπ_irr hdigit_O
      red hredO_ker hredO_k1 hred_OE_O hred_OE_K0 hOL_ext' rfl ρ J hJ_iff fiber hfiber_eq R hR_eq hR_red
      G₂' hG₂_cut hG₂_dense hG₂_cl hG₂_irr hG₂_red
  let red_OE' : (Valued.v (R := E)).valuationSubring →+* AlgebraicClosure κ := red_OE
  have hred_G₂''_R₂' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1) →
      (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) →
      matRedOE (Valued.v (R := E)) red_OE' g hle hlei ∈ R₂' := fun g hg hle hlei => by
    rw [hR₂'_eq]
    exact red_G2_conj_mem_R2' D _ rfl red_OE red_OE' (fun _ => rfl) red hred_OE_O
      (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
      u_c₁ b₂_k
      (fun i j => congrArg (fun M : (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ => M.val i j) hu_c₁_red)
      (fun i j => congrArg (fun M : (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ => M.inv i j) hu_c₁_red)
      J fiber hfiber_eq R hR_eq G₂' G₂'' hG₂_cut hG₂''_eq g hg hle hlei
  have hG₁E_cl : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ, (∀ q ∈ vanIdeal G₁E, MvPolynomial.eval (matPt y) q = 0) → y ∈ G₁E := by
    intro y hy
    have hmemP : bE * y * bE⁻¹ ∈ P := hP_cl _ fun q hq => by
      have hconj : conjPoly bE q ∈ vanIdeal G₁E := fun z hz => by
        have h := eval₂_conjPoly (RingHom.id E) bE z q
        rw [show MvPolynomial.eval (matPt z) (conjPoly bE q) =
          MvPolynomial.eval₂ (RingHom.id E) (matPt z) (conjPoly bE q) from rfl, h]
        exact hq _ (by rw [hP_eq_G1]; exact ⟨z, hz, rfl⟩)
      have h0 := hy _ hconj
      rwa [show MvPolynomial.eval (matPt y) (conjPoly bE q) =
        MvPolynomial.eval (matPt (bE * y * bE⁻¹)) q by
          exact eval₂_conjPoly (RingHom.id E) bE y q] at h0
    rw [hP_eq_G1] at hmemP; obtain ⟨z, hz, hze⟩ := hmemP
    have hze' : bE * y * bE⁻¹ = bE * z * bE⁻¹ := hze.symm
    have hyz : y = z := by
      have := congrArg (fun w => bE⁻¹ * w * bE) hze'
      simpa [mul_assoc] using this
    rwa [hyz]
  let L₁ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})
  let OL₁ := (Valued.v (R := E)).valuationSubring.comap L₁.subtype
  let inclL₁ := L₁.subtype.comp OL₁.subtype
  let J₂_OL₁ : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₁) :=
    { carrier := {q | ∀ g ∈ G₂'', MvPolynomial.eval₂ inclL₁ (matPt g) q = 0}, add_mem' := fun ha hb g hg => by rw [MvPolynomial.eval₂_add, ha g hg, hb g hg, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, MvPolynomial.eval₂_mul, ha g hg, mul_zero] }
  let ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OL₁ :=
    { toFun := fun z => ⟨⟨z.1, Subfield.subset_closure (Or.inr (by
        change z.1 ^ ((p ^ t) ^ d₁) = z.1; rw [show (p ^ t) ^ d₁ = p ^ (t * d₁) by rw [pow_mul]]; exact z.2))⟩,
        mem_OE_of_pow_eq (Nat.mul_pos ht_pos hd₁_pos) z.2⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  exact lift_pairs_and_cell_bridge ht_pos hd₁_pos _ rfl D κ e_K0 red_OE hred_OE_ker hred_OE_surj
    π hπ_irr hπ_lt hred_OE_K0 hOL_ext' ι_E G₀ w₁ R₀ b₁ G₁E P hP_eq_G1 hM_G₁ hM_G₁E
    hG₁_to_E hG₁E_cl hvan_G₁E ρ J hJ_iff G₂' G₂'' hG₂_cut R₂' w₂ R₂_pairs u_c₁ hG₂''_eq
    hR₂_data hM_G₂'' hM_R₂' hred_G₂''_R₂' cols g_OL₁ D_kd₁ J₂_OL₁ (fun _ => Iff.rfl)
    ι_kd₁_OL₁ (fun _ => rfl) hJ₂_E hvan_R₂' hg_mem₁
    (fun h hh => hD_span₁ h (hvan_R₂' ▸ hh)) hD_one₁ hjac_one₁ φ f_E h_E hφ_f hφ_h

/-- Valuation-transfer facts from an associated uniformizer `π` of `O`. -/
private lemma dvr_assoc_facts
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    {D : Subfield E} (O : Subring D)
    (hO_eq : ∀ x : D, x ∈ O ↔ Valued.v (R := E) x.val ≤ 1)
    [IsDiscreteValuationRing O]
    (π π₀ : O) (hπ_irr : Irreducible π) (hπ₀_irr : Irreducible π₀)
    (hπ₀_lt : Valued.v (R := E) π₀.val.val < 1)
    (hval_D0 : ∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π₀.val.val ^ k0)
    (hcof0 : ∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π₀.val.val ^ k0 < γ) :
    Associated π π₀ ∧
    π.val.val ≠ 0 ∧
    Valued.v (R := E) π.val.val < 1 ∧
    (∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0) ∧
    (∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O) ∧
    (∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ) := by
  have hπ_assoc : Associated π π₀ :=
    IsDiscreteValuationRing.associated_of_irreducible O hπ_irr hπ₀_irr
  have hπ_ne : π.val.val ≠ 0 := fun h0 => hπ_irr.ne_zero (Subtype.ext (Subtype.ext h0))
  have hv_π_eq : Valued.v (R := E) π.val.val = Valued.v (R := E) π₀.val.val := by
    obtain ⟨u, hu⟩ := hπ_assoc
    have h1 : π₀.val.val = π.val.val * u.val.val.val := congrArg (fun z : O => z.val.val) hu.symm
    have h2 : Valued.v (R := E) u.val.val.val = 1 := by
      have hmul : Valued.v (R := E) (u.val.val.val * u.inv.val.val) = 1 := by
        rw [show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : O => z.val.val) u.mul_inv, map_one]
      rw [map_mul] at hmul
      exact le_antisymm ((hO_eq u.val.val).mp u.val.2) (by
        by_contra hlt; push Not at hlt
        exact ne_of_lt ((mul_le_mul' le_rfl ((hO_eq u.inv.val).mp u.inv.2)).trans_lt (by simpa using hlt)) hmul)
    rw [h1, map_mul, h2, mul_one]
  have hπ_lt : Valued.v (R := E) π.val.val < 1 := hv_π_eq ▸ hπ₀_lt
  have hval_D_int : ∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0 :=
    fun x hx => by obtain ⟨k0, hk0⟩ := hval_D0 x hx; exact ⟨k0, hv_π_eq ▸ hk0⟩
  have hval_D_nat : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O := fun x hx => by
    obtain ⟨k0, hk0⟩ := hval_D_int x (fun h0 => hx (Subtype.ext h0))
    by_cases hpos : 0 ≤ k0
    · refine ⟨0, (hO_eq _).mpr ?_⟩; simp only [pow_zero, one_mul]
      rw [hk0, ← Int.toNat_of_nonneg hpos, zpow_natCast]
      exact pow_le_one₀ zero_le hπ_lt.le
    · refine ⟨(-k0).toNat, (hO_eq _).mpr ?_⟩
      change Valued.v (R := E) (π.val.val ^ (-k0).toNat * x.val) ≤ 1
      rw [map_mul, map_pow, hk0, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ ((Valuation.ne_zero_iff (Valued.v (R := E))).mpr hπ_ne)]
      simp
  have hcof : ∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ :=
    fun γ hγ => by
      obtain ⟨k0, hk0⟩ := hcof0 γ hγ
      obtain ⟨u, hu⟩ := hπ_assoc
      have h1 : π₀.val.val = π.val.val * u.val.val.val := congrArg (fun z : O => z.val.val) hu.symm
      have hu1 : Valued.v.restrict u.val.val.val = 1 := by
        have hmul : Valued.v.restrict (u.val.val.val * u.inv.val.val) = 1 := by
          rw [show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : O => z.val.val) u.mul_inv, map_one]
        rw [map_mul] at hmul
        have hle1 : Valued.v.restrict u.val.val.val ≤ 1 := (Valued.v.restrict_le_one_iff).mpr ((hO_eq u.val.val).mp u.val.2)
        have hle2 : Valued.v.restrict u.inv.val.val ≤ 1 := (Valued.v.restrict_le_one_iff).mpr ((hO_eq u.inv.val).mp u.inv.2)
        exact le_antisymm hle1 (by
          by_contra hlt; push Not at hlt
          exact ne_of_lt ((mul_le_mul' le_rfl hle2).trans_lt (by simpa using hlt)) hmul)
      have hres : Valued.v.restrict π₀.val.val = Valued.v.restrict π.val.val := by
        rw [h1, map_mul, hu1, mul_one]
      exact ⟨k0, hres ▸ hk0⟩
  exact ⟨hπ_assoc, hπ_ne, hπ_lt, hval_D_int, hval_D_nat, hcof⟩

/-- Steps 3-8 of Domino 1 factored out so `V4UnramifiedModelPolynomialAutomorphism` stays far below 200k hb. -/
private lemma run_step345678_d1
    {p t n m : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (ht_pos : 0 < t)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hg : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (matPt x) f = 0)
    (hirr : ∀ f h, (∀ g ∈ G, MvPolynomial.eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (matPt g) f = 0) ∨ (∀ g ∈ G, MvPolynomial.eval (matPt g) h = 0))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥)
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hH : ∀ x, x ∈ H ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion | ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)})
    (D : Subfield V.valuation.Completion)
    (hD : D = Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion))))
    (κ : Type) [Field κ] [CharP κ p]
    (hq_eq : Nat.card κ = p ^ t)
    (e_k₁_κ : finSubfieldA V.valuation.Completion p t ≃+* κ)
    (k₁_to_O : finSubfieldA V.valuation.Completion p t →+* (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)
    (hk₁_val : ∀ z : finSubfieldA V.valuation.Completion p t, (k₁_to_O z).val.val = z.1)
    (e_K0 : constClosure V.valuation.Completion p t ≃+* AlgebraicClosure κ)
    (he_K0_k1 : ∀ z : finSubfieldA V.valuation.Completion p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : AlgebraicClosure κ),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (he_K0_fwd : ∀ (d : ℕ) (_hd : 0 < d) (x : constClosure V.valuation.Completion p t),
      x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x)
    (red_OE : (Valued.v (R := V.valuation.Completion)).valuationSubring →+* AlgebraicClosure κ)
    (hred_OE_ker : ∀ x : (Valued.v (R := V.valuation.Completion)).valuationSubring, red_OE x = 0 ↔ Valued.v (R := V.valuation.Completion) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (π : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)
    (hO_dvr : IsDiscreteValuationRing ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype))
    (hO_comp : IsAdicComplete (IsLocalRing.maximalIdeal ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype))
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype))
    (hπ_irr : Irreducible π) (hπ_ne : π.val.val ≠ 0) (hπ_lt : Valued.v (R := V.valuation.Completion) π.val.val < 1)
    (hval_D_int : ∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0)
    (hval_D_nat : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype).toSubring)
    (hcof : ∀ γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ)
    (hdigit_O : ∀ x : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype,
      ∃ (c : finSubfieldA V.valuation.Completion p t)
        (r : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype),
        x = k₁_to_O c + π * r)
    (red : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype →+* AlgebraicClosure κ)
    (hredO_ker : ∀ x : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype, red x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA V.valuation.Completion p t, red (k₁_to_O z) = algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (hred_OE_O : ∀ x : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = red x)
    (hred_OE_K0 : ∀ (x : constClosure V.valuation.Completion p t) (hx : x.1 ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring),
      red_OE ⟨x.1, hx⟩ = e_K0 x)
    (hOL_ext' : ∀ (d : ℕ), 0 < d →
      let E := V.valuation.Completion
      let OE := (Valued.v (R := E)).valuationSubring
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧ Irreducible πL ∧ IsDiscreteValuationRing OL ∧
        IsAdicComplete (IsLocalRing.maximalIdeal OL) OL ∧
        Nat.card (IsLocalRing.ResidueField OL) = (p ^ t) ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧ e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)))
    (R : Subgroup (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ)
    (hf_fwd : ∀ i : Bool × Fin m × Fin m, ∃ f : MvPolynomial (Bool × Fin n × Fin n) V.valuation.Completion,
      ∀ x : H, D.subtype (matPt (ρ x) i) = MvPolynomial.eval (matPt x.val) f)
    (hf_bwd : ∀ i : Bool × Fin n × Fin n, ∃ f : MvPolynomial (Bool × Fin m × Fin m) V.valuation.Completion,
      ∀ x : H, matPt x.val i = MvPolynomial.eval (fun j => D.subtype (matPt (ρ x) j)) f)
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (hfib_prime : (Ideal.map (MvPolynomial.map red) J).IsPrime)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ Ideal.map (MvPolynomial.map red) J, MvPolynomial.eval (matPt y) f = 0)
    (hR_red : ∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1) ^ m = 0) → N = ⊥) :
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    ∃ (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) (sub : ∀ x : H, x.val ∈ P) (e : P ≃* P),
      (∀ z, z ∈ P ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (matPt z) f = 0) ∧
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e z).val i = MvPolynomial.eval (matPt z.val) b) ∧
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e.symm z).val i = MvPolynomial.eval (matPt z.val) b) ∧
      ∃ d₂ : ℕ,
        let L₂ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₂) = x})
        let OL₂ := OE.comap L₂.subtype
        let inclL₂ := L₂.subtype.comp OL₂.subtype
        0 < d₂ ∧ ∃ (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂)
          (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂),
          ∀ x : H, let y := (e ⟨x.val, sub x⟩).val
            (∀ i, matPt y i = MvPolynomial.eval₂ inclL₂ (fun j => D.subtype (matPt (ρ x) j)) (f i)) ∧
            (∀ i, D.subtype (matPt (ρ x) i) = MvPolynomial.eval₂ inclL₂ (matPt y) (h i)) := by
  subst hD
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_ringHom (algebraMap F (AlgebraicClosure F)).injective p
  haveI : IsAlgClosed V.valuation.Completion := IAN.closed_inc V
  obtain ⟨ι_B, G₀, S_fin, r, w₁, R₀, b₁, G₁E, P,
    hG₀_eq, hG₀_fin, hP_eq_S, hP_eq_G1, hR₀_data, hM_G₁, hM_G₁E, hG₁_to_E,
    hvan_G, hvan_P_G0, hvan_P_G, hvan_G₁E⟩ :=
    const_split_model V S G hn hg hirr hred
  let ι_E : AlgebraicClosure (ZMod p) →+* V.valuation.Completion := (IAN.inc V).comp ι_B
  obtain ⟨hHP, hP_cl, G₂', φ, f_E, h_E, hG₂_cut, hφ_H, hφ_f, hφ_h, hG₂_dense, hG₂_cl, hG₂_irr, hG₂_red⟩ :=
    run_step45_d1 v V S G σ hg hirr ho hs H hH ι_B G₀ w₁ R₀ b₁ G₁E P
      hP_eq_S hP_eq_G1 hM_G₁E hvan_G hvan_P_G π hπ_irr hO_dvr hO_comp hπ_ne hπ_lt
      hval_D_int hval_D_nat hcof ρ J hJ_iff hf_fwd hf_bwd
  obtain ⟨e, d₂, hd₂_pos, he_poly, he_symm_poly, f_out, h_out, hf_out, hh_out⟩ :=
    @run_step678_d1 p t n m r _ ht_pos V.valuation.Completion _ _ _ (IAN.closed_inc V) _ _
      (Valued.v (R := V.valuation.Completion)).valuationSubring rfl _ κ _ _
      hq_eq e_k₁_κ k₁_to_O hk₁_val e_K0 he_K0_k1 he_K0_symm he_K0_fwd
      red_OE hred_OE_ker hred_OE_surj π hπ_irr hπ_lt hdigit_O
      red hredO_ker hredO_k1 hred_OE_O hred_OE_K0 hOL_ext' ι_E G₀ w₁ R₀ b₁ G₁E P
      hP_eq_G1 hP_cl hM_G₁ hM_G₁E hG₁_to_E hvan_G₁E ↥H _ ρ J hJ_iff _ rfl hfib_prime
      R hR_eq hR_red G₂' hG₂_cut hG₂_dense hG₂_cl hG₂_irr hG₂_red φ f_E h_E hφ_f hφ_h
  refine ⟨P, fun x => hHP x.2, e, hP_eq_S, he_poly, he_symm_poly, d₂, hd₂_pos, f_out, h_out, fun x => ?_⟩
  have hρ_eq : ∀ i, matPt (φ ⟨x.val, hHP x.2⟩).val i = (matPt (ρ x) i).val := fun ⟨bl, r1, r2⟩ => by
    rw [hφ_H x]; cases bl <;> rfl
  exact ⟨fun i => (hf_out ⟨x.val, hHP x.2⟩ i).trans (congrArg (fun fn => MvPolynomial.eval₂ _ fn (f_out i)) (funext hρ_eq)),
    fun i => (hρ_eq i).symm.trans (hh_out ⟨x.val, hHP x.2⟩ i)⟩

theorem Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    ∀ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m →
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) →
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) →
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) →
    fiber.IsPrime →
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) →
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) →
    ∃ (P : Subgroup (M E)ˣ) (sub : ∀ x : H, x.val ∈ P) (e : P ≃* P),
    (∀ z, z ∈ P ↔ eqs z) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e z).val i = MvPolynomial.eval (pt z.val) b) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e.symm z).val i = MvPolynomial.eval (pt z.val) b) ∧
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ ∃
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        ∀ x : H,
          let y := (e ⟨x.val, sub x⟩).val
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i))) := by
  classical
  intro p n hp F fF alg ff B Γ I M Z pt v V S G σ E OE in0 D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H hH m ρ J R fiber emb
    hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  haveI : CharP O p := (D.subtype.comp O.subtype).charP (fun _ _ e => Subtype.ext (Subtype.ext e)) p
  haveI : CharP κ p := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue O) p hp.out.ne_zero
  haveI : CharP k p := charP_of_injective_ringHom (algebraMap κ k).injective p
  -- 1. DVR, completeness, Teichmüller lift, and unramified constant extensions `OL_d ≃ PowerSeries kd`.
  let D_ext := Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F B x)))
  have hD_ext : D_ext = D := rfl
  obtain ⟨hD_closed, π₀, hπ₀_irr, hO_dvr, hO_comp, hmax_O, hπ₀_ne, hπ₀_lt, hval_D0, hcof0⟩ :=
    complete_dvr_O v V hv
  obtain ⟨t, π, k₁_to_O, e_k₁_κ, ht_pos, hq_eq, _, _, hπ_irr, hk₁_val, he_k₁_κ, hdigit_O, hOL_ext⟩ :=
    complete_dvr_and_ol_ps_ext v V hv
  have hO_dvr' : IsDiscreteValuationRing O := hO_dvr
  have hO_comp' : IsAdicComplete (IsLocalRing.maximalIdeal O) O := hO_comp
  haveI : IsDiscreteValuationRing O := hO_dvr'
  obtain ⟨hπ_assoc, hπ_ne, hπ_lt, hval_D_int, hval_D_nat, hcof⟩ :=
    dvr_assoc_facts O.toSubring (fun _ => Iff.rfl) π π₀ hπ_irr hπ₀_irr hπ₀_lt hval_D0 hcof0
  -- 2. Residue map `red_OE : OE →+* k` extending `red` and compatible `e_K0 : constClosure E p t ≃+* k`.
  haveI : Finite κ := by
    have : Nat.card κ = p ^ t := hq_eq
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact pow_ne_zero t hp.out.ne_zero)
  obtain ⟨red_OE, e_K0, hred_OE_ker, hred_OE_surj, hred_OE_O, he_K0_k1, hred_OE_K0, he_K0_symm, he_K0_fwd⟩ :=
    exists_red_OE_and_eK0 ht_pos v V hv k₁_to_O e_k₁_κ hk₁_val he_k₁_κ
  let π' : O := ⟨⟨π.val.val, π.val.2⟩, π.2⟩
  have hredO_ker : ∀ x : O, red x = 0 ↔ π' ∣ x := fun x => by
    have h1 : red x = 0 ↔ IsLocalRing.residue O x = 0 :=
      (map_eq_zero_iff (algebraMap κ k) (algebraMap κ k).injective)
    rw [h1, IsLocalRing.residue_eq_zero_iff]
    have hmax : IsLocalRing.maximalIdeal O = Ideal.span {π'} := by
      have ha : Ideal.span ({π'} : Set O) = Ideal.span ({π₀} : Set O) :=
        Ideal.span_singleton_eq_span_singleton.mpr hπ_assoc
      exact hmax_O.trans ha.symm
    rw [hmax, Ideal.mem_span_singleton]
  have hredO_k1 : ∀ z : finSubfieldA E p t, red (k₁_to_O z) = algebraMap κ k (e_k₁_κ z) :=
    fun z => congrArg (algebraMap κ k) (he_k₁_κ z).symm
  -- 3-8. Factor constant-field descent, density, torus lift, and cell-bridge into `run_step345678_d1`.
  have hOL_ext' := rw_hOL_ext OE D π hq_eq hOL_ext
  have hres := @run_step345678_d1 p t n m hp F fF alg ff ht_pos v V _ S G σ hn hg hirr hred ho hs H hH
    D rfl κ _ (CharP.of_ringHom_of_ne_zero e_k₁_κ.toRingHom p hp.out.ne_zero) hq_eq e_k₁_κ k₁_to_O hk₁_val
    e_K0 he_K0_k1 he_K0_symm he_K0_fwd red_OE hred_OE_ker hred_OE_surj π hO_dvr hO_comp hπ_irr hπ_ne hπ_lt
    hval_D_int hval_D_nat hcof hdigit_O red hredO_ker hredO_k1 hred_OE_O hred_OE_K0 hOL_ext'
    ρ J R hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  have hq_pow : Nat.card κ = p ^ t := hq_eq
  rw [hq_pow]
  exact hres
