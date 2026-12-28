import Mathlib

theorem Conjectures.Bsd.LocalFactorReductionSourceApi :
    ∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) [∀ v, Fintype (IsLocalRing.ResidueField (R v))] (s t : Finset ι) (A D : ι → ℝ) (ω : ι → ℝ) (h : ι → ℝ → ℝ), (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ D ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ P ∈ C, ∀ Q ∈ D, red P = red Q → C = D) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|)) → (∀ v, Continuous (h v)) → (∀ v, 0 ≤ A v ∧ 0 < D v) → (∀ v, ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x : ℝ, -A v ≤ u x ∧ u x ≤ A v) ∧ ∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y / D v) → (∀ v, v ∈ t ∨ v ∉ s → A v = 0) → (∀ v, (0 : ((W v).baseChange (F v)).toProjective.Point) ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ (∀ v, ∃ g : ((W v).map (IsLocalRing.residue (R v))).toProjective.Point → ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit), Function.Injective g) ∧ (∀ v, ∃ red : (Fin 3 → R v) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, (∀ q : Fin 3 → R v, ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) → (red q).point = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red ![0, 1, 0] = 0) ∧ (∀ v, ∀ x : ℝ, 0 ≤ x → -(A v * x) ≤ D v * h v x ∧ D v * h v x ≤ A v * x) ∧ (∀ v, ∀ x y : ℝ, y ≤ x → -(A v * (x - y)) ≤ D v * h v x - D v * h v y ∧ D v * h v x - D v * h v y ≤ A v * (x - y)) ∧ (∀ v, |∫ x in (0 : ℝ)..1, D v * h v x| ≤ A v / 2) ∧ (∀ v, ∀ x y : ℝ, |h v x - h v y| ≤ A v / D v * |x - y|) ∧ (∀ v, A v = 0 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → h v x = 0) ∧ (∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, Function.Injective f) ∧ (∀ v, Finite (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)) ∧ (∀ v, Nonempty (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)) ∧ (∀ v, Finite (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1)) ∧ (∀ v, Nat.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1)) ∧ (∀ v, 1 ≤ ω v) ∧ (∀ v ∈ t, ω v = 1) ∧ (∀ v, v ∉ s → ω v = 1) ∧ (∀ v, ω v ≤ 1 + A v / D v / 2) ∧ (∀ v, Real.log (ω v) ≤ A v / D v / 2) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ ∏ v ∈ s \ t, ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2)) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ (∑ v ∈ s \ t, Real.log ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2))) ∧ finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + A v / D v / 2) ∧ Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, A v / D v / 2) := by
  intro ι _ R _ _ _ F _ _ _ W _ s t A D ω h hred hcout _hts hct hω hcont hAD hdens0 hAzero
  have hA0 : ∀ v, 0 ≤ A v := fun v => (hAD v).1
  have hDpos : ∀ v, 0 < D v := fun v => (hAD v).2
  have hLt : ∀ v ∈ t, A v = 0 := fun v hv => hAzero v (Or.inl hv)
  have hLout : ∀ v, v ∉ s → A v = 0 := fun v hv => hAzero v (Or.inr hv)
  have hdens : ∀ v, ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x : ℝ, |u x| ≤ A v / D v) ∧ ∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y := by
    intro v
    obtain ⟨u, hucont, hubound, huh⟩ := hdens0 v
    refine ⟨fun x => u x / D v, hucont.div_const _, ?_, fun x => huh x⟩
    intro x
    rw [abs_div, abs_of_pos (hDpos v)]
    calc |u x| / D v = |u x| * (D v)⁻¹ := div_eq_mul_inv _ _
      _ ≤ A v * (D v)⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_le.mpr (hubound x)) (le_of_lt (inv_pos.mpr (hDpos v)))
      _ = A v / D v := (div_eq_mul_inv _ _).symm
  have hcoord : ∀ v, ∃ g : ((W v).map (IsLocalRing.residue (R v))).toProjective.Point → ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit), Function.Injective g := by
    intro v
    classical
    refine ⟨fun P => match WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective P with
      | .zero => Sum.inr ()
      | .some x y _ => Sum.inl (x, y), ?_⟩
    intro P Q h
    apply EquivLike.injective (WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective)
    cases hP : WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective P <;>
      cases hQ : WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective Q <;>
      simp only [hP, hQ] at h
    · rfl
    · cases h
    · cases h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj h)
      subst h1
      subst h2
      rfl
  have hredcoord : ∀ v, ∃ red : (Fin 3 → R v) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, (∀ q : Fin 3 → R v, ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) → (red q).point = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red ![0, 1, 0] = 0 := by
    intro v
    classical
    refine ⟨fun q => if h : ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) then ⟨(WeierstrassCurve.Projective.nonsingularLift_iff _).mpr h⟩ else 0, ?_, ?_⟩
    · intro q hq
      dsimp only
      split
      · rfl
      · rename_i h
        exact absurd hq h
    · have hns : ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) := by
        have hcoord : (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) = ![0, 1, 0] := by
          funext i
          fin_cases i <;> simp
        rw [hcoord]
        exact WeierstrassCurve.Projective.nonsingular_zero
      dsimp only
      split
      · apply WeierstrassCurve.Projective.Point.ext
        show ⟦fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)⟧ = ⟦![0, 1, 0]⟧
        congr 1
        funext i
        fin_cases i <;> simp
      · rename_i h
        exact absurd hns h
  have hid : ∀ v, (0 : ((W v).baseChange (F v)).toProjective.Point) ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} := by
    intro v
    refine ⟨![0, 1, 0], ?_, ?_⟩
    · have hcoord : (fun i => algebraMap (R v) (F v) (![0, 1, 0] i)) = ![0, 1, 0] := by
        funext i
        fin_cases i <;> simp
      rw [hcoord]
      rfl
    · have hcoord : (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) = ![0, 1, 0] := by
        funext i
        fin_cases i <;> simp
      rw [hcoord]
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · simp [WeierstrassCurve.Projective.Equation, WeierstrassCurve.Projective.polynomial]
      · rw [WeierstrassCurve.Projective.eval_polynomialZ]
        simp
  have hex : ∀ v, ∃ Q : ((W v).baseChange (F v)).toProjective.Point, Q ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} :=
    fun v => ⟨0, hid v⟩
  have hcompne : ∀ v, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), C.Nonempty := by
    intro v C hC
    obtain ⟨P, rfl⟩ := hC
    obtain ⟨Q, hQ⟩ := hex v
    exact ⟨P + Q, Q, hQ, rfl⟩
  have hinj : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, Function.Injective f := by
    intro v
    obtain ⟨red, hsep⟩ := hred v
    have hrep : ∀ C : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}),
        Classical.choose (hcompne v C.1 C.2) ∈ C.1 :=
      fun C => Classical.choose_spec (hcompne v C.1 C.2)
    exact ⟨fun C => red (Classical.choose (hcompne v C.1 C.2)),
      fun C D hCD => Subtype.ext
        (hsep C.1 C.2 D.1 D.2 _ (hrep C) _ (hrep D) hCD)⟩
  have hfinRP : ∀ v, Finite (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨g, hg⟩ := hcoord v
    exact Finite.of_injective g hg
  have hsumcard : ∀ v, Nat.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) = (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    rw [Nat.card_eq_fintype_card]
    simp [pow_two]
  have hcardRP : ∀ v, Nat.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    obtain ⟨g, hg⟩ := hcoord v
    have hle := Nat.card_le_card_of_injective g hg
    rw [hsumcard v] at hle
    exact hle
  have hfinCOMP : ∀ v, Finite (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    haveI := hfinRP v
    exact Finite.of_injective f hf
  have hcardCOMP : ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    haveI := hfinRP v
    exact le_trans (Nat.card_le_card_of_injective f hf) (hcardRP v)
  have hcard1 : ∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨Q, hQ⟩ := hex v
    haveI := hfinCOMP v
    have hne : Nonempty (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) :=
      ⟨⟨Set.image (Q + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}, Q, rfl⟩⟩
    haveI := hne
    exact Nat.card_pos
  have hneRP : ∀ v, Nonempty (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨red, -⟩ := hred v
    obtain ⟨Q, -⟩ := hex v
    exact ⟨red Q⟩
  have hfinj : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → Fin (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1), Function.Injective f := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    obtain ⟨g, hg⟩ := hcoord v
    have hcardle : Fintype.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
      have heq : Fintype.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) = (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
        simp [pow_two]
      exact le_of_eq heq
    refine ⟨fun C => Fin.castLE hcardle
      ((Fintype.equivFin ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit)) (g (f C))), ?_⟩
    intro C D hCD
    apply hg.comp hf
    apply (Fintype.equivFin ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit)).injective
    apply Fin.ext
    have hv := congrArg Fin.val hCD
    simpa using hv
  have hInt0 : ∀ v, 0 ≤ ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun x _ => abs_nonneg (h v x))
  have hh0 : ∀ v, h v 0 = 0 := by
    intro v
    obtain ⟨u, _hucont, _hubound, huh⟩ := hdens v
    rw [huh 0]
    simp
  have hlip : ∀ v, ∀ x y : ℝ, |h v x - h v y| ≤ A v / D v * |x - y| := by
    intro v x y
    obtain ⟨u, hucont, hubound, huh⟩ := hdens v
    have hdiff : h v x - h v y = ∫ z in y..x, u z := by
      rw [huh x, huh y]
      exact intervalIntegral.integral_interval_sub_left
        (hucont.intervalIntegrable 0 x) (hucont.intervalIntegrable 0 y)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := x) (C := A v / D v)
      (fun z _hz => by rw [Real.norm_eq_abs]; exact hubound z)
    rw [Real.norm_eq_abs] at hbound
    rw [hdiff]
    exact hbound
  have habs : ∀ v, ∀ x : ℝ, |h v x| ≤ A v / D v * |x| := by
    intro v x
    have h1 := hlip v x 0
    rw [hh0 v] at h1
    simpa using h1
  have hpoint : ∀ v, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |h v x| ≤ A v / D v * x := by
    intro v x hx0 _hx1
    have h1 := hlip v x 0
    rw [hh0 v] at h1
    rw [sub_zero, sub_zero, abs_of_nonneg hx0] at h1
    exact h1
  have hBint : ∀ v, (∫ x in (0 : ℝ)..1, |h v x|) ≤ A v / D v / 2 := by
    intro v
    have hcalc : (∫ x in (0 : ℝ)..1, A v / D v * x) = A v / D v / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (A v / D v * x - |h v x|) := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x hx
      have hle := hpoint v x hx.1 hx.2
      linarith
    rw [intervalIntegral.integral_sub (f := fun x => A v / D v * x)
      (g := fun x => |h v x|)
      ((continuous_id.const_mul (A v / D v)).intervalIntegrable 0 1)
      ((hcont v).abs.intervalIntegrable 0 1), hcalc] at hnn
    linarith
  have hscaledabs : ∀ v, ∀ x : ℝ, |D v * h v x| ≤ A v * |x| := by
    intro v x
    calc |D v * h v x| = D v * |h v x| := by
          rw [abs_mul, abs_of_pos (hDpos v)]
      _ ≤ D v * (A v / D v * |x|) :=
          mul_le_mul_of_nonneg_left (habs v x) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) * |x| := by rw [← mul_assoc]
      _ = A v * |x| := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hscaledlip : ∀ v, ∀ x y : ℝ, |D v * h v x - D v * h v y| ≤ A v * |x - y| := by
    intro v x y
    calc |D v * h v x - D v * h v y| = D v * |h v x - h v y| := by
          rw [← mul_sub, abs_mul, abs_of_pos (hDpos v)]
      _ ≤ D v * (A v / D v * |x - y|) :=
          mul_le_mul_of_nonneg_left (hlip v x y) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) * |x - y| := by rw [← mul_assoc]
      _ = A v * |x - y| := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hscaledint : ∀ v, (∫ x in (0 : ℝ)..1, |D v * h v x|) ≤ A v / 2 := by
    intro v
    calc (∫ x in (0 : ℝ)..1, |D v * h v x|)
        = ∫ x in (0 : ℝ)..1, D v * |h v x| := by
          apply intervalIntegral.integral_congr
          intro x _
          show |D v * h v x| = D v * |h v x|
          rw [abs_mul, abs_of_pos (hDpos v)]
      _ = D v * ∫ x in (0 : ℝ)..1, |h v x| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ D v * (A v / D v / 2) :=
          mul_le_mul_of_nonneg_left (hBint v) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) / 2 := by ring
      _ = A v / 2 := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hsignedabs : ∀ v, ∀ x : ℝ, 0 ≤ x → -(A v * x) ≤ D v * h v x ∧ D v * h v x ≤ A v * x := by
    intro v x hx
    have h1 := hscaledabs v x
    rw [abs_of_nonneg hx] at h1
    exact abs_le.mp h1
  have hsignedlip : ∀ v, ∀ x y : ℝ, y ≤ x → -(A v * (x - y)) ≤ D v * h v x - D v * h v y ∧ D v * h v x - D v * h v y ≤ A v * (x - y) := by
    intro v x y hxy
    have h1 := hscaledlip v x y
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
    exact abs_le.mp h1
  have hsignedint : ∀ v, |∫ x in (0 : ℝ)..1, D v * h v x| ≤ A v / 2 := by
    intro v
    calc |∫ x in (0 : ℝ)..1, D v * h v x|
        = ‖∫ x in (0 : ℝ)..1, D v * h v x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (0 : ℝ)..1, ‖D v * h v x‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ x in (0 : ℝ)..1, |D v * h v x| := by
          apply intervalIntegral.integral_congr
          intro x _
          show ‖D v * h v x‖ = |D v * h v x|
          rw [Real.norm_eq_abs]
      _ ≤ A v / 2 := hscaledint v
  have hzero : ∀ v, A v = 0 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → h v x = 0 := by
    intro v hv x hx0 hx1
    have hle : |h v x| ≤ 0 := by
      calc |h v x| ≤ A v / D v * x := hpoint v x hx0 hx1
        _ = 0 := by rw [hv]; ring
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hωeq : ∀ v, ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    rw [hω v,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hcont v).abs.intervalIntegrable 0 1)]
    simp
  have hω1 : ∀ v, 1 ≤ ω v := by
    intro v
    rw [hωeq v]
    have hnn := hInt0 v
    linarith
  have hωpos : ∀ v, 0 < ω v :=
    fun v => lt_of_lt_of_le one_pos (hω1 v)
  have hωle : ∀ v, ω v ≤ 1 + A v / D v / 2 := by
    intro v
    rw [hωeq v]
    have hle := hBint v
    linarith
  have hωone : ∀ v, A v / D v = 0 → ω v = 1 := by
    intro v hv
    have hle : (∫ x in (0 : ℝ)..1, |h v x|) ≤ 0 := by
      have hle2 := hBint v
      rw [hv] at hle2
      calc (∫ x in (0 : ℝ)..1, |h v x|) ≤ (0 : ℝ) / 2 := hle2
        _ = 0 := by norm_num
    rw [hωeq v, le_antisymm hle (hInt0 v)]
    simp
  have hωt : ∀ v ∈ t, ω v = 1 := fun v hv => hωone v (by simp [hLt v hv])
  have hωout : ∀ v, v ∉ s → ω v = 1 :=
    fun v hv => hωone v (by simp [hLout v hv])
  have hlogω : ∀ v, Real.log (ω v) ≤ A v / D v / 2 := by
    intro v
    have h1 := Real.log_le_sub_one_of_pos (hωpos v)
    have h2 : ω v - 1 ≤ A v / D v / 2 := by
      have := hωle v
      linarith
    exact le_trans h1 h2
  have hratio0 : ∀ v, 0 ≤ A v / D v :=
    fun v => div_nonneg (hA0 v) (le_of_lt (hDpos v))
  have hDratio : ∀ v, D v * (A v / D v) = A v :=
    fun v => mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))
  have hhalf : ∀ v, A v / (2 * D v) = A v / D v / 2 := by
    intro v
    rw [div_div, mul_comm (2 : ℝ) (D v)]
  have hωle2 : ∀ v, ω v ≤ 1 + A v / (2 * D v) := by
    intro v
    rw [hhalf v]
    exact hωle v
  have hF1 : ∀ v, 1 ≤ ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) := by
    intro v
    have hc1 : (1 : ℝ) ≤ (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) := by
      exact_mod_cast hcard1 v
    have hmul := mul_le_mul hc1 (hω1 v) zero_le_one
      (Nat.cast_nonneg _)
    simpa using hmul
  have hFpos : ∀ v, 0 < ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) :=
    fun v => lt_of_lt_of_le one_pos (hF1 v)
  have hFout : ∀ v, v ∉ s → ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) = 1 := by
    intro v hv
    rw [hcout v hv, hωout v hv]
    simp
  have hFt : ∀ v ∈ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) = 1 := by
    intro v hv
    rw [hct v hv, hωt v hv]
    simp
  have hFle : ∀ v, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ≤ (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2) := by
    intro v
    have hc : (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) ≤ (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcardCOMP v
    exact mul_le_mul hc (hωle v) (le_of_lt (hωpos v))
      (Nat.cast_nonneg _)
  have hfinF : finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) =
      ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Finset.mem_coe]
    simp only [Function.mulSupport, Set.mem_ofPred_eq] at hv
    by_contra hnot
    apply hv
    by_cases hs : v ∈ s
    · by_cases ht : v ∈ t
      · exact hFt v ht
      · exact absurd (Finset.mem_sdiff.mpr ⟨hs, ht⟩) hnot
    · exact hFout v hs
  have hfinω : finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Finset.mem_coe]
    simp only [Function.mulSupport, Set.mem_ofPred_eq] at hv
    by_contra hnot
    apply hv
    by_cases hs : v ∈ s
    · by_cases ht : v ∈ t
      · exact hωt v ht
      · exact absurd (Finset.mem_sdiff.mpr ⟨hs, ht⟩) hnot
    · exact hωout v hs
  have hprodle : ∀ (u : Finset ι) (a b : ι → ℝ),
      (∀ v ∈ u, 0 ≤ a v) → (∀ v ∈ u, a v ≤ b v) →
      ∏ v ∈ u, a v ≤ ∏ v ∈ u, b v := by
    intro u
    induction u using Finset.induction with
    | empty =>
      intro a b _ _
      simp
    | insert x u hx ih =>
      intro a b ha hab
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have h1 := ih a b
        (fun v hv => ha v (Finset.mem_insert_of_mem hv))
        (fun v hv => hab v (Finset.mem_insert_of_mem hv))
      have hprodnn : 0 ≤ ∏ v ∈ u, a v :=
        Finset.prod_nonneg
          (fun v hv => ha v (Finset.mem_insert_of_mem hv))
      exact mul_le_mul (hab x (Finset.mem_insert_self x u)) h1
        hprodnn (le_trans (ha x (Finset.mem_insert_self x u))
          (hab x (Finset.mem_insert_self x u)))
  refine ⟨hid, hcoord, hredcoord, hsignedabs, hsignedlip, hsignedint, hlip, hzero, hinj, hfinRP, hneRP, hfinCOMP, hcard1, hcardCOMP,
    hcardRP, hω1, hωt, hωout, hωle, hlogω, hfinF, hfinω,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfinF]
    have hle := hprodle (s \ t) (fun _ => (1 : ℝ)) _
      (fun v _ => zero_le_one) (fun v _ => hF1 v)
    simpa using hle
  · rw [hfinω]
    have hle := hprodle (s \ t) (fun _ => (1 : ℝ)) _
      (fun v _ => zero_le_one) (fun v _ => hω1 v)
    simpa using hle
  · rw [hfinF]
    exact hprodle (s \ t) _ _
      (fun v _ => le_trans zero_le_one (hF1 v)) (fun v _ => hFle v)
  · rw [hfinF, Real.log_prod (fun v _ => ne_of_gt (hFpos v))]
    exact Finset.sum_le_sum (fun v _ =>
      Real.log_le_log (hFpos v) (hFle v))
  · rw [hfinω]
    exact hprodle (s \ t) _ _
      (fun v _ => le_of_lt (hωpos v)) (fun v _ => hωle v)
  · rw [hfinω, Real.log_prod (fun v _ => ne_of_gt (hωpos v))]
    exact Finset.sum_le_sum (fun v _ => hlogω v)
