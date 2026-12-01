import New.Congruences.BrumerStark.RibetOrdinaryCocycle

/-! # The place map in the Ritter–Weiss comparison

Proposition 9.7 of Dasgupta–Kakde takes a place v to the negative of its ordinary-line
ratio. Equation (123) gives the decomposition-group relations in the quotient by the
global upper-right coefficients. -/

namespace ERH.DKRibet

open LinearMap Submodule

variable {R G V ι : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (χ : G →* Rˣ) (H : ι → Subgroup G)

/-- Specialization of the decomposition-group augmentation ideal at the twist character. -/
def placeIdeal (v : ι) : Ideal R :=
  Ideal.span (Set.range (fun g : H v ↦ (χ g.val : R) - 1))

/-- The ordinary line at v induces a map out of the v-summand of the specialized place
module. The sign agrees with (123) and the negative generator in Proposition 9.7. -/
def placeComponent (κ : G → V) (lines : ι → V)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : R) • (-lines v) - (-lines v)) (v : ι) :
    (R ⧸ placeIdeal χ H v) →ₗ[R] (V ⧸ span R (Set.range κ)) := by
  let B₀ := span R (Set.range κ)
  let η : R →ₗ[R] (V ⧸ B₀) := LinearMap.toSpanSingleton R _ (-B₀.mkQ (lines v))
  apply (placeIdeal χ H v).liftQ η
  apply Ideal.span_le.2
  rintro _ ⟨g, rfl⟩
  change ((χ g.val : R) - 1) • (-B₀.mkQ (lines v)) = 0
  have hzero : B₀.mkQ (κ g.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (subset_span (Set.mem_range_self _))
  rw [sub_smul, one_smul]
  rwa [hloc v g, map_sub, map_smul, map_neg] at hzero

/-- The canonical map γ from the direct sum of the specialized place summands.
The local coboundaries imply all the descent relations. The upper-right classes and
the local ratios generate B_p; hence γ is onto its actual quotient B¹. -/
theorem exists_place_surjection [Fintype ι] [DecidableEq ι] (κ : G → V) (lines : ι → V)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : R) • (-lines v) - (-lines v))
    (hgen : span R (Set.range κ ∪ Set.range lines) = ⊤) :
    ∃ γ : (∀ v, R ⧸ placeIdeal χ H v) →ₗ[R] (V ⧸ span R (Set.range κ)),
      Function.Surjective γ ∧
      ∀ v, ∀ r : R, γ (Pi.single v (Ideal.Quotient.mk (placeIdeal χ H v) r)) =
        r • (-(span R (Set.range κ)).mkQ (lines v)) := by
  classical
  let B₀ := span R (Set.range κ)
  let γ := LinearMap.lsum R (fun v ↦ R ⧸ placeIdeal χ H v) R (fun v ↦ placeComponent χ H κ lines hloc v)
  have hsingle (v : ι) (r : R) : γ (Pi.single v (Ideal.Quotient.mk _ r)) = r • (-B₀.mkQ (lines v)) := by
    change LinearMap.lsum R _ R _ _ = _
    rw [LinearMap.lsum_piSingle]
    rfl
  refine ⟨γ, ?_, hsingle⟩
  intro y
  obtain ⟨x, rfl⟩ := B₀.mkQ_surjective y
  have hall : ⊤ ≤ γ.range.comap B₀.mkQ := by
    rw [← hgen, span_le]
    rintro _ (⟨g, rfl⟩ | ⟨v, rfl⟩)
    · have hzero : B₀.mkQ (κ g) = 0 := (Submodule.Quotient.mk_eq_zero _).2
        (subset_span (Set.mem_range_self _))
      change B₀.mkQ (κ g) ∈ γ.range
      rw [hzero]
      exact γ.range.zero_mem
    · exact ⟨Pi.single v (Ideal.Quotient.mk _ (-1)), by rw [hsingle]; simp⟩
  exact hall (Submodule.mem_top : x ∈ ⊤)

end ERH.DKRibet
