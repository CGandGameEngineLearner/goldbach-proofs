-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.MotivicExtension
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory MeasureTheory Automorphic Automorphic.Tower
open GaussianFoundations.Ideles (DegOne)
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open GaussianFoundations.SlidingFunctions.Consequences (Lift)
open Maass.Legs hiding Splits

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Y Z : Flow}
  {K : Cover Θ Y} {𝒢 : Lift Y} {F : Type} [Field F] [NumberField F] {div : Place F → L.Div}

theorem ind_top {d} {f : Y → ℂ} (c : IsChar d f) (z) : ind (fun g : (⊤ : Subgroup Y) => f g) z = f z := by
  have : Unique (Y ⧸ (⊤ : Subgroup Y)) := @Unique.mk' _ _ QuotientGroup.subsingleton_quotient_top
  simpa [ind, finsum_unique] using c.map_conj z _⁻¹
set_option maxHeartbeats 400000 in
private theorem exists_lGroup_of_section {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group H] [TopologicalSpace H] [MeasurableSpace H] {n} (W : LGroup G n)
    (φ : G →* H) (ψ : H →* G) (a : Continuous φ) (b : Continuous ψ) (m : MeasurableEmbedding φ) (e : ∀ g, φ (ψ g) = g) :
    ∃ V : LGroup H n, (∀ g, V.pos g = W.pos (ψ g)) ∧ ∀ f, V.terms f = W.terms (f ∘ φ) := by
  have c {d} {f : H → ℂ} (h : IsChar d f) : IsChar d (f ∘ φ) := h.comp φ a
  have I (f : H → ℂ) : (fun ξ => ∫ g, f g ∂(W.μ ξ).map φ) = W.terms (f ∘ φ) := funext fun _ => m.integral_map _
  let V : LGroup H n := {
    pos g := W.pos (ψ g)
    pos_mul g h := by rw [map_mul, W.pos_mul]
    continuous_pos := W.continuous_pos.comp b
    μ ξ := (W.μ ξ).map φ
    mass ξ := by rw [m.map_apply, Set.preimage_univ]; exact W.mass ξ
    scale f := W.scale (f ∘ φ), poles f := W.poles (f ∘ φ)
    completed h := by rw [I]; exact W.completed (c h)
    pole h k := by simpa only [Function.comp_def, e] using (W.pole (c h) k).comp ψ b
    maximum := W.maximum.imp fun C h ι _ d f r k => by simp only [m.integral_map]; exact h ι d (fun i => f i ∘ φ) r fun i => c (k i) }
  exact ⟨V, fun _ => rfl, I⟩
theorem exists_lGroup_of_top {n} (W : LGroup (⊤ : Subgroup Y) n) : ∃ V : LGroup Y n, (∀ g, V.pos g = W.pos ⟨g, trivial⟩) ∧ ∀ f, V.terms f = W.terms (f ·) := by let j : Y →* (⊤ : Subgroup Y) := ⟨⟨fun g => ⟨g, trivial⟩, rfl⟩, fun _ _ => rfl⟩; exact exists_lGroup_of_section W (Subgroup.subtype (⊤ : Subgroup Y)) j continuous_subtype_val (continuous_id.subtype_mk fun _ => trivial) (.subtype_coe .univ) (fun _ => rfl)
namespace Carries
variable (c : Carries K 𝒢)
include c

theorem ae_slice (R : Realisation K L') {d} {f : Y → ℂ} (h : IsChar d f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j, f z = f (𝒢.frob p ^ j) := by
  obtain ⟨ρ, k, u, e⟩ := id h
  let σ : Y →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨ρ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨V, n, small⟩ : Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) := Motives.Local.noSmall_unitary
  obtain ⟨Z, π, lie, ker⟩ := exists_lie_hom ((map_continuous σ).tendsto' 1 1 (map_one _) n)
  have le := (Subgroup.map_eq_bot_iff _).1 (small ((π : Y →* Z).ker.map σ.1) (Set.image_subset_iff.2 ker))
  obtain ⟨Fr, conj, ae⟩ := exists_frobenius R π lie
  filter_upwards [ae, exists_of_likely (K.exists_period.and (conj.and (c.isConj π lie)))] with p ae ⟨_, ⟨u, per, pos⟩, a, b⟩ j l
  filter_upwards [ae j l] with z k
  obtain ⟨g, k⟩ := (show Function.Surjective π from π.surjective').exists.1 (isConj_iff.1 ((((b u per pos).trans (a u per pos).symm).pow j).trans k))
  rw [← h.map_conj (_ ^ j) g, ← e, ← e]
  have : π z = π (g * 𝒢.frob p ^ j * g⁻¹) := by simpa using k.symm
  exact congrArg (·.1.trace) (σ.1.eq_iff.2 (le ((π : Y →* Z).eq_iff.1 this)))

variable {M : Cover Θ (.prod Motives.GalQ)} (true : Motives.TrueFrobenius M) (le : M.field ≤ K.field)
include true le

omit c in
theorem exists_terms (R : Realisation K L') {G : Subgroup Y} (o : IsOpen (G : Set Y)) : ∃ W : LGroup G G.index, (∀ z, W.pos z = Y.pos z) ∧
    ∀ {p j : ℕ}, p.Prime → 0 < j → (ae (slice R.curve.κTotal p j)).NeBot ∧
      ∀ {d f a}, IsChar d f → (∀ᵐ z ∂slice R.curve.κTotal p j, ind f z = a) → W.terms f (Real.log (p ^ j : ℕ)) = a := by
  have := Zeros.riemann Main.riemann
  have A := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  obtain ⟨_, r⟩ := Motives.GaloisCurveConstruction.exists_restricts K M le
  obtain ⟨S, H⟩ := (Motives.GaloisCurveConstruction.matches_of_true R true r).setting R.curve.crosses_total
  obtain ⟨W, posW, terms⟩ := exists_lGroup H.crosses H.gives H.integral G o
  refine ⟨W, posW, fun hp pos => ?_⟩
  have mass := slice_univ A.solved.choose_spec.full hp pos
  refine ⟨ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [mass, hp.log_pos])), fun c e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.log_pos.ne') ?_⟩
  rw [terms c hp pos, integral_congr_ae e, integral_const, Measure.real, mass, ENNReal.toReal_ofReal hp.log_pos.le]; rfl

theorem exists_motivic : ∃ W : Motivic Y, W.frob = 𝒢.frob ∧ ∀ g, W.pos g = Y.pos g := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  obtain ⟨W, posW, terms⟩ := (Subgroup.index_top (G := Y)).trans (Module.finrank_self ℚ).symm ▸ exists_terms true le R (G := ⊤) isOpen_univ
  obtain ⟨V, posV, e⟩ := exists_lGroup_of_top W
  have pos g : V.pos g = Y.pos g := (posV g).trans (posW _)
  have eq {d f} (h : IsChar d f) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, V.terms f (Real.log (p ^ j : ℕ)) = f (𝒢.frob p ^ j) := by
    filter_upwards [Integers.eventually_prime (c.ae_slice R h)] with p ae hp j l
    exact e f ▸ (terms hp l).2 (h.comp (Subgroup.subtype _) continuous_subtype_val) ((ae hp j l).mono fun z => (ind_top h z).trans)
  exact ⟨⟨⟨V, fun v => 𝒢.frob (pnorm v), fun v => (pos _).trans (c.pos _ (place_rat v).1), fun {_ f} h => (eq h).mono fun p k hp j l =>
    (congrArg _ (k hp j l)).trans (localSum_of_rat (fun p k => f (𝒢.frob p ^ k)) hp l).symm, exists_hecke_rat 𝒢 c.pos⟩,
      𝒢.frob, fun _ => rfl, fun h => (pos _).trans (c.pos _ h), eq, c.systems⟩, rfl, pos⟩
end Carries

end SteinbergRankThree.Full
