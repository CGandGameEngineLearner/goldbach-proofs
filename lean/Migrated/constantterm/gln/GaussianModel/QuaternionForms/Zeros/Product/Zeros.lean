-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Zeros.Product.BaseChangeTowers
import GaussianModel.QuaternionForms.Zeros.Basic.ProperFunctions
import GaussianModel.QuaternionForms.Zeros.Limit.DelignePairing
import GaussianModel.QuaternionForms.Zeros.Limit.Walls

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products
open scoped ENNReal NNReal

variable {B B' B₁ R R' R₁ ι ι' κ : Type} [NRing B] [NRing B'] [NRing B₁] [NRing R] [NRing R'] [NRing R₁] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {Y : Variety B₁ R₁ κ} {P : Variety B' R' ι'}

theorem Products.zeros_pair {W : Variety R R' κ} {P : Variety B R' (κ ⊕ ι)} (t : Z.IsTower W P (.refl _)) (τ : Y.Hom W) {β : B₁ →ᵣ B}
    (b : τ.base = Z.alg.comp β) (l : τ.line = .refl κ) {y : Pt B} [y.IsAnchored] [(y.comap β).IsAnchored] {n m ψ θ}
    (h : ∀ i, Y.Proper (y.comap β) i ((n : κ → ℝ≥0) i) ((ψ : κ → _) i)) (k : ∀ i, Z.Proper y i ((m : ι → ℝ≥0) i) ((θ : ι → _) i))
    (p : ∀ i, P.Proper y (.inl i) (n i) fun x => ψ i (x.comap τ.ring)) {U V} (u : MeasurableSet[baire _] U) (w : MeasurableSet[baire _] V) :
    P.zeros y (Sum.elim (fun i x => ψ i (x.comap τ.ring)) fun i x => θ i (x.comap W.alg)) (Pt.comap τ.ring ⁻¹' V ∩ Pt.comap W.alg ⁻¹' U) =
      Y.zeros (y.comap β) ψ V * Z.zeros y θ U := by
  have s := ((Pt.continuous_comap τ.ring).measurable_baire w).inter ((Pt.continuous_comap W.alg).measurable_baire u)
  rw [← lintegral_indicator_one (baire_le _ s), ← lintegral_indicator_const (baire_le _ u)]
  refine (t.fubini (χ := Sum.elim (fun i x => ψ i (x.comap τ.ring)) fun i x => θ i (x.comap W.alg)) k p (fun _ _ _ => rfl)
    (Measurable.indicator (m := baire _) measurable_const s)).2.trans (lintegral_congr_ae ?_)
  filter_upwards [Z.ae_mem_space] with z o
  have e := (Variety.mem_space.1 o).1
  have := Pt.IsAnchored.of_comap e
  refine (lintegral_indicator_one (μ := W.zeros z fun i x => ψ i (x.comap τ.ring)) (baire_le _ s)).trans ?_
  have a := (W.ae_mem_space (y := z) (ψ := fun i x => ψ i (x.comap τ.ring))).mono fun _ h => (Variety.mem_space.1 h).1
  by_cases i : z ∈ U
  · rw [indicator_of_mem i, ← τ.map_zeros_of_surjective (l ▸ surjective_id) (y' := z) (by rw [b, ← e]; rfl)
      (χ := fun i x => ψ i (x.comap τ.ring)) h (by simp [l]), Measure.map_apply (by fun_prop) (baire_le _ w)]
    exact measure_congr (eventuallyEqSet_iff.2 (a.mono fun x h => by simp [h, i]))
  · rw [indicator_of_notMem i]
    exact measure_eq_zero_iff_ae_notMem.2 (a.mono fun x h => by simp [h, i])

variable {J : Type} [Fintype J] {C S I : J → Type} [∀ j, NRing (C j)] [∀ j, NRing (S j)] [∀ j, Fintype (I j)]
  {Z : ∀ j, Variety (C j) (S j) (I j)} {π : ∀ j, (Z j).Hom P}

theorem Products.exists_partial (p : Variety.IsProduct π) {y : Pt B'} [y.IsAnchored] [∀ j, (y.comap (π j).base).IsAnchored] {n : ∀ j, I j → ℝ≥0}
    {ψ : ∀ j, I j → Pt (S j) → ℝ≥0∞} {χ : ι' → Pt R' → ℝ≥0∞} (h : ∀ j i, (Z j).Proper (y.comap (π j).base) i (n j i) (ψ j i))
    (r : ∀ j i, ∀ x ∈ P.space y, χ ((π j).line i) x = ψ j i (x.comap (π j).ring)) {V : ∀ j, Set (Pt (S j))}
    (w : ∀ j, MeasurableSet[baire _] (V j)) (s : Finset J) :
    ∃ (R ι : Type) (_ : NRing R) (_ : Fintype ι) (T : Variety B' R ι) (τ : T.Hom P) (m : ι → ℝ≥0) (θ : ι → Pt R → ℝ≥0∞) (U : Set (Pt R)),
      τ.base = .id B' ∧ (∀ j ∉ s, (π j).Indep τ) ∧ (∀ j ∈ s, ∀ i, ∃ k, τ.line k = (π j).line i) ∧ (∀ i, T.Proper y i (m i) (θ i)) ∧
      (∀ i, ∀ x ∈ P.space y, χ (τ.line i) x = θ i (x.comap τ.ring)) ∧ MeasurableSet[baire _] U ∧
      (∀ x : Pt R', x.comap τ.ring ∈ U ↔ ∀ j ∈ s, x.comap (π j).ring ∈ V j) ∧ T.zeros y θ U = ∏ j ∈ s, (Z j).zeros (y.comap (π j).base) (ψ j) (V j) := by
  have := P.hasConst_base
  induction s using Finset.cons_induction with
  | empty =>
    obtain ⟨T, a, x, -⟩ := exists_variety (x := .of (Series.constHom Empty B')) (HasConst.serves B') (by simp) nofun nofun nofun
    exact ⟨_, _, _, _, T, mkHom (φ := .id _) (f := P.alg) (l := .ofIsEmpty) ⟨1, by simp [x]⟩ (by simp [a]) nofun fun _ _ _ _ _ _ => clears_alg _ _ _,
      0, 0, univ, rfl, fun _ _ => indep_iff.2 ⟨by simp, show _ ⫫ (germ P.act).comap P.alg by rw [germ_alg]; apart⟩, by simp, nofun, nofun, .univ, by simp,
      by simpa using T.zeros_univ (y := y) (n := 0) (ψ := 0) nofun⟩
  | cons j s o ih =>
    obtain ⟨R, ι, _, _, T, τ, m, θ, U, b, ind, cover, pr, pull, u, mem, val⟩ := ih
    obtain ⟨R₁, _, W, Q, α, σ, ρ, ⟨t, i, αb, αl, σb, σr, σl, ρb, ρr, ρl⟩, sp, lift⟩ := exists_pair T (Z j) (π j).base
    obtain ⟨f, e, e'⟩ := lift R' τ.ring (π j).ring (by simp [τ.ring_alg, (π j).ring_alg, b])
    obtain ⟨κ, κb, rfl, κl⟩ := exists_glue₂ i (ind j o) sp σl ρl (.id _) f
      (fun c => by simpa [e, ρ.ring_alg, ρb, b] using τ.ring_alg c) (by simp [σb]) (by simp [b, ρb]) e' e
    have q i : Q.Proper y (.inl i) (n j i) fun x => ψ j i (x.comap σ.ring) := by simpa [σl] using σ.proper (y' := y) (by rw [σb]) (h j i)
    refine ⟨R₁, I j ⊕ ι, inferInstance, inferInstance, Q, κ, Sum.elim (n j) m, Sum.elim (fun i x => ψ j i (x.comap σ.ring)) fun i x => θ i (x.comap ρ.ring),
      Pt.comap σ.ring ⁻¹' V j ∩ Pt.comap ρ.ring ⁻¹' U, κb, fun k n => ?_, ?_,
      Sum.rec q fun i => by simpa [ρl] using ρ.proper (y' := y) (by simp [ρb]) (pr i), ?_,
      ((Pt.continuous_comap _).measurable_baire (w j)).inter ((Pt.continuous_comap _).measurable_baire u), by simp [← e, ← e', mem], ?_⟩
    · rw [Finset.mem_cons, not_or] at n
      obtain ⟨a, c⟩ := indep_iff.1 (p.indep n.1)
      obtain ⟨a', c'⟩ := indep_iff.1 (ind k n.2)
      rw [e', Germ.comap_comp] at c
      rw [e, Germ.comap_comp] at c'
      exact indep_iff.2 ⟨by simp [κl, a, a'], (sp.apart c'.symm c.symm).symm⟩
    · exact (Finset.forall_mem_cons ..).2 ⟨fun i => ⟨.inl i, κl _⟩, fun k m i => let ⟨l, e⟩ := cover k m i; ⟨.inr l, (κl _).trans e⟩⟩
    · rintro (i | i) x m <;> simp [κl, ← e, ← e', r _ _ x m, pull _ x m]
    · rw [Finset.prod_cons, ← val, σr, ρr]
      exact zeros_pair t α αb αl (h j) pr (σr ▸ q) u (w j)

theorem Variety.IsProduct.map_zeros (p : IsProduct π) {y' : Pt B'} [y'.IsAnchored]
    {y : ∀ j, Pt (C j)} [∀ j, (y j).IsAnchored] (e : ∀ j, y'.comap (π j).base = y j) {n : ∀ j, I j → ℝ≥0} {ψ : ∀ j, I j → Pt (S j) → ℝ≥0∞}
    {χ : ι' → Pt R' → ℝ≥0∞} (h : ∀ j i, (Z j).Proper (y j) i (n j i) (ψ j i))
    (r : ∀ j i, ∀ x ∈ P.space y', χ ((π j).line i) x = ψ j i (x.comap (π j).ring)) :
    (P.zeros y' χ).map (fun x j => x.comap (π j).ring) = .pi fun j => (Z j).zeros (y j) (ψ j) := by
  classical
  obtain rfl := funext e
  refine (Measure.pi_eq fun V m => ?_).symm
  choose W w a using fun j => exists_baire_ae_eq ((Z j).zeros (y'.comap (π j).base) (ψ j)) (m j)
  obtain ⟨R, ι, _, _, T, τ, _, θ, U, b, -, cover, pr, pull, u, mem, val⟩ := exists_partial p h r w .univ
  rw [← τ.map_zeros_of_surjective (fun l => let ⟨j, i, e⟩ := p.line l; e ▸ cover j (by simp) i) (y' := y') (by simp [b]) pr pull,
    Measure.map_apply (by fun_prop) (baire_le _ u)] at val
  rw [Measure.map_apply (by fun_prop) (.univ_pi m), Finset.prod_congr rfl fun j _ => measure_congr (eventuallyEqSet_iff.2 (a j)), ← val]
  choose N q using fun l => show ∃ N, P.Proper y' l N (χ l) by
    obtain ⟨j, i, rfl⟩ := p.line l
    exact ⟨_, ((π j).proper rfl (h j i)).congr fun x m => (r j i x m).symm⟩
  have k j : ∀ᵐ x ∂P.zeros y' χ, x.comap (π j).ring ∈ V j ↔ x.comap (π j).ring ∈ W j :=
    ae_of_ae_map (p := fun x => x ∈ V j ↔ x ∈ W j) (Pt.measurable_comap _).aemeasurable (by
      rw [(π j).map_zeros rfl (h j) (fun l _ => q l) (r j)]; exact Measure.ae_smul_measure (a j) _)
  exact measure_congr (eventuallyEqSet_iff.2 ((ae_all_iff.2 k).mono fun x h => by simp [mem, h]))

end QuaternionForms
