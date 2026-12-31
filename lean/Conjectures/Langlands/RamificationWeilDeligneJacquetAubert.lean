import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Release
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.Release

/-!
Paper Lineage B Foundation Toolkit (contributed by Chihaya Anon):
Serre Local Fields Ch. IV-VI, Tate Corvallis (1979), Casselman (1995) &
Bernstein (1987) Jacquet Adjointness, Aubert-Zelevinsky (1995) Duality,
Hasse-Arf / Tannakian Reconstruction, and Affine Hitchin-BNR Correspondence.
-/

theorem Conjectures.Langlands.RamificationWeilDeligneJacquetAubert :
    ((∀ (K L : Type) [Field K] [Field L] [Algebra K L]
      (A : ValuationSubring L) [IsDiscreteValuationRing A],
      ∃ D : ℕ → Subgroup (A.decompositionSubgroup K),
        (∀ i σ, σ ∈ D i ↔ ∀ x : A, σ • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (i + 1)) ∧
        (∀ i, (D i).Normal) ∧
        D 0 = A.inertiaSubgroup K ∧
        Antitone D ∧
        (∀ σ : A.decompositionSubgroup K, (∀ i, σ ∈ D i) → σ = 1)) ∧
    (∀ (R : Type) [CommRing R] [Fintype R] [DecidableEq R]
      (ψ : AddChar R ℂ), ψ.IsPrimitive → ∀ (χ : Rˣ →* ℂˣ),
      (∀ b : R, ¬ IsUnit b → ∃ u : Rˣ, (u : R) * b = b ∧ χ u ≠ 1) →
      (∀ b : R, ¬ IsUnit b →
        Finset.sum Finset.univ (fun x : Rˣ => (χ x : ℂ) * ψ (b * (x : R))) = 0) ∧
      Finset.sum Finset.univ (fun b : R =>
        ‖Finset.sum Finset.univ (fun x : Rˣ => (χ x : ℂ) * ψ (b * (x : R)))‖ ^ 2) =
        (Fintype.card R : ℝ) * (Fintype.card Rˣ : ℝ)) ∧
    (∀ (B W : Type) [Group W] [Fintype W] (M : CoxeterMatrix B) (C : CoxeterSystem M W)
      [DecidableEq B] (J I : Finset (Set.range C.simple)) (w : W),
      ∃ d : W,
        (∃ a ∈ Subgroup.closure (Set.image Subtype.val (J : Set (Set.range C.simple))),
         ∃ b ∈ Subgroup.closure (Set.image Subtype.val (I : Set (Set.range C.simple))),
          w = a * d * b) ∧
        (∀ a ∈ Subgroup.closure (Set.image Subtype.val (J : Set (Set.range C.simple))),
         ∀ b ∈ Subgroup.closure (Set.image Subtype.val (I : Set (Set.range C.simple))),
          C.length d ≤ C.length (a * d * b)) ∧
        Subgroup.closure (Set.image Subtype.val (J : Set (Set.range C.simple))) ⊓
          (Subgroup.closure (Set.image Subtype.val (I : Set (Set.range C.simple)))).map
            (MulAut.conj d).toMonoidHom =
          Subgroup.closure (Set.image Subtype.val
            ({s : Set.range C.simple | s ∈ J ∧ ∃ t ∈ I, d * t.1 * d⁻¹ = s.1}))) ∧
    (∀ (R : Type) [CommRing R] (P : Polynomial R), P.Monic →
      ∃ C : Matrix (Fin P.natDegree) (Fin P.natDegree) R,
        C.charpoly = P ∧
        Nonempty (AdjoinRoot P ≃ₐ[R]
          Subalgebra.centralizer R
            ({Matrix.toLin' C} : Set (Module.End R (Fin P.natDegree → R)))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ A _
    refine ⟨LFInfra.Weil.lower K A,
      fun i σ => LFInfra.Weil.mem_lower K A i σ,
      fun i => LFInfra.Weil.lower_normal K A i,
      LFInfra.Weil.lower_zero K A,
      LFInfra.Weil.lower_antitone K A,
      fun σ hσ => LFInfra.Weil.eq_one_of_mem_all K A σ hσ⟩
  · intro R _ _ _ ψ hψ χ hχ
    exact ⟨fun b hb => LFInfra.WhittakerBessel.gauss_nonunit χ ψ hχ hb,
      LFInfra.WhittakerBessel.gauss_parseval χ ψ hψ⟩
  · intro B W _ _ M C _ J I w
    let A := LFInfra.AubertZelevinsky.Weyl.ofCoxeter C
    obtain ⟨d, hd_mem, hd_rep⟩ := A.representative J I w
    have hwd : w ∈ DoubleCoset.doubleCoset d (A.par J) (A.par I) := by
      rw [DoubleCoset.doubleCoset_eq_of_mem hd_mem]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    obtain ⟨a, ha, b, hb, hw⟩ := DoubleCoset.mem_doubleCoset.mp hwd
    refine ⟨d, ⟨a, ha, b, hb, hw⟩, ?_, ?_⟩
    · intro a' ha' b' hb'
      exact (A.minimal_iff.mp hd_rep) (a' * d * b') (DoubleCoset.mem_doubleCoset.mpr ⟨a', ha', b', hb', rfl⟩)
    · have hkm := A.kilmoyer hd_rep
      change Subgroup.closure (Set.image Subtype.val (J : Set (Set.range C.simple))) ⊓
          (Subgroup.closure (Set.image Subtype.val (I : Set (Set.range C.simple)))).map
            (MulAut.conj d).toMonoidHom =
        Subgroup.closure (Set.image Subtype.val (A.cut d J I : Set (Set.range C.simple))) at hkm
      rw [hkm]
      congr 1
      congr 1
      ext s
      simp only [Finset.mem_coe, A.mem_cut, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hsJ, t, htI, hst⟩
        exact ⟨hsJ, t, htI, mul_inv_eq_iff_eq_mul.mpr hst.symm⟩
      · rintro ⟨hsJ, t, htI, hst⟩
        exact ⟨hsJ, t, htI, (mul_inv_eq_iff_eq_mul.mp hst).symm⟩
  · intro R _ P hP
    let C := LanglandsGaloisGeo.LLCGL2Hitchin.companion hP
    have hch : C.charpoly = P := LanglandsGaloisGeo.LLCGL2Hitchin.companion_charpoly hP
    have haeval : Polynomial.aeval (Matrix.toLin' C) P = 0 := by
      have h1 := LinearMap.aeval_self_charpoly (Matrix.toLin' C)
      rw [Matrix.charpoly_toLin', hch] at h1
      exact h1
    exact ⟨C, hch, ⟨LanglandsGaloisGeo.LLCGL2Hitchin.centralizerEquiv hP haeval
      (LanglandsGaloisGeo.LLCGL2Hitchin.companion_cyclic hP)⟩⟩
