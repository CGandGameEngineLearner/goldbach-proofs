import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Release
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.Release

/-!
Paper Lineage A Foundation Toolkit (contributed by Chihaya Anon):
Iwahori-Matsumoto (1965), Chevalley-Steinberg (1955-1968), Bruhat-Tits (1972),
Godement-Jacquet (1972), Casselman-Shalika (1980), and Haines-Kottwitz-Prasad (2010).
-/

theorem Conjectures.Langlands.IwahoriHeckeCasselmanShalika :
    ((∀ (G : Type) [Group G] (Δ : Submonoid G) (H : Subgroup G)
      [IsHeckeTriple Δ H H],
      ∃ mul : HeckeCosetModule Δ H H ℤ →+
              HeckeCosetModule Δ H H ℤ →+
              HeckeCosetModule Δ H H ℤ,
        (∀ f g h, mul (mul f g) h = mul f (mul g h)) ∧
        ∃ one : HeckeCosetModule Δ H H ℤ,
          (∀ f, mul one f = f) ∧ (∀ f, mul f one = f)) ∧
    (∀ (K : Type) [Fintype K] [DecidableEq K] (R : Type) [CommRing R]
      (f : Option K → R) (p : Option K),
      (Finset.sum (Finset.univ.filter (fun y : Option K => y ≠ p))
        (fun y => Finset.sum (Finset.univ.filter (fun z : Option K => z ≠ y)) f)) =
        ((Fintype.card K : R) - 1) *
          (Finset.sum (Finset.univ.filter (fun y : Option K => y ≠ p)) f) +
        (Fintype.card K : R) * f p) ∧
    (∀ (R F : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field F] [Algebra R F] [IsFractionRing R F] (π : R), Irreducible π →
      ∀ (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F),
        ∃! w : Fin n → ℤ, Antitone w ∧
          ∃ u v : Matrix.GeneralLinearGroup (Fin n) R,
            g.1 = RingHom.mapMatrix (algebraMap R F) u.1 *
              Matrix.diagonal (fun i => (algebraMap R F π) ^ w i) *
              RingHom.mapMatrix (algebraMap R F) v.1) ∧
    (∀ (R F : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field F] [Algebra R F] [IsFractionRing R F] [Finite (IsLocalRing.ResidueField R)]
      (π : R), Irreducible π → ∀ (n : ℕ),
      ∃ I : Subgroup (Matrix.GeneralLinearGroup (Fin n) F),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) F, g ∈ I ↔
          (∀ i j : Fin n, ∃ r : R, g.1 i j = (algebraMap R F π) ^ (if j < i then (1 : ℤ) else 0) * algebraMap R F r) ∧
          (∀ i j : Fin n, ∃ r : R, g⁻¹.1 i j = (algebraMap R F π) ^ (if j < i then (1 : ℤ) else 0) * algebraMap R F r)) ∧
        (∀ g : Matrix.GeneralLinearGroup (Fin n) F,
          ∃! p : (Fin n → ℤ) × Equiv.Perm (Fin n),
            ∃ x y : I, ∃ m : Matrix.GeneralLinearGroup (Fin n) F,
              m.1 = Matrix.diagonal (fun i => (algebraMap R F π) ^ p.1 i) *
                Matrix.of (fun i j => if p.2 j = i then (1 : F) else 0) ∧
              g = x.1 * m * y.1)) ∧
    (∀ (n : ℕ) (z : Fin n → ℂ) (u : ℂ), (∀ i : Fin n, ‖z i * u‖ < 1) →
      HasSum (fun d : ℕ =>
        (Finset.sum (Finset.piAntidiag (Finset.univ : Finset (Fin n)) d)
          (fun m => Finset.prod (Finset.univ : Finset (Fin n)) (fun i => z i ^ m i))) * u ^ d)
        (Finset.prod (Finset.univ : Finset (Fin n)) (fun i => (1 - z i * u)⁻¹)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ Δ H _
    letI := LFInfra.Hecke.heckeRing Δ H ℤ
    exact ⟨AddMonoidHom.mul, fun f g h => mul_assoc f g h, 1, one_mul, mul_one⟩
  · intro K _ _ R _ f p
    have hT (g : Option K → R) (q : Option K) :
        Finset.sum (Finset.univ.filter (fun y : Option K => y ≠ q)) g =
          LFInfra.IwahoriSatake.RankOne.T g q := by
      simp [LFInfra.IwahoriSatake.RankOne.T, LFInfra.IwahoriSatake.RankOne.neighbors,
        Finset.filter_ne']
    have h1 : (Finset.sum (Finset.univ.filter (fun y : Option K => y ≠ p))
        (fun y => Finset.sum (Finset.univ.filter (fun z : Option K => z ≠ y)) f)) =
        LFInfra.IwahoriSatake.RankOne.T (LFInfra.IwahoriSatake.RankOne.T f) p := by
      rw [← hT]
      refine Finset.sum_congr rfl fun y _ => hT f y
    rw [h1, hT]
    exact LFInfra.IwahoriSatake.RankOne.quadratic (k := K) (R := R) f p
  · intro R F _ _ _ _ _ _ π hπ n g
    exact LFInfra.BruhatTits.cartan (R := R) (F := F) hπ g
  · intro R F _ _ _ _ _ _ _ π hπ n
    refine ⟨LanglandsGroups.HigherRankBT.iw π F n hπ, fun g => Iff.rfl, fun g => ?_⟩
    obtain ⟨w, hw, huniq⟩ := LanglandsGroups.HigherRankBT.unique_position (R := R) (F := F) hπ g
    refine ⟨(Multiplicative.toAdd w.left, w.right), ?_, ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hw
      refine ⟨⟨x, hx⟩, ⟨y, hy⟩, LanglandsGroups.HigherRankBT.dot F hπ w, ?_, hxy⟩
      have hw_eq : w = LanglandsGroups.HigherRankBT.Weyl.elem (Multiplicative.toAdd w.left) w.right := by
        cases w; rfl
      rw [hw_eq]
      exact LanglandsGroups.HigherRankBT.dot_matrix (R := R) (F := F) hπ (Multiplicative.toAdd w.left) w.right
    · rintro ⟨a, σ⟩ ⟨x, y, m, hm, hgm⟩
      have hm_eq : m = LanglandsGroups.HigherRankBT.dot F hπ (LanglandsGroups.HigherRankBT.Weyl.elem a σ) := by
        apply Units.ext
        rw [hm, LanglandsGroups.HigherRankBT.dot_matrix (R := R) (F := F) hπ a σ]
      have hmem : g ∈ LanglandsGroups.HigherRankBT.cellSet F hπ (LanglandsGroups.HigherRankBT.Weyl.elem a σ) :=
        DoubleCoset.mem_doubleCoset.mpr ⟨x.1, x.2, y.1, y.2, by simpa [hm_eq] using hgm⟩
      have heq := huniq _ hmem
      cases w
      cases heq
      rfl
  · intro n z u hu
    have _ := LFInfra.RootTits.A2.commutator (R := ℤ)
    have _ := LanglandsGroups.ChevalleyAllTypes.Coords.cartanE8
    simpa [LanglandsAutomorphic.GodementJacquetCS.GJ.homogeneous,
      LanglandsAutomorphic.GodementJacquetCS.GJ.compositions,
      LanglandsAutomorphic.GodementJacquetCS.GJ.monomial,
      LanglandsAutomorphic.GodementJacquetCS.GJ.principal,
      LanglandsAutomorphic.GodementJacquetCS.GJ.factor,
      LanglandsAutomorphic.GodementJacquetCS.GJ.parameter] using
      LanglandsAutomorphic.GodementJacquetCS.GJ.graded z u hu
