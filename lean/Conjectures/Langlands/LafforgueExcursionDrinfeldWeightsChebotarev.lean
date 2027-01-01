import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Release
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Release
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Release
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.Release

/-!
# Langlands Excursion Algebra, Drinfeld Lemma, Deligne Weights & Local-Global Wild Toolkit (Lineage D2)

Partial toolkit contributed by Chihaya Anon.
Re-exports four verified sub-libraries (Excursion, LocalGlobalWild, GOSDrinfeld, WeightsChebotarev)
and certifies five pure-Mathlib theorems.
-/

theorem Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (N : Module.End K V) (m : ℕ), N ^ (m + 1) = 0 → ∃! F : ℤ → Submodule K V, Monotone F ∧ F (-(m : ℤ) - 1) = ⊥ ∧ F (m : ℤ) = ⊤ ∧ (∀ (k : ℤ) (x : V), x ∈ F k → N x ∈ F (k - 2)) ∧ (∀ a : ℕ, (∀ x ∈ F (a : ℤ), (N ^ a) x ∈ F (-(a : ℤ) - 1) → x ∈ F ((a : ℤ) - 1)) ∧ (∀ y ∈ F (-(a : ℤ)), ∃ x ∈ F (a : ℤ), (N ^ a) x - y ∈ F (-(a : ℤ) - 1)))) ∧ (∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (A D : Matrix ι ι K), A.charpoly = D.charpoly ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → Matrix.trace (A ^ k) = Matrix.trace (D ^ k)) ∧ (∀ (G : Type) [Group G] [Fintype G] (N : ℕ) (L : ℕ → Subgroup G), Antitone L → (∀ i : ℕ, N < i → L i = ⊥) → ∀ (d : G → ℕ), (∀ g : G, g ∈ L 0 → g ≠ 1 → ∀ i : ℕ, g ∈ L i ↔ i < d g) → ∃ S : Finset G, (∀ g : G, g ∈ S ↔ g ∈ L 0 ∧ g ≠ 1) ∧ Finset.sum S d = Finset.sum (Finset.range (N + 1)) (fun i => Nat.card (L i) - 1)) ∧ (∀ (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p], let base : IntermediateField k (RatFunc k) := IntermediateField.adjoin k ({(RatFunc.X : RatFunc k) ^ p - RatFunc.X} : Set (RatFunc k)); IsGalois base (RatFunc k) ∧ Nat.card (RatFunc k ≃ₐ[base] RatFunc k) = p ∧ IsCyclic (RatFunc k ≃ₐ[base] RatFunc k)) ∧ Function.Injective (fun z : ℤ => (fun n : ℕ+ => (z : ZMod n))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ N m hn
    obtain ⟨F, hF, hFu⟩ := LanglandsGaloisGeo.WeightsChebotarev.monodromyFiltration (N := N) (m := m) hn
    have to_prop : ∀ G : ℤ → Submodule K V,
        LanglandsGaloisGeo.WeightsChebotarev.Deligne N m G ↔
        (Monotone G ∧ G (-(m : ℤ) - 1) = ⊥ ∧ G (m : ℤ) = ⊤ ∧
          (∀ (k : ℤ) (x : V), x ∈ G k → N x ∈ G (k - 2)) ∧
          (∀ a : ℕ, (∀ x ∈ G (a : ℤ), (N ^ a) x ∈ G (-(a : ℤ) - 1) → x ∈ G ((a : ℤ) - 1)) ∧
            (∀ y ∈ G (-(a : ℤ)), ∃ x ∈ G (a : ℤ), (N ^ a) x - y ∈ G (-(a : ℤ) - 1)))) := by
      intro G
      constructor
      · intro hG
        refine ⟨hG.mono, hG.start, hG.stop, hG.shift, fun a => ⟨?_, ?_⟩⟩
        · intro x hx hnx
          have hz : hG.toLowers.hardMap a (LanglandsGaloisGeo.WeightsChebotarev.cls x hx) = 0 := by
            change LanglandsGaloisGeo.WeightsChebotarev.cls ((N ^ a) x) _ = 0
            exact LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mpr hnx
          have h0 : LanglandsGaloisGeo.WeightsChebotarev.cls x hx = 0 :=
            (hG.hard a).1 (hz.trans (map_zero _).symm)
          exact LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mp h0
        · intro y hy
          obtain ⟨q, hq⟩ := (hG.hard a).2 (LanglandsGaloisGeo.WeightsChebotarev.cls y hy)
          obtain ⟨x, hx, rfl⟩ := LanglandsGaloisGeo.WeightsChebotarev.represent q
          refine ⟨x, hx, ?_⟩
          have hsub : LanglandsGaloisGeo.WeightsChebotarev.cls ((N ^ a) x - y)
              ((G (-(a : ℤ))).sub_mem (hG.toLowers.pow (by omega) hx) hy) = 0 := by
            have h1 : LanglandsGaloisGeo.WeightsChebotarev.cls ((N ^ a) x) (hG.toLowers.pow (by omega) hx) =
                LanglandsGaloisGeo.WeightsChebotarev.cls y hy := hq
            exact (sub_eq_zero.mpr h1)
          exact LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mp hsub
      · rintro ⟨hmono, hstart, hstop, hshift, hhard⟩
        let hlow : LanglandsGaloisGeo.WeightsChebotarev.Lowers N G := ⟨hshift⟩
        refine ⟨hlow, hmono, hstart, hstop, fun a => ⟨?_, ?_⟩⟩
        · refine (injective_iff_map_eq_zero (hlow.hardMap a)).mpr fun q hq => ?_
          obtain ⟨x, hx, rfl⟩ := LanglandsGaloisGeo.WeightsChebotarev.represent q
          have hnx : (N ^ a) x ∈ G (-(a : ℤ) - 1) :=
            LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mp hq
          exact LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mpr ((hhard a).1 x hx hnx)
        · intro q
          obtain ⟨y, hy, rfl⟩ := LanglandsGaloisGeo.WeightsChebotarev.represent q
          obtain ⟨x, hx, hxy⟩ := (hhard a).2 y hy
          refine ⟨LanglandsGaloisGeo.WeightsChebotarev.cls x hx, ?_⟩
          apply sub_eq_zero.mp
          exact LanglandsGaloisGeo.WeightsChebotarev.cls_zero.mpr hxy
    exact ⟨F, (to_prop F).mp hF, fun G hG => hFu G ((to_prop G).mpr hG)⟩
  · intro K ι _ _ _ _ A D
    exact LFInfra.Excursion.Newton.charpoly_iff A D
  · intro G _ _ N L hanti hends d hcrit
    classical
    let T : LanglandsGaloisGeo.GOSDrinfeld.Tower G := ⟨L, N, hanti, hends⟩
    have hcrit' : ∀ g ∈ T.nonid 0, ∀ i, g ∈ T.level i ↔ i < d g := by
      intro g hg
      have hne : g ≠ 1 := (Finset.mem_erase.mp hg).1
      have hmem : g ∈ L 0 := by
        simpa [LanglandsGaloisGeo.GOSDrinfeld.Tower.nonid, LanglandsGaloisGeo.GOSDrinfeld.members, T] using (Finset.mem_erase.mp hg).2
      exact hcrit g hmem hne
    refine ⟨T.nonid 0, ?_, ?_⟩
    · intro g
      simp only [LanglandsGaloisGeo.GOSDrinfeld.Tower.nonid, LanglandsGaloisGeo.GOSDrinfeld.mem_members, Finset.mem_erase, T, and_comm]
    · simpa [LanglandsGaloisGeo.GOSDrinfeld.Tower.different, LanglandsGaloisGeo.GOSDrinfeld.Tower.layers, T] using T.hilbert_count d hcrit'
  · intro k _ _ p _ _
    have h := LFInfra.LocalGlobalWild.Covers.cyclic_AS (k := k) p
    have heq : LFInfra.LocalGlobalWild.Covers.base ((Polynomial.X : Polynomial k) ^ p - Polynomial.X) =
        IntermediateField.adjoin k ({(RatFunc.X : RatFunc k) ^ p - RatFunc.X} : Set (RatFunc k)) := by
      simp [LFInfra.LocalGlobalWild.Covers.base, LFInfra.LocalGlobalWild.Covers.z, map_sub, map_pow]
    exact heq ▸ h
  · intro x y hxy
    apply LFInfra.LocalGlobalWild.WeilGroupDegree.intCast_injective
    apply Subtype.ext
    funext n
    exact congrFun hxy n
