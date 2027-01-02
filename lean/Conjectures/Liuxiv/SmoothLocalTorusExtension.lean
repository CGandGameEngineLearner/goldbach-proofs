import Conjectures.Liuxiv.LatticeCharacterExtension
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.FiniteAbelian.Duality

noncomputable section
namespace Liuxiv.SmoothLocalTorusExtension

variable {U A B C D G k : Type} [CommGroup U] [CommGroup A] [CommGroup B]
    [CommGroup C] [CommGroup D] [CommGroup G] [Field k]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ZeroDimensionalSpace G]

def extensions (f : U →* G) (η : U →* kˣ) (N : Subgroup G) :=
  {χ : (G ⧸ N) →* kˣ // ∀ u, χ (QuotientGroup.mk' N (f u)) = η u}

omit [T2Space G] [ZeroDimensionalSpace G] in
private lemma finite_quotient_of_isOpen_compact (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    Finite (G ⧸ N) := by
  classical
  have hcov : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x => g * x) '' (N : Set G) := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, 1, N.one_mem, mul_one g⟩
  have hopen : ∀ g : G, IsOpen ((fun x => g * x) '' (N : Set G)) := fun g =>
    (Homeomorph.mulLeft g).isOpenMap _ hN
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hsurj : Function.Surjective (fun g : S => (g.1 : G ⧸ N)) := by
    intro q
    refine Quotient.inductionOn' q fun x => ?_
    rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨g, hgS, n, hn, rfl⟩
    refine ⟨⟨g, hgS⟩, ?_⟩
    symm
    change (g : G ⧸ N) * (n : G ⧸ N) = (g : G ⧸ N)
    rw [(QuotientGroup.eq_one_iff n).mpr hn, mul_one]
  exact Finite.of_surjective _ hsurj

theorem extend [IsAlgClosed k] [CharZero k]
    (i : U →* A) (q : A →* B) (w : A →* C) (d : B →* D) (π : B →* G)
    (hi : Function.Injective i) (hw : ∀ u, w (i u) = 1)
    (sep : ∀ a ∈ q.ker, w a = 1 → a = 1)
    (deg : ∀ u, d (q (i u)) = 1) (lat : ∀ b ∈ π.ker, d b = 1 → b = 1)
    (hq : Continuous (q.comp i)) (hp : Continuous π) (hs : Function.Surjective π)
    (η : U →* kˣ) (smooth : IsOpen (η.ker : Set U)) (W : Set G)
    (wo : IsOpen W) (w1 : 1 ∈ W) :
    let f := π.comp (q.comp i)
    Topology.IsClosedEmbedding f ∧
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ (J : Set G) ⊆ W ∧ J.comap f ≤ η.ker ∧
      ∀ N : Subgroup G, IsOpen (N : Set G) → N ≤ J →
        Finite (G ⧸ N) ∧ Nonempty (extensions f η N) ∧
        Nat.card (extensions f η N) = Nat.card (G ⧸ (N ⊔ f.range)) ∧
        ∃ χ : B →* kˣ, (∀ u, χ (q (i u)) = η u) ∧ N.comap π ≤ χ.ker ∧
          IsOpen (χ.ker : Set B) ∧ Set.Finite (Set.range χ) ∧
          ∀ b, χ b ^ Nat.card (G ⧸ N) = 1 := by
  classical
  have _ := hs
  have _ : True := (fun (_ : IsTopologicalGroup U) => trivial) inferInstance
  intro f
  have hf_cont : Continuous f := hp.comp hq
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have hker : u₁ * u₂⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have h1 : q (i (u₁ * u₂⁻¹)) ∈ π.ker := hker
    have h2 : q (i (u₁ * u₂⁻¹)) = 1 := lat _ h1 (deg _)
    have h3 : i (u₁ * u₂⁻¹) ∈ q.ker := h2
    have h4 : i (u₁ * u₂⁻¹) = 1 := sep _ h3 (hw _)
    have h5 : u₁ * u₂⁻¹ = 1 := hi (h4.trans (map_one i).symm)
    exact mul_inv_eq_one.mp h5
  have hf_emb : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  refine ⟨hf_emb, ?_⟩
  -- Build open neighborhood W' of 1 avoiding f '' (η.ker)ᶜ
  have hcl_img : IsClosed (f '' (η.ker : Set U)ᶜ) :=
    hf_emb.isClosedMap _ smooth.isClosed_compl
  have h1_not : (1 : G) ∉ f '' (η.ker : Set U)ᶜ := by
    rintro ⟨u, hu, hfu⟩
    have hu1 : u = 1 := hf_inj (hfu.trans (map_one f).symm)
    exact hu (hu1 ▸ η.ker.one_mem)
  have hW'_open : IsOpen (W ∩ (f '' (η.ker : Set U)ᶜ)ᶜ) := wo.inter hcl_img.isOpen_compl
  have h1_W' : (1 : G) ∈ W ∩ (f '' (η.ker : Set U)ᶜ)ᶜ := ⟨w1, h1_not⟩
  obtain ⟨J, hJW'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW'_open h1_W'
  refine ⟨J.toSubgroup, J.isOpen', hJW'.trans Set.inter_subset_left, ?_, ?_⟩
  · intro u hu
    by_contra hnu
    have hfu : f u ∈ f '' (η.ker : Set U)ᶜ := ⟨u, hnu, rfl⟩
    exact (hJW' hu).2 hfu
  · intro N hNopen hNJ
    have hfinN : Finite (G ⧸ N) := finite_quotient_of_isOpen_compact N hNopen
    have hker_le : ((QuotientGroup.mk' N).comp f).ker ≤ η.ker := by
      intro u hu
      have hfuN : f u ∈ N := (QuotientGroup.eq_one_iff (f u)).mp hu
      have hfuJ : f u ∈ J.toSubgroup := hNJ hfuN
      by_contra hnu
      exact (hJW' hfuJ).2 ⟨u, hnu, rfl⟩
    obtain ⟨χ₀, hχ₀⟩ := (Liuxiv.LatticeCharacterExtension.factor_iff
      ((QuotientGroup.mk' N).comp f) η).mp hker_le
    have hχ₀_ext : χ₀ ∈ {χ : (G ⧸ N) →* kˣ | ∀ u, χ (QuotientGroup.mk' N (f u)) = η u} :=
      fun u => (hχ₀ u).symm
    have hne : Nonempty (extensions f η N) := ⟨⟨χ₀, hχ₀_ext⟩⟩
    -- Count extensions via bijection with (G ⧸ (N ⊔ f.range)) →* kˣ
    let e₁ : extensions f η N ≃ {ψ : (G ⧸ N) →* kˣ // ∀ u, ψ (QuotientGroup.mk' N (f u)) = 1} :=
      { toFun := fun χ => ⟨χ.1 * χ₀⁻¹, fun u => by
          change χ.1 (QuotientGroup.mk' N (f u)) * (χ₀ (QuotientGroup.mk' N (f u)))⁻¹ = 1
          rw [χ.2 u, hχ₀_ext u, mul_inv_cancel]⟩
        invFun := fun ψ => ⟨ψ.1 * χ₀, fun u => by
          change ψ.1 (QuotientGroup.mk' N (f u)) * χ₀ (QuotientGroup.mk' N (f u)) = η u
          rw [ψ.2 u, hχ₀_ext u, one_mul]⟩
        left_inv := fun χ => by
          apply Subtype.ext
          ext g
          simp
        right_inv := fun ψ => by
          apply Subtype.ext
          ext g
          simp }
    let e₂ : {ψ : (G ⧸ N) →* kˣ // ∀ u, ψ (QuotientGroup.mk' N (f u)) = 1} ≃
        ((G ⧸ (N ⊔ f.range)) →* kˣ) :=
      { toFun := fun ψ =>
          QuotientGroup.lift (N ⊔ f.range) (ψ.1.comp (QuotientGroup.mk' N)) (by
            intro g hg
            rcases Subgroup.mem_sup.mp hg with ⟨n, hn, _, ⟨u, rfl⟩, rfl⟩
            change ψ.1 (QuotientGroup.mk' N (n * f u)) = 1
            rw [map_mul, map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn,
              map_one, one_mul, ψ.2 u])
        invFun := fun φ =>
          ⟨QuotientGroup.lift N (φ.comp (QuotientGroup.mk' (N ⊔ f.range))) (by
              intro g hg
              change φ (QuotientGroup.mk' (N ⊔ f.range) g) = 1
              rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_sup_left hg),
                map_one]),
            fun u => by
              change φ (QuotientGroup.mk' (N ⊔ f.range) (f u)) = 1
              have hmem : f u ∈ N ⊔ f.range := Subgroup.mem_sup_right ⟨u, rfl⟩
              rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (f u)).mpr hmem, map_one]⟩
        left_inv := fun ψ => by
          apply Subtype.ext
          ext g
          rfl
        right_inv := fun φ => by
          ext g
          rfl }
    have hfinSup : Finite (G ⧸ (N ⊔ f.range)) := by
      have hsurj : Function.Surjective (QuotientGroup.map N (N ⊔ f.range) (MonoidHom.id G)
          (by intro g hg; exact Subgroup.mem_sup_left hg)) := by
        intro q
        refine Quotient.inductionOn' q fun g => ⟨(g : G ⧸ N), rfl⟩
      exact Finite.of_surjective _ hsurj
    have hcard : Nat.card (extensions f η N) = Nat.card (G ⧸ (N ⊔ f.range)) := by
      rw [Nat.card_congr (e₁.trans e₂)]
      have : NeZero (Monoid.exponent (G ⧸ (N ⊔ f.range))) :=
        ⟨Monoid.exponent_ne_zero_of_finite⟩
      exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ (N ⊔ f.range)) k
    let χ : B →* kˣ := χ₀.comp ((QuotientGroup.mk' N).comp π)
    refine ⟨hfinN, hne, hcard, χ, fun u => hχ₀_ext u, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rw [MonoidHom.mem_ker]
      change χ₀ (QuotientGroup.mk' N (π b)) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (π b)).mpr hb, map_one]
    · have hcomap_open : IsOpen ((N.comap π : Subgroup B) : Set B) := hNopen.preimage hp
      have hle : N.comap π ≤ χ.ker := by
        intro b hb
        rw [MonoidHom.mem_ker]
        change χ₀ (QuotientGroup.mk' N (π b)) = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (π b)).mpr hb, map_one]
      exact Subgroup.isOpen_mono hle hcomap_open
    · have hsub : Set.range χ ⊆ Set.range χ₀ := by
        rintro _ ⟨b, rfl⟩
        exact ⟨QuotientGroup.mk' N (π b), rfl⟩
      exact (Set.finite_range χ₀).subset hsub
    · intro b
      let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
      change (χ₀ (QuotientGroup.mk' N (π b))) ^ Nat.card (G ⧸ N) = 1
      rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]

end Liuxiv.SmoothLocalTorusExtension
