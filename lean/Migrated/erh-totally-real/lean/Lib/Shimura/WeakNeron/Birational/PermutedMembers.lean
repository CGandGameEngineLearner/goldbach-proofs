import Lib.Shimura.WeakNeron.Birational.AutomorphismOrder
import Lib.Shimura.WeakNeron.Birational.InvariantFrame
import Lib.Shimura.WeakNeron.Birational.OrderMonotone
import Lib.Shimura.WeakNeron.Birational.ProductOrder
import Lib.Shimura.WeakNeron.Birational.SelectMember

/-! # A birational group law on a member of a weak Néron family -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
namespace New.WeakNeron
theorem Model.twist_twist_symm {R K : Type} [CommRing R] [Field K] [Algebra R K] {A A' : Over (Spec (.of K))}
    (M : Model R A) (f : A ≅ A') : (M.twist f).twist f.symm = M := by
  obtain ⟨Y, e, h₁, h₂, h₃⟩ := M
  simp [Model.twist]

theorem exists_genIso_of_max_ord (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
    (hSH : SH R K) (π : R) (hπ : Irreducible π) (A : Over (Spec (.of K))) [IsAbelianScheme A]
    (I : Type) [Fintype I] [DecidableEq I] (D : I → VF A) (hD : IsFrame D)
    (J : Type) (M : J → Model R A) (hI : ∀ j, (M j).Irr) (hW : HasWeakNeronLifting M) (o : J → ℤ)
    (ho : ∀ j, HasOrd (M j) D π (o j)) (ρ : ℤ) (hρ : ∀ j, o j ≤ ρ) (f : A ≅ A) (i : J) (hi : o i = ρ) :
    ∃ i', o i' = ρ ∧ GenIso (M i) (M i') f.hom := by
  have hint := isIntegral_left_of_isAbelianScheme A
  obtain ⟨-, -, h3, -⟩ := GI.genIso_calculus R K hSH
  obtain ⟨hdvr, -, -, hfr⟩ := hSH
  have bound : ∀ (N : Model R A) (m : ℤ), N.Irr → HasOrd N D π m →
      m ≤ ρ ∧ (m = ρ → ∃ i', o i' = ρ ∧ GenIso N (M i') (𝟙 A)) := by
    intro N m hN hm
    obtain ⟨j, hj⟩ := exists_defAt_of_weakNeron R K A J M hW N hN
    obtain ⟨h₁, h₂⟩ := OrdMono.ord_mono R K π hπ A I D hD N (M j) m (o j) hN (hI j) hm (ho j) hj
    have := hρ j
    exact ⟨h₁.trans this, fun e => ⟨j, by omega, h₂ (by omega)⟩⟩
  obtain ⟨c, hc⟩ := OrdTwist.automorphism_shifts_jacobianOrder R K π hπ A I D hD f
  obtain ⟨c', hc'⟩ := OrdTwist.automorphism_shifts_jacobianOrder R K π hπ A I D hD f.symm
  have t₁ := hc _ _ (ho i)
  have t₂ := hc' _ _ (ho i)
  have t₃ := hc' _ _ t₁
  rw [Model.twist_twist_symm] at t₃
  have e₃ := (Ord.existsUnique_hasOrd R K π hπ A I D hD (M i) (hI i)).unique t₃ (ho i)
  have i₁ : ((M i).twist f).Irr := hI i
  have i₂ : ((M i).twist f.symm).Irr := hI i
  obtain ⟨b₁, b₁'⟩ := bound _ _ i₁ t₁
  obtain ⟨b₂, -⟩ := bound _ _ i₂ t₂
  obtain ⟨i', hi', hg⟩ := b₁' (by omega)
  exact ⟨i', hi', (h3 A A (M i) (M i') f).2.1.2 hg⟩

theorem nonempty_of_weakNeron {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
    (hSH : SH R K) {A : Over (Spec (.of K))} [AddObj A] {J : Type} {M : J → Model R A} (hW : HasWeakNeronLifting M) :
    Nonempty J := by
  obtain ⟨hdvr, -, -, hfr⟩ := hSH
  obtain ⟨i, -⟩ := hW R K (by simp) (0 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left (by
    rw [← Category.assoc, Over.w]
    simp)
  exact ⟨i⟩

theorem exists_permuted_members (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] (hSH : SH R K) (A : Over (Spec (.of K))) [IsAbelianScheme A] (n : ℕ) (M : Fin n → Model R A) (hI : ∀ i, (M i).Irr) (hW : HasWeakNeronLifting M) : ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ (f : A ≅ A), ∀ i ∈ S, ∃ i' ∈ S, GenIso (M i) (M i') f.hom) ∧ ∀ (Θ : A ⊗ A ≅ A ⊗ A), ∀ i ∈ S, ∀ j ∈ S, ∃ i' ∈ S, ∃ j' ∈ S, GenIso ((M i).prod (M j)) ((M i').prod (M j')) Θ.hom := by
  have hne := nonempty_of_weakNeron hSH hW
  have hdvr := hSH.1
  have hfr := hSH.2.2.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := isIntegral_left_of_isAbelianScheme A
  obtain ⟨g, hg⟩ := exists_dim_of_preconnected A.hom (genericPoint A.left)
  obtain ⟨D, hD⟩ := exists_vectorFieldFrame K A g hg
  choose o ho using fun i => (Ord.existsUnique_hasOrd R K π hπ A (Fin g) D hD (M i) (hI i)).exists
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max o
  refine ⟨Finset.univ.filter fun i => o i = o i₀, ⟨i₀, by simp⟩, ?_, ?_⟩
  · intro f i hi
    obtain ⟨i', hi', h⟩ := exists_genIso_of_max_ord R K hSH π hπ A _ D hD _ M hI hW o ho (o i₀) hi₀ f i
      (by simpa using hi)
    exact ⟨i', by simpa using hi', h⟩
  · intro Θ i hi j hj
    have hi : o i = o i₀ := by simpa using hi
    have hj : o j = o i₀ := by simpa using hj
    obtain ⟨D₂, hD₂, hp⟩ := OrdProd.ord_prod R K hSH π hπ A A _ _ D D hD hD
    obtain ⟨p₁, p₂⟩ := prod_irr_and_weakNeron R K hSH A A
    obtain ⟨⟨i', j'⟩, h', h⟩ := exists_genIso_of_max_ord R K hSH π hπ (A ⊗ A)
      _ D₂ hD₂ (Fin n × Fin n)
      (fun p => (M p.1).prod (M p.2)) (fun p => p₁ _ _ (hI _) (hI _)) (p₂ _ _ M M hW hW)
      (fun p => o p.1 + o p.2) (fun p => hp _ _ _ _ (hI _) (hI _) (ho _) (ho _)) (o i₀ + o i₀)
      (fun p => add_le_add (hi₀ _) (hi₀ _)) Θ (i, j) (by simp [hi, hj])
    have a₁ := hi₀ i'
    have a₂ := hi₀ j'
    have h' : o i' + o j' = o i₀ + o i₀ := h'
    exact ⟨i', by simp; omega, j', by simp; omega, h⟩


/-- Some member carries a birational group law; a common positive multiple of every
rational translation is generically an open isomorphism on that member. -/
theorem exists_weakNeronModel_birational_groupLaw (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] (hSH : SH R K) (A : Over (Spec (.of K))) [IsAbelianScheme A]
    (n : ℕ) (M : Fin n → Model R A) (hI : ∀ i, (M i).Irr) (hW : HasWeakNeronLifting M) :
    ∃ N : Model R A, BirLaw N ∧ ∃ c : ℕ, 1 ≤ c ∧ ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ A,
      GenIso N N (transl (c • a)).hom := by
  obtain ⟨S, hne, h1, h2⟩ := exists_permuted_members R K hSH A n M hI hW
  exact exists_birLaw_of_permuted_members R K hSH A n M hI S hne h1 h2

end New.WeakNeron
