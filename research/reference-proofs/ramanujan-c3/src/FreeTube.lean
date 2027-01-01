import InnerDiscrete
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem free_tube (Γ : Subgroup A) (hd : DiscreteTopology Γ) (C : Set A) (hc : IsCompact C) :
    ∃ W : Set A, IsOpen W ∧ 1 ∈ W ∧ ∀ x ∈ C, ∀ g ∈ Γ, x⁻¹*g*x ∈ W → g = 1 := by
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have h : (1 : A) ∈ U := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' U
    rw [he]
    exact rfl
  let f : A × A → A := fun z => z.1 * z.2 * z.1⁻¹
  have hs : C ×ˢ ({1} : Set A) ⊆ f ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 1 at hy
    simpa [f,hy]
  obtain ⟨V,W,_,hw,hv,hw',e⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.preimage (show Continuous f by unfold f;fun_prop)) hs
  refine ⟨W,hw,hw' rfl,fun x hx g hg h' => ?_⟩
  have t : f (x,x⁻¹*g*x) ∈ U := e ⟨hv hx,h'⟩
  have q : (⟨g,hg⟩ : Γ) ∈ Subtype.val ⁻¹' U := by
    change g ∈ U
    simpa [f,mul_assoc] using t
  rw [he] at q
  exact congrArg Subtype.val (show (⟨g,hg⟩ : Γ) = 1 from q)

variable [T2Space A] [TotallyDisconnectedSpace A]

theorem uniform_free {B : Type} [Finite B] (K : BundleLevel A)
    (Γ : B → Subgroup A) (hd : ∀ i, DiscreteTopology (Γ i)) (C : B → Set A)
    (hc : ∀ i, IsCompact (C i)) :
    ∃ L : BundleLevel A, L.group ≤ K.group ∧
      ∀ i, ∀ x ∈ C i, ∀ g ∈ Γ i, x⁻¹*g*x ∈ L.group → g = 1 := by
  choose W hW h1 hf using fun i => free_tube (Γ i) (hd i) (C i) (hc i)
  obtain ⟨L,hL,e⟩ := shrink_open K _ (isOpen_iInter_of_finite hW) (Set.mem_iInter.mpr h1)
  exact ⟨L,hL,fun i x hx g hg h => hf i x hx g hg (Set.mem_iInter.mp (e h) i)⟩
