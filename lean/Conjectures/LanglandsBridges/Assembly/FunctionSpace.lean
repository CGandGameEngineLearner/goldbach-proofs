import Conjectures.LanglandsBridges.Assembly.Synthesis
import Conjectures.LanglandsBridges.AutomorphicLevelSupportOccurrence

namespace LiuSynthesis
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Use the identity quotient of the full function space. -/
theorem occursOfSupport (Γ : Subgroup G) (A : Submodule ℂ (G → ℂ))
      (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
      (hright : ∀ f ∈ A, ∀ a : G, (fun g => f (g * a)) ∈ A)
      (hsmooth : ∀ f ∈ A, ∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ j ∈ J, ∀ g, f (g * j) = f g)
      (hsupp : ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
        ∃ C : Set G, IsCompact C ∧ ∀ f ∈ A, (∀ l ∈ L, ∀ g, f (g * l) = f g) →
          ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) :
      ∃ ρ : Representation ℂ G A, (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧ Occurs ρ ρ := by
  obtain ⟨ρ,hρ,had⟩ :=
    Conjectures.LanglandsBridges.AutomorphicLevelSupportOccurrence G Γ A hleft hright hsmooth hsupp
  let B : Submodule ℂ A := ⊤
  let q : B →ₗ[ℂ] A := B.subtype
  have hs : ∀ a, ∀ x ∈ B, ρ a x ∈ B := fun _ _ _ => by simp [B]
  have hq : Function.Surjective q := fun x => ⟨⟨x,by simp [B]⟩, rfl⟩
  have he : ∀ a (x y : B), y.val = ρ a x.val → q y = ρ a (q x) := fun _ _ _ h => h
  exact ⟨ρ,hρ,⟨B,hs,q,hq,he⟩,had A ρ B q hs hq he⟩

/-- A locally constant left-invariant function with compact support modulo Γ
is fixed on the right by a single open subgroup. -/
theorem rightSmoothOfCompactSupport (Γ : Subgroup G) (f : G → ℂ)
    (hleft : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hf : IsLocallyConstant f)
    (C : Set G) (hc : IsCompact C)
    (hs : ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) :
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ ∀ j ∈ J, ∀ g, f (g * j) = f g := by
  let R : Set (G × G) := {p | f (p.1 * p.2) = f p.1}
  have ho : IsOpen R :=
    ((hf.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
      (hf.comp_continuous continuous_fst)) {p : ℂ × ℂ | p.1 = p.2}
  have hR : C ×ˢ ({1} : Set G) ⊆ R := by
    rintro ⟨c,j⟩ ⟨_,hj⟩
    change j = 1 at hj
    change f (c * j) = f c
    rw [hj,mul_one]
  obtain ⟨u,v,_,hv,hCu,hv1,hsub⟩ :=
    generalized_tube_lemma hc isCompact_singleton ho hR
  have h1 : (1 : G) ∈ v := hv1 (Set.mem_singleton _)
  have hgood (j : G) (hj : j ∈ v) (g : G) (hg : f g ≠ 0) : f (g * j) = f g := by
    obtain ⟨γ,hγ,c,hc',rfl⟩ := hs g hg
    have h : f (c * j) = f c := hsub (show (c,j) ∈ u ×ˢ v from ⟨hCu hc',hj⟩)
    rw [mul_assoc,hleft γ hγ,hleft γ hγ,h]
  let J : Subgroup G :=
    { carrier := {k | ∀ g, f (g * k) = f g}
      one_mem' := by intro g; simp
      mul_mem' := by
        intro a b ha hb g
        rw [← mul_assoc,hb,ha]
      inv_mem' := by
        intro a ha g
        simpa using (ha (g * a⁻¹)).symm }
  refine ⟨J, J.isOpen_of_mem_nhds (g := (1:G)) ?_, fun _ hj => hj⟩
  have hint : v ∩ (fun g : G => g⁻¹) ⁻¹' v ∈ nhds (1:G) :=
    (hv.inter (hv.preimage continuous_inv)).mem_nhds
      ⟨h1, show (1:G)⁻¹ ∈ v by simpa using h1⟩
  apply Filter.mem_of_superset hint
  intro j hj g
  by_cases hg : f g = 0
  · by_cases hgj : f (g * j) = 0
    · exact hgj.trans hg.symm
    simpa using (hgood j⁻¹ hj.2 (g * j) hgj).symm
  exact hgood j hj.1 g hg

/-- Each compact-open level needs a finite set of double cosets for all
its invariant functions. Individual supports may use different compact sets. -/
theorem occursOfDoubleCosets (Γ : Subgroup G) (A : Submodule ℂ (G → ℂ))
    (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hright : ∀ f ∈ A, ∀ a : G, (fun g => f (g * a)) ∈ A)
    (hloc : ∀ f ∈ A, IsLocallyConstant f)
    (hmod : ∀ f ∈ A, ∃ C : Set G, IsCompact C ∧
      ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c)
    (hfinite : ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
      ∃ S : Finset G, ∀ f ∈ A, (∀ l ∈ L, ∀ g, f (g * l) = f g) →
        ∀ g, f g ≠ 0 → ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ L) :
    ∃ ρ : Representation ℂ G A, (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧ Occurs ρ ρ := by
  apply occursOfSupport Γ A hleft hright
  · intro f hf
    obtain ⟨C,hc,hs⟩ := hmod f hf
    exact rightSmoothOfCompactSupport Γ f (hleft f hf) (hloc f hf) C hc hs
  intro L ho hc
  obtain ⟨S,hS⟩ := hfinite L ho hc
  refine ⟨(fun p : G × G => p.1 * p.2) '' ((↑S : Set G) ×ˢ (L : Set G)),
    (S.finite_toSet.isCompact.prod hc).image (continuous_fst.mul continuous_snd), ?_⟩
  intro f hf hL g hg
  obtain ⟨s,hs,hg'⟩ := hS f hf hL g hg
  obtain ⟨γ,hγ,l,hl,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg'
  exact ⟨γ,hγ,s * l,⟨(s,l),⟨hs,hl⟩,rfl⟩, mul_assoc γ s l⟩

/-- The inverse of g gives the class of Γg in the Mathlib right quotient G ⧸ Γ.
This works without normality or discreteness of Γ. -/
theorem compactLiftLeft [WeaklyLocallyCompactSpace G] (Γ : Subgroup G)
    (T : Set (G ⧸ Γ)) (hT : IsCompact T) :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, ((g⁻¹ : G) : G ⧸ Γ) ∈ T →
      ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c := by
  choose V hV hx using fun x : G => exists_compact_mem_nhds x
  let U (x : G) : Set (G ⧸ Γ) := (fun y : G => (y : G ⧸ Γ)) '' interior (V x)
  have ho (x : G) : IsOpen (U x) := QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcov : T ⊆ ⋃ x, U x := by
    intro a _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    exact Set.mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hx x),rfl⟩
  obtain ⟨s,hs⟩ := hT.elim_finite_subcover U ho hcov
  refine ⟨(fun c : G => c⁻¹) '' (⋃ x ∈ s, V x),
    (s.isCompact_biUnion (fun x _ => hV x)).image continuous_inv, ?_⟩
  intro g hg
  obtain ⟨x,hx',c,hc,hcg⟩ := Set.mem_iUnion₂.mp (hs hg)
  have hm : g * c ∈ Γ := by simpa using QuotientGroup.eq.mp hcg.symm
  exact ⟨g * c,hm,c⁻¹,⟨c,Set.mem_iUnion₂.mpr ⟨x,hx',interior_subset hc⟩,rfl⟩,
    (mul_inv_cancel_right g c).symm⟩

/-- From support bounds directly on the quotient, with no smoothness input. -/
theorem occursOfQuotientSupport [WeaklyLocallyCompactSpace G]
    (Γ : Subgroup G) (A : Submodule ℂ (G → ℂ))
    (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hright : ∀ f ∈ A, ∀ a : G, (fun g => f (g * a)) ∈ A)
    (hloc : ∀ f ∈ A, IsLocallyConstant f)
    (hmod : ∀ f ∈ A, ∃ T : Set (G ⧸ Γ), IsCompact T ∧
      ∀ g, f g ≠ 0 → ((g⁻¹ : G) : G ⧸ Γ) ∈ T)
    (hlevel : ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
      ∃ T : Set (G ⧸ Γ), IsCompact T ∧ ∀ f ∈ A, (∀ l ∈ L, ∀ g, f (g * l) = f g) →
        ∀ g, f g ≠ 0 → ((g⁻¹ : G) : G ⧸ Γ) ∈ T) :
    ∃ ρ : Representation ℂ G A, (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧ Occurs ρ ρ := by
  apply occursOfSupport Γ A hleft hright
  · intro f hf
    obtain ⟨T,hT,hg⟩ := hmod f hf
    obtain ⟨C,hC,hlift⟩ := compactLiftLeft Γ T hT
    exact rightSmoothOfCompactSupport Γ f (hleft f hf) (hloc f hf) C hC
      (fun g hg' => hlift g (hg g hg'))
  intro L ho hc
  obtain ⟨T,hT,hg⟩ := hlevel L ho hc
  obtain ⟨C,hC,hlift⟩ := compactLiftLeft Γ T hT
  exact ⟨C,hC, fun f hf hL g hg' => hlift g (hg f hf hL g hg')⟩

/-- Full locally constant function space on left classes Γg, written on G. -/
def locallyConstantQuotient (Γ : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ _ _ => rfl,IsLocallyConstant.const 0⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun γ hγ x => congrArg₂ (· + ·) (hf.1 γ hγ x) (hg.1 γ hγ x),
      hf.2.comp₂ hg.2 (· + ·)⟩
  smul_mem' := by
    intro a f hf
    exact ⟨fun γ hγ x => congrArg (a • ·) (hf.1 γ hγ x), hf.2.comp (a • ·)⟩

/-- On a compact quotient even the full locally constant function space is
admissible. The constant function one is a nonzero invariant vector. -/
theorem occursOfCompactQuotient [WeaklyLocallyCompactSpace G]
    (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] :
    ∃ ρ : Representation ℂ G (locallyConstantQuotient Γ),
      (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧ Occurs ρ ρ ∧
      ∃ x : locallyConstantQuotient Γ, x ≠ 0 ∧ ∀ a : G, ρ a x = x := by
  have ht : ∀ f ∈ locallyConstantQuotient Γ, ∀ a : G, (fun g => f (g * a)) ∈
      locallyConstantQuotient Γ := by
    intro f hf a
    refine ⟨fun γ hγ g => ?_,hf.2.comp_continuous (continuous_id.mul continuous_const)⟩
    simpa only [mul_assoc] using hf.1 γ hγ (g * a)
  obtain ⟨ρ,hρ,ho⟩ :=
    occursOfQuotientSupport Γ (locallyConstantQuotient Γ) (fun _ hf => hf.1) ht
      (fun _ hf => hf.2) (fun _ _ => ⟨Set.univ,isCompact_univ,fun _ _ => trivial⟩)
      (fun _ _ _ => ⟨Set.univ,isCompact_univ,fun _ _ _ _ _ => trivial⟩)
  let x : locallyConstantQuotient Γ := ⟨fun _ => 1,fun _ _ _ => rfl,IsLocallyConstant.const 1⟩
  refine ⟨ρ,hρ,ho,x,?_,fun a => Subtype.ext (funext (fun g => hρ a x g))⟩
  intro hx
  exact one_ne_zero (congrArg (fun y : locallyConstantQuotient Γ => y.val 1) hx)


end LiuSynthesis

#print axioms LiuSynthesis.occursOfSupport
#print axioms LiuSynthesis.rightSmoothOfCompactSupport
#print axioms LiuSynthesis.occursOfDoubleCosets
#print axioms LiuSynthesis.compactLiftLeft
#print axioms LiuSynthesis.occursOfQuotientSupport
#print axioms LiuSynthesis.occursOfCompactQuotient
