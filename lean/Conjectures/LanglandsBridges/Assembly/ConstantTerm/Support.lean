import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Period

open LiuSynthesis
namespace LiuAssembly
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P : Type} (D : P → Period Γ)

/-- Support contained in a compact set modulo the arithmetic subgroup. -/
def CompactMod (Γ : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c

/-- The compactly supported part of the common kernel. No compact support
theorem for a particular arithmetic group is built into periodKernel. -/
noncomputable def cuspSpace : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ periodKernel D ∧ CompactMod Γ f}
  zero_mem' := ⟨(periodKernel D).zero_mem,∅,isCompact_empty,
    fun _ h => (h rfl).elim⟩
  add_mem' := by
    rintro f h ⟨hf,C,hC,hs⟩ ⟨hh,E,hE,ht⟩
    refine ⟨(periodKernel D).add_mem hf hh,C ∪ E,hC.union hE,?_⟩
    intro g hg
    by_cases hc : f g = 0
    · obtain ⟨γ,hγ,c,hc',e⟩ := ht g (by simpa only [Pi.add_apply,hc,zero_add] using hg)
      exact ⟨γ,hγ,c,Or.inr hc',e⟩
    obtain ⟨γ,hγ,c,hc',e⟩ := hs g hc
    exact ⟨γ,hγ,c,Or.inl hc',e⟩
  smul_mem' := by
    rintro a f ⟨hf,C,hC,hs⟩
    exact ⟨(periodKernel D).smul_mem a hf,C,hC,
      fun g hg => hs g (fun h => hg (by simp [h]))⟩

theorem mem_cuspSpace (f : G → ℂ) :
    f ∈ cuspSpace D ↔ f ∈ locallyConstantQuotient Γ ∧
      (∀ p g, (D p).term f g = 0) ∧ CompactMod Γ f := by
  change (f ∈ periodKernel D ∧ CompactMod Γ f) ↔ _
  rw [mem_periodKernel,and_assoc]

theorem cuspSpace_left : ∀ f ∈ cuspSpace D, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g :=
  fun f hf => ((mem_cuspSpace D f).mp hf).1.1

theorem cuspSpace_loc : ∀ f ∈ cuspSpace D, IsLocallyConstant f :=
  fun f hf => ((mem_cuspSpace D f).mp hf).1.2

theorem cuspSpace_mod : ∀ f ∈ cuspSpace D, CompactMod Γ f :=
  fun _ hf => hf.2

theorem cuspSpace_right : ∀ f ∈ cuspSpace D, ∀ z : G, (fun g => f (g * z)) ∈ cuspSpace D := by
  rintro f ⟨hf,C,hC,hs⟩ z
  refine ⟨periodKernel_right D f hf z,(fun c => c * z⁻¹) '' C,
    hC.image (continuous_id.mul continuous_const),?_⟩
  intro g hg
  obtain ⟨γ,hγ,c,hc,he⟩ := hs (g * z) hg
  exact ⟨γ,hγ,c * z⁻¹,⟨c,hc,rfl⟩,by rw [← mul_assoc,← he,mul_inv_cancel_right]⟩

theorem cuspSpace_star : ∀ f ∈ cuspSpace D, (fun g => star (f g)) ∈ cuspSpace D := by
  rintro f ⟨hf,C,hC,hs⟩
  exact ⟨periodKernel_star D f hf,C,hC,fun g hg => hs g (fun h => hg (by simp [h]))⟩

/-- For an invariant function with zero periods a whole unipotent orbit in a
single arithmetic double coset forces vanishing at its base point. -/
theorem zero_of_collapsed_orbit (M : Subgroup G) (f : G → ℂ) (hf : f ∈ periodKernel D)
    (hM : ∀ k ∈ M, ∀ x, f (x * k) = f x) (g : G) (p : P)
    (horbit : ∀ u : (D p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M) :
    f g = 0 := by
  obtain ⟨ha,ht⟩ := (mem_periodKernel D f).mp hf
  have he : (D p).integrand f g = (D p).integrand (fun _ => f g) g := by
    funext x
    obtain ⟨γ,hγ,k,hk,hx⟩ := DoubleCoset.mem_doubleCoset.mp (horbit x.out⁻¹)
    change x.out.val⁻¹ * g = γ * g * k at hx
    change f (x.out.val⁻¹ * g) = f g
    rw [hx,hM k hk,ha.1 γ hγ]
  have h := ht p g
  unfold Period.term at h
  rw [he] at h
  exact ((D p).term_constant (f g) g).symm.trans h

/-- A geometric reduction input. For each level, outside finitely many
double cosets one of the given unipotent groups has a singleton orbit
in the double quotient. This assertion involves no functions or integrals. -/
def ReductionBound : Prop :=
  ∀ M : Subgroup G, IsOpen (M : Set G) → IsCompact (M : Set G) →
    ∃ S : Finset G, ∀ g : G, (∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M) ∨
      (∃ p, ∀ u : (D p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M)

/-- The support bound holds for every subspace of the full kernel. -/
theorem finiteOfReduction (hr : ReductionBound D)
    (A : Submodule ℂ (G → ℂ)) (hle : A ≤ periodKernel D)
    (M : Subgroup G) (ho : IsOpen (M : Set G)) (hc : IsCompact (M : Set G)) :
    ∃ S : Finset G, ∀ f ∈ A, (∀ k ∈ M, ∀ g, f (g * k) = f g) →
      ∀ g, f g ≠ 0 → ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M := by
  obtain ⟨S,hS⟩ := hr M ho hc
  refine ⟨S,fun f hf hM g hg => ?_⟩
  rcases hS g with hs | ⟨p,hp⟩
  · exact hs
  exact (hg (zero_of_collapsed_orbit D M f (hle hf) hM g p hp)).elim

theorem cuspSpace_finite (hr : ReductionBound D)
    (M : Subgroup G) (ho : IsOpen (M : Set G)) (hc : IsCompact (M : Set G)) :
    ∃ S : Finset G, ∀ f ∈ cuspSpace D, (∀ k ∈ M, ∀ g, f (g * k) = f g) →
      ∀ g, f g ≠ 0 → ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M :=
  finiteOfReduction D hr (cuspSpace D) (fun _ hf => hf.1) M ho hc

/-- Any single level-fixed member of the full kernel has compact support
modulo Γ under the geometric reduction bound. -/
theorem mem_cuspSpace_of_level (hr : ReductionBound D)
    (M : Subgroup G) (ho : IsOpen (M : Set G)) (hc : IsCompact (M : Set G))
    (f : G → ℂ) (hf : f ∈ periodKernel D) (hM : ∀ k ∈ M, ∀ g, f (g * k) = f g) :
    f ∈ cuspSpace D := by
  obtain ⟨S,hS⟩ := finiteOfReduction D hr (periodKernel D) le_rfl M ho hc
  refine ⟨hf,(fun x : G × G => x.1 * x.2) '' ((↑S : Set G) ×ˢ (M : Set G)),
    (S.finite_toSet.isCompact.prod hc).image (continuous_fst.mul continuous_snd), ?_⟩
  intro g hg
  obtain ⟨s,hs,hg'⟩ := hS f hf hM g hg
  obtain ⟨γ,hγ,k,hk,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg'
  exact ⟨γ,hγ,s * k,⟨(s,k),⟨hs,hk⟩,rfl⟩,mul_assoc γ s k⟩

end LiuAssembly

#print axioms LiuAssembly.cuspSpace_right
#print axioms LiuAssembly.cuspSpace_star
#print axioms LiuAssembly.zero_of_collapsed_orbit
#print axioms LiuAssembly.cuspSpace_finite
#print axioms LiuAssembly.mem_cuspSpace_of_level
