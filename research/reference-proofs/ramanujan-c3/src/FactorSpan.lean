import WindowImages
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq ι] (v : ι)
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : AdelicGroup K →* End ℂ U} {τ : G v →* End ℂ V}

omit [DecidableEq ι] in
theorem translate_span (hi : SmoothIrreducible π) {T : V →ₗ[ℂ] U} (hne : T ≠ 0) :
    Submodule.span ℂ {u | ∃ a x, π a (T x) = u} = ⊤ := by
  let S := Submodule.span ℂ {u | ∃ a x, π a (T x) = u}
  have hs (a : AdelicGroup K) (x : U) (hx : x ∈ S) : π a x ∈ S := by
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero];exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add];exact S.add_mem hx hy
    | smul c x _ h => rw [map_smul];exact S.smul_mem _ h
    | mem x hx =>
      obtain ⟨b,y,rfl⟩ := hx
      exact Submodule.subset_span ⟨a*b,y,by rw [map_mul,mul_apply_eq_comp]⟩
  rcases hi.2 S hs with h|h
  · exfalso
    apply hne
    apply LinearMap.ext
    intro x
    have hx : T x ∈ S := Submodule.subset_span ⟨1,x,by simp⟩
    rw [h] at hx
    exact hx
  · exact h

variable [TopologicalSpace (G v)] [IsTopologicalGroup (G v)]
    (η : AdelicGroup K →* ℂˣ) (hη : IsOpen (((η.comp (atPlace K v)).ker) : Set (G v)))
    (ht : SmoothAdmissibleUnitary τ)

def twistedFactor (hη : IsOpen (((η.comp (atPlace K v)).ker) : Set (G v)))
    (ht : SmoothAdmissibleUnitary τ) : SmoothModule (G v) where
  V := V
  π := twistAction τ (η.comp (atPlace K v))
  smooth x := smooth_twist hη (ht.2.1 x)

theorem factor_span (hi : SmoothIrreducible π) (ho : OccursAt K v π τ)
    (M : SmoothModule (G v)) (f : U →ₗ[ℂ] M.V)
    (hf : ∀ g u, f (twistAction π η (atPlace K v g) u) = M.π g (f u)) (x : U) :
    f x ∈ Submodule.span ℂ (SmoothImages M (twistedFactor K v η hη ht)) := by
  obtain ⟨T,hne,hT⟩ := ho
  have hx := (show x ∈ Submodule.span ℂ {u | ∃ a y, π a (T y) = u} by
    rw [translate_span K hi hne];trivial)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add];exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [map_smul];exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨a,y,rfl⟩ := hu
    obtain ⟨b,hb,hcomm⟩ := splitAway K v a
    apply Submodule.subset_span
    refine ⟨f.comp ((π b).comp T),?_,τ (a v) y,?_⟩
    · intro g z
      change V at z
      change f (π b (T ((η (atPlace K v g) : ℂ) • τ g z))) = M.π g (f (π b (T z)))
      rw [← hf,map_smul T,hT,map_smul (π b),← mul_apply_eq_comp,← map_mul,hcomm,map_mul,
        mul_apply_eq_comp]
      rfl
    · change f (π b (T (τ (a v) y))) = _
      rw [hT,← mul_apply_eq_comp,← map_mul,← hb]
