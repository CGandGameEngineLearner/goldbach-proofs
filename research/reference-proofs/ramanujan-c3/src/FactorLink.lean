import Link
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq ι] (v : ι)
  {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : AdelicGroup K →* End ℂ U}
  {σ : G v →* End ℂ V} {τ : G v →* End ℂ W}

theorem factor_link (hπ : SmoothIrreducible π)
    (us : SmoothIrreducible σ) (ut : SmoothIrreducible τ)
    (hs : OccursAt K v π σ) (ht : OccursAt K v π τ) :
    ∃ f : W →ₗ[ℂ] V, f ≠ 0 ∧ ∀ a x, f (τ a x) = σ a (f x) := by
  obtain ⟨S,ns,es⟩ := hs
  obtain ⟨T,nt,et⟩ := ht
  let i := atPlace K v
  apply simple_link (π.comp i) σ τ us ut T nt et
  intro M hm hne
  by_contra! h
  let N : Submodule ℂ U :=
    { carrier := {x | ∀ a, π a x ∈ M}
      add_mem' := by intro x y hx hy a; rw [map_add]; exact M.add_mem (hx a) (hy a)
      zero_mem' := by intro a; rw [map_zero]; exact M.zero_mem
      smul_mem' := by intro c x hx a; rw [map_smul]; exact M.smul_mem _ (hx a) }
  have hN : N = ⊥ := by
    apply (hπ.2 N ?_).resolve_right
    · intro top
      apply hne
      apply top_unique
      intro x _
      have hx : x ∈ N := top.symm ▸ Submodule.mem_top
      simpa using hx 1
    · intro a x hx b
      change (π b * π a) x ∈ M
      rw [← map_mul]
      exact hx _
  apply ns
  apply LinearMap.ext
  intro x
  change S x = 0
  rw [← Submodule.mem_bot (R := ℂ),← hN]
  intro a
  obtain ⟨b,ha,hb⟩ := splitAway K v a
  have he : ∀ g y, (π b).comp S (σ g y) = (π.comp i) g ((π b).comp S y) := by
    intro g y
    rw [LinearMap.comp_apply,es]
    change (π b * π (i g)) (S y) = (π (i g) * π b) (S y)
    rw [← map_mul,← map_mul,show b * i g = i g * b from hb g]
  have hy := h _ he
  rw [ha,map_mul]
  exact hy ⟨σ (a v) x,by rw [LinearMap.comp_apply,es];rfl⟩
