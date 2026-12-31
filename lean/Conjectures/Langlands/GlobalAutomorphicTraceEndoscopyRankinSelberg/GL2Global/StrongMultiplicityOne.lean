
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.BoundaryOrder
import Mathlib.RepresentationTheory.Irreducible

/-! Transfer of the pole from the diagonal. The pole criterion is external.
The local conclusion is proved using embeddings and separating slices of the
restricted tensor product, including at places removed from the Euler product. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Representation Filter Topology

section Slice
variable {G H U W P T : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup T] [Module ℂ T]

/-- Two elementary properties of one factor of an algebraic restricted tensor product. -/
structure Factor (ι : H →* G) (ρ : Representation ℂ G U) (σ : Representation ℂ H P) : Prop where
  insert : ∃ i : σ.IntertwiningMap (ρ.comp ι), ∃ x, i x ≠ 0
  separate : ∀ u : U, u ≠ 0 → ∃ p : IntertwiningMap (ρ.comp ι) σ, p u ≠ 0

theorem local_of_global {ι : H →* G} {ρ : Representation ℂ G U} {τ : Representation ℂ G W}
    {σ : Representation ℂ H P} {δ : Representation ℂ H T}
    [IsIrreducible σ] [IsIrreducible δ] (e : ρ.Equiv τ)
    (h : Factor ι ρ σ) (k : Factor ι τ δ) : Nonempty (σ.Equiv δ) := by
  obtain ⟨i, x, hx⟩ := h.insert
  obtain ⟨p, hp⟩ := k.separate (e (i x)) ((map_ne_zero_iff e e.injective).mpr hx)
  let m : IntertwiningMap (ρ.comp ι) (τ.comp ι) :=
    ⟨e.toLinearMap, fun g => e.toIntertwiningMap.isIntertwining' (ι g)⟩
  let f := p.comp (m.comp i)
  have hf : f ≠ 0 := by
    intro he
    apply hp
    change f x = 0
    rw [he]; rfl
  exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

end Slice

theorem permute_right (a b : Roots) (q : ℝ) (s : ℂ) (p : Equiv.Perm (Fin 2)) :
    eulerFactor a (b ∘ p) q s = eulerFactor a b q s := by
  unfold eulerFactor
  apply Finset.prod_congr rfl
  intro i _
  exact Equiv.prod_comp p (fun j => (1 - a i * starRingEnd ℂ (b j) * parameter q s)⁻¹)

theorem same_product {V : Type*} {a b : V → Roots} {q : V → ℝ} {L M : ℂ → ℂ}
    (h : Euler q a a L) (k : Euler q a b M)
    (matchSatake : ∀ v, ∃ p : Equiv.Perm (Fin 2), b v = a v ∘ p)
    (σ t : ℝ) (hσ : 1 < σ) : shift M t σ = shift L t σ := by
  apply (k.product σ hσ t).unique
  apply (h.product σ hσ t).congr_fun
  intro v
  obtain ⟨p, e⟩ := matchSatake v
  rw [e, shift, shift, permute_right]

theorem transfer_pole {V : Type*} {a b : V → Roots} {q : V → ℝ} {L M : ℂ → ℂ}
    (h : Euler q a a L) (k : Euler q a b M)
    (matchSatake : ∀ v, ∃ p : Equiv.Perm (Fin 2), b v = a v ∘ p)
    (hl : MeromorphicAt L 1) (hm : MeromorphicAt M 1)
    (hp : meromorphicOrderAt L 1 = ((-1 : ℤ) : WithTop ℤ)) :
    meromorphicOrderAt M 1 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [← hp]
  apply meromorphicOrderAt_congr
  apply germ_unique hm hl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  simpa [shift] using same_product h k matchSatake σ 0 hσ

section Global
variable {V G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {H P T : V → Type*} [∀ v, Group (H v)]
  [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)]
  [∀ v, AddCommGroup (T v)] [∀ v, Module ℂ (T v)]
  {ρ : Representation ℂ G U} {τ : Representation ℂ G W}
  {σ : ∀ v, Representation ℂ (H v) (P v)} {δ : ∀ v, Representation ℂ (H v) (T v)}
  [∀ v, IsIrreducible (σ v)] [∀ v, IsIrreducible (δ v)]

/-- L and M denote respectively the diagonal and mixed incomplete L-functions. -/
theorem strong_multiplicity_one (S : Finset V) (ι : ∀ v, H v →* G)
    (hρ : ∀ v, Factor (ι v) ρ (σ v)) (hτ : ∀ v, Factor (ι v) τ (δ v))
    (almost : ∀ v, v ∉ S → Nonempty ((σ v).Equiv (δ v)))
    {a b : {v // v ∉ S} → Roots} {q : {v // v ∉ S} → ℝ}
    (satake : ∀ v : {v // v ∉ S}, Nonempty ((σ v.val).Equiv (δ v.val)) →
      ∃ p : Equiv.Perm (Fin 2), b v = a v ∘ p)
    {L M : ℂ → ℂ} (self : Euler q a a L) (mixed : Euler q a b M)
    (hl : MeromorphicAt L 1) (hm : MeromorphicAt M 1)
    (hp : meromorphicOrderAt L 1 = ((-1 : ℤ) : WithTop ℤ))
    (criterion : meromorphicOrderAt M 1 = ((-1 : ℤ) : WithTop ℤ) ↔ Nonempty (ρ.Equiv τ)) :
    (∀ σ₀ t : ℝ, 1 < σ₀ → shift M t σ₀ = shift L t σ₀) ∧
    meromorphicOrderAt M 1 = ((-1 : ℤ) : WithTop ℤ) ∧ Nonempty (ρ.Equiv τ) ∧
    ∀ v, Nonempty ((σ v).Equiv (δ v)) := by
  have matchSatake := fun v => satake v (almost v.val v.property)
  have pole := transfer_pole self mixed matchSatake hl hm hp
  obtain ⟨e⟩ := criterion.mp pole
  exact ⟨same_product self mixed matchSatake, pole, ⟨e⟩,
    fun v => local_of_global e (hρ v) (hτ v)⟩

end Global
end LanglandsAutomorphic.GL2Global
