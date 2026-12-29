import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Orthogonal irreducible summands in smooth admissible unitary representations

Only the intersections with fixed spaces need to be complete. Averaging over a
finite orbit makes the projection obtained there work against the whole subspace.
-/

namespace Liuxiv.SmoothUnitarySplitting

open scoped InnerProductSpace

variable {G E ι : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E))

/-- Pointwise fixed vectors, for any subgroup. -/
def fixed (H : Subgroup G) : Submodule ℂ E where
  carrier := {x | ∀ g ∈ H, ρ g x = x}
  zero_mem' := fun g _ => map_zero (ρ g)
  add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
  smul_mem' := fun c x hx g hg => by rw [map_smul, hx g hg]

theorem mem_fixed {H : Subgroup G} {x : E} :
    x ∈ fixed ρ H ↔ ∀ g ∈ H, ρ g x = x := Iff.rfl

/-- Invariance under every operator of the representation. -/
def Stable (W : Submodule ℂ E) : Prop := ∀ g : G, ∀ ⦃x : E⦄, x ∈ W → ρ g x ∈ W

/-- The orbit as a set, so that repeated orbit points get no extra weight. -/
def orbit (H : Subgroup G) (y : E) : Set E := (fun g : G => ρ g y) '' (H : Set G)

private theorem act_mul (g h : G) (v : E) : ρ (g * h) v = ρ g (ρ h v) := by
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

private theorem act_inv (g : G) (v : E) : ρ g (ρ g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel]
  simp

/-- Smoothness alone forces finite orbits under compact subgroups. -/
theorem finite_orbit [TopologicalSpace G] [IsTopologicalGroup G]
    (K : ι → Subgroup G) (hopen : ∀ i, IsOpen (K i : Set G))
    (hsmooth : ∀ v, ∃ i, v ∈ fixed ρ (K i))
    (H : Subgroup G) (hH : IsCompact (H : Set G)) (y : E) :
    (orbit ρ H y).Finite := by
  obtain ⟨i, hi⟩ := hsmooth y
  let U : G → Set G := fun a => (fun b => a⁻¹ * b) ⁻¹' (K i : Set G)
  have ho : ∀ a, IsOpen (U a) :=
    fun a => (hopen i).preimage (continuous_const.mul continuous_id)
  have hc : (H : Set G) ⊆ ⋃ a, U a := by
    intro b _
    refine Set.mem_iUnion.mpr ⟨b, ?_⟩
    change b⁻¹ * b ∈ K i
    rw [inv_mul_cancel]
    exact (K i).one_mem
  obtain ⟨t, ht⟩ := hH.elim_finite_subcover U ho hc
  refine (t.finite_toSet.image (fun a => ρ a y)).subset ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨a, ha, hab⟩ := Set.mem_iUnion₂.mp (ht hb)
  refine ⟨a, ha, ?_⟩
  have he : ρ (a⁻¹ * b) y = y := (mem_fixed ρ).mp hi _ hab
  rw [act_mul] at he
  exact (congrArg (ρ a) he).symm.trans (act_inv ρ a (ρ b y))

variable {ρ}

theorem Stable.orthogonal {W : Submodule ℂ E} (hW : Stable ρ W) : Stable ρ Wᗮ := by
  intro g v hv
  refine (W.mem_orthogonal _).mpr fun w hw => ?_
  have h := (W.mem_orthogonal v).mp hv _ (hW g⁻¹ hw)
  have e := (ρ g).inner_map_map (ρ g⁻¹ w) v
  rw [act_inv] at e
  exact e.trans h

theorem Stable.inf {W V : Submodule ℂ E} (hW : Stable ρ W) (hV : Stable ρ V) :
    Stable ρ (W ⊓ V) :=
  fun g _ hx => ⟨hW g hx.1, hV g hx.2⟩

theorem Stable.sup {W V : Submodule ℂ E} (hW : Stable ρ W) (hV : Stable ρ V) :
    Stable ρ (W ⊔ V) := by
  intro g v hv
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (hW g hw) (hV g hu)

/-- Finite-orbit averaging keeps the pairing with every fixed test vector. -/
theorem average {W : Submodule ℂ E} (hW : Stable ρ W) {y : E} (hy : y ∈ W)
    (H : Subgroup G) (hfin : (orbit ρ H y).Finite) :
    ∃ z ∈ W ⊓ fixed ρ H, ∀ x ∈ fixed ρ H, ⟪x, z⟫_ℂ = ⟪x, y⟫_ℂ := by
  classical
  let s := hfin.toFinset
  have hs (z : E) : z ∈ s ↔ ∃ g ∈ H, ρ g y = z := hfin.mem_toFinset
  have hy' : y ∈ s := (hs y).mpr ⟨1, H.one_mem, by simp⟩
  have hn : (s.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨y, hy'⟩)
  have perm (g : G) (hg : g ∈ H) (z : E) (hz : z ∈ s) : ρ g z ∈ s := by
    obtain ⟨u, hu, rfl⟩ := (hs z).mp hz
    exact (hs _).mpr ⟨g * u, H.mul_mem hg hu, act_mul ρ g u y⟩
  refine ⟨(s.card : ℂ)⁻¹ • ∑ z ∈ s, z, ⟨?_, ?_⟩, ?_⟩
  · refine W.smul_mem _ (W.sum_mem fun z hz => ?_)
    obtain ⟨g, _, rfl⟩ := (hs z).mp hz
    exact hW g hy
  · refine (mem_fixed ρ).mpr fun g hg => ?_
    rw [map_smul, map_sum]
    have hsum : ∑ z ∈ s, ρ g z = ∑ z ∈ s, z := by
      refine Finset.sum_bij (fun z _ => ρ g z) (perm g hg)
        (fun _ _ _ _ h => (ρ g).injective h) ?_ (fun _ _ => rfl)
      exact fun z hz => ⟨ρ g⁻¹ z, perm g⁻¹ (H.inv_mem hg) z hz, act_inv ρ g z⟩
    rw [hsum]
  · intro x hx
    have hsum : ∑ z ∈ s, ⟪x, z⟫_ℂ = ∑ _z ∈ s, ⟪x, y⟫_ℂ := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨g, hg, rfl⟩ := (hs z).mp hz
      have h := (ρ g).inner_map_map x y
      rw [(mem_fixed ρ).mp hx g hg] at h
      exact h
    rw [inner_smul_right, inner_sum, hsum, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn]

/-- Project in one finite-dimensional slice, then test against averages from all of W. -/
theorem hasOrthogonalProjection (K : ι → Subgroup G)
    (hsmooth : ∀ v, ∃ i, v ∈ fixed ρ (K i))
    (hadm : ∀ i, FiniteDimensional ℂ (fixed ρ (K i)))
    (hfin : ∀ i y, (orbit ρ (K i) y).Finite)
    {W : Submodule ℂ E} (hW : Stable ρ W) : W.HasOrthogonalProjection := by
  constructor
  intro x
  obtain ⟨i, hi⟩ := hsmooth x
  let U := W ⊓ fixed ρ (K i)
  let : FiniteDimensional ℂ (fixed ρ (K i)) := hadm i
  let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  obtain ⟨w, hw, hr⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := U) x
  have hxw := (fixed ρ (K i)).sub_mem hi hw.2
  refine ⟨w, hw.1, (W.mem_orthogonal' _).mpr ?_⟩
  intro y hy
  obtain ⟨z, hz, he⟩ := average hW hy (K i) (hfin i y)
  exact (he _ hxw).symm.trans ((U.mem_orthogonal' _).mp hr z hz)

variable (ρ)

/-- In particular a stable subspace splits without a closedness hypothesis. -/
theorem isCompl_orthogonal [TopologicalSpace G] [IsTopologicalGroup G]
    (K : ι → Subgroup G) (hopen : ∀ i, IsOpen (K i : Set G))
    (hcompact : ∀ i, IsCompact (K i : Set G))
    (hsmooth : ∀ v, ∃ i, v ∈ fixed ρ (K i))
    (hadm : ∀ i, FiniteDimensional ℂ (fixed ρ (K i)))
    {W : Submodule ℂ E} (hW : Stable ρ W) : IsCompl W Wᗮ := by
  let := hasOrthogonalProjection K hsmooth hadm
    (fun i => finite_orbit ρ K hopen hsmooth (K i) (hcompact i)) hW
  exact W.isCompl_orthogonal

/-- A chain of invariant subspaces avoiding a vector still avoids it at its supremum. -/
private theorem maximal_avoiding {x : E} (hx : x ≠ 0) :
    ∃ W : Submodule ℂ E, Stable ρ W ∧ x ∉ W ∧
      ∀ V, Stable ρ V → W ≤ V → x ∉ V → V ≤ W := by
  let s : Set (Submodule ℂ E) := {V | Stable ρ V ∧ x ∉ V}
  have hbot : (⊥ : Submodule ℂ E) ∈ s := by
    refine ⟨?_, fun h => hx (by simpa using h)⟩
    intro g v hv
    have hv0 : v = 0 := by simpa using hv
    rw [hv0, map_zero]
    exact Submodule.zero_mem _
  have hup : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ U ∈ c, ∃ B ∈ s, ∀ V ∈ c, V ≤ B := by
    intro c hcs hc U hU
    have hmem (v : E) : v ∈ sSup c ↔ ∃ V ∈ c, v ∈ V :=
      Submodule.mem_sSup_of_directed ⟨U, hU⟩ hc.directedOn
    refine ⟨sSup c, ⟨?_, ?_⟩, fun _ h => le_sSup h⟩
    · intro g v hv
      obtain ⟨V, hV, hvV⟩ := (hmem v).mp hv
      exact (hmem _).mpr ⟨V, hV, (hcs hV).1 g hvV⟩
    · intro h
      obtain ⟨V, hV, hxV⟩ := (hmem x).mp h
      exact (hcs hV).2 hxV
  obtain ⟨W, _, hW, hm⟩ := zorn_le_nonempty₀ s hup ⊥ hbot
  exact ⟨W, hW.1, hW.2, fun _ hV hle hxV => hm ⟨hV, hxV⟩ hle⟩

/-- All properties refer to one linear endomorphism. -/
structure IrreducibleProjection (x : E) (P : E →ₗ[ℂ] E) : Prop where
  idempotent : IsIdempotentElem P
  commutes : ∀ g y, P (ρ g y) = ρ g (P y)
  nonzero : P x ≠ 0
  ker_eq : P.ker = P.rangeᗮ
  range_ne_bot : P.range ≠ ⊥
  stable : Stable ρ P.range
  irreducible : ∀ V, Stable ρ V → V ≤ P.range → V = ⊥ ∨ V = P.range

variable {ρ}

/-- The selection argument needs just the existence of orthogonal projections
for invariant subspaces, not completeness of the representation. -/
theorem exists_projection_of_splitting
    (hsplit : ∀ W, Stable ρ W → W.HasOrthogonalProjection)
    {x : E} (hx : x ≠ 0) :
    ∃ P : E →ₗ[ℂ] E, IrreducibleProjection ρ x P := by
  obtain ⟨W, hW, hxW, hmax⟩ := maximal_avoiding ρ hx
  let := hsplit W hW
  have hc : IsCompl Wᗮ W := W.isCompl_orthogonal.symm
  let P := Wᗮ.projection W hc
  have hrange : P.range = Wᗮ := Submodule.range_projection hc
  have hpx : P x ≠ 0 := fun h => hxW ((Submodule.projection_apply_eq_zero_iff hc).mp h)
  have hcomm (g : G) (y : E) : P (ρ g y) = ρ g (P y) := by
    have h : P (ρ g (y - P y)) = 0 :=
      Submodule.projection_apply_of_mem_right hc (hW g (Submodule.sub_projection_mem hc y))
    have hfix : P (ρ g (P y)) = ρ g (P y) :=
      Submodule.projection_apply_of_mem_left hc
        (hW.orthogonal g (Submodule.projection_apply_mem hc y))
    rw [map_sub, map_sub, hfix] at h
    exact sub_eq_zero.mp h
  -- Every nonzero stable subspace of the complement must contain P x.
  have hevery (V : Submodule ℂ E) (hV : Stable ρ V) (hle : V ≤ Wᗮ) (hne : V ≠ ⊥) :
      P x ∈ V := by
    have hmem : x ∈ W ⊔ V := by
      by_contra hnot
      have hVW : V ≤ W := le_sup_right.trans (hmax _ (hW.sup hV) le_sup_left hnot)
      exact hne (le_antisymm ((le_inf hVW hle).trans W.inf_orthogonal_eq_bot.le) bot_le)
    obtain ⟨w, hw, v, hv, hsum⟩ := Submodule.mem_sup.mp hmem
    have hpw : P w = 0 := Submodule.projection_apply_of_mem_right hc hw
    have hpv : P v = v := Submodule.projection_apply_of_mem_left hc (hle hv)
    rw [← hsum, map_add, hpw, hpv, zero_add]
    exact hv
  refine ⟨P, Submodule.isIdempotentElem_projection hc, hcomm, hpx, ?_, ?_, ?_, ?_⟩
  · rw [hrange, W.orthogonal_orthogonal]
    exact Submodule.ker_projection hc
  · intro h
    have hm : P x ∈ P.range := ⟨x, rfl⟩
    rw [h] at hm
    exact hpx (by simpa using hm)
  · rw [hrange]
    exact hW.orthogonal
  · rw [hrange]
    intro V hV hle
    by_cases hne : V = ⊥
    · exact Or.inl hne
    right
    let := hsplit V hV
    have hrest : Vᗮ ⊓ Wᗮ = ⊥ := by
      by_contra hnon
      have h := hevery _ (hV.orthogonal.inf hW.orthogonal) inf_le_right hnon
      have hm : P x ∈ V ⊓ Vᗮ := ⟨hevery V hV hle hne, h.1⟩
      rw [V.inf_orthogonal_eq_bot] at hm
      exact hpx (by simpa using hm)
    have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [hrest, sup_bot_eq] at h
    exact h

variable {x : E} {P : E →ₗ[ℂ] E}

theorem IrreducibleProjection.apply_apply (hP : IrreducibleProjection ρ x P) (y : E) :
    P (P y) = P y := DFunLike.congr_fun hP.idempotent.eq y

theorem IrreducibleProjection.map_fixed (hP : IrreducibleProjection ρ x P)
    (H : Subgroup G) {y : E} (hy : y ∈ fixed ρ H) : P y ∈ fixed ρ H := by
  refine (mem_fixed ρ).mpr fun g hg => ?_
  rw [← hP.commutes, (mem_fixed ρ).mp hy g hg]

theorem IrreducibleProjection.map_eigen (hP : IrreducibleProjection ρ x P)
    (F : Finset G) (a : G → ℂ) (c : ℂ) {y : E}
    (hy : ∑ g ∈ F, a g • ρ g y = c • y) :
    ∑ g ∈ F, a g • ρ g (P y) = c • P y := by
  simpa only [map_sum, map_smul, hP.commutes] using congrArg P hy

/-- An arbitrary family of finite convolution equations is retained at once. -/
theorem IrreducibleProjection.map_eigen_family (hP : IrreducibleProjection ρ x P)
    {J : Type*} (F : J → Finset G) (a : J → G → ℂ) (c : J → ℂ) {y : E}
    (hy : ∀ j, ∑ g ∈ F j, a j g • ρ g y = c j • y) :
    ∀ j, ∑ g ∈ F j, a j g • ρ g (P y) = c j • P y :=
  fun j => hP.map_eigen (F j) (a j) (c j) (hy j)

/-- Select once for x. The same projection works for all subgroups and all
finite convolution equations, with no restrictions on the index of the family. -/
theorem exists_projection [TopologicalSpace G] [IsTopologicalGroup G]
    (K : ι → Subgroup G) (hopen : ∀ i, IsOpen (K i : Set G))
    (hcompact : ∀ i, IsCompact (K i : Set G))
    (hsmooth : ∀ v, ∃ i, v ∈ fixed ρ (K i))
    (hadm : ∀ i, FiniteDimensional ℂ (fixed ρ (K i)))
    (hx : x ≠ 0) : ∃ P : E →ₗ[ℂ] E, IrreducibleProjection ρ x P :=
  exists_projection_of_splitting (ρ := ρ)
    (fun _ hW => hasOrthogonalProjection K hsmooth hadm
      (fun i => finite_orbit ρ K hopen hsmooth (K i) (hcompact i)) hW) hx

end Liuxiv.SmoothUnitarySplitting
