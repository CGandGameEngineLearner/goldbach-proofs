import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases

/-!
# Complete Reducibility Ascent from Finite-Index Normal Subgroups (`T000043`)

Formalizes Clifford–Maschke coset averaging over a finite-index normal subgroup `N ⊴ G`
for arbitrary (possibly infinite, noncommutative) groups `G`, arbitrary fields `k`, and
arbitrary (possibly infinite-dimensional) `k`-vector spaces `V`, corresponding to
Jihao Liu, *Global Langlands functoriality over function fields* (`liuxiv:2612.0205v1`),
pp. 19, 116–117 (Theorems 3.4 and 6.4).

Main results:
1. Coset representative independence (`conj_proj_eq_of_rel`) and coset-averaged `G`-equivariant
   projection (`avgProj`, `exists_equivariant_proj_of_normal_proj`) yielding a `G`-invariant
   complement `LinearMap.ker P`.
2. Coset-averaged `G`-equivariant right-inverse section (`avgSection`,
   `exists_equivariant_section_of_normal_section`).
3. Ascent of complete reducibility from `N` to `G` under `(N.index : k) ≠ 0`
   (`completelyReducible_of_normal`) and automatically under `[CharZero k]`
   (`completelyReducible_of_normal_charZero`).
4. Concrete index-2 positive example over `ℚ` and characteristic-2 unipotent sharpness
   counterexample over `ZMod 2`.
-/

namespace Liuxiv.FiniteIndexCompleteReducibility

section Definitions

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- A `k`-submodule `W ≤ V` is invariant under the subgroup `H ≤ G` for `ρ`. -/
def IsSubgroupInvariant (ρ : G →* Module.End k V) (H : Subgroup G) (W : Submodule k V) : Prop :=
  ∀ h ∈ H, ∀ x ∈ W, ρ h x ∈ W

/-- Complete reducibility of `ρ` restricted to `H ≤ G`: every `H`-invariant submodule
admits an `H`-invariant complement. -/
def IsCompletelyReducibleOn (ρ : G →* Module.End k V) (H : Subgroup G) : Prop :=
  ∀ W : Submodule k V, IsSubgroupInvariant ρ H W →
    ∃ W' : Submodule k V, IsSubgroupInvariant ρ H W' ∧ IsCompl W W'

end Definitions

section ProjectionAveraging

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Helper: `ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x)`. -/
private theorem rep_mul_apply (ρ : G →* Module.End k V) (g₁ g₂ : G) (x : V) :
    ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x) := by
  rw [map_mul]
  rfl

/-- Helper: `ρ 1 x = x`. -/
private theorem rep_one_apply (ρ : G →* Module.End k V) (x : V) :
    ρ 1 x = x := by
  rw [map_one]
  rfl

/-- Helper: `ρ g (ρ g⁻¹ x) = x`. -/
private theorem rep_mul_inv_apply (ρ : G →* Module.End k V) (g : G) (x : V) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← rep_mul_apply, mul_inv_cancel, rep_one_apply]

/-- Helper: `ρ g⁻¹ (ρ g x) = x`. -/
private theorem rep_inv_mul_apply (ρ : G →* Module.End k V) (g : G) (x : V) :
    ρ g⁻¹ (ρ g x) = x := by
  rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply]

/-- Coset representative independence for conjugating an `N`-equivariant endomorphism `p`:
if `g₁⁻¹ * g₂ ∈ N`, then `ρ g₁ (p (ρ g₁⁻¹ x)) = ρ g₂ (p (ρ g₂⁻¹ x))` for all `x : V`. -/
theorem conj_proj_eq_of_rel (ρ : G →* Module.End k V) (N : Subgroup G)
    (p : V →ₗ[k] V) (hp_eq : ∀ h ∈ N, ∀ x : V, p (ρ h x) = ρ h (p x))
    {g₁ g₂ : G} (hrel : g₁⁻¹ * g₂ ∈ N) (x : V) :
    ρ g₁ (p (ρ g₁⁻¹ x)) = ρ g₂ (p (ρ g₂⁻¹ x)) := by
  set h : G := g₁⁻¹ * g₂
  have hg₂ : g₂ = g₁ * h := by simp [h]
  rw [hg₂, mul_inv_rev]
  rw [rep_mul_apply ρ g₁ h, rep_mul_apply ρ h⁻¹ g₁⁻¹]
  have hinv_mem : h⁻¹ ∈ N := N.inv_mem hrel
  rw [hp_eq h⁻¹ hinv_mem (ρ g₁⁻¹ x), rep_mul_inv_apply]

/-- Coset-averaged linear operator on `V` over the finite quotient `G ⧸ N`. -/
noncomputable def avgProj (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] (p : V →ₗ[k] V) : V →ₗ[k] V :=
  letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  (N.index : k)⁻¹ • ∑ q : G ⧸ N, (ρ q.out).comp (p.comp (ρ q.out⁻¹))

/-- Evaluation formula for `avgProj`. -/
theorem avgProj_apply (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] (p : V →ₗ[k] V) (x : V) :
    let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    avgProj ρ N p x = (N.index : k)⁻¹ • ∑ q : G ⧸ N, ρ q.out (p (ρ q.out⁻¹ x)) := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  simp [avgProj, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

/-- If `W` is `G`-invariant and `p` maps into `W`, then `avgProj ρ N p` maps into `W`. -/
theorem avgProj_mem (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] {W : Submodule k V}
    (hW : IsSubgroupInvariant ρ ⊤ W) {p : V →ₗ[k] V}
    (hp_mem : ∀ x : V, p x ∈ W) (x : V) :
    avgProj ρ N p x ∈ W := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [avgProj_apply]
  refine W.smul_mem _ (W.sum_mem fun q _ => ?_)
  exact hW q.out trivial (p (ρ q.out⁻¹ x)) (hp_mem _)

/-- If `W` is `G`-invariant, `p` fixes `W` pointwise, and `(N.index : k) ≠ 0`, then
`avgProj ρ N p` fixes `W` pointwise. -/
theorem avgProj_apply_of_mem (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] {W : Submodule k V}
    (hW : IsSubgroupInvariant ρ ⊤ W) {p : V →ₗ[k] V}
    (hp_fix : ∀ x ∈ W, p x = x) (hchar : (N.index : k) ≠ 0)
    {x : V} (hx : x ∈ W) :
    avgProj ρ N p x = x := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [avgProj_apply]
  have hterm : ∀ q : G ⧸ N, ρ q.out (p (ρ q.out⁻¹ x)) = x := fun q => by
    rw [hp_fix _ (hW q.out⁻¹ trivial x hx), rep_mul_inv_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (G ⧸ N) = N.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  rw [hcard, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hchar, one_smul]

/-- If `p` is `N`-equivariant, then `avgProj ρ N p` is `G`-equivariant. -/
theorem avgProj_equivariant (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] {p : V →ₗ[k] V}
    (hp_eq : ∀ h ∈ N, ∀ x : V, p (ρ h x) = ρ h (p x))
    (g : G) (x : V) :
    avgProj ρ N p (ρ g x) = ρ g (avgProj ρ N p x) := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [avgProj_apply, avgProj_apply, map_smul, map_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ (fun q => ?_)
  have hrel : (g * q.out)⁻¹ * ((QuotientGroup.mk g * q).out) ∈ N := by
    have hmk : QuotientGroup.mk (s := N) (g * q.out) =
        QuotientGroup.mk (s := N) ((QuotientGroup.mk g * q).out) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.mp hmk
  have hstep := conj_proj_eq_of_rel ρ N p hp_eq hrel (ρ g x)
  rw [mul_inv_rev, rep_mul_apply, rep_mul_apply, rep_inv_mul_apply] at hstep
  exact hstep

/-- A `G`-equivariant linear projection `P` onto a `G`-invariant submodule `W` yields a
`G`-invariant complement `LinearMap.ker P` of `W`. -/
theorem ker_isSubgroupInvariant_and_isCompl_of_proj (ρ : G →* Module.End k V)
    {W : Submodule k V} (P : V →ₗ[k] V)
    (hP_mem : ∀ x : V, P x ∈ W) (hP_fix : ∀ x ∈ W, P x = x)
    (hP_eq : ∀ g : G, ∀ x : V, P (ρ g x) = ρ g (P x)) :
    IsSubgroupInvariant ρ ⊤ (LinearMap.ker P) ∧ IsCompl W (LinearMap.ker P) := by
  refine ⟨?_, ?_⟩
  · intro g _ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hP_eq g x, hx, map_zero]
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, LinearMap.mem_ker] at hx
      rw [Submodule.mem_bot, ← hP_fix x hx.1]
      exact hx.2
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
      rw [hdecomp]
      refine Submodule.add_mem_sup (hP_mem x) ?_
      rw [LinearMap.mem_ker, map_sub, hP_fix (P x) (hP_mem x), sub_self]

/-- Existence of a `G`-equivariant projection onto `W` and a `G`-invariant complement
`LinearMap.ker P` from an `N`-equivariant projection `p`, whenever `(N.index : k) ≠ 0`. -/
theorem exists_equivariant_proj_and_compl_of_normal_proj (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] (hchar : (N.index : k) ≠ 0)
    (W : Submodule k V) (hW : IsSubgroupInvariant ρ ⊤ W) (p : V →ₗ[k] V)
    (hp_mem : ∀ x : V, p x ∈ W) (hp_fix : ∀ x ∈ W, p x = x)
    (hp_N : ∀ h ∈ N, ∀ x : V, p (ρ h x) = ρ h (p x)) :
    ∃ P : V →ₗ[k] V,
      (∀ x : V, P x ∈ W) ∧
      (∀ x ∈ W, P x = x) ∧
      (∀ g : G, ∀ x : V, P (ρ g x) = ρ g (P x)) ∧
      IsSubgroupInvariant ρ ⊤ (LinearMap.ker P) ∧
      IsCompl W (LinearMap.ker P) := by
  let P : V →ₗ[k] V := avgProj ρ N p
  have hP_mem : ∀ x : V, P x ∈ W := avgProj_mem ρ N hW hp_mem
  have hP_fix : ∀ x ∈ W, P x = x := fun x hx => avgProj_apply_of_mem ρ N hW hp_fix hchar hx
  have hP_eq : ∀ g : G, ∀ x : V, P (ρ g x) = ρ g (P x) := avgProj_equivariant ρ N hp_N
  have hker := ker_isSubgroupInvariant_and_isCompl_of_proj ρ P hP_mem hP_fix hP_eq
  exact ⟨P, hP_mem, hP_fix, hP_eq, hker.1, hker.2⟩

/-- Existence of a `G`-equivariant projection onto `W` from an `N`-equivariant projection `p`,
whenever `(N.index : k) ≠ 0` (matching the approved specification of `T000043`). -/
theorem exists_equivariant_proj_of_normal_proj (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] (hchar : (N.index : k) ≠ 0)
    (W : Submodule k V) (hW : IsSubgroupInvariant ρ ⊤ W) (p : V →ₗ[k] V)
    (hp_mem : ∀ x : V, p x ∈ W) (hp_fix : ∀ x ∈ W, p x = x)
    (hp_N : ∀ h ∈ N, ∀ x : V, p (ρ h x) = ρ h (p x)) :
    ∃ P : V →ₗ[k] V,
      (∀ x : V, P x ∈ W) ∧
      (∀ x ∈ W, P x = x) ∧
      (∀ g : G, ∀ x : V, P (ρ g x) = ρ g (P x)) := by
  rcases exists_equivariant_proj_and_compl_of_normal_proj ρ N hchar W hW p hp_mem hp_fix hp_N with
    ⟨P, hP_mem, hP_fix, hP_eq, _, _⟩
  exact ⟨P, hP_mem, hP_fix, hP_eq⟩

end ProjectionAveraging

section SectionAveraging

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {V U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- Coset representative independence for conjugating an `N`-equivariant linear map `s : U →ₗ[k] V`. -/
theorem conj_section_eq_of_rel (ρ : G →* Module.End k V) (ρU : G →* Module.End k U)
    (N : Subgroup G) (s : U →ₗ[k] V)
    (hs_eq : ∀ h ∈ N, ∀ u : U, s (ρU h u) = ρ h (s u))
    {g₁ g₂ : G} (hrel : g₁⁻¹ * g₂ ∈ N) (u : U) :
    ρ g₁ (s (ρU g₁⁻¹ u)) = ρ g₂ (s (ρU g₂⁻¹ u)) := by
  set h : G := g₁⁻¹ * g₂
  have hg₂ : g₂ = g₁ * h := by simp [h]
  rw [hg₂, mul_inv_rev]
  rw [rep_mul_apply ρ g₁ h, rep_mul_apply ρU h⁻¹ g₁⁻¹]
  have hinv_mem : h⁻¹ ∈ N := N.inv_mem hrel
  rw [hs_eq h⁻¹ hinv_mem (ρU g₁⁻¹ u), rep_mul_inv_apply]

/-- Coset-averaged linear section `U →ₗ[k] V` over the finite quotient `G ⧸ N`. -/
noncomputable def avgSection (ρ : G →* Module.End k V) (ρU : G →* Module.End k U)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (s : U →ₗ[k] V) : U →ₗ[k] V :=
  letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  (N.index : k)⁻¹ • ∑ q : G ⧸ N, (ρ q.out).comp (s.comp (ρU q.out⁻¹))

/-- Evaluation formula for `avgSection`. -/
theorem avgSection_apply (ρ : G →* Module.End k V) (ρU : G →* Module.End k U)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (s : U →ₗ[k] V) (u : U) :
    let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    avgSection ρ ρU N s u = (N.index : k)⁻¹ • ∑ q : G ⧸ N, ρ q.out (s (ρU q.out⁻¹ u)) := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  simp [avgSection, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

/-- Equivariant section averaging on finite quotients (p. 117):
given a `G`-equivariant map `π : V →ₗ[k] U` and an `N`-equivariant right inverse `s : U →ₗ[k] V`,
if `(N.index : k) ≠ 0`, then there exists a `G`-equivariant right inverse `sG : U →ₗ[k] V`. -/
theorem exists_equivariant_section_of_normal_section
    (ρ : G →* Module.End k V) (ρU : G →* Module.End k U)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (hchar : (N.index : k) ≠ 0)
    (π : V →ₗ[k] U) (hπ : ∀ g : G, ∀ x : V, π (ρ g x) = ρU g (π x))
    (s : U →ₗ[k] V) (hsec : π.comp s = LinearMap.id)
    (hs_N : ∀ h ∈ N, ∀ u : U, s (ρU h u) = ρ h (s u)) :
    ∃ sG : U →ₗ[k] V,
      π.comp sG = LinearMap.id ∧
      ∀ g : G, ∀ u : U, sG (ρU g u) = ρ g (sG u) := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  refine ⟨avgSection ρ ρU N s, ?_, ?_⟩
  · ext u
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [avgSection_apply, map_smul, map_sum]
    have hterm : ∀ q : G ⧸ N, π (ρ q.out (s (ρU q.out⁻¹ u))) = u := fun q => by
      have hsec' : π (s (ρU q.out⁻¹ u)) = ρU q.out⁻¹ u :=
        congrArg (fun f : U →ₗ[k] U => f (ρU q.out⁻¹ u)) hsec
      rw [hπ, hsec', rep_mul_inv_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (G ⧸ N) = N.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    rw [hcard, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hchar, one_smul]
  · intro g u
    rw [avgSection_apply, avgSection_apply, map_smul, map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ (fun q => ?_)
    have hrel : (g * q.out)⁻¹ * ((QuotientGroup.mk g * q).out) ∈ N := by
      have hmk : QuotientGroup.mk (s := N) (g * q.out) =
          QuotientGroup.mk (s := N) ((QuotientGroup.mk g * q).out) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
      exact QuotientGroup.eq.mp hmk
    have hstep := conj_section_eq_of_rel ρ ρU N s hs_N hrel (ρU g u)
    rw [mul_inv_rev, rep_mul_apply, rep_mul_apply, rep_inv_mul_apply] at hstep
    exact hstep

end SectionAveraging

section CompleteReducibilityAscent

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Ascent of complete reducibility from a finite-index normal subgroup `N ⊴ G` to `G`
under `(N.index : k) ≠ 0` (pp. 19, 116). -/
theorem completelyReducible_of_normal (ρ : G →* Module.End k V) (N : Subgroup G)
    [N.Normal] [Finite (G ⧸ N)] (hchar : (N.index : k) ≠ 0)
    (hN : IsCompletelyReducibleOn ρ N) :
    IsCompletelyReducibleOn ρ ⊤ := by
  intro W hW
  have hWN : IsSubgroupInvariant ρ N W := fun h _ x hx => hW h trivial x hx
  rcases hN W hWN with ⟨W', hW'N, hcompl⟩
  let p : V →ₗ[k] V := W.subtype.comp (Submodule.projectionOnto W W' hcompl)
  have hp_mem : ∀ x : V, p x ∈ W := fun x => (Submodule.projectionOnto W W' hcompl x).2
  have hp_fix : ∀ x ∈ W, p x = x := fun x hx => by
    change ((Submodule.projectionOnto W W' hcompl x : W) : V) = x
    have h1 : Submodule.projectionOnto W W' hcompl (⟨x, hx⟩ : W) = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩
    exact congrArg Subtype.val h1
  have hp_ker : ∀ x ∈ W', p x = 0 := fun x hx => by
    change ((Submodule.projectionOnto W W' hcompl x : W) : V) = 0
    have h0 : Submodule.projectionOnto W W' hcompl (⟨x, hx⟩ : W') = 0 :=
      Submodule.projectionOnto_apply_right hcompl ⟨x, hx⟩
    exact congrArg Subtype.val h0
  have hp_eq : ∀ h ∈ N, ∀ x : V, p (ρ h x) = ρ h (p x) := fun h hh x => by
    have hdecomp : x = p x + (x - p x) := (add_sub_cancel (p x) x).symm
    have hsub_mem : x - p x ∈ W' := by
      have htop : x ∈ W ⊔ W' := by
        rw [hcompl.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨w, hw, w', hw', rfl⟩
      have hpw : p (w + w') = w := by
        rw [map_add, hp_fix w hw, hp_ker w' hw', add_zero]
      rw [hpw, add_sub_cancel_left]
      exact hw'
    have h1 : ρ h (p x) ∈ W := hWN h hh (p x) (hp_mem x)
    have h2 : ρ h (x - p x) ∈ W' := hW'N h hh (x - p x) hsub_mem
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, hp_fix _ h1, hp_ker _ h2, add_zero]
  rcases exists_equivariant_proj_and_compl_of_normal_proj ρ N hchar W hW p hp_mem hp_fix hp_eq with
    ⟨P, _, _, _, hker_inv, hker_compl⟩
  exact ⟨LinearMap.ker P, hker_inv, hker_compl⟩

/-- Characteristic-zero corollary: if `[CharZero k]` and `[Finite (G ⧸ N)]`, then
complete reducibility on `N` automatically ascends to `G` without assuming `(N.index : k) ≠ 0`. -/
theorem completelyReducible_of_normal_charZero [CharZero k]
    (ρ : G →* Module.End k V) (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (hN : IsCompletelyReducibleOn ρ N) :
    IsCompletelyReducibleOn ρ ⊤ := by
  have hidx_ne : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hchar : (N.index : k) ≠ 0 := Nat.cast_ne_zero.mpr hidx_ne
  exact completelyReducible_of_normal ρ N hchar hN

end CompleteReducibilityAscent

section ExamplesAndCounterexample

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fintype (Multiplicative (ZMod 2)) :=
  Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd

/-- Positive example (index 2 ≥ 2 over `ℚ`): the swap representation of
`G = Multiplicative (ZMod 2)` on `ℚ × ℚ` with `N = ⊥` is completely reducible on `⊤`
by `completelyReducible_of_normal_charZero`. -/
def swapRepQ : Multiplicative (ZMod 2) →* Module.End ℚ (ℚ × ℚ) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else
      { toFun := fun v => (v.2, v.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_one' := by
    simp
    rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro v
    have hmul : Multiplicative.toAdd (g₁ * g₂) =
        Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ := rfl
    generalize Multiplicative.toAdd g₁ = t₁ at hmul ⊢
    generalize Multiplicative.toAdd g₂ = t₂ at hmul ⊢
    rw [hmul]
    fin_cases t₁ <;> fin_cases t₂ <;> rfl

/-- The index of `⊥` in `Multiplicative (ZMod 2)` is `2 ≥ 2`. -/
theorem bot_index_zmod2 : (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 := by
  rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  decide

/-- Verification of `completelyReducible_of_normal_charZero` on `swapRepQ` with index 2. -/
theorem swapRepQ_completelyReducible :
    IsCompletelyReducibleOn swapRepQ ⊤ := by
  apply completelyReducible_of_normal_charZero swapRepQ ⊥
  intro W _
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  refine ⟨W', ?_, hW'⟩
  intro h hh x hx
  rw [Subgroup.mem_bot] at hh
  rw [hh, map_one]
  exact hx

/-- Characteristic-2 sharpness counterexample: unipotent shear action of
`G = Multiplicative (ZMod 2)` on `ZMod 2 × ZMod 2` via `g = ofAdd t ↦ (x, y) ↦ (x + t * y, y)`. -/
def unipotentShearRep : Multiplicative (ZMod 2) →* Module.End (ZMod 2) (ZMod 2 × ZMod 2) where
  toFun g :=
    { toFun := fun v => (v.1 + Multiplicative.toAdd g * v.2, v.2)
      map_add' := fun u v => by
        ext
        · simp [mul_add]
          ring
        · rfl
      map_smul' := fun c v => by
        ext
        · simp [mul_add]
          ring
        · rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    ext
    · simp
    · rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro v
    ext
    · simp [add_mul]
      ring
    · rfl

/-- On `N = ⊥`, `unipotentShearRep` is trivially completely reducible. -/
theorem unipotentShearRep_completelyReducible_bot :
    IsCompletelyReducibleOn unipotentShearRep ⊥ := by
  intro W _
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  refine ⟨W', ?_, hW'⟩
  intro h hh x hx
  rw [Subgroup.mem_bot] at hh
  rw [hh, map_one]
  exact hx

/-- On `⊤`, `unipotentShearRep` is NOT completely reducible, demonstrating that the
hypothesis `(N.index : k) ≠ 0` in `completelyReducible_of_normal` cannot be omitted. -/
theorem unipotentShearRep_not_completelyReducible_top :
    ¬ IsCompletelyReducibleOn unipotentShearRep ⊤ := by
  intro hcr
  let e₁ : ZMod 2 × ZMod 2 := (1, 0)
  let W : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {e₁}
  have hW_inv : IsSubgroupInvariant unipotentShearRep ⊤ W := by
    intro g _ x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    rcases hx with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext
    · simp [unipotentShearRep, e₁]
    · simp [unipotentShearRep, e₁]
  rcases hcr W hW_inv with ⟨W', hW'_inv, hcompl⟩
  have htop : ((0, 1) : ZMod 2 × ZMod 2) ∈ W ⊔ W' := by
    rw [hcompl.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp htop with ⟨w, hw, w', hw', hsum⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have hw'_snd : w'.2 = 1 := by
    have h2 : (c • e₁ + w').2 = (0, 1).2 := congrArg Prod.snd hsum
    simpa [e₁] using h2
  have hshear_mem : unipotentShearRep (Multiplicative.ofAdd (1 : ZMod 2)) w' ∈ W' :=
    hW'_inv (Multiplicative.ofAdd (1 : ZMod 2)) trivial w' hw'
  have hdiff_mem : unipotentShearRep (Multiplicative.ofAdd (1 : ZMod 2)) w' - w' ∈ W' :=
    W'.sub_mem hshear_mem hw'
  have hdiff_eq : unipotentShearRep (Multiplicative.ofAdd (1 : ZMod 2)) w' - w' = e₁ := by
    ext
    · simp [unipotentShearRep, hw'_snd, e₁]
    · simp [unipotentShearRep, e₁]
  rw [hdiff_eq] at hdiff_mem
  have he₁_W : e₁ ∈ W := Submodule.subset_span (Set.mem_singleton e₁)
  have he₁_inf : e₁ ∈ W ⊓ W' := ⟨he₁_W, hdiff_mem⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at he₁_inf
  have h10 : (1 : ZMod 2) = 0 := congrArg Prod.fst he₁_inf
  exact one_ne_zero h10

end ExamplesAndCounterexample

end Liuxiv.FiniteIndexCompleteReducibility
