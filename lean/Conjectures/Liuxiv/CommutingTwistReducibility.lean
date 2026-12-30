import Conjectures.Liuxiv.FiniteIndexCompleteReducibility
import Conjectures.Liuxiv.ParameterTransferReductivity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Complete reducibility under commuting cyclic twists

Jihao Liu, 2612.0205v2, Proposition 2.5, Step 2 (pp. 15–16).
This proves the transfer for a fixed test representation. The passage between
linear criteria and reductivity of algebraic closures is separate.
-/

namespace Liuxiv.CommutingTwistReducibility

open FiniteIndexCompleteReducibility ParameterTransferReductivity
open FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism SemidirectProduct

variable {K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Group D]

private theorem invariant_sup (σ : D →* Module.End K V) (N : Subgroup D)
    {X Y : Submodule K V} (hx : IsSubgroupInvariant σ N X)
    (hy : IsSubgroupInvariant σ N Y) : IsSubgroupInvariant σ N (X ⊔ Y) := by
  intro g hg z hz
  obtain ⟨x, h, y, h', rfl⟩ := Submodule.mem_sup.mp hz
  exact Submodule.mem_sup.mpr ⟨_, hx g hg x h, _, hy g hg y h', (map_add _ _ _).symm⟩

/-- It suffices to find a nonzero disjoint summand, without prescribing its dimension. -/
private theorem reducible_of_disjoint [FiniteDimensional K V]
    (σ : D →* Module.End K V) (N : Subgroup D)
    (step : ∀ X : Submodule K V, IsSubgroupInvariant σ N X → X ≠ ⊤ →
      ∃ U : Submodule K V, IsSubgroupInvariant σ N U ∧ U ≠ ⊥ ∧ Disjoint X U) :
    IsCompletelyReducibleOn σ N := by
  intro W hw
  let S := {Y : Submodule K V | IsSubgroupInvariant σ N Y ∧ Disjoint W Y}
  have hb : IsSubgroupInvariant σ N ⊥ := by
    intro g _ x hx
    rw [(Submodule.mem_bot K).mp hx, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨Y, ⟨hy, hd⟩, hmax⟩ := wellFounded_gt.has_min S ⟨⊥, hb, disjoint_bot_right⟩
  refine ⟨Y, hy, hd, codisjoint_iff.mpr ?_⟩
  by_contra h
  obtain ⟨U, hu, hn, he⟩ := step (W ⊔ Y) (invariant_sup σ N hw hy) h
  have hd' : Disjoint W (Y ⊔ U) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨y, h₁, u, h₂, rfl⟩ := Submodule.mem_sup.mp hx'
    have hm : u ∈ W ⊔ Y := by
      have ht : y + u ∈ W ⊔ Y := (show W ≤ W ⊔ Y from le_sup_left) hx
      have ht' : y ∈ W ⊔ Y := (show Y ≤ W ⊔ Y from le_sup_right) h₁
      simpa using (W ⊔ Y).sub_mem ht ht'
    have hz := Submodule.disjoint_def.mp he u hm h₂
    exact Submodule.disjoint_def.mp hd _ hx (by simpa [hz] using h₁)
  apply hmax (Y ⊔ U) ⟨invariant_sup σ N hy hu, hd'⟩
  refine lt_of_le_not_ge le_sup_left fun hl => hn (eq_bot_iff.mpr ?_)
  intro u hu'
  have hy' := hl (show u ∈ Y ⊔ U from (le_sup_right : U ≤ Y ⊔ U) hu')
  exact Submodule.disjoint_def.mp he u ((le_sup_right : Y ≤ W ⊔ Y) hy') hu'

private theorem conjugate_apply (σ : D →* Module.End K V) (g n : D) (x : V) :
    σ (g * n * g⁻¹) (σ g x) = σ g (σ n x) := by
  change (σ (g * n * g⁻¹) * σ g) x = (σ g * σ n) x
  rw [← map_mul, inv_mul_cancel_right, map_mul]

/-- Take the largest full-group subspace inside X and then a minimal nonzero
N-subspace of its invariant complement. One of the translates escapes X. -/
theorem restrict_normal [FiniteDimensional K V] (σ : D →* Module.End K V)
    (N : Subgroup D) [N.Normal] (hs : IsCompletelyReducibleOn σ ⊤) :
    IsCompletelyReducibleOn σ N := by
  apply reducible_of_disjoint
  intro X hx hne
  let Y : Submodule K V := ⨅ g : D, X.comap (σ g)
  have hy : IsSubgroupInvariant σ ⊤ Y := by
    intro d _ x hm
    refine (Submodule.mem_iInf (fun g => X.comap (σ g))).mpr fun g => ?_
    have ht : σ (g * d) x ∈ X := (Submodule.mem_iInf (fun g => X.comap (σ g))).mp hm (g * d)
    rw [map_mul] at ht
    exact ht
  have hyx : Y ≤ X := by
    intro x hm
    have ht : σ 1 x ∈ X := (Submodule.mem_iInf (fun g => X.comap (σ g))).mp hm 1
    rw [map_one] at ht
    exact ht
  obtain ⟨Z, hz, hc⟩ := hs Y hy
  have hnz : Z ≠ ⊥ := by
    intro h
    have ht := hc.sup_eq_top
    rw [h, sup_bot_eq] at ht
    exact hne (top_unique (ht ▸ hyx : ⊤ ≤ X))
  let S := {U : Submodule K V | U ≤ Z ∧ IsSubgroupInvariant σ N U ∧ U ≠ ⊥}
  have hzN : IsSubgroupInvariant σ N Z := fun g _ => hz g trivial
  obtain ⟨U, ⟨huz, hu, hnu⟩, hmin⟩ := wellFounded_lt.has_min S ⟨Z, le_rfl, hzN, hnz⟩
  have hex : ∃ g : D, ¬ U ≤ X.comap (σ g) := by
    by_contra! ha
    exact hnu (eq_bot_iff.mpr (hc.disjoint (le_iInf ha) huz))
  obtain ⟨g, hg⟩ := hex
  have hid : IsSubgroupInvariant σ N (X.comap (σ g)) := by
    intro n h x hx'
    change σ g (σ n x) ∈ X
    rw [← conjugate_apply]
    exact hx _ (Subgroup.Normal.conj_mem n h g) _ hx'
  have hzero : U ⊓ X.comap (σ g) = ⊥ := by
    by_contra hn
    have hi : IsSubgroupInvariant σ N (U ⊓ X.comap (σ g)) :=
      fun n h x hx' => ⟨hu n h x hx'.1, hid n h x hx'.2⟩
    exact hmin _ ⟨inf_le_left.trans huz, hi, hn⟩
      (lt_of_le_not_ge inf_le_left (fun h => hg (h.trans inf_le_right)))
  refine ⟨U.map (σ g), ?_, ?_, ?_⟩
  · intro n h y hm
    obtain ⟨x, hx', rfl⟩ := Submodule.mem_map.mp hm
    refine Submodule.mem_map.mpr ⟨_, hu _ (Subgroup.Normal.conj_mem n h g⁻¹) x hx', ?_⟩
    change (σ g * σ (g⁻¹ * n * (g⁻¹)⁻¹)) x = (σ n * σ g) x
    rw [← map_mul, ← map_mul, inv_inv, ← mul_assoc, mul_inv_cancel_left]
  · intro h
    apply hg
    intro x hm
    have ht : σ g x ∈ U.map (σ g) := Submodule.mem_map.mpr ⟨x, hm, rfl⟩
    rw [h, Submodule.mem_bot] at ht
    exact Submodule.mem_comap.mpr (ht ▸ X.zero_mem)
  · rw [Submodule.disjoint_def]
    intro y h hm
    obtain ⟨x, hx', rfl⟩ := Submodule.mem_map.mp hm
    have ht : x ∈ U ⊓ X.comap (σ g) := ⟨hx', h⟩
    rw [hzero, Submodule.mem_bot] at ht
    rw [ht, map_zero]

private theorem cyclic_invariant {B : Type*} [Group B] (R : B →* Module.End K V)
    (t : B) (μ : K) {U : Submodule K V} (hu : U ≤ (R t).eigenspace μ) :
    IsSubgroupInvariant R (Subgroup.zpowers t) U := by
  let P (b : B) := ∀ x ∈ U, R b x ∈ U
  let L : Subgroup B := {
    carrier := {b | P b ∧ P b⁻¹}
    one_mem' := by
      have h : P 1 := by intro x hx; rw [map_one]; exact hx
      exact ⟨h, by rwa [inv_one]⟩
    mul_mem' := by
      intro a b ha hb
      constructor
      · intro x hx
        rw [map_mul]
        exact ha.1 _ (hb.1 _ hx)
      · intro x hx
        rw [mul_inv_rev, map_mul]
        exact hb.2 _ (ha.2 _ hx)
    inv_mem' := by
      intro b hb
      exact ⟨hb.2, by rw [inv_inv]; exact hb.1⟩ }
  have ht : t ∈ L := by
    constructor
    · intro x hx
      rw [Module.End.mem_eigenspace_iff.mp (hu hx)]
      exact U.smul_mem _ hx
    · intro x hx
      have he := Module.End.mem_eigenspace_iff.mp (hu hx)
      have hr : x = μ • R t⁻¹ x := by
        have h : (R t⁻¹ * R t) x = R t⁻¹ (μ • x) := congrArg (R t⁻¹) he
        rw [← map_mul, inv_mul_cancel, map_one, map_smul] at h
        exact h
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at hr
        rw [hr, map_zero]
        exact U.zero_mem
      · have hm := U.smul_mem μ⁻¹ hx
        rwa [hr, inv_smul_smul₀ hμ] at hm
  exact fun _ hb => (show _ ∈ L from Subgroup.zpowers_le.mpr ht hb).1

theorem twist_zpowers [FiniteDimensional K V] [IsAlgClosed K]
    {B : Type*} [Group B] (R : B →* Module.End K V) (t : B)
    (σ τ : D →* Module.End K V) (N : Subgroup D)
    (hs : IsCompletelyReducibleOn σ N) (ht : (R t).IsSemisimple)
    (hc : ∀ x ∈ N, Commute (R t) (σ x))
    (he : ∀ x ∈ N, ∃ b ∈ Subgroup.zpowers t, τ x = σ x * R b) :
    IsCompletelyReducibleOn τ N := by
  apply reducible_of_disjoint
  intro X hx hne
  have hex : ∃ μ, ¬ (R t).eigenspace μ ≤ X := by
    by_contra! h
    have hle := iSup_le h
    rw [ht.iSup_eigenspace_eq_top] at hle
    exact hne (top_unique hle)
  obtain ⟨μ, hμ⟩ := hex
  let E := (R t).eigenspace μ
  have hi : IsSubgroupInvariant σ N E := by
    intro g hg x hm
    apply Module.End.mem_eigenspace_iff.mpr
    have heq : R t (σ g x) = σ g (R t x) :=
      congrArg (fun f : Module.End K V => f x) (hc g hg).eq
    rw [heq, Module.End.mem_eigenspace_iff.mp hm, map_smul]
  have hix : IsSubgroupInvariant σ N (E ⊓ X) := by
    intro g hg x hm
    obtain ⟨b, hb, heq⟩ := he g hg
    refine ⟨hi g hg x hm.1, ?_⟩
    have hm' := cyclic_invariant R t μ (U := E ⊓ X) inf_le_left _ (Subgroup.inv_mem _ hb) x hm
    have h := hx g hg _ hm'.2
    change (τ g * R b⁻¹) x ∈ X at h
    rw [heq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h
    exact h
  obtain ⟨Y, hy, hcompl⟩ := hs _ hix
  refine ⟨E ⊓ Y, ?_, ?_, ?_⟩
  · intro g hg x hm
    obtain ⟨b, hb, heq⟩ := he g hg
    have h := cyclic_invariant R t μ (U := E ⊓ Y) inf_le_left b hb x hm
    rw [heq]
    exact ⟨hi g hg _ h.1, hy g hg _ h.2⟩
  · intro h
    apply hμ
    intro x hm
    obtain ⟨y, hy', z, hz, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ (E ⊓ X) ⊔ Y by rw [hcompl.sup_eq_top]; trivial)
    have hze : z ∈ E := by simpa using E.sub_mem hm hy'.1
    have hzero : z ∈ E ⊓ Y := ⟨hze, hz⟩
    rw [h, Submodule.mem_bot] at hzero
    rw [hzero, add_zero]
    exact hy'.2
  · exact Submodule.disjoint_def.mpr fun x hx' hx'' =>
      Submodule.disjoint_def.mp hcompl.disjoint x ⟨hx''.1, hx'⟩ hx''.2

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

def kernelPart (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w) :
    p.ker →* G where
  toFun x := (ρ x.val).left
  map_one' := by simp
  map_mul' x y := by
    change (ρ (x.val * y.val)).left = _
    rw [map_mul, SemidirectProduct.mul_left, hρ, show p x.val = 1 from x.property,
      map_one, MulAut.one_apply]


theorem kernelPart_apply (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w)
    (x : p.ker) : kernelPart c p φG ρ hρ x = (ρ x.val).left := rfl

theorem transfer_completely_reducible [FiniteDimensional K V] [CharZero K] [IsAlgClosed K]
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (m : ℕ) (hm : 0 < m)
    (hpm : p (w₁ ^ m) = 1) (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)))
    (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w)
    (T : H ⋊[φH] Δ →* Module.End K V)
    (hs : IsCompletelyReducibleOn
      (((T.comp inl).comp d.f).comp (kernelPart c p φG ρ hρ)) ⊤)
    (ht : (T (inl (a1 c p φG φH d w₁ m))).IsSemisimple) :
    IsCompletelyReducibleOn (T.comp (transferParam p φG φH d ρ hρ)) ⊤ := by
  let W' := Wprime c p φG φH d w₁ m
  let N := W'.normalCore
  have hfi : W'.FiniteIndex := Wprime_finiteIndex c p φG φH d w₁ hw₁ m hm hfin
  have hnormal : N.Normal := W'.normalCore_normal
  have hindex : N.FiniteIndex := Subgroup.finiteIndex_normalCore W'
  have hle : N ≤ W' := W'.normalCore_le
  have hker : N ≤ p.ker := fun _ hx => Wprime_p_eq_one c p φG φH d w₁ m hpm (hle hx)
  let L := N.comap p.ker.subtype
  let R := T.comp inl
  let σ := (R.comp d.f).comp (kernelPart c p φG ρ hρ)
  let τ := T.comp (transferParam p φG φH d ρ hρ)
  let t := a1 c p φG φH d w₁ m
  have hσ : IsCompletelyReducibleOn σ L := restrict_normal σ L hs
  have hc (x : p.ker) (_ : x ∈ L) : Commute (R t) (σ x) := by
    have h : Commute t (d.f (ρ x.val).left) := a1_comm_f c p φG φH d w₁ m hpm _
    exact h.map R
  have he (x : p.ker) (hx : x ∈ L) :
      ∃ b ∈ Subgroup.zpowers t, (τ.comp p.ker.subtype) x = σ x * R b := by
    have hx' : x.val ∈ W' := hle hx
    refine ⟨d.a x.val, Wprime_a_mem_zpowers c p φG φH d w₁ m hpm hx', ?_⟩
    change T (transferParam p φG φH d ρ hρ x.val) = R (d.f (ρ x.val).left) * R (d.a x.val)
    rw [← map_mul]
    exact congrArg T (transferParam_restrict_Wprime_eq c p φG φH d w₁ m hpm ρ hρ ⟨x.val, hx'⟩)
  have hl := twist_zpowers R t σ (τ.comp p.ker.subtype) L hσ ht hc he
  apply completelyReducible_of_normal_charZero τ N
  intro X hx
  obtain ⟨Y, hy, hxy⟩ := hl X (fun x hx' => hx x.val hx')
  exact ⟨Y, fun x hx' => hy ⟨x, hker hx'⟩ hx', hxy⟩

end Liuxiv.CommutingTwistReducibility
