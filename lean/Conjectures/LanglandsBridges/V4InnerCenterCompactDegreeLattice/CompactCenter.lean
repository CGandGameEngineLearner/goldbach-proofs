import Mathlib

noncomputable section
namespace ICCDL
open scoped Matrix

section Compactness

/-- Compactness of the integral center subgroup `K_Z := {a ∈ Z(A) | ∀ v, a v ∈ K v}` when each
local integral ring `O v` is open and every element of `K_Z` has entries (and inverse entries)
in a compact subset `C v ⊆ O v` (e.g. `O_{L_hat v}`). -/
lemma isCompact_integral_center {P : Type*} {n : ℕ}
    {E : P → Type*} [∀ v, Field (E v)] [∀ v, UniformSpace (E v)]
    [∀ v, IsTopologicalRing (E v)] [∀ v, T2Space (E v)]
    (O : ∀ v, Subring (E v))
    (hO_open : ∀ v, IsOpen (O v : Set (E v)))
    (C : ∀ v, Set (E v))
    (hC_comp : ∀ v, IsCompact (C v))
    (hC_sub : ∀ v, C v ⊆ (O v : Set (E v)))
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (E v))ˣ)
    (K : ∀ v, Subgroup (H v))
    (hK : ∀ v (g : H v), g ∈ K v ↔
      ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (hH_closed : ∀ v, IsClosed {g : Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v) |
      ∃ u : (Matrix (Fin n) (Fin n) (E v))ˣ, u ∈ H v ∧ u.val = g.1 ∧ u.inv = g.2})
    (hZC : let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
      ∀ a : Subgroup.center A, (∀ v : P, a.val v ∈ K v) →
        ∀ v a1 b1, (a.val v).val.val a1 b1 ∈ C v ∧ (a.val v).val.inv a1 b1 ∈ C v) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    IsCompact {a : Subgroup.center A | ∀ v : P, a.val v ∈ K v} := by
  intro A
  have hK_ind : ∀ v, Topology.IsInducing
      (fun g : H v => (g.val.val, g.val.inv) :
        H v → Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) := fun v => by
    let eOp : (Matrix (Fin n) (Fin n) (E v))ᵐᵒᵖ ≃ₜ Matrix (Fin n) (Fin n) (E v) :=
      MulOpposite.opHomeomorph.symm
    have heq : (fun g : H v => (g.val.val, g.val.inv)) =
        (Prod.map id eOp) ∘ (Units.embedProduct (Matrix (Fin n) (Fin n) (E v))) ∘ Subtype.val :=
      funext fun g => rfl
    rw [heq]
    exact (Homeomorph.prodCongr (Homeomorph.refl _) eOp).isInducing.comp
      ((Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) (E v))).comp
        Topology.IsInducing.subtypeVal)
  have hK_open : ∀ v, IsOpen (K v : Set (H v)) := fun v => by
    let box : Set (Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) :=
      {p | (∀ a b, p.1 a b ∈ O v) ∧ (∀ a b, p.2 a b ∈ O v)}
    have hbox_open : IsOpen box := by
      have h1 : IsOpen {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} := by
        have heq : {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} =
            ⋂ a : Fin n, ⋂ b : Fin n, (fun M : Matrix (Fin n) (Fin n) (E v) => M a b) ⁻¹' (O v : Set (E v)) := by
          ext M; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
          (hO_open v).preimage ((continuous_apply b).comp (continuous_apply a))
      exact h1.prod h1
    have heq : (K v : Set (H v)) = (fun g : H v => (g.val.val, g.val.inv)) ⁻¹' box := by
      ext g; exact ⟨fun h => ⟨fun a b => ((hK v g).mp h a b).1, fun a b => ((hK v g).mp h a b).2⟩,
        fun ⟨h1, h2⟩ => (hK v g).mpr fun a b => ⟨h1 a b, h2 a b⟩⟩
    rw [heq]; exact hbox_open.preimage (hK_ind v).continuous
  let K' : ∀ v : P, Set (K v) := fun v =>
    {g | ∀ a b : Fin n, g.val.val.val a b ∈ C v ∧ g.val.val.inv a b ∈ C v}
  have hK'_comp : ∀ v : P, IsCompact (K' v) := fun v => by
    let box : Set (Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) :=
      {p | (∀ a b, p.1 a b ∈ C v) ∧ (∀ a b, p.2 a b ∈ C v)}
    have hbox_comp : IsCompact box := by
      have h1 : IsCompact {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ C v} := by
        have h : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => C v) :=
          isCompact_univ_pi (fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => hC_comp v)
        have hset : {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ C v} =
            Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => C v :=
          Set.ext fun M =>
            ⟨fun hm a _ b _ => hm a b, fun hm a b => hm a (Set.mem_univ a) b (Set.mem_univ b)⟩
        exact hset ▸ h
      exact h1.prod h1
    let emb : K v → Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v) :=
      fun g => (g.val.val.val, g.val.val.inv)
    have hemb_ind : Topology.IsInducing emb := (hK_ind v).comp Topology.IsInducing.subtypeVal
    have hK'_eq : emb '' K' v =
        box ∩ {p | ∃ u : (Matrix (Fin n) (Fin n) (E v))ˣ, u ∈ H v ∧ u.val = p.1 ∧ u.inv = p.2} := by
      ext ⟨M1, M2⟩; constructor
      · rintro ⟨g, hg, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨⟨fun a b => (hg a b).1, fun a b => (hg a b).2⟩,
          ⟨g.val.val, g.val.property, rfl, rfl⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨u, hu, rfl, rfl⟩⟩
        have hmemK : (⟨u, hu⟩ : H v) ∈ K v :=
          (hK v ⟨u, hu⟩).mpr fun a b => ⟨hC_sub v (h1 a b), hC_sub v (h2 a b)⟩
        exact ⟨⟨⟨u, hu⟩, hmemK⟩, fun a b => ⟨h1 a b, h2 a b⟩, rfl⟩
    exact hemb_ind.isCompact_iff.mpr (by rw [hK'_eq]; exact hbox_comp.inter_right (hH_closed v))
  let sMap := RestrictedProduct.structureMap (fun v => ↥(H v))
    (fun v => (K v : Set (H v))) Filter.cofinite
  have hOE := RestrictedProduct.isOpenEmbedding_structureMap (R := fun v => ↥(H v))
    (A := fun v => (K v : Set (H v))) (hAopen := hK_open)
  have hS_prod_comp : IsCompact (sMap '' (Set.univ.pi K')) :=
    (isCompact_univ_pi hK'_comp).image hOE.continuous
  have hZ_closed : IsClosed (Subgroup.center A : Set A) := by
    have heq : (Subgroup.center A : Set A) = ⋂ (y : A) (v : P), {x : A | y v * x v = x v * y v} := by
      ext x; simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h y v => congrArg (fun a : A => a v) (h y),
        fun h y => DFunLike.ext _ _ fun v => h y v⟩
    rw [heq]
    have : ∀ v, T2Space (H v) := fun v => by
      have hinj : Function.Injective (fun g : H v => (g.val.val, g.val.inv)) :=
        fun x y h => Subtype.ext (Units.ext (congrArg Prod.fst h))
      exact T2Space.of_injective_continuous hinj (hK_ind v).continuous
    refine isClosed_iInter fun y => isClosed_iInter fun v => ?_
    exact isClosed_eq (continuous_const.mul (RestrictedProduct.continuous_eval v))
      ((RestrictedProduct.continuous_eval v).mul continuous_const)
  have hsub : Topology.IsInducing (Subtype.val : Subgroup.center A → A) := Topology.IsInducing.subtypeVal
  rw [hsub.isCompact_iff]
  have himg : Subtype.val '' {a : Subgroup.center A | ∀ v : P, a.val v ∈ K v} =
      (sMap '' (Set.univ.pi K')) ∩ (Subgroup.center A : Set A) := by
    ext x; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨fun v => ⟨a.val v, ha v⟩, fun v _ => hZC a ha v, DFunLike.ext _ _ fun _ => rfl⟩, a.property⟩
    · rintro ⟨⟨f, hf, rfl⟩, hcent⟩
      exact ⟨⟨sMap f, hcent⟩, fun v => (f v).property, rfl⟩
  rw [himg]; exact hS_prod_comp.inter_right hZ_closed

/-- Openness of the integral subgroup `U_K := {x ∈ A | ∀ v, x v ∈ K v}` when each `O v` is open. -/
lemma isOpen_integral_subgroup {P : Type*} {n : ℕ}
    {E : P → Type*} [∀ v, Field (E v)] [∀ v, UniformSpace (E v)]
    [∀ v, IsTopologicalRing (E v)]
    (O : ∀ v, Subring (E v))
    (hO_open : ∀ v, IsOpen (O v : Set (E v)))
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (E v))ˣ)
    (K : ∀ v, Subgroup (H v))
    (hK : ∀ v (g : H v), g ∈ K v ↔
      ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    IsOpen {x : A | ∀ v : P, x v ∈ K v} := by
  intro A
  have hK_ind : ∀ v, Topology.IsInducing
      (fun g : H v => (g.val.val, g.val.inv) :
        H v → Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) := fun v => by
    let eOp : (Matrix (Fin n) (Fin n) (E v))ᵐᵒᵖ ≃ₜ Matrix (Fin n) (Fin n) (E v) :=
      MulOpposite.opHomeomorph.symm
    have heq : (fun g : H v => (g.val.val, g.val.inv)) =
        (Prod.map id eOp) ∘ (Units.embedProduct (Matrix (Fin n) (Fin n) (E v))) ∘ Subtype.val :=
      funext fun g => rfl
    rw [heq]
    exact (Homeomorph.prodCongr (Homeomorph.refl _) eOp).isInducing.comp
      ((Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) (E v))).comp
        Topology.IsInducing.subtypeVal)
  have hK_open : ∀ v, IsOpen (K v : Set (H v)) := fun v => by
    let box : Set (Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) :=
      {p | (∀ a b, p.1 a b ∈ O v) ∧ (∀ a b, p.2 a b ∈ O v)}
    have hbox_open : IsOpen box := by
      have h1 : IsOpen {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} := by
        have heq : {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} =
            ⋂ a : Fin n, ⋂ b : Fin n, (fun M : Matrix (Fin n) (Fin n) (E v) => M a b) ⁻¹' (O v : Set (E v)) := by
          ext M; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
          (hO_open v).preimage ((continuous_apply b).comp (continuous_apply a))
      exact h1.prod h1
    have heq : (K v : Set (H v)) = (fun g : H v => (g.val.val, g.val.inv)) ⁻¹' box := by
      ext g; exact ⟨fun h => ⟨fun a b => ((hK v g).mp h a b).1, fun a b => ((hK v g).mp h a b).2⟩,
        fun ⟨h1, h2⟩ => (hK v g).mpr fun a b => ⟨h1 a b, h2 a b⟩⟩
    rw [heq]; exact hbox_open.preimage (hK_ind v).continuous
  have hOE := RestrictedProduct.isOpenEmbedding_structureMap (R := fun v => ↥(H v))
    (A := fun v => (K v : Set (H v))) (hAopen := hK_open)
  have hrange : Set.range (RestrictedProduct.structureMap (fun v => ↥(H v))
      (fun v => (K v : Set (H v))) Filter.cofinite) = {x : A | ∀ v : P, x v ∈ K v} :=
    RestrictedProduct.range_structureMap (fun v => ↥(H v)) (fun v => (K v : Set (H v)))
  rw [← hrange]; exact hOE.isOpen_range

end Compactness

end ICCDL
