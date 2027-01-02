import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace Liuxiv.DecompositionKernelInflation
open groupCohomology CategoryTheory

variable {Γ Δ V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group Δ] (q : Γ →* Δ) (D : V → Subgroup Γ) (A : Rep.{0} ℤ Δ) (S : Subgroup Δ)

abbrev upper := Rep.of (A.ρ.comp (q.comp (S.comap q).subtype))
abbrev lower := Rep.of (A.ρ.comp S.subtype)

def Above (c : cocycles₁ (upper q A S)) : Prop :=
  ∀ v r, ∃ a : A, ∀ g : S.comap q, r⁻¹ * g.val * r ∈ D v →
    c.val g = A.ρ (q g.val) a - a

def Below (b : cocycles₁ (lower A S)) : Prop :=
  ∀ v r, ∃ a : A, ∀ h : S, r⁻¹ * h.val * r ∈ (D v).map q →
    b.val h = A.ρ h.val a - a

/-! ### Step 1: Surjectivity and local constancy of `q.subgroupComap S` -/

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem subgroupComap_surjective (sur : Function.Surjective q) :
    Function.Surjective (q.subgroupComap S) := by
  intro ⟨h, hh⟩
  obtain ⟨g, rfl⟩ := sur h
  exact ⟨⟨g, hh⟩, rfl⟩

omit [IsTopologicalGroup Γ] in
private theorem subgroupComap_locallyConstant (op : IsLocallyConstant q) :
    IsLocallyConstant (q.subgroupComap S) := by
  intro U
  have hpre : (q.subgroupComap S) ⁻¹' U = Subtype.val ⁻¹' (q ⁻¹' (Subtype.val '' U)) := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
    constructor
    · intro hU
      exact ⟨q g, hg, hU, rfl⟩
    · rintro ⟨w, hw, hU, heq⟩
      have : q.subgroupComap S ⟨g, hg⟩ = ⟨w, hw⟩ := Subtype.ext heq.symm
      exact this ▸ hU
  rw [hpre]
  exact (op (Subtype.val '' U)).preimage continuous_subtype_val

omit [IsTopologicalGroup Γ] in
private theorem continuous_comp_subgroupComap {X : Type*} [TopologicalSpace X]
    (op : IsLocallyConstant q) (f : S → X) :
    Continuous (fun g : S.comap q => f (q.subgroupComap S g)) :=
  (IsLocallyConstant.comp (subgroupComap_locallyConstant q S op) f).continuous

/-! ### Step 2: Pullback of 1-cocycles and inflation map on `H1` -/

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private def pullbackCocycle (b : cocycles₁ (lower A S)) : cocycles₁ (upper q A S) :=
  ⟨fun g => b.val (q.subgroupComap S g), by
    rw [mem_cocycles₁_iff]
    intro g₁ g₂
    have hb := (mem_cocycles₁_iff b.val).mp b.property (q.subgroupComap S g₁) (q.subgroupComap S g₂)
    change b.val (q.subgroupComap S (g₁ * g₂)) =
      A.ρ (q g₁.val) (b.val (q.subgroupComap S g₂)) + b.val (q.subgroupComap S g₁)
    rw [map_mul]
    exact hb⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem pullbackCocycle_apply (b : cocycles₁ (lower A S)) (g : S.comap q) :
    (pullbackCocycle q A S b).val g = b.val (q.subgroupComap S g) := rfl

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private def resHom : Rep.res (q.subgroupComap S) (lower A S) ⟶ upper q A S :=
  Rep.ofHom ⟨LinearMap.id, fun _ => by ext _; rfl⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private def infMap : H1 (lower A S) →ₗ[ℤ] H1 (upper q A S) :=
  (groupCohomology.map (q.subgroupComap S) (resHom q A S) 1).hom

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem infMap_H1π (b : cocycles₁ (lower A S)) :
    infMap q A S (H1π (lower A S) b) = H1π (upper q A S) (pullbackCocycle q A S b) := by
  change (groupCohomology.map (q.subgroupComap S) (resHom q A S) 1) (H1π (lower A S) b) = _
  rw [H1π_comp_map_apply]
  apply congrArg (H1π (upper q A S))
  apply cocycles₁_ext
  intro g
  rfl

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem infMap_injective (sur : Function.Surjective q) :
    Function.Injective (infMap q A S) := by
  rw [injective_iff_map_eq_zero]
  intro x
  refine H1_induction_on x (fun b hx => ?_)
  rw [infMap_H1π, H1π_eq_zero_iff] at hx
  rw [H1π_eq_zero_iff]
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  funext h
  obtain ⟨g, rfl⟩ := subgroupComap_surjective q S sur h
  exact congrFun ha g

/-! ### Step 3: Equivalence of `Above` and `Below` for pulled-back cocycles -/

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem above_iff_below (sur : Function.Surjective q) (b : cocycles₁ (lower A S)) :
    Above q D A S (pullbackCocycle q A S b) ↔ Below q D A S b := by
  constructor
  · intro hab v rΔ
    obtain ⟨r, rfl⟩ := sur rΔ
    obtain ⟨a, ha⟩ := hab v r
    refine ⟨a, fun h hh => ?_⟩
    rw [Subgroup.mem_map] at hh
    obtain ⟨d, hd, hqd⟩ := hh
    have hq_rd : q (r * d * r⁻¹) = h.val := by
      rw [map_mul, map_mul, map_inv, hqd]
      group
    have hgS : r * d * r⁻¹ ∈ S.comap q := by
      change q (r * d * r⁻¹) ∈ S
      rw [hq_rd]
      exact h.property
    have hconj : r⁻¹ * (r * d * r⁻¹) * r ∈ D v := by
      have : r⁻¹ * (r * d * r⁻¹) * r = d := by group
      rwa [this]
    have hres := ha ⟨r * d * r⁻¹, hgS⟩ hconj
    have hsub : q.subgroupComap S ⟨r * d * r⁻¹, hgS⟩ = h := Subtype.ext hq_rd
    rw [pullbackCocycle_apply, hsub, hq_rd] at hres
    exact hres
  · intro hbel v r
    obtain ⟨a, ha⟩ := hbel v (q r)
    refine ⟨a, fun g hg => ?_⟩
    have hmap : (q r)⁻¹ * (q.subgroupComap S g).val * q r ∈ (D v).map q := by
      rw [Subgroup.mem_map]
      refine ⟨r⁻¹ * g.val * r, hg, ?_⟩
      simp only [map_mul, map_inv]
      rfl
    exact ha (q.subgroupComap S g) hmap

/-! ### Step 4: Vanishing on `q.ker` via density and continuity -/

omit [IsTopologicalGroup Γ] in
private theorem vanishes_on_ker [TopologicalSpace A] [T2Space A]
    (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : cocycles₁ (upper q A S)) (hc : Continuous (c.val : S.comap q → A))
    (hab : Above q D A S c) :
    ∀ g : S.comap q, q g.val = 1 → c.val g = 0 := by
  let U : Set Γ := {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v}
  let K : Set Γ := q ⁻¹' {1}
  have hK_open : IsOpen K := op {1}
  have hK_sub : K ⊆ (S.comap q : Set Γ) := by
    intro g hg
    change q g ∈ S
    have h1 : q g = 1 := hg
    rw [h1]
    exact S.one_mem
  let f : K → A := fun x => c.val ⟨x.val, hK_sub x.property⟩
  have hf_cont : Continuous f :=
    hc.comp (continuous_subtype_val.subtype_mk (fun x => hK_sub x.property))
  have hKU_dense : Dense {x : K | x.val ∈ U} := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨W', hW'_open, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨⟨x₀, hx₀K⟩, hx₀W'⟩ := hWne
    have hopen : IsOpen (K ∩ W') := hK_open.inter hW'_open
    have hne : (K ∩ W').Nonempty := ⟨x₀, hx₀K, hx₀W'⟩
    obtain ⟨y, ⟨hyK, hyW'⟩, hyU⟩ := dense_iff_inter_open.mp den (K ∩ W') hopen hne
    exact ⟨⟨y, hyK⟩, hyW', hyU⟩
  have hf_zero_on : ∀ x : K, x.val ∈ U → f x = 0 := by
    rintro ⟨g, hgK⟩ ⟨v, r, hrv⟩
    obtain ⟨a, ha⟩ := hab v r
    have h1 : q g = 1 := hgK
    have hres := ha ⟨g, hK_sub hgK⟩ hrv
    change f ⟨g, hgK⟩ = A.ρ (q g) a - a at hres
    rw [h1, map_one] at hres
    change f ⟨g, hgK⟩ = a - a at hres
    rwa [sub_self] at hres
  have hf_eq_zero : f = fun _ => (0 : A) := by
    apply Continuous.ext_on hKU_dense hf_cont continuous_const
    intro x hx
    exact hf_zero_on x hx
  intro g hg1
  exact congrFun hf_eq_zero ⟨g.val, hg1⟩

omit [IsTopologicalGroup Γ] in
private theorem factors_through_subgroupComap [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : cocycles₁ (upper q A S)) (hc : Continuous (c.val : S.comap q → A))
    (hab : Above q D A S c) :
    ∃! b : cocycles₁ (lower A S), Below q D A S b ∧
      (∀ g, c.val g = b.val (q.subgroupComap S g)) ∧
      infMap q A S (H1π (lower A S) b) = H1π (upper q A S) c := by
  have hker := vanishes_on_ker q D A S op den c hc hab
  have hinv : ∀ g₁ g₂ : S.comap q, q.subgroupComap S g₁ = q.subgroupComap S g₂ →
      c.val g₁ = c.val g₂ := by
    intro g₁ g₂ heq
    have hq_eq : q g₁.val = q g₂.val := congrArg Subtype.val heq
    have hcoc := (mem_cocycles₁_iff c.val).mp c.property g₁ (g₁⁻¹ * g₂)
    have hmul : g₁ * (g₁⁻¹ * g₂) = g₂ := mul_inv_cancel_left g₁ g₂
    rw [hmul] at hcoc
    have hk1 : q (g₁⁻¹ * g₂).val = 1 := by
      change q (g₁.val⁻¹ * g₂.val) = 1
      rw [map_mul, map_inv, hq_eq, inv_mul_cancel]
    have h0 : c.val (g₁⁻¹ * g₂) = 0 := hker (g₁⁻¹ * g₂) hk1
    rw [h0, map_zero, zero_add] at hcoc
    exact hcoc.symm
  have hsurj := subgroupComap_surjective q S sur
  let bfun : S → A := fun h => c.val (Classical.choose (hsurj h))
  have hbfun : ∀ g : S.comap q, c.val g = bfun (q.subgroupComap S g) := by
    intro g
    apply hinv
    exact (Classical.choose_spec (hsurj (q.subgroupComap S g))).symm
  have hb_coc : bfun ∈ cocycles₁ (lower A S) := by
    rw [mem_cocycles₁_iff]
    intro h₁ h₂
    obtain ⟨g₁, rfl⟩ := hsurj h₁
    obtain ⟨g₂, rfl⟩ := hsurj h₂
    rw [← map_mul, ← hbfun (g₁ * g₂), ← hbfun g₁, ← hbfun g₂]
    exact (mem_cocycles₁_iff c.val).mp c.property g₁ g₂
  let b : cocycles₁ (lower A S) := ⟨bfun, hb_coc⟩
  have hcpull : pullbackCocycle q A S b = c := by
    ext g
    exact (hbfun g).symm
  have hbel : Below q D A S b :=
    (above_iff_below q D A S sur b).mp (hcpull.symm ▸ hab)
  refine ⟨b, ⟨hbel, hbfun, by rw [infMap_H1π, hcpull]⟩, ?_⟩
  rintro b' ⟨_, hb'eq, _⟩
  ext h
  obtain ⟨g, rfl⟩ := hsurj h
  exact (hb'eq g).symm.trans (hbfun g)

/-! ### Step 5: Main theorems -/

theorem descent [Finite Δ] [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v}) :
    ∃ F : H1 (lower A S) →ₗ[ℤ] H1 (upper q A S), Function.Injective F ∧
      (∀ b : cocycles₁ (lower A S), ∃ c : cocycles₁ (upper q A S),
        (∀ g, c.val g = b.val (q.subgroupComap S g)) ∧ Continuous (c.val : S.comap q → A) ∧
        F (H1π _ b) = H1π _ c ∧ (Above q D A S c ↔ Below q D A S b)) ∧
      ∀ c : cocycles₁ (upper q A S), Continuous (c.val : S.comap q → A) →
        Above q D A S c → Set.Finite (Set.range c.val) ∧
          ∃! b : cocycles₁ (lower A S), Below q D A S b ∧
            (∀ g, c.val g = b.val (q.subgroupComap S g)) ∧ F (H1π _ b) = H1π _ c := by
  have _ : IsTopologicalGroup Γ := inferInstance
  refine ⟨infMap q A S, infMap_injective q A S sur, ?_, ?_⟩
  · intro b
    refine ⟨pullbackCocycle q A S b, fun _ => rfl,
      continuous_comp_subgroupComap q S op b.val,
      infMap_H1π q A S b, above_iff_below q D A S sur b⟩
  · intro c hc hab
    obtain ⟨b, ⟨hbel, hbeq, hF⟩, hb_uniq⟩ :=
      factors_through_subgroupComap q D A S sur op den c hc hab
    refine ⟨?_, ⟨b, ⟨hbel, hbeq, hF⟩, hb_uniq⟩⟩
    have hsub : Set.range c.val ⊆ Set.range b.val := by
      rintro y ⟨g, rfl⟩
      exact ⟨q.subgroupComap S g, (hbeq g).symm⟩
    exact (Set.finite_range b.val).subset hsub

theorem fixedField [Finite Δ] [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (v : V) (c : cocycles₁ (upper q A ((D v).map q)))
    (hc : Continuous (c.val : ((D v).map q).comap q → A))
    (loc : Above q D A ((D v).map q) c) :
    ∀ a : A, (∀ g : ((D v).map q).comap q, g.val ∈ D v →
      c.val g = A.ρ (q g.val) a - a) →
      (∀ g, c.val g = A.ρ (q g.val) a - a) ∧ H1π _ c = 0 := by
  have _ : True := (fun (_ : Finite Δ) (_ : IsTopologicalGroup Γ) => trivial)
    inferInstance inferInstance
  obtain ⟨b, ⟨_, hbeq, _⟩, _⟩ :=
    factors_through_subgroupComap q D A ((D v).map q) sur op den c hc loc
  intro a ha
  have hall : ∀ g : ((D v).map q).comap q, c.val g = A.ρ (q g.val) a - a := by
    intro g
    have hqg : q g.val ∈ (D v).map q := g.property
    rw [Subgroup.mem_map] at hqg
    obtain ⟨d, hd, hqd⟩ := hqg
    have hd_mem : d ∈ ((D v).map q).comap q := by
      change q d ∈ (D v).map q
      exact Subgroup.mem_map_of_mem q hd
    have hsub : q.subgroupComap ((D v).map q) ⟨d, hd_mem⟩ = q.subgroupComap ((D v).map q) g :=
      Subtype.ext hqd
    rw [hbeq g, ← hsub, ← hbeq ⟨d, hd_mem⟩, ha ⟨d, hd_mem⟩ hd, hqd]
  refine ⟨hall, ?_⟩
  rw [H1π_eq_zero_iff]
  exact ⟨a, funext (fun g => (hall g).symm)⟩

end Liuxiv.DecompositionKernelInflation
end
