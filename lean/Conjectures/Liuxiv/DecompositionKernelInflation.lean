import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace Liuxiv.DecompositionKernelInflation
open groupCohomology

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

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem local_iff (sur : Function.Surjective q)
    (b : cocycles₁ (lower A S)) (c : cocycles₁ (upper q A S))
    (he : ∀ g, c.val g = b.val (q.subgroupComap S g)) :
    Above q D A S c ↔ Below q D A S b := by
  constructor
  · intro hc v r
    obtain ⟨s,rfl⟩ := sur r
    obtain ⟨a,ha⟩ := hc v s
    refine ⟨a, ?_⟩
    rintro h ⟨x,hx,hex⟩
    have ht : q (s * x * s⁻¹) = h.val := by
      rw [map_mul,map_mul,map_inv,hex,← mul_assoc (q s),mul_inv_cancel_left,mul_inv_cancel_right]
    let g : S.comap q := ⟨s * x * s⁻¹, show q _ ∈ S from ht.symm ▸ h.property⟩
    have hg : s⁻¹ * g.val * s ∈ D v := by
      change s⁻¹ * (s * x * s⁻¹) * s ∈ _
      rwa [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
    have e : q.subgroupComap S g = h := Subtype.ext ht
    have hh := ha g hg
    rw [he,e,show q g.val = h.val from ht] at hh
    exact hh
  · intro hb v r
    obtain ⟨a,ha⟩ := hb v (q r)
    refine ⟨a, fun g hg => (he g).trans (ha _ ?_)⟩
    exact ⟨_,hg,by rw [map_mul,map_mul,map_inv]; rfl⟩

omit [IsTopologicalGroup Γ] in
private theorem kernel_zero [TopologicalSpace A] [T2Space A] (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : cocycles₁ (upper q A S)) (hc : Continuous (c.val : S.comap q → A))
    (hl : Above q D A S c) (g : S.comap q) (hg : q g.val = 1) : c.val g = 0 := by
  by_contra hn
  have ho : IsOpen {x : S.comap q | c.val x ≠ 0} :=
    (isClosed_eq hc (continuous_const (y := (0 : A)))).isOpen_compl
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp ho
  have hu : g.val ∈ U := show g ∈ Subtype.val ⁻¹' U by rw [he]; exact hn
  obtain ⟨x,⟨v,r,hr⟩,hx,hk⟩ := den.exists_mem_open (hU.inter (op.isOpen_fiber 1)) ⟨g.val,hu,hg⟩
  change q x = 1 at hk
  let y : S.comap q := ⟨x, show q x ∈ S by rw [hk]; exact S.one_mem⟩
  have hne : c.val y ≠ 0 := by
    change y ∈ {z : S.comap q | c.val z ≠ 0}
    rw [← he]
    exact hx
  obtain ⟨a,ha⟩ := hl v r
  apply hne
  rw [ha y hr,show q y.val = 1 from hk, map_one, one_apply_eq_self, sub_self]

omit [IsTopologicalGroup Γ] in
private theorem descend_rep [TopologicalSpace A] [T2Space A] (sur : Function.Surjective q)
    (op : IsLocallyConstant q) (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : cocycles₁ (upper q A S)) (hc : Continuous (c.val : S.comap q → A))
    (hl : Above q D A S c) :
    ∃ b : cocycles₁ (lower A S), ∀ g, c.val g = b.val (q.subgroupComap S g) := by
  let p := q.subgroupComap S
  have hf (x y : S.comap q) (he : p x = p y) : c.val x = c.val y := by
    have hxy : q x.val = q y.val := congrArg Subtype.val he
    have hz := kernel_zero q D A S op den c hc hl (y⁻¹ * x) (by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,hxy,inv_mul_cancel])
    have heq := (mem_cocycles₁_iff _).mp c.property y (y⁻¹*x)
    rwa [mul_inv_cancel_left,hz,map_zero,zero_add] at heq
  choose s hs using (q.subgroupComap_surjective S sur)
  let b : S → A := fun z => c.val (s z)
  have hb (x) : c.val x = b (p x) := hf _ _ (hs _).symm
  refine ⟨⟨b,(mem_cocycles₁_iff _).mpr ?_⟩, hb⟩
  intro x y
  obtain ⟨g,rfl⟩ := q.subgroupComap_surjective S sur x
  obtain ⟨t,rfl⟩ := q.subgroupComap_surjective S sur y
  change b (p g * p t) = A.ρ (q g.val) (b (p t)) + b (p g)
  rw [← map_mul,← hb,← hb,← hb]
  exact (mem_cocycles₁_iff _).mp c.property g t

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
  have _top := (inferInstance : IsTopologicalGroup Γ)
  let p := q.subgroupComap S
  let φ : Quiver.Hom (Rep.res p (lower A S)) (upper q A S) := CategoryTheory.CategoryStruct.id _
  let F : H1 (lower A S) →ₗ[ℤ] H1 (upper q A S) := (groupCohomology.map p φ 1).hom
  let pull := fun b : cocycles₁ (lower A S) => mapCocycles₁ p φ b
  have hp (b : cocycles₁ (lower A S)) (g) : (pull b).val g = b.val (p g) := rfl
  have hF (b : cocycles₁ (lower A S)) : F (H1π _ b) = H1π _ (pull b) :=
    H1π_comp_map_apply p φ b
  have hsur : Function.Surjective p := q.subgroupComap_surjective S sur
  refine ⟨F, ?_, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z
    refine H1_induction_on z (fun b hb => ?_)
    rw [hF,H1π_eq_zero_iff] at hb
    obtain ⟨a,ha⟩ := hb
    apply (H1π_eq_zero_iff b).mpr
    refine ⟨a, ?_⟩
    funext x
    obtain ⟨g,rfl⟩ := hsur x
    exact congrFun ha g
  · intro b
    refine ⟨pull b,hp b,?_,hF b,local_iff q D A S sur _ _ (hp b)⟩
    have hl : IsLocallyConstant p := by
      intro T
      have he : p ⁻¹' T = (fun g : S.comap q => q g.val) ⁻¹' (Subtype.val '' T) := by
        ext g
        exact ⟨fun h => ⟨p g,h,rfl⟩, by rintro ⟨x,hx,he⟩; change p g ∈ T; rwa [← show x = p g from Subtype.ext he]⟩
      rw [he]
      exact (op.comp_continuous continuous_subtype_val) _
    exact (hl.comp (b.val : S → A)).continuous
  · intro c hc hl
    obtain ⟨b,hb⟩ := descend_rep q D A S sur op den c hc hl
    have he : pull b = c := Subtype.ext (funext fun g => (hb g).symm)
    refine ⟨(Set.finite_range b.val).subset ?_, b,
      ⟨(local_iff q D A S sur b c hb).mp hl,hb,by rw [hF,he]⟩,?_⟩
    · rintro _ ⟨g,rfl⟩
      exact ⟨_,(hb g).symm⟩
    · rintro b' ⟨_,hb',_⟩
      apply Subtype.ext
      funext x
      obtain ⟨g,rfl⟩ := hsur x
      exact (hb' g).symm.trans (hb g)

theorem fixedField [Finite Δ] [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (v : V) (c : cocycles₁ (upper q A ((D v).map q)))
    (hc : Continuous (c.val : ((D v).map q).comap q → A))
    (loc : Above q D A ((D v).map q) c) :
    ∀ a : A, (∀ g : ((D v).map q).comap q, g.val ∈ D v →
      c.val g = A.ρ (q g.val) a - a) →
      (∀ g, c.val g = A.ρ (q g.val) a - a) ∧ H1π _ c = 0 := by
  obtain ⟨_,_,_,hd⟩ := descent q D A ((D v).map q) sur op den
  obtain ⟨b,⟨_,hb,_⟩,_⟩ := (hd c hc loc).2
  intro a ha
  have he (g : ((D v).map q).comap q) : c.val g = A.ρ (q g.val) a - a := by
    obtain ⟨x,hx,hq⟩ := g.property
    let t : ((D v).map q).comap q := ⟨x,⟨x,hx,rfl⟩⟩
    have ht : q.subgroupComap ((D v).map q) g = q.subgroupComap ((D v).map q) t :=
      Subtype.ext hq.symm
    rw [hb g,ht,← hb t,ha t hx,show q t.val = q g.val from hq]
  exact ⟨he,(H1π_eq_zero_iff c).mpr ⟨a,funext fun g => (he g).symm⟩⟩

end Liuxiv.DecompositionKernelInflation
