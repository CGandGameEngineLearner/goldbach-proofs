import Mathlib

/-!
# Fixed sections of normalized parabolic induction

Right translation acts on functions with the left transformation law. The
extension of a fixed vector by zero uses only the double coset of the
identity. The Iwasawa hypothesis is needed for the other inverse law.

This is the algebraic evaluation step in Liu, version 2, Lemma 2.3(1),(3).
The scalar on a section is the positive half power of the modulus character.
-/

universe u v w z

namespace Liuxiv.ParabolicInductionSection

variable {k : Type u} {G : Type v} {M : Type w} {V : Type z}
  [CommRing k] [Group G] [Group M] [AddCommGroup V] [Module k V]

section Sections

variable {P : Subgroup G} (prM : P →* M) (δhalf : P →* kˣ)
  (τ : M →* Module.End k V)

/-- Sections transforming by the normalized action on the left. -/
def parabolicInd : Submodule k (G → V) where
  carrier := {f | ∀ (p : P) (g : G), f (p.1 * g) = (δhalf p : k) • τ (prM p) (f g)}
  zero_mem' := by
    intro p g
    simp
  add_mem' := by
    intro f g hf hg p x
    simp only [Pi.add_apply,hf p x,hg p x,map_add,smul_add]
  smul_mem' := by
    intro a f hf p x
    simp only [Pi.smul_apply,hf p x,map_smul]
    exact smul_comm _ _ _

/-- Right translation is a left action, even when neither subgroup is normal. -/
def rightAction : G →* Module.End k (parabolicInd prM δhalf τ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (x * g), fun p x => by
        simp only [mul_assoc,f.property p (x * g)]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_assoc x g h).symm

@[simp] theorem rightAction_apply (g : G) (s : parabolicInd prM δhalf τ) (x : G) :
    (rightAction prM δhalf τ g s).val x = s.val (x * g) := rfl

variable (J₀ : Subgroup G)

/-- Sections invariant under right translation by the specified level. -/
def rightFixed : Submodule k (parabolicInd prM δhalf τ) where
  carrier := {f | ∀ j ∈ J₀, rightAction prM δhalf τ j f = f}
  zero_mem' := fun j _ => map_zero _
  add_mem' := fun hf hg j hj => by rw [map_add,hf j hj,hg j hj]
  smul_mem' := fun _ _ hf j hj => by rw [map_smul,hf j hj]

theorem mem_rightFixed_iff_rightAction (f : parabolicInd prM δhalf τ) :
    f ∈ rightFixed prM δhalf τ J₀ ↔ ∀ j ∈ J₀, rightAction prM δhalf τ j f = f :=
  Iff.rfl

/-- Invariants under the image in the Levi group of the intersection with the level. -/
def leviFixed : Submodule k V where
  carrier := {v | ∀ p : P, p.1 ∈ J₀ → τ (prM p) v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun ha hb p hp => by rw [map_add,ha p hp,hb p hp]
  smul_mem' := fun _ _ ha p hp => by rw [map_smul,ha p hp]

theorem rightFixed_apply (s : rightFixed prM δhalf τ J₀) (g : G) {j : G} (hj : j ∈ J₀) :
    s.1.1 (g * j) = s.1.1 g :=
  congrArg (fun f : parabolicInd prM δhalf τ => f.1 g) (s.property j hj)

/-- The full transformation law with a level element on the right. -/
theorem rightFixed_apply_mul (s : rightFixed prM δhalf τ J₀) (p : P) (g : G)
    {j : G} (hj : j ∈ J₀) :
    s.1.1 (p.1 * g * j) = (δhalf p : k) • τ (prM p) (s.1.1 g) := by
  rw [rightFixed_apply prM δhalf τ J₀ s _ hj,s.val.property p g]

private theorem on_support (s : rightFixed prM δhalf τ J₀) (p : P)
    {j : G} (hj : j ∈ J₀) :
    s.1.1 (p.1 * j) = (δhalf p : k) • τ (prM p) (s.1.1 1) := by
  simpa only [mul_one] using rightFixed_apply_mul prM δhalf τ J₀ s p 1 hj

theorem eq_on_support_of_evalOne_eq (s₁ s₂ : rightFixed prM δhalf τ J₀)
    (h1 : s₁.1.1 1 = s₂.1.1 1) (p : P) {j : G} (hj : j ∈ J₀) :
    s₁.1.1 (p.1 * j) = s₂.1.1 (p.1 * j) := by
  rw [on_support _ _ _ _ s₁ p hj,on_support _ _ _ _ s₂ p hj,h1]

/-- Evaluation lands in the Levi invariants since the half modulus is trivial
on the intersection. -/
def evalOne (hδ : ∀ p : P, p.1 ∈ J₀ → δhalf p = 1) :
    rightFixed prM δhalf τ J₀ →ₗ[k] leviFixed prM τ J₀ where
  toFun s := ⟨s.1.1 1,fun p hp => by
    have t := s.1.property p 1
    have u := rightFixed_apply prM δhalf τ J₀ s 1 hp
    rw [one_mul] at u
    rw [mul_one,hδ p hp,Units.val_one,one_smul] at t
    exact t.symm.trans u⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- A representative in the double coset, or zero if none exists. -/
private noncomputable def value (v : leviFixed prM τ J₀) (g : G) : V := by
  classical
  exact if e : ∃ p : P, p.1⁻¹ * g ∈ J₀ then
    (δhalf e.choose : k) • τ (prM e.choose) v.1 else 0

private theorem value_off (v : leviFixed prM τ J₀) {g : G}
    (hnone : ∀ p : P, p.1⁻¹ * g ∉ J₀) : value prM δhalf τ J₀ v g = 0 := by
  unfold value
  exact dite_eq_right (not_exists.mpr hnone)

/-- A product of two normalized actions. -/
private theorem transform_mul (p q : P) (x : V) :
    (δhalf (p*q) : k) • τ (prM (p*q)) x =
    (δhalf p : k) • τ (prM p) ((δhalf q : k) • τ (prM q) x) := by
  simp only [map_mul,Units.val_mul,mul_apply_eq_comp,map_smul,mul_smul]

variable (hδ : ∀ p : P, p.1 ∈ J₀ → δhalf p = 1)
include hδ in
private theorem value_mul (v : leviFixed prM τ J₀) (p : P) {j : G} (hj : j ∈ J₀) :
    value prM δhalf τ J₀ v (p.1 * j) = (δhalf p : k) • τ (prM p) v.1 := by
  have e : ∃ q : P, q.1⁻¹ * (p.1 * j) ∈ J₀ :=
    ⟨p,by rwa [inv_mul_cancel_left]⟩
  unfold value
  rw [dite_eq_left e]
  let q := e.choose
  have mem : (q⁻¹ * p).1 ∈ J₀ := by
    change q.1⁻¹ * p.1 ∈ J₀
    have h : q.1⁻¹ * (p.1 * j) ∈ J₀ := e.choose_spec
    have u := J₀.mul_mem h (J₀.inv_mem hj)
    rwa [← mul_assoc,mul_inv_cancel_right] at u
  have t := transform_mul prM δhalf τ q (q⁻¹ * p) v.1
  rw [mul_inv_cancel_left,hδ _ mem,v.property _ mem,Units.val_one,one_smul] at t
  exact t.symm

include hδ in
private theorem value_left (v : leviFixed prM τ J₀) (p : P) (g : G) :
    value prM δhalf τ J₀ v (p.1 * g) =
    (δhalf p : k) • τ (prM p) (value prM δhalf τ J₀ v g) := by
  by_cases e : ∃ q : P, q.1⁻¹ * g ∈ J₀
  · obtain ⟨q,hq⟩ := e
    have a := value_mul prM δhalf τ J₀ hδ v (p*q) hq
    have b := value_mul prM δhalf τ J₀ hδ v q hq
    rw [Subgroup.coe_mul,mul_assoc,mul_inv_cancel_left,transform_mul] at a
    rw [mul_inv_cancel_left] at b
    rw [a,b]
  have off : ∀ q : P, q.1⁻¹ * (p.1 * g) ∉ J₀ := by
    intro q t
    apply e
    exact ⟨p⁻¹ * q,by simpa only [Subgroup.coe_mul,Subgroup.coe_inv,
      mul_inv_rev,inv_inv,mul_assoc] using t⟩
  rw [value_off _ _ _ _ _ off,value_off _ _ _ _ _ (not_exists.mp e),map_zero,smul_zero]

include hδ in
private theorem value_right (v : leviFixed prM τ J₀) (g : G) {j : G} (hj : j ∈ J₀) :
    value prM δhalf τ J₀ v (g*j) = value prM δhalf τ J₀ v g := by
  by_cases e : ∃ q : P, q.1⁻¹ * g ∈ J₀
  · obtain ⟨q,hq⟩ := e
    have a := value_mul prM δhalf τ J₀ hδ v q (J₀.mul_mem hq hj)
    have b := value_mul prM δhalf τ J₀ hδ v q hq
    rw [← mul_assoc,mul_inv_cancel_left] at a
    rw [mul_inv_cancel_left] at b
    exact a.trans b.symm
  have off : ∀ q : P, q.1⁻¹ * (g * j) ∉ J₀ := by
    intro q t
    apply e
    have m := J₀.mul_mem t (J₀.inv_mem hj)
    rw [← mul_assoc,mul_inv_cancel_right] at m
    exact ⟨q,m⟩
  rw [value_off _ _ _ _ _ off,value_off _ _ _ _ _ (not_exists.mp e)]

/-- Extend the prescribed values on the identity double coset by zero. -/
noncomputable def supportedSection (hδ : ∀ p : P, p.1 ∈ J₀ → δhalf p = 1) :
    leviFixed prM τ J₀ →ₗ[k] rightFixed prM δhalf τ J₀ where
  toFun v := ⟨⟨value prM δhalf τ J₀ v,value_left prM δhalf τ J₀ hδ v⟩,
    fun _ hj => Subtype.ext (funext fun g => value_right prM δhalf τ J₀ hδ v g hj)⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change value prM δhalf τ J₀ (v+w) g =
      value prM δhalf τ J₀ v g + value prM δhalf τ J₀ w g
    unfold value
    split <;> simp [smul_add]
  map_smul' a v := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change value prM δhalf τ J₀ (a • v) g = a • value prM δhalf τ J₀ v g
    unfold value
    split
    · simp only [Submodule.coe_smul_of_tower,map_smul]
      exact smul_comm _ _ _
    · rw [smul_zero]

theorem supportedSection_apply_mul (v : leviFixed prM τ J₀) (p : P) {j : G} (hj : j ∈ J₀) :
    (supportedSection prM δhalf τ J₀ hδ v).1.1 (p.1 * j) =
      (δhalf p : k) • τ (prM p) v.1 :=
  value_mul prM δhalf τ J₀ hδ v p hj

theorem supportedSection_apply_off (v : leviFixed prM τ J₀) {g : G}
    (hnone : ∀ p : P, p.1⁻¹ * g ∉ J₀) :
    (supportedSection prM δhalf τ J₀ hδ v).1.1 g = 0 :=
  value_off prM δhalf τ J₀ v hnone

@[simp] theorem evalOne_supportedSection (v : leviFixed prM τ J₀) :
    evalOne prM δhalf τ J₀ hδ (supportedSection prM δhalf τ J₀ hδ v) = v := by
  apply Subtype.ext
  change (supportedSection prM δhalf τ J₀ hδ v).1.1 1 = v.1
  simpa using supportedSection_apply_mul prM δhalf τ J₀ hδ v 1 J₀.one_mem

theorem supportedSection_injective :
    Function.Injective (supportedSection prM δhalf τ J₀ hδ) :=
  Function.LeftInverse.injective (evalOne_supportedSection prM δhalf τ J₀ hδ)

/-- When one double coset exhausts the group, evaluation is an equivalence. -/
noncomputable def iwasawaEvalEquiv (K : Subgroup G)
    (hδ : ∀ p : P, p.1 ∈ K → δhalf p = 1)
    (hIwasawa : ∀ g : G, ∃ (p : P) (u : G), u ∈ K ∧ g = p.1 * u) :
    rightFixed prM δhalf τ K ≃ₗ[k] leviFixed prM τ K where
  __ := evalOne prM δhalf τ K hδ
  invFun := supportedSection prM δhalf τ K hδ
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨p,u,hu,rfl⟩ := hIwasawa g
    exact eq_on_support_of_evalOne_eq prM δhalf τ K _ s
      (congrArg Subtype.val (evalOne_supportedSection prM δhalf τ K hδ
        (evalOne prM δhalf τ K hδ s))) p hu
  right_inv := evalOne_supportedSection prM δhalf τ K hδ

end Sections

section Projection

variable {P M_G N : Subgroup G}

private theorem hasFactor (hprod : ∀ p ∈ P, ∃ x ∈ M_G, ∃ n ∈ N, p = x * n) (p : P) :
    ∃ x : M_G, x.1⁻¹ * p.1 ∈ N := by
  obtain ⟨x,hx,n,hn,e⟩ := hprod p p.property
  refine ⟨⟨x,hx⟩,?_⟩
  change x⁻¹ * p.1 ∈ N
  rwa [e,inv_mul_cancel_left]

private theorem uniqueFactor (hdisj : M_G ⊓ N = ⊥) {p : G} {x y : M_G}
    (hx : x.1⁻¹ * p ∈ N) (hy : y.1⁻¹ * p ∈ N) : x = y := by
  have m : x.1⁻¹ * y.1 ∈ M_G ⊓ N := by
    refine ⟨M_G.mul_mem (M_G.inv_mem x.property) y.property,?_⟩
    have h := N.mul_mem hx (N.inv_mem hy)
    rwa [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at h
  rw [hdisj,Subgroup.mem_bot] at m
  exact Subtype.ext (inv_mul_eq_one.mp m)

/-- The factor in the Levi subgroup is multiplicative. Only normalization of
the second subgroup by the first is used to rearrange the product. -/
noncomputable def leviProjOfDecomp (hdisj : M_G ⊓ N = ⊥)
    (hnorm : ∀ x ∈ M_G, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hprod : ∀ p ∈ P, ∃ x ∈ M_G, ∃ n ∈ N, p = x * n) : P →* M_G where
  toFun p := (hasFactor hprod p).choose
  map_one' := uniqueFactor hdisj (hasFactor hprod 1).choose_spec (by simp)
  map_mul' p q := by
    apply uniqueFactor hdisj (hasFactor hprod (p*q)).choose_spec
    let x := (hasFactor hprod p).choose
    let y := (hasFactor hprod q).choose
    have h := hnorm _ (M_G.inv_mem y.property) _ (hasFactor hprod p).choose_spec
    rw [inv_inv] at h
    have m := N.mul_mem h (hasFactor hprod q).choose_spec
    change (x.1 * y.1)⁻¹ * (p.1 * q.1) ∈ N
    change y.1⁻¹ * (x.1⁻¹ * p.1) * y.1 * (y.1⁻¹ * q.1) ∈ N at m
    rw [mul_assoc (_ * _) y.1, mul_inv_cancel_left] at m
    simpa only [mul_inv_rev,mul_assoc] using m

variable (hMP : M_G ≤ P) (hNP : N ≤ P) (hdisj : M_G ⊓ N = ⊥)
  (hnorm : ∀ x ∈ M_G, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
  (hprod : ∀ p ∈ P, ∃ x ∈ M_G, ∃ n ∈ N, p = x * n)

theorem leviProjOfDecomp_mul (x : M_G) (n : N) :
    leviProjOfDecomp hdisj hnorm hprod
      ⟨x.1 * n.1, P.mul_mem (hMP x.2) (hNP n.2)⟩ = x := by
  apply uniqueFactor hdisj (hasFactor hprod
    ⟨x.1 * n.1, P.mul_mem (hMP x.2) (hNP n.2)⟩).choose_spec
  change x.1⁻¹ * (x.1 * n.1) ∈ N
  rw [inv_mul_cancel_left]
  exact n.property

variable (δM : M_G →* kˣ) (τ : M_G →* Module.End k V) (J₀ : Subgroup G)
  (hδ : ∀ p : P, p.1 ∈ J₀ → δM (leviProjOfDecomp hdisj hnorm hprod p) = 1)

include hMP hNP in
theorem supportedSection_apply_levi_unip_level
    (v : leviFixed (leviProjOfDecomp hdisj hnorm hprod) τ J₀)
    (x : M_G) (n : N) {j : G} (hj : j ∈ J₀) :
    (supportedSection (leviProjOfDecomp hdisj hnorm hprod)
      (δM.comp (leviProjOfDecomp hdisj hnorm hprod)) τ J₀ hδ v).1.1 (x.1 * n.1 * j) =
      (δM x : k) • τ x v.1 := by
  have e := supportedSection_apply_mul (leviProjOfDecomp hdisj hnorm hprod)
    (δM.comp (leviProjOfDecomp hdisj hnorm hprod)) τ J₀ hδ v
    ⟨x.1 * n.1, P.mul_mem (hMP x.2) (hNP n.2)⟩ hj
  rw [MonoidHom.comp_apply,leviProjOfDecomp_mul hMP hNP] at e
  exact e

include hMP hNP in
/-- The unipotent-first convention of Lemma 2.3(3), at any argument. -/
theorem rightFixed_apply_unip_levi_mul_level
    (s : rightFixed (leviProjOfDecomp hdisj hnorm hprod)
      (δM.comp (leviProjOfDecomp hdisj hnorm hprod)) τ J₀)
    (n : N) (x : M_G) (g : G) {j : G} (hj : j ∈ J₀) :
    s.1.1 (n.1 * x.1 * g * j) = (δM x : k) • τ x (s.1.1 g) := by
  have u := hnorm _ (M_G.inv_mem x.property) _ n.property
  rw [inv_inv] at u
  let y : N := ⟨x.1⁻¹ * n.1 * x.1,u⟩
  have e := rightFixed_apply_mul (leviProjOfDecomp hdisj hnorm hprod)
    (δM.comp (leviProjOfDecomp hdisj hnorm hprod)) τ J₀ s
    ⟨x.1 * y.1,P.mul_mem (hMP x.2) (hNP y.2)⟩ g hj
  rw [MonoidHom.comp_apply,leviProjOfDecomp_mul hMP hNP] at e
  have same : n.1 * x.1 = x.1 * y.1 := by
    change n.1 * x.1 = x.1 * (x.1⁻¹ * n.1 * x.1)
    rw [←mul_assoc,mul_inv_cancel_left]
  rw [same]
  exact e

end Projection
end Liuxiv.ParabolicInductionSection
