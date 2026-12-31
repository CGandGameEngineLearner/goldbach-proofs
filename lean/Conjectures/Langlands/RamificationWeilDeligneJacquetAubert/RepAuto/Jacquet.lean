import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.Smooth
import Mathlib.RepresentationTheory.Coinvariants

/-!
# Normalized Jacquet modules

A splitting is given by a subgroup inclusion and a retraction. Its kernel
is the normal subgroup N. The action on coinvariants is the restriction of
Mathlib's descended P-action. Twisting it by the inverse character puts the
positive character on inflation in the Hom equivalence.
-/

noncomputable section

namespace LFInfra.RepAuto

open Representation

variable {G R V V' W W' : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- Split subgroup with Levi M and normal radical the kernel of the projection. -/
structure Parabolic (P M : Subgroup G) where
  le : M ≤ P
  proj : P →* M
  retraction : ∀ m : M, proj (Subgroup.inclusion le m) = m

namespace Parabolic

variable {P M : Subgroup G} (D : Parabolic P M) (η : P →* Rˣ)
  (ρ : Representation R G V) (σ : Representation R M W)

abbrev incl : M →* P := Subgroup.inclusion D.le

@[simp]
theorem proj_incl (m : M) : D.proj (D.incl m) = m := D.retraction m

theorem radical_part (p : P) : p * (D.incl (D.proj p))⁻¹ ∈ D.proj.ker := by
  simp only [MonoidHom.mem_ker, map_mul, map_inv, proj_incl, mul_inv_cancel]

theorem factor_character (hη : D.proj.ker ≤ η.ker) (p : P) :
    η p = η (D.incl (D.proj p)) := by
  have h := MonoidHom.mem_ker.mp (hη (D.radical_part p))
  rwa [map_mul, map_inv, mul_inv_eq_one] at h

/-- Restriction to N inside P. -/
abbrev radicalRep : Representation R D.proj.ker V :=
  (ρ.comp P.subtype).comp D.proj.ker.subtype

/-- The underlying Jacquet module, before inserting the character. -/
abbrev coin := Coinvariants (D.radicalRep ρ)

/-- Projection onto N-coinvariants. -/
abbrev project : V →ₗ[R] D.coin ρ := Coinvariants.mk (D.radicalRep ρ)

theorem project_radical (n : D.proj.ker) (v : V) :
    D.project ρ (ρ (n.val : G) v) = D.project ρ v :=
  Coinvariants.mk_self_apply (D.radicalRep ρ) n v

/-- The action of P on coinvariants factors through M. -/
theorem project_factor (p : P) (v : V) :
    D.project ρ (ρ (p : G) v) = D.project ρ (ρ (D.proj p : G) v) := by
  have h := D.project_radical ρ ⟨_, D.radical_part p⟩ (ρ (D.proj p : G) v)
  change D.project ρ (ρ ((p : G) * (D.proj p : G)⁻¹) (ρ (D.proj p : G) v)) = _ at h
  rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right] at h

/-- The descended Levi representation. -/
def levi : Representation R M (D.coin ρ) :=
  (toCoinvariants (ρ.comp P.subtype) D.proj.ker).comp D.incl

@[simp]
theorem levi_project (m : M) (v : V) :
    D.levi ρ m (D.project ρ v) = D.project ρ (ρ (m : G) v) := rfl

/-- Normalized Jacquet representation, twisted by the inverse half-modulus. -/
def jacquet : Representation R M (D.coin ρ) := twist (η.comp D.incl)⁻¹ (D.levi ρ)

@[simp]
theorem jacquet_project (m : M) (v : V) :
    D.jacquet η ρ m (D.project ρ v) =
      (↑(η (D.incl m))⁻¹ : R) • D.project ρ (ρ (m : G) v) := rfl

/-- The inducing action on a Levi module. -/
def inflate : Representation R P W := twist η (σ.comp D.proj)

@[simp]
theorem inflate_apply (p : P) (w : W) :
    D.inflate η σ p w = (η p : R) • σ (D.proj p) w := rfl

theorem inflate_radical (hη : D.proj.ker ≤ η.ker) (n : D.proj.ker) (w : W) :
    D.inflate η σ n.val w = w := by
  rw [inflate_apply, MonoidHom.mem_ker.mp (hη n.property), MonoidHom.mem_ker.mp n.property,
    map_one, Units.val_one, one_smul]
  rfl

/-- Descend a P-intertwiner by the universal property of coinvariants. -/
def descend (hη : D.proj.ker ≤ η.ker)
    (f : IntertwiningMap (ρ.comp P.subtype) (D.inflate η σ)) :
    IntertwiningMap (D.jacquet η ρ) σ where
  toLinearMap := Coinvariants.lift (D.radicalRep ρ) f.toLinearMap fun n =>
    LinearMap.ext fun v => (f.isIntertwining _ _ n.val v).trans (D.inflate_radical η σ hη n _)
  isIntertwining' m := by
    apply Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply]
    rw [D.jacquet_project η ρ m v, map_smul]
    simp only [project, Coinvariants.lift_mk, IntertwiningMap.coe_toLinearMap]
    change (↑(η (D.incl m))⁻¹ : R) • f ((ρ.comp P.subtype) (D.incl m) v) = _
    rw [f.isIntertwining, inflate_apply, proj_incl, smul_smul, Units.inv_mul, one_smul]

@[simp]
theorem descend_project (hη : D.proj.ker ≤ η.ker)
    (f : IntertwiningMap (ρ.comp P.subtype) (D.inflate η σ)) (v : V) :
    D.descend η ρ σ hη f (D.project ρ v) = f v := rfl

/-- Pull an M-intertwiner back along the projection, moving the twist to
the target. -/
def pull (hη : D.proj.ker ≤ η.ker) (f : IntertwiningMap (D.jacquet η ρ) σ) :
    IntertwiningMap (ρ.comp P.subtype) (D.inflate η σ) where
  toLinearMap := f.toLinearMap ∘ₗ D.project ρ
  isIntertwining' p := by
    apply LinearMap.ext
    intro v
    change f (D.project ρ (ρ (p : G) v)) = D.inflate η σ p (f (D.project ρ v))
    rw [project_factor, inflate_apply, D.factor_character η hη p,
      ← f.isIntertwining, jacquet_project, map_smul, smul_smul, Units.mul_inv, one_smul]

@[simp]
theorem pull_apply (hη : D.proj.ker ≤ η.ker) (f : IntertwiningMap (D.jacquet η ρ) σ)
    (v : V) : D.pull η ρ σ hη f v = f (D.project ρ v) := rfl

/-- Twisted Jacquet universal property. -/
def jacquetHom (hη : D.proj.ker ≤ η.ker) :
    IntertwiningMap (D.jacquet η ρ) σ ≃ₗ[R]
      IntertwiningMap (ρ.comp P.subtype) (D.inflate η σ) where
  toFun := D.pull η ρ σ hη
  invFun := D.descend η ρ σ hη
  left_inv _ := IntertwiningMap.ext <| Coinvariants.hom_ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


section Topology

variable [TopologicalSpace G]

/-- Closedness of M ensures compactness survives restriction. -/
theorem smooth_levi (hρ : Smooth ρ) (hM : IsClosed (M : Set G)) : Smooth (D.levi ρ) := by
  let q : IntertwiningMap (ρ.comp M.subtype) (D.levi ρ) :=
    ⟨D.project ρ, fun _ => rfl⟩
  exact (hρ.restrict M hM).of_surjective q (Coinvariants.mk_surjective (D.radicalRep ρ))

variable [IsTopologicalGroup G]

/-- Smoothness of normalized Jacquet modules. The character is assumed to
have open kernel on P, so its inverse restricts smoothly to M. -/
theorem smooth_jacquet (hρ : Smooth ρ) (hM : IsClosed (M : Set G))
    (ho : IsOpen (η.ker : Set P)) : Smooth (D.jacquet η ρ) := by
  apply (D.smooth_levi ρ hρ hM).twist
  have hi : Continuous D.incl := continuous_subtype_val.subtype_mk _
  have he : ((η.comp D.incl)⁻¹.ker : Set M) = D.incl ⁻¹' (η.ker : Set P) := by
    ext m
    simp [MonoidHom.mem_ker]
  rw [he]
  exact ho.preimage hi

/-- Continuity of the projection suffices for inflation when P admits a
compact open subgroup. -/
theorem smooth_inflate (hσ : Smooth σ) (hP : HasCompactOpen P) (hp : Continuous D.proj)
    (ho : IsOpen (η.ker : Set P)) : Smooth (D.inflate η σ) := by
  refine Smooth.twist ?_ η ho
  intro w
  obtain ⟨K, hc, hoK⟩ := hP
  obtain ⟨L, _, hoL, hfix⟩ := hσ w
  have hL : IsOpen (L.comap D.proj : Set P) := hoL.preimage hp
  exact ⟨K ⊓ L.comap D.proj, hc.inter_right ((L.comap D.proj).isClosed_of_isOpen hL),
    hoK.inter hL, fun p h => hfix _ h.2⟩

end Topology

section Maps

variable {ρ σ} {ρ' : Representation R G V'} {σ' : Representation R M W'}

/-- Functorial action on Jacquet modules. -/
def jacquetMap (f : IntertwiningMap ρ ρ') :
    IntertwiningMap (D.jacquet η ρ) (D.jacquet η ρ') where
  toLinearMap := Coinvariants.map (D.radicalRep ρ) (D.radicalRep ρ')
    ⟨f.toLinearMap, fun n => f.isIntertwining' (n.val : G)⟩
  isIntertwining' m := by
    apply Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply]
    rw [D.jacquet_project η ρ m v, map_smul]
    change (↑(η (D.incl m))⁻¹ : R) • D.project ρ' (f (ρ (m : G) v)) =
      D.jacquet η ρ' m (D.project ρ' (f v))
    rw [f.isIntertwining, jacquet_project]

@[simp]
theorem jacquetMap_project (f : IntertwiningMap ρ ρ') (v : V) :
    D.jacquetMap η f (D.project ρ v) = D.project ρ' (f v) := rfl

@[simp]
theorem jacquetMap_id (ρ : Representation R G V) :
    D.jacquetMap η (IntertwiningMap.id ρ) = IntertwiningMap.id (D.jacquet η ρ) :=
  IntertwiningMap.ext <| Coinvariants.hom_ext rfl

theorem jacquetMap_comp {V'' : Type*} [AddCommGroup V''] [Module R V'']
    {ρ'' : Representation R G V''} (f : IntertwiningMap ρ ρ') (g : IntertwiningMap ρ' ρ'') :
    D.jacquetMap η (g.comp f) = (D.jacquetMap η g).comp (D.jacquetMap η f) :=
  IntertwiningMap.ext <| Coinvariants.hom_ext rfl

/-- Inflation and tensoring both preserve underlying maps. -/
def inflateMap (f : IntertwiningMap σ σ') :
    IntertwiningMap (D.inflate η σ) (D.inflate η σ') where
  toLinearMap := f.toLinearMap
  isIntertwining' p := by
    apply LinearMap.ext
    intro v
    change f (D.inflate η σ p v) = D.inflate η σ' p (f v)
    rw [inflate_apply, map_smul, f.isIntertwining, inflate_apply]

@[simp]
theorem inflateMap_apply (f : IntertwiningMap σ σ') (w : W) :
    D.inflateMap η f w = f w := rfl

end Maps
end Parabolic
end LFInfra.RepAuto
