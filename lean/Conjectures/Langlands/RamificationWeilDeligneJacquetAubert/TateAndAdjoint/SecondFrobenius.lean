
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetExact
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondDuality

/-!
# Smooth parabolic induction and the two adjunctions

The model of induction uses functions on the ambient group. The smoothness test
asks for an open stabilizer of every right translate. No support condition is
needed for a parabolic with compact quotient. Normalization is by inverse twists
on induction and Jacquet restriction.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation

variable {G M V W D E : Type*} [Group G] [Group M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]

/-- Parabolic data used by restriction and induction, with inverse square root
of the modulus denoted by d. -/
structure Parabolic (G M : Type*) [Group G] [Group M] where
  P : Subgroup G
  U : Subgroup P
  normal : U.Normal
  m : M →* P
  d : M →* ℂˣ

namespace Parabolic

variable (p : Parabolic G M) (ρ : Representation ℂ G V) (τ : Representation ℂ M W)

abbrev rad : Representation ℂ p.U V := (ρ.comp p.P.subtype).comp p.U.subtype

abbrev proj : V →ₗ[ℂ] Coinvariants (p.rad ρ) := Coinvariants.mk _

def r : Representation ℂ M (Coinvariants (p.rad ρ)) :=
  let _ := p.normal
  normalized p.U p.m p.d (ρ.comp p.P.subtype)

theorem r_mk (m : M) (x : V) :
    p.r ρ m (p.proj ρ x) = (p.d m : ℂ) • p.proj ρ (ρ (p.m m) x) := rfl

variable [TopologicalSpace G]

/-- Smooth functions transforming by τ and the half-modulus on the left. -/
def sections : Submodule ℂ (G → W) :=
  Submodule.mk
    { carrier := {F |
        (∀ (u : p.U) (g : G), F ((u.val : G) * g) = F g) ∧
        (∀ m g, F ((p.m m : G) * g) = (p.d m : ℂ)⁻¹ • τ m (F g)) ∧
        (∀ h, ∃ K : OpenSubgroup G, ∀ k ∈ K, ∀ g, F (g * k * h) = F (g * h))},
      zero_mem' := ⟨fun _ _ => rfl, by simp, fun _ => ⟨⊤, fun _ _ _ => rfl⟩⟩, add_mem' := by
        rintro f t ⟨hf, ef, sf⟩ ⟨ht, et, st⟩
        refine ⟨fun u g => by simp only [Pi.add_apply, hf, ht],
          fun m g => by simp only [Pi.add_apply, ef, et, map_add, smul_add], ?_⟩
        intro h
        obtain ⟨K, hk⟩ := sf h
        obtain ⟨L, hl⟩ := st h
        exact ⟨K ⊓ L, fun k e g => congrArg₂ (· + ·) (hk k e.1 g) (hl k e.2 g)⟩ }
    (by
      rintro c f ⟨hf, ef, sf⟩
      refine ⟨fun u g => by simp only [Pi.smul_apply, hf], ?_, ?_⟩
      · intro m g
        simp only [Pi.smul_apply, ef, map_smul]
        exact smul_comm ..
      · intro h
        obtain ⟨K, hk⟩ := sf h
        exact ⟨K, fun k e g => congrArg (c • ·) (hk k e g)⟩)

def translate (a : G) : Module.End ℂ (p.sections τ) where
  toFun F := ⟨fun g => F.val (g * a), by
    refine ⟨fun u g => by dsimp only; rw [mul_assoc, F.property.1], fun m g => by
      dsimp only; rw [mul_assoc, F.property.2.1], ?_⟩
    intro h
    obtain ⟨K, hk⟩ := F.property.2.2 (h * a)
    exact ⟨K, fun k e g => by dsimp only; rw [mul_assoc (g * k), mul_assoc g h, hk k e]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def i : Representation ℂ G (p.sections τ) where
  toFun := p.translate τ
  map_one' := by
    ext f g
    change f.val (g * 1) = f.val g
    rw [mul_one]
  map_mul' a b := by
    ext f g
    change f.val (g * (a * b)) = f.val (g * a * b)
    rw [mul_assoc]

theorem i_apply (a : G) (f : p.sections τ) (g : G) :
    (p.i τ a f).val g = f.val (g * a) := rfl

theorem smooth_i : Smooth (p.i τ) := by
  intro f
  obtain ⟨K, hk⟩ := f.property.2.2 1
  refine ⟨K, fun k e => Subtype.ext (funext fun g => ?_)⟩
  rw [i_apply]
  simpa only [mul_one] using hk k e g

def evaluate (F : ρ.IntertwiningMap (p.i τ)) : V →ₗ[ℂ] W where
  toFun x := (F x).val 1
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem evaluate_translate (F : ρ.IntertwiningMap (p.i τ)) (g : G) (x : V) :
    p.evaluate ρ τ F (ρ g x) = (F x).val g := by
  change (F (ρ g x)).val 1 = _
  rw [IntertwiningMap.isIntertwining, i_apply, one_mul]

def descend (F : ρ.IntertwiningMap (p.i τ)) : (p.r ρ).IntertwiningMap τ :=
  let t := Coinvariants.lift (p.rad ρ) (p.evaluate ρ τ F) (fun u => by
    ext x
    change p.evaluate ρ τ F (ρ u.val x) = (F x).val 1
    rw [evaluate_translate]
    simpa only [mul_one] using (F x).property.1 u 1)
  t.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro m z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ z
    rw [r_mk, map_smul]
    change (p.d m : ℂ) • p.evaluate ρ τ F (ρ (p.m m) x) = τ m ((F x).val 1)
    rw [evaluate_translate]
    have e := (F x).property.2.1 m 1
    rw [mul_one] at e
    rw [e, smul_inv_smul₀ (p.d m).ne_zero])

theorem descend_mk (F : ρ.IntertwiningMap (p.i τ)) (x : V) :
    p.descend ρ τ F (p.proj ρ x) = (F x).val 1 := rfl

def extend (h : Smooth ρ) (T : (p.r ρ).IntertwiningMap τ) : ρ.IntertwiningMap (p.i τ) :=
  let t : V →ₗ[ℂ] p.sections τ :=
    { toFun := fun x => ⟨fun g => T (p.proj ρ (ρ g x)), by
        refine ⟨?_, ?_, ?_⟩
        · intro u g
          dsimp only
          rw [map_mul, mul_apply_eq_comp]
          exact congrArg T (Coinvariants.mk_self_apply (p.rad ρ) u (ρ g x))
        · intro m g
          dsimp only
          rw [map_mul, mul_apply_eq_comp, ← IntertwiningMap.isIntertwining, r_mk,
            map_smul, inv_smul_smul₀ (p.d m).ne_zero]
        · intro a
          obtain ⟨K, hk⟩ := h (ρ a x)
          refine ⟨K, fun k e g => ?_⟩
          simp only [map_mul, mul_apply_eq_comp, hk k e]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext g
        exact (show T (p.proj ρ (ρ g (x + y))) = T (p.proj ρ (ρ g x)) + T (p.proj ρ (ρ g y))
          by rw [map_add, map_add, map_add])
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext g
        exact (show T (p.proj ρ (ρ g (c • x))) = c • T (p.proj ρ (ρ g x))
          by rw [map_smul, map_smul, map_smul]) }
  t.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro a x
    apply Subtype.ext
    funext g
    change T (p.proj ρ (ρ g (ρ a x))) = T (p.proj ρ (ρ (g * a) x))
    rw [map_mul, mul_apply_eq_comp])

/-- Frobenius reciprocity, with the normalized Jacquet module on the left of Hom. -/
def first (h : Smooth ρ) :
    ρ.IntertwiningMap (p.i τ) ≃ₗ[ℂ] (p.r ρ).IntertwiningMap τ where
  toFun := p.descend ρ τ
  invFun := p.extend ρ τ h
  left_inv := by
    intro F
    ext x g
    exact p.evaluate_translate ρ τ F g x
  right_inv := by
    intro T
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ z
    change T (p.proj ρ (ρ 1 x)) = T (p.proj ρ x)
    rw [map_one]
    rfl
  map_add' := by
    intro F T
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ z
    rfl
  map_smul' := by
    intro c F
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ z
    rfl

variable [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalGroup M]

/-- Second adjunction for the admissible dual pairs. The opposite restriction
is supplied as a genuine normalized quotient. The pairing for the restrictions
can be constructed from compression data using Compression.toPair. -/
def second (op : Parabolic G M) (δ : Representation ℂ G D) (ε : Representation ℂ M E)
    (hg : Pair.HasCompactOpen G) (hm : Pair.HasCompactOpen M)
    (I : Pair (p.i τ) (p.i ε)) (A : Pair δ ρ)
    (C : Pair (p.r δ) (op.r ρ)) (B : Pair τ ε) :
    (p.i τ).IntertwiningMap ρ ≃ₗ[ℂ] τ.IntertwiningMap (op.r ρ) :=
  (I.transposeEquiv A hg).trans ((p.first δ ε A.sv).trans (C.transposeEquiv B hm))

end Parabolic
end LanglandsAutomorphic.TateAndAdjoint.Casselman
