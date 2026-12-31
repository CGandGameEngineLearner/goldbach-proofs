
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetPair

/-! # Principal series: admissibility and the integral pairing

The invariant integral is on scalar densities on the flag variety. Its translation
law is imposed only on densities. The input says nothing about vector-valued
representations, nondegeneracy of pairings, intertwiners, or Jacquet modules.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation
open scoped ComplexConjugate

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G]

def line (χ : M →* ℂˣ) : Representation ℂ M ℂ where
  toFun m := (χ m : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' m n := by
    apply LinearMap.ext
    intro x
    simp [mul_apply_eq_comp, mul_assoc, mul_left_comm]

theorem line_apply (χ : M →* ℂˣ) (m : M) (x : ℂ) : line χ m x = (χ m : ℂ) * x := rfl

def linePair [TopologicalSpace M] (χ : M →* ℂˣ)
    (h : ∃ H : OpenSubgroup M, ∀ m ∈ H, χ m = 1) : Pair (line χ) (line χ⁻¹) where
  B := LinearMap.mul ℂ ℂ
  left x e := by simpa using e 1
  right x e := by simpa using e 1
  inv m x y := by
    change ((χ m : ℂ)*x)*(((χ m)⁻¹ : ℂˣ).val*y) = x*y
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  sv x := by
    obtain ⟨H,hH⟩ := h
    exact ⟨H, fun m hm => by rw [line_apply, hH m hm, Units.val_one, one_mul]⟩
  sd x := by
    obtain ⟨H,hH⟩ := h
    exact ⟨H, fun m hm => by rw [line_apply, MonoidHom.inv_apply, hH m hm, inv_one,
      Units.val_one, one_mul]⟩
  adm _ _ := inferInstance

namespace Parabolic
variable (p : Parabolic G M) (χ : M →* ℂˣ)

/-- Finite double cosets at every compact open level. -/
def FiniteFlags : Prop :=
  ∀ H : OpenSubgroup G, IsCompact (H : Set G) → ∃ S : Finset G, ∀ g : G,
    ∃ u : p.U, ∃ m : M, ∃ s ∈ S, ∃ k ∈ H, g = (u.val : G) * ((p.m m : G) * (s*k))

theorem principal_admissible (h : p.FiniteFlags) : Admissible (p.i (line χ)) := by
  intro H hc
  obtain ⟨S,hs⟩ := h H hc
  let t : fixed (p.i (line χ)) H →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s => f.val.val s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective t ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext a
  obtain ⟨u,m,s,hs',k,hk,rfl⟩ := hs a
  have eq (v : fixed (p.i (line χ)) H) : v.val.val (s*k) = v.val.val s :=
    congrArg (fun r : p.sections (line χ) => r.val s) ((mem_fixed _ _).mp v.property k hk)
  rw [f.val.property.1, g.val.property.1, f.val.property.2.1, g.val.property.2.1,
    eq, eq, show f.val.val s = g.val.val s from congrFun he ⟨s,hs'⟩]

/-- A positive integral on half-modulus squared densities. Defined on all
functions by an arbitrary linear extension, used only on smooth densities. -/
structure FlagIntegral where
  I : (G → ℂ) →ₗ[ℂ] ℂ
  real_d : ∀ m, conj (p.d m : ℂ) = (p.d m : ℂ)
  invariant : ∀ (f : G → ℂ), (∀ u : p.U, ∀ g, f ((u.val : G)*g) = f g) →
    (∀ m g, f ((p.m m : G)*g) = ((p.d m : ℂ)⁻¹)^2 * f g) →
    (∃ H : OpenSubgroup G, ∀ k ∈ H, ∀ g, f (g*k) = f g) →
    ∀ a, I (fun g => f (g*a)) = I f
  faithful : ∀ f : G → ℂ, (∀ u : p.U, ∀ g, f ((u.val : G)*g) = f g) →
    (∀ m g, f ((p.m m : G)*g) * conj (f ((p.m m : G)*g)) =
      ((p.d m : ℂ)⁻¹)^2 * (f g * conj (f g))) →
    (∃ H : OpenSubgroup G, ∀ k ∈ H, ∀ g, f (g*k) = f g) →
    I (fun g => f g * conj (f g)) = 0 → ∀ g, f g = 0

variable {p χ}

theorem open_stab (v : p.sections (line χ)) :
    ∃ H : OpenSubgroup G, ∀ k ∈ H, ∀ g, v.val (g*k) = v.val g := by
  obtain ⟨H,hH⟩ := p.smooth_i (line χ) v
  exact ⟨H, fun k hk g => congrArg (fun r : p.sections (line χ) => r.val g) (hH k hk)⟩

variable (μ : p.FlagIntegral) (hχ : ∀ m, conj (χ m : ℂ) = ((χ m)⁻¹ : ℂˣ).val)

theorem conjugate {η : M →* ℂˣ} (he : ∀ m, conj (χ m : ℂ) = (η m : ℂ))
    (real_d : ∀ m, conj (p.d m : ℂ) = (p.d m : ℂ)) (v : p.sections (line χ)) :
    (fun g => conj (v.val g)) ∈ p.sections (line η) := by
  refine ⟨fun u g => congrArg conj (v.property.1 u g), ?_, ?_⟩
  · intro m g
    simp only [v.property.2.1, line_apply, smul_eq_mul, map_mul, map_inv₀, real_d, he]
  · intro a
    obtain ⟨H,hH⟩ := v.property.2.2 a
    exact ⟨H,fun k hk g => congrArg conj (hH k hk g)⟩

theorem abs_density (v : p.sections (line χ))
    (h : ∀ m, conj (χ m : ℂ) = ((χ m)⁻¹ : ℂˣ).val) (D : p.FlagIntegral) (m : M) (g : G) :
    v.val ((p.m m : G)*g) * conj (v.val ((p.m m : G)*g)) =
      ((p.d m : ℂ)⁻¹)^2 * (v.val g * conj (v.val g)) := by
  simp only [v.property.2.1, smul_eq_mul, line_apply, map_mul, map_inv₀, D.real_d, h]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (χ m : ℂ), Units.mul_inv, one_mul, sq]

def integralPair (fin : p.FiniteFlags) : Pair (p.i (line χ)) (p.i (line χ⁻¹)) where
  B := LinearMap.mk₂ ℂ (fun v w => μ.I (fun g => v.val g * w.val g))
    (fun v w y => by rw [← map_add]; congr 1; funext g; exact add_mul (v.val g) (w.val g) _)
    (fun c v y => by rw [← map_smul]; congr 1; funext g; exact mul_assoc c (v.val g) _)
    (fun v w y => by rw [← map_add]; congr 1; funext g; exact mul_add _ (w.val g) (y.val g))
    (fun c v w => by rw [← map_smul]; congr 1; funext g; exact mul_left_comm _ c (w.val g))
  left v hv := by
    let w : p.sections (line χ⁻¹) := ⟨_,conjugate hχ μ.real_d v⟩
    exact Subtype.ext (funext (μ.faithful v.val v.property.1
      (abs_density v hχ μ) (open_stab v) (hv w)))
  right v hv := by
    have h' : ∀ m, conj (χ⁻¹ m : ℂ) = (χ m : ℂ) := by
      intro m
      change conj ((χ m)⁻¹ : ℂˣ).val = _
      rw [← hχ, starRingEnd_self_apply]
    let w : p.sections (line χ) := ⟨_,conjugate h' μ.real_d v⟩
    apply Subtype.ext
    apply funext
    refine μ.faithful v.val v.property.1 (abs_density v ?_ μ) (open_stab v) ?_
    · intro m
      rw [h', MonoidHom.inv_apply, inv_inv]
    have e : (fun g => v.val g * conj (v.val g)) = (fun g => w.val g * v.val g) :=
      funext fun g => mul_comm _ _
    rw [e]
    exact hv w
  inv a v w := by
    apply μ.invariant (fun g => v.val g * w.val g)
    · intro u g
      simp only [v.property.1, w.property.1]
    · intro m g
      simp only [v.property.2.1, w.property.2.1, smul_eq_mul, line_apply, MonoidHom.inv_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (χ m : ℂ), Units.mul_inv, one_mul, sq]
    · obtain ⟨H,hH⟩ := open_stab v
      obtain ⟨J,hJ⟩ := open_stab w
      exact ⟨H ⊓ J,fun k hk g => congrArg₂ (· * ·) (hH k hk.1 g) (hJ k hk.2 g)⟩
  sv := p.smooth_i _
  sd := p.smooth_i _
  adm := p.principal_admissible _ fin

end Parabolic
end LanglandsAutomorphic.TateAndAdjoint.Casselman
