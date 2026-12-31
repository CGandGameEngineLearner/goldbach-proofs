
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetAverage
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondCasselman
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Smooth perfectness and transposition of equivariant maps -/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation

variable {G V W D E : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]

/-- A dual pair with arbitrary global dimension. Only the first member is
required to be admissible. -/
structure Pair (ρ : Representation ℂ G V) (σ : Representation ℂ G D) where
  B : V →ₗ[ℂ] D →ₗ[ℂ] ℂ
  left : ∀ x, (∀ y, B x y = 0) → x = 0
  right : ∀ y, (∀ x, B x y = 0) → y = 0
  inv : ∀ g x y, B (ρ g x) (σ g y) = B x y
  sv : Smooth ρ
  sd : Smooth σ
  adm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
    FiniteDimensional ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype))

variable {ρ : Representation ℂ G V} {σ : Representation ℂ G D}
  {τ : Representation ℂ G W} {υ : Representation ℂ G E}

def Compression.toPair {X : Tower W V} {Y : Tower E D} (C : Compression X Y)
    (inv : ∀ g x y, C.pair (ρ g x) (σ g y) = C.pair x y)
    (sv : Smooth ρ) (sd : Smooth σ)
    (adm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype))) : Pair ρ σ :=
  ⟨C.pair, C.separateLeft, C.separateRight, inv, sv, sd, adm⟩

namespace Pair
variable (P : Pair ρ σ) (Q : Pair υ τ)

theorem inj : Function.Injective P.B.flip := by
  intro x y h
  apply sub_eq_zero.mp
  apply P.right
  intro v
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h v

theorem leftInj : Function.Injective P.B := by
  intro x y h
  apply sub_eq_zero.mp
  apply P.left
  intro v
  rw [map_sub, h, sub_self, LinearMap.zero_apply]

theorem move (g : G) (x : V) (y : D) : P.B (ρ g x) y = P.B x (σ g⁻¹ y) := by
  simpa only [σ.self_inv_apply] using P.inv g x (σ g⁻¹ y)

theorem finite_restriction (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (φ : Module.Dual ℂ V) : ∃ y, ∀ x ∈ U, P.B x y = φ x := by
  let f : D →ₗ[ℂ] Module.Dual ℂ U := U.subtype.dualMap.comp P.B.flip
  have h : U.subtype.dualMap φ ∈ LinearMap.range f := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range f), Submodule.mem_dualAnnihilator]
    intro x hx
    have he : x = 0 := Subtype.ext (P.left x (fun y =>
      (Submodule.mem_dualCoannihilator x).mp hx (f y) ⟨y, rfl⟩))
    rw [he, map_zero]
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun x hx => DFunLike.congr_fun hy ⟨x, hx⟩⟩

variable [IsTopologicalGroup G]

/-- One compact open suffices since any other open subgroup can be intersected with it. -/
def HasCompactOpen (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : OpenSubgroup G, IsCompact (K : Set G)

theorem represents (hc : HasCompactOpen G) (φ : Module.Dual ℂ V)
    (hs : ∃ U : OpenSubgroup G, ∀ g ∈ U, ∀ x, φ (ρ g x) = φ x) :
    ∃ y, P.B.flip y = φ := by
  obtain ⟨K, hk⟩ := hc
  obtain ⟨U, hu⟩ := hs
  let H := K ⊓ U
  have hh : IsCompact (H : Set G) := hk.inter_right U.isClosed
  let := P.adm H hh
  obtain ⟨y, hy⟩ := P.finite_restriction (Representation.invariants (ρ.comp H.toSubgroup.subtype)) φ
  let z := project P.sd H.toSubgroup hh y
  have hz : ∀ g ∈ H, σ g z = z := fun g hg => project_fixed P.sd (K := H.toSubgroup) hh y g hg
  refine ⟨z, ?_⟩
  ext x
  let a := project P.sv H.toSubgroup hh x
  have ha : ∀ g ∈ H, ρ g a = a := fun g hg => project_fixed P.sv (K := H.toSubgroup) hh x g hg
  calc
    P.B x z = P.B a z := (project_const P.sv (K := H.toSubgroup) hh (P.B.flip z) x _
      (fun g hg => (P.move g x z).trans (by rw [hz _ (H.inv_mem hg)]))).symm
    _ = P.B a y := project_const P.sd (K := H.toSubgroup) hh (P.B a) y _ (fun g hg => by
      simpa only [ha g hg] using P.inv g a y)
    _ = φ a := hy a (fun g => ha g g.property)
    _ = φ x := project_const P.sv (K := H.toSubgroup) hh φ x _ (fun g hg => hu g hg.2 x)

theorem range_iff (hc : HasCompactOpen G) (φ : Module.Dual ℂ V) :
    φ ∈ LinearMap.range P.B.flip ↔
    ∃ U : OpenSubgroup G, ∀ g ∈ U, ∀ x, φ (ρ g x) = φ x := by
  refine ⟨?_, P.represents hc φ⟩
  rintro ⟨y, rfl⟩
  obtain ⟨U, hU⟩ := P.sd y
  exact ⟨U, fun g hg x => (P.move g x y).trans (by rw [hU _ (U.inv_mem hg)]; rfl)⟩

/-- The codomain equals the smooth dual by range_iff. -/
def toSmoothDual : D ≃ₗ[ℂ] LinearMap.range P.B.flip :=
  LinearEquiv.ofInjective _ P.inj

variable (hc : HasCompactOpen G)

include hc in
theorem represents_transpose (f : ρ.IntertwiningMap τ) (y : E) :
    ∃ z, P.B.flip z = (Q.B y).comp f.toLinearMap := by
  apply P.represents hc
  obtain ⟨U, hu⟩ := Q.sv y
  refine ⟨U, ?_⟩
  intro g hg x
  change Q.B y (f (ρ g x)) = Q.B y (f x)
  rw [IntertwiningMap.isIntertwining]
  simpa only [hu g hg] using Q.inv g y (f x)

def transpose (f : ρ.IntertwiningMap τ) : υ.IntertwiningMap σ :=
  let z := fun y => (P.represents_transpose Q hc f y).choose
  have hz : ∀ y x, P.B x (z y) = Q.B y (f x) :=
    fun y x => DFunLike.congr_fun (P.represents_transpose Q hc f y).choose_spec x
  let t : E →ₗ[ℂ] D :=
    { toFun := z
      map_add' := by
        intro a b
        apply P.inj
        ext x
        simp only [LinearMap.flip_apply, hz, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c a
        apply P.inj
        ext x
        simp only [LinearMap.flip_apply, hz, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  t.intertwiningMap_of_isIntertwiningMap υ σ (by
    intro g y
    apply P.inj
    ext x
    change P.B x (z (υ g y)) = P.B x (σ g (z y))
    rw [hz, Q.move, ← IntertwiningMap.isIntertwining _ _ f, ← hz]
    simpa only [inv_inv] using P.move g⁻¹ x (z y))

theorem transpose_spec (f : ρ.IntertwiningMap τ) (y : E) (x : V) :
    P.B x (P.transpose Q hc f y) = Q.B y (f x) :=
  DFunLike.congr_fun (P.represents_transpose Q hc f y).choose_spec x

theorem double (f : ρ.IntertwiningMap τ) : Q.transpose P hc (P.transpose Q hc f) = f := by
  ext x
  apply Q.inj
  ext y
  exact (Q.transpose_spec P hc _ x y).trans (P.transpose_spec Q hc f y x)

/-- Transposition as an isomorphism on spaces of intertwiners. -/
def transposeEquiv : ρ.IntertwiningMap τ ≃ₗ[ℂ] υ.IntertwiningMap σ where
  toFun := P.transpose Q hc
  invFun := Q.transpose P hc
  left_inv := P.double Q hc
  right_inv := Q.double P hc
  map_add' := by
    intro f g
    ext y
    apply P.inj
    ext x
    change P.B x (P.transpose Q hc (f + g) y) =
      P.B x (P.transpose Q hc f y + P.transpose Q hc g y)
    rw [P.transpose_spec, map_add, P.transpose_spec, P.transpose_spec]
    exact map_add _ _ _
  map_smul' := by
    intro c f
    ext y
    apply P.inj
    ext x
    change P.B x (P.transpose Q hc (c • f) y) = P.B x (c • P.transpose Q hc f y)
    rw [P.transpose_spec, map_smul, P.transpose_spec]
    exact map_smul _ _ _

end Pair
end LanglandsAutomorphic.TateAndAdjoint.Casselman
