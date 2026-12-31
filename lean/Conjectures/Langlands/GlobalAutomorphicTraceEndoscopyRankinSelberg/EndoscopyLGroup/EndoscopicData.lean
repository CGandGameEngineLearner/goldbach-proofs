
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.LHomomorphism

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open Multiplicative

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum I X Y) (s : Points X)

/-- Indices of the root groups in the identity component. -/
def surviving (i : I) := s (ofAdd (P.root i)) = 1

theorem reflects {i j : I} (hi : surviving P s i) (hj : surviving P s j) :
    surviving P s (P.reflectionPerm i j) := by
  unfold surviving at *
  rw [← P.reflectionPerm_root, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, hi, hj,
    one_zpow, div_one]

theorem negation {i : I} (hi : surviving P s i) :
    ∃ j, surviving P s j ∧ P.root j = -P.root i ∧ P.coroot j = -P.coroot i :=
  ⟨_, reflects P s hi hi, P.root_eq_neg_iff.mpr rfl, P.coroot_eq_neg_iff.mpr rfl⟩

def reflectOn (i : Subtype (surviving P s)) : Equiv.Perm (Subtype (surviving P s)) :=
  let f := fun j : Subtype (surviving P s) =>
    (⟨P.reflectionPerm i j, reflects P s i.property j.property⟩ : Subtype (surviving P s))
  have inv : Function.Involutive f := fun j => Subtype.ext (P.reflectionPerm_self i j)
  ⟨f,f,inv,inv⟩

/-- Keep both ambient lattices, including the central directions. -/
def centralDatum : RootDatum (Subtype (surviving P s)) X Y where
  toLinearMap := P.toLinearMap
  root := (Function.Embedding.subtype _).trans P.root
  coroot := (Function.Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm := reflectOn P s
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

def weyl : Subgroup (X ≃ₗ[ℤ] X) := Subgroup.closure (Set.range P.reflection)

theorem weyl_inclusion : weyl (centralDatum P s) ≤ weyl P := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact Subgroup.subset_closure ⟨i.val,rfl⟩

def dualSpec : Spectrum (Points X) where
  regular := Algebra.adjoin ℂ (Set.range fun x : X => fun t : Points X => (t (ofAdd x) : ℂ))
  moves := prechar '' (weyl P : Set (X ≃ₗ[ℤ] X))

def endoscopic : SpectralMap (dualSpec (centralDatum P s)) (dualSpec P) where
  point := id
  reg := fun _ h => h
  orbit := by
    rintro _ ⟨w,hw,rfl⟩ t
    exact ⟨_,⟨w,weyl_inclusion P s hw,rfl⟩,rfl⟩

variable {Γ H G : Type} [Group Γ] [Group H] [Group G]

/-- A split extension model of the endoscopic quadruple. The connected
centralizer is described by its torus and root groups. -/
structure Realization (P : RootDatum I X Y) (G : Type) [Group G] where
  torus : Points X →* G
  torus_inj : Function.Injective torus
  root : I → (Multiplicative ℂ →* G)
  root_inj : ∀ i, Function.Injective (root i)
  weight : ∀ i t z, torus t * root i z * (torus t)⁻¹ =
    root i (ofAdd ((t (ofAdd (P.root i)) : ℂ) * z.toAdd))

variable {P} (R : Realization P G)

theorem centralizes_root_iff (i : I) :
    (∀ z, Commute (R.torus s) (R.root i z)) ↔ surviving P s i := by
  constructor
  · intro h
    have e := R.weight i s (ofAdd 1)
    rw [(h _).eq, mul_inv_cancel_right] at e
    have v := R.root_inj i e
    exact Units.ext (by simpa using (congrArg toAdd v).symm)
  · intro h z
    have e := R.weight i s z
    unfold surviving at h
    rw [h, Units.val_one, one_mul, ofAdd_toAdd] at e
    exact mul_inv_eq_iff_eq_mul.mp e

def component : Subgroup G := Subgroup.closure
  (Set.range R.torus ∪ {g | ∃ i, surviving P s i ∧ g ∈ Set.range (R.root i)})

theorem component_commutes {g : G} (hg : g ∈ component s R) :
    Commute (R.torus s) g := by
  induction hg using Subgroup.closure_induction with
  | mem x h =>
    rcases h with ⟨t,rfl⟩ | ⟨i,hi,z,rfl⟩
    · exact (Commute.all s t).map R.torus
    · exact (centralizes_root_iff s R i).mpr hi z
  | one => exact Commute.one_right _
  | mul _ _ _ _ h k => exact h.mul_right k
  | inv _ _ h => exact h.inv_right

structure Datum (R : Realization P G) (a : Γ →* MulAut H) (b : Γ →* MulAut G) where
  semisimple : Points X
  xi : LHom a b
  embedding : Function.Injective xi.dual
  connected : xi.dual.range = component semisimple R
  stable : ∀ g, xi.cocycle g * b g (R.torus semisimple) * (xi.cocycle g)⁻¹ =
    R.torus semisimple

theorem Datum.centralizes {a : Γ →* MulAut H} {b : Γ →* MulAut G}
    (D : Datum R a b) (h : H) : Commute (R.torus D.semisimple) (D.xi.dual h) :=
  component_commutes _ R (D.connected ▸ (show D.xi.dual h ∈ D.xi.dual.range from ⟨h,rfl⟩))

def splitDatum (Γ : Type) [Group Γ] :
    Datum R (1 : Γ →* MulAut (component s R)) (1 : Γ →* MulAut G) where
  semisimple := s
  xi := LHom.split Γ (component s R).subtype
  embedding := Subtype.val_injective
  connected := Subgroup.range_subtype _
  stable g := by
    change 1 * R.torus s * (1 : G)⁻¹ = _
    simp

end LanglandsGroups.EndoscopyLGroup
