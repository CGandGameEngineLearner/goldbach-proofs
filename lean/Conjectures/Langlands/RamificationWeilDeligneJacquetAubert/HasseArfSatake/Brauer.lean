
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Tower



noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

/-- Integral values inside the character field, including negative values
for virtual characters. -/
def IntegerValue (z : ℂ) := ∃ m : ℤ, z = m

theorem IntegerValue.add {x y : ℂ} (a : IntegerValue x) (b : IntegerValue y) :
    IntegerValue (x+y) := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := b
  exact ⟨m+n, by simp⟩

theorem IntegerValue.smul {x : ℂ} (a : IntegerValue x) (n : ℤ) :
    IntegerValue (n • x) := by
  obtain ⟨m,rfl⟩ := a
  exact ⟨n*m, by simp [zsmul_eq_mul]⟩

namespace Filtration
variable {G : Type*} [Group G] [Finite G] (F : Filtration G)

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Identification with the classical fixed-space definition, layer by layer. -/
theorem layer_trace (ρ : Representation ℂ G V) (i : ℕ) :
    F.layer ρ.character i = (F.slope i : ℂ) *
      (Module.finrank ℂ V -
       (Module.finrank ℂ (Representation.invariants (ρ.comp (F.lower i).subtype)) : ℂ)) := by
  let J := F.lower i
  let := Fintype.ofFinite J
  let τ : Representation ℂ J V := ρ.comp J.subtype
  have hJ : (Nat.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hJ
  have he : (Nat.card J : ℂ)⁻¹ * mass J ρ.character = Module.finrank ℂ τ.invariants := by
    rw [mass, total_eq]
    exact τ.card_inv_mul_sum_char_eq_finrank
  have hs := congrArg (fun z : ℂ => (Nat.card J : ℂ) * z) he
  rw [mul_inv_cancel_left₀ hJ] at hs
  rw [layer, Representation.char_one, hs]
  simp only [slope, Rat.cast_div, Rat.cast_natCast]
  change (Nat.card J * _ - Nat.card J * (Module.finrank ℂ τ.invariants : ℂ)) / _ =
    _ * (_ - (Module.finrank ℂ τ.invariants : ℂ))
  ring
end

def layerMap (i : ℕ) : (G → ℂ) →+ ℂ where
  toFun f := F.layer f i
  map_zero' := by
    let := Fintype.ofFinite (F.lower i)
    simp [layer, mass, total_eq]
  map_add' f g := by
    let := Fintype.ofFinite (F.lower i)
    simp only [layer, mass, total_eq, Pi.add_apply, Finset.sum_add_distrib]
    ring

def swMap : (G → ℂ) →+ ℂ where
  toFun := F.Sw
  map_zero' := Finset.sum_eq_zero fun i _ => (F.layerMap (i+1)).map_zero
  map_add' f g := by
    unfold Sw
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (F.layerMap (i+1)).map_add f g

def artMap : (G → ℂ) →+ ℂ := F.swMap + F.layerMap 0

/-- Herbrand quotient compatibility plus unit filtration on the cyclic
fields cut out by lines on subgroups. No character integrality as input. -/
structure CyclicInput {A : Type*} [Group A] [Finite A] (D : Filtration A) (χ : A →* ℂˣ) where
  quotient : Filtration (A ⧸ χ.ker)
  herbrand : ∀ v : ℚ, 0 ≤ v →
    (D.upper v).map (QuotientGroup.mk' χ.ker) = quotient.upper v
  U : Type
  [groupU : Group U]
  units : ℕ → Set U
  theta : U →* (A ⧸ χ.ker)
  compatibility : ∀ v : ℚ, 0 ≤ v → (quotient.upper v : Set (A ⧸ χ.ker)) =
    theta '' units ⌈v⌉₊

structure Arithmetic where
  tower : ∀ H : Subgroup G, F.Tower H
  cyclic : ∀ (H : Subgroup G) (χ : H →* ℂˣ), CyclicInput (F.restrictTo H) χ

variable {F}

theorem Arithmetic.monomial (A : F.Arithmetic) (H : Subgroup G) (χ : H →* ℂˣ) :
    IntegerValue (F.Art (induced H (line χ))) ∧ IntegerValue (F.Sw (induced H (line χ))) := by
  let T := A.tower H
  let C := A.cyclic H χ
  let := C.groupU
  have h := C.quotient.hasseArf_of_reciprocity C.units C.theta C.compatibility
  obtain ⟨⟨s,hs⟩,⟨a,ha⟩⟩ := (F.restrictTo H).line_of_quotient χ _ C.herbrand h
  rw [T.artin_induction, T.swan_induction, art_line, sw_line, hs, ha]
  exact ⟨⟨(T.d : ℤ) + T.f * a, by simp [line]⟩,
    ⟨(T.d : ℤ) - H.index + T.f + T.f * s, by simp [line]⟩⟩

def monomials (G : Type*) [Group G] [Finite G] : Set (G → ℂ) :=
  {f | ∃ (H : Subgroup G) (χ : H →* ℂˣ), f = induced H (line χ)}

theorem Arithmetic.integral (A : F.Arithmetic) {f : G → ℂ}
    (hf : f ∈ Submodule.span ℤ (monomials G)) :
    IntegerValue (F.Art f) ∧ IntegerValue (F.Sw f) := by
  change IntegerValue (F.artMap f) ∧ IntegerValue (F.swMap f)
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨H, χ, rfl⟩ := h
    exact A.monomial H χ
  | zero =>
    rw [map_zero, map_zero]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  | smul n x _ hx =>
    rw [map_zsmul, map_zsmul]
    exact ⟨hx.1.smul n, hx.2.smul n⟩

/-- Brauer's theorem is a separate representation-theoretic hypothesis. -/
def Brauer (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), ρ.character ∈ Submodule.span ℤ (monomials G)

theorem Arithmetic.all_representations (A : F.Arithmetic) (brauer : Brauer G)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    IntegerValue (F.Art ρ.character) ∧ IntegerValue (F.Sw ρ.character) :=
  A.integral (brauer ρ)

end Filtration
end LanglandsGaloisGeo.HasseArfSatake
