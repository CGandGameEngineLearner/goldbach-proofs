
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Characters
import Mathlib.RepresentationTheory.Character


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

open scoped Classical

def total {X : Type*} [Finite X] (f : X → ℂ) : ℂ := by
  let := Fintype.ofFinite X
  exact ∑ x, f x

theorem total_eq {X : Type*} [Fintype X] (f : X → ℂ) :
    total f = ∑ x, f x := by
  unfold total
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

variable {G : Type*} [Group G] [Finite G]

def mass (J : Subgroup G) (f : G → ℂ) : ℂ := total fun g : J => f g

def extend (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  if h : g ∈ H then f ⟨g,h⟩ else 0

/-- Standard induced class function, one summand for each left coset. -/
def induced (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  total fun c : G ⧸ H => extend H f (c.out⁻¹ * g * c.out)

theorem induced_one (H : Subgroup G) (f : H → ℂ) :
    induced H f 1 = H.index * f 1 := by
  let := Fintype.ofFinite (G ⧸ H)
  have he : extend H f 1 = f 1 := by simp [extend]; rfl
  simp [induced, total_eq, he, H.index_eq_card, Nat.card_eq_fintype_card]

theorem mass_extend (J H : Subgroup G) (f : H → ℂ) :
    mass J (extend H f) = mass (J.subgroupOf H) f := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (J.subgroupOf H)
  let e : J.subgroupOf H → J := fun x => ⟨x.val.val, x.property⟩
  rw [mass, mass, total_eq, total_eq]
  symm
  refine Fintype.sum_of_injective e ?_ _ _ ?_ ?_
  · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun j : J => j.val) h))
  · intro j hj
    have h : j.val ∉ H := fun hh => hj ⟨⟨⟨_,hh⟩,j.property⟩,rfl⟩
    simp [extend, h]
  · intro i
    simp [extend, e]

theorem mass_induced (J H : Subgroup G) [J.Normal] (f : H → ℂ) :
    mass J (induced H f) = H.index * mass (J.subgroupOf H) f := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (G ⧸ H)
  rw [mass, total_eq]
  simp only [induced, total_eq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : G ⧸ H, mass J (extend H f) := by
      refine Fintype.sum_congr _ _ fun c => ?_
      rw [mass, total_eq]
      exact Fintype.sum_equiv (MulAut.conjNormal c.out⁻¹).toEquiv _ _ fun j => by
        change extend H f _ = extend H f (↑(MulAut.conjNormal c.out⁻¹ j))
        rw [MulAut.conjNormal_apply, inv_inv]
    _ = _ := by simp [mass_extend, H.index_eq_card, Nat.card_eq_fintype_card]

def line (χ : G →* ℂˣ) (g : G) : ℂ := χ g

theorem mass_line (J : Subgroup G) (χ : G →* ℂˣ) :
    mass J (line χ) = if J ≤ χ.ker then (Nat.card J : ℂ) else 0 := by
  let := Fintype.ofFinite J
  rw [mass, total_eq]
  split
  · rename_i h
    have hχ (g : J) : line χ g = 1 := by
      rw [line, show χ g = 1 from h g.property, Units.val_one]
    simp [hχ, Nat.card_eq_fintype_card]
  · rename_i h
    obtain ⟨g,hg⟩ : ∃ g : J, line χ g ≠ 1 := by
      by_contra! he
      exact h fun {x} hx => Units.ext (he ⟨x,hx⟩)
    have he : line χ g * (∑ j : J, line χ j) = ∑ j : J, line χ j := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i => by
        simp [line]
    by_contra hn
    exact hg ((mul_eq_right₀ hn).mp he)

namespace Filtration

def restrictTo (F : Filtration G) (H : Subgroup G) : Filtration H where
  lower i := (F.lower i).subgroupOf H
  anti := fun _ _ h => Subgroup.subgroupOf_mono H (F.anti h)
  stop := F.stop
  ends := by
    rw [F.ends]
    ext x
    simp [Subgroup.subgroupOf]

variable (F : Filtration G)

/-- Trace defect divided by the inertia order. -/
def layer (f : G → ℂ) (i : ℕ) : ℂ :=
  (Nat.card (F.lower i) * f 1 - mass (F.lower i) f) / Nat.card (F.lower 0)

def Sw (f : G → ℂ) : ℂ := ∑ i ∈ Finset.range F.stop, F.layer f (i+1)
def Art (f : G → ℂ) : ℂ := F.Sw f + F.layer f 0

theorem layer_line (χ : G →* ℂˣ) (i : ℕ) :
    F.layer (line χ) i = ↑(if F.lower i ≤ χ.ker then 0 else F.slope i) := by
  rw [layer, mass_line]
  split <;> simp [line, slope]

theorem inertia_ne : (Nat.card (F.lower 0) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem sw_line (χ : G →* ℂˣ) : F.Sw (line χ) = ↑(F.swan χ) := by
  simp only [Sw, swan, F.layer_line, Rat.cast_sum]

theorem art_line (χ : G →* ℂˣ) : F.Art (line χ) = ↑(F.artin χ) := by
  rw [Art, F.sw_line, F.layer_line, artin, Rat.cast_add]
  simp [tame, slope]

end Filtration
end LanglandsGaloisGeo.HasseArfSatake
