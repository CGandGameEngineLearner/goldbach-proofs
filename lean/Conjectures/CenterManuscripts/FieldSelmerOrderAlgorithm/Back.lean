import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Nearby

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}
open Adic Geo
variable {r : ℕ} {F : Type} [Field F] [NumberField F]

variable {W : Projective F} {A C : Rows F} {t : Vec F}
def beside (w : Place F) (r : ℕ) (A B : Rows F) :=
  ∀ i j, like w (modulus r) (A i j) (B i j)

lemma near_frame (h : ∀ w : S F (modulus r), ∃ B : Rows F,
    beside w.val r A B ∧ Frame exactP W B) : Frame (probe r) W A := by
  constructor
  · apply local_probe;intro w
    obtain ⟨B,g,e⟩ := h w
    refine ⟨_,?_,e.1⟩
    rintro (i|⟨k,i⟩)
    · exact like.refl _ _ _
    fin_cases k
    · exact g i i
    · exact like.refl _ _ _
    · exact like.refl _ _ _
  intro i
  apply local_probe;intro w
  obtain ⟨B,g,e⟩ := h w
  refine ⟨_,?_,e.2 i⟩
  rintro (a|⟨k,j⟩)
  · exact like.refl _ _ _
  fin_cases k
  · exact g i j
  · exact like.refl _ _ _
  · exact like.refl _ _ _

lemma near_bridge (h : ∀ w : S F (modulus r), ∃ B U : Rows F,
    beside w.val r A B ∧ beside w.val r C U ∧ Bridge exactP W B t U) :
    Bridge (probe r) W A t C := by
  intro i j k l
  apply local_probe;intro w
  obtain ⟨B,U,g,d,e⟩ := h w
  refine ⟨_,?_,e i j k l⟩
  rintro (a|⟨u,b⟩)
  · exact like.refl _ _ _
  fin_cases u
  · exact g i b
  · exact like.refl _ _ _
  · exact d j b

variable {U : Type} [Field U] [NumberField U]
lemma im_integral (f : F →+* U) (x : F) : IsIntegral ℤ (f x) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff f.toIntAlgHom f.injective

lemma back (f : F →+* U) {x : Addr → F} {P : Poly} (h : probe r P (f ∘ x)) :
    probe r P x := by
  intro d hd hx
  have h' (i) := (im_integral f _).mpr (hx i)
  simp only [map_mul,map_natCast] at h'
  have g := h d hd h'
  have ht : f (run x P) = run (f ∘ x) P := by
    clear h g
    induction P using MvPolynomial.induction_on with
    | C z => rw [run_C,run_C,map_intCast]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,run_X,run_X];rfl
  unfold Test
  apply (im_integral f _).mp
  rw [map_div₀,map_mul,map_pow,map_natCast,map_natCast,ht]
  exact g

lemma bundle_map (f : F →+* U) (v b z : Vec F) :
    f ∘ bundle W v b z = bundle (W.map f) (f ∘ v) (f ∘ b) (f ∘ z) := by
  funext x
  rcases x with i|⟨i,j⟩ <;> fin_cases i <;> rfl

lemma back_frame (f : F →+* U) (h : Frame (probe r) (W.map f) (move f A)) :
    Frame (probe r) W A := by
  have hz : f ∘ (0 : Vec F) = 0 := funext fun _ => map_zero f
  constructor
  · apply back f;rw [bundle_map,hz];exact h.1
  intro i
  apply back f;rw [bundle_map,hz];exact h.2 i

lemma back_bridge (f : F →+* U)
    (h : Bridge (probe r) (W.map f) (move f A) (f ∘ t) (move f C)) :
    Bridge (probe r) W A t C := by
  intro i j k l
  apply back f;rw [bundle_map];exact h i j k l
end Places

end
end SelOrder
