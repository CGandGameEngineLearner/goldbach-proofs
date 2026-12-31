import Conjectures.Liuxiv.FunctionFieldQuadraticReciprocity
import Conjectures.Liuxiv.FunctionFieldUnramifiedSquareClasses
import Conjectures.Liuxiv.FunctionFieldEvenConductor

/-!
# Halves of the conductor class

Liu, 2612.0205v1, p. 62, A common Whittaker datum.
The odd-characteristic argument tests the conductor against all quadratic
characters. In characteristic two we transport an even conductor along
the rational orbit. Both constructions preserve a specified divisor class
when a representative is chosen in `realize_root`.
-/

noncomputable section
namespace Liuxiv.FunctionFieldConductorClass
open FunctionFieldQuadraticReciprocity FunctionFieldUnramifiedSquareClasses
open FunctionFieldPicardGroup FunctionFieldCharacterDivisor FunctionFieldAdeleDuality
open FunctionFieldAdelicRiemannRoch FunctionFieldPoleGrowth FunctionFieldIdeleDivisor
open FunctionFieldAdeleCocompact DegreeQuadraticCharacters Filter
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (c : kˣ) (ho : ringChar F ≠ 2) (p : Labels h)
    (χ φ : AddChar (FunctionFieldAdeleRing k F) ℂ) (D E : GlobalFunctionFieldPlace k F →₀ ℤ)
def family : AddChar (ModTwo (DivisorClass h)) ℂ :=
  descend (classChar h (sample h c p) _ ho (sample_divisor h c p))
    (classChar_square h (sample h c p) _ ho (sample_divisor h c p))

theorem family_apply (P : DivisorClass h) :
    family h c ho p (project _ P) =
      classChar h (sample h c p) _ ho (sample_divisor h c p) P := rfl

theorem family_mk :
    family h c ho p (project _ (mk h D)) = value h (sample h c p) D := rfl

theorem family_place (v : GlobalFunctionFieldPlace k F) :
    family h c ho p (project _ (mk h (Finsupp.single v 1))) = symbol h (sample h c p) v :=
  value_place h (sample h c p) v

theorem family_injective (hc : ¬IsSquare c) : Function.Injective (family h c ho) := by
  intro i j hij
  apply (sample_iff h c i j hc).mp
  apply (classChar_equal_iff h _ _ _ _ ho (sample_divisor h c i) (sample_divisor h c j)).mp
  apply AddChar.ext
  intro P
  exact congrArg (fun f : AddChar (ModTwo (DivisorClass h)) ℂ => f (project _ P)) hij

theorem family_bijective (hc : ¬IsSquare c) : Function.Bijective (family h c ho) :=
  complete (picardDegree h) (finite_degree_zero h) _ (family_injective h c ho hc)

theorem family_criterion (hc : ¬IsSquare c) (P : DivisorClass h) :
    (∀ i, family h c ho i (project _ P) = 1) ↔ ∃ Q : DivisorClass h, P = Q+Q :=
  DegreeQuadraticCharacters.criterion (picardDegree h) (finite_degree_zero h) _
    (family_injective h c ho hc) P

theorem sample_conductor (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) : family h c ho p (project _ (mk h D)) = 1 :=
  classChar_conductor h (sample h c p) D _ χ hn hp hl ho hd (sample_divisor h c p)

include ho in
theorem odd_class (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) : ∃ P : DivisorClass h, mk h D = P+P := by
  obtain ⟨a,ha⟩ := nonsquare_constant h ho
  exact (family_criterion h a ho ha _).mp fun i => sample_conductor h a ho i χ D hn hp hl hd

theorem class_eq (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) (hn' : φ ≠ 0) (hp' : principalTrivial h φ)
    (hl' : IsLocallyConstant φ) (he : conductor h φ E) : mk h E = mk h D := by
  obtain ⟨u,_,hu⟩ := same_class h χ φ D E hn hp hl hd hn' hp' hl' he
  exact (mk_eq_iff h E D).mpr ⟨u,hu⟩

theorem class_double (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) : ∃ P : DivisorClass h, mk h D = P+P := by
  by_cases h₂ : ringChar F = 2
  · have : CharP F 2 := h₂ ▸ ringChar.charP F
    obtain ⟨ψ,B,hψ,hpr,hlc,_,hb⟩ := FunctionFieldEvenConductor.exists_even_conductor h
    refine ⟨mk h B, ?_⟩
    rw [class_eq h ψ χ (B+B) D hψ hpr hlc hb hn hp hl hd, map_add]
  · exact odd_class h h₂ χ D hn hp hl hd

-- Take the equality in this order so that the same t acts on the character.
theorem double_iff :
    (∃ P : DivisorClass h, mk h D = P+P) ↔
    ∃ (t : Fˣ) (W : GlobalFunctionFieldPlace k F →₀ ℤ), D + principalDivisor h t = W+W := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨W,rfl⟩ := mk_surjective h P
    rw [← map_add] at hP
    obtain ⟨t,ht⟩ := (mk_eq_iff h _ _).mp hP.symm
    exact ⟨t,W,ht.symm⟩
  · rintro ⟨t,W,ht⟩
    refine ⟨mk h W, ?_⟩
    rw [← map_add]
    exact ((mk_eq_iff h _ _).mpr ⟨t,ht.symm⟩).symm

theorem translate_iff (hd : conductor h χ D) (t : Fˣ) :
    conductor h (orbit h χ t.val) (E+E) ↔ D + principalDivisor h t = E+E :=
  (conductor_translate h χ D (E+E) hd t).trans eq_comm

theorem rescale (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ) :
    ∃ (t : Fˣ) (W : GlobalFunctionFieldPlace k F →₀ ℤ), conductor h (orbit h χ t.val) (W+W) := by
  obtain ⟨B,hB,_⟩ := exists_conductor h χ hn hp hl
  obtain ⟨t,W,ht⟩ := (double_iff h B).mp (class_double h χ B hn hp hl hB)
  exact ⟨t,W,(translate_iff h χ B W hB t).mpr ht⟩

theorem exists_even_conductor :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (B : GlobalFunctionFieldPlace k F →₀ ℤ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧ conductor h ψ (B+B) := by
  obtain ⟨ψ,_,hn,hp,hl,_⟩ := exists_pair h
  obtain ⟨t,W,ht⟩ := rescale h ψ hn hp hl
  exact ⟨_,W,orbit_ne h t ψ hn,orbit_principal h ψ hp t.val,
    orbit_locally_constant h t ψ hl,ht⟩

theorem exists_square_scale :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (b : (FunctionFieldAdeleRing k F)ˣ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧
      (∀ᶠ w in cofinite, ideleGroupEquiv k F b w = 1) ∧
      ∀ w : GlobalFunctionFieldPlace k F,
        (∃ t : w.localField, ψ (atPlace w t) ≠ 1) ∧
        ∀ z : w.localField,
          (localKernel ψ w z ↔ (ideleGroupEquiv k F b w ^ 2).val * z ∈ w.localIntegers) ∧
          (localKernel ψ w ((ideleGroupEquiv k F b w ^ 2).inv * z) ↔ z ∈ w.localIntegers) := by
  obtain ⟨ψ,B,hn,hp,hl,hd⟩ := exists_even_conductor h
  refine ⟨ψ,lift h B,hn,hp,hl,FunctionFieldEvenConductor.almost_all_one h B,fun w => ?_⟩
  exact ⟨local_nontrivial h ψ _ w hd,fun z =>
    ⟨even_conductor h ψ _ B w hd rfl z,FunctionFieldEvenConductor.scale_primitive h ψ B w hd z⟩⟩

abbrev Roots := {P : DivisorClass h // P+P = mk h D}
theorem roots_nonempty (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) : Nonempty (Roots h D) := by
  obtain ⟨P,hP⟩ := class_double h χ D hn hp hl hd
  exact ⟨⟨P,hP.symm⟩⟩

theorem root_order (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) (P : Roots h D) :
    picardDegree h P.val = FunctionFieldRiemannInequality.riemannConstant h - 1 := by
  have e := congrArg (picardDegree h) P.property
  rw [map_add,picardDegree_mk,conductor_degree h χ D hn hp hl hd] at e
  omega

def translate (P : Roots h D) : Torsion (DivisorClass h) ≃ Roots h D where
  toFun t := ⟨P.val+t.val,by
    rw [add_add_add_comm,P.property,(torsion_iff _).mp t.property,add_zero]⟩
  invFun Q := ⟨Q.val-P.val,by
    rw [torsion_iff,sub_add_sub_comm,Q.property,P.property,sub_self]⟩
  left_inv t := Subtype.ext (add_sub_cancel_left _ _)
  right_inv Q := Subtype.ext (add_sub_cancel _ _)

theorem roots_card (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ D) :
    Nat.card (Roots h D) = Nat.card (Torsion (DivisorClass h)) := by
  obtain ⟨P⟩ := roots_nonempty h χ D hn hp hl hd
  exact Nat.card_congr (translate h D P).symm

theorem realize_root (hd : conductor h χ D) (P : Roots h D) :
    ∃ (t : Fˣ) (W : GlobalFunctionFieldPlace k F →₀ ℤ), mk h W = P.val ∧
      conductor h (orbit h χ t.val) (W+W) := by
  obtain ⟨W,hW⟩ := mk_surjective h P.val
  have hw : mk h (W+W) = mk h D := by rw [map_add,hW,P.property]
  obtain ⟨t,ht⟩ := (mk_eq_iff h _ _).mp hw
  exact ⟨t,W,hW,(translate_iff h χ D W hd t).mpr ht.symm⟩

end Liuxiv.FunctionFieldConductorClass
