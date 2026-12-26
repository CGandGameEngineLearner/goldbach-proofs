import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildModulus
import Conjectures.CenterManuscripts.FieldPrimaryRank.ResidueSpec

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Witness
open Adic
namespace Residue

abbrev J (H : Type) [Field H] [NumberField H] (n : ℕ) : Ideal (𝓞 H) :=
  Ideal.span {(modulus n : 𝓞 H)}

abbrev Q (H : Type) [Field H] [NumberField H] (n : ℕ) := (𝓞 H) ⧸ J H n

variable {H : Type} [Field H] [NumberField H] {β : H} {l : A} {n : ℕ}

lemma q_card (H : Type) [Field H] [NumberField H] (n : ℕ) :
    Nat.card (Q H n) = modulus n ^ Module.finrank ℚ H := by
  rw [← RingOfIntegers.rank,← Ideal.absNorm_span_natCast,Ideal.absNorm_apply]
  rfl

def res (n : ℕ) (x : H) : Q H n :=
  if h : IsIntegral ℤ x then Ideal.Quotient.mk _ (⟨x,h⟩ : 𝓞 H) else 0

lemma res_iff {x y : H} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    res n x = res n y ↔ Close (modulus n : H) x y := by
  erw [res,res,dite_eq_left hx,dite_eq_left hy,Ideal.Quotient.eq,Ideal.mem_span_singleton,Close]
  have hm : (modulus n:H) ≠ 0 := by exact_mod_cast (mod_pos n).ne'
  constructor
  · rintro ⟨z,hz⟩
    have h : x-y = (modulus n : H) * z := by
      have he := congrArg (algebraMap (𝓞 H) H) hz
      rw [map_mul,map_natCast] at he
      exact he
    rw [h,mul_div_cancel_left₀ _ hm]
    exact z.property
  intro h
  refine ⟨⟨_,h⟩,RingOfIntegers.ext ?_⟩
  change x-y = algebraMap (𝓞 H) H (modulus n:𝓞 H) * _
  rw [map_natCast]
  exact (mul_div_cancel₀ _ hm).symm

lemma res_surj (hb : valid β l) (w : Q H n) :
    ∃ u : A, IsIntegral ℤ (val β u) ∧ res n (val β u) = w := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨u,hu⟩ := (show Function.Surjective (val β) from FieldRect.val_onto β hb.2) x
  refine ⟨u,hu.symm ▸ x.property,?_⟩
  rw [hu,res,dite_eq_left (show IsIntegral ℤ (x:H) from x.property)]
  rfl

end Residue
end Witness

end
end PRank
