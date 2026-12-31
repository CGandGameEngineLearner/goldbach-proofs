
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.OperatorTwists
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDModels


/-! Quotient by simultaneous change of basis. Every parameter is realized on
the coordinate plane. An arbitrary plane has the same classification. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open DepthZero
namespace WD.Datum

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {q : ℕ}

theorem exists_model [IsAlgClosed K] (hq : 1 < q) (b : Scale q K) (p : Parameter q K) :
    ∃ D : Datum K (K × K) q, D.Realizes b p := by
  cases p with
  | split p =>
    induction p using Sym2.ind with
    | _ x y =>
      obtain ⟨D, h⟩ := realizePrincipal hq x.2.val x.1 y.2.val y.1 x.2.prop y.2.prop
      exact ⟨D, .split x y h⟩
  | special x =>
    obtain ⟨D, h⟩ := realizeJordan hq x.2.val (x.1 * b.t) x.2.prop
    exact ⟨D, .special x h⟩
  | induced d =>
    obtain ⟨r, o, a, ha, hr, rfl⟩ := d
    obtain ⟨D, h⟩ := realizeInduction hq a r ha
    exact ⟨D, .induced r a ha hr h⟩

abbrev simultaneous (b : Scale q K) : Setoid (Datum K (K × K) q) where
  r D E := D.Isomorphic E
  iseqv := by
    constructor
    · exact fun _ => (isomorphic_iff b).mpr rfl
    · exact fun e => (isomorphic_iff b).mpr ((isomorphic_iff b).mp e).symm
    · exact fun e f => (isomorphic_iff b).mpr (((isomorphic_iff b).mp e).trans
        ((isomorphic_iff b).mp f))

abbrev Classes (b : Scale q K) := Quotient (simultaneous b)

def invariant (b : Scale q K) : Classes b → Parameter q K :=
  Quotient.lift (readParameter b) (fun _ _ h => (isomorphic_iff b).mp h)

theorem invariant_bijective [IsAlgClosed K] (hq : 1 < q) (b : Scale q K) :
    Function.Bijective (invariant b) := by
  constructor
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ D E => exact fun he => Quotient.sound ((isomorphic_iff b).mpr he)
  · intro p
    obtain ⟨D, h⟩ := exists_model hq b p
    exact ⟨Quotient.mk _ D, (D.read_spec b).unique h⟩

/-- Exact bijection for the generator presentation and the four label families. -/
def classEquiv [IsAlgClosed K] (hq : 1 < q) (b : Scale q K) : Classes b ≃ Label b :=
  (Equiv.ofBijective _ (invariant_bijective hq b)).trans (parameterEquiv b).symm

theorem classEquiv_spec [IsAlgClosed K] (hq : 1 < q) (b : Scale q K) (D : Datum K (K × K) q) :
    D.Realizes b (correspond (classEquiv hq b (Quotient.mk _ D))) := by
  change D.Realizes b ((parameterEquiv b) ((parameterEquiv b).symm (D.readParameter b)))
  rw [Equiv.apply_symm_apply]
  exact D.read_spec b

theorem classEquiv_tensor [IsAlgClosed K] (hq : 1 < q) (b : Scale q K)
    (D : Datum K (K × K) q) (x : Tame q K) :
    classEquiv hq b (Quotient.mk _ (D.tensor x)) =
      (classEquiv hq b (Quotient.mk _ D)).twist x := by
  apply correspond_injective
  rw [correspond_twist]
  exact (classEquiv_spec hq b _).unique ((classEquiv_spec hq b D).tensor x)

theorem unique_label (b : Scale q K) (D : Datum K V q) :
    ∃! π : Label b, D.Realizes b (correspond π) := by
  obtain ⟨π, hπ⟩ := correspond_surjective (b := b) (D.readParameter b)
  refine ⟨π, ?_, fun π' h => ?_⟩
  · change D.Realizes b (correspond π)
    rw [hπ]
    exact D.read_spec b
  exact correspond_injective ((h.unique (D.read_spec b)).trans hπ.symm)

/-- The split Tate pair is realized but it is absent from the three-family list. -/
theorem boundary_obstruction [IsAlgClosed K] (hq : 1 < q) (b : Scale q K) :
    ∃ D : Datum K (K × K) q, D.Realizes b (.split (boundary b 1)) ∧
      (∀ p, ¬D.Realizes b (correspond (.principal (b := b) p))) ∧
      (∀ x, ¬D.Realizes b (correspond (.steinberg (b := b) x))) ∧
      (∀ d, ¬D.Realizes b (correspond (.cuspidal (b := b) d))) := by
  obtain ⟨D, h⟩ := exists_model hq b (.split (boundary b 1))
  have hn (π : Label b) (hπ : D.Realizes b (correspond π)) : Label.character 1 = π :=
    correspond_injective (h.unique hπ)
  refine ⟨D, h, ?_, ?_, ?_⟩
  · intro p hp
    cases hn (.principal p) hp
  · intro x hx
    cases hn (.steinberg x) hx
  · intro d hd
    cases hn (.cuspidal d) hd

end WD.Datum
end LanglandsGaloisGeo.LLCGL2Hitchin

