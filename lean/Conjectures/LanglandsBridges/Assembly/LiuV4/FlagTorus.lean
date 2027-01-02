import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagSplitRoute
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
namespace LiuGlobalTransfer
open Parabolic Parabolic.Hull ICv
set_option maxHeartbeats 8000000
variable {F : Type} [Field F] {n r : ℕ}
theorem integerDefined {G : Subgroup (U n (AlgebraicClosure F))}
    {S : Set (MvPolynomial (Z (Fin n)) ℤ)}
    (eq : ∀ x, x ∈ G ↔ good S x) : Defined F G := by
  classical
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp|hz
  · let _ : Fact (ringChar F).Prime := ⟨hp⟩
    exact primeEquations (F:=F) (ringChar F) eq
  · let _ : CharP F 0 := hz ▸ ringChar.charP F
    let _ : CharZero F := CharP.charP_to_charZero F
    intro f hf
    exact Ideal.subset_span ⟨hf,fun i => Algebra.IsSeparable.isSeparable F _⟩

theorem torusFlag {G : Subgroup (U n (AlgebraicClosure F))}
    {w : Fin n → TcV.X r} (gm : TcV.Model G w) (dg : Defined F G)
    (deg : Fin n → ℤ) (Q : Subgroup (U n (AlgebraicClosure F))) (le : Q ≤ G) :
    (MaxSolv G Q ∧ Defined F Q) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:G,x.val∈Q ↔ ∀ i j,deg i < deg j → (c.val.inv*x.val.val*c.val.val) i j=0)) := by
  have comm (x y : G) : x * y = y * x := by
    obtain ⟨u,hu⟩ := (TcV.classification gm x.val).mp x.property
    obtain ⟨v,hv⟩ := (TcV.classification gm y.val).mp y.property
    apply Subtype.ext
    apply Units.ext
    change x.val.val*y.val.val = y.val.val*x.val.val
    rw [hu,hv]
    unfold TcV.T
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have el : Eligible G G := ⟨le_rfl,Group.isSolvable_of_comm comm,
    fun x hx => gm.2.1 x hx,gm.1⟩
  have flag (c x : G) (i j : Fin n) (lt : deg i < deg j) :
      (c.val.inv*x.val.val*c.val.val) i j=0 := by
    let y := c⁻¹*x*c
    obtain ⟨t,ht⟩ := (TcV.classification gm y.val).mp y.property
    change y.val.val i j = 0
    rw [ht]
    exact Matrix.diagonal_apply_ne _ (fun h => lt.ne (congrArg deg h))
  constructor
  · rintro ⟨⟨_,mx⟩,_⟩
    have he := mx G el le
    refine ⟨1,?_,fun x => ⟨fun _ => flag 1 x,fun _ => he ▸ x.property⟩⟩
    intro i j
    change IsSeparable F ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) i j)
    rw [Matrix.one_apply]
    split
    · simpa using (isSeparable_algebraMap (K:=AlgebraicClosure F) (1:F))
    · simpa using (isSeparable_algebraMap (K:=AlgebraicClosure F) (0:F))
  · rintro ⟨c,_,h⟩
    have e : Q = G := le_antisymm le fun x hx => (h ⟨x,hx⟩).mpr (flag c _)
    rw [e]
    exact ⟨⟨el,fun A hA h => le_antisymm hA.1 h⟩,dg⟩
#print axioms integerDefined
#print axioms torusFlag
end LiuGlobalTransfer
