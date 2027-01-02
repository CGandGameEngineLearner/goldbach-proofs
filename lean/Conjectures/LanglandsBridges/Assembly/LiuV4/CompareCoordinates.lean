import Mathlib
namespace LiuGlobalTransfer
open MvPolynomial
theorem integerValue {B I : Type} [Field B] (O : Subring B) (x : I → B)
    (mem : ∀ i, x i ∈ O) (f : MvPolynomial I ℤ) :
    eval₂ (Int.castRingHom B) x f ∈ O := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact intCast_mem O a
  | add f g hf hg => rw [eval₂_add];exact O.add_mem hf hg
  | mul_X f i hf => rw [eval₂_mul,eval₂_X];exact O.mul_mem hf (mem i)

theorem integerEquiv {B I : Type} [Field B] (γ : B ≃+* B) (x y : I → B)
    (h : ∀ i, y i = γ (x i)) (f : MvPolynomial I ℤ) :
    eval₂ (Int.castRingHom B) y f = γ (eval₂ (Int.castRingHom B) x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂_C,eval₂_C];simp
  | add f g hf hg => rw [eval₂_add,eval₂_add,hf,hg,map_add]
  | mul_X f i hf => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,hf,h,map_mul]

theorem compareCoordinates {B I J G H : Type} [Field B] [Group G] [Group H]
    (x : G → I → B) (y : H → J → B) (e : G ≃* H)
    (fw : ∀ j, ∃ f : MvPolynomial I ℤ, ∀ g, y (e g) j = eval₂ (Int.castRingHom B) (x g) f)
    (bw : ∀ i, ∃ f : MvPolynomial J ℤ, ∀ h, x (e.symm h) i = eval₂ (Int.castRingHom B) (y h) f) :
    (∀ (g : G) (O : Subring B), (∀ i, x g i ∈ O) ↔ ∀ j, y (e g) j ∈ O) ∧
    (∀ (γ : B ≃+* B) (g h : G), (∀ i, x h i = γ (x g i)) ↔
      ∀ j, y (e h) j = γ (y (e g) j)) := by
  constructor
  · intro g O
    constructor
    · intro mem j
      obtain ⟨f,hf⟩ := fw j
      rw [hf]
      exact integerValue O (x g) mem f
    · intro mem i
      obtain ⟨f,hf⟩ := bw i
      have ht := hf (e g)
      rw [e.symm_apply_apply] at ht
      rw [ht]
      exact integerValue O (y (e g)) mem f
  · intro γ g h
    constructor
    · intro eq j
      obtain ⟨f,hf⟩ := fw j
      rw [hf,hf]
      exact integerEquiv γ (x g) (x h) eq f
    · intro eq i
      obtain ⟨f,hf⟩ := bw i
      have ht (z : G) := hf (e z)
      simp only [e.symm_apply_apply] at ht
      rw [ht,ht]
      exact integerEquiv γ (y (e g)) (y (e h)) eq f
#print axioms compareCoordinates
end LiuGlobalTransfer
