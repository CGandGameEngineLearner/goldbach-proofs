import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.PD

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

theorem chain (w : σ → MvPolynomial τ k) (p : MvPolynomial σ k) (x v : τ → k) :
    pd (bind₁ w p) x v = pd p (fun i => eval x (w i)) (fun i => pd (w i) x v) := by
  have he (q : MvPolynomial σ k) : eval x (bind₁ w q) = eval (fun i => eval x (w i)) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  induction p using MvPolynomial.induction_on with
  | C a => simp [pd_C]
  | add p q h g => simp [pd_add, h, g]
  | mul_X p i h => rw [map_mul, pd_mul, pd_mul, h, he, he, bind₁_X_right, pd_X]

theorem pd_sum {ι : Type} (s : Finset ι) (w : ι → MvPolynomial σ k) (x v : σ → k) :
    pd (∑ i ∈ s, w i) x v = ∑ i ∈ s, pd (w i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd]
  | insert a s h ih => rw [Finset.sum_insert h, pd_add, ih, Finset.sum_insert h]

theorem trans {S : Set (τ → k)} {T : Set (σ → k)} {x v : τ → k}
    (w : σ → MvPolynomial τ k)
    (hs : ∀ y ∈ S, (fun i => eval y (w i)) ∈ T) (ht : Tang S x v) :
    Tang T (fun i => eval x (w i)) (fun i => pd (w i) x v) := by
  intro p hp
  rw [← chain]
  apply ht
  intro y hy
  have he : eval y (bind₁ w p) = eval (fun i => eval y (w i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  exact he.trans (hp _ (hs _ hy))

def DX (A : Mat k n) : Module.End k (MvPolynomial (IX n) k) := D fun i => ∑ j, X (i.1,j) * C (A j i.2)

theorem DX_C (A : Mat k n) (a : k) : DX A (C a) = 0 := D_C _ _

theorem DX_X (A : Mat k n) (i : IX n) : DX A (X i) = ∑ j, X (i.1,j) * C (A j i.2) := D_X _ _

theorem DX_mul (A : Mat k n) (p q : MvPolynomial (IX n) k) : DX A (p*q) = DX A p*q + p*DX A q := D_mul _ _ _

theorem eval_DX (A : Mat k n) (p : MvPolynomial (IX n) k) (g : Mat k n) : eval (mat g) (DX A p) = pd p (mat g) (mat (g*A)) := by
  unfold DX
  rw [eval_D]
  simp [mat]
  rfl

theorem leftTan {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (h : A ∈ alg H) (g : H) :
    Tang (pts H) (mat g.val.val) (mat (g.val.val*A)) := by
  let w : IX n → MvPolynomial (IX n) k := fun i => ∑ j, C (g.val.val i.1 j) * X (j,i.2)
  have he (M : Mat k n) : (fun i => eval (mat M) (w i)) = mat (g.val.val*M) := by
    funext i
    simp [w, mat, Matrix.mul_apply]
  have ht := trans (S := pts H) (T := pts H) (x := mat 1) (v := mat A) w
    (by rintro _ ⟨u,rfl⟩; exact ⟨g*u,(he _).symm⟩) h
  have hd : (fun i => pd (w i) (mat 1) (mat A)) = mat (g.val.val*A) := by
    funext i
    simp [w, pd_sum, pd_mul, pd_C, pd_X, mat, Matrix.mul_apply]
  rwa [he, mul_one, hd] at ht

theorem DX_Van {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (h : A ∈ alg H) (p : MvPolynomial (IX n) k) (hp : Van (pts H) p) : Van (pts H) (DX A p) := by
  rintro _ ⟨g,rfl⟩
  rw [eval_DX]
  exact leftTan h g p hp

end ODesc
