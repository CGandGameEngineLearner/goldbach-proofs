import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Defs

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] {n : ℕ}

def D (w : σ → MvPolynomial σ k) : Module.End k (MvPolynomial σ k) :=
    { toFun := fun p => ∑ i, pderiv i p * w i
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }

theorem D_C (w : σ → MvPolynomial σ k) (a : k) : D w (C a) = 0 := by simp [D]

theorem D_X (w : σ → MvPolynomial σ k) (i : σ) : D w (X i) = w i := by classical simp [D, pderiv_X, Pi.single_apply]

theorem D_mul (w : σ → MvPolynomial σ k) (p q : MvPolynomial σ k) : D w (p*q) = D w p*q + p*D w q := by
  simp [D, Derivation.leibniz, Finset.sum_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  ring_nf

theorem eval_D (w : σ → MvPolynomial σ k) (p : MvPolynomial σ k) (x : σ → k) : eval x (D w p) = pd p x (fun i => eval x (w i)) := by simp [D, pd]

theorem pd_C (a : k) (x v : σ → k) : pd (C a) x v = 0 := by simp [pd]

theorem pd_X (i : σ) (x v : σ → k) : pd (X i) x v = v i := by classical simp [pd, pderiv_X, Pi.single_apply]

theorem pd_add (p q : MvPolynomial σ k) (x v : σ → k) : pd (p+q) x v = pd p x v + pd q x v := by simp [pd, add_mul, Finset.sum_add_distrib]

theorem pd_mul (p q : MvPolynomial σ k) (x v : σ → k) : pd (p*q) x v = pd p x v * eval x q + eval x p * pd q x v := by
  simp [pd, Derivation.leibniz, Finset.sum_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  ring_nf

end ODesc
