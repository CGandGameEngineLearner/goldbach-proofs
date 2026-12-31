import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.PD
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.DX

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

private theorem ft_lift {ι : Type} (a : ι → σ → k) (b : ι → τ → k)
    (x v : σ → k) (y u : τ → k) (N : τ → MvPolynomial σ k) (d : MvPolynomial σ k)
    (he : ∀ g i, eval (a g) (N i) = eval (a g) d * b g i)
    (hd : eval x d = 1) (hn : ∀ i, eval x (N i) = y i)
    (hp : ∀ i, pd (N i) x v = pd d x v * y i + u i)
    (p : MvPolynomial τ k) :
    ∃ P Q : MvPolynomial σ k,
      (∀ g, eval (a g) P = eval (a g) Q * eval (b g) p) ∧
      eval x Q = 1 ∧ eval x P = eval y p ∧
      pd P x v = pd Q x v * eval y p + pd p y u := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, C 1, by simp, by simp, by simp, by rw [pd_C, pd_C, pd_C, zero_mul, zero_add]⟩
  | add p q ih jh =>
    obtain ⟨P,Q,h,hQ,hP,h'⟩ := ih
    obtain ⟨R,S,r,hS,hR,r'⟩ := jh
    refine ⟨P*S+Q*R,Q*S,?_,by simp [hQ,hS],by simp [hP,hR,hQ,hS],?_⟩
    · intro g
      rw [map_add, map_mul, map_mul, map_mul, map_add, h, r]
      ring
    rw [pd_add, pd_mul, pd_mul, pd_mul, h', r', hQ, hP, hS, hR, map_add, pd_add]
    ring
  | mul_X p i ih =>
    obtain ⟨P,Q,h,hQ,hP,h'⟩ := ih
    refine ⟨P*N i,Q*d,?_,by simp [hQ,hd],by simp [hP,hn],?_⟩
    · intro g
      rw [map_mul, map_mul, map_mul, h, he, eval_X]
      ring
    rw [pd_mul, pd_mul, pd_mul, h', hQ, hP, hd, hn, hp, map_mul, eval_X, pd_X]
    ring

private def ftX (k : Type) [Field k] (n : ℕ) : Mat (MvPolynomial (IX n) k) n :=
  Matrix.of fun i j => X (i,j)

private theorem ft_ev (A : Mat k n) : (eval (mat A)).mapMatrix (ftX k n) = A := by
  ext i j
  simp [RingHom.mapMatrix_apply, ftX, mat]

private def ftN (B : Mat k n) := ftX k n * C.mapMatrix B * (ftX k n).adjugate

private theorem ft_ne (B A : Mat k n) :
    (eval (mat A)).mapMatrix (ftN B) = A * B * A.adjugate := by
  have hc : (eval (mat A)).mapMatrix (C.mapMatrix B) = B := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  rw [ftN, map_mul, map_mul, hc, RingHom.map_adjugate, ft_ev]

private theorem ft_n1 (B : Mat k n) (i j : Fin n) :
    eval (mat 1) (ftN B i j) = B i j := by
  have h := ft_ne B 1
  rw [one_mul, Matrix.adjugate_one, mul_one] at h
  exact congrArg (fun M => M i j) h

private theorem ft_nu (B : Mat k n) (g : (Mat k n)ˣ) (i j : Fin n) :
    eval (mat g.val) (ftN B i j) =
      eval (mat g.val) (ftX k n).det * (g.val * B * (↑(g⁻¹) : Mat k n)) i j := by
  have h := ft_ne B g.val
  have ha : g.val.adjugate = g.val.det • (↑(g⁻¹) : Mat k n) := by
    calc
      _ = g.val.adjugate * g.val * (↑(g⁻¹) : Mat k n) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [ha, mul_smul_comm] at h
  rw [RingHom.map_det, ft_ev]
  exact congrArg (fun M => M i j) h

private theorem ft_der (B Y : Mat k n) (i j : Fin n) :
    pd (ftN B i j) (mat 1) (mat Y) =
      pd (ftX k n).det (mat 1) (mat Y) * B i j + (Y * B - B * Y) i j := by
  have hm : ftN B * ftX k n = (ftX k n).det • (ftX k n * C.mapMatrix B) := by
    rw [ftN, mul_assoc, Matrix.adjugate_mul, mul_smul_comm, mul_one]
  have he := congrArg (fun M => M i j) hm
  simp only [Matrix.smul_apply, smul_eq_mul] at he
  have h := congrArg (fun p => pd p (mat 1) (mat Y)) he
  rw [pd_mul, RingHom.map_det, ft_ev, Matrix.det_one, Matrix.mul_apply, Matrix.mul_apply,
    pd_sum, pd_sum, map_sum] at h
  simp only [pd_mul, map_mul, ft_n1, ftX, Matrix.of_apply, eval_X, pd_X, mat,
    RingHom.mapMatrix_apply, Matrix.map_apply, pd_C, eval_C, Matrix.one_apply,
    mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one, add_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (eq_sub_of_add_eq h).trans (by unfold ftX; ring)

private theorem ft_tan (H : Subgroup (Mat k n)ˣ) (B : Fin m → Mat k n)
    (Y : Mat k n) (hy : Y ∈ alg H) (g : H) :
    Tang (orb H B) (tup (conjT g.val B)) (tup fun i =>
      Y * conjT g.val B i - conjT g.val B i * Y) := by
  let A := conjT g.val B
  intro p hp
  obtain ⟨P,Q,he,_,_,hd⟩ := ft_lift (fun r : H => mat r.val.val)
    (fun r => tup (conjT r.val A)) (mat 1) (mat Y) (tup A)
    (tup fun i => Y * A i - A i * Y) (fun i => ftN (A i.1) i.2.1 i.2.2)
    (ftX k n).det (fun r i => ft_nu _ _ _ _) (by rw [RingHom.map_det, ft_ev, Matrix.det_one])
    (fun i => ft_n1 _ _ _) (fun i => ft_der _ _ _ _) p
  have hv : Van (pts H) P := by
    rintro _ ⟨r,rfl⟩
    have hg : conjT r.val A = conjT (r*g).val B := by
      funext i
      simp [A, conjT, mul_assoc]
    rw [he r, hg, hp _ ⟨r*g,rfl⟩, mul_zero]
  have hz := hy P hv
  have ha : eval (tup A) p = 0 := hp _ ⟨g,rfl⟩
  rw [ha, mul_zero, zero_add] at hd
  exact hd.symm.trans hz

theorem fieldT {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (B : Fin m → Mat k n) (Y : Mat k n) (hy : Y ∈ alg H) :
    ∃ w : TX n m → MvPolynomial (TX n m) k,
      (∀ i, eval (tup B) (w i) = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2) ∧
      ∀ x ∈ orb H B, Tang (orb H B) x (fun i => eval x (w i)) := by
  let w : TX n m → MvPolynomial (TX n m) k := fun i =>
    (∑ j, C (Y i.2.1 j) * X (i.1,j,i.2.2)) - ∑ j, X (i.1,i.2.1,j) * C (Y j i.2.2)
  have he (A : Fin m → Mat k n) :
      (fun i => eval (tup A) (w i)) = tup (fun i => Y * A i - A i * Y) := by
    funext i
    simp [w, tup, Matrix.mul_apply]
  refine ⟨w, fun i => congrFun (he B) i, ?_⟩
  rintro _ ⟨g,rfl⟩
  rw [he]
  exact ft_tan H B Y hy g

end ODesc
