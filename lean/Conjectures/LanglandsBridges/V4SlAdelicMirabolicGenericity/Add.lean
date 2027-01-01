import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Layer
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Avg
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Mean

namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

private theorem joinT {r : ℕ} {x y : G A n} (hx : T r x) (hy : T r y) :
    T r (x*y) := by
  refine ⟨mulN hx.1 hy.1,?_⟩
  intro i j hj
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [fun k => hy.2 k j (by omega), Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact hx.2 i j hj

theorem addAvg (j : Fin n) (hj : 0 < j.val) {μ : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T j.val) μ) {ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ}
    (hν : plus ν) : avg (T (j.val-1)) (pair ν μ (fun y x => y * col j x)) := by
  refine ⟨?_,?_,?_⟩
  · change ν (fun _ => μ (fun _ => 1)) = 1
    simp only [hμ.1,hν.1]
  · intro f hf
    change ν (fun x => μ (fun y => f (y * col j x))) = 0
    have hz (x : Fin j.val → A) : μ (fun y => f (y * col j x)) = 0 := by
      apply hμ.2.1
      intro y hy
      apply hf
      refine joinT ⟨hy.1,fun i k h => hy.2 i k (by omega)⟩ ⟨colN _ _,?_⟩
      intro i k h
      rw [colVal,if_neg (show k ≠ j by omega),add_zero]
    simp only [hz]
    exact map_zero ν
  · intro z hz f
    obtain ⟨a,ha⟩ := merge j hj z hz
    change ν (fun b => μ (fun y => f (y * col j b * z))) =
      ν (fun b => μ (fun y => f (y * col j b)))
    refine Eq.trans ?_ (hν.2 a (fun b => μ (fun y => f (y * col j b))))
    congr 1
    funext b
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      hμ.2.2 _ (ha b) (fun y => f (y * col j (b+a)))

theorem rad (r : ℕ) {u : G A n} (h : R r u) : N u ∧ adj (r+1) u = 0 := by
  constructor
  · exact fun i k hik => h i k (by omega)
  · unfold adj
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    split
    · rw [h i k (by omega), Matrix.one_apply_ne (by omega)]
    · rfl

theorem vanishAvg (r : ℕ) {μ ν : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T (r-1)) μ)
    (hν : avg (R r) ν) : avg (T (r-1)) (pair μ ν (fun u t => u*t)) := by
  refine ⟨?_,?_,?_⟩
  · change μ (fun _ => ν (fun _ => 1)) = 1
    simp only [hν.1,hμ.1]
  · intro f hf
    apply hμ.2.1
    intro t ht
    apply hν.2.1
    intro u hu
    apply hf
    exact joinT ⟨(rad r hu).1,fun i k hk => hu i k (by omega)⟩ ht
  · intro z hz f
    change μ (fun t => ν (fun u => f (u * t * z))) =
      μ (fun t => ν (fun u => f (u * t)))
    simpa only [mul_assoc] using hμ.2.2 z hz (fun t => ν (fun u => f (u * t)))

end MG
