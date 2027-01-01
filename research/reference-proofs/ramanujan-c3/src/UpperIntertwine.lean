import AxisChart
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem extend_trunc (E : End ℂ V) {n m : ℕ} (h : E^n = 0) (h' : n ≤ m) (t : ℂ) :
    truncated n E t = truncated m E t := by
  apply Finset.sum_subset (Finset.range_mono h')
  intro i _ hi
  have e : n ≤ i := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
  rw [pow_eq_zero_of_le e h,smul_zero]

theorem trunc_intertwine (E F X : End ℂ V) (he : F*X = X*E) {n m : ℕ}
    (hn : E^n = 0) (hm : F^m = 0) (t : ℂ) :
    truncated m F t * X = X * truncated n E t := by
  rw [extend_trunc F hm (le_max_right n m),extend_trunc E hn (le_max_left n m)]
  unfold truncated
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  clear hi
  rw [smul_mul_assoc,mul_smul_comm]
  have h : F^i * X = X * E^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,pow_succ,mul_assoc,he,← mul_assoc,ih,mul_assoc]
  rw [h]

variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
  {P Q : LocalWD D B} {φ ψ : W × SL →* B.G}

theorem upper_intertwine (hp : Completes P φ) (hq : Completes Q ψ)
    (X : End ℂ V) (he : Q.N * X = X * P.N) (t : ℂ) :
    wdValue ψ (1,upper t) * X = X * wdValue φ (1,upper t) := by
  obtain ⟨n,_,hn,hu⟩ := hp.1.2
  obtain ⟨m,_,hm,hv⟩ := hq.1.2
  rw [hu,hv]
  exact trunc_intertwine _ _ _ he hn hm t

def slice (φ : W × SL →* B.G) : SL →* End ℂ V :=
  (wdValue φ).comp (MonoidHom.inr W SL)

theorem slice_right (hp : Completes P φ) (hq : Completes Q ψ)
    (X : End ℂ V) (he : Q.N * X = X * P.N) (g : SL) (t : ℂ) :
    slice ψ (g * upper t) * X * slice φ (g * upper t)⁻¹ =
      slice ψ g * X * slice φ g⁻¹ := by
  have e : slice ψ (upper t) * X = X * slice φ (upper t) := upper_intertwine hp hq X he t
  rw [mul_inv_rev,map_mul,map_mul,mul_assoc _ (slice ψ (upper t)),e]
  simp only [mul_assoc,← map_mul,mul_inv_cancel_left]
