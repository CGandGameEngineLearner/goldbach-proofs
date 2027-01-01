import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Unique
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Add

namespace MG

variable {A F V : Type} [CommRing A] [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : V →ₗ[ℂ] ℂ)

noncomputable def wt (k : ℕ) (v : V) (x : G A n) :=
  ((ψ (adj k x))⁻¹ : ℂˣ).val * e (π x v)

noncomputable def P (k : ℕ) (μ : (G A n → ℂ) →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  { toFun := fun v => μ (wt ψ π e k v)
    map_add' := by
      intro x y
      change μ _ = μ _ + μ _
      rw [← map_add]
      congr 1; funext g
      simp [wt,mul_add]
    map_smul' := by
      intro c v
      change μ _ = c • μ _
      rw [← map_smul]
      congr 1; funext g
      simp [wt,mul_left_comm] }

theorem beta (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) : ψ 0 = 1 := by
  have h := ha 0 0
  simp only [zero_add] at h
  exact (mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← h,mul_one]))

theorem extP {k : ℕ} {μ ρ : (G A n → ℂ) →ₗ[ℂ] ℂ} (v : V)
    (h : μ (wt ψ π e k v) = ρ (wt ψ π e k v)) :
    P ψ π e k μ v = P ψ π e k ρ v := h

theorem shiftT {k : ℕ} {μ : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T k) μ) (h : G A n) (hh : Rows k h) (hi : Rows k h⁻¹) :
    avg (T k) (shift μ (fun x => h*x*h⁻¹)) := by
  refine ⟨hμ.1,fun f hf => hμ.2.1 _ (fun x hx => hf _ (conj k h hh hi x hx).1),?_⟩
  intro u hu f
  have hu' := (conj k h⁻¹ hi (by simpa using hh) u hu).1
  simpa only [shift,LinearMap.coe_mk,AddHom.coe_mk,inv_inv,mul_assoc,mul_inv_cancel,
    inv_mul_cancel,mul_one,one_mul] using hμ.2.2 _ hu' (fun x => f (h*x*h⁻¹))

theorem covP [Field F] [Algebra F A] {k : ℕ}
    (he : ∀ h, Rat F h → ∀ v, e (π h v) = e v)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T k) μ)
    (hu : ∀ ρ, avg (T k) ρ → ∀ v, P ψ π e (k+1) μ v = P ψ π e (k+1) ρ v)
    (h : G A n) (hr : Rat F h) (hh : Rows k h) (hi : Rows k h⁻¹) (v : V) :
    P ψ π e (k+1) μ (π h v) = P ψ π e (k+1) μ v := by
  rw [hu _ (shiftT hμ h hh hi)]
  change μ (fun x => wt ψ π e (k+1) (π h v) (h*x*h⁻¹)) = μ _
  apply agree hμ
  intro x hx
  simp only [wt,(conj k h hh hi x hx).2, ← Module.End.mul_apply,← map_mul,
    inv_mul_cancel_right]
  rw [map_mul,Module.End.mul_apply,he h hr]

theorem sameAdj (j : Fin n) (k : ℕ) (hk : j.val ≤ k) (hk' : k ≤ j.val+1)
    {y : G A n} (hy : T j.val y) : adj k y = adj (j.val+1) y := by
  unfold adj
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> try rfl
  · rw [hy.2 i t (by omega), Matrix.one_apply_ne (by omega)]
  · omega

theorem colP (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (j : Fin n) (hj : 0 < j.val) (k : ℕ) (hk : j.val ≤ k) (hk' : k ≤ j.val+1)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T j.val) μ)
    (ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ) (v : V) :
    P ψ π e k (pair ν μ (fun y x => y * col j x)) v =
    ν (fun x => ((ψ (if k ≤ j.val then x ⟨j.val-1,by omega⟩ else 0))⁻¹ : ℂˣ).val *
      P ψ π e (j.val+1) μ (π (col j x) v)) := by
  change ν (fun x => μ (fun y => wt ψ π e k v (y*col j x))) = _
  congr 1; funext x
  change μ _ = _ * μ (wt _ _ _ _ _)
  rw [← smulM]
  apply agree hμ
  intro y hy
  simp only [wt,mulAdj k hy.1 (colN j x),sameAdj j k hk hk' hy,colAdj j x k hj,
    ha,mul_inv_rev,Units.val_mul,map_mul,Module.End.mul_apply,mul_assoc]

theorem zeroP (r : ℕ)
    {μ ν : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T (r-1)) μ) (hν : avg (R r) ν)
    (hz : ∀ v, ν (fun u => e (π u v)) = 0) (v : V) :
    P ψ π e (r+1) (pair μ ν (fun u t => u*t)) v = 0 := by
  change μ (fun t => ν (fun u => wt ψ π e (r+1) v (u*t))) = 0
  apply hμ.2.1
  intro t ht
  calc
    _ = ν (fun u => ((ψ (adj (r+1) t))⁻¹ : ℂˣ).val * e (π u (π t v))) := by
      apply agree hν
      intro u hu
      simp only [wt,mulAdj _ (rad r hu).1 ht.1,(rad r hu).2,zero_add,
        map_mul,Module.End.mul_apply]
    _ = _ := by rw [smulM,hz,mul_zero]

theorem finalP (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg N μ) (u : G A n) (hu : N u) (v : V) :
    P ψ π e 1 μ (π u v) = (ψ (adj 1 u) : ℂ) * P ψ π e 1 μ v := by
  change μ _ = _ * μ (wt _ _ _ _ _)
  rw [← hμ.2.2 u hu (wt ψ π e 1 v),← smulM]
  apply agree hμ
  intro x hx
  simp only [wt,mulAdj 1 hx hu,ha,mul_inv_rev,map_mul,Module.End.mul_apply,
    ← mul_assoc,← Units.val_mul,mul_inv_cancel,one_mul]
end MG