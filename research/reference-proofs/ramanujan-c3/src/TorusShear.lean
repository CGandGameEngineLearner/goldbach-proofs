import ShearOrder
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] {m r : ℕ} {J : Subgroup (GLPoints m K)} {T : TorusChart r J}

theorem split_divisible (d : ℕ) (hd : 0 < d) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, s ^ d = t := by
  choose x h using fun i => IsAlgClosed.exists_pow_nat_eq (t i : K) hd
  have hn (i) : x i ≠ 0 := by
    intro e
    exact (t i).ne_zero (by rw [← h i,e,zero_pow hd.ne'])
  exact ⟨fun i => Units.mk0 (x i) (hn i),funext fun i => Units.ext (by
    rw [Pi.pow_apply,Units.val_pow_eq_pow_val]; exact h i)⟩

theorem normalizer_shear (g : GLPoints m K) (δ : SplitPoints r K →* SplitPoints r K)
    (hz : ∀ t, δ (δ t) = 1) (h : ∀ t, g * T.t t * g⁻¹ = T.t (t * δ t)) :
    ∀ t, δ t = 1 := by
  let e : GLPoints m K ≃* (End K (Fin m → K))ˣ := Matrix.GeneralLinearGroup.toLin
  intro t
  obtain ⟨s,rfl⟩ := split_divisible (period (e g).val) (Nat.factorial_pos _) t
  have hc : Commute (T.t (δ s)) g := by
    have eq := h (δ s)
    rw [hz,mul_one] at eq
    exact (mul_inv_eq_iff_eq_mul.mp eq).symm
  have he : g * T.t s = T.t s * T.t (δ s) * g := by
    rw [← map_mul,← h,mul_assoc _ g⁻¹,inv_mul_cancel,mul_one]
  have hm : Commute (T.t (δ s)) (T.t s) := (Commute.all _ _).map T.t
  have hd : (⨆ z : K, (e (T.t (δ s))).val.eigenspace z) = ⊤ :=
    TorusSpectrum.torus_diagonal T (δ s)
  apply T.injective
  apply e.injective
  rw [map_pow,map_pow,map_pow,map_one,map_one]
  exact shear_order _ _ (e (T.t s)) (hc.map e) (by simp only [← map_mul,he]) (hm.map e) hd
