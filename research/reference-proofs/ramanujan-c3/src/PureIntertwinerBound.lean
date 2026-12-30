import FrobControl
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem iterate_intertwine (A B : (End ℂ V)ˣ) (X : End ℂ V) (a : ℂ)
    (h : B.val * X = a • (X * A.val)) (n : ℕ) :
    B.val ^ n * X * (A⁻¹).val ^ n = a^n • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : B.val * X * (A⁻¹).val = a • X := by
      rw [h,smul_mul_assoc,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    rw [pow_succ B.val,pow_succ' (A⁻¹).val,mul_assoc _ B.val,mul_assoc (B.val ^ n),
      ← mul_assoc (B.val * X),e,smul_mul_assoc,mul_smul_comm,← mul_assoc,ih,smul_smul,pow_succ']

theorem scalar_bound (X : End ℂ V) (hx : X ≠ 0) (a : ℂ)
    (h : controlled boundedSeq (fun n => a^n • X)) : ‖a‖ ≤ 1 := by
  have hn : ∃ v, X v ≠ 0 := by
    by_contra! h0
    exact hx (LinearMap.ext h0)
  obtain ⟨v,hv⟩ := hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨c,hc⟩ := h v l
  by_contra! ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c ha
  exact hn.not_ge (by simpa [LinearMap.smul_apply,hl,norm_pow] using hc n)

theorem pure_intertwiner_bound : PureBoundGoal := by
  intro W V _ _ _ _ _ D B P Q hp hq X a hx he ha
  obtain ⟨φ,hp,bp⟩ := hp
  obtain ⟨ψ,hq,bq⟩ := hq
  have h := frob_control hp hq X he bp bq
  simp_rw [iterate_intertwine (P.r D.frob).val (Q.r D.frob).val X a ha] at h
  exact scalar_bound X hx a h
