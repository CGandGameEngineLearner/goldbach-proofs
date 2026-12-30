import ConjugateRay141
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (L : TorusCoefficients T) (H : Square m)

theorem off_block (h : ∀ t, Phase t → T.t t ∈ isometries H)
    (a b : ↥L.support) (hab : a ≠ b) : blockForm H (L.coeff a) (L.coeff b) = 0 := by
  obtain ⟨t,ht,e⟩ := phase_sep a.val b.val (fun he => hab (Subtype.ext he))
  have he : (T.t t).valᴴ * H * (T.t t).val = H := h t ht
  have eq := L.block_phase H a b t
  rw [he,e,neg_one_smul] at eq
  have z : (2 : ℂ) • blockForm H (L.coeff a) (L.coeff b) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact eq
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem torus_hermitian (h : ∀ t, Phase t → T.t t ∈ isometries H)
    (t : SplitPoints r ℂ) : (T.t t).valᴴ * H = H * (T.t (barT t)).val := by
  let M := torusCoefficients T
  have e (s : SplitPoints r ℂ) (a : ↥M.support) :
      (T.t s).val * M.coeff a = (wtEval a.val s : ℂ) • M.coeff a := by
    ext i j
    rw [M.left_eigen s i j _ a.property,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl
  apply M.block_ext
  intro a b
  have ea : (M.coeff a.val)ᴴ * (T.t t).valᴴ = star (wtEval a.val t : ℂ) • (M.coeff a.val)ᴴ := by
    rw [← conjTranspose_mul,e t a,conjTranspose_smul]
  unfold blockForm
  rw [← Matrix.mul_assoc _ (T.t t).valᴴ,ea,smul_mul_assoc,smul_mul_assoc,
    ← Matrix.mul_assoc _ H (T.t (barT t)).val,Matrix.mul_assoc _ (T.t (barT t)).val,e (barT t) b,mul_smul_comm]
  by_cases hab : a = b
  · subst b
    rw [bar_weight]
    rfl
  have ez := off_block M H h a b hab
  unfold blockForm at ez
  simp only [Matrix.mul_assoc] at ez ⊢
  rw [ez,smul_zero,smul_zero]

#print axioms torus_hermitian
