import TorusUni135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}
variable (J : Subgroup (GLPoints m ℂ))
theorem normal_ideal (g : GLPoints m ℂ) (hg : ∀ x ∈ J, g*x*g⁻¹ ∈ J) (p : Reg m ℂ)
    (hp : p ∈ matrixIdeal J) : bind₁ (conjSlots g) p ∈ matrixIdeal J := by
  intro x hx
  rw [conj_eval]
  have e : (fun i : MatrixSlot m => actMatrix g (readBlock (entriesInv x) i.1) i.2.1 i.2.2) =
      entriesInv (g*x*g⁻¹) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g.val * (x⁻¹).val * (g⁻¹).val) i j = ((g*x*g⁻¹)⁻¹).val i j
      rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      rfl
    · rfl
  rw [e]
  exact hp _ (hg x hx)

theorem normal_lie (g : GLPoints m ℂ) (hg : ∀ x ∈ J, g*x*g⁻¹ ∈ J) (Y : Square m) (hy : Y ∈ lieSpace J) :
    actMatrix g Y ∈ lieSpace J := by
  rw [mem_lieSpace] at hy ⊢
  intro p hp
  have h := matrix_diff (bind₁ (conjSlots g) p) Y
  rw [hy _ (normal_ideal J g hg p hp)] at h
  simp_rw [line_conj_eval] at h
  exact (matrix_diff _ _).unique h

variable {Y : Square m} {L : Subgroup (GLPoints m ℂ)}
theorem normal_component (A : OrbitExpansion T Y) (ht : ∀ t, ∀ x ∈ L, T.t t * x * (T.t t)⁻¹ ∈ L)
    (hy : Y ∈ lieSpace L) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace L := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace L _).mp (normal_lie L _ (ht t) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _

  rw [map_smul,smul_eq_mul,mul_comm]

#print axioms normal_component
