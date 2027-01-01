import CommonVector
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

def period (G : End K V) := (Nat.card {a : K | G.HasEigenvalue a}).factorial

theorem shear_period (D G X : End K V) (hd : Function.Injective D) (hg : Function.Injective G)
    (hx : Function.Injective X) (hc : Commute D G) (he : G * X = X * D * G)
    (hm : Commute D X) (z : K) (hz : D.HasEigenvalue z) : z ^ period G = 1 := by
  obtain ⟨a,v,hv,hdv,hgv⟩ := common_vector D G hc z hz
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hgv
    exact hv (hg (hgv.trans (map_zero G).symm))
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hdv
    exact hv (hd (hdv.trans (map_zero D).symm))
  apply finite_powers _ G.finite_hasEigenvalue z a ha hn
  intro m
  suffices ∃ w : V, w ≠ 0 ∧ D w = z • w ∧ G w = (a * z ^ m) • w by
    obtain ⟨w,h,h',e⟩ := this
    exact End.hasEigenvalue_of_hasEigenvector (x := w) ⟨End.mem_eigenspace_iff.mpr e,h⟩
  induction m with
  | zero => exact ⟨v,hv,hdv,by simpa using hgv⟩
  | succ m ih =>
    obtain ⟨w,hw,h₁,h₂⟩ := ih
    refine ⟨X w,fun e => hw (hx (e.trans (map_zero X).symm)),?_,?_⟩
    · rw [show D (X w) = X (D w) from DFunLike.congr_fun hm.eq w,h₁,map_smul]
    · rw [show G (X w) = X (D (G w)) from DFunLike.congr_fun he w,h₂,map_smul,h₁,
        map_smul,map_smul,smul_smul,pow_succ,mul_assoc]
