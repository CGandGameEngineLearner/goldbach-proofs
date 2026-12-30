import TorusDiagonal
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem diagonal_conjugate (T : TorusChart r H) (x g : H) (t : SplitPoints r K)
    (h : g * x * g⁻¹ = ⟨T.t t,T.inside ⟨t,rfl⟩⟩) :
    (⨆ z : K, End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ := by
  let A : End K (Fin n → K) := Matrix.toLin' x.val.val
  let B : End K (Fin n → K) := Matrix.toLin' (T.t t).val
  let f := Matrix.toLin' g.val.val
  have hi : Function.Injective f := by
    have l : Matrix.toLin' g.val.inv ∘ₗ f = 1 := by
      rw [show f = Matrix.toLin' g.val.val from rfl,← Matrix.toLin'_mul,
        g.val.inv_val,Matrix.toLin'_one]
      rfl
    exact Function.LeftInverse.injective (g := Matrix.toLin' g.val.inv)
      (fun v => DFunLike.congr_fun l v)
  have hf (v) : f (A v) = B (f v) := by
    have eq : g.val * x.val = T.t t * g.val := by
      have e := congrArg Subtype.val (congrArg (fun y : H => y * g) h)
      simpa only [mul_assoc,inv_mul_cancel,mul_one,Subgroup.coe_mul] using e
    have q : f ∘ₗ A = B ∘ₗ f := by
      unfold f A B
      rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul]
      exact congrArg (fun y : GLPoints n K => Matrix.toLin' y.val) eq
    exact DFunLike.congr_fun q v
  apply top_unique
  intro x _
  have hx : f x ∈ ⨆ z : K, B.eigenspace z := by
    rw [show (⨆ z : K, B.eigenspace z) = ⊤ from torus_diagonal T t]
    exact Submodule.mem_top
  obtain ⟨s,hs⟩ := (Submodule.mem_iSup_iff_exists_finset (p := B.eigenspace)).mp hx
  exact (Submodule.mem_iSup_iff_exists_finset (p := A.eigenspace)).mpr
    ⟨s,reflect_band A B f hi hf s x hs⟩
