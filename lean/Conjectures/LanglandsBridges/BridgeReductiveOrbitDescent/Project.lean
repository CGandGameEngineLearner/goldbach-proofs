import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Defs

noncomputable section
namespace ODesc
variable {k : Type} [Field k] {n : ℕ}

private def tracePair (S : Submodule k (Mat k n)) :
    Mat k n →ₗ[k] Module.Dual k S where
  toFun X :=
    { toFun := fun Z => Matrix.trace (X * Z.val)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp }
  map_add' := by
    intro X Y
    ext Z
    simp [add_mul]
  map_smul' := by
    intro c X
    ext Z
    simp

private theorem tpApply (S : Submodule k (Mat k n)) (X : Mat k n) (Y : S) :
    tracePair S X Y = Matrix.trace (X * Y.val) := rfl

private theorem dualSurj {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L : V →ₗ[k] Module.Dual k V) (h : ∀ v, (∀ w, L v w = 0) → v = 0) :
    Function.Surjective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (Subspace.dual_finrank_eq (K := k) (V := V)).symm).mp
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  exact h v fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w

private theorem traceSplit (S : Submodule k (Mat k n))
    (ht : ∀ X ∈ S, (∀ Y ∈ S, Matrix.trace (X * Y) = 0) → X = 0) (X : Mat k n) :
    ∃ Y ∈ S, ∀ Z ∈ S, Matrix.trace ((X - Y) * Z) = 0 := by
  let L := (tracePair S).comp S.subtype
  have hs : Function.Surjective L := by
    apply dualSurj
    intro W h
    apply Subtype.ext
    apply ht W.val W.property
    intro Z hZ
    simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using h ⟨Z,hZ⟩
  obtain ⟨Y, hY⟩ := hs (tracePair S X)
  refine ⟨Y.val, Y.property, fun Z hZ => ?_⟩
  rw [sub_mul, Matrix.trace_sub, sub_eq_zero]
  simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using
    (LinearMap.congr_fun hY ⟨Z,hZ⟩).symm

theorem project {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hi : ∀ g : H, ∀ X ∈ alg H, g.val.val * X * (↑(g.val⁻¹) : Mat k n) ∈ alg H)
    (ht : ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0)
    (X : Mat k n) :
    ∃ Y ∈ alg H, ∀ g : H,
      (X * g.val.val - g.val.val * X) * (↑(g.val⁻¹) : Mat k n) ∈ alg H →
      X * g.val.val - g.val.val * X = Y * g.val.val - g.val.val * Y := by
  obtain ⟨Y, hY, ho⟩ := traceSplit (alg H) ht X
  refine ⟨Y, hY, fun g hg => ?_⟩
  let u := g.val
  let W := X - Y
  have hd : W - u.val * W * (↑(u⁻¹) : Mat k n) ∈ alg H := by
    rw [sub_mul, Units.mul_inv_cancel_right] at hg
    have h := (alg H).sub_mem hg ((alg H).sub_mem hY (hi g Y hY))
    dsimp [W, u]
    rw [mul_sub, sub_mul]
    convert h using 1
    abel
  have hz : W - u.val * W * (↑(u⁻¹) : Mat k n) = 0 := by
    apply ht _ hd
    intro Z hZ
    have hinv : (↑(u⁻¹) : Mat k n) * Z * u.val ∈ alg H := by
      simpa [u] using hi g⁻¹ Z hZ
    rw [sub_mul, Matrix.trace_sub, ho Z hZ]
    rw [mul_assoc u.val W, mul_assoc u.val, Matrix.trace_mul_comm u.val]
    simp only [mul_assoc]
    simpa only [W, mul_assoc, zero_sub, neg_eq_zero] using ho _ hinv
  have hcomm := congrArg (fun z : Mat k n => z * u.val) (sub_eq_zero.mp hz)
  simp only [Units.inv_mul_cancel_right, W, sub_mul, mul_sub, u] at hcomm
  rw [sub_eq_iff_eq_add] at hcomm
  rw [hcomm]
  abel

end ODesc
