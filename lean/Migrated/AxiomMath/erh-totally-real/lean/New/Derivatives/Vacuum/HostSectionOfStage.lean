import New.Derivatives.Vacuum.RelativeThetaUpper

/-!
# A theta function of the host field from a theta function of one stage

`ERH.HostSection P b₀` (`RelativeThetaUpper.lean`) is a theta function of weight one for the lattice
`b₀ 𝓞 P.F` of the host field `P.F = k(√-δ)`, in Fock's coordinates on `ℂ ^ InfinitePlace k`. For
`k = ℚ` the theta function of the elliptic curve with complex multiplication by `P.F` is one. This
file constructs one for every totally real `k` from a theta function `G` of rank one of a stage
`P.E s` of the tower, and computes its values at the points of `P.F`.

Let `r = [P.E s : P.F]` and let `D : ℂ ^ InfinitePlace k → ℂ ^ Φ` repeat the coordinate of a real
place `ρ` of `k` at the places of `P.E s` above it (`New.Parameters.rowDiag`). Then

* `D` takes the image of `y : P.F` to the real image of `y` in `P.E s` (`rowDiag_hostImage`),
  intertwines the two twists (`rowDiag_hostTwist`), and pulls the standard hermitian form back to
  `r` times the standard one (`fockForm_rowDiag`): `G ∘ D` has weight `r`;
* `Θ u = (G (D (u / r)) / G 0) ^ r` (`stageHostFun`) has weight one: its twisted translate by `u` is
  the `r`-th power of the twisted translate of `G` by `D (u / r)` (`thetaShift_stageHostFun`);
* if the signed translations by `c 𝓞 P.F` fix `G` and `G 0 ≠ 0`, then `Θ` is an
  `ERH.HostSection P (c * r)` (`ERH.HostSection.ofStage`), and its twisted translate by the image
  of `y : P.F` has the value `(ratShift (y / r) G 0 / G 0) ^ r` at the origin
  (`ERH.HostSection.thetaShift_ofStage_zero`);
* for a theta function `F` of the lattice `𝔞₀` of the stage and a point `t` with `2 t ∈ 𝔞₀`, the
  translate `ratShift t F` is fixed by the signed translations by `2 𝓞 P.F`
  (`signedShift_two_mul_ratShift`).
-/

open NumberField ComplexConjugate

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

section StageHost

open Complex Finset Space WeilData ThetaTori
open scoped Pointwise

variable {P : Parameters k} {s : ℕ}

variable (P s) in
/-- The map `ℂ ^ InfinitePlace k → ℂ ^ (Φ × Unit)` that repeats the coordinate at a real place of
`k` at the places of `P.E s` above it. -/
def rowDiag : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
  ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (P.placeRow s x.1)

lemma rowDiag_apply (u : InfinitePlace k → ℂ) (x : InfinitePlace (P.E s) × Unit) :
    rowDiag P s u x = u (P.placeRow s x.1) := rfl

/-- The image of `y : P.F` goes to the real image of `y` in `P.E s`. -/
lemma rowDiag_hostImage (y : P.F) :
    rowDiag P s (P.hostImage y) = realImage fun _ : Unit ↦ algebraMap P.F (P.E s) y := by
  funext x
  rw [rowDiag_apply, realImage_eq, P.phi_algebraMap_F]
  rfl

/-- The map `rowDiag` intertwines the twists by `conj (φ_ρ β)` and by `conj (Φ τ traceOne)`. -/
lemma rowDiag_hostTwist (u : InfinitePlace k → ℂ) :
    rowDiag P s (P.hostTwist u) = weilTwist P s Unit (rowDiag P s u) := by
  funext x
  rw [rowDiag_apply, hostTwist_apply, weilTwist_apply, phi_traceOne, rowDiag_apply]

/-- Every real place of `k` has `[P.E s : P.F]` places of `P.E s` above it. -/
lemma sum_placeRow_eq_one (ρ : InfinitePlace k) :
    ∑ τ : P.Φ s, (if P.placeRow s τ = ρ then (1 : ℂ) else 0) = Module.finrank P.F (P.E s) := by
  have h := sum_phi_row (P := P) (s := s) ρ 1
  simp only [map_one] at h
  rw [h, ← (algebraMap P.F (P.E s)).map_one, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
    map_natCast]

/-- A sum over the places of `P.E s` of a function of the row is `[P.E s : P.F]` times the sum over
the real places of `k`. -/
lemma sum_comp_placeRow (g : InfinitePlace k → ℂ) :
    ∑ τ : P.Φ s, g (P.placeRow s τ) = Module.finrank P.F (P.E s) * ∑ ρ : InfinitePlace k, g ρ := by
  classical
  calc ∑ τ : P.Φ s, g (P.placeRow s τ)
      = ∑ τ : P.Φ s, ∑ ρ : InfinitePlace k, if P.placeRow s τ = ρ then g ρ else 0 := by
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ ρ : InfinitePlace k, g ρ * ∑ τ : P.Φ s, if P.placeRow s τ = ρ then (1 : ℂ) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun τ _ ↦ ?_
        split_ifs <;> simp
    _ = Module.finrank P.F (P.E s) * ∑ ρ : InfinitePlace k, g ρ := by
        simp only [sum_placeRow_eq_one, mul_sum]
        refine sum_congr rfl fun ρ _ ↦ mul_comm _ _

/-- The pull-back of the standard hermitian form by `rowDiag` is `[P.E s : P.F]` times the standard
hermitian form of `ℂ ^ InfinitePlace k`. -/
lemma fockForm_rowDiag (u v : InfinitePlace k → ℂ) :
    fockForm (InfinitePlace (P.E s) × Unit) (rowDiag P s u) (rowDiag P s v) =
      Module.finrank P.F (P.E s) * fockForm (InfinitePlace k) u v := by
  simp only [fockForm_apply, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, Pi.star_apply, rowDiag_apply]
  exact sum_comp_placeRow fun ρ ↦ star (u ρ) * v ρ

variable (P s) in
/-- The map `u ↦ rowDiag (u / r)`, `r = [P.E s : P.F]`. -/
def scaledRowDiag : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
  ((Module.finrank P.F (P.E s) : ℂ)⁻¹) • rowDiag P s

lemma scaledRowDiag_apply (u : InfinitePlace k → ℂ) :
    scaledRowDiag P s u = ((Module.finrank P.F (P.E s) : ℂ)⁻¹) • rowDiag P s u := rfl

lemma finrank_F_E_ne_zero : (Module.finrank P.F (P.E s) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Module.finrank_pos.ne'

/-- `scaledRowDiag` takes the image of `y : P.F` to the real image of `y / r` in `P.E s`. -/
lemma scaledRowDiag_hostImage (y : P.F) :
    scaledRowDiag P s (P.hostImage y) =
      realImage fun _ : Unit ↦ algebraMap P.F (P.E s) (y / (Module.finrank P.F (P.E s) : P.F)) := by
  rw [← rowDiag_hostImage, scaledRowDiag_apply, ← map_smul]
  congr 1
  funext ρ
  simp only [Pi.smul_apply, hostImage, smul_eq_mul, map_div₀, map_natCast]
  ring

lemma scaledRowDiag_hostTwist (u : InfinitePlace k → ℂ) :
    scaledRowDiag P s (P.hostTwist u) = weilTwist P s Unit (scaledRowDiag P s u) := by
  rw [scaledRowDiag_apply, scaledRowDiag_apply, rowDiag_hostTwist, map_smul]

/-- The standard hermitian form of `ℂ ^ InfinitePlace k` is `r` times the pull-back of that of
`ℂ ^ Φ` by `scaledRowDiag`. -/
lemma fockForm_eq_nsmul_pullForm :
    fockForm (InfinitePlace k) = Module.finrank P.F (P.E s) •
      RealComplexForm.pullForm (scaledRowDiag P s) (fockForm (InfinitePlace (P.E s) × Unit)) := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hr := finrank_F_E_ne_zero (P := P) (s := s)
  have h1 : fockForm (InfinitePlace (P.E s) × Unit) (scaledRowDiag P s u) (scaledRowDiag P s v) =
      ((Module.finrank P.F (P.E s) : ℂ)⁻¹) * fockForm (InfinitePlace k) u v := by
    rw [scaledRowDiag_apply, scaledRowDiag_apply]
    have h2 : ((Module.finrank P.F (P.E s) : ℂ)⁻¹) • rowDiag P s u =
        ((Module.finrank P.F (P.E s) : ℝ)⁻¹) • rowDiag P s u := by
      funext x
      simp
    rw [h2, map_smul, map_smul, _root_.smul_apply, fockForm_rowDiag]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
  simp only [_root_.smul_apply, RealComplexForm.pullForm_apply_apply, h1, nsmul_eq_mul]
  field_simp

/-- The function `u ↦ (G (D (u / r)) / G 0) ^ r` on `ℂ ^ InfinitePlace k`, for a function `G` on
`ℂ ^ Φ`. -/
def stageHostFun (G : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ) : (InfinitePlace k → ℂ) → ℂ :=
  (fun u ↦ G (scaledRowDiag P s u) / G 0) ^ Module.finrank P.F (P.E s)

lemma stageHostFun_apply (G : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ) (u : InfinitePlace k → ℂ) :
    stageHostFun G u = (G (scaledRowDiag P s u) / G 0) ^ Module.finrank P.F (P.E s) := rfl

/-- The twisted translate of `stageHostFun G` by `u` is the `r`-th power of the twisted translate
of `G` by `D (u / r)`, taken at `D (z / r)` and divided by `G 0`. -/
lemma thetaShift_stageHostFun (G : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ)
    (u z : InfinitePlace k → ℂ) :
    (fockForm (InfinitePlace k)).thetaShift u (stageHostFun G) z =
      ((fockForm (InfinitePlace (P.E s) × Unit)).thetaShift (scaledRowDiag P s u) G
        (scaledRowDiag P s z) / G 0) ^ Module.finrank P.F (P.E s) := by
  rw [fockForm_eq_nsmul_pullForm (P := P) (s := s), stageHostFun, thetaShift_pow, Pi.pow_apply]
  congr 1
  rw [thetaShift_apply_apply, thetaShift_apply_apply, RealComplexForm.pullForm_apply_apply,
    RealComplexForm.pullForm_apply_apply, map_add, mul_div_assoc]

end StageHost

end New.Parameters

open New New.Parameters Complex Space WeilData ThetaTori stdLattice in
/-- **A theta function of the host field from a theta function of one stage.** If `G` is entire on
`ℂ ^ Φ`, `G 0 ≠ 0`, and the signed translations by the points `c x`, `x` an integer of `P.F`, fix
`G`, then `u ↦ (G (D (u / r)) / G 0) ^ r`, `r = [P.E s : P.F]`, is a theta function of the host
field for the lattice `c r 𝓞 P.F`. -/
def ERH.HostSection.ofStage {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {s : ℕ} (G : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ)
    (hG : Differentiable ℂ G) (h0 : G 0 ≠ 0) (c : ℕ)
    (h_shift : ∀ x : 𝓞 P.F,
      signedShift (fun _ : Unit ↦ algebraMap P.F (P.E s) ((c : P.F) * (x : P.F))) G = G) :
    ERH.HostSection P (c * Module.finrank P.F (P.E s)) where
  Θ := stageHostFun G
  differentiable := by
    have h1 : Differentiable ℂ fun u : InfinitePlace k → ℂ ↦ G (scaledRowDiag P s u) :=
      hG.comp (scaledRowDiag P s).differentiable
    have h : Differentiable ℂ fun u : InfinitePlace k → ℂ ↦ G (scaledRowDiag P s u) / G 0 := by
      simp only [div_eq_mul_inv]
      exact h1.mul_const _
    change Differentiable ℂ fun u : InfinitePlace k → ℂ ↦
      (G (scaledRowDiag P s u) / G 0) ^ Module.finrank P.F (P.E s)
    exact h.pow _
  apply_zero := by
    rw [stageHostFun_apply, map_zero, div_self h0, one_pow]
  normalizedShift_eq x := by
    have hr : (Module.finrank P.F (P.E s) : P.F) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    set γ : Unit → P.E s := fun _ ↦ algebraMap P.F (P.E s) ((c : P.F) * (x : P.F)) with hγ
    set u := P.hostImage (((c * Module.finrank P.F (P.E s) : ℕ) : P.F) * (x : P.F)) with hu
    have h_div : (((c * Module.finrank P.F (P.E s) : ℕ) : P.F) * (x : P.F)) /
        (Module.finrank P.F (P.E s) : P.F) = (c : P.F) * (x : P.F) := by
      push_cast
      field_simp
    have h_pt : scaledRowDiag P s u = realImage γ := by
      rw [hu, scaledRowDiag_hostImage, h_div]
    have hχ : semichar (finiteImage γ) ≠ 0 := semichar_ne_zero _
    have h_rat : (fockForm (InfinitePlace (P.E s) × Unit)).thetaShift (realImage γ) G =
        (semichar (finiteImage γ))⁻¹ • G := by
      have h := h_shift x
      rw [signedShift_apply] at h
      change semichar (finiteImage γ) • (fockForm _).thetaShift (realImage γ) G = G at h
      conv_rhs => rw [← h]
      rw [smul_smul, inv_mul_cancel₀ hχ, one_smul]
    have h_mult : canonicalMultiplier (fockForm (InfinitePlace k)) P.hostTwist u =
        ((semichar (finiteImage γ))⁻¹) ^ Module.finrank P.F (P.E s) := by
      rw [← canonicalMultiplier_realImage (b := weilTwist P s Unit)
        (fun u x ↦ weilTwist_apply u x) γ, ← h_pt]
      simp only [canonicalMultiplier]
      rw [← Complex.exp_nat_mul]
      congr 1
      conv_lhs => rw [fockForm_eq_nsmul_pullForm (P := P) (s := s)]
      rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, riemannForm_pullForm,
        scaledRowDiag_hostTwist]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have h_theta : (fockForm (InfinitePlace k)).thetaShift u (stageHostFun G) =
        (((semichar (finiteImage γ))⁻¹) ^ Module.finrank P.F (P.E s)) • stageHostFun G := by
      funext z
      rw [thetaShift_stageHostFun, h_pt, h_rat, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, stageHostFun_apply, mul_div_assoc, mul_pow]
    rw [normalizedShift, LinearMap.smul_apply, h_theta, h_mult, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (inv_ne_zero hχ)), one_smul]

open New New.Parameters Complex Space WeilData ThetaTori stdLattice in
/-- The twisted translate of the host section of a stage by the image of `y : P.F` has at the
origin the value `(ratShift (y / r) G 0 / G 0) ^ r`, `r = [P.E s : P.F]`. -/
theorem ERH.HostSection.thetaShift_ofStage_zero {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {s : ℕ}
    (G : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ) (hG : Differentiable ℂ G) (h0 : G 0 ≠ 0) (c : ℕ)
    (h_shift : ∀ x : 𝓞 P.F,
      signedShift (fun _ : Unit ↦ algebraMap P.F (P.E s) ((c : P.F) * (x : P.F))) G = G)
    (y : P.F) :
    (fockForm (InfinitePlace k)).thetaShift (P.hostImage y)
        (ERH.HostSection.ofStage G hG h0 c h_shift).Θ 0 =
      (ratShift (fun _ : Unit ↦ algebraMap P.F (P.E s) (y / (Module.finrank P.F (P.E s) : P.F)))
        G 0 / G 0) ^ Module.finrank P.F (P.E s) := by
  change (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) (stageHostFun G) 0 = _
  rw [thetaShift_stageHostFun, scaledRowDiag_hostImage, map_zero]
  rfl

namespace New

open Complex Space WeilData

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

/-- Let `F` be a theta function for the lattice `𝔞₀ⁿ` and `t` a point with `2 t ∈ 𝔞₀ⁿ`. The signed
translations by the points `2 γ`, `γ ∈ 𝔞₀ⁿ`, fix the translate `ratShift t F`. -/
theorem signedShift_two_smul_ratShift {F : (InfinitePlace E × n → ℂ) → ℂ}
    (hF : IsThetaFunction (idealLattice E n) F) {t : n → E} (ht : (2 : ℕ) • t ∈ idealLattice E n)
    {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    signedShift ((2 : E) • γ) (ratShift t F) = ratShift t F := by
  have h2γ : (2 : E) • γ ∈ idealLattice E n := by
    have h : (2 : E) • γ = (2 : ℕ) • γ := by
      rw [← Nat.cast_smul_eq_nsmul E]
      norm_num
    rw [h]
    exact (idealLattice E n).nsmul_mem hγ 2
  have h_phase : ratPhase ((2 : E) • γ) t = 1 := by
    have h := ratPhase_smul_left (2 : E) γ t
    rw [star_ofNat] at h
    rw [h]
    have h2t : (2 : E) • t = (2 : ℕ) • t := by
      rw [← Nat.cast_smul_eq_nsmul E]
      norm_num
    rw [h2t]
    exact mem_idealLattice_iff_ratPhase.1 hγ _ ht
  rw [signedShift_apply, ratShift_comm, h_phase, one_smul, ← map_smul, ← signedShift_apply,
    hF.signedShift_eq _ h2γ]

end New

end
