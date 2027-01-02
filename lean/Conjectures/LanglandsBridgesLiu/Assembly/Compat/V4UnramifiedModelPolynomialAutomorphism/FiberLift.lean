-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.FiberLift.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 0cdcc7841389fc74d3d3ca738ead7b74c6a19eb2f0edf57071d88fad0682c38c.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.MaschkeLift
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.SmoothFiber
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ConstModel

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Matrix group coordinate map `Z m → R` matching `matPt`. -/
def matPtL {R : Type} [CommRing R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ)
    (i : Bool × Fin m × Fin m) : R :=
  if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2

/-- Left multiplication ring automorphism on `MvPolynomial (Bool × Fin m × Fin m) R`,
corresponding to `x ↦ g * x` (so `x.val ↦ g * x.val` and `x.inv ↦ x.inv * g⁻¹`). -/
def leftMulPoly {R : Type} [CommRing R] {m : ℕ} (g : (Matrix (Fin m) (Fin m) R)ˣ) :
    MvPolynomial (Bool × Fin m × Fin m) R →ₐ[R] MvPolynomial (Bool × Fin m × Fin m) R :=
  MvPolynomial.aeval fun z : Bool × Fin m × Fin m =>
    if z.1 then
      ∑ u : Fin m, C (g.val z.2.1 u) * X (true, u, z.2.2)
    else
      ∑ u : Fin m, X (false, z.2.1, u) * C (g.inv u z.2.2)

lemma eval₂_leftMulPoly {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (g : (Matrix (Fin m) (Fin m) R)ˣ)
    (x : (Matrix (Fin m) (Fin m) S)ˣ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    eval₂ φ (matPtL x) (leftMulPoly g p) =
      eval₂ φ (matPtL (Units.map (φ.mapMatrix.toMonoidHom) g * x)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [leftMulPoly]
  | add a b ha hb => simp [map_add, eval₂_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, eval₂_mul, eval₂_mul, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    cases bl
    · rw [leftMulPoly, aeval_X, eval₂_X]
      simp only [Bool.false_eq_true, ite_false]
      have hinv : (Units.map (φ.mapMatrix.toMonoidHom) g * x).inv =
          x.inv * φ.mapMatrix g.inv := by
        simpa [Units.val_mul] using congrArg Units.val (mul_inv_rev (Units.map (φ.mapMatrix.toMonoidHom) g) x)
      change eval₂Hom φ (matPtL x) (∑ u : Fin m, X (false, i, u) * C (g.inv u j)) =
        (Units.map (φ.mapMatrix.toMonoidHom) g * x).inv i j
      rw [hinv, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, eval₂Hom_X', coe_eval₂Hom, eval₂_C]
      simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
    · rw [leftMulPoly, aeval_X, eval₂_X]
      simp only [ite_true]
      change eval₂Hom φ (matPtL x) (∑ u : Fin m, C (g.val i u) * X (true, u, j)) =
        (Units.map (φ.mapMatrix.toMonoidHom) g * x).val i j
      rw [show (Units.map (φ.mapMatrix.toMonoidHom) g * x).val = φ.mapMatrix g.val * x.val from rfl,
        Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, eval₂Hom_X', coe_eval₂Hom, eval₂_C]
      simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]

lemma leftMulPoly_comp_single {R : Type} [CommRing R] {m : ℕ}
    (g h : (Matrix (Fin m) (Fin m) R)ˣ) (z : Bool × Fin m × Fin m) :
    leftMulPoly g (leftMulPoly h (X z)) = leftMulPoly (h * g) (X z) := by
  rcases z with ⟨bl, i, j⟩
  cases bl
  · simp only [leftMulPoly, aeval_X, Bool.false_eq_true, ite_false, map_sum, map_mul, aeval_C]
    have hinv : (h * g).inv = g.inv * h.inv := by
      simpa [Units.val_mul] using congrArg Units.val (mul_inv_rev h g)
    rw [hinv]
    calc ∑ u : Fin m, (∑ v : Fin m, X (false, i, v) * C (g.inv v u)) * C (h.inv u j)
        = ∑ u : Fin m, ∑ v : Fin m, X (false, i, v) * C (g.inv v u * h.inv u j) :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by rw [map_mul, mul_assoc]
      _ = ∑ v : Fin m, ∑ u : Fin m, X (false, i, v) * C (g.inv v u * h.inv u j) := Finset.sum_comm
      _ = ∑ v : Fin m, X (false, i, v) * C ((g.inv * h.inv) v j) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, ← map_sum, Matrix.mul_apply]
  · simp only [leftMulPoly, aeval_X, ite_true, map_sum, map_mul, aeval_C, Units.val_mul]
    calc ∑ u : Fin m, C (h.val i u) * ∑ v : Fin m, C (g.val u v) * X (true, v, j)
        = ∑ u : Fin m, ∑ v : Fin m, C (h.val i u * g.val u v) * X (true, v, j) :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_mul, mul_assoc]
      _ = ∑ v : Fin m, ∑ u : Fin m, C (h.val i u * g.val u v) * X (true, v, j) := Finset.sum_comm
      _ = ∑ v : Fin m, C ((h.val * g.val) i v) * X (true, v, j) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

lemma leftMulPoly_comp {R : Type} [CommRing R] {m : ℕ}
    (g h : (Matrix (Fin m) (Fin m) R)ˣ) (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    leftMulPoly g (leftMulPoly h p) = leftMulPoly (h * g) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [leftMulPoly]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a z ha => rw [map_mul, map_mul, map_mul, ha, leftMulPoly_comp_single]

lemma map_leftMulPoly {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (g : (Matrix (Fin m) (Fin m) R)ˣ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    MvPolynomial.map φ (leftMulPoly g p) =
      leftMulPoly (Units.map (φ.mapMatrix.toMonoidHom) g) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [leftMulPoly]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    cases bl <;> simp [leftMulPoly, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Lift a single point `y₀ ∈ GL_m(k)` to `ŷ ∈ GL_m(O)` lying in `V(J')`, given a smooth slice
`g : Fin c → O[Z m]` in `J'` with `D(y₀) ≢ 0 mod π`, `det jac_{cols}(g)(y₀) ≢ 0 mod π`,
and `∀ h ∈ J', ∃ M, D^M * h ∈ span (range g) mod π`. -/
theorem lift_smooth_point
    {O k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field k]
    {m c : ℕ} {π : O} (hπ : Irreducible π)
    (red : O →+* k) (hred_ker : ∀ x : O, red x = 0 ↔ π ∣ x)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_tf : ∀ q, C π * q ∈ J → q ∈ J)
    (hunit_J : ∀ (x : Bool × Fin m × Fin m → O), (∀ q ∈ J, eval x q = 0) →
      ∃ u : (Matrix (Fin m) (Fin m) O)ˣ, matPtL u = x)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
    (hg_mem : ∀ i, g i ∈ J)
    (D : MvPolynomial (Bool × Fin m × Fin m) O)
    (hD_span : ∀ h ∈ J, ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
      (r : MvPolynomial (Bool × Fin m × Fin m) O),
      D ^ M * h - ∑ i : Fin c, a i * g i = C π * r)
    (x₀ : (Matrix (Fin m) (Fin m) O)ˣ)
    (hg_res : ∀ i, π ∣ eval (matPtL x₀) (g i))
    (hD_res : ¬ π ∣ eval (matPtL x₀) D)
    (hjac_res : ¬ π ∣ (Matrix.of fun i j : Fin c =>
      eval (matPtL x₀) (pderiv (cols j) (g i))).det) :
    ∃ xH : (Matrix (Fin m) (Fin m) O)ˣ,
      (∀ q ∈ J, eval (matPtL xH) q = 0) ∧
      MatCong π xH.val x₀.val ∧
      ∀ y : (Matrix (Fin m) (Fin m) O)ˣ,
        (∀ q ∈ J, eval (matPtL y) q = 0) →
        (∀ z : Bool × Fin m × Fin m, z ∉ Set.range cols → matPtL y z = matPtL x₀ z) →
        MatCong π y.val x₀.val →
        (∀ i j, y.inv i j - x₀.inv i j ∈ Ideal.span {π}) →
        y = xH := by
  classical
  -- Fix non-pivot coordinates to `matPtL x₀ z`, solve the `c` pivot coordinates by `mv_newton_lift`!
  let sub : MvPolynomial (Bool × Fin m × Fin m) O →ₐ[O] MvPolynomial (Fin c) O :=
    MvPolynomial.aeval fun z =>
      if h : ∃ j : Fin c, cols j = z then X (Classical.choose h) else C (matPtL x₀ z)
  have hsub_ev : ∀ (w : Fin c → O) (p : MvPolynomial (Bool × Fin m × Fin m) O),
      eval w (sub p) = eval (fun z => if h : ∃ j : Fin c, cols j = z then w (Classical.choose h) else matPtL x₀ z) p := by
    intro w p
    induction p using MvPolynomial.induction_on with
    | C r => simp [sub]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      dsimp only [sub]; rw [aeval_X, eval_X]
      split_ifs with h <;> simp
  have hsub_pderiv : ∀ (w : Fin c → O) (j : Fin c) (p : MvPolynomial (Bool × Fin m × Fin m) O),
      eval w (pderiv j (sub p)) =
        eval (fun z => if h : ∃ l : Fin c, cols l = z then w (Classical.choose h) else matPtL x₀ z)
          (pderiv (cols j) p) := by
    intro w j p
    induction p using MvPolynomial.induction_on with
    | C r => simp [sub]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_add,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_mul,
        ha, hsub_ev w a]
      congr 1; congr 1
      · dsimp only [sub]; rw [aeval_X]
        by_cases h : ∃ l : Fin c, cols l = z
        · rw [dif_pos h]
          have hch : cols (Classical.choose h) = z := Classical.choose_spec h
          rw [pderiv_X, pderiv_X]
          by_cases hj : Classical.choose h = j
          · have hz : cols j = z := by rw [← hj, hch]
            simp [hj, hz]
          · have hz : cols j ≠ z := fun heq => hj (cols.injective (hch.trans heq.symm))
            simp [hj, hz]
        · rw [dif_neg h, pderiv_C, map_zero, pderiv_X]
          have hz : cols j ≠ z := fun heq => h ⟨j, heq⟩
          simp [hz]
      · exact congrArg (· * _) (hsub_ev w (X z) |> fun h => by simpa [sub] using h)
  let F : Fin c → MvPolynomial (Fin c) O := fun i => sub (g i)
  let w₀ : Fin c → O := fun j => matPtL x₀ (cols j)
  have hpt0 : (fun z => if h : ∃ j : Fin c, cols j = z then w₀ (Classical.choose h) else matPtL x₀ z) =
      matPtL x₀ := by
    funext z; split_ifs with h
    · dsimp only [w₀]; rw [Classical.choose_spec h]
    · rfl
  have hF_res : ∀ i, π ∣ eval w₀ (F i) := fun i => by
    rw [show F i = sub (g i) from rfl, hsub_ev, hpt0]; exact hg_res i
  have hjac_eq : jacMat F w₀ = Matrix.of fun i j : Fin c => eval (matPtL x₀) (pderiv (cols j) (g i)) := by
    ext i j
    change eval w₀ (pderiv j (sub (g i))) = eval (matPtL x₀) (pderiv (cols j) (g i))
    rw [hsub_pderiv, hpt0]
  have hjac_u : IsUnit (jacMat F w₀).det := by
    rw [hjac_eq]
    refine (isUnit_iff_res_ne _).mpr fun hmem => hjac_res ?_
    have hmem' : (Matrix.of fun i j : Fin c => eval (matPtL x₀) (pderiv (cols j) (g i))).det ∈ maximalIdeal O :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmem
    rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem'
  obtain ⟨w, hw_eq, hw_cong, hw_uniq⟩ := mv_newton_lift hπ F w₀ hF_res hjac_u
  let x : Bool × Fin m × Fin m → O :=
    fun z => if h : ∃ j : Fin c, cols j = z then w (Classical.choose h) else matPtL x₀ z
  have hdx : ∀ z, π ∣ x z - matPtL x₀ z := fun z => by
    dsimp only [x]; split_ifs with h
    · have hch : cols (Classical.choose h) = z := Classical.choose_spec h
      have := hw_cong (Classical.choose h)
      simpa only [w₀, hch] using this
    · simp
  have hgx : ∀ i, eval x (g i) = 0 := fun i => by
    have := hw_eq i; rw [show F i = sub (g i) from rfl, hsub_ev] at this; exact this
  have hmod_gen : ∀ q ∈ J, ∃ (s : MvPolynomial (Bool × Fin m × Fin m) O)
      (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
      (r : MvPolynomial (Bool × Fin m × Fin m) O),
      ¬ π ∣ eval (matPtL x₀) s ∧ s * q - ∑ i : Fin c, a i * g i = C π * r := by
    intro q hq
    obtain ⟨M, a, r, hr⟩ := hD_span q hq
    refine ⟨D ^ M, a, r, ?_, hr⟩
    rw [map_pow]
    intro hdvd
    have h0 : red (eval (matPtL x₀) D) ^ M = 0 := by
      rw [← map_pow]; exact (hred_ker _).mpr hdvd
    exact hD_res ((hred_ker _).mp (eq_zero_of_pow_eq_zero h0))
  have hall_J : ∀ q ∈ J, eval x q = 0 :=
    eval_zero_of_span_mod_pi hπ J hJ_tf g hg_mem (matPtL x₀) hmod_gen x hdx hgx
  obtain ⟨xH, hxH⟩ := hunit_J x hall_J
  refine ⟨xH, fun q hq => hxH.symm ▸ hall_J q hq, ?_, ?_⟩
  · intro i j; have := hdx (true, i, j); rwa [← hxH] at this
  · intro y hyJ hy_fix hy_v hy_inv
    let wy : Fin c → O := fun j => matPtL y (cols j)
    have hpt_y : (fun z => if h : ∃ j : Fin c, cols j = z then wy (Classical.choose h) else matPtL x₀ z) =
        matPtL y := by
      funext z; split_ifs with h
      · dsimp only [wy]; rw [Classical.choose_spec h]
      · exact (hy_fix z (fun ⟨j, hj⟩ => h ⟨j, hj⟩)).symm
    have hwy_eq : ∀ i, eval wy (F i) = 0 := fun i => by
      rw [show F i = sub (g i) from rfl, hsub_ev, hpt_y]; exact hyJ (g i) (hg_mem i)
    have hwy_cong : ∀ j, π ∣ wy j - w₀ j := fun j => by
      dsimp only [wy, w₀]
      rcases cols j with ⟨bl, i, l⟩
      cases bl
      · exact Ideal.mem_span_singleton.mp (hy_inv i l)
      · exact hy_v i l
    have hweq : wy = w := hw_uniq wy hwy_eq hwy_cong
    apply Units.ext; ext i j
    have hz : matPtL y (true, i, j) = matPtL xH (true, i, j) := by
      rw [hxH, ← hpt_y, hweq]
    exact hz

/-- For any `l ≥ 1`, define `Gmem J l x := ∃ xH ∈ G(O), xH ≡ x mod π^l`.
This trivially satisfies `hG_one`, `hG_mul`, `hG_inv`, `hG_mod`, and `hLift`! -/
def GmemOfIdeal {O : Type} [CommRing O] {m : ℕ} (π : O)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (l : ℕ) (x : (Matrix (Fin m) (Fin m) O)ˣ) : Prop :=
  ∃ xH : (Matrix (Fin m) (Fin m) O)ˣ,
    (∀ q ∈ J, eval (matPtL xH) q = 0) ∧ MatCong (π ^ l) xH.val x.val

/-- Infinitesimal tangent space of `J` at `1` modulo `π`. -/
def gLieOfIdeal {O : Type} [CommRing O] {m : ℕ} (π : O)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (A : Matrix (Fin m) (Fin m) O) : Prop :=
  ∀ q ∈ J, π ∣ ∑ z : Bool × Fin m × Fin m,
    eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
      (if z.1 then A z.2.1 z.2.2 else -A z.2.1 z.2.2)

lemma gLie_zero {O : Type} [CommRing O] {m : ℕ} (π : O)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O)) : gLieOfIdeal π J 0 := by
  intro q _
  have : ∀ z : Bool × Fin m × Fin m,
      (if z.1 then (0 : Matrix (Fin m) (Fin m) O) z.2.1 z.2.2 else -(0 : Matrix (Fin m) (Fin m) O) z.2.1 z.2.2) = 0 := by
    rintro ⟨bl, i, j⟩; cases bl <;> simp
  simp [this]

lemma gLie_add {O : Type} [CommRing O] {m : ℕ} (π : O)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    {A B : Matrix (Fin m) (Fin m) O} (hA : gLieOfIdeal π J A) (hB : gLieOfIdeal π J B) :
    gLieOfIdeal π J (A + B) := by
  intro q hq
  have heq : ∑ z : Bool × Fin m × Fin m,
      eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
        (if z.1 then (A + B) z.2.1 z.2.2 else -(A + B) z.2.1 z.2.2) =
      (∑ z : Bool × Fin m × Fin m,
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
          (if z.1 then A z.2.1 z.2.2 else -A z.2.1 z.2.2)) +
      (∑ z : Bool × Fin m × Fin m,
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
          (if z.1 then B z.2.1 z.2.2 else -B z.2.1 z.2.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨bl, i, j⟩ _ => ?_
    cases bl <;> simp <;> ring
  rw [heq]; exact dvd_add (hA q hq) (hB q hq)

lemma gLie_smul {O : Type} [CommRing O] {m : ℕ} (π : O)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (c : O) {A : Matrix (Fin m) (Fin m) O} (hA : gLieOfIdeal π J A) :
    gLieOfIdeal π J (c • A) := by
  intro q hq
  have heq : ∑ z : Bool × Fin m × Fin m,
      eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
        (if z.1 then (c • A) z.2.1 z.2.2 else -(c • A) z.2.1 z.2.2) =
      c * ∑ z : Bool × Fin m × Fin m,
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) *
          (if z.1 then A z.2.1 z.2.2 else -A z.2.1 z.2.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨bl, i, j⟩ _ => ?_
    cases bl <;> simp <;> ring
  rw [heq]; exact dvd_mul_of_dvd_right (hA q hq) c

/-- Check `hTang_of` and `hTang_to` for `GmemOfIdeal` and `gLieOfIdeal` using a smooth slice
at `1`! -/
theorem tangent_lift_pair
    {O k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field k]
    {m c : ℕ} {π : O} (hπ : Irreducible π)
    (red : O →+* k) (hred_ker : ∀ x : O, red x = 0 ↔ π ∣ x)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (h1_J : ∀ q ∈ J, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) q = 0)
    (hJ_tf : ∀ q, C π * q ∈ J → q ∈ J)
    (hunit_J : ∀ (x : Bool × Fin m × Fin m → O), (∀ q ∈ J, eval x q = 0) →
      ∃ u : (Matrix (Fin m) (Fin m) O)ˣ, matPtL u = x)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
    (hg_mem : ∀ i, g i ∈ J)
    (D : MvPolynomial (Bool × Fin m × Fin m) O)
    (hD_span : ∀ h ∈ J, ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
      (r : MvPolynomial (Bool × Fin m × Fin m) O),
      D ^ M * h - ∑ i : Fin c, a i * g i = C π * r)
    (hD_res : ¬ π ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) D)
    (hjac_res : ¬ π ∣ (Matrix.of fun i j : Fin c =>
      eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))).det) :
    (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O),
      GmemOfIdeal π J (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A) →
      gLieOfIdeal π J A) ∧
    (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O),
      gLieOfIdeal π J A →
      GmemOfIdeal π J (l + 1) (unitOneAdd (t := π ^ l)
        (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)) A)) := by
  classical
  have hmem_pi : ∀ l, 1 ≤ l → π ^ l ∈ maximalIdeal O := fun l hl => by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self π (by omega)
  let hfun : Matrix (Fin m) (Fin m) O → Bool × Fin m × Fin m → O :=
    fun A z => if z.1 then A z.2.1 z.2.2 else -A z.2.1 z.2.2
  have hunit_inv_cong : ∀ (l : ℕ) (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) O)
      (x : (Matrix (Fin m) (Fin m) O)ˣ),
      MatCong (π ^ (l + 1)) x.val (unitOneAdd (hmem_pi l hl) A).val →
      ∀ z : Bool × Fin m × Fin m,
        π ^ (l + 1) ∣ matPtL x z - (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) z + π ^ l * hfun A z) := by
    intro l hl A x hcong ⟨bl, i, j⟩
    cases bl
    · have hinv_c : MatCong (π ^ (l + 1)) x.inv (unitOneAdd (hmem_pi l hl) A).inv := hcong.inv_unit
      have h1 := hinv_c i j
      have h2 : π ^ (l + 1) ∣ (unitOneAdd (hmem_pi l hl) A).inv i j -
          ((1 : Matrix (Fin m) (Fin m) O) i j - π ^ l * A i j) := by
        have hd := unitOneAdd_inv_dvd (hmem_pi l hl) A i j
        have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow π (by omega)
        exact dvd_trans hsq hd
      have htot := dvd_add h1 h2
      have heq : x.inv i j - ((1 : Matrix (Fin m) (Fin m) O) i j - π ^ l * A i j) =
          (x.inv i j - (unitOneAdd (hmem_pi l hl) A).inv i j) +
          ((unitOneAdd (hmem_pi l hl) A).inv i j - ((1 : Matrix (Fin m) (Fin m) O) i j - π ^ l * A i j)) := by ring
      simpa [matPtL, hfun, heq, sub_eq_add_neg, add_assoc] using htot
    · have h1 := hcong i j
      simpa [matPtL, hfun, unitOneAdd, add_assoc, sub_eq_add_neg] using h1
  constructor
  · -- `hTang_of`
    intro l hl A ⟨xH, hxHJ, hcong⟩ q hq
    have hdiff := hunit_inv_cong l hl A xH hcong
    have h1 : π ^ (l + 1) ∣ eval (matPtL xH) q -
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) q :=
      mv_eval_sub_dvd q _ _ (π ^ (l + 1)) fun z => by simpa [Pi.smul_apply, smul_eq_mul] using hdiff z
    obtain ⟨rt, hrt⟩ := mv_taylor_one q (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (hfun A) (π ^ l)
    have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow π (by omega)
    have h2 : π ^ (l + 1) ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) q -
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) q -
        π ^ l * ∑ z, hfun A z * eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) :=
      dvd_trans hsq ⟨rt, by rw [hrt]; ring⟩
    have hsum := dvd_add h1 h2
    rw [hxHJ q hq, h1_J q hq] at hsum
    have hdiv : π ^ (l + 1) ∣ π ^ l * ∑ z, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) * hfun A z := by
      have hcomm : ∑ z, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) * hfun A z =
          ∑ z, hfun A z * eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      have : -(π ^ l * ∑ z, hfun A z * eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q)) =
          (0 - eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) q) +
          (eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) q - 0 -
            π ^ l * ∑ z, hfun A z * eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z q)) := by ring
      exact dvd_neg.mp (this ▸ hsum)
    obtain ⟨u, hu⟩ := hdiv
    refine ⟨u, mul_left_cancel₀ (pow_ne_zero l hπ.ne_zero) ?_⟩
    rw [hu, pow_succ]; ring
  · -- `hTang_to`
    intro l hl A hA
    let u₀ : (Matrix (Fin m) (Fin m) O)ˣ := unitOneAdd (hmem_pi l hl) A
    let x₀ : Bool × Fin m × Fin m → O := matPtL u₀
    have hdx0 : ∀ z, π ^ l ∣ x₀ z - matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) z := fun z => by
      have hc := hunit_inv_cong l hl A u₀ (MatCong.refl _ _) z
      have hd : π ^ l ∣ x₀ z - (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) z + π ^ l * hfun A z) :=
        dvd_trans (pow_dvd_pow π (Nat.le_succ l)) hc
      have := dvd_add hd (dvd_mul_right (π ^ l) (hfun A z))
      convert this using 1; ring
    have hg_div : ∀ i : Fin c, π ^ (l + 1) ∣ eval x₀ (g i) := fun i => by
      have h1 : π ^ (l + 1) ∣ eval x₀ (g i) -
          eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) (g i) :=
        mv_eval_sub_dvd (g i) _ _ (π ^ (l + 1)) fun z => by
          simpa [x₀, Pi.smul_apply, smul_eq_mul] using hunit_inv_cong l hl A u₀ (MatCong.refl _ _) z
      obtain ⟨rt, hrt⟩ := mv_taylor_one (g i) (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (hfun A) (π ^ l)
      have hsq : π ^ (l + 1) ∣ (π ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow π (by omega)
      have h2 : π ^ (l + 1) ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) + π ^ l • hfun A) (g i) -
          eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (g i) -
          π ^ l * ∑ z, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z (g i)) * hfun A z := by
        refine dvd_trans hsq ⟨rt, ?_⟩
        have hcomm : ∑ z, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z (g i)) * hfun A z =
            ∑ z, hfun A z * eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z (g i)) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcomm, hrt]; ring
      have hlin : π ^ (l + 1) ∣ π ^ l * ∑ z, eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv z (g i)) * hfun A z := by
        obtain ⟨u, hu⟩ := hA (g i) (hg_mem i)
        refine ⟨u, ?_⟩; rw [hu, pow_succ]; ring
      have htot := dvd_add (dvd_add h1 h2) hlin
      rw [h1_J (g i) (hg_mem i)] at htot
      convert htot using 1; ring
    -- Build shifted Newton system `F_i(w) = π^{-(l+1)} * g_i(x₀ + π^{l+1} * w_cols)`.
    have hq_ex : ∀ i : Fin c, ∃ qi : O, eval x₀ (g i) = π ^ (l + 1) * qi := fun i => hg_div i
    choose qi hqi using hq_ex
    let sub_s : MvPolynomial (Bool × Fin m × Fin m) O →ₐ[O] MvPolynomial (Fin c) O :=
      MvPolynomial.aeval fun z =>
        if h : ∃ j : Fin c, cols j = z then C (x₀ z) + C (π ^ (l + 1)) * X (Classical.choose h) else C (x₀ z)
    have hsub_s_ev : ∀ (w : Fin c → O) (p : MvPolynomial (Bool × Fin m × Fin m) O),
        eval w (sub_s p) = eval (fun z =>
          if h : ∃ j : Fin c, cols j = z then x₀ z + π ^ (l + 1) * w (Classical.choose h) else x₀ z) p := by
      intro w p
      induction p using MvPolynomial.induction_on with
      | C r => simp [sub_s]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a z ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        dsimp only [sub_s]; rw [aeval_X, eval_X]
        split_ifs with h <;> simp
    have hsub_s_div : ∀ (p : MvPolynomial (Bool × Fin m × Fin m) O),
        ∃ Fp : MvPolynomial (Fin c) O,
          sub_s p = C (eval x₀ p) + C (π ^ (l + 1)) * Fp ∧
          ∀ (j : Fin c), eval (0 : Fin c → O) (pderiv j Fp) = eval x₀ (pderiv (cols j) p) := by
      intro p
      let q := sub_s p - C (eval x₀ p)
      have hq0 : constantCoeff q = 0 := by
        have h0 : eval (0 : Fin c → O) q = 0 := by
          dsimp only [q]; rw [map_sub, hsub_s_ev, eval_C]
          have hpt : (fun z => if h : ∃ j : Fin c, cols j = z then x₀ z + π ^ (l + 1) * (0 : O) else x₀ z) = x₀ := by
            funext z; split_ifs <;> simp
          rw [show (fun z => if h : ∃ j : Fin c, cols j = z then x₀ z + π ^ (l + 1) * (0 : Fin c → O) (Classical.choose h) else x₀ z) = x₀ from hpt, sub_self]
        simpa [MvPolynomial.eval_zero] using h0
      have hdvd_coeff : ∀ μ ∈ q.support, π ^ (l + 1) ∣ q.coeff μ := by
        intro μ hμ
        have hμ0 : μ ≠ 0 := fun h0 => by
          rw [h0] at hμ
          exact mem_support_iff.mp hμ (by simpa [MvPolynomial.constantCoeff_eq] using hq0)
        -- Every variable shift has factor `π ^ (l + 1)`!
        have hdiv_all : ∀ r : MvPolynomial (Bool × Fin m × Fin m) O,
            ∀ ν : Fin c →₀ ℕ, ν ≠ 0 → π ^ (l + 1) ∣ (sub_s r).coeff ν := by
          intro r; induction r using MvPolynomial.induction_on with
          | C a =>
            intro ν hν; simp [sub_s, coeff_C, hν.symm]
          | add a b ha hb =>
            intro ν hν; rw [map_add, MvPolynomial.coeff_add]; exact dvd_add (ha ν hν) (hb ν hν)
          | mul_X a z ha =>
            intro ν hν; rw [map_mul]
            dsimp only [sub_s]; rw [aeval_X]
            split_ifs with hz
            · rw [mul_add, MvPolynomial.coeff_add, mul_comm (sub_s a), coeff_C_mul,
                show sub_s a * (C (π ^ (l + 1)) * X (Classical.choose hz)) =
                  C (π ^ (l + 1)) * (sub_s a * X (Classical.choose hz)) by ring, coeff_C_mul]
              exact dvd_add (dvd_mul_of_dvd_right (ha ν hν) _) (dvd_mul_right _ _)
            · rw [mul_comm, coeff_C_mul]; exact dvd_mul_of_dvd_right (ha ν hν) _
        have hc : q.coeff μ = (sub_s p).coeff μ := by
          dsimp only [q]; rw [coeff_sub, coeff_C, if_neg hμ0.symm, sub_zero]
        exact hc ▸ hdiv_all p μ hμ0
      have hfac_ex : ∀ μ, ∃ cμ : O, q.coeff μ = π ^ (l + 1) * cμ := fun μ => by
        by_cases hμ : μ ∈ q.support
        · exact hdvd_coeff μ hμ
        · exact ⟨0, by rw [notMem_support_iff.mp hμ, mul_zero]⟩
      choose cμ hcμ using hfac_ex
      let Fp : MvPolynomial (Fin c) O := ∑ μ ∈ q.support, monomial μ (cμ μ)
      have hq_eq : q = C (π ^ (l + 1)) * Fp := by
        ext μ; rw [coeff_C_mul]; dsimp only [Fp]; rw [coeff_sum]
        by_cases hμ : μ ∈ q.support
        · rw [Finset.sum_eq_single μ]
          · simp [coeff_monomial, hcμ μ]
          · intro ν _ hne; simp [coeff_monomial, hne]
          · intro h; exact (h hμ).elim
        · rw [notMem_support_iff.mp hμ]
          have h0 : ∑ ν ∈ q.support, (monomial ν (cμ ν)).coeff μ = 0 :=
            Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
          rw [h0, mul_zero]
      refine ⟨Fp, by dsimp only [q] at hq_eq; rw [← hq_eq]; ring, fun j => ?_⟩
      have hder := congrArg (fun r => eval (0 : Fin c → O) (pderiv j r)) (show sub_s p = C (eval x₀ p) + C (π ^ (l + 1)) * Fp by
        dsimp only [q] at hq_eq; rw [← hq_eq]; ring)
      have hR : eval (0 : Fin c → O) (pderiv j (C (eval x₀ p) + C (π ^ (l + 1)) * Fp)) =
          π ^ (l + 1) * eval (0 : Fin c → O) (pderiv j Fp) := by
        simp [map_add, pderiv_C, pderiv_mul]
      have hL : eval (0 : Fin c → O) (pderiv j (sub_s p)) = π ^ (l + 1) * eval x₀ (pderiv (cols j) p) := by
        have haux : ∀ r : MvPolynomial (Bool × Fin m × Fin m) O,
            eval (0 : Fin c → O) (pderiv j (sub_s r)) = π ^ (l + 1) * eval x₀ (pderiv (cols j) r) := by
          intro r; induction r using MvPolynomial.induction_on with
          | C a => simp [sub_s]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, mul_add]
          | mul_X a z ha =>
            have h0s : ∀ s, eval (0 : Fin c → O) (sub_s s) = eval x₀ s := fun s => by
              rw [hsub_s_ev]
              exact congrArg (fun g => eval g s) (funext fun y => by split_ifs <;> simp)
            rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_add,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_mul,
              ha, h0s a]
            dsimp only [sub_s]; rw [aeval_X]
            by_cases h : ∃ u : Fin c, cols u = z
            · rw [dif_pos h, map_add, pderiv_C, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
                pderiv_X, pderiv_X]
              have hch : cols (Classical.choose h) = z := Classical.choose_spec h
              by_cases hj : Classical.choose h = j
              · have hz : cols j = z := by rw [← hj, hch]
                simp [hj, hz]; ring
              · have hz : cols j ≠ z := fun heq => hj (cols.injective (hch.trans heq.symm))
                simp [hj, hz]; ring
            · rw [dif_neg h, pderiv_C, pderiv_X]
              have hz : cols j ≠ z := fun heq => h ⟨j, heq⟩
              simp [hz]; ring
        exact haux p
      rw [hL, hR] at hder
      exact mul_left_cancel₀ (pow_ne_zero (l + 1) hπ.ne_zero) hder.symm
    choose Fp hFp_eq hFp_der using fun i : Fin c => hsub_s_div (g i)
    let F : Fin c → MvPolynomial (Fin c) O := fun i => C (qi i) + Fp i
    let J0 : Matrix (Fin c) (Fin c) O := jacMat F 0
    have hJ0_cong : MatCong π J0 (Matrix.of fun i j => eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))) := by
      intro i j
      have h1 : J0 i j = eval x₀ (pderiv (cols j) (g i)) := by
        change eval (0 : Fin c → O) (pderiv j (C (qi i) + Fp i)) = _
        rw [map_add, pderiv_C, zero_add, hFp_der i j]
      rw [h1]
      have hd := mv_pderiv_sub_dvd (g i) (cols j) (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) x₀ (π ^ l) hdx0
      have hneg : π ^ l ∣ eval x₀ (pderiv (cols j) (g i)) - eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i)) := by
        simpa [Matrix.of_apply] using hd
      exact dvd_trans (dvd_pow_self π (by omega : l ≠ 0)) hneg
    have hJ0_u : IsUnit J0.det := by
      refine (isUnit_iff_res_ne _).mpr fun hmem => hjac_res ?_
      have hd : π ∣ J0.det - (Matrix.of fun i j =>
          eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))).det := by
        have hres_eq : residue O J0.det = residue O (Matrix.of fun i j =>
            eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))).det := by
          rw [RingHom.map_det, RingHom.map_det]
          congr 1; ext i j
          have h0 : residue O (J0 i j - eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hJ0_cong i j)
          rwa [map_sub, sub_eq_zero] at h0
        have h0 : residue O (J0.det - (Matrix.of fun i j =>
            eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))).det) = 0 := by
          rw [map_sub, hres_eq, sub_self]
        exact Ideal.mem_span_singleton.mp (by rw [← hπ.maximalIdeal_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hJ0m : π ∣ J0.det := by
        have hmem' : J0.det ∈ maximalIdeal O := Ideal.Quotient.eq_zero_iff_mem.mp hmem
        rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem'
      have hsub_d := dvd_sub hJ0m hd
      have heq : J0.det - (J0.det - (Matrix.of fun i j =>
          eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) (pderiv (cols j) (g i))).det) = _ :=
        sub_sub_cancel _ _
      rwa [heq] at hsub_d
    let w₀ : Fin c → O := -(J0⁻¹.mulVec qi)
    have hF_w0 : ∀ i, π ∣ eval w₀ (F i) := fun i => by
      have hFp_lin : ∀ p : MvPolynomial (Bool × Fin m × Fin m) O, ∀ Fp',
          sub_s p = C (eval x₀ p) + C (π ^ (l + 1)) * Fp' →
          π ^ (l + 1) ∣ eval w₀ Fp' - ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j := by
        intro p Fp' hp
        have h1 : eval w₀ (sub_s p) = eval (x₀ + π ^ (l + 1) • (fun z =>
            if h : ∃ j : Fin c, cols j = z then w₀ (Classical.choose h) else 0)) p := by
          rw [hsub_s_ev]
          exact congrArg (fun f => eval f p) (funext fun z => by
            by_cases h : ∃ j : Fin c, cols j = z
            · simp [h, Pi.smul_apply, smul_eq_mul]
            · simp [h, Pi.smul_apply, smul_eq_mul])
        obtain ⟨rt, hrt⟩ := mv_taylor_one p x₀ (fun z =>
          if h : ∃ j : Fin c, cols j = z then w₀ (Classical.choose h) else 0) (π ^ (l + 1))
        have hsum_c : ∑ z, (if h : ∃ j : Fin c, cols j = z then w₀ (Classical.choose h) else 0) *
            eval x₀ (pderiv z p) =
            ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols))]
          · rw [Finset.sum_image (fun _ _ _ _ h => cols.injective h)]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hex : ∃ u : Fin c, cols u = cols j := ⟨j, rfl⟩
            rw [dif_pos hex, cols.injective (Classical.choose_spec hex), mul_comm]
          · intro z _ hz
            have hno : ¬ ∃ j : Fin c, cols j = z := fun ⟨j, hj⟩ => hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            simp [hno]
        rw [hsum_c] at hrt
        have hev_eq := congrArg (eval w₀) hp
        rw [map_add, eval_C, map_mul, eval_C, h1] at hev_eq
        have hmul_eq : π ^ (l + 1) * (eval w₀ Fp' - ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j) =
            (π ^ (l + 1)) ^ 2 * rt := by
          have : eval x₀ p + π ^ (l + 1) * eval w₀ Fp' =
              eval x₀ p + π ^ (l + 1) * ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j +
              (π ^ (l + 1)) ^ 2 * rt := hev_eq.symm.trans hrt
          calc π ^ (l + 1) * (eval w₀ Fp' - ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j)
              = (eval x₀ p + π ^ (l + 1) * eval w₀ Fp') -
                (eval x₀ p + π ^ (l + 1) * ∑ j : Fin c, eval x₀ (pderiv (cols j) p) * w₀ j) := by ring
            _ = (π ^ (l + 1)) ^ 2 * rt := by rw [this]; ring
        refine ⟨rt, mul_left_cancel₀ (pow_ne_zero (l + 1) hπ.ne_zero) ?_⟩
        rw [hmul_eq, sq, mul_assoc]
      have h1 := dvd_trans (pow_dvd_pow π (by omega : 1 ≤ l + 1)) (hFp_lin (g i) (Fp i) (hFp_eq i))
      have hsum_w0 : ∑ j : Fin c, eval x₀ (pderiv (cols j) (g i)) * w₀ j = -qi i := by
        have hmat : ∀ j, eval x₀ (pderiv (cols j) (g i)) = J0 i j := fun j => by
          change _ = eval (0 : Fin c → O) (pderiv j (C (qi i) + Fp i))
          rw [map_add, pderiv_C, zero_add, hFp_der i j]
        simp_rw [hmat]
        change (J0.mulVec w₀) i = -qi i
        dsimp only [w₀]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J0 hJ0_u, Matrix.one_mulVec]
        rfl
      rw [hsum_w0] at h1
      change π ∣ eval w₀ (C (qi i) + Fp i)
      rw [map_add, eval_C, show qi i + eval w₀ (Fp i) = eval w₀ (Fp i) - -qi i by ring]
      rwa [pow_one] at h1
    have hJ_w0_u : IsUnit (jacMat F w₀).det := by
      have hres_eq : residue O (jacMat F w₀).det = residue O J0.det := by
        rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i j
        have h0 : residue O (eval w₀ (pderiv j (F i)) - eval (0 : Fin c → O) (pderiv j (F i))) = 0 := by
          have : π ∣ eval w₀ (pderiv j (F i)) - eval (0 : Fin c → O) (pderiv j (F i)) := by
            have hd := congrArg (fun r => eval w₀ (pderiv j r)) (hFp_eq i)
            have hR : eval w₀ (pderiv j (C (eval x₀ (g i)) + C (π ^ (l + 1)) * Fp i)) =
                π ^ (l + 1) * eval w₀ (pderiv j (Fp i)) := by simp [map_add, pderiv_C, pderiv_mul]
            have hL : eval w₀ (pderiv j (sub_s (g i))) = π ^ (l + 1) * eval
                (fun z => if h : ∃ u : Fin c, cols u = z then x₀ z + π ^ (l + 1) * w₀ (Classical.choose h) else x₀ z)
                (pderiv (cols j) (g i)) := by
              have haux : ∀ r : MvPolynomial (Bool × Fin m × Fin m) O,
                  eval w₀ (pderiv j (sub_s r)) = π ^ (l + 1) * eval
                    (fun z => if h : ∃ u : Fin c, cols u = z then x₀ z + π ^ (l + 1) * w₀ (Classical.choose h) else x₀ z)
                    (pderiv (cols j) r) := by
                intro r; induction r using MvPolynomial.induction_on with
                | C a => simp [sub_s]
                | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, mul_add]
                | mul_X a z ha =>
                  rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_add,
                    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_mul,
                    ha, hsub_s_ev w₀ a]
                  dsimp only [sub_s]; rw [aeval_X]
                  by_cases h : ∃ u : Fin c, cols u = z
                  · rw [dite_eq_left h, map_add, pderiv_C, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
                      pderiv_X, pderiv_X]
                    have hch : cols (Classical.choose h) = z := Classical.choose_spec h
                    by_cases hj : Classical.choose h = j
                    · have hz : cols j = z := by rw [← hj, hch]
                      simp only [hj, hz, ite_true, Pi.single_eq_same, map_mul, map_add, map_one,
                        eval_C, eval_X, mul_one, mul_zero, zero_mul, add_zero, zero_add, dite_eq_left h]
                      ring
                    · have hz : cols j ≠ z := fun heq => hj (cols.injective (hch.trans heq.symm))
                      simp only [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hz.symm, map_mul, map_add,
                        map_zero, eval_C, eval_X, mul_zero, zero_add, dite_eq_left h]
                      ring
                  · rw [dite_eq_right h, pderiv_C, pderiv_X]
                    have hz : cols j ≠ z := fun heq => h ⟨j, heq⟩
                    have hzv : (if hy : ∃ u : Fin c, cols u = z then x₀ z + π ^ (l + 1) * w₀ (Classical.choose hy) else x₀ z) = x₀ z :=
                      dite_eq_right h
                    simp only [Pi.single_eq_of_ne hz.symm, map_zero, eval_C, mul_zero, zero_add]
                    rw [eval_X, hzv]; ring
              exact haux (g i)
            rw [hL, hR] at hd
            have hder_eq := mul_left_cancel₀ (pow_ne_zero (l + 1) hπ.ne_zero) hd.symm
            change π ∣ eval w₀ (pderiv j (C (qi i) + Fp i)) - eval (0 : Fin c → O) (pderiv j (C (qi i) + Fp i))
            simp only [map_add, pderiv_C, zero_add]
            rw [hder_eq, hFp_der i j]
            exact dvd_trans (dvd_pow_self π (by omega : l + 1 ≠ 0))
              (mv_pderiv_sub_dvd (g i) (cols j) x₀
                (fun z => if h : ∃ u : Fin c, cols u = z then x₀ z + π ^ (l + 1) * w₀ (Classical.choose h) else x₀ z)
                (π ^ (l + 1)) (fun z => by
                  by_cases h : ∃ u : Fin c, cols u = z
                  · simp [h]
                  · simp [h]))
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]; exact this)
        rwa [map_sub, sub_eq_zero] at h0
      exact (isUnit_iff_res_ne _).mpr fun hm =>
        ((isUnit_iff_res_ne _).mp hJ0_u) (hres_eq ▸ hm)
    obtain ⟨w, hw_eq, _, _⟩ := mv_newton_lift hπ F w₀ hF_w0 hJ_w0_u
    let x : Bool × Fin m × Fin m → O :=
      fun z => if h : ∃ j : Fin c, cols j = z then x₀ z + π ^ (l + 1) * w (Classical.choose h) else x₀ z
    have hgx : ∀ i, eval x (g i) = 0 := fun i => by
      rw [← hsub_s_ev w (g i), hFp_eq i, map_add, eval_C, map_mul, eval_C, hqi i]
      have h0 : eval w (C (qi i) + Fp i) = 0 := hw_eq i
      rw [map_add, eval_C] at h0
      rw [← mul_add, h0, mul_zero]
    have hdx_1 : ∀ z, π ∣ x z - matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) z := fun z => by
      have h1 : π ∣ x z - x₀ z := by
        dsimp only [x]; split_ifs with h
        · rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _
        · simp
      have h2 : π ∣ x₀ z - matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ) z :=
        dvd_trans (dvd_pow_self π (by omega)) (hdx0 z)
      convert dvd_add h1 h2 using 1; ring
    have hmod_gen : ∀ q ∈ J, ∃ (s : MvPolynomial (Bool × Fin m × Fin m) O)
        (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) O)
        (r : MvPolynomial (Bool × Fin m × Fin m) O),
        ¬ π ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) O)ˣ)) s ∧ s * q - ∑ i : Fin c, a i * g i = C π * r := by
      intro q hq
      obtain ⟨M, a, r, hr⟩ := hD_span q hq
      refine ⟨D ^ M, a, r, ?_, hr⟩
      rw [map_pow]; intro hdvd
      exact hD_res ((hred_ker _).mp (eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact (hred_ker _).mpr hdvd)))
    have hall_J : ∀ q ∈ J, eval x q = 0 :=
      eval_zero_of_span_mod_pi hπ J hJ_tf g hg_mem _ hmod_gen x hdx_1 hgx
    obtain ⟨xH, hxH⟩ := hunit_J x hall_J
    refine ⟨xH, fun q hq => hxH.symm ▸ hall_J q hq, fun i j => ?_⟩
    have hxij : xH.val i j = x (true, i, j) := by rw [← hxH]; rfl
    rw [hxij]; dsimp only [x]; split_ifs with h
    · rw [show x₀ (true, i, j) = u₀.val i j from rfl, add_sub_cancel_left]
      exact dvd_mul_right _ _
    · rw [show x₀ (true, i, j) = u₀.val i j from rfl, sub_self]; exact dvd_zero _

end
end V4UMPA
