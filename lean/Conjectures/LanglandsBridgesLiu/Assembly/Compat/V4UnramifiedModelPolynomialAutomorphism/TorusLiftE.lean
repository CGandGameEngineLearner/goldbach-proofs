-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftE.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 74bad35cc19725c0076894fbd026139a5305f1956c5b7e84cf3c7d9bc1d4c644.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftD

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- In a complete DVR `OL` with irreducible `πL`, if `N : OL` is a unit, `B ∈ GL_m(OL)` satisfies
`B ^ N = 1` and `B ≡ 1 (mod πL)`, then `B = 1`. -/
lemma mat_eq_one_of_pow_eq_one_ol
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    {m N : ℕ} (hNu : IsUnit (N : OL)) {πL : OL} (hπL : Irreducible πL)
    (B : (Matrix (Fin m) (Fin m) OL)ˣ)
    (hpow : B ^ N = 1) (hcong1 : MatCong πL B.val 1) : B = 1 := by
  have hall : ∀ l : ℕ, 1 ≤ l → MatCong (πL ^ l) B.val 1 := fun l => by
    induction l with
    | zero => intro h; omega
    | succ l ih =>
      intro _
      by_cases hl : l = 0
      · subst hl; simpa using hcong1
      have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
      obtain ⟨A, hA⟩ := mat_extract_quot (ih hl1)
      have hpow_cong : ∀ k : ℕ, MatCong (πL ^ (l + 1)) (B.val ^ k) (1 + πL ^ l • ((k : OL) • A)) := by
        intro k; induction k with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_smul, smul_zero, add_zero]
          exact MatCong.refl _ _
        | succ k ihk =>
          rw [show B.val ^ (k + 1) = B.val ^ k * (1 + πL ^ l • A) by rw [pow_succ, hA]]
          have h1 := ihk.mul (MatCong.refl (πL ^ (l + 1)) (1 + πL ^ l • A))
          have h2 := mat_lin_mul (π := πL) hl1 ((k : OL) • A) A
          have h3 := h1.trans h2
          simpa [Nat.cast_add, add_smul, one_smul] using h3
      have hN := hpow_cong N
      have hBN : B.val ^ N = 1 := by
        have := congrArg Units.val hpow; simpa [Units.val_pow_eq_pow_val] using this
      rw [hBN] at hN
      have hzero : MatCong (πL ^ (l + 1)) (1 + πL ^ l • ((N : OL) • A)) (1 + πL ^ l • 0) := by
        simpa using hN.symm
      have hNA : MatCong πL ((N : OL) • A) 0 := mat_cancel_pow hπL.ne_zero hzero
      have hA0 : MatCong πL A 0 := by
        have := hNA.smul (↑(hNu.unit⁻¹) : OL)
        rw [smul_smul, show (↑(hNu.unit⁻¹) : OL) * (N : OL) = 1 by simp,
          one_smul, smul_zero] at this
        exact this
      intro i j
      rw [hA]
      have hij := hA0 i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
      simp only [Matrix.zero_apply, sub_zero] at hij
      rw [pow_succ]; exact mul_dvd_mul_left (πL ^ l) hij
  apply Units.ext; ext i j
  have hdiff : B.val i j - (1 : Matrix (Fin m) (Fin m) OL) i j = 0 :=
    dvr_eq_zero_of_forall_pow_dvd hπL fun l => by
      by_cases hl : l = 0
      · subst hl; simp
      · exact hall l (Nat.one_le_iff_ne_zero.mpr hl) i j
  exact sub_eq_zero.mp hdiff

/-- Every `d ≥ 1` has `q ^ d = p ^ (t * d)` and `IsUnit ((q^d - 1 : ℕ) : OL)`. -/
lemma exists_prim_root_kd {p t d : ℕ} [Fact p.Prime] (ht : 0 < t) (hd : 0 < d)
    {E : Type} [Field E] [CharP E p] [IsAlgClosed E] :
    let N := (p ^ t) ^ d - 1
    0 < N ∧ Nat.Coprime N p ∧
    ∃ ζ : (finSubfieldA E p (t * d))ˣ,
      ζ ^ N = 1 ∧ ∀ k : ℕ, (ζ.val.val) ^ k = 1 ↔ N ∣ k := by
  intro N
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ t := one_lt_pow₀ hp.one_lt ht.ne'
  have hqd : 1 < (p ^ t) ^ d := one_lt_pow₀ hq hd.ne'
  have hN : 0 < N := by omega
  have hcop : Nat.Coprime N p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hp_qd : p ∣ (p ^ t) ^ d := by
      rw [← pow_mul]; exact dvd_pow_self p (Nat.mul_pos ht hd).ne'
    have h1 := Nat.dvd_sub hp_qd hdvd
    rw [show (p ^ t) ^ d - ((p ^ t) ^ d - 1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  obtain ⟨ζE, hζE_pow, hζE_ord⟩ := exists_prim_root_finSubfield (E := E) N hN hcop
  have hmem : ∀ x : E, x ^ N = 1 → x ∈ finSubfieldA E p (t * d) := fun x hx => by
    change x ^ (p ^ (t * d)) = x
    rw [pow_mul, show (p ^ t) ^ d = N + 1 by omega, pow_succ, hx, one_mul]
  let ζ : (finSubfieldA E p (t * d))ˣ :=
    ⟨⟨ζE.1, hmem ζE.1 (congrArg Units.val hζE_pow)⟩,
     ⟨ζE.inv, hmem ζE.inv (congrArg Units.val (show ζE⁻¹ ^ N = 1 by rw [inv_pow, hζE_pow, inv_one]))⟩,
     Subtype.ext ζE.mul_inv, Subtype.ext ζE.inv_mul⟩
  refine ⟨hN, hcop, ζ, Units.ext (Subtype.ext (congrArg Units.val hζE_pow)), hζE_ord⟩

/-- `conjPoly` commutes with `MvPolynomial.map` along any ring homomorphism. -/
lemma map_conjPoly {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (b : (Matrix (Fin m) (Fin m) R)ˣ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    MvPolynomial.map f (conjPoly b p) = conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [conjPoly]
  | add a c ha hc =>
    have h1 : conjPoly b (a + c) = conjPoly b a + conjPoly b c := map_add (bind₁ _) a c
    have h2 : conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f a + MvPolynomial.map f c) =
        conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f a) +
        conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f c) := map_add (bind₁ _) _ _
    rw [h1, map_add, map_add, h2, ha, hc]
  | mul_X a z ha =>
    have h1 : conjPoly b (a * X z) = conjPoly b a * conjPoly b (X z) := map_mul (bind₁ _) a (X z)
    have h2 : conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f a * X z) =
        conjPoly (Units.map f.mapMatrix.toMonoidHom b) (MvPolynomial.map f a) *
        conjPoly (Units.map f.mapMatrix.toMonoidHom b) (X z) := map_mul (bind₁ _) _ _
    rw [h1, map_mul, map_mul, map_X, h2, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    cases bl <;> simp [conjPoly, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma conjPoly_X_comp {R : Type} [CommRing R] {m : ℕ}
    (a b : (Matrix (Fin m) (Fin m) R)ˣ) (bl : Bool) (i j : Fin m) :
    conjPoly a (conjPoly b (X (bl, i, j))) = conjPoly (b * a) (X (bl, i, j)) := by
  have h1 : ∀ (c : (Matrix (Fin m) (Fin m) R)ˣ) (u v : Fin m),
      conjPoly c (X (bl, u, v)) = ∑ r, ∑ s, C (c.val u r * c.inv s v) * X (bl, r, s) := fun c u v => by
    cases bl <;> simp [conjPoly]
  rw [h1 b i j, h1 (b * a) i j]
  have hinv : (b * a).inv = a.inv * b.inv := rfl
  have hev : conjPoly a (∑ u, ∑ v, C (b.val i u * b.inv v j) * X (bl, u, v)) =
      ∑ u, ∑ v, C (b.val i u * b.inv v j) * conjPoly a (X (bl, u, v)) := by
    simp [conjPoly, map_sum, map_mul]
  rw [hev]
  simp_rw [h1 a, Finset.mul_sum, ← mul_assoc, ← map_mul]
  calc ∑ u, ∑ v, ∑ r, ∑ s, C (b.val i u * b.inv v j * (a.val u r * a.inv s v)) * X (bl, r, s)
      = ∑ u, ∑ r, ∑ v, ∑ s, C (b.val i u * b.inv v j * (a.val u r * a.inv s v)) * X (bl, r, s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ u, ∑ v, ∑ s, C (b.val i u * b.inv v j * (a.val u r * a.inv s v)) * X (bl, r, s) :=
          Finset.sum_comm
    _ = ∑ r, ∑ u, ∑ s, ∑ v, C (b.val i u * b.inv v j * (a.val u r * a.inv s v)) * X (bl, r, s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ u, ∑ v, C (b.val i u * b.inv v j * (a.val u r * a.inv s v)) * X (bl, r, s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, C ((b * a).val i r * (b * a).inv s j) * X (bl, r, s) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            simp only [Units.val_mul, hinv, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              congr 2; ring

/-- `conjPoly` composes as `conjPoly a (conjPoly b p) = conjPoly (b * a) p`. -/
lemma conjPoly_comp {R : Type} [CommRing R] {m : ℕ}
    (a b : (Matrix (Fin m) (Fin m) R)ˣ) (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    conjPoly a (conjPoly b p) = conjPoly (b * a) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [conjPoly]
  | add p₁ p₂ h₁ h₂ =>
    have hb : conjPoly b (p₁ + p₂) = conjPoly b p₁ + conjPoly b p₂ := map_add (bind₁ _) _ _
    have ha' : conjPoly a (conjPoly b p₁ + conjPoly b p₂) = conjPoly a (conjPoly b p₁) + conjPoly a (conjPoly b p₂) :=
      map_add (bind₁ _) _ _
    have hba : conjPoly (b * a) (p₁ + p₂) = conjPoly (b * a) p₁ + conjPoly (b * a) p₂ := map_add (bind₁ _) _ _
    rw [hb, ha', hba, h₁, h₂]
  | mul_X p₁ z h₁ =>
    have hb : conjPoly b (p₁ * X z) = conjPoly b p₁ * conjPoly b (X z) := map_mul (bind₁ _) _ _
    have ha' : conjPoly a (conjPoly b p₁ * conjPoly b (X z)) = conjPoly a (conjPoly b p₁) * conjPoly a (conjPoly b (X z)) :=
      map_mul (bind₁ _) _ _
    have hba : conjPoly (b * a) (p₁ * X z) = conjPoly (b * a) p₁ * conjPoly (b * a) (X z) := map_mul (bind₁ _) _ _
    rw [hb, ha', hba, h₁, conjPoly_X_comp a b z.1 z.2.1 z.2.2]

lemma conjPoly_one {R : Type} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    conjPoly (1 : (Matrix (Fin m) (Fin m) R)ˣ) p = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [conjPoly]
  | add a b ha hb =>
    have h1 : conjPoly (1 : (Matrix (Fin m) (Fin m) R)ˣ) (a + b) = conjPoly 1 a + conjPoly 1 b :=
      map_add (bind₁ _) _ _
    rw [h1, ha, hb]
  | mul_X a z ha =>
    have h1 : conjPoly (1 : (Matrix (Fin m) (Fin m) R)ˣ) (a * X z) = conjPoly 1 a * conjPoly 1 (X z) :=
      map_mul (bind₁ _) _ _
    rw [h1, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    cases bl <;> (
      simp only [conjPoly, bind₁_X_right, Bool.false_eq_true, ite_false, ite_true,
        Units.val_one, Units.inv_eq_val_inv, inv_one, Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun u _ hu => by simp [Ne.symm hu]) (fun h => (h (Finset.mem_univ i)).elim)]
      rw [Finset.sum_eq_single j (fun v _ hv => by simp [hv]) (fun h => (h (Finset.mem_univ j)).elim)]
      simp)

/-- Lift a `kd`-point `w₀ ∈ R₂(kd)` along an `OL`-smooth slice `(cols, g_OL, D_OL)` whose
reduction mod `πL` equals `(g_k, D_k)` over `k`. -/
lemma lift_smooth_kd_point_OL
    {kd OL k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL] [Field k]
    {m c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ'_tf : ∀ q, C πL * q ∈ J' → q ∈ J')
    (hunit_J : ∀ (x : Bool × Fin m × Fin m → OL), (∀ q ∈ J', eval x q = 0) →
      ∃ u : (Matrix (Fin m) (Fin m) OL)ˣ, matPtL u = x)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_OL : MvPolynomial (Bool × Fin m × Fin m) OL)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (hg_mem : ∀ i, g_OL i ∈ J')
    (hg_map : ∀ i, MvPolynomial.map red (g_OL i) = g_k i)
    (hD_map : MvPolynomial.map red D_OL = D_k)
    (hD_span : ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
      (r : MvPolynomial (Bool × Fin m × Fin m) OL),
      D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i = C πL * r)
    (w₀ : (Matrix (Fin m) (Fin m) kd)ˣ)
    (hw0_zero : ∀ i, eval (matPtL (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀)) (g_k i) = 0)
    (hD_ne : eval (matPtL (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀)) D_k ≠ 0)
    (hjac_ne : eval (matPtL (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0) :
    ∃ yH : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL yH) q = 0) ∧
      ∀ i j, red (yH.val i j) = ι_kd_k (w₀.val i j) := by
  let x₀ : (Matrix (Fin m) (Fin m) OL)ˣ := Units.map (ι_kd_OL.mapMatrix.toMonoidHom) w₀
  let wk : (Matrix (Fin m) (Fin m) k)ˣ := Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀
  have hpt : red ∘ matPtL x₀ = matPtL wk := by
    funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, x₀, wk, RingHom.mapMatrix_apply, Matrix.map_apply, hcomm]
  have hred_ev : ∀ p : MvPolynomial (Bool × Fin m × Fin m) OL,
      red (eval (matPtL x₀) p) = eval (matPtL wk) (MvPolynomial.map red p) := fun p => by
    rw [eval_map, ← hpt]
    have h := MvPolynomial.hom_eval₂ p (RingHom.id OL) red (matPtL x₀)
    rwa [RingHom.comp_id] at h
  obtain ⟨yH, hyH_J, hyH_cong, _⟩ := lift_smooth_point hπL red hred_ker J' hJ'_tf hunit_J cols
    g_OL hg_mem D_OL hD_span x₀
    (fun i => (hred_ker _).mp (by rw [hred_ev, hg_map i, hw0_zero i]))
    (fun hdvd => hD_ne (by rw [← hD_map, ← hred_ev]; exact (hred_ker _).mpr hdvd))
    (fun hdvd => hjac_ne (by
      have h1 : red (Matrix.of fun i j : Fin c => eval (matPtL x₀) (pderiv (cols j) (g_OL i))).det =
          eval (matPtL wk) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det := by
        rw [RingHom.map_det, RingHom.map_det]
        congr 1; ext i j
        change red (eval (matPtL x₀) (pderiv (cols j) (g_OL i))) = eval (matPtL wk) (pderiv (cols j) (g_k i))
        rw [hred_ev, ← MvPolynomial.pderiv_map, hg_map i]
      rw [← h1]; exact (hred_ker _).mpr hdvd))
  refine ⟨yH, hyH_J, fun i j => ?_⟩
  have h0 : red (yH.val i j - x₀.val i j) = 0 := (hred_ker _).mpr (hyH_cong i j)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]; exact hcomm (w₀.val i j)

/-- Variant of `lift_slice_mod_pi` for polynomials already over `OL`. -/
lemma lift_slice_mod_pi_OL
    {kd OL k σ : Type} [Field kd] [CommRing OL] [IsLocalRing OL] [Field k]
    {πL : OL} (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ c : kd, red z = ι_kd_k c)
    (J' : Ideal (MvPolynomial σ OL))
    (fiber : Ideal (MvPolynomial σ k))
    (hfiber : fiber = Ideal.map (MvPolynomial.map red) J')
    {c : ℕ} (g_OL : Fin c → MvPolynomial σ OL) (D_OL : MvPolynomial σ OL)
    (g_kd : Fin c → MvPolynomial σ kd) (D_kd : MvPolynomial σ kd)
    (hg_map : ∀ i, MvPolynomial.map red (g_OL i) = MvPolynomial.map ι_kd_k (g_kd i))
    (hD_map : MvPolynomial.map red D_OL = MvPolynomial.map ι_kd_k D_kd)
    (hD_span_k : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈ Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i))) :
    ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial σ OL) (r : MvPolynomial σ OL),
      D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i = C πL * r := fun h hh => by
  classical
  have hh_fib : MvPolynomial.map red h ∈ fiber := hfiber ▸ Ideal.mem_map_of_mem _ hh
  obtain ⟨M, hM⟩ := hD_span_k _ hh_fib
  -- Lift `map red h` to `h_kd ∈ kd[σ]` using `hred_surj`, then descend `hM` via `ideal_map_mem_iff_of_field`!
  have hc_ex : ∀ μ : σ →₀ ℕ, ∃ a : kd, red (h.coeff μ) = ι_kd_k a := fun μ => hred_surj _
  choose hc hhc using hc_ex
  let h_kd : MvPolynomial σ kd := ∑ μ ∈ h.support, monomial μ (hc μ)
  have hh_kd_map : MvPolynomial.map ι_kd_k h_kd = MvPolynomial.map red h := by
    ext μ; rw [coeff_map, coeff_map]; dsimp only [h_kd]; rw [coeff_sum]
    by_cases hμ : μ ∈ h.support
    · rw [Finset.sum_eq_single μ]
      · simp [coeff_monomial, hhc μ]
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro hm; exact (hm hμ).elim
    · rw [notMem_support_iff.mp hμ, map_zero, Finset.sum_eq_zero]
      · simp
      · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
  have hmem_map : MvPolynomial.map ι_kd_k (D_kd ^ M * h_kd) ∈
      Ideal.map (MvPolynomial.map ι_kd_k) (Ideal.span (Set.range g_kd)) := by
    rw [map_mul, map_pow, hh_kd_map, Ideal.map_span]
    have hrange : MvPolynomial.map ι_kd_k '' Set.range g_kd = Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i) := by
      ext q; constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨g_kd i, ⟨i, rfl⟩, rfl⟩
    rwa [hrange]
  have hmem_kd : D_kd ^ M * h_kd ∈ Ideal.span (Set.range g_kd) :=
    ideal_map_contraction ι_kd_k _ _ hmem_map
  have hrep_kd : ∃ a : Fin c → MvPolynomial σ kd, ∑ i : Fin c, a i * g_kd i = D_kd ^ M * h_kd := by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hmem_kd
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by
        rw [Finset.sum_eq_single i (fun j _ hne => by simp [Pi.single_eq_of_ne hne])
          (fun hm => (hm (Finset.mem_univ i)).elim)]
        simp⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb]⟩
    · rintro r _ _ ⟨a, ha⟩
      exact ⟨fun i => r * a i, by simp_rw [mul_assoc, ← Finset.mul_sum, ha, smul_eq_mul]⟩
  obtain ⟨a_kd, ha_kd⟩ := hrep_kd
  let a : Fin c → MvPolynomial σ OL := fun i => MvPolynomial.map ι_kd_OL (a_kd i)
  have ha : MvPolynomial.map red (D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i) = 0 := by
    rw [map_sub, map_mul, map_pow, hD_map, map_sum, sub_eq_zero, ← hh_kd_map, ← map_pow, ← map_mul, ← ha_kd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul (MvPolynomial.map ι_kd_k), map_mul (MvPolynomial.map red),
      show MvPolynomial.map red (a i) = MvPolynomial.map ι_kd_k (a_kd i) from by
        dsimp only [a]; rw [MvPolynomial.map_map, show red.comp ι_kd_OL = ι_kd_k from RingHom.ext hcomm],
      hg_map i]
  have hdvd_coeff : ∀ μ : σ →₀ ℕ, πL ∣ (D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i).coeff μ := fun μ =>
    (hred_ker _).mp (by rw [← coeff_map, ha]; simp)
  choose rμ hrμ using hdvd_coeff
  let r : MvPolynomial σ OL :=
    ∑ μ ∈ (D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i).support, monomial μ (rμ μ)
  refine ⟨M, a, r, ?_⟩
  ext μ; rw [coeff_C_mul]; dsimp only [r]; rw [coeff_sum]
  by_cases hμ : μ ∈ (D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i).support
  · rw [Finset.sum_eq_single μ]
    · simp only [coeff_monomial, ite_true]; exact hrμ μ
    · intro ν _ hne; simp [coeff_monomial, hne]
    · intro hm; exact (hm hμ).elim
  · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero]
    · simp
    · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]

/-- Given a smooth slice `(cols, g_kd, D_kd)` over `kd` and a `kd`-point `w₀` of `R₂` where
`D_kd(w₀) ≠ 0` and `det jac_{cols}(g_kd)(w₀) ≠ 0`, produce the tangent-space lifting pair
`(hTang_of, hTang_to)` for `GmemOfIdeal πL J'` and `gLieOfIdeal πL J'` at `1`. -/
lemma tangent_lift_pair_at_one
    {E L kd k : Type} [Field E] [Field L] [Field kd] [Field k]
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ c : kd, red z = ι_kd_k c)
    {m c : ℕ}
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ'_iff : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
      q ∈ J' ↔ ∀ g ∈ G₂, eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ q ∈ J', eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hJ'_tf : ∀ q, C πL * q ∈ J' → q ∈ J')
    (hunit_mem : ∀ q ∈ unitEqs OL m, q ∈ J')
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber : fiber = Ideal.map (MvPolynomial.map red) J')
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_OL : MvPolynomial (Bool × Fin m × Fin m) OL)
    (g_kd : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem_J : ∀ i, g_OL i ∈ J')
    (hg_map : ∀ i, MvPolynomial.map red (g_OL i) = MvPolynomial.map ι_kd_k (g_kd i))
    (hD_map : MvPolynomial.map red D_OL = MvPolynomial.map ι_kd_k D_kd)
    (hD_span_k : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i)))
    (w₀ : (Matrix (Fin m) (Fin m) kd)ˣ)
    (hw0_g : ∀ i, eval (matPtL w₀) (g_kd i) = 0)
    (hw0_D : eval (matPtL w₀) D_kd ≠ 0)
    (hw0_j : eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0) :
    (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL),
      GmemOfIdeal πL J' (l + 1) (unitOneAdd (t := πL ^ l)
        (by rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self πL (by omega)) A) →
      gLieOfIdeal πL J' A) ∧
    (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL), gLieOfIdeal πL J' A →
      GmemOfIdeal πL J' (l + 1) (unitOneAdd (t := πL ^ l)
        (by rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self πL (by omega)) A)) := by
  classical
  let inclL := i_L_E.comp i_OL_L
  have hinj : Function.Injective inclL := hi_L_E.comp hi_OL_L
  have hunit_J := hunit_of_ideal_van i_OL_L i_L_E hi_OL_L hi_L_E J' hunit_mem
  have hD_span := lift_slice_mod_pi_OL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj J' fiber hfiber
    g_OL D_OL g_kd D_kd hg_map hD_map hD_span_k
  have h1_J : ∀ q ∈ J', eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) q = 0 := fun q hq => by
    have h0 := (hJ'_iff q).mp hq 1 G₂.one_mem
    have hpt : inclL ∘ matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ) = matPtL 1 := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, Matrix.one_apply, apply_ite inclL]
    have h1 := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL 1)
    rw [RingHom.comp_id, show (fun i => inclL (matPtL 1 i)) = matPtL 1 from hpt] at h1
    exact (map_eq_zero_iff inclL hinj).mp (h1.trans h0)
  let wk : (Matrix (Fin m) (Fin m) k)ˣ := Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀
  have hwk_pt : matPtL wk = ι_kd_k ∘ matPtL w₀ := by
    funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, wk, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hwk_ev : ∀ p : MvPolynomial (Bool × Fin m × Fin m) kd,
      eval (matPtL wk) (MvPolynomial.map ι_kd_k p) = ι_kd_k (eval (matPtL w₀) p) := fun p => by
    rw [hwk_pt, eval_map]
    change eval₂ ι_kd_k (fun i => ι_kd_k (matPtL w₀ i)) p = _
    simpa [RingHom.comp_id, eval₂_id] using (MvPolynomial.hom_eval₂ p (RingHom.id kd) ι_kd_k (matPtL w₀)).symm
  obtain ⟨zH, hzH_J, hzH_red⟩ := lift_smooth_kd_point_OL hπL red hred_ker ι_kd_OL ι_kd_k hcomm
    J' hJ'_tf hunit_J cols g_OL D_OL (fun i => MvPolynomial.map ι_kd_k (g_kd i)) (MvPolynomial.map ι_kd_k D_kd)
    hg_mem_J hg_map hD_map hD_span w₀
    (fun i => by rw [hwk_ev, hw0_g i, map_zero])
    (fun h0 => hw0_D (ι_kd_k.injective (by rwa [← hwk_ev, map_zero])))
    (fun h0 => hw0_j (ι_kd_k.injective (by
      rw [map_zero, ← hwk_ev, RingHom.map_det, RingHom.map_det, ← h0, RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun i j => by
        change eval (matPtL wk) (MvPolynomial.map ι_kd_k (pderiv (cols j) (g_kd i))) =
          eval (matPtL wk) (pderiv (cols j) (MvPolynomial.map ι_kd_k (g_kd i)))
        rw [MvPolynomial.pderiv_map]))))
  have hzH_G : Units.map (inclL.mapMatrix.toMonoidHom) zH ∈ G₂ :=
    (hG₂_cut _).mpr fun q hq => by
      have hpt : inclL ∘ matPtL zH = matPtL (Units.map (inclL.mapMatrix.toMonoidHom) zH) := by
        funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
      have h := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL zH)
      rw [RingHom.comp_id, show (fun i => inclL (matPtL zH i)) = _ from hpt,
        show eval₂ (RingHom.id OL) (matPtL zH) q = eval (matPtL zH) q from rfl, hzH_J q hq, map_zero] at h
      exact h.symm
  let g₁ : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL := fun i => leftMulPoly zH (g_OL i)
  let D₁ : MvPolynomial (Bool × Fin m × Fin m) OL := leftMulPoly zH D_OL
  have hlt_J : ∀ q ∈ J', leftMulPoly zH q ∈ J' := fun q hq =>
    (hJ'_iff _).mpr fun g hg => by
      rw [eval₂_leftMulPoly inclL zH g q]
      exact (hJ'_iff q).mp hq _ (G₂.mul_mem hzH_G hg)
  have hlt_inv_J : ∀ q ∈ J', leftMulPoly zH⁻¹ q ∈ J' := fun q hq =>
    (hJ'_iff _).mpr fun g hg => by
      rw [eval₂_leftMulPoly inclL zH⁻¹ g q]
      have : Units.map (inclL.mapMatrix.toMonoidHom) zH⁻¹ =
          (Units.map (inclL.mapMatrix.toMonoidHom) zH)⁻¹ := map_inv _ _
      rw [this]
      exact (hJ'_iff q).mp hq _ (G₂.mul_mem (G₂.inv_mem hzH_G) hg)
  have hg₁_mem : ∀ i, g₁ i ∈ J' := fun i => hlt_J _ (hg_mem_J i)
  have hcomp_id : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
      leftMulPoly zH (leftMulPoly zH⁻¹ q) = q := fun q => by
    rw [leftMulPoly_comp, inv_mul_cancel]
    induction q using MvPolynomial.induction_on with
    | C r => simp [leftMulPoly]
    | add a b ha hb => rw [map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, ha]; congr 1
      rcases z with ⟨bl, i, j⟩; cases bl <;> simp [leftMulPoly, Matrix.one_apply]
  have hD₁_span : ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
      (r : MvPolynomial (Bool × Fin m × Fin m) OL),
      D₁ ^ M * h - ∑ i : Fin c, a i * g₁ i = C πL * r := fun h hh => by
    obtain ⟨M, a, r, hr⟩ := hD_span (leftMulPoly zH⁻¹ h) (hlt_inv_J h hh)
    have hmap := congrArg (leftMulPoly zH) hr
    rw [map_sub, map_mul, map_pow, hcomp_id, map_sum, map_mul,
      show leftMulPoly zH (C πL) = C πL from aeval_C _ _] at hmap
    refine ⟨M, fun i => leftMulPoly zH (a i), leftMulPoly zH r, ?_⟩
    simpa [D₁, g₁, map_mul] using hmap
  have hD₁_res : ¬ πL ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D₁ := by
    have hev : eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D₁ = eval (matPtL zH) D_OL := by
      have h := eval₂_leftMulPoly (RingHom.id OL) zH 1 D_OL
      simpa [D₁, eval₂_id, Units.map_id] using h
    rw [hev]; intro hdvd
    have h0 : red (eval (matPtL zH) D_OL) = 0 := (hred_ker _).mpr hdvd
    have hred_eq : red (eval (matPtL zH) D_OL) = ι_kd_k (eval (matPtL w₀) D_kd) := by
      have h1 := MvPolynomial.hom_eval₂ D_OL (RingHom.id OL) red (matPtL zH)
      rw [RingHom.comp_id] at h1
      have hpt : red ∘ matPtL zH = matPtL wk := by
        have hval : red.mapMatrix zH.val = ι_kd_k.mapMatrix w₀.val := Matrix.ext hzH_red
        have hinv : red.mapMatrix zH.inv = ι_kd_k.mapMatrix w₀.inv := by
          have hmul1 : red.mapMatrix zH.inv * ι_kd_k.mapMatrix w₀.val = 1 := by
            rw [← hval, ← map_mul, show zH.inv * zH.val = 1 from zH.inv_mul, map_one]
          have h2 := congrArg (· * ι_kd_k.mapMatrix w₀.inv) hmul1
          rw [Matrix.mul_assoc, ← map_mul, show w₀.val * w₀.inv = 1 from w₀.mul_inv, map_one, Matrix.mul_one, Matrix.one_mul] at h2
          exact h2
        funext ⟨bl, i, j⟩
        cases bl
        · exact congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hinv
        · exact hzH_red i j
      rw [← hwk_ev D_kd, ← hD_map, eval_map, ← hpt]
      exact h1
    exact hw0_D (ι_kd_k.injective (by rwa [map_zero, ← hred_eq]))
  let z_k : (Matrix (Fin m) (Fin m) k)ˣ := Units.map (red.mapMatrix.toMonoidHom) zH
  let g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k := fun i => MvPolynomial.map ι_kd_k (g_kd i)
  have hzk_eq : z_k = Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀ :=
    Units.ext (Matrix.ext hzH_red)
  have hdet_k : eval (matPt z_k) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 := by
    rw [hzk_eq]
    have hpt : matPt (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀) = ι_kd_k ∘ matPtL w₀ := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 : eval (matPt (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det =
        ι_kd_k (eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det) := by
      rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]
      congr 1; ext i j
      change eval _ (pderiv (cols j) (MvPolynomial.map ι_kd_k (g_kd i))) =
        ι_kd_k (eval (matPtL w₀) (pderiv (cols j) (g_kd i)))
      rw [MvPolynomial.pderiv_map, hpt, eval_map]
      exact (MvPolynomial.hom_eval₂ _ (RingHom.id kd) ι_kd_k (matPtL w₀)).symm
    rw [h1]; exact fun h0 => hw0_j (ι_kd_k.injective (by rwa [map_zero]))
  have hli_k : LinearIndependent k (fun i : Fin c => fun z : Bool × Fin m × Fin m =>
      eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k i)))) :=
    leftMulPoly_full_row_rank z_k g_k cols hdet_k
  obtain ⟨c₁, sel, piv, hpiv_det, hspan_row⟩ :=
    extract_row_basis (fun i : Fin c => fun z : Bool × Fin m × Fin m =>
      eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k i))))
  have hsel_inj : Function.Injective sel := by
    intro i j hij; by_contra hne
    have hrow : (fun l : Fin c₁ => eval (matPt 1) (pderiv (piv l) (leftMulPoly z_k (g_k (sel i))))) =
        (fun l : Fin c₁ => eval (matPt 1) (pderiv (piv l) (leftMulPoly z_k (g_k (sel j))))) := by rw [hij]
    exact hpiv_det.ne_zero (Matrix.det_zero_of_row_eq hne hrow)
  have hsel_surj : Function.Surjective sel := by
    intro a; by_contra hnot
    obtain ⟨cf, hcf⟩ := hspan_row a
    let v : Fin c → k := Pi.single a 1 - ∑ i : Fin c₁, cf i • Pi.single (sel i) 1
    have hv0 : ∑ l : Fin c, v l • (fun z => eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k l)))) = 0 := by
      funext z
      simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib,
        Finset.sum_mul, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_eq_single a (fun _ _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (fun h => (h (Finset.mem_univ a)).elim)]
      rw [Pi.single_eq_same, one_mul, Finset.sum_comm]
      have hR : ∑ i : Fin c₁, ∑ l : Fin c, cf i * (Pi.single (M := fun _ => k) (sel i) 1 l) *
          eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k l))) =
          ∑ i : Fin c₁, cf i * eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k (sel i)))) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single (sel i) (fun _ _ h => by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul])
            (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Pi.single_eq_same, mul_one]
      rw [hR]
      have hc := congrFun hcf z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
      rw [← hc, sub_self]
    have hva := (Fintype.linearIndependent_iff.mp hli_k) v hv0 a
    have hv_val : v a = 1 := by
      simp only [v, Pi.sub_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hs0 : ∑ i : Fin c₁, cf i * (Pi.single (M := fun _ => k) (sel i) 1 a) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Pi.single_eq_of_ne (show a ≠ sel i from fun h => hnot ⟨i, h.symm⟩), mul_zero]
      rw [hs0, sub_zero]
    exact one_ne_zero (hv_val.symm.trans hva)
  let e_sel : Fin c₁ ≃ Fin c := Equiv.ofBijective sel ⟨hsel_inj, hsel_surj⟩
  let cols₁ : Fin c ↪ Bool × Fin m × Fin m :=
    ⟨fun j => piv (e_sel.symm j), fun j₁ j₂ h => e_sel.symm.injective (piv.injective h)⟩
  have hjac₁_res : ¬ πL ∣ (Matrix.of fun i j : Fin c =>
      eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))).det := by
    intro hdvd
    have h0 : red (Matrix.of fun i j : Fin c =>
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))).det = 0 :=
      (hred_ker _).mpr hdvd
    have hmat_eq : red.mapMatrix (Matrix.of fun i j : Fin c =>
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))) =
        (Matrix.of fun a b : Fin c₁ =>
          eval (matPt 1) (pderiv (piv b) (leftMulPoly z_k (g_k (sel a))))).reindex e_sel e_sel := by
      ext i j
      change red (eval (matPtL 1) (pderiv (cols₁ j) (leftMulPoly zH (g_OL i)))) =
        eval (matPt 1) (pderiv (piv (e_sel.symm j)) (leftMulPoly z_k (g_k (sel (e_sel.symm i)))))
      have hsi : sel (e_sel.symm i) = i := e_sel.apply_symm_apply i
      rw [hsi]
      have hred_g : MvPolynomial.map red (leftMulPoly zH (g_OL i)) = leftMulPoly z_k (g_k i) := by
        rw [map_leftMulPoly, hg_map i]
      have hpt1 : red ∘ matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) := by
        funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, matPt, Matrix.one_apply, apply_ite red]
      have h1 := MvPolynomial.hom_eval₂ (pderiv (cols₁ j) (g₁ i)) (RingHom.id OL) red (matPtL 1)
      rw [RingHom.comp_id] at h1
      rw [show eval (matPtL 1) (pderiv (cols₁ j) (g₁ i)) = eval₂ (RingHom.id OL) (matPtL 1) (pderiv (cols₁ j) (g₁ i)) from rfl,
        h1, show (fun u => red (matPtL 1 u)) = matPt 1 from hpt1, ← eval_map, ← MvPolynomial.pderiv_map, hred_g]; rfl
    rw [RingHom.map_det, hmat_eq, Matrix.det_reindex_self] at h0
    exact hpiv_det.ne_zero h0
  exact tangent_lift_pair hπL red hred_ker J' h1_J hJ'_tf hunit_J
    cols₁ g₁ hg₁_mem D₁ hD₁_span hD₁_res hjac₁_res

/-- Build the level-`d'` unramified ring `OL'`, residue map `red'`, constant embeddings,
extension ideal `J'`, and lifted smooth slice `(g_kd', D_kd')` for any `d' > 0` divisible by `d`. -/
lemma build_ol_level
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E D κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field D] [Field κ] [CharP κ p] [Field k] [Algebra κ k] [IsAlgClosed k] [IsAlgClosure κ k]
    (i_D_E : D →+* E) (hi_D_E : Function.Injective i_D_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : O = (OE.comap i_D_E).toSubring)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (k₁_to_O : finSubfieldA E p t →+* O)
    (hk₁_val : ∀ z : finSubfieldA E p t, i_D_E (k₁_to_O z).1 = z.1)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (π : O) (hπ_irr : Irreducible π)
    (hdigit_O : ∀ x : O, ∃ (c : finSubfieldA E p t) (r : O), x = k₁_to_O c + π * r)
    (hOL_data : ∀ d : ℕ, 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : O →+* OL :=
        { toFun := fun x => ⟨⟨i_D_E x.1, Subfield.subset_closure (Or.inl ⟨x.1, rfl⟩)⟩,
            (show x.1 ∈ OE.comap i_D_E from hO_eq ▸ x.2)⟩
          map_one' := Subtype.ext (Subtype.ext (map_one i_D_E))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul i_D_E a.1 b.1))
          map_zero' := Subtype.ext (Subtype.ext (map_zero i_D_E))
          map_add' := fun a b => Subtype.ext (Subtype.ext (map_add i_D_E a.1 b.1)) }
      ∃ (e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL)
        (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL),
        Irreducible (j π) ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        (∀ z : finSubfieldA E p (t * d), (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = j π ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, i_D_E (c i) * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, i_D_E (c i) ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, i_D_E (c i) * (b i).val.val = 0 → ∀ i, c i = 0))
    {m c : ℕ}
    (H : Type) (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (redO : O →+* k) (hredO_ker : ∀ x : O, redO x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA E p t, redO (k₁_to_O z) = algebraMap κ k (e_k₁_κ z))
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J, eval₂ (i_D_E.comp O.subtype) (matPtL g) f = 0)
    (hJ_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_D_E (embD x z)) f = 0)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (g_rep : Fin c → List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O))
    (hg_rep_mem : ∀ i, ∀ pr ∈ g_rep i, pr.2 ∈ J)
    (hg_rep_eq : ∀ i, g_k i = ((g_rep i).map fun pr => pr.1 * MvPolynomial.map redO pr.2).sum)
    (d' : ℕ) (hd' : 0 < d')
    (hg_k_pow : ∀ i μ, ((g_k i).coeff μ) ^ (p ^ (t * d')) = (g_k i).coeff μ)
    (hg_pow : ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d')) = pr.1.coeff μ)
    (hD_pow : ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d')) = D_k.coeff μ) :
    let q := p ^ t
    let L' := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d') = x})
    let OL' := OE.comap L'.subtype
    let kd' := finSubfieldA E p (t * d')
    let j' : O →+* OL' :=
      { toFun := fun x => ⟨⟨i_D_E x.1, Subfield.subset_closure (Or.inl ⟨x.1, rfl⟩)⟩, hO_eq ▸ x.2⟩
        map_one' := Subtype.ext (Subtype.ext (map_one i_D_E))
        map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul i_D_E a.1 b.1))
        map_zero' := Subtype.ext (Subtype.ext (map_zero i_D_E))
        map_add' := fun a b => Subtype.ext (Subtype.ext (map_add i_D_E a.1 b.1)) }
    let incl' := L'.subtype.comp OL'.subtype
    let J' := Ideal.map (MvPolynomial.map j') J
    ∃ (red' : OL' →+* k) (ι_kd_OL' : kd' →+* OL') (ι_kd_k' : kd' →+* k)
      (g_OL' : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL')
      (D_OL' : MvPolynomial (Bool × Fin m × Fin m) OL')
      (g_kd' : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd')
      (D_kd' : MvPolynomial (Bool × Fin m × Fin m) kd'),
      Irreducible (j' π) ∧
      IsDiscreteValuationRing OL' ∧
      IsAdicComplete (maximalIdeal OL') OL' ∧
      (∀ x : OL', red' x = 0 ↔ j' π ∣ x) ∧
      (∀ x : O, red' (j' x) = redO x) ∧
      (∀ z : kd', (ι_kd_OL' z).val.val = z.1) ∧
      (∀ z : kd', red' (ι_kd_OL' z) = ι_kd_k' z) ∧
      (∀ z : OL', ∃ a : kd', red' z = ι_kd_k' a) ∧
      (∀ z : kd', ι_kd_k' z = e_K0 ⟨z.1, ⟨d', hd', z.2⟩⟩) ∧
      (∀ x : OL', ∃ (c₀ : kd') (r₀ : OL'), x = ι_kd_OL' c₀ + j' π * r₀) ∧
      (∀ f, f ∈ J' ↔ ∀ g ∈ G₂, eval₂ incl' (matPtL g) f = 0) ∧
      (∀ g : (Matrix (Fin m) (Fin m) E)ˣ, g ∈ G₂ ↔ ∀ f ∈ J', eval₂ incl' (matPtL g) f = 0) ∧
      (∀ f, C (j' π) * f ∈ J' → f ∈ J') ∧
      fiber = Ideal.map (MvPolynomial.map red') J' ∧
      (∀ i, MvPolynomial.map ι_kd_k' (g_kd' i) = g_k i) ∧
      MvPolynomial.map ι_kd_k' D_kd' = D_k ∧
      (∀ i, MvPolynomial.map red' (g_OL' i) = MvPolynomial.map ι_kd_k' (g_kd' i)) ∧
      MvPolynomial.map red' D_OL' = MvPolynomial.map ι_kd_k' D_kd' ∧
      (∀ i, g_OL' i ∈ J') ∧
      (∀ f ∈ unitEqs OL' m, f ∈ J') := by
  classical
  intro q L' OL' kd' j' incl' J'
  obtain ⟨e', ι_b', hfin_b', b', hπ'_irr, hOL'_dvr, hOL'_comp, he'_C, he'_X, hL'_coord, hhb_li⟩ :=
    hOL_data d' hd'
  letI : Fintype ι_b' := hfin_b'
  letI : IsDiscreteValuationRing OL' := hOL'_dvr
  letI : IsAdicComplete (maximalIdeal OL') OL' := hOL'_comp
  let ι_kd_OL' : kd' →+* OL' := e'.toRingHom.comp PowerSeries.C
  let ι_kd_k' : kd' →+* k :=
    { toFun := fun z => e_K0 ⟨z.1, ⟨d', hd', z.2⟩⟩
      map_one' := map_one e_K0
      map_mul' := fun a b => map_mul e_K0 ⟨a.1, ⟨d', hd', a.2⟩⟩ ⟨b.1, ⟨d', hd', b.2⟩⟩
      map_zero' := map_zero e_K0
      map_add' := fun a b => map_add e_K0 ⟨a.1, ⟨d', hd', a.2⟩⟩ ⟨b.1, ⟨d', hd', b.2⟩⟩ }
  let red' : OL' →+* k := (ι_kd_k'.comp PowerSeries.constantCoeff).comp e'.symm.toRingHom
  have hι_inj : Function.Injective ι_kd_k' := fun a b h =>
    Subtype.ext (congrArg (fun x : constClosure E p t => x.1) (e_K0.injective h))
  have hred'_ker : ∀ x : OL', red' x = 0 ↔ j' π ∣ x := fun x => by
    change ι_kd_k' (PowerSeries.constantCoeff (e'.symm x)) = 0 ↔ _
    rw [map_eq_zero_iff ι_kd_k' hι_inj]
    constructor
    · intro h0
      obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr h0
      refine ⟨e' r, ?_⟩
      have := congrArg e' hr; rwa [e'.apply_symm_apply, map_mul, he'_X] at this
    · rintro ⟨r, rfl⟩
      have h1 : e'.symm (j' π * r) = PowerSeries.X * e'.symm r := by
        apply e'.injective; rw [e'.apply_symm_apply, map_mul, he'_X, e'.apply_symm_apply]
      rw [h1, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hcomm' : ∀ z : kd', red' (ι_kd_OL' z) = ι_kd_k' z := fun z => by
    change ι_kd_k' (PowerSeries.constantCoeff (e'.symm (e' (PowerSeries.C z)))) = ι_kd_k' z
    rw [e'.symm_apply_apply, PowerSeries.constantCoeff_C]
  have hred'_j : ∀ x : O, red' (j' x) = redO x := fun x => by
    obtain ⟨c0, r, hx⟩ := hdigit_O x
    have hc0_kd : c0.1 ∈ kd' := by
      change c0.1 ^ (p ^ (t * d')) = c0.1
      rw [pow_mul]
      have hiter : ∀ k_n : ℕ, c0.1 ^ ((p ^ t) ^ k_n) = c0.1 := fun k_n => by
        induction k_n with
        | zero => simp
        | succ k_n ih => rw [pow_succ, pow_mul, ih]; exact c0.2
      exact hiter d'
    have hjc0 : j' (k₁_to_O c0) = ι_kd_OL' ⟨c0.1, hc0_kd⟩ :=
      Subtype.ext (Subtype.ext ((hk₁_val c0).trans (he'_C ⟨c0.1, hc0_kd⟩).symm))
    have hred_jπ : red' (j' π) = 0 := (hred'_ker _).mpr dvd_rfl
    have hred_π : redO π = 0 := (hredO_ker _).mpr dvd_rfl
    rw [hx, map_add j', map_mul j', map_add red', map_mul red', map_add redO, map_mul redO,
      hred_jπ, hred_π, zero_mul, zero_mul, add_zero, add_zero,
      hjc0, hcomm', hredO_k1 c0]
    exact he_K0_k1 c0
  have hL'_frac : ∀ x : L', ∃ a b : OL', b ≠ 0 ∧ x = a.val / b.val := fun x => by
    by_cases hx : x.val ∈ OE
    · exact ⟨⟨x, hx⟩, 1, one_ne_zero, by simp⟩
    · have hinv : x.val⁻¹ ∈ OE := (OE.mem_or_inv_mem x.val).resolve_left hx
      have hx0 : x ≠ 0 := fun h0 => hx (by rw [show x.val = 0 from congrArg Subtype.val h0]; exact OE.zero_mem)
      refine ⟨1, ⟨x⁻¹, hinv⟩, fun h0 => inv_ne_zero hx0 (congrArg Subtype.val h0), by simp⟩
  let i_D_L : D →+* L' :=
    { toFun := fun x => ⟨i_D_E x, Subfield.subset_closure (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one i_D_E)
      map_mul' := fun a b => Subtype.ext (map_mul i_D_E a b)
      map_zero' := Subtype.ext (map_zero i_D_E)
      map_add' := fun a b => Subtype.ext (map_add i_D_E a b) }
  have hb_coord : ∀ x : OL', ∃ cf : ι_b' → O, x = ∑ i : ι_b', j' (cf i) * b' i := fun x => by
    obtain ⟨cf, hcf, hmem⟩ := hL'_coord x.val
    have hO := hmem.mp x.2
    refine ⟨fun i => ⟨cf i, hO_eq ▸ hO i⟩, Subtype.ext (Subtype.ext ?_)⟩
    change x.val.val = (L'.subtype.comp OL'.subtype) (∑ i : ι_b', j' ⟨cf i, hO_eq ▸ hO i⟩ * b' i)
    rw [map_sum]; exact hcf
  obtain ⟨hJ'_iff_H, htf_raw, hvan_raw⟩ := ideal_map_j_and_vanIdeal O.subtype i_D_E i_D_L
    L'.subtype OL'.subtype j' (fun _ => rfl) (fun _ => rfl)
    Subtype.val_injective hi_D_E OL'.subtype_injective L'.subtype_injective
    hL'_frac b' hb_coord hhb_li embD J hJ_iff
  have hJ'_iff_G₂ : ∀ f, f ∈ J' ↔ ∀ g ∈ G₂, eval₂ incl' (matPtL g) f = 0 := fun f => by
    rw [hJ'_iff_H]
    have h := hJ_E_iff (MvPolynomial.map incl' f)
    simpa only [eval_map] using h.symm
  have hG₂_cut' : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ, g ∈ G₂ ↔ ∀ f ∈ J', eval₂ incl' (matPtL g) f = 0 := by
    intro g; rw [hG₂_cut]; constructor
    · intro hg f hf
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hf
      rintro _ ⟨q0, hq0, rfl⟩
      rw [eval₂_map]; exact hg q0 hq0
    · intro hg q0 hq0
      have h := hg (MvPolynomial.map j' q0) (Ideal.mem_map_of_mem _ hq0)
      rwa [eval₂_map] at h
  have hJ'_tf : ∀ f, C (j' π) * f ∈ J' → f ∈ J' := fun f hf => htf_raw hπ'_irr.ne_zero f hf
  have hfiber_eq' : fiber = Ideal.map (MvPolynomial.map red') J' := by
    rw [hfiber_eq, Ideal.map_map]
    refine congrArg (fun φ : MvPolynomial (Bool × Fin m × Fin m) O →+* MvPolynomial (Bool × Fin m × Fin m) k =>
      Ideal.map φ J) (RingHom.ext fun q0 => ?_)
    change MvPolynomial.map redO q0 = MvPolynomial.map red' (MvPolynomial.map j' q0)
    rw [MvPolynomial.map_map]; exact congrArg (fun ψ : O →+* k => MvPolynomial.map ψ q0) (RingHom.ext fun x => (hred'_j x).symm)
  have hlift_poly : ∀ (q0 : MvPolynomial (Bool × Fin m × Fin m) k),
      (∀ μ, (q0.coeff μ) ^ (p ^ (t * d')) = q0.coeff μ) →
      ∃ q_kd : MvPolynomial (Bool × Fin m × Fin m) kd', MvPolynomial.map ι_kd_k' q_kd = q0 := fun q0 hq0 => by
    let q_kd : MvPolynomial (Bool × Fin m × Fin m) kd' :=
      ∑ μ ∈ q0.support, monomial μ ⟨(e_K0.symm (q0.coeff μ)).1, he_K0_symm d' hd' _ (hq0 μ)⟩
    refine ⟨q_kd, ?_⟩
    ext μ; rw [coeff_map]; dsimp only [q_kd]; rw [coeff_sum]
    by_cases hμ : μ ∈ q0.support
    · rw [Finset.sum_eq_single μ]
      · simp only [coeff_monomial, ite_true]
        exact e_K0.apply_symm_apply (q0.coeff μ)
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro h; exact (h hμ).elim
    · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero]
      · simp
      · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
  have hlift_J' : ∀ (i : Fin c), ∃ qO ∈ J', MvPolynomial.map red' qO = g_k i := fun i => by
    have hstep : ∀ (L : List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O)),
        (∀ pr ∈ L, pr.2 ∈ J) →
        (∀ pr ∈ L, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d')) = pr.1.coeff μ) →
        ∃ qO ∈ J', MvPolynomial.map red' qO = (L.map fun pr => pr.1 * MvPolynomial.map redO pr.2).sum := by
      intro L hL hLp; induction L with
      | nil => exact ⟨0, J'.zero_mem, by simp⟩
      | cons pr L ih =>
        obtain ⟨a_kd, ha_map⟩ := hlift_poly pr.1 (hLp pr (List.mem_cons_self ..))
        obtain ⟨q_rest, hq_rest_mem, hq_rest_map⟩ := ih
          (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          (fun x hx => hLp x (List.mem_cons_of_mem _ hx))
        refine ⟨MvPolynomial.map ι_kd_OL' a_kd * MvPolynomial.map j' pr.2 + q_rest,
          J'.add_mem (J'.mul_mem_left _ (Ideal.mem_map_of_mem _ (hL pr (List.mem_cons_self ..)))) hq_rest_mem, ?_⟩
        rw [List.map_cons, List.sum_cons, map_add, map_mul, hq_rest_map, MvPolynomial.map_map,
          show red'.comp ι_kd_OL' = ι_kd_k' from RingHom.ext hcomm', ha_map, MvPolynomial.map_map,
          show red'.comp j' = redO from RingHom.ext hred'_j]
    obtain ⟨qO, hqO_mem, hqO_map⟩ := hstep (g_rep i) (hg_rep_mem i) (hg_pow i)
    exact ⟨qO, hqO_mem, hqO_map.trans (hg_rep_eq i).symm⟩
  choose g_OL' hg_mem_J' hg_map using hlift_J'
  choose g_kd' hg_kd_map using fun i => hlift_poly (g_k i) (hg_k_pow i)
  obtain ⟨D_kd', hD_map⟩ := hlift_poly D_k hD_pow
  let D_OL' : MvPolynomial (Bool × Fin m × Fin m) OL' := MvPolynomial.map ι_kd_OL' D_kd'
  have hD_map' : MvPolynomial.map red' D_OL' = MvPolynomial.map ι_kd_k' D_kd' := by
    dsimp only [D_OL']
    rw [MvPolynomial.map_map, show red'.comp ι_kd_OL' = ι_kd_k' from RingHom.ext hcomm']
  have hg_map' : ∀ i, MvPolynomial.map red' (g_OL' i) = MvPolynomial.map ι_kd_k' (g_kd' i) :=
    fun i => (hg_map i).trans (hg_kd_map i).symm
  have hunit_J' : ∀ f ∈ unitEqs OL' m, f ∈ J' := fun f hf =>
    (hJ'_iff_G₂ f).mpr fun g _ => by
      rw [← eval_map]
      exact (mem_unitEqs_iff (matPtL g)).mpr ⟨g, rfl⟩ _ (map_unitEqs incl' m f hf)
  have hdigit' : ∀ x : OL', ∃ (c₀ : kd') (r₀ : OL'), x = ι_kd_OL' c₀ + j' π * r₀ := fun x => by
    let c₀ := PowerSeries.constantCoeff (e'.symm x)
    obtain ⟨r0, hr0⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (e'.symm x - PowerSeries.C c₀) = 0 by simp [c₀])
    have h := congrArg e' hr0
    rw [map_sub, e'.apply_symm_apply, map_mul, he'_X] at h
    exact ⟨c₀, e' r0, eq_add_of_sub_eq' h⟩
  exact ⟨red', ι_kd_OL', ι_kd_k', g_OL', D_OL', g_kd', D_kd', hπ'_irr, inferInstance, inferInstance,
    hred'_ker, hred'_j, he'_C, hcomm', fun z => ⟨PowerSeries.constantCoeff (e'.symm z), rfl⟩,
    fun _ => rfl, hdigit', hJ'_iff_G₂, hG₂_cut', hJ'_tf, hfiber_eq', hg_kd_map, hD_map, hg_map', hD_map', hg_mem_J', hunit_J'⟩

/-- Express any element of `Ideal.map (MvPolynomial.map f) I` as a finite list sum
`∑ (a_l * map f h_l)` with `h_l ∈ I`. -/
lemma ideal_map_list_rep {O k σ : Type} [CommRing O] [CommRing k]
    (f : O →+* k) (I : Ideal (MvPolynomial σ O))
    {q : MvPolynomial σ k} (hq : q ∈ Ideal.map (MvPolynomial.map f) I) :
    ∃ L : List (MvPolynomial σ k × MvPolynomial σ O),
      (∀ pr ∈ L, pr.2 ∈ I) ∧
      q = (L.map fun pr => pr.1 * MvPolynomial.map f pr.2).sum := by
  refine Submodule.span_induction ?_ ⟨[], by simp, by simp⟩ ?_ ?_ hq
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨[(1, h)], fun pr hpr => by simpa [List.mem_singleton.mp hpr] using hh, by simp⟩
  · rintro _ _ _ _ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun pr hpr => (List.mem_append.mp hpr).elim (hL₁ pr) (hL₂ pr),
      by simp [List.map_append, List.sum_append]⟩
  · rintro r _ _ ⟨L, hL, rfl⟩
    refine ⟨L.map fun pr => (r * pr.1, pr.2), fun pr hpr => ?_, ?_⟩
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hpr
      exact hL q0 hq0
    · rw [smul_eq_mul]
      have hmul : ∀ L' : List (MvPolynomial σ k × MvPolynomial σ O),
          r * (L'.map fun pr => pr.1 * MvPolynomial.map f pr.2).sum =
            ((L'.map fun pr => (r * pr.1, pr.2)).map fun pr => pr.1 * MvPolynomial.map f pr.2).sum := by
        intro L'; induction L' with
        | nil => simp
        | cons pr L' ih => rw [List.map_cons, List.sum_cons, mul_add, ← mul_assoc, ih]; rfl
      exact hmul L

/-- If `Nat.Coprime N p` and `red : OL →+* k` has kernel `(πL)` with `CharP k p`, then `(N : OL)` is a unit. -/
lemma isUnit_natCast_of_coprime {OL k : Type} [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [Field k] {p N : ℕ} [Fact p.Prime] [CharP k p] (hcop : Nat.Coprime N p)
    {πL : OL} (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x) (hπL : Irreducible πL) :
    IsUnit (N : OL) := by
  by_contra hnu
  have hmem : (N : OL) ∈ maximalIdeal OL := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
  have h0 : (N : k) = 0 := by simpa [map_natCast] using (hred_ker (N : OL)).mpr hmem
  have hdvd : p ∣ N := (CharP.cast_eq_zero_iff k p N).mp h0
  exact (Fact.out : p.Prime).not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl)

/-- If `N₁ ∣ N'`, `ζ₁ ^ N₁ = 1`, and `ζ'` has exact order `N'` in a field `E`, then
`ζ₁ = ζ' ^ ((N' / N₁) * r₀)` for some `r₀ : ℕ`. -/
lemma exists_root_power {E : Type} [Field E] {N₁ N' : ℕ}
    (hN₁ : 0 < N₁) (hN' : 0 < N') (hdvd : N₁ ∣ N')
    (ζ₁ ζ' : Eˣ) (hζ₁ : ζ₁ ^ N₁ = 1) (hζ'_ord : ∀ k : ℕ, (ζ' : E) ^ k = 1 ↔ N' ∣ k) :
    ∃ r₀ : ℕ, ζ' ^ ((N' / N₁) * r₀) = ζ₁ := by
  classical
  let k₀ : ℕ := N' / N₁
  have hk₀_eq : k₀ * N₁ = N' := Nat.div_mul_cancel hdvd
  let η : Eˣ := ζ' ^ k₀
  have hη_ord : ∀ a b : ℕ, a < N₁ → b < N₁ → (η : E) ^ a = (η : E) ^ b → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (ζ' : E) ^ (k₀ * (b - a)) = 1 := by
        have hmul : (η : E) ^ a * (η : E) ^ (b - a) = (η : E) ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]; exact hab.symm
        have hsub : (η : E) ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a η.ne_zero) hmul
        simpa [η, Units.val_pow_eq_pow_val, ← pow_mul] using hsub
      have hd := (hζ'_ord (k₀ * (b - a))).mp h1
      rw [← hk₀_eq] at hd
      have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hk₀_eq; omega
      have hd' : N₁ ∣ b - a := (Nat.mul_dvd_mul_iff_left hk₀_pos).mp hd
      exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
    · have h1 : (ζ' : E) ^ (k₀ * (a - b)) = 1 := by
        have hmul : (η : E) ^ b * (η : E) ^ (a - b) = (η : E) ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]; exact hab
        have hsub : (η : E) ^ (a - b) = 1 := mul_left_cancel₀ (pow_ne_zero b η.ne_zero) hmul
        simpa [η, Units.val_pow_eq_pow_val, ← pow_mul] using hsub
      have hd := (hζ'_ord (k₀ * (a - b))).mp h1
      rw [← hk₀_eq] at hd
      have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hk₀_eq; omega
      have hd' : N₁ ∣ a - b := (Nat.mul_dvd_mul_iff_left hk₀_pos).mp hd
      exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
  let P : Polynomial E := Polynomial.X ^ N₁ - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial E => f.coeff N₁) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      if_neg hN₁.ne', sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  let S_pow : Finset E := (Finset.range N₁).image fun r => (η : E) ^ r
  have hsub : S_pow ⊆ P.roots.toFinset := fun x hx => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm r N₁, pow_mul,
      show (η : E) ^ N₁ = 1 by
        change ((ζ' : E) ^ k₀) ^ N₁ = 1; rw [← pow_mul, hk₀_eq]; exact (hζ'_ord N').mpr dvd_rfl,
      one_pow, sub_self]
  have hcard_S : S_pow.card = N₁ := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
      hη_ord a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab), Finset.card_range]
  have hcard_R : P.roots.toFinset.card ≤ N₁ :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
  have heq : S_pow = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : (ζ₁ : E) ∈ S_pow := by
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      show (ζ₁ : E) ^ N₁ = 1 from congrArg Units.val hζ₁, sub_self]
  obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hmem
  exact ⟨r₀, Units.ext (by simpa [η, Units.val_pow_eq_pow_val, ← pow_mul] using hr₀)⟩

/-- Helper: `d₁ ∣ d₂ → q ^ d₁ - 1 ∣ q ^ d₂ - 1` for `q ≥ 1`. -/
lemma pow_sub_one_dvd_pow_sub_one {q d₁ d₂ : ℕ} (hq : 1 ≤ q) (hd : d₁ ∣ d₂) :
    q ^ d₁ - 1 ∣ q ^ d₂ - 1 := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨∑ i ∈ Finset.range k, (q ^ d₁) ^ i, ?_⟩
  have h1 : 1 ≤ q ^ d₁ := Nat.one_le_pow _ _ hq
  have hgeom : (q ^ d₁ - 1) * (∑ i ∈ Finset.range k, (q ^ d₁) ^ i) = (q ^ d₁) ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      have hk : 1 ≤ (q ^ d₁) ^ k := Nat.one_le_pow _ _ h1
      zify [hk, h1, show 1 ≤ (q ^ d₁) ^ k * q ^ d₁ from Nat.mul_pos hk h1]
      ring
  rw [hgeom, pow_mul]

/-- Helper: given `d₁ ∣ d₂`, `q ^ d₁`-roots are also `q ^ d₂`-roots! -/
lemma pow_q_dvd_eq_self {E : Type} [Field E] {q d₁ d₂ : ℕ}
    (hdvd : d₁ ∣ d₂) {x : E} (hx : x ^ (q ^ d₁) = x) : x ^ (q ^ d₂) = x := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hx]

/-- Lift a finite cyclic torus along an `OL`-smooth slice `(g_OL, D_OL)` whose mod-`πL`
reduction equals `(map ι_kd_k g_kd, map ι_kd_k D_kd)`. -/
theorem lift_finite_torus_OL
    {E L kd k : Type} [Field E] [Field L] [Field kd] [Field k] [IsAlgClosed k]
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ c : kd, red z = ι_kd_k c)
    {m r₂ c N : ℕ} (hN : 0 < N) (hNu : IsUnit (N : OL))
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ'_iff : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
      q ∈ J' ↔ ∀ g ∈ G₂, eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ q ∈ J', eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hJ'_tf : ∀ q, C πL * q ∈ J' → q ∈ J')
    (hunit_mem : ∀ q ∈ unitEqs OL m, q ∈ J')
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber : fiber = Ideal.map (MvPolynomial.map red) J')
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_OL : MvPolynomial (Bool × Fin m × Fin m) OL)
    (g_kd : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem_J : ∀ i, g_OL i ∈ J')
    (hg_map : ∀ i, MvPolynomial.map red (g_OL i) = MvPolynomial.map ι_kd_k (g_kd i))
    (hD_map : MvPolynomial.map red D_OL = MvPolynomial.map ι_kd_k D_kd)
    (hD_span_k : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i)))
    (w₂ : Fin m → Fin r₂ → ℤ)
    (ζ : kdˣ) (hζ_pow : ζ ^ N = 1)
    (hw₀_exists : ∀ g : Fin r₂ → ZMod N, ∃ w₀ : (Matrix (Fin m) (Fin m) kd)ˣ,
      (∀ i, eval (matPtL w₀) (g_kd i) = 0) ∧
      eval (matPtL w₀) D_kd ≠ 0 ∧
      eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0 ∧
      (∀ i, eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val))) (g_kd i) = 0) ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val))) D_kd ≠ 0 ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val)))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0) :
    let ζ_k : kˣ := Units.map ι_kd_k.toMonoidHom ζ
    ∃ ρ : Multiplicative (Fin r₂ → ZMod N) →* (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ g, Units.map ((i_L_E.comp i_OL_L).mapMatrix.toMonoidHom) (ρ g) ∈ G₂) ∧
      (∀ g : Fin r₂ → ZMod N, ∀ i j,
        red ((ρ (Multiplicative.ofAdd g)).val i j) =
          (torUnit w₂ (fun a => ζ_k ^ (g a).val)).val i j) ∧
      ((∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL),
        GmemOfIdeal πL J' (l + 1) (unitOneAdd (t := πL ^ l)
          (by rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self πL (by omega)) A) →
        gLieOfIdeal πL J' A) ∧
       (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL), gLieOfIdeal πL J' A →
        GmemOfIdeal πL J' (l + 1) (unitOneAdd (t := πL ^ l)
          (by rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self πL (by omega)) A))) := by
  classical
  intro ζ_k
  haveI : NeZero N := ⟨hN.ne'⟩
  let inclL := i_L_E.comp i_OL_L
  have hinj : Function.Injective inclL := hi_L_E.comp hi_OL_L
  have hunit_J := hunit_of_ideal_van i_OL_L i_L_E hi_OL_L hi_L_E J' hunit_mem
  have hD_span := lift_slice_mod_pi_OL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj J' fiber hfiber
    g_OL D_OL g_kd D_kd hg_map hD_map hD_span_k
  obtain ⟨hG_one, hG_mul, hG_inv, hG_mod⟩ := gmem_group_props i_OL_L i_L_E hi_OL_L hi_L_E πL G₂ J' hG₂_cut
  obtain ⟨w₀_0, hw0_g, hw0_D, hw0_j, _, _, _⟩ := hw₀_exists 0
  have hTang := tangent_lift_pair_at_one i_OL_L i_L_E hi_OL_L hi_L_E hπL red hred_ker
    ι_kd_OL ι_kd_k hcomm hred_surj G₂ J' hJ'_iff hG₂_cut hJ'_tf hunit_mem fiber hfiber
    cols g_OL D_OL g_kd D_kd hg_mem_J hg_map hD_map hD_span_k w₀_0 hw0_g hw0_D hw0_j
  have hlift_pt : ∀ (y₀ : (Matrix (Fin m) (Fin m) kd)ˣ),
      (∀ i, eval (matPtL y₀) (g_kd i) = 0) →
      eval (matPtL y₀) D_kd ≠ 0 →
      eval (matPtL y₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0 →
      ∃ yH : (Matrix (Fin m) (Fin m) OL)ˣ,
        (∀ q ∈ J', eval (matPtL yH) q = 0) ∧
        ∀ i j, red (yH.val i j) = ι_kd_k (y₀.val i j) := fun y₀ hg hD hj => by
    let wk : (Matrix (Fin m) (Fin m) k)ˣ := Units.map (ι_kd_k.mapMatrix.toMonoidHom) y₀
    have hwk_pt : matPtL wk = ι_kd_k ∘ matPtL y₀ := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, wk, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hwk_ev : ∀ p : MvPolynomial (Bool × Fin m × Fin m) kd,
        eval (matPtL wk) (MvPolynomial.map ι_kd_k p) = ι_kd_k (eval (matPtL y₀) p) := fun p => by
      rw [hwk_pt, eval_map]
      change eval₂ ι_kd_k (fun i => ι_kd_k (matPtL y₀ i)) p = _
      simpa [RingHom.comp_id, eval₂_id] using (MvPolynomial.hom_eval₂ p (RingHom.id kd) ι_kd_k (matPtL y₀)).symm
    exact lift_smooth_kd_point_OL hπL red hred_ker ι_kd_OL ι_kd_k hcomm J' hJ'_tf hunit_J
      cols g_OL D_OL (fun i => MvPolynomial.map ι_kd_k (g_kd i)) (MvPolynomial.map ι_kd_k D_kd)
      hg_mem_J hg_map hD_map hD_span y₀
      (fun i => by rw [hwk_ev, hg i, map_zero])
      (fun h0 => hD (ι_kd_k.injective (by rwa [← hwk_ev, map_zero])))
      (fun h0 => hj (ι_kd_k.injective (by
        rw [map_zero, ← hwk_ev, RingHom.map_det, RingHom.map_det, ← h0, RingHom.map_det]
        exact congrArg Matrix.det (Matrix.ext fun i j => by
          change eval (matPtL wk) (MvPolynomial.map ι_kd_k (pderiv (cols j) (g_kd i))) =
            eval (matPtL wk) (pderiv (cols j) (MvPolynomial.map ι_kd_k (g_kd i)))
          rw [MvPolynomial.pderiv_map]))))
  have htoG : ∀ x : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL x) q = 0) ↔ Units.map (inclL.mapMatrix.toMonoidHom) x ∈ G₂ := fun x => by
    rw [hG₂_cut]; refine forall₂_congr fun q _ => ?_
    have hpt : inclL ∘ matPtL x = matPtL (Units.map (inclL.mapMatrix.toMonoidHom) x) := by
      funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL x)
    rw [RingHom.comp_id] at h1
    rw [← map_eq_zero_iff inclL hinj]
    change inclL (eval₂ (RingHom.id OL) (matPtL x) q) = 0 ↔ _
    rw [h1, show (fun i => inclL (matPtL x i)) = _ from hpt]
  have hρ₁_ex : ∀ g : Fin r₂ → ZMod N, ∃ x : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL x) q = 0) ∧
      ∀ i j, red (x.val i j) = (torUnit w₂ (fun a => ζ_k ^ (g a).val)).val i j := fun g => by
    obtain ⟨w₀, hw0_g', hw0_D', hw0_j', hwy_g', hwy_D', hwy_j'⟩ := hw₀_exists g
    obtain ⟨x₁, hx₁_J, hx₁_red⟩ := hlift_pt w₀ hw0_g' hw0_D' hw0_j'
    obtain ⟨x₂, hx₂_J, hx₂_red⟩ := hlift_pt (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val)) hwy_g' hwy_D' hwy_j'
    refine ⟨x₁⁻¹ * x₂, (htoG _).mpr (by rw [map_mul, map_inv]; exact G₂.mul_mem (G₂.inv_mem ((htoG x₁).mp hx₁_J)) ((htoG x₂).mp hx₂_J)), ?_⟩
    intro i j
    have h1 : red.mapMatrix x₁.val = ι_kd_k.mapMatrix w₀.val := Matrix.ext hx₁_red
    have h2 : red.mapMatrix x₂.val = ι_kd_k.mapMatrix (w₀.val * (torUnit w₂ (fun a => ζ ^ (g a).val)).val) := Matrix.ext hx₂_red
    have h1inv : red.mapMatrix x₁.inv = ι_kd_k.mapMatrix w₀.inv := by
      have hm : red.mapMatrix x₁.inv * ι_kd_k.mapMatrix w₀.val = 1 := by
        rw [← h1, ← map_mul, show x₁.inv * x₁.val = 1 from x₁.inv_mul, map_one]
      have hm2 := congrArg (· * ι_kd_k.mapMatrix w₀.inv) hm
      rw [Matrix.mul_assoc, ← map_mul, show w₀.val * w₀.inv = 1 from w₀.mul_inv, map_one, Matrix.mul_one, Matrix.one_mul] at hm2
      exact hm2
    have hprod : red.mapMatrix (x₁⁻¹ * x₂).val =
        ι_kd_k.mapMatrix (torUnit w₂ (fun a => ζ ^ (g a).val)).val := by
      change red.mapMatrix (x₁.inv * x₂.val) = _
      rw [map_mul, h1inv, h2, map_mul, ← Matrix.mul_assoc, ← map_mul, show w₀.inv * w₀.val = 1 from w₀.inv_mul, map_one, Matrix.one_mul]
    have hij : red ((x₁⁻¹ * x₂).val i j) = ι_kd_k ((torUnit w₂ (fun a => ζ ^ (g a).val)).val i j) :=
      congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hprod
    rw [hij]
    change ι_kd_k (Matrix.diagonal (fun u => ((∏ a : Fin r₂, (ζ ^ (g a).val) ^ w₂ u a : kdˣ) : kd)) i j) =
      Matrix.diagonal (fun u => ((∏ a : Fin r₂, (ζ_k ^ (g a).val) ^ w₂ u a : kˣ) : k)) i j
    by_cases he : i = j
    · subst he; simp only [Matrix.diagonal_apply_eq]
      change ι_kd_k (Units.coeHom kd (∏ a : Fin r₂, (ζ ^ (g a).val) ^ w₂ i a)) =
        Units.coeHom k (∏ a : Fin r₂, (ζ_k ^ (g a).val) ^ w₂ i a)
      rw [map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [ζ_k, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_pow]
    · simp [Matrix.diagonal_apply_ne _ he]
  choose ρ₁ hρ₁_J hρ₁_red using fun g : Multiplicative (Fin r₂ → ZMod N) => hρ₁_ex (Multiplicative.toAdd g)
  have hcard_u : IsUnit (Fintype.card (Multiplicative (Fin r₂ → ZMod N)) : OL) := by
    rw [show Fintype.card (Multiplicative (Fin r₂ → ZMod N)) = N ^ r₂ by
      simp [Fintype.card_multiplicative, ZMod.card], Nat.cast_pow]; exact hNu.pow r₂
  have hρ₁_hom : ∀ γ₁ γ₂ : Multiplicative (Fin r₂ → ZMod N),
      MatCong πL (ρ₁ (γ₁ * γ₂)).val ((ρ₁ γ₁ * ρ₁ γ₂).val) := fun γ₁ γ₂ i j => by
    apply (hred_ker _).mp
    rw [map_sub, sub_eq_zero, hρ₁_red (γ₁ * γ₂) i j]
    have hmul_red : red ((ρ₁ γ₁ * ρ₁ γ₂).val i j) =
        (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val) *
         torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val)).val i j := by
      change (red.mapMatrix ((ρ₁ γ₁).val * (ρ₁ γ₂).val)) i j = _
      rw [map_mul, show red.mapMatrix (ρ₁ γ₁).val = _ from Matrix.ext (hρ₁_red γ₁),
        show red.mapMatrix (ρ₁ γ₂).val = _ from Matrix.ext (hρ₁_red γ₂)]; rfl
    rw [hmul_red]
    have htor_mul : torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val) *
        torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val) =
        torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd (γ₁ * γ₂) a).val) := by
      apply Units.ext; ext u v
      rw [show (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val) *
        torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val)).val =
        (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val)).val *
        (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val)).val from rfl]
      dsimp only [torUnit, diagUnit]
      rw [Matrix.diagonal_mul_diagonal]
      by_cases huv : u = v
      · subst huv; simp only [Matrix.diagonal_apply_eq]
        change (Units.coeHom k (∏ a, (ζ_k ^ (Multiplicative.toAdd γ₁ a).val) ^ w₂ u a)) *
            (Units.coeHom k (∏ a, (ζ_k ^ (Multiplicative.toAdd γ₂ a).val) ^ w₂ u a)) =
          Units.coeHom k (∏ a, (ζ_k ^ (Multiplicative.toAdd (γ₁ * γ₂) a).val) ^ w₂ u a)
        rw [← map_mul, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun a _ => ?_
        have hζkN : ζ_k ^ N = 1 := by
          change (Units.map ι_kd_k.toMonoidHom ζ) ^ N = 1; rw [← map_pow, hζ_pow, map_one]
        rw [← mul_zpow, ← pow_add,
          show Multiplicative.toAdd (γ₁ * γ₂) a = Multiplicative.toAdd γ₁ a + Multiplicative.toAdd γ₂ a from rfl,
          ZMod.val_add]
        have hmod : ζ_k ^ ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) =
            ζ_k ^ Nat.mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N := by
          conv_lhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N]
          rw [pow_add, pow_mul, hζkN, one_pow, one_mul]; rfl
        rw [hmod]; rfl
      · simp [Matrix.diagonal_apply_ne _ huv]
    rw [htor_mul]
  obtain ⟨ρ, hρ_mem, hρ_cong⟩ := maschke_lift_hom hcard_u hπL (GmemOfIdeal πL J') (gLieOfIdeal πL J')
    hG_mul hG_inv hG_mod (gLie_zero πL J') (fun _ _ => gLie_add πL J') (fun c _ => gLie_smul πL J' c)
    (fun l hl x hx => by obtain ⟨xH, hxH, hxc⟩ := hx; exact ⟨xH, ⟨xH, hxH, MatCong.refl _ _⟩, hxc⟩)
    hTang.1 hTang.2 ρ₁ (fun γ => ⟨ρ₁ γ, hρ₁_J γ, MatCong.refl _ _⟩) hρ₁_hom
  refine ⟨ρ, fun g => (htoG _).mp (eval_zero_of_forall_gmem hπL J' (ρ g) (hρ_mem g)),
    fun g i j => ?_, hTang⟩
  have h0 : red ((ρ (Multiplicative.ofAdd g)).val i j - (ρ₁ (Multiplicative.ofAdd g)).val i j) = 0 :=
    (hred_ker _).mpr (hρ_cong (Multiplicative.ofAdd g) i j)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.trans (hρ₁_red (Multiplicative.ofAdd g) i j)

end
end V4UMPA
