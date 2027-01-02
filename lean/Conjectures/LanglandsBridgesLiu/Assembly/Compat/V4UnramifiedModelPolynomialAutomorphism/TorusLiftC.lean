-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftC.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 8ecae51d6047b90007c617bef6cd4a18d029aa0ba8520ec87ef03eef2aea2d59.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftB

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Given a finite family of integer weight vectors `w₂ : Fin m → Fin r₂ → ℤ`, `p, t, d₀ > 0`,
find `d₁ > 0` with `d₀ ∣ d₁` such that `N = (p ^ t) ^ d₁ - 1` separates all distinct `w₂ i ≠ w₂ j`. -/
lemma exists_mult_d_sep (p t d₀ : ℕ) (hp : p.Prime) (ht : 0 < t) (hd₀ : 0 < d₀)
    {m r₂ : ℕ} (w₂ : Fin m → Fin r₂ → ℤ) :
    ∃ d₁ : ℕ, 0 < d₁ ∧ d₀ ∣ d₁ ∧
      (∀ i j : Fin m, (∀ a : Fin r₂, (((p ^ t) ^ d₁ - 1 : ℕ) : ℤ) ∣ w₂ i a - w₂ j a) → w₂ i = w₂ j) := by
  let B : ℕ := Finset.univ.sup fun q : (Fin m × Fin m) × Fin r₂ => (w₂ q.1.1 q.2 - w₂ q.1.2 q.2).natAbs
  let q := p ^ t
  have hq : 2 ≤ q := by
    have : 1 < q := one_lt_pow₀ hp.one_lt ht.ne'; omega
  let k : ℕ := B + 2
  refine ⟨d₀ * k, Nat.mul_pos hd₀ (by omega), dvd_mul_right d₀ k, fun i j hdvd => ?_⟩
  funext a
  have hle : (w₂ i a - w₂ j a).natAbs ≤ B :=
    Finset.le_sup (f := fun x : (Fin m × Fin m) × Fin r₂ => (w₂ x.1.1 x.2 - w₂ x.1.2 x.2).natAbs)
      (Finset.mem_univ ((i, j), a))
  have hpow : B + 2 < q ^ (d₀ * k) := by
    have h1 : k ≤ d₀ * k := Nat.le_mul_of_pos_left k hd₀
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq k
    have h4 : q ^ k ≤ q ^ (d₀ * k) := Nat.pow_le_pow_right (by omega) h1
    omega
  have hgt : (w₂ i a - w₂ j a).natAbs < q ^ (d₀ * k) - 1 := by omega
  have hnat : (q ^ (d₀ * k) - 1) ∣ (w₂ i a - w₂ j a).natAbs := by
    exact Int.natCast_dvd.mp (hdvd a)
  have hz : (w₂ i a - w₂ j a).natAbs = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnat
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

/-- For a subgroup `G₂ ≤ GL_m(E)` cut out over `OL` by `J'`, `GmemOfIdeal πL J'` satisfies
`hG_one`, `hG_mul`, `hG_inv`, `hG_mod` automatically. -/
lemma gmem_group_props
    {E L : Type} [Field E] [Field L]
    {OL : Type} [CommRing OL] [IsDomain OL]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    {m : ℕ} (πL : OL)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ q ∈ J', eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0) :
    let inclL := i_L_E.comp i_OL_L
    (∀ l, GmemOfIdeal πL J' l 1) ∧
    (∀ l x y, GmemOfIdeal πL J' l x → GmemOfIdeal πL J' l y → GmemOfIdeal πL J' l (x * y)) ∧
    (∀ l x, GmemOfIdeal πL J' l x → GmemOfIdeal πL J' l x⁻¹) ∧
    (∀ l x y, MatCong (πL ^ l) x.val y.val → GmemOfIdeal πL J' l x → GmemOfIdeal πL J' l y) := by
  intro inclL
  let toE : (Matrix (Fin m) (Fin m) OL)ˣ →* (Matrix (Fin m) (Fin m) E)ˣ :=
    Units.map (inclL.mapMatrix.toMonoidHom)
  have hinj : Function.Injective inclL := hi_L_E.comp hi_OL_L
  have hev_eq : ∀ (x : (Matrix (Fin m) (Fin m) OL)ˣ) (f : MvPolynomial (Bool × Fin m × Fin m) OL),
      inclL (eval (matPtL x) f) = eval₂ inclL (matPtL (toE x)) f := fun x f => by
    have hpt : inclL ∘ matPtL x = matPtL (toE x) := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, toE, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h := MvPolynomial.hom_eval₂ f (RingHom.id OL) inclL (matPtL x)
    rw [RingHom.comp_id] at h
    exact h.trans (congrArg (fun p => eval₂ inclL p f) hpt)
  have hiff_G : ∀ x : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL x) q = 0) ↔ toE x ∈ G₂ := fun x => by
    rw [hG₂_cut]
    exact forall₂_congr fun q _ => by rw [← hev_eq x q, map_eq_zero_iff inclL hinj]
  refine ⟨fun l => ⟨1, (hiff_G 1).mpr (by rw [map_one]; exact G₂.one_mem), MatCong.refl _ _⟩,
    fun l x y ⟨xH, hxH, hxc⟩ ⟨yH, hyH, hyc⟩ =>
      ⟨xH * yH, (hiff_G (xH * yH)).mpr (by
        rw [map_mul]; exact G₂.mul_mem ((hiff_G xH).mp hxH) ((hiff_G yH).mp hyH)),
        MatCong.mul hxc hyc⟩,
    fun l x ⟨xH, hxH, hxc⟩ =>
      ⟨xH⁻¹, (hiff_G xH⁻¹).mpr (by
        rw [map_inv]; exact G₂.inv_mem ((hiff_G xH).mp hxH)),
        MatCong.inv_unit hxc⟩,
    fun l x y hxy ⟨xH, hxH, hxc⟩ => ⟨xH, hxH, hxc.trans hxy⟩⟩

/-- Every `OL`-matrix satisfying `J'` is automatically a unit in `GL_m(OL)` when `G₂ ≤ GL_m(E)`
is cut out by `J'` and `unitEqs OL m ≤ J'` (which holds automatically from `hJ'_iff`). -/
lemma hunit_of_ideal_van
    {E L : Type} [Field E] [Field L]
    {OL : Type} [CommRing OL] [IsDomain OL]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    {m : ℕ}
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hunit_mem : ∀ p ∈ unitEqs OL m, p ∈ J') :
    ∀ (x : Bool × Fin m × Fin m → OL), (∀ q ∈ J', eval x q = 0) →
      ∃ u : (Matrix (Fin m) (Fin m) OL)ˣ, matPtL u = x := by
  intro x hx
  exact (mem_unitEqs_iff x).mp (fun p hp => hx p (hunit_mem p hp))

/-- Given a field extension `ι : kd →+* k`, an ideal `I` of `kd[σ]` contracts back from
`Ideal.map (MvPolynomial.map ι) I`. -/
lemma ideal_map_contraction {kd k σ : Type} [Field kd] [Field k]
    (ι : kd →+* k) (I : Ideal (MvPolynomial σ kd)) (p : MvPolynomial σ kd)
    (hp : MvPolynomial.map ι p ∈ Ideal.map (MvPolynomial.map ι) I) : p ∈ I := by
  classical
  letI : Algebra kd k := ι.toAlgebra
  have hproj_ex : ∃ φ : k →ₗ[kd] kd, φ 1 = 1 := by
    let e := Module.Basis.ofVectorSpace kd k
    let c := e.repr 1
    have hc_ne : c ≠ 0 := fun h0 => by
      have := congrArg e.repr.symm h0; simp [c] at this
    have ⟨α, hα⟩ : ∃ α, c α ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (Finsupp.ext h)
    exact ⟨(c α)⁻¹ • (Finsupp.lapply α).comp e.repr.toLinearMap, inv_mul_cancel₀ hα⟩
  obtain ⟨φ, hφ1⟩ := hproj_ex
  let π : MvPolynomial σ k → MvPolynomial σ kd :=
    fun q => ∑ μ ∈ q.support, monomial μ (φ (q.coeff μ))
  have hπ_coeff : ∀ (q : MvPolynomial σ k) μ, (π q).coeff μ = φ (q.coeff μ) := fun q μ => by
    dsimp only [π]; rw [coeff_sum]
    by_cases hμ : μ ∈ q.support
    · rw [Finset.sum_eq_single μ]
      · simp [coeff_monomial]
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro h; exact (h hμ).elim
    · rw [notMem_support_iff.mp hμ, map_zero]
      exact Finset.sum_eq_zero fun ν hν => by
        simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
  have hπ_add : ∀ q₁ q₂, π (q₁ + q₂) = π q₁ + π q₂ := fun q₁ q₂ => by
    ext μ; rw [hπ_coeff]
    change φ (q₁.coeff μ + q₂.coeff μ) = (π q₁).coeff μ + (π q₂).coeff μ
    rw [map_add, hπ_coeff, hπ_coeff]
  have hπ_mul : ∀ (q : MvPolynomial σ k) (f : MvPolynomial σ kd),
      π (q * MvPolynomial.map ι f) = π q * f := fun q f => by
    ext μ; rw [hπ_coeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, hπ_coeff]
    change φ (q.coeff x.1 * algebraMap kd k (f.coeff x.2)) = φ (q.coeff x.1) * f.coeff x.2
    rw [mul_comm (q.coeff x.1), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hπ_mem : ∀ q ∈ Ideal.map (MvPolynomial.map ι) I, π q ∈ I := fun q hq =>
    Submodule.span_induction
      (by rintro _ ⟨f, hf, rfl⟩
          have heq : π (MvPolynomial.map ι f) = f := by
            ext μ; rw [hπ_coeff, coeff_map]
            have : ι (f.coeff μ) = f.coeff μ • (1 : k) := by
              rw [Algebra.smul_def, mul_one]; rfl
            rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
          rwa [heq])
      (by have : π 0 = 0 := by ext μ; simp [hπ_coeff]
          rw [this]; exact I.zero_mem)
      (fun a b _ _ ha hb => by rw [hπ_add]; exact I.add_mem ha hb)
      (fun r a _ _ => by
        rw [smul_eq_mul]
        have h1 : ∀ s ∈ Ideal.map (MvPolynomial.map ι) I, ∀ q : MvPolynomial σ k, π (q * s) ∈ I := by
          intro s hs; refine Submodule.span_induction
            (by rintro _ ⟨f, hf, rfl⟩ q; rw [hπ_mul]; exact I.mul_mem_left _ hf)
            (fun q => by have : π (q * 0) = 0 := by ext μ; simp [hπ_coeff]
                         rw [this]; exact I.zero_mem)
            (fun s₁ s₂ _ _ h₁ h₂ q => by rw [mul_add, hπ_add]; exact I.add_mem (h₁ q) (h₂ q))
            (fun t s₁ _ h₁ q => by
              rw [smul_eq_mul, show q * (t * s₁) = (q * t) * s₁ by ring]; exact h₁ (q * t))
            hs
        exact h1 a (by assumption) r)
      hq
  have heq : π (MvPolynomial.map ι p) = p := by
    ext μ; rw [hπ_coeff, coeff_map]
    have : ι (p.coeff μ) = p.coeff μ • (1 : k) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
  exact heq ▸ hπ_mem _ hp

/-- Lift a smooth slice `(g_kd, D_kd)` with coefficients in `kd` to `(g_OL, D_OL)` over `OL`,
automatically yielding `hD_span : ∀ h ∈ J', ∃ M a r, D_OL^M * h - ∑ a i * g_OL i = C πL * r`! -/
lemma lift_slice_mod_pi
    {kd OL k σ : Type} [Field kd] [CommRing OL] [IsLocalRing OL] [Field k]
    {πL : OL} (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ c : kd, red z = ι_kd_k c)
    (J' : Ideal (MvPolynomial σ OL))
    (fiber : Ideal (MvPolynomial σ k))
    (hfiber : fiber = Ideal.map (MvPolynomial.map red) J')
    {c : ℕ} (g_kd : Fin c → MvPolynomial σ kd) (D_kd : MvPolynomial σ kd)
    (hD_span_k : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i))) :
    let g_OL := fun i => MvPolynomial.map ι_kd_OL (g_kd i)
    let D_OL := MvPolynomial.map ι_kd_OL D_kd
    ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial σ OL) (r : MvPolynomial σ OL),
      D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i = C πL * r := by
  classical
  intro g_OL D_OL h hh
  have hlift_poly : ∀ p : MvPolynomial σ OL, ∃ p_kd : MvPolynomial σ kd,
      MvPolynomial.map ι_kd_k p_kd = MvPolynomial.map red p := fun p => by
    choose cf hcf using fun μ : σ →₀ ℕ => hred_surj (p.coeff μ)
    let p_kd : MvPolynomial σ kd := ∑ μ ∈ p.support, monomial μ (cf μ)
    refine ⟨p_kd, ?_⟩
    ext μ; rw [coeff_map, coeff_map]; dsimp only [p_kd]; rw [coeff_sum]
    by_cases hμ : μ ∈ p.support
    · rw [Finset.sum_eq_single μ]
      · simp [coeff_monomial, hcf μ]
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro h0; exact (h0 hμ).elim
    · rw [notMem_support_iff.mp hμ, map_zero, Finset.sum_eq_zero]
      · simp
      · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun heq => hμ (heq ▸ hν)]
  obtain ⟨h_kd, hh_kd⟩ := hlift_poly h
  obtain ⟨M, hM⟩ := hD_span_k (MvPolynomial.map red h) (hfiber ▸ Ideal.mem_map_of_mem _ hh)
  rw [← hh_kd, ← map_pow, ← map_mul] at hM
  have hspan_map : Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i)) =
      Ideal.map (MvPolynomial.map ι_kd_k) (Ideal.span (Set.range g_kd)) := by
    rw [Ideal.map_span]; congr 1; ext p; simp
  rw [hspan_map] at hM
  have hmem_kd : D_kd ^ M * h_kd ∈ Ideal.span (Set.range g_kd) :=
    ideal_map_contraction ι_kd_k (Ideal.span (Set.range g_kd)) (D_kd ^ M * h_kd) hM
  obtain ⟨a_kd, ha_kd⟩ := Submodule.span_induction
    (p := fun q _ => ∃ a : Fin c → MvPolynomial σ kd, q = ∑ i : Fin c, a i * g_kd i)
    (by rintro _ ⟨i, rfl⟩
        exact ⟨Pi.single i 1, by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h0; exact (h0 (Finset.mem_univ i)).elim⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ =>
      ⟨a₁ + a₂, by simp [h₁, h₂, add_mul, Finset.sum_add_distrib]⟩)
    (fun r _ _ ⟨a₁, h₁⟩ =>
      ⟨fun i => r * a₁ i, by simp [h₁, Finset.mul_sum, mul_assoc]⟩)
    hmem_kd
  let a : Fin c → MvPolynomial σ OL := fun i => MvPolynomial.map ι_kd_OL (a_kd i)
  let diff : MvPolynomial σ OL := D_OL ^ M * h - ∑ i : Fin c, a i * g_OL i
  have hdiff_red : MvPolynomial.map red diff = 0 := by
    dsimp only [diff, D_OL, g_OL, a]
    rw [map_sub, map_mul, map_pow, map_sum]
    have hcomp : red.comp ι_kd_OL = ι_kd_k := RingHom.ext hcomm
    have h1 : MvPolynomial.map red (MvPolynomial.map ι_kd_OL D_kd) = MvPolynomial.map ι_kd_k D_kd := by
      rw [MvPolynomial.map_map, hcomp]
    rw [h1, ← hh_kd, ← map_pow, ← map_mul, ha_kd, map_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hcomp]
  have hdvd : ∀ μ : σ →₀ ℕ, πL ∣ diff.coeff μ := fun μ =>
    (hred_ker _).mp (by
      have := congrArg (fun q => q.coeff μ) hdiff_red
      rw [coeff_map] at this; exact this)
  choose rc hrc using hdvd
  let r : MvPolynomial σ OL := ∑ μ ∈ diff.support, monomial μ (rc μ)
  refine ⟨M, a, r, ?_⟩
  ext μ; rw [coeff_C_mul]; dsimp only [r]; rw [coeff_sum]
  by_cases hμ : μ ∈ diff.support
  · rw [Finset.sum_eq_single μ]
    · rw [coeff_monomial, ite_eq_left rfl, ← hrc μ]
    · intro ν _ hne; simp [coeff_monomial, hne]
    · intro h0; exact (h0 hμ).elim
  · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero]
    · simp
    · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun heq => hμ (heq ▸ hν)]

/-- Given a smooth slice `(g_k, D_k)` of a prime ideal `fiber` cutting out `R₂ ≤ GL_m(k)` over
an algebraically closed field `k`, and any `y ∈ R₂`, find a bridge point `w₀ ∈ R₂` such that both
`w₀` and `w₀ * y` lie in the smooth open locus `{D_k * det jac_{cols}(g_k) ≠ 0}`! -/
lemma exists_smooth_bridge
    {k : Type} [Field k] [IsAlgClosed k] {m c : ℕ}
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    [fiber.IsPrime]
    (hunit_fib : ∀ p ∈ unitEqs k m, p ∈ fiber)
    (hR₂_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂ ↔ ∀ p ∈ fiber, eval (matPtL g) p = 0)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (hD_not : D_k ∉ fiber)
    (hjac_not : (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ∉ fiber)
    (y : (Matrix (Fin m) (Fin m) k)ˣ) (hy : y ∈ R₂) :
    ∃ w₀ ∈ R₂,
      eval (matPtL w₀) D_k ≠ 0 ∧
      eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 ∧
      eval (matPtL (w₀ * y)) D_k ≠ 0 ∧
      eval (matPtL (w₀ * y)) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 := by
  let Jdet := (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det
  let good : MvPolynomial (Bool × Fin m × Fin m) k := D_k * Jdet
  have hgood_not : good ∉ fiber := fun hm =>
    ((inferInstance : fiber.IsPrime).mem_or_mem hm).elim hD_not hjac_not
  let rightMul : MvPolynomial (Bool × Fin m × Fin m) k →ₐ[k] MvPolynomial (Bool × Fin m × Fin m) k :=
    MvPolynomial.aeval fun z =>
      if z.1 then ∑ u : Fin m, X (true, z.2.1, u) * C (y.val u z.2.2)
      else ∑ u : Fin m, C (y.inv z.2.1 u) * X (false, u, z.2.2)
  have hev_rm : ∀ (w : (Matrix (Fin m) (Fin m) k)ˣ) p,
      eval (matPtL w) (rightMul p) = eval (matPtL (w * y)) p := fun w p => by
    induction p using MvPolynomial.induction_on with
    | C r => simp [rightMul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      rcases z with ⟨bl, i, j⟩
      cases bl
      · simp only [rightMul, aeval_X, Bool.false_eq_true, ite_false, map_sum, map_mul, eval_C, eval_X]
        change ∑ u, y.inv i u * w.inv u j = (w * y).inv i j
        rw [show (w * y).inv = y.inv * w.inv from rfl, Matrix.mul_apply]
      · simp only [rightMul, aeval_X, ite_true, map_sum, map_mul, eval_C, eval_X]
        change ∑ u, w.val i u * y.val u j = (w * y).val i j
        rw [Units.val_mul, Matrix.mul_apply]
  have hnull : ∀ p : MvPolynomial (Bool × Fin m × Fin m) k,
      (∀ w ∈ R₂, eval (matPtL w) p = 0) → p ∈ fiber := fun p hp => by
    have hrad : fiber.radical = fiber := (inferInstance : fiber.IsPrime).radical
    rw [← hrad, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) fiber]
    change ∀ x ∈ MvPolynomial.zeroLocus k fiber, aeval x p = 0
    intro x hx
    have hunit : ∀ q ∈ unitEqs k m, eval x q = 0 := fun q hq => by
      have := hx q (hunit_fib q hq); simpa [aeval_def, eval₂_id] using this
    obtain ⟨w, rfl⟩ := (mem_unitEqs_iff x).mp hunit
    have hpt_eq : matPt w = matPtL w := funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    have hw : w ∈ R₂ := (hR₂_cut w).mpr fun q hq => by
      have := hx q hq; rw [hpt_eq] at this; simpa [aeval_def, eval₂_id] using this
    rw [hpt_eq]; simpa [aeval_def, eval₂_id] using hp w hw
  have hrm_not : rightMul good ∉ fiber := fun hm =>
    hgood_not (hnull good fun w hw => by
      have := (hR₂_cut (w * y⁻¹)).mp (R₂.mul_mem hw (R₂.inv_mem hy)) (rightMul good) hm
      rwa [hev_rm, mul_assoc, inv_mul_cancel, mul_one] at this)
  have hprod_not : good * rightMul good ∉ fiber := fun hm =>
    ((inferInstance : fiber.IsPrime).mem_or_mem hm).elim hgood_not hrm_not
  by_contra hall; push Not at hall
  apply hprod_not; apply hnull
  intro w hw
  rw [map_mul, hev_rm]
  by_cases h1 : eval (matPtL w) D_k = 0
  · simp [good, h1]
  by_cases h2 : eval (matPtL w) Jdet = 0
  · simp [good, h2]
  by_cases h3 : eval (matPtL (w * y)) D_k = 0
  · simp [good, h3]
  · dsimp only [good, Jdet]; simp [hall w hw h1 h2 h3]

end
end V4UMPA
