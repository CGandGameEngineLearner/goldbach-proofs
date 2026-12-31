-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.EllipticExample.GoodReduction
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives.Example
open NumberField WeierstrassCurve Affine Filter Topology

variable {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [h𝔭 : 𝔭.IsPrime]

theorem exists_fraction (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) (x : Qbar) : ∃ n d : 𝓞 Qbar, d ∉ 𝔭 ∧ (x * d = n ∨ x * n = d) := by
  let E := IntermediateField.adjoin ℚ {x}
  have : NumberField E := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
  let j := algebraMap (𝓞 E) (𝓞 Qbar)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    ⟨𝔭.comap j, inferInstance, (Submodule.ne_bot_iff _).2 ⟨p, by simpa, mod_cast hp.ne_zero⟩⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (IntermediateField.AdjoinSimple.gen ℚ x)
  exact ⟨j n, j d, d.2, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem exists_place (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k)
    (_ : CharP k p) (i : R →+* Qbar) (f : R →+* k), IsPlace i f ∧ (∀ x, _root_.IsIntegral ℤ x → x ∈ Set.range i) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (hf _).2 m), i, f, H,
    fun x hx => ⟨_, hi ⟨x, hx⟩⟩, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

theorem eventually_not_dvd {d : ℤ} (h : d ≠ 0) : ∀ᶠ p : ℕ in atTop, ¬(p : ℤ) ∣ d :=
  (eventually_gt_atTop d.natAbs).mono fun _ l e => l.not_ge (Int.natAbs_le_of_dvd_ne_zero e h)

theorem isElliptic {W : Affine ℤ} {k : Type*} [Field k] [Algebra ℤ k] (h : (W.Δ : k) ≠ 0) : (W⁄k).IsElliptic :=
  ⟨by simpa [WeierstrassCurve.baseChange] using h⟩

theorem eventually_reduction [DecidableEq Qbar] {W : Affine ℤ} (hΔ : W.Δ ≠ 0) {s : Set (W⁄Qbar).Point} (hs : s.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime → (p : 𝓞 Qbar) ∈ 𝔭 →
    ∃ (k : Type) (_ : Field k) (_ : DecidableEq k) (_ : IsAlgClosed k) (_ : CharP k p) (r : (W⁄Qbar).Point →+ (W⁄k).Point),
    (∀ P ∈ s, r P = 0 → P = 0) ∧ ∀ (σ : GalQ) (n : ℕ) (τ : Module.End ℤ (W⁄k).Point), (∀ x, σ • x - x ^ n ∈ 𝔭) →
    (∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ n) (y ^ n) h') → ∀ P, (r P = 0 → P = 0) → r (Point.map σ.toAlgHom P) = τ (r P) := by
  choose d d0 hd using fun x : Qbar =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [eventually_not_dvd hΔ, hs.eventually_all.2 fun P _ => eventually_not_dvd (d0 (P.xRep 0))] with p hΔ hs hp 𝔭 _ m
  obtain ⟨R, k, _, _, _, _, i, f, H, int, equi⟩ := exists_place 𝔭 hp m
  classical
  have : (W⁄k).IsElliptic := isElliptic ((CharP.intCast_eq_zero_iff k p _).not.2 hΔ)
  obtain ⟨r, hr⟩ := H.exists_hom (W⁄R) (E := W⁄Qbar) (E' := W⁄k) (by ext <;> simp [WeierstrassCurve.baseChange])
    (by ext <;> simp [WeierstrassCurve.baseChange])
  refine ⟨k, _, _, ‹_›, ‹_›, r, fun P hP e => ?_, fun σ n τ hσ hτ P e => ?_⟩ <;> have h := hr P
  · rw [e] at h
    rcases h with _ | @⟨x, y, h, hx⟩
    · rfl
    obtain ⟨b, hb⟩ := int _ (hd x)
    exact (hx (H.of_linear (a := d x) (b := b) (by simp [hb, mul_comm]) (by simpa [CharP.intCast_eq_zero_iff k p] using hs _ hP))).elim
  generalize r P = A at h e
  rcases h with _ | _ | ⟨x, y, h, h'⟩
  · simp
  · cases e rfl
  obtain ⟨a, ia, fa⟩ := equi σ n hσ x
  obtain ⟨b, ib, fb⟩ := equi σ n hσ y
  obtain ⟨_, e⟩ := hτ _ _ h'
  rw [e, Point.map_some]
  exact H.unique (hr _) (.of_eq a b ia ib fa fb) rfl

end GaussianFoundations.Motives.Example
