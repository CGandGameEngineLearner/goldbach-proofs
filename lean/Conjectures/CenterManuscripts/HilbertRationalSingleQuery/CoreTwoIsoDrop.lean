import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluBridge
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicDescent
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreTwoIso
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicTorsion20

/-!
# CoreTwoIsoDrop

100 percent Mazur-free `2`-group and `2`-isogeny chain descent:
- `exists_order_32_of_unique_two_torsion`: any finite additive `2`-group `G` with
  `|G| ≥ 30` and at most one element of order `2` has an element of exact order `32`.
- `MultFiveModel`: `5`-minimal integral multiplicative model with Hensel node `(r₀, c₀, n)`.
- `twoIso_drop_of_two_group_ge_30`: given a split multiplicative `MultFiveModel` whose
  rational torsion group is a `2`-group of size `≥ 30`, produces a `1`-, `3`-, or `5`-step
  explicit rational `2`-isogeny chain strictly decreasing `n = -v_5(j)`.
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## Elementary Finite `2`-Group Lemma -/

lemma exists_order_32_of_unique_two_torsion {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : 30 ≤ Fintype.card G)
    (h2pow : ∀ g : G, ∃ r : ℕ, addOrderOf g = 2 ^ r)
    (huniq2 : ∀ a b : G, addOrderOf a = 2 → addOrderOf b = 2 → a = b) :
    ∃ R : G, addOrderOf R = 32 := by
  have hcard_pow2 : ∃ k : ℕ, Fintype.card G = 2 ^ k := by
    by_contra hnot
    have hex_odd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Fintype.card G := by
      by_contra hno; push Not at hno
      have hall : ∀ p ∈ (Fintype.card G).primeFactors, p = 2 := fun p hp => by
        by_contra hne
        exact hno p (Nat.prime_of_mem_primeFactors hp) hne (Nat.dvd_of_mem_primeFactors hp)
      have hne0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
      refine hnot ⟨(Fintype.card G).factorization 2, ?_⟩
      have hprod : (Fintype.card G).factorization.prod (· ^ ·) = Fintype.card G :=
        Nat.prod_factorization_pow_eq_self hne0
      have hsub : (Fintype.card G).factorization.support ⊆ {2} := fun p hp =>
        Finset.mem_singleton.mpr (hall p (by rwa [← Nat.support_factorization]))
      rw [Finsupp.prod] at hprod
      rw [Finset.prod_subset hsub (fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]), Finset.prod_singleton] at hprod
      exact hprod.symm
    obtain ⟨p, hp, hp2, hdvd⟩ := hex_odd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card p hdvd
    obtain ⟨r, hr⟩ := h2pow g
    have : p ∣ 2 ^ r := by rw [← hr, hg]
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow this))
  obtain ⟨k, hk⟩ := hcard_pow2
  have h32 : 32 ≤ Fintype.card G := by
    have : 5 ≤ k := by
      by_contra hlt; have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this; omega
    have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) this
    rw [hk]; norm_num at this; exact this
  have hne : (Finset.univ : Finset G).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨R₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G) addOrderOf hne
  obtain ⟨m, hm⟩ := h2pow R₀
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hall0 : ∀ g : G, g = 0 := fun g => by
      have hle := hmax g (Finset.mem_univ g)
      rw [hm, hm0, pow_zero] at hle
      have h1 : addOrderOf g = 1 := le_antisymm hle (addOrderOf_pos g)
      simpa [h1] using addOrderOf_nsmul_eq_zero g
    have : Fintype.card G ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => by rw [hall0 a, hall0 b]
    omega
  have hcyc : ∀ g : G, g ∈ AddSubgroup.zmultiples R₀ := by
    classical
    by_contra hnot; push Not at hnot
    let bad := (Finset.univ : Finset G).filter fun g => g ∉ AddSubgroup.zmultiples R₀
    have hbad_ne : bad.Nonempty := by
      obtain ⟨g, hg⟩ := hnot; exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
    obtain ⟨g, hg_mem, hg_min⟩ := Finset.exists_min_image bad addOrderOf hbad_ne
    have hg_not : g ∉ AddSubgroup.zmultiples R₀ := (Finset.mem_filter.mp hg_mem).2
    obtain ⟨j, hj⟩ := h2pow g
    have hj_pos : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      have h1 : addOrderOf g = 1 := by rw [hj, this, pow_zero]
      have hg0 : g = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero g
      exact hg_not (hg0 ▸ AddSubgroup.zero_mem _)
    have hjm : j ≤ m := by
      have hle := hmax g (Finset.mem_univ g)
      rw [hj, hm] at hle
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    have hord2 : ∀ (x : G) (s : ℕ), 1 ≤ s → addOrderOf x = 2 ^ s → addOrderOf ((2 ^ (s - 1)) • x) = 2 := by
      intro x s hs hxs
      have hkill : (2 : ℕ) • ((2 ^ (s - 1)) • x) = 0 := by
        rw [← mul_nsmul', ← pow_succ', show s - 1 + 1 = s by omega, ← hxs, addOrderOf_nsmul_eq_zero]
      have hne0 : (2 ^ (s - 1)) • x ≠ 0 := fun h0 => by
        have hd := Nat.le_of_dvd (Nat.two_pow_pos (s - 1)) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        rw [hxs] at hd
        exact absurd hd (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega)))
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (addOrderOf_dvd_of_nsmul_eq_zero hkill) with h1 | h2
      · exfalso; apply hne0
        have hz := addOrderOf_nsmul_eq_zero ((2 ^ (s - 1)) • x)
        rwa [h1, one_nsmul] at hz
      · exact h2
    have heq2 : (2 ^ (j - 1)) • g = (2 ^ (m - 1)) • R₀ :=
      huniq2 _ _ (hord2 g j hj_pos hj) (hord2 R₀ m hm_pos hm)
    let h := g - (2 ^ (m - j)) • R₀
    have hh_not : h ∉ AddSubgroup.zmultiples R₀ := fun hh => hg_not (by
      have h1 : g = h + (2 ^ (m - j)) • R₀ := by dsimp only [h]; abel
      rw [h1]; exact AddSubgroup.add_mem _ hh (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples R₀) _))
    have hh_kill : (2 ^ (j - 1)) • h = 0 := by
      dsimp only [h]; rw [nsmul_sub, ← mul_nsmul', ← pow_add, show j - 1 + (m - j) = m - 1 by omega, heq2, sub_self]
    have hh_le : addOrderOf h ≤ 2 ^ (j - 1) :=
      Nat.le_of_dvd (by positivity) (addOrderOf_dvd_of_nsmul_eq_zero hh_kill)
    have hh_ge := hg_min h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_not⟩)
    rw [hj] at hh_ge
    have : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hle_ord : Fintype.card G ≤ 2 ^ m := by
    have hsurj : Function.Surjective (fun i : Fin (2 ^ m) => i.val • R₀) := fun g => by
      obtain ⟨t, ht⟩ := hcyc g
      let i := (t % ((2 ^ m : ℕ) : ℤ)).toNat
      have hnn : 0 ≤ t % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg t (by positivity)
      have hlt : i < 2 ^ m := by
        have := Int.emod_lt_of_pos t (show (0 : ℤ) < (2 ^ m : ℕ) by positivity); omega
      refine ⟨⟨i, hlt⟩, ?_⟩
      change i • R₀ = g
      rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
      have hp0 : ((2 ^ m : ℕ) : ℤ) • R₀ = 0 := by
        rw [natCast_zsmul, ← hm]; exact addOrderOf_nsmul_eq_zero R₀
      have hdiv : (((2 ^ m : ℕ) : ℤ) * (t / ((2 ^ m : ℕ) : ℤ))) • R₀ = 0 := by
        rw [mul_comm, mul_zsmul, hp0, zsmul_zero]
      calc (t % ((2 ^ m : ℕ) : ℤ)) • R₀
          = (((2 ^ m : ℕ) : ℤ) * (t / ((2 ^ m : ℕ) : ℤ))) • R₀ + (t % ((2 ^ m : ℕ) : ℤ)) • R₀ := by
            rw [hdiv, zero_add]
        _ = (((2 ^ m : ℕ) : ℤ) * (t / ((2 ^ m : ℕ) : ℤ)) + t % ((2 ^ m : ℕ) : ℤ)) • R₀ :=
            (add_zsmul ..).symm
        _ = t • R₀ := by rw [Int.mul_ediv_add_emod]
        _ = g := ht
    calc Fintype.card G ≤ Fintype.card (Fin (2 ^ m)) := Fintype.card_le_of_surjective _ hsurj
      _ = 2 ^ m := Fintype.card_fin _
  have hm5 : 5 ≤ m := by
    by_contra hlt; have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this; omega
  refine ⟨(2 ^ (m - 5)) • R₀, ?_⟩
  have hkill : (32 : ℕ) • ((2 ^ (m - 5)) • R₀) = 0 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← mul_nsmul', ← pow_add,
      show 5 + (m - 5) = m by omega, ← hm, addOrderOf_nsmul_eq_zero]
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hkill
  obtain ⟨s, hs, hseq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (show addOrderOf _ ∣ 2 ^ 5 by simpa using hdvd)
  by_cases hlt : s < 5
  · exfalso
    have h0 : (2 ^ 4) • ((2 ^ (m - 5)) • R₀) = 0 := by
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (by omega : s ≤ 4)
      rw [hq, mul_comm, mul_nsmul', ← hseq, addOrderOf_nsmul_eq_zero, nsmul_zero]
    rw [← mul_nsmul', ← pow_add, show 4 + (m - 5) = m - 1 by omega] at h0
    have hd := Nat.le_of_dvd (Nat.two_pow_pos (m - 1)) (addOrderOf_dvd_of_nsmul_eq_zero h0)
    rw [hm] at hd
    exact absurd hd (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega)))
  · rw [hseq, show s = 5 by omega]; norm_num

/-! ## Scaling Compatibility & `MultFiveModel` -/

lemma twoIso_scale_AB {A B x₀ c : ℚ} (hc : c ≠ 0) :
    twoIsoA (c ^ 4 * A) (c ^ 2 * x₀) = c ^ 4 * twoIsoA A x₀ ∧
    twoIsoB (c ^ 4 * A) (c ^ 6 * B) (c ^ 2 * x₀) = c ^ 6 * twoIsoB A B x₀ := by
  have _ := hc; unfold twoIsoA twoIsoB; constructor <;> ring

lemma twoIso_scale_XY {A x₀ x y c : ℚ} (hc : c ≠ 0) :
    twoIsoX (c ^ 4 * A) (c ^ 2 * x₀) (c ^ 2 * x) = c ^ 2 * twoIsoX A x₀ x ∧
    twoIsoY (c ^ 4 * A) (c ^ 2 * x₀) (c ^ 2 * x) (c ^ 3 * y) = c ^ 3 * twoIsoY A x₀ x y := by
  unfold twoIsoX twoIsoY
  by_cases h : x = x₀
  · subst h; simp
  · have hd : x - x₀ ≠ 0 := sub_ne_zero.mpr h
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    exact ⟨by field_simp [hd, hc2], by field_simp [hd, hc2]⟩

lemma twoIso_int_eq_q (A B x₀ : ℤ) :
    twoIsoA (A : ℚ) (x₀ : ℚ) = ((-4 * A - 15 * x₀ ^ 2 : ℤ) : ℚ) ∧
    twoIsoB (A : ℚ) (B : ℚ) (x₀ : ℚ) = ((B - 7 * x₀ * (3 * x₀ ^ 2 + A) : ℤ) : ℚ) := by
  unfold twoIsoA twoIsoB; push_cast; constructor <;> ring

structure MultFiveModel where
  A : ℤ
  B : ℤ
  r₀ : ℤ
  c₀ : ℤ
  n : ℕ
  hA : ¬ D5 1 A
  hB : ¬ D5 1 B
  hn : 1 ≤ n
  hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2)
  hr0 : ¬ D5 1 r₀
  he : D5 (n + 1) (3 * r₀ ^ 2 + A)
  hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B
  hc0 : V5Eq n c₀

lemma MultFiveModel.hΔ (M : MultFiveModel) : shortDisc (M.A : ℚ) (M.B : ℚ) ≠ 0 := by
  intro h0; apply M.hdisc.2
  have hq : (-16 : ℚ) * ((4 * M.A ^ 3 + 27 * M.B ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast; simpa [shortDisc] using h0
  have hz : 4 * M.A ^ 3 + 27 * M.B ^ 2 = 0 := by
    exact_mod_cast (mul_eq_zero.mp hq).resolve_left (by norm_num)
  rw [hz]; exact d5_zero _

private def ptEquiv {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  cases h; exact AddEquiv.refl _

private lemma ptEquiv_some {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂)
    (x y : ℚ) (hns : W₁.Nonsingular x y) :
    ptEquiv h (.some x y hns) = .some x y (h ▸ hns) := by
  cases h; rfl

private lemma ptEquiv_zero {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂) :
    ptEquiv h 0 = 0 := map_zero _

/-- Advance a `MultFiveModel` along an integral `2`-torsion root `x₀`. -/
noncomputable def MultFiveModel.step (M : MultFiveModel) (x₀ : ℤ) (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0) :
    { M' : MultFiveModel //
      M'.A = -4 * M.A - 15 * x₀ ^ 2 ∧
      M'.B = M.B - 7 * x₀ * (3 * x₀ ^ 2 + M.A) ∧
      (D5 1 (x₀ - M.r₀) → M.n = 2 * M'.n) ∧
      (¬ D5 1 (x₀ - M.r₀) → M'.n = 2 * M.n) } :=
  letI := Classical.propDecidable (D5 1 (x₀ - M.r₀))
  let hs := twoIso_mult_v5_step M.hA M.hn M.hdisc M.hr0 M.he M.hc0_eq M.hc0 hroot
  let A₁ : ℤ := -4 * M.A - 15 * x₀ ^ 2
  let B₁ : ℤ := M.B - 7 * x₀ * (3 * x₀ ^ 2 + M.A)
  if hδ : D5 1 (x₀ - M.r₀) then
    let hm_ex := hs.2.2.1 hδ
    let m := hm_ex.choose
    let hm := hm_ex.choose_spec
    let hr_ex := hensel_deriv_root hs.1 hm.1 hm.2.2.1
    let r₁ := hr_ex.choose
    let hc_ex := hr_ex.choose_spec
    let c₁ := hc_ex.choose
    let hrc := hc_ex.choose_spec
    ⟨⟨A₁, B₁, r₁, c₁, m, hs.1, hs.2.1, hm.1, hm.2.2.1, hrc.1, hrc.2.1, hrc.2.2.1, hrc.2.2.2⟩,
      rfl, rfl, fun _ => hm.2.1, fun h => absurd hδ h⟩
  else
    let hm := hs.2.2.2 hδ
    let h2n1 : 1 ≤ 2 * M.n := by have := M.hn; omega
    let hr_ex := hensel_deriv_root hs.1 h2n1 hm.1
    let r₁ := hr_ex.choose
    let hc_ex := hr_ex.choose_spec
    let c₁ := hc_ex.choose
    let hrc := hc_ex.choose_spec
    ⟨⟨A₁, B₁, r₁, c₁, 2 * M.n, hs.1, hs.2.1, h2n1, hm.1, hrc.1, hrc.2.1, hrc.2.2.1, hrc.2.2.2⟩,
      rfl, rfl, fun h => absurd h hδ, fun _ => rfl⟩

private lemma intCurve_eq_short (A B : ℤ) :
    (intCurve A B).toAffine = (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine := by
  rfl

/-- Integer-curve-valued `2`-isogeny point map matching `M.step`. -/
noncomputable def twoIsoPtInt (M : MultFiveModel) (x₀ : ℤ)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0)
    (P : (intCurve M.A M.B).Point) :
    (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).Point :=
  let hAff : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine =
      (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).toAffine := by
    rw [intCurve_eq_short, (M.step x₀ hroot).property.1, (M.step x₀ hroot).property.2.1,
      (twoIso_int_eq_q M.A M.B x₀).1, (twoIso_int_eq_q M.A M.B x₀).2]
  have hrootq : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot
  ptEquiv hAff (twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) P))

lemma twoIsoPtInt_two_pow_nsmul (M : MultFiveModel) (x₀ : ℤ)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0) (k : ℕ) (P : (intCurve M.A M.B).Point) :
    twoIsoPtInt M x₀ hroot ((2 ^ k) • P) = (2 ^ k) • twoIsoPtInt M x₀ hroot P := by
  dsimp only [twoIsoPtInt]
  rw [map_nsmul, twoIsoPt_two_pow_nsmul, map_nsmul]

lemma twoIsoPtInt_order (M : MultFiveModel) (x₀ : ℤ)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0) {r : ℕ} (hr : 2 ≤ r)
    {P : (intCurve M.A M.B).Point} (hord : addOrderOf P = 2 ^ r)
    (hQ0 : ∃ hns : (intCurve M.A M.B).Nonsingular (x₀ : ℚ) 0,
      (2 ^ (r - 1)) • P = .some (x₀ : ℚ) 0 hns) :
    addOrderOf (twoIsoPtInt M x₀ hroot P) = 2 ^ (r - 1) := by
  dsimp only [twoIsoPtInt]
  let hAff : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine =
      (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).toAffine := by
    rw [intCurve_eq_short, (M.step x₀ hroot).property.1, (M.step x₀ hroot).property.2.1,
      (twoIso_int_eq_q M.A M.B x₀).1, (twoIso_int_eq_q M.A M.B x₀).2]
  have hrootq : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot
  have hinj := addOrderOf_injective (ptEquiv hAff).toAddMonoidHom (ptEquiv hAff).injective
    (twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) P))
  change addOrderOf ((ptEquiv hAff).toAddMonoidHom (twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) P))) = _
  rw [hinj]
  have hPord : addOrderOf (ptEquiv (intCurve_eq_short M.A M.B) P) = 2 ^ r := by
    have h0 := addOrderOf_injective (ptEquiv (intCurve_eq_short M.A M.B)).toAddMonoidHom
      (ptEquiv (intCurve_eq_short M.A M.B)).injective P
    exact h0.trans hord
  obtain ⟨hns, hQ⟩ := hQ0
  have hQ0' : ∃ hns' : (VeluStrip.shortCurve (M.A : ℚ) (M.B : ℚ)).toAffine.Nonsingular (x₀ : ℚ) 0,
      (2 ^ (r - 1)) • ptEquiv (intCurve_eq_short M.A M.B) P = .some (x₀ : ℚ) 0 hns' := by
    refine ⟨intCurve_eq_short M.A M.B ▸ hns, ?_⟩
    rw [← map_nsmul, hQ, ptEquiv_some]
  exact twoIsoPt_order_two_pow M.hΔ hrootq hr hPord hQ0'

lemma twoIsoPtInt_node_step (M : MultFiveModel) (x₀ : ℤ)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0)
    (P : (intCurve M.A M.B).Point) {x y : ℤ}
    {hns : (intCurve M.A M.B).Nonsingular (x : ℚ) (y : ℚ)}
    (hP : P = .some (x : ℚ) (y : ℚ) hns) (hxne : x ≠ x₀)
    {x' y' : ℤ}
    {hns' : (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).Nonsingular (x' : ℚ) (y' : ℚ)}
    (hP' : twoIsoPtInt M x₀ hroot P = .some (x' : ℚ) (y' : ℚ) hns') :
    ((D5 1 (x₀ - M.r₀) ∧ (x - x₀) ^ 2 = 3 * x₀ ^ 2 + M.A) →
      D5 1 (x' - (M.step x₀ hroot).val.r₀)) ∧
    ((¬ D5 1 (x₀ - M.r₀) ∧ D5 1 (x - M.r₀)) →
      D5 1 (x' - (M.step x₀ hroot).val.r₀)) := by
  set M' := (M.step x₀ hroot).val
  have hAeq : M'.A = -4 * M.A - 15 * x₀ ^ 2 := (M.step x₀ hroot).property.1
  have hBeq : M'.B = M.B - 7 * x₀ * (3 * x₀ ^ 2 + M.A) := (M.step x₀ hroot).property.2.1
  have hAq : twoIsoA (M.A : ℚ) (x₀ : ℚ) = (M'.A : ℚ) := by
    rw [hAeq, (twoIso_int_eq_q M.A M.B x₀).1]
  have hBq : twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ) = (M'.B : ℚ) := by
    rw [hBeq, (twoIso_int_eq_q M.A M.B x₀).2]
  have hAff : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine = (intCurve M'.A M'.B).toAffine := by
    rw [intCurve_eq_short, hAq, hBq]
  have hrootq : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot
  have hns_orig : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine.Nonsingular (x' : ℚ) (y' : ℚ) :=
    hAff.symm ▸ hns'
  have hP'_orig : twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) P) =
      .some (x' : ℚ) (y' : ℚ) hns_orig := by
    apply (ptEquiv hAff).injective
    rw [ptEquiv_some hAff]
    exact hP'
  have hP_s : ptEquiv (intCurve_eq_short M.A M.B) P =
      .some (x : ℚ) (y : ℚ) (intCurve_eq_short M.A M.B ▸ hns) := by
    rw [hP, ptEquiv_some]
  have hhe1 : D5 (M'.n + 1) (3 * M'.r₀ ^ 2 + (-4 * M.A - 15 * x₀ ^ 2)) := by
    have := M'.he; rwa [hAeq] at this
  have hhc1 : M'.c₀ = M'.r₀ ^ 3 + (-4 * M.A - 15 * x₀ ^ 2) * M'.r₀ +
      (M.B - 7 * x₀ * (3 * x₀ ^ 2 + M.A)) := by
    have := M'.hc0_eq; rwa [hAeq, hBeq] at this
  exact twoIso_mult_node_step M.hA M.hn M.hdisc M.hr0 M.he M.hc0_eq M.hc0 hroot M.hΔ
    M'.hn M'.hr0 hhe1 hhc1 M'.hc0 _ hP_s hxne hP'_orig

lemma twoIsoPtInt_x_eq_twoIsoX (M : MultFiveModel) (x₀ : ℤ)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0) {x y : ℤ}
    {hns : (intCurve M.A M.B).Nonsingular (x : ℚ) (y : ℚ)} (hxne : x ≠ x₀)
    {x' y' : ℤ}
    {hns' : (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).Nonsingular (x' : ℚ) (y' : ℚ)}
    (hP' : twoIsoPtInt M x₀ hroot (.some (x : ℚ) (y : ℚ) hns) = .some (x' : ℚ) (y' : ℚ) hns') :
    (x' : ℚ) = twoIsoX (M.A : ℚ) (x₀ : ℚ) (x : ℚ) := by
  set M' := (M.step x₀ hroot).val
  have hAff : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine = (intCurve M'.A M'.B).toAffine := by
    rw [intCurve_eq_short, (M.step x₀ hroot).property.1, (M.step x₀ hroot).property.2.1,
      (twoIso_int_eq_q M.A M.B x₀).1, (twoIso_int_eq_q M.A M.B x₀).2]
  have hrootq : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot
  have hns_orig : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine.Nonsingular (x' : ℚ) (y' : ℚ) :=
    hAff.symm ▸ hns'
  have hP'_orig : twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) (.some (x : ℚ) (y : ℚ) hns)) =
      .some (x' : ℚ) (y' : ℚ) hns_orig := by
    apply (ptEquiv hAff).injective; rw [ptEquiv_some hAff]; exact hP'
  rw [ptEquiv_some] at hP'_orig
  unfold twoIsoPt at hP'_orig
  have hxq : (x : ℚ) ≠ (x₀ : ℚ) := by exact_mod_cast hxne
  simp only [hxq, ↓reduceDIte] at hP'_orig
  exact ((WeierstrassCurve.Affine.Point.some.injEq ..).mp hP'_orig).1.symm

lemma ker_eq_of_two_nsmul_eq {A B x₀ : ℤ}
    (hΔ : shortDisc (A : ℚ) (B : ℚ) ≠ 0) (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    {hns0 : (intCurve A B).Nonsingular (x₀ : ℚ) 0}
    (h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns : (intCurve A B).Point) =
      .some (x₀ : ℚ) 0 hns0) :
    x ≠ x₀ ∧ (x - x₀) ^ 2 = 3 * x₀ ^ 2 + A := by
  have hrootq : (x₀ : ℚ) ^ 3 + (A : ℚ) * (x₀ : ℚ) + (B : ℚ) = 0 := by exact_mod_cast hroot
  have hne_x : x ≠ x₀ := fun hx => by
    subst hx
    have heq := intCurve_equation_int hns
    have hy0 : y = 0 := by nlinarith
    subst hy0
    have hz : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) ((0 : ℤ) : ℚ) hns : (intCurve A B).Point) = 0 := by
      rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [intCurve_negY]; norm_num)
    rw [hz] at h2; exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2.symm
  refine ⟨hne_x, ?_⟩
  have hns_s : (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular (x : ℚ) (y : ℚ) :=
    intCurve_eq_short A B ▸ hns
  have hns0_s : (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular (x₀ : ℚ) 0 :=
    intCurve_eq_short A B ▸ hns0
  have h2_s : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns_s :
      (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Point) = .some (x₀ : ℚ) 0 hns0_s := by
    have := congrArg (ptEquiv (intCurve_eq_short A B)) h2
    rwa [map_nsmul, ptEquiv_some, ptEquiv_some] at this
  have hpt0 : twoIsoPt hΔ hrootq ((2 : ℕ) • WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns_s) = 0 := by
    rw [h2_s]; exact (twoIsoPt_eq_zero_iff hΔ hrootq _).mpr (Or.inr ⟨hns0_s, rfl⟩)
  rw [twoIsoPt_two_nsmul] at hpt0
  have hxq : (x : ℚ) ≠ (x₀ : ℚ) := by exact_mod_cast hne_x
  unfold twoIsoPt at hpt0; simp only [hxq, ↓reduceDIte, two_nsmul] at hpt0
  have hY0 : twoIsoY (A : ℚ) (x₀ : ℚ) (x : ℚ) (y : ℚ) = 0 := by
    by_contra hYn
    have hYne : twoIsoY (A : ℚ) (x₀ : ℚ) (x : ℚ) (y : ℚ) ≠
        (VeluStrip.shortCurve (twoIsoA (A : ℚ) (x₀ : ℚ)) (twoIsoB (A : ℚ) (B : ℚ) (x₀ : ℚ))).toAffine.negY
          (twoIsoX (A : ℚ) (x₀ : ℚ) (x : ℚ)) (twoIsoY (A : ℚ) (x₀ : ℚ) (x : ℚ) (y : ℚ)) := by
      rw [VeluStrip.shortCurve_negY]; intro h; exact hYn (by linarith)
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hYne] at hpt0
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hpt0
  have hy_ne : (y : ℚ) ≠ 0 := fun hy0 => by
    have hz : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns_s :
        (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Point) = 0 := by
      rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
        (by rw [VeluStrip.shortCurve_negY, hy0]; ring)
    rw [hz] at h2_s; exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2_s.symm
  unfold twoIsoY at hY0
  have h1 : 1 - (3 * (x₀ : ℚ) ^ 2 + (A : ℚ)) / ((x : ℚ) - (x₀ : ℚ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hY0).resolve_left hy_ne
  have hd : (x : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr hxq
  have hq : ((x : ℚ) - (x₀ : ℚ)) ^ 2 = 3 * (x₀ : ℚ) ^ 2 + (A : ℚ) :=
    ((div_eq_one_iff_eq (pow_ne_zero 2 hd)).mp (by linarith)).symm
  exact_mod_cast hq

private lemma int_two_tors_coords {A B : ℤ} {Q : (intCurve A B).Point}
    (hord : addOrderOf Q = 2) :
    ∃ (x₀ : ℤ) (hns : (intCurve A B).Nonsingular (x₀ : ℚ) 0),
      Q = .some (x₀ : ℚ) 0 hns ∧ x₀ ^ 3 + A * x₀ + B = 0 := by
  have hQ0 : Q ≠ 0 := fun h0 => by simp [h0] at hord
  obtain ⟨x₀, y₀, hns, hQeq, hcur⟩ :=
    torsion_int_coords Q ⟨2, by decide, by rw [← hord]; exact addOrderOf_nsmul_eq_zero Q⟩ hQ0
  have h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) hns : (intCurve A B).Point) = 0 := by
    rw [← hQeq, ← hord]; exact addOrderOf_nsmul_eq_zero Q
  have hy0 : y₀ = 0 := by
    by_contra hy
    rw [two_nsmul] at h2
    have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne (W := (intCurve A B).toAffine)
      (h₁ := hns) (h₂ := hns) (by rw [intCurve_negY]; intro h; exact hy (by exact_mod_cast (by linarith : (y₀ : ℚ) = 0)))
    rw [hadd] at h2; exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2
  subst hy0
  exact ⟨x₀, hns, hQeq, by simpa using hcur.symm⟩

private lemma int_tors_ne_of_two_pow_ge_4 {A B : ℤ} {r : ℕ} (hr : 2 ≤ r)
    {P : (intCurve A B).Point} (hord : addOrderOf P = 2 ^ r)
    {x₀ : ℤ} {hns0 : (intCurve A B).Nonsingular (x₀ : ℚ) 0}
    (hQ0 : (2 ^ (r - 1)) • P = .some (x₀ : ℚ) 0 hns0) :
    ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ x ≠ x₀ := by
  have hP0 : P ≠ 0 := fun h0 => by
    simp [h0] at hord
    have : 2 ^ r = 1 := hord.symm
    have : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; omega
  obtain ⟨x, y, hns, hPeq, hcur⟩ :=
    torsion_int_coords P ⟨2 ^ r, Nat.two_pow_pos r, by rw [← hord]; exact addOrderOf_nsmul_eq_zero P⟩ hP0
  refine ⟨x, y, hns, hPeq, fun hxe => ?_⟩
  subst hxe
  have h2z : (2 : ℕ) • P = 0 := by
    rw [hPeq] at *
    have hsq : y ^ 2 = 0 := by
      have h0 := intCurve_equation_int hns0
      rw [hcur, ← h0]; norm_num
    have hy0 : y = 0 := eq_zero_of_pow_eq_zero hsq
    subst hy0; rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [intCurve_negY]; ring)
  have hd := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h2z)
  rw [hord] at hd
  have : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; omega

/-- Helper: `addOrderOf ((2^k) • P) = 2^(r - k)` when `addOrderOf P = 2^r` and `k ≤ r`. -/
private lemma addOrderOf_two_pow_nsmul {G : Type*} [AddCommGroup G]
    {P : G} {r k : ℕ} (hk : k ≤ r) (hord : addOrderOf P = 2 ^ r) :
    addOrderOf ((2 ^ k) • P) = 2 ^ (r - k) := by
  have hkill : (2 ^ (r - k)) • ((2 ^ k) • P) = 0 := by
    rw [← mul_nsmul', ← pow_add, show r - k + k = r by omega, ← hord, addOrderOf_nsmul_eq_zero]
  obtain ⟨s, hs, hseq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (addOrderOf_dvd_of_nsmul_eq_zero hkill)
  by_cases hlt : s < r - k
  · exfalso
    have h0 : (2 ^ (r - k - 1)) • ((2 ^ k) • P) = 0 := by
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (by omega : s ≤ r - k - 1)
      rw [hq, mul_comm, mul_nsmul', ← hseq, addOrderOf_nsmul_eq_zero, nsmul_zero]
    rw [← mul_nsmul', ← pow_add, show r - k - 1 + k = r - 1 by omega] at h0
    have hd := Nat.le_of_dvd (Nat.two_pow_pos (r - 1)) (addOrderOf_dvd_of_nsmul_eq_zero h0)
    rw [hord] at hd
    exact absurd hd (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega)))
  · rw [hseq, show s = r - k by omega]

/-! ## Explicit `1`-, `3`-, and `5`-Step `2`-Isogeny Chain Drops -/

/-- A `k`-step explicit `2`-isogeny chain on a short Weierstrass curve over `ℚ`. -/
def twoIsoChainQ : ℕ → ℚ → ℚ → ℚ × ℚ → Option (ℚ × ℚ)
  | 0, A, B, _ => some (A, B)
  | k + 1, A, B, P =>
    match VeluBridge.ratCurveNsmul A P (2 ^ k) with
    | some Q =>
      if Q.2 == 0 then
        twoIsoChainQ k (twoIsoA A Q.1) (twoIsoB A B Q.1) (twoIsoX A Q.1 P.1, twoIsoY A Q.1 P.1 P.2)
      else none
    | none => none

/-- Given a `MultFiveModel` `M` and `P` of order `2^r`, stepping once produces `P'`
of order `2^(r-1)` with `twoIsoChainQ r` matching `twoIsoChainQ (r-1)` on `(M', P')`! -/
private lemma twoIsoChainQ_unfold {M : MultFiveModel} {k : ℕ} (hk : 1 ≤ k)
    {P : (intCurve M.A M.B).Point} (hord : addOrderOf P = 2 ^ (k + 1))
    {x₀ xp yp : ℤ}
    {hns0 : (intCurve M.A M.B).Nonsingular (x₀ : ℚ) 0}
    {hnsP : (intCurve M.A M.B).Nonsingular (xp : ℚ) (yp : ℚ)}
    (hQ0 : (2 ^ k) • P = .some (x₀ : ℚ) 0 hns0)
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0)
    (hPeq : P = .some (xp : ℚ) (yp : ℚ) hnsP)
    (hxne : xp ≠ x₀) :
    ∃ (xp' yp' : ℤ)
      (hnsP' : (intCurve (M.step x₀ hroot).val.A (M.step x₀ hroot).val.B).Nonsingular (xp' : ℚ) (yp' : ℚ)),
      twoIsoPtInt M x₀ hroot P = .some (xp' : ℚ) (yp' : ℚ) hnsP' ∧
      addOrderOf (twoIsoPtInt M x₀ hroot P) = 2 ^ k ∧
      twoIsoChainQ (k + 1) (M.A : ℚ) (M.B : ℚ) ((xp : ℚ), (yp : ℚ)) =
        twoIsoChainQ k ((M.step x₀ hroot).val.A : ℚ) ((M.step x₀ hroot).val.B : ℚ) ((xp' : ℚ), (yp' : ℚ)) := by
  set M' := (M.step x₀ hroot).val
  have hP'_ord : addOrderOf (twoIsoPtInt M x₀ hroot P) = 2 ^ k := by
    have := twoIsoPtInt_order M x₀ hroot (by omega : 2 ≤ k + 1) hord ⟨hns0, by simpa using hQ0⟩
    simpa using this
  have hP'_ne : twoIsoPtInt M x₀ hroot P ≠ 0 := fun h0 => by
    simp [h0] at hP'_ord
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2; omega
  obtain ⟨xp', yp', hnsP', hP'eq, _⟩ := torsion_int_coords (twoIsoPtInt M x₀ hroot P)
    ⟨2 ^ k, by positivity, by rw [← hP'_ord]; exact addOrderOf_nsmul_eq_zero _⟩ hP'_ne
  have hAq : twoIsoA (M.A : ℚ) (x₀ : ℚ) = (M'.A : ℚ) := by
    rw [(M.step x₀ hroot).property.1, (twoIso_int_eq_q M.A M.B x₀).1]
  have hBq : twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ) = (M'.B : ℚ) := by
    rw [(M.step x₀ hroot).property.2.1, (twoIso_int_eq_q M.A M.B x₀).2]
  have hAff : (VeluStrip.shortCurve (twoIsoA (M.A : ℚ) (x₀ : ℚ))
      (twoIsoB (M.A : ℚ) (M.B : ℚ) (x₀ : ℚ))).toAffine = (intCurve M'.A M'.B).toAffine := by
    change (VeluStrip.shortCurve _ _).toAffine = (VeluStrip.shortCurve (M'.A : ℚ) (M'.B : ℚ)).toAffine
    rw [hAq, hBq]
  have hrootq : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot
  have hP'_orig : twoIsoPt M.hΔ hrootq (ptEquiv (intCurve_eq_short M.A M.B) (.some (xp : ℚ) (yp : ℚ) hnsP)) =
      .some (xp' : ℚ) (yp' : ℚ) (hAff.symm ▸ hnsP') := by
    apply (ptEquiv hAff).injective; rw [ptEquiv_some hAff, ← hPeq]; exact hP'eq
  rw [ptEquiv_some] at hP'_orig
  unfold twoIsoPt at hP'_orig
  have hxq : (xp : ℚ) ≠ (x₀ : ℚ) := by exact_mod_cast hxne
  simp only [hxq, ↓reduceDIte, WeierstrassCurve.Affine.Point.some.injEq] at hP'_orig
  have hnsmul : VeluBridge.ratCurveNsmul (M.A : ℚ) ((xp : ℚ), (yp : ℚ)) (2 ^ k) =
      some ((x₀ : ℚ), (0 : ℚ)) := by
    have hnsP_s : (VeluStrip.shortCurve (M.A : ℚ) (M.B : ℚ)).toAffine.Nonsingular (xp : ℚ) (yp : ℚ) :=
      intCurve_eq_short M.A M.B ▸ hnsP
    have hQ0_s : (2 ^ k) • (WeierstrassCurve.Affine.Point.some (xp : ℚ) (yp : ℚ) hnsP_s :
        (VeluStrip.shortCurve (M.A : ℚ) (M.B : ℚ)).toAffine.Point) =
        .some (x₀ : ℚ) 0 (intCurve_eq_short M.A M.B ▸ hns0) := by
      have := congrArg (ptEquiv (intCurve_eq_short M.A M.B)) (hPeq ▸ hQ0)
      rwa [map_nsmul, ptEquiv_some, ptEquiv_some] at this
    have := VeluBridge.ratCurveNsmul_sound (A := (M.A : ℚ)) (B := (M.B : ℚ)) hnsP_s (2 ^ k)
    rw [hQ0_s] at this; exact this
  refine ⟨xp', yp', hnsP', hP'eq, hP'_ord, ?_⟩
  change (match VeluBridge.ratCurveNsmul (M.A : ℚ) ((xp : ℚ), (yp : ℚ)) (2 ^ k) with
    | some Q => if Q.2 == 0 then twoIsoChainQ k (twoIsoA (M.A : ℚ) Q.1) (twoIsoB (M.A : ℚ) (M.B : ℚ) Q.1)
        (twoIsoX (M.A : ℚ) Q.1 (xp : ℚ), twoIsoY (M.A : ℚ) Q.1 (xp : ℚ) (yp : ℚ)) else none
    | none => none) = _
  rw [hnsmul]; simp only [beq_self_eq_true, ↓reduceIte, hAq, hBq, hP'_orig.1, hP'_orig.2]; rfl

private lemma twoIsoChainQ_one {M : MultFiveModel} {x₀ : ℤ}
    (hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0) :
    twoIsoChainQ 1 (M.A : ℚ) (M.B : ℚ) ((x₀ : ℚ), (0 : ℚ)) =
      some (((M.step x₀ hroot).val.A : ℚ), ((M.step x₀ hroot).val.B : ℚ)) := by
  have h1 : VeluBridge.ratCurveNsmul (M.A : ℚ) ((x₀ : ℚ), (0 : ℚ)) (2 ^ 0) =
      some ((x₀ : ℚ), (0 : ℚ)) := by simp [VeluBridge.ratCurveNsmul, VeluBridge.ratCurveOptAdd]
  change (match VeluBridge.ratCurveNsmul (M.A : ℚ) ((x₀ : ℚ), (0 : ℚ)) (2 ^ 0) with
    | some Q => if Q.2 == 0 then some (twoIsoA (M.A : ℚ) Q.1, twoIsoB (M.A : ℚ) (M.B : ℚ) Q.1) else none
    | none => none) = _
  rw [h1]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [(M.step x₀ hroot).property.1, (M.step x₀ hroot).property.2.1,
    (twoIso_int_eq_q M.A M.B x₀).1, (twoIso_int_eq_q M.A M.B x₀).2]

/-- Main theorem: given a split multiplicative `MultFiveModel` `M` whose rational torsion
group is a `2`-group of size `≥ 30`, there is a `1`-, `3`-, or `5`-step explicit rational
`2`-isogeny chain starting at a torsion point `P ∈ T` that yields a `MultFiveModel` `M'`
with `M'.n < M.n` (hence `v_5(shortJ M'.A M'.B) = -M'.n > -M.n = v_5(shortJ M.A M.B)`). -/
theorem twoIso_drop_of_two_group_ge_30 (M : MultFiveModel)
    (hsplit : ∃ α : ZMod 5, α ^ 2 = ((3 * M.r₀ : ℤ) : ZMod 5))
    (T : Finset (intCurve M.A M.B).Point)
    (hT_mem : ∀ P : (intCurve M.A M.B).Point, (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∈ T)
    (hT_tors : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0)
    (hcard : 30 ≤ T.card)
    (h2pow : ∀ P ∈ T, ∃ r : ℕ, addOrderOf P = 2 ^ r) :
    ∃ (k : ℕ) (x y : ℚ) (M' : MultFiveModel),
      (k = 1 ∨ k = 3 ∨ k = 5) ∧
      (∃ hns : (intCurve M.A M.B).Nonsingular x y,
        (WeierstrassCurve.Affine.Point.some x y hns : (intCurve M.A M.B).Point) ∈ T ∧
        addOrderOf (WeierstrassCurve.Affine.Point.some x y hns : (intCurve M.A M.B).Point) = 2 ^ k) ∧
      twoIsoChainQ k (M.A : ℚ) (M.B : ℚ) (x, y) = some ((M'.A : ℚ), (M'.B : ℚ)) ∧
      M'.n < M.n := by
  -- Subcase 1: `∃ Q ∈ T` of order `2` at the node ⇒ `k = 1` drops `n → n / 2 < n`!
  by_cases hnode2 : ∃ Q ∈ T, addOrderOf Q = 2 ∧
      ∃ (x₀ : ℤ) (hns : (intCurve M.A M.B).Nonsingular (x₀ : ℚ) 0),
        Q = .some (x₀ : ℚ) 0 hns ∧ D5 1 (x₀ - M.r₀)
  · obtain ⟨Q, hQ, hQ_ord, x₀, hns0, hQeq, hδ⟩ := hnode2
    have hroot : x₀ ^ 3 + M.A * x₀ + M.B = 0 := by simpa using (intCurve_equation_int hns0).symm
    let M' := (M.step x₀ hroot).val
    have h2mn : M.n = 2 * M'.n := (M.step x₀ hroot).property.2.2.1 hδ
    refine ⟨1, (x₀ : ℚ), 0, M', Or.inl rfl, ⟨hns0, hQeq ▸ hQ, by simpa [← hQeq] using hQ_ord⟩,
      twoIsoChainQ_one hroot, by have := M'.hn; omega⟩
  -- Subcase 2: ALL `2`-torsion points are OFF the node!
  · have hoff2 : ∀ Q ∈ T, addOrderOf Q = 2 →
        ∃ (x₀ : ℤ) (hns : (intCurve M.A M.B).Nonsingular (x₀ : ℚ) 0),
          Q = .some (x₀ : ℚ) 0 hns ∧ x₀ ^ 3 + M.A * x₀ + M.B = 0 ∧ ¬ D5 1 (x₀ - M.r₀) := by
      intro Q hQ hord
      obtain ⟨x₀, hns0, hQeq, hroot⟩ := int_two_tors_coords hord
      exact ⟨x₀, hns0, hQeq, hroot, fun hδ => hnode2 ⟨Q, hQ, hord, x₀, hns0, hQeq, hδ⟩⟩
    -- Prove uniqueness of `2`-torsion (any smooth `2`-torsion has `x ≡ -2 r₀ (mod 5)`).
    have huniq2 : ∀ a b : (intCurve M.A M.B).Point,
        addOrderOf a = 2 → addOrderOf b = 2 → a = b := by
      intro a b ha hb
      have haT := hT_mem a ⟨2, by decide, by rw [← ha]; exact addOrderOf_nsmul_eq_zero a⟩
      have hbT := hT_mem b ⟨2, by decide, by rw [← hb]; exact addOrderOf_nsmul_eq_zero b⟩
      obtain ⟨xa, hna, hae, hroota, hnda⟩ := hoff2 a haT ha
      obtain ⟨xb, hnb, hbe, hrootb, hndb⟩ := hoff2 b hbT hb
      have hmod_neg2 : ∀ x : ℤ, x ^ 3 + M.A * x + M.B = 0 → ¬ D5 1 (x - M.r₀) →
          (x : ZMod 5) = -2 * (M.r₀ : ZMod 5) := fun x hrt hnd => by
        have hsh := shifted_eq M.hc0_eq (show (0 : ℤ) ^ 2 = x ^ 3 + M.A * x + M.B by linarith)
        have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hsh; push_cast at hz
        have hez : (3 * (M.r₀ : ZMod 5) ^ 2 + (M.A : ZMod 5)) = 0 := by
          have := d5_one_iff_zmod.mp (d5_of_le (by omega : 1 ≤ M.n + 1) M.he); push_cast at this; exact this
        have hcz : (M.c₀ : ZMod 5) = 0 := d5_one_iff_zmod.mp (d5_of_le M.hn M.hc0.1)
        rw [hez, hcz] at hz
        have hfac : ((x : ZMod 5) - M.r₀) ^ 2 * ((x : ZMod 5) + 2 * M.r₀) = 0 := by linear_combination -hz
        have hne : (x : ZMod 5) - M.r₀ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hnd
        linear_combination (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hne)
      have hxe : D5 1 (xb - xa) := d5_one_iff_zmod.mpr (by
        rw [Int.cast_sub, hmod_neg2 xa hroota hnda, hmod_neg2 xb hrootb hndb, sub_self])
      have ⟨hx, _⟩ := mod5_inj_tors (A := M.A) (B := M.B) (x₁ := xa) (y₁ := 0) (x₂ := xb) (y₂ := 0)
        (h₁ := by simpa using hna) (h₂ := by simpa using hnb)
        ⟨2, by decide, by
          have : (WeierstrassCurve.Affine.Point.some (xa : ℚ) ((0 : ℤ) : ℚ) (by simpa using hna) : (intCurve M.A M.B).Point) = a := by
            rw [hae]; simp only [Int.cast_zero]
          rw [this, ← ha]; exact addOrderOf_nsmul_eq_zero a⟩
        ⟨2, by decide, by
          have : (WeierstrassCurve.Affine.Point.some (xb : ℚ) ((0 : ℤ) : ℚ) (by simpa using hnb) : (intCurve M.A M.B).Point) = b := by
            rw [hbe]; simp only [Int.cast_zero]
          rw [this, ← hb]; exact addOrderOf_nsmul_eq_zero b⟩
        (fun ⟨_, hd⟩ => by
          have h1 : D5 1 (3 * (xa - M.r₀) * (xa + M.r₀)) := by
            have : 3 * (xa - M.r₀) * (xa + M.r₀) = (3 * xa ^ 2 + M.A) - (3 * M.r₀ ^ 2 + M.A) := by ring
            rw [this]; exact d5_sub hd (d5_of_le (by omega : 1 ≤ M.n + 1) M.he)
          have hz := d5_one_iff_zmod.mp h1; push_cast at hz
          rw [hmod_neg2 xa hroota hnda] at hz
          have h9 : (9 : ZMod 5) * (M.r₀ : ZMod 5) ^ 2 = 0 := by linear_combination hz
          exact M.hr0 (d5_one_iff_zmod.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h9).resolve_left (by decide)))))
        hxe (d5_zero 1)
      rw [hae, hbe]; subst hx; rfl
    -- Build finite torsion subgroup `G` and extract `R` of exact order `32`!
    let G : AddSubgroup (intCurve M.A M.B).Point :=
      { carrier := {P | ∃ k : ℕ, 0 < k ∧ k • P = 0}, zero_mem' := ⟨1, by decide, by simp⟩, add_mem' := fun {a b} ⟨k₁, hk₁, h1⟩ ⟨k₂, hk₂, h2⟩ =>
          ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, by
            rw [nsmul_add, mul_comm k₁ k₂, mul_nsmul', h1, nsmul_zero, zero_add,
              mul_comm k₂ k₁, mul_nsmul', h2, nsmul_zero]⟩,
        neg_mem' := fun {a} ⟨k, hk, h1⟩ =>
          ⟨k, hk, by rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, h1, neg_zero]⟩ }
    classical
    have hG_fin : Finite G := by
      have hinj : Function.Injective (fun g : G => (⟨g.val, hT_mem g.val g.property⟩ : {P // P ∈ T})) :=
        fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
      exact Finite.of_injective _ hinj
    let : Fintype G := Fintype.ofFinite G
    have hG_card : 30 ≤ Fintype.card G := by
      have hsurj : Function.Surjective (fun g : G => (⟨g.val, hT_mem g.val g.property⟩ : {P // P ∈ T})) :=
        fun ⟨P, hP⟩ => ⟨⟨P, hT_tors P hP⟩, rfl⟩
      have hle : T.card ≤ Fintype.card G := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_surjective _ hsurj
      omega
    have hG_ord : ∀ g : G, addOrderOf g = addOrderOf g.val := fun g => by
      have := addOrderOf_injective G.subtype G.subtype_injective g
      exact this.symm
    obtain ⟨Rg, hRg_ord⟩ := exists_order_32_of_unique_two_torsion hG_card
      (fun g => by rw [hG_ord]; exact h2pow g.val (hT_mem g.val g.property))
      (fun a b ha hb => Subtype.ext (huniq2 a.val b.val (by rwa [← hG_ord]) (by rwa [← hG_ord])))
    let R : (intCurve M.A M.B).Point := Rg.val
    have hR_ord : addOrderOf R = 2 ^ 5 := by
      change addOrderOf Rg.val = 32; rw [← hG_ord, hRg_ord]
    have hR_mem : R ∈ T := hT_mem R Rg.property
    -- Step 0: `Q₀ = 16 • R` is off the node!
    have h16_ord : addOrderOf ((2 ^ 4) • R) = 2 := by
      simpa using addOrderOf_two_pow_nsmul (by decide : 4 ≤ 5) hR_ord
    have h16_T : (2 ^ 4) • R ∈ T := hT_mem _ ⟨2, by decide, by
      have hz := addOrderOf_nsmul_eq_zero ((2 ^ 4) • R); rwa [h16_ord] at hz⟩
    obtain ⟨x₀, hns0, hQ0_eq, hroot0, hnd0⟩ := hoff2 _ h16_T h16_ord
    obtain ⟨xR, yR, hnsR, hReq, hxR_ne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 5) hR_ord hQ0_eq
    -- Helper: `8 • R` coordinates (order `4`).
    have h8_ord : addOrderOf ((2 ^ 3) • R) = 2 ^ 2 := by
      simpa using addOrderOf_two_pow_nsmul (by decide : 3 ≤ 5) hR_ord
    obtain ⟨x8, y8, hns8, h8_eq, hx8_ne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 2) h8_ord
      (by rw [← mul_nsmul', ← pow_add]; exact hQ0_eq)
    -- Step 0 advance: `M₁, R₁`.
    let M₁ := (M.step x₀ hroot0).val
    let R₁ := twoIsoPtInt M x₀ hroot0 R
    have hR1_ord : addOrderOf R₁ = 2 ^ 4 := by
      simpa using twoIsoPtInt_order M x₀ hroot0 (by decide : 2 ≤ 5) hR_ord ⟨hns0, hQ0_eq⟩
    obtain ⟨xR1, yR1, hnsR1, hR1_eq, _, hchain5_1⟩ :=
      twoIsoChainQ_unfold (by decide : 1 ≤ 4) hR_ord hQ0_eq hroot0 hReq hxR_ne
    have hQ1_eq_map : (2 ^ 3) • R₁ = twoIsoPtInt M x₀ hroot0 ((2 ^ 3) • R) :=
      (twoIsoPtInt_two_pow_nsmul M x₀ hroot0 3 R).symm
    have hQ1_ord : addOrderOf ((2 ^ 3) • R₁) = 2 := by
      simpa using addOrderOf_two_pow_nsmul (by decide : 3 ≤ 4) hR1_ord
    obtain ⟨x₁, hns1, hQ1_eq, hroot1⟩ := int_two_tors_coords hQ1_ord
    have hQ1_from_8 : twoIsoPtInt M x₀ hroot0 ((2 ^ 3) • R) = .some (x₁ : ℚ) 0 hns1 :=
      hQ1_eq_map.symm.trans hQ1_eq
    have hn1_eq : M₁.n = 2 * M.n := (M.step x₀ hroot0).property.2.2.2 hnd0
    -- Branch on whether `8 • R` is at the node of `M`!
    by_cases h8_node : D5 1 (x8 - M.r₀)
    · -- **3-step chain** on `4 • R` (order `8`): `n → 2n → n → n/2 < n`!
      have h4_ord : addOrderOf ((2 ^ 2) • R) = 2 ^ 3 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 2 ≤ 5) hR_ord
      have h4_T : (2 ^ 2) • R ∈ T := hT_mem _ ⟨8, by decide, by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← mul_nsmul', ← pow_add, show 3 + 2 = 5 by norm_num,
          ← hR_ord, addOrderOf_nsmul_eq_zero]⟩
      obtain ⟨x4, y4, hns4, h4_eq, hx4_ne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 3) h4_ord
        (by rw [← mul_nsmul', ← pow_add]; exact hQ0_eq)
      -- Step 0 on `4 • R` → `P₁ = (2^2) • R₁` (order `4`).
      obtain ⟨x4_1, y4_1, hns4_1, h4_1_eq, h4_1_ord, hc3_1⟩ :=
        twoIsoChainQ_unfold (by decide : 1 ≤ 2) h4_ord
          (by rw [← mul_nsmul', ← pow_add]; exact hQ0_eq) hroot0 h4_eq hx4_ne
      have h2_P1 : (2 ^ 1) • twoIsoPtInt M x₀ hroot0 ((2 ^ 2) • R) = .some (x₁ : ℚ) 0 hns1 := by
        rw [← twoIsoPtInt_two_pow_nsmul, ← mul_nsmul', ← pow_add]
        exact hQ1_from_8
      have hQ1_node : D5 1 (x₁ - M₁.r₀) :=
        (twoIsoPtInt_node_step M x₀ hroot0 ((2 ^ 3) • R) h8_eq hx8_ne hQ1_from_8).2 ⟨hnd0, h8_node⟩
      -- Step 1 on `P₁`: `M₂.n = M₁.n / 2 = M.n`.
      let M₂ := (M₁.step x₁ hroot1).val
      have h2m2 : M₁.n = 2 * M₂.n := (M₁.step x₁ hroot1).property.2.2.1 hQ1_node
      have hx4_1_ne : x4_1 ≠ x₁ := by
        obtain ⟨x', y', hns', he', hne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 2) h4_1_ord h2_P1
        have hsame := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (h4_1_eq.symm.trans he')
        have hx' : x4_1 = x' := by exact_mod_cast hsame.1
        rwa [hx']
      obtain ⟨x2, y2, hns2, hP2_eq, hP2_ord, hc3_2⟩ :=
        twoIsoChainQ_unfold (by decide : 1 ≤ 1) h4_1_ord h2_P1 hroot1 h4_1_eq hx4_1_ne
      obtain ⟨x₂, hns2', hQ2_eq, hroot2⟩ := int_two_tors_coords (show addOrderOf (twoIsoPtInt M₁ x₁ hroot1 (twoIsoPtInt M x₀ hroot0 ((2 ^ 2) • R))) = 2 by simpa using hP2_ord)
      have hxy2 := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (hP2_eq.symm.trans hQ2_eq)
      have hx2_eq : x2 = x₂ := by exact_mod_cast hxy2.1
      have hy2_eq : y2 = 0 := by exact_mod_cast hxy2.2
      subst hx2_eq; subst hy2_eq
      have hker1 := ker_eq_of_two_nsmul_eq M₁.hΔ hroot1 (by rwa [← h4_1_eq, ← pow_one 2])
      have hQ2_node : D5 1 (x2 - M₂.r₀) :=
        (twoIsoPtInt_node_step M₁ x₁ hroot1 _ h4_1_eq hx4_1_ne hP2_eq).1 ⟨hQ1_node, hker1.2⟩
      -- Step 2 on `Q₂`: `M₃.n = M₂.n / 2 = M.n / 2 < M.n`!
      let M₃ := (M₂.step x2 hroot2).val
      have h2m3 : M₂.n = 2 * M₃.n := (M₂.step x2 hroot2).property.2.2.1 hQ2_node
      refine ⟨3, (x4 : ℚ), (y4 : ℚ), M₃, Or.inr (Or.inl rfl),
        ⟨hns4, h4_eq ▸ h4_T, by rwa [← h4_eq]⟩, ?_, ?_⟩
      · rw [hc3_1, hc3_2, Int.cast_zero, twoIsoChainQ_one hroot2]
      · have := M₃.hn; omega
    · -- **5-step chain** on `R` (order `32`): `n → 2n → 4n → 2n → n → n/2 < n`!
      -- First: `|S| ≤ 4` forces `4 • R` to be AT the node of `M`!
      have h4_ord : addOrderOf ((2 ^ 2) • R) = 2 ^ 3 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 2 ≤ 5) hR_ord
      obtain ⟨x4, y4, hns4, h4_eq, _⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 3) h4_ord
        (by rw [← mul_nsmul', ← pow_add]; exact hQ0_eq)
      have h4_node : D5 1 (x4 - M.r₀) := by
        by_contra h4_nd
        classical
        have h24_ord : addOrderOf ((24 : ℕ) • R) = 4 := by
          have : (24 : ℕ) • R = -(2 ^ 3 • R) := eq_neg_of_add_eq_zero_left (by
            rw [← add_nsmul, show (24 : ℕ) + 2 ^ 3 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero])
          rw [this, addOrderOf_neg, h8_ord]; norm_num
        have h24_nd : ∃ (hns24 : (intCurve M.A M.B).Nonsingular (x8 : ℚ) ((-y8 : ℤ) : ℚ)),
            (24 : ℕ) • R = .some (x8 : ℚ) ((-y8 : ℤ) : ℚ) hns24 ∧ ¬ D5 1 (x8 - M.r₀) := by
          have hneg : (24 : ℕ) • R = -((2 ^ 3) • R) := eq_neg_of_add_eq_zero_left (by
            rw [← add_nsmul, show (24 : ℕ) + 2 ^ 3 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero])
          refine ⟨intCurve_nonsingular_neg hns8, ?_, h8_node⟩
          rw [hneg, h8_eq, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨rfl, by rw [intCurve_negY]; simp⟩
        obtain ⟨hns24, h24_eq, _⟩ := h24_nd
        let S5 : Finset (intCurve M.A M.B).Point :=
          {0, (16 : ℕ) • R, (8 : ℕ) • R, (24 : ℕ) • R, (4 : ℕ) • R}
        have hdist : ∀ i j : ℕ, i < j → j < 32 → i • R ≠ j • R := fun i j hij hj heq => by
          have h0 : (j - i) • R = 0 := by
            rw [show j = (j - i) + i by omega, add_nsmul] at heq
            exact add_right_cancel (by rw [zero_add]; exact heq.symm)
          have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          rw [hR_ord] at hd; omega
        have hS5_card : S5.card = 5 := by
          dsimp only [S5]
          have h01 : (0 : (intCurve M.A M.B).Point) ≠ (16 : ℕ) • R := by
            simpa using hdist 0 16 (by decide) (by decide)
          have h02 : (0 : (intCurve M.A M.B).Point) ≠ (8 : ℕ) • R := by
            simpa using hdist 0 8 (by decide) (by decide)
          have h03 : (0 : (intCurve M.A M.B).Point) ≠ (24 : ℕ) • R := by
            simpa using hdist 0 24 (by decide) (by decide)
          have h04 : (0 : (intCurve M.A M.B).Point) ≠ (4 : ℕ) • R := by
            simpa using hdist 0 4 (by decide) (by decide)
          have h12 : (16 : ℕ) • R ≠ (8 : ℕ) • R := (hdist 8 16 (by decide) (by decide)).symm
          have h13 : (16 : ℕ) • R ≠ (24 : ℕ) • R := hdist 16 24 (by decide) (by decide)
          have h14 : (16 : ℕ) • R ≠ (4 : ℕ) • R := (hdist 4 16 (by decide) (by decide)).symm
          have h23 : (8 : ℕ) • R ≠ (24 : ℕ) • R := hdist 8 24 (by decide) (by decide)
          have h24 : (8 : ℕ) • R ≠ (4 : ℕ) • R := (hdist 4 8 (by decide) (by decide)).symm
          have h34 : (24 : ℕ) • R ≠ (4 : ℕ) • R := (hdist 4 24 (by decide) (by decide)).symm
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
            Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
        have hS5_le : S5.card ≤ 4 := by
          have := mult_smooth_card_le M.hn M.hr0 M.he M.hc0_eq M.hc0 S5
            (fun P hP => by
              simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hP
              rcases hP with rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, by decide, by simp⟩
              · exact ⟨2, by decide, by rw [← mul_nsmul', show 2 * 16 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero]⟩
              · exact ⟨4, by decide, by rw [← mul_nsmul', show 4 * 8 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero]⟩
              · exact ⟨4, by decide, by rw [← h24_ord]; exact addOrderOf_nsmul_eq_zero _⟩
              · exact ⟨8, by decide, by rw [← mul_nsmul', show 8 * 4 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero]⟩)
            (fun P hP => by
              simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hP
              rcases hP with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨x₀, 0, hns0, by simpa using hQ0_eq, hnd0⟩
              · exact Or.inr ⟨x8, y8, hns8, by simpa using h8_eq, h8_node⟩
              · exact Or.inr ⟨x8, -y8, hns24, h24_eq, h8_node⟩
              · exact Or.inr ⟨x4, y4, hns4, by simpa using h4_eq, h4_nd⟩)
          rwa [ite_eq_left hsplit] at this
        omega
      -- Second: `Q₁ = φ₀(8 • R)` is OFF the node of `M₁` (since `y8 ≢ 0 mod 5` and `x₁ + 2 x₀ = y8²/(x8 - x₀)²`)!
      have hQ1_nd : ¬ D5 1 (x₁ - M₁.r₀) := by
        intro hd1
        have hdu1 := d5_of_le (by omega : 1 ≤ M₁.n + 1) M₁.he
        have hQ1_2x0 : D5 1 (x₁ + 2 * x₀) := by
          have ⟨_, _, _, hc2⟩ := twoIso_mult_v5_step M.hA M.hn M.hdisc M.hr0 M.he M.hc0_eq M.hc0 hroot0
          have ⟨_, hdu2, hn2⟩ := hc2 hnd0
          have h1 : D5 1 (3 * (x₁ - (-2 * x₀)) * (x₁ + (-2 * x₀))) := by
            have : 3 * (x₁ - (-2 * x₀)) * (x₁ + (-2 * x₀)) = (3 * x₁ ^ 2 + M₁.A) - (3 * (-2 * x₀) ^ 2 + M₁.A) := by ring
            rw [this]
            have hA1_eq : M₁.A = -4 * M.A - 15 * x₀ ^ 2 := (M.step x₀ hroot0).property.1
            have hdu2' : D5 1 (3 * (-2 * x₀) ^ 2 + M₁.A) := by rwa [hA1_eq]
            exact d5_sub (by
              have : 3 * x₁ ^ 2 + M₁.A =
                  3 * (x₁ - M₁.r₀) * (x₁ + M₁.r₀) + (3 * M₁.r₀ ^ 2 + M₁.A) := by ring
              rw [this]; exact d5_add (d5_mul (d5_mul (d5_zero_exp 3) hd1) (d5_zero_exp _)) hdu1) hdu2'
          have hrt1 : (-2 * x₀) ^ 3 + M₁.A * (-2 * x₀) + M₁.B = 0 := by
            rw [(M.step x₀ hroot0).property.1, (M.step x₀ hroot0).property.2.1]; linear_combination hroot0
          have hsh1 := shifted_eq M₁.hc0_eq (show (0 : ℤ) ^ 2 = (-2 * x₀) ^ 3 + M₁.A * (-2 * x₀) + M₁.B by linarith)
          have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hsh1; push_cast at hz
          have hc1z : (M₁.c₀ : ZMod 5) = 0 := d5_one_iff_zmod.mp (d5_of_le M₁.hn M₁.hc0.1)
          have he1z : (3 * (M₁.r₀ : ZMod 5) ^ 2 + (M₁.A : ZMod 5)) = 0 := by
            have := d5_one_iff_zmod.mp hdu1; push_cast at this; exact this
          rw [hc1z, he1z] at hz
          have hneg2_eq : D5 1 (-2 * x₀ - M₁.r₀) := by
            by_contra hnot
            have hne : -2 * (x₀ : ZMod 5) - (M₁.r₀ : ZMod 5) ≠ 0 :=
              mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hnot
            have hfac : (-2 * (x₀ : ZMod 5) - (M₁.r₀ : ZMod 5)) ^ 2 *
                (-2 * (x₀ : ZMod 5) + 2 * (M₁.r₀ : ZMod 5)) = 0 := by
              linear_combination -hz
            have hu2r : -2 * (x₀ : ZMod 5) + 2 * (M₁.r₀ : ZMod 5) = 0 :=
              (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hne)
            have h1z := d5_one_iff_zmod.mp h1; push_cast at h1z
            have hxr : (x₁ : ZMod 5) = (M₁.r₀ : ZMod 5) := by
              have := d5_one_iff_zmod.mp hd1; push_cast at this; linear_combination this
            rw [hxr] at h1z
            have hup : (M₁.r₀ : ZMod 5) + -2 * (x₀ : ZMod 5) = 0 := by
              have hne' : (M₁.r₀ : ZMod 5) - -2 * (x₀ : ZMod 5) ≠ 0 := fun h => hne (by linear_combination -h)
              rw [mul_assoc] at h1z
              exact (mul_eq_zero.mp ((mul_eq_zero.mp h1z).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hne'
            exact M₁.hr0 (d5_one_iff_zmod.mpr (by linear_combination hu2r - hup))
          have : x₁ + 2 * x₀ = (x₁ - M₁.r₀) - (-2 * x₀ - M₁.r₀) := by ring
          rw [this]; exact d5_sub hd1 hneg2_eq
        have hx1_eq := twoIsoPtInt_x_eq_twoIsoX M x₀ hroot0 hx8_ne (h8_eq ▸ hQ1_from_8)
        have heq8 := intCurve_equation_int hns8
        have hxq : (x₁ : ℚ) + 2 * (x₀ : ℚ) = (y8 : ℚ) ^ 2 / ((x8 : ℚ) - (x₀ : ℚ)) ^ 2 := by
          rw [hx1_eq]; unfold twoIsoX
          have hdq : (x8 : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx8_ne)
          have heqq : (y8 : ℚ) ^ 2 = (x8 : ℚ) ^ 3 + (M.A : ℚ) * (x8 : ℚ) + (M.B : ℚ) := by exact_mod_cast heq8
          have hBq : (M.B : ℚ) = -(x₀ : ℚ) ^ 3 - (M.A : ℚ) * (x₀ : ℚ) := by
            have : (x₀ : ℚ) ^ 3 + (M.A : ℚ) * (x₀ : ℚ) + (M.B : ℚ) = 0 := by exact_mod_cast hroot0
            linarith
          rw [heqq, hBq]; field_simp [hdq]; ring
        have hmul : (x8 - x₀) ^ 2 * (x₁ + 2 * x₀) = y8 ^ 2 := by
          have hdq : (x8 : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx8_ne)
          have : ((x8 : ℚ) - (x₀ : ℚ)) ^ 2 * ((x₁ : ℚ) + 2 * (x₀ : ℚ)) = (y8 : ℚ) ^ 2 := by
            rw [hxq]; field_simp [hdq]
          exact_mod_cast this
        have hy8_d : D5 1 y8 := d5_one_of_sq (by rw [← hmul]; exact d5_mul (d5_zero_exp _) hQ1_2x0)
        have hneg8 : (intCurve M.A M.B).Nonsingular (x8 : ℚ) ((-y8 : ℤ) : ℚ) := intCurve_nonsingular_neg hns8
        have ⟨_, hy8e⟩ := mod5_inj_tors (A := M.A) (B := M.B) (x₁ := x8) (y₁ := y8) (x₂ := x8) (y₂ := -y8)
          (h₁ := hns8) (h₂ := hneg8)
          ⟨4, by decide, by rw [← h8_eq, ← mul_nsmul', show 4 * 2 ^ 3 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero]⟩
          ⟨4, by decide, by
            have : (WeierstrassCurve.Affine.Point.some (x8 : ℚ) ((-y8 : ℤ) : ℚ) hneg8 : (intCurve M.A M.B).Point) =
                -((2 ^ 3) • R) := by
              rw [h8_eq, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨rfl, by rw [intCurve_negY]; simp⟩
            rw [this, ← natCast_zsmul, zsmul_neg, natCast_zsmul, ← mul_nsmul',
              show 4 * 2 ^ 3 = 2 ^ 5 by norm_num, ← hR_ord, addOrderOf_nsmul_eq_zero, neg_zero]⟩
          (fun ⟨_, hd⟩ => by
            have hez := d5_of_le (by omega : 1 ≤ M.n + 1) M.he
            have h1 : D5 1 (3 * (x8 - M.r₀) * (x8 + M.r₀)) := by
              have : 3 * (x8 - M.r₀) * (x8 + M.r₀) = (3 * x8 ^ 2 + M.A) - (3 * M.r₀ ^ 2 + M.A) := by ring
              rw [this]; exact d5_sub hd hez
            have hz := d5_one_iff_zmod.mp h1; push_cast at hz
            have hne : (x8 : ZMod 5) - M.r₀ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) h8_node
            have hup : (x8 : ZMod 5) + M.r₀ = 0 := by
              rw [mul_assoc] at hz
              exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hne
            have hsh := congrArg (fun z : ℤ => (z : ZMod 5)) (shifted_eq M.hc0_eq heq8); push_cast at hsh
            have hc0z : (M.c₀ : ZMod 5) = 0 := d5_one_iff_zmod.mp (d5_of_le M.hn M.hc0.1)
            have he0z : (3 * (M.r₀ : ZMod 5) ^ 2 + (M.A : ZMod 5)) = 0 := by
              have := d5_one_iff_zmod.mp hez; push_cast at this; exact this
            rw [d5_one_iff_zmod.mp hy8_d, hc0z, he0z] at hsh
            have hfac : ((x8 : ZMod 5) - M.r₀) ^ 2 * ((x8 : ZMod 5) + 2 * M.r₀) = 0 := by linear_combination -hsh
            have h2r := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hne)
            exact M.hr0 (d5_one_iff_zmod.mpr (by linear_combination h2r - hup)))
          (by rw [sub_self]; exact d5_zero 1)
          (by rw [show -y8 - y8 = (-2) * y8 by ring]; exact d5_mul (d5_zero_exp (-2)) hy8_d)
        have hy8_0 : y8 = 0 := by linarith
        have h2_8 : (2 : ℕ) • ((2 ^ 3) • R) = 0 := by
          have h8_0 : (2 ^ 3) • R = .some (x8 : ℚ) 0 (by simpa [hy8_0] using hns8) := by
            rw [h8_eq]; simp only [hy8_0, Int.cast_zero]
          rw [h8_0, two_nsmul]
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
            (show (0 : ℚ) = (intCurve M.A M.B).toAffine.negY (x8 : ℚ) 0 by
              rw [intCurve_negY, neg_zero])
        have hd := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h2_8)
        rw [h8_ord] at hd; omega
      -- Advance steps 1, 2, 3, 4 along `R₁` (order `16`) → `M₅.n = M.n / 2 < M.n`!
      let M₂ := (M₁.step x₁ hroot1).val
      have hn2_eq : M₂.n = 2 * M₁.n := (M₁.step x₁ hroot1).property.2.2.2 hQ1_nd
      have hxR1_ne : xR1 ≠ x₁ := by
        obtain ⟨x', y', hns', he', hne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 4) hR1_ord hQ1_eq
        have hsame := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (hR1_eq.symm.trans he')
        have hx' : xR1 = x' := by exact_mod_cast hsame.1
        rwa [hx']
      obtain ⟨xR2, yR2, hnsR2, hR2_eq, hR2_ord, hchain5_2⟩ :=
        twoIsoChainQ_unfold (by decide : 1 ≤ 3) hR1_ord hQ1_eq hroot1 hR1_eq hxR1_ne
      let R₂ := twoIsoPtInt M₁ x₁ hroot1 R₁
      -- Track `4 • R` through `φ₀` and `φ₁` to prove `Q₂ = 4 • R₂` is AT the node of `M₂`!
      have h4_1_ord : addOrderOf ((2 ^ 2) • R₁) = 2 ^ 2 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 2 ≤ 4) hR1_ord
      obtain ⟨x4_1, y4_1, hns4_1, h4_1_eq, hx4_1_ne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 2) h4_1_ord
        (by rw [← mul_nsmul', ← pow_add]; exact hQ1_eq)
      have h4_1_from_0 : twoIsoPtInt M x₀ hroot0 ((2 ^ 2) • R) = .some (x4_1 : ℚ) (y4_1 : ℚ) hns4_1 :=
        (twoIsoPtInt_two_pow_nsmul M x₀ hroot0 2 R).trans h4_1_eq
      have hx4_ne : x4 ≠ x₀ := by
        obtain ⟨x', y', hns', he', hne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 3) h4_ord
          (by rw [← mul_nsmul', ← pow_add]; exact hQ0_eq)
        have hsame := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (h4_eq.symm.trans he')
        have hx' : x4 = x' := by exact_mod_cast hsame.1
        rwa [hx']
      have h4_1_node : D5 1 (x4_1 - M₁.r₀) :=
        (twoIsoPtInt_node_step M x₀ hroot0 ((2 ^ 2) • R) h4_eq hx4_ne h4_1_from_0).2 ⟨hnd0, h4_node⟩
      have hQ2_ord : addOrderOf ((2 ^ 2) • R₂) = 2 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 2 ≤ 3) hR2_ord
      obtain ⟨x₂, hns2, hQ2_eq, hroot2⟩ := int_two_tors_coords hQ2_ord
      have hQ2_from_1 : twoIsoPtInt M₁ x₁ hroot1 ((2 ^ 2) • R₁) = .some (x₂ : ℚ) 0 hns2 :=
        (twoIsoPtInt_two_pow_nsmul M₁ x₁ hroot1 2 R₁).trans hQ2_eq
      have hQ2_node : D5 1 (x₂ - M₂.r₀) :=
        (twoIsoPtInt_node_step M₁ x₁ hroot1 ((2 ^ 2) • R₁) h4_1_eq hx4_1_ne hQ2_from_1).2 ⟨hQ1_nd, h4_1_node⟩
      -- Step 2 (`Q₂` at node): `M₃.n = M₂.n / 2 = 2 * M.n`.
      let M₃ := (M₂.step x₂ hroot2).val
      have h2m3 : M₂.n = 2 * M₃.n := (M₂.step x₂ hroot2).property.2.2.1 hQ2_node
      have hxR2_ne : xR2 ≠ x₂ := by
        obtain ⟨x', y', hns', he', hne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 3) hR2_ord hQ2_eq
        have hsame := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (hR2_eq.symm.trans he')
        have hx' : xR2 = x' := by exact_mod_cast hsame.1
        rwa [hx']
      obtain ⟨xR3, yR3, hnsR3, hR3_eq, hR3_ord, hchain5_3⟩ :=
        twoIsoChainQ_unfold (by decide : 1 ≤ 2) hR2_ord hQ2_eq hroot2 hR2_eq hxR2_ne
      let R₃ := twoIsoPtInt M₂ x₂ hroot2 R₂
      have h2R2_ord : addOrderOf ((2 ^ 1) • R₂) = 2 ^ 2 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 1 ≤ 3) hR2_ord
      obtain ⟨x2_2, y2_2, hns2_2, h2_2_eq, hx2_2_ne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 2) h2R2_ord
        (by rw [← mul_nsmul', ← pow_add]; exact hQ2_eq)
      have hQ3_ord : addOrderOf ((2 ^ 1) • R₃) = 2 := by
        simpa using addOrderOf_two_pow_nsmul (by decide : 1 ≤ 2) hR3_ord
      obtain ⟨x₃, hns3, hQ3_eq, hroot3⟩ := int_two_tors_coords hQ3_ord
      have hQ3_from_2 : twoIsoPtInt M₂ x₂ hroot2 ((2 ^ 1) • R₂) = .some (x₃ : ℚ) 0 hns3 :=
        (twoIsoPtInt_two_pow_nsmul M₂ x₂ hroot2 1 R₂).trans hQ3_eq
      have hker2 := ker_eq_of_two_nsmul_eq M₂.hΔ hroot2
        (show (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x2_2 : ℚ) (y2_2 : ℚ) hns2_2 : (intCurve M₂.A M₂.B).Point) =
            .some (x₂ : ℚ) 0 hns2 by
          have h2_eq : (2 : ℕ) • ((2 ^ 1) • R₂) = .some (x₂ : ℚ) 0 hns2 := by
            rw [← mul_nsmul', show 2 * 2 ^ 1 = 2 ^ 2 by norm_num]; exact hQ2_eq
          rwa [h2_2_eq] at h2_eq)
      have hQ3_node : D5 1 (x₃ - M₃.r₀) :=
        (twoIsoPtInt_node_step M₂ x₂ hroot2 ((2 ^ 1) • R₂) h2_2_eq hx2_2_ne hQ3_from_2).1 ⟨hQ2_node, hker2.2⟩
      -- Step 3 (`Q₃` at node): `M₄.n = M₃.n / 2 = M.n`.
      let M₄ := (M₃.step x₃ hroot3).val
      have h2m4 : M₃.n = 2 * M₄.n := (M₃.step x₃ hroot3).property.2.2.1 hQ3_node
      have hxR3_ne : xR3 ≠ x₃ := by
        obtain ⟨x', y', hns', he', hne⟩ := int_tors_ne_of_two_pow_ge_4 (by decide : 2 ≤ 2) hR3_ord hQ3_eq
        have hsame := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (hR3_eq.symm.trans he')
        have hx' : xR3 = x' := by exact_mod_cast hsame.1
        rwa [hx']
      obtain ⟨xR4, yR4, hnsR4, hR4_eq, hR4_ord, hchain5_4⟩ :=
        twoIsoChainQ_unfold (by decide : 1 ≤ 1) hR3_ord hQ3_eq hroot3 hR3_eq hxR3_ne
      let R₄ := twoIsoPtInt M₃ x₃ hroot3 R₃
      obtain ⟨x₄, hns4', hQ4_eq, hroot4⟩ := int_two_tors_coords (show addOrderOf R₄ = 2 by simpa using hR4_ord)
      have hxy4 := (WeierstrassCurve.Affine.Point.some.injEq ..).mp (hR4_eq.symm.trans hQ4_eq)
      have hx4_eq' : xR4 = x₄ := by exact_mod_cast hxy4.1
      have hy4_eq' : yR4 = 0 := by exact_mod_cast hxy4.2
      subst hx4_eq'; subst hy4_eq'
      have hker3 := ker_eq_of_two_nsmul_eq M₃.hΔ hroot3
        (show (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (xR3 : ℚ) (yR3 : ℚ) hnsR3 : (intCurve M₃.A M₃.B).Point) =
            .some (x₃ : ℚ) 0 hns3 by
          have h2_eq : (2 : ℕ) • R₃ = .some (x₃ : ℚ) 0 hns3 := by
            simpa using hQ3_eq
          rwa [show R₃ = WeierstrassCurve.Affine.Point.some (xR3 : ℚ) (yR3 : ℚ) hnsR3 from hR3_eq] at h2_eq)
      have hQ4_node : D5 1 (xR4 - M₄.r₀) :=
        (twoIsoPtInt_node_step M₃ x₃ hroot3 R₃ hR3_eq hxR3_ne hR4_eq).1 ⟨hQ3_node, hker3.2⟩
      -- Step 4 (`Q₄` at node): `M₅.n = M₄.n / 2 = M.n / 2 < M.n`!
      let M₅ := (M₄.step xR4 hroot4).val
      have h2m5 : M₄.n = 2 * M₅.n := (M₄.step xR4 hroot4).property.2.2.1 hQ4_node
      refine ⟨5, (xR : ℚ), (yR : ℚ), M₅, Or.inr (Or.inr rfl),
        ⟨hnsR, hReq ▸ hR_mem, by rwa [← hReq]⟩, ?_, ?_⟩
      · rw [hchain5_1, hchain5_2, hchain5_3, hchain5_4, Int.cast_zero, twoIsoChainQ_one hroot4]
      · have := M₅.hn; omega

end CoreHilbert
