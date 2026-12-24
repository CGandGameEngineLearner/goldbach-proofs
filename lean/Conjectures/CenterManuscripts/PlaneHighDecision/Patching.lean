import Conjectures.CenterManuscripts.PlaneHighDecision.FinitePlaces
import Conjectures.CenterManuscripts.PlaneHighDecision.Infinity
import Conjectures.CenterManuscripts.PlaneHighDecision.Trace

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable (K : Type*) [Field K] {M : Type*} [Field M] [Algebra K M]

def chart (t : M) : Subring M :=
  Subring.closure (insert t (Set.range (algebraMap K M)))

def regular (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ k : K, algebraMap K M k ∈ V) → t ∈ V → z ∈ V

theorem regular_iff (t z : M) : regular K t z ↔ IsIntegral (chart K t) z := by
  change regular K t z ↔ z ∈ (integralClosure
    (Subring.closure (insert t (Set.range (algebraMap K M)))) M).toSubring
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
  constructor
  · intro h V
    exact h V.val (fun k => V.prop (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
      (V.prop (Set.mem_insert _ _))
  · intro h V hK ht
    refine h ⟨V, ?_⟩
    rintro x (rfl | ⟨k, rfl⟩)
    · exact ht
    · exact hK k

def overlap (t z : M) : Prop :=
  ∃ n : ℕ, regular K t (t ^ n * z) ∧ regular K t⁻¹ ((t ^ n)⁻¹ * z)

variable {K}

theorem cancel_pair (c d : K) :
    ∃ i j : K, (i ≠ 0 ∨ j ≠ 0) ∧ i * c + j * d = 0 := by
  by_cases hc : c = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc]⟩
  · exact ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), by ring⟩

theorem combo_mem {V : ValuationSubring M} (hK : ∀ k : K, algebraMap K M k ∈ V)
    (i j : K) {a b : M} (ha : a ∈ V) (hb : b ∈ V) : i • a + j • b ∈ V := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact V.add_mem _ _ (V.mul_mem _ _ (hK _) ha) (V.mul_mem _ _ (hK _) hb)

namespace CubicData

variable (C : CubicData K M)

abbrev integers := integralClosure (chart K C.u) M

def finiteAt (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ k : K, algebraMap K M k ∈ V) → C.u ∈ V → t ∈ V → z ∈ V

theorem global_poly (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
    (hu : C.u ∈ V) (p : K[X]) : aeval C.u p ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact V.mul_mem _ _ (hK a) (V.toSubring.pow_mem hu n)

theorem global_w (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
    (hu : C.u ∈ V) : C.w ∈ V := by
  have hw := C.global_poly V hK hu C.f
  rw [← C.eqn, ← V.valuation_le_one_iff, map_pow] at hw
  rw [← V.valuation_le_one_iff]
  exact le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) zero_le (by simpa using hw)

section Local

variable [IsDedekindDomain C.integers] [IsFractionRing C.integers M]

theorem finite_split (hA : ¬IsField C.integers) {t z : M} (ht : t ≠ 0)
    (hz : overlap K t z) :
    ∃ a b : M, C.finiteAt t a ∧ C.finiteAt t⁻¹ b ∧ z = a + b := by
  obtain ⟨n, h₀, h₁⟩ := hz
  have hsub (k : K) : algebraMap K M k ∈ C.integers :=
    (regular_iff K _ _).mp fun _ hK _ => hK k
  have lift (s w : M) (hw : regular K s w) : finiteRegular C.integers s w :=
    fun V hV hs => hw V (fun k => hV ⟨_, hsub k⟩) hs
  have lower (s w : M) (hw : finiteRegular C.integers s w) : C.finiteAt s w :=
    fun V hK hu hs => hw V (fun a => (regular_iff K _ _).mpr a.prop V hK hu) hs
  obtain ⟨a, b, ha, hb, he⟩ := split_finite C.integers hA ht n (lift _ _ h₀) (lift _ _ h₁)
  exact ⟨a, b, lower _ _ ha, lower _ _ hb, he⟩

end Local

theorem patch_one {x y z : M}
    (hs : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ z = a + b) :
    ∃ (a b : M) (c : K), z = a + b ∧ C.finiteAt x a ∧ C.finiteAt y b ∧
      ∀ V, C.overInfinity V → a - c • (C.w / C.u) ∈ V := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hs
  obtain ⟨p, q, c, r, he, hr⟩ := C.remove_poles a
  let m := aeval C.u p + aeval C.u q * C.w
  have hm (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
      (hu : C.u ∈ V) : m ∈ V :=
    V.add_mem _ _ (C.global_poly V hK hu p)
      (V.mul_mem _ _ (C.global_poly V hK hu q) (C.global_w V hK hu))
  refine ⟨a - m, b + m, c, by ring, ?_, ?_, ?_⟩
  · intro V hK hu hx
    exact V.toSubring.sub_mem (ha V hK hu hx) (hm V hK hu)
  · intro V hK hu hy
    exact V.add_mem _ _ (hb V hK hu hy) (hm V hK hu)
  · intro V hv
    change a = m + c • (C.w / C.u) + r at he
    rw [he, show m + c • (C.w / C.u) + r - m - c • (C.w / C.u) = r by abel]
    exact hr V hv

theorem patch_pair {x y z w : M}
    (hz : ∀ V, C.overInfinity V → y ∈ V → z ∈ V)
    (hw : ∀ V, C.overInfinity V → y ∈ V → w ∈ V)
    (hs : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ z = a + b)
    (ht : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ w = a + b) :
    ∃ i j : K, (i ≠ 0 ∨ j ≠ 0) ∧
      decomposes (chart K x) (chart K y) (i • z + j • w) := by
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := C.patch_one hs
  obtain ⟨f, g, d, he', hf, hg, hd⟩ := C.patch_one ht
  obtain ⟨i, j, hij, hcd⟩ := cancel_pair c d
  have hinf (V : ValuationSubring M) (hv : C.overInfinity V) :
      i • a + j • f ∈ V := by
    have hr := combo_mem hv.1 i j (hc V hv) (hd V hv)
    rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm,
      ← add_smul, hcd, zero_smul, sub_zero] at hr
    exact hr
  refine ⟨i, j, hij, i • a + j • f, i • b + j • g, (regular_iff K _ _).mp ?_,
    (regular_iff K _ _).mp ?_, ?_⟩
  · intro V hK hx
    by_cases hu : C.u ∈ V
    · exact combo_mem hK i j (ha V hK hu hx) (hf V hK hu hx)
    · exact hinf V ⟨hK, hu⟩
  · intro V hK hy
    by_cases hu : C.u ∈ V
    · exact combo_mem hK i j (hb V hK hu hy) (hg V hK hu hy)
    · have hv : C.overInfinity V := ⟨hK, hu⟩
      have hr := combo_mem hK i j (hz V hv hy) (hw V hv hy)
      rw [he, he', smul_add, smul_add, add_add_add_comm] at hr
      have hh := V.toSubring.sub_mem hr (hinf V hv)
      rw [add_sub_cancel_left] at hh
      exact hh
  · rw [he, he', smul_add, smul_add, add_add_add_comm]

theorem unit_regular {t z : M} (hz : overlap K t z) (V : ValuationSubring M)
    (hK : ∀ k : K, algebraMap K M k ∈ V) (ht : t ∈ V) (hi : t⁻¹ ∈ V) (hne : t ≠ 0) :
    z ∈ V := by
  obtain ⟨n, h, _⟩ := hz
  have hh := V.mul_mem _ _ (V.toSubring.pow_mem hi n) (h V hK ht)
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hne)] at hh
  exact hh

variable [IsDedekindDomain C.integers] [IsFractionRing C.integers M]

theorem no_pair (hA : ¬IsField C.integers) {t z w : M} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w := by
  intro h
  have hs := C.finite_split hA ht hz
  have hr := C.finite_split hA ht hw
  rcases C.uniform_side t with hu | hu
  · obtain ⟨i, j, hij, hd⟩ := C.patch_pair
      (fun V hv hy => unit_regular hz V hv.1 (hu V hv) hy ht)
      (fun V hv hy => unit_regular hw V hv.1 (hu V hv) hy ht) hs hr
    exact hij.elim (fun hi => hi (h i j hd).1) (fun hj => hj (h i j hd).2)
  · have swap (v : M) (hh : ∃ a b : M, C.finiteAt t a ∧ C.finiteAt t⁻¹ b ∧ v = a + b) :
        ∃ a b : M, C.finiteAt t⁻¹ a ∧ C.finiteAt t b ∧ v = a + b := by
      obtain ⟨a, b, ha, hb, he⟩ := hh
      exact ⟨b, a, hb, ha, he.trans (add_comm _ _)⟩
    obtain ⟨i, j, hij, a, b, ha, hb, he⟩ := C.patch_pair
      (fun V hv hy => unit_regular hz V hv.1 hy (hu V hv) ht)
      (fun V hv hy => unit_regular hw V hv.1 hy (hu V hv) ht) (swap _ hs) (swap _ hr)
    have hh := h i j ⟨b, a, hb, ha, he.trans (add_comm _ _)⟩
    exact hij.elim (fun hi => hi hh.1) (fun hj => hj hh.2)

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux
