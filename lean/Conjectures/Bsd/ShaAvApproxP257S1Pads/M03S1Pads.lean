import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M02S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Weak ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
section

lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl

abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma FinPlace.nontriv (v : FinPlace K) : v.av.IsNontrivial := by
  have h : v.av v.1.val < 1 := by simpa [av, Place.fin_abs] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩

lemma FinPlace.prime_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.1 = w.1 := by
  have h : w.av v.1.val < 1 := h.lt_one_iff.mp (by simp [av, Place.fin_abs, cp_p_lt])
  rw [av, Place.fin_abs, map_natCast, cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)


lemma FinPlace.av_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.av = w.av := by
  have h' := prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [av, Place.fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x

lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, v.val.av = w.val.av → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, v.val.av (x - b v) < r v := by
  let f (v : s) := v.val.av
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩; exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he; exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h

end

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _

lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩

omit [NumberField K] in
lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : v.av z ≤ 1 := by simp [av, Place.fin_abs, cp_norm_int_le_one]

omit [NumberField K] in
lemma FinPlace.ultra (v : FinPlace K) (x y : K) : v.av (x + y) ≤ max (v.av x) (v.av y) := by
  simp only [av, Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

open Topology

lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → v.av (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s, v.av (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h : v.av (finRad s) < 1 := by
    rw [FinPlace.av, Place.fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)

lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩

lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, v.av x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)

/-- Clear denominators outside s with arbitrary precision on s. -/
lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → v.av (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → v.av (z * x) ≤ 1) := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩ : IsCoprime (finRad s^(n+1)) (finRad t^m) := h.pow
  refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s^n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)

lemma clear_p (x : K) (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z : ℤ, ‖(z : Cp p)‖ = 1 ∧ IsIntegral ℤ (z * x) := by
  obtain ⟨z,hz,_,hh⟩ := clear_outside {p} x (fun _ => 1) (by simp)
  have hu := hz p (by simp)
  refine ⟨z,hu,integral_of_fin fun q w => ?_⟩
  by_cases h : q = p
  · subst q; simpa [norm_mul, hu] using hx w
  · exact hh ⟨q,w⟩ (by simpa)


lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → v.av (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → v.av x ≤ 1 := by
  obtain ⟨x,hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z,_,h,hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))

lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, v.av (x - b v) ≤ r v := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p,v⟩

lemma weak_int (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, ‖v (b v)‖ ≤ 1) (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x - v (b v)‖ < r v := by
  classical
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x,hx,hx'⟩ := weak_finite {p} t (by
    rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [FinPlace.av, Place.fin_abs, t, s] using hx ⟨p,v⟩ (by simp)
  refine ⟨⟨x,integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_,w⟩ (by simpa)

lemma weak_single (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K, (∀ w : FinEmb K p, padAV w = padAV v → ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v → ‖w y‖ < r w := by
  classical
  obtain ⟨y,hy⟩ := weak_int (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h
        change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, (by intros w h; simpa [h] using hy w), by intros w h; simpa [h] using hy w⟩

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Green.Embeddings ====
section
/-!
# Expectation over embeddings and restriction
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Module Filter

open scoped BigOperators

variable {K L A : Type*} [Field K] [Field L]

def restrictPlace (i : K →+* L) : Place L → Place K
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1,v.2.comp i⟩

variable [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]

omit [CharZero A] in
lemma card_embeddings_over [Algebra K L] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = finrank K L := by
  let := g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun v := { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun v := ⟨v, RingHom.ext v.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

lemma expect_embeddings_restrict (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v, f v := by
  classical
  let := i.toAlgebra
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have : 0 < finrank K L := finrank_pos
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]

variable {f : Place K → ℝ}

lemma cofinite_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∀ᶠ v in cofinite, f (restrictPlace i v) = 0 := by
  rw [cofinite_place, cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v => hp (v.comp i)

lemma psum_expect (s : Finset Nat.Primes)
    (hf : ∀ p ∉ s, ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = (𝔼 v, f (.arch v)) + ∑ p ∈ s, 𝔼 v, f (.fin ⟨p,v⟩) := by
  rw [psum_finite s hf]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    id (add_div), Finset.sum_div]

lemma psum_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum (fun v => f (restrictPlace i v)) = psum f := by
  rw [cofinite_place,cofinite_finPlace,eventually_cofinite] at hf
  have h : ∀ p ∉ hf.toFinset, ∀ v, f (.fin ⟨p,v⟩) = 0 := by simp
  rw [psum_expect hf.toFinset (fun p hp v => h p hp (v.comp i)), psum_expect _ h]
  exact congrArg₂ (·+·) (expect_embeddings_restrict i fun v => f (.arch v))
    (Finset.sum_congr rfl fun p _ => expect_embeddings_restrict i fun v => f (.fin ⟨p,v⟩))

end OAI.NumberTheory.ShaFiniteness
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Axis ====
section
/-! # Cyclotomic actions -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section exponent
variable {M : Type*} [Monoid M] {x : M} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma root_nat (hx : x ^ n = 1) (i : ℕ) : x ^ (i : ZMod n).val = x ^ i := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]

lemma root_add (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  simpa using (root_nat hx (a.val+b.val)).trans (pow_add ..)

lemma root_mul (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a*b).val = (x ^ a.val) ^ b.val := by
  simpa using (root_nat hx (a.val*b.val)).trans (pow_mul ..)

omit [NeZero n] in
lemma root_cast (hx : x ^ n = 1) {m : ℕ} [NeZero m] (d : n ∣ m) (b : ZMod m) :
    x ^ (ZMod.castHom d (ZMod n) b).val = x ^ b.val := by
  convert root_nat hx b.val using 3
  simp

end exponent

lemma root_injective {M : Type*} [CommMonoid M] {x : M} {n : ℕ} [NeZero n]
    (hx : IsPrimitiveRoot x n) : Injective (fun a : ZMod n => x ^ a.val) :=
  fun _ _ h => ZMod.val_injective n (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma root_neg {M : Type*} [GroupWithZero M] {x : M} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← root_add hx]; simp)

lemma root_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) : x ^ (1 : ZMod n).val = x := by simpa using root_nat hx 1

lemma zeta_conj (n : ℕ) : conjInf (zeta n) = (zeta n)⁻¹ := by
  apply arch.injective
  rw [arch_conjInf, map_inv₀, arch_zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [neg_div, map_ofNat]

lemma cycl_ext (g : GQ) (c : ℤ_[p])
    (h : ∀ n : ℕ, g (zeta ((p : ℕ)^n)) = zeta ((p : ℕ)^n) ^ (PadicInt.toZModPow n c).val) :
    (cycl p g : ℤ_[p]) = c := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have hz := primitive_zeta (pow_ne_zero n p.2.ne_zero)
  exact root_injective hz ((cycl_pow p g hz.pow_eq_one).symm.trans (h n))

lemma cycl_conjInf : cycl p conjInf = -1 := by
  refine Units.ext (cycl_ext p _ (-1) fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [zeta_conj, map_neg, map_one, root_neg hz, root_one hz]

lemma cycl₁_conjInf : cycl₁ p conjInf = -1 := by
  ext
  rw [cycl₁_val, cycl_conjInf]
  simp

lemma cast_toZModPow_one (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self _ (by decide : (1:ℕ) ≠ 0)) (ZMod p) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_of_discreteTopology).comp (continuous_toZModPow _)) continuous_toZMod) ?_
  intro n
  simp

lemma cycl₁_pow (g : GQ) {x : QB} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p g : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow p g (by simpa using hx)

lemma via_primitive (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective

lemma via_contains {n : ℕ} (hn : n ≠ 0) (x : QL p) (hx : x ^ n = 1) :
    ∃ y, via p y = x := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (via_primitive p hn).eq_pow_of_pow_eq_one hx
  exact ⟨zeta n ^ i, by rw [map_pow, hi]⟩

lemma cycl_pow_loc (q : Nat.Primes) (g : GLoc q) {n : ℕ} {x : QL q} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p (loc q g) : ℤ_[p])).val := by
  obtain ⟨x, rfl⟩ := via_contains q (pow_ne_zero n p.2.ne_zero) x hx
  rw [← via_loc, ← map_pow]
  exact congrArg _ (cycl_pow p _ ((via q).injective (by rw [map_pow, hx, map_one])))

lemma cycl₁_pow_loc (q : Nat.Primes) (g : GLoc q) {x : QL q} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p (loc q g) : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow_loc p q g (by simpa using hx)
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Seal ====
section
/-! # Integers and residue -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

private def ice : ValuationSubring (QL p) :=
  { carrier := {x | ‖x‖ ≤ 1}, zero_mem' := by simp, add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy), neg_mem' := by simp, one_mem' := by simp,
    mul_mem' := fun hx hy => by rw [Set.mem_ofPred_eq, norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy,
    mem_or_inv_mem' := fun x => by change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1; exact (le_total _ _).imp_right fun h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h }

/-- Integers in QL. -/
def OL : Type := ice p

instance : NormedCommRing (OL p) := inferInstanceAs (NormedCommRing (ice p).toSubring)
instance : IsDomain (OL p) := inferInstanceAs (IsDomain (ice p))
instance : ValuationRing (OL p) := inferInstanceAs (ValuationRing (ice p))
instance : Algebra (OL p) (QL p) := inferInstanceAs (Algebra (ice p) (QL p))
instance : IsFractionRing (OL p) (QL p) := inferInstanceAs (IsFractionRing (ice p) (QL p))
instance : Coe (OL p) (QL p) := ⟨algebraMap (OL p) (QL p)⟩

lemma norm_ratQL (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

lemma norm_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], norm_ratQL]
  rfl

lemma bound_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1 := by
  rw [norm_intQL]
  apply PadicInt.norm_le_one

lemma norm_p : ‖((p : ℕ) : QL p)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL, Padic.norm_p]

lemma norm_p_lt_one : ‖((p : ℕ) : QL p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL]
  exact Padic.norm_p_lt_one

instance : NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _ => by rw [Algebra.smul_def, norm_mul, norm_intQL]⟩

instance : Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra

instance : IsScalarTower ℤ_[p] (OL p) (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

namespace OL
variable {p}

def mk (x : QL p) (h : ‖x‖ ≤ 1) : OL p := ⟨x,h⟩

lemma coe_mk (x : QL p) (h : ‖x‖ ≤ 1) : (mk x h : QL p) = x := by rfl

lemma coe_injective : Function.Injective ((↑) : OL p → QL p) := Subtype.val_injective

lemma ext {x y : OL p} : (x : QL p) = y → x = y := fun h => coe_injective h

lemma norm_coe (x : OL p) : ‖(x : QL p)‖ = ‖x‖ := by rfl

lemma bound (x : OL p) : ‖(x : QL p)‖ ≤ 1 := x.2

lemma norm_le_one (x : OL p) : ‖x‖ ≤ 1 := x.2

lemma coe_int (x : ℤ_[p]) :
    (algebraMap _ (OL p) x : QL p) = algebraMap ℤ_[p] (QL p) x := by rfl

instance : CharZero (OL p) := by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h

instance : IsUltrametricDist (OL p) := inferInstanceAs (IsUltrametricDist (ice p))

instance : NormMulClass (OL p) :=
  ⟨fun x y => norm_mul (x : QL p) y⟩

instance : NormSMulClass ℤ_[p] (OL p) := ⟨fun a x => by
  rw [Algebra.smul_def, norm_mul, ← norm_coe (algebraMap _ _ a), coe_int, norm_intQL]⟩

instance : NormSMulClass (OL p) (QL p) :=
  ⟨fun a x => norm_mul (a : QL p) x⟩

lemma isometry_coe : Isometry ((↑) : OL p → QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe

lemma dvd_iff {x y : OL p} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx := eq_or_ne x 0
  · simp_all
  have hx' : (x : QL p) ≠ 0 := (map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y : QL p) / x) ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_coe, norm_coe]
    exact h
  · apply OL.ext
    rw [map_mul, coe_mk, mul_div_cancel₀ _ hx']

instance : NormOneClass (OL p) := NormMulClass.toNormOneClass

lemma isUnit_iff {x : OL p} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one, x.norm_le_one.ge_iff_eq]

end OL

open IsLocalRing

/-- Residue field. -/
def kL : Type := ResidueField (OL p)

instance : Field (kL p) := inferInstanceAs (Field (ResidueField (OL p)))
instance : TopologicalSpace (kL p) := ⊥
instance : DiscreteTopology (kL p) := ⟨rfl⟩

instance : Algebra (OL p) (kL p) := (residue (OL p)).toAlgebra

abbrev red : OL p →+* kL p := algebraMap (OL p) (kL p)

lemma red_surjective : Surjective (red p) := residue_surjective

lemma red_zero_iff {x : OL p} : red p x = 0 ↔ ‖x‖ < 1 := by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x ↔ _
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm

lemma red_eq_iff {x y : OL p} : red p x = red p y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

instance : CharP (kL p) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p), red_zero_iff, ← OL.norm_coe, map_natCast]
  exact norm_p_lt_one p

instance : Algebra (ZMod p) (kL p) := ZMod.algebra _ _

lemma locally_red : IsLocallyConstant (red p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]

lemma continuous_red : Continuous (red p) := (locally_red p).continuous

lemma red_int (x : ℤ_[p]) :
    red p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp

instance : ContinuousSMul (OL p) (kL p) := continuousSMul_of_algebraMap _ _ (continuous_red p)

/-- Reduction (zero on nonintegers). -/
def small (x : QL p) : kL p := if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0

lemma small_coe (x : OL p) : small p x = red p x := by
  simp only [small, dite_eq_left x.bound]
  rfl

lemma small_of_bound {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = red p (OL.mk x hx) :=
  dite_eq_left hx

lemma small_out {x : QL p} (hx : ¬‖x‖ ≤ 1) : small p x = 0 := dite_eq_right hx

lemma small_zero_iff {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = 0 ↔ ‖x‖ < 1 := by
  rw [small_of_bound p hx, red_zero_iff]
  rfl

lemma small_ne_zero {x : QL p} : small p x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne, small_zero_iff p hx, not_lt, hx.ge_iff_eq]
  · simp [small_out p hx, (lt_of_not_ge hx).ne']

lemma small_eq_iff {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x = small p y ↔ ‖x - y‖ < 1 := by
  rw [small_of_bound p hx, small_of_bound p hy, red_eq_iff]
  rfl

lemma small_int (x : ℤ_[p]) :
    small p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  rw [← OL.coe_int, small_coe, red_int]

lemma small_zero : small p 0 = 0 := by simpa using small_int p 0
lemma small_one : small p 1 = 1 := by simpa using small_int p 1
lemma small_natCast (n : ℕ) : small p n = n := by simpa using small_int p n
lemma small_intCast (n : ℤ) : small p n = n := by simpa using small_int p n

lemma small_add {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y) = small p x + small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add, small_coe, small_coe, small_coe, map_add]

lemma small_sub {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y) = small p x - small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub, small_coe, small_coe, small_coe, map_sub]

lemma small_mul {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y) = small p x * small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul, small_coe, small_coe, small_coe, map_mul]

lemma small_neg (x : QL p) : small p (-x) = -small p x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa [small_zero] using small_sub p (by simp : ‖(0 : QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx), small_out p hx, neg_zero]

lemma small_pow (x : QL p) (n : ℕ) : small p (x^n) = small p x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow, small_coe, small_coe, map_pow]
  obtain rfl | hn := eq_or_ne n 0
  · simp [small_one]
  have : 1 < ‖x^n‖ := by rw [norm_pow]; exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge, small_out p hx, zero_pow hn]

lemma small_inv (x : QL p) : small p x⁻¹ = (small p x)⁻¹ := by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le, inv_mul_cancel₀, small_one]
    intro h; simp [h] at hx
  have h (x : QL p) : ‖x‖ ≠ 1 → small p x = 0 := by simpa using (small_ne_zero p (x := x)).not.mpr
  rw [h _ hx, h _ (by simpa using hx), inv_zero]

lemma small_of_close {x y : QL p} (h : ‖x - y‖ < 1) : small p x = small p y := by
  have trans (x y : QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy), small_out p hy]

lemma locally_small : IsLocallyConstant (small p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])

instance : IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))

lemma OL.norm_int (x : ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x

instance : IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x := by rw [OL.isUnit_iff, OL.norm_int, PadicInt.isUnit_iff]; exact id

open Polynomial

instance : IsIntegrallyClosed (OL p) := inferInstanceAs (IsIntegrallyClosed (ice p))

lemma integral_iff (x : QL p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have : IsIntegral (OL p) x := h.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have h := (spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x ≤ 1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, he, _, hf⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨f, hf, ?_⟩
  change aeval x f = 0
  rw [← aeval_map_algebraMap ℚ_[p], he, minpoly.aeval]

instance : Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x => (isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩

instance : IsAlgClosed (kL p) := by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl : f ∈ lifts (red p) := (lifts_iff_coeff_lifts _).mpr fun _ => red_surjective p _
  obtain ⟨g, he, hd, hg⟩ := lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := QL p) OL.coe_injective g
    (by rw [hd]; exact hir.degree_pos.ne')
  have hint : IsIntegral (OL p) x := ⟨g, hg, hx⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0 : g.eval x = 0 := by simpa using hx
  exact ⟨red p x, by rw [← he, eval_map, eval₂_at_apply, hx0, map_zero]⟩

instance : IsAlgClosure (ZMod p) (kL p) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x => (red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge ====
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North
open scoped Topology

/-! Embeddings of number fields in the algebraic closure, and
specification for the orbit labels at primes. -/

def Emb (K : Type) [Field K] := K →+* QB

namespace Emb

variable {K L M : Type} [Field K] [Field L] [Field M]

instance : FunLike (Emb K) K QB := inferInstanceAs (FunLike (K →+* QB) K QB)
instance : RingHomClass (Emb K) K QB := inferInstanceAs (RingHomClass (K →+* QB) K QB)

/-- As a ring hom. -/
def hom (a : Emb K) : K →+* QB := a

lemma hom_apply (a : Emb K) (x : K) : a.hom x = a x := rfl
lemma injective (a : Emb K) : Function.Injective a := a.hom.injective

lemma ext {a b : Emb K} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

def comp (a : Emb L) (f : K →+* L) : Emb K := a.hom.comp f

lemma comp_apply (a : Emb L) (f : K →+* L) (x : K) : a.comp f x = a (f x) := rfl

instance : MulAction GQ (Emb K) where
  smul g a := g.toAlgHom.toRingHom.comp a.hom
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

lemma smul_apply (g : GQ) (a : Emb K) (x : K) : (g • a) x = g (a x) := rfl

lemma smul_comp (g : GQ) (a : Emb L) (f : K →+* L) :
    (g • a).comp f = g • a.comp f := rfl

def alg [CharZero K] : Emb K ≃ (K →ₐ[ℚ] QB) := RingHom.equivRatAlgHom K QB
lemma alg_apply [CharZero K] (a : Emb K) (x : K) : alg a x = a x := rfl

variable [NumberField K]

instance : Fintype (Emb K) := Fintype.ofEquiv _ alg.symm

lemma card (K : Type) [Field K] [NumberField K] :
    Fintype.card (Emb K) = Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)

instance : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)

lemma trans (a b : Emb K) : ∃ g : GQ, g • a = b := by
  let := a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩

lemma extend [NumberField L] (a : Emb K) (f : K →+* L) : ∃ b : Emb L, b.comp f = a := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Emb L))
  obtain ⟨g,h⟩ := trans (b.comp f) a
  exact ⟨g • b,h⟩

lemma generator (K : Type) [Field K] [NumberField K] :
    ∃ x : K, Function.Injective (fun a : Emb K ↦ a x) := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  exact ⟨x,fun {a b} e ↦ alg.injective
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ QB
      (fun _ ↦ IsAlgClosed.splits _) x (alg a)).mp h (alg b) e)⟩

lemma eventually_smul (a : Emb K) (g : GQ) : ∀ᶠ h in 𝓝 g, h • a = g • a := by
  obtain ⟨x,h⟩ := generator K
  exact (eventually_eval ℚ g (a x)).mono (fun _ e ↦ h e)

end Emb

structure IsPlaceMap {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : Emb K → V K) : Prop where
  prime : ∀ a, (v a).p = p
  norm_pow : ∀ a : Emb K, ∀ x : K, x ≠ 0 →
    ‖via p (a x)‖ ^ (v a).e = (p.val : ℝ) ^ (-(v a).ord x)
  fiber : ∀ a b, v a = v b ↔ ∃ g : GLoc p, loc p g • a = b
  count : ∀ w : V K, w.p = p → Set.ncard {a | v a = w} = w.e * w.f
  inertia_count : ∀ a, Set.ncard {b | ∃ g ∈ inertia p, loc p g • a = b} = (v a).e

class NFBridge : Prop where
  places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Emb K → V K, IsPlaceMap p v
  approx {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (a : Emb K)
    (y : QL p) : (∀ g : GLoc p, loc p g • a = a → g y = y) →
    ∀ ε : ℝ, 0 < ε → ∃ x : K, ‖via p (a x) - y‖ < ε
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Twist.Fixer ====
section
/-!
# Galois correspondence for open subgroups in the ambient-field convention
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Module

section
variable {G X : Type*} [Group G]

lemma index_of_surjective (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩ := hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

end



variable {K L : Amb} {g h : AutC}

lemma mem_fixer : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma fixer_bot : fixer ⊥ = ⊤ :=
  top_unique fun _ _ => fixes_bot _

lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

/-- Restriction to a subfield. -/
def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]

open Cardinal in
theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    have := countable_alg K
    obtain ⟨g,hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

instance (K : Amb) [NumberField K] : (fixer K).FiniteIndex :=
  ⟨by rw [index_fixer]; exact finrank_pos.ne'⟩

open Polynomial

/-- Monic polynomial with given simple roots. -/
def rootsPoly (S : Finset ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C x)

lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC}
    (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => ?_)
  simp

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg

lemma invariants_le {H : Subgroup AutC} (h : fixer K ≤ H) : invariants H ≤ K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))

/-- Recovery of an open subgroup. -/
lemma fixer_invariants (H : Subgroup AutC) (K : Amb) [NumberField K]
    (h : fixer K ≤ H) : fixer (invariants H) = H := by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    have := countable_alg K
    obtain ⟨e,h⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩

end OAI.NumberTheory.ShaFiniteness
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
