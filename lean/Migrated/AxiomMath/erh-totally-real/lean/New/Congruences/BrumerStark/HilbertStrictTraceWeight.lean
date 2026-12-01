import New.Congruences.BrumerStark.HilbertSplitFrobeniusWeight
import New.Congruences.BrumerStark.HilbertStrictHeckeTrace

/-! # A strict spherical trace excludes a nonzero parallel diagonal weight -/

noncomputable section
open New NumberField Matrix New.BrumerStark Polynomial
open scoped Classical NumberField

namespace ERH.DKRibet

private theorem zero_weight_of_positive_ratio {q : ℕ} (hq : 1 < q) {k : ℕ} (hk : 0 < k)
    (b : ℤ) {x y : ℂ} (hy : y ≠ 0) (hr : x/y = (q : ℂ)^b)
    (hprod : ‖x*y‖ = (q : ℝ)^(k-1))
    (htrace : (q : ℝ) * ((q : ℝ)⁻¹)^((k : ℝ)/2) * ‖x+y‖ < q+1) : b = 0 := by
  let Q : ℝ := q
  have hQ : 1 < Q := by dsimp only [Q]; exact_mod_cast hq
  have hpos := zero_lt_one.trans hQ
  let r := Q^b
  have hrpos : 0 < r := zpow_pos hpos _
  have hx : x = (r : ℂ)*y := by
    apply (div_eq_iff hy).mp
    simpa only [r,Q,Complex.ofReal_zpow,Complex.ofReal_natCast] using hr
  have prod : r * ‖y‖^2 = Q^(k-1) := by
    rw [hx, norm_mul, norm_mul, Complex.norm_of_nonneg hrpos.le, mul_assoc, ← sq] at hprod
    exact hprod
  have hsum : ‖x+y‖ = (r+1)*‖y‖ := by
    rw [hx, ← add_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
  let s := (Q⁻¹)^((k : ℝ)/2)
  have hs : 0 < s := Real.rpow_pos_of_pos (inv_pos.mpr hpos) _
  have hs2 : s^2 * Q^k = 1 := by
    have h : s ^ 2 = (Q^k)⁻¹ := by
      rw [show s = (Q^((k : ℝ)/2))⁻¹ from Real.inv_rpow hpos.le _,inv_pow,
        ← Real.rpow_two, ← Real.rpow_mul hpos.le, show (k/2 : ℝ)*2 = k by ring,Real.rpow_natCast]
    rw [h,inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')]
  have hpow : Q^(k-1)*Q = Q^k := by rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos hk]
  change Q * s * ‖x+y‖ < Q+1 at htrace
  rw [hsum] at htrace
  have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ Q*s*((r+1)*‖y‖)) htrace
  have heq : (Q*s*((r+1)*‖y‖))^2 * r = Q*(r+1)^2 := by
    calc
      _ = Q*(r+1)^2 * (s^2 * ((r * ‖y‖^2)*Q)) := by ring
      _ = _ := by rw [prod,hpow,hs2,mul_one]
  have hlt : Q*(r+1)^2 < (Q+1)^2*r := by
    rw [← heq]
    exact mul_lt_mul_of_pos_right (by simpa only [sq] using hsq) hrpos
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hn | hn
  · have hsmall : r ≤ Q⁻¹ := by simpa only [_root_.zpow_neg_one] using (zpow_le_zpow_right₀ hQ.le (show b ≤ -1 by omega))
    have hqr : r * Q ≤ 1 := (le_div_iff₀ hpos).mp (by simpa only [one_div] using hsmall)
    have hrq : r ≤ Q := hsmall.trans ((inv_le_one_of_one_le₀ hQ.le).trans hQ.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr hqr),hlt]
  · have hbig : Q ≤ r := by simpa only [zpow_one] using (zpow_le_zpow_right₀ hQ.le (show 1 ≤ b by omega))
    have hqr : 1 ≤ Q*r := one_le_mul_of_one_le_of_one_le hQ.le (hQ.le.trans hbig)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr hqr),hlt]

/-- The square of a split diagonal ratio is realized by a Hecke character.
The strict trace of the actual form forces that ratio to have finite order. -/
theorem finite_order_hilbert_diagonal_ratio_of_strict_trace_on
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (ι : PadicAlgCl p →+* ℂ)
    (c d : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hc : Continuous c) (hd : Continuous d)
    (θ : AlgHeckeChar F) (evenWeight : ∀ σ, Even (θ.infinityType σ)) (S : Finset (FinPlace F))
    (T : Set (FinPlace F)) (dense : HilbertFrobeniusNearOne T)
    (matchFrob : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ι ((c/d) g : PadicAlgCl p)^2 = (θ.character (locIdele v (uniformizer v)) : ℂ))
    (good : ∀ v ∉ S, v ∈ T → ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ‖ι (c g : PadicAlgCl p) * ι (d g : PadicAlgCl p)‖ = (v.q : ℝ)^(k-1) ∧
      (v.q : ℝ) * ((v.q : ℝ)⁻¹)^((k : ℝ)/2) * ‖ι (c g : PadicAlgCl p) + ι (d g : PadicAlgCl p)‖ < v.q+1) :
    IsOfFinOrder (c/d) := by
  obtain ⟨b,v,hb,hv,ht,A,g,hA,hg,hr⟩ := hilbert_exists_positive_ratio_frobenius_on ι _ (hc.div' hd) θ evenWeight S T dense matchFrob
  have hgood := good v hv ht A hA g hg
  rw [MonoidHom.div_apply, Units.val_div_eq_div_val, map_div₀] at hr
  have hz := zero_weight_of_positive_ratio v.one_lt_q hk b ((_root_.map_ne_zero _).mpr (d g).ne_zero) hr hgood.1 hgood.2
  have wt (σ) : θ.infinityType σ = 0 := by simp [hb,hz]
  apply finite_order_of_hilbert_frobenius_ratio ι _ (hc.div' hd) θ evenWeight S matchFrob
  intro w hw B hB t hf
  have h := hilbert_character_norm θ wt (locIdele w (uniformizer w)) (RingHom.id ℂ)
  rw [RingHom.id_apply,zpow_zero,← matchFrob w hw B hB t hf, norm_pow] at h
  have hone := (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp (h.trans (one_pow _).symm)
  have hq : (1 : ℝ) < w.q := by exact_mod_cast w.one_lt_q
  rw [hone]
  exact ⟨inv_lt_one_of_one_lt₀ hq,hq⟩

/-- The square of a split diagonal ratio is realized by a Hecke character.
The strict trace of the actual form forces that ratio to have finite order. -/
theorem finite_order_hilbert_diagonal_ratio_of_strict_trace
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (ι : PadicAlgCl p →+* ℂ)
    (c d : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hc : Continuous c) (hd : Continuous d)
    (θ : AlgHeckeChar F) (evenWeight : ∀ σ, Even (θ.infinityType σ)) (S : Finset (FinPlace F))
    (matchFrob : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ι ((c/d) g : PadicAlgCl p)^2 = (θ.character (locIdele v (uniformizer v)) : ℂ))
    (good : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ‖ι (c g : PadicAlgCl p) * ι (d g : PadicAlgCl p)‖ = (v.q : ℝ)^(k-1) ∧
      (v.q : ℝ) * ((v.q : ℝ)⁻¹)^((k : ℝ)/2) * ‖ι (c g : PadicAlgCl p) + ι (d g : PadicAlgCl p)‖ < v.q+1) :
    IsOfFinOrder (c/d) := by
  exact finite_order_hilbert_diagonal_ratio_of_strict_trace_on hk ι c d hc hd θ evenWeight S
    Set.univ hilbertFrobeniusNearOne_univ matchFrob (fun v hv _ ↦ good v hv)

end ERH.DKRibet
