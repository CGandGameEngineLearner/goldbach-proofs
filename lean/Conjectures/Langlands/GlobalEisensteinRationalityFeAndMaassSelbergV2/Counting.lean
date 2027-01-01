import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Lattices
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/- A uniform scalar count, using one extra digit at each infinite place.
The first two modules in this directory reproduce the verified GLn adelic
finiteness sources, changing only their internal dependency path. -/

namespace GlobalSeries
open AdelicHN IsDedekindDomain HeightOneSpectrum WithZero
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def Box (R S : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
    (n : ℤ) (x : F) : Prop :=
  (∀ p : HeightOneSpectrum R, p.valuation F x ≤ 1) ∧
  (∀ p : HeightOneSpectrum S, p.valuation F x ≤ exp n)

lemma val_diag (p : HeightOneSpectrum S) (x : F) :
    Valued.v (algebraMap F (p.adicCompletion F) x) = p.valuation F x :=
  p.valuedAdicCompletion_eq_valuation' x

lemma degree_bound [Finite (HeightOneSpectrum S)] (w : HeightOneSpectrum S → ℕ)
    {x : F} (hx : x ≠ 0) {n : ℤ} (h : ∀ p : HeightOneSpectrum S, p.valuation F x ≤ exp n) :
    total w x ≤ delta w * n := by
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  rw [total,tsum_fintype,delta,tsum_fintype,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  unfold princ
  rw [val_diag,log_le_iff_le_exp ((p.valuation F).ne_zero_iff.mpr hx)]
  exact h p

lemma box_nonneg [Finite (HeightOneSpectrum S)]
    {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
    (hp : ProductFormula v w F) (hd : 0 < delta w)
    {x : F} {n : ℤ} (hx : x ≠ 0) (h : Box R S n x) : 0 ≤ n := by
  have hb := degree_bound w hx h.2
  have hf : total v x ≤ 0 := by
    apply tsum_nonpos
    intro p
    apply mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
    unfold princ
    rw [val_diag,log_le_iff_le_exp ((p.valuation F).ne_zero_iff.mpr hx),exp_zero]
    exact h.1 p
  exact nonneg_of_mul_nonneg_right (by have := hp x hx; omega : 0 ≤ delta w * n) hd

lemma uniformizer (S F : Type) [CommRing S] [IsDedekindDomain S] [Field F]
    [Algebra S F] [IsFractionRing S F] [Finite (HeightOneSpectrum S)]
    {w : HeightOneSpectrum S → ℕ} (hd : 0 < delta w) :
    ∃ a : S, a ≠ 0 ∧ ∀ p : HeightOneSpectrum S, p.valuation F (algebraMap S F a) = exp (-1) := by
  classical
  choose y hy using fun p : HeightOneSpectrum S =>
    HeightOneSpectrum.valuedAdicCompletion_surjective F p (exp 1)
  let z : FiniteAdeleRing S F := ⟨y,Filter.eventually_cofinite.mpr (Set.toFinite _)⟩
  obtain ⟨b,hb⟩ := finiteApproximation S F z
  have he (p : HeightOneSpectrum S) : p.valuation F b⁻¹ = exp (-1) := by
    have h : Valued.v (algebraMap F (p.adicCompletion F) b) = exp 1 := by
      refine (Valued.v.map_eq_of_sub_lt (x := y p) ?_).trans (hy p)
      rw [Valuation.map_sub_swap,hy]
      exact (hb p).trans_lt (by rw [one_lt_exp_iff]; decide)
    rw [map_inv₀,← val_diag,h,exp_neg]
  obtain ⟨a,ha⟩ := mem_integers_of_valuation_le_one F (x := b⁻¹)
    (fun p : HeightOneSpectrum S => by rw [he,exp_le_one_iff]; decide)
  refine ⟨a,?_,fun p => by rw [ha,he]⟩
  intro hz
  have : IsEmpty (HeightOneSpectrum S) := ⟨fun p => by
    have h := he p
    rw [← ha,hz,map_zero,map_zero] at h
    exact exp_ne_zero h.symm⟩
  simp [delta] at hd

lemma box_encode [Finite (HeightOneSpectrum S)] [Infinite S] {q : ℕ} (hq : 1 < q)
    (hpow : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q ^ m)
    {v : HeightOneSpectrum R → ℕ} (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (n : ℕ) :
    ∃ c : F → Fin (q ^ ((delta (weight (S := S) q)).toNat * (n + 1))),
      ∀ x y, Box R S n x → Box R S n y → c x = c y → x = y := by
  classical
  let w := weight (S := S) q
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  obtain ⟨a,ha,he⟩ := uniformizer S F hd
  let φ := algebraMap S F
  have ha' : φ a ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective S F)).mpr ha
  have hval (p : HeightOneSpectrum S) : p.valuation F (φ a ^ n) = exp (-(n : ℤ)) := by
    rw [map_pow,he,← exp_nsmul,nsmul_eq_mul,mul_neg_one]
  have hcard : Ideal.absNorm (Ideal.span ({a} : Set S)) = q ^ (delta w).toNat := by
    obtain ⟨d,hd'⟩ := hpow (Ideal.span ({a} : Set S)) (by simpa using ha)
    have h := intTotal F hq hpow ha
    have hw : total w (φ a) = -delta w := by
      simp only [total,princ,val_diag,he,log_exp,mul_neg_one,tsum_neg,delta,φ]
    change total w (φ a) = _ at h
    rw [hw,hd',Nat.log_pow hq] at h
    rw [hd',neg_inj.mp h,Int.toNat_natCast]
  let I := Ideal.span ({a^(n+1)} : Set S)
  have hI : Nat.card (S ⧸ I) = q ^ ((delta w).toNat * (n+1)) := by
    rw [← Ideal.absNorm_eq_natCard]
    unfold I
    rw [← Ideal.span_singleton_pow,map_pow,hcard,pow_mul]
  have : Finite (S ⧸ I) := finite_of_powers (R := S) hq hpow _ (pow_ne_zero _ ha)
  let _ := Fintype.ofFinite (S ⧸ I)
  let e := Fintype.equivFinOfCardEq (show Fintype.card (S ⧸ I) = _ by rw [← Nat.card_eq_fintype_card,hI])
  have aux (x : F) : ∃ b : S, Box R S n x → φ b = φ a ^ n * x := by
    by_cases h : Box R S n x
    · obtain ⟨b,hb⟩ := mem_integers_of_valuation_le_one F (x := φ a ^ n * x)
        (fun p : HeightOneSpectrum S => by
          rw [map_mul,hval]
          exact (mul_le_mul_of_nonneg_left (h.2 p) zero_le).trans
            (by rw [← exp_add,neg_add_cancel,exp_zero]))
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun H => (h H).elim⟩
  choose b hb using aux
  refine ⟨fun x => e (Ideal.Quotient.mk I (b x)), fun x y hx hy h => ?_⟩
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (e.injective h))
  have rel := congrArg φ hz
  rw [map_sub,hb x hx,hb y hy,← mul_sub,map_mul,map_pow,pow_succ,mul_assoc] at rel
  have eq := mul_left_cancel₀ (pow_ne_zero n ha') rel
  by_contra hxy
  have hh : Box R S (-1) (x-y) := by
    refine ⟨fun p => (p.valuation F).map_sub_le (hx.1 p) (hy.1 p),fun p => ?_⟩
    rw [eq,map_mul,he]
    exact mul_le_of_le_one_right zero_le (p.valuation_le_one _)
  exact absurd (box_nonneg hp hd (sub_ne_zero.mpr hxy) hh) (by decide)

end
end GlobalSeries
