import Conjectures.Goldbach.SurplusAffineHingeMove.HEscapeBounds
import Conjectures.Goldbach.SurplusAffineHingeMove.HBigSquare
namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical

private lemma exceptional_count (hinv : InvInput) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ N →
      (((Icc 1 ⌊M⌋₊).filter (exc N δ)).card:ℝ) ≤ K*M/(Real.log N)^12 := by
  obtain ⟨K,hk,hK⟩ := tilt_moment hinv
  refine ⟨1+K,by positivity,?_⟩
  filter_upwards [logEscapes δ hd] with N hn
  obtain ⟨hn,hl,h1,h2⟩ := hn
  have hl1 : 1 ≤ Real.log N := by linarith
  have hl0 := zero_lt_one.trans_le hl1
  intro M hm hmn
  have hm0 := zero_lt_one.trans_le hm
  let L := Real.log N
  let J := ⌈L^12⌉₊
  have hj : 1 ≤ J := Nat.one_le_ceil_iff.mpr (pow_pos hl0 12)
  let S := Icc 1 ⌊M⌋₊
  let A := S.filter fun m => Real.sqrt L < Real.log (rep m)
  let B := S.filter fun m => δ/2 ≤ u N (tiny N m)
  have hA : (A.card:ℝ) ≤ M/L^12 := by
    refine (large_square_count J ⌊M⌋₊ hj A ?_).trans ?_
    · intro m h
      obtain ⟨hp,hq⟩ := mem_filter.mp h
      obtain ⟨h3,h4⟩ := mem_Icc.mp hp
      exact ⟨h3,h4,rep_large hl h1 hq⟩
    · exact (div_le_div_of_nonneg_right (Nat.floor_le hm0.le) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left hm0.le (pow_pos hl0 _) (Nat.le_ceil _))
  have hB : (B.card:ℝ) ≤ K*M/L^12 := by
    apply tiny_count hn hl h2 hm hmn (hK N)
    intro m h
    obtain ⟨hp,hq⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2,hq⟩
  have hsub : S.filter (exc N δ) ⊆ A ∪ B := by
    intro m h
    obtain ⟨hm,hx⟩ := mem_filter.mp h
    rcases hx with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have ht : ((S.filter (exc N δ)).card:ℝ) ≤ (A.card:ℝ)+B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
  refine (ht.trans (add_le_add hA hB)).trans ?_
  unfold L
  exact le_of_eq (by ring)

private lemma scale_fourth {M L K D : ℝ} (hm : 0 < M) (hl : 0 < L) (hd : K+D ≤ L)
    {S : Finset ℕ} (h1 : (S.card:ℝ) ≤ K*M/L^12)
    (h2 : (∑ m ∈ S, oddEuler m / (m:ℝ) * (4:ℝ)^m.primeFactors.card) ≤ D*L^4)
    (hs : ∀ m ∈ S, 1 ≤ m ∧ (m:ℝ) ≤ M) :
    (∑ m ∈ S, 2*(2:ℝ)^m.primeFactors.card) ≤ M/L^3 := by
  have weight (m : ℕ) (hx : m ∈ S) : (4:ℝ)^m.primeFactors.card ≤
      M*(oddEuler m/(m:ℝ)*(4:ℝ)^m.primeFactors.card) := by
    have h0 : (0:ℝ) < m := Nat.cast_pos.mpr (hs m hx).1
    rw [←mul_assoc,←mul_div_assoc]
    apply le_mul_of_one_le_left (by positivity)
    exact (one_le_div h0).mpr ((hs m hx).2.trans
      (le_mul_of_one_le_right hm.le (oddEuler_ge_one m)))
  have hsum : (∑ m ∈ S, (4:ℝ)^m.primeFactors.card) ≤ M*(D*L^4) := by
    refine (sum_le_sum weight).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left h2 hm.le
  have hem (k : ℕ) : 2*(2:ℝ)^k ≤ L^8 + (L^8)⁻¹*4^k := by
    rw [inv_mul_eq_div,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [←pow_mul,mul_comm,pow_mul]; norm_num]
    linarith only [sq_nonneg (L^8-2^k)]
  refine (sum_le_sum (fun m (_ : m ∈ S) => hem m.primeFactors.card)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L^8))
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (L^8)⁻¹))).trans ?_
  calc
    _ = (K+D)*M/L^4 := by field_simp
    _ ≤ L*M/L^4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hm.le) (by positivity)
    _ = _ := by field_simp

theorem exceptional (hinv : InvInput) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ N →
      (∑ m ∈ (Icc 1 ⌊M⌋₊).filter (exc N δ), 2*(2:ℝ)^m.primeFactors.card) ≤ M/(Real.log N)^3 := by
  obtain ⟨K,_,hc⟩ := exceptional_count hinv hd
  obtain ⟨D,_,hg⟩ := harmonic_fixed hinv 4 (by decide)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hc,eventually_ge_atTop 2,ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (K+D)]
    with N hc hn hl hkd
  intro M hM hMN
  let S := (Icc 1 ⌊M⌋₊).filter (exc N δ)
  have hm := zero_lt_one.trans_le hM
  have ht1 (m : ℕ) (h : m ∈ S) : 1 ≤ m ∧ (m:ℝ) ≤ M := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact ⟨h1,(Nat.cast_le.mpr h2).trans (Nat.floor_le hm.le)⟩
  refine scale_fourth hm (zero_lt_one.trans_le hl) hkd (hc M hM hMN) ?_ ht1
  simpa only [Nat.cast_ofNat, Function.comp_apply, S] using hg N hn hl S (fun m h =>
    ⟨(ht1 m h).1,Nat.cast_le.mp ((ht1 m h).2.trans hMN)⟩)
end
end NianAffineMove
