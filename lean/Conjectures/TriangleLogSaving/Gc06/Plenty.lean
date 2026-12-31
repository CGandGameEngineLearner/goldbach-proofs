import Conjectures.TriangleLogSaving.Gc06.Geo
import Conjectures.TriangleLogSaving.Gc06.Models
import Conjectures.TriangleLogSaving.Gc06.Profuse

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical

private theorem smallR (l N : ℕ) (hn : 200 ≤ N) : 4*gtR (dim l) N < N := by
  have he : 2 ≤ gtExpo (dim l) := by
    unfold gtExpo
    have := Nat.one_le_pow (dim l) 2 (by omega)
    have := dim_eq l
    nlinarith
  have he' : (2:ℝ) ≤ gtExpo (dim l) := by exact_mod_cast he
  have hn' : (200:ℝ) ≤ N := by exact_mod_cast hn
  have h : (gtR (dim l) N : ℝ) ≤ √(N:ℝ) := by
    unfold gtR
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (one_div_le_one_div_of_le (by norm_num) he'))
  have hs : 4 * √(N:ℝ) < N := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)]
  exact_mod_cast (show 4*(gtR (dim l) N:ℝ) < N by linarith)

private theorem takeCount {l W N D r : ℕ} {c v B : ℝ} (hw : 0 < W) (hn : 200 ≤ N)
    (hb : 0 < B) (hv : 0 < v) (hu : B ≤ v*log N) (hr : r ≤ dim l)
    {C F : ℝ} {t : ℕ} (hC : 1 ≤ C) (hF : 0 ≤ F) (hfu : F ≤ C*√(log N))
    (ht : t ≤ (window l).card) (hs : c/2*N ≤ D*B^r*F^t) :
    c / (2*W*(max v 1)^(dim l)*C^(window l).card) * (↑(W*N) : ℝ) ≤ D*(log (↑(W*N) : ℝ))^r * (√(log (↑(W*N) : ℝ)))^t := by
  have hnn : 0 < N := by omega
  have hnn' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hnn'
  have hl : log N ≤ log (↑(W*N) : ℝ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left N hw)
  have hV : 1 ≤ max v 1 := le_max_right _ _
  have hu' : B ≤ max v 1 * log (↑(W*N) : ℝ) :=
    hu.trans (mul_le_mul (le_max_left _ _) hl hlog.le (by linarith))
  have hpow := pow_le_pow_left₀ hb.le hu' r
  rw [mul_pow] at hpow
  have hpow' := hpow.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hV hr) (pow_nonneg (hlog.le.trans hl) r))
  have hC0 : 0 < C := by linarith
  have hf := pow_le_pow_left₀ hF (hfu.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hC0.le)) t
  rw [mul_pow] at hf
  have hf' := hf.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC ht) (by positivity))
  have hv' : 0 < max v 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = (c/2*N)*(2*W) := by push_cast; ring
    _ ≤ (D*((max v 1)^(dim l) * (log (↑(W*N) : ℝ))^r)* (C^(window l).card * (√(log (↑(W*N) : ℝ)))^t))*(2*W) :=
      mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow' (by positivity)) hf' (by positivity) (by positivity)))
        (by positivity)
    _ = _ := by ring

theorem plenty (l : ℕ) (hl : 1 ≤ l) :
   ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℕ, ∃ M H L : ℕ, M₀ ≤ M ∧ chart l M H L ∧
     ∀ (a : Bool) (P Q T J : Finset ℤ), P ⊆ window l → Q ⊆ window l → T ⊆ window l →
       J ⊆ window l → 0 ∈ P → 0 ∈ Q → Disjoint P T → Disjoint J Q → ∃ X : Finset ℕ,
       (∀ x ∈ X, viable l M H L a P Q T J x) ∧
       c*M ≤ X.card * (log M)^(P.card+Q.card) * (√(log M))^T.card := by
  obtain ⟨w,c,u,v,hw,hc,hu,hv,n,hn⟩ := fair l hl
  have hw0 : 0 < gtW w := TZPS.primorial_pos w
  obtain ⟨C,hC,hf⟩ := fogBound (dim l) (by rw [dim_eq]; omega)
  have hC0 : 0 < C := by linarith
  refine ⟨c / (2*gtW w*(max v 1)^(dim l)*C^(window l).card), by positivity, ?_⟩
  intro M₀
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4*((window l).card:ℝ)/(c*u)))
  obtain ⟨n', hn'⟩ := eventually_atTop.1 (ht.and (hf.and (eventually_ge_atTop (23*gtW w))))
  obtain ⟨N,hN,hprime⟩ := Nat.exists_infinite_primes (max (max n n') (max 200 M₀))
  simp only [max_le_iff] at hN
  let : NeZero N := ⟨hprime.ne_zero⟩
  obtain ⟨hlo,hhi,s,d,hfair⟩ := hn N hprime hN.1.1
  have hg : 0 < selbergG (gtW w) (gtR (dim l) N) :=
    lt_of_lt_of_le (mul_pos hu (Real.log_pos (by exact_mod_cast hprime.one_lt))) hlo
  have hr : 4*((window l).card:ℝ) ≤ c * selbergG (gtW w) (gtR (dim l) N) := by
    have he : 4*((window l).card:ℝ)/(c*u) ≤ log N := (hn' N hN.1.2).1
    rw [div_le_iff₀ (by positivity)] at he
    exact he.trans (by rw [show log N*(c*u) = c*(u*log N) by ring]; gcongr)
  obtain ⟨_,hfog,hwN⟩ := hn' N hN.1.2
  have hs := scores hc hfair hg hr
  have hr' := smallR l N hN.2.1
  refine ⟨gtW w*N, bend w N s, jump w N d,
    hN.2.2.trans (Nat.le_mul_of_pos_left _ hw0), ?_, ?_⟩
  · have hz : ({0} : Finset ℤ) ⊆ window l := by simp [window]
    have hb := hs false {0} {0} ∅ ∅ hz hz (empty_subset _) (disjoint_empty_right _) (empty_subset _) (disjoint_empty_left _)
    have he : (univ.filter (Scores l w N false {0} {0} ∅ ∅ s d)).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul, zero_mul] at hb
      have hn0 := hprime.pos
      exact (not_lt_of_ge hb) (by positivity)
    obtain ⟨x,hx⟩ := he
    exact (geo hl hw hN.2.1 hwN hr' hz hz (empty_subset _) (empty_subset _) (by simp) (by simp)
      (mem_filter.mp hx).2).1
  · intro a P Q T J hp hq ht' hj p0 q0 hd hdis
    let S := univ.filter (Scores l w N a P Q T J s d)
    refine ⟨S.image (site w N a), ?_, ?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (geo hl hw hN.2.1 hwN hr' hp hq ht' hj p0 q0 (mem_filter.mp hx).2).2
    · have hi : Function.Injective (site w N a) := by
        intro x y hxy
        exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left hw0 (Nat.add_right_cancel hxy))
      rw [card_image_of_injective _ hi]
      have hdim : P.card + Q.card ≤ dim l := by
        have h := Nat.add_le_add (card_le_card hp) (card_le_card hq)
        rw [dim_eq]
        unfold window at h
        rw [Int.card_Icc] at h
        omega
      exact takeCount hw0 hN.2.1 hg hv hhi hdim hC (selbergG_nonneg _ _) (hfog w)
        (card_le_card ht') (hs a P Q T J hp hq ht' hd hj hdis)

end TileC
