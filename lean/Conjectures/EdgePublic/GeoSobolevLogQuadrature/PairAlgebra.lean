import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenRho

noncomputable section
namespace GSQ
open MeasureTheory Finset

def pairVal {n : ℕ} (x : Fin n → ℂ) (R : ℝ) (K : ℂ → ℂ → ℝ) : ℝ :=
  nu x R fun p => nu x R (K p)

def rowInt (R : ℝ) (K : ℂ → ℂ → ℝ) (p : ℂ) : ℝ :=
  ∫ q, K p q * rho R q

structure PairOK (R : ℝ) (K : ℂ → ℂ → ℝ) : Prop where
  row : ∀ p, Integrable (fun q => K p q * rho R q)
  col : ∀ q, Integrable (fun p => K p q * rho R p)
  prod : Integrable (fun z : ℂ × ℂ => K z.1 z.2 * rho R z.2 * rho R z.1)
    (volume.prod volume)

variable {n : ℕ} {R : ℝ} {K L : ℂ → ℂ → ℝ}

lemma PairOK.rowInt (hk : PairOK R K) : Integrable (fun p => GSQ.rowInt R K p * rho R p) := by
  simpa only [GSQ.rowInt,integral_mul_const] using hk.prod.integral_prod_left

lemma PairOK.swap (hk : PairOK R K) : PairOK R (fun p q => K q p) := by
  refine ⟨hk.col,hk.row,?_⟩
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, mul_right_comm] using hk.prod.swap

lemma PairOK.add (hk : PairOK R K) (hl : PairOK R L) : PairOK R (fun p q => K p q + L p q) := by
  constructor
  · exact fun p => by simpa only [Pi.add_def,add_mul] using (hk.row p).add (hl.row p)
  · exact fun q => by simpa only [Pi.add_def,add_mul] using (hk.col q).add (hl.col q)
  · simpa only [Pi.add_def,add_mul] using hk.prod.add hl.prod

lemma PairOK.sub (hk : PairOK R K) (hl : PairOK R L) : PairOK R (fun p q => K p q - L p q) := by
  constructor
  · exact fun p => by simpa only [Pi.sub_def,sub_mul] using (hk.row p).sub (hl.row p)
  · exact fun q => by simpa only [Pi.sub_def,sub_mul] using (hk.col q).sub (hl.col q)
  · simpa only [Pi.sub_def,sub_mul] using hk.prod.sub hl.prod

lemma pair_swap_integral (hk : PairOK R K) :
    (∫ p, rowInt R K p * rho R p) =
      ∫ q, rowInt R (fun p q => K q p) q * rho R q := by
  have hi : Integrable (Function.uncurry (fun p q => K p q * rho R q * rho R p))
      (volume.prod volume) := hk.prod
  rw [show (∫ p, rowInt R K p * rho R p) =
      ∫ p, ∫ q, K p q * rho R q * rho R p by simp only [rowInt,integral_mul_const],
    integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with q
  simp only [rowInt, mul_right_comm (K _ q) (rho R q),integral_mul_const]

lemma pair_expand (x : Fin n → ℂ) (hk : PairOK R K) :
    pairVal x R K =
      (∑ i, ∑ j, K (x i) (x j)) -
      (∑ i, rowInt R K (x i)) - (∑ i, rowInt R (fun p q => K q p) (x i)) +
      ∫ p, rowInt R K p * rho R p := by
  have hc (j : Fin n) (_ : j ∈ Finset.univ) := hk.col (x j)
  simp only [pairVal, nu, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  erw [integral_sub (integrable_finsetSum _ hc) hk.rowInt, integral_finsetSum _ hc]
  unfold rowInt
  ring

lemma pair_swap (x : Fin n → ℂ) (hk : PairOK R K) :
    pairVal x R K = pairVal x R (fun p q => K q p) := by
  rw [pair_expand x hk, pair_expand x hk.swap, pair_swap_integral hk, Finset.sum_comm]
  ring

lemma pair_add (x : Fin n → ℂ) (hk : PairOK R K) (hl : PairOK R L) :
    pairVal x R (fun p q => K p q + L p q) = pairVal x R K + pairVal x R L := by
  have h (p : ℂ) : rowInt R (fun p q => K p q + L p q) p = rowInt R K p + rowInt R L p := by
    simp only [rowInt, add_mul,integral_add (hk.row p) (hl.row p)]
  have hs (p : ℂ) : rowInt R (fun p q => K q p + L q p) p =
      rowInt R (fun p q => K q p) p + rowInt R (fun p q => L q p) p := by
    simp only [rowInt, add_mul,integral_add (hk.col p) (hl.col p)]
  rw [pair_expand x (hk.add hl), pair_expand x hk, pair_expand x hl]
  simp only [h,hs,Finset.sum_add_distrib,add_mul,integral_add hk.rowInt hl.rowInt]
  ring

end GSQ
