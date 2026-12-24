import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightLocal
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightOrbit

/- Summing valuations over the four conjugates, followed by the cyclic comparison. -/

namespace M25.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

noncomputable section

variable {x y : ℤ}

def gain (x y : ℤ) (p : Nat.Primes) : ℝ :=
  9/64 * mass p.val x y - atTwo p.val - 3*atFive p.val

def cap (p : Nat.Primes) : ℝ := atFive p.val

lemma cap_sum : HasPrimeSum cap (log 5) := by
  change HasPrimeSum (fun q => if q.val = 5 then 1 else 0) (log 5)
  simpa only [Nat.cast_ofNat] using HasPrimeSum.one (show Nat.Prime 5 by decide)

lemma gain_sum (x y : ℤ) :
    HasPrimeSum (gain x y) (9/64*log ((form x y).natAbs:ℝ) - log 2 - 3*log 5) := by
  have h : HasPrimeSum (fun p => mass p.val x y) (log ((form x y).natAbs:ℝ)) := by
    apply (HasPrimeSum.factorization (form x y).natAbs).congr
    intro p
    rw [mass,padicValInt,Nat.factorization_def _ p.property]
  exact ((h.const_mul (9/64)).sub HasPrimeSum.two).sub (cap_sum.const_mul 3)

lemma sum_four {p : Nat.Primes} {z : PadicAlgCl p.val}
    (hf : 0 < form x y) (hz : IsPrimitiveRoot z 5) :
    ∑ i : Fin 4, weight x y (theta z i) = mass p.val x y := by
  simpa [Fin.sum_univ_succ,theta,add_assoc] using weight_total hf hz

lemma Cover.local_comparison (c : Cover x y) (hf : 0 < form x y)
    (hc : IsCoprime x y) (h : Full x y)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Fin 4 × Bool → ℝ,
      (∀ i, Shape.Local .square p (5/2) (σ (c.top i) / σ (c.bot i)) (d i) ∧
        Shape.square.padMin (σ (c.top i)) (σ (c.bot i)) ≤ cap p) ∧
      Fintype.card (Fin 4 × Bool) * gain x y p ≤
        ∑ i, (d i + Shape.square.padMin (σ (c.top i)) (σ (c.bot i))) := by
  have hz := c.hz.map_of_injective σ.injective
  have H (i : Fin 4) := local_root (p:=p) hf hc h (theta_primitive hz i)
    (c.pair_map σ i).1 (c.pair_map σ i).2
  choose d hd hd' using H
  have hs (i : Fin 4) (b : Bool) : σ (c.top (i,b)) = sign b (σ (c.u i)) := by
    cases b <;> simp [Cover.top,sign]
  refine ⟨fun j => d j.1 j.2,?_,?_⟩
  · rintro ⟨i,b⟩
    rw [hs]
    exact hd i b
  · have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hd' i
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,hs,Cover.bot]
    apply le_trans _ he
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_four hf hz]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,gain]
    exact le_of_eq (by ring)

lemma l5 : log 5 ≤ 33/20 := by
  rw [show (5:ℝ) = 5/4 * 2^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num
  linarith only [l2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]

lemma budget_le : budget (5/2) ≤ 0 := by
  have h1 : log (5/2) ≤ 1 := by
    rw [show (5:ℝ)/2 = 5/4 * 2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [l2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]
  have h2 : 1/3 ≤ log (5/2-1) := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/2-1)]
  unfold budget
  linarith only [h1,h2]

lemma error_le (c : Cover x y) : Shape.square.delta +
    max 0 (log ((Shape.square.n:ℝ)*c.orbit.card/2) + budget (5/2)) ≤ 7/2 := by
  have hm : log (c.orbit.card:ℝ) ≤ 14/5 := by
    rcases Nat.eq_zero_or_pos c.orbit.card with h0|h0
    · rw [h0,Nat.cast_zero,log_zero];norm_num
    · exact (log_le_log (by exact_mod_cast h0) (by exact_mod_cast c.card :
        (c.orbit.card:ℝ) ≤ 16)).trans l16
  have hd : Shape.square.delta = log 2 := by norm_num [Shape.delta,Shape.e]
  rw [hd,Shape.n,Nat.cast_ofNat,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  have hmax : max 0 (log (c.orbit.card:ℝ) + budget (5/2)) ≤ 14/5 :=
    max_le (by norm_num) (by linarith only [hm,budget_le])
  linarith only [l2,hmax]

lemma form_log (hxy : |y| < |x|) :
    4*log |(x:ℝ)| ≤ log 2 + log ((form x y).natAbs:ℝ) := by
  have hx : 0 < |(x:ℝ)| := by exact_mod_cast lt_of_le_of_lt (abs_nonneg y) hxy
  have hf : 0 < ((form x y).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (form_pos hxy).ne'
  have he : |(x:ℝ)|^4 ≤ 2*((form x y).natAbs:ℝ) := by
    rw [show |(x:ℝ)|^4 = (x:ℝ)^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]]
    have hh : (form x y).natAbs = form x y := by
      rw [Int.natCast_natAbs,abs_of_pos (form_pos hxy)]
    rw [← Int.cast_natCast,hh]
    exact_mod_cast lower x y
  have h := log_le_log (pow_pos hx 4) he
  rw [log_pow,log_mul (by norm_num) hf.ne'] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

lemma compare (H : Global Shape.Local) (hxy : |y| < |x|) (hc : IsCoprime x y)
    (h : Full x y) : Real.log |(x:ℝ)| < 180 := by
  by_contra! hl
  obtain ⟨c⟩ := cover_exists x y
  obtain ⟨w,hw⟩ := Shape.square.exists_root Qbar
  have hF := form_pos hxy
  have hg := gain_sum x y
  have hc' : 9 + primeSum cap ≤ log |(x:ℝ)|/2 + 3/2 := by
    rw [cap_sum.eq]
    linarith only [hl,l5]
  have he := H .square w c.orbit c.top c.bot (5/2) (log |(x:ℝ)|/2 + 3/2)
    (gain x y) cap hw (c.stable w) (c.avoids hF) c.mem_top (by norm_num)
    hg.fin cap_sum.fin (c.arch hxy) (c.local_comparison hF hc h) hc'
  rw [hg.eq] at he
  linarith only [hl,l2,l5,error_le c,form_log hxy,he]

end

end M25.Height
