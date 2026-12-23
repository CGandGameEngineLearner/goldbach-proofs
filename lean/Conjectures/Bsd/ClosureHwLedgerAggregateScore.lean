import Conjectures.Bsd.ClosureHwRegisterPeakWindBound

open Finset
open scoped BigOperators
noncomputable section

private theorem tag_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ j : Fin N, ((j.val : ℝ)+1)/(N:ℝ)^2) = ((N:ℝ)+1)/(2*(N:ℝ)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hs (n : ℕ) : (∑ i ∈ range n, ((i:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)+1), hs]
  field_simp

theorem Conjectures.Bsd.ClosureHwLedgerAggregateScore : ∀ (M N : ℕ) (charge K edge fee cover err reward : ℝ)
    (buy loss blemish cost mass : Fin M → ℝ)
    (scores : Fin M → Option (Fin N) → ℝ),
    1 ≤ N → 0 ≤ charge → charge ≤ K → 0 ≤ edge → 0 ≤ fee → 0 ≤ err →
    (∀ i, 0 ≤ buy i ∧ 0 ≤ loss i ∧ 0 ≤ blemish i ∧ 0 ≤ cost i ∧ 0 ≤ mass i) →
    (∀ i, blemish i ≤ 64 * cost i ∧ buy i * loss i + fee ≤ 8 * cost i) →
    let tag : Fin N → ℝ := fun j => (j.val : ℝ) + 1
    let load : Fin N → ℝ := fun j => tag j / (N : ℝ)
    let peak : Fin N → ℝ := fun j => (tag j + 3) / (N : ℝ)
    let totalBlemish : ℝ := Finset.sum Finset.univ blemish
    let totalCost : ℝ := Finset.sum Finset.univ cost
    let totalMass : ℝ := Finset.sum Finset.univ mass
    (∀ i, -(Finset.sum (Finset.univ : Finset (Option (Fin N))) (scores i)) ≤ K * loss i) →
    (∀ i, buy i * scores i none ≤
      16 * charge * fee + K * (blemish i + buy i * loss i) - edge * mass i) →
    (∀ j, tag j * Finset.sum Finset.univ (fun i => buy i * scores i (some j)) ≤
      charge * (peak j)^2 + (load j / 4) * (K * totalBlemish) +
        (load j)^2 * (cover + K * err - reward)) →
    reward - cover ≤ charge * (1 + 30 / (N : ℝ)) -
      (2 - 2 / (N : ℝ)) * edge * totalMass + 1024 * K * (totalCost + err) := by
  intro M N charge K edge fee cover err reward buy loss blemish cost mass scores
    hN hch hchK hedge hfee herr hnonneg hbud
  dsimp only
  intro hscore hnone htag
  have hK : 0 ≤ K := hch.trans hchK
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  let α := ((N:ℝ)+1)/(2*(N:ℝ))
  let Y (j : Fin N) := ∑ i : Fin M, buy i*scores i (some j)
  let B := ∑ i : Fin M, blemish i
  let C := ∑ i : Fin M, cost i
  let T := ∑ i : Fin M, mass i
  have hα : (1:ℝ)/2 ≤ α := by
    dsimp [α]; apply (le_div_iff₀ (by positivity)).mpr; linarith
  have hαpos : 0 < α := by linarith
  have hC : 0 ≤ C := sum_nonneg (fun i _ => (hnonneg i).2.2.2.1)
  have hT : 0 ≤ T := sum_nonneg (fun i _ => (hnonneg i).2.2.2.2)
  have hB : B ≤ 64*C := by
    rw [show 64*C = ∑ i : Fin M, 64*cost i by simp [C,mul_sum]]
    exact sum_le_sum (fun i _ => (hbud i).1)
  have hlow_i (i : Fin M) :
      edge*mass i - 192*K*cost i ≤ ∑ j : Fin N, buy i*scores i (some j) := by
    have h1 := hscore i
    rw [Fintype.sum_option] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hnonneg i).1
    rw [mul_neg, mul_add, mul_sum] at h2
    have h3 := hnone i
    have h4 : 0 ≤ K*(buy i*loss i) := mul_nonneg hK (mul_nonneg (hnonneg i).1 (hnonneg i).2.1)
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchK (by norm_num : (0:ℝ)≤16)) hfee
    have h6 := mul_le_mul_of_nonneg_left (hbud i).2 (by positivity : 0≤16*K)
    have h7 := mul_le_mul_of_nonneg_left (hbud i).1 hK
    nlinarith only [h2,h3,h4,h5,h6,h7]
  have hlow : edge*T - 192*K*C ≤ ∑ j : Fin N, Y j := by
    have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin M))) => hlow_i i)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm] at h
    exact h
  let V := cover+K*err-reward
  let tag (j : Fin N) := (j.val:ℝ)+1
  let peak (j : Fin N) := (tag j+3)/(N:ℝ)
  have hupper_j (j : Fin N) :
      Y j ≤ charge*(peak j^2/tag j) + K*B/(4*(N:ℝ)) +
        (tag j/(N:ℝ)^2)*V := by
    have hp : 0 < tag j := by dsimp [tag]; positivity
    have h := htag j
    change tag j * Y j ≤ charge * (peak j)^2 +
      (tag j / (N:ℝ) / 4)*(K*B)+(tag j/(N:ℝ))^2*V at h
    apply le_of_mul_le_mul_left ?_ hp
    calc
      _ ≤ _ := h
      _ = _ := by field_simp
  have hpeak : (∑ j : Fin N, peak j^2/tag j) ≤ α*(1+30/(N:ℝ)) := by
    simpa [peak,tag,α,add_assoc,show (1:ℝ)+3=4 by norm_num] using Conjectures.Bsd.ClosureHwRegisterPeakWindBound N hN
  have hhi : (∑ j : Fin N, Y j) ≤ charge*(α*(1+30/(N:ℝ))) + K*B/4 + α*V := by
    calc
      _ ≤ ∑ j : Fin N, (charge*(peak j^2/tag j) + K*B/(4*(N:ℝ)) +
        (tag j/(N:ℝ)^2)*V) := sum_le_sum (fun j _ => hupper_j j)
      _ = charge*(∑ j : Fin N, peak j^2/tag j) + K*B/4 + α*V := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
          tag_sum N hN]
        simp [α]; field_simp
      _ ≤ _ := by gcongr
  have hcomb : α*(reward-cover) ≤ charge*(α*(1+30/(N:ℝ))) -
        edge*T + 208*K*C + α*K*err := by
    have h := hlow.trans hhi
    have hb := mul_le_mul_of_nonneg_left hB hK
    dsimp [V] at h
    linarith
  have hinv : α*(2-2/(N:ℝ)) ≤ 1 := by
    dsimp [α]
    have h : (0:ℝ) < (N:ℝ)^2 := by positivity
    apply (le_of_mul_le_mul_right · h)
    field_simp
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hinv (mul_nonneg hedge hT)
  have hc := mul_le_mul_of_nonneg_right (show (208:ℝ) ≤ α*1024 by linarith) (mul_nonneg hK hC)
  have he := mul_le_mul_of_nonneg_left (show K*err ≤ 1024*(K*err) by nlinarith [mul_nonneg hK herr]) hαpos.le
  apply le_of_mul_le_mul_left ?_ hαpos
  change α*(reward-cover) ≤ α*(charge*(1+30/(N:ℝ))-(2-2/(N:ℝ))*edge*T+1024*K*(C+err))
  linarith
