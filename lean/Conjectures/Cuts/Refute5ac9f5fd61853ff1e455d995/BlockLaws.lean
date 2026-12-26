import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

theorem mem_cell {B : Blocks} {j p : ℕ} :
    p ∈ cell B j ↔ (B.y j ≤ p ∧ p < B.y (j+1)) ∧ Nat.Prime p := by
  simp [cell, interval]

theorem cell_lt {B : Blocks} {i j p r : ℕ} (h : i < j)
    (hp : p ∈ cell B i) (hr : r ∈ cell B j) : p < r :=
  ((mem_cell.mp hp).1.2.trans_le (B.mono.monotone h)).trans_le (mem_cell.mp hr).1.1

theorem cell_disjoint (B : Blocks) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell B i) (cell B j) := by
  refine disjoint_left.mpr (fun p hp hr => ?_)
  rcases h.lt_or_gt with h|h
  · exact (cell_lt h hp hr).false
  · exact (cell_lt h hr hp).false

theorem valid_strictMono {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) : StrictMono z :=
  fun i j h => cell_lt h (hz i) (hz j)

theorem cell_unique (B : Blocks) {p : ℕ} (hp : Nat.Prime p) (h : B.y 0 ≤ p) :
    ∃! j : ℕ, p ∈ cell B j := by
  have hex : ∃ i : ℕ, p < B.y (i+1) := ⟨p, B.mono.id_le (p+1)⟩
  let j := Nat.find hex
  have hle : B.y j ≤ p := by
    by_cases hz : j = 0
    · rwa [hz]
    have hh := Nat.find_min hex (m := j-1) (by change j-1 < j; omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j), not_lt] at hh
  have hm : p ∈ cell B j := mem_cell.mpr ⟨⟨hle,Nat.find_spec hex⟩,hp⟩
  exact ⟨j,hm, fun i hi => by
    by_contra hn
    exact disjoint_left.mp (cell_disjoint B hn) hi hm⟩

theorem cell_pos (B : Blocks) (j : ℕ) : 0 < (B.y j:ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (B.low j)

theorem prob_nonneg (B : Blocks) (j p : ℕ) : 0 ≤ prob B j p :=
  div_nonneg (Real.rpow_nonneg (by positivity) _) ((zero_le_one' ℝ).trans (B.mass_lo j))

theorem prob_mass (B : Blocks) (j : ℕ) : ∑ p ∈ cell B j, prob B j p = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (B.mass_lo j)))

theorem prob_half (B : Blocks) (j : ℕ) :
    (∑ p ∈ cell B j, prob B j p * (p:ℝ)^(-(θ/2))) ≤ 1/2 := by
  calc
    _ ≤ ∑ p ∈ cell B j, prob B j p * (1/2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg B j p)
      refine le_trans ?_ (B.big j)
      exact Real.rpow_le_rpow_of_nonpos (cell_pos B j)
        (by exact_mod_cast (mem_cell.mp hp).1.1) (by norm_num [θ])
    _ = _ := by rw [← Finset.sum_mul, prob_mass, one_mul]

theorem cells_sum (B : Blocks) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s.biUnion (cell B), f p) = ∑ j ∈ s, ∑ p ∈ cell B j, f p :=
  Finset.sum_biUnion (fun _ _ _ _ h => cell_disjoint B h)

theorem cells_summable (B : Blocks) {a : ℝ} (ha : β < a) :
    Summable (fun j => (B.y j:ℝ)^(-a)) := by
  have ha0 : 0 < a := by norm_num [β] at ha; linarith
  have hsum : Summable (fun p : ℕ => (p:ℝ)^(-lam-a)) :=
    Real.summable_nat_rpow.mpr (by unfold lam; unfold β at ha; linarith)
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_le (c := ∑' p : ℕ, (p:ℝ)^(-lam-a)) (fun _ => by positivity)
  intro s
  refine le_trans ?_ (hsum.sum_le_tsum (s.biUnion (cell B)) (fun _ _ => by positivity))
  rw [cells_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (B.mass_lo j)
    (Real.rpow_nonneg (Nat.cast_nonneg (B.y (j+1)) : (0:ℝ) ≤ _) (-a))
  rw [one_mul, Finset.sum_mul] at h
  refine h.trans (Finset.sum_le_sum ?_)
  intro p hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (mem_cell.mp hp).2.pos
  rw [sub_eq_add_neg, Real.rpow_add hp']
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp'.le _)
  exact Real.rpow_le_rpow_of_nonpos hp'
    (by exact_mod_cast (mem_cell.mp hp).1.2.le) (neg_nonpos.mpr ha0.le)

theorem cell_dyadic_bound (B : Blocks) (s : Finset ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hs : ∀ j ∈ s, X ≤ (B.y j:ℝ) ∧ (B.y j:ℝ) ≤ 2*X) :
    (s.card:ℝ)*Real.log X ≤ 8 * Real.log 4 * X^β := by
  let t := s.biUnion (cell B)
  have hx := lt_of_lt_of_le zero_lt_one hX
  have ht : t ⊆ (Ioc 0 ⌊4*X⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hp
    have hv : (p:ℝ) < B.y (j+1) := by exact_mod_cast (mem_cell.mp h).1.2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_cell.mp h).2.pos, Nat.le_floor ?_⟩,(mem_cell.mp h).2⟩
    linarith only [hv,B.ratio j,(hs j hj).2]
  have hv : (∑ p ∈ t, Real.log p) ≤ Real.log 4 * (4*X) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg ht
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc
    _ = ∑ _j ∈ s, Real.log X := by simp
    _ ≤ X^(-lam) * ∑ p ∈ t, Real.log p := by
      unfold t
      rw [cells_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul_of_nonneg_right (B.mass_lo j) (Real.log_nonneg hX)
      rw [one_mul, Finset.sum_mul] at h
      rw [Finset.mul_sum]
      refine h.trans (Finset.sum_le_sum ?_)
      intro p hp
      have hl : X ≤ (p:ℝ) := (hs j hj).1.trans (by exact_mod_cast (mem_cell.mp hp).1.1)
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hl (by norm_num [lam]))
        (Real.log_le_log hx hl) (Real.log_nonneg hX) (by positivity)
    _ ≤ X^(-lam)*(Real.log 4*(4*X)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 4 * Real.log 4 * X^β := by
      rw [show β = -lam+1 by norm_num [β,lam], Real.rpow_add hx, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr; norm_num


private theorem prime_short_bound (t : Finset ℕ) {X h : ℝ} (hX : 1 ≤ X)
    (hh : 0 ≤ h) (ht : ∀ p ∈ t, X ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1+h)*X) :
    (∑ p ∈ t, q p) ≤ 1 + h * X^β := by
  have hx := zero_lt_one.trans_le hX
  have hy : X ≤ (1+h)*X := by nlinarith
  have hsub : t ⊆ Icc ⌈X⌉₊ ⌊(1+h)*X⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (ht p hp).1,Nat.le_floor (ht p hp).2⟩
  have hcard : (t.card:ℝ) ≤ 1 + h*X := by
    have hl : ⌈X⌉₊ ≤ ⌊(1+h)*X⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact hy.trans (Nat.lt_floor_add_one _).le
    have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    rw [Nat.card_Icc, Nat.cast_sub hl, Nat.cast_add, Nat.cast_one] at hc
    linarith only [hc,Nat.le_ceil X,Nat.floor_le (show 0 ≤ (1+h)*X by positivity)]
  calc
    _ ≤ ∑ _p ∈ t, X^(-lam) := Finset.sum_le_sum fun p hp =>
      Real.rpow_le_rpow_of_nonpos hx (ht p hp).1 (by norm_num [lam])
    _ = t.card * X^(-lam) := by simp
    _ ≤ (1+h*X)*X^(-lam) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = X^(-lam) + h * X^β := by
      rw [show β = 1-lam by norm_num [lam,β], sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
      ring
    _ ≤ _ := add_le_add_left (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num [lam])) _

theorem cell_short_bound (B : Blocks) (s : Finset ℕ) {X h : ℝ}
    (hX : 1 ≤ X) (hh : 0 ≤ h)
    (hs : ∀ j ∈ s, (B.y (j+1):ℝ) ≥ X ∧ (B.y j:ℝ) ≤ (1+h)*X) :
    (s.card:ℝ) ≤ 4+h*X^β := by
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    let b := s.max' hn
    let t := (s.erase a).erase b
    have hsub (j : ℕ) (hj : j ∈ t) :
        X ≤ (B.y j:ℝ) ∧ (B.y (j+1):ℝ) ≤ (1+h)*X := by
      obtain ⟨hb,hj'⟩ := mem_erase.mp hj
      obtain ⟨ha,hj''⟩ := mem_erase.mp hj'
      have h1 : a < j := lt_of_le_of_ne (s.min'_le j hj'') ha.symm
      have h2 : j < b := lt_of_le_of_ne (s.le_max' j hj'') hb
      exact ⟨(hs a (s.min'_mem hn)).1.trans (by exact_mod_cast B.mono.monotone h1),
        le_trans (by exact_mod_cast B.mono.monotone h2) (hs b (s.max'_mem hn)).2⟩
    have hsize : (t.card:ℝ) ≤ 1+h*X^β := by
      calc
        _ = ∑ _j ∈ t, (1:ℝ) := by simp
        _ ≤ ∑ j ∈ t, ∑ p ∈ cell B j, q p :=
          sum_le_sum fun j _ => B.mass_lo j
        _ = ∑ p ∈ t.biUnion (cell B), q p := (cells_sum B t q).symm
        _ ≤ _ := by
          apply prime_short_bound _ hX hh
          intro p hp
          obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp
          exact ⟨(hsub j hj).1.trans (by exact_mod_cast (mem_cell.mp hp').1.1),
            le_trans (by exact_mod_cast (mem_cell.mp hp').1.2.le) (hsub j hj).2⟩
    have hc : s.card ≤ t.card + 2 := by
      unfold t
      have h1 : s.card - 1 ≤ (s.erase a).card := Finset.pred_card_le_card_erase
      have h2 : (s.erase a).card - 1 ≤ ((s.erase a).erase b).card := Finset.pred_card_le_card_erase
      omega
    have hr : (s.card:ℝ) ≤ (t.card:ℝ) + 2 := by exact_mod_cast hc
    linarith only [hr,hsize]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp only [card_empty,Nat.cast_zero]
    positivity

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

theorem prime_harmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 1/(p:ℝ)) ≤ Real.log (Real.log (2+x)) + C := by
  obtain ⟨M, _, C, hc, _, he⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨|M| + C / Real.log 3, by positivity, ?_⟩
  intro x hx
  let N := max 3 ⌊x⌋₊
  have hn : 3 ≤ N := le_max_left _ _
  have hn3 : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hn2 : (N:ℝ) ≤ 2+x := by
    unfold N
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  have hln := Real.log_le_log (by norm_num : (0:ℝ)<3) hn3
  have hh := (abs_le.mp (he N hn).2.1).2
  have hid : (fun a : ℕ => Classical.propDecidable (Nat.Prime a)) = Nat.decidablePrime :=
    Subsingleton.elim _ _
  rw [hid] at hh
  have hs : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Icc 2 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
      (mem_Icc.mp hm).2.trans (le_max_right _ _)⟩,hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (f := fun p : ℕ => 1/(p:ℝ))
    (fun _ _ _ => by positivity)).trans ?_
  have h1 := Real.log_le_log (hl.trans_le hln) (Real.log_le_log (by linarith) hn2)
  have h2 := div_le_div_of_nonneg_left hc.le hl hln
  exact (sub_le_iff_le_add'.mp hh).trans ((add_le_add (add_le_add h1 (le_abs_self M)) h2).trans_eq (add_assoc _ _ _))

private lemma cell_recip (B : Blocks) (j : ℕ) :
    (B.y j:ℝ)^(-β) ≤ 2 * ∑ p ∈ cell B j, 1/(p:ℝ) := by
  have h := mul_le_mul_of_nonneg_right (B.mass_lo j)
    (Real.rpow_nonneg (Nat.cast_nonneg (B.y j) : (0:ℝ) ≤ _) (-β))
  rw [one_mul, Finset.sum_mul] at h
  rw [Finset.mul_sum]
  refine h.trans (Finset.sum_le_sum ?_)
  intro p hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (mem_cell.mp hp).2.pos
  have hpj : (p:ℝ) ≤ 2 * B.y j :=
    le_trans (by exact_mod_cast (mem_cell.mp hp).1.2.le) (B.ratio j)
  have hv : (B.y j:ℝ)^(-β) ≤ 2 * (p:ℝ)^(-β) := by
    have h₁ := Real.rpow_le_rpow_of_nonpos hpos hpj (by norm_num [β] : -β ≤ 0)
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h₁
    rw [inv_mul_le_iff₀ (by positivity)] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show β ≤ 1 by norm_num [β])) (by positivity))
  calc
    _ ≤ q p * (2 * (p:ℝ)^(-β)) := mul_le_mul_of_nonneg_left hv (by unfold q; positivity)
    _ = 2 * (q p * (p:ℝ)^(-β)) := by ring
    _ = _ := by
      rw [q, ← Real.rpow_add hpos, show -lam + -β = -1 by norm_num [lam,β],
        Real.rpow_neg_one, one_div]

theorem cell_harmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Blocks) (s : Finset ℕ) (Y : ℝ),
      1 ≤ Y → (∀ j ∈ s, (B.y j:ℝ) ≤ 2*Y) →
      (∑ j ∈ s, (B.y j:ℝ)^(-β)) ≤ C * (1 + Real.log (Real.log (2+Y))) := by
  obtain ⟨C,hC,h⟩ := prime_harmonic
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (1 + C + Real.log 2), by positivity, ?_⟩
  intro B s Y hY hs
  have hsub : s.biUnion (cell B) ⊆ (Icc 1 ⌊4*Y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    have hu : (p:ℝ) < B.y (j+1) := by exact_mod_cast (mem_cell.mp hp).1.2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_cell.mp hp).2.pos, Nat.le_floor ?_⟩,(mem_cell.mp hp).2⟩
    linarith only [hu,hs j hj,B.ratio j]
  have h1 : 1 ≤ Real.log (2+Y) := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith only [hY,Real.exp_one_lt_three])
  have h2 : Real.log (Real.log (2+4*Y)) ≤ Real.log 2 + Real.log (Real.log (2+Y)) := by
    rw [← Real.log_mul (by norm_num) (by linarith only [h1])]
    apply Real.log_le_log (Real.log_pos (by linarith))
    have h' := Real.log_le_log (by linarith : 0 < 2+4*Y)
      (by nlinarith : 2+4*Y ≤ (2+Y)^2)
    simpa [Real.log_pow] using h'
  calc
    _ ≤ ∑ j ∈ s, 2 * ∑ p ∈ cell B j, 1/(p:ℝ) := sum_le_sum fun j _ => cell_recip B j
    _ = 2 * ∑ p ∈ s.biUnion (cell B), 1/(p:ℝ) := by rw [← Finset.mul_sum, cells_sum]
    _ ≤ 2 * (Real.log (Real.log (2+4*Y)) + C) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans ?_ (h _ (by linarith))
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hll := Real.log_nonneg h1
      nlinarith only [h2,hC,hl,mul_nonneg hll hC.le, mul_nonneg hll hl.le]


private theorem pair_one_cell (B : Blocks) (x : ℝ) (hx : 0 < x) (j : ℕ)
    (hj : (B.y j:ℝ)^2 ≤ 2*x ∧ x ≤ (2*(B.y j:ℝ))^2) :
    2*(B.y j:ℝ)^(-β)*Real.log (2*x) ≤
      40/Real.sqrt x * ∑ p ∈ cell B j, Real.log (p:ℝ) := by
  have hj' : (2:ℝ) ≤ B.y j := by exact_mod_cast B.low j
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by nlinarith only [hj.1,hj'])
  have hsum := mul_le_mul_of_nonneg_left (cell_recip B j) (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_right hsum hlog).trans ?_
  rw [mul_comm _ (Real.log (2*x)), ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpj : (B.y j:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).1.1
  have hp2 : (2:ℝ) ≤ p := hj'.trans hpj
  have hp0 : (0:ℝ) < p := by linarith only [hp2]
  have hlp := Real.log_nonneg (by linarith only [hp2] : (1:ℝ) ≤ p)
  have hl : Real.log (2*x) ≤ 5*Real.log p := by
    have hpow : 2*x ≤ (p:ℝ)^5 := by
      calc
        _ ≤ 2*(2*(p:ℝ))^2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hj.2.trans (by gcongr)
        _ = 2^3 * (p:ℝ)^2 := by ring
        _ ≤ (p:ℝ)^3 * (p:ℝ)^2 := by gcongr
        _ = _ := by ring
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0<2*x) hpow
  have hv : Real.sqrt x ≤ 2*p := by
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,hj.2⟩).trans (by gcongr)
  have him : 1/(p:ℝ) ≤ 2/Real.sqrt x := by
    rw [div_le_div_iff₀ hp0 (Real.sqrt_pos.mpr hx), one_mul]
    exact hv
  calc
    _ ≤ (5*Real.log p)*2*2*(2/Real.sqrt x) := by gcongr
    _ = _ := by ring

theorem cell_pair_log (B : Blocks) : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x →
    ∀ s : Finset ℕ, (∀ j ∈ s, (B.y j:ℝ)^2 ≤ 2*x ∧ x ≤ (2*(B.y j:ℝ))^2) →
      ∑ j ∈ s, 2 * (B.y j:ℝ)^(-β) * Real.log (2*x) ≤ C := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨160*Real.log 4,by positivity,?_⟩
  intro x hx s hs
  have hxp := Real.sqrt_pos.mpr hx
  have hsub : s.biUnion (cell B) ⊆ (Ioc 0 ⌊4*Real.sqrt x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hp
    have hv : (p:ℝ) < B.y (j+1) := by exact_mod_cast (mem_cell.mp h).1.2
    have hu : (B.y j:ℝ) ≤ 2*Real.sqrt x := by
      nlinarith only [(hs j hj).1,hx,Real.sq_sqrt hx.le,hxp]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_cell.mp h).2.pos, Nat.le_floor ?_⟩,(mem_cell.mp h).2⟩
    linarith only [hu,hv,B.ratio j]
  have hv : (∑ p ∈ s.biUnion (cell B), Real.log p) ≤ Real.log 4 * (4*Real.sqrt x) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc
    _ ≤ ∑ j ∈ s, 40 / Real.sqrt x * ∑ p ∈ cell B j, Real.log p :=
      Finset.sum_le_sum fun j hj => pair_one_cell B x hx j (hs j hj)
    _ = 40 / Real.sqrt x * ∑ p ∈ s.biUnion (cell B), Real.log p := by
      rw [← Finset.mul_sum, cells_sum]
    _ ≤ 40 / Real.sqrt x * (Real.log 4 * (4*Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp; ring

end BH01

end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

private theorem small_mass_term {n p : ℕ} (hn : 0 < (n:ℝ))
    (hp : 0 < (p:ℝ)) (hle : (p:ℝ) ≤ 2*(n:ℝ))
    (hlog : Real.log (2*(n:ℝ)) ≤ (1/8:ℝ) * (2*(n:ℝ))^β) :
    Real.log (p:ℝ) ≤ (n:ℝ)/4 * q p := by
  calc
    _ ≤ Real.log (2*(n:ℝ)) := Real.log_le_log hp hle
    _ ≤ (1/8:ℝ) * (2*(n:ℝ))^β := hlog
    _ = (n:ℝ)/4 * (2*(n:ℝ))^(-lam) := by
      rw [show β = 1 + -lam by norm_num [β,lam], Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hle (by norm_num [lam])) (by positivity)

private theorem block_mass_main {n : ℕ} (hn : 0 < (n:ℝ))
    (hlog : Real.log (2*(n:ℝ)) ≤ (1/8:ℝ) * (2*(n:ℝ))^β)
    (hpnt : (n:ℝ)/4 ≤ Chebyshev.theta (3/2*n) - Chebyshev.theta n) :
    1 ≤ ∑ p ∈ (Ico n (2*n)).filter Nat.Prime, q p := by
  let u := Nat.primesLE ⌊(3/2:ℝ)*n⌋₊ \ Nat.primesLE n
  have hsub : u ⊆ (Ico n (2*n)).filter Nat.Prime := by
    intro p h
    obtain ⟨hp, hpn⟩ := mem_sdiff.mp h
    obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
    have hl : n < p := lt_of_not_ge (fun h => hpn (Nat.mem_primesLE.mpr ⟨h,hpr⟩))
    have hu : (p:ℝ) ≤ 3/2*n := (Nat.le_floor_iff (by positivity)).mp hp
    have hu' : (p:ℝ) < 2*(n:ℝ) := by linarith only [hu,hn]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.le,by exact_mod_cast hu'⟩,hpr⟩
  have hl : n ≤ ⌊(3/2:ℝ)*n⌋₊ := Nat.le_floor (by linarith only [hn])
  have hs : (n:ℝ)/4 ≤ ∑ p ∈ u, Real.log (p:ℝ) := by
    unfold u
    rw [Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hl),
      ← Chebyshev.theta_eq_sum_primesLE (3/2*n), ← Chebyshev.theta_eq_sum_primesLE_log]
    exact hpnt
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)/4 by positivity)).mp
  rw [mul_one, Finset.mul_sum]
  refine hs.trans (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p : ℕ => (n:ℝ)/4 * q p) (fun _ _ _ => by unfold q; positivity)))
  apply Finset.sum_le_sum
  intro p hp
  have hh := mem_filter.mp (hsub hp)
  exact small_mass_term hn (by exact_mod_cast hh.2.pos)
    (by exact_mod_cast (mem_Ico.mp hh.1).2.le) hlog

private theorem large_interval_mass :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ∑ p ∈ (Ico n (2*n)).filter Nat.Prime, q p := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)*n) atTop atTop :=
    hcast.const_mul_atTop (by norm_num)
  have h3 : Tendsto (fun n : ℕ => (3/2:ℝ)*n) atTop atTop :=
    hcast.const_mul_atTop (by norm_num)
  have hl := (isLittleO_log_rpow_atTop (by norm_num [β] : (0:ℝ)<β)).bound
    (show (0:ℝ) < 1/8 by norm_num)
  have hup := (Chebyshev.tendsto_theta_div_atTop.comp hcast).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 11/10))
  have hlo := (Chebyshev.tendsto_theta_div_atTop.comp h3).eventually
    (lt_mem_nhds (by norm_num : (9/10:ℝ) < 1))
  filter_upwards [h2.eventually hl, hup, hlo, eventually_gt_atTop 0] with n hx hu hv hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  apply block_mass_main hn0
  · simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2*(n:ℝ)) β)] at hx
    exact (le_abs_self _).trans hx
  · change Chebyshev.theta n / n < 11/10 at hu
    change 9/10 < Chebyshev.theta (3/2*n) / (3/2*n) at hv
    rw [div_lt_iff₀ hn0] at hu
    rw [lt_div_iff₀ (by positivity)] at hv
    linarith only [hu,hv]


private theorem next_block {n : ℕ} (hn : 2 ≤ n)
    (h : 1 ≤ ∑ p ∈ (Ico n (2*n)).filter Nat.Prime, q p) :
    ∃ m : ℕ, n < m ∧ m ≤ 2*n ∧
      1 ≤ (∑ p ∈ (Ico n m).filter Nat.Prime, q p) ∧
      (∑ p ∈ (Ico n m).filter Nat.Prime, q p) ≤ 1 + q n := by
  have he : ∃ m : ℕ, 1 ≤ ∑ p ∈ (Ico n m).filter Nat.Prime, q p := ⟨2*n,h⟩
  let m := Nat.find he
  have hm : 1 ≤ ∑ p ∈ (Ico n m).filter Nat.Prime, q p := Nat.find_spec he
  have hg : n < m := by
    by_contra! h
    norm_num [Finset.Ico_eq_empty_of_le h] at hm
  refine ⟨m,hg,Nat.find_min' he h,hm,?_⟩
  let k := m-1
  have hk : n ≤ k := by unfold k; omega
  have hm' : m = k.succ := by unfold k; omega
  have hlo : (∑ p ∈ (Ico n k).filter Nat.Prime, q p) < 1 :=
    lt_of_not_ge (Nat.find_min he (show k < m by omega))
  rw [hm', Nat.Ico_succ_right_eq_insert_Ico hk, Finset.sum_filter,
    Finset.sum_insert (by simp)]
  rw [Finset.sum_filter] at hlo
  have hlt : (if k.Prime then q k else 0) ≤ q n := by
    split
    · exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast hk) (by norm_num [lam])
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith only [hlo,hlt]

theorem exists_blocks (Y : ℕ) : ∃ B : Blocks, Y ≤ B.y 0 := by
  have hbig : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(θ/2)) ≤ 1/2 := by
    have he := (tendsto_rpow_neg_atTop (by norm_num [θ] : (0:ℝ) < θ/2)).comp
      tendsto_natCast_atTop_atTop
    exact (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h => h.le)
  obtain ⟨N,hN⟩ := eventually_atTop.1 <| (eventually_ge_atTop Y).and
    ((eventually_ge_atTop 2).and (hbig.and large_interval_mass))
  have hstep : ∀ n : ℕ, ∃ m : ℕ, N ≤ n → n < m ∧ m ≤ 2*n ∧
      1 ≤ (∑ p ∈ (Ico n m).filter Nat.Prime, q p) ∧
      (∑ p ∈ (Ico n m).filter Nat.Prime, q p) ≤ 1 + q n := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨m,hm⟩ := next_block (hN n hn).2.1 (hN n hn).2.2.2
      exact ⟨m,fun _ => hm⟩
    · exact ⟨n,fun h => (hn h).elim⟩
  choose step hs using hstep
  let y := fun j => step^[j] N
  have he (j : ℕ) : y (j+1) = step (y j) := Function.iterate_succ_apply' step j N
  have hge (j : ℕ) : N ≤ y j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [he]
      exact ih.trans (hs (y j) ih).1.le
  have hy (j : ℕ) : y j < y (j+1) ∧ y (j+1) ≤ 2 * y j ∧
      1 ≤ (∑ p ∈ interval y j, q p) ∧ (∑ p ∈ interval y j, q p) ≤ 1 + q (y j) := by
    unfold interval
    rw [he]
    exact hs _ (hge j)
  refine ⟨⟨y,strictMono_nat_of_lt_succ (fun j => (hy j).1),
    fun j => (hN _ (hge j)).2.1, fun j => (hN _ (hge j)).2.2.1,
    fun j => by exact_mod_cast (hy j).2.1,
    fun j => (hy j).2.2.1, fun j => (hy j).2.2.2⟩, ?_⟩
  exact (hN _ (hge 0)).1

end BH01

end
