import Conjectures.Goldbach.Bregman1973MincPermanentUpperBound
import Conjectures.CenterManuscripts.PyramidSecondOrder.Analysis
import Conjectures.Goldbach.EgorychevFalikman1981VanDerWaerdenPermanent

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Original formalization. Community results from goldbach-proofs are used
under Apache-2.0. -/

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 4.
The integral permanent bound is from goldbach-proofs, Apache-2.0.
Rounding uses the least coefficient in a maximizing subset. -/

namespace PyramidCount
open Real Finset
noncomputable section

lemma top_set {I : Type} [Fintype I] (a : I → ℝ) {r : ℕ}
    (hr : 0 < r) (hm : r ≤ Fintype.card I) :
    ∃ S : Finset I, S.card = r ∧ ∃ t : ℝ,
      (∀ j ∈ S, t ≤ a j) ∧ (∀ j ∉ S, a j ≤ t) := by
  classical
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (show r ≤ (univ : Finset I).card by simpa using hm)
  have he : (powersetCard r (univ : Finset I)).Nonempty :=
    ⟨s, mem_powersetCard.mpr ⟨hs,hcard⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ (fun T => ∑ j ∈ T, a j) he
  have hsize := (mem_powersetCard.mp hS).2
  obtain ⟨i,hi,hlo⟩ := exists_min_image S a (card_pos.mp (by omega))
  refine ⟨S,hsize,a i,hlo,?_⟩
  intro j hj
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  have hm' := hmax (insert j (S.erase i)) (mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_notMem hj', card_erase_of_mem hi]; omega⟩)
  change ∑ k ∈ insert j (S.erase i), a k ≤ ∑ k ∈ S, a k at hm'
  rw [sum_insert hj', ← add_sum_erase S a hi] at hm'
  linarith

lemma round_linear {I : Type} [Fintype I] [DecidableEq I] (a w : I → ℝ)
    {r : ℕ} (hr : 0 < r) (hm : r ≤ Fintype.card I) {c : ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ c) (hs : ∑ j, w j = r * c) :
    ∃ S : Finset I, S.card = r ∧
      (∑ j, w j * a j) ≤ ∑ j, (if j ∈ S then c else 0) * a j := by
  obtain ⟨S,hS,t,hlo,hhi⟩ := top_set a hr hm
  let v (j : I) : ℝ := if j ∈ S then c else 0
  have hv : ∑ j, v j = r * c := by
    simp [v, hS]
  have h : (∑ j, w j * (a j - t)) ≤ ∑ j, v j * (a j - t) := by
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ S
    · rw [show v j = c by simp [v,hj]]
      exact mul_le_mul_of_nonneg_right (hw j).2 (sub_nonneg.mpr (hlo j hj))
    rw [show v j = 0 by simp [v,hj], zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw j).1 (sub_nonpos.mpr (hhi j hj))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, hv] at h
  exact ⟨S,hS,(sub_le_sub_iff_right _).mp h⟩

variable {n : ℕ}

def per (W : Fin n → Fin n → ℝ) := ∑ σ : Equiv.Perm (Fin n), ∏ i, W i (σ i)

def coef (W : Fin n → Fin n → ℝ) (i j : Fin n) :=
  ∑ σ : Equiv.Perm (Fin n), if σ i = j then ∏ k ∈ univ.erase i, W k (σ k) else 0

lemma expand_per (W V : Fin n → Fin n → ℝ) (i : Fin n) (h : ∀ k, k ≠ i → V k = W k) :
    per V = ∑ j, V i j * coef W i j := by
  simp only [coef, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  congr 1
  exact prod_congr rfl fun k hk => by rw [h k (mem_erase.mp hk).1]

lemma round_rows (W : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (r : Fin n → ℕ)
    (hr : ∀ i, 0 < r i) (hm : ∀ i, r i ≤ n) (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ c i)
    (hs : ∀ i, ∑ j, W i j = r i * c i) (T : Finset (Fin n)) :
    ∃ V : Fin n → Fin n → ℝ, per W ≤ per V ∧
      (∀ i ∈ T, ∃ S : Finset (Fin n), S.card = r i ∧ ∀ j, V i j = if j ∈ S then c i else 0) ∧
      ∀ i ∉ T, V i = W i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp,fun _ _ => rfl⟩
  | @insert i T hi ih =>
    obtain ⟨U,hu,hU,he⟩ := ih
    obtain ⟨S,hS,hbetter⟩ := round_linear (coef U i) (W i) (hr i) (by simpa using hm i) (hw i) (hs i)
    let V := Function.update U i (fun j => if j ∈ S then c i else 0)
    have hv (k) (hk : k ≠ i) : V k = U k := Function.update_of_ne hk _ _
    refine ⟨V,hu.trans ?_,?_,?_⟩
    · rw [expand_per U U i (fun _ _ => rfl), expand_per U V i hv, he i hi]
      simpa only [V, Function.update_self] using hbetter
    · intro k hk
      rcases mem_insert.mp hk with h|h
      · subst k
        exact ⟨S,hS,fun j => by simp [V]⟩
      have hn : k ≠ i := fun hki => hi (hki ▸ h)
      rw [hv k hn]
      exact hU k h
    · intro k hk
      rw [mem_insert, not_or] at hk
      rw [hv k hk.1, he k hk.2]

theorem per_rank (hn : 0 < n) (W : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (r : Fin n → ℕ)
    (hr : ∀ i, 0 < r i) (hm : ∀ i, r i ≤ n) (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ c i)
    (hs : ∀ i, ∑ j, W i j = r i * c i) :
    per W ≤ (∏ i, c i) * (∏ i, ((r i).factorial:ℝ) ^ (1 / (r i:ℝ))) := by
  obtain ⟨V,hv,hV,_⟩ := round_rows W c r hr hm hw hs univ
  choose S hS he using fun i => hV i (mem_univ i)
  let A (i j : Fin n) : ℕ := if j ∈ S i then 1 else 0
  have ha (i j) : A i j = 0 ∨ A i j = 1 := by unfold A; split <;> simp
  have hd (i) : ∑ j, A i j = r i := by simp [A, hS]
  have h : (∑ σ : Equiv.Perm (Fin n), ∏ i, (A i (σ i):ℝ)) ≤
      ∏ i, ((∑ j, A i j).factorial:ℝ) ^ (1 / ((∑ j, A i j : ℕ):ℝ)) := by
    convert Conjectures.Goldbach.Bregman1973MincPermanentUpperBound n hn A ha
      (fun i => by rw [hd]; exact hr i) using 1
    congr 2
    exact Subsingleton.elim _ _
  simp only [hd] at h
  have hc (i) : 0 ≤ c i := (hw i ⟨0,hn⟩).1.trans (hw i ⟨0,hn⟩).2
  refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => hc i)))
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  rw [← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun i _ => by rw [he]; simp [A])

theorem per_upper (W : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (r : ℕ)
    (hr : 0 < r) (hm : r ≤ n) (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ c i)
    (hs : ∀ i, ∑ j, W i j = r * c i) :
    per W ≤ (∏ i, c i) * ((r.factorial:ℝ) ^ (1 / (r:ℝ))) ^ n := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    per_rank (by omega : 0 < n) W c (fun _ => r) (fun _ => hr) (fun _ => hm) hw hs

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Both permanent inequalities are from the goldbach-proofs community, Apache-2.0. -/

namespace PyramidCount
open Real Finset
noncomputable section

variable {n : ℕ}

theorem per_lower (hn : 1 ≤ n) (P : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1) :
    exp (-(n:ℝ)) ≤ per P := by
  have h : (n.factorial:ℝ) / (n:ℝ)^n ≤ per P := by
    unfold per
    convert Conjectures.Goldbach.EgorychevFalikman1981VanDerWaerdenPermanent
      n hn P hp hr hc using 1
    congr 2
    exact Subsingleton.elim _ _
  refine le_trans ?_ h
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_div (by positivity) (by positivity), log_pow]
  linarith [(factorial_error n hn).1]

lemma scaled_row {s D : ℝ} {r : ℕ} (hs : 0 < s) (hd : 0 < D) (hr : 1 ≤ r) :
    s/r * ((r.factorial:ℝ) ^ (1/(r:ℝ))) ≤
      exp (D*s - 2 - log D + (1 + log r) / r) := by
  have hr' : (0:ℝ) < r := by positivity
  have hpow := rpow_pos_of_pos (by positivity : 0 < (r.factorial:ℝ)) (1 / (r:ℝ))
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul (by positivity) hpow.ne',
    log_div hs.ne' hr'.ne', log_rpow (by positivity)]
  have h := log_le_sub_one_of_pos (mul_pos hd hs)
  rw [log_mul hd.ne' hs.ne'] at h
  have hf := log_factorial_tangent r hr r hr'
  rw [sub_self, zero_div] at hf
  linarith

theorem per_envelope (W : Fin n → Fin n → ℝ) (r : ℕ) (D : ℝ)
    (hr : 1 ≤ r) (hm : r ≤ n) (hd : 0 < D)
    (hs : ∀ i, 0 < ∑ j, W i j)
    (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ (∑ k, W i k) / r) :
    per W ≤ exp (D * (∑ i, ∑ j, W i j) - n * (2 + log D) + n * ((1 + log r) / r)) := by
  let s i := ∑ j, W i j
  have hr' : (0:ℝ) < r := by positivity
  have h := per_upper W (fun i => s i / r) r hr hm hw
    (fun i => (mul_div_cancel₀ (s i) hr'.ne').symm)
  refine h.trans ?_
  let a := ((r.factorial:ℝ) ^ (1 / (r:ℝ)))
  have e : a ^ n = ∏ _ : Fin n, a := by simp
  change (∏ i, s i / r) * a ^ n ≤ _
  rw [e, ← prod_mul_distrib]
  calc
    _ ≤ ∏ i, exp (D*s i - 2 - log D + (1 + log r) / r) := by
      refine prod_le_prod₀ ?_ fun i _ => scaled_row (hs i) hd hr
      intro i _
      have : 0 < s i := hs i
      unfold a
      positivity
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold s
      congr 1
      ring

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 4.
The two permanent estimates used here come from goldbach-proofs, Apache-2.0. -/

namespace PyramidCount
open Real Finset
noncomputable section

variable {n : ℕ}

def mass (P : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) := ∏ i, P i (σ i)

lemma square_entry {D p a δ : ℝ} (hd : 0 < D) (hp : 0 ≤ p)
    (hδ : δ ≤ 1/2) (ha : a = 0 ∨ a = 1) (he : |D*p-a| ≤ δ*a) :
    p/2 ≤ D * p^2 ∧ (D*p)^2 ≤ 4 ∧
    D^2*p^2 ≤ 2*D*p - (1-δ^2)*a := by
  rw [abs_le] at he
  rcases ha with h|h
  · subst a
    have hz : D*p = 0 := by linarith
    have := (mul_eq_zero.mp hz).resolve_left hd.ne'
    subst p
    norm_num
  · subst a
    have h1 : 1/2 ≤ D*p := by linarith
    have h2 : D*p ≤ 2 := by linarith
    have h3 : (D*p-1)^2 ≤ δ^2 := by
      nlinarith [mul_nonneg (show 0 ≤ δ+(D*p-1) by linarith)
        (show 0 ≤ δ-(D*p-1) by linarith)]
    refine ⟨?_,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_right h1 hp]
    · nlinarith
    · linarith

lemma square_per (P A : Fin n → Fin n → ℝ) {D δ : ℝ}
    (hd : 0 < D) (hδ : δ ≤ 1/2) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (ha : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : ∀ i j, |D * P i j - A i j| ≤ δ * A i j) (hs : ∑ i, ∑ j, A i j = n * D)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hr3 : 8 * (r:ℝ) ≤ D) :
    (∑ σ : Equiv.Perm (Fin n), mass P σ ^ 2) ≤
      exp (n * (-log D - 1 + δ^2 + (1 + log r) / r)) := by
  let W i j := P i j ^ 2
  have h (i j) := square_entry hd (hp i j) hδ (ha i j) (he i j)
  have hrow (i : Fin n) : 1/2 ≤ D * ∑ j, W i j := by
    have t := sum_le_sum (s := univ) fun j _ => (h i j).1
    rw [← sum_div, hr, ← mul_sum] at t
    exact t
  have hl (i : Fin n) : 0 < ∑ j, W i j := by
    by_contra! hle
    linarith [hrow i, mul_nonpos_of_nonneg_of_nonpos hd.le hle]
  have hw (i j : Fin n) : 0 ≤ W i j ∧ W i j ≤ (∑ k, W i k) / r := by
    have h0 : 0 ≤ W i j := sq_nonneg _
    refine ⟨h0, (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr ?_⟩
    apply le_of_mul_le_mul_left _ hd
    have h1 : D ^ 2 * W i j ≤ 4 := by simpa [W, mul_pow] using (h i j).2.1
    linarith only [h1, hrow i, mul_le_mul_of_nonneg_right hr3 (mul_nonneg hd.le h0)]
  have hu : D * (∑ i, ∑ j, W i j) ≤ n * (1 + δ^2) := by
    have t := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => (h i j).2.2
    simp only [sum_sub_distrib, ← mul_sum, hr, hs, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at t
    apply le_of_mul_le_mul_left _ hd
    unfold W
    linarith
  have hper : (∑ σ : Equiv.Perm (Fin n), mass P σ ^ 2) = per W := by
    simp only [mass, per, W, prod_pow]
  rw [hper]
  exact (per_envelope W r D hr1 hr2 hd hl hw).trans (exp_le_exp.mpr (by linarith))

theorem many_matchings (P A : Fin n → Fin n → ℝ) {D δ : ℝ}
    (hd : 0 < D) (hδ : δ ≤ 1/2) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : ∀ i j, |D * P i j - A i j| ≤ δ * A i j) (hs : ∑ i, ∑ j, A i j = n * D)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hr3 : 8 * (r:ℝ) ≤ D)
    (S : Finset (Equiv.Perm (Fin n))) (hm : per P ≤ 2 * ∑ σ ∈ S, mass P σ) :
    exp (n * (log D - 1 - δ^2 - (1 + log r) / r)) ≤ 4 * S.card := by
  have hl := (per_lower (hr1.trans hr2) P hp hr hc).trans hm
  have hu := square_per P A hd hδ hp hr ha he hs hr1 hr2 hr3
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (mass P)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsmall := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun σ _ _ => sq_nonneg (mass P σ))).trans hu
  let B := n * (-log D - 1 + δ^2 + (1 + log r) / r)
  apply le_of_mul_le_mul_right _ (exp_pos B)
  rw [← exp_add, show n * (log D - 1 - δ^2 - (1 + log r) / r) + B =
    -(n:ℝ) + (-(n:ℝ)) by unfold B; ring, exp_add, ← sq]
  have h2 := pow_le_pow_left₀ (exp_pos _).le hl 2
  have h3 : _ ≤ S.card * exp B :=
    hcs.trans (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
  linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, sections 3 and 4.
Uses the goldbach-proofs community permanent bounds, Apache-2.0. -/

namespace PyramidCount
open Finset Real
noncomputable section

variable {n : ℕ}

def allowed (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) := ∀ i, A i (σ i) = 1

def divided (A : Fin n → Fin n → ℝ) (D : ℝ) (i j : Fin n) := A i j / D

theorem balanced_matchings (A : Fin n → Fin n → ℝ) {D δ η c : ℝ} {r : ℕ}
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hs : ∑ i, ∑ j, A i j = n * D)
    (hr : Flat (divided A D) (η * δ)) (hc : Flat (Function.swap (divided A D)) (η * δ))
    (he : Expands (divided A D) c) (hη : 0 < η) (hη' : η ≤ 1/100) (hcn : 100 * η ≤ c)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hr3 : 8 * (r:ℝ) ≤ D) :
    ∃ P : Fin n → Fin n → ℝ,
      (∀ i j, 0 ≤ P i j ∧ P i j ≤ 2/D) ∧
      (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧
      exp (-(n:ℝ)) ≤ per P ∧
      (∀ σ, ¬allowed A σ → mass P σ = 0) ∧
      ∀ S : Finset (Equiv.Perm (Fin n)), per P ≤ 2 * ∑ σ ∈ S, mass P σ →
        exp (n * (log D - 1 - δ^2 - (1 + log r) / r)) ≤ 4 * S.card := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hr3
  have hw (i j) : 0 ≤ divided A D i j := by
    unfold divided
    rcases ha i j with h|h <;> rw [h] <;> positivity
  obtain ⟨P,hp,hrow,hcol⟩ := balance hw hr hc he hη hη' hcn hδ (by linarith)
  have hp0 (i j) := (hp i j).1
  have hbound (i j) : |D * P i j - A i j| ≤ δ * A i j := by
    have h := mul_le_mul_of_nonneg_left (hp i j).2 hd.le
    unfold divided at h
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_sub,
      mul_div_cancel₀ _ hd.ne', mul_left_comm, mul_div_cancel₀ _ hd.ne'] at h
    exact h
  refine ⟨P,?_, hrow,hcol,per_lower (hr1.trans hr2) P hp0 hrow hcol,?_,
    many_matchings P A hd hδ' hp0 hrow hcol ha hbound hs hr1 hr2 hr3⟩
  · intro i j
    refine ⟨hp0 i j, (le_div_iff₀ hd).mpr ?_⟩
    have h := (abs_le.mp (hbound i j)).2
    rcases ha i j with h'|h' <;> rw [h'] at h <;> linarith
  · intro σ hσ
    unfold allowed at hσ
    push Not at hσ
    obtain ⟨i,hi⟩ := hσ
    have hz := (ha i (σ i)).resolve_right hi
    have h := hbound i (σ i)
    rw [hz, sub_zero, mul_zero, abs_nonpos_iff] at h
    exact prod_eq_zero (mem_univ i) ((mul_eq_zero.mp h).resolve_left hd.ne')

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 4.
The complementary minor is kept in the ambient square with singleton rows.
The underlying permanent bounds are from goldbach-proofs, Apache-2.0. -/

namespace PyramidCount
open Finset Real
noncomputable section
variable {n : ℕ}

def weightOn (P : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (f : Fin n → Fin n) :=
  ∏ i ∈ S, P i (f i)

lemma weightOn_nonneg {P : Fin n → Fin n → ℝ} (hp : ∀ i j, 0 ≤ P i j)
    (S : Finset (Fin n)) (f : Fin n → Fin n) : 0 ≤ weightOn P S f :=
  prod_nonneg fun _ _ => hp _ _

lemma minor_total {P : Fin n → Fin n → ℝ} {a : ℝ}
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (hp : ∀ i j, P i j ≤ a) (S T : Finset (Fin n)) (ht : T.card = S.card) :
    (∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, P i j) ≤ (n:ℝ) - 2*S.card + S.card^2*a := by
  have hx : (∑ i ∈ S, ∑ j ∈ T, P i j) ≤ S.card^2*a := by
    have h := sum_le_sum (s := S) fun i _ => sum_le_sum (s := T) fun j _ => hp i j
    simp only [sum_const,nsmul_eq_mul,ht] at h
    linarith
  have h1 : (∑ i ∈ Sᶜ, ∑ j ∈ T, P i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, P i j) = Sᶜ.card := by
    rw [← sum_add_distrib]
    simp only [sum_add_sum_compl, hr, sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ i ∈ S, ∑ j ∈ T, P i j) + (∑ i ∈ Sᶜ, ∑ j ∈ T, P i j) = S.card := by
    rw [sum_add_sum_compl, sum_comm]
    simp [hc,ht]
  have h3 : (Sᶜ.card:ℝ) + S.card = n := by
    rw [← Nat.cast_add, card_compl_add_card, Fintype.card_fin]
  linarith

theorem prescribed_mass (P : Fin n → Fin n → ℝ) {r : ℕ} {a : ℝ}
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (hp : ∀ i j, 0 ≤ P i j ∧ P i j ≤ a)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hr3 : r * a ≤ 1/2)
    (S : Finset (Fin n)) (hs : S.card * a ≤ 1/2)
    (F : Finset (Equiv.Perm (Fin n))) (f : Fin n → Fin n)
    (hf : ∀ σ ∈ F, ∀ i ∈ S, σ i = f i) :
    (∑ σ ∈ F, mass P σ) ≤ weightOn P S f *
      exp (-(n:ℝ) + S.card^2*a + n * ((1 + log r) / r)) := by
  have h0 (i j) := (hp i j).1
  have hr' : (0:ℝ) < r := by positivity
  have hw := weightOn_nonneg h0 S f
  rcases F.eq_empty_or_nonempty with hF|⟨τ,hτ⟩
  · rw [hF, sum_empty]
    positivity
  let T := S.image τ
  have ht : T.card = S.card := card_image_of_injective _ τ.injective
  let s (i : Fin n) := ∑ j ∈ Tᶜ, P i j
  have hs1 (i : Fin n) : 1/2 ≤ s i := by
    have h := sum_le_sum (s := T) fun j _ => (hp i j).2
    rw [sum_const, nsmul_eq_mul, ht] at h
    have h' := sum_add_sum_compl T (P i)
    rw [hr] at h'
    unfold s
    linarith
  let W (i j : Fin n) : ℝ :=
    if i ∈ S then (if j = f i then 1 else 0) else (if j ∈ Tᶜ then P i j else 0)
  let c i : ℝ := if i ∈ S then 1 else s i / r
  let R i : ℕ := if i ∈ S then 1 else r
  have hw0 (i j) : 0 ≤ W i j ∧ W i j ≤ c i := by
    have h : a ≤ s i / r := by rw [le_div_iff₀ hr']; linarith [hs1 i]
    unfold W c
    split_ifs <;> constructor <;> linarith [(hp i j).1,(hp i j).2]
  have hw1 (i) : ∑ j, W i j = R i * c i := by
    by_cases hi : i ∈ S
    · simp [W, R, c, hi]
    · simp only [W, R, c, hi, ↓reduceIte, mul_div_cancel₀ _ hr'.ne', s]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have he (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) : mass P σ = weightOn P S f * mass W σ := by
    have h1 (i) (hi : i ∈ S) : W i (σ i) = 1 := by simp [W,hi,hf σ hσ i hi]
    have h2 (i) (hi : i ∈ Sᶜ) : W i (σ i) = P i (σ i) := by
      have hz : σ i ∈ Tᶜ := by
        apply mem_compl.mpr
        intro h
        obtain ⟨k,hk,hki⟩ := mem_image.mp h
        have heq : k = i := σ.injective (by rw [hf σ hσ k hk, ← hf τ hτ k hk, hki])
        exact mem_compl.mp hi (heq ▸ hk)
      simp [W,mem_compl.mp hi,mem_compl.mp hz]
    unfold mass weightOn
    rw [← prod_mul_prod_compl S (fun i => P i (σ i)),
      ← prod_mul_prod_compl S (fun i => W i (σ i)), prod_eq_one h1, one_mul]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [hf σ hσ i hi]
    · exact (prod_congr rfl h2).symm
  have hper : (∑ σ ∈ F, mass P σ) ≤ weightOn P S f * per W := by
    rw [sum_congr rfl he, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun σ _ _ => prod_nonneg fun i _ => (hw0 i (σ i)).1)) hw
  have hrank := per_rank (by omega : 0 < n) W c R
    (fun i => by unfold R; split <;> omega) (fun i => by unfold R; split <;> omega) hw0 hw1
  refine hper.trans (mul_le_mul_of_nonneg_left (hrank.trans ?_) hw)
  let g (i : Fin n) := c i * ((R i).factorial:ℝ) ^ (1 / (R i:ℝ))
  rw [← prod_mul_distrib, ← prod_mul_prod_compl S g]
  have hg (i) (hi : i ∈ S) : g i = 1 := by simp [g,c,R,hi]
  rw [prod_eq_one hg, one_mul]
  have hpos (i) : 0 < s i := by linarith [hs1 i]
  calc
    _ ≤ ∏ i ∈ Sᶜ, exp (s i - 2 + (1 + log r)/r) := by
      apply prod_le_prod₀
      · intro i hi
        simp only [g,c,R,mem_compl.mp hi,↓reduceIte]
        have := hpos i
        positivity
      · intro i hi
        simpa [g,c,R,mem_compl.mp hi] using scaled_row (hpos i) zero_lt_one hr1
    _ ≤ _ := by
      rw [← Real.exp_sum, exp_le_exp, sum_add_distrib, sum_sub_distrib, sum_const,
        sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have ht' : (∑ i ∈ Sᶜ, s i) ≤ (n:ℝ) - 2*S.card + S.card^2*a :=
        minor_total hr hc (fun i j => (hp i j).2) S T ht
      have h3 : (Sᶜ.card:ℝ) + S.card = n := by
        rw [← Nat.cast_add, card_compl_add_card, Fintype.card_fin]
      have h4 : 0 ≤ (1 + log r) / r := by
        have := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr1)
        positivity
      linarith [mul_le_mul_of_nonneg_right (show (Sᶜ.card:ℝ) ≤ n by
        linarith [Nat.cast_nonneg (α := ℝ) S.card]) h4]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
An ordered exploration of short returns replaces enumeration of unordered
families of cycles. At each step only the last edge costs a maximum entry. -/

namespace PyramidCount
open Finset Real
noncomputable section
variable {n : ℕ}

def closes (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    ℕ → Finset (Fin n) → Fin n → Prop
  | 0, _, _ => False
  | k+1, S, i => i ∉ S ∧ (σ i = z ∨ closes σ z k (insert i S) (σ i))

def cylinder (P : Fin n → Fin n → ℝ) (Ω : Finset (Equiv.Perm (Fin n)))
    (d : ℕ) (B : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (f : Fin n → Fin n), S.card ≤ d →
    ∀ F ⊆ Ω, (∀ σ ∈ F, ∀ i ∈ S, σ i = f i) →
      (∑ σ ∈ F, mass P σ) ≤ weightOn P S f * B

set_option maxHeartbeats 800000 in
lemma return_mass (P : Fin n → Fin n → ℝ) {Ω : Finset (Equiv.Perm (Fin n))}
    {B a : ℝ} {d : ℕ} (hb : 0 ≤ B) (ha : 0 ≤ a)
    (hp : ∀ i j, 0 ≤ P i j ∧ P i j ≤ a) (hr : ∀ i, ∑ j, P i j = 1)
    (hu : cylinder P Ω d B) (z : Fin n) (k : ℕ)
    (S : Finset (Fin n)) (f : Fin n → Fin n) (hd : S.card + k ≤ d)
    (F : Finset (Equiv.Perm (Fin n))) (hf : F ⊆ Ω)
    (fixes : ∀ σ ∈ F, ∀ i ∈ S, σ i = f i) (i : Fin n)
    (h : ∀ σ ∈ F, closes σ z k S i) :
    (∑ σ ∈ F, mass P σ) ≤ weightOn P S f * B * (k * a) := by
  classical
  induction k generalizing S f F i with
  | zero =>
    have he : F = ∅ := eq_empty_iff_forall_notMem.mpr fun σ hσ => h σ hσ
    simp [he]
  | succ k ih =>
    have hw := weightOn_nonneg (fun i j => (hp i j).1) S f
    rcases F.eq_empty_or_nonempty with he|⟨τ,hτ⟩
    · rw [he,sum_empty]
      positivity
    have hi : i ∉ S := (show i ∉ S ∧ _ from h τ hτ).1
    let G (j : Fin n) := F.filter (fun σ => σ i = j)
    have split (j : Fin n) :
        (∑ σ ∈ G j, mass P σ) ≤
          (if j = z then weightOn P S f * B * a else 0) +
          P i j * (weightOn P S f * B * (k*a)) := by
      let g := Function.update f i j
      have hf' : G j ⊆ Ω := (filter_subset _ F).trans hf
      have he' (σ) (hσ : σ ∈ G j) (l) (hl : l ∈ insert i S) : σ l = g l := by
        obtain ⟨h1,h2⟩ := mem_filter.mp hσ
        rcases mem_insert.mp hl with rfl|hl
        · simp [g,h2]
        · rw [show g l = f l from Function.update_of_ne (by rintro rfl; contradiction) _ _]
          exact fixes σ h1 l hl
      have hw' : weightOn P (insert i S) g = P i j * weightOn P S f := by
        unfold weightOn
        rw [prod_insert hi, show g i = j from Function.update_self _ _ _]
        congr 1
        exact prod_congr rfl fun l hl => by
          rw [show g l = f l from Function.update_of_ne (by rintro rfl; contradiction) _ _]
      have hd' : (insert i S).card + k ≤ d := by rw [card_insert_of_notMem hi]; omega
      have hj := (hp i j).1
      by_cases hz : j = z
      · refine (hu (insert i S) g (by omega) _ hf' he').trans ?_
        rw [hw', ite_eq_left hz]
        apply le_add_of_le_of_nonneg _ (by positivity)
        linarith [mul_le_mul_of_nonneg_right (hp i j).2 (mul_nonneg hw hb)]
      · have hg (σ) (hσ : σ ∈ G j) : closes σ z k (insert i S) j := by
          obtain ⟨h1,h2⟩ := mem_filter.mp hσ
          have hh := h σ h1
          rw [closes,h2] at hh
          exact hh.2.resolve_left hz
        refine (ih _ g hd' _ hf' he' j hg).trans ?_
        rw [hw', ite_eq_right hz]
        exact le_of_eq (by ring)
    have ht := sum_le_sum (s := univ) fun j _ => split j
    have hsum : (∑ j, ∑ σ ∈ G j, mass P σ) = ∑ σ ∈ F, mass P σ :=
      sum_fiberwise_of_maps_to (s := F) (t := univ) (g := fun σ : Equiv.Perm (Fin n) => σ i) (fun _ _ => mem_univ _) (mass P)
    rw [hsum, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ z), ← sum_mul, hr] at ht
    push_cast
    linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Estimate the weight of permutations with many short returns by repeatedly
choosing a new starting vertex. -/

namespace PyramidCount
open Finset Real
noncomputable section
variable {n : ℕ}

def Few (σ : Equiv.Perm (Fin n)) (b : ℕ) : Prop :=
  ∃ S Z : Finset (Fin n), S.card ≤ b*b ∧ Z.card ≤ b*b ∧
    ∀ i ∉ Z, ¬ closes σ i b S i

open scoped Classical
lemma return_count {σ : Equiv.Perm (Fin n)} {b : ℕ} (h : ¬Few σ b)
    (S : Finset (Fin n)) (hs : S.card ≤ b*b) :
    b*b ≤ (univ.filter (fun i => closes σ i b S i)).card := by
  classical
  by_contra! he
  refine h ⟨S,_,hs,he.le,?_⟩
  exact fun i hi hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)

lemma cylinder_step {P : Fin n → Fin n → ℝ} {Ω : Finset (Equiv.Perm (Fin n))}
    {B a : ℝ} {d b : ℕ} (hb : 0 ≤ B) (ha : 0 ≤ a)
    (hp : ∀ i j, 0 ≤ P i j ∧ P i j ≤ a) (hr : ∀ i, ∑ j, P i j = 1)
    (hbad : ∀ σ ∈ Ω, ¬Few σ b)
    (hu : cylinder P Ω (d+b) B) (hd : d ≤ b*b)
    (hb0 : 0 < b) (hs : 4*n*a ≤ b) :
    cylinder P Ω d (B/4) := by
  classical
  intro S f hS F hf fixes
  let G (i : Fin n) := F.filter (fun σ => closes σ i b S i)
  have hx (i : Fin n) : (∑ σ ∈ G i, mass P σ) ≤ weightOn P S f * B * (b * a) :=
    return_mass P hb ha hp hr hu i b S f (by omega) (G i) ((filter_subset _ _).trans hf)
      (fun σ h => fixes σ (mem_filter.mp h).1) i (fun σ h => (mem_filter.mp h).2)
  have hlow : (b:ℝ)^2 * (∑ σ ∈ F, mass P σ) ≤ ∑ i, ∑ σ ∈ G i, mass P σ := by
    simp only [G,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro σ hσ
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => (hp i (σ i)).1)
    rw [sq]
    exact_mod_cast return_count (hbad σ (hf hσ)) S (hS.trans hd)
  have hh := hlow.trans (sum_le_sum fun i _ => hx i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have h0 := weightOn_nonneg (fun i j => (hp i j).1) S f
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b:ℝ)^2)
  linarith only [hh, mul_le_mul_of_nonneg_left hs
    (show 0 ≤ weightOn P S f * B * b by positivity)]

theorem few_weight {P : Fin n → Fin n → ℝ} {a : ℝ} {r b : ℕ}
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (hp : ∀ i j, 0 ≤ P i j ∧ P i j ≤ a)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hr3 : r * a ≤ 1/2)
    (ha : 0 ≤ a) (hb0 : 0 < b) (hs : 4*n*a ≤ b)
    (hsize : ((b*b:ℕ):ℝ)^2 * a ≤ 1/2)
    (hcost : 2 + n * ((1 + log r)/r) ≤ (b:ℝ))
    (Ω : Finset (Equiv.Perm (Fin n))) (hbad : ∀ σ ∈ Ω, ¬Few σ b) :
    2 * (∑ σ ∈ Ω, mass P σ) ≤ exp (-(n:ℝ)) := by
  let B := -(n:ℝ) + 1/2 + n * ((1 + log r) / r)
  have cyl (j d : ℕ) (hd : d + j*b ≤ b*b) :
      cylinder P Ω d (exp (B - j)) := by
    induction j generalizing d with
    | zero =>
      simp only [Nat.cast_zero,sub_zero]
      intro S f hS F _ h
      have hle : (S.card:ℝ) ≤ ((b*b:ℕ):ℝ) := by exact_mod_cast (show S.card ≤ b*b by omega)
      have h1 : S.card*a ≤ 1/2 := by
        have h2 : (1:ℝ) ≤ ((b*b:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hb0 hb0
        exact le_trans (mul_le_mul_of_nonneg_right (hle.trans (by nlinarith)) ha) hsize
      have h3 : (S.card:ℝ)^2 * a ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (by gcongr) ha).trans hsize
      refine (prescribed_mass P hr hc hp hr1 hr2 hr3 S h1 F f h).trans ?_
      apply mul_le_mul_of_nonneg_left _ (weightOn_nonneg (fun i j => (hp i j).1) S f)
      exact exp_le_exp.mpr (by unfold B; linarith)
    | succ j ih =>
      rw [Nat.succ_mul] at hd
      have prev := ih (d+b) (by omega)
      have step := cylinder_step (exp_pos _).le ha hp hr hbad prev (by omega) hb0 hs
      intro S f hS F hF h
      refine (step S f hS F hF h).trans (mul_le_mul_of_nonneg_left ?_
        (weightOn_nonneg (fun i j => (hp i j).1) S f))
      rw [Nat.cast_succ, ← sub_sub, exp_sub (B-j) 1]
      exact div_le_div_of_nonneg_left (exp_pos (B-j)).le (exp_pos 1) (show exp 1 ≤ 4 by linarith [exp_one_lt_d9])
  have h := cyl b 0 (by omega) ∅ id (by simp) Ω (Subset.refl _) (by simp)
  simp only [weightOn,prod_empty,one_mul] at h
  calc
    _ ≤ exp 1 * exp (B-b) := by
      have h1 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; unfold B; linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The two injections allow arbitrary balanced deletions and relabellings. -/

namespace PyramidCount
open Finset Real Filter
noncomputable section
variable {n m : ℕ}

lemma edge_symm (i j : Fin m) : edge i j = edge j i := by
  unfold edge evenLabel oddLabel
  congr 1
  omega

lemma edge_values (i j : Fin m) : edge i j = 0 ∨ edge i j = 1 := by
  unfold edge indicator
  split <;> simp

lemma edge_sum_bound (i : Fin m) (Y : Finset (Fin m)) :
    (∑ j ∈ Y, edge i j) ≤ Y.card := by
  calc
    _ ≤ ∑ _j ∈ Y, (1:ℝ) := by
      exact sum_le_sum fun j _ => by rcases edge_values i j with h|h <;> simp [h]
    _ = _ := by simp

lemma edge_block_symm (X Y : Finset (Fin m)) : block edge X Y = block edge Y X := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => edge_symm i j

lemma edge_delete_bound {L : ℝ} (hl : 0 < L)
    (h : ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
      (X.card:ℝ)*Y.card/4 ≤ L * block edge X Y)
    (X Y : Finset (Fin m)) (hx : X.card ≤ Y.card) (hy : Y.card ≤ n)
    (hm : n ≤ m) (hs : n ≤ X.card + Y.card)
    (hd : L * ((m:ℝ)-n) ≤ m/40) :
    (m:ℝ) * X.card / 10 ≤ L * block edge X Y := by
  obtain ⟨Z,hz,_,hsize⟩ := exists_subsuperset_card_eq (subset_univ Y)
    (show Y.card ≤ Y.card + (m-n) by omega) (by rw [card_univ, Fintype.card_fin]; omega)
  have hc := h X Z (by omega)
  have hb : block edge X Z ≤ X.card * ((m:ℝ)-n) + block edge X Y := by
    have he : ((Z \ Y).card : ℝ) = (m:ℝ)-n := by
      rw [card_sdiff_of_subset hz, show Z.card-Y.card = m-n by omega, Nat.cast_sub hm]
    have hh : block edge X (Z \ Y) + block edge X Y = block edge X Z := by
      unfold block
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_sdiff hz
    rw [← hh, ← he]
    exact add_le_add_left (by
      simpa only [sum_const, nsmul_eq_mul, block] using
        sum_le_sum (s := X) fun i _ => edge_sum_bound i (Z \ Y)) _
  have he : (m:ℝ) ≤ 2*Z.card := by exact_mod_cast (show m ≤ 2*Z.card by omega)
  have hp : 0 ≤ (X.card:ℝ) := by positivity
  linarith only [hc, mul_le_mul_of_nonneg_left hb hl.le, mul_le_mul_of_nonneg_left hd hp,
    mul_le_mul_of_nonneg_left he hp]

def subgraph (u v : Fin n ↪ Fin m) (i j : Fin n) := edge (u i) (v j)

lemma subgraph_block (u v : Fin n ↪ Fin m) (X Y : Finset (Fin n)) :
    block (subgraph u v) X Y = block edge (X.map u) (Y.map v) := by
  simp only [block, sum_map, subgraph]

theorem deletion_expansion :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, ∀ (u v : Fin n ↪ Fin m) (D : ℝ),
      0 < D → Real.log (4*(m:ℝ))*D ≤ 3*m →
      Real.log (4*(m:ℝ))*((m:ℝ)-n) ≤ m/40 →
      Expands (divided (subgraph u v) D) (1/50) := by
  filter_upwards [prime_cut, eventually_ge_atTop 1] with m h hm
  intro n hn u v D hd hD hdel X Y hs
  rw [Fintype.card_fin] at hs
  have hl : 0 < log (4*(m:ℝ)) := log_pos (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have hx : X.card ≤ n := by simpa using card_le_univ X
  have hy : Y.card ≤ n := by simpa using card_le_univ Y
  have hc : (m:ℝ) * (min X.card Y.card:ℕ) / 10 ≤
      log (4*(m:ℝ)) * block (subgraph u v) X Y := by
    rw [subgraph_block]
    rcases le_total X.card Y.card with hxy|hxy
    · rw [min_eq_left hxy]
      simpa only [card_map] using edge_delete_bound hl h (X.map u) (Y.map v)
        (by simpa) (by simpa) hn (by simpa) hdel
    · rw [min_eq_right hxy, edge_block_symm]
      simpa only [card_map] using edge_delete_bound hl h (Y.map v) (X.map u)
        (by simpa) (by simpa) hn (by simpa only [card_map, add_comm] using hs) hdel
  have he : block (divided (subgraph u v) D) X Y = block (subgraph u v) X Y / D := by
    simp only [block, divided, ← sum_div]
  rw [he, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hl
  have ht : 0 ≤ ((min X.card Y.card:ℕ):ℝ) := by positivity
  linarith only [hc, mul_le_mul_of_nonneg_right hD ht, mul_nonneg (Nat.cast_nonneg m) ht]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Relate the two parity copies to the square matrix with its closing column. -/

namespace PyramidCount
open Finset Filter
noncomputable section

variable {m : ℕ}

def lo (i : Fin m) : Fin (2*m) := ⟨2*i.val, by omega⟩
def hi (i : Fin m) : Fin (2*m) := ⟨2*i.val+1, by omega⟩

lemma grouped (f : Fin (2*m) → ℝ) :
    (∑ i, f i) = ∑ j : Fin m, (f (lo j) + f (hi j)) := by
  let g (k : ℕ) := if h : k < 2*m then f ⟨k,h⟩ else 0
  have hg (i : Fin (2*m)) : g i.val = f i := by simp [g, i.isLt]
  have h (n : ℕ) :
      (∑ i ∈ range (2*n), g i) = ∑ j ∈ range n, (g (2*j) + g (2*j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ _ n, add_assoc]
  specialize h m
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [hg, show ∀ j : Fin m, g (2*j.val) = f (lo j) from fun j => hg (lo j),
    show ∀ j : Fin m, g (2*j.val+1) = f (hi j) from fun j => hg (hi j)] using h

lemma arc_pair_lo (i j : Fin m) :
    (arc (lo i) (lo j):ℝ) + arc (lo i) (hi j) =
      edge i j + if j.val = 0 then 1 else 0 := by
  have he : (lo i).val + (hi j).val + 2 = evenLabel i + oddLabel j := by
    unfold lo hi evenLabel oddLabel
    simp
    omega
  have h0 : (hi j).val ≠ 0 := by simp [hi]
  have h : (lo j).val = 0 ∨ Nat.Prime ((lo i).val + (lo j).val + 2) ↔ j.val = 0 := by
    change 2*j.val = 0 ∨ Nat.Prime (2*i.val + 2*j.val + 2) ↔ _
    constructor
    · rintro (h|h)
      · omega
      have := h.eq_two_or_odd
      omega
    · exact fun h => Or.inl (by omega)
  simp only [arc, he, h0, false_or, h, edge, indicator, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  rw [add_comm]

lemma arc_pair_hi (i j : Fin m) :
    let b : ℝ := (arc (hi i) (lo j):ℝ) + arc (hi i) (hi j)
    edge i j ≤ b ∧ b ≤ edge i j + if j.val = 0 then 1 else 0 := by
  have he : (hi i).val + (lo j).val + 2 = evenLabel i + oddLabel j := by
    simp [hi,lo,evenLabel,oddLabel]
    omega
  have h0 : (hi j).val ≠ 0 := by simp [hi]
  have hn : ¬ Nat.Prime ((hi i).val + (hi j).val + 2) := by
    intro h
    have hx := h.eq_two_or_odd
    simp only [hi] at hx
    omega
  have h : (lo j).val = 0 ↔ j.val = 0 := by simp [lo]
  simp only [arc, he, h0, hn, h, false_or, edge, indicator, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_one, ↓reduceIte, add_zero]
  split_ifs <;> grind

def rowSize (i : Fin m) := ∑ j, edge i j

lemma row_size_comparison (i : Fin m) :
    (degree (lo i):ℝ) = rowSize i + 1 ∧
    rowSize i ≤ degree (hi i) ∧ (degree (hi i):ℝ) ≤ rowSize i + 1 := by
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hz (j : Fin m) : j.val = 0 ↔ j = z := by rw [Fin.ext_iff]
  have h : (∑ j : Fin m, if j.val = 0 then (1:ℝ) else 0) = 1 := by simp [hz]
  have he (k : Fin (2*m)) :
      (degree k:ℝ) = ∑ j : Fin m, ((arc k (lo j):ℝ) + arc k (hi j)) := by
    rw [degree, Nat.cast_sum]
    exact grouped _
  rw [he, he]
  refine ⟨?_,sum_le_sum (fun j _ => (arc_pair_hi i j).1),?_⟩
  · simp only [arc_pair_lo, sum_add_distrib, h, rowSize]
  · have hu := sum_le_sum (s := univ) (fun j _ => (arc_pair_hi i j).2)
    conv_rhs at hu => rw [sum_add_distrib, h]
    exact hu

lemma total_comparison (m : ℕ) :
    2 * (∑ i : Fin m, rowSize i) ≤ ∑ k : Fin (2*m), (degree k:ℝ) ∧
    (∑ k : Fin (2*m), (degree k:ℝ)) ≤ 2 * (∑ i : Fin m, rowSize i) + 2*m := by
  rw [grouped]
  have h (i : Fin m) : 2 * rowSize i ≤ (degree (lo i):ℝ) + degree (hi i) ∧
      (degree (lo i):ℝ) + degree (hi i) ≤ 2 * rowSize i + 2 := by
    obtain ⟨h1,h2,h3⟩ := row_size_comparison i
    constructor <;> linarith
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (h i).1
  · have h' := sum_le_sum (s := univ) fun i _ => (h i).2
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h' ⊢
    linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The log scale is taken at the right end of the prime sum interval. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section
variable {m n : ℕ}

def height (m : ℕ) := scale (2*m)
def mean (u v : Fin n ↪ Fin m) := (∑ i, ∑ j, subgraph u v i j) / n

lemma height_eq (m : ℕ) : height m = log (4*(m:ℝ)) := by
  unfold height scale
  push_cast
  congr 1
  ring

lemma twice_tendsto : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
  tendsto_atTop_mono (fun m => show m ≤ 2*m by omega) tendsto_id

lemma height_large :
    ∀ᶠ m : ℕ in atTop, 200000 ≤ height m ∧ height m ^ 4 ≤ 2 * (m:ℝ) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp twice_tendsto
  filter_upwards [twice_tendsto.eventually scale_eventually, h.eventually_ge_atTop 200000]
    with m hs hl
  refine ⟨?_,by simpa only [height, Nat.cast_mul, Nat.cast_ofNat] using hs.2⟩
  rw [height_eq]
  change 200000 ≤ log ((2*m:ℕ):ℝ) at hl
  apply hl.trans
  by_cases hm : m = 0
  · simp [hm]
  apply log_le_log (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma full_row :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin m,
      |height m ^ 2 * rowSize i - 2 * m * height m| ≤ 5 * (m:ℝ) := by
  filter_upwards [twice_tendsto.eventually degree_expansion,height_large] with m h hs
  intro i
  have hd := abs_le.mp (h (lo i))
  have hc := corr_bounds (show (lo i).val+1 ≤ 2*m from (lo i).isLt)
  rw [← height, Nat.cast_mul, Nat.cast_ofNat, (row_size_comparison i).1] at hd
  push_cast at hc
  have hh := hs.1
  have hp : 0 < height m := by linarith
  have hm : 0 ≤ (m:ℝ) := by positivity
  have h3 : height m ^ 3 ≤ 2*m := by
    linarith [hs.2, mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 3)]
  have hb := mul_le_mul_of_nonneg_right hh hm
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [hd, h3, hb, hm, pow_nonneg hp.le 3, mul_nonneg hp.le hc.1, mul_le_mul_of_nonneg_left hc.2 hp.le]

lemma row_deletion (i : Fin m) (v : Fin n ↪ Fin m) :
    rowSize i - ((m:ℝ)-n) ≤ ∑ j, edge i (v j) ∧
    (∑ j, edge i (v j)) ≤ rowSize i := by
  let S := univ.map v
  have he : (∑ j, edge i (v j)) = ∑ j ∈ S, edge i j := by simp [S]
  have hc : (Sᶜ.card:ℝ) = (m:ℝ)-n := by
    have h := card_compl_add_card S
    simp only [S,card_map,card_univ,Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    exact_mod_cast h
  have hl := edge_sum_bound i Sᶜ
  rw [he,rowSize,← sum_add_sum_compl S]
  have hz : 0 ≤ ∑ j ∈ Sᶜ, edge i j :=
    sum_nonneg fun j _ => by rcases edge_values i j with h|h <;> simp [h]
  constructor <;> linarith

lemma sub_rows :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, height m ^ 3 * ((m:ℝ)-n) ≤ m →
      ∀ u v : Fin n ↪ Fin m, ∀ i,
        |height m ^ 2 * (∑ j, subgraph u v i j) - 2*m*height m| ≤ 6 * (m:ℝ) := by
  filter_upwards [full_row, height_large] with m h hs
  intro n hn hdel u v i
  have ht : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast hn)
  have hv := row_deletion (u i) v
  have hl : 1 ≤ height m := by linarith [hs.1]
  have h2 := sq_nonneg (height m)
  have h3 : height m ^ 2 ≤ height m ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left hl h2]
  have hd := mul_le_mul_of_nonneg_right h3 ht
  rw [abs_le]
  unfold subgraph
  constructor <;> linarith only [hd,hdel,abs_le.mp (h (u i)),Nat.cast_nonneg (α := ℝ) m,
    mul_le_mul_of_nonneg_left hv.1 h2,mul_le_mul_of_nonneg_left hv.2 h2]

lemma mean_bound {H : ℝ} (u v : Fin n ↪ Fin m) (hn : 0 < n)
    (hr : ∀ i, |H^2 * (∑ j, subgraph u v i j) - 2*m*H| ≤ 6 * (m:ℝ)) :
    |H^2 * mean u v - 2*m*H| ≤ 6 * (m:ℝ) := by
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => hr i))
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  rw [abs_le] at hh ⊢
  unfold mean
  constructor <;> field_simp <;> linarith

lemma mean_flat {H : ℝ} (u v : Fin n ↪ Fin m) (hp : 0 < H)
    (hr : ∀ i, |H^2 * (∑ j, subgraph u v i j) - 2*m*H| ≤ 6 * (m:ℝ))
    (hm : |H^2 * mean u v - 2*m*H| ≤ 6 * (m:ℝ))
    (hd : 0 < mean u v) (hl : (m:ℝ) ≤ H * mean u v) :
    Flat (divided (subgraph u v) (mean u v)) (1/5000 * (100000/H)) := by
  intro i
  unfold divided
  rw [← sum_div, div_sub_one hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [abs_le]
  have hh := mul_le_mul_of_nonneg_left hl hp.le
  have h1 := abs_le.mp (hr i)
  have h2 := abs_le.mp hm
  constructor <;> apply le_of_mul_le_mul_left _ (pow_pos hp 2) <;>
    field_simp <;> apply le_of_mul_le_mul_left _ hp <;> linarith [Nat.cast_nonneg (α := ℝ) m]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
An estimate uniform in the choice of deleted rows and columns. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section
variable {m n : ℕ}

lemma total_loss (u v : Fin n ↪ Fin m) :
    (∑ i : Fin m, rowSize i) ≤
      (∑ i, ∑ j, subgraph u v i j) + 2*m*((m:ℝ)-n) := by
  let S := univ.map u
  have hc : (Sᶜ.card:ℝ) = (m:ℝ)-n := by
    have h := card_compl_add_card S
    simp only [S,card_map,card_univ,Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    exact_mod_cast h
  have h1 : (∑ i ∈ Sᶜ, rowSize i) ≤ ((m:ℝ)-n)*m := by
    rw [← hc]
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, rowSize] using
      sum_le_sum (s := Sᶜ) fun i _ => edge_sum_bound i univ
  have h2 := sum_le_sum (s := univ) fun i _ => (row_deletion (u i) v).1
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have he : (∑ i ∈ S, rowSize i) = ∑ i, rowSize (u i) := by simp [S]
  rw [← sum_add_sum_compl S, he]
  unfold subgraph
  linarith [sq_nonneg ((m:ℝ)-n)]

lemma mean_lower :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, m ≤ 2*n → height m ^ 3 * ((m:ℝ)-n) ≤ m →
    ∀ u v : Fin n ↪ Fin m, height m ^ 3 * mean u v ≥
      2*m*(height m ^ 2 + (3/2-log 2)*height m) - 200*m := by
  filter_upwards [twice_tendsto.eventually degree_summary,height_large,eventually_ge_atTop 1]
    with m h hh hm
  intro n hn hn2 hd u v
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by positivity
  have hh0 : 0 < height m := by linarith [hh.1]
  have h3 : height m ^ 3 ≤ 2*m := by
    linarith [hh.2, mul_le_mul_of_nonneg_right hh.1 (pow_pos hh0 3).le]
  have h0 := (abs_le.mp h.2).1
  rw [← height, Nat.cast_mul, Nat.cast_ofNat] at h0
  have h1 := mul_le_mul_of_nonneg_left (total_comparison m).2 (pow_pos hh0 3).le
  have h2 := mul_le_mul_of_nonneg_left (total_loss u v) (pow_pos hh0 3).le
  have h4 := mul_le_mul_of_nonneg_left hd hm0.le
  have h5 := mul_le_mul_of_nonneg_left h3 hm0.le
  have h6 : (m:ℝ) ≤ 2*n := by exact_mod_cast hn2
  have h7 : (n:ℝ) ≤ m := by exact_mod_cast hn
  have h8 := mul_le_mul_of_nonneg_left h6 hm0.le
  have hb : 0 ≤ 3/2-log 2 := by linarith [Real.log_two_lt_d9]
  have h9 := mul_le_mul_of_nonneg_right h7
    (by positivity : 0 ≤ 2*(m:ℝ)*(height m ^ 2 + (3/2-log 2)*height m))
  unfold mean
  rw [ge_iff_le, ← mul_div_assoc, le_div_iff₀ hp]
  linarith only [h0,h1,h2,h4,h5,h8,h9,sq_nonneg (m:ℝ)]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Uses the goldbach-proofs community permanent and prime arc estimates, Apache-2.0. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section
variable {m n : ℕ}

def widthRank (m : ℕ) := ⌊(m:ℝ) / (8 * height m)⌋₊

lemma rank_bounds (hm : 0 < m) (hh : 200000 ≤ height m) (hs : height m ^ 4 ≤ 2*m) :
    1 ≤ widthRank m ∧ 8 * (widthRank m:ℝ) * height m ≤ m ∧
      (m:ℝ) ≤ 16 * widthRank m * height m := by
  have hp : 0 < height m := by linarith
  have hs1 : 32 * height m ≤ height m ^ 4 := by
    have h2 : height m ^ 2 ≥ 32 := by nlinarith
    have h3 : height m ^ 2 ≥ height m := by nlinarith
    nlinarith
  have h : 2 ≤ (m:ℝ) / (8 * height m) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h0 : 1 ≤ widthRank m := (Nat.le_floor (by push_cast; linarith))
  have h1 := Nat.floor_le (by positivity : 0 ≤ (m:ℝ) / (8 * height m))
  have h2 := Nat.lt_floor_add_one ((m:ℝ) / (8 * height m))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨h0,?_,?_⟩ <;> unfold widthRank <;> linarith

lemma subgraph_swap (u v : Fin n ↪ Fin m) :
    Function.swap (subgraph u v) = subgraph v u :=
  funext fun i => funext fun j => edge_symm (u j) (v i)

lemma mean_symm (u v : Fin n ↪ Fin m) : mean u v = mean v u := by
  unfold mean
  rw [← subgraph_swap u v, sum_comm]

lemma mean_range {H d : ℝ} (hh : 200000 ≤ H)
    (hd : |H^2*d - 2*m*H| ≤ 6*(m:ℝ)) :
    (m:ℝ) ≤ H*d ∧ H*d ≤ 3*m := by
  have hp : 0 < H := by linarith
  have h1 := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)
  rw [abs_le] at hd
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith [Nat.cast_nonneg (α := ℝ) m]

def validLaw (u v : Fin n ↪ Fin m) (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ 2 / mean u v) ∧
  (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧
  exp (-(n:ℝ)) ≤ per P ∧
  (∀ σ, ¬allowed (subgraph u v) σ → mass P σ = 0) ∧
  ∀ S : Finset (Equiv.Perm (Fin n)), per P ≤ 2 * ∑ σ ∈ S, mass P σ →
    exp (n * (log (mean u v) - 1 - (100000 / height m)^2 -
      (1 + log (widthRank m)) / widthRank m)) ≤ 4 * S.card

theorem prime_law :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, m ≤ 2*n → height m ^ 3 * ((m:ℝ)-n) ≤ m →
      ∀ u v : Fin n ↪ Fin m,
      ((m:ℝ) ≤ height m * mean u v ∧ height m * mean u v ≤ 3*m) ∧
      ∃ P, validLaw u v P := by
  filter_upwards [sub_rows, height_large, deletion_expansion,eventually_ge_atTop 1]
    with m hrow hh hex hm
  intro n hn hm2 hdel u v
  have hp : 0 < height m := by linarith [hh.1]
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 0 < n := by omega
  have hr := hrow n hn hdel u v
  have hc := hrow n hn hdel v u
  have hd := mean_bound u v hn' hr
  have hd' := mean_range hh.1 hd
  have hpos : 0 < mean u v := pos_of_mul_pos_right (hm'.trans_le hd'.1) hp.le
  have ht : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast hn)
  have h1 : 40 * height m ≤ height m ^ 3 := by
    have h2 : 40 ≤ height m ^ 2 := by nlinarith [hh.1]
    linarith [mul_le_mul_of_nonneg_left h2 hp.le]
  have h2 : height m * ((m:ℝ)-n) ≤ m/40 := by
    linarith [mul_le_mul_of_nonneg_right h1 ht]
  have he := hex n hn u v (mean u v) hpos (by rw [← height_eq]; exact hd'.2)
    (by rw [← height_eq]; exact h2)
  obtain ⟨hr1,hr2,_⟩ := rank_bounds hm hh.1 hh.2
  have hr3 : 8 * (widthRank m:ℝ) ≤ mean u v := by
    apply le_of_mul_le_mul_left _ hp
    linarith [hd'.1]
  have hr4 : widthRank m ≤ n := by
    have hle : (m:ℝ) ≤ 2*n := by exact_mod_cast hm2
    have hle' := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg (α := ℝ) (widthRank m))
    exact_mod_cast (show (widthRank m:ℝ) ≤ n by
      linarith [Nat.cast_nonneg (α := ℝ) (widthRank m)])
  refine ⟨hd',balanced_matchings (subgraph u v) (D := mean u v) (δ := 100000 / height m)
    (η := 1/5000) (c := 1/50) (fun i j => edge_values _ _) ?_
    (mean_flat u v hp hr hd hpos hd'.1) ?_ he (by norm_num) (by norm_num) (by norm_num)
    (by positivity) ?_ hr1 hr4 hr3⟩
  · unfold mean
    rw [mul_div_cancel₀ _ (by positivity)]
  · have heq : Function.swap (divided (subgraph u v) (mean u v)) =
        divided (subgraph v u) (mean v u) := by
      rw [← mean_symm u v, ← subgraph_swap u v]
      rfl
    rw [heq]
    rw [mean_symm] at hd hpos hd'
    exact mean_flat v u hp hc hd hpos hd'.1
  · rw [div_le_iff₀ hp]
    linarith [hh.1]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The same polylogarithmic parameter controls the exploration depth and
the number of explored returns. -/

namespace PyramidCount
open Real Finset Filter
open scoped Topology
noncomputable section

def horizon (m : ℕ) := ⌈height m ^ 16⌉₊

lemma height_small (k : ℕ) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c * height m ^ k ≤ m := by
  have ht : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 4*m by omega) tendsto_id
  have he := ((logPowerSmall k).comp ht).const_mul c
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    eventually_ge_atTop 1] with m h hm
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  rw [height_eq]
  linarith

lemma height_grows : Tendsto height atTop atTop := by
  have ht : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 4*m by omega) tendsto_id
  change Tendsto (fun m => height m) atTop atTop
  simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat, height_eq] using
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht

lemma horizon_bounds {m : ℕ} (hh : 200000 ≤ height m) :
    1 ≤ horizon m ∧ 34 * height m ^ 2 ≤ horizon m ∧
    height m ^ 16 ≤ horizon m ∧ (horizon m:ℝ) ≤ 2 * height m ^ 16 := by
  have h1 : 1 ≤ height m := by linarith
  have h2 : 1 ≤ height m ^ 16 := one_le_pow₀ h1
  have h3 : 34 * height m ^ 2 ≤ height m ^ 16 := by
    have he := pow_le_pow_right₀ h1 (by decide : 3 ≤ 16)
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (height m)), sq_nonneg (height m)]
  have h4 : height m ^ 16 ≤ horizon m := Nat.le_ceil _
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ height m ^ 16 by positivity)
  refine ⟨by exact_mod_cast h2.trans h4,h3.trans h4,h4,?_⟩
  unfold horizon
  linarith

lemma rank_cost {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) (hn2 : m ≤ 2*n)
    (hh : 200000 ≤ height m) (hs : height m ^ 4 ≤ 2*m) :
    widthRank m ≤ n ∧
    n * ((1 + log (widthRank m)) / widthRank m) ≤ 32 * height m ^ 2 := by
  obtain ⟨h0,h1,h2⟩ := rank_bounds hm hh hs
  have hp : 0 < (widthRank m:ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hh hp.le
  have hn' : (m:ℝ) ≤ 2*n := by exact_mod_cast hn2
  have h4 : (widthRank m:ℝ) ≤ n := by linarith
  have h5 : (n:ℝ) ≤ m := by exact_mod_cast hn
  have hl : log (widthRank m) ≤ height m := by
    rw [height_eq]
    exact log_le_log hp (by linarith)
  refine ⟨by exact_mod_cast h4,?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hp]
  have h6 := mul_le_mul_of_nonneg_left (show 1 + log (widthRank m) ≤ 2 * height m by linarith)
    (Nat.cast_nonneg (α := ℝ) n)
  have h7 := mul_le_mul_of_nonneg_right (h5.trans h2) (show 0 ≤ height m by linarith)
  linarith

set_option maxRecDepth 8192 in
lemma exploration_budget {m n : ℕ} {D : ℝ} (hm : 0 < m) (hn : n ≤ m) (hn2 : m ≤ 2*n)
    (hh : 200000 ≤ height m) (hs : height m ^ 4 ≤ 2*m)
    (ht : 64 * height m ^ 65 ≤ m) (hd : (m:ℝ) ≤ height m * D) :
    0 < D ∧ widthRank m * (2/D) ≤ 1/2 ∧ 4*n*(2/D) ≤ horizon m ∧
    ((horizon m * horizon m:ℕ):ℝ)^2 * (2/D) ≤ 1/2 ∧
    2 + n * ((1 + log (widthRank m))/widthRank m) ≤ (horizon m:ℝ) := by
  have hp : 0 < height m := by linarith
  have hd0 := pos_of_mul_pos_right ((by positivity : (0:ℝ) < m).trans_le hd) hp.le
  have h1 := (rank_bounds hm hh hs).2.1
  obtain ⟨_,hb,_,hb'⟩ := horizon_bounds hh
  have h2 := (rank_cost hm hn hn2 hh hs).2
  have h3 : (n:ℝ) ≤ m := by exact_mod_cast hn
  have h4 : 8 * height m ≤ horizon m := by nlinarith only [hh,hb]
  have he : (horizon m:ℝ)^4 ≤ (2 * height m ^ 16)^4 := by gcongr
  refine ⟨hd0,?_,?_,?_,?_⟩
  · field_simp
    apply le_of_mul_le_mul_left _ hp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · field_simp
    linarith [mul_le_mul_of_nonneg_right h4 hd0.le]
  · push_cast
    field_simp
    apply le_of_mul_le_mul_left _ hp
    linarith only [hd,ht,mul_le_mul_of_nonneg_left he hp.le]
  · nlinarith only [hh,hb,h2]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The prime arc and permanent estimates used below are from goldbach-proofs,
Apache-2.0. -/

namespace PyramidCount
open Finset Filter Real
open scoped Classical
noncomputable section
variable {m n : ℕ}

def covers (u v : Fin n ↪ Fin m) :=
  univ.filter (fun σ : Equiv.Perm (Fin n) => allowed (subgraph u v) σ ∧ Few σ (horizon m))

lemma half_mass {u v : Fin n ↪ Fin m} {P : Fin n → Fin n → ℝ}
    (hl : validLaw u v P)
    (hb : ∀ Ω : Finset (Equiv.Perm (Fin n)), (∀ σ ∈ Ω, ¬Few σ (horizon m)) →
      2 * (∑ σ ∈ Ω, mass P σ) ≤ exp (-(n:ℝ))) :
    per P ≤ 2 * ∑ σ ∈ covers u v, mass P σ := by
  let F := covers u v
  let Ω := Fᶜ.filter (fun σ => ¬Few σ (horizon m))
  have he : ∑ σ ∈ Ω, mass P σ = ∑ σ ∈ Fᶜ, mass P σ := by
    apply sum_subset (filter_subset _ _)
    intro σ hσ h
    have hgood : Few σ (horizon m) := by
      by_contra he
      exact h (mem_filter.mpr ⟨hσ,he⟩)
    exact hl.2.2.2.2.1 σ (fun hg => mem_compl.mp hσ
      (mem_filter.mpr ⟨mem_univ _,hg,hgood⟩))
  have h := (hb Ω (fun _ h => (mem_filter.mp h).2)).trans hl.2.2.2.1
  rw [he] at h
  have hsum : (∑ σ ∈ F, mass P σ) + (∑ σ ∈ Fᶜ, mass P σ) = per P :=
    sum_add_sum_compl F (mass P)
  change per P ≤ 2 * ∑ σ ∈ F, mass P σ
  linarith

theorem cover_count :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, m ≤ 2*n → height m ^ 3 * ((m:ℝ)-n) ≤ m →
    ∀ u v : Fin n ↪ Fin m,
      exp (n * (log (mean u v) - 1 - (100000 / height m)^2 -
        (1 + log (widthRank m)) / widthRank m)) ≤ 4 * (covers u v).card := by
  filter_upwards [prime_law, height_large, height_small 65 64, eventually_ge_atTop 1]
    with m hl hh ht hm
  intro n hn hn2 hdel u v
  obtain ⟨hd,P,hP⟩ := hl n hn hn2 hdel u v
  obtain ⟨hd0,hr3,hs,hsize,hcost⟩ := exploration_budget hm hn hn2 hh.1 hh.2 ht hd.1
  have hr1 := (rank_bounds hm hh.1 hh.2).1
  have hr2 := (rank_cost hm hn hn2 hh.1 hh.2).1
  refine hP.2.2.2.2.2 _ (half_mass hP ?_)
  exact few_weight hP.2.1 hP.2.2.1 hP.1 hr1 hr2 hr3 (by positivity)
    (horizon_bounds hh.1).1 hs hsize hcost

end
end PyramidCount
