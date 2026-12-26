import Conjectures.Goldbach.SurplusAffineProductBv.SWCount

/-!
Prime interval sequences satisfy the Siegel–Walfisz condition in the bilinear theorem.
The two excluded primes, and those removed by the coprimality constraints, are charged
to the divisor factor in that condition.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

private def mainLi (n : ℕ) := if 2 ≤ n then li n else 0

private def piAP (u v q a : ℕ) :=
  ((Ioc u v).filter Nat.Prime).filter (fun p => Nat.ModEq q p a)

private lemma piAP_eq {u v : ℕ} (huv : u ≤ v) (q a : ℕ) :
    ((piAP u v q a).card : ℝ) =
      ((progression v q a).card:ℝ) - (progression u q a).card := by
  have hsub : progression u q a ⊆ progression v q a := by
    intro p hp
    simp only [progression,Nat.floor_natCast,mem_filter,mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans huv⟩,hp.2⟩
  have heq : piAP u v q a = progression v q a \ progression u q a := by
    ext p
    simp only [piAP,progression,Finset.mem_sdiff,mem_filter,mem_Icc,mem_Ioc,Nat.floor_natCast]
    exact ⟨fun hp => ⟨⟨⟨hp.1.2.pos,hp.1.1.2⟩,hp.1.2,hp.2⟩,
      fun h => hp.1.1.1.not_ge h.1.2⟩, fun hp =>
      ⟨⟨⟨lt_of_not_ge (fun h => hp.2 ⟨⟨hp.1.1.1,h⟩,hp.1.2⟩),hp.1.1.2⟩,hp.1.2.1⟩,hp.1.2.2⟩⟩
  rw [heq,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]

private lemma sw_interval {M H : ℝ} (hH : 1 ≤ H)
    (h : ∀ y ∈ Set.Icc (2:ℝ) (2*M), ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
      |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤ TB.tau q * H)
    {u v q a : ℕ} (huv : u ≤ v) (hv : (v:ℝ) ≤ 2*M) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |((piAP u v q a).card : ℝ) - (mainLi v - mainLi u) / q.totient| ≤
      2 * TB.tau q * H := by
  have hh (t : ℕ) (ht : t ≤ v) :
      |((progression t q a).card : ℝ) - mainLi t / (q.totient : ℝ)| ≤ TB.tau q * H := by
    unfold mainLi
    split_ifs with ht2
    · exact h t ⟨by exact_mod_cast ht2, (Nat.cast_le.mpr ht).trans hv⟩ q a hq ha
    · have he : progression t q a = ∅ := by
        ext p
        simp only [progression,Nat.floor_natCast,mem_filter,mem_Icc,notMem_empty,iff_false]
        intro hp
        exact ht2 (hp.2.1.two_le.trans hp.1.2)
      simp only [he,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero]
      exact mul_nonneg (TB.tau_nonneg _) (by linarith)
  rw [piAP_eq huv, sub_div]
  have h1 := abs_le.mp (hh v le_rfl)
  have h2 := abs_le.mp (hh u huv)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma sum_card (U : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ᶠ n ∈ {n | P n}, if n ∈ U then (1:ℂ) else 0) = ((U.filter P).card:ℂ) := by
  rw [finsum_mem_eq_sum_of_subset (fun n => if n ∈ U then (1:ℂ) else 0)
      (t := U.filter P) (by
        intro p hp
        exact mem_filter.mpr ⟨by by_contra h; exact hp.2 (ite_eq_right h), hp.1⟩)
      (by intro p hp; exact (mem_filter.mp hp).2)]
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun p hp => ite_eq_left (mem_filter.mp hp).1)]
  simp

private lemma sw_prune {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m)
    {S D : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hD : D.card ≤ 2) :
    |(((S \ D).filter (fun n => n.Coprime d)).card:ℝ) - (S.card:ℝ)| ≤
      3 * TB.tau m := by
  let T := (S \ D).filter (fun n => n.Coprime d)
  have hsub : T ⊆ S := fun _ hp => (mem_sdiff.mp (mem_filter.mp hp).1).1
  have hmiss : S \ T ⊆ D ∪ m.divisors := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    by_cases hin : p ∈ D
    · exact mem_union_left _ hin
    refine mem_union_right _ (Nat.mem_divisors.mpr ⟨dvd_trans ?_ hd,by omega⟩)
    by_contra hh
    exact hp' (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hin⟩,(hS p hp).coprime_iff_not_dvd.mpr hh⟩)
  have hw : ((S \ T).card:ℝ) ≤ 2 + TB.tau m := by
    unfold TB.tau
    exact_mod_cast (card_le_card hmiss).trans ((card_union_le _ _).trans (Nat.add_le_add_right hD _))
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)] at hw
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hsub)))]
  exact hw.trans (by linarith [TB.tau_one_le hm])

private lemma trimmed_count {M H : ℝ} (hH : 1 ≤ H)
    (h : ∀ y ∈ Set.Icc (2:ℝ) (2*M), ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
      |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤ TB.tau q * H)
    {u v q a : ℕ} (huv : u ≤ v) (hv : (v:ℝ) ≤ 2*M) (hq : 1 ≤ q) (ha : a.Coprime q)
    {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (hqm : q ∣ m) {D : Finset ℕ} (hD : D.card ≤ 2) :
    |(((((Ioc u v).filter Nat.Prime) \ D).filter
      (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n d)).card:ℝ) -
      (mainLi v - mainLi u)/q.totient| ≤ 5 * TB.tau m * H := by
  have hs : ((((Ioc u v).filter Nat.Prime) \ D).filter
      (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n d)) =
      ((piAP u v q a \ D).filter (fun n => n.Coprime d)) := by
    ext p
    simp only [mem_filter,Finset.mem_sdiff,piAP]
    tauto
  rw [hs]
  have hpr := sw_prune hm hd (S := piAP u v q a)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2) hD
  have hm' : TB.tau q ≤ TB.tau m :=
    Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (by omega) hqm))
  refine (abs_sub_le _ ((piAP u v q a).card:ℝ) _).trans
    ((add_le_add hpr (sw_interval hH h huv hv hq ha)).trans ?_)
  have hh := mul_le_mul_of_nonneg_right hm' (show 0 ≤ H by linarith)
  have hh' := le_mul_of_one_le_right (TB.tau_nonneg m) hH
  linarith only [hh,hh']

private lemma sw_difference {x t y B : ℝ} (q : ℕ) (hq : 1 ≤ q)
    (h : |x - t / q.totient| ≤ B) (h' : |y - t| ≤ B) :
    |x - y / q.totient| ≤ 2 * B := by
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  refine (abs_sub_le x (t / q.totient) _).trans ((add_le_add h ?_).trans (two_mul B).symm.le)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient),abs_sub_comm]
  exact (div_le_self (abs_nonneg _) hφ).trans h'

private lemma dev_eq (S : Finset ℕ) (q r a : ℕ) :
    ‖TB.dev (fun n => if n ∈ S then (1:ℂ) else 0) q r a‖ =
      |((S.filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n r)).card:ℝ) -
        ((S.filter (fun n => Nat.Coprime n (q*r))).card:ℝ) / q.totient| := by
  rw [TB.dev,sum_card,sum_card, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [one_div,div_eq_mul_inv,mul_comm]

theorem primeSW (hbv : BV) :
    ∃ (S : ℝ → ℝ) (E : ℝ → ℕ), ∀ (M : ℝ) (u v : ℕ) (D : Finset ℕ),
      1 ≤ M → (v:ℝ) ≤ 2*M → D.card ≤ 2 →
      TB.SW S E (fun n => if n ∈ ((Ioc u v).filter Nat.Prime) \ D then (1:ℂ) else 0) M := by
  choose K hK h using (fun (A : ℝ) (ha : 0 < A) => progression_count hbv A ha)
  refine ⟨fun A => if ha : 0 < A then 10 * K A ha else 0,fun _ => 1,?_⟩
  intro M u v D hm hv hD A ha q hq r hr a hcop
  have hm' : 1 ≤ q*r := Nat.mul_pos hq hr
  obtain ⟨h1,h2⟩ := h A ha M hm
  change 0 < A at ha
  dsimp only
  rw [dite_eq_left ha,pow_one,dev_eq]
  have hA := hK A ha
  have hM := Real.log_nonneg hm
  by_cases huv : u ≤ v
  · have h3 := trimmed_count h1 h2 huv hv hq hcop hm' (dvd_mul_left r q) (dvd_mul_right q r) hD
    have h4 := trimmed_count h1 h2 huv hv (q := 1) le_rfl (Nat.coprime_one_left 1) hm'
      (dvd_refl (q*r)) (one_dvd _) hD
    have hmod (n : ℕ) : n ≡ 1 [MOD 1] := by simp [Nat.ModEq, Nat.mod_one]
    simp only [hmod,true_and,Nat.totient_one,Nat.cast_one,div_one] at h4
    refine (sw_difference q hq h3 h4).trans_eq ?_
    unfold TB.tau
    ring
  · have he : Ioc u v = ∅ := Ioc_eq_empty_of_le (not_le.mp huv).le
    simp only [he,filter_empty,empty_sdiff,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero]
    positivity

end SAPB
