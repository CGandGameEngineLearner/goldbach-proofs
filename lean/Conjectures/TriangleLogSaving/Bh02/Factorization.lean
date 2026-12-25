import Conjectures.TriangleLogSaving.Bh02.SelectMain
import Conjectures.TriangleLogSaving.Bh02.ModelConv
import Conjectures.TriangleLogSaving.Bh02.CompositeBalance
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

open scoped Classical in
def dBeurl (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

def ABeurl (P : ℕ → Bool) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dBeurl P n : ℝ)
def JBeurl (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ := ((ABeurl P x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
def FBeurl (P : ℕ → Bool) (s : ℂ) : ℂ := s + s * (s - 1) * (∫ x in Set.Ici (1 : ℝ), JBeurl P s x)
def ZBeurl (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

def regularBeurl (P : ℕ → Bool) (θ C : ℝ) : Prop :=
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |ABeurl P x - x| ≤ C * x ^ θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (JBeurl P s) (Set.Ici (1 : ℝ)) ∧
      AnalyticAt ℂ (FBeurl P) s ∧ AnalyticAt ℂ ZBeurl s

def eqOrdBeurl (P : ℕ → Bool) (s : ℂ) : Prop :=
  analyticOrderAt (FBeurl P) s = analyticOrderAt ZBeurl s

def dSet (R : ℕ → Bool) (n : ℕ) : ℕ := dBeurl R n

def PBeurl (Q R : ℕ → Bool) (k : ℕ) : Bool := (k.Prime && !Q k) || R k

private lemma dBeurl_exp_bound {k e n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hdvd : k ^ e ∣ n) :
    e < n + 1 ∧ (e ≠ 0 → k - 2 < n - 1) := by
  have hle : k ^ e ≤ n := Nat.le_of_dvd hn hdvd
  have hlt : e < k ^ e := Nat.lt_pow_self (by omega : 1 < k)
  refine ⟨by omega, fun he => ?_⟩
  have hk_le : k ≤ n := calc k = k ^ 1 := (pow_one k).symm
    _ ≤ k ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ n := hle
  omega

open scoped Classical in
private lemma dBeurl_eq_card_finsupp (P : ℕ → Bool) {n : ℕ} (hn : n ≠ 0) :
    dBeurl P n = (Finset.univ.filter fun f : Fin (n - 1) → Fin (n + 1) =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → P (i.val + 2) = true).card := by
  unfold dBeurl; rw [ite_eq_right hn]

lemma dBeurl_union_eq_conv {Q R : ℕ → Bool}
    (hdisj : ∀ k : ℕ, R k = true → ¬ k.Prime) {n : ℕ} (hn : n ≠ 0) :
    (dBeurl (PBeurl Q R) n : ℝ) = ∑ d ∈ n.divisors, dOne Q d * (dSet R (n / d) : ℝ) := by
  classical
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let P := PBeurl Q R
  let SP : Finset (Fin (n - 1) → Fin (n + 1)) :=
    Finset.univ.filter fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → P (i.val + 2) = true
  let prodOf : (Fin (n - 1) → Fin (n + 1)) → (ℕ → Bool) → ℕ := fun f mask =>
    ∏ i : Fin (n - 1), if mask (i.val + 2) then (i.val + 2) ^ (f i).val else 1
  let Qset : ℕ → Bool := fun k => k.Prime && !Q k
  have hQ_disj : ∀ k, Qset k = true → R k = false := fun k hk => by
    have hp : k.Prime := by simpa [Qset] using (Bool.and_eq_true _ _).mp hk |>.1
    cases hRv : R k with
    | false => rfl
    | true => exact absurd hp (hdisj k hRv)
  have hmul_QR : ∀ f ∈ SP, prodOf f Qset * prodOf f R = n := fun f hf => by
    dsimp only [prodOf]
    rw [← Finset.prod_mul_distrib]
    calc (∏ i : Fin (n - 1), (if Qset (i.val + 2) then (i.val + 2) ^ (f i).val else 1) *
            (if R (i.val + 2) then (i.val + 2) ^ (f i).val else 1))
        = ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val := Finset.prod_congr rfl fun i _ => by
          by_cases h0 : (f i).val = 0
          · simp [h0]
          · have hP := (Finset.mem_filter.mp hf).2.2 i h0
            dsimp only [P, PBeurl] at hP
            cases hQv : Qset (i.val + 2) <;> cases hRv : R (i.val + 2)
            · simp [Qset, hQv, hRv] at hP
            · simp
            · simp
            · have := hQ_disj _ hQv; rw [hRv] at this; cases this
      _ = n := (Finset.mem_filter.mp hf).2.1
  have hsplit_card : SP.card = ∑ d ∈ n.divisors, (SP.filter fun f => prodOf f Qset = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hf
        exact ⟨prodOf f Qset, Nat.mem_divisors.mpr ⟨⟨prodOf f R, (hmul_QR f hf).symm⟩, hn⟩, hf, rfl⟩
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro d1 _ d2 _ hne
      exact Finset.disjoint_left.mpr fun f h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ d ∈ n.divisors,
      ((SP.filter fun f => prodOf f Qset = d).card : ℝ) = dOne Q d * (dSet R (n / d) : ℝ) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := fun h => hn (zero_dvd_iff.mp (h ▸ hdvd))
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let m : ℕ := n / d
    have hmul : d * m = n := Nat.mul_div_cancel' hdvd
    have hm0 : m ≠ 0 := fun h => hn (by rw [h, mul_zero] at hmul; exact hmul.symm)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hmn : m ≤ n := Nat.le_of_dvd hn1 (Nat.div_dvd_of_dvd hdvd)
    have hdn : d ≤ n := Nat.le_of_dvd hn1 hdvd
    have hfib_eq : (SP.filter fun f => prodOf f Qset = d).card =
        (if ∀ p ∈ d.primeFactors, Q p = false then 1 else 0) * dSet R m := by
      let SR : Finset (Fin (m - 1) → Fin (m + 1)) :=
        Finset.univ.filter fun g =>
          (∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val) = m ∧
          ∀ j, (g j).val ≠ 0 → R (j.val + 2) = true
      by_cases hQd : ∀ p ∈ d.primeFactors, Q p = false
      · rw [ite_eq_left hQd, one_mul, dSet, dBeurl_eq_card_finsupp R hm0]
        let toR : (Fin (n - 1) → Fin (n + 1)) → (Fin (m - 1) → Fin (m + 1)) := fun f j =>
          ⟨if R (j.val + 2) then min (f ⟨j.val, by omega⟩).val m else 0, by split_ifs <;> omega⟩
        let fromR : (Fin (m - 1) → Fin (m + 1)) → (Fin (n - 1) → Fin (n + 1)) := fun g i =>
          ⟨min ((if Qset (i.val + 2) then d.factorization (i.val + 2) else 0) +
                (if h : R (i.val + 2) = true ∧ i.val < m - 1 then (g ⟨i.val, h.2⟩).val else 0)) n,
            by omega⟩
        have hR_prod : ∀ f ∈ SP.filter (fun f => prodOf f Qset = d), prodOf f R = m := by
          intro f hf
          have hm1' := hmul_QR f (Finset.mem_filter.mp hf).1
          rw [(Finset.mem_filter.mp hf).2] at hm1'
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hm1'.trans hmul.symm)
        have hQ_fact : ∀ f ∈ SP.filter (fun f => prodOf f Qset = d),
            ∀ i : Fin (n - 1), Qset (i.val + 2) = true → (f i).val = d.factorization (i.val + 2) := by
          intro f hf i hQi
          have hp_i : (i.val + 2).Prime := by simpa [Qset] using (Bool.and_eq_true _ _).mp hQi |>.1
          rw [← (Finset.mem_filter.mp hf).2]
          dsimp only [prodOf]
          have hfs : ∀ (s : Finset (Fin (n - 1))) (fn : Fin (n - 1) → ℕ →₀ ℕ),
              (∑ j ∈ s, fn j) (i.val + 2) = ∑ j ∈ s, fn j (i.val + 2) := fun s fn => by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          rw [Nat.factorization_prod fun j _ => by split_ifs <;> positivity, hfs]
          have hsum : (∑ j : Fin (n - 1), (if Qset (j.val + 2) then (j.val + 2) ^ (f j).val else 1).factorization (i.val + 2)) =
              ∑ j : Fin (n - 1), if j = i then (f i).val else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji; rw [ite_eq_left hQi, ite_eq_left rfl, Nat.factorization_pow,
                Finsupp.smul_apply, smul_eq_mul, hp_i.factorization, Finsupp.single_eq_same, mul_one]
            · rw [ite_eq_right hji]
              by_cases hQj : Qset (j.val + 2) = true
              · have hp_j : (j.val + 2).Prime := by simpa [Qset] using (Bool.and_eq_true _ _).mp hQj |>.1
                rw [ite_eq_left hQj, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  hp_j.factorization, Finsupp.single_eq_of_ne (fun h => hji (Fin.ext (by omega))), mul_zero]
              · simp [hQj]
          rw [hsum]; simp
        have hR_le : ∀ f ∈ SP.filter (fun f => prodOf f Qset = d),
            ∀ i : Fin (n - 1), R (i.val + 2) = true → (f i).val ≤ m ∧ ((f i).val ≠ 0 → i.val < m - 1) := by
          intro f hf i hRi
          have hdvd_i : (i.val + 2) ^ (f i).val ∣ m := by
            rw [← hR_prod f hf]; dsimp only [prodOf]
            have := Finset.dvd_prod_of_mem (fun j : Fin (n - 1) =>
              if R (j.val + 2) then (j.val + 2) ^ (f j).val else 1) (Finset.mem_univ i)
            rwa [ite_eq_left hRi] at this
          obtain ⟨h1, h2⟩ := dBeurl_exp_bound (by omega) hm1 hdvd_i
          exact ⟨by omega, h2⟩
        have hfrom_Q : ∀ g ∈ SR, prodOf (fromR g) Qset = d := by
          intro g _
          have hsub : d.factorization.support ⊆ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) := by
            intro p hp; rw [Nat.support_factorization] at hp
            have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
            have hpd := Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)
            exact Finset.mem_image.mpr ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          have hprod_eq : prodOf (fromR g) Qset =
              ∏ p ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2), p ^ d.factorization p := by
            rw [Finset.prod_image (by intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega))]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hQi : Qset (i.val + 2) = true
            · have hRfalse := hQ_disj _ hQi
              have hle_n : d.factorization (i.val + 2) ≤ n := by
                by_cases hpd : (i.val + 2) ∣ d
                · exact (Nat.lt_pow_self (by omega : 1 < i.val + 2)).le.trans
                    ((Nat.le_of_dvd hd1 (Nat.ordProj_dvd d _)).trans hdn)
                · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; omega
              simp [fromR, hQi, hRfalse, Nat.min_eq_left hle_n]
            · have h0 : d.factorization (i.val + 2) = 0 := by
                by_contra hne
                have hmem : i.val + 2 ∈ d.primeFactors :=
                  Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne
                have hpr := Nat.prime_of_mem_primeFactors hmem
                have hq := hQd _ hmem
                exact hQi (by simp [Qset, hpr, hq])
              simp [hQi, h0]
          rw [hprod_eq, ← Finset.prod_subset hsub fun p _ hnp => by
            rw [Finsupp.notMem_support_iff.mp hnp, pow_zero]]
          have := Nat.prod_factorization_pow_eq_self hd0
          rwa [Finsupp.prod] at this
        have hfrom_R : ∀ g ∈ SR, prodOf (fromR g) R = m := by
          intro g hg
          have hsub : (Finset.univ.image (fun j : Fin (m - 1) => (⟨j.val, by omega⟩ : Fin (n - 1)))) ⊆ Finset.univ :=
            Finset.subset_univ _
          dsimp only [prodOf]
          rw [← Finset.prod_subset hsub fun i _ hni => by
            by_cases hRi : R (i.val + 2) = true
            · have hge : ¬ i.val < m - 1 := fun hlt =>
                hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
              have hQf : Qset (i.val + 2) = false := by
                cases hQv : Qset (i.val + 2) with
                | false => rfl
                | true => have := hQ_disj _ hQv; rw [hRi] at this; cases this
              simp [fromR, hRi, hQf, hge]
            · simp [hRi]]
          rw [Finset.prod_image (by intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) h))]
          calc (∏ j : Fin (m - 1), if R (j.val + 2) = true then (j.val + 2) ^ (fromR g ⟨j.val, by omega⟩).val else 1)
              = ∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val := Finset.prod_congr rfl fun j _ => by
                by_cases hRj : R (j.val + 2) = true
                · have hQf : Qset (j.val + 2) = false := by
                    cases hQv : Qset (j.val + 2) with
                    | false => rfl
                    | true => have := hQ_disj _ hQv; rw [hRj] at this; cases this
                  have hlt : j.val < m - 1 := j.isLt
                  have hgn : (g j).val ≤ n := by have := (g j).isLt; omega
                  simp [fromR, hRj, hQf, hlt, Nat.min_eq_left hgn]
                · have h0 : (g j).val = 0 := by
                    by_contra hne; exact hRj ((Finset.mem_filter.mp hg).2.2 j hne)
                  simp [hRj, h0]
            _ = m := (Finset.mem_filter.mp hg).2.1
        refine Finset.card_bij (fun f _ => toR f) ?_ ?_ ?_
        · intro f hf
          have hfp := Finset.mem_filter.mp hf
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j hj => by
            by_contra hR; simp [toR, hR] at hj⟩
          have hsub : Finset.univ.image (fun j : Fin (m - 1) => (⟨j.val, by omega⟩ : Fin (n - 1))) ⊆ Finset.univ :=
            Finset.subset_univ _
          calc (∏ j : Fin (m - 1), (j.val + 2) ^ (toR f j).val)
              = ∏ j : Fin (m - 1), if R (j.val + 2) = true then (j.val + 2) ^ (f ⟨j.val, by omega⟩).val else 1 :=
                Finset.prod_congr rfl fun j _ => by
                  by_cases hRj : R (j.val + 2) = true
                  · simp [toR, hRj, Nat.min_eq_left (hR_le f hf ⟨j.val, by omega⟩ hRj).1]
                  · simp [toR, hRj]
            _ = ∏ i ∈ Finset.univ.image (fun j : Fin (m - 1) => (⟨j.val, by omega⟩ : Fin (n - 1))),
                  if R (i.val + 2) = true then (i.val + 2) ^ (f i).val else 1 :=
                (Finset.prod_image
                  (f := fun i : Fin (n - 1) => if R (i.val + 2) = true then (i.val + 2) ^ (f i).val else 1)
                  (g := fun j : Fin (m - 1) => (⟨j.val, by omega⟩ : Fin (n - 1)))
                  (by intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) h))).symm
            _ = prodOf f R := Finset.prod_subset hsub fun i _ hni => by
                by_cases hRi : R (i.val + 2) = true
                · have h0 : (f i).val = 0 := by
                    by_contra hne
                    exact hni (Finset.mem_image.mpr ⟨⟨i.val, (hR_le f hf i hRi).2 hne⟩, Finset.mem_univ _, rfl⟩)
                  simp [hRi, h0]
                · simp [hRi]
            _ = m := hR_prod f hf
        · intro f1 h1 f2 h2 heq
          funext i; apply Fin.ext
          by_cases hQi : Qset (i.val + 2) = true
          · rw [hQ_fact f1 h1 i hQi, hQ_fact f2 h2 i hQi]
          · by_cases hRi : R (i.val + 2) = true
            · by_cases hlt : i.val < m - 1
              · have hv := congrArg (fun g : Fin (m - 1) → Fin (m + 1) => (g ⟨i.val, hlt⟩).val) heq
                simp only [toR, ite_eq_left hRi,
                  Nat.min_eq_left (hR_le f1 h1 i hRi).1, Nat.min_eq_left (hR_le f2 h2 i hRi).1] at hv
                exact hv
              · have h01 : (f1 i).val = 0 := by by_contra hne; exact hlt ((hR_le f1 h1 i hRi).2 hne)
                have h02 : (f2 i).val = 0 := by by_contra hne; exact hlt ((hR_le f2 h2 i hRi).2 hne)
                rw [h01, h02]
            · have h01 : (f1 i).val = 0 := by
                by_contra hne
                have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 i hne
                dsimp only [P, PBeurl] at hP; simp [Qset, hQi, hRi] at hP
              have h02 : (f2 i).val = 0 := by
                by_contra hne
                have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2 i hne
                dsimp only [P, PBeurl] at hP; simp [Qset, hQi, hRi] at hP
              rw [h01, h02]
        · intro g hg
          have hmem : fromR g ∈ SP.filter (fun f => prodOf f Qset = d) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hfrom_Q g hg⟩
            · have hprod_all : prodOf (fromR g) Qset * prodOf (fromR g) R = n := by
                rw [hfrom_Q g hg, hfrom_R g hg, hmul]
              refine Eq.trans ?_ hprod_all
              dsimp only [prodOf]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases hQi : Qset (i.val + 2) = true
              · simp [hQi, hQ_disj _ hQi]
              · by_cases hRi : R (i.val + 2) = true
                · simp [hQi, hRi]
                · simp [fromR, hQi, hRi]
            · intro i hne
              by_cases hQi : Qset (i.val + 2) = true
              · dsimp only [P, PBeurl]; rw [show Qset (i.val + 2) = ((i.val + 2).Prime && !Q (i.val + 2)) from rfl] at hQi
                simp [hQi]
              · by_cases hRi : R (i.val + 2) = true
                · dsimp only [P, PBeurl]; simp [hRi]
                · simp [fromR, hQi, hRi] at hne
          refine ⟨fromR g, hmem, ?_⟩
          funext j; apply Fin.ext
          by_cases hRj : R (j.val + 2) = true
          · have hQf : Qset (j.val + 2) = false := by
              cases hQv : Qset (j.val + 2) with
              | false => rfl
              | true => have := hQ_disj _ hQv; rw [hRj] at this; cases this
            have hlt : j.val < m - 1 := j.isLt
            have hgm : (g j).val ≤ m := by have := (g j).isLt; omega
            simp [toR, fromR, hRj, hQf, hlt, Nat.min_eq_left (hgm.trans hmn), Nat.min_eq_left hgm]
          · have h0 : (g j).val = 0 := by by_contra hne; exact hRj ((Finset.mem_filter.mp hg).2.2 j hne)
            simp [toR, hRj, h0]
      · rw [ite_eq_right hQd, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hpd
        apply hQd; intro p hp
        have hpdvd : p ∣ prodOf f Qset := hpd ▸ Nat.dvd_of_mem_primeFactors hp
        obtain ⟨i, _, hpi⟩ := (Nat.prime_of_mem_primeFactors hp).prime.exists_mem_finset_dvd hpdvd
        by_cases hQi : Qset (i.val + 2) = true
        · simp only [hQi, ↓reduceIte] at hpi
          have hp_d := (Nat.prime_of_mem_primeFactors hp).prime.dvd_of_dvd_pow hpi
          have hip : (i.val + 2).Prime := of_decide_eq_true ((Bool.and_eq_true _ _).mp hQi).1
          have heq : p = i.val + 2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hip).mp hp_d
          have hnq : (!Q (i.val + 2)) = true := ((Bool.and_eq_true _ _).mp hQi).2
          rw [heq]; simpa using hnq
        · simp only [Bool.not_eq_true] at hQi; simp [hQi] at hpi
          exact absurd hpi (Nat.prime_of_mem_primeFactors hp).ne_one
    rw [hfib_eq, Nat.cast_mul]; unfold dOne; rw [ite_eq_right hd0]
    dsimp only [m]
    by_cases hQd : ∀ p ∈ d.primeFactors, Q p = false <;> simp
  rw [dBeurl, ite_eq_right hn, show ((Finset.univ.filter _).card : ℝ) = (SP.card : ℝ) from rfl,
    hsplit_card, Nat.cast_sum]
  exact Finset.sum_congr rfl hfiber

open scoped Classical in
private def countFac (T : Finset ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((Finset.univ : Finset (T → Fin (n + 1))).filter (fun f => ∏ r : T, r.val ^ (f r).val = n)).card

private lemma countFac_eq_dSet {R : ℕ → Bool} {N n : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) :
    countFac ((Finset.Icc 2 N).filter fun r => R r = true) n = dSet R n := by
  classical
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let T := (Finset.Icc 2 N).filter fun r => R r = true
  rw [countFac, ite_eq_right hn, dSet, dBeurl_eq_card_finsupp R hn]
  refine Finset.card_bij (fun f _ i =>
    ⟨if h : i.val + 2 ∈ T then (f ⟨i.val + 2, h⟩).val else 0, by
      split_ifs with h
      · exact (f ⟨i.val + 2, h⟩).isLt
      · omega⟩) ?_ ?_ ?_
  · intro f hf
    have hpf := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i hne => by
      by_cases h : i.val + 2 ∈ T
      · exact (Finset.mem_filter.mp h).2
      · simp [h] at hne⟩
    have hsub : Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) ∩ T ⊆ T := Finset.inter_subset_right
    calc (∏ i : Fin (n - 1), (i.val + 2) ^ (if h : i.val + 2 ∈ T then (f ⟨i.val + 2, h⟩).val else 0))
        = ∏ r ∈ T, r ^ (if h : r ∈ T then (f ⟨r, h⟩).val else 0) := by
          have hl : (∏ i : Fin (n - 1), (i.val + 2) ^ (if h : i.val + 2 ∈ T then (f ⟨i.val + 2, h⟩).val else 0)) =
              ∏ r ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2),
                r ^ (if h : r ∈ T then (f ⟨r, h⟩).val else 0) :=
            (Finset.prod_image
              (f := fun r => r ^ (if h : r ∈ T then (f ⟨r, h⟩).val else 0))
              (g := fun i : Fin (n - 1) => i.val + 2)
              (by intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega))).symm
          rw [hl]
          have h1 := Finset.prod_subset (Finset.inter_subset_left (s₁ := Finset.univ.image (fun i : Fin (n - 1) => i.val + 2)) (s₂ := T))
            (f := fun r => r ^ (if h : r ∈ T then (f ⟨r, h⟩).val else 0)) fun r _ hnr => by
              have hnt : r ∉ T := fun ht => hnr (Finset.mem_inter.mpr ⟨‹_›, ht⟩)
              simp [hnt]
          have h2 := Finset.prod_subset hsub
            (f := fun r => r ^ (if h : r ∈ T then (f ⟨r, h⟩).val else 0)) fun r hr hnr => by
              have hni : r ∉ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) := fun hi =>
                hnr (Finset.mem_inter.mpr ⟨hi, hr⟩)
              have h0 : (f ⟨r, hr⟩).val = 0 := by
                by_contra hne
                have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
                have hdvd : r ^ (f ⟨r, hr⟩).val ∣ n :=
                  Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q : T => q.val ^ (f q).val) (Finset.mem_univ (⟨r, hr⟩ : T)))
                    (dvd_of_eq hpf)
                have hlt := (dBeurl_exp_bound hr2 hn1 hdvd).2 hne
                exact hni (Finset.mem_image.mpr ⟨⟨r - 2, hlt⟩, Finset.mem_univ _, by dsimp only; omega⟩)
              simp [hr, h0]
          exact h1.symm.trans h2
      _ = ∏ r : T, r.val ^ (f r).val := by
          rw [← Finset.prod_coe_sort T]; exact Finset.prod_congr rfl fun r _ => by simp [r.property]
      _ = n := hpf
  · intro f1 h1 f2 h2 heq
    funext ⟨r, hr⟩; apply Fin.ext
    by_cases hlt : r - 2 < n - 1
    · have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hv := congrArg (fun g : Fin (n - 1) → Fin (n + 1) => (g ⟨r - 2, hlt⟩).val) heq
      have hre : (⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2 = r := by dsimp only; omega
      have hmem' : (⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2 ∈ T := by rw [hre]; exact hr
      have hsub : (⟨(⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2, hmem'⟩ : T) = ⟨r, hr⟩ := Subtype.ext hre
      dsimp only at hv
      rw [dite_eq_left hmem', dite_eq_left hmem', hsub] at hv
      exact hv
    · have h0 : ∀ f ∈ Finset.univ.filter (fun f : T → Fin (n + 1) => ∏ q : T, q.val ^ (f q).val = n),
          (f ⟨r, hr⟩).val = 0 := fun f hf => by
        by_contra hne
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hdvd : r ^ (f ⟨r, hr⟩).val ∣ n :=
          Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q : T => q.val ^ (f q).val) (Finset.mem_univ (⟨r, hr⟩ : T)))
            (dvd_of_eq (Finset.mem_filter.mp hf).2)
        exact hlt ((dBeurl_exp_bound hr2 hn1 hdvd).2 hne)
      rw [h0 f1 h1, h0 f2 h2]
  · intro g hg
    let f : T → Fin (n + 1) := fun r =>
      ⟨if h : r.val - 2 < n - 1 then (g ⟨r.val - 2, h⟩).val else 0, by split_ifs <;> omega⟩
    have hf_mem : f ∈ Finset.univ.filter (fun f : T → Fin (n + 1) => ∏ q : T, q.val ^ (f q).val = n) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.prod_coe_sort T (fun r => r ^ (if h : r - 2 < n - 1 then (g ⟨r - 2, h⟩).val else 0))]
      calc (∏ r ∈ T, r ^ (if h : r - 2 < n - 1 then (g ⟨r - 2, h⟩).val else 0))
          = ∏ r ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) ∩ T,
              r ^ (if h : r - 2 < n - 1 then (g ⟨r - 2, h⟩).val else 0) :=
            (Finset.prod_subset Finset.inter_subset_right fun r _ hnr => by
              have hni : r ∉ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) := fun hi =>
                hnr (Finset.mem_inter.mpr ⟨hi, ‹_›⟩)
              have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp ‹_›).1).1
              have hge : ¬ r - 2 < n - 1 := fun hlt =>
                hni (Finset.mem_image.mpr ⟨⟨r - 2, hlt⟩, Finset.mem_univ _, by dsimp only; omega⟩)
              simp [hge]).symm
        _ = ∏ r ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2),
              (if r ∈ T then r ^ (if h : r - 2 < n - 1 then (g ⟨r - 2, h⟩).val else 0) else 1) := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
        _ = ∏ i : Fin (n - 1), (i.val + 2) ^ (g i).val := by
            rw [Finset.prod_image (by intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega))]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hlt : i.val + 2 - 2 < n - 1 := by omega
            by_cases hR : R (i.val + 2) = true
            · by_cases h0 : (g i).val = 0
              · simp [h0]
              · have hdvd : (i.val + 2) ^ (g i).val ∣ n :=
                  Nat.dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin (n - 1) => (j.val + 2) ^ (g j).val) (Finset.mem_univ i))
                    (dvd_of_eq (Finset.mem_filter.mp hg).2.1)
                have hle : i.val + 2 ≤ n := (pow_one (i.val + 2)).symm.trans_le
                  ((Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ (g i).val)).trans (Nat.le_of_dvd hn1 hdvd))
                have hT : i.val + 2 ∈ T := Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans hnN⟩, hR⟩
                simp [hT]
            · have h0 : (g i).val = 0 := by by_contra hne; exact hR ((Finset.mem_filter.mp hg).2.2 i hne)
              simp [h0]
        _ = n := (Finset.mem_filter.mp hg).2.1
    refine ⟨f, hf_mem, ?_⟩
    funext i; apply Fin.ext
    by_cases hT : i.val + 2 ∈ T
    · simp [f, hT]
    · have h0 : (g i).val = 0 := by
        by_contra hne
        have hR := (Finset.mem_filter.mp hg).2.2 i hne
        have hdvd : (i.val + 2) ^ (g i).val ∣ n :=
          Nat.dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin (n - 1) => (j.val + 2) ^ (g j).val) (Finset.mem_univ i))
            (dvd_of_eq (Finset.mem_filter.mp hg).2.1)
        have hle : i.val + 2 ≤ n := (pow_one (i.val + 2)).symm.trans_le
          ((Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ (g i).val)).trans (Nat.le_of_dvd hn1 hdvd))
        exact hT (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans hnN⟩, hR⟩)
      simp [hT, h0]

private lemma LSeries_countFac (T : Finset ℕ) (hT : ∀ r ∈ T, 2 ≤ r) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n => (countFac T n : ℂ)) s ∧
    LSeries (fun n => (countFac T n : ℂ)) s = ∏ r ∈ T, (1 - (r : ℂ) ^ (-s))⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hcf : ∀ n : ℕ, countFac ∅ n = if n = 1 then 1 else 0 := fun n => by
      unfold countFac
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [ite_eq_right hn]
        by_cases h1 : n = 1
        · subst h1; simp
        · rw [ite_eq_right h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _; simp [Ne.symm h1]
    have heq : (fun n => (countFac ∅ n : ℂ)) = fun n => if n = 1 then (1 : ℂ) else 0 :=
      funext fun n => by rw [hcf n]; split_ifs <;> simp
    rw [heq, Finset.prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => by
        simp [LSeries.term, show n ≠ 1 by simpa using hn], ?_⟩
    rw [LSeries, tsum_eq_single 1 fun n hn => by simp [LSeries.term, hn]]
    simp
  | @insert r T hr ih =>
    have hr2 : 2 ≤ r := hT r (Finset.mem_insert_self r T)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨hsT, heqT⟩ := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    let g : ℕ → ℂ := fun n => if ∃ k : ℕ, r ^ k = n then 1 else 0
    have hgn : ‖(r : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by linarith)
    have hpow_inj : Function.Injective (fun k : ℕ => r ^ k) :=
      Nat.pow_right_injective (by omega : 1 < r)
    have hsg : LSeriesSummable g s := by
      have hgeom : Summable (fun k : ℕ => ‖(r : ℂ) ^ (-s)‖ ^ k) :=
        summable_geometric_of_lt_one (norm_nonneg _) hgn
      refine (Function.Injective.summable_iff hpow_inj fun n hn => ?_).mp ?_ |>.of_norm
      · have hne : ¬ ∃ k : ℕ, r ^ k = n := fun ⟨k, hk⟩ => hn ⟨k, hk⟩
        simp [LSeries.term, g, hne]
      · refine (hgeom.congr fun k => ?_)
        change ‖(r : ℂ) ^ (-s)‖ ^ k = ‖LSeries.term g s (r ^ k)‖
        have hgk : g (r ^ k) = 1 := ite_eq_left ⟨k, rfl⟩
        rw [LSeries.term_of_ne_zero (pow_ne_zero _ (by omega)), hgk, one_div, norm_inv,
          Complex.norm_natCast_cpow_of_pos (pow_pos (by omega) _),
          Complex.norm_natCast_cpow_of_pos (by omega),
          Complex.neg_re, ← Real.rpow_natCast ((r : ℝ) ^ (-s.re)), ← Real.rpow_mul hr0.le,
          Nat.cast_pow, ← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul hr0.le,
          ← Real.rpow_neg hr0.le]
        congr 1; ring
    have hLg : LSeries g s = (1 - (r : ℂ) ^ (-s))⁻¹ := by
      have h1 : LSeries g s = ∑' k : ℕ, ((r : ℂ) ^ (-s)) ^ k := by
        rw [LSeries, ← hpow_inj.tsum_eq (f := LSeries.term g s) fun n hn => by
          by_contra h
          have hne : ¬ ∃ k : ℕ, r ^ k = n := h
          exact hn (by
            rcases eq_or_ne n 0 with rfl | hn0
            · exact LSeries.term_zero g s
            · rw [LSeries.term_of_ne_zero hn0]; simp [g, hne])]
        refine tsum_congr fun k => ?_
        have hgk : g (r ^ k) = 1 := ite_eq_left ⟨k, rfl⟩
        rw [LSeries.term_of_ne_zero (pow_ne_zero _ (by omega)), hgk, one_div, ← Complex.cpow_neg,
          Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero k hrC),
          Complex.cpow_def_of_ne_zero hrC, ← Complex.exp_nat_mul]
        have hlog : Complex.log ((r : ℂ) ^ k) = (k : ℂ) * Complex.log (r : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_log (pow_nonneg hr0.le k),
            ← Complex.ofReal_log hr0.le, Real.log_pow]
          push_cast; rfl
        rw [hlog]; congr 1; ring
      rw [h1, tsum_geometric_of_norm_lt_one hgn]
    have hconv : ∀ n : ℕ, (countFac (insert r T) n : ℂ) =
        LSeries.convolution g (fun n => (countFac T n : ℂ)) n := by
      intro n
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal fun a b => g a * (countFac T b : ℂ)]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [countFac]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hnat : countFac (insert r T) n =
            ∑ d ∈ n.divisors, (if ∃ k : ℕ, r ^ k = d then 1 else 0) * countFac T (n / d) := by
          let S := (Finset.univ : Finset (↥(insert r T) → Fin (n + 1))).filter
            fun f => ∏ q : ↥(insert r T), q.val ^ (f q).val = n
          have hprod_split : ∀ f : ↥(insert r T) → Fin (n + 1),
              (∏ q : ↥(insert r T), q.val ^ (f q).val) =
              r ^ (f ⟨r, Finset.mem_insert_self r T⟩).val *
                ∏ q : ↥T, q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val := fun f => by
            let extF : ℕ → ℕ := fun x => if hx : x ∈ insert r T then x ^ (f ⟨x, hx⟩).val else 1
            have h1 : (∏ q : ↥(insert r T), q.val ^ (f q).val) = ∏ x ∈ insert r T, extF x := by
              rw [← Finset.prod_coe_sort (insert r T)]
              exact Finset.prod_congr rfl fun q _ => by dsimp only [extF]; rw [dite_eq_left q.property]
            have h2 : (∏ q : ↥T, q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val) =
                ∏ x ∈ T, extF x := by
              rw [← Finset.prod_coe_sort T]
              exact Finset.prod_congr rfl fun q _ => by
                dsimp only [extF]; rw [dite_eq_left (Finset.mem_insert_of_mem q.property)]
            rw [h1, h2, Finset.prod_insert hr]
            dsimp only [extF]; rw [dite_eq_left (Finset.mem_insert_self r T)]
          have hsplit : S.card = ∑ d ∈ n.divisors,
              (S.filter fun f => r ^ (f ⟨r, Finset.mem_insert_self r T⟩).val = d).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro hf
                have hdvd : r ^ (f ⟨r, Finset.mem_insert_self r T⟩).val ∣ n :=
                  Nat.dvd_trans
                    (Finset.dvd_prod_of_mem (fun q : ↥(insert r T) => q.val ^ (f q).val)
                      (Finset.mem_univ (⟨r, Finset.mem_insert_self r T⟩ : ↥(insert r T))))
                    (dvd_of_eq (Finset.mem_filter.mp hf).2)
                exact ⟨_, Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hf, rfl⟩
              · rintro ⟨_, _, hf, _⟩; exact hf
            · intro d1 _ d2 _ hne
              exact Finset.disjoint_left.mpr fun f h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [countFac, ite_eq_right hn, show (Finset.univ.filter _).card = S.card from rfl, hsplit]
          refine Finset.sum_congr rfl fun d hd => ?_
          by_cases hpow : ∃ k : ℕ, r ^ k = d
          · obtain ⟨k, rfl⟩ := hpow
            rw [ite_eq_left ⟨k, rfl⟩, one_mul]
            have hdvd : r ^ k ∣ n := (Nat.mem_divisors.mp hd).1
            have hq0 : n / r ^ k ≠ 0 := fun h => hn (by
              have := Nat.mul_div_cancel' hdvd; rw [h, mul_zero] at this; exact this.symm)
            have hq_le : n / r ^ k ≤ n := Nat.div_le_self _ _
            rw [countFac, ite_eq_right hq0]
            refine Finset.card_bij (fun f _ q => ⟨min (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val (n / r ^ k),
                by omega⟩) ?_ ?_ ?_
            · intro f hf
              have hfp := Finset.mem_filter.mp hf
              have hprod_rest : (∏ q : ↥T, q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val) = n / r ^ k := by
                have h1 := (Finset.mem_filter.mp hfp.1).2
                rw [hprod_split f] at h1
                have hk_eq : (f ⟨r, Finset.mem_insert_self r T⟩).val = k := hpow_inj hfp.2
                have hmul : r ^ k * (∏ q : ↥T, q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val) =
                    r ^ k * (n / r ^ k) := by
                  rw [Nat.mul_div_cancel' hdvd, ← hk_eq]; exact h1
                exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              refine Eq.trans ?_ hprod_rest
              refine Finset.prod_congr rfl fun q _ => ?_
              have hqd : q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val ∣ n / r ^ k := by
                rw [← hprod_rest]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
              have hle := (dBeurl_exp_bound (hT q.val (Finset.mem_insert_of_mem q.property))
                (Nat.one_le_iff_ne_zero.mpr hq0) hqd).1
              dsimp only
              rw [Nat.min_eq_left (by omega)]
            · intro f1 h1 f2 h2 heq
              funext ⟨q, hq⟩; apply Fin.ext
              rcases Finset.mem_insert.mp hq with rfl | hqT
              · exact hpow_inj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
              · have hle_of : ∀ f ∈ S.filter (fun f => r ^ (f ⟨r, Finset.mem_insert_self r T⟩).val = r ^ k),
                    (f ⟨q, Finset.mem_insert_of_mem hqT⟩).val ≤ n / r ^ k := fun f hf => by
                  have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                  rw [hprod_split f] at h1'
                  have hk_eq : (f ⟨r, Finset.mem_insert_self r T⟩).val = k := hpow_inj (Finset.mem_filter.mp hf).2
                  have hpr : (∏ q' : ↥T, q'.val ^ (f ⟨q'.val, Finset.mem_insert_of_mem q'.property⟩).val) = n / r ^ k := by
                    have hmul : r ^ k * (∏ q' : ↥T, q'.val ^ (f ⟨q'.val, Finset.mem_insert_of_mem q'.property⟩).val) =
                        r ^ k * (n / r ^ k) := by
                      rw [Nat.mul_div_cancel' hdvd, ← hk_eq]; exact h1'
                    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
                  have hqd : q ^ (f ⟨q, Finset.mem_insert_of_mem hqT⟩).val ∣ n / r ^ k := by
                    rw [← hpr]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨q, hqT⟩ : ↥T))
                  have := (dBeurl_exp_bound (hT q (Finset.mem_insert_of_mem hqT))
                    (Nat.one_le_iff_ne_zero.mpr hq0) hqd).1
                  omega
                have hv := congrArg (fun g : ↥T → Fin (n / r ^ k + 1) => (g ⟨q, hqT⟩).val) heq
                simpa [Nat.min_eq_left (hle_of f1 h1), Nat.min_eq_left (hle_of f2 h2)] using hv
            · intro h hh
              have hk_lt : k < n + 1 := (dBeurl_exp_bound hr2 hn1 hdvd).1
              let f : ↥(insert r T) → Fin (n + 1) := fun q =>
                if he : q.val = r then ⟨k, hk_lt⟩
                else ⟨(h ⟨q.val, (Finset.mem_insert.mp q.property).resolve_left he⟩).val,
                  by have := (h ⟨q.val, (Finset.mem_insert.mp q.property).resolve_left he⟩).isLt; omega⟩
              have hf_r : (f ⟨r, Finset.mem_insert_self r T⟩).val = k := by simp [f]
              have hf_mem : f ∈ S.filter (fun f => r ^ (f ⟨r, Finset.mem_insert_self r T⟩).val = r ^ k) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hf_r]⟩
                rw [hprod_split f]
                have hrest : (∏ q : ↥T, q.val ^ (f ⟨q.val, Finset.mem_insert_of_mem q.property⟩).val) =
                    ∏ q : ↥T, q.val ^ (h q).val := Finset.prod_congr rfl fun q _ => by
                  have hne : q.val ≠ r := fun he => hr (he ▸ q.property)
                  simp [f, hne]
                rw [hf_r, hrest, (Finset.mem_filter.mp hh).2, Nat.mul_div_cancel' hdvd]
              refine ⟨f, hf_mem, ?_⟩
              funext q; apply Fin.ext
              have hne : q.val ≠ r := fun he => hr (he ▸ q.property)
              have hle : (h q).val ≤ n / r ^ k := by have := (h q).isLt; omega
              simp [f, hne, Nat.min_eq_left hle]
          · rw [ite_eq_right hpow, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f _ heq; exact hpow ⟨(f ⟨r, Finset.mem_insert_self r T⟩).val, heq⟩
        have hcg : ∀ d, g d = ((if ∃ k : ℕ, r ^ k = d then 1 else 0 : ℕ) : ℂ) := fun d => by
          dsimp only [g]; split_ifs <;> simp
        simp_rw [hcg]
        exact_mod_cast hnat
    have hmul_sum := LSeriesSummable.convolution hsg hsT
    have hmul_eq := LSeries_convolution' hsg hsT
    rw [Finset.prod_insert hr, ← hLg, ← heqT]
    have hcf_eq : (fun n => (countFac (insert r T) n : ℂ)) =
        LSeries.convolution g (fun n => (countFac T n : ℂ)) := funext hconv
    rw [hcf_eq]
    exact ⟨hmul_sum, hmul_eq⟩

lemma LSeries_dSet_R {R : ℕ → Bool}
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n => (dSet R n : ℂ)) s ∧
    LSeries (fun n => (dSet R n : ℂ)) s =
      Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0) := by
  classical
  let TN : ℕ → Finset ℕ := fun N => (Finset.Icc 2 N).filter fun r => R r = true
  have hTN_ge2 : ∀ N : ℕ, ∀ r ∈ TN N, 2 ≤ r := fun _ r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hneg_log_bd : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ‖-Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := fun {z} hz => by
    rw [norm_neg, show 1 - z = 1 + (-z) by ring]
    have h := Complex.norm_log_one_add_half_le_self (z := -z) (by rwa [norm_neg])
    rw [norm_neg] at h; linarith [norm_nonneg z]
  have hreal_log_bd : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → -Real.log (1 - x) ≤ 2 * x := fun {x} hx0 hx1 => by
    have h := Complex.norm_log_one_add_half_le_self (z := -(x : ℂ)) (by simpa [abs_of_nonneg hx0] using hx1)
    have heq : 1 + -(x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith)), norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx0] at h
    linarith [hx0]
  have hlog_summ : Summable (fun r : ℕ => if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0) := by
    let r0 : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / s.re)))
    refine Summable.of_norm_bounded_eventually (g := fun r : ℕ =>
      if R r then 2 * (r : ℝ) ^ (-s.re) else 0)
      ((hRsumm s.re hs).mul_left 2 |>.congr fun r => by split_ifs <;> ring) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop r0] with r hr
    by_cases hRr : R r = true
    · rw [ite_eq_left hRr, ite_eq_left hRr]
      have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
      have hr_pow : (r : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (1 / s.re) ≤ (r : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (le_max_right _ _).trans hr)
        have h2 : (2 : ℝ) ≤ (r : ℝ) ^ s.re := by
          have := Real.rpow_le_rpow (by positivity) h1 hs.le
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hs.ne', Real.rpow_one] at this
        rw [Real.rpow_neg (by positivity), one_div]
        exact inv_anti₀ (by norm_num) h2
      have hnz : ‖(r : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp]
        exact hr_pow
      have := hneg_log_bd hnz
      rwa [Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp] at this
    · simp [hRr]
  have hRlog_summ : Summable (fun r : ℕ => if R r then -Real.log (1 - (r : ℝ) ^ (-s.re)) else 0) := by
    let r0 : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / s.re)))
    refine Summable.of_norm_bounded_eventually (g := fun r : ℕ =>
      if R r then 2 * (r : ℝ) ^ (-s.re) else 0)
      ((hRsumm s.re hs).mul_left 2 |>.congr fun r => by split_ifs <;> ring) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop r0] with r hr
    by_cases hRr : R r = true
    · rw [ite_eq_left hRr, ite_eq_left hRr, Real.norm_eq_abs]
      have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
      have hr_pow : (r : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (1 / s.re) ≤ (r : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (le_max_right _ _).trans hr)
        have h2 : (2 : ℝ) ≤ (r : ℝ) ^ s.re := by
          have := Real.rpow_le_rpow (by positivity) h1 hs.le
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hs.ne', Real.rpow_one] at this
        rw [Real.rpow_neg (by positivity), one_div]
        exact inv_anti₀ (by norm_num) h2
      have hnn : 0 ≤ -Real.log (1 - (r : ℝ) ^ (-s.re)) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg r) (-s.re)]))
      rw [abs_of_nonneg hnn]
      exact hreal_log_bd (by positivity) hr_pow
    · simp [hRr]
  have hprod_eq_exp : ∀ N : ℕ,
      (∏ r ∈ TN N, (1 - (r : ℂ) ^ (-s))⁻¹) =
      Complex.exp (∑ r ∈ TN N, -Complex.log (1 - (r : ℂ) ^ (-s))) := fun N => by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := hTN_ge2 N r hr
    have hlt : ‖(r : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by linarith)
    have hne : 1 - (r : ℂ) ^ (-s) ≠ 0 := fun h => by
      have : (r : ℂ) ^ (-s) = 1 := by linear_combination -h
      rw [this, norm_one] at hlt; linarith
    rw [Complex.exp_neg, Complex.exp_log hne]
  have hRprod_eq_exp : ∀ N : ℕ,
      (∏ r ∈ TN N, (1 - (r : ℝ) ^ (-s.re))⁻¹) =
      Real.exp (∑ r ∈ TN N, -Real.log (1 - (r : ℝ) ^ (-s.re))) := fun N => by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := hTN_ge2 N r hr
    have hlt : (r : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by linarith)
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  have hRterm_nn : ∀ r : ℕ, 0 ≤ if R r then -Real.log (1 - (r : ℝ) ^ (-s.re)) else 0 := fun r => by
    by_cases hRr : R r = true
    · rw [ite_eq_left hRr]; have hr2 := hR2 r hRr
      have hlt : (r : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by linarith)
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg r) (-s.re)]))
    · simp [hRr]
  have hcf_le_dSet : ∀ N n : ℕ, countFac (TN N) n ≤ dSet R n := fun N n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [countFac, dSet, dBeurl]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [countFac, ite_eq_right hn, dSet, dBeurl_eq_card_finsupp R hn]
      refine Finset.card_le_card_of_injOn (fun f i =>
        ⟨if h : i.val + 2 ∈ TN N then (f ⟨i.val + 2, h⟩).val else 0, by
          split_ifs with h
          · exact (f ⟨i.val + 2, h⟩).isLt
          · omega⟩) ?_ ?_
      · intro f hf
        have hpf := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i hne => by
          by_cases h : i.val + 2 ∈ TN N
          · exact (Finset.mem_filter.mp h).2
          · simp [h] at hne⟩
        calc (∏ i : Fin (n - 1), (i.val + 2) ^ (if h : i.val + 2 ∈ TN N then (f ⟨i.val + 2, h⟩).val else 0))
            = ∏ r ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2),
                r ^ (if h : r ∈ TN N then (f ⟨r, h⟩).val else 0) :=
              (Finset.prod_image
                (f := fun r => r ^ (if h : r ∈ TN N then (f ⟨r, h⟩).val else 0))
                (g := fun i : Fin (n - 1) => i.val + 2)
                (by intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega))).symm
          _ = ∏ r ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) ∩ TN N,
                r ^ (if h : r ∈ TN N then (f ⟨r, h⟩).val else 0) :=
              (Finset.prod_subset Finset.inter_subset_left fun r hr hnr => by
                have hnt : r ∉ TN N := fun ht => hnr (Finset.mem_inter.mpr ⟨hr, ht⟩); simp [hnt]).symm
          _ = ∏ r ∈ TN N, r ^ (if h : r ∈ TN N then (f ⟨r, h⟩).val else 0) :=
              Finset.prod_subset Finset.inter_subset_right fun r hr hnr => by
                have hni : r ∉ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) := fun hi =>
                  hnr (Finset.mem_inter.mpr ⟨hi, hr⟩)
                have h0 : (f ⟨r, hr⟩).val = 0 := by
                  by_contra hne
                  have hdvd : r ^ (f ⟨r, hr⟩).val ∣ n :=
                    Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q : TN N => q.val ^ (f q).val) (Finset.mem_univ (⟨r, hr⟩ : TN N)))
                      (dvd_of_eq hpf)
                  have hlt := (dBeurl_exp_bound (hTN_ge2 N r hr) hn1 hdvd).2 hne
                  have hr2 : 2 ≤ r := hTN_ge2 N r hr
                  exact hni (Finset.mem_image.mpr ⟨⟨r - 2, hlt⟩, Finset.mem_univ _, by dsimp only; omega⟩)
                simp [hr, h0]
          _ = ∏ r : TN N, r.val ^ (f r).val := by
              rw [← Finset.prod_coe_sort (TN N)]; exact Finset.prod_congr rfl fun r _ => by simp [r.property]
          _ = n := hpf
      · intro f1 h1 f2 h2 heq
        funext ⟨r, hr⟩; apply Fin.ext
        by_cases hlt : r - 2 < n - 1
        · have hr2 : 2 ≤ r := hTN_ge2 N r hr
          have hv := congrArg (fun g : Fin (n - 1) → Fin (n + 1) => (g ⟨r - 2, hlt⟩).val) heq
          have hre : (⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2 = r := by dsimp only; omega
          have hmem' : (⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2 ∈ TN N := by rw [hre]; exact hr
          have hsub : (⟨(⟨r - 2, hlt⟩ : Fin (n - 1)).val + 2, hmem'⟩ : TN N) = ⟨r, hr⟩ := Subtype.ext hre
          dsimp only at hv
          rw [dite_eq_left hmem', dite_eq_left hmem', hsub] at hv
          exact hv
        · have h0 : ∀ f ∈ Finset.univ.filter (fun f : TN N → Fin (n + 1) => ∏ q : TN N, q.val ^ (f q).val = n),
              (f ⟨r, hr⟩).val = 0 := fun f hf => by
            by_contra hne
            have hdvd : r ^ (f ⟨r, hr⟩).val ∣ n :=
              Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q : TN N => q.val ^ (f q).val) (Finset.mem_univ (⟨r, hr⟩ : TN N)))
                (dvd_of_eq (Finset.mem_filter.mp hf).2)
            exact hlt ((dBeurl_exp_bound (hTN_ge2 N r hr) hn1 hdvd).2 hne)
          rw [h0 f1 h1, h0 f2 h2]
  have hreal_bound : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (dSet R n : ℝ) * (n : ℝ) ^ (-s.re)) ≤
      Real.exp (∑' r : ℕ, if R r then -Real.log (1 - (r : ℝ) ^ (-s.re)) else 0) := by
    intro N
    obtain ⟨hsR, heqR⟩ := LSeries_countFac (TN N) (hTN_ge2 N) (show 0 < (s.re : ℂ).re by simpa using hs)
    have hsum_eq : (∑ n ∈ Finset.range (N + 1), (dSet R n : ℝ) * (n : ℝ) ^ (-s.re)) =
        ∑ n ∈ Finset.range (N + 1), ‖LSeries.term (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ) n‖ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [dSet, dBeurl, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re,
          div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n),
          countFac_eq_dSet hn0 (by have := Finset.mem_range.mp hn; omega)]
    rw [hsum_eq]
    have hle_tsum : (∑ n ∈ Finset.range (N + 1), ‖LSeries.term (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ) n‖) ≤
        (LSeries (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ)).re := by
      have heq_t : LSeries (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ) =
          ∑' n : ℕ, ((‖LSeries.term (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) := by
        unfold LSeries; refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re,
            Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
      rw [heq_t, ← Complex.ofReal_tsum, Complex.ofReal_re]
      exact hsR.norm.sum_le_tsum _ fun _ _ => norm_nonneg _
    have hrhs_re : (LSeries (fun k => (countFac (TN N) k : ℂ)) (s.re : ℂ)).re =
        ∏ r ∈ TN N, (1 - (r : ℝ) ^ (-s.re))⁻¹ := by
      rw [heqR]
      have : (∏ r ∈ TN N, (1 - (r : ℂ) ^ (-(s.re : ℂ)))⁻¹) =
          ((∏ r ∈ TN N, (1 - (r : ℝ) ^ (-s.re))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun r hr => ?_
        have hr0 : (0 : ℝ) < r := by exact_mod_cast (by have := hTN_ge2 N r hr; omega : 0 < r)
        rw [show (r : ℂ) ^ (-(s.re : ℂ)) = (((r : ℝ) ^ (-s.re) : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow hr0.le]; push_cast; rfl]
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hrhs_re, hRprod_eq_exp N] at hle_tsum
    refine hle_tsum.trans (Real.exp_le_exp.mpr ?_)
    have : (∑ r ∈ TN N, -Real.log (1 - (r : ℝ) ^ (-s.re))) =
        ∑ r ∈ Finset.Icc 2 N, if R r then -Real.log (1 - (r : ℝ) ^ (-s.re)) else 0 := by
      dsimp only [TN]; rw [Finset.sum_filter]
    rw [this]
    exact hRlog_summ.sum_le_tsum _ fun r _ => hRterm_nn r
  have hs_dSet : LSeriesSummable (fun n => (dSet R n : ℂ)) s := by
    have hnorm_s : Summable (fun n : ℕ => (dSet R n : ℝ) * (n : ℝ) ^ (-s.re)) :=
      summable_of_sum_range_le
        (c := Real.exp (∑' r : ℕ, if R r then -Real.log (1 - (r : ℝ) ^ (-s.re)) else 0))
        (fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        fun N => by
          cases N with
          | zero => simp; exact Real.exp_nonneg _
          | succ N => exact hreal_bound N
    refine Summable.of_norm_bounded (g := fun n : ℕ => (dSet R n : ℝ) * (n : ℝ) ^ (-s.re)) hnorm_s fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero, dSet, dBeurl]
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have htend_L : Tendsto (fun N : ℕ => LSeries (fun n => (countFac (TN N) n : ℂ)) s)
      atTop (𝓝 (LSeries (fun n => (dSet R n : ℂ)) s)) := by
    refine tendsto_tsum_of_dominated_convergence hs_dSet.norm (fun n => ?_) (Eventually.of_forall fun N n => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, countFac_eq_dSet hn0 hN]
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
          Complex.norm_natCast, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcf_le_dSet N n) (norm_nonneg _)
  have htend_exp : Tendsto (fun N : ℕ => ∏ r ∈ TN N, (1 - (r : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0))) := by
    have hsum_t : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N + 1),
          if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0)
        atTop (𝓝 (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0)) :=
      hlog_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsum_eq : ∀ N : ℕ, 1 ≤ N → (∑ r ∈ TN N, -Complex.log (1 - (r : ℂ) ^ (-s))) =
        ∑ r ∈ Finset.range (N + 1), if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0 := fun N hN => by
      have : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have h0 : R 0 = false := by
        cases hv : R 0 with
        | false => rfl
        | true => exact absurd (hR2 0 hv) (by decide)
      have h1 : R 1 = false := by
        cases hv : R 1 with
        | false => rfl
        | true => exact absurd (hR2 1 hv) (by decide)
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, zero_add, TN, Finset.sum_filter]
    exact (Complex.continuous_exp.continuousAt.tendsto.comp hsum_t).congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_apply]
      rw [hprod_eq_exp N, hsum_eq N hN])
  have heq_t := htend_L.congr fun N => (LSeries_countFac (TN N) (hTN_ge2 N) hs).2
  exact ⟨hs_dSet, tendsto_nhds_unique heq_t htend_exp⟩

end Bh02Proof
