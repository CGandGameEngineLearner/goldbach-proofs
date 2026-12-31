import Conjectures.TriangleLogSaving.Db03.Defs

open Finset
namespace Dble

private theorem factors {x : ℕ} (hx : 2 ≤ x) (hc : ¬x.Prime)
    (ht : x < x.minFac^3) :
    ∀ d : ℕ, 2 ≤ d → d < x → d ∣ x → d = x.minFac ∨ d = x / x.minFac := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq : 2 ≤ q := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hqp : q.Prime := by
    by_contra h
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p : q ∣ x))
    have hs : p^2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    exact ht.not_ge (calc
      p^3 = p*p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left p hs
      _ = x := he)
  intro d hd hdx hdv
  obtain ⟨k,hk⟩ := hdv
  have hdk := he.trans hk
  rcases hp.dvd_mul.mp (show p ∣ d*k by rw [← hdk]; exact dvd_mul_right p q) with h|h
  · obtain ⟨b,hb⟩ := h
    have hbk : q = b*k := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc, ← hb]; exact hdk)
    rcases (Nat.dvd_prime hqp).mp (show b ∣ q from ⟨k,hbk⟩) with h1|h1
    · left
      simpa [h1, p] using hb
    · rw [h1,he] at hb
      omega
  · obtain ⟨b,hb⟩ := h
    have hdb : q = d*b := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hdk,hb]; ring)
    exact Or.inr (((Nat.dvd_prime hqp).mp ⟨b,hdb⟩).resolve_left (by omega))

private theorem row {D x : ℕ} (hx : 2 ≤ x) (hd : D < x) (hs : x ≤ D^2)
    (ht : x < x.minFac^3) (hc : ¬x.Prime) (h : ℕ → ℝ) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d ∣ x), (h d - h 0)) =
    h x.minFac + h (if x / x.minFac ≤ D ∧ x.minFac ≠ x / x.minFac then
      x / x.minFac else 0) - 2*h 0 := by
  let p := x.minFac
  let q := x / p
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hpD : p ≤ D := by
    have ht' : p^2 ≤ D^2 := (Nat.minFac_sq_le_self (by omega) hc).trans hs
    nlinarith
  have hq : 2 ≤ q := hp.trans (Nat.minFac_le_div (by omega) hc)
  have hm : p ∈ (Icc 2 D).filter (fun d => d ∣ x) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hpD⟩,Nat.minFac_dvd x⟩
  change _ = h p + h (if q ≤ D ∧ p ≠ q then q else 0) - 2*h 0
  by_cases e : q ≤ D ∧ p ≠ q
  · have eq : (Icc 2 D).filter (fun d => d ∣ x) = {p,q} := by
      ext d
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hmem
        obtain ⟨hh,hv⟩ := mem_filter.mp hmem
        obtain ⟨hl,hu⟩ := mem_Icc.mp hh
        exact factors hx hc ht d hl (hu.trans_lt hd) hv
      · rintro (rfl|rfl)
        · exact hm
        · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,e.1⟩,Nat.div_dvd_of_dvd (Nat.minFac_dvd x)⟩
    rw [eq, ite_eq_left e, sum_pair e.2]
    ring
  · have eq : (Icc 2 D).filter (fun d => d ∣ x) = {p} := by
      ext d
      rw [mem_singleton]
      refine ⟨fun hmem => ?_, fun he => he.symm ▸ hm⟩
      obtain ⟨hh,hv⟩ := mem_filter.mp hmem
      obtain ⟨hl,hu⟩ := mem_Icc.mp hh
      have hh' : d = p ∨ d = q := factors hx hc ht d hl (hu.trans_lt hd) hv
      omega
    rw [eq, ite_eq_right e, sum_singleton]
    ring

theorem resolve (N D : ℕ) (hn : 1024 ≤ N) (he : Even N) :
    let X := N/2
    let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
    let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
    X ≤ D^2 → 2*D < X →
    let C := R.filter fun x => ¬x.Prime
    let l := fun x : ℕ => x.minFac
    let r := fun x : ℕ => if x/l x ≤ D ∧ l x ≠ x/l x then x/l x else 0
    ∀ w : ℕ → ℝ, reads D R w ↔ ((∑ x ∈ R, w x) = 0 ∧ conserv C l r w) := by
  intro X I R hs hd C l r w
  obtain ⟨m,hm⟩ := he
  have hD : 1 ≤ D := by
    by_contra! h
    have : D = 0 := by omega
    simp [this] at hs
    omega
  let s := fun d : ℕ => ∑ x ∈ R.filter (fun x => d ∣ x), w x
  have key (h : ℕ → ℝ) :
      (∑ d ∈ Icc 2 D, s d * (h d - h 0)) =
      (∑ x ∈ C, w x * (h (l x) + h (r x))) - (∑ x ∈ C, w x) * (2 * h 0) := by
    simp only [C, s, sum_mul, sum_filter, ite_mul, zero_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hi,_,ht⟩ := mem_filter.mp hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    have hx2 : 2 ≤ x := by omega
    have hdx : D < x := by omega
    have hxs : x ≤ D^2 := by omega
    by_cases hc : x.Prime
    · simp only [hc, not_true, ite_false, sub_zero]
      apply sum_eq_zero
      intro d hmem
      obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
      have hv : ¬ d ∣ x := fun hdiv => by
        have := (Nat.dvd_prime hc).mp hdiv
        omega
      simp [hv]
    · simp only [hc, not_false_eq_true, ite_true, ← mul_sub]
      rw [← sum_filter, ← mul_sum]
      exact congrArg (w x * ·) (row hx2 hdx hxs (by omega) hc h)
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · simpa using hw 1 (mem_Icc.mpr ⟨le_rfl,hD⟩)
    · intro h
      apply sub_eq_zero.mp
      rw [← key h]
      apply sum_eq_zero
      intro d hmem
      obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
      have hz : s d = 0 := hw d (mem_Icc.mpr ⟨by omega,hu⟩)
      rw [hz,zero_mul]
  · rintro ⟨hw,hc⟩ d hd'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd'
    by_cases h1 : d = 1
    · simpa [h1] using hw
    have hmem : d ∈ Icc 2 D := mem_Icc.mpr ⟨by omega,hu⟩
    have hg := key (fun i => if d = i then 1 else 0)
    rw [hc (fun i => if d = i then 1 else 0), sub_self] at hg
    have hz : d ≠ 0 := by omega
    simpa [hz, hmem] using hg

end Dble
