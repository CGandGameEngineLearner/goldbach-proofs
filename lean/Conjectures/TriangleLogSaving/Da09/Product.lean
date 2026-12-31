import Conjectures.TriangleLogSaving.Da09.Defs

open Finset
namespace Lad

theorem arc_mem {Y N : ℕ} {h : ℝ} {P : ℕ → ℝ} {i : ℕ} {e : ℕ × ℕ} (he : e ∈ net Y N h P i) :
    e.1 ∈ band Y h (P i) ∧ e.2 ∈ band Y h (P (i+1)) :=
  mem_product.mp (mem_filter.mp he).1

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem bandEq {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i j a b : ℕ} (hi : i ≤ 2*K+1) (hj : j ≤ 2*K+1)
    (ha : a ∈ band Y h (P i)) (hb : b ∈ band Y h (P j)) (he : a = b) : i = j := by
  by_contra hn
  exact disjoint_left.mp (g.apart i hi j hj hn) (he ▸ ha : b ∈ band Y h (P i)) hb

theorem material {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i : ℕ} (hi : i ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ net Y N h P i) :
    e.1*e.2 ∈ fine N ∧ ¬ (e.1*e.2).Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D →
    (d ∣ e.1*e.2 ↔ d = e.1 ∨ d = e.2) := by
  obtain ⟨ha,hb⟩ := arc_mem he
  obtain ⟨hp,pl,pu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,ql,qu⟩ := (mem_filter.mp hb).2
  obtain ⟨hl,hu⟩ := g.rect i hi
  obtain ⟨pa,_,_,pc⟩ := g.sizes i (by omega)
  obtain ⟨qa,_,_,qc⟩ := g.sizes (i+1) (by omega)
  have h1 : N ≤ 4*(e.1*e.2) := by
    have H := hl.trans (mul_le_mul pl ql (by linarith) (by positivity))
    exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by linarith)
  have h2 : 2*(e.1*e.2) < N := by
    have H : (e.1:ℝ) * e.2 < ((1+h)*P i)*((1+h)*P (i+1)) := by
      have hpos : 0 < (e.2:ℝ) := by exact_mod_cast hq.pos
      have hpos' : 0 < (1+h)*P i := by linarith
      gcongr
    exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by linarith)
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : e.1*e.2 ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨?_,Nat.not_prime_mul hp.ne_one hq.ne_one,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,(mem_filter.mp he).2,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact_mod_cast pc.trans_le (pow_le_pow_left₀ (by linarith) pl 3)
      · rw [hm]
        exact_mod_cast qc.trans_le (pow_le_pow_left₀ (by linarith) ql 3)
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show e.1 ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : e.2 = e.1*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      have := bandEq g (by omega) (by omega) ha hb
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
      omega
  · intro d hd hD
    have small := g.low
    have lt : d < e.1*e.2 := by omega
    constructor
    · rintro ⟨b,eq⟩
      rcases hp.dvd_mul.mp (show e.1 ∣ d*b by rw [← eq]; exact dvd_mul_right _ _) with h|h
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = a*b := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← mul_assoc])
        rcases (Nat.dvd_prime hq).mp (show a ∣ e.2 from ⟨b,eq'⟩) with h|h
        · exact .inl (by rw [h,mul_one])
        · rw [h] at lt
          exact (lt_irrefl _ lt).elim
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = d*a := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [eq,mul_left_comm])
        exact .inr (((Nat.dvd_prime hq).mp ⟨_,eq'⟩).resolve_left (by omega))
    · rintro (rfl|rfl)
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _

theorem unique {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i j : ℕ} (hi : i ≤ 2*K) (hj : j ≤ 2*K) {e f : ℕ × ℕ}
    (he : e ∈ net Y N h P i) (hf : f ∈ net Y N h P j) (hx : e.1*e.2 = f.1*f.2) : i = j ∧ e = f := by
  obtain ⟨ha,hb⟩ := arc_mem he
  obtain ⟨hc,hd⟩ := arc_mem hf
  have hp := (mem_filter.mp ha).2.1
  rcases factorEq (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 hp
      (by rw [← hx]; exact dvd_mul_right _ _) with h|h
  · exact ⟨bandEq g (by omega) (by omega) ha hc h,
      Prod.ext h (Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← h] at hx))⟩
  · have h' : e.2 = f.1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hx,h,mul_comm])
    have := bandEq g (by omega) (by omega) ha hd h
    have := bandEq g (by omega) (by omega) hb hc h'
    omega

end Lad
