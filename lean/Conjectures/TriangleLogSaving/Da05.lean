import Mathlib
import Conjectures.TriangleLogSaving.Da04
import Conjectures.TriangleLogSaving.Pf09.SieveCore

namespace SweepDa05

open Finset Pf09 Filter
open scoped Classical
noncomputable section

def loc (N j : ℕ) := N/4 + 1 + 2*j

def admissible (N : ℕ) := (range (N/8)).filter fun j =>
  (N-loc N j).Prime ∧ N^2 < (loc N j).minFac^5

def complete (N q : ℕ) := (range q).filter fun r =>
  ∀ i < 3, r+i*q ∈ admissible N

def offsets (q : ℕ) : Finset ℕ := {0, 2*q, 4*q}

variable {q a N j r n : ℕ}

theorem off_card (hq : 0 < q) : (offsets q).card = 3 := by
  simp [offsets, show 0 ≠ 2*q by omega, show 0 ≠ 4*q by omega, show 2*q ≠ 4*q by omega]

theorem adm_info (hj : j ∈ admissible N) :
    N/2 < N-loc N j ∧ (N-loc N j).Prime := by
  obtain ⟨hj,hp,_⟩ := mem_filter.mp hj
  have := mem_range.mp hj
  exact ⟨by unfold loc; omega,hp⟩

theorem extract_complete (hr : r ∈ complete N q) : ∀ i < 3, r+i*q ∈ admissible N := by
  simp only [complete, mem_filter] at hr
  exact hr.2

theorem count (hEven : 8 ∣ N) :
    (complete N q).card ≤ (cluster (N/2) (offsets q)).card := by
  refine card_le_card_of_injOn (fun r => N-loc N r) ?_ ?_
  · intro r hr
    have h := extract_complete hr
    have h0 := adm_info (h 0 (by decide))
    have h1 := adm_info (h 1 (by decide))
    have h2 := adm_info (h 2 (by decide))
    simp only [zero_mul,add_zero,one_mul] at h0 h1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h0.1,by change N-loc N r ≤ 2*(N/2); omega⟩,?_⟩
    intro d hd
    simp only [offsets, mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · simpa using h0
    · rw [show N-loc N r-2*q = N-loc N (r+q) by unfold loc; omega]
      exact h1
    · rw [show N-loc N r-4*q = N-loc N (r+2*q) by unfold loc; omega]
      exact h2
  · intro r hr t ht he
    have h0 := (adm_info (extract_complete hr 0 (by decide))).1
    have h1 := (adm_info (extract_complete ht 0 (by decide))).1
    simp only [zero_mul,add_zero,loc] at h0 h1 he
    omega

theorem safe_prime {p : ℕ} (hp : p.Prime) (h6 : ¬p ∣ 6) (hq : q = 3^a) :
    ¬p ∣ 4*q := by
  intro h
  rcases hp.dvd_mul.mp h with h4|hd
  · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
    exact h6 (dvd_trans h2 (by decide))
  · rw [hq] at hd
    exact h6 (dvd_trans (hp.dvd_of_dvd_pow hd) (by decide))

theorem sift3 {X : ℕ} (hX : Sift5OK X) (hq : q = 3^a) :
    ((cluster X (offsets q)).card : ℝ) * (Real.log X)^3 ≤ K5 * X * (V 6)^5 := by
  have hpos : 0 < q := by rw [hq]; positivity
  have hin (p : ℕ) (hp : p.Prime) (hn : ¬p ∣ 6) :
      Set.InjOn (fun x : ℕ => (x : ZMod p)) (offsets q : Set ℕ) := by
    apply injOn_zmod_of_diff _ (safe_prime hp hn hq)
    intro x hx y hy hxy
    suffices y-x = 4*q ∨ y-x = 2*q by
      rcases this with h|h
      · rw [h]
      · rw [h]
        exact ⟨2,by omega⟩
    simp only [offsets,mem_insert,mem_singleton] at hx hy
    omega
  have h := hX (offsets q) 6 (by decide) (by rw [off_card hpos]; decide)
    (by rw [off_card hpos]; decide) hin
  rwa [off_card hpos] at h

theorem excludes (hN : 486 ≤ N) (hj : j ∈ admissible N) :
    loc N j % 5 ≠ 0 ∧ loc N j % 5 ≠ N % 5 := by
  obtain ⟨hy,hp⟩ := adm_info hj
  constructor
  · intro h
    have hm := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) (Nat.dvd_of_mod_eq_zero h)
    have hl := (mem_filter.mp hj).2.2
    have ht := Nat.pow_le_pow_left hN 2
    have hu := Nat.pow_le_pow_left hm 5
    omega
  · intro h
    have hd := (Nat.modEq_iff_dvd' (show loc N j ≤ N by omega)).mp
      (show loc N j ≡ N [MOD 5] from h)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega

set_option maxHeartbeats 1000000 in
theorem mod_check :
    ∀ x y z : Fin 5, z.val ≠ 0 → y.val ≠ 0 → y.val ≠ (2*z.val) % 5 →
      (y.val+2*z.val) % 5 ≠ 0 →
      x.val ≠ 0 → x.val ≠ y.val →
      (x.val+2*z.val) % 5 ≠ 0 → (x.val+2*z.val) % 5 ≠ y.val →
      (x.val+4*z.val) % 5 ≠ 0 → (x.val+4*z.val) % 5 ≠ y.val → False := by
  decide

theorem no_complete (hN : 486 ≤ N) (hq : q = 3^a) (h1 : N % 5 ≠ 0)
    (h2 : N % 5 ≠ (2*q) % 5) (h3 : (N+2*q) % 5 ≠ 0) : complete N q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  have h := extract_complete hr
  have hx := excludes hN (h 0 (by decide))
  have hy := excludes hN (h 1 (by decide))
  have hz := excludes hN (h 2 (by decide))
  have hq0 : q % 5 ≠ 0 := by
    intro h0
    rw [hq] at h0
    exact (by decide : ¬5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
  simp only [zero_mul,add_zero,one_mul] at hx hy
  rw [show loc N (r+q) = loc N r + 2*q by unfold loc; omega] at hy
  rw [show loc N (r+2*q) = loc N r + 4*q by unfold loc; omega] at hz
  apply mod_check ⟨loc N r % 5,Nat.mod_lt _ (by decide)⟩ ⟨N % 5,Nat.mod_lt _ (by decide)⟩
    ⟨q % 5,Nat.mod_lt _ (by decide)⟩ hq0 h1
  all_goals dsimp only; omega

theorem main_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n N q a d : ℕ, 1 < n → n ≤ N/2 → N/2 ≤ 4*n → 8 ∣ N →
      q = 3^a → d ≤ n → d ≤ 3*(complete N q).card → (d:ℝ) ≤ C*n/(Real.log n)^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp sieve_scale5
  let M := 12 * K5 * (V 6)^5
  have hp := K5pos
  have hv := Vpos 6
  have hm : 0 < M := by unfold M; positivity
  refine ⟨max M ((Real.log B)^3),lt_of_lt_of_le hm (le_max_left ..), ?_⟩
  intro n N q a d hn hlo hhi h8 hq hd hc
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_pos hn'
  apply (le_div_iff₀ (pow_pos hh 3)).mpr
  by_cases hlarge : B ≤ N/2
  · have hs := sift3 (hB _ hlarge) hq
    have hc' : (d:ℝ) ≤ 3*((cluster (N/2) (offsets q)).card:ℝ) := by
      exact_mod_cast (hc.trans (Nat.mul_le_mul_left _ (count h8)))
    have hhi' : ((N/2:ℕ):ℝ) ≤ 4*n := by exact_mod_cast hhi
    have hl := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ ((N/2:ℕ):ℝ) by exact_mod_cast hlo)
    calc
      _ ≤ 3*((cluster (N/2) (offsets q)).card:ℝ) * (Real.log (N/2:ℕ))^3 := by gcongr
      _ = 3 * (((cluster (N/2) (offsets q)).card:ℝ) * (Real.log (N/2:ℕ))^3) := mul_assoc .. 
      _ ≤ 3 * (K5 * ((N/2:ℕ):ℝ) * (V 6)^5) := by gcongr
      _ ≤ 3 * (K5 * (4 * n) * (V 6)^5) := by gcongr
      _ = M * n := by unfold M; ring
      _ ≤ _ := by gcongr; apply le_max_left
  · have hl := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ B by exact_mod_cast (show n ≤ B by omega))
    rw [mul_comm (d:ℝ)]
    exact mul_le_mul (le_trans (pow_le_pow_left₀ hh.le hl _) (le_max_right ..))
      (by exact_mod_cast hd) (by positivity) (le_trans hm.le (le_max_left ..))

end
end SweepDa05

open SweepDa05 Finset

theorem Conjectures.TriangleLogSaving.Da05 : (open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 4 ≤ a →
let n : ℕ := 3^a
let I := Finset.range n
let x := fun N j : ℕ => N/4+1+2*j
let A := fun N : ℕ => (Finset.range (N/8)).filter fun j =>
 (N-x N j).Prime ∧ N^2 < (x N j).minFac^5
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
let q := n/3
let eqTop := fun (u v : ℕ → ℤ) =>
 ∀ h ∈ I, D u 2 h - D v 2 h = D u 2 ((h+q) % n) - D v 2 ((h+q) % n)
let ok := fun (A : Finset ℕ) (u : ℕ → ℤ) =>
 ∀ x ∈ I, if x ∈ A then u x = 1 ∨ u x = -1 else u x = 0
let dist := fun (u v : ℕ → ℤ) => (I.filter fun x => u x ≠ v x).card
∀ N : ℕ, 6*n ≤ N → N ≤ 8*n → 8 ∣ N →
∀ u v : ℕ → ℤ, ok (A N) u → ok (A N) v → eqTop u v →
 (dist u v:ℝ) ≤ C*n/(Real.log n)^3 ∧
 (N % 5 ≠ 0 → N % 5 ≠ (2*q) % 5 → (N+2*q) % 5 ≠ 0 → dist u v = 0)) := by
  obtain ⟨C,hC,h⟩ := main_bound
  refine ⟨C,hC,?_⟩
  intro a ha n I x A D q eqTop ok dist N hN hN' h8 u v hu hv hd
  have hn : 81 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hq : q = 3^(a-1) := by
    change 3^a / 3 = 3^(a-1)
    conv_lhs => rw [show a = (a-1)+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hA : A N ⊆ I := by
    intro j hj
    have hh := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (by omega)
  have hc : dist u v ≤ 3*(complete N q).card := by
    have h0 := (Conjectures.TriangleLogSaving.Da04 3 a Nat.prime_three (by decide)
      (by omega) (A N) hA).1 u v hu hv hd
    refine le_trans h0 (Nat.mul_le_mul_left 3 (card_le_card ?_))
    intro j hj
    simp only [complete,mem_filter] at hj ⊢
    exact hj
  have hdist : dist u v ≤ n := (card_filter_le I _).trans (card_range n).le
  refine ⟨h n N q (a-1) _ (by omega) (by omega) (by omega) h8 hq hdist hc, ?_⟩
  intro h1 h2 h3
  rw [no_complete (by omega) hq h1 h2 h3,card_empty,mul_zero] at hc
  exact Nat.eq_zero_of_le_zero hc
