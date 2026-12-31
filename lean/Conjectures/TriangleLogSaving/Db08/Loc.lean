import Conjectures.TriangleLogSaving.Db08.Defs
import Conjectures.TriangleLogSaving.Db08.Inc
open Finset
namespace DBEnd

private theorem loc_upper {K A N : ℕ} (hl : 1 ≤ L K)
    (hu : (N:ℝ) ≤ (↑(8^K : ℕ):ℝ)*(1+1 / L K^A)) :
    N < (base K)^2 * (base K + width K A) := by
  have hc : 8^K = (base K)^3 := by unfold base; rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  rw [hc, Nat.cast_pow] at hu
  have hw : (base K : ℝ) / L K ^ A < width K A := by
    unfold width
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hb : 0 < (base K : ℝ) := by unfold base; positivity
  have hh := mul_lt_mul_of_pos_left hw (pow_pos hb 2)
  have hz : 0 < L K ^ A := pow_pos (by linarith) _
  have he : (base K : ℝ)^3 * (1+1 / L K^A) =
      (base K : ℝ)^3 + (base K : ℝ)^2 * ((base K : ℝ) / L K ^ A) := by
    field_simp
  rw [he] at hu
  have : (N : ℝ) < (base K : ℝ)^2 * ((base K : ℝ) + width K A) := by linarith
  exact_mod_cast this

private theorem loc_bounds {u w N D p q : ℕ} (hp : 0 < p)
    (hu : 0 < u) (hn : u^3 ≤ N) (hh : N < u^2*(u+w))
    (hd : u*N ≤ 4*D^2) (hq : D < q) (hx : 2*(p*q) < N) (hc : N < p^3) :
    u < p ∧ u*p^2 < N ∧ p-u < w ∧ u^2/2 ≤ q ∧ q-u^2/2 < w*u := by
  have hpu : u < p := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 3).trans hn)) hc
  have hn0 : 0 < N := (pow_pos hu 3).trans_le hn
  have h1 : u*N*p^2 < N*N := calc
    _ ≤ 4*D^2*p^2 := Nat.mul_le_mul_right _ hd
    _ ≤ 4*q^2*p^2 := by gcongr
    _ = (2*(p*q))^2 := by ring
    _ < N^2 := by gcongr
    _ = N*N := by ring
  have h2 : u*p^2 < N := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    convert h1 using 1
    ring
  have h3 : u^2*p < u^2*(u+w) := calc
    _ = u*(u*p) := by ring
    _ ≤ u*p^2 := by rw [sq]; gcongr
    _ < _ := h2.trans hh
  have h4 := lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  have h5 : u*N ≤ (2*q)^2 := by
    calc
      _ ≤ 4*D^2 := hd
      _ ≤ 4*q^2 := by gcongr
      _ = _ := by ring
  have h6 : u^2 ≤ 2*q := by
    by_contra! h
    have h7 : (2*q)^2 < (u^2)^2 := by gcongr
    have h8 := Nat.mul_le_mul_left u hn
    nlinarith only [h7, h5, h8]
  have h9 : u*(2*q) < u*(u^2+w*u) := calc
    _ = 2*(u*q) := by ring
    _ ≤ 2*(p*q) := by gcongr
    _ < _ := hx.trans hh |>.trans_eq (by ring)
  have h10 := lt_of_mul_lt_mul_left h9 (Nat.zero_le _)
  omega

theorem locate {K A N D : ℕ} (hk : 2 ≤ K) (hn : 8^K ≤ N) (hl : 1 ≤ L K)
    (hu : (N:ℝ) ≤ (↑(8^K : ℕ):ℝ)*(1+1 / L K^A))
    (he : Even N) (hd : 2*D < N/2) (hd' : 2^(K-1)*(N/2) ≤ D^2) :
    (0 < (tailD N D).card → ∃ p : ℕ, p.Prime ∧ 2^K < p ∧ 2^K*p^2 < N) ∧
    (tailD N D).card ≤ ∑ i ∈ leftP K A, (rightP N K A (base K+i)).card := by
  have hn' : (base K)^3 ≤ N := by
    unfold base
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hn
  have hd2 : N/2 ≤ D^2 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(K-1))).trans hd'
  have hd4 : base K*N ≤ 4*D^2 := by
    have hK : base K = 2^(K-1)*2 := by
      unfold base
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hN : 2*(N/2) = N := Nat.mul_div_cancel' he.two_dvd
    rw [hK]
    calc
      _ = 2^(K-1)*2*(2*(N/2)) := by rw [hN]
      _ = 4*(2^(K-1)*(N/2)) := by ring
      _ ≤ _ := by gcongr
  let f : ℕ → Σ _ : ℕ, ℕ := fun x => ⟨x.minFac - base K, x/x.minFac - (base K)^2/2⟩
  let T := (leftP K A).sigma fun i => rightP N K A (base K+i)
  have data : ∀ x ∈ tailD N D, x.minFac.Prime ∧ base K < x.minFac ∧
      base K*x.minFac^2 < N ∧ f x ∈ T ∧
      x = (base K + (f x).1) * ((base K)^2/2 + (f x).2) := by
    intro x hx
    obtain ⟨hxF, hnp, hq⟩ := mem_filter.mp hx
    obtain ⟨hp, -, hqP, -, heq⟩ := factors hd hd2 hxF hnp
    unfold F at hxF
    simp only [mem_filter] at hxF
    obtain ⟨⟨⟨-, -, hxN⟩, hNP, hcube⟩, -⟩ := hxF
    rw [← show x.minFac * (x / x.minFac) = x from heq.symm] at hxN hNP
    obtain ⟨h1, h2, h3, h4, h5⟩ := loc_bounds hp.pos (by unfold base; positivity)
      hn' (loc_upper hl hu) hd4 hq hxN hcube
    refine ⟨hp, h1, h2, ?_, ?_⟩
    · simp only [T, f, mem_sigma, leftP, rightP, mem_filter, mem_range,
        Nat.add_sub_of_le h1.le, Nat.add_sub_of_le h4]
      exact ⟨⟨h3, hp⟩, h5, hqP, hNP, hxN⟩
    · simpa only [f, Nat.add_sub_of_le h1.le, Nat.add_sub_of_le h4] using heq
  constructor
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hp, h1, h2, -⟩ := data x hx
    exact ⟨_, hp, h1, h2⟩
  · rw [← card_sigma]
    apply card_le_card_of_injOn f
    · exact fun x hx => (data x hx).2.2.2.1
    · intro x hx y hy hxy
      exact (data x hx).2.2.2.2.trans (by rw [hxy]; exact (data y hy).2.2.2.2.symm)

end DBEnd
