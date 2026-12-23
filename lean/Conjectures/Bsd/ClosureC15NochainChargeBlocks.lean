import Mathlib
import Conjectures.Bsd.ClosureSmallpolyMass

theorem Conjectures.Bsd.ClosureC15NochainChargeBlocks : (∀ (σ ρ C R M : ℝ) (n : ℕ),
  0 < σ → 0 < ρ → 0 ≤ R → 0 ≤ M → 0 < n →
  (let chain : Finset Nat.Primes → ℕ → ℕ → Prop := fun S L l =>
     ∀ (r : ℝ) (m : ℕ) (d : ℕ → ℝ) (c : ℕ → Nat.Primes → ℝ),
       0 < r → m ≤ 4*l → -R*(m : ℝ)*r ≤ d 0 → d l ≤ M*(m : ℝ)*r →
       (∀ j < l, d j + S.sum (fun q => c j q) ≤ d (j+1) + C*r) →
       (∀ q ∈ S, ∀ j, j+n*q.val*L ≤ l →
         σ*(r*(ρ*Real.log (q.val : ℝ))) ≤ (Finset.range (n*q.val*L)).sum (fun k => c (j+k) q)) →
       False;
   (∀ (l b : ℕ) (c : ℕ → ℝ) (t : ℝ), b ∣ l →
      (∀ j, j+b ≤ l → t ≤ (Finset.range b).sum (fun k => c (j+k))) →
      (l : ℝ)*t ≤ (b : ℝ)*(Finset.range l).sum c) ∧
   (∀ (S : Finset Nat.Primes) (L l : ℕ), 0 < L → 0 < l →
      (4*(R+M)+C)*(n : ℝ) < (L : ℝ)*(σ*ρ) →
      (L : ℝ)^2 ≤ S.sum (fun q => Real.log (q.val : ℝ) / (q.val : ℝ)) →
      (∀ q ∈ S, n*q.val*L ∣ l) → chain S L l) ∧
   (∀ (P : Nat.Primes → Prop), (∀ᶠ q in Filter.cofinite, P q) →
      ∃ (L : ℕ) (S : Finset Nat.Primes), 4 ≤ L ∧
        (∀ q ∈ S, P q) ∧
        (L : ℝ)^2 ≤ S.sum (fun q => Real.log (q.val : ℝ) / (q.val : ℝ)) ∧
        S.sum (fun q => Real.log (q.val : ℝ) / (q.val : ℝ)) ≤ (L : ℝ)^2 + 1 ∧
        (4*(R+M)+C)*(n : ℝ) < (L : ℝ)*(σ*ρ) ∧
        ∀ B : ℕ, ∃ l : ℕ, B < l ∧ (∀ q ∈ S, n*q.val*L ∣ l) ∧ chain S L l))) := by
  classical
  intro σ ρ C R M n hσ hρ hR hM hn
  intro chain
  have block (l b : ℕ) (c : ℕ → ℝ) (t : ℝ) (hd : b ∣ l)
      (h : ∀ j, j+b ≤ l → t ≤ (Finset.range b).sum (fun k => c (j+k))) :
      (l : ℝ)*t ≤ (b : ℝ)*(Finset.range l).sum c := by
    obtain ⟨a, rfl⟩ := hd
    have aux : (a : ℝ) * t ≤ (Finset.range (b*a)).sum c := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.mul_succ] at h ⊢
        rw [Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (ih fun j hj => h j (by omega)) (h (b*a) le_rfl)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left aux (by positivity)
  have stop (S : Finset Nat.Primes) (L l : ℕ) (hL : 0 < L) (hl : 0 < l)
      (hbig : (4*(R+M)+C)*(n : ℝ) < (L : ℝ)*(σ*ρ))
      (hmass : (L : ℝ)^2 ≤ S.sum (fun q => Real.log (q.val : ℝ) / (q.val : ℝ)))
      (hd : ∀ q ∈ S, n*q.val*L ∣ l) : chain S L l := by
    intro r m d c hr hm h0 hlast hstep hq
    let T : ℝ := ∑ j ∈ Finset.range l, ∑ q ∈ S, c j q
    have upper : T ≤ (4*(R+M)+C)*((l:ℝ)*r) := by
      have hu : T ≤ ∑ j ∈ Finset.range l, (d (j+1) - d j + C*r) :=
        Finset.sum_le_sum fun j hj => by linarith only [hstep j (Finset.mem_range.mp hj)]
      rw [Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hu
      have hm' : (m : ℝ) ≤ 4 * (l : ℝ) := by exact_mod_cast hm
      have hb := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (R+M)*r by positivity)
      linarith only [hu, hb, h0, hlast]
    have low : ((l : ℝ)*r*(σ*ρ)) * (L : ℝ)^2 ≤ ((n : ℝ)*L)*T := by
      refine (mul_le_mul_of_nonneg_left hmass
        (show 0 ≤ (l:ℝ)*r*(σ*ρ) by positivity)).trans ?_
      unfold T
      rw [Finset.sum_comm (s := Finset.range l), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hmem
      have hp : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
      have eq := block l (n*q.val*L) (fun k => c k q)
        (σ*(r*(ρ*Real.log (q.val : ℝ)))) (hd q hmem) (hq q hmem)
      rw [← mul_div_assoc, div_le_iff₀ hp]
      push_cast at eq
      linarith only [eq]
    have hhi := mul_le_mul_of_nonneg_left upper (show 0 ≤ (n:ℝ)*L by positivity)
    have hlt := mul_lt_mul_of_pos_right hbig (show 0 < (l:ℝ)*r*L by positivity)
    linarith only [low,hhi,hlt]
  refine ⟨block, stop, ?_⟩
  intro P hP
  obtain ⟨a, ha⟩ := exists_nat_gt (((4*(R+M)+C)*(n : ℝ))/(σ*ρ))
  let L := a + 4
  have hL : 4 ≤ L := by omega
  have hbig : (4*(R+M)+C)*(n : ℝ) < (L : ℝ)*(σ*ρ) := by
    apply (div_lt_iff₀ (by positivity : 0 < σ*ρ)).mp
    exact ha.trans_le (Nat.cast_le.mpr (by omega))
  obtain ⟨S, hs, hlo, hhi⟩ := Conjectures.Bsd.ClosureSmallpolyMass hP L
  refine ⟨L, S, hL, hs, hlo, hhi, hbig, ?_⟩
  intro B
  let D := ∏ q ∈ S, n*q.val*L
  have hD : 0 < D := Finset.prod_pos fun q _ =>
    Nat.mul_pos (Nat.mul_pos hn q.property.pos) (by omega)
  let l := D*(B+1)
  have hl : B < l := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hD)
  have hd (q) (hq : q ∈ S) : n*q.val*L ∣ l :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : Nat.Primes => n*q.val*L) hq) _
  exact ⟨l, hl, hd, stop S L l (by omega) (by omega) hbig hlo hd⟩
