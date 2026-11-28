import Mathlib
open Finset
theorem Conjectures.Cuts.Task99950cab5c8977334dbea5e5 : have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.range x3, (∑ x5 ∈ Finset.range x2 with x5 % x3 = x4, x1 x5) ^ (2 : ℕ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℕ → ℝ) (x4 x5 : ℕ), (0 : ℕ) < x5 → x1 x3 x4 x5 = ∑ x7 ∈ Finset.range x4, x3 x7 ^ (2 : ℕ) + (2 : ℝ) * x2 x3 x4 x5
:= by
  classical
  intro energy correlations w N q hq
  let R := range N
  let B := (R ×ˢ R).filter (fun p : ℕ × ℕ => p.1 % q = p.2 % q)
  let f (p : ℕ × ℕ) := w p.1 * w p.2
  have hB (p : ℕ × ℕ) : p ∈ B ↔ p.1 < N ∧ p.2 < N ∧ p.1 % q = p.2 % q := by
    simp only [B,R,mem_filter,mem_product,mem_range]; tauto
  have expand : energy w N q = ∑ p ∈ B, f p := by
    rw [← sum_fiberwise_of_maps_to (s:=B) (t:=range q) (g:=fun p => p.1 % q)
      (fun p _ => mem_range.mpr (Nat.mod_lt _ hq)) f]
    apply sum_congr rfl
    intro r hr
    let C := R.filter fun x => x % q = r
    have he : B.filter (fun p => p.1 % q = r) = C ×ˢ C := by
      ext p
      simp only [mem_filter,hB,mem_product,C,R,mem_range]
      aesop
    rw [he,sum_product,pow_two,sum_mul]
    apply sum_congr rfl
    intro i hi
    exact mul_sum ..
  let D := B.filter (fun p => p.1 = p.2)
  let U := B.filter (fun p => p.1 < p.2)
  let L := B.filter (fun p => p.2 < p.1)
  have splitB : (∑ p ∈ B, f p) = (∑ p ∈ D, f p) + (∑ p ∈ U, f p) + ∑ p ∈ L, f p := by
    simp only [D,U,L,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · simp [h]
    · simp [h,h.ne',not_lt_of_ge h.le]
  have diag : (∑ p ∈ D, f p) = ∑ i ∈ R, w i^2 := by
    symm
    apply sum_bij (fun i _ => (i,i))
    · intro i hi; exact mem_filter.mpr ⟨(hB _).mpr ⟨mem_range.mp hi,mem_range.mp hi,rfl⟩,rfl⟩
    · intro i hi j hj h; exact congrArg Prod.fst h
    · rintro ⟨i,j⟩ hp
      obtain ⟨hb,e⟩ := mem_filter.mp hp
      exact ⟨i,mem_range.mpr ((hB _).mp hb).1,Prod.ext rfl e⟩
    · intro i _; simp [f,pow_two]
  have symmUL : (∑ p ∈ L, f p) = ∑ p ∈ U, f p := by
    apply sum_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hb,he⟩ := mem_filter.mp hp
      obtain ⟨h1,h2,h3⟩ := (hB _).mp hb
      exact mem_filter.mpr ⟨(hB _).mpr ⟨h2,h1,h3.symm⟩,he⟩
    · intro p hp r hr he; exact Prod.swap_injective he
    · intro p hp
      obtain ⟨hb,he⟩ := mem_filter.mp hp
      obtain ⟨h1,h2,h3⟩ := (hB _).mp hb
      exact ⟨p.swap,mem_filter.mpr ⟨(hB _).mpr ⟨h2,h1,h3.symm⟩,he⟩,rfl⟩
    · intro p _; exact mul_comm ..
  have upper : correlations w N q = ∑ p ∈ U, f p := by
    unfold correlations
    rw [sum_sigma']
    apply sum_bij (fun z _ => (z.2, z.2 + q*z.1))
    · rintro ⟨k,i⟩ hz
      obtain ⟨hk,hi⟩ := mem_sigma.mp hz
      obtain ⟨hk0,hkN⟩ := mem_Icc.mp hk
      have hi' : i < N - q*k := mem_range.mp hi
      have hkq : 0 < q*k := Nat.mul_pos hq hk0
      exact mem_filter.mpr ⟨(hB _).mpr ⟨by dsimp; omega,by dsimp; omega,by simp [Nat.add_mod]⟩,by dsimp; omega⟩
    · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp at h1 h2
      subst j
      have e : a=b := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h2)
      subst b
      rfl
    · rintro ⟨i,j⟩ hp
      obtain ⟨hb,hij⟩ := mem_filter.mp hp
      obtain ⟨hi,hj,he⟩ := (hB _).mp hb
      change i<j at hij
      obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hij.le).mp he
      have hji : j=i+q*k := by omega
      have hk0 : 1 ≤ k := by
        by_contra! hn
        have hh : k = 0 := by omega
        rw [hh, Nat.mul_zero, Nat.add_zero] at hji
        omega
      have hkN : k ≤ (N-1)/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; dsimp at hj; omega)
      exact ⟨⟨k,i⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk0,hkN⟩,mem_range.mpr (show i < N - q*k by change j < N at hj; omega)⟩,Prod.ext rfl hji.symm⟩
    · intro _ _; rfl
  rw [expand,splitB,diag,symmUL,← upper]
  change _ = (∑ i ∈ R, w i ^ 2) + 2 * correlations w N q
  ring
