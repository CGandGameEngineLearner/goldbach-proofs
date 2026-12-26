import Mathlib

namespace RapidSL
open Finset
private abbrev H (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

private lemma zeroCount (p : ℕ) [Fact p.Prime] :
    (univ.filter (fun g : H p => g.val 0 0 = 0)).card = p * (p-1) := by
  classical
  let S := (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))
  have hs : S.card = p * (p-1) := by
    simp [S,card_erase_of_mem, ZMod.card]
  rw [← hs]
  refine card_bij (fun g _ => (g.val 1 1, g.val 0 1)) ?_ ?_ ?_
  · intro g hg
    have hd := g.det_coe
    rw [Matrix.det_fin_two, (mem_filter.mp hg).2] at hd
    refine mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    intro hz
    change g.val 0 1 = 0 at hz
    simp [hz] at hd
  · intro g hg h hh he
    have ha := (mem_filter.mp hg).2
    have hb := (mem_filter.mp hh).2
    have hd := g.det_coe
    have hd' := h.det_coe
    have h1 : g.val 1 1 = h.val 1 1 := congrArg Prod.fst he
    have h2 : g.val 0 1 = h.val 0 1 := congrArg Prod.snd he
    rw [Matrix.det_fin_two, ha, h2, zero_mul, zero_sub] at hd
    rw [Matrix.det_fin_two, hb, zero_mul, zero_sub] at hd'
    have hn : h.val 0 1 ≠ 0 := by intro hz; simp [hz] at hd'
    have h3 := mul_left_cancel₀ hn (neg_injective (hd.trans hd'.symm))
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha.trans hb.symm
    · exact h2
    · exact h3
    · exact h1
  · rintro ⟨d,b⟩ hs
    have hb : b ≠ 0 := (mem_erase.mp (mem_product.mp hs).2).1
    let g : H p := ⟨!![0,b; -b⁻¹,d], by
      rw [Matrix.det_fin_two_of]
      simp [hb]⟩
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem slPart : (by
  classical
  exact
    (∀ (p : ℕ) [Fact p.Prime] (M : ℕ) (v1 v2 : ZMod p),
      ¬ (p ∣ M) → (v1 ≠ 0 ∨ v2 ≠ 0) →
      Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) ∧
      (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * v1 -
          (M : ZMod p) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * v2 = 0)).card =
        p * (p - 1) ∧
      ((p * (p - 1) : ℕ) : ℝ) / ((p * (p ^ 2 - 1) : ℕ) : ℝ) = 1 / ((p : ℝ) + 1))) := by
  classical
  intro p inst M v1 v2 hM hv
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm : (M : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hM
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card, Matrix.card_SL_field, Fin.prod_univ_two, ZMod.card]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [show p^2-p = (p-1)*p by rw [Nat.sub_mul,one_mul,sq],
      ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ (by omega : 0 < p-1), mul_comm]
  · obtain ⟨r,s,hrs⟩ : ∃ r s : ZMod p, v1*s - r * (-(M : ZMod p)*v2) = 1 := by
      rcases hv with h|h
      · exact ⟨0,v1⁻¹,by simp [h]⟩
      · exact ⟨((M : ZMod p)*v2)⁻¹,0,by
          rw [mul_zero, neg_mul, mul_neg, zero_sub, neg_neg, inv_mul_cancel₀ (mul_ne_zero hm h)]⟩
    let u : H p := ⟨!![v1,r; -(M : ZMod p)*v2,s], by rw [Matrix.det_fin_two_of,hrs]⟩
    have hv' (g : H p) :
        (g*u).val 0 0 = g.val 0 0 * v1 - (M : ZMod p) * g.val 0 1 * v2 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      change g.val 0 0 * v1 + g.val 0 1 * (-(M : ZMod p)*v2) = _
      ring
    rw [← zeroCount p]
    refine card_bij (fun g _ => g*u) ?_ ?_ ?_
    · exact fun g hg => mem_filter.mpr ⟨mem_univ _, (hv' g).trans (mem_filter.mp hg).2⟩
    · exact fun _ _ _ _ he => mul_right_cancel he
    · intro g hg
      refine ⟨g*u⁻¹, mem_filter.mpr ⟨mem_univ _,?_⟩,inv_mul_cancel_right g u⟩
      rw [← hv', inv_mul_cancel_right]
      exact (mem_filter.mp hg).2
  · have hpr : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h1 : 1 ≤ p^2 := Nat.one_le_pow 2 _ (by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    have hp0 : (0:ℝ) < p := by linarith
    have h2 : (0:ℝ) < (p:ℝ)^2-1 := by nlinarith
    field_simp
    ring

end RapidSL

namespace RapidSL
open Finset

theorem locPart : (by
  classical
  exact
    (∀ (p e : ℕ), p.Prime → 1 ≤ e →
      let c_loc : ℕ → ℕ := fun f =>
        if f = 0 then 1 else if f < e then p ^ f - p ^ (f - 1) else p ^ e
      (∑ f ∈ Finset.range (e + 1), c_loc f = p ^ e + p ^ (e - 1)) ∧
      (∑ f ∈ Finset.range (e + 1), (c_loc f : ℝ) / (p : ℝ) ^ (2 * f) =
        1 + 1 / (p : ℝ)))) := by
  intro p e hp he c
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h : ∀ j, j < e →
      (∑ f ∈ range (j+1), c f) = p^j ∧
      (∑ f ∈ range (j+1), (c f:ℝ)/(p:ℝ)^(2*f)) =
        1 + 1 / (p:ℝ) - 1 / (p:ℝ)^(j+1) := by
    intro j
    induction j with
    | zero => intro _; norm_num [c]
    | succ j ih =>
      intro hj
      obtain ⟨a,b⟩ := ih (by omega)
      rw [sum_range_succ, sum_range_succ _ (j+1), a, b]
      have eq : c (j+1) = p^(j+1) - p^j := by simp [c,hj]
      have hm : p^j ≤ p^(j+1) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [eq, Nat.cast_sub hm]
      constructor
      · omega
      · push_cast
        rw [mul_comm 2, pow_mul, pow_succ, pow_succ]
        field_simp
        ring
  obtain ⟨a,b⟩ := h (e-1) (by omega)
  rw [Nat.sub_add_cancel he] at a b
  have eq : c e = p^e := by simp [c,show e ≠ 0 by omega]
  rw [sum_range_succ, sum_range_succ _ e, a,b,eq,Nat.cast_pow]
  constructor
  · omega
  · rw [mul_comm 2, pow_mul]
    field_simp
    ring

theorem prodPart : (by
  classical
  exact
    (∀ (N : ℕ), 1 ≤ N →
      ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ)) ≤ (N : ℝ) / (Nat.totient N : ℝ))) := by
  intro N hN
  have ht : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN
  have e := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at e
  apply (le_div_iff₀ ht).mpr
  rw [e, ← mul_assoc, mul_right_comm, ← prod_mul_distrib]
  apply mul_le_of_le_one_left (by positivity)
  have aux (s : Finset ℕ) (g : ℕ → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ g i) (h₁ : ∀ i ∈ s, g i ≤ 1) :
      ∏ i ∈ s, g i ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      have e := ih (fun j hj => h₀ j (mem_insert_of_mem hj)) (fun j hj => h₁ j (mem_insert_of_mem hj))
      exact le_trans (mul_le_of_le_one_right (h₀ i (mem_insert_self _ _)) e)
        (h₁ i (mem_insert_self _ _))
  refine aux _ _ ?_ ?_
  · intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))
  · intro p _
    rw [one_div]
    nlinarith [sq_nonneg (p:ℝ)⁻¹]

theorem fractPart : (by
  classical
  exact
    (∀ (x a b : ℝ) (S m0 : ℕ), 1 ≤ S → m0 < S → 0 ≤ a → a ≤ b → b ≤ 1 →
      ((Int.floor x % (S : ℤ) = (m0 : ℤ) ∧ a ≤ Int.fract x ∧ Int.fract x < b) ↔
        (((m0 : ℝ) + a) / (S : ℝ) ≤ Int.fract (x / (S : ℝ)) ∧
          Int.fract (x / (S : ℝ)) < ((m0 : ℝ) + b) / (S : ℝ))))) := by
  intro x a b S m hS hm ha hab hb
  let r := ⌊x⌋ % (S:ℤ)
  have hs : (0:ℤ) < S := by omega
  have hs' : (0:ℝ) < S := by positivity
  have h0 : 0 ≤ r := Int.emod_nonneg _ hs.ne'
  have h1 : r < S := Int.emod_lt_of_pos _ hs
  have hf := Int.fract_nonneg x
  have ht := Int.fract_lt_one x
  have rem : Int.fract (x/(S:ℝ)) = ((r:ℝ) + Int.fract x)/S := by
    have e : (r:ℝ)+(S:ℝ)*((⌊x⌋/(S:ℤ):ℤ):ℝ) = (⌊x⌋:ℝ) := by
      exact_mod_cast Int.emod_add_mul_ediv ⌊x⌋ (S:ℤ)
    have ex : x/(S:ℝ) = ((r:ℝ)+Int.fract x)/S + ((⌊x⌋/(S:ℤ):ℤ):ℝ) := by
      field_simp
      linarith only [e,Int.floor_add_fract x]
    rw [ex,Int.fract_add_intCast,Int.fract_eq_self]
    refine ⟨by positivity, (div_lt_iff₀ hs').mpr ?_⟩
    have : (r:ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S by omega)
    linarith
  rw [rem, div_le_div_iff_of_pos_right hs', div_lt_div_iff_of_pos_right hs']
  constructor
  · rintro ⟨he,h₁,h₂⟩
    change r = _ at he
    rw [he,Int.cast_natCast]
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    have he : r = (m:ℤ) := by
      rcases lt_trichotomy r (m:ℤ) with h|h|h
      · have : (r:ℝ)+1 ≤ m := by exact_mod_cast (show r+1 ≤ (m:ℤ) by omega)
        linarith
      · exact h
      · have : (m:ℝ)+1 ≤ r := by exact_mod_cast (show (m:ℤ)+1 ≤ r by omega)
        linarith
    rw [he,Int.cast_natCast] at h₁ h₂
    exact ⟨he,by linarith,by linarith⟩

end RapidSL

theorem Conjectures.Goldbach.RoughS0Sl2LineFiberAndCyclicLatticeCore : (by
  classical
  exact
    (∀ (p : ℕ) [Fact p.Prime] (M : ℕ) (v1 v2 : ZMod p),
      ¬ (p ∣ M) → (v1 ≠ 0 ∨ v2 ≠ 0) →
      Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) ∧
      (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * v1 -
          (M : ZMod p) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * v2 = 0)).card =
        p * (p - 1) ∧
      ((p * (p - 1) : ℕ) : ℝ) / ((p * (p ^ 2 - 1) : ℕ) : ℝ) = 1 / ((p : ℝ) + 1)) ∧
    (∀ (p e : ℕ), p.Prime → 1 ≤ e →
      let c_loc : ℕ → ℕ := fun f =>
        if f = 0 then 1 else if f < e then p ^ f - p ^ (f - 1) else p ^ e
      (∑ f ∈ Finset.range (e + 1), c_loc f = p ^ e + p ^ (e - 1)) ∧
      (∑ f ∈ Finset.range (e + 1), (c_loc f : ℝ) / (p : ℝ) ^ (2 * f) =
        1 + 1 / (p : ℝ))) ∧
    (∀ (N : ℕ), 1 ≤ N →
      ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ)) ≤ (N : ℝ) / (Nat.totient N : ℝ)) ∧
    (∀ (x a b : ℝ) (S m0 : ℕ), 1 ≤ S → m0 < S → 0 ≤ a → a ≤ b → b ≤ 1 →
      ((Int.floor x % (S : ℤ) = (m0 : ℤ) ∧ a ≤ Int.fract x ∧ Int.fract x < b) ↔
        (((m0 : ℝ) + a) / (S : ℝ) ≤ Int.fract (x / (S : ℝ)) ∧
          Int.fract (x / (S : ℝ)) < ((m0 : ℝ) + b) / (S : ℝ))))) := by
  exact ⟨RapidSL.slPart, RapidSL.locPart, RapidSL.prodPart, RapidSL.fractPart⟩
