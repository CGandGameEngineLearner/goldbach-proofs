import Conjectures.Goldbach.SurplusAffineHingeMove.HSCut
namespace NianAffineMove.HS
open Finset Filter
noncomputable section

def Estimate : Prop := ∃ C : ℝ, 0 < C ∧
    ∀ (Q D : ℝ) (d a : ℕ) (T : Finset ℕ), 1 ≤ Q → 1 ≤ D → 1 ≤ d → d ≤ 2 →
    (∀ q ∈ T, 0 < q ∧ a ≤ q ∧ (q:ℝ) < a+2*Q) →
    (∀ y : ℕ, 2 ≤ y → (y:ℝ)^3 ≤ Q →
      ∃ B : ℕ, 0 < B ∧ Even B ∧ V B y * (Real.log ((y:ℝ)+1))^d ≤ D ∧
        ∀ q ∈ T, y < q → ∀ p ∈ y.primesLE, ¬p ∣ q ∧ q % p ≠ B % p) →
    (T.card:ℝ) ≤ C*D*Q/(Real.log (2*Q))^d

lemma globalSieve (S : Standard) : Estimate := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 S
  let C := 2066 + (1+Real.log ((M:ℝ)+1))^2
  have hC : 2066 ≤ C := by unfold C; exact le_add_of_nonneg_right (sq_nonneg _)
  have hc : 0 < C := by linarith
  refine ⟨3*C,by positivity,?_⟩
  intro Q D d a T hQ hD hd hd' hT hv
  let m := ⌈2*Q⌉₊
  have hm : 2*Q ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 3*Q := by
    have hf : (m:ℝ) < 2*Q+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h₁ : 0 < Real.log (2*Q) := Real.log_pos (by linarith)
  rw [le_div_iff₀ (by positivity)]
  have hlog : Real.log (2*Q) ≤ Real.log m := Real.log_le_log (by linarith) hm
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hlog d)
    (Nat.cast_nonneg (α:=ℝ) T.card)).trans ?_
  have hD' : 0 < D := by linarith
  refine le_trans (b := C*D*m) ?_
    ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C*D)).trans_eq (by ring))
  have step (q : ℕ) (hq : q ∈ T) : q-a ∈ range m := by
    have hq' : q < a+m := by exact_mod_cast ((hT q hq).2.2.trans_le (add_le_add_right hm _))
    have ha := (hT q hq).2.1
    exact mem_range.mpr (by omega)
  have offset (q : ℕ) (hq : q ∈ T) : a+(q-a) = q := Nat.add_sub_of_le (hT q hq).2.1
  by_cases h : M ≤ m
  · obtain ⟨y,hy,hy',hb⟩ := hM m h
    have hyQ : (y:ℝ)^3 ≤ Q := by
      have : 3*(y:ℝ)^3 ≤ m := by exact_mod_cast hy'
      linarith
    obtain ⟨B,hBp,hBe,hw,hr⟩ := hv y hy hyQ
    have hbig : (T.filter (fun q => y < q)).card ≤ (live a B m y).card := by
      apply card_le_card_of_injOn (fun q => q-a)
      · intro q hq
        obtain ⟨h₀,hq'⟩ := mem_filter.mp hq
        apply mem_filter.mpr
        refine ⟨step q h₀,?_⟩
        dsimp only
        rw [offset q h₀]
        exact hr q h₀ hq'
      · intro q hq r hr' he
        exact (offset q (mem_filter.mp hq).1).symm.trans
          ((congrArg (a+·) he).trans (offset r (mem_filter.mp hr').1))
    have hsmall : (T.filter (fun q => ¬ y < q)).card ≤ y := by
      calc
        _ ≤ (Icc (1:ℕ) y).card := card_le_card (fun q hq => by
          obtain ⟨h'₀,hq'⟩ := mem_filter.mp hq
          exact mem_Icc.mpr ⟨(hT q h'₀).1,not_lt.mp hq'⟩)
        _ = _ := by simp
    have hcard : (T.card:ℝ) ≤ (live a B m y).card + (y:ℝ) := by
      have hh := Nat.add_le_add hbig hsmall
      rw [card_filter_add_card_filter_not] at hh
      exact_mod_cast hh
    have hx := mul_le_mul_of_nonneg_right hC hD'.le
    exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (h₁.le.trans hlog) _)).trans
      ((hb a B d hBp hBe hd hd').trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD,hw,hx]) (Nat.cast_nonneg m)))
  · have hcard : (T.card:ℝ) ≤ m := by
      have hct : T.card ≤ (range m).card := by
        apply card_le_card_of_injOn (fun q => q-a) step
        intro q hq r hr' he
        exact (offset q hq).symm.trans ((congrArg (a+·) he).trans (offset r hr'))
      simpa using hct
    have hmM : (m:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show m≤M+1 by omega)
    have ht := Real.log_le_log (show (0:ℝ)<m by linarith) hmM
    have hg : (Real.log m)^d ≤ C*D := by
      apply le_trans _ (le_mul_of_one_le_right hc.le hD)
      have ht' : 0 < Real.log m := h₁.trans_le hlog
      have hh : 1 ≤ 1+Real.log ((M:ℝ)+1) := by linarith
      unfold C
      refine le_trans (pow_le_pow_left₀ ht'.le (show Real.log m ≤ 1+Real.log ((M:ℝ)+1)
          by linarith) d) ?_
      exact (pow_le_pow_right₀ hh hd').trans (le_add_of_nonneg_left (by norm_num))
    rw [mul_comm (C*D)]
    exact mul_le_mul hcard hg (pow_nonneg (h₁.le.trans hlog) _) (Nat.cast_nonneg m)

lemma pairs (h : Estimate) (h₂ : DimTwo) :
    ∃ C : ℝ, 0<C ∧ ∀ (N A : ℕ) (Q : ℝ) (T : Finset ℕ),
    2 ≤ N → Even N → 1 ≤ A → 1 ≤ Q → Q ≤ (N:ℝ) →
    (∀ q ∈ T, q.Prime ∧ (q:ℝ) ≤ Q ∧ ∀ p : ℕ, p.Prime → p ∣ N-A*q → N < p^3) →
    (T.card:ℝ) ≤ C * oddEuler N * oddEuler A * Q / (Real.log (2*Q))^2 := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  intro N A Q T hN he hA hQ hu hT
  have heul : 1 ≤ oddEuler N * oddEuler A :=
    one_le_mul_of_one_le_of_one_le (oddEuler_one_le _) (oddEuler_one_le _)
  have hh : 1 ≤ 2*(oddEuler N * oddEuler A) := by linarith
  refine le_trans (h Q _ 2 0 T hQ hh (by decide) le_rfl ?_ ?_) (by ring_nf; exact le_rfl)
  · intro q hq
    refine ⟨(hT q hq).1.pos,Nat.zero_le _,?_⟩
    push_cast
    linarith [(hT q hq).2.1]
  · intro y hy hyQ
    have hyN : y^3 ≤ N := by exact_mod_cast (hyQ.trans hu)
    obtain ⟨B,hB,hE,hV,H⟩ := pair_model (by omega) he hA hy hyN
    refine ⟨B,hB,hE,?_,fun q hq h' => H q (hT q hq).1 h' (hT q hq).2.2⟩
    rw [hV]
    exact (h₂ _ _ (by positivity) (he.mul_right A)).trans
      (mul_le_mul_of_nonneg_left (oddEuler_mul N A) (by norm_num))

lemma short (h : Estimate) (h₁ : DimOne) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P H : ℝ) (T : Finset ℕ),
    0 ≤ P → 2 ≤ H → (∀ p ∈ T, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ P+H) →
      (T.card:ℝ) ≤ C * H / Real.log H := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro P H T hP hH hT
  have hm := Real.log_pos (show 1 < H by linarith)
  have hu := Real.log_le_log (show 0<H by linarith) (show H ≤ 2*H by linarith)
  refine le_trans (h H 1 1 ⌊P⌋₊ T (by linarith) le_rfl le_rfl (by decide) ?_ ?_) ?_
  · intro p hp
    obtain ⟨hpp,hl,hr⟩ := hT p hp
    exact ⟨hpp.pos,Nat.cast_le.mp ((Nat.floor_le hP).trans hl),by linarith [Nat.lt_floor_add_one P]⟩
  · intro y hy _
    refine ⟨y.factorial, y.factorial_pos,even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) hy),
      by simpa only [pow_one] using h₁ y hy,fun q hq h' => unit_model (hT q hq).1 h'⟩
  · rw [pow_one,mul_one]
    exact div_le_div_of_nonneg_left (mul_nonneg hC.le (by linarith)) hm hu

end
end NianAffineMove.HS
