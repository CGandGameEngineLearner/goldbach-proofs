import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly2A

/- Adapted for the quarter exponent from BH04.TailAdj by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
lemma correct_tail {k N : ℕ} {avoid : ℕ → Prop} {δ0 : ℝ}
    (hN : 10 ^ 500 * (k + 1) ^ 8 ≤ N)
    (havoid : ∀ L : ℕ, 2 * k + 2 ≤ L → ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card ≤ k)
    (hδ0 : |δ0| ≤ (1 / 2 : ℝ) * ((N^2:ℕ):ℝ) ^ (-(2:ℝ)/5)) :
    ∃ (p0_s : Finset ℕ) (m : ℕ → ℕ) (L_adj : ℂ → ℂ),
      let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m
      p0_s.card ≤ 1 ∧
      (∀ p ∈ p0_s, Nat.Prime p ∧ Odd p ∧ (1 / 8 : ℝ) * ((N^2:ℕ):ℝ) ^ ((2:ℝ)/5) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ ((N^2:ℕ):ℝ) ^ ((2:ℝ)/5) ∧ p ≤ N^2 / 20) ∧
      (∀ j, Even (m j) ∧ 4 ≤ m j ∧ ¬avoid (m j)) ∧
      ((1 / 8 : ℝ) * ((N^2:ℕ):ℝ) ^ ((2:ℝ)/5) ≤ (m 0 : ℝ)) ∧
      (∀ j, 2 * m j ≤ m (j + 1)) ∧
      h_adj 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * ((N^2:ℕ):ℝ) ^ ((2:ℝ)/5) → h_adj n = 0) ∧
      Summable (fun n : ℕ => |h_adj n| / (n : ℝ) ^ ((1:ℝ)/4)) ∧
      ∑' n : ℕ, |h_adj n| / (n : ℝ) ^ ((1:ℝ)/4) ≤ 1 + 4000 * ((N^2:ℕ):ℝ) ^ (-(1:ℝ)/250) ∧
      (∀ s : ℂ, 1 / 4 < s.re →
        LSeriesSummable (fun n => (h_adj n : ℂ)) s ∧
        LSeries (fun n => (h_adj n : ℂ)) s = Complex.exp (L_adj s) ∧
        AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s ∧
        ‖L_adj s‖ ≤ 2048 * ((N^2:ℕ):ℝ) ^ (-(1:ℝ)/250)) ∧
      Complex.exp (L_adj 1 + (δ0 : ℂ)) = 1 := by
  have hpow (x : ℝ) : ((N^2:ℕ):ℝ)^x = (N:ℝ)^(2*x) := by
    rw [Nat.cast_pow,←Real.rpow_natCast _ 2,←Real.rpow_mul (Nat.cast_nonneg _),Nat.cast_ofNat]
  rw [hpow,show (2:ℝ)*(-(2:ℝ)/5)=-(4:ℝ)/5 by norm_num] at hδ0
  simp only [hpow,show (2:ℝ)*((2:ℝ)/5)=(4:ℝ)/5 by norm_num,
    show (2:ℝ)*(-(1:ℝ)/250)=-(1:ℝ)/125 by norm_num]
  obtain ⟨p,m,l,hp,hp',hm,hm',hdb,h1,hz,hS,hB,han,he⟩ :=
    prime_and_comp_tail hN havoid hδ0
  let H : ArithmeticFunction ℝ := p.prod muAF * hTail m
  have hl (n : ℕ) : |H n| / (n:ℝ)^((1:ℝ)/4) ≤ |H n| / (n:ℝ)^((1:ℝ)/100) := by
    by_cases hn : n = 0
    · subst n; simp
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num))
  have hS' := hS.of_nonneg_of_le (fun _ => by positivity) hl
  refine ⟨p,m,l,hp,?_,hm,hm',hdb,h1,hz,hS',(hS'.tsum_le_tsum hl hS).trans hB,
    fun s hs => han s (by linarith),he⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp' i hi
  exact ⟨h₁,h₂,h₃,h₄,h₅.trans (Nat.div_le_div_right (by nlinarith))⟩
end Quarter
