import Conjectures.TriangleLogSaving.Gl06.Net
import Conjectures.TriangleLogSaving.Gl06.Basal
import Conjectures.TriangleLogSaving.Gl06.Capitalize
import Conjectures.TriangleLogSaving.Gl06.Plane

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

private lemma reduceErr (P N B V A L x y : ℝ) (hp : P = 37) (hb : 0 < B)
    (hv : 0 ≤ V) (_ha : 0 ≤ A) (hn : 0 ≤ N) (hl : 1 ≤ L)
    (hm : N ≤ A*B) (h : 37*A^2 ≤ L)
    (u : B ^ 2 * (x - y) ≤ P * (V * (N^2 / L ^ (500:ℕ)))) :
    x ≤ y + V / L ^ (400:ℕ) := by
  rw [← sub_le_iff_le_add']
  have ll : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  refine u.trans ?_
  have h₁ : 37*N^2 ≤ L^100 * B^2 := by
    calc
      _ ≤ 37*(A*B)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (by norm_num)
      _ = (37*A^2)*B^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hl (by decide : 100 ≠ 0))) (sq_nonneg _)
  rw [hp, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),show (500:ℕ)=100+400 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V * L ^ 400 by positivity)]

theorem grow {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M)
    (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R P : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ), Aff f s →
    P ⊆ R → P.card = 37 → R.card ≤ 130 → Dir P s → frame N T R f →
    ∀ (a : I), (∀ j ∈ R, s j a = 1) →
    (∀ z ∈ grid I T M, (R.image (fun j => f j z)).card ≤ 103 ∧
      ∀ j ∈ R, ∀ p : ℕ, p.Prime → p ∣ M → ¬(p:ℤ) ∣ f j z) →
      c*(grid I T M).card ≤ (((grid I T M).filter (wins N R P f)).card:ℝ) * root N ^ 140 := by
  obtain ⟨c,hc,bc⟩ := basal (I:=I) (J:=J) A M ha hm hd
  obtain ⟨b,hb,useB⟩ := capitalize c hc
  refine ⟨b,hb,?_⟩
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  have hl : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [bc,ht.eventually useB,ht.eventually bank,ht.eventually plane,
    (hl.comp ht).eventually (eventually_ge_atTop (37*((A:ℝ)*(2*M))^2)),
    eventually_ge_atTop (max 15 M)] with T bc ub hbb hp hs ht
  dsimp only at bc ub hbb hp hs ⊢
  intro R P f s af hsub h37 h130 hd hf a hdir hi
  have ha' := Nat.le_mul_of_pos_left T ha
  have hn : 15 ≤ A*T := le_trans ((le_max_left _ _).trans ht) ha'
  obtain ⟨k,g⟩ := hbb
  have hr : rate (A*T) ∈ Set.Icc (0:ℝ) 1 := by
    have h := g.lp
    exact ⟨div_nonneg g.price.1.le (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by linarith [g.price.2] : cash (A*T) ≤ 1 * (2 * level (A*T)))⟩
  have e := boundNet (M:=M) hn g.l ha' hp hr hf af h130 hsub hd
  rw [h37] at e
  obtain ⟨cp,_,cm⟩ := cells_size T M hm ((le_max_right _ _).trans ht)
  have hlm : (↑(A*T) : ℝ) ≤ ((A:ℝ)*(2*M))*(cells T M).card := by
    exact_mod_cast (show A*T ≤ A*(2*M)*(cells T M).card by rw [mul_assoc]; exact Nat.mul_le_mul_left A cm)
  refine ub _ _ _ (by positivity) (sum_nonneg fun _ _ => by simp [value];split <;> norm_num)
    (bc R f s af a hdir hi) ?_
  exact (reduceErr _ _ _ _ _ _ _ _ (by norm_num) (by exact_mod_cast cp)
    (by positivity) (by positivity) (by positivity) g.l hlm hs e).trans
      (add_le_add_left (net_count hn hf hsub) _)

end SpanG
