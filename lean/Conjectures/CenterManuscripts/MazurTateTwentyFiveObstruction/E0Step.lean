import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Halve

namespace M25.E0

def cost (u : ℚ) : ℤ := min (ht u) (ht (5/u))

def children (t : ℚ) : List ℚ :=
  let z := dbl t
  let r := Rat.sqrt (z*(z^2-5*z+5))
  [z,move z r,move z (-r)]

def Covers (B : ℤ) (xs : List ℚ) : Prop :=
  ∀ u : ℚ, pt u → ht u ≤ B → normed u ∈ xs

def Step (B : ℤ) (xs ys : List ℚ) : Prop :=
  ∀ t ∈ xs, ∀ u ∈ children t, cost u ≤ B → normed u ∈ ys

instance (B : ℤ) (xs ys : List ℚ) : Decidable (Step B xs ys) := by
  unfold Step
  infer_instance

lemma normInv (u : ℚ) : normed (5/u) = normed u := by
  unfold normed
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by norm_num : (5:ℚ) ≠ 0),min_comm]

lemma dblNorm {u : ℚ} (hu : 0 < u) : dbl (normed u) = dbl u := by
  unfold normed
  rcases min_choice u (5/u) with h|h
  · rw [h]
  rw [h]
  unfold dbl
  field_simp
  ring

lemma memChildren {t u : ℚ} (h : pt t) (e : Link u (dbl t)) :
    u ∈ children (normed t) := by
  unfold children
  rw [dblNorm h.1]
  rcases e with rfl|⟨v,ev,eu⟩
  · exact List.mem_cons_self
  dsimp only
  rw [eu,←ev,sq v,Rat.sqrt_eq]
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv]
    simp
  · rw [abs_of_nonpos hv,neg_neg]
    simp

lemma squareStep {u : ℚ} {H : ℤ} (h : pt u) (he : u ≠ 1) (hs : IsSquare u)
    (hden : (u.den:ℤ) ≤ H) (hht : ht u ≤ 5*H) :
    ∃ t : ℚ, pt t ∧ ht t ^ 4 ≤ 10000 * H^2 ∧ u ∈ children (normed t) := by
  have hp : 1 ≤ H := by have := denp u;omega
  have hlarge : ∃ z : ℚ, pt z ∧ IsSquare z ∧ 5 < 2*z ∧ Link u z ∧ ht z ≤ 5*H^2 := by
    rcases outside h with hsmall|hbig
    · obtain ⟨z,hz,hzs,hg,hL,hb⟩ := boundMove h he hsmall hs
      exact ⟨z,hz,hzs,hg,hL,hb.trans (by have := denp u;gcongr)⟩
    · exact ⟨u,h,hs,by linarith,.inl rfl,by nlinarith⟩
  obtain ⟨z,hz,hzs,hg,hL,hb⟩ := hlarge
  obtain ⟨t,p,e⟩ := halve hz hzs hg
  subst z
  exact ⟨t,p,(height_double p hz.1).trans (by linarith),memChildren p hL⟩

lemma advance {A B : ℤ} {xs ys : List ℚ} (old : Covers A xs)
    (hstep : Step B xs ys) (h1 : (1:ℚ) ∈ ys) (ha : 0 ≤ A)
    (hab : 10000 * B^2 ≤ A^4) : Covers B ys := by
  intro x hx hb
  have aux {u : ℚ} (hu : pt u) (hs : IsSquare u)
      (hd : (u.den:ℤ) ≤ ht x) (hh : ht u ≤ 5*ht x) (hcost : cost u ≤ B) :
      normed u ∈ ys := by
    by_cases h : u=1
    · simpa [h,normed] using h1
    obtain ⟨t,ptt,hb',ht'⟩ := squareStep hu h hs hd hh
    have hk : ht t ≤ A := by
      by_contra! hbad
      have hm := pow_lt_pow_left₀ hbad ha (by decide : 4 ≠ 0)
      have hx' := pow_le_pow_left₀ (htPos x).le hb 2
      linarith
    exact hstep _ (old _ ptt hk) _ ht' hcost
  obtain ⟨v,hv⟩ := hx.2
  rcases normalize (v:=v) (c:=-5) hx.1 (by push_cast;linear_combination hv) with hs|hs
  · exact aux hx hs (le_max_right _ _)
      (by have := htPos x;omega) ((min_le_left _ _).trans hb)
  · rw [←normInv x]
    apply aux (invPt hx) hs _ (htInv hx.1)
    · unfold cost
      rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by norm_num : (5:ℚ) ≠ 0)]
      exact (min_le_right _ _).trans hb
    · have h0 := ht_branch hx.1
      have hp := nump hx.1
      unfold ht
      omega

end M25.E0
