import Conjectures.TriangleLogSaving.Gq10.BCompare
import Conjectures.TriangleLogSaving.Gq10.BPlane

-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Net and Grow, using our GR05 estimates.

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology

open Crown EngineD

def Orderly {I J : Type} [DecidableEq I] (gate : (I → ℕ) → Prop) (P : Finset J) (s : J → I → ℤ) (early : J → Prop) :=
   ∀ k ∈ P, ∃ a b, Stable gate b ∧ a ≠ b ∧ s k a ≠ 0 ∧ s k b ≠ 0 ∧ |s k a| ≤ 20 ∧ |s k b| ≤ 20 ∧
    ∀ j ∈ P, j ≠ k → (early k → early j) → s j a = 0 ∨ s j b = 0


variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  {N T M : ℕ} {P R : Finset J} {f : J → (I → ℕ) → ℤ} {s : J → I → ℤ}

private theorem boundNet {gate : (I → ℕ) → Prop} {early : J → Prop} (hn : 15 ≤ N) (hl : 1 ≤ level N) (ht : T ≤ N) (hp : PlaneBound N)
    (hrt : rate N ∈ Set.Icc (0:ℝ) 1)
    (hf : frame N T R f) (hs : Aff f s) (hr : R.card ≤ 130) (hP : P ⊆ R)
    (hd : Orderly gate P s early) :
    (cells T M).card ^ 2 * |rate N ^ P.card * net gate N T M R ∅ f - net gate N T M R P f| ≤
        P.card * ((grid I T M).card * ((N:ℝ)^2 / level N ^ 500)) := by
  let e := (grid I T M).card * ((N:ℝ)^2 / level N ^ 500)
  have he : 0 ≤ e := by
    have : 0 < level N := by linarith
    unfold e
    positivity
  induction P using Finset.strongInductionOn with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with hq|hq
    · simp [hq]
    obtain ⟨k,hkQ,late⟩ : ∃ k ∈ Q, ∀ j ∈ Q, early k → early j := by
      by_cases h : ∃ k ∈ Q, ¬ early k
      · obtain ⟨k,hk,hnk⟩ := h
        exact ⟨k,hk,fun _ _ t => (hnk t).elim⟩
      push Not at h
      obtain ⟨k,hk⟩ := hq
      exact ⟨k,hk,fun j hj _ => h j hj⟩
    specialize ih (Q.erase k) (erase_ssubset hkQ)
    have hk := notMem_erase k Q
    rw [← insert_erase hkQ] at hd hP late ⊢
    generalize Q.erase k = P at hk ih hd hP late ⊢
    obtain ⟨a,b,st,hab,ha,hb,ha',hb',ho⟩ := hd k (mem_insert_self _ _)
    have sub : P ⊆ insert k P := subset_insert _ _
    have hstep (z : I → ℕ) (hz : z ∈ grid I T M) := comparison hn hl ht hp hf hs hr
       (sub.trans hP) (hP (mem_insert_self k P)) hk hab ha hb ha' hb'
       (fun j hj => ho j (sub hj) (ne_of_mem_of_not_mem hj hk) (late j (sub hj))) st z hz
    have diff : ((cells T M).card:ℝ)^2 * |rate N * net gate N T M R P f - net gate N T M R (insert k P) f| ≤ e := by
      have tot := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hstep)
      rw [swap_two a b T M (fun z => rate N * value gate N R P f z - value gate N R (insert k P) f z),
          sum_sub_distrib,← mul_sum,abs_mul,abs_of_nonneg (sq_nonneg _),sum_const,nsmul_eq_mul] at tot
      exact tot
    have prev := ih (sub.trans hP) (by
      intro j hj
      obtain ⟨u,v,stb,t,h₁,h₂,h₃,h₄,h₅⟩ := hd j (sub hj)
      exact ⟨u,v,stb,t,h₁,h₂,h₃,h₄, fun i hi => h₅ i (sub hi)⟩)
    rw [card_insert_of_notMem hk,pow_succ (rate N),Nat.cast_add,Nat.cast_one]
    change _ ≤ (P.card+1:ℝ)*e
    rw [← abs_of_nonneg (sq_nonneg ((cells T M).card:ℝ)), ← abs_mul] at prev diff ⊢
    rw [abs_le] at prev diff ⊢
    have ub := mul_le_mul_of_nonneg_right hrt.2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) he)
    constructor <;> linarith only [mul_le_mul_of_nonneg_left prev.1 hrt.1,
      mul_le_mul_of_nonneg_left prev.2 hrt.1, diff.1, diff.2, ub]

private lemma reduceErr (P N B V A L x : ℝ) (hp : P ≤ 130) (hb : 0 < B)
    (hv : 0 ≤ V) (_ha : 0 ≤ A) (hn : 0 ≤ N) (hl : 1 ≤ L)
    (hm : N ≤ A*B) (h : 130*A^2 ≤ L)
    (u : B ^ 2 * x ≤ P * (V * (N^2 / L ^ (500:ℕ)))) :
    x ≤ V / L ^ (400:ℕ) := by
  have ll : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  refine u.trans ?_
  have h₁ : 130*N^2 ≤ L^100 * B^2 := by
    calc
      _ ≤ 130*(A*B)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (by norm_num)
      _ = (130*A^2)*B^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hl (by decide : 100 ≠ 0))) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ V * (N^2 / L ^ (500:ℕ)))).trans ?_
  rw [ ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),show (500:ℕ)=100+400 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V * L ^ 400 by positivity)]

theorem approxNet {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] (A M : ℕ)
    (ha : 1 ≤ A) :
    ∀ᶠ T : ℕ in atTop, M ≤ T → 1 ≤ M → let N := A*T
    ∀ (R P : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ) (early : J → Prop) (gate : (I → ℕ) → Prop),
    Aff f s → P ⊆ R → R.card ≤ 130 → Orderly gate P s early → frame N T R f →
    |rate N ^ P.card * net gate N T M R ∅ f - net gate N T M R P f| ≤
         (grid I T M).card / level N ^ 400 := by
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  have hl : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually bank,ht.eventually plane,
    (hl.comp ht).eventually (eventually_ge_atTop (130*((A:ℝ)*(2*M))^2)),
    eventually_ge_atTop (max 15 M)] with T hbb hp hs ht
  dsimp only at hbb hp hs
  intro _ hm N R P f s early gate af hsub h130 hd hf
  have ha' := Nat.le_mul_of_pos_left T ha
  have hn : 15 ≤ A*T := le_trans ((le_max_left _ _).trans ht) ha'
  obtain ⟨k,g⟩ := hbb
  have hr : rate (A*T) ∈ Set.Icc (0:ℝ) 1 := by
    have h := g.lp
    exact ⟨div_nonneg g.price.1.le (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by linarith [g.price.2] : cash (A*T) ≤ 1 * (2 * level (A*T)))⟩
  have e := boundNet (M:=M) hn g.l ha' hp hr hf af h130 hsub hd
  obtain ⟨cp,_,cm⟩ := cells_size T M hm ((le_max_right _ _).trans ht)
  have hlm : (↑(A*T) : ℝ) ≤ ((A:ℝ)*(2*M))*(cells T M).card := by
    exact_mod_cast (show A*T ≤ A*(2*M)*(cells T M).card by rw [mul_assoc]; exact Nat.mul_le_mul_left A cm)
  have hc : (P.card:ℝ) ≤ 130 := by exact_mod_cast (card_le_card hsub).trans h130
  exact reduceErr _ _ _ _ _ _ _ hc (by exact_mod_cast cp) (by positivity)
    (by positivity) (by positivity) g.l hlm hs e

end DenseQ
