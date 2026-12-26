import Conjectures.Collatz.InverseSublinearBias.Guard

noncomputable section
open Finset
namespace SubBias

/-- 选定 D 时在两个误差项中分别留出余量。 -/
structure Reserve (p c D : ℝ) (r : ℕ) : Prop where
  large : (r:ℝ) ≤ D*p
  weak : 4*r ≤ c*(D*p)
  first : ledger r*p^6*(6*D) ≤ 1
  second : ledger r*p^6*(shadeC r*D^2) ≤ p/5

variable {p c D S K F Y : ℝ} {r B L q t : ℕ}

lemma choose_reserve (r : ℕ) (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ Small (fun p => Reserve p c (K/p) r) := by
  let K := (r:ℝ)+1+4*r/c
  have h0 : 1 ≤ K := by unfold K; linarith [show (0:ℝ) ≤ 4*r/c by positivity,Nat.cast_nonneg (α:=ℝ) r]
  have hr : (r:ℝ) ≤ K := by unfold K; linarith [show (0:ℝ) ≤ 4*r/c by positivity]
  have hk : 4*r ≤ c*K := by
    rw [mul_comm c]
    apply (div_le_iff₀ hc).mp
    unfold K
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hk' := zero_le_one.trans h0
  have hh := ledger_nonneg r
  have hs := shadeC_pos r
  have h1 := small_mul (ledger r*(6*K)) (by norm_num : (0:ℝ) < 1)
  have h2 := small_mul (ledger r*(shadeC r*K^2)) (by norm_num : (0:ℝ) < 1/5)
  refine ⟨K,h0,((small_le (by norm_num : (0:ℝ)<1)).and (h1.and h2)).mono ?_⟩
  rintro p hp ⟨hq,he,ht⟩
  refine ⟨by rwa [div_mul_cancel₀ _ hp.ne'],by rwa [div_mul_cancel₀ _ hp.ne'],?_,?_⟩
  · calc
      _ = p^5*(ledger r*(6*K)) := by field_simp
      _ ≤ p*(ledger r*(6*K)) := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hp.le hq (by decide)) (by positivity)
      _ ≤ _ := he
  · calc
      _ = p^4*(ledger r*(shadeC r*K^2)) := by field_simp
      _ ≤ p^2*(ledger r*(shadeC r*K^2)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hp.le hq (by decide)) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht hp.le]

lemma Reserve.size (g : Regime p c r B L q) (h : Reserve p c D r) : (r:ℝ) ≤ D := by
  have hr : (0:ℝ) < r := by exact_mod_cast g.rpos
  have hd : 0 < D := pos_of_mul_pos_left (hr.trans_le h.large) g.hp.le
  exact h.large.trans (mul_le_of_le_one_right hd.le g.hq)

lemma Reserve.pos (g : Regime p c r B L q) (h : Reserve p c D r) : 0 < D :=
  (by exact_mod_cast g.rpos : (0:ℝ)<r).trans_le (h.size g)

lemma Reserve.margin (g : Regime p c r B L q) (h : Reserve p c D r) (hS : D ≤ S) :
    4*(r:ℝ)/S ≤ c*p ∧ 4*(r:ℝ)/S ≤ 4*p := by
  have hs := (h.pos g).trans_le hS
  have ht := mul_le_mul_of_nonneg_right hS g.hp.le
  constructor
  · exact (div_le_iff₀ hs).mpr (by linarith only [h.weak,mul_le_mul_of_nonneg_left ht g.hc.le])
  · exact (div_le_iff₀ hs).mpr (by linarith only [h.large,ht])

lemma absorb (g : Regime p c r B L q) (h : Reserve p c D r)
    (hS : D ≤ S) (t : ℕ) :
    barrier p S t - slope p S t * (r/(5*p)) +
      ledger r*p^6 * shade p r D (S+r) t ≤ barrier p S t - 4*r/S := by
  have hp := g.hp
  have ht := tau_pos hp.le t
  have hd := h.pos g
  have hs := hd.trans_le hS
  have hr : (1:ℝ) ≤ r := by exact_mod_cast g.rpos
  have e1 : ledger r*p^6 * (6*D/(S+r)) ≤ 1/S := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right h.first (by positivity)).trans
      (one_div_le_one_div_of_le hs (by simp))
  have e2 : ledger r*p^6 * (shadeC r*D^2/(tau p t)^2) ≤ p/5/(tau p t)^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.second (by positivity)
  have e3 : slope p S t * (r/(5*p)) = 32*r/5/S + r*p/5/(tau p t)^2 := by
    unfold slope
    field_simp
  have e4 : 1/S + 4*r/S ≤ 32*r/5/S := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hs.le
    linarith
  have e5 : p/5/(tau p t)^2 ≤ r*p/5/(tau p t)^2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [shade,mul_add (ledger r*p^6),e3]
  linarith only [e1,e2,e4,e5]

lemma close_step (hr : (1:ℝ) ≤ r) (hS : (r:ℝ) ≤ S) (hf : F ≤ 1)
    (hy : Y ≤ F-4*r/S) :
    S+(S+r)^2*Y ≤ S^2*F := by
  have hs := zero_lt_one.trans_le (hr.trans hS)
  have he : 4*r*S ≤ (S+r)^2*(4*r/S) := by
    calc
      _ = S^2*(4*r/S) := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have e : S+(2*r*S+(r:ℝ)^2)*F ≤ 4*r*S := by
    refine (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hf)).trans ?_
    nlinarith
  linarith only [e,he,mul_le_mul_of_nonneg_left hy (sq_nonneg (S+r))]

end SubBias
