import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperAtom

noncomputable section
namespace FTOD.EndWindow.Upper
open Finset NormedSpace Patch Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {b : ℕ} {z c : ℝ}

def Bounded (f : Fib G →ₗ[ℝ] ℝ) (z c : ℝ) (b : ℕ) : Prop :=
  ∀ (A : Finset ↥G) (S : Finset (X l)) (Y : M l),
    A.card ≤ 2*b → S.card ≤ 2*b → Supported S Y →
      |f (atom A Y)| ≤ z^A.card * ‖Y‖ * c

def toll (B : Finset (X l)) (A : Finset ↥G) (e : Bonds l) (z : ℝ) :=
  (if e ∈ touch (cover B A) then 1 else 0) + z

theorem tag_bound (hG : Tiling B G) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (A C : Finset ↥G) (e : Bonds l) (ha : A ⊆ C)
    (he : owner hG e.1 ∈ C ∨ owner hG (FSM.tip e) ∈ C) :
    z^C.card ≤ toll B A e z * z^A.card := by
  unfold toll
  split
  · exact (pow_le_pow_of_le_one hz hz' (card_le_card ha)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · rename_i hn
    have hc : A ≠ C := fun h => hn ((owner_incidence hG _ _).mpr (h.symm ▸ he))
    rw [zero_add,← pow_succ']
    exact pow_le_pow_of_le_one hz hz'
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha,hc⟩))

def broaden (S : Finset (X l)) (e : Bonds l) := insert e.1 (insert (FSM.tip e) S)

lemma broaden_card {S : Finset (X l)} (e : Bonds l) (hS : S.card ≤ 2*b) :
    (broaden S e).card ≤ 2*(b+1) := by
  unfold broaden
  have h₁ := card_insert_le e.1 (insert (FSM.tip e) S)
  have h₂ := card_insert_le (FSM.tip e) S
  omega

lemma broaden_sub (S : Finset (X l)) (e : Bonds l) : S ⊆ broaden S e := by
  unfold broaden
  exact (subset_insert _ _).trans (subset_insert _ _)

namespace Bounded
variable {f : Fib G →ₗ[ℝ] ℝ}

theorem hit_total (hf : Bounded f z c (b+1)) (hz : 0 ≤ z) (hc : 0 ≤ c)
    {A : Finset ↥G} {S : Finset (X l)} {Y : M l}
    (ha : A.card ≤ 2*b) (hS : S.card ≤ 2*b) (hy : Supported S Y) :
    |f (∑ e ∈ touch S, atom A (hit Y e))| ≤
      24*(b:ℝ)*(z^A.card * ‖Y‖ * c) := by
  rw [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (e : Bonds l) : |f (atom A (hit Y e))| ≤ 2*(z^A.card * ‖Y‖ * c) := by
    refine (hf A (broaden S e) _ (by omega) (broaden_card e hS)
      (hit_mem hy (by simp [broaden]) (by simp [broaden]) (broaden_sub _ _))).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hit_bound e Y) (pow_nonneg hz _)) hc).trans_eq (by ring)
  have ht : (touch S).card ≤ 12*b := (touch_le _).trans (by omega)
  have ht' : ((touch S).card:ℝ) ≤ 12*b := by exact_mod_cast ht
  refine (sum_le_card_nsmul _ _ _ (fun e _ => he e)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht' (by positivity)).trans_eq (by ring)

theorem cut_piece (hf : Bounded f z c (b+1)) (hG : Tiling B G)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c)
    {A : Finset ↥G} {S : Finset (X l)} {Y : M l}
    (ha : A.card ≤ 2*b) (hS : S.card ≤ 2*b) (hy : Supported S Y)
    (e : Bonds l) :
    |f (cutTerm B A Y e)| ≤ toll B A e z * (3 * (z^A.card * ‖Y‖ * c)) := by
  let i := owner hG e.1
  let j := owner hG (FSM.tip e)
  have hw : Supported (broaden S e) (Y * edge e) :=
    (hy.mono (broaden_sub S e)).mul (edge_mem (by simp [broaden]) (by simp [broaden]))
  have hw' : ‖Y * edge e‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (trans_norm _ _))
  have step (C : Finset ↥G) (hs : A ⊆ C) (he : i ∈ C ∨ j ∈ C)
      (hm : C.card ≤ 2*(b+1)) :
      |f (atom C (Y * edge e))| ≤ toll B A e z * (z^A.card * ‖Y‖ * c) := by
    refine (hf C _ _ hm (broaden_card _ hS) hw).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw' (pow_nonneg hz _)).trans
      (mul_le_mul_of_nonneg_right (tag_bound hG hz hz' A C e hs he) (norm_nonneg _))) hc
  have hi := card_insert_le i A
  have hj := card_insert_le j A
  have hij := card_insert_le i (insert j A)
  have h1 := step (insert i A) (subset_insert _ _) (by simp) (by omega)
  have h2 := step (insert j A) (subset_insert _ _) (by simp) (by omega)
  have h3 := step (insert i (insert j A)) ((subset_insert _ _).trans
    (subset_insert _ _)) (by simp) (by omega)
  rw [cut_split hG,map_sub,map_add]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

theorem cut_total (hf : Bounded f z c (b+1)) (hG : Tiling B G)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c)
    {A : Finset ↥G} {S : Finset (X l)} {Y : M l}
    (ha : A.card ≤ 2*b) (hS : S.card ≤ 2*b) (hy : Supported S Y) :
    |f (∑ e : Bonds l, cutTerm B A Y e)| ≤
      (36*B.card*(b:ℝ)+9*B.card*G.card*z) * (z^A.card*‖Y‖*c) := by
  have ht : (touch (cover B A)).card ≤ 12*B.card*b := by
    apply (touch_le _).trans
    refine (Nat.mul_le_mul_left _ (cover_bound _ _)).trans ?_
    exact (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ ha)).trans_eq (by ring)
  have ht' : ((touch (cover B A)).card:ℝ) ≤ 12*B.card*b := by exact_mod_cast ht
  rw [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun e _ => hf.cut_piece hG hz hz' hc ha hS hy e)).trans ?_)
  rw [← Finset.sum_mul]
  have hsum : (∑ e : Bonds l, toll B A e z) ≤ 12*B.card*(b:ℝ)+3*B.card*G.card*z := by
    simp only [toll,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one]
    change ((touch (cover B A)).card:ℝ) + (↑(univ : Finset (X l × Fin 3)).card : ℝ) * z ≤ _
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,volume_card,Nat.cast_mul,← hG.size]
    push_cast
    linarith only [ht']
  exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

end Bounded
end FTOD.EndWindow.Upper
