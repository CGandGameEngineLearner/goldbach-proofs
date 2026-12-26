import Conjectures.TriangleLogSaving.Bh03.PacketShift
import Conjectures.TriangleLogSaving.Bh03.Mass

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26

private lemma exp_unif (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j ∈ s, ExpSmall (f j)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ u : ℝ in atTop, ∀ j ∈ s, f j u ≤ Real.exp (-κ*u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun u j hj => by simp at hj⟩
  | @insert a s _ ih =>
    obtain ⟨k,hk,he⟩ := hf a (mem_insert_self _ _)
    obtain ⟨l,hl,hg⟩ := ih (fun j hj => hf _ (mem_insert_of_mem hj))
    refine ⟨min k l,lt_min hk hl,?_⟩
    filter_upwards [he, hg, eventually_ge_atTop (0:ℝ)] with u hu hv h0
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hu.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left k l)) h0))
    · exact (hv j hj).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right k l)) h0))

private lemma full_sub_poly {P : ℕ → Bool} {α u v : ℝ}
    (hy : Summable (Y P α u v)) (t : ℝ) :
    ‖full P α u v t - poly (U u) (Y P α u v) t‖ ≤
      ∑' n : ℕ, if n ∈ U u then 0 else |Y P α u v n| := by
  let f (n : ℕ) := (Y P α u v n : ℂ) * phase t n
  let g (n : ℕ) := if n ∈ U u then f n else 0
  have hf : Summable f := hy.abs.of_norm_bounded (fun n => by
    simp only [f, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl])
  have hg : Summable g := summable_of_ne_finset_zero (s := U u) (fun i hi => by simp [g, hi])
  have he : ∑' n, g n = poly (U u) (Y P α u v) t := by
    rw [tsum_eq_sum (s := U u) (fun i hi => by simp [g, hi])]
    exact sum_congr rfl fun i hi => by simp [f,g,hi]
  change ‖(∑' n : ℕ, f n) - _‖ ≤ _
  rw [← he, ← hf.tsum_sub hg]
  refine (norm_tsum_le_tsum_norm (hf.sub hg).norm).trans (le_of_eq (tsum_congr ?_))
  intro i
  by_cases hi : i ∈ U u
  · simp [g,hi]
  · simp only [g,hi,ite_false,sub_zero,f,norm_mul,phase_norm,Complex.norm_real,
      Real.norm_eq_abs,mul_one]

private lemma poly_comparison {s : Finset ℕ} {q A B : ℕ → ℂ} {S : ℂ}
    {K e₁ e₂ : ℝ} (hq : (∑ j ∈ s, q j) = 1)
    (hk : (∑ j ∈ s, ‖q j‖) ≤ K) (ha : ‖∑ j ∈ s, q j * A j‖ ≤ e₁)
    (he : 0 ≤ e₂) (hb : ∀ j ∈ s, ‖A j - B j‖ ≤ e₂) :
    ‖S‖ ≤ (e₁ + K*e₂) + K * ∑ j ∈ s, ‖B j - S‖ := by
  have hid : S = (∑ j ∈ s, q j * A j) - (∑ j ∈ s, q j * (A j - B j))
        - (∑ j ∈ s, q j * (B j - S)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul,hq,one_mul]
    abel
  have h₁ : ‖∑ j ∈ s, q j * (A j - B j)‖ ≤ K * e₂ := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hk he))
    rw [sum_mul]
    exact sum_le_sum fun j hj => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb j hj) (norm_nonneg _)
  have h₂ : ‖∑ j ∈ s, q j * (B j - S)‖ ≤ K * ∑ j ∈ s, ‖B j - S‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((single_le_sum (f:=fun j => ‖q j‖) (fun _ _ => norm_nonneg _) hj).trans hk)
        (norm_nonneg _)
  nth_rw 1 [hid]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ha h₁)) h₂)

lemma grid_large : ∀ᶠ u : ℝ in atTop,
    2 ≤ N u ∧ 256*(N u:ℝ)^4 ≤ T u := by
  filter_upwards [eventually_ge_atTop (64:ℝ)] with u hu
  constructor
  · apply Nat.le_floor
    exact le_trans (by push_cast; linarith) (Real.add_one_le_exp (3*u))
  · have hf : (N u : ℝ) ≤ Real.exp (3*u) := Nat.floor_le (Real.exp_pos _).le
    have hl : 256 ≤ Real.exp (4*u) := le_trans (by linarith) (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (4*u) * Real.exp (3*u)^4 := by gcongr
      _ = T u := by rw [← Real.exp_nat_mul, ← Real.exp_add]; unfold T; congr 1; ring

def SampleBound (P : ℕ → Bool) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (K h : ℝ), 0 < K ∧
    ∀ η : ℝ, 0 < η → ∃ E : ℝ → ℝ, ExpSmall E ∧
      ∀ᶠ u : ℝ in atTop, 0 ≤ E u ∧
        (∀ j ∈ range (m+1), (∑ n ∈ U u, (Y P α u (j*h) n - X P α u n)^2)
          ≤ η * mass P α u + E u) ∧
        ∃ G : Finset ℕ, GoodGrid u G ∧
          ∀ l ∈ G, ‖poly (U u) (X P α u) (grid (T u) l)‖ ≤ E u +
            K * ∑ j ∈ range (m+1),
              ‖poly (U u) (Y P α u (j*h)) (grid (T u) l) -
                poly (U u) (X P α u) (grid (T u) l)‖

theorem sample_bound {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (hα : 0 < α) (ho : PacketOutput P α) : SampleBound P α := by
  obtain ⟨m,K,h,κ,hK,hκ,he⟩ := ho
  refine ⟨m,K,h,hK,?_⟩
  intro η hη
  obtain ⟨s,hs,hs'⟩ := exp_unif (range (m+1))
    (fun j u => (∑ n ∈ U u, (Y P α u (j*h) n - X P α u n)^2) - η*mass P α u)
    (fun j _ => shift_sq edge hα _ η hη)
  obtain ⟨l,hl,hl'⟩ := exp_unif (range (m+1))
    (fun j u => ∑' n : ℕ, if n ∈ U u then 0 else |Y P α u (j*h) n|)
    (fun j _ => shift_tail edge hα _)
  have hsm : ∀ᶠ u : ℝ in atTop, ∀ j ∈ range (m+1), Summable (Y P α u (j*h)) :=
    (eventually_all_finset (range (m+1))).mpr (fun j _ => shift_summable edge hα _)
  let E := fun u => Real.exp (-s*u) + (Real.exp (-κ*u) + K*Real.exp (-l*u))
  refine ⟨E, (expSmall_exp hs).add ((expSmall_exp hκ).add
    ((expSmall_exp hl).const_mul hK.le)), ?_⟩
  filter_upwards [he,hs',hl',hsm] with u h1 h2 h3 h4
  refine ⟨by unfold E; positivity, ?_, ?_⟩
  · intro j hj
    have h' := h2 j hj
    unfold E
    linarith only [h',Real.exp_pos (-κ*u),mul_nonneg hK.le (Real.exp_pos (-l*u)).le]
  · obtain ⟨G,hG,hF⟩ := h1
    refine ⟨G,hG,?_⟩
    intro i hi
    obtain ⟨q,hq,hq',ha⟩ := hF i hi
    have h' := poly_comparison (B:=fun j => poly (U u) (Y P α u (j*h)) (grid (T u) i))
      (S:=poly (U u) (X P α u) (grid (T u) i)) hq hq' ha (Real.exp_pos (-l*u)).le
      (fun j hj => (full_sub_poly (h4 j hj) _).trans (h3 j hj))
    exact h'.trans (add_le_add_left (le_add_of_nonneg_left (Real.exp_pos _).le) _)

end BH26
