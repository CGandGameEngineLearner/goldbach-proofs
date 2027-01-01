import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroHigh33
noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Filter Topology MeasureTheory Finset Real
open GaussianFoundations.Zeros
open Conjectures.Bsd.SeedEc (Env)
open Conjectures.Bsd.SeedTests.Window hiding weight
variable {e : Env} (H : Family e) {n : ℕ}

lemma smooth_bound {d V : ℝ} (hd : 100 < d) (hn : Odd n)
    (g : ℝ → ℝ) (supp : ∀ x, 1 < |d-x| → g x = 0) (bound : ∀ x, |g x| ≤ V) :
    |SmoothPart H n g| ≤ V*((n:ℝ)+1)*(8*exp (-d/2)) := by
  have hv := (abs_nonneg _).trans (bound 0)
  let f (x : ℝ) := (1-exp (-2*x))⁻¹ • (((exp (-(x/2))*g x:ℝ):ℂ)*H.a n x)
  let I := Set.Icc (d-1) (d+1)
  have sub : I ⊆ Set.Ioi 0 := by
    intro x hx
    exact show 0 < x by linarith [hx.1]
  have hz (x : ℝ) (hx : x ∉ I) : f x = 0 := by
    have h : 1 < |d-x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩
    simp [f,supp x h]
  have hf (x : ℝ) (hx : x ∈ I) :
      ‖f x‖ ≤ 2*(2*exp (-d/2)*V*((n:ℝ)+1)) := by
    have h1 : exp (-2*x) ≤ 1/2 := by
      rw [neg_mul, exp_neg]
      apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
      linarith [hx.1,add_one_le_exp (2*x)]
    have h2 : exp (-(x/2)) ≤ 2*exp (-d/2) := by
      have h3 : exp (1/2) ≤ 2 := by
        rw [← neg_neg (1/2:ℝ),exp_neg]
        apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
        linarith [add_one_le_exp (-(1/2))]
      refine (exp_le_exp.mpr (show -(x/2) ≤ 1/2 + -d/2 by linarith [hx.1])).trans ?_
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    have hpos : 0 < 1-exp (-2*x) := by linarith
    have h4 : (1-exp (-2*x))⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by linarith)
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul h4 (mul_le_mul (mul_le_mul h2 (bound x) (abs_nonneg _) (by positivity))
      ((H.obeys n hn).bound x) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
  change |(∫ x in Set.Ioi (0:ℝ), f x).re| ≤ _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@sub x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top) hf).trans_eq ?_)
  rw [Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ d+1-(d-1))]
  ring

lemma matches_far (S : Set Nat.Primes) (fin : Sᶜ.Finite) (good : ∀ p ∈ S, p ∉ e.bad) :
    ∃ D : ℝ, ∀ d : ℝ, D < d → Covered S d ∧
      ∀ n : ℕ, Odd n → ∀ q ∈ patch S d,
        (H.a n (Conjectures.Bsd.SeedTests.Window.shift q)).re = hue e.flip q * tr n (ppAngle e.θ q) := by
  obtain ⟨N,hN⟩ := aligned_cut H
  obtain ⟨M,hM⟩ := (fin.image (fun p : Nat.Primes => p.val)).bddAbove
  let K := max M N + 2
  refine ⟨2*log K+1,fun d hd => ?_⟩
  have large (q : PPIdx) (hq : |d-Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1) : K < q.1.val := by
    by_contra! h
    have hle := log_le_log (show (0:ℝ) < q.1.val by exact_mod_cast q.1.property.pos)
      (show (q.1.val:ℝ) ≤ K by exact_mod_cast h)
    have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
    have hz := (abs_le.mp hq).2
    unfold Conjectures.Bsd.SeedTests.Window.shift ppow logp at hz
    split at hz <;> norm_num at hz <;> linarith
  constructor
  · intro q hq
    by_contra h
    have hu : q.1.val ≤ M := hM (Set.mem_image_of_mem _ (show q.1 ∈ Sᶜ from h))
    have := large q hq
    omega
  · intro n hn q hq
    rw [patch,Set.Finite.mem_toFinset] at hq
    exact hN {p | p ∈ S ∧ N ≤ p.val} (fun p hp => ⟨good p hp.1,hp.2⟩)
      q ⟨hq.1,by have := large q hq.2; omega⟩ n hn

private def localW (d : ℝ) (w : ℕ → ℝ) (k : ℕ) :=
  if |d-log k| ≤ 1 then w k else 0

private lemma localW_nonneg (d : ℝ) {w : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) (k : ℕ) :
    0 ≤ localW d w k := by unfold localW; split; exact h _; exact le_rfl

private lemma localW_sum (d : ℝ) {w : ℕ → ℝ} (hw : Summable w) (h : ∀ k, 0 ≤ w k) :
    Summable (localW d w) := by
  refine Summable.of_nonneg_of_le (localW_nonneg d h) ?_ hw
  intro k
  unfold localW
  split
  · exact le_rfl
  · exact h _

private lemma small_error {d V : ℝ} (hn : Odd n)
    (S : Set Nat.Primes) (g : ℝ → ℝ)
    (supp : ∀ x, 1 < |d-x| → g x = 0) (bound : ∀ x, |g x| ≤ V)
    {w : ℕ → ℝ} (hw : Summable w) (h : ∀ k, 0 ≤ w k)
    (hd : ∀ k ∈ window d, 2*nWeight k ≤ w k) :
    |(∑ k ∈ window d, Atom H n g k) - main e n S d g| ≤
      V*((n:ℝ)+1)*∑' k, localW d w k := by
  have hv := (abs_nonneg _).trans (bound 0)
  let C := V*((n:ℝ)+1)
  have hc : 0 ≤ C := by unfold C; positivity
  let B (k : ℕ) := C/2 * localW d w k
  have bs : Summable B := (localW_sum d hw h).mul_left _
  have bp (k : ℕ) : 0 ≤ B k := mul_nonneg (by positivity) (localW_nonneg d h k)
  have maj (k : ℕ) (hk : k ∈ window d) : nWeight k * |g (log k)| * ((n:ℝ)+1) ≤ B k := by
    by_cases hx : |d-log k| ≤ 1
    · unfold B localW
      rw [ite_eq_left hx]
      calc
        _ ≤ nWeight k * V * ((n:ℝ)+1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (bound _) (nWeight_nonneg k)) (by positivity)
        _ = C/2 * (2*nWeight k) := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hd k hk) (by positivity)
    · simpa [supp _ (lt_of_not_ge hx)] using bp k
  have he : |∑ k ∈ window d, Atom H n g k| ≤ ∑' k, B k :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk =>
      (atom_bound H hn g k).trans (maj k hk)).trans (bs.sum_le_tsum _ (fun k _ => bp k)))
  have hm : |main e n S d g| ≤ ∑' k, B k := by
    apply le_trans _ (bs.sum_le_tsum (labels S d) (fun k _ => bp k))
    rw [labels,sum_map,main]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    have hk : qNum q ∈ window d := labels_sub S d (mem_map.mpr ⟨q,hq,rfl⟩)
    have hu := maj (qNum q) hk
    rw [qWeight,shift_log] at hu
    have hwq := nWeight_nonneg (qNum q)
    rw [qWeight] at hwq
    rw [← tr_color e q hn,abs_mul,abs_mul,abs_of_nonneg hwq]
    exact (mul_le_mul_of_nonneg_left (tr_bound _ _) (mul_nonneg hwq (abs_nonneg _))).trans hu
  refine (abs_sub _ _).trans ((add_le_add he hm).trans_eq ?_)
  unfold B C
  rw [tsum_mul_left]
  ring

theorem error (S : Set Nat.Primes) (fin : Sᶜ.Finite) (good : ∀ p ∈ S, p ∉ e.bad) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ k, 0 ≤ w k) ∧
    ∀ d : ℝ, 100 < d → ∀ n : ℕ, Odd n → ∀ (g : ℝ → ℝ) (V : ℝ),
      (∀ x, 1 < |d-x| → g x = 0) → (∀ x, |g x| ≤ V) →
      Integrable (fun ξ => ((exp (-(ξ/2))*g ξ:ℝ):ℂ) * H.a n ξ) primeMeasure →
      |action H n (fun ξ => exp (-(ξ/2))*g ξ) - main e n S d g| ≤
        V*((n:ℝ)+1)*(8*exp (-d/2)+ ∑' k : ℕ, if |d-log k| ≤ 1 then w k else 0) := by
  obtain ⟨D,hD⟩ := matches_far H S fin good
  let b (k : ℕ) := if k ∈ window D then 2*nWeight k else 0
  have hb : Summable b := summable_of_ne_finset_zero (s := window D) fun k hk => ite_eq_right hk
  have bp (k : ℕ) : 0 ≤ b k := by
    unfold b
    split
    · exact mul_nonneg (by norm_num) (nWeight_nonneg _)
    · exact le_rfl
  let w (k : ℕ) := highPart k + b k
  have hw : Summable w := highPart_summable.add hb
  have wp (k : ℕ) : 0 ≤ w k := add_nonneg (highPart_nonneg k) (bp k)
  refine ⟨w,hw,wp,?_⟩
  intro d hd n hn g V supp bound hi
  have hv := (abs_nonneg _).trans (bound 0)
  have hs (x : ℝ) (hx : d+1 < x) : g x = 0 := supp x (by linarith [neg_le_abs (d-x)])
  rw [mul_add]
  by_cases h : D < d
  · rw [action_prime H hn S d g ((hD d h).2 n hn) hs hi,add_sub_cancel_left]
    refine (abs_add_le _ _).trans (add_le_add (smooth_bound H hd hn g supp bound)
      ((other_bound H hn (hD d h).1 hv g supp bound).trans ?_))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (highWindow_summable d).tsum_le_tsum _ (localW_sum d hw wp)
    intro k
    change highWindow d k ≤ localW d w k
    unfold highWindow localW
    split
    · exact le_add_of_nonneg_right (bp k)
    · exact le_rfl
  · rw [action_split H n d g hs hi,add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add (smooth_bound H hd hn g supp bound)
      (small_error H hn S g supp bound hw wp ?_))
    intro k hk
    have hk' : k ∈ window D := mem_Iic.mpr ((mem_Iic.mp hk).trans
      (Nat.floor_mono (exp_le_exp.mpr (by linarith))))
    unfold w b
    rw [ite_eq_left hk']
    exact le_add_of_nonneg_left (highPart_nonneg k)

end FlipHarm.Conductor.ZeroSquare
end
