import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.ReflRev

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore MvPolynomial Matrix

-- Adapted from SurfaceCore.ReflMono, ReflLead2 and ReflRev, retaining both axis identities.
def evB : P3 →+* P3 := (MvPolynomial.aeval (![0, X 1, 0] : Fin 3 → P3)).toRingHom

/-- A matrix that is the identity on the `B`-axis. -/
def axisB (M : M3) : Prop := evB.mapMatrix M = 1

theorem axisB_cword_right (u v : List (Fin 3)) (hv : axisB (wmat v)) :
    axisB (wmat (cword u v)) := by
  unfold axisB at *
  have h1 := congrArg evB.mapMatrix (wmat_mul_reverse u)
  have h2 := congrArg evB.mapMatrix (wmat_mul_reverse v)
  rw [map_mul, map_one] at h1 h2
  rw [hv, one_mul] at h2
  rw [wmat_cword, map_mul, map_mul, map_mul, hv, h2, mul_one, mul_one, h1]

theorem axisB_cword_left (u v : List (Fin 3)) (hu : axisB (wmat u)) :
    axisB (wmat (cword u v)) := by
  unfold axisB at *
  have h1 := congrArg evB.mapMatrix (wmat_mul_reverse u)
  have h2 := congrArg evB.mapMatrix (wmat_mul_reverse v)
  rw [map_mul, map_one] at h1 h2
  rw [hu, one_mul] at h1
  rw [wmat_cword, map_mul, map_mul, map_mul, hu, h1, one_mul, mul_one, h2]

theorem axisB_gen (j : Fin 3) (hj : j ≠ 1) : axisB (wmat (gen j)) := by
  unfold axisB
  fin_cases j
  all_goals try solve | simp at hj
  all_goals
    refine Matrix.ext (fun a b => ?_)
    fin_cases a <;> fin_cases b <;>
      simp [gen, wmat, Smat, evB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem axisB_rep {w : List (Fin 3)} (h : axisB (wmat w)) (n : ℕ) : axisB (wmat (rep w n)) := by
  unfold axisB at *
  rw [wmat_rep, map_pow, h, one_pow]

theorem axisB_reverse {w : List (Fin 3)} (h : axisB (wmat w)) : axisB (wmat w.reverse) := by
  unfold axisB at *
  have h1 := congrArg evB.mapMatrix (wmat_mul_reverse w)
  rw [map_mul, map_one, h, one_mul] at h1
  exact h1

theorem axisB_zword {w : List (Fin 3)} (h : axisB (wmat w)) (n : ℤ) : axisB (wmat (zword w n)) := by
  unfold zword
  split_ifs
  · exact axisB_rep h _
  · exact axisB_rep (axisB_reverse h) _

theorem axisB_append {u v : List (Fin 3)} (hu : axisB (wmat u)) (hv : axisB (wmat v)) :
    axisB (wmat (u ++ v)) := by
  unfold axisB at *
  rw [wmat_append, map_mul, hu, hv, one_mul]

theorem axisB_flatten {ι : Type*} (l : List ι) (w : ι → List (Fin 3))
    (h : ∀ i ∈ l, axisB (wmat (w i))) : axisB (wmat (l.map w).flatten) := by
  induction l with
  | nil => simp [axisB]
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact axisB_append (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))
theorem monoAB : ∀ n : ℕ, ∀ e : Fin 3 → ℕ, edeg e = n → Mixed e → ∀ i : Fin 3, labIs e i →
    ∃ (w : List (Fin 3)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Lead n (wmat w) (((ε : P3) * 2 ^ n * mono e) • Jm i) ∧ axisA (wmat w) ∧ axisB (wmat w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn hm i hl
  have hn2 : 2 ≤ n := by
    subst hn; simp only [Mixed, edeg] at hm ⊢; omega
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · -- degree two
    obtain ⟨j, j', hjj, ht, hax, hmono⟩ := base_exists e i (by omega) hm hl
    obtain ⟨ε, hε, hL⟩ := lead_step (le_refl 1) j j' hjj (gen j') _ (lead_gen j')
    refine ⟨cword (gen j) (gen j'), ε, hε, ?_, ?_, ?_⟩
    · have hn' : n = 1 + 1 := by omega
      rw [ht] at hL
      rw [hn', hmono]
      convert hL using 2
      ring
    · rcases hax with h | h
      · exact axisA_cword_left _ _ (axisA_gen j h)
      · exact axisA_cword_right _ _ (axisA_gen j' h)
    · by_cases h : j = 1
      · exact axisB_cword_right _ _ (axisB_gen j' (fun e => hjj (h.trans e.symm)))
      · exact axisB_cword_left _ _ (axisB_gen j h)
  · obtain ⟨j, hji, hj, hmj⟩ := peel_exists e i (by omega) hm hl
    obtain ⟨hl', hji', hti⟩ := peel_label e i j hl hj hji
    have hdeg := edeg_dec e j hj
    obtain ⟨w, ε, hε, hL, hax⟩ := ih (n - 1) (by omega) (dec e j) (by omega) hmj _ hl'
    obtain ⟨ε', hε', hL'⟩ := lead_step (by omega) j _ hji' w _ hL
    refine ⟨cword (gen j) w, ε' * ε, ?_, ?_, axisA_cword_right _ _ hax.1, axisB_cword_right _ _ hax.2⟩
    · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
    · have hn' : n = 1 + (n - 1) := by omega
      rw [hti] at hL'
      rw [hn', mono_dec e j hj]
      convert hL' using 2
      push_cast
      rw [show 1 + (n - 1) = (n - 1) + 1 by omega, pow_succ]
      ring

theorem buildAB {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) (σ : ℤ) (hσ : σ * σ = 1) (T : P3)
    (hT : ∀ s ∈ T.support, s.degree = k ∧ Mixed ⇑s ∧ labIs ⇑s i) (D : ℤ)
    (hD : ∀ s, (2 ^ k * D : ℤ) ∣ T.coeff s) :
    ∃ (w : List (Fin 3)) (V : M3), Lead2 k (wmat w) (((σ : P3) * T) • Jm i) V ∧
      (axisA (wmat w) ∧ axisB (wmat w)) ∧ (∀ a b s, D ∣ (V a b).coeff s) ∧
      (∀ a b, (V a b).IsHomogeneous (k + 1)) := by
  have hw : ∀ s, s ∈ T.support → ∃ (w : List (Fin 3)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Lead k (wmat w) (((ε : P3) * 2 ^ k * mono ⇑s) • Jm i) ∧ (axisA (wmat w) ∧ axisB (wmat w)) := by
    intro s hs
    refine monoAB k ⇑s ?_ (hT s hs).2.1 i (hT s hs).2.2
    rw [edeg, ← deg3]; exact (hT s hs).1
  choose! wf εf hεf hLf haxf using hw
  set n : (Fin 3 →₀ ℕ) → ℤ := fun s => εf s * σ * (T.coeff s / 2 ^ k) with hn
  set Uf : (Fin 3 →₀ ℕ) → M3 := fun s => n s • (((εf s : P3) * 2 ^ k * mono ⇑s) • Jm i)
  set Vf : (Fin 3 →₀ ℕ) → M3 := fun s =>
    n s • hcM (k + 1) (wmat (wf s) - 1 - ((εf s : P3) * 2 ^ k * mono ⇑s) • Jm i)
  obtain ⟨L, hLdef⟩ : ∃ L, L = T.support.toList := ⟨_, rfl⟩
  have hL := lead2_flatten hk L (fun s => zword (wf s) (n s)) Uf Vf (by
    intro s hs
    rw [hLdef, Finset.mem_toList] at hs
    exact lead2_zword hk (lead2_of_lead (hLf s hs)) (n s))
  refine ⟨(L.map (fun s => zword (wf s) (n s))).flatten, (L.map Vf).sum, ?_, ?_, ?_, ?_⟩
  · convert hL using 1
    rw [hLdef, Finset.sum_map_toList]
    have e : ∀ s ∈ T.support, Uf s = ((σ : P3) * monomial s (T.coeff s)) • Jm i := by
      intro s hs
      simp only [Uf]
      rw [← Int.cast_smul_eq_zsmul P3, smul_smul]
      refine congrArg (· • Jm i) ?_
      obtain ⟨m, hm⟩ := hD s
      have hdiv : T.coeff s / 2 ^ k = 2 ^ k * D * m / 2 ^ k := by rw [hm]
      have hq : T.coeff s / 2 ^ k * 2 ^ k = T.coeff s := by
        rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]; ring
      have he : εf s * εf s = 1 := by rcases hεf s hs with h | h <;> rw [h] <;> norm_num
      rw [mono_eq, hn]
      have : ((εf s * σ * (T.coeff s / 2 ^ k) : ℤ) : P3) * ((εf s : P3) * 2 ^ k) =
          ((σ * (T.coeff s / 2 ^ k * 2 ^ k) * (εf s * εf s) : ℤ) : P3) := by push_cast; ring
      rw [← mul_assoc, this, hq, he, mul_one]
      rw [show (monomial s (T.coeff s) : P3) = ((T.coeff s : ℤ) : P3) * monomial s 1 by
        rw [← map_intCast (C : ℤ →+* P3), C_mul_monomial, mul_one]; simp]
      push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, ← Finset.mul_sum, ← T.as_sum]
  · exact ⟨axisA_flatten L _ (fun s hs => axisA_zword (haxf s (Finset.mem_toList.mp (hLdef ▸ hs))).1 _),
      axisB_flatten L _ (fun s hs => axisB_zword (haxf s (Finset.mem_toList.mp (hLdef ▸ hs))).2 _)⟩
  · intro a b s
    rw [hLdef, Finset.sum_map_toList, Matrix.sum_apply, coeff_sum]
    refine Finset.dvd_sum (fun t ht => ?_)
    simp only [Vf, Matrix.smul_apply, smul_eq_mul, coeff_smul, smul_eq_mul]
    refine Dvd.dvd.mul_right ?_ _
    obtain ⟨m, hm⟩ := hD t
    refine Dvd.dvd.mul_left ?_ _
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
    exact Dvd.intro m rfl
  · intro a b
    rw [hLdef, Finset.sum_map_toList, Matrix.sum_apply, homog_mem]
    refine Submodule.sum_mem _ (fun t _ => ?_)
    simp only [Vf, Matrix.smul_apply]
    exact Submodule.smul_mem _ _ (homog_mem.mp (homogeneousComponent_isHomogeneous _ _))

theorem coeff_evB_single (p : P3) (n : ℕ) :
    (evB p).coeff (Finsupp.single 1 n) = p.coeff (Finsupp.single 1 n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [evB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => by simp), fin3_prod]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, algebraMap_int_eq, eq_intCast]
    by_cases h12 : t 0 = 0 ∧ t 2 = 0
    · have ht : t = Finsupp.single 1 (t 1) := by
        refine Finsupp.ext (fun i => ?_)
        fin_cases i <;> simp [h12.1, h12.2]
      have e : ((a : P3) * X 1 ^ t 1) = monomial t a := by
        rw [X_pow_eq_monomial, show (a : P3) = C a from (map_intCast (C : ℤ →+* P3) a).symm, C_mul_monomial,
          mul_one, ← ht]
      simp only [h12.1, h12.2, pow_zero, mul_one, one_mul]
      rw [e]
    · have hz : (0 : P3) ^ t 0 * 0 ^ t 2 = 0 := by
        rcases not_and_or.mp h12 with h | h
        · rw [zero_pow h, zero_mul]
        · rw [zero_pow h, mul_zero]
      rw [mul_right_comm (0 ^ t 0 : P3), hz, zero_mul, mul_zero, coeff_monomial, if_neg]
      · simp
      · intro h
        apply h12
        rw [h]; simp
  | add p q hp hq => simp [map_add, hp, hq]

theorem axisB_coeff {W : M3} (h : axisB W) (n : ℕ) : (W 0 2).coeff (Finsupp.single 1 n) = 0 := by
  have := congrArg (fun M : M3 => (M 0 2).coeff (Finsupp.single 1 n)) h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [coeff_evB_single] at this
  rw [this]
  simp


end
end SFP
