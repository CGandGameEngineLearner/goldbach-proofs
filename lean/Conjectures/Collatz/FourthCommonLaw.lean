import Mathlib

open Finset Filter Topology
namespace FourthCommonCert

private theorem alternative {ι α : Type} [Fintype ι] [Fintype α]
    (v : α → ι → ℝ)
    (test : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → ∃ x, 0 ≤ ∑ i, a i * v x i) :
    ∃ p : α → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
      ∀ i, 0 ≤ ∑ x, p x * v x i := by
  classical
  have meeting : ¬ Disjoint (convexHull ℝ (Set.range v)) (Set.Ici (0 : ι → ℝ)) := by
    intro h
    obtain ⟨f, u, z, h₁, h₂, h₃⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull ℝ)
      (convex_Ici _) isClosed_Ici h
    have hz : z < 0 := by simpa using h₃ 0 (by simp)
    let e : ι → ι → ℝ := fun i => Pi.single i 1
    have he : ∀ i, 0 ≤ f (e i) := by
      intro i
      by_contra! hn
      have hr : 0 ≤ z / f (e i) := div_nonneg_of_nonpos hz.le hn.le
      have hb : (z / f (e i)) • e i ∈ Set.Ici (0 : ι → ℝ) := by
        rw [Set.mem_Ici]
        apply smul_nonneg hr
        intro j
        simp [e, Pi.single_apply]
        split <;> norm_num
      specialize h₃ _ hb
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at h₃
      exact lt_irrefl _ h₃
    obtain ⟨x,hx⟩ := test (fun i => f (e i)) he
    have hd : (∑ i, v x i • e i) = v x := by
      ext j
      simp [e, Pi.single_apply]
    have hneg := h₁ _ (subset_convexHull ℝ _ (Set.mem_range_self (f := v) x))
    have hh : 0 ≤ f (v x) := by
      conv_rhs => rw [← hd]
      rw [map_sum]
      simpa only [map_smul,smul_eq_mul,mul_comm] using hx
    exact (hh.trans (hneg.le.trans h₂.le)).not_gt hz
  obtain ⟨y,hy,hpos⟩ := Set.not_disjoint_iff.mp meeting
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s,w,h₀,h₁,rfl⟩ := hy
  rw [s.affineCombination_eq_linear_combination v w h₁] at hpos
  refine ⟨fun x => if x ∈ s then w x else 0, fun x => ?_, ?_, fun i => ?_⟩
  · dsimp only
    split
    · exact h₀ _ ‹_›
    · exact le_rfl
  · simpa [← sum_filter] using h₁
  · have hi := hpos i
    simpa [sum_apply, ite_mul, ← sum_filter] using hi
private theorem mean_sum {m b : ℕ} (p : Fin m → ℝ) (w : Fin b → ℝ)
    (V : Fin b → Fin m → ℝ) :
    (∑ x, p x * ∑ i, w i * V i x) = ∑ i, w i * ∑ x, p x * V i x := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

private theorem mean_const {m : ℕ} (p : Fin m → ℝ) (hp : ∑ x, p x = 1) (t : ℝ) :
    ∑ x, p x * t = t := by rw [← sum_mul, hp, one_mul]

private theorem mean_mul {m : ℕ} (p z : Fin m → ℝ) (t : ℝ) :
    (∑ x, p x * (t * z x)) = t * ∑ x, p x * z x := by
  rw [mul_sum]
  simp only [mul_left_comm]

private theorem mean_row {m : ℕ} (p : Fin m → ℝ) (hp : ∑ x, p x = 1)
    (w : Fin m → ℝ) (V : Fin m → Fin m → ℝ) (t B : ℝ) (i : Fin m) :
    (∑ x, p x * (t * (∑ j, w j * V j x) + B - V i x)) =
      t * (∑ j, w j * ∑ x, p x * V j x) + B - ∑ x, p x * V i x := by
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [mean_const p hp, mean_mul, mean_sum]

private theorem mean_row' {m : ℕ} (p : Fin m → ℝ) (hp : ∑ x, p x = 1)
    (w : Fin m → ℝ) (V : Fin m → Fin m → ℝ) (t B : ℝ) :
    (∑ x, p x * (t * (∑ j, w j * V j x) - B)) =
      t * (∑ j, w j * ∑ x, p x * V j x) - B := by
  simp only [mul_sub, sum_sub_distrib]
  rw [mean_const p hp, mean_mul, mean_sum]

private theorem fixedLaw {m b : ℕ} (r : ℝ) (X Q : Fin m → Fin m → ℝ)
    (B : Fin m → ℝ) (R : Fin b → ℝ) (W : Fin b → Fin m → ℝ)
    (test : ∀ (a c : Fin m → ℝ) (d : Fin b → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, 0 ≤ c i) → (∀ u, 0 ≤ d u) → ∃ x : Fin m,
       0 ≤ (∑ i, a i * X i x) +
         (∑ i, c i * (r * (∑ k, Q i k * X k x) + B i - X i x)) +
         (∑ u, d u * (R u * (∑ k, W u k * X k x) - (1-r)))) :
    ∃ p : Fin m → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    let v := fun i => ∑ x, p x * X i x
    (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ r * (∑ j, Q i j * v j) + B i) ∧
    (∀ u, 1-r ≤ R u * (∑ j, W u j * v j)) := by
  let V : Fin m → Fin m ⊕ Fin m ⊕ Fin b → ℝ := fun x =>
    Sum.elim (fun i => X i x) (Sum.elim
      (fun i => r * (∑ k, Q i k * X k x) + B i - X i x)
      (fun u => R u * (∑ k, W u k * X k x) - (1-r)))
  have ht : ∀ a : Fin m ⊕ Fin m ⊕ Fin b → ℝ, (∀ i, 0 ≤ a i) → ∃ x, 0 ≤ ∑ i, a i * V x i := by
    intro z hz
    obtain ⟨x,hx⟩ := test (fun i => z (.inl i)) (fun i => z (.inr (.inl i)))
      (fun u => z (.inr (.inr u))) (fun _ => hz _) (fun _ => hz _) (fun _ => hz _)
    refine ⟨x,?_⟩
    simpa only [V, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc] using hx
  obtain ⟨p,hp,hs,hv⟩ := alternative V ht
  refine ⟨p,hp,hs,fun i => hv (.inl i), fun i => ?_, fun u => ?_⟩
  · have hi := hv (.inr (.inl i))
    simp only [V, Sum.elim_inr, Sum.elim_inl, mean_row p hs, sub_nonneg] at hi
    exact hi
  · have hu := hv (.inr (.inr u))
    simp only [V, Sum.elim_inr, mean_row' p hs, sub_nonneg] at hu
    exact hu
set_option maxHeartbeats 3000000 in
private theorem build : ∀ (m b : ℕ) (L : ℝ) (Q : Fin m → Fin m → ℝ) (l : Fin m → ℕ)
      (A : Fin m → ℝ) (h : Fin b → ℕ) (W : Fin b → Fin m → ℝ),
    0 < m → 1 < L → (∀ i k, 0 ≤ Q i k) → (∀ i, 0 < l i ∧ 0 ≤ A i) →
    (∀ u, 0 < h u) → (∀ u k, 0 ≤ W u k) →
    let r : ℝ := 1 / L
    let D := 1 - r
    let X : Fin m → Fin m → ℝ := fun i x =>
      Real.cos (2 * Real.pi * (i.val : ℝ) * (x.val : ℝ) / (m : ℝ))
    (∀ (a c : Fin m → ℝ) (d : Fin b → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, 0 ≤ c i) → (∀ u, 0 ≤ d u) → ∃ x : Fin m,
       0 ≤ (∑ i, a i * X i x) +
         (∑ i, c i * (r * (∑ k, Q i k * X k x) + Real.sqrt (D * r ^ (l i) * A i) - X i x)) +
         (∑ u, d u * (r ^ (h u) * (∑ k, W u k * X k x) - D))) →
    (∃ (C : ℕ → ℝ) (H T : Fin m → ℕ → ℝ) (p : ℕ → Fin m → ℝ),
      C 0 = 1 ∧ Monotone C ∧ (∀ n, L^n ≤ C n) ∧
      (∃ f : ℕ → ℕ, StrictMono f ∧ Filter.Tendsto
        (fun n => Real.log (C (f n)) / (f n : ℝ)) Filter.atTop (nhds (Real.log L))) ∧
      (∀ s x, 0 ≤ p s x) ∧ (∀ s, ∑ x, p s x = 1) ∧
      (∀ i s, H i s = C s * ∑ x, p s x * X i x) ∧
      (∀ i, H i 0 = 1 ∧ T i 0 = 1 ∧ T i (l i) = A i) ∧
      (∀ i s, 0 ≤ H i s ∧ 0 ≤ T i s) ∧
      (∀ i s, H i (s+1) ≤ (∑ k, Q i k * H k s) +
        Real.sqrt ((C (s+1) - C s) * T i (s+1))) ∧
      (∀ i s, T i (s + l i) ≤ C s * A i) ∧
      (∀ u s, C (s + h u) - C (s + h u - 1) ≤ ∑ k, W u k * H k s)) := by
  classical
  intro m b L Q l A h W hm hL hQ hl hh hW r D X hyp
  have h0 : 0 < L := by linarith
  have hr : 0 < r := by unfold r; positivity
  have ht : r < 1 := (div_lt_one h0).mpr hL
  have hD : 0 < D := sub_pos.mpr ht
  have herr : ∀ n j : ℕ, L^(n+j) * r^j = L^n := by
    intro n j
    rw [pow_add, mul_assoc, ← mul_pow, show L*r = 1 by
      unfold r
      field_simp, one_pow, mul_one]
  obtain ⟨w,hw,hs,hv,hq,hw'⟩ := fixedLaw r X Q (fun i => Real.sqrt (D*r^(l i)*A i))
    (fun u => r^(h u)) W hyp
  let v := fun i => ∑ x, w x * X i x
  have hv1 : ∀ i, v i ≤ 1 := by
    intro i
    calc
      v i ≤ ∑ x, w x := sum_le_sum fun x _ => mul_le_of_le_one_right (hw x) (Real.cos_le_one _)
      _ = 1 := hs
  let z : Fin m := ⟨0,hm⟩
  let p := fun (s : ℕ) (x : Fin m) => if s = 0 then (if x = z then (1 : ℝ) else 0) else w x
  let H := fun (i : Fin m) (s : ℕ) => L^s * (if s = 0 then (1 : ℝ) else v i)
  let T := fun (i : Fin m) (s : ℕ) => if s = 0 then (1 : ℝ) else L^s * (r^(l i)*A i)
  have hrow (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (s : ℕ) :
      L^s * (∑ j, a j * v j) ≤ ∑ j, a j * H j s := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (ha j)
    unfold H
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0.le _)
    split
    · exact hv1 j
    · exact le_rfl
  have hdiff (s : ℕ) : L^(s+1) - L^s = L^(s+1)*D := by
    unfold D
    rw [mul_sub,mul_one,show L^(s+1)*r=L^s by simpa only [pow_one] using herr s 1]
  have hT (i : Fin m) (s : ℕ) : T i (s+l i) = L^s*A i := by
    have hn := (Nat.add_pos_right s (hl i).1).ne'
    simp only [T, ite_eq_right hn, ← mul_assoc, herr]
  refine ⟨fun s => L^s,H,T,p,pow_zero _, fun a b h => pow_le_pow_right₀ hL.le h, fun _ => le_rfl,
    ⟨id,strictMono_id,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun i s => (hT i s).le, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [id,Real.log_pow]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · intro s x
    dsimp only [p]
    split
    · split <;> norm_num
    · exact hw _
  · intro s
    by_cases e : s = 0 <;> simp [p,e,hs]
  · intro i s
    by_cases e : s = 0
    · simp [H,p,e,X,z]
    · simp [H,p,e,v]
  · intro i
    have he := hT i 0
    rw [zero_add,pow_zero,one_mul] at he
    exact ⟨by simp [H],by simp [T],he⟩
  · intro i s
    have ha := (hl i).2
    have hvi : 0 ≤ v i := hv i
    by_cases e : s = 0
    · simp [H,T,e]
    · simp only [H,T,ite_eq_right e]
      constructor <;> positivity
  · intro i s
    have hhq := mul_le_mul_of_nonneg_left (hq i) (pow_nonneg h0.le (s+1))
    have he : Real.sqrt ((L^(s+1) - L^s) * T i (s+1)) =
        L^(s+1) * Real.sqrt (D * r^(l i) * A i) := by
      rw [hdiff]
      simp only [T, Nat.succ_ne_zero, ite_false]
      rw [show L^(s+1)*D * (L^(s+1) * (r^(l i)*A i)) =
        (L^(s+1))^2 * (D * r^(l i)*A i) by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (pow_nonneg h0.le _)]
    rw [he]
    change L^(s+1) * (if s+1 = 0 then 1 else v i) ≤ _
    rw [ite_eq_right (Nat.succ_ne_zero s)]
    rw [mul_add, ← mul_assoc, show L^(s+1)*r=L^s by simpa only [pow_one] using herr s 1] at hhq
    exact hhq.trans (add_le_add (hrow _ (hQ i) s) le_rfl)
  · intro u s
    have hg := mul_le_mul_of_nonneg_left (hw' u) (pow_nonneg h0.le (s+h u))
    rw [← mul_assoc, herr] at hg
    have he : L^(s+h u) - L^(s+h u-1) = L^(s+h u) * D := by
      simpa only [Nat.sub_add_cancel (Nat.add_pos_right s (hh u))] using hdiff (s+h u-1)
    rw [he]
    exact hg.trans (hrow _ (hW u) s)


noncomputable section

private def M (t : ℝ) (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range (n+1), t^j * f j
private def lag (l : ℕ) (f : ℕ → ℝ) (j : ℕ) := if l ≤ j then f (j-l) else 0
private def diff (C : ℕ → ℝ) (j : ℕ) := C j - C (j-1)
private def headCost (l : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range l, f j

variable {t : ℝ} {n : ℕ} {f g : ℕ → ℝ}

private theorem M_nonneg (ht : 0 ≤ t) (hf : ∀ j, 0 ≤ f j) : 0 ≤ M t n f :=
  sum_nonneg fun j _ => mul_nonneg (pow_nonneg ht _) (hf j)

private theorem M_mono (ht : 0 ≤ t) (hfg : ∀ j, f j ≤ g j) : M t n f ≤ M t n g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg j) (pow_nonneg ht _)

private theorem M_add (t : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    M t n (fun j => f j + g j) = M t n f + M t n g := by
  simp only [M,mul_add,sum_add_distrib]

private theorem M_sub (t : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    M t n (fun j => f j - g j) = M t n f - M t n g := by
  simp only [M,mul_sub,sum_sub_distrib]

private theorem M_scale (t : ℝ) (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    M t n (fun j => a * f j) = a * M t n f := by
  simp only [M,mul_sum,mul_left_comm]

private theorem M_lin {ι : Type} [Fintype ι] (t : ℝ) (n : ℕ) (a : ι → ℝ)
    (H : ι → ℕ → ℝ) :
    M t n (fun j => ∑ i, a i * H i j) = ∑ i, a i * M t n (H i) := by
  simp only [M,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

private theorem lag_nonneg (l : ℕ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) : 0 ≤ lag l f j := by
  unfold lag
  split
  · exact hf _
  · exact le_rfl

private theorem M_lag (l : ℕ) (ht : 0 ≤ t) (hf : ∀ j, 0 ≤ f j) :
    M t n (lag l f) ≤ t^l * M t n f := by
  unfold M
  calc
    _ ≤ ∑ j ∈ range (l+(n+1)), t^j * lag l f j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun j _ _ => mul_nonneg (pow_nonneg ht j) (lag_nonneg l hf j)
    _ = _ := by
      rw [sum_range_add, sum_eq_zero (fun i hi => show t^i * lag l f i = 0 by
        simp [lag, not_le.mpr (mem_range.mp hi)]),zero_add,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [lag,pow_add,mul_assoc]

private theorem M_head (l : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) (h : ∀ j, l ≤ j → f j ≤ g j) :
    M t n f ≤ headCost l f + M t n g := by
  let w := fun j => if j < l then f j else 0
  have hw : ∀ j, f j ≤ w j + g j := by
    intro j
    by_cases hj : j < l
    · simpa [w,hj] using hg j
    · simpa [w,hj] using h j (le_of_not_gt hj)
  apply le_trans (M_mono ht hw)
  rw [M_add]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ j ∈ range (l+(n+1)), t^j * w j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
        mul_nonneg (pow_nonneg ht j) (by unfold w; split; exact hf _; exact le_rfl)
    _ ≤ headCost l f := by
      rw [sum_range_add, sum_eq_zero (s := range (n+1)) (fun j _ => by simp [w]), add_zero]
      exact sum_le_sum fun j hj => by
        simp only [w, ite_eq_left (mem_range.mp hj)]
        exact mul_le_of_le_one_left (hf j) (pow_le_one₀ ht ht')

private theorem diff_nonneg {C : ℕ → ℝ} (hm : Monotone C) (j : ℕ) : 0 ≤ diff C j :=
  sub_nonneg.mpr (hm (Nat.sub_le j 1))

private theorem M_diff (t : ℝ) (n : ℕ) (C : ℕ → ℝ) (h₀ : C 0 = 1) :
    M t n (diff C) = (1-t) * M t n C - 1 + t*(t^n*C n) := by
  have hid : (∑ j ∈ range (n+1), t^j*C (j-1)) =
       t * (M t n C - t^n*C n) + 1 := by
    rw [sum_range_succ']
    simp only [M, sum_range_succ _ n, Nat.add_sub_cancel, pow_zero, one_mul, Nat.zero_sub,
      h₀,add_sub_cancel_right]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [pow_succ']; ring
  simp only [M,diff,mul_sub,sum_sub_distrib]
  rw [hid]
  unfold M
  ring

end

section

variable {t : ℝ} {n : ℕ} {C f g : ℕ → ℝ}

private theorem rootMass (ht : 0 ≤ t) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    M t n (fun j => Real.sqrt (f j * g j)) ≤ Real.sqrt (M t n f * M t n g) := by
  rw [Real.sqrt_mul (M_nonneg ht hf)]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le (range (n+1))
    (fun j => mul_nonneg (pow_nonneg ht j) (hf j))
    (fun j => mul_nonneg (pow_nonneg ht j) (hg j)))
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [← Real.sqrt_mul (mul_nonneg (pow_nonneg ht _) (hf _)),
    show t^j * f j * (t^j * g j) = (t^j)^2 * (f j*g j) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht _)]

private theorem rootLag {A : ℝ} (l : ℕ) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hc : ∀ j, 0 ≤ C j) (hm : Monotone C)
    (hd : M t n (diff C) ≤ (1-t) * M t n C) :
    M t n (fun j => Real.sqrt (diff C j * (A * lag l C j))) ≤
      Real.sqrt ((1-t) * t^l * A) * M t n C := by
  apply le_trans (rootMass ht (diff_nonneg hm) fun j => mul_nonneg hA (lag_nonneg l hc j))
  rw [M_scale]
  have h : M t n (diff C) * (A * M t n (lag l C)) ≤
      (1-t) * M t n C * (A * (t^l * M t n C)) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left (M_lag l ht hc) hA)
      (mul_nonneg hA (M_nonneg ht (lag_nonneg l hc))) ((M_nonneg ht (diff_nonneg hm)).trans hd)
  apply le_trans (Real.sqrt_le_sqrt h)
  rw [show (1-t) * M t n C * (A * (t^l * M t n C)) =
    ((M t n C)^2)* ((1-t)*t^l*A) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (M_nonneg ht hc), mul_comm]

private theorem rowEst {A : ℝ} {l : ℕ} {T : ℕ → ℝ}
    (hl : 0 < l) (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : 0 ≤ A)
    (hc : ∀ j, 0 ≤ C j) (hm : Monotone C)
    (hd : M t n (diff C) ≤ (1-t) * M t n C)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hT : ∀ s, T (s+l) ≤ C s * A)
    (hF : ∀ s, f (s+1) ≤ g s + Real.sqrt ((C (s+1) - C s)*T (s+1))) :
    M t n f ≤ headCost l f + (t * M t n g +
      Real.sqrt ((1-t) * t^l * A) * M t n C) := by
  let R := fun j => Real.sqrt (diff C j * (A * lag l C j))
  have hab : ∀ j, l ≤ j → f j ≤ lag 1 g j + R j := by
    intro j hj
    have h₁ : 1 ≤ j := hl.trans_le hj
    have h₂ := hF (j-1)
    rw [Nat.sub_add_cancel h₁] at h₂
    apply h₂.trans
    unfold R lag diff
    rw [ite_eq_left h₁, ite_eq_left hj]
    refine add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (diff_nonneg hm j)))
    simpa only [Nat.sub_add_cancel hj,mul_comm] using hT (j-l)
  refine (M_head l ht ht' hf (fun j => add_nonneg (lag_nonneg 1 hg j) (Real.sqrt_nonneg _)) hab).trans ?_
  rw [M_add]
  refine add_le_add le_rfl (add_le_add ?_ (rootLag l ht hA hc hm hd))
  simpa only [pow_one] using M_lag (n := n) 1 ht hg

private theorem tailEst {h : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : Monotone C)
    (hd : (1-t)*M t n C - 1 ≤ M t n (diff C))
    (hg : ∀ j, 0 ≤ g j)
    (hW : ∀ s, C (s+h) - C (s+h-1) ≤ g s) :
    (1-t) * M t n C ≤ headCost h (diff C) + 1 + t^h * M t n g := by
  have hab : ∀ j, h ≤ j → diff C j ≤ lag h g j := by
    intro j hj
    simpa only [diff, lag, ite_eq_left hj, Nat.sub_add_cancel hj] using hW (j-h)
  have hh := (M_head (n := n) h ht ht' (diff_nonneg hm) (lag_nonneg h hg) hab).trans
      (add_le_add le_rfl (M_lag h ht hg))
  linarith

end

private theorem endPoint {L : ℝ} {C : ℕ → ℝ} (hL : 0 < L)
    (hc : ∀ j, 0 < C j)
    (hg : ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto
      (fun n => Real.log (C (f n)) / (f n : ℝ)) atTop (𝓝 (Real.log L)))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/L) (N : ℕ) :
    ∃ n, N ≤ n ∧ t^n * C n ≤ 1 := by
  obtain ⟨f,hs,hf⟩ := hg
  have hlg : Real.log L < -Real.log t := by
    have h := Real.log_lt_log (mul_pos ht hL) ((lt_div_iff₀ hL).mp ht')
    rw [Real.log_one, Real.log_mul ht.ne' hL.ne'] at h
    linarith
  obtain ⟨j,hj,hj',hne⟩ := ((hf.eventually_lt_const hlg).and
    ((hs.tendsto_atTop.eventually (eventually_ge_atTop N)).and
     (hs.tendsto_atTop.eventually (eventually_gt_atTop 0)))).exists
  refine ⟨f j,hj',le_of_lt ?_⟩
  apply (Real.log_lt_log_iff (mul_pos (pow_pos ht _) (hc _)) one_pos).mp
  rw [Real.log_one, Real.log_mul (pow_pos ht _).ne' (hc _).ne', Real.log_pow]
  have hj₀ : (0 : ℝ) < f j := by exact_mod_cast hne
  have h := (div_lt_iff₀ hj₀).mp hj
  linarith

private theorem enoughMass {L : ℝ} {C : ℕ → ℝ} (hL : 0 < L)
    (hc : ∀ j, L^j ≤ C j) (N : ℕ) : (N : ℝ) < M (1/L) N C := by
  have H : (∑ _ ∈ range (N+1), (1 : ℝ)) ≤ M (1/L) N C := by
    refine sum_le_sum fun j _ => ?_
    calc
      1 = (1/L)^j * L^j := by rw [← mul_pow, div_mul_cancel₀ _ hL.ne',one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc _) (by positivity)
  apply lt_of_lt_of_le _ H
  simp

private theorem finiteTest {m : ℕ} (hm : 0 < m) {L : ℝ} {C : ℕ → ℝ} (hL : 1 < L)
    (hc : ∀ j, L^j ≤ C j)
    (hg : ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto
      (fun n => Real.log (C (f n)) / (f n : ℝ)) atTop (𝓝 (Real.log L)))
    (p : ℕ → Fin m → ℝ) (hp : ∀ s x, 0 ≤ p s x) (hs : ∀ s, ∑ x, p s x = 1)
    (G : ℝ → Fin m → ℝ) (hG : ∀ x, Continuous fun t => G t x)
    (E : ℝ)
    (he : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ n, t^n * C n ≤ 1 →
      -E ≤ M t n (fun s => C s * ∑ x, p s x * G t x)) :
    ∃ x, 0 ≤ G (1/L) x := by
  by_contra! hbad
  have h0 : 0 < L := by linarith
  have hpos : ∀ j, 0 < C j := fun j => lt_of_lt_of_le (pow_pos h0 _) (hc j)
  let r := 1/L
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one h0).mpr hL
  obtain ⟨x,_,hx⟩ := exists_max_image univ (G r) ⟨⟨0,hm⟩, mem_univ _⟩
  let e := -G r x / 2
  have he0 : 0 < e := half_pos (neg_pos.mpr (hbad x))
  have hed : ∀ᶠ t in 𝓝 r, ∀ i, G t i < -e := by
    rw [Filter.eventually_all]
    intro i
    have h : G r i < -e := by
      have hi := hx i (mem_univ _)
      unfold e
      linarith [show G r x < 0 from hbad x]
    exact (hG i).continuousAt.tendsto.eventually_lt_const h
  obtain ⟨N,hN⟩ := exists_nat_gt (E/e)
  have cont : Continuous (fun t => M t N C) := by unfold M; fun_prop
  have hmass : ∀ᶠ t in 𝓝 r, E/e < M t N C :=
    cont.continuousAt.tendsto.eventually_const_lt (hN.trans (enoughMass h0 hc N))
  have keep : ∀ᶠ t in 𝓝[<] r, (∀ i, G t i < -e) ∧ E/e < M t N C ∧ 0 < t ∧ t < r := by
    have ht0 : ∀ᶠ t in 𝓝 r, 0 < t := eventually_gt_nhds hr
    exact (hed.filter_mono nhdsWithin_le_nhds).and ((hmass.filter_mono nhdsWithin_le_nhds).and
      ((ht0.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))
  obtain ⟨t,hgt,hmt,ht,ht'⟩ := keep.exists
  obtain ⟨n,hn,hen⟩ := endPoint h0 hpos hg ht ht' N
  have hnm : M t N C ≤ M t n C :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun j _ _ => (mul_pos (pow_pos ht _) (hpos j)).le
  have hall : ∀ s, C s * (∑ x, p s x * G t x) ≤ (-e) * C s := by
    intro s
    rw [mul_comm (-e)]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgt i).le (hp s i)).trans_eq
        (mean_const (p s) (hs s) (-e))) (hpos s).le
  have hk := (he t ht.le (ht'.trans hr').le n hen).trans (M_mono ht.le hall)
  rw [M_scale] at hk
  have hbig := (div_lt_iff₀ he0).mp (hmt.trans_le hnm)
  linarith

noncomputable section
variable {m b : ℕ}

private def linearTest (a c : Fin m → ℝ) (d : Fin b → ℝ)
    (Q : Fin m → Fin m → ℝ) (W : Fin b → Fin m → ℝ)
    (t : ℝ) (B : Fin m → ℝ) (R : Fin b → ℝ)
    (C : ℝ) (Y : Fin m → ℝ) :=
    (∑ i, a i * Y i) +
    (∑ i, c i * (t * (∑ k, Q i k * Y k) + B i * C - Y i)) +
    (∑ u, d u * (R u * (∑ k, W u k * Y k) - (1-t)*C))

private theorem distribute {b : ℕ} (w z : Fin b → ℝ) (C : ℝ) :
    C * (∑ i, w i * z i) = ∑ i, w i * (C * z i) := by
  rw [mul_sum]
  simp only [mul_left_comm]

private theorem linear_mean (a c : Fin m → ℝ) (d : Fin b → ℝ)
    (Q : Fin m → Fin m → ℝ) (W : Fin b → Fin m → ℝ)
    (t : ℝ) (B : Fin m → ℝ) (R : Fin b → ℝ)
    (X : Fin m → Fin m → ℝ) (C : ℝ) (p : Fin m → ℝ) (hs : ∑ x, p x = 1)
    (H : Fin m → ℝ) (hH : ∀ i, H i = C * ∑ x, p x * X i x) :
    C * (∑ x, p x * linearTest a c d Q W t B R 1 (fun i => X i x)) =
      linearTest a c d Q W t B R C H := by
  unfold linearTest
  simp only [mul_one, mul_add, sum_add_distrib]
  rw [mean_sum p a X, mean_sum p c, mean_sum p d]
  rw [distribute a,distribute c,distribute d]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [hH]
  · refine sum_congr rfl fun i _ => ?_
    rw [mean_row p hs (Q i) X, mul_sub, mul_add, mul_left_comm C t,distribute (Q i),mul_comm C (B i)]
    simp only [hH]
  · refine sum_congr rfl fun u _ => ?_
    rw [mean_row' p hs (W u) X, mul_sub, mul_left_comm C (R u),distribute (W u),mul_comm C (1-t)]
    simp only [hH]

private theorem linear_mass (a c : Fin m → ℝ) (d : Fin b → ℝ)
    (Q : Fin m → Fin m → ℝ) (W : Fin b → Fin m → ℝ)
    (t : ℝ) (B : Fin m → ℝ) (R : Fin b → ℝ)
    (n : ℕ) (C : ℕ → ℝ) (H : Fin m → ℕ → ℝ) :
    M t n (fun j => linearTest a c d Q W t B R (C j) (fun i => H i j)) =
      linearTest a c d Q W t B R (M t n C) (fun i => M t n (H i)) := by
  unfold linearTest
  rw [M_add,M_add,M_lin t n a H,M_lin t n c,M_lin t n d]
  simp only [M_sub,M_add,M_scale,M_lin]

end

set_option maxHeartbeats 3000000 in
private theorem deduce : ∀ (m b : ℕ) (L : ℝ) (Q : Fin m → Fin m → ℝ) (l : Fin m → ℕ)
      (A : Fin m → ℝ) (h : Fin b → ℕ) (W : Fin b → Fin m → ℝ),
    0 < m → 1 < L → (∀ i k, 0 ≤ Q i k) → (∀ i, 0 < l i ∧ 0 ≤ A i) →
    (∀ u, 0 < h u) → (∀ u k, 0 ≤ W u k) →
    let r : ℝ := 1 / L
    let D := 1 - r
    let X : Fin m → Fin m → ℝ := fun i x =>
      Real.cos (2 * Real.pi * (i.val : ℝ) * (x.val : ℝ) / (m : ℝ))
    ((∃ (C : ℕ → ℝ) (H T : Fin m → ℕ → ℝ) (p : ℕ → Fin m → ℝ),
      C 0 = 1 ∧ Monotone C ∧ (∀ n, L^n ≤ C n) ∧
      (∃ f : ℕ → ℕ, StrictMono f ∧ Filter.Tendsto
        (fun n => Real.log (C (f n)) / (f n : ℝ)) Filter.atTop (nhds (Real.log L))) ∧
      (∀ s x, 0 ≤ p s x) ∧ (∀ s, ∑ x, p s x = 1) ∧
      (∀ i s, H i s = C s * ∑ x, p s x * X i x) ∧
      (∀ i, H i 0 = 1 ∧ T i 0 = 1 ∧ T i (l i) = A i) ∧
      (∀ i s, 0 ≤ H i s ∧ 0 ≤ T i s) ∧
      (∀ i s, H i (s+1) ≤ (∑ k, Q i k * H k s) +
        Real.sqrt ((C (s+1) - C s) * T i (s+1))) ∧
      (∀ i s, T i (s + l i) ≤ C s * A i) ∧
      (∀ u s, C (s + h u) - C (s + h u - 1) ≤ ∑ k, W u k * H k s)) →
    (∀ (a c : Fin m → ℝ) (d : Fin b → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, 0 ≤ c i) → (∀ u, 0 ≤ d u) → ∃ x : Fin m,
       0 ≤ (∑ i, a i * X i x) +
         (∑ i, c i * (r * (∑ k, Q i k * X k x) + Real.sqrt (D * r ^ (l i) * A i) - X i x)) +
         (∑ u, d u * (r ^ (h u) * (∑ k, W u k * X k x) - D)))) := by
  classical
  intro m b L Q l A h W hm hL hQ hl hh hW r D X hyp
  obtain ⟨C,H,T,p,h₀,hmC,hC,hg,hp,hs,hH,_,hHT,hstep,hT,hW'⟩ := hyp
  intro a c d ha hc hd
  let B : ℝ → Fin m → ℝ := fun t i => Real.sqrt ((1-t) * t^(l i) * A i)
  let R : ℝ → Fin b → ℝ := fun t u => t^(h u)
  let G := fun t x => linearTest a c d Q W t (B t) (R t) 1 (fun i => X i x)
  let E := (∑ i, c i * headCost (l i) (H i)) +
           (∑ u, d u * (headCost (h u) (diff C) + 1))
  have hG : ∀ x, Continuous fun t => G t x := by
    intro x
    unfold G linearTest B R
    fun_prop
  have hC' : ∀ s, 0 ≤ C s := fun s => (pow_nonneg (by linarith : 0 ≤ L) s).trans (hC s)
  have hpH : ∀ i s, 0 ≤ H i s := fun i s => (hHT i s).1
  have hav : ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∀ s, 0 ≤ ∑ i, w i * H i s :=
    fun w hw s => sum_nonneg fun i _ => mul_nonneg (hw i) (hpH i s)
  suffices ∃ x, 0 ≤ G r x by simpa only [G,linearTest,B,R,D,mul_one] using this
  apply finiteTest hm hL hC hg p hp hs G hG E
  intro t ht ht' n hn
  have hcoll : (fun s => C s * ∑ x, p s x * G t x) =
      (fun s => linearTest a c d Q W t (B t) (R t) (C s) (fun i => H i s)) :=
    funext fun s => linear_mean a c d Q W t (B t) (R t) X (C s) (p s) (hs s)
      (fun i => H i s) (fun i => hH i s)
  rw [hcoll,linear_mass]
  have hbound : M t n (diff C) ≤ (1-t)*M t n C := by
    rw [M_diff _ _ _ h₀]
    linarith [(mul_le_of_le_one_left (mul_nonneg (pow_nonneg ht n) (hC' n)) ht').trans hn]
  have hlower : (1-t)*M t n C - 1 ≤ M t n (diff C) := by
    rw [M_diff _ _ _ h₀]
    exact le_add_of_nonneg_right (mul_nonneg ht (mul_nonneg (pow_nonneg ht n) (hC' n)))
  have hlin : 0 ≤ ∑ i, a i * M t n (H i) :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (M_nonneg ht (hpH i))
  unfold linearTest E
  rw [neg_add,← sum_neg_distrib,← sum_neg_distrib]
  refine add_le_add (le_add_of_nonneg_of_le hlin (sum_le_sum ?_)) (sum_le_sum ?_)
  · intro i _
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hc i)
    have hi := rowEst (hl i).1 ht ht' (hl i).2 hC' hmC hbound (hpH i)
      (hav _ (hQ i)) (hT i) (hstep i)
    rw [M_lin] at hi
    unfold B
    linarith only [hi]
  · intro u _
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hd u)
    have hu := tailEst ht ht' hmC hlower (hav _ (hW u)) (hW' u)
    rw [M_lin] at hu
    unfold R
    linarith only [hu]


end FourthCommonCert

open FourthCommonCert

theorem Conjectures.Collatz.FourthCommonLaw : (by
  classical
  exact ∀ (m b : ℕ) (L : ℝ) (Q : Fin m → Fin m → ℝ) (l : Fin m → ℕ)
      (A : Fin m → ℝ) (h : Fin b → ℕ) (W : Fin b → Fin m → ℝ),
    0 < m → 1 < L → (∀ i k, 0 ≤ Q i k) → (∀ i, 0 < l i ∧ 0 ≤ A i) →
    (∀ u, 0 < h u) → (∀ u k, 0 ≤ W u k) →
    let r : ℝ := 1 / L
    let D := 1 - r
    let X : Fin m → Fin m → ℝ := fun i x =>
      Real.cos (2 * Real.pi * (i.val : ℝ) * (x.val : ℝ) / (m : ℝ))
    ((∃ (C : ℕ → ℝ) (H T : Fin m → ℕ → ℝ) (p : ℕ → Fin m → ℝ),
      C 0 = 1 ∧ Monotone C ∧ (∀ n, L^n ≤ C n) ∧
      (∃ f : ℕ → ℕ, StrictMono f ∧ Filter.Tendsto
        (fun n => Real.log (C (f n)) / (f n : ℝ)) Filter.atTop (nhds (Real.log L))) ∧
      (∀ s x, 0 ≤ p s x) ∧ (∀ s, ∑ x, p s x = 1) ∧
      (∀ i s, H i s = C s * ∑ x, p s x * X i x) ∧
      (∀ i, H i 0 = 1 ∧ T i 0 = 1 ∧ T i (l i) = A i) ∧
      (∀ i s, 0 ≤ H i s ∧ 0 ≤ T i s) ∧
      (∀ i s, H i (s+1) ≤ (∑ k, Q i k * H k s) +
        Real.sqrt ((C (s+1) - C s) * T i (s+1))) ∧
      (∀ i s, T i (s + l i) ≤ C s * A i) ∧
      (∀ u s, C (s + h u) - C (s + h u - 1) ≤ ∑ k, W u k * H k s)) ↔
    (∀ (a c : Fin m → ℝ) (d : Fin b → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, 0 ≤ c i) → (∀ u, 0 ≤ d u) → ∃ x : Fin m,
       0 ≤ (∑ i, a i * X i x) +
         (∑ i, c i * (r * (∑ k, Q i k * X k x) + Real.sqrt (D * r ^ (l i) * A i) - X i x)) +
         (∑ u, d u * (r ^ (h u) * (∑ k, W u k * X k x) - D))))) := by
  classical
  intro m b L Q l A h W hm hL hQ hl hh hW
  exact ⟨deduce m b L Q l A h W hm hL hQ hl hh hW,
    build m b L Q l A h W hm hL hQ hl hh hW⟩
