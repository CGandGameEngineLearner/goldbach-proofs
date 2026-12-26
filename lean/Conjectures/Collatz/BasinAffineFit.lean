import Mathlib
import Conjectures.Collatz.GridAffineRate
import Conjectures.Collatz.BasinAnchor

/- The symmetric rational kernel follows the construction of V. Kh. Salikhov,
On the irrationality measure of ln 3 (2007), doi:10.1134/S1064562407060361.
See also Bondareva, Luchin and Salikhov (2018), p. 21,
doi:10.22405/2226-8383-2018-19-1-15-25.
Here we use odd powers on two adjacent intervals. A signed error bound
handles even the case of a vanishing rational part. The primitive is
tracked just at three endpoints to give an integral common denominator. -/

noncomputable section
open MeasureTheory Set
namespace BasinLog

def W (x : ℝ) := 840 / x + 840 / (70 - x)
def v (x : ℝ) := x * (70 - x)
def B (x : ℝ) := W x ^ 2 - 147 * W x + 7202 - 2 * v x
def kernel (m : ℕ) (x : ℝ) := W x * B x ^ m

/- A primitive is recorded after removing its logarithmic part. Only the
three endpoint values need to have a specified denominator. -/
private def endpoint (x : ℝ) : Prop := x = 35 ∨ x = 40 ∨ x = 42

private def MP (N : ℕ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∃ (A : ℤ) (F : ℝ → ℝ), |(A : ℝ)| ≤ L ∧
    (∀ x ∈ Icc (35 : ℝ) 42, HasDerivAt F (f x - A * (W x / 840)) x) ∧
    ∀ x, endpoint x → ∃ z : ℤ, (Nat.lcmUpto N : ℝ) * F x = z

private theorem MP.change {N : ℕ} {f g : ℝ → ℝ} {L K : ℝ} (p : MP N f L)
    (h : ∀ x ∈ Icc (35 : ℝ) 42, f x = g x) (hL : L ≤ K) : MP N g K := by
  obtain ⟨A,F,hA,hF,hz⟩ := p
  refine ⟨A,F,hA.trans hL,?_,hz⟩
  intro x hx
  rw [← h x hx]
  exact hF x hx

private theorem MP.add {N : ℕ} {f g : ℝ → ℝ} {L K : ℝ}
    (p : MP N f L) (q : MP N g K) : MP N (fun x => f x + g x) (L + K) := by
  obtain ⟨A,F,hA,hF,hz⟩ := p
  obtain ⟨C,G,hC,hG,hw⟩ := q
  refine ⟨A+C, fun x => F x + G x, ?_, ?_, ?_⟩
  · rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hA hC)
  · intro x hx
    apply ((hF x hx).add (hG x hx)).congr_deriv
    rw [Int.cast_add]
    ring
  · intro x hx
    obtain ⟨z,hz⟩ := hz x hx
    obtain ⟨w,hw⟩ := hw x hx
    exact ⟨z+w, by rw [mul_add,hz,hw,Int.cast_add]⟩

private theorem MP.scale {N : ℕ} {f : ℝ → ℝ} {L : ℝ}
    (p : MP N f L) (c : ℤ) : MP N (fun x => c * f x) (|(c : ℝ)| * L) := by
  obtain ⟨A,F,hA,hF,hz⟩ := p
  refine ⟨c*A, fun x => c * F x, ?_, ?_, ?_⟩
  · rw [Int.cast_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  · intro x hx
    apply ((hF x hx).const_mul (c : ℝ)).congr_deriv
    rw [Int.cast_mul]
    ring
  · intro x hx
    obtain ⟨z,hz⟩ := hz x hx
    refine ⟨c*z,?_⟩
    rw [Int.cast_mul,← hz]
    ring

private theorem endpoint_div {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (a : ℤ) : ∃ z : ℤ, (Nat.lcmUpto N : ℝ) * ((a : ℝ) / k) = z := by
  have hd : k ∣ Nat.lcmUpto N :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
  obtain ⟨b,hb⟩ := hd
  refine ⟨b * a,?_⟩
  rw [hb]
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

private theorem mp_mono (N k : ℕ) (hk : k + 1 ≤ N) : MP N (fun x => x ^ k) 0 := by
  refine ⟨0, fun x => x ^ (k+1) / (↑(k+1 : ℕ) : ℝ), by simp, ?_, ?_⟩
  · intro x _
    apply ((hasDerivAt_pow (k+1) x).div_const ((k+1 : ℕ) : ℝ)).congr_deriv
    simp only [Nat.add_sub_cancel,Int.cast_zero,zero_mul,sub_zero]
    field_simp
  · intro x hx
    obtain ⟨j,hj⟩ : ∃ j : ℤ, x = j := by
      rcases hx with rfl|rfl|rfl
      · exact ⟨35, by norm_num⟩
      · exact ⟨40, by norm_num⟩
      · exact ⟨42, by norm_num⟩
    simpa only [hj, Int.cast_pow] using endpoint_div (by omega) hk (j ^ (k+1))

private def pairPole (j : ℕ) (x : ℝ) :=
  (840 / x) ^ j + (840 / (70 - x)) ^ j

private theorem mp_pair_high (N j : ℕ) (hj : j + 1 ≤ N) :
    MP N (pairPole (j+2)) 0 := by
  refine ⟨0,fun x => 840 * ((840 / (70-x)) ^ (j+1) - (840 / x) ^ (j+1)) /
    ((j+1 : ℕ) : ℝ),by simp,?_,?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx70 : 70-x ≠ 0 := by linarith [hx.2]
    have hf : HasDerivAt (fun y => 840 / y) (-((840 / x)^2 / 840)) x := by
      apply ((hasDerivAt_const x (840 : ℝ)).div (hasDerivAt_id' x) hx0).congr_deriv
      field_simp
      ring
    have hg : HasDerivAt (fun y => 840 / (70-y)) ((840 / (70-x))^2 / 840) x := by
      apply ((hasDerivAt_const x (840 : ℝ)).div ((hasDerivAt_id' x).const_sub 70)
        hx70).congr_deriv
      field_simp
      ring
    apply ((((hg.fun_pow (j+1)).sub (hf.fun_pow (j+1))).const_mul
      (840 : ℝ)).div_const ((j+1 : ℕ) : ℝ)).congr_deriv
    simp only [Nat.add_sub_cancel,Int.cast_zero,zero_mul,sub_zero,pairPole,pow_add]
    field_simp
    ring
  · intro x hx
    obtain ⟨a,b,ha,hb⟩ : ∃ a b : ℤ, 840 / (70-x) = a ∧ 840 / x = b := by
      rcases hx with rfl|rfl|rfl
      · exact ⟨24,24,by norm_num⟩
      · exact ⟨28,21,by norm_num⟩
      · exact ⟨30,20,by norm_num⟩
    simpa only [ha,hb,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] using
      endpoint_div (by omega) hj (840 * (a ^ (j+1) - b ^ (j+1)))

private theorem mp_pair (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N+1) :
    MP N (pairPole j) (35 * 24 ^ j) := by
  match j with
  | 0 =>
    apply ((mp_mono N 0 hN).scale 2).change
    · intro x _
      norm_num [pairPole]
    · norm_num
  | 1 =>
    refine ⟨840,fun _ => 0,by norm_num,?_,?_⟩
    · intro x _
      apply (hasDerivAt_const x (0 : ℝ)).congr_deriv
      norm_num [pairPole,W]
      ring
    · intro x _
      exact ⟨0,by simp⟩
  | j+2 =>
    exact (mp_pair_high N j (by omega)).change (fun _ _ => rfl) (by positivity)

private theorem W_pair (x : ℝ) (hx : x ∈ Icc (35 : ℝ) 42) (j : ℕ) :
    W x * pairPole (j+1) x = pairPole (j+2) x + 12 * W x * pairPole j x := by
  have hp : (840/x) * (840/(70-x)) = 12 * W x := by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx70 : 70-x ≠ 0 := by linarith [hx.2]
    unfold W
    field_simp
    ring
  rw [← hp]
  simp only [pairPole,W,pow_succ]
  ring

/- Multiplication by W preserves the logarithmic coefficient budget.
The weights 48 and 24 are the respective values of W and each pole
at the midpoint 35. -/
private theorem mp_W_pair (N k j : ℕ) (hN : 1 ≤ N) (h : k+j ≤ N+1) :
    MP N (fun x => W x ^ k * pairPole j x) (35 * 48 ^ k * 24 ^ j) := by
  induction k generalizing j with
  | zero => simpa using mp_pair N j hN (by omega)
  | succ k ih =>
    induction j with
    | zero =>
      apply ((ih 1 (by omega)).scale 2).change
      · intro x _
        norm_num [pairPole,W,pow_succ]
        ring
      · norm_num [pow_succ]
        ring_nf
        exact le_rfl
    | succ j ij =>
      apply ((ih (j+2) (by omega)).add ((ij (by omega)).scale 12)).change
      · intro x hx
        have hm := W_pair x hx j
        push_cast
        rw [pow_succ, mul_assoc _ _ (pairPole (j+1) x), hm]
        ring
      · norm_num [pow_succ]
        ring_nf
        exact le_rfl

private theorem mp_v_mono (N j b : ℕ) (h : j + 2*b + 1 ≤ N) :
    MP N (fun x => v x ^ b * x ^ j) 0 := by
  induction b generalizing j with
  | zero => simpa using mp_mono N j (by omega)
  | succ b ih =>
    apply (((ih (j+1) (by omega)).scale 70).add
      ((ih (j+2) (by omega)).scale (-1))).change
    · intro x _
      norm_num [v,pow_succ]
      ring
    · norm_num

private theorem mp_W_v (N k b : ℕ) (hk : k ≤ N+1) (hb : 2*b+1 ≤ N) :
    MP N (fun x => W x ^ k * v x ^ b) (35 * 48 ^ k * 1225 ^ b) := by
  induction k generalizing b with
  | zero =>
    apply (mp_v_mono N 0 b (by omega)).change
    · intro x _
      simp
    · positivity
  | succ k ih =>
    cases b with
    | zero =>
      apply (mp_W_pair N k 1 (by omega) (by omega)).change
      · intro x _
        simp [pairPole,W,pow_succ]
      · norm_num [pow_succ]
        nlinarith [show 0 ≤ (48 : ℝ) ^ k by positivity]
    | succ b =>
      apply ((ih b (by omega) (by omega)).scale 58800).change
      · intro x hx
        have hw : W x * v x = 58800 := by
          have hx0 : x ≠ 0 := by linarith [hx.1]
          have hx70 : 70-x ≠ 0 := by linarith [hx.2]
          unfold W v
          field_simp
          ring
        push_cast
        rw [← hw,pow_succ,pow_succ]
        ring
      · norm_num [pow_succ]
        ring_nf
        exact le_rfl

private theorem mp_expand (N k b m : ℕ)
    (hk : k + 2*m ≤ N+1) (hb : 2*b + 2*m + 1 ≤ N) :
    MP N (fun x => W x ^ k * v x ^ b * B x ^ m)
      (35 * 48 ^ k * 1225 ^ b * 20000 ^ m) := by
  induction m generalizing k b with
  | zero => simpa using mp_W_v N k b (by omega) (by omega)
  | succ m ih =>
    have p := ih (k+2) b (by omega) (by omega)
    have q := ih (k+1) b (by omega) (by omega)
    have r := ih k b (by omega) (by omega)
    have s := ih k (b+1) (by omega) (by omega)
    apply (((p.add (q.scale (-147))).add (r.scale 7202)).add (s.scale (-2))).change
    · intro x _
      norm_num [B,pow_succ]
      ring
    · norm_num [pow_succ]
      nlinarith [show 0 ≤ (48 : ℝ) ^ k * 1225 ^ b * 20000 ^ m by positivity]

private def lg (x : ℝ) := Real.log x - Real.log (70-x)

private theorem lg_deriv {x : ℝ} (hx : x ∈ Icc (35 : ℝ) 42) :
    HasDerivAt lg (W x / 840) x := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hx70 : 70-x ≠ 0 := by linarith [hx.2]
  apply (((hasDerivAt_id' x).log hx0).sub
    (((hasDerivAt_id' x).const_sub 70).log hx70)).congr_deriv
  unfold W
  ring

private theorem lg_dif {a b : ℝ} (ha : a ∈ Icc (35 : ℝ) 42)
    (hb : b ∈ Icc (35 : ℝ) 42) :
    lg b - lg a = Real.log ((b/(70-b))/(a/(70-a))) := by
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have ha70 : 70-a ≠ 0 := by linarith [ha.2]
  have hb0 : b ≠ 0 := by linarith [hb.1]
  have hb70 : 70-b ≠ 0 := by linarith [hb.2]
  unfold lg
  rw [Real.log_div (div_ne_zero hb0 hb70) (div_ne_zero ha0 ha70),
    Real.log_div hb0 hb70,Real.log_div ha0 ha70]

private theorem kernel_cont (m : ℕ) : ContinuousOn (kernel m) (Icc 35 42) := by
  intro x hx
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hx70 : 70-x ≠ 0 := by linarith [hx.2]
  apply ContinuousAt.continuousWithinAt
  unfold kernel B W v
  fun_prop (disch := assumption)

theorem moments (m : ℕ) : ∃ A z w : ℤ, |(A : ℝ)| ≤ 1680 * 20000 ^ m ∧
    (∫ x in (35 : ℝ)..40, kernel m x) =
      A * Real.log (4 / 3) + (z : ℝ) / (Nat.lcmUpto (2*m+1) : ℝ) ∧
    (∫ x in (40 : ℝ)..42, kernel m x) =
      A * Real.log (9 / 8) + (w : ℝ) / (Nat.lcmUpto (2*m+1) : ℝ) := by
  have p : MP (2*m+1) (kernel m) (1680 * 20000 ^ m) := by
    apply (mp_expand (2*m+1) 1 0 m (by omega) (by omega)).change
    · intro x _
      simp [kernel]
    · norm_num
  obtain ⟨A,F,hA,hF,hz⟩ := p
  have prim (a b : ℝ) (hs : uIcc a b ⊆ Icc (35 : ℝ) 42) :
      (∫ x in a..b, kernel m x) =
        (F b + A * lg b) - (F a + A * lg a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => F x + (A : ℝ) * lg x)
    · intro x hx
      apply ((hF x (hs hx)).add
        ((lg_deriv (hs hx)).const_mul (A : ℝ))).congr_deriv
      ring
    · exact ((kernel_cont m).mono hs).intervalIntegrable
  have values (x : ℝ) (hx : endpoint x) :
      ∃ z : ℤ, F x = (z : ℝ) / (Nat.lcmUpto (2*m+1) : ℝ) := by
    obtain ⟨z,hz⟩ := hz x hx
    have hD : (Nat.lcmUpto (2*m+1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.lcmUpto_ne_zero _
    exact ⟨z, (eq_div_iff hD).mpr (by rw [mul_comm,hz])⟩
  obtain ⟨z₁,h₁⟩ := values 35 (Or.inl rfl)
  obtain ⟨z₂,h₂⟩ := values 40 (Or.inr (Or.inl rfl))
  obtain ⟨z₃,h₃⟩ := values 42 (Or.inr (Or.inr rfl))
  have lt₁ : lg 40 - lg 35 = Real.log (4/3) := by
    rw [lg_dif (by norm_num [mem_Icc]) (by norm_num [mem_Icc])]
    norm_num
  have lt₂ : lg 42 - lg 40 = Real.log (9/8) := by
    rw [lg_dif (by norm_num [mem_Icc]) (by norm_num [mem_Icc])]
    norm_num
  refine ⟨A,z₂-z₁,z₃-z₂,hA,?_,?_⟩
  · rw [prim 35 40 (by
          rw [uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc (by norm_num) (by norm_num)),
        h₁,h₂,← lt₁,Int.cast_sub]
    ring
  · rw [prim 40 42 (by
          rw [uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc (by norm_num) (by norm_num)),
        h₂,h₃,← lt₂,Int.cast_sub]
    ring

private theorem weight_bounds {x : ℝ} (hx : x ∈ Icc (35 : ℝ) 42) :
    1 ≤ W x ∧ W x ≤ 100 := by
  obtain ⟨hl, hu⟩ := hx
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < 70 - x := by linarith
  rw [W, show (100 : ℝ) = 50 + 50 by norm_num]
  refine ⟨le_add_of_le_of_nonneg ((le_div_iff₀ h₁).2 ?_) (by positivity), add_le_add ?_ ?_⟩
  · linarith
  · exact (div_le_iff₀ h₁).2 (show 840 ≤ 50 * x by linarith)
  · exact (div_le_iff₀ h₂).2 (show 840 ≤ 50 * (70 - x) by linarith)

private theorem cubic_formula {x : ℝ} (hx : x ∈ Icc (35 : ℝ) 42) {t : ℝ}
    (ht : t = (x - 35)^2) :
    B x = 2 * (t * (25 - t) * (49 - t)) / (1225 - t)^2 := by
  have h₁ : 0 < x := by linarith [hx.1]
  have h₂ : 0 < 70 - x := by linarith [hx.2]
  have h₃ : 0 < v x := mul_pos h₁ h₂
  have hw : W x = 58800 / v x := by
    unfold W v
    field_simp
    ring
  rw [B, hw, show 1225 - t = v x by rw [ht, v]; ring]
  have hv : v x = 1225 - t := by rw [ht, v]; ring
  field_simp
  rw [hv]
  ring

private theorem first_bounds {x : ℝ} (hx : x ∈ Icc (35 : ℝ) 40) :
    0 ≤ B x ∧ B x ≤ 1 / 120 := by
  let t := (x - 35)^2
  have h₀ : 0 ≤ t := sq_nonneg _
  have h₁ : t ≤ 25 := by
    dsimp [t]
    nlinarith [hx.1, hx.2]
  rw [cubic_formula (x := x) ⟨hx.1, by linarith [hx.2]⟩ (t := t) rfl]
  have h₂ : 0 ≤ 25 - t := by linarith
  have h₃ : 0 ≤ 49 - t := by linarith
  refine ⟨by positivity, (div_le_iff₀ (pow_pos (show 0 < 1225 - t by linarith) _)).2 ?_⟩
  have hc : t * (25 - t) * (49 - t) ≤ 6000 := by
    linarith only [sq_nonneg (10 * (t - 10) - 9),
      mul_nonneg (show 0 ≤ 29 - t by linarith) (sq_nonneg (t - 10))]
  nlinarith [sq_nonneg (t - 25)]

private theorem second_bounds {x : ℝ} (hx : x ∈ Icc (40 : ℝ) 42) :
    0 ≤ -B x ∧ -B x ≤ 1 / 120 := by
  let t := (x - 35)^2
  have h₀ : 0 ≤ t := sq_nonneg _
  have h₁ : 25 ≤ t := by
    dsimp [t]
    nlinarith [hx.1]
  have h₂ : t ≤ 49 := by
    dsimp [t]
    nlinarith [hx.1, hx.2]
  rw [cubic_formula (x := x) ⟨by linarith [hx.1], hx.2⟩ (t := t) rfl,
    ← neg_div, show -(2 * (t * (25 - t) * (49 - t))) = 2 * (t * (t - 25) * (49 - t)) by ring]
  have h₃ : 0 ≤ t - 25 := by linarith
  have h₄ : 0 ≤ 49 - t := by linarith
  refine ⟨by positivity, (div_le_iff₀ (pow_pos (show 0 < 1225 - t by linarith) _)).2 ?_⟩
  have hc : t * (t - 25) * (49 - t) ≤ 5700 := by
    linarith only [sq_nonneg (4 * (t - 39) + 2),
      mul_nonneg (show 0 ≤ t - 12 by linarith) (sq_nonneg (t - 39))]
  nlinarith [sq_nonneg (t - 49)]

private theorem interior_bound {x : ℝ} (hx : x ∈ Icc (206 / 5 : ℝ) (1031 / 25)) :
    1 / 144 ≤ -B x := by
  let t := (x - 35)^2
  have h₁ : 38 ≤ t := by
    dsimp [t]
    nlinarith [hx.1]
  have h₂ : t ≤ 39 := by
    dsimp [t]
    nlinarith [hx.1, hx.2]
  rw [cubic_formula (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (t := t) rfl,
    ← neg_div, show -(2 * (t * (25 - t) * (49 - t))) = 2 * (t * (t - 25) * (49 - t)) by ring]
  have h₃ : 0 < 1225 - t := by linarith
  refine (le_div_iff₀ (by positivity)).2 ?_
  have h₄ : 13 ≤ t - 25 := by linarith
  have h₅ : 10 ≤ 49 - t := by linarith
  calc
    _ ≤ 1 / 144 * (1187 : ℝ)^2 := by gcongr; linarith
    _ ≤ 2 * ((38:ℝ) * 13 * 10) := by norm_num
    _ ≤ _ := by gcongr

private theorem kernel_integrable (m : ℕ) {a b : ℝ}
    (ha : 35 ≤ a) (hab : a ≤ b) (hb : b ≤ 42) :
    IntervalIntegrable (kernel m) volume a b := by
  have hw : ContinuousOn W (Icc a b) := by
    unfold W
    exact (continuousOn_const.div continuousOn_id (by
      intro x hx; change x ≠ 0; linarith [hx.1])).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (by
          intro x hx; change 70 - x ≠ 0; linarith [hx.2]))
  have hv : ContinuousOn v (Icc a b) :=
    continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  have hc : ContinuousOn B (Icc a b) :=
    (((hw.pow 2).sub (continuousOn_const.mul hw)).add continuousOn_const).sub
      (continuousOn_const.mul hv)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hw.mul (hc.pow m)

private theorem kernel_bounds_on_first (m : ℕ) {x : ℝ} (hx : x ∈ Icc (35 : ℝ) 40) :
    0 ≤ kernel m x ∧ kernel m x ≤ 100 / 120 ^ m := by
  obtain ⟨h₀, h₁⟩ := weight_bounds (x := x) ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨h₂, h₃⟩ := first_bounds hx
  unfold kernel
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 100 * (1 / 120 : ℝ)^m := by gcongr
    _ = _ := by rw [one_div, inv_pow, div_eq_mul_inv]

private theorem kernel_bounds_on_second (m : ℕ) (hm : Odd m) {x : ℝ}
    (hx : x ∈ Icc (40 : ℝ) 42) :
    0 ≤ -kernel m x ∧ -kernel m x ≤ 100 / 120 ^ m := by
  obtain ⟨h₀, h₁⟩ := weight_bounds (x := x) ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨h₂, h₃⟩ := second_bounds hx
  rw [kernel, ← mul_neg, ← hm.neg_pow]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 100 * (1 / 120 : ℝ)^m := by gcongr
    _ = _ := by rw [one_div, inv_pow, div_eq_mul_inv]

private theorem kernel_interior (m : ℕ) (hm : Odd m) {x : ℝ}
    (hx : x ∈ Icc (206 / 5 : ℝ) (1031 / 25)) :
    (1 / 144 : ℝ)^m ≤ -kernel m x := by
  have hw := (weight_bounds (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hb := interior_bound hx
  rw [kernel, ← mul_neg, ← hm.neg_pow]
  calc
    _ = 1 * (1 / 144 : ℝ)^m := by rw [one_mul]
    _ ≤ _ := by gcongr

theorem integral_bounds (m : ℕ) (hm : Odd m) :
    (0 ≤ ∫ x in (35:ℝ)..40, kernel m x) ∧
    (∫ x in (35:ℝ)..40, kernel m x) ≤ 500 / 120 ^ m ∧
    1 / (25 * 144 ^ m) ≤ -(∫ x in (40:ℝ)..42, kernel m x) ∧
    -(∫ x in (40:ℝ)..42, kernel m x) ≤ 200 / 120 ^ m := by
  have h₁ : IntervalIntegrable (kernel m) volume 35 40 :=
    kernel_integrable m (by norm_num) (by norm_num) (by norm_num)
  have h₂ : IntervalIntegrable (fun x => -kernel m x) volume 40 42 :=
    (kernel_integrable m (by norm_num) (by norm_num) (by norm_num)).neg
  rw [← intervalIntegral.integral_neg]
  refine ⟨intervalIntegral.integral_nonneg (by norm_num)
    (fun _ hx => (kernel_bounds_on_first m hx).1), ?_, ?_, ?_⟩
  · calc
      _ ≤ ∫ _ in (35 : ℝ)..40, 100 / (120 : ℝ)^m :=
        intervalIntegral.integral_mono_on (by norm_num) h₁ intervalIntegrable_const
          (fun _ hx => (kernel_bounds_on_first m hx).2)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · have hi : IntervalIntegrable (fun x => -kernel m x) volume (206 / 5) (1031 / 25) :=
      (kernel_integrable m (by norm_num) (by norm_num) (by norm_num)).neg
    calc
      _ = ∫ _ in (206 / 5 : ℝ)..(1031 / 25), (1 / 144 : ℝ)^m := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, one_pow]
        ring
      _ ≤ ∫ x in (206 / 5 : ℝ)..(1031 / 25), -kernel m x :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hi
          (fun _ hx => kernel_interior m hm hx)
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_interval
          (by norm_num) (by norm_num) (by norm_num) ?_ h₂
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (kernel_bounds_on_second m hm ⟨hx.1.le, hx.2⟩).1
  · calc
      _ ≤ ∫ _ in (40 : ℝ)..42, 100 / (120 : ℝ)^m :=
        intervalIntegral.integral_mono_on (by norm_num) h₂ intervalIntegrable_const
          (fun _ hx => (kernel_bounds_on_second m hm hx).2)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end BasinLog
end

noncomputable section
open Filter

namespace BasinLog

/-- The common denominator supplied by the elementary rational antiderivatives. -/
theorem small_lcm : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (Nat.lcmUpto (2 * m + 1) : ℝ) ≤ 8 ^ m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Nat.tendsto_log_lcmUpto_div_atTop.eventually (gt_mem_nhds (show (1:ℝ) < 101/100 by norm_num)))
  refine ⟨N + 20, fun m hm => ?_⟩
  have h₁ := hN (2 * m + 1) (by omega)
  have h₂ := (div_lt_iff₀ (show (0:ℝ) < ↑(2 * m + 1 : ℕ) by positivity)).mp h₁
  push_cast at h₂
  have hp : 0 < (Nat.lcmUpto (2 * m + 1) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rw [Real.log_pow, show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  have hm' : (20:ℝ) ≤ m := by exact_mod_cast (show 20 ≤ m by omega)
  push_cast
  nlinarith [Real.log_two_gt_d9]

/-- Choosing an odd index costs a bounded factor even with a prescribed lower cutoff. -/
theorem select_index (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q →
    ∃ m : ℕ, Odd m ∧ M ≤ m ∧ 2000 * q < 15 ^ m ∧ (15:ℝ) ^ m ≤ C * q := by
  classical
  refine ⟨max (15 ^ (2*M+1)) 450000, by positivity, fun q hq => ?_⟩
  have ex : ∃ n : ℕ, 2000 * q < (15:ℝ) ^ (2 * (n+M) + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2000*q) (show (1:ℝ) < 15 by norm_num)
    exact ⟨n, hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  let n := Nat.find ex
  refine ⟨2 * (n+M) + 1, ⟨n+M,rfl⟩, by omega, Nat.find_spec ex, ?_⟩
  by_cases hn : n = 0
  · rw [hn, zero_add]
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hq)
  have hprev : (15:ℝ) ^ (2 * (n - 1 + M) + 1) ≤ 2000*q :=
    le_of_not_gt (Nat.find_min ex (show n - 1 < n by omega))
  rw [show 2 * (n+M) + 1 = 2 * (n - 1 + M) + 1 + 2 by omega, pow_add]
  calc
    _ ≤ 2000*q * (15:ℝ)^2 := by gcongr
    _ = 450000 * q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- A short interval lying in a single unit cell. This also covers zero rational
part, using the sign of the two integrals instead of a determinant estimate. -/
theorem integer_gap {D L E : ℝ} (hL : 0 < L) (hD : 2 * D * L ≤ 1)
    (n : ℤ) (hn : (D + E) * L = n) : D ≤ |E| := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hl : (0:ℝ) < n := hn ▸ mul_pos (by linarith) hL
  have hu : (n:ℝ) < 1 := by
    rw [← hn]
    exact (mul_lt_mul_of_pos_right (show D + E < 2 * D by linarith) hL).trans_le hD
  have hn₁ : (0:ℤ) < n := by exact_mod_cast hl
  have hn₂ : n < 1 := by exact_mod_cast hu
  omega

/-- Expressing the target linear form in the two adjacent logarithmic increments. -/
theorem log_change (p q : ℝ) :
    (2*p - 3*q) * Real.log (4/3) - (2*q-p) * Real.log (9/8) =
      -(q * Real.log 3 - p * Real.log 2) := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, show (9:ℝ) = 3^2 by norm_num, show (8:ℝ) = 2^3 by norm_num,
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem size_control {m : ℕ} {D q L : ℝ} (hL : 0 < L) (hu : L ≤ 8 ^ m)
    (hD : D ≤ 700 * q / 120 ^ m) (hq : 0 ≤ q) (hs : 2000 * q < 15 ^ m) :
    2 * D * L ≤ 1 := by
  calc
    _ ≤ 2 * (700 * q / 120 ^ m) * L := by gcongr
    _ ≤ 2 * (700 * q / 120 ^ m) * 8 ^ m := by gcongr
    _ = 1400 * q / 15 ^ m := by
      rw [show (120:ℝ) = 15 * 8 by norm_num, mul_pow]
      field_simp
      ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)

/-- Pair of rational approximations with a common logarithmic coefficient,
bounded heights and strictly opposite one-sided error in the second interval. -/
def Certificate (m : ℕ) : Prop :=
  ∃ (A z w : ℤ) (i j : ℝ), |(A:ℝ)| ≤ 1680 * 20000 ^ m ∧
    i = (A:ℝ) * Real.log (4/3) + (z:ℝ) / (Nat.lcmUpto (2*m+1):ℝ) ∧
    -j = (A:ℝ) * Real.log (9/8) + (w:ℝ) / (Nat.lcmUpto (2*m+1):ℝ) ∧
    0 ≤ i ∧ i ≤ 500 / 120 ^ m ∧ 1 / (25 * 144 ^ m) ≤ j ∧ j ≤ 200 / 120 ^ m

theorem weighted_gap {m : ℕ} (hc : Certificate m)
    (hL : (Nat.lcmUpto (2*m+1):ℝ) ≤ 8 ^ m) {q : ℕ} {p : ℤ}
    (hp : 3*(q:ℝ) ≤ 2*p) (hp' : 4*(p:ℝ) ≤ 7*q)
    (hs : 2000 * (q:ℝ) < 15 ^ m) :
    (q:ℝ) ≤ 168000 * 2880000 ^ m * |(q:ℝ) * Real.log 3 - p * Real.log 2| := by
  obtain ⟨A,z,w,i,j,hA,hi,hj,hi₀,hi₁,hj₀,hj₁⟩ := hc
  let L : ℝ := Nat.lcmUpto (2*m+1)
  have hl : 0 < L := by unfold L; exact_mod_cast Nat.lcmUpto_pos _
  let a : ℝ := 2*p - 3*q
  let b : ℝ := 2*q - p
  let D := a*i + b*j
  let E := (A:ℝ) * ((q:ℝ) * Real.log 3 - p * Real.log 2)
  have hq : (0:ℝ) ≤ q := by positivity
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : (q:ℝ) / 4 ≤ b := by unfold b; linarith
  have hjp : 0 ≤ j := le_trans (by positivity) hj₀
  have hlow : (q:ℝ) / (100 * 144 ^ m) ≤ D := by
    calc
      _ = (q:ℝ) / 4 * (1 / (25 * 144 ^ m)) := by ring
      _ ≤ b * j := mul_le_mul hb hj₀ (by positivity) (by linarith)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg ha hi₀)
  have hup : D ≤ 700 * q / 120 ^ m := by
    have ha₁ : a ≤ q := by unfold a; linarith
    have hb₁ : b ≤ q := by unfold b; linarith
    calc
      D ≤ q * (500 / 120 ^ m) + q * (200 / 120 ^ m) := by unfold D; gcongr
      _ = _ := by ring
  have hgap : D ≤ |E| := by
    refine integer_gap hl (size_control hl hL hup hq hs)
      ((2*p - 3*(q:ℤ)) * z - (2*(q:ℤ) - p) * w) ?_
    push_cast
    unfold D E a b
    change i = _ + (z:ℝ) / L at hi
    change -j = _ + (w:ℝ) / L at hj
    rw [hi, neg_eq_iff_eq_neg.mp hj, ← neg_neg ((q:ℝ) * Real.log 3 - p * Real.log 2),
      ← log_change]
    field_simp
    ring
  have h₃ := hlow.trans hgap
  unfold E at h₃
  rw [abs_mul, div_le_iff₀ (by positivity)] at h₃
  refine h₃.trans ?_
  calc
    _ ≤ 1680 * 20000 ^ m * |(q:ℝ) * Real.log 3 - p * Real.log 2| * (100 * 144 ^ m) := by gcongr
    _ = _ := by
      rw [show (2880000:ℝ) = 20000 * 144 by norm_num, mul_pow]
      ring

theorem power_gap {q C e : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (he : 0 ≤ e)
    {m : ℕ} (hm : 15 ^ m ≤ C * q)
    (h : q ≤ 168000 * 2880000 ^ m * e) :
    1 / (168000 * C ^ 6) ≤ e * q ^ (9 / 2 : ℝ) := by
  have hq₀ : 0 < q := by linarith
  have hC₀ : 0 < C := by linarith
  have hpow : (2880000:ℝ) ^ m ≤ C ^ 6 * q * q ^ (9 / 2 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2 ≠ 0 by decide)).mp
    calc
      _ = ((2880000:ℝ) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((15:ℝ) ^ 11) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((15:ℝ) ^ m) ^ 11 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (C*q)^11 := by gcongr
      _ ≤ C^12 * q^11 := by rw [mul_pow]; gcongr; norm_num
      _ = _ := by
        have hh : (q ^ (9 / 2 : ℝ))^2 = q ^ 9 := by
          rw [← Real.rpow_mul_natCast hq₀.le]
          norm_num
        rw [mul_pow, hh]
        ring
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hq₀
  calc
    _ = q := one_mul _
    _ ≤ _ := h
    _ ≤ 168000 * (C^6*q*q ^ (9 / 2 : ℝ)) * e := by gcongr
    _ = _ := by ring

theorem ratio_window :
    3/2 < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < 7/4 := by
  have hl := Real.log_two_gt_d9
  constructor
  · apply (lt_div_iff₀ (by linarith)).mpr
    have h := Real.log_lt_log (by norm_num) (show (2:ℝ)^3 < 3^2 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  · apply (div_lt_iff₀ (by linarith)).mpr
    have h := Real.log_lt_log (by norm_num) (show (3:ℝ)^4 < 2^7 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith

theorem separation_of_certificates (hc : ∀ m : ℕ, Odd m → Certificate m) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → ∀ p : ℤ,
      c ≤ |(q:ℝ) * (Real.log 3 / Real.log 2) - p| * Real.rpow q (9/2) := by
  obtain ⟨M, hM⟩ := small_lcm
  obtain ⟨C, hC, h⟩ := select_index M
  have hl : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let r := Real.log 3 / Real.log 2
  obtain ⟨hr₁,hr₂⟩ : 3/2 < r ∧ r < 7/4 := ratio_window
  refine ⟨min (min (r-3/2) (7/4-r))
    (1 / (168000 * (max C 1)^6) / Real.log 2),
    lt_min (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hr₂)) (by positivity),
    fun q hq p => ?_⟩
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hlarge : |(q:ℝ) * r - p| ≤ |(q:ℝ) * r - p| * Real.rpow q (9/2) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hq₁ (by norm_num))
  by_cases hp : 3*(q:ℝ) ≤ 2*p
  · by_cases hp' : 4*(p:ℝ) ≤ 7*q
    · obtain ⟨m, hm, hm₀, hs, hc'⟩ := h q hq₁
      have hgap := weighted_gap (hc m hm) (hM _ hm₀) hp hp' hs
      have hu := power_gap hq₁ (le_max_right C 1) (abs_nonneg _)
        (hc'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hgap
      refine (min_le_right _ _).trans ((div_le_iff₀ hl).mpr (hu.trans ?_))
      have he : (q:ℝ) * Real.log 3 - p * Real.log 2 =
          ((q:ℝ) * (Real.log 3 / Real.log 2) - p) * Real.log 2 := by field_simp
      rw [he, abs_mul, abs_of_pos hl]
      exact le_of_eq (mul_right_comm _ _ _)
    · refine ((min_le_left _ _).trans (min_le_right _ _)).trans
        (le_trans ?_ ((neg_le_abs _).trans hlarge))
      nlinarith
  · refine ((min_le_left _ _).trans (min_le_left _ _)).trans
      (le_trans ?_ ((le_abs_self _).trans hlarge))
    nlinarith

end BasinLog
end

namespace BasinLog

/-- Effective exponent for the dyadic rotation, uniform in the numerator.
Together with `GridAffineRate` it supplies a strict excess over 1/10. -/
theorem log_ratio_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → ∀ p : ℤ,
      c ≤ |(q:ℝ) * (Real.log 3 / Real.log 2) - p| * Real.rpow q (9/2) := by
  apply separation_of_certificates
  intro m hm
  obtain ⟨A, z, w, hA, hi, hj⟩ := moments m
  refine ⟨A, z, w, _, -(∫ x in (40:ℝ)..42, kernel m x), hA, hi, ?_, integral_bounds m hm⟩
  rw [neg_neg]
  exact hj

end BasinLog

open Filter

namespace BasinLog

/-- A nonempty family of full cells occupies at least half the proposed width. -/
theorem covered_width {L K : ℕ} {X Z : ℝ} (hz : 0 < Z)
    (hl : 0 < L) (hk : 0 < K) (he : K = ⌊2 * X / Z⌋₊ / L) :
    X ≤ K * (L:ℝ) * Z := by
  have hg : ⌊2 * X / Z⌋₊ / L < 2*K := by rw [← he]; omega
  have hh := Nat.lt_of_floor_lt ((Nat.div_lt_iff_lt_mul hl).mp hg)
  push_cast at hh
  linarith only [(div_lt_iff₀ hz).mp hh]

theorem transfer_loss {d ε D X Z W : ℝ} (he : 0 < ε)
    (hx : 0 ≤ X) (hz : 0 < Z)
    (hD : D / ε ≤ Z ^ (1/90 : ℝ)) (hw : X ≤ W * Z ^ (1/10 : ℝ))
    (hb : d * Z ^ (1/9 : ℝ) ≤ D * X) :
    d ≤ ε * W := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (1/9))
  calc
    _ ≤ D * X := hb
    _ ≤ (Z ^ (1/90:ℝ) * ε) * X := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hD) hx
    _ ≤ (Z ^ (1/90:ℝ) * ε) * (W * Z ^ (1/10:ℝ)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by
      rw [show (1/9:ℝ) = 1/90 + 1/10 by norm_num, Real.rpow_add hz]
      ring

theorem uniform_pairs :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h →
      (AnchorFusion.badBlock h 2 : ℝ) * Real.sqrt h ≤ C * 2 ^ h := by
  obtain ⟨D, hD, hd⟩ := AnchorFusion.block_bound
  refine ⟨D * (1 + Real.log 2)^4, by have := Real.log_two_gt_d9; positivity, fun h hh => ?_⟩
  have h₁ := hd h 2 hh (by decide)
  push_cast at h₁
  exact h₁.trans_eq (mul_right_comm _ _ _)

end BasinLog
theorem Conjectures.Collatz.BasinAffineFit : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → ∃ u v : ℝ, ∀ y : ℕ, y ≤ 2 * X → |F t y - (u * y + v)| ≤ ε * (K X : ℝ) * L X)) := by
  classical
  intro T Tn R cnt F L K t ht ε he
  obtain ⟨D, _, h⟩ := Conjectures.Collatz.GridAffineRate BasinLog.uniform_pairs BasinLog.log_ratio_separation
  obtain ⟨A, hA⟩ := h t ht
  obtain ⟨B, hB⟩ := Conjectures.Collatz.BasinAnchor t ht 1 (by norm_num)
  have lim : Tendsto (fun X : ℕ => (Real.log X) ^ (1/90:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/90)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B, eventually_gt_atTop 1,
    lim.eventually (eventually_ge_atTop (D/ε))] with X ha hb hx hd
  obtain ⟨_, hl, hk, _⟩ := hB X hb
  have hz : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hw : (X:ℝ) ≤ K X * (L X:ℝ) * Real.log X ^ (1/10:ℝ) :=
    BasinLog.covered_width (by positivity) hl hk rfl
  refine ⟨F t (2*X) / (2*(X:ℝ)), 0, fun y hy => ?_⟩
  rw [add_zero, mul_assoc ε]
  exact BasinLog.transfer_loss he (Nat.cast_nonneg X) hz hd hw ((hA X ha).2 y hy)
