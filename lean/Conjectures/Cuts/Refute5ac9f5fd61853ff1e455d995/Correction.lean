import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting

noncomputable section
namespace BH01
namespace Normalization
open Filter Finset
open scoped Classical

def point (j : ℕ) : ℕ := 2^(j+1) + 2

lemma point_large (j : ℕ) : 4 ≤ point j := by
  have h : (2:ℕ)^1 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold point
  omega

lemma point_mod (j : ℕ) : point j % 2 = 0 := by
  unfold point
  rw [pow_succ]
  omega

lemma point_not_prime (j : ℕ) : ¬(point j).Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr (point_mod j))
    (by decide) (by have := point_large j; omega)

lemma point_succ (j : ℕ) : point (j+1) + 2 = 2 * point j := by
  unfold point
  rw [pow_succ]
  ring

lemma point_inc : StrictMono point := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := point_succ j
  have h := point_large j
  omega

def rate (c : ℝ) : ℕ → ℝ
  | 0 => c
  | j+1 => if rate c j ≤ 1 - 1/(point j:ℝ) then
      rate c j / (1 - 1/(point j:ℝ)) else rate c j

def extra (c : ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => if rate c j ≤ 1 - 1/(point j:ℝ) then
      insert (point j) (extra c j) else extra c j

lemma extra_mono (c : ℝ) : Monotone (extra c) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [extra]
  split
  · exact subset_insert _ _
  · exact le_rfl

lemma extra_mem {c : ℝ} {m j : ℕ} (hm : m ∈ extra c j) :
    ∃ i < j, m = point i := by
  induction j with
  | zero => simp [extra] at hm
  | succ j ih =>
    have hle : extra c (j+1) ⊆ insert (point j) (extra c j) := by
      rw [extra]
      split
      · exact Subset.rfl
      · exact subset_insert _ _
    rcases mem_insert.mp (hle hm) with h | h
    · exact ⟨j,Nat.lt_succ_self _,h⟩
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,hi.trans (Nat.lt_succ_self j),e⟩

lemma point_fresh (c : ℝ) (j : ℕ) : point j ∉ extra c j := by
  intro h
  obtain ⟨i,hi,he⟩ := extra_mem h
  exact (point_inc hi).ne he.symm

lemma step_bound {m n h : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n) (he : n+2 = 2*m)
    (hb : 0 ≤ 1-h ∧ 1-h ≤ 2/m) :
    let h' := if h ≤ 1 - 1/m then h/(1 - 1/m) else h
    0 ≤ 1-h' ∧ 1-h' ≤ 2/n := by
  have hm0 : 0 < m := by linarith only [hm]
  have hn0 : 0 < n := by linarith only [hn]
  have hm1 : 0 < m-1 := by linarith only [hm]
  have hm2 : 0 < 1 - 1/m := by
    exact sub_pos.mpr ((div_lt_one hm0).mpr (by linarith only [hm]))
  dsimp only
  split
  next hf =>
    refine ⟨sub_nonneg.mpr ((div_le_one hm2).mpr hf),?_⟩
    have hg : 1 - h/(1-1/m) = ((1-h)*m-1)/(m-1) := by
      rw [show 1 - 1/m = (m-1)/m by field_simp]
      field_simp
      ring
    rw [hg]
    calc
      _ ≤ 1/(m-1) := by
        apply div_le_div_of_nonneg_right _ hm1.le
        linarith only [(le_div_iff₀ hm0).mp hb.2]
      _ ≤ _ := (div_le_div_iff₀ hm1 hn0).mpr (by linarith only [he])
  next hf =>
    refine ⟨hb.1,?_⟩
    calc
      1-h ≤ 1/m := by linarith only [lt_of_not_ge hf]
      _ ≤ _ := (div_le_div_iff₀ hm0 hn0).mpr (by linarith only [he])

lemma rate_bound {c : ℝ} (hc : 1/2 ≤ c ∧ c ≤ 1) (j : ℕ) :
    0 ≤ 1-rate c j ∧ 1-rate c j ≤ 2/(point j:ℝ) := by
  induction j with
  | zero =>
    obtain ⟨h1,h2⟩ := hc
    rw [rate, show point 0 = 4 by norm_num [point]]
    norm_num
    constructor <;> linarith only [h1,h2]
  | succ j ih =>
    have hm : 4 ≤ (point j:ℝ) := by exact_mod_cast point_large j
    have hn : 4 ≤ (point (j+1):ℝ) := by exact_mod_cast point_large (j+1)
    have he : (point (j+1):ℝ)+2 = 2*(point j:ℝ) := by exact_mod_cast point_succ j
    rw [rate]
    exact step_bound hm hn he ih

lemma rate_limit {c : ℝ} (hc : 1/2 ≤ c ∧ c ≤ 1) :
    Tendsto (rate c) atTop (nhds 1) := by
  have ht : Tendsto (fun j => (point j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp point_inc.tendsto_atTop
  have h : Tendsto (fun j => 1 - rate c j) atTop (nhds 0) :=
    squeeze_zero (fun j => (rate_bound hc j).1) (fun j => (rate_bound hc j).2)
      (ht.const_div_atTop 2)
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub h

def chosen (c : ℝ) : Set ℕ := {n | ∃ j, n ∈ extra c j}

lemma chosen_point {c : ℝ} {n : ℕ} (hn : n ∈ chosen c) :
    ∃ i, n = point i := by
  obtain ⟨_,hj⟩ := hn
  obtain ⟨i,_,hi⟩ := extra_mem hj
  exact ⟨i,hi⟩

lemma point_le_power {σ : ℝ} (hs : 0 < σ) (i : ℕ) :
    (point i : ℝ)^(-σ) ≤ ((2:ℝ)^(-σ))^i := by
  have h : (2:ℝ)^i ≤ point i := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
      (show i ≤ i+1 by omega)).trans (Nat.le_add_right _ 2)
  have hs' : ((2:ℝ)^(-σ))^i = ((2:ℝ)^i)^(-σ) := by
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      mul_comm]
  rw [hs']
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hs.le)

lemma point_summable {σ : ℝ} (hs : 0 < σ) :
    Summable (fun i => (point i : ℝ)^(-σ)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (point_le_power hs)
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)))

lemma chosen_summable (c : ℝ) (σ : ℝ) (hs : 0 < σ) :
    Summable (fun n : chosen c => (n.val:ℝ)^(-σ)) := by
  choose i hi using fun n : chosen c => chosen_point n.property
  have hinj : Function.Injective i := by
    intro n m e
    exact Subtype.ext ((hi n).trans ((congrArg point e).trans (hi m).symm))
  apply ((point_summable hs).comp_injective hinj).congr
  intro n
  simp only [Function.comp_apply, ← hi n]

def scale : ℝ := 1 / (1 - (2:ℝ)^(-θ))

lemma theta_pos : 0 < θ := by norm_num [θ]

lemma scale_pos : 0 < scale :=
  div_pos one_pos (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr theta_pos)))

def cost (m : ℕ) : ℝ := 1 + scale * (m:ℝ)^(-θ)

lemma cost_ge (m : ℕ) : 1 ≤ cost m :=
  le_add_of_nonneg_right (mul_nonneg scale_pos.le (by positivity))

lemma cost_le {m : ℕ} (hm : 2 ≤ m) : cost m ≤ scale := by
  have he : scale * (1 - (2:ℝ)^(-θ)) = 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr theta_pos))).ne'
  have hl : (m:ℝ)^(-θ) ≤ (2:ℝ)^(-θ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hm)
      (neg_nonpos.mpr theta_pos.le)
  unfold cost
  linarith only [he, mul_le_mul_of_nonneg_left hl scale_pos.le]

def bound : ℝ := Real.exp (scale * ∑' j, (point j:ℝ)^(-θ))

lemma cost_bound (j : ℕ) : (∏ i ∈ range j, cost (point i)) ≤ bound := by
  calc
    _ ≤ ∏ i ∈ range j, Real.exp (scale * (point i:ℝ)^(-θ)) := by
      refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (cost_ge _)) ?_
      intro i _
      rw [cost, add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (scale * ∑ i ∈ range j, (point i:ℝ)^(-θ)) := by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((point_summable theta_pos).sum_le_tsum _ (fun _ _ => by positivity))
        scale_pos.le)

def Near (P : ℕ → Bool) (c B : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → |total P x - c*x| ≤ B*x^θ

lemma transfer {P Q : ℕ → Bool} {u B : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hp : P m = false) (hq : Q m = true)
    (heq : ∀ n : ℕ, n ≠ m → P n = Q n)
    (hu : 0 ≤ u ∧ u ≤ 1) (hb : 1 ≤ B)
    (h : Near P (u * (1 - 1 / (m:ℝ))) B) :
    Near Q u (cost m * B) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hm']
  have aux (n : ℕ) : ∀ x : ℝ, 0 < x → x < n →
      |total Q x - u*x| ≤ cost m * B*x^θ := by
    induction n with
    | zero =>
      intro x hx hn
      rw [Nat.cast_zero] at hn
      exact (hx.not_ge hn.le).elim
    | succ n ih =>
      intro x hx hn
      rw [Nat.cast_add_one] at hn
      by_cases h1 : x < 1
      · have he : total Q x = 0 := by simp [total, Nat.floor_eq_zero.mpr h1]
        rw [he, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hu.1 hx.le)]
        exact (mul_le_of_le_one_left hx.le hu.2).trans
          ((Real.self_le_rpow_of_le_one hx.le h1.le (by norm_num [θ] : θ ≤ 1)).trans
            (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (cost_ge m) hb)))
      · have hn1 : 1 ≤ (n:ℝ) := by
          have nz : n ≠ 0 := by
            rintro rfl
            simp at hn
            exact h1 hn
          exact_mod_cast (show 1 ≤ n by omega)
        have hxn : x/m < n := by
          rw [div_lt_iff₀ hm0]
          nlinarith only [hn,hm',hn1]
        have hi := ih (x/m) (by positivity) hxn
        have hpow : (x/m)^θ = (m:ℝ)^(-θ) * x^θ := by
          rw [Real.div_rpow hx.le hm0.le,Real.rpow_neg hm0.le,div_eq_mul_inv,mul_comm]
        rw [hpow] at hi
        have fe : total Q x - u * x =
            (total P x - (u * (1 - 1 / (m:ℝ))) * x) + (total Q (x/m) - u * (x/m)) := by
          rw [← total_toggle P Q m hm hp hq heq x]
          ring
        rw [fe]
        calc
          _ ≤ B*x^θ + cost m * B * ((m:ℝ)^(-θ) * x^θ) :=
            (abs_add_le _ _).trans (add_le_add (h x (le_of_not_gt h1)) hi)
          _ ≤ B*x^θ + scale * B * ((m:ℝ)^(-θ) * x^θ) := by
            have hb0 := zero_le_one.trans hb
            gcongr
            exact cost_le hm
          _ = _ := by unfold cost; ring
  intro x hx
  exact aux (⌊x⌋₊+1) x (lt_of_lt_of_le zero_lt_one hx) (by simpa using Nat.lt_floor_add_one x)

lemma rate_range {c : ℝ} (hc : 1/2 ≤ c ∧ c ≤ 1) (j : ℕ) :
    0 ≤ rate c j ∧ rate c j ≤ 1 := by
  obtain ⟨hl,hu⟩ := rate_bound hc j
  have hm : 4 ≤ (point j:ℝ) := by exact_mod_cast point_large j
  have hx : 2/(point j:ℝ) ≤ 1 :=
    (div_le_one (by linarith only [hm])).mpr (by linarith only [hm])
  constructor <;> linarith only [hl,hu,hx]

def stage (z : ℕ → ℕ) (c : ℝ) (j : ℕ) : ℕ → Bool :=
  edited z (↑(extra c j) : Set ℕ)

lemma stage_near {z : ℕ → ℕ} {c B : ℝ}
    (hc : 1/2 ≤ c ∧ c ≤ 1) (hb : 1 ≤ B) (h : Near (deletion z) c B) (j : ℕ) :
    Near (stage z c j) (rate c j) ((∏ i ∈ range j, cost (point i))*B) := by
  induction j with
  | zero =>
    have h0 : stage z c 0 = deletion z := by
      funext n
      simp [stage,edited,extra,deletion]
    rw [h0, rate, range_zero, prod_empty, one_mul]
    exact h
  | succ j ih =>
    have hm : 2 ≤ point j := (show 2 ≤ 4 by decide).trans (point_large j)
    have hb' : 1 ≤ (∏ i ∈ range j, cost (point i))*B :=
      one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun i _ => cost_ge _) hb
    rw [prod_range_succ, mul_comm _ (cost (point j)), mul_assoc]
    by_cases ha : rate c j ≤ 1 - 1/(point j:ℝ)
    · have hadd : extra c (j+1) = insert (point j) (extra c j) := by
        rw [extra, ite_eq_left ha]
      have ep : stage z c j (point j) = false := by
        simp [stage,edited,point_not_prime, point_fresh]
      have eq : stage z c (j+1) (point j) = true := by
        simp [stage,edited,hadd]
      have heq : ∀ n : ℕ, n ≠ point j → stage z c j n = stage z c (j+1) n := by
        intro n hn
        simp [stage,edited,hadd,hn]
      apply transfer hm ep eq heq (rate_range hc _) hb'
      have hm' : (2:ℝ) ≤ point j := by exact_mod_cast hm
      have hne : 1 - 1/(point j:ℝ) ≠ 0 := (sub_pos.mpr
        ((div_lt_one (by linarith only [hm'])).mpr (by linarith only [hm']))).ne'
      rwa [rate, ite_eq_left ha, div_mul_cancel₀ _ hne]
    · have eq : stage z c (j+1) = stage z c j := by
        unfold stage
        rw [extra, ite_eq_right ha]
      rw [eq,rate,ite_eq_right ha]
      intro x hx
      exact (ih x hx).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans hb') (cost_ge _)) (by positivity))

lemma stage_eventually (z : ℕ → ℕ) (c : ℝ) (n : ℕ) :
    ∀ᶠ j in atTop, stage z c j n = edited z (chosen c) n := by
  by_cases h : n ∈ chosen c
  · obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_ge_atTop i] with j hj
    have ha := extra_mono c hj hi
    have hb : n ∈ chosen c := ⟨i,hi⟩
    simp [stage,edited,ha,hb]
  · have hn : ∀ j, n ∉ extra c j := fun j hj => h ⟨j,hj⟩
    exact Eventually.of_forall fun j => by simp [stage,edited,h,hn j]

theorem fixed_count {P : ℕ → Bool} {p : ℕ → ℕ → Bool}
    (he : ∀ n, ∀ᶠ j in atTop, p j n = P n) (m : ℕ) :
    ∀ᶠ j in atTop, count (p j) m = count P m := by
  have hall : ∀ᶠ j in atTop, ∀ i : Fin (m-1), p j (i.val+2) = P (i.val+2) :=
    eventually_all.mpr (fun _ => he _)
  filter_upwards [hall] with j hj
  unfold count
  split
  · rfl
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro f _
    simp only [hj]

theorem fixed_total {P : ℕ → Bool} {p : ℕ → ℕ → Bool}
    (he : ∀ n, ∀ᶠ j in atTop, p j n = P n) (x : ℝ) :
    ∀ᶠ j in atTop, total (p j) x = total P x := by
  have hall : ∀ᶠ j in atTop, ∀ m ∈ Finset.Icc 1 ⌊x⌋₊, count (p j) m = count P m :=
    (eventually_all_finset _).mpr (fun m _ => fixed_count he m)
  filter_upwards [hall] with j hj
  unfold total
  exact Finset.sum_congr rfl (fun m hm => by rw [hj m hm])

lemma chosen_near {z : ℕ → ℕ} {c B : ℝ} (hc : 1/2 ≤ c ∧ c ≤ 1)
    (hb : 1 ≤ B) (h : Near (deletion z) c B) :
    Near (edited z (chosen c)) 1 (bound * B) := by
  intro x hx
  have he := fixed_total (stage_eventually z c) x
  have ht : Tendsto (fun j => total (stage z c j) x) atTop (nhds (total (edited z (chosen c)) x)) :=
    tendsto_const_nhds.congr' (he.mono fun _ hj => hj.symm)
  apply le_of_tendsto (ht.sub ((rate_limit hc).mul (tendsto_const_nhds (x := x)))).abs
  refine Eventually.of_forall fun j => (stage_near hc hb h j x hx).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_bound j) (zero_le_one.trans hb)) (by positivity)

end Normalization

open Normalization in
theorem fix_count (z : ℕ → ℕ) (hz : 1/2 ≤ dens z ∧ dens z ≤ 1)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |total (deletion z) x - dens z * x| ≤ C*x^θ) :
    ∃ (K : Set ℕ) (C : ℝ), 0 < C ∧ (∀ n ∈ K, 2 ≤ n ∧ ¬Nat.Prime n) ∧
      (∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ))) ∧
      (∀ x : ℝ, 1 ≤ x → |total (edited z K) x - x| ≤ C*x^θ) := by
  obtain ⟨C,hC,h⟩ := hC
  have hs : Near (deletion z) (dens z) (C+1) :=
    fun x hx => (h x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  refine ⟨chosen (dens z),bound*(C+1),mul_pos (Real.exp_pos _) (by positivity),?_,
    chosen_summable _,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ := chosen_point hn
    exact ⟨(show 2 ≤ 4 by decide).trans (point_large i), point_not_prime i⟩
  · intro x hx
    simpa only [one_mul] using chosen_near hz (by linarith only [hC]) hs x hx

end BH01
end
