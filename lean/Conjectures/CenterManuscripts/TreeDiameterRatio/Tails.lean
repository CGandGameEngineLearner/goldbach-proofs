import Conjectures.CenterManuscripts.TreeDiameterRatio.Normalized
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

structure Critical (ρ : ℝ) : Prop where
  pos : 0 < ρ
  half : ρ < 1/2
  le : ∀ n, value rn n ρ ≤ 1
  tend : Tendsto (fun N => value rn N ρ) atTop (𝓝 1)

theorem critical_exists : ∃ ρ, Critical ρ := by
  obtain ⟨ρ,h1,h2,h3,h4⟩ := critical
  exact ⟨ρ,h1,h2,h3,h4⟩

def Q (ρ : ℝ) := tailMass (mass ρ)
def S (ρ : ℝ) := tailMass (remainder (mass ρ))

theorem mass_nonneg (h : Critical ρ) (i : ℕ) : 0 ≤ mass ρ i :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.pos.le _)

theorem rn_positive (n : ℕ) : 0 < rn (n+1) := by
  have aux (k : ℕ) : ∃ p, order p = k+1 := by
    induction k with
    | zero => exact ⟨leaf,leaf_order⟩
    | succ k ih =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨sprout q leaf,by rw [sprout_order,hq,leaf_order]⟩
  obtain ⟨p,hp⟩ := aux n
  exact hp ▸ rn_pos_of_tree p

theorem mass_pos (h : Critical ρ) (n : ℕ) : 0 < mass ρ (n+1) :=
  mul_pos (by exact_mod_cast rn_positive n) (pow_pos h.pos _)

theorem q_eq (ρ : ℝ) (n : ℕ) : Q ρ n = 1 - value rn (n+1) ρ := by
  rw [Q,tailMass,Pi.sub_apply,cv_ones]
  rfl

theorem q_step (ρ : ℝ) (n : ℕ) : Q ρ (n+1) = Q ρ n - mass ρ (n+1) := by
  rw [q_eq,q_eq,value,sum_range_succ,value,mass]
  ring

theorem q_pos (h : Critical ρ) (n : ℕ) : 0 < Q ρ n := by
  have h1 : 0 ≤ Q ρ (n+1) := by rw [q_eq]; exact sub_nonneg.mpr (h.le _)
  rw [q_step] at h1
  exact (mass_pos h n).trans_le (sub_nonneg.mp h1)

theorem q_zero (ρ : ℝ) : Q ρ 0 = 1 := by simp [q_eq,value,rn_zero]

theorem q_dec (h : Critical ρ) : Antitone (Q ρ) :=
  antitone_nat_of_succ_le fun n => by rw [q_step]; exact sub_le_self _ (mass_nonneg h _)

theorem q_tend (h : Critical ρ) : Tendsto (Q ρ) atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.tend.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,sub_self,← q_eq,Pi.sub_def] using hu

theorem s_zero (ρ : ℝ) : S ρ 0 = 1 := by
  simp [S,tailMass,ones,remainder,cv_zero,mass_zero]

theorem s_step (ρ : ℝ) (n : ℕ) :
    S ρ (n+1) = S ρ n - remainder (mass ρ) (n+1) := by
  simp only [S,tailMass,Pi.sub_apply,cv_ones,ones,sum_range_succ]
  ring

theorem rem_pos (h : Critical ρ) (n : ℕ) : 0 < remainder (mass ρ) (n+1) := by
  have he := congrFun (derivative_remainder ρ) (n+1)
  rw [cv_add,cv_unit] at he
  have hg := cv_nonneg (a := bonus ρ) (fun i =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.pos.le _)) (mass_nonneg h) (n+1)
  apply pos_of_mul_pos_right (a := ((n+1 : ℕ) : ℝ)) _ (by positivity)
  change 0 < derivSeq (mass ρ + mass ρ - cv (mass ρ) (mass ρ)) (n+1)
  change 0 < derivSeq (remainder (mass ρ)) (n+1)
  rw [he,Pi.add_apply,Pi.add_apply]
  linarith [mass_pos h n]

theorem s_dec (h : Critical ρ) : StrictAnti (S ρ) :=
  strictAnti_nat_of_succ_lt fun n => by rw [s_step]; exact sub_lt_self _ (rem_pos h n)

theorem q_square (ρ : ℝ) (n : ℕ) :
    cv (Q ρ) (Q ρ) n = ∑ i ∈ range (n+1), S ρ i := by
  rw [Q,tail_square,cv_ones]
  rfl

theorem s_nonneg (h : Critical ρ) (n : ℕ) : 0 ≤ S ρ n := by
  by_contra! hn
  let A := ∑ i ∈ range n, S ρ i
  obtain ⟨k,hk⟩ := exists_nat_gt (A/(-S ρ n))
  rw [div_lt_iff₀ (by linarith : 0 < -S ρ n)] at hk
  have hu : 0 ≤ ∑ i ∈ range (n+k+1), S ρ i := by
    rw [← q_square]
    exact cv_nonneg (fun i => (q_pos h i).le) (fun i => (q_pos h i).le) _
  rw [Nat.add_assoc,sum_range_add] at hu
  have he : (∑ i ∈ range (k+1), S ρ (n+i)) ≤ (k+1 : ℝ) * S ρ n := by
    simpa using sum_le_sum (s := range (k+1)) (f := fun i => S ρ (n+i))
      (g := fun _ => S ρ n) (fun i _ => (s_dec h).antitone (by omega))
  unfold A at hk
  linarith

theorem s_le (h : Critical ρ) (n : ℕ) : S ρ n ≤ Q ρ n := by
  have e : S ρ = Q ρ - cv (mass ρ) (Q ρ) := by
    rw [S,← tails,cv_sub,cv_unit]
    rfl
  rw [e,Pi.sub_apply]
  exact sub_le_self _ (cv_nonneg (mass_nonneg h) (fun i => (q_pos h i).le) n)

theorem s_tend (h : Critical ρ) : Tendsto (S ρ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (q_tend h)
    (s_nonneg h) (s_le h)

theorem sum_derivative (ρ : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), derivSeq (remainder (mass ρ)) i) =
    (∑ i ∈ range (n+1), S ρ i) - ((n : ℝ)+1)*S ρ n := by
  induction n with
  | zero => simp [derivSeq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (f := S ρ),ih,s_step]
    unfold derivSeq
    push_cast
    ring

theorem sum_cv_le {a b : SeqR} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (N : ℕ) :
    (∑ i ∈ range N, cv a b i) ≤ (∑ i ∈ range N, a i)*(∑ i ∈ range N, b i) := by
  have he (i : ℕ) (hi : i ∈ range N) : cv a b i =
      ∑ j ∈ range N, if j ≤ i then a j*b (i-j) else 0 := by
    rw [← sum_filter]
    have heq : (range N).filter (· ≤ i) = range (i+1) := by
      ext j
      have := mem_range.mp hi
      simp only [mem_filter,mem_range]
      omega
    rw [heq]
    rfl
  rw [sum_congr rfl he,sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,mul_sum]
  apply sum_le_sum_of_injOn (fun i => i-j)
  · intro i hi k hk eq
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    change i-j = k-j at eq
    omega
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.sub_le k j).trans_lt (mem_range.mp (mem_filter.mp hk).1))
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => mul_nonneg (ha _) (hb _)

theorem bonus_bound (h : Critical ρ) (n : ℕ) :
    bonus ρ n ≤ 2*(n:ℝ)^3*(3/4:ℝ)^n := by
  have hh := h.half
  have hr := h.pos
  have hq : ρ ≤ (3/4:ℝ)^2 := by linarith
  have aux (d j : ℕ) (hd : d ≤ n) :
      (↑(if (j+2)*d = n then d*rn d else 0) : ℝ) * ρ^n ≤ (n:ℝ)*(3/4:ℝ)^n := by
    split
    next he =>
      have hz : 2*d ≤ n := he ▸ Nat.mul_le_mul_right d (by omega : 2 ≤ j+2)
      have ha : (rn d : ℝ)*ρ^d ≤ 1 :=
        (coeff_le rn (Nat.lt_succ_self d) hr.le).trans (h.le _)
      have hb : ρ^(n-d) ≤ (3/4:ℝ)^n := by
        refine (pow_le_pow_left₀ hr.le hq (n-d)).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [Nat.cast_mul]
      calc
        _ = (d:ℝ)*((rn d:ℝ)*ρ^d)*ρ^(n-d) := by
          simp only [mul_assoc,← pow_add,Nat.add_sub_of_le hd]
        _ ≤ (n:ℝ)*1*(3/4:ℝ)^n := by gcongr
        _ = _ := by ring
    next => simp; positivity
  unfold bonus extra
  simp only [Nat.cast_sum,sum_mul]
  have hu := sum_le_sum (s := range (n+1)) (fun d hd =>
    sum_le_sum (s := range n) (fun j _ => aux d j (Nat.le_of_lt_succ (mem_range.mp hd))))
  refine hu.trans ?_
  simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  by_cases he : n = 0
  · simp [he]
  have hh' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 ≤ (n:ℝ)^2*(3/4:ℝ)^n := by positivity
  linarith only [mul_le_mul_of_nonneg_right hh' hp]

theorem bonus_summable (h : Critical ρ) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k * bonus ρ n) := by
  have hp := h.pos
  have hs : Summable (fun n : ℕ => (n:ℝ)^(k+3)*(3/4:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num)
  apply Summable.of_nonneg_of_le (fun i => by unfold bonus; positivity) _ (hs.mul_left 2)
  intro n
  refine (mul_le_mul_of_nonneg_left (bonus_bound h n) (by positivity : 0 ≤ (n:ℝ)^k)).trans ?_
  simp only [pow_add]
  exact le_of_eq (by ring)

theorem s_summable (h : Critical ρ) : Summable (S ρ) := by
  have hb : Summable (bonus ρ) := by simpa using bonus_summable h 0
  have ho : Summable unitSeq := by
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    simp only [mem_singleton] at hi
    simp [unitSeq,hi]
  let b := unitSeq + bonus ρ
  have hs : Summable b := ho.add hb
  have hp := h.pos
  have hn (i : ℕ) : 0 ≤ b i := by
    simp only [b,Pi.add_apply,unitSeq,bonus]
    split <;> positivity
  let B := ∑' i, b i
  have hz : 0 ≤ B := tsum_nonneg hn
  have bd (N : ℕ) :
      (∑ i ∈ range N, derivSeq (remainder (mass ρ)) i) ≤ B+B := by
    have hl : ∑ i ∈ range N, cv b (mass ρ) i ≤ B :=
      (sum_cv_le hn (mass_nonneg h) N).trans
        ((mul_le_of_le_one_right (sum_nonneg fun i _ => hn i) (h.le N)).trans
          (hs.sum_le_tsum (range N) (fun i _ => hn i)))
    rw [derivative_remainder]
    simp only [Pi.add_apply,sum_add_distrib]
    exact add_le_add hl hl
  apply summable_of_sum_range_le (s_nonneg h) (c := B+B)
  intro N
  have aux (n : ℕ) (hn : N ≤ n) :
      (∑ i ∈ range N, S ρ i) ≤ B+B + (N : ℝ)*S ρ n := by
    have he := bd (n+1)
    rw [sum_derivative] at he
    have hw : (∑ i ∈ range N, (S ρ i - S ρ n)) ≤
        ∑ i ∈ range (n+1), (S ρ i - S ρ n) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      exact fun i hi _ => sub_nonneg.mpr ((s_dec h).antitone (Nat.le_of_lt_succ (mem_range.mp hi)))
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hw
    linarith
  have ht : Tendsto (fun n => B+B+(N:ℝ)*S ρ n) atTop (𝓝 (B+B)) := by
    simpa using ((s_tend h).const_mul (N:ℝ)).const_add (B+B)
  exact ge_of_tendsto ht ((eventually_ge_atTop N).mono aux)

end
end TreeRatio
