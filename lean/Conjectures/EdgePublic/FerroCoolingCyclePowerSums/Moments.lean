import Conjectures.EdgePublic.FerroCoolingCyclePowerSums.Estimates

/-
Weak compositions count the possible colour classes. Summation of the
interior lower estimate uses a binomial convolution. Applying the same
estimate to the complementary bounded observable controls both endpoints.
-/

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {r : ℕ}

abbrev gho (r : ℕ) : Fin (r+3) := 0
abbrev blu (r : ℕ) : Fin (r+3) := Fin.succ (0:Fin (r+2))
def incl (c : Fin (r+1)) : Fin (r+3) := c.succ.succ
def forgetC (c : Fin (r+3)) : Fin (r+1) :=
  Fin.cases 0 (fun i => Fin.cases 0 id i) c

theorem incl_inj : Injective (incl (r:=r)) := by
  intro c d h
  simpa [incl] using h

theorem forget_incl (c : Fin (r+1)) : forgetC (incl c) = c := by
  simp [incl,forgetC]

theorem incl_forget {c : Fin (r+3)} (hg : c ≠ gho r) (hb : c ≠ blu r) : incl (forgetC c) = c := by
  cases c using Fin.cases
  · exact (hg rfl).elim
  case succ c =>
    cases c using Fin.cases
    · exact (hb rfl).elim
    case succ d => simp [forgetC,incl]

def pad (n : Fin (r+1) → ℕ) : Fin (r+3) → ℕ :=
  Fin.cons 0 (Fin.cons 0 n)

theorem pad_g (n : Fin (r+1) → ℕ) : pad n (gho r) = 0 := rfl
theorem pad_b (n : Fin (r+1) → ℕ) : pad n (blu r) = 0 := by simp [pad,blu]
theorem pad_incl (n : Fin (r+1) → ℕ) (c : Fin (r+1)) : pad n (incl c) = n c := by simp [pad,incl]

theorem pad_total (n : Fin (r+1) → ℕ) : ∑ c, pad n c = ∑ c, n c := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [pad]

theorem pad_cnt (w : X → Fin (r+1)) : cnt (incl ∘ w) = pad (cnt w) := by
  funext c
  cases c using Fin.cases
  · simp [cnt,incl,pad]
  case succ c =>
    cases c using Fin.cases
    · rw [show (Fin.succ (0:Fin (r+2))) = blu r from rfl,pad_b]
      exact (cnt_zero _ _).mpr (fun x h => Fin.succ_ne_zero (w x) (Fin.succ_injective _ h))
    case succ d => simp [cnt,incl,pad]

theorem pad_eq {m n : Fin (r+1) → ℕ} (h : pad m = pad n) : m=n := by
  funext c; rw [←pad_incl m c,h,pad_incl]

theorem pad_recover (w : X → Fin (r+3)) (n : Fin (r+1) → ℕ) (h : cnt w = pad n) (x : X) :
    incl (forgetC (w x)) = w x :=
  incl_forget ((cnt_zero w _).mp (by rw [h,pad_g]) x) ((cnt_zero w _).mp (by rw [h,pad_b]) x)

variable (σ : Perm X) (r) (τ : I → Perm X) (β : ℝ)

theorem plain_eq (n : Fin (r+1) → ℕ) : plain σ (pad n) =
    ∑ _w ∈ univ.filter (fun w : X → Fin (r+1) => w ∘ σ = w ∧ cnt w = n), (1:ℝ) := by
  unfold plain
  refine sum_bij' (fun w _ => forgetC ∘ w) (fun v _ => incl ∘ v) ?_ ?_ ?_ ?_ (by intros;rfl)
  · intro w hw
    obtain ⟨hfix,hn⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,?_,pad_eq ?_⟩
    · rw [Function.comp_assoc,hfix]
    rw [← pad_cnt,show incl ∘ forgetC ∘ w = w from funext (pad_recover _ _ hn),hn]
  · intro v hv
    obtain ⟨hfix,hn⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [Function.comp_assoc,hfix], by rw [pad_cnt,hn]⟩
  · intro w hw
    exact funext (pad_recover _ n (mem_filter.mp hw).2.2)
  intro v _
  exact funext fun x => forget_incl _

def hist (r N : ℕ) := (univ : Finset (Fin (r+1))).piAntidiag N
def countH (r N : ℕ) : ℝ := ((N+r).choose r : ℝ)

theorem hist_card (N : ℕ) : ((hist r N).card:ℝ) = countH r N := by rw [hist,FCT.cardA];rfl

theorem hist_pos (N : ℕ) : 0 < countH r N := by
  unfold countH
  exact_mod_cast Nat.choose_pos (by omega : r ≤ N+r)

theorem mem_hist {N : ℕ} {n : Fin (r+1) → ℕ} : n ∈ hist r N ↔ ∑ c, n c = N := by
  simp [hist,mem_piAntidiag]

def tilt (σ : Perm X) := ∏ x, ((r+1:ℕ):ℝ)^((1:ℝ)/minimalPeriod σ x)

theorem tilt_eq : tilt r σ = ∑ w : X → Fin (r+1), if w ∘ σ = w then (1:ℝ) else 0 := by
  simpa only [tilt,Fintype.card_fin] using (FSM.colorCount (C:=Fin (r+1)) σ)

theorem tilt_ge : 1 ≤ tilt r σ := by
  rw [tilt_eq]
  refine le_trans ?_ (single_le_sum (f:=fun w : X → Fin (r+1) => if w ∘ σ = w then (1:ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (mem_univ (fun _ => 0)))
  exact le_of_eq (ite_eq_left (show (fun _ : X => (0 : Fin (r+1))) ∘ σ = (fun _ => 0) from rfl)).symm

theorem sum_plain :
    (∑ n ∈ hist r (Fintype.card X), plain σ (pad n)) = tilt r σ := by
  rw [tilt_eq]
  simp only [plain_eq,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem (cnt w) ((mem_hist _).mpr (cnt_total w))]
  · simp
  intro n _ hn; simp [Ne.symm hn]

def roots (j : ℕ) : ℝ := ∑ x, if minimalPeriod σ x = j then 1 else 0

theorem sum_rooted (n : Fin (r+1) → ℕ) (j : ℕ) :
    (∑ c, rooted σ (incl c) (pad n) j) = plain σ (pad n) * roots σ j := by
  simp only [rooted,plain,roots,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : cnt w = pad n
  · rw [sum_eq_single (forgetC (w x))]
    · rw [pad_recover _ _ hw]
      by_cases ht : minimalPeriod σ x=j <;> simp [ht,hw]
    · intro c _ hc
      have he : w x ≠ incl c := fun h => hc (by rw [h,forget_incl])
      simp [he]
    simp
  simp [hw]

def part := ∑ σ, wt τ β σ * tilt r σ
def mass (j : ℕ) := ∑ σ, wt τ β σ * (tilt r σ * roots σ j)

theorem part_ge (h : 0 ≤ β) : 1 ≤ part r τ β := by
  unfold part
  exact (wt_sum τ β).symm.le.trans (sum_le_sum fun σ _ =>
    le_mul_of_one_le_right (wt_pos _ h _) (tilt_ge r σ))

theorem sum_trc :
    (∑ n ∈ hist r (Fintype.card X), trc (gho r) τ β (pad n)) = part r τ β := by
  simp only [trc_plain _ _ _ _ (pad_g _)]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => by rw [←mul_sum,sum_plain]

theorem sum_expRoot (j : ℕ) :
    (∑ c, ∑ n ∈ hist r (Fintype.card X), expRoot (incl c) τ β (pad n) j) = mass r τ β j := by
  unfold mass
  have h (σ : Perm X) : (∑ c, ∑ n ∈ hist r (Fintype.card X), rooted σ (incl c) (pad n) j) =
      tilt r σ * roots σ j := by
    rw [sum_comm]
    simp only [sum_rooted,←sum_mul,sum_plain]
  simp only [← h,mul_sum]
  rw [sum_comm (s:=(univ : Finset (Perm X)))]
  exact sum_congr rfl fun c _ => sum_comm
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
variable (r : ℕ) (τ : I → Perm X) (β : ℝ)
variable {d ε : ℕ} {e : ℝ} (hf : Flat (gho r) d e (trc (gho r) τ β))
variable (hβ : 0 ≤ β)

include hf in
theorem part_bound (n : Fin (r+1) → ℕ) (hn : n ∈ hist r (Fintype.card X)) (hd : ∀ c, d ≤ n c) :
    part r τ β / countH r (Fintype.card X) ≤ trc (gho r) τ β (pad n) + e := by
  rw [div_le_iff₀ (hist_pos _ _),mul_comm,← hist_card,← nsmul_eq_mul,
    ← sum_const,← sum_trc]
  refine sum_le_sum fun m hm => hf.shift _ _ ?_ rfl ?_
  · rw [pad_total,pad_total,(mem_hist _).mp hm,(mem_hist _).mp hn]
  intro c h
  cases c using Fin.cases
  · simp [pad] at h
  case succ c =>
    cases c using Fin.cases
    · simp [pad] at h
    case succ c => exact (pad_incl n c).symm ▸ hd c

def loss (N : ℕ) (e : ℝ) := countH r N * ((1+2*((N:ℝ)+1)^2)*e)

include hβ hf in
theorem root_lb (c : Fin (r+1)) (j : ℕ) (hj : 2*d ≤ j) (n : Fin (r+1) → ℕ)
    (hn : n ∈ hist r (Fintype.card X)) (hd : ∀ a, d ≤ n a) (hc : 2*d + j ≤ n c) :
    (1-loss r (Fintype.card X) e)*(part r τ β / countH r (Fintype.card X)) ≤
      expRoot (incl c) τ β (pad n) j := by
  have hi : 2*d ≤ n c-j := by omega
  have he : n c-j+j = pad n (incl c) := by rw [pad_incl];omega
  have hv : pad n (incl c) ≤ Fintype.card X := by
    rw [pad_incl,←(mem_hist _).mp hn]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h := expRoot_err (gho r) (blu r) (incl c) τ β (pad n)
    (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))
    (fun h => (Fin.succ_ne_zero c) (Fin.succ_injective _ h).symm) (pad_g _) (pad_b _)
    hf hi hj he hv
  let z := (1+2*((Fintype.card X:ℝ)+1)^2)*e
  have he' : 0 ≤ e := hf.err
  have h0 : 0 ≤ z := by unfold z;positivity
  have hq := hist_pos r (Fintype.card X)
  have ht := part_bound r τ β hf n hn hd
  have hz : (1-loss r (Fintype.card X) e)*(part r τ β/countH r (Fintype.card X)) =
      part r τ β/countH r (Fintype.card X) - z * part r τ β := by
    unfold loss z
    field_simp
  rw [hz]
  have hs := le_mul_of_one_le_right h0 (part_ge r τ β hβ)
  unfold z at hs
  linarith [(abs_le.mp h).1]

include hβ in
theorem root_nn (c : Fin (r+1)) (n : Fin (r+1) → ℕ) (j : ℕ) :
    0 ≤ expRoot (incl c) τ β (pad n) j := by
  exact sum_nonneg fun σ _ => mul_nonneg (wt_pos τ hβ σ)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one)

include hβ in
theorem mass_nn (j : ℕ) : 0 ≤ mass r τ β j := by
  rw [← sum_expRoot]
  exact sum_nonneg fun c _ => sum_nonneg fun n _ => root_nn _ _ _ hβ c n j

def pushCnt (c : Fin (r+1)) (d j : ℕ) (m : Fin (r+1) → ℕ) :=
  fun a => m a + 2*d + (if a=c then j else 0)

theorem push_mem (c : Fin (r+1)) {M N j : ℕ} (h : M+(r+1)*(2*d)+j=N)
    (m : Fin (r+1) → ℕ) (hm : m ∈ hist r M) : pushCnt r c d j m ∈ hist r N := by
  rw [mem_hist]
  simp only [pushCnt,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,sum_ite_eq',mem_univ,ite_true,(mem_hist _).mp hm]
  exact h

include hβ hf in
theorem mass_lower {M j : ℕ} (hv : M+(r+1)*(2*d)+j = Fintype.card X) (hj : 2*d ≤ j) :
    ((r+1:ℕ):ℝ) * countH r M * ((1-loss r (Fintype.card X) e) *
      (part r τ β/countH r (Fintype.card X))) ≤ mass r τ β j := by
  rw [← sum_expRoot, mul_assoc]
  have he (y : ℝ) : ((r+1:ℕ):ℝ)*y = ∑ _ : Fin (r+1), y := by simp
  rw [he]
  refine sum_le_sum fun c _ => ?_
  rw [← hist_card,←nsmul_eq_mul,←sum_const]
  let p := pushCnt r c d j
  have hinj : Set.InjOn p ↑(hist r M) := by
    intro x _ y _ he
    funext a
    exact Nat.add_right_cancel (Nat.add_right_cancel (congrFun he a))
  have hsub : (hist r M).image p ⊆ hist r (Fintype.card X) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact push_mem r c hv m hm
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => root_nn _ _ _ hβ c n j))
  rw [sum_image hinj]
  refine sum_le_sum fun m hm => root_lb r τ β hf hβ c j hj _ (push_mem r c hv m hm) ?_ ?_
  · intro a; unfold p pushCnt;omega
  simp [p,pushCnt]
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

theorem vand (r N k : ℕ) :
    ∑ s ∈ range (N+1), s.choose k * (N-s+r).choose r =
      (N+r+1).choose (k+r+1) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0+r+1 < k+1+r+1)]
      simp
  | succ N ih =>
    cases k with
    | zero =>
      rw [←sum_range_reflect]
      simp only [Nat.choose_zero_right,one_mul,Nat.add_sub_cancel,zero_add]
      convert Nat.sum_range_add_choose (N+1) r using 1
      exact sum_congr rfl fun s hs => by
        rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hs))]
    | succ k =>
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.choose_zero_succ,
        zero_mul,add_zero,add_mul,sum_add_distrib]
      rw [ih k,ih (k+1)]
      rw [show N+1+r=N+r+1 by omega,show k+1+r=k+r+1 by omega]

theorem vand_real (r N k : ℕ) :
    ∑ s ∈ range (N+1), countH r (N-s)*(s.descFactorial k:ℝ) =
      (k.factorial:ℝ) * (N+r+1).choose (k+r+1) := by
  rw [←vand, Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun s _ => by
    unfold countH;rw [Nat.descFactorial_eq_factorial_mul_choose];push_cast;ring

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (r : ℕ) (τ : I → Perm X) (β : ℝ)

theorem sum_mass_f (f : ℕ → ℝ) :
    (∑ j ∈ range (Fintype.card X+1), mass r τ β j * f j) =
    ∑ σ, wt τ β σ * (tilt r σ * ∑ x, f (minimalPeriod σ x)) := by
  simp only [mass,roots,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx : minimalPeriod σ x ∈ range (Fintype.card X+1) :=
    mem_range.mpr (Nat.lt_succ_of_le minimalPeriod_le_card)
  rw [sum_eq_single_of_mem _ hx]
  · simp [mul_assoc]
  intro j _ hj; simp [Ne.symm hj]

theorem sum_mass :
    (∑ j ∈ range (Fintype.card X+1), mass r τ β j) = Fintype.card X * part r τ β := by
  have h := sum_mass_f r τ β (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at h
  rw [h,part,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def average (k : ℕ) := (∑ j ∈ range (Fintype.card X+1), mass r τ β j*(j:ℝ)^k) /
  ((Fintype.card X:ℝ)^(k+1)*part r τ β)

theorem avg_eq (k : ℕ) :
    average r τ β k =
    (∑ σ, wt τ β σ * (tilt r σ * (∑ x, (minimalPeriod σ x:ℝ)^k)/(Fintype.card X:ℝ)^(k+1))) /
      part r τ β := by
  unfold average
  rw [sum_mass_f]
  simp only [← mul_div_assoc,← sum_div,div_div]

end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

def pivot (r N M k : ℕ) (e : ℝ) :=
  (((r+1:ℕ):ℝ)*(1-loss r N e) * k.factorial * (M+r+1).choose (k+r+1)) /
    (countH r N * (N:ℝ)^(k+1))
def delta (k d N : ℕ) := (k:ℝ)*((2*d+k)/N)
def coef0 (r N : ℕ) (e Z : ℝ) := ((r+1:ℕ):ℝ)*(1-loss r N e)*(Z/countH r N)

theorem pivot_eq (r N M k : ℕ) (e Z : ℝ) (hN : 0 < N) (hZ : 0 < Z) :
    pivot r N M k e * ((N:ℝ)*Z) =
    ∑ s ∈ range (M+1), (coef0 r N e Z * countH r (M-s)) * ((s.descFactorial k:ℝ)/(N:ℝ)^k) := by
  have he : ∀ s, (coef0 r N e Z * countH r (M-s)) * ((s.descFactorial k:ℝ)/(N:ℝ)^k) =
      (coef0 r N e Z/(N:ℝ)^k) * (countH r (M-s)*(s.descFactorial k:ℝ)) := by
    intro s;ring
  rw [sum_congr rfl fun s _ => he s,←mul_sum,vand_real]
  unfold pivot coef0
  have := hist_pos r N
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  field_simp;ring

theorem pow_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ) :
    b^k - a^k ≤ k * (b-a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))
    have hx := mul_le_mul_of_nonneg_right (pow_le_one₀ ha (hab.trans hb) (n:=k)) (sub_nonneg.mpr hab)
    linarith

theorem desc_cmp (s k d N : ℕ) (hj : s+2*d ≤ N) (hN : 0 < N) :
    (s.descFactorial k:ℝ)/(N:ℝ)^k ≤ (((s+2*d:ℕ):ℝ)/N)^k ∧
      (((s+2*d:ℕ):ℝ)/N)^k ≤ (s.descFactorial k:ℝ)/(N:ℝ)^k + delta k d N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  constructor
  · rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.descFactorial_le_pow s k).trans (Nat.pow_le_pow_left (by omega : s ≤ s+2*d) _)
  have hx : (((s+2*d:ℕ):ℝ)/N) ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
  have ha : (((s+1-k:ℕ):ℝ)/N)^k ≤ (s.descFactorial k:ℝ)/(N:ℝ)^k := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.pow_sub_le_descFactorial s k
  by_cases hk : k=0
  · simp [hk,delta]
  have he : ((s+1-k:ℕ):ℝ)/N ≤ ((s+2*d:ℕ):ℝ)/N := by gcongr; omega
  have hb := pow_diff (by positivity) he hx k
  have hz : ((s+2*d:ℕ):ℝ)/N - ((s+1-k:ℕ):ℝ)/N ≤ (2*(d:ℝ)+k)/N := by
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show s+2*d ≤ 2*d+k+(s+1-k) by omega)
  unfold delta
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) k)]

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (r : ℕ) (τ : I → Perm X) (β : ℝ)
variable {d M N : ℕ} {e : ℝ}
variable (hf : Flat (gho r) d e (trc (gho r) τ β)) (hβ : 0 ≤ β)
variable (hM : M+(r+1)*(2*d)+2*d=Fintype.card X)

include hf hβ hM in
theorem mark_sum (f p : ℕ → ℝ) (h0 : ∀ j ≤ Fintype.card X, 0 ≤ f j)
    (he : loss r (Fintype.card X) e ≤ 1) (hc : ∀ s ≤ M, p s ≤ f (s+2*d)) :
    (∑ s ∈ range (M+1), (coef0 r (Fintype.card X) e (part r τ β) * countH r (M-s)) * p s) ≤
      ∑ j ∈ range (Fintype.card X+1), mass r τ β j * f j := by
  let S := (range (M+1)).image (fun s => s+2*d)
  have hs : S ⊆ range (Fintype.card X+1) := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hs ⊢
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ =>
    mul_nonneg (mass_nn _ _ _ hβ _) (h0 j (Nat.le_of_lt_succ (mem_range.mp hj)))))
  unfold S
  rw [sum_image (by intro x _ y _ h;exact Nat.add_right_cancel h)]
  refine sum_le_sum fun s hs => ?_
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  have hp := part_ge r τ β hβ
  have hh := hist_pos r (Fintype.card X)
  have h1 : 0 ≤ coef0 r (Fintype.card X) e (part r τ β) := by
    unfold coef0
    have := sub_nonneg.mpr he
    have : 0 ≤ part r τ β := by linarith
    positivity
  have hm : M-s+(r+1)*(2*d)+(s+2*d) = Fintype.card X := by omega
  have h2 := mass_lower r τ β hf hβ hm (by omega)
  have h3 : coef0 r (Fintype.card X) e (part r τ β) * countH r (M-s) ≤ mass r τ β (s+2*d) := by
    unfold coef0
    convert h2 using 1
    ring
  exact (mul_le_mul_of_nonneg_left (hc _ hs') (mul_nonneg h1 (hist_pos _ _).le)).trans
    (mul_le_mul_of_nonneg_right h3 (h0 _ (by omega)))

theorem avg_scale (k : ℕ) (hN : 0 < Fintype.card X) (hZ : 0 < part r τ β) :
    average r τ β k * ((Fintype.card X:ℝ)*part r τ β) =
      ∑ j ∈ range (Fintype.card X+1), mass r τ β j * ((j:ℝ)/Fintype.card X)^k := by
  unfold average
  simp only [div_pow,← mul_div_assoc,←sum_div,pow_succ]
  have hn : (0:ℝ)<Fintype.card X := by exact_mod_cast hN
  field_simp

include hf hβ hM in
theorem sandwich (k : ℕ) (he : loss r (Fintype.card X) e ≤ 1) (hn : 0 < Fintype.card X) :
    pivot r (Fintype.card X) M k e ≤ average r τ β k ∧
    average r τ β k ≤ 1 - (1-delta k d (Fintype.card X))*pivot r (Fintype.card X) M 0 e +
      pivot r (Fintype.card X) M k e := by
  let v := Fintype.card X
  let P := part r τ β
  let f := fun j : ℕ => ((j:ℝ)/v)^k
  let p := fun s : ℕ => (s.descFactorial k:ℝ)/(v:ℝ)^k
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one (part_ge _ _ _ hβ)
  have hv : (0:ℝ)<v := by exact_mod_cast hn
  have hq : 0 < (v:ℝ)*P := mul_pos hv hp
  constructor
  · refine le_of_mul_le_mul_right ?_ hq
    rw [pivot_eq _ _ _ _ _ _ hn hp,avg_scale _ _ _ _ hn hp]
    exact mark_sum r τ β hf hβ hM f p (fun _ _ => by unfold f; positivity) he
      (fun s hs => (desc_cmp s k d v (by unfold v;omega) hn).1)
  refine le_of_mul_le_mul_right ?_ hq
  have h0 : ∀ j ≤ v, 0 ≤ 1 - f j := by
    intro j hj
    exact sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hv).mpr (by exact_mod_cast hj)))
  let a := 1-delta k d v
  have hi := mark_sum r τ β hf hβ hM (fun j => 1-f j) (fun s => a-p s) h0 he
    (fun s hs => by
      unfold a p f
      linarith [(desc_cmp s k d v (by unfold v;omega) hn).2])
  have hsum : pivot r v M 0 e * (v*P) =
      ∑ s ∈ range (M+1), coef0 r v e P * countH r (M-s) := by
    simpa using (pivot_eq r v M 0 e P hn hp)
  have ht := pivot_eq r v M k e P hn hp
  have h2 := avg_scale r τ β k hn hp
  change average r τ β k * (v * P) = ∑ j ∈ range (v+1), mass r τ β j*f j at h2
  simp only [mul_sub,mul_one,sum_sub_distrib,←sum_mul,sum_mass] at hi
  change (∑ s ∈ range (M+1), coef0 r v e P * countH r (M-s)) * a -
      (∑ s ∈ range (M+1), coef0 r v e P * countH r (M-s)*p s) ≤
      v*P - ∑ j ∈ range (v+1),mass r τ β j*f j at hi
  rw [←hsum,←ht,←h2] at hi
  change average r τ β k * (v*P) ≤ (1 - a*pivot r v M 0 e + pivot r v M k e)*(v*P)
  linarith
end Cooling
end
