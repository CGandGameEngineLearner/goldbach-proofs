import Conjectures.EdgePublic.FerroCoolingCyclePowerSums.Moments

noncomputable section
namespace Cooling
open Filter Topology Real

theorem vol_pos (l : ℕ) : 0 < (vol l:ℝ) := by rw [vol_cast]; exact pow_pos (side_pos _) _
theorem const_small (a : ℝ) : Tendsto (fun l => a / vol l) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop vol_real

theorem shift_lim {A : ℕ → ℕ} (hA : Tendsto (fun l => (A l:ℝ)/vol l) atTop (𝓝 1))
    (j : ℕ) : Tendsto (fun l => ((A l+j:ℕ):ℝ)/vol l) atTop (𝓝 1) := by
  simpa only [add_zero,Nat.cast_add,add_div] using hA.add (const_small j)

theorem desc_lim {A : ℕ → ℕ} (hA : Tendsto (fun l => (A l:ℝ)/vol l) atTop (𝓝 1))
    (k : ℕ) :
    Tendsto (fun l => ((A l).descFactorial k:ℝ)/(vol l:ℝ)^k) atTop (𝓝 1) := by
  have h0 : Tendsto (fun l => ((A l:ℝ)/vol l)^k) atTop (𝓝 1) := by simpa using hA.pow k
  have h1 : Tendsto (fun l => (((A l+1-k:ℕ):ℝ)/vol l)^k) atTop (𝓝 1) := by
    have hs : Tendsto (fun l => ((A l+1-k:ℕ):ℝ)/vol l) atTop (𝓝 1) := by
      have hlo := (shift_lim hA 1).sub (const_small k)
      rw [sub_zero] at hlo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (shift_lim hA 1) ?_ ?_
      · intro l
        dsimp only
        rw [← sub_div]
        have h : A l+1 ≤ A l+1-k+k := by omega
        have hr : ((A l+1:ℕ):ℝ) ≤ ((A l+1-k:ℕ):ℝ)+k := by exact_mod_cast h
        exact div_le_div_of_nonneg_right (by linarith) (vol_pos _).le
      intro l; dsimp only;gcongr;omega
    simpa using hs.pow k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h0 ?_ ?_
  · intro l
    dsimp only
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.pow_sub_le_descFactorial (A l) k
  intro l
  dsimp only
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow (A l) k

theorem choose_lim {A : ℕ → ℕ} (hA : Tendsto (fun l => (A l:ℝ)/vol l) atTop (𝓝 1))
    (k : ℕ) :
    Tendsto (fun l => ((A l).choose k:ℝ)/(vol l:ℝ)^k) atTop (𝓝 (1/k.factorial)) := by
  refine ((desc_lim hA k).div_const (k.factorial:ℝ)).congr' (Eventually.of_forall fun l => ?_)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have := vol_pos l
  field_simp

def remain (r l : ℕ) := vol l - ((r+1)*(2*D l)+2*D l)

theorem room (r : ℕ) :
    ∀ᶠ l in atTop, remain r l + (r+1)*(2*D l) + 2*D l = vol l := by
  have h := D_small.const_mul ((r+2:ℝ)*2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with l hl
  rw [←mul_div_assoc,div_lt_one (vol_pos l)] at hl
  have he : ((r:ℝ)+1)*(2*(D l:ℝ))+2*(D l:ℝ) < vol l := by linarith
  have hh : (r+1)*(2*D l)+2*D l < vol l := by exact_mod_cast he
  unfold remain;omega

theorem remain_lim (r : ℕ) : Tendsto (fun l => (remain r l:ℝ)/vol l) atTop (𝓝 1) := by
  have h := (D_small.const_mul ((r+2:ℝ)*2))
  rw [mul_zero] at h
  have hh := h.const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [room r] with l hl
  have he : (remain r l:ℝ) + (r+1)*(2*(D l:ℝ)) + 2*D l = vol l := by exact_mod_cast hl
  have := vol_pos l
  field_simp
  linarith

theorem count_lim (r : ℕ) :
    Tendsto (fun l => countH r (vol l)/(vol l:ℝ)^r) atTop (𝓝 (1/r.factorial)) := by
  have h : Tendsto (fun l => (vol l:ℝ)/vol l) atTop (𝓝 1) := by
    simpa only [fun l => div_self (vol_pos l).ne'] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop:Filter ℕ)))
  exact choose_lim (shift_lim h r) r

theorem loss_lim (r : ℕ) : Tendsto (fun l => loss r (vol l) (E l)) atTop (𝓝 0) := by
  have hq := ((err_small r).const_mul 3).add
    (((err_small (r+1)).const_mul 4).add ((err_small (r+2)).const_mul 2))
  have h := (count_lim r).mul hq
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun l => ?_)
  unfold loss
  have := vol_pos l
  field_simp;ring

theorem delta_lim (k : ℕ) : Tendsto (fun l => delta k (D l) (vol l)) atTop (𝓝 0) := by
  have h := ((D_small.const_mul 2).add (const_small k)).const_mul (k:ℝ)
  simpa only [delta,add_div,mul_div_assoc,mul_zero,add_zero] using h

def target (r k : ℕ) := (k.factorial:ℝ)*(r+1).factorial/(k+r+1).factorial

theorem pivot_lim (r k : ℕ) :
    Tendsto (fun l => pivot r (vol l) (remain r l) k (E l)) atTop (𝓝 (target r k)) := by
  have hl := choose_lim (shift_lim (shift_lim (remain_lim r) r) 1) (k+r+1)
  have h := ((((loss_lim r).const_sub 1).const_mul ((r+1:ℕ):ℝ)).mul_const (k.factorial:ℝ)).mul hl
  have h' := h.div (count_lim r) (by positivity)
  have ht : ((r+1:ℕ):ℝ)*(1-0)*k.factorial*(1/(k+r+1).factorial)/(1/r.factorial) = target r k := by
    unfold target
    rw [Nat.factorial_succ r,Nat.cast_mul,sub_zero]
    field_simp
  rw [ht] at h'
  refine h'.congr' (Eventually.of_forall fun l => ?_)
  unfold pivot
  have hv := vol_pos l
  have hh := hist_pos r (vol l)
  simp only [Pi.div_apply]
  rw [show k+r+1=k+1+r by omega,pow_add]
  field_simp

theorem average_lim (r k : ℕ) (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => average r (FSM.tau (l+3)) (β l) k) atTop (𝓝 (target r k)) := by
  have h := ((((delta_lim k).const_sub 1).mul (pivot_lim r 0)).const_sub 1).add (pivot_lim r k)
  have h0 : target r 0 = 1 := by
    simp [target,div_self (by positivity : ((r+1).factorial:ℝ)≠0)]
  rw [h0,sub_zero,one_mul,sub_self,zero_add] at h
  have hle : ∀ᶠ l in atTop,
      pivot r (vol l) (remain r l) k (E l) ≤ average r (FSM.tau (l+3)) (β l) k ∧
      average r (FSM.tau (l+3)) (β l) k ≤
        1-(1-delta k (D l) (vol l))*pivot r (vol l) (remain r l) 0 (E l) +
          pivot r (vol l) (remain r l) k (E l) := by
    filter_upwards [room r,(loss_lim r).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      eventual_flat (r+2) (gho r) β hp har] with l hl he hf
    have hN : Fintype.card (FSM.Tor (l+3)) = vol l := FDD.cardT _
    have hv : 0 < Fintype.card (FSM.Tor (l+3)) := Fintype.card_pos
    rw [← hN] at hl he ⊢
    exact sandwich r _ _ hf (hp l).le hl k he.le hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (pivot_lim r k) h
    (hle.mono fun l hl => hl.1) (hle.mono fun l hl => hl.2)
end Cooling
end

namespace Cooling
theorem avg_final (l r p : ℕ) (b : ℝ) :
    average r (FSM.tau (l+3)) b p =
    (Real.exp (-3*(vol l:ℝ)*b/2)*FSM.totf (FSM.tau (l+3)) (b/2)
      (fun σ => tilt r σ * (∑ x, (Function.minimalPeriod σ x:ℝ)^p)/(vol l:ℝ)^(p+1))) /
    (Real.exp (-3*(vol l:ℝ)*b/2)*FSM.totf (FSM.tau (l+3)) (b/2)
      (tilt r)) := by
  have hc : Fintype.card (FSM.Tor (l+3)) = vol l := FDD.cardT _
  have hv : -(Fintype.card (FSM.Tor (l+3) × Fin 3):ℝ) = -3*(vol l:ℝ) := by
    rw [Fintype.card_prod,hc,Fintype.card_fin];push_cast;ring
  rw [avg_eq,part,wt_tot,wt_tot,hv,hc]
end Cooling

set_option maxHeartbeats 320000 in
theorem Conjectures.EdgePublic.FerroCoolingCyclePowerSums : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

∀ (β : ℕ → ℝ), (∀ l, 0 < β l) →
 (Filter.Tendsto (fun l => (min 1 (β l/R l^2))^(-(11:ℝ)/2)*(Real.log (V l))^8/V l)
 Filter.atTop (nhds 0)) →
∀ q k : ℕ, 1 ≤ q → 2 ≤ k →
 Filter.Tendsto (fun l => bg l (β l)
 (fun σ => weight q σ*(∑ x, (len σ x:ℝ)^(k-1))/(V l:ℝ)^k)/bg l (β l) (weight q))
 Filter.atTop (nhds (((k-1).factorial:ℝ)*q.factorial/(q+k-1).factorial)))) := by

  classical
  intro X E V tip net len wt tot av R gap bg Z weight β hp har q k hq hk
  obtain ⟨r,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
  obtain ⟨p,rfl⟩ : ∃ p, k = p+1 := ⟨k-1,by omega⟩
  have h := Cooling.average_lim r p β hp har
  have h1 : Cooling.target r p =
      ((((p+1)-1).factorial:ℝ)*(r+1).factorial/((r+1)+(p+1)-1).factorial) := by
    unfold Cooling.target
    rw [Nat.add_sub_cancel,show (r+1)+(p+1)-1 = p+r+1 by omega]
  rw [h1] at h
  refine h.congr' (Filter.Eventually.of_forall fun l => ?_)
  have hc : Fintype.card (FSM.Tor (l+3)) = V l := FDD.cardT _
  have hlen : ∀ σ : Equiv.Perm (X l), ∀ x, len σ x = Function.minimalPeriod σ x := by
    intro σ x
    change ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0 = _
    rw [← hc]; exact FSM.period _ _
  have ht : ∀ σ : Equiv.Perm (X l), weight (r+1) σ = Cooling.tilt r σ := by
    intro σ
    unfold weight
    simp only [hlen]
    rfl
  have htf : @weight l (r+1) = Cooling.tilt r := funext ht
  have heq : (fun σ : Equiv.Perm (X l) => weight (r+1) σ * (∑ x, (len σ x:ℝ)^(p+1-1))/(V l:ℝ)^(p+1)) =
      (fun σ : Equiv.Perm (X l) => Cooling.tilt r σ * (∑ x, (Function.minimalPeriod σ x:ℝ)^p)/(V l:ℝ)^(p+1)) := by
    funext σ
    rw [ht,Nat.add_sub_cancel]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by rw [hlen]
  dsimp only
  rw [heq,htf]
  exact Cooling.avg_final l r p (β l)
