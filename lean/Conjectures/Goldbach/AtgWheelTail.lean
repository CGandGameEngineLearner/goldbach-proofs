import Mathlib
open Finset MeasureTheory
noncomputable section
namespace WT

def A (n : ℕ) := (Icc 3 (n-3)).filter (fun x => Nat.Coprime x 30)
def B (n : ℕ) := (A n).filter (fun x => n-x ∈ A n)
def R (r : ℕ) := (range 30).filter (fun x => Nat.Coprime x 30 ∧ Nat.Coprime (r+30-x) 30)
lemma cp (x : ℕ) : Nat.Coprime x 30 ↔ Nat.Coprime (x % 30) 30 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm x, Nat.gcd_rec 30 x]
lemma counts (n : ℕ) (hn : 40003 ≤ n) (he : Even n) :
    (A n).card ≤ (n/30+1)*8 ∧ (n/30-2)*3 ≤ (B n).card := by
  have tab : ∀ r : Fin 30, r.val % 2 = 0 → 3 ≤ (R r.val).card := by decide +kernel
  have hR : 3 ≤ (R (n % 30)).card := by
    apply tab ⟨n % 30, by omega⟩
    obtain ⟨k,hk⟩ := he
    change n % 30 % 2 = 0
    omega
  let U := (range 30).filter (fun x => Nat.Coprime x 30)
  have hu : U.card = 8 := by decide +revert
  constructor
  · calc
      _ ≤ ((range (n/30+1)) ×ˢ U).card := by
        apply card_le_card_of_injOn (fun x => (x/30,x % 30))
        · intro x hx
          change x ∈ A n at hx
          change (x/30,x % 30) ∈ (range (n/30+1)) ×ˢ U
          simp only [A,mem_filter,mem_Icc] at hx
          simp only [mem_product,mem_range,U,mem_filter]
          exact ⟨by omega,by omega,(cp x).mp hx.2⟩
        · intro x _ y _ h
          simp only [Prod.mk.injEq] at h
          omega
      _ = _ := by rw [card_product,card_range,hu]
  · calc
      _ ≤ ((range (n/30-2)) ×ˢ R (n % 30)).card := by
        rw [card_product,card_range]; exact Nat.mul_le_mul_left _ hR
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun p : ℕ × ℕ => 30*(p.1+1)+p.2)
        · rintro ⟨q,x⟩ hp
          change (q,x) ∈ (range (n/30-2)) ×ˢ R (n % 30) at hp
          change 30*(q+1)+x ∈ B n
          simp only [mem_product,mem_range,R,mem_filter] at hp
          simp only [B,A,mem_filter,mem_Icc]
          refine ⟨⟨⟨by omega,by omega⟩,?_⟩,⟨by omega,by omega⟩,?_⟩
          · rw [cp,show (30*(q+1)+x) % 30 = x by omega]; exact hp.2.2.1
          · rw [cp,show (n-(30*(q+1)+x)) % 30 = (n % 30+30-x) % 30 by omega]
            exact (cp _).mp hp.2.2.2
        · rintro ⟨q,x⟩ hp ⟨s,y⟩ hs h
          change (q,x) ∈ (range (n/30-2)) ×ˢ R (n % 30) at hp
          change (s,y) ∈ (range (n/30-2)) ×ˢ R (n % 30) at hs
          simp only [mem_product,mem_range,R,mem_filter] at hp hs
          dsimp only at h
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def K (n x y : ℕ) (t : ℝ) := (225/16:ℝ)*Real.cos ((2*Real.pi*(x+(y:ℝ)-n))*t)
lemma orth (n x y : ℕ) (he : Even n) (hx : x ∈ A n) (hy : y ∈ A n) :
    (∫ t in (0:ℝ)..1/4, K n x y t) = if y = n-x then 225/64 else 0 := by
  have odd (z : ℕ) (hz : z ∈ A n) : z % 2 = 1 := by
    have h := (cp z).mp (mem_filter.mp hz).2
    have tab : ∀ i : Fin 30, Nat.Coprime i.val 30 → i.val % 2 = 1 := by decide
    have ht : z % 30 % 2 = 1 := tab ⟨z % 30,by omega⟩ h
    omega
  have ox := odd x hx
  have oy := odd y hy
  obtain ⟨k,hk⟩ := he
  have hxx := mem_Icc.mp (mem_filter.mp hx).1
  let m : ℤ := (x:ℤ)/2 + (y:ℤ)/2 + 1 - k
  have hm : (x:ℤ)+y-n = 2*m := by unfold m; omega
  have hr : (x:ℝ)+y-n = 2*(m:ℝ) := by exact_mod_cast hm
  unfold K
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · have hz : (x:ℝ)+y-n = 0 := by exact_mod_cast (show (x:ℤ)+y-n = 0 by omega)
    norm_num [hz]
  · let a : ℝ := 2*Real.pi*(x+(y:ℝ)-n)
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by exact_mod_cast (show (x:ℤ)+y-n ≠ 0 by omega))
    have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) (1/4)) :
        HasDerivAt (fun u => Real.sin (a*u)/a) (Real.cos (a*t)) t := by
      simpa [ha] using (((hasDerivAt_id' t).const_mul a).sin.div_const a)
    have hc : Continuous (fun t => Real.cos (a*t)) := by fun_prop
    change 225/16 * (∫ t in (0:ℝ)..1/4, Real.cos (a*t)) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    rw [show a*(1/4) = (m:ℝ)*Real.pi by unfold a; rw [hr]; ring, Real.sin_int_mul_pi]
    simp

def F (n : ℕ) (t : ℝ) := ∑ x ∈ A n, ∑ y ∈ A n, K n x y t
lemma full (n : ℕ) (he : Even n) : (∫ t in (0:ℝ)..1/4, F n t) = (B n).card * (225/64:ℝ) := by
  have hc (x y : ℕ) : Continuous (K n x y) := by unfold K; fun_prop
  unfold F B
  rw [intervalIntegral.integral_finsetSum (fun x _ => (continuous_finsetSum (A n) (fun y _ => hc x y)).intervalIntegrable _ _), ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x hx
  rw [intervalIntegral.integral_finsetSum (fun y _ => (hc x y).intervalIntegrable _ _)]
  calc
    _ = ∑ y ∈ A n, if y = n-x then (225/64:ℝ) else 0 := sum_congr rfl (fun y hy => orth n x y he hx hy)
    _ = _ := by simp

end WT
open WT
theorem Conjectures.Goldbach.AtgWheelTail : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  exact Ev fun n => (18/100:ℝ) * n ≤ arc n model model) := by
  classical
  refine ⟨40003,le_rfl,?_⟩
  intro n hn he
  let r : ℝ := 1/(6*(n:ℝ))
  let P (x : ℕ) (t : ℝ) := Complex.exp (2*Real.pi*Complex.I*x*t)
  have hw (t : ℝ) : (∑ x ∈ Icc 3 (n-3), ((if Nat.Coprime x 30 then 15/4 else 0 : ℝ):ℂ)*P x t) =
      ∑ x ∈ A n, (15/4:ℂ)*P x t := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp
  suffices h : (18/100:ℝ)*n ≤ ∫ t in r..1/4, F n t by
    refine h.trans_eq (intervalIntegral.integral_congr ?_)
    intro t _
    change F n t = ((∑ x ∈ Icc 3 (n-3), ((if Nat.Coprime x 30 then 15/4 else 0 : ℝ):ℂ)*P x t) * (∑ x ∈ Icc 3 (n-3), ((if Nat.Coprime x 30 then 15/4 else 0 : ℝ):ℂ)*P x t) * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
    rw [hw, sum_mul_sum,sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro y _
    let u : ℝ := 2*Real.pi*(x+(y:ℝ)-n)*t
    have eq : (15/4:ℂ)*P x t*(15/4*P y t)*Complex.exp (-2*Real.pi*Complex.I*n*t) =
        ((225/16:ℝ):ℂ)*Complex.exp ((u:ℂ)*Complex.I) := by
      unfold P u
      rw [show ∀ a b c : ℂ, 15/4*a*(15/4*b)*c = 225/16*(a*b*c) by intros; ring, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      congr 2 <;> ring
    rw [eq,Complex.re_ofReal_mul]
    simp [K,Complex.exp_re,u]
  obtain ⟨ha,hb⟩ := counts n hn he
  have hA : 30*((A n).card:ℝ) ≤ 8*(n:ℝ)+240 := by exact_mod_cast (show 30*(A n).card ≤ 8*n+240 by omega)
  have hB : (n:ℝ) ≤ 10*((B n).card:ℝ)+90 := by exact_mod_cast (show n ≤ 10*(B n).card+90 by omega)
  have hn' : (40003:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hc : Continuous (F n) := by unfold F K; fun_prop
  have bound (t : ℝ) : F n t ≤ ((n:ℝ)+30)^2 := by
    calc
      _ ≤ ∑ _x ∈ A n, ∑ _y ∈ A n, (225/16:ℝ) := by
        apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
        unfold K; linarith [Real.cos_le_one (2*Real.pi*(x+(y:ℝ)-n)*t)]
      _ = ((A n).card * (15/4:ℝ))^2 := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have ho : (∫ t in (0:ℝ)..r, F n t) ≤ (n:ℝ)/6+11 := by
    calc
      _ ≤ ∫ _t in (0:ℝ)..r, ((n:ℝ)+30)^2 := intervalIntegral.integral_mono_on (by unfold r; positivity) (hc.intervalIntegrable _ _) intervalIntegrable_const (fun t _ => bound t)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        unfold r
        field_simp
        nlinarith
  have ht := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r (1/4))
  rw [full n he] at ht
  linarith
