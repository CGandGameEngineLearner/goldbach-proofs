import Conjectures.TriangleLogSaving.Gi02.PriorSpace
import Conjectures.TriangleLogSaving.Dc04.AP

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses the progression discrepancy bound from our DC04.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace FArc

open scoped Topology

open DR AreaH
variable {n H T : ℕ} {a : ℝ}

def pulse (H x : ℕ) : ℝ := if H ∣ x then H * wt (x/H) else 0
def cap (m H : ℕ) := (m+H-1)/H

theorem below {m k : ℕ} (h : 0 < H) : k < cap m H ↔ H*k < m := by
  rw [cap, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le h, Nat.succ_mul,Nat.mul_comm k]
  omega

theorem cover (h : 0 < H) (m : ℕ) :
    m ≤ H*cap m H ∧ H*cap m H ≤ m+H := by
  refine ⟨le_of_not_gt (fun hf => (lt_irrefl _) ((below h).mpr hf)),?_⟩
  exact (Nat.mul_div_le (m+H-1) H).trans (by omega)

theorem big.scale (g : big T n) : Scale T n := by
  have h := g.1
  exact ⟨h,le_trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
    (by decide : 10000 ≤ 1000000)) g.2.2.2,g.2.1⟩

private theorem raiseCap {k m q : ℕ} (hk : 0 < T) (h : k ≤ m) (h' : T^m ≤ q) :
    T^k ≤ q := (Nat.pow_le_pow_right hk h).trans h'

theorem roomCap (g : big T n) (h : Room T n H) :
    Scale T (cap n H) ∧ H*cap n H ≤ 2*n ∧ H ≤ n := by
  have hp := h.pos
  have hu : cap n H ≤ n := le_of_not_gt (fun hf => by
    have hh := (below hp).mp hf
    exact (Nat.le_mul_of_pos_left n hp).not_gt hh)
  have hs : T^12000 * H ≤ n := by exact_mod_cast h.room
  have h1 : T^12000 ≤ cap n H := by
    by_contra! hf
    rw [Nat.mul_comm] at hs
    exact hf.not_ge (le_of_mul_le_mul_left (hs.trans (cover hp n).1) hp)
  have hl : H ≤ n := (Nat.le_mul_of_pos_left H (pow_pos g.scale.pos _)).trans hs
  have ht := g.scale.big
  have h2 : T^10000 ≤ cap n H :=
    raiseCap g.scale.pos (by decide : 10000 ≤ 12000) h1
  have h3 : (0:ℝ) < cap n H := by
    exact_mod_cast (pow_pos g.scale.pos _).trans_le h2
  exact ⟨⟨ht,by exact_mod_cast h2,(log_le_log h3 (by exact_mod_cast hu)).trans g.2.1⟩,
    (cover hp n).2.trans (by omega),hl⟩

private theorem liftResid {b j : ℕ} (hb : 1 ≤ b) (hc : H.Coprime b) :
    ∃ r : ℕ, (r.Coprime b ↔ j.Coprime b) ∧ ∀ x : ℕ, x ≡ r [MOD b] ↔ H*x ≡ j [MOD b] := by
  obtain ⟨v,hv⟩ : ∃ v, H*v ≡ 1 [MOD b] := by
    by_cases h : 1 < b
    · obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h
      exact ⟨v,hv.trans (Nat.mod_eq_of_lt h).symm⟩
    · exact ⟨1,by simp [Nat.ModEq,show b=1 by omega,Nat.mod_one]⟩
  have hh : H*(v*j) ≡ j [MOD b] := by simpa only [mul_assoc,one_mul] using hv.mul_right j
  refine ⟨v*j,?_,fun x => ⟨fun h => (h.mul_left H).trans hh,
    fun h => Nat.ModEq.cancel_left_of_coprime hc.symm (h.trans hh.symm)⟩⟩
  have he : (H*(v*j)).Coprime b ↔ j.Coprime b := by
    unfold Nat.Coprime
    rw [hh.gcd_eq]
  rw [Nat.coprime_mul_iff_left, and_iff_right hc] at he
  exact he

private theorem residue {m b j : ℕ} (g : big T n) (h : Room T n H)
    (ap : ∀ X, Scale T X → AP T X) (hm : m ≤ n)
    (hb : 1 ≤ b) (ht : b ≤ T^400) :
    |(∑ x ∈ (range m).filter (fun x => x % b = j % b), pulse H x) -
       (if j.Coprime b then (m:ℝ)/b.totient else 0)| * (T:ℝ)^4000 ≤ 3*n := by
  obtain ⟨r,hr,hj⟩ := liftResid (j := j) hb (h.cop b hb ht)
  have he : (∑ x ∈ (range m).filter (fun x => x % b = j % b), pulse H x) =
      (H:ℝ) * ∑ x ∈ (Ico 0 (cap m H)).filter (fun x => x % b = r % b), wt x := by
    rw [mul_sum, ← range_eq_Ico]
    symm
    refine sum_of_injOn (fun x => H*x) (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left h.pos e) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr ((below h.pos).mp (mem_range.mp hx)), (hj x).mp he⟩
    · intro x hx hn
      unfold pulse
      refine ite_eq_right ?_
      rintro ⟨x,rfl⟩
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact hn ⟨x,mem_filter.mpr ⟨mem_range.mpr ((below h.pos).mpr (mem_range.mp hx)),(hj x).mpr he⟩,rfl⟩
    · intro x _
      rw [pulse,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ h.pos]
  obtain ⟨hs,hrm,_⟩ := roomCap g h
  have hmn : cap m H ≤ cap n H := Nat.div_le_div_right (by omega)
  have hd := ap _ hs b r 0 (cap m H) hb ht (Nat.zero_le _) hmn
  rw [Nat.sub_zero,if_congr hr rfl rfl] at hd
  have hh : (H:ℝ)*cap n H ≤ 2*n := by exact_mod_cast hrm
  have hi : |(H:ℝ)*(if j.Coprime b then (cap m H:ℝ)/b.totient else 0) -
       (if j.Coprime b then (m:ℝ)/b.totient else 0)| ≤ H := by
    split
    · obtain ⟨hu,hv⟩ := cover h.pos m
      have hp : (1:ℝ) ≤ b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
      rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<b.totient)]
      apply (div_le_self (abs_nonneg _) hp).trans
      rw [abs_le]
      constructor <;> linarith [show (m:ℝ) ≤ H*cap m H by exact_mod_cast hu,
        show (H:ℝ)*cap m H ≤ m+H by exact_mod_cast hv]
    · simp
  have hjj : (H:ℝ)*(T:ℝ)^4000 ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.scale.one (by decide : 4000 ≤ 12000))
      (Nat.cast_nonneg _)).trans h.room
  rw [he]
  have hq := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) H)
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sub_le _
    ((H:ℝ)*(if j.Coprime b then (cap m H:ℝ)/b.totient else 0)) _) (by positivity)) ?_
  rw [add_mul,← mul_sub,abs_mul, Nat.abs_cast]
  linarith only [hq,hh,hjj,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (T:ℝ)^4000)]


theorem localSum {m b j : ℕ} (g : big T n) (h : Room T n H) (h1 : Room T n 1)
    (ap : ∀ X, Scale T X → AP T X) (hm : m ≤ n)
    (hb : 1 ≤ b) (ht : b ≤ T^400) (hj : j < b) :
    |∑ x ∈ (range m).filter (fun x => x % b = j), (pulse H x - pulse 1 x)| *
      (T:ℝ)^3000 ≤ n := by
  have ha := residue (j := j) g h ap hm hb ht
  have hc := residue (j := j) g h1 ap hm hb ht
  rw [Nat.mod_eq_of_lt hj] at ha hc
  rw [sum_sub_distrib]
  have ht1 := g.scale.huge
  have hm' : (T:ℝ)^3000 * 6 ≤ (T:ℝ)^4000 := by
    rw [show (4000:ℕ) = 3000 + 1000 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left ((show 6 ≤ (T:ℝ) by linarith).trans
      (le_self_pow₀ g.scale.one (by decide : 1000 ≠ 0))) (by positivity)
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<6)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm' (abs_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _
    (if j.Coprime b then (m:ℝ)/b.totient else 0) _) (by positivity)).trans ?_
  rw [add_mul,abs_sub_comm (if j.Coprime b then (m:ℝ)/b.totient else 0)]
  linarith only [ha,hc]

end FArc
