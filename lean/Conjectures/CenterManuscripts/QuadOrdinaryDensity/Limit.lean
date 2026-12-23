import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Shift

/- Apache-2.0. A multiplicative moment bounds the mass of long chains. -/
namespace OrdinaryQ
open Finset Filter Topology
noncomputable section

def pot (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + 1/(p:ℝ))

theorem pot_one (S : Finset ℕ) : 1 ≤ pot S :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

theorem pot_bound {S : Finset ℕ} {Y : ℕ}
    (h : ∀ q ∈ S, q.Prime ∧ 2 < q ∧ q ≤ Y) : pot S ^ 2 ≤ (Y:ℝ)+1 := by
  induction S using Finset.induction_on_max generalizing Y with
  | empty => simp [pot]
  | insert p S hmax ih =>
    obtain ⟨hp,h2,hy⟩ := h p (mem_insert_self ..)
    have ha : ∀ q ∈ S, q.Prime ∧ 2 < q ∧ q ≤ p-2 := by
      intro q hq
      obtain ⟨hq',ho,_⟩ := h q (mem_insert_of_mem hq)
      have hlt := hmax q hq
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := hq'.odd_of_ne_two (by omega)
      exact ⟨hq',ho,by omega⟩
    have hs := ih ha
    rw [Nat.cast_sub (by omega : 2 ≤ p)] at hs
    have hn : p ∉ S := fun e => lt_irrefl p (hmax p e)
    have he : pot (insert p S) = (1+1/(p:ℝ))*pot S := prod_insert hn
    rw [he, mul_pow]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
    have hpr : (2:ℝ) < p := by exact_mod_cast h2
    have hpr' : (p:ℝ) ≤ Y := by exact_mod_cast hy
    refine le_trans ?_ (show (p:ℝ)+1 ≤ (Y:ℝ)+1 by linarith)
    push_cast
    field_simp
    nlinarith

theorem gap_step {p : ℕ} {w L : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hL : 0 ≤ L) :
    (w-w/p)*L + (w/p-w/p/p)*(2*L) ≤ w*((1+1/(p:ℝ))*L) := by
  have h : 0 ≤ 2*(w/p/p)*L := by positivity
  linarith only [show (w-w/p)*L + (w/p-w/p/p)*(2*L) =
    w*((1+1/(p:ℝ))*L) - 2*(w/p/p)*L by ring, h]

def contains (B : ℕ) (F S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ∉ F → p ≤ 6*B.divisors.card*2^k+1 → p ∈ S

theorem gap_bound (s t : Sample) (S : Finset ℕ) {B : ℕ} {F : Finset ℕ} {E : Event}
    {w : ℝ} (k : ℕ) (h : State B F E w) (hc : contains B F S k) :
    mass s (good B E) - mass t (good B E) ≤ w * (pot S / 2^k) := by
  induction S using Finset.eraseInduction generalizing B F E w k with
  | _ S ih =>
    have hw := h.2.1.nonneg
    have hS := pot_one S
    cases k with
    | zero =>
      have he : mass s (good B E) ≤ w := by
        rw [← h.2.1.value s]
        exact mass_mono s (fun _ _ e => e.1)
      rw [pow_zero,div_one]
      exact (sub_le_self _ (mass_nonneg _ _)).trans (he.trans (le_mul_of_one_le_right hw hS))
    | succ k =>
      by_cases hh : ∃ p, Active B F p
      · obtain ⟨p,ha⟩ := hh
        have hb := cover_bound h.1 ha.1 ha.2.1 ha.2.2.2.2
        have hm : p ∈ S := hc p ha.1 ha.2.1 ha.2.2.2.1
          (hb.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _))
        have hno : contains B (insert p F) (S.erase p) (k+1) := by
          intro q hq ho hf hq'
          simp only [mem_insert,not_or] at hf
          exact mem_erase.mpr ⟨hf.1,hc q hq ho hf.2 hq'⟩
        have hyes : contains (B*p) (insert p F) (S.erase p) k := by
          intro q hq ho hf hq'
          apply hno q hq ho hf
          rw [div_count ha.1 ha.2.2.1] at hq'
          convert hq' using 1
          ring
        have hn := ih p hm (k+1) (h.no ha) hno
        have hy := ih p hm k (h.yes ha) hyes
        rw [h.step ha s,h.step ha t]
        have he : pot S = (1+1/(p:ℝ))*pot (S.erase p) :=
          (mul_prod_erase S _ hm).symm
        rw [he,mul_div_assoc]
        let L := pot (S.erase p) / 2^(k+1)
        have heL : pot (S.erase p) / 2^k = 2*L := by
          unfold L
          rw [pow_succ]
          ring
        rw [heL] at hy
        have hL : 0 ≤ L := div_nonneg (le_trans zero_le_one (pot_one _)) (by positivity)
        refine le_trans ?_ (gap_step ha.1.pos hw hL)
        change _ ≤ _ * L at hn
        linarith only [hn,hy]
      rw [h.zero hh s,h.zero hh t,sub_zero]
      exact mul_nonneg hw (div_nonneg (le_trans zero_le_one hS) (by positivity))

theorem same_good (s t : Sample) {B : ℕ} {F : Finset ℕ} {E : Event}
    {w : ℝ} (h : State B F E w) : mass s (good B E) ≤ mass t (good B E) := by
  by_contra! hlt
  let g := mass s (good B E) - mass t (good B E)
  have hg : 0 < g := sub_pos.mpr hlt
  let C : ℕ := 6 * B.divisors.card
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (w^2*((C:ℝ)+2)/g^2) (by norm_num : (1:ℝ) < 2)
  let Y := C*2^k+1
  let S := (Icc 3 Y).filter Nat.Prime
  have hs : contains B F S k :=
    fun p hp ho _ hy => mem_filter.mpr ⟨mem_Icc.mpr ⟨ho,hy⟩,hp⟩
  have hb : pot S^2 ≤ (Y:ℝ)+1 := pot_bound fun q hq =>
    ⟨(mem_filter.mp hq).2,(mem_Icc.mp (mem_filter.mp hq).1).1,(mem_Icc.mp (mem_filter.mp hq).1).2⟩
  have hb' : pot S^2 ≤ ((C:ℝ)+2)*2^k := by
    dsimp [Y] at hb
    push_cast at hb
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have hx : g * 2^k ≤ w*pot S := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp
    rw [mul_div_assoc]
    exact gap_bound s t S k h hs
  have hx' := pow_le_pow_left₀ (by positivity : 0 ≤ g*2^k) hx 2
  rw [mul_pow,mul_pow] at hx'
  have hfin := hx'.trans (mul_le_mul_of_nonneg_left hb' (sq_nonneg _))
  rw [div_lt_iff₀ (sq_pos_of_pos hg)] at hk
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hk (by positivity : (0:ℝ) < 2^k))) (by
    convert hfin using 1 <;> ring)

end
end OrdinaryQ
