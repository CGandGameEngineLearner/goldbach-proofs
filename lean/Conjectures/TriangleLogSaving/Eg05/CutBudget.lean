import Conjectures.TriangleLogSaving.Eg05.WeightBudget
import Conjectures.TriangleLogSaving.Eg05.ArcEnergy

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W L Q N α β : ℕ} [NeZero L] {A : Side} {U : Band} {S : Finset (ZMod L)}

structure Room (M L : ℕ) : Prop where
  big : M^6 < L
  period : ∀ n, 0 < n → n ≤ M^6 → n ∣ L

structure ShortArcs (M W Q N : ℕ) (S : Finset (ZMod L)) : Prop where
  have_arc : ∀ t ∈ S, Major Q N t
  small : W*Q ≤ M
  width : 2*(W*M^2)*Q^2 < N

def Band.signal (U : Band) (α : ℕ) (x : Core) (t : ZMod L) :=
  ∑ f ∈ U.F, wt f * wave t (↑(α*prod2 x)*(f:ℤ))

def Side.bridge (A : Side) (H : ℤ) (t : ZMod L) :=
  ∑ b ∈ A.B, wt b * wave t (-(H*b))

lemma Side.cut_eq (A : Side) (H : ℤ) (x : Twin) (S : Finset (ZMod L)) :
    A.cut α β S H x = wtx x * ((∑ t ∈ S,
      A.U.signal α x.1 t * (conj (A.V.signal β x.2 t) * A.bridge H t)) / L) := by
  unfold cut
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [bridge,mul_left_comm,mul_left_comm]
  unfold vecs Band.signal
  simp only [sum_product,map_sum,map_mul,mul_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro f' _
  simp only [line,wtv,wave_sub,wave_neg,wt,Complex.conj_ofReal]
  ring

lemma Valid.bridge_norm (h : Valid A M W) (r : Span M W) (H : ℤ) (t : ZMod L) :
    ‖A.bridge H t‖ ≤ (M:ℝ)*W := by
  have h1 (b) (hb : b ∈ A.B) : ‖wt b * wave t (-(H*b))‖ ≤ W := by
    rw [norm_mul,norm_wave,mul_one]
    exact (h.anchor _ hb).mass r
  refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Sized.card h.anchor) (by positivity)

lemma Fit.signal_energy (h : Fit U M W) (r : Span M W) (z : Room M L)
    (c : ShortArcs M W Q N S) {x} (hx : x ∈ U.base) (hα : 0 < α) (ha : α ≤ W) :
    (M:ℝ) * ∑ t ∈ S, ‖U.signal α x t‖^2 ≤ (L:ℝ)*W^4 := by
  have hm := r.mpos
  have hl : 0 < α*prod2 x := Nat.mul_pos hα (h.prod2_pos hx)
  have hu : α*prod2 x ≤ W*M^2 := Nat.mul_le_mul ha (h.prod2_lt hx).le
  have hq : ∀ q, 0 < q → q ≤ Q → q.Coprime (prod2 x) := by
    intro q hp hq
    have h1 := (Nat.mul_le_mul_left W hq).trans c.small
    have hd := Nat.lt_of_mul_lt_mul_left (h1.trans_lt (h.baseD hx).lo)
    have hg := Nat.lt_of_mul_lt_mul_left (h1.trans_lt (h.baseG hx).lo)
    exact (((h.baseD hx).prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hd)).symm).mul_right
      (((h.baseG hx).prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hg)).symm)
  have hs := (Nat.mul_le_mul_right (Q^2) (Nat.mul_le_mul_left 2 hu)).trans_lt c.width
  have hL : W*M^2*M < L := by
    refine lt_of_le_of_lt (le_trans ?_ r.size3) z.big
    have := Nat.le_self_pow (by decide : 2 ≠ 0) W
    rw [mul_assoc W, ← pow_succ]
    exact Nat.mul_le_mul_right _ (this.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hd := z.period _ hl (hu.trans ((Nat.mul_le_mul r.wm le_rfl).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hm (by decide))))
  have hi : Set.InjOn (fun f : ℕ => (f:ℤ)) ↑U.F := fun _ _ _ _ e => by dsimp at e; exact_mod_cast e
  have hb (i) (h1 : i ∈ U.F) (j) (h2 : j ∈ U.F) : α*prod2 x*((i:ℤ)-j).natAbs < L :=
    (Nat.mul_le_mul hu (show ((i:ℤ)-j).natAbs ≤ M by
      have := (h.f _ h1).hi; have := (h.f _ h2).hi; omega)).trans_lt hL
  have ht := arc_parseval S U.F (fun f => (f:ℤ)) wt hα (h.prod2_pos hx)
    hs hd hq c.have_arc hi hb
  have he (t : ZMod L) : poly U.F (fun f => (f:ℤ)) wt ((↑(α*prod2 x):ZMod L)*t) =
      U.signal α x t := by
    unfold poly Band.signal
    exact sum_congr rfl fun f _ => by rw [← scale_wave,Int.cast_natCast]
  simp_rw [he] at ht
  have hf : ∑ f ∈ U.F, ‖wt f‖^2 ≤ (M:ℝ)*W^2 := by
    refine (sum_le_sum fun i h1 =>
      pow_le_pow_left₀ (norm_nonneg _) ((h.f i h1).mass r) 2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Sized.card h.f) (by positivity)
  have hx' : (M:ℝ)^2 ≤ (W:ℝ)^2*prod2 x := by exact_mod_cast h.prod2_low hx
  apply le_of_mul_le_mul_left _ r.Mpositive
  rw [← mul_assoc,← sq]
  apply le_trans (mul_le_mul_of_nonneg_right hx' (by positivity))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hf (by positivity)))
    (by positivity)).trans_eq (by ring)

lemma Valid.cut_point (h : Valid A M W) (r : Span M W) (l : PairSize W α β)
    (z : Room M L) (c : ShortArcs M W Q N S) (H : ℤ) (x : Twin) (hx : x ∈ A.twins) :
    ‖A.cut α β S H x‖ ≤ (W:ℝ)^12 := by
  let u := A.U.signal (L:=L) α x.1
  let v := A.V.signal (L:=L) β x.2
  let w (t : ZMod L) := conj (v t)*A.bridge H t
  have h1 : (M:ℝ)*∑ t ∈ S, ‖u t‖^2 ≤ (L:ℝ)*W^4 :=
    h.left.signal_energy r z c (mem_product.mp hx).1 l.ap l.al
  have h2 : (M:ℝ)*∑ t ∈ S, ‖v t‖^2 ≤ (L:ℝ)*W^4 :=
    h.right.signal_energy r z c (mem_product.mp hx).2 l.bp l.bl
  have hw : ∑ t ∈ S, ‖w t‖^2 ≤ (M:ℝ)*W^2*((L:ℝ)*W^4) := by
    calc
      _ ≤ ∑ t ∈ S, ‖v t‖^2*((M:ℝ)*W)^2 := by
        refine sum_le_sum fun t _ => ?_
        unfold w
        rw [norm_mul,Complex.norm_conj,mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (h.bridge_norm r H t) 2) (sq_nonneg _)
      _ = (M:ℝ)*W^2*((M:ℝ)*∑ t ∈ S, ‖v t‖^2) := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h3 : ‖∑ t ∈ S, u t * w t‖ ≤ (L:ℝ)*W^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (cs_prod S u w).trans ?_
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    calc
      _ = ((M:ℝ)*∑ t ∈ S, ‖u t‖^2)*(W^2*((L:ℝ)*W^4)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  rw [Side.cut_eq,norm_mul,norm_div,Complex.norm_natCast]
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  refine (mul_le_mul (h.wt_twin r hx) (div_le_div_of_nonneg_right h3 hl.le)
    (by positivity) (by positivity)).trans ?_
  rw [mul_div_cancel_left₀ _ hl.ne', ← pow_add]
  exact r.power (by decide)

lemma Valid.cut_budget (h : Valid A M W) (r : Span M W) (l : PairSize W α β)
    (z : Room M L) (c : ShortArcs M W Q N S) : Budget A M W (A.cut α β S) (cutCap W) :=
  h.pointwise_budget r (h.cut_point r l z c)

end EG05
end
