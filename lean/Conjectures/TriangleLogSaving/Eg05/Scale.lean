import Conjectures.TriangleLogSaving.Eg05.Comparison

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open Fourier

variable {M W K L α β q : ℕ} [NeZero L] [NeZero K]

structure Scale (M W : ℕ) : Prop extends Span M W where
  multiple : W^500000 ∣ M

def width (M W e b : ℕ) := M^e / W^b
def front (M W L : ℕ) [NeZero L] := arcs L (W^101000) (width M W 3 210000)
def prefront (M W K L : ℕ) [NeZero K] [NeZero L] :=
  (univ : Finset (ZMod (K*L))).filter fun t => reduce t ∈ front M W L

omit [NeZero L] [NeZero K] in
lemma Room.larger (h : Room M L) (hk : 0 < K) : Room M (K*L) :=
  ⟨h.big.trans_le (Nat.le_mul_of_pos_left _ hk),fun n hn hu =>
    dvd_mul_of_dvd_right (h.period n hn hu) _⟩

omit [NeZero L] [NeZero K] in
lemma Fourier.major_neg {Q N : ℕ} {t : ZMod L} (h : Major Q N t) :
    Major Q N (-t) := by
  obtain ⟨u,hu,z,hz,rfl⟩ := h
  exact ⟨-u,by rwa [addOrderOf_neg],-z,by rwa [Int.natAbs_neg],by simp [add_comm]⟩

namespace Scale

variable (h : Scale M W)
include h

lemma budget {j : ℕ} (hj : j ≤ 500000) : W^j ≤ M :=
  (Nat.pow_le_pow_right h.pos hj).trans (Nat.le_of_dvd h.mpos h.multiple)

lemma cost {j : ℕ} (hj : j < 500000) : 2*W^j < M := by
  have ht : 2 < W := by have := h.wide; omega
  exact (Nat.mul_lt_mul_of_pos_right ht (pow_pos h.pos j)).trans_le
    ((pow_succ' W j).symm.le.trans (h.budget hj))

lemma exact_width {e j : ℕ} (he : 0 < e) (hj : j ≤ 500000) :
    width M W e j * W^j = M^e :=
  Nat.div_mul_cancel ((pow_dvd_pow W hj).trans (h.multiple.trans (dvd_pow_self _ he.ne')))

lemma pos_width {e j : ℕ} (he : 0 < e) (hj : j ≤ 500000) : 0 < width M W e j := by
  exact Nat.pos_of_mul_pos_right ((h.exact_width he hj).symm ▸ pow_pos h.mpos e :
    0 < width M W e j * W^j)

lemma lower_width {e j : ℕ} (he : 2 ≤ e) (hj : j < 500000) :
    2*M ≤ width M W e j := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h.pos j)
  rw [h.exact_width (by omega) hj.le,mul_right_comm]
  exact (Nat.mul_le_mul_right _ (h.cost hj).le).trans ((sq M).symm.le.trans
    (Nat.pow_le_pow_right h.mpos he))

lemma short (hk : K ≤ W^2) :
    ShortArcs M W (K*W^101000) (K*width M W 3 210000) (prefront M W K L) := by
  have hq : K*W^101000 ≤ W^101002 :=
    (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
  refine ⟨fun t ht => major_lift ((mem_arcs _).mp (mem_filter.mp ht).2),?_,?_⟩
  · exact (Nat.mul_le_mul_left _ hq).trans (le_trans (le_of_eq (by ring))
      (h.budget (show 101003 ≤ 500000 by decide)))
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (NeZero.pos K))
  apply Nat.lt_of_mul_lt_mul_right (a:=W^210000)
  rw [h.exact_width (by decide) (by decide)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)))
  convert Nat.mul_lt_mul_of_pos_right (h.cost (show 412005 < 500000 by decide))
    (pow_pos h.mpos 2) using 1 <;> ring

lemma matrix {e j i : ℕ} (he : 1 ≤ e) (hj : j < 500000) (hi : 2*i ≤ j)
    (l : Room M L) (t : ZMod L)
    (ht : ¬Major (W^i) (width M W (e+1) j) t) :
    MatrixBound t (M^e) M (W^i) := by
  have hu : i ≤ 500000 := by omega
  apply matrix_bound t (pow_pos h.pos _) (h.budget hu)
    (h.lower_width (by omega) hj) _ (T:=width M W e i) _ _ ht
  · exact fun q hq hq' => l.period q hq (hq'.trans ((h.budget hu).trans
      (Nat.le_self_pow (by decide) _)))
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos h.pos i)
    rw [mul_assoc M,h.exact_width he hu,← pow_succ',mul_right_comm,← sq,← pow_mul]
    have h' : i*2 ≤ j := by omega
    rw [← h.exact_width (show 0 < e+1 by omega) hj.le,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos h')
  · rw [mul_comm,h.exact_width he hu]

omit [NeZero L] in
lemma lift_period {i : ℕ} (hi : i+1 ≤ 500000) (l : Room M L)
    (ha : 0 < α) (hw : α ≤ W) :
    ∀ q, 0 < q → q ≤ W^i → α*q ∣ L := by
  intro q hq hqi
  refine l.period _ (Nat.mul_pos ha hq) ?_
  apply le_trans (Nat.mul_le_mul hw hqi)
  rw [← pow_succ']
  exact (h.budget hi).trans (Nat.le_self_pow (by decide) _)

lemma third_minor (hk : K ≤ W^2) (l : Room M L) (ha : 0 < α) (hw : α ≤ W)
    (t : ZMod (K*L)) (ht : t ∉ prefront M W K L) :
    MatrixBound ((α:ZMod (K*L))*t) (M^2) M ((W^50000)^2) := by
  have hl := l.larger (NeZero.pos K)
  rw [← pow_mul]
  apply h.matrix (by decide) (show 205000 < 500000 by decide) (by decide) hl
  intro hm
  have hm' := major_divisor ha (h.lift_period (by decide) hl ha hw) hm
  apply ht
  refine mem_filter.mpr ⟨mem_univ _,(mem_arcs _).mpr (major_reduce (major_mono hm' ?_ ?_))⟩
  · exact (Nat.mul_le_mul_right _ hw).trans (le_trans (le_of_eq (by ring))
      (Nat.pow_le_pow_right h.pos (by decide : 100001 ≤ 101000)))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h.pos 205000)
    rw [h.exact_width (by decide) (by decide), mul_comm K, mul_assoc]
    conv_rhs => rw [← h.exact_width (e:=3) (j:=210000) (by decide) (by decide)]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hk).trans
      (le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right h.pos (by decide : 205002 ≤ 210000))))

lemma second_minor (l : Room M L) (ha : 0 < α) (hw : α ≤ W)
    (t : ZMod L) (ht : t ∉ arcs L (W^402) (width M W 2 900)) :
    MatrixBound ((↑(-(α:ℤ)):ZMod L)*t) M M (W^400) := by
  have h' : MatrixBound ((↑(-(α:ℤ)):ZMod L)*t) (M^1) M (W^400) := by
    apply h.matrix (by decide) (show 900 < 500000 by decide) (by decide) l
    intro hm
    have hn := major_neg hm
    rw [Int.cast_neg,Int.cast_natCast,neg_mul,neg_neg] at hn
    have hm' := major_divisor ha (h.lift_period (by decide) l ha hw) hn
    apply ht
    refine (mem_arcs _).mpr (major_mono hm' ?_ (Nat.le_mul_of_pos_left _ ha))
    exact (Nat.mul_le_mul_right _ hw).trans (le_trans (le_of_eq (by ring))
      (Nat.pow_le_pow_right h.pos (by decide : 401 ≤ 402)))
  simpa only [pow_one] using h'

lemma sparse (l : Room M L) :
    ((arcs L (W^402) (width M W 2 900)).card:ℝ)*M^2 ≤ (L:ℝ)*W^2000 := by
  have hu : width M W 2 900 ≤ L := (Nat.div_le_self _ _).trans
    ((Nat.pow_le_pow_right h.mpos (by decide : 2 ≤ 6)).trans l.big.le)
  have h' := arc_card (Q:=W^402) (h.pos_width (by decide) (by decide)) hu
  have hf := Nat.mul_le_mul_right (W^900) h'
  rw [mul_assoc,h.exact_width (by decide) (by decide)] at hf
  have hc := h.toSpan.absorb (show 1704 < 2000 by decide) (show (3:ℝ) ≤ 100 by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ L))
  have hd : (arcs L (W^402) (width M W 2 900)).card * M^2 ≤ L*(3*W^1704) :=
    hf.trans_eq (by ring)
  exact_mod_cast hd

lemma penalty :
    ((W:ℝ)^402 * (1 + M * (8*((W*M:ℕ):ℝ) / width M W 2 900)))^2 ≤ (W:ℝ)^3000 := by
  have hw := h.pos_width (e:=2) (j:=900) (by decide) (by decide)
  have he : (width M W 2 900:ℝ) * W^900 = (M:ℝ)^2 :=
    by exact_mod_cast h.exact_width (e:=2) (j:=900) (by decide) (by decide)
  have he' : (M:ℝ)*(8*((W*M:ℕ):ℝ)/width M W 2 900) = 8*(W:ℝ)^901 := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),Nat.cast_mul]
    convert congrArg (fun x => 8*(W:ℝ)*x) he.symm using 1 <;> ring
  rw [he']
  have ha : (1:ℝ) ≤ (W:ℝ)^901 := one_le_pow₀ (by exact_mod_cast h.pos)
  apply le_trans (b:=((W:ℝ)^402*(9*W^901))^2)
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [ha]) (by positivity)) _
  convert h.toSpan.absorb (show 2606 < 3000 by decide) (show (81:ℝ) ≤ 100 by norm_num)
    using 1; ring

theorem thresholds (hk : K ≤ W^2) (l : Room M L) (p : PairSize W α β) :
    Thresholds M W α β (prefront M W K L) (arcs (K*L) (W^402) (width M W 2 900)) := by
  have hl := l.larger (NeZero.pos K)
  refine ⟨hl,p,h.toSpan,h.budget (by decide),⟨_,_,h.short hk⟩,h.third_minor hk l p.ap p.al,
    h.budget (by decide),h.second_minor hl p.ap p.al,h.sparse hl,?_⟩
  intro t ht
  refine ⟨_,_,h.pos_width (by decide) (by decide),(mem_arcs _).mp ht,?_⟩
  rw [Nat.cast_pow]
  exact h.penalty

end Scale
end EG05
end
