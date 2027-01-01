import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Norm
import Conjectures.Mathoverflow.LetacOneLighter.Convolution

/-! Reflected units. A first change of pattern has multiplicity equal to the degree of the law. -/

noncomputable section

namespace Lighter

open Finset

theorem block_early {U : Finset ℤ} {t i : ℤ} {d : ℕ} {e : ℕ → ℝ} {f : Row}
    (hu : ∀ u ∈ U, 0 ≤ u) (ht : 0 < t) (hf : ∀ j < 0, f j = 0)
    (he : e 0 = 1) (hi : i < t) : block U t d e f i = layer U d f i := by
  rw [block, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [he]
  · intro j _ hj
    have h : t ≤ (j:ℤ)*t := le_mul_of_one_le_left ht.le (by omega)
    rw [layer_floor hu hf _ _ (by omega : i-(j:ℤ)*t < 0), mul_zero]

private theorem roll_change {U V : Finset ℤ} {f : Row} {i : ℤ}
    (hf : ∀ j < 0, f j = 0) (h : ∀ j < i, j ∈ V ↔ j ∈ U) :
    roll V f i - roll U f i = (if i ∈ V then f 0 else 0) - (if i ∈ U then f 0 else 0) := by
  have aux (W : Finset ℤ) :
      roll W f i = (if i ∈ W then f 0 else 0) + ∑ j ∈ W.filter (· < i), f (i-j) := by
    have t : (∑ j ∈ W.filter (· < i), f (i-j)) = ∑ j ∈ W.erase i, f (i-j) := by
      apply sum_subset
      · intro j hj
        obtain ⟨hj,lt⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨lt.ne,hj⟩
      · intro j hj hn
        obtain ⟨hne,hw⟩ := mem_erase.mp hj
        have hl : ¬ j < i := fun l => hn (mem_filter.mpr ⟨hw,l⟩)
        exact hf _ (by omega)
    rw [t,roll]
    split
    · rename_i hi
      rw [← add_sum_erase W (fun j => f (i-j)) hi, sub_self]
    · rename_i hi
      rw [erase_eq_of_notMem hi, zero_add]
  have w : V.filter (· < i) = U.filter (· < i) := by
    ext j
    by_cases hj : j < i
    · simp [hj,h j hj]
    · simp [hj]
  rw [aux V, aux U, w]
  ring

theorem first_change {U V : Finset ℤ} {f : Row} {i : ℤ}
    (hu : ∀ u ∈ U, 0 ≤ u) (hv : ∀ u ∈ V, 0 ≤ u) (u0 : 0 ∈ U) (v0 : 0 ∈ V)
    (hf : ∀ j < 0, f j = 0) (h0 : f 0 = 1) (h : ∀ j < i, j ∈ V ↔ j ∈ U)
    (n : ℕ) (k : ℤ) (hk : k ≤ i) :
    layer V n f k - layer U n f k =
      n * ((if k ∈ V then 1 else 0) - (if k ∈ U then 1 else 0) : ℝ) := by
  induction n generalizing k with
  | zero => simp [layer_zero]
  | succ n ih =>
    have e : roll V (layer V n f) k - roll V (layer U n f) k =
        layer V n f k - layer U n f k := by
      apply roll_difference v0
      intro v vmem ne
      have hl : k-v < i := by have := hv _ vmem; omega
      exact sub_eq_zero.mp (by rw [ih _ hl.le]; simp [h _ hl])
    have t := roll_change (U := U) (V := V) (i := k) (layer_floor hu hf n)
      (fun j hj => h j (hj.trans_le hk))
    rw [layer_start u0 hu hf n,h0] at t
    rw [ih k hk] at e
    rw [layer_succ,layer_succ,Nat.cast_succ]
    linarith

namespace Game

variable (G : Game) (L : Law G.a)

theorem mirror_lo : 0 ∈ Mirror G.U G.m := G.flip.lo

theorem mirror_nn (u : ℤ) (hu : u ∈ Mirror G.U G.m) : 0 ≤ u := G.flip.u0 hu

theorem X_unit {i : ℤ} (hu : i ∈ G.U) : G.X L 0 i = 1 := by
  rw [G.X_head, G.mute hu, map_zero,sub_zero,G.unit hu]

theorem mirror_gap {i : ℤ} (h : ∀ j < i, j ∈ Mirror G.U G.m ↔ j ∈ G.U)
    (hm : i ∈ Mirror G.U G.m) (hi : i ∉ G.U) : G.X L 0 i = 0 := by
  rw [G.X_step L (by have := L.big; omega : 0 < L.d),G.X_one,roll]
  refine sum_eq_zero fun u hu => G.P_zero L 0 ?_
  rcases lt_or_ge u i with e|e
  · have h1 := mem_mirror.mp ((h _ e).mpr hu)
    rw [show i-u = (G.m-u)-(G.m-i) by omega]
    exact G.off h1 (mem_mirror.mp hm) (by omega)
  · exact G.zero _ (by have : u ≠ i := fun eq => hi (eq ▸ hu); omega)

include L in
theorem symmetry (ht : G.t < G.s) : Mirror G.U G.m = G.U := by
  have hm := G.sum_eq
  have ht0 := G.t0
  have hd : (2:ℝ) ≤ L.d := by exact_mod_cast L.big
  suffices ∀ n : ℕ, ∀ i : ℤ, i < n → i+i ≤ G.m → (i ∈ Mirror G.U G.m ↔ i ∈ G.U) by
    ext i
    by_cases hi : i+i ≤ G.m
    · exact this (i+1).toNat i (by omega) hi
    · have e := this (G.m-i+1).toNat (G.m-i) (by omega) (by omega)
      simpa only [mem_mirror,sub_sub_cancel] using e.symm
  intro n
  induction n with
  | zero =>
    intro i hi _
    exact iff_of_false (fun f => by have := G.mirror_nn i f; omega)
      (fun f => by have := G.u0 f; omega)
  | succ n ih =>
    intro i hi hhalf
    have prev (j : ℤ) (hj : j < i) := ih j (by omega) (by omega)
    have hc := first_change (fun _ h => G.u0 h) G.mirror_nn G.lo G.mirror_lo
      (G.H_floor L) (G.H_start L) prev L.d i le_rfl
    have hb := G.mirrored L i
    rw [block_early G.mirror_nn G.s0 (G.H_floor L) L.monic (by omega)] at hb
    have e : layer G.U L.d (G.H L) i = G.X L 0 i := rfl
    rw [e] at hc
    constructor
    · intro a
      by_contra b
      simp only [a,b,↓reduceIte,G.mirror_gap L prev a b] at hc
      linarith [hb.le]
    · intro b
      by_contra a
      simp only [a,b,↓reduceIte,G.X_unit L b] at hc
      linarith [hb.ge]

def J := block G.U G.s L.d L.e (G.H L)

theorem J_bit (hs : Mirror G.U G.m = G.U) (i : ℤ) : Bit (G.J L i) := by
  have h := G.mirrored L i
  rw [hs] at h
  exact h

theorem J_early {i : ℤ} (hi : i < G.s) : G.J L i = G.X L 0 i :=
  block_early (fun _ h => G.u0 h) G.s0 (G.H_floor L) L.monic hi

end Game

end Lighter

/-! The terms with positive shifts, and the initial coefficients of the reflected product. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def tailRow (v : ℤ) : Row := fun i =>
  ∑ j ∈ range L.d, L.e (j+1) * G.X L (j+1) (i-↑(j+1:ℕ)*v)

def K := G.tailRow L G.s

def Z : Row := fun i => G.J L i - G.C i

theorem block_eq (v i : ℤ) :
    block G.U v L.d L.e (G.H L) i = G.tailRow L v i + G.X L 0 i := by
  rw [block,sum_range_succ', L.monic, one_mul, Nat.cast_zero, zero_mul, sub_zero]
  rfl

theorem C_tail (i : ℤ) : G.C i = G.tailRow L G.t i + G.X L 0 i := by
  rw [G.C_norm L,G.block_eq]

theorem J_tail (i : ℤ) : G.J L i = G.K L i + G.X L 0 i := G.block_eq L _ _

theorem K_eq (i : ℤ) : G.K L i = G.J L i - G.C i + L.sig (G.b (i-G.t)) := by
  rw [G.J_tail,G.X_head]; ring

theorem Z_tail (i : ℤ) : G.Z L i = G.tailRow L G.s i - G.tailRow L G.t i := by
  rw [Z,G.J_tail,G.C_tail L,K]; ring

theorem roll_tail (v i : ℤ) : roll G.U (G.tailRow L v) i =
    ∑ j ∈ range L.d, L.e (j+1) * G.X L j (i-↑(j+1:ℕ)*v) := by
  unfold tailRow
  rw [roll_sum G.U _ (fun j i => L.e (j+1) * G.X L (j+1) (i-↑(j+1:ℕ)*v))]
  refine sum_congr rfl fun j hj => ?_
  rw [roll_translate,G.X_step L (mem_range.mp hj)]

theorem shifted_block (v i : ℤ) :
    block G.U v L.d L.e (G.H L) (i-v) =
      ∑ j ∈ range (L.d+1), L.e j * G.X L j (i-↑(j+1:ℕ)*v) := by
  refine sum_congr rfl fun j _ => ?_
  rw [show i-v-j*v=i-↑(j+1:ℕ)*v by push_cast; ring]
  rfl

theorem truncate {p : ℕ} (hp : p ≤ L.d) {i : ℤ} (hi : i < ↑(p+1:ℕ)*G.s) (y : ℕ → Row)
    (hy : ∀ j x, x < 0 → y j x = 0) :
    (∑ j ∈ range L.d, L.e (j+1) * y j (i-↑(j+1:ℕ)*G.s)) =
      ∑ j ∈ range p, L.e (j+1) * y j (i-↑(j+1:ℕ)*G.s) := by
  symm
  apply sum_subset (range_mono hp)
  intro j _ hj
  have h : (↑(p+1:ℕ) : ℤ) ≤ ↑(j+1:ℕ) := by simp only [mem_range] at hj; omega
  rw [hy _ _ (sub_neg.mpr (hi.trans_le (mul_le_mul_of_nonneg_right h G.s0.le))),mul_zero]

theorem K_short {p : ℕ} (hp : p ≤ L.d) {i : ℤ} (hi : i < ↑(p+1:ℕ)*G.s) :
    G.K L i = ∑ j ∈ range p, L.e (j+1) * G.X L (j+1) (i-↑(j+1:ℕ)*G.s) :=
  G.truncate L hp hi (fun j => G.X L (j+1)) fun _ => G.X_floor L _

theorem UK_short {p : ℕ} (hp : p ≤ L.d) {i : ℤ} (hi : i < ↑(p+1:ℕ)*G.s) :
    roll G.U (G.K L) i = ∑ j ∈ range p, L.e (j+1) * G.X L j (i-↑(j+1:ℕ)*G.s) := by
  rw [K, G.roll_tail]
  exact G.truncate L hp hi (G.X L) (G.X_floor L)

theorem first_bit (ht : G.t < G.s) : Bit (L.e 1) := by
  have b := G.J_bit L (G.symmetry L ht) G.t
  have h := G.extra (show 0 < G.b 0 by rw [G.start]; norm_num)
  rw [zero_add] at h
  rw [G.J_early L ht,G.X_head, h,sub_self,G.start,L.sig_one] at b
  rcases b with e|e
  · exact .inr (by linarith)
  · exact .inl (by linarith)

theorem Z_sign {i : ℤ} (hs : Mirror G.U G.m = G.U) (hi : i < G.s) : G.Z L i ≤ 0 := by
  rw [Z]
  rcases G.bit i with h|h
  · rw [G.J_early L hi,G.X_head,h,G.missing_light h,map_zero]
    norm_num
  · rw [h]
    exact sub_nonpos.mpr (G.J_bit L hs _).le

theorem Z_early {i : ℤ} (ht : G.t < G.s) (hi : i < G.t) : G.Z L i = 0 := by
  rw [Z,G.J_early L (hi.trans ht),G.X_head,G.zero _ (sub_neg.mpr hi),map_zero]
  ring

theorem J_floor (i : ℤ) (hi : i < 0) : G.J L i = 0 := by
  rw [G.J_early L (hi.trans G.s0),G.X_floor _ _ _ hi]

theorem K_floor {i : ℤ} (hi : i < G.s) : G.K L i = 0 := by
  have h := G.J_tail L i
  rw [G.J_early L hi] at h
  exact (add_eq_right.mp h.symm)

end Game

end Lighter

/-! A nontrivial departure occurs strictly before the constant coefficient. -/

noncomputable section

namespace Lighter

open Finset

namespace Law

variable {a : ℝ} (L : Law a)

theorem leave (ha : 0 < a) (hb : a < 1) (he : Bit (L.e 1)) :
    ∃ j, 2 ≤ j ∧ j < L.d ∧ L.e j ≠ L.e 1 := by
  by_contra! no
  have h := L.root
  rw [sum_range_succ, tsub_self, pow_zero, mul_one] at h
  have hl : 1 ≤ |L.e L.d| := by
    rcases lt_or_gt_of_ne L.last with x|x
    · rw [abs_of_neg x]
      linarith [(L.int _).neg x]
    · rw [abs_of_pos x]
      exact (L.int _).pos x
  have hd := L.big
  have eq (j : ℕ) (hj : j < L.d) (hne : j ≠ 0) : L.e j = L.e 1 := by
    by_cases h1 : j = 1
    · rw [h1]
    exact no j (by omega) hj
  have b : |∑ j ∈ range L.d, L.e j * (-a)^(L.d-j)| < 1 := by
    rcases he with e|e
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < L.d))]
      · rw [L.monic, one_mul, Nat.sub_zero, abs_pow, abs_neg, abs_of_pos ha]
        exact pow_lt_one₀ ha.le hb (by omega)
      · intro j hj hne
        rw [eq j (mem_range.mp hj) hne,e,zero_mul]
    · have alt (n : ℕ) : -1 < (∑ j ∈ range n, (-a)^(j+1)) ∧
          (∑ j ∈ range n, (-a)^(j+1)) ≤ 0 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ']
          simp only [pow_succ _ (Nat.succ _), ← sum_mul]
          change -1 < (∑ j ∈ range n, (-a)^(j+1)) * -a + (-a)^1 ∧
            (∑ j ∈ range n, (-a)^(j+1)) * -a + (-a)^1 ≤ 0
          rw [pow_one]
          constructor <;> nlinarith only [ha,hb,ih.1,ih.2]
      have re : (∑ j ∈ range L.d, L.e j * (-a)^(L.d-j)) =
          ∑ j ∈ range L.d, (-a)^(j+1) := by
        rw [← sum_range_reflect (fun j => (-a)^(j+1))]
        refine sum_congr rfl fun j hj => ?_
        have jl := mem_range.mp hj
        have e' : L.e j = 1 := by
          rcases eq_or_ne j 0 with rfl|hn
          · exact L.monic
          exact (eq j jl hn).trans e
        rw [e',one_mul]
        congr 1
        omega
      rw [re,abs_of_nonpos (alt _).2]
      linarith [(alt L.d).1]
  rw [eq_neg_of_add_eq_zero_left h, abs_neg] at b
  exact hl.not_gt b

/-- Coefficients of (1 - ε y) times the reversed polynomial. Only j ≥ 1
is used. The correction at degree d+1 is kept. -/
def diff (j : ℕ) := (if j ≤ L.d then L.e j else 0) - L.e 1 * L.e (j-1)

def idx (j : ℕ) := if L.e 1 = 0 then j else j-1

theorem diff_int (j : ℕ) : Whole (L.diff j) := by
  apply Whole.sub _ ((L.int _).mul (L.int _))
  split
  · exact L.int _
  · exact ⟨0,by simp⟩

theorem diff_one : L.diff 1 = 0 := by
  simp [diff,show 1 ≤ L.d by have := L.big; omega,L.monic]

theorem diff_le {j : ℕ} (h : j ≤ L.d) : L.diff j = L.e j - L.e 1*L.e (j-1) := by
  simp [diff,h]

theorem idx_val (he : Bit (L.e 1)) {j : ℕ} (h : 1 ≤ j) :
    (L.idx j : ℝ) = j - L.e 1 := by
  rcases he with e|e
  · simp [idx,e]
  · simp [idx,e,Nat.cast_sub h]

structure Departure (k : ℕ) : Prop where
  bit : Bit (L.e 1)
  lo : 2 ≤ k
  hi : k < L.d
  pre : ∀ j, 1 ≤ j → j < k → L.e j = L.e 1
  ne : L.e k ≠ L.e 1

theorem depart (ha : 0 < a) (hb : a < 1) (he : Bit (L.e 1)) :
    ∃ k : ℕ, L.Departure k := by
  classical
  have h := L.leave ha hb he
  obtain ⟨kl,kh,kn⟩ := Nat.find_spec h
  refine ⟨Nat.find h,he,kl,kh,?_,kn⟩
  intro j j1 jk
  by_cases e : j = 1
  · rw [e]
  exact not_not.mp fun bad => (Nat.find_min h jk) ⟨by omega,by omega,bad⟩

namespace Departure

variable {L} {k : ℕ} (h : L.Departure k)
include h

theorem coeff : L.diff k = L.e k - L.e 1 := by
  rw [L.diff_le h.hi.le,h.pre (k-1) (by have := h.lo; omega) (by have := h.lo; omega)]
  rcases h.bit with e|e <;> simp [e]

theorem nonzero : L.diff k ≠ 0 := by rw [h.coeff]; exact sub_ne_zero.mpr h.ne

theorem before (j : ℕ) (hj : 1 ≤ j) (hk : j < k) : L.diff j = 0 := by
  by_cases h1 : j = 1
  · rw [h1,L.diff_one]
  rw [L.diff_le (hk.trans h.hi).le,h.pre _ hj hk,h.pre (j-1) (by omega) (by omega)]
  rcases h.bit with e|e <;> simp [e]

end Departure
end Law

end Lighter

/-! First-departure comparison, adapted from Baravelli and Dev Singh with
devsingh-lab. We work directly with the finite norm times 1 - ε y. This avoids
reciprocal-series coefficients and gives an exact identity at every index. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def D (i : ℤ) := (1-L.e 1) * G.Z L i +
  L.e 1 * (roll G.U (G.Z L) i + G.C (i-G.t) - G.J L (i-G.s))

def W (v i : ℤ) := (1-L.e 1) * G.tailRow L v i +
  L.e 1 * (roll G.U (G.tailRow L v) i - block G.U v L.d L.e (G.H L) (i-v))

def col (v i : ℤ) (j : ℕ) := L.diff j * G.X L (L.idx j) (i-j*v)

def term (i : ℤ) (j : ℕ) := L.diff j *
  (G.X L (L.idx j) (i-j*G.s) - G.X L (L.idx j) (i-j*G.t))

theorem D_zero (e : L.e 1 = 0) (i : ℤ) : G.D L i = G.J L i - G.C i := by
  simp [D,e,Z]

theorem D_one (e : L.e 1 = 1) (i : ℤ) :
    G.D L i = roll G.U (G.Z L) i + G.C (i-G.t) - G.J L (i-G.s) := by
  simp [D,e]

theorem D_eq (i : ℤ) : G.D L i = G.W L G.s i - G.W L G.t i := by
  have u : roll G.U (G.Z L) i =
      roll G.U (G.tailRow L G.s) i - roll G.U (G.tailRow L G.t) i := by
    simp only [roll,G.Z_tail, sum_sub_distrib]
  rw [D,u,G.Z_tail,W,W,← G.C_norm L]
  unfold J
  ring

theorem W_eq (e : Bit (L.e 1)) (v i : ℤ) :
    G.W L v i = ∑ j ∈ range (L.d+1), G.col L v i (j+1) := by
  rcases e with e|e
  · rw [W,e,sub_zero,one_mul,zero_mul,add_zero,sum_range_succ]
    have z : G.col L v i (L.d+1) = 0 := by simp [col, Law.diff, e]
    rw [z,add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp [col,L.diff_le (Nat.succ_le_of_lt (mem_range.mp hj)), Law.idx,e]
  · rw [W,e,sub_self,zero_mul,zero_add,one_mul,G.roll_tail,G.shifted_block,
      sum_range_succ (f := fun j => L.e j * G.X L j (i-↑(j+1:ℕ)*v)),
      ← sub_sub,← Finset.sum_sub_distrib,sum_range_succ]
    have z : G.col L v i (L.d+1) = -(L.e L.d * G.X L L.d (i-↑(L.d+1:ℕ)*v)) := by
      simp [col,Law.diff,Law.idx,e]
    rw [z,sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp [col,L.diff_le (Nat.succ_le_of_lt (mem_range.mp hj)),Law.idx,e,sub_mul]

theorem D_sum (e : Bit (L.e 1)) (i : ℤ) :
    G.D L i = ∑ j ∈ range (L.d+2), G.term L i j := by
  rw [G.D_eq,G.W_eq L e,G.W_eq L e,← sum_sub_distrib,
    sum_range_succ' (f := G.term L i), show G.term L i 0 = 0 by simp [term],add_zero]
  exact sum_congr rfl fun j _ => (mul_sub _ _ _).symm

theorem term_vanish {k j : ℕ} (hd : L.Departure k) (i : ℤ) (h : j < k) :
    G.term L i j = 0 := by
  by_cases e : j = 0
  · simp [term,e]
  rw [term,hd.before j (by omega) h,zero_mul]

theorem term_after (ht : G.t < G.s) {j : ℕ} {i : ℤ} (h : i < j*G.t) :
    G.term L i j = 0 := by
  have h' := h.trans_le (mul_le_mul_of_nonneg_left ht.le (Int.natCast_nonneg j))
  rw [term,G.X_floor L _ _ (sub_neg.mpr h'),G.X_floor L _ _ (sub_neg.mpr h)]
  ring

theorem D_before (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k)
    {i : ℤ} (h : i < k*G.t) : G.D L i = 0 := by
  rw [G.D_sum L hd.bit]
  apply sum_eq_zero
  intro j _
  rcases lt_or_ge j k with hj|hj
  · exact G.term_vanish L hd i hj
  · exact G.term_after L ht (h.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hj) G.t0.le))

theorem D_single {k : ℕ} (hd : L.Departure k) (i : ℤ)
    (h : ∀ j : ℕ, k < j → j ≤ L.d+1 → G.term L i j = 0) :
    G.D L i = G.term L i k := by
  rw [G.D_sum L hd.bit, sum_eq_single_of_mem k
    (mem_range.mpr (by have := hd.hi; omega : k < L.d+2))]
  intro j hj hn
  rcases lt_or_gt_of_ne hn with h'|h'
  · exact G.term_vanish L hd i h'
  · exact h _ h' (Nat.le_of_lt_succ (mem_range.mp hj))

theorem D_double {k : ℕ} (hd : L.Departure k) (i : ℤ)
    (h : ∀ j : ℕ, k+1 < j → j ≤ L.d+1 → G.term L i j = 0) :
    G.D L i = G.term L i k + G.term L i (k+1) := by
  have hk := hd.hi
  rw [G.D_sum L hd.bit,← add_sum_erase _ _ (mem_range.mpr (by omega : k < L.d+2)),
    sum_eq_single_of_mem (k+1) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)]
  intro j hj hn
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have := mem_range.mp hj
  rcases lt_or_ge j k with h'|h'
  · exact G.term_vanish L hd i h'
  · exact h _ (by omega) (by omega)

theorem D_first (ht : G.t < G.s) {k : ℕ} (hd : L.Departure k) :
    G.D L (k*G.t) = -L.diff k := by
  have hk := hd.lo
  rw [G.D_single L hd]
  · rw [term,sub_self, G.X_start,G.X_floor L _ _ (sub_neg.mpr
      (mul_lt_mul_of_pos_left ht (by omega : (0:ℤ) < k)))]
    ring
  · intro j hj _
    exact G.term_after L ht (mul_lt_mul_of_pos_right (by exact_mod_cast hj) G.t0)

end Game

end Lighter

/-! The first positive unit. Through this position the layers can be read off without series inversion. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem nontrivial : (G.U.erase 0).Nonempty :=
  ⟨G.m,mem_erase.mpr ⟨G.m0.ne',G.hi⟩⟩

def r := (G.U.erase 0).min' G.nontrivial

theorem ru : G.r ∈ G.U := (mem_erase.mp (min'_mem _ G.nontrivial)).2

theorem r0 : 0 < G.r :=
  (G.u0 G.ru).lt_of_ne (mem_erase.mp (min'_mem _ G.nontrivial)).1.symm

theorem rm : G.r ≤ G.m := G.um G.ru

theorem rt : G.r ≠ G.t := fun eq => G.ut (eq ▸ G.ru)

theorem rmin {u : ℤ} (hu : u ∈ G.U) (hne : u ≠ 0) : G.r ≤ u :=
  min'_le _ u (mem_erase.mpr ⟨hne,hu⟩)

theorem opposite (hs : Mirror G.U G.m = G.U) {u : ℤ} (h : u ∈ G.U) : G.m-u ∈ G.U :=
  mem_mirror.mp (by rwa [hs] : u ∈ Mirror G.U G.m)

theorem half (hs : Mirror G.U G.m = G.U) (h : G.r < G.m) : G.r+G.r ≤ G.m := by
  have := G.rmin (G.opposite hs G.ru) (by omega)
  omega

theorem rs (ht : G.t < G.s) (hs : Mirror G.U G.m = G.U) (h : G.r < G.m) :
    G.r < G.s := by have := G.half hs h; have := G.sum_eq; omega

theorem roll_low {f : Row} (hf : ∀ i < 0, f i = 0) {i : ℤ} (hi : i < G.r) :
    roll G.U f i = f i :=
  roll_head G.lo fun u hu hne => hf _ (by have := G.rmin hu hne; omega)

theorem roll_r {f : Row} (hf : ∀ i < 0, f i = 0) :
    roll G.U f G.r = f G.r + f 0 := by
  rw [roll, ← add_sum_erase _ _ G.lo,sub_zero,
    sum_eq_single_of_mem G.r (mem_erase.mpr ⟨G.r0.ne',G.ru⟩), sub_self]
  intro u hu hne
  obtain ⟨ne,h⟩ := mem_erase.mp hu
  exact hf _ (by have := G.rmin h ne; omega)

theorem X_low (j : ℕ) {i : ℤ} (hi : i < G.r) : G.X L j i = G.P L 0 i := by
  have e (n : ℕ) : layer G.U n (G.H L) i = G.H L i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [layer_succ,G.roll_low (layer_floor (fun _ h => G.u0 h) (G.H_floor L) _) hi,ih]
  rw [← G.X_one L,X,X,e,e]

theorem X_r {j : ℕ} (hj : j ≤ L.d) : G.X L j G.r = 1 - j := by
  induction j with
  | zero => rw [G.X_unit L G.ru]; norm_num
  | succ j ih =>
    have e := ih (by omega)
    rw [G.X_step L (by omega : j < L.d),G.roll_r (G.X_floor L _), G.X_start] at e
    push_cast
    linarith

theorem silent (j : ℕ) : G.b (G.r-↑(j+1:ℕ)*G.t) = 0 := by
  induction j with
  | zero => simpa using G.mute G.ru
  | succ j ih =>
    have p : G.r-↑(j+1:ℕ)*G.t < G.r := sub_lt_self _ (mul_pos (by omega) G.t0)
    have e := G.small _ ((G.roll_low G.zero p).trans ih)
    rw [show G.r-↑(j+1:ℕ)*G.t-G.t = G.r-↑(j+1+1:ℕ)*G.t by push_cast; ring] at e
    exact e

theorem silent_mul {j : ℕ} (hj : 0 < j) : G.b (G.r-j*G.t) = 0 := by
  cases j with
  | zero => omega
  | succ j => exact G.silent _

theorem X_silent (j : ℕ) {k p : ℕ} (hp : k < p) :
    G.X L j (k*G.t+G.r-p*G.t) = 0 := by
  rw [show (k:ℤ)*G.t+G.r-p*G.t=G.r-↑(p-k:ℕ)*G.t by rw [Nat.cast_sub hp.le];ring]
  have h := Nat.sub_pos_of_lt hp
  rw [G.X_low L j (sub_lt_self _ (mul_pos (by omega) G.t0))]
  exact G.P_zero L 0 (G.silent_mul h)

theorem low_J {i : ℤ} (hr : i < G.r) (hs : i < G.s) (j : ℕ) :
    G.X L j i = G.J L i := by rw [G.J_early L hs,G.X_low L j hr,G.X_low L 0 hr]

theorem D_r (ht : G.t < G.s) (hr : G.r < G.s) {k : ℕ} (hd : L.Departure k) :
    G.D L (k*G.t+G.r) =
      (k-1-L.e 1+G.J L (k*G.t+G.r-k*G.s)) * L.diff k := by
  rw [G.D_single L hd]
  · have p := hd.lo
    have q : L.idx k ≤ L.d := by have := hd.hi; unfold Law.idx; split <;> omega
    have h := mul_lt_mul_of_pos_left ht (by omega : (0:ℤ) < k)
    rw [term,add_sub_cancel_left,G.X_r L q,L.idx_val hd.bit (by omega),
      G.low_J L (by omega) (by omega)]
    ring
  · intro j hj _
    have h := mul_le_mul_of_nonneg_left ht.le (Int.natCast_nonneg k)
    have u := mul_le_mul_of_nonneg_right (by omega : (k:ℤ)+1 ≤ j) G.s0.le
    rw [add_mul,one_mul] at u
    rw [term,G.X_floor L _ _ (by omega : (k:ℤ)*G.t+G.r-j*G.s < 0),G.X_silent L _ hj]
    ring

theorem e_one (ht : G.t < G.s) (hr : G.r < G.m) : L.e 1 = 1 := by
  have hs := G.symmetry L ht
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  rcases hd.bit with e|e
  · have h := G.D_first L ht hd
    have j := G.D_r L ht (G.rs ht hs hr) hd
    have a := G.active L hd.hi
    rw [G.D_zero L e,G.self a] at h
    rw [G.D_zero L e,G.on_block a G.ru,e] at j
    have hp : 0 < L.diff k := lt_of_le_of_ne
      (by linarith [(G.J_bit L hs (k*G.t)).le]) hd.nonzero.symm
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast hd.lo
    have q := mul_pos (show (0:ℝ) < k-1-0+G.J L (k*G.t+G.r-k*G.s) from
      by linarith [(G.J_bit L hs (k*G.t+G.r-k*G.s)).ge]) hp
    linarith [(G.J_bit L hs (k*G.t+G.r)).le]
  · exact e

end Game

end Lighter
