import Mathlib
import Conjectures.TriangleLogSaving.Ne01

namespace DyadicPackets
open Finset
noncomputable section

/- A tent (k = 1) and a flat-topped pulse (k = 2), with common ramp length w. -/
def pulse (k w z x : ℕ) : ℝ := min 1 (max 0 (k - |(x:ℝ)-z|/w))

section
variable {k w x y z h N : ℕ}

lemma bounds : 0 ≤ pulse k w z x ∧ pulse k w z x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

lemma supported (hw : 0 < w) (ne : pulse k w z x ≠ 0) :
    z < x+k*w ∧ x < z+k*w := by
  have p : 0 < (k:ℝ) - |(x:ℝ)-z|/w := by
    by_contra! t
    apply ne
    rw [pulse,max_eq_left t,min_eq_right zero_le_one]
  have b := abs_lt.mp ((div_lt_iff₀ (by positivity)).mp (sub_pos.mp p))
  have c : (z:ℝ) < x+k*w ∧ (x:ℝ) < z+k*w := by constructor <;> linarith
  exact_mod_cast c

lemma flat (hw : 0 < w) (a : z ≤ x+w) (b : x ≤ z+w) :
    pulse 2 w z x = 1 := by
  have a' : (z:ℝ) ≤ x+w := by exact_mod_cast a
  have b' : (x:ℝ) ≤ z+w := by exact_mod_cast b
  have c : |(x:ℝ)-z|/w ≤ 1 :=
    (div_le_one (by positivity)).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  unfold pulse
  apply min_eq_left
  exact le_max_of_le_right (by push_cast; linarith)

lemma pulse_diff (k w z x h : ℕ) :
    |pulse k w z x - pulse k w z (x-h)| ≤ min 1 ((h:ℝ)/w) := by
  apply le_min
  · have a := @bounds k w x z
    have b := @bounds k w (x-h) z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have sub : |(x:ℝ)-↑(x-h)| ≤ h := by
    have a : (x:ℝ) ≤ ↑(x-h) + (h:ℝ) := by exact_mod_cast (by omega : x ≤ x-h+h)
    have b : (↑(x-h):ℝ) ≤ x := by exact_mod_cast Nat.sub_le x h
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) h],by linarith⟩
  refine (abs_min_sub_min_le_max ..).trans ?_
  apply max_le
  · rw [sub_self,abs_zero]; positivity
  refine (abs_max_sub_max_le_max ..).trans ?_
  apply max_le
  · rw [sub_self,abs_zero]; positivity
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,Nat.abs_cast,abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_abs_sub_abs_le ..).trans ?_
  rwa [sub_sub_sub_cancel_right]

lemma area (hw : 0 < w) (lo : w ≤ z) :
    ∑ x ∈ Ico (z-w) (z+w), pulse 1 w z x = w := by
  rw [← sum_Ico_consecutive _ (Nat.sub_le z w) (Nat.le_add_right z w),
    sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,show z-(z-w) = w by omega,
    show z+w-z = w by omega,← sum_add_distrib]
  have val (i : ℕ) (hi : i ∈ range w) : pulse 1 w z (z-w+i) + pulse 1 w z (z+i) = 1 := by
    have ti : (i:ℝ) ≤ w := by exact_mod_cast (mem_range.mp hi).le
    unfold pulse
    rw [Nat.cast_add,Nat.cast_sub lo,Nat.cast_add,abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith)]
    have p : (0:ℝ) ≤ -(↑z-↑w+↑i-↑z)/w := div_nonneg (by linarith) (by positivity)
    have q : -(↑z-↑w+↑i-↑z)/(w:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have r : (0:ℝ) ≤ (↑z+↑i-↑z)/w := div_nonneg (by linarith) (by positivity)
    have s : (↑z+↑i-↑z)/(w:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    push_cast
    rw [max_eq_right (sub_nonneg.mpr q),max_eq_right (sub_nonneg.mpr s),
      min_eq_right (sub_le_self _ p),min_eq_right (sub_le_self _ r)]
    field_simp
    ring
  rw [sum_congr rfl val]
  simp


lemma shifted_area (hw : 0 < w) (lo : w < z) (hi : z+w+h ≤ N) :
    ∑ x ∈ Ico 1 N, pulse 1 w z (x-h) = w := by
  have held : Ico (z-w+h) (z+w+h) ⊆ Ico 1 N := by
    intro i hi'
    simp only [mem_Ico] at hi' ⊢
    omega
  rw [← sum_subset held,← sum_Ico_add']
  · simp only [Nat.add_sub_cancel]
    exact area hw lo.le
  intro i _ bad
  by_contra ne
  have := supported hw ne
  rw [mem_Ico] at bad
  omega

def rent (h w : ℕ) : ℝ := w * (min 1 ((h:ℝ)/w))^2

lemma pulse_sum (hw : 0 < w) (hk : k ≤ 2) (z h : ℕ) (hz : 2*w ≤ z) (S : Finset ℕ) :
    ∑ x ∈ S, (pulse k w z x - pulse k w z (x-h))^2 ≤ 10 * rent h w := by
  let s := fun p => Icc (z+p-2*w) (z+p+2*w)
  let U := s 0 ∪ s h
  have sub (p x) (a : pulse k w z (x-p) ≠ 0) : x ∈ s p := by
    have m := supported hw a
    have := Nat.mul_le_mul_right w hk
    change x ∈ Icc (z+p-2*w) (z+p+2*w)
    rw [mem_Icc]
    omega
  let f := fun x => (pulse k w z x - pulse k w z (x-h))^2
  have inside (x : ℕ) (hx : x ∉ U) : f x = 0 := by
    have a : pulse k w z x = 0 := by
      by_contra ne
      exact hx (mem_union_left _ (sub 0 x ne))
    have b : pulse k w z (x-h) = 0 := by
      by_contra ne
      exact hx (mem_union_right _ (sub h x ne))
    simp [f,a,b]
  have card (p) : (s p).card ≤ 5*w := by
    simp only [s,Nat.card_Icc]
    omega
  have sz : U.card ≤ 10*w := (card_union_le ..).trans (by have := card 0;have := card h; omega)
  change ∑ x ∈ S, f x ≤ _
  calc
    _ = ∑ x ∈ S ∩ U, f x := by
      symm
      apply sum_subset inter_subset_left
      exact fun x hx hn => inside x (fun e => hn (mem_inter.mpr ⟨hx,e⟩))
    _ ≤ ∑ _x ∈ S ∩ U, (min 1 ((h:ℝ)/w))^2 := by
      apply sum_le_sum
      intro x _
      unfold f
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (pulse_diff k w z x h) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,rent,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card (inter_subset_right (s₁:=S))).trans sz

/- At most two summands can change when the supports are disjoint. -/
lemma sparse_diff {T : Finset ℕ} {v : ℕ → ℕ → ℝ}
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ x, v i x ≠ 0 → v j x ≠ 0 → i = j) (x y : ℕ) :
    ((∑ i ∈ T, v i x) - (∑ i ∈ T, v i y))^2 ≤
      2 * ∑ i ∈ T, (v i x - v i y)^2 := by
  let s := fun x => T.filter fun i => v i x ≠ 0
  have small (z) : (s z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,a⟩ := mem_filter.mp hi
    obtain ⟨hj,b⟩ := mem_filter.mp hj
    exact sep i hi j hj z a b
  let U := s x ∪ s y
  have two : U.card ≤ 2 := (card_union_le ..).trans (add_le_add (small _) (small _))
  let g := fun i => v i x - v i y
  have sub : U ⊆ T := union_subset (filter_subset ..) (filter_subset ..)
  have z (i) (hi : i ∈ T) (no : i ∉ U) : g i = 0 := by
    have a : v i x = 0 := of_not_not fun h => no (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    have b : v i y = 0 := of_not_not fun h => no (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    simp [g,a,b]
  rw [← sum_sub_distrib,← sum_subset sub z]
  have c := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  exact c.trans (mul_le_mul (by exact_mod_cast two)
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)) (by positivity) (by norm_num))


/-- Telescoping majorant for the total energy over dyadic widths. -/
def bank (h i : ℕ) : ℝ := 6*h*2^i/(h+2^i)

lemma payment (h i : ℕ) : rent h (2^i) ≤ bank h (i+1) - bank h i := by
  unfold rent bank
  simp only [pow_succ (2:ℝ) i,Nat.cast_pow,Nat.cast_ofNat]
  generalize ew : (2:ℝ)^i = w
  have wp : 0 < w := by rw [← ew]; positivity
  have hp : (0:ℝ) ≤ h := by positivity
  rcases le_total (h:ℝ) w with hle|hle
  · rw [min_eq_right ((div_le_one wp).mpr hle)]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (h:ℝ)) (mul_nonneg
      (sub_nonneg.mpr hle) (show 0 ≤ 4*w+h by positivity))]
  rw [min_eq_left ((one_le_div wp).mpr hle)]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 5*(h:ℝ)+2*w by positivity)]

lemma total {l u : ℕ} (lu : l ≤ u) (h : ℕ) :
    ∑ i ∈ Ico l u, rent h (2^i) ≤ 6 * min (h:ℝ) (2^u) := by
  refine (sum_le_sum (fun i _ => payment h i)).trans ?_
  rw [sum_Ico_sub _ lu]
  refine (sub_le_self _ (show 0 ≤ bank h l by unfold bank; positivity)).trans ?_
  unfold bank
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  apply le_min
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((2:ℝ)^u)]

lemma weighted {l u k : ℕ} (lu : l ≤ u) (hk : k ≤ 2) (z : ℕ → ℕ)
    (big : ∀ i ∈ Ico l u, 2 * 2^i ≤ z i)
    (amp : ℕ → ℝ) (M : ℝ) (a : ∀ i ∈ Ico l u, |amp i| ≤ M)
    (sep : ∀ i ∈ Ico l u, ∀ j ∈ Ico l u, ∀ x,
      pulse k (2^i) (z i) x ≠ 0 → pulse k (2^j) (z j) x ≠ 0 → i = j)
    (h : ℕ) (S : Finset ℕ) :
    let f x := ∑ i ∈ Ico l u, amp i * pulse k (2^i) (z i) x
    ∑ x ∈ S, (f x - f (x-h))^2 ≤ 120 * M^2 * min (h:ℝ) (2^u) := by
  let g (i x : ℕ) := amp i * pulse k (2^i) (z i) x
  have d (x) (_ : x ∈ S) :
      ((∑ i ∈ Ico l u, g i x) - (∑ i ∈ Ico l u, g i (x-h)))^2 ≤
      2 * ∑ i ∈ Ico l u, (g i x - g i (x-h))^2 :=
    sparse_diff (fun i hi j hj y p q => sep i hi j hj y
      (mul_ne_zero_iff.mp p).2 (mul_ne_zero_iff.mp q).2) x (x-h)
  have b (i) (hi : i ∈ Ico l u) :
      ∑ x ∈ S, (g i x - g i (x-h))^2 ≤ M^2 * (10 * rent h (2^i)) := by
    simp only [g,← mul_sub,mul_pow,← mul_sum]
    apply mul_le_mul _ (pulse_sum (by positivity) hk _ _ (big i hi) S)
      (by positivity) (sq_nonneg _)
    rw [← sq_abs (amp i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (a i hi) _
  refine (sum_le_sum d).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum b) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_sum,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (total lu h) (sq_nonneg M)]


end

/- Matching pairs have sums of centers N - 16·2^i. Centers on one
   side are spaced by three times a power of two, keeping unintended
   pairs away from every dyadic sum. -/
structure Grid where
  l : ℕ
  u : ℕ
  P : ℕ
  lu : l ≤ u
  room : 8*(u+1)*2^(u+6) ≤ P

namespace Grid
variable (g : Grid)

def N (g : Grid) := 16*g.P
def space (g : Grid) := 2^(g.u+6)
def band (g : Grid) := Ico g.l g.u
def left (g : Grid) (i : ℕ) := 5*g.P+3*i*g.space
def right (g : Grid) (i : ℕ) := g.N - (g.left i + 16*2^i)

lemma room' : 8*(g.u+1)*g.space ≤ g.P := g.room

lemma width {i} (hi : i ∈ g.band) : 64*2^i ≤ g.space := by
  rw [space,pow_add]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hi).2.le)

lemma size : 8*g.space ≤ g.P := by
  have h := Nat.mul_le_mul_right g.space (by omega : 8 ≤ 8*(g.u+1))
  exact h.trans g.room'

lemma positive : 0 < g.space := by unfold space; positivity

lemma locations {i} (hi : i ∈ g.band) :
    5*g.P ≤ g.left i ∧ g.left i ≤ 6*g.P ∧
    9*g.P ≤ g.right i ∧ g.right i ≤ 11*g.P ∧
    g.left i + g.right i + 16*2^i = g.N := by
  have l : 3*i*g.space ≤ g.P :=
    (Nat.mul_le_mul_right _ (by have := (mem_Ico.mp hi).2;omega)).trans g.room'
  have := g.width hi
  have := g.size
  unfold right left N
  omega

lemma left_mem {i x} (hi : i ∈ g.band) (p : pulse 2 (2^i) (g.left i) x ≠ 0) :
    4*g.P < x ∧ x < 7*g.P := by
  have := supported (by positivity) p
  have := g.width hi
  have := g.size
  have := g.locations hi
  have := g.positive
  omega

lemma right_mem {i x} (hi : i ∈ g.band) (p : pulse 1 (2^i) (g.right i) x ≠ 0) :
    8*g.P < x ∧ x < 12*g.P := by
  have := supported (by positivity) p
  have := g.width hi
  have := g.size
  have := g.locations hi
  have := g.positive
  omega

lemma distance {i j : ℕ} (lt : i < j) :
    g.left i + 3*g.space ≤ g.left j := by
  have h := Nat.mul_le_mul_right g.space (show 3*i+3 ≤ 3*j by omega)
  rw [Nat.add_mul] at h
  unfold left
  omega

lemma left_sep (i) (hi : i ∈ g.band) (j) (hj : j ∈ g.band) (x)
    (a : pulse 2 (2^i) (g.left i) x ≠ 0) (b : pulse 2 (2^j) (g.left j) x ≠ 0) : i = j := by
  have := supported (by positivity) a
  have := supported (by positivity) b
  have := g.width hi
  have := g.width hj
  rcases lt_trichotomy i j with lt|e|lt
  · have := g.distance lt
    omega
  · exact e
  have := g.distance lt
  omega

lemma right_sep (i) (hi : i ∈ g.band) (j) (hj : j ∈ g.band) (x)
    (a : pulse 1 (2^i) (g.right i) x ≠ 0) (b : pulse 1 (2^j) (g.right j) x ≠ 0) : i = j := by
  have := supported (by positivity) a
  have := supported (by positivity) b
  have := g.width hi
  have := g.width hj
  have := g.locations hi
  have := g.locations hj
  rcases lt_trichotomy i j with lt|e|lt
  · have := g.distance lt
    omega
  · exact e
  have := g.distance lt
  omega


def scale (d : ℕ) := d = 0 ∨ ∃ j : ℕ, d = 2^j

lemma aligned {i j x y d : ℕ} (hi : i ∈ g.band) (hj : j ∈ g.band)
    (a : pulse 1 (2^i) (g.right i) x ≠ 0)
    (b : pulse 2 (2^j) (g.left j) y ≠ 0)
    (eq : x+y+d = g.N) (dy : scale d) :
    i = j ∧ d = 16*2^i := by
  have := supported (by positivity) a
  have := supported (by positivity) b
  have := g.width hi
  have := g.width hj
  have := g.locations hi
  have ij : i = j := by
    rcases lt_trichotomy i j with lt|e|lt
    · have := g.distance lt
      omega
    · exact e
    have gap := g.distance lt
    have wid := Nat.pow_le_pow_right (by decide : 0 < 2) lt.le
    have big : g.space ≤ d := by omega
    have dv : g.space ∣ d := by
      rcases dy with rfl|⟨k,rfl⟩
      · exact dvd_zero _
      exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big)
    have dv' : g.space ∣ (g.left i - g.left j) := by
      rw [left,left,Nat.add_sub_add_left]
      exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..)
    have bound := Nat.le_of_dvd (show 0 < d - (g.left i - g.left j) by omega)
      (Nat.dvd_sub dv dv')
    omega
  subst j
  refine ⟨rfl,?_⟩
  rcases dy with rfl|⟨k,rfl⟩
  · omega
  rcases lt_trichotomy k (i+4) with lt|e|lt
  · have m : 2^k ≤ (2:ℕ)^(i+3) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at m
    norm_num at m
    omega
  · rw [e,pow_add,mul_comm];norm_num
  have m : 2^(i+5) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) lt
  rw [pow_add] at m
  norm_num at m
  omega

lemma row {i x y d : ℕ} (hi : i ∈ g.band) (a : pulse 1 (2^i) (g.right i) x ≠ 0)
    (eq : x+y+d = g.N) (dy : scale d) :
    ∑ j ∈ g.band, pulse 2 (2^j) (g.left j) y = if d = 16*2^i then 1 else 0 := by
  rw [sum_eq_single_of_mem i hi]
  · split
    next e =>
      have := supported (by positivity) a
      have := g.locations hi
      exact flat (by positivity) (by omega) (by omega)
    next e => exact of_not_not (fun b => e (g.aligned hi hi a b eq dy).2)
  intro j hj ne
  exact of_not_not (fun b => ne (g.aligned hi hj a b eq dy).1.symm)


def roof (x : ℕ) := ∑ i ∈ g.band, pulse 2 (2^i) (g.left i) x
def core (r : ℕ → ℝ) (x : ℕ) := ∑ i ∈ g.band, r i * pulse 1 (2^i) (g.right i) x
def fieldAt (M : ℝ) (r : ℕ → ℝ) (x : ℕ) := M * (g.roof x + g.core r x)
def sampleSum (r : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ g.band, if d = 16*2^i then r i * (2:ℝ)^i else 0

lemma roof_domain {x} (a : g.roof x ≠ 0) : 4*g.P < x ∧ x < 7*g.P := by
  obtain ⟨i,hi,p⟩ := exists_ne_zero_of_sum_ne_zero a
  exact g.left_mem hi p

lemma core_domain {r x} (a : g.core r x ≠ 0) : 8*g.P < x ∧ x < 12*g.P := by
  obtain ⟨i,hi,p⟩ := exists_ne_zero_of_sum_ne_zero a
  exact g.right_mem hi (mul_ne_zero_iff.mp p).2

lemma field_zero {M r x} (outside : x ≤ 4*g.P ∨ 12*g.P ≤ x) :
    g.fieldAt M r x = 0 := by
  have a : g.roof x = 0 := by by_contra h;have := g.roof_domain h;omega
  have b : g.core r x = 0 := by by_contra h;have := g.core_domain h;omega
  rw [fieldAt,a,b];ring

lemma cross (r : ℕ → ℝ) {p q : ℕ} (b : p+q ≤ g.P) (dy : scale (p+q)) :
    ∑ x ∈ Ico 1 g.N, g.core r (x-p) * g.roof (g.N-x-q) = g.sampleSum r (p+q) := by
  simp only [core,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have row' (x) (hx : x ∈ Ico 1 g.N) :
      r i * pulse 1 (2^i) (g.right i) (x-p) * g.roof (g.N-x-q) =
      (if p+q = 16*2^i then r i else 0)*pulse 1 (2^i) (g.right i) (x-p) := by
    by_cases z : pulse 1 (2^i) (g.right i) (x-p) = 0
    · rw [z];ring
    have loc := g.right_mem hi z
    have eq : (x-p)+(g.N-x-q)+(p+q) = g.N := by unfold N;omega
    rw [roof,g.row hi z eq dy]
    split <;> ring
  have pos := g.locations hi
  have := g.width hi
  have := g.size
  have := g.positive
  rw [sum_congr rfl row',← mul_sum,
    shifted_area (by positivity) (by omega) (by unfold N;omega)]
  push_cast
  split <;> ring

lemma convolve (M : ℝ) (r : ℕ → ℝ) {p q : ℕ} (b : p+q ≤ g.P) (dy : scale (p+q)) :
    ∑ x ∈ Ico 1 g.N, g.fieldAt M r (x-p) * g.fieldAt M r (g.N-x-q) =
    2*M^2 * g.sampleSum r (p+q) := by
  let mixed (p q x : ℕ) := g.core r (x-p)*g.roof (g.N-x-q)
  have point (x) (hx : x ∈ Ico 1 g.N) :
      g.fieldAt M r (x-p) * g.fieldAt M r (g.N-x-q) =
      M^2 * (mixed p q x + mixed q p (g.N-x)) := by
    have lt := (mem_Ico.mp hx).2
    have a : g.roof (x-p) * g.roof (g.N-x-q) = 0 := by
      by_contra ne
      have := g.roof_domain (mul_ne_zero_iff.mp ne).1
      have := g.roof_domain (mul_ne_zero_iff.mp ne).2
      unfold N at *
      omega
    have c : g.core r (x-p) * g.core r (g.N-x-q) = 0 := by
      by_contra ne
      have := g.core_domain (mul_ne_zero_iff.mp ne).1
      have := g.core_domain (mul_ne_zero_iff.mp ne).2
      unfold N at *
      omega
    simp only [mixed,fieldAt,Nat.sub_sub_self lt.le]
    linear_combination M^2 * a + M^2 * c
  have rev : ∑ x ∈ Ico 1 g.N, mixed q p (g.N-x) = ∑ x ∈ Ico 1 g.N, mixed q p x := by
    apply sum_bij' (fun x _ => g.N-x) (fun x _ => g.N-x) <;>
      intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> omega
  rw [sum_congr rfl point,← mul_sum,sum_add_distrib,rev]
  have v : ∑ x ∈ Ico 1 g.N, mixed q p x = g.sampleSum r (p+q) := by
    rw [add_comm p q]
    exact g.cross r (by rwa [add_comm]) (by rwa [add_comm])
  rw [v,show ∑ x ∈ Ico 1 g.N, mixed p q x = _ from g.cross r b dy]
  ring


def signal (M : ℝ) (r : ℕ → ℝ) (x : ℕ) := g.fieldAt M r x - g.fieldAt M r (x-1)
def window (N : ℕ) (a : ℕ → ℝ) (h x : ℕ) := ∑ j ∈ Ioc (x-h) (min x N), a j

lemma telescope (M r) (a b : ℕ) (hle : a ≤ b) :
    ∑ j ∈ Ioc a b, g.signal M r j = g.fieldAt M r b - g.fieldAt M r a := by
  rw [show Ioc a b = Ico (a+1) (b+1) by ext;simp,← sum_Ico_add']
  simp only [signal,Nat.add_sub_cancel]
  exact sum_Ico_sub _ hle

lemma delta (M r h x) :
    window g.N (g.signal M r) h x = g.fieldAt M r x - g.fieldAt M r (x-h) := by
  unfold window
  have e (t) (ht : g.N ≤ t) : g.fieldAt M r t = 0 :=
    g.field_zero (by unfold N at ht;omega)
  rcases le_total x g.N with l|l
  · rw [min_eq_left l]
    exact g.telescope _ _ _ _ (Nat.sub_le ..)
  rw [min_eq_right l,e x l]
  rcases le_total (x-h) g.N with k|k
  · rw [g.telescope _ _ _ _ k,e g.N le_rfl]
  rw [Ioc_eq_empty (not_lt.mpr k),sum_empty,e _ k,sub_zero]

lemma centered (M r) : ∑ j ∈ Icc 1 g.N, g.signal M r j = 0 := by
  rw [show Icc 1 g.N = Ioc 0 g.N by ext; simp; omega,g.telescope _ _ _ _ (Nat.zero_le _),
    g.field_zero (Or.inr (by unfold N;omega)),g.field_zero (Or.inl (Nat.zero_le _)),sub_zero]

lemma margin (M r i) (_hi : i ∈ Icc 1 g.N) (hm : i < g.N/4 ∨ 3*g.N/4 < i) :
    g.signal M r i = 0 := by
  unfold N at hm
  rw [signal,g.field_zero (by omega),g.field_zero (by omega),sub_zero]

lemma sample_at (r : ℕ → ℝ) (j : ℕ) :
    g.sampleSum r (2^j) =
      if g.l+4 ≤ j ∧ j < g.u+4 then r (j-4) * (2:ℝ)^(j-4) else 0 := by
  have cond (i : ℕ) : 2^j = 16 * (2:ℕ)^i ↔ j = i+4 := by
    rw [show 16*(2:ℕ)^i = 2^(i+4) by rw [pow_add,mul_comm];norm_num]
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective.eq_iff
  unfold sampleSum
  simp_rw [cond]
  split
  next e =>
    rw [sum_eq_single_of_mem (j-4) (show j-4 ∈ g.band from mem_Ico.mpr (by omega)),ite_eq_left (by omega)]
    intro i hi ne
    exact ite_eq_right (by omega)
  next e =>
    apply sum_eq_zero
    intro i hi
    have := mem_Ico.mp hi
    exact ite_eq_right (by omega)

lemma probe (M r) {j : ℕ} (ok : 2^j + 2^j ≤ g.P) :
    let f := window g.N (g.signal M r) (2^j)
    ∑ x ∈ Ico 1 g.N, f x * f (g.N-x) =
      2*M^2 * (g.sampleSum r (2^(j+1)) - 2*g.sampleSum r (2^j)) := by
  have dy : scale (2^j) := Or.inr ⟨j,rfl⟩
  have eq : 2^j + 2^j = (2:ℕ)^(j+1) := by rw [pow_succ];omega
  have z : g.sampleSum r 0 = 0 := sum_eq_zero fun i _ => ite_eq_right (by positivity)
  have h0 := g.convolve M r (p:=0) (q:=0) (by omega) (.inl rfl)
  have h1 := g.convolve M r (p:=2^j) (q:=0) (by omega) (by simpa)
  have h2 := g.convolve M r (p:=0) (q:=2^j) (by omega) (by simpa)
  have h3 := g.convolve M r ok (by rw [eq];exact .inr ⟨_,rfl⟩)
  simp only [Nat.sub_zero,zero_add,add_zero,z,eq] at h0 h1 h2 h3
  simp only [delta,sub_mul,mul_sub,sum_sub_distrib]
  rw [h0,h1,h2,h3]
  ring


lemma slope {M r} (hm : 0 ≤ M) (hr : ∀ i ∈ g.band, |r i| ≤ 32)
    (small : 66*M ≤ 2^g.l) (j : ℕ) : |g.signal M r j| ≤ 1 := by
  have tidy (i : ℕ) (hi : i ∈ g.band) :
      |(pulse 2 (2^i) (g.left i) j + r i*pulse 1 (2^i) (g.right i) j) -
       (pulse 2 (2^i) (g.left i) (j-1) + r i*pulse 1 (2^i) (g.right i) (j-1))| ≤
       66/(2:ℝ)^i - 66/(2:ℝ)^(i+1) := by
    have bound (k z : ℕ) :
        |pulse k (2^i) z j - pulse k (2^i) z (j-1)| ≤ 1/(2:ℝ)^i := by
      simpa using (pulse_diff k (2^i) z j 1).trans (min_le_right ..)
    rw [add_sub_add_comm,← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    refine (add_le_add (bound _ _) (mul_le_mul (hr i hi) (bound _ _) (abs_nonneg _)
      (by norm_num))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  have sum : |(g.roof j+g.core r j) - (g.roof (j-1)+g.core r (j-1))| ≤ 66/2^g.l := by
    unfold roof core
    rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum tidy).trans ?_)
    simp only [band, sum_sub_distrib]
    rw [← sub_nonneg]
    have e := sum_Ico_sub (fun i => 66/(2:ℝ)^i) g.lu
    rw [sum_sub_distrib] at e
    linarith [show 0 ≤ 66/(2:ℝ)^g.u by positivity]
  rw [signal,fieldAt,fieldAt,← mul_sub,abs_mul,abs_of_nonneg hm]
  refine (mul_le_mul_of_nonneg_left sum hm).trans ?_
  rw [← mul_div_assoc,div_le_one (by positivity),mul_comm]
  exact small

lemma power {M r} (hm : 0 ≤ M) (hr : ∀ i ∈ g.band, |r i| ≤ 32)
    (h : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, (window g.N (g.signal M r) h x)^2 ≤
      250000 * M^2 * min (h:ℝ) (2^g.u) := by
  have hl := weighted g.lu (k:=2) le_rfl g.left
    (fun i hi => by have := g.locations hi;have := g.width hi;have := g.size;omega)
    (fun _ => M) M (fun _ _ => (abs_of_nonneg hm).le) g.left_sep h S
  have ht := weighted g.lu (k:=1) (by decide) g.right
    (fun i hi => by have := g.locations hi;have := g.width hi;have := g.size;omega)
    (fun i => M*r i) (M*32) (fun i hi => by
      rw [abs_mul,abs_of_nonneg hm];exact mul_le_mul_of_nonneg_left (hr _ hi) hm)
    g.right_sep h S
  let f := fun x => M*g.roof x
  let t := fun x => M*g.core r x
  have e (x) : g.fieldAt M r x = f x + t x := mul_add .. 
  have aux (x) (_ : x ∈ S) : (window g.N (g.signal M r) h x)^2 ≤
      2 * ((f x - f (x-h))^2 + (t x - t (x-h))^2) := by
    rw [delta,e,e]
    nlinarith [sq_nonneg (f x - f (x-h) - (t x - t (x-h)))]
  refine (sum_le_sum aux).trans ?_
  rw [← mul_sum,sum_add_distrib]
  simp only [mul_assoc,← mul_sum] at hl ht
  change ∑ x ∈ S, (f x - f (x-h))^2 ≤ _ at hl
  change ∑ x ∈ S, (t x - t (x-h))^2 ≤ _ at ht
  nlinarith [show 0 ≤ M^2 * min (h:ℝ) (2^g.u) by positivity]

end Grid


namespace Grid
variable (g : Grid)
def mult (d : ℕ → ℝ) (i : ℕ) := 4*d (i+4)

lemma readback {d : ℕ → ℝ} (sup : ∀ j, j < g.l+4 ∨ g.u+4 ≤ j → d j = 0) (j) :
    g.sampleSum (mult d) (2^j) = (2:ℝ)^j / 4 * d j := by
  rw [sample_at]
  split
  next h =>
    have eq : j-4+4 = j := by omega
    rw [mult,eq,show (2:ℝ)^j = 2^(j-4)*2^4 by rw [← pow_add,eq]]
    ring
  next h => rw [sup _ (by omega),mul_zero]

def full (a : ℕ → ℝ) (j : ℕ) :=
  (∑ x ∈ Ico 1 g.N, window g.N a (2^j) x * window g.N a (2^j) (g.N-x)) /
    ((2:ℝ)^j*g.N)

/-- An arbitrary supported sequence can be written into the dyadic
    measurements up to a first difference and a single scale factor. -/
lemma interpolate (M c : ℝ) (hc : M^2 = c*g.N) {d : ℕ → ℝ}
    (sup : ∀ j, j < g.l+4 ∨ g.u+4 ≤ j → d j = 0) (j : ℕ)
    (ok : 2^j + 2^j ≤ g.P) :
    g.full (g.signal M (mult d)) j = c * (d (j+1) - d j) := by
  have n : 0 < g.N := by have := g.positive;have := g.size;unfold N;omega
  unfold full
  rw [g.probe M _ ok,g.readback sup,g.readback sup,hc,pow_succ]
  field_simp
  ring

end Grid

open ShortNoise Reflected
def acc : ℕ → ℝ
  | 0 => 0 | 1 => 1 | _ => 4

def prefixValue (a : ℕ → ℝ) (l j : ℕ) := pack acc a (j-l)
def digits (a : ℕ → ℝ) (l j : ℕ) := if l ≤ j then pack skew a (j-l) else 0

section
variable {m l : ℕ} {a : ℕ → ℝ}

lemma prefix_step (a : ℕ → ℝ) (l j : ℕ) :
    prefixValue a l (j+1) - prefixValue a l j = digits a l j := by
  unfold prefixValue digits
  by_cases lt : j < l
  · rw [ite_eq_right (by omega),Nat.sub_eq_zero_of_le lt,Nat.sub_eq_zero_of_le lt.le,sub_self]
  rw [ite_eq_left (by omega),show j+1-l = j-l+1 by omega]
  generalize j-l = k
  have h := Nat.mod_lt k (by decide : 0 < 4)
  unfold pack
  by_cases e : k % 4 = 3
  · rw [show (k+1) % 4 = 0 by omega,e]
    norm_num [acc,skew]
  rw [show (k+1) % 4 = k % 4 + 1 by omega,show (k+1)/4 = k/4 by omega]
  have t : k % 4 ≤ 2 := by omega
  interval_cases k % 4 <;> norm_num [acc,skew]
  ring

lemma prefix_bound (s : ∀ i, |a i| ≤ 2) (l j : ℕ) : |prefixValue a l j| ≤ 8 := by
  rw [prefixValue,pack,abs_mul]
  have b : |acc ((j-l) % 4)| ≤ 4 := by
    have h := Nat.mod_lt (j-l) (by decide : 0 < 4)
    interval_cases (j-l) % 4 <;> norm_num [acc]
  exact (mul_le_mul (s _) b (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma prefix_sup (z : ∀ i ≥ m, a i = 0) (j : ℕ) (h : j < l ∨ l+4*m ≤ j) :
    prefixValue a l j = 0 := by
  rcases h with b|b
  · simp [prefixValue,pack,Nat.sub_eq_zero_of_le b.le,acc]
  rw [prefixValue,pack,z _ (by omega),zero_mul]


lemma digits_sup (z : ∀ i ≥ m, a i = 0) (j : ℕ) (h : j ∉ Ico l (l+4*m)) :
    digits a l j = 0 := by
  unfold digits
  split
  next e =>
    rw [mem_Ico] at h
    rw [pack,z _ (by omega),zero_mul]
  rfl

variable {J : Finset ℕ} {u : ℕ → ℝ} {c : ℝ}

lemma aggregate (z : ∀ i ≥ m, a i = 0) (inc : Ico l (l+4*m) ⊆ J)
    (form : ∀ i, u i = c * digits a l i) (r : ℕ) :
    ∑ i ∈ J, u i * u (i+r) = c^2 * corr (4*m) (pack skew a) r := by
  have shrink (i) (_ : i ∈ J) (h : i ∉ Ico l (l+4*m)) : u i * u (i+r) = 0 := by
    rw [form,digits_sup z _ h,mul_zero,zero_mul]
  have out (j) (hj : 4*m ≤ j) : pack skew a j = 0 := by
    rw [pack,z _ (by omega),zero_mul]
  rw [← sum_subset inc shrink,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    extend out,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [form,form,digits,digits,ite_eq_left (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left,add_assoc,Nat.add_sub_cancel_left]
  ring

lemma small_corr {N : ℕ} (large : 4*m ≤ N) (z : ∀ i ≥ m, a i = 0)
    (inc : Ico l (l+4*m) ⊆ J) (form : ∀ i, u i = c * digits a l i)
    (q : Q m a ≤ 6 * m * Real.sqrt m) :
    ∑ r ∈ range N, |∑ i ∈ J, u i * u (i+r)| ≤ c^2 * (384*m*Real.sqrt m) := by
  simp_rw [aggregate z inc form,abs_mul,abs_of_nonneg (sq_nonneg c)]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have empty (i) (_ : i ∈ range N) (h : i ∉ range (4*m)) :
      |corr (4*m) (pack skew a) i| = 0 := by
    simp only [mem_range,not_lt] at h
    simp [corr,Nat.sub_eq_zero_of_le h]
  rw [← sum_subset (range_mono large) empty]
  exact (energy z).trans (by linarith)

lemma segment (s : ∀ i, |a i| ≤ 2) (form : ∀ i, u i = c * digits a l i)
    (i j : ℕ) (le : i ≤ j) : (∑ k ∈ Icc i j, u k)^2 ≤ 256*c^2 := by
  have h : ∑ k ∈ Icc i j, u k = c * (prefixValue a l (j+1) - prefixValue a l i) := by
    rw [show Icc i j = Ico i (j+1) by ext;simp,← sum_Ico_sub _ (by omega : i ≤ j+1),mul_sum]
    exact sum_congr rfl (fun k _ => by rw [prefix_step,form])
  have q := (abs_sub _ _).trans (add_le_add (prefix_bound s l (j+1)) (prefix_bound s l i))
  rw [h,mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) q 2).trans (by norm_num)

lemma intervals (s : ∀ i, |a i| ≤ 2) (form : ∀ i, u i = c * digits a l i)
    {F : Finset (ℕ × ℕ)} (sub : ∀ p ∈ F, p.1 ≤ p.2 ∧ Icc p.1 p.2 ⊆ J)
    (dj : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) :
    ∑ p ∈ F, (∑ i ∈ Icc p.1 p.2, u i)^2 ≤ J.card * (256 * c^2) := by
  have start (p) (hp : p ∈ F) : p.1 ∈ Icc p.1 p.2 := mem_Icc.mpr ⟨le_rfl,(sub p hp).1⟩
  have inj : Set.InjOn Prod.fst (↑F : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    by_contra ne
    exact disjoint_left.mp (dj p hp q hq ne) (start p hp) (by rw [e];exact start q hq)
  have limit : F.card ≤ J.card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr (fun p hp => (sub p hp).2 (start p hp)))
  refine (sum_le_card_nsmul _ _ _ (fun p hp => segment s form _ _ (sub p hp).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast limit) (by positivity)


lemma cost (w : Word m (Fin 3)) (inc : Ico l (l+4*m) ⊆ J)
    (form : ∀ i, u i = c * digits (sample amplitude w) l i) (σ : ℕ → ℕ) :
    (m:ℝ)*c ≤ ∑ i ∈ J, |u i + u (σ i)| := by
  let f := fun j => l+4*j
  have inj : Function.Injective f := by intro i j e;unfold f at e;omega
  have sub : (range m).image f ⊆ J := by
    apply image_subset_iff.mpr
    intro j hj
    have := mem_range.mp hj
    exact inc (mem_Ico.mpr (by unfold f;omega))
  calc
    _ = ∑ _j ∈ range m, c := by simp
    _ ≤ ∑ i ∈ (range m).image f, |u i+u (σ i)| := by
      rw [sum_image inj.injOn]
      apply sum_le_sum
      intro j hj
      let t := σ (f j)
      have hj := mem_range.mp hj
      have e : digits (sample amplitude w) l (f j) = amplitude (w ⟨j,hj⟩) := by
        simp [digits,f,pack,sample,hj,skew]
      have bound : 1 ≤ |amplitude (w ⟨j,hj⟩) + digits (sample amplitude w) l t| := by
        by_cases a : t ∈ Ico l (l+4*m)
        · have h := mem_Ico.mp a
          rw [digits,ite_eq_left h.1,pack,sample,dite_eq_left (by omega)]
          exact separated _ _ _ (by omega)
        have z : ∀ i ≥ m, sample amplitude w i = 0 :=
          fun i hi => by simp [sample,not_lt.mpr hi]
        rw [digits_sup z _ a,add_zero]
        unfold amplitude
        split <;> norm_num
      rw [form,form,e,← mul_add,abs_mul]
      exact (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg _) bound)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)


end

/- Integer eighth powers let the amplitudes realize the exponent 5/4
   exactly. A long gap between the active scales and N absorbs the
   logarithm in the window bound. -/
structure Family where
  k : ℕ
  pos : 1 ≤ k

def valid (N : ℕ) := (range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N

namespace Family
variable (t : Family)
def m (t : Family) := t.k^8
def M (t : Family) : ℝ := 2^(50*t.m) * (t.k:ℝ)^5
def amp (t : Family) : ℝ := (t.k:ℝ)^10
lemma mpos : 1 ≤ t.m := Nat.one_le_pow _ _ t.pos
lemma control : t.k ≤ t.m := Nat.le_self_pow (by decide) _
lemma small : t.m ≤ 2^t.m := Nat.lt_two_pow_self.le

def g (t : Family) : Grid where
  l := 60*t.m
  u := 64*t.m
  P := 2^(100*t.m-4)
  lu := by omega
  room := by
    have b := t.mpos
    have e : 8*(64*t.m+1) ≤ (2:ℕ)^(t.m+10) := by
      rw [pow_add]
      norm_num
      have := t.small
      omega
    refine (Nat.mul_le_mul_right _ e).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma count : t.g.N = 2^(100*t.m) := by
  have := t.mpos
  change 16*2^(100*t.m-4) = _
  calc
    _ = 2^4*2^(100*t.m-4) := by norm_num
    _ = _ := by rw [← pow_add,show 4+(100*t.m-4) = 100*t.m by omega]

lemma countR : (t.g.N:ℝ) = 2^(100*t.m) := by rw [t.count];push_cast;rfl

lemma log_bounds : 50*(t.m:ℝ) ≤ Real.log t.g.N ∧ Real.log t.g.N ≤ 100*(t.m:ℝ) := by
  rw [t.countR,Real.log_pow]
  push_cast
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    show 0 < (t.m:ℝ) by exact_mod_cast t.mpos]

lemma big : 16 ≤ t.g.N ∧ 4*t.m ≤ t.g.N := by
  have := t.mpos
  rw [t.count]
  have : 100*t.m < 2^(100*t.m) := Nat.lt_two_pow_self
  omega

lemma mag : t.M^2 = t.amp*t.g.N := by
  rw [M,amp,t.countR,mul_pow,← pow_mul,← pow_mul,show 50*t.m*2 = 100*t.m by omega]
  ring

lemma scale : 66*t.M ≤ 2^t.g.l := by
  change 66*((2:ℝ)^(50*t.m)*(t.k:ℝ)^5) ≤ 2^(60*t.m)
  have h : t.k^5 ≤ t.m := Nat.pow_le_pow_right t.pos (by decide)
  have a : 66*t.k^5 ≤ 2^(t.m+7) := by
    rw [pow_add]
    have := t.small
    norm_num
    omega
  suffices e : 66*((2:ℕ)^(50*t.m)*t.k^5) ≤ 2^(60*t.m) by exact_mod_cast e
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.mpos;omega)

lemma amp_le : t.amp ≤ (t.m:ℝ)^2 := by
  have h : t.k^10 ≤ t.m^2 := by
    rw [m,← pow_mul]
    exact Nat.pow_le_pow_right t.pos (by decide)
  unfold amp
  exact_mod_cast h


lemma included : Ico (t.g.l+4) (t.g.l+4+4*t.m) ⊆ valid t.g.N := by
  intro i hi
  change i ∈ Ico (60*t.m+4) (60*t.m+4+4*t.m) at hi
  rw [mem_Ico] at hi
  have mp := t.mpos
  have d : 100*t.m ≤ 2^(t.m+7) := by
    rw [pow_add]
    have := t.small
    norm_num
    omega
  have le : 100*t.m ≤ 2^i :=
    d.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have guard : 2^i*(100*t.m)^2 ≤ t.g.N := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 2)).trans ?_
    rw [t.count,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by rw [t.count]; have : 100*t.m < 2^(100*t.m) := Nat.lt_two_pow_self;omega),
    ?_,t.log_bounds.2.trans (by exact_mod_cast le),?_⟩
  · rw [t.count,mul_comm,show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast show 1 ≤ t.g.N from by have := t.big;omega))
    t.log_bounds.2 2) (by positivity : (0:ℝ) ≤ 2^i)).trans ?_
  exact_mod_cast guard

lemma valid_card : (valid t.g.N).card ≤ 100*t.m := by
  rw [← card_range (100*t.m)]
  apply card_le_card
  intro i hi
  have a := (mem_filter.mp hi).2.1
  rw [t.count] at a
  have p : (0:ℕ) < 2^i := by positivity
  exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega))

lemma guard {i} (hi : i ∈ valid t.g.N) : 2^i+2^i ≤ t.g.P := by
  have a : 1 ≤ (t.m:ℝ) := by exact_mod_cast t.mpos
  have l := t.log_bounds.1
  have b : 32*2^i ≤ t.g.N := by
    have e : (32:ℝ)*2^i ≤ t.g.N := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (32:ℝ) ≤ Real.log t.g.N ^ 2)
        (by positivity)).trans (mem_filter.mp hi).2.2.2
    exact_mod_cast e
  unfold Grid.N at b
  omega


lemma log_room {h : ℕ} (hp : 1 ≤ h) (le : h ≤ t.g.N) :
    t.amp * min (h:ℝ) (2^t.g.u) ≤ 4*h * Real.log (2*(t.g.N:ℝ)/h)^2 := by
  have p : (0:ℝ) < h := by exact_mod_cast hp
  have q := t.amp_le
  have hm := t.mpos
  by_cases b : h ≤ 2^(80*t.m)
  · have l : (2:ℝ)^(20*t.m) ≤ 2*t.g.N/h := by
      rw [le_div_iff₀ p,t.countR]
      have hb : (h:ℝ) ≤ 2^(80*t.m) := by exact_mod_cast b
      refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^(20*t.m))).trans ?_
      rw [← pow_add,show 20*t.m+80*t.m = 100*t.m by omega]
      linarith [show 0 < (2:ℝ)^(100*t.m) by positivity]
    have e := Real.log_le_log (by positivity) l
    rw [Real.log_pow] at e
    push_cast at e
    have la : (t.m:ℝ) ≤ Real.log (2*t.g.N/h) := by
      nlinarith [Real.log_two_gt_d9,show 0 < (t.m:ℝ) by exact_mod_cast hm]
    refine (mul_le_mul q (min_le_left ..) (by positivity) (sq_nonneg _)).trans ?_
    rw [mul_comm _ (h:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) la 2) p.le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hl : (2:ℝ) ≤ 2*t.g.N/h := by
    rw [le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)
  have l : 1/2 ≤ Real.log (2*t.g.N/h) := by
    linarith [Real.log_le_log (by norm_num) hl,Real.log_two_gt_d9]
  have hh : t.m^2 * 2^t.g.u ≤ h := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t.small 2)).trans ?_
    rw [← pow_mul,← pow_add]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (not_le.mp b).le
    change t.m*2+64*t.m ≤ _
    omega
  refine (mul_le_mul q (min_le_right ..) (by positivity) (sq_nonneg _)).trans ?_
  refine (show (t.m:ℝ)^2 * 2^t.g.u ≤ h by exact_mod_cast hh).trans ?_
  rw [mul_assoc, mul_comm 4, mul_assoc]
  exact le_mul_of_one_le_right p.le (by nlinarith)

lemma energyBound {r} (hr : ∀ i ∈ t.g.band, |r i| ≤ 32) {h : ℕ} (hp : 1 ≤ h)
    (le : h ≤ t.g.N) :
    ∑ x ∈ Icc 1 (2*t.g.N), (Grid.window t.g.N (t.g.signal t.M r) h x)^2 ≤
      1000000*h*t.g.N*Real.log (2*(t.g.N:ℝ)/h)^2 := by
  refine (t.g.power (show 0 ≤ t.M by unfold M;positivity) hr h _).trans ?_
  rw [t.mag]
  nlinarith only [mul_le_mul_of_nonneg_left (t.log_room hp le)
    (show (0:ℝ) ≤ t.g.N by positivity)]


lemma budget : 1000000 * (t.m:ℝ)^4 ≤ 1000000 * Real.log t.g.N ^ 4 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (t.m:ℝ) ≤ Real.log t.g.N by linarith [t.log_bounds.1,Nat.cast_nonneg (α:=ℝ) t.m]) _)
    (by norm_num)

lemma corr_budget :
    t.amp^2 * (384 * t.m * Real.sqrt t.m) ≤ 1000000 * Real.log t.g.N^4 := by
  have r : Real.sqrt t.m = (t.k:ℝ)^4 := by
    rw [m,Nat.cast_pow,show (t.k:ℝ)^8 = ((t.k:ℝ)^4)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  refine le_trans ?_ t.budget
  rw [r]
  unfold amp m
  push_cast
  nlinarith only [show (0:ℝ) ≤ (t.k:ℝ)^32 by positivity]

lemma interval_budget : (valid t.g.N).card * (256*t.amp^2) ≤ 1000000 * Real.log t.g.N^4 := by
  refine le_trans ?_ t.budget
  have b : ((valid t.g.N).card:ℝ) ≤ 100*t.m := by exact_mod_cast t.valid_card
  refine (mul_le_mul_of_nonneg_right b (show 0 ≤ 256*t.amp^2 by positivity)).trans ?_
  unfold amp m
  push_cast
  have p : (t.k:ℝ)^28 ≤ (t.k:ℝ)^32 :=
    pow_le_pow_right₀ (by exact_mod_cast t.pos) (by decide)
  nlinarith only [p,show 0 ≤ (t.k:ℝ)^32 by positivity]

lemma threshold :
    1/1000000 * Real.log t.g.N ^ (9/4:ℝ) ≤ (t.m:ℝ)*t.amp := by
  have p : 0 ≤ Real.log t.g.N :=
    Real.log_nonneg (by exact_mod_cast show 1 ≤ t.g.N from by have := t.big;omega)
  have e : (t.m:ℝ) ^ (9/4:ℝ) = (t.m:ℝ)*t.amp := by
    rw [m,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      show ((8:ℕ):ℝ)*(9/4:ℝ) = ((18:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    unfold amp
    ring
  have f : (100:ℝ)^(9/4:ℝ) ≤ 1000000 :=
    calc
      _ ≤ (100:ℝ)^((3:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1000000 := by rw [Real.rpow_natCast]; norm_num
  have u := Real.rpow_le_rpow p t.log_bounds.2 (by norm_num : (0:ℝ) ≤ 9/4)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at u
  linarith only [u.trans (mul_le_mul_of_nonneg_right f (show 0 ≤ (t.m:ℝ)^(9/4:ℝ) by positivity)),e]


lemma read (a : ℕ → ℝ) (z : ∀ i ≥ t.m, a i = 0) (j : ℕ) :
    (if j ∈ valid t.g.N then t.g.full
      (t.g.signal t.M (Grid.mult (prefixValue a (t.g.l+4)))) j else 0) =
      t.amp * digits a (t.g.l+4) j := by
  split
  next hj =>
    have sup (k) (e : k < t.g.l+4 ∨ t.g.u+4 ≤ k) : prefixValue a (t.g.l+4) k = 0 := by
      apply prefix_sup z
      change k < 60*t.m+4 ∨ 64*t.m+4 ≤ k at e
      change k < 60*t.m+4 ∨ 60*t.m+4+4*t.m ≤ k
      omega
    rw [t.g.interpolate _ _ t.mag sup j (t.guard hj),prefix_step]
  next hj => rw [digits_sup z _ (mt (@t.included j) hj),mul_zero]

end Family
end
end DyadicPackets

open DyadicPackets ShortNoise Reflected

set_option maxHeartbeats 1300000 in

theorem Conjectures.TriangleLogSaving.Ne02 : (open scoped Classical in
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
let mid := fun (a : ℕ → ℝ) (N : ℕ) =>
  ∀ i ∈ Finset.Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0
∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ b : ℕ, ∃ N ≥ max 16 b,
 let L := Real.log N
 ∃ a : ℕ → ℝ, Good a N B ∧ mid a N ∧
 let u := fun i : ℕ => if i ∈ I N then A a N (2^i) N else 0
 (∑ r ∈ Finset.range N, |∑ i ∈ I N, u i*u (i+r)|) ≤ B*L^4 ∧
 (∀ F : Finset (ℕ × ℕ),
   (∀ ij ∈ F, ij.1 ≤ ij.2 ∧ Finset.Icc ij.1 ij.2 ⊆ I N) →
   (∀ ij ∈ F, ∀ kl ∈ F, ij ≠ kl →
     Disjoint (Finset.Icc ij.1 ij.2) (Finset.Icc kl.1 kl.2)) →
   (∑ ij ∈ F, (∑ i ∈ Finset.Icc ij.1 ij.2, u i)^2) ≤ B*L^4) ∧
 ∀ σ : ℕ → ℕ, Set.BijOn σ (↑(I N) : Set ℕ) (↑(I N) : Set ℕ) →
    c*L^(9/4:ℝ) ≤ ∑ i ∈ I N, |u i + u (σ i)|) := by
  classical
  intro D Energy Good A I mid
  refine ⟨1/1000000,1000000,by norm_num,by norm_num,?_⟩
  intro b
  let t : DyadicPackets.Family := ⟨b+1,by omega⟩
  obtain ⟨w,q⟩ := ShortNoise.small average bounded t.m
  let a := sample amplitude w
  let r := Grid.mult (prefixValue a (t.g.l+4))
  let s := t.g.signal t.M r
  have z : ∀ i ≥ t.m, a i = 0 := fun i hi => by simp [a,sample,not_lt.mpr hi]
  have smallA : ∀ i, |a i| ≤ 2 := size bounded w
  have hr (i) (_ : i ∈ t.g.band) : |r i| ≤ 32 := by
    rw [show r i = 4*prefixValue a (t.g.l+4) (i+4) from rfl,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [prefix_bound smallA (t.g.l+4) (i+4)]
  have big : max 16 b ≤ t.g.N := by
    have h : b+1 ≤ t.m := t.control
    have := t.big
    omega
  refine ⟨t.g.N,big,?_⟩
  intro L
  refine ⟨s,⟨fun h hp le => t.energyBound hr hp le,
    fun j _ => t.g.slope (by unfold DyadicPackets.Family.M;positivity) hr t.scale j,
    t.g.centered _ _⟩,t.g.margin _ _,?_⟩
  intro u
  have form (i) : u i = t.amp * digits a (t.g.l+4) i := by
    convert t.read a z i using 1
    dsimp only [u,A]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rfl
  refine ⟨(small_corr t.big.2 z t.included form q).trans t.corr_budget,?_,?_⟩
  · intro F sub dj
    exact (intervals smallA form sub dj).trans t.interval_budget
  intro σ _
  exact t.threshold.trans (cost w t.included form σ)
