import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Energy

open Finset Real
noncomputable section
namespace AsymG

private theorem crossEval {n : ℕ} {X Y : Finset ℕ} (hX : fits n X) (hY : fits n Y)
    (f : ℤ → ℝ) :
    (∑ d ∈ W n, cross X Y d * f d) = ∑ x ∈ X, ∑ y ∈ Y, f ((y:ℤ)-x) := by
  simp only [cross_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hm : (y:ℤ)-x ∈ W n := by
    have := hX x hx
    have := hY y hy
    simp only [W, mem_Icc]
    omega
  simp [ite_mul, hm]

theorem gram {n : ℕ} {X Y : Finset ℕ} (hX : fits n X) (hY : fits n Y) :
    eng n X Y = ∑ d ∈ W n, cross X X d * cross Y Y d := by
  unfold eng cost
  simp only [sq]
  rw [crossEval hX hY, crossEval hX hX]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [cross_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  simp only [show (v:ℤ)-u = (y:ℤ)-x ↔ (v:ℤ)-y = (u:ℤ)-x by omega]

private theorem crossUnion (X Y S : Finset ℕ) (d : ℤ) :
    cross (X ∪ Y) S d ≤ cross X S d + cross Y S d := by
  have eq : cross (X ∪ Y) S d + cross (X ∩ Y) S d = cross X S d + cross Y S d := by
    simp only [cross_sum]
    rw [sum_union_inter]
  exact (le_add_of_nonneg_right (cross_nn (X ∩ Y) S d)).trans_eq eq

private theorem engThree (n : ℕ) (X Y Z S : Finset ℕ) :
    eng n (X ∪ (Y ∪ Z)) S ≤ 3*(eng n X S + eng n Y S + eng n Z S) := by
  unfold eng cost
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have h : cross (X ∪ (Y ∪ Z)) S d ≤ cross X S d + (cross Y S d + cross Z S d) :=
    (crossUnion X _ S d).trans (add_le_add le_rfl (crossUnion Y Z S d))
  refine (pow_le_pow_left₀ (cross_nn _ _ _) h 2).trans ?_
  nlinarith only [sq_nonneg (cross X S d - cross Y S d),
    sq_nonneg (cross X S d - cross Z S d), sq_nonneg (cross Y S d - cross Z S d)]

private theorem engPair {n : ℕ} {X Y : Finset ℕ} (hX : fits n X) (hY : fits n Y) :
    2 * eng n X Y ≤ eng n X X + eng n Y Y := by
  rw [gram hX hY, gram hX hX, gram hY hY, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  nlinarith only [sq_nonneg (cross X X d - cross Y Y d)]

private theorem engSwap {n : ℕ} {X Y : Finset ℕ} (hX : fits n X) (hY : fits n Y) :
    eng n X Y = eng n Y X := by
  rw [gram hX hY, gram hY hX]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gram3 {n : ℕ} {X Y Z : Finset ℕ} (hX : fits n X) (hY : fits n Y) (hZ : fits n Z) :
    eng n (X ∪ (Y ∪ Z)) (X ∪ (Y ∪ Z)) ≤
      100 * (eng n X X + eng n Y Y + eng n Z Z) := by
  have hu : fits n (X ∪ (Y ∪ Z)) := by
    intro x hx
    simp only [mem_union] at hx
    exact hx.elim (hX x) fun h => h.elim (hY x) (hZ x)
  have nn (S : Finset ℕ) : 0 ≤ eng n S S := by
    unfold eng cost
    exact sum_nonneg fun _ _ => sq_nonneg _
  refine (engThree n X Y Z _).trans ?_
  rw [engSwap hX hu, engSwap hY hu, engSwap hZ hu]
  linarith only [engThree n X Y Z X, engThree n X Y Z Y, engThree n X Y Z Z,
    engPair hX hY, engPair hX hZ, engPair hY hX, engPair hY hZ, engPair hZ hX, engPair hZ hY,
    nn X, nn Y, nn Z]

theorem rare {n : ℕ} (g : Room n) {X Y : Finset ℕ} (hX : fits n X) (hY : fits n Y)
    (hs : (X.card:ℝ) ≤ z n 29) (hd : (Y.card:ℝ) ≤ n)
    (hb : ∀ d ∈ W n, d ≠ 0 → cross Y Y d ≤ z n 31) :
    eng n X Y ≤ vol n 88 := by
  have hx : (X.card:ℝ) ≤ n := hs.trans ((g.zm (Nat.zero_le _)).trans_eq g.z0)
  have diag : cross X X 0 * cross Y Y 0 ≤ vol n 89 := by
    calc
      _ ≤ (n:ℝ) * n := mul_le_mul ((le_left X X 0).trans hx) ((le_left Y Y 0).trans hd)
        (cross_nn _ _ _) g.np.le
      _ ≤ (n:ℝ) * n * z n 89 :=
        le_mul_of_one_le_right (by positivity) (g.zim (by decide))
      _ = _ := by simpa only [g.z0] using g.three 0 0 89
  have off : ∑ d ∈ (W n).erase 0, cross X X d * cross Y Y d ≤ vol n 89 := by
    calc
      _ ≤ ∑ d ∈ (W n).erase 0, cross X X d * z n 31 := by
        refine sum_le_sum fun d h => ?_
        obtain ⟨hne,hd'⟩ := mem_erase.mp h
        exact mul_le_mul_of_nonneg_left (hb d hd' hne) (cross_nn _ _ _)
      _ ≤ z n 29 * z n 29 * z n 31 := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((le_total X X _).trans
          (mul_le_mul hs hs (Nat.cast_nonneg _) (g.zp 29).le)) (g.zp 31).le
      _ = _ := g.three 29 29 31
  have hz : (0:ℤ) ∈ W n := by simp [W]
  rw [gram hX hY, ← add_sum_erase _ _ hz]
  refine (add_le_add diag off).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ T n by linarith only [g.big])
    (g.vp 89).le).trans (g.vstep (by decide))

end AsymG
