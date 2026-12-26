import Conjectures.TriangleLogSaving.Ra01.Budget
import Conjectures.TriangleLogSaving.Ra01.Projection
import Conjectures.TriangleLogSaving.Ra01.Safety

namespace RAOne.LB
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] [Nonempty ι]

def cov (B : ι → ι → ℝ) (T : ι → ℝ) (j l : ι) :=
  dotCol B j l - T j * T l / Fintype.card ι

def test (X : ι → ι → ℝ) (T : ι → ℝ) (k : ℕ) (a r : ℝ) :=
  deviation X (fun j => 1 / T j ^ k) a r

variable {B Q H : ι → ι → ℝ} {T : ι → ℝ}

lemma test_nonneg (s : ∀ j, ∑ i, B i j = T j) (h : Blocks B H) (k : ℕ) (a : ℝ) :
    0 ≤ test (cov B T) T k a (size H - 1) := by
  have hx : cov B T = LB.dotCol (remove B T) := by
    funext j l; exact (removed_dot s j l).symm
  rw [test, hx, ← h.rank, ← err_size _ _ (h.keeps s)]
  unfold size
  positivity

lemma Balanced.test_first (s : Balanced B Q T) (h : Blocks B H)
    {a : ℝ} (ha : 0 ≤ a) (y : ι → ℝ) (hy : ∑ i, y i = 0) :
    ∑ j, T j * push Q y j ^ 2 ≤
      (a + √(test (cov B T) T 1 a (size H - 1))) * ∑ i, y i ^ 2 := by
  have hx : cov B T = LB.dotCol (remove B T) := by
    funext j l; exact (removed_dot s.mass j l).symm
  rw [test, hx]
  refine le_trans ?_ (s.gram_est h _ ha hy)
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [show push B y j = T j * push Q y j from s.scale_push y j]
  have ht := s.pos j
  field_simp

lemma Balanced.test_second (s : Balanced B Q T) (h : Blocks B H)
    {a : ℝ} (ha : 0 ≤ a) (y : ι → ℝ) (hy : ∑ i, y i = 0) :
    ∑ j, push Q y j ^ 2 ≤
      (a + √(test (cov B T) T 2 a (size H - 1))) * ∑ i, y i ^ 2 := by
  have hx : cov B T = LB.dotCol (remove B T) := by
    funext j l; exact (removed_dot s.mass j l).symm
  rw [test, hx]
  refine le_trans ?_ (s.gram_est h _ ha hy)
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [show push B y j = T j * push Q y j from s.scale_push y j]
  have ht := s.pos j
  field_simp

variable {P : Plan}

theorem Plan.Valid.feasible (h : P.Valid) (hm : P.m = Fintype.card ι)
    (s : Balanced B Q T) (hs : Blocks B H) (f : ι → ℝ)
    (hd : ∀ i, P.d ≤ rowsum B i) {v w J l x e : ℝ}
    (hv : test (cov B T) T 1 P.a (size H-1) = v)
    (hw : test (cov B T) T 2 P.b (size H-1) = w)
    (hl : lost (clip P.B T) = l)
    (hj : budget P.z P.a B Q f = J) (he : 0 ≤ e)
    (hp : 0 < P.score x J v w l e) :
    ∃ W, Witness Q W ∧ exp (-(P.μ+2)) * P.score x J v w l e ≤
      exp (-(P.μ+x)-price Q W) := by
  have h0 : 0 ≤ v := (test_nonneg s.mass hs 1 P.a).trans_eq hv
  have h1 : 0 ≤ w := (test_nonneg s.mass hs 2 P.b).trans_eq hw
  have h2 : 0 ≤ J := by
    rw [← hj]; exact sum_nonneg fun i _ => penalty_nonneg h.hz _ _ _
  have h3 : 0 ≤ l := by
    rw [← hl]; exact sum_nonneg fun j _ => sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨_,hu,hy,hc⟩ := h.positive h0 h1 he h2 hp
  have norm := h.safe h1 (add_nonneg (sqrt_nonneg _) h3) hu hy hc
  have ht := s.test_first hs h.ha
  have hk := s.test_second hs h.hb
  rw [hv] at ht
  rw [hw] at hk
  have hd' : ∀ i, P.z ≤ rowsum B i - P.a := fun i => sub_le_sub (hd i) le_rfl
  have hu' := hu
  rw [← hl] at hu'
  rw [hm, ← hl, ← hj] at norm
  obtain ⟨W,hW,hw'⟩ := s.adjust h.ha h.hB.le (add_nonneg h.hb (sqrt_nonneg _))
    (sqrt_nonneg _) hd' ht hk f hu' norm
  rw [hl,hj] at hw'
  exact ⟨W,hW,h.payout h0 h1 he hu hw' le_rfl⟩

end
end RAOne.LB
