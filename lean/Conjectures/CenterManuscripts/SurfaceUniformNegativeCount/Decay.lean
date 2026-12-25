import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Mark
namespace Twig
noncomputable section

def Bound (P : ℤ → Prop) (L : ℝ) (d : ℕ) (b : ℝ) :=
  ∀ (s : State) (x y : ℝ) (m : ℕ), Ok s → 1 ≤ y → y ≤ x → x ≤ 2*y → d ≤ m →
    cnt P L m s x y ≤ b * mass L x y

variable {P : ℤ → Prop} {L x y b : ℝ} {d m R : ℕ} {s : State}

lemma mass_nn (L : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ mass L x y := by
  have : 0 < x := by linarith
  have : 0 < y := by linarith
  unfold mass
  positivity

lemma followT (H : Bound P L d b) (hs : Ok s) (hy : 1 ≤ y) (hxy : y ≤ x)
    (n : ℕ) (hn : d+n ≤ m) :
    ∃ t : State, Ok t ∧ t.k = s.k ∧
      cnt P L m s x y ≤ b * mass L x y +
        (cnt P L (m-n) t (x+n*y) y - b * mass L (x+n*y) y) := by
  induction n generalizing m s x with
  | zero => exact ⟨s,hs,rfl,by simp⟩
  | succ n ih =>
    have hx := hy.trans hxy
    obtain ⟨t,ht,hk,hc⟩ := ih (m := m-1) hs.goT (show y ≤ x+y by linarith) (by omega)
    refine ⟨t,ht,hk,?_⟩
    have hf := H _ (x+y) x (m-1) hs.goF hx (by linarith) (by linarith) (by omega)
    have hb := branch (P := P) (s := s) (L := L) hx hy (show m-1 < m by omega)
    rw [show m-(n+1)=m-1-n by omega, Nat.cast_succ, show x + ((n:ℝ)+1)*y = x+y+n*y by ring,
      ← splitM L hx hy]
    linarith

lemma transfer (H : Bound P L d b) (hb : 0 ≤ b) (hs : Ok s)
    (hy : 1 ≤ y) (hxy : y ≤ x) (hx3 : x ≤ 3*y)
    {N : ℕ} (hN : 1 ≤ N) (hm : d+N ≤ m) :
    cnt P L m s x y ≤ (b + 3/N) * mass L x y := by
  obtain ⟨t,ht,-,hc⟩ := followT H hs hy hxy N hm
  have hx : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hn : (0:ℝ) < N := by positivity
  have hz : 1 ≤ x+N*y := by nlinarith
  have h1 := trivial_count P L (m-N) t hz hy
  have h2 := mul_nonneg hb (mass_nn L hz hy)
  have h3 : mass L (x+N*y) y ≤ 3/N * mass L x y := by
    unfold mass
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx3 (show 0 ≤ L^2 * N by positivity),
      mul_nonneg (sq_nonneg L) hx.le]
  linarith

def steps (R : ℕ) := 100 * R^2

lemma good_start (hR : 1 ≤ R) (hP : Sep R P) (H : Bound P L d b) (hb : 20/R ≤ b)
    (hs : Ok s) (hk : s.k = 0) (hy : 1 ≤ y) (hxy : y ≤ x) (hm : d+R ≤ m) :
    cnt P L m s x y ≤ (b - 100/(steps R:ℝ)) * mass L x y := by
  obtain ⟨t,ht,hk',hc⟩ := followT H hs hy hxy R hm
  have hx : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hz : 1 ≤ x+R*y := by nlinarith
  have how := marked (L := L) hR hP ht (hk'.trans hk) hz hy (by linarith) (m-R)
  have h1 : mass L x y ≤ 2*R * mass L (x+R*y) y := by
    unfold mass
    field_simp
    have hh : x+(R:ℝ)*y ≤ 2*R*x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg L)]
  have h2 : 100/(steps R:ℝ) * (2*R) ≤ b - 9/R := by
    simp only [steps, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have : 100/((100:ℝ)*R^2) * (2*R) = 2/(R:ℝ) := by field_simp
    rw [this]
    rw [div_eq_mul_inv] at hb
    simp only [div_eq_mul_inv]
    linarith [show 0 ≤ (R:ℝ)⁻¹ by positivity]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100/(steps R:ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 (mass_nn L hz hy)
  linarith

lemma useF (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ 2*y) {n N : ℕ}
    (hm : n < m) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (ht : cnt P L n (go s true) (x+y) y ≤ (b + 3/N) * mass L (x+y) y)
    (hf : cnt P L n (go s false) (x+y) x ≤ (b - a/N) * mass L (x+y) x)
    (hh : 3*c+9 ≤ a) :
    cnt P L m s x y ≤ (b-c/N) * mass L x y := by
  have h1 : mass L x y ≤ 3 * mass L (x+y) x := by
    have : 0 < x := by linarith
    have : 0 < y := by linarith
    unfold mass
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg L)]
  have h2 : 3*(c/N+3/(N:ℝ)) ≤ a/N := by
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (mass_nn L (by linarith : 1 ≤ x+y) hx)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c/N+3/(N:ℝ))
  have h5 := mul_nonneg (by positivity : 0 ≤ 3/(N:ℝ)) (mass_nn L (by linarith : 1 ≤ x+y) hx)
  have hb := congrArg (fun t => (b+3/N)*t) (splitM L hx hy)
  
  linarith [branch (P := P) (L := L) (s := s) hx hy hm]

end
end Twig
