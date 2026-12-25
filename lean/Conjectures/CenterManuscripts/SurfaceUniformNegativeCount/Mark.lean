import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Tree
namespace Twig
noncomputable section

def Sep (R : ℕ) (P : ℤ → Prop) := ∀ a b, P a → P b → |a-b| < (R : ℤ) → a=b

def twist : ℕ → Path → Path
  | 0, w => w
  | n+1, w => true :: true :: twist n w

lemma twist_add (m n : ℕ) (w : Path) : twist (m+n) w = twist m (twist n w) := by
  induction m with
  | zero => simp [twist]
  | succ m ih => rw [Nat.succ_add, twist, ih, twist]

lemma twist_inj (m : ℕ) : Function.Injective (twist m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    intro w v h
    apply ih
    simpa [twist] using h

def frame (i j k : Fin 3) (w : Path) (z : ℤ) := val ⟨i,j,k,z⟩ w

lemma val_dist (i j k : Fin 3) (w : Path) (z a : ℤ) :
    |frame i j k w z - frame i j k w a| = |z-a| := by
  induction w generalizing i j k z a with
  | nil => simp [frame, val]
  | cons l w ih =>
    cases l <;> simp only [frame, val, go] at ih ⊢ <;> rw [ih] <;> unfold step <;> split_ifs <;> simp only [abs_eq_max_neg] <;> omega

lemma val_twist (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (n : ℕ) (w : Path) (z : ℤ) :
    frame i j 0 (twist n w) z = frame i j 0 w (z + (if i=1 then (n:ℤ) else -(n:ℤ))) := by
  induction n generalizing z with
  | zero => simp [twist]
  | succ n ih =>
    change frame i j 0 (true :: true :: twist n w) _ = _
    simp only [frame, val, go] at ih ⊢
    rw [ih]
    congr 2
    unfold step
    split_ifs <;> omega

lemma cost_mono {x y u v : ℝ} (w : Path) (hx : x ≤ 3*u) (hy : y ≤ 3*v) :
    cost x y w ≤ 3 * cost u v w := by
  induction w generalizing x y u v with
  | nil => rw [cost,cost]; linarith
  | cons i w ih =>
    cases i <;> rw [cost,cost]
    · exact ih (by linarith) hx
    · exact ih (by linarith) hy

lemma cost_twist (x y : ℝ) (n : ℕ) (w : Path) :
    cost x y (twist n w) = cost (x+2*n*y) y w := by
  induction n generalizing x with
  | zero => simp [twist]
  | succ n ih => rw [twist,cost,cost,ih]; push_cast; ring_nf

variable {R : ℕ} {P : ℤ → Prop} {s : State} {x y L : ℝ}

lemma shifted_eq (hP : Sep R P) (hs : Ok s) (hk : s.k = 0)
    {w v : Path} (hw : P (val s w)) (hv : P (val s v)) {m n : ℕ}
    (hm : m < R) (h : n ≤ m) (he : twist m w = twist n v) : m=n := by
  rw [show m=n+(m-n) by omega, twist_add] at he
  have he' := twist_inj n he
  subst v
  obtain ⟨i,j,k,z⟩ := s
  change k = 0 at hk
  subst k
  have hh := val_twist i j hs.2.1 hs.2.2 hs.1 (m-n) w z
  have hd : |val ⟨i,j,0,z⟩ (twist (m-n) w) - val ⟨i,j,0,z⟩ w| = ((m-n : ℕ):ℤ) := by
    change |frame i j 0 (twist (m-n) w) z - frame i j 0 w z| = _
    rw [hh,val_dist]
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  have heq := hP _ _ hv hw (by omega)
  rw [heq, sub_self, abs_zero] at hd
  omega

lemma marked (hR : 1 ≤ R) (hP : Sep R P) (hs : Ok s) (hk : s.k = 0)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : R*y ≤ x) (d : ℕ) :
    cnt P L d s x y ≤ 9 / R * mass L x y := by
  let f (p : Path × Fin R) := twist p.2 p.1
  let A := hits P L d s x y
  have hm : Set.MapsTo f (A ×ˢ Set.univ) (all (3*L) x y) := by
    rintro ⟨w,m⟩ ⟨hw,-⟩
    change cost x y (twist m w) ≤ 3*L
    rw [cost_twist]
    have hm : (m.val:ℝ) ≤ R := by exact_mod_cast m.isLt.le
    exact (cost_mono w (by nlinarith) (by linarith)).trans (mul_le_mul_of_nonneg_left hw.1 (by norm_num))
  have hi : Set.InjOn f (A ×ˢ Set.univ) := by
    rintro ⟨w,m⟩ ⟨hw,-⟩ ⟨v,n⟩ ⟨hv,-⟩ he
    have heq : m = n := by
      apply Fin.ext
      rcases le_total n.val m.val with h|h
      · exact shifted_eq hP hs hk hw.2.2 hv.2.2 m.isLt h he
      · exact (shifted_eq hP hs hk hv.2.2 hw.2.2 n.isLt h he.symm).symm
    subst n
    exact Prod.ext (twist_inj m he) rfl
  obtain ⟨hf,hc⟩ := all_count (3*L) hx hy
  have hh := Set.ncard_le_ncard_of_injOn f (fun _ h => hm h) hi hf
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hh
  have hb := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_mul] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < R)]
  refine (hb.trans hc).trans ?_
  unfold mass
  rw [mul_pow, ← mul_div_assoc]
  norm_num

end
end Twig
