import Mathlib
namespace LingzeTree

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def W (t x : ℕ) := ((Finset.range t).filter (fun i => U i x % 2 = 1)).card
noncomputable def wt (z : ℝ) (n x : ℕ) := z ^ W n x / (1+z)^n
@[simp] lemma uz (x : ℕ) : U 0 x = x := rfl
lemma us (i x : ℕ) : U (i+1) x = T (U i x) := rfl
lemma join (i j x : ℕ) : U (i+j) x = U j (U i x) := by
  induction j with
  | zero => rfl
  | succ j h => rw [← Nat.add_assoc,us,us j,h]

lemma wshift (j x : ℕ) : W (j+1) x = W j (T x) + if x % 2=1 then 1 else 0 := by
  have eq (n y) : W n y = ∑ i ∈ Finset.range n, if U i y % 2 = 1 then 1 else 0 := by
    simp [W,Finset.sum_boole]
  rw [eq,eq,Finset.sum_range_succ']
  have aux (i) : U (i+1) x = U i (T x) := by rw [Nat.add_comm,join];rfl
  simp only [aux,uz]
  rfl

lemma liftMod (i x y : ℕ) (p : x % 2 = y % 2) (h : T x ≡ T y [MOD 2^i]) :
    x ≡ y [MOD 2^(i+1)] := by
  rw [pow_succ']
  have g := h.mul_left' 2
  by_cases hx : x % 2 = 1
  · have fx : 2*T x = 3*x+1 := by unfold T;split <;> omega
    have fy : 2*T y = 3*y+1 := by unfold T;split <;> omega
    rw [fx,fy] at g
    have cop : Nat.Coprime (2 * 2^i) 3 := by
      rw [← pow_succ']
      exact (show Nat.Coprime 2 3 by decide).pow_left _
    exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 1 g)
  · have fx : 2*T x = x := by unfold T;split <;> omega
    have fy : 2*T y = y := by unfold T;split <;> omega
    rwa [fx,fy] at g
/-- A weighted Kraft inequality.  The labels stay fixed as their values move. -/
lemma tree (z : ℝ) (hz : 0 < z) (N : ℕ) (S : Finset ℕ) (d Y : ℕ → ℕ)
    (small : ∀ x ∈ S, d x < N)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Y x ≡ Y y [MOD 2^min (d x) (d y)]) :
    ∑ x ∈ S, wt z (d x) (Y x) ≤ 1 := by
  induction N generalizing S d Y with
  | zero =>
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by have := small x hx;omega
    simp [e]
  | succ N ih =>
    by_cases term : ∃ x ∈ S, d x = 0
    · obtain ⟨x,hx,ex⟩ := term
      have sing : S = {x} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra ne
          exact sep y hy x hx ne (by simp [ex,Nat.ModEq];omega)
        · rintro rfl; exact hx
      rw [sing,Finset.sum_singleton,ex]
      simp [wt,W]
    have pos (x) (hx : x ∈ S) : 0 < d x := Nat.pos_of_ne_zero fun e => term ⟨x,hx,e⟩
    let D (x) := d x - 1
    let P (x) := Y x % 2 = 1
    let Z (x) := T (Y x)
    have branch (U : Finset ℕ) (sub : U ⊆ S)
        (parity : ∀ x ∈ U, ∀ y ∈ U, Y x % 2 = Y y % 2) :
        ∑ x ∈ U, wt z (D x) (Z x) ≤ 1 := by
      apply ih U D Z
      · intro x hx
        have := small x (sub hx)
        have := pos x (sub hx)
        unfold D
        omega
      intro x hx y hy ne eq
      have mx := pos x (sub hx)
      have my := pos y (sub hy)
      apply sep x (sub hx) y (sub hy) ne
      have e : min (d x) (d y) = min (D x) (D y) + 1 := by unfold D;omega
      rw [e]
      exact liftMod _ _ _ (parity x hx y hy) eq
    have odd := branch (S.filter P) (Finset.filter_subset _ _) (by
      intro x hx y hy
      exact Eq.trans (Finset.mem_filter.mp hx).2 (Eq.symm (Finset.mem_filter.mp hy).2))
    have even := branch (S.filter (fun x => ¬ P x)) (Finset.filter_subset _ _) (by
      intro x hx y hy
      have a := (Finset.mem_filter.mp hx).2
      have b := (Finset.mem_filter.mp hy).2
      unfold P at a b
      omega)
    have splitwt (x) (hx : x ∈ S) : (1+z) * wt z (d x) (Y x) =
        (if P x then z else 1) * wt z (D x) (Z x) := by
      have e : d x = D x + 1 := by unfold D;have := pos x hx;omega
      unfold wt Z
      rw [e,wshift,pow_succ (1+z)]
      unfold P
      split <;> simp only [pow_succ, add_zero] <;> field_simp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+z)
    rw [Finset.mul_sum]
    calc
      _ = ∑ x ∈ S, (if P x then z else 1) * wt z (D x) (Z x) := Finset.sum_congr rfl splitwt
      _ = z * (∑ x ∈ S.filter P, wt z (D x) (Z x)) +
          ∑ x ∈ S.filter (fun x => ¬P x), wt z (D x) (Z x) := by
            rw [Finset.mul_sum,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : P x <;> unfold P at hx ⊢ <;> simp [hx] <;> intros <;> omega
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left odd hz.le]
/-- Two rational choices near √3 and (1+√3)/√2 avoid numerical approximation. -/
noncomputable def r : ℝ := 193186 / 100000
noncomputable def z0 : ℝ := 173206 / 100000

lemma compare (n k : ℕ) (h : 2^n < 4*3^k) :
    (1:ℝ) / r^n ≤ 2 * (z0^k / (1+z0)^n) := by
  have hr : 0 < r := by norm_num [r]
  have hz : 0 < z0 := by norm_num [z0]
  have hz2 : (3:ℝ) ≤ z0^2 := by norm_num [z0]
  have cut : (1+z0)^2 ≤ 2*r^2 := by norm_num [z0,r]
  have hb : (2:ℝ)^n < 4*3^k := by exact_mod_cast h
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = ((1+z0)^2)^n := by rw [← pow_mul,← pow_mul,mul_comm n 2]
    _ ≤ (2*r^2)^n := pow_le_pow_left₀ (by positivity) cut _
    _ = 2^n*(r^2)^n := mul_pow _ _ _
    _ ≤ 4*(z0^2)^k*(r^2)^n :=
      mul_le_mul_of_nonneg_right (hb.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hz2 _) (by norm_num))) (by positivity)
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      ring

lemma stronger (S : Finset ℕ) (d : ℕ → ℕ)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % 2^min (d x) (d y) ≠ y % 2^min (d x) (d y))
    (h : ∀ x ∈ S, 2^(d x) < 4*3^(W (d x) x)) :
    (∑ x ∈ S, 1 / r^(d x)) ≤ 2 := by
  have b := tree z0 (by norm_num [z0]) (S.sup d+1) S d id
    (fun _ hx => Nat.lt_succ_of_le (Finset.le_sup hx)) sep
  calc
    _ ≤ ∑ x ∈ S, 2*wt z0 (d x) x := Finset.sum_le_sum fun x hx => compare _ _ (h x hx)
    _ ≤ _ := by rw [← Finset.mul_sum];simpa using mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)

end LingzeTree

theorem Conjectures.Collatz.PeakVariablePrefix : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ (S : Finset ℕ) (d : ℕ → ℕ), (∀ x ∈ S, 0 < x) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % 2 ^ (min (d x) (d y)) ≠ y % 2 ^ (min (d x) (d y))) → ((∀ z : ℝ, 0 < z → (∑ x ∈ S, z ^ (W (d x) x) / (1 + z) ^ (d x)) ≤ 1) ∧ ((∀ x ∈ S, 2 ^ (d x) < 4 * 3 ^ (W (d x) x)) → (∑ x ∈ S, 1 / r ^ (d x)) ≤ 4)))) := by
  intro T X W
  refine ⟨LingzeTree.r,by norm_num [LingzeTree.r],by norm_num [LingzeTree.r],?_⟩
  intro S d _ sep
  refine ⟨fun z hz => ?_, fun h => (LingzeTree.stronger S d sep h).trans (by norm_num)⟩
  exact LingzeTree.tree z hz (S.sup d+1) S d id
    (fun _ hx => Nat.lt_succ_of_le (Finset.le_sup hx)) sep
