import Mathlib

/-! A local energy estimate for a three-term dilation recurrence.
We use the adjoint of a sum of two real multiples of commuting shifts and the identity. -/

namespace Dilation
noncomputable section

variable {I : Type*} [Fintype I]

def size (f : I → ℝ) : ℝ := Real.sqrt (∑ i, (f i)^2)

theorem size_nn (f : I → ℝ) : 0 ≤ size f := Real.sqrt_nonneg _

theorem size_sq (f : I → ℝ) : size f ^ 2 = ∑ i, (f i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pair_le (f g : I → ℝ) : |∑ i, f i * g i| ≤ size f * size g := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _) (size_nn _))
  rw [sq_abs, mul_pow, size_sq, size_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem size_add (f g : I → ℝ) : size (f + g) ≤ size f + size g := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _) (size_nn _))
  rw [size_sq, add_sq, size_sq, size_sq]
  simp only [Pi.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [(le_abs_self _).trans (pair_le f g)]

theorem size_mono (f g : I → ℝ) (h : ∀ i, |f i| ≤ |g i|) : size f ≤ size g := by
  apply le_of_sq_le_sq _ (size_nn _)
  rw [size_sq, size_sq]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i)

theorem size_perm (f : I → ℝ) (s : Equiv.Perm I) : size (fun i => f (s i)) = size f :=
  congrArg Real.sqrt (Equiv.sum_comp s (fun i => (f i)^2))

theorem size_zero {f : I → ℝ} (h : size f = 0) : ∀ i, f i = 0 := by
  intro i
  have hi : (f i)^2 ≤ ∑ j, (f j)^2 :=
    Finset.single_le_sum (f := fun j => (f j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← size_sq, h] at hi
  nlinarith

variable (s t : Equiv.Perm I) (a b : ℝ)

def tri (f : I → ℝ) : I → ℝ := fun i => f i + a * f (s i) + b * f (t i)

theorem transpose (f g : I → ℝ) :
    ∑ i, tri s t a b f i * g i = ∑ i, f i * tri s.symm t.symm a b g i := by
  have h (u : Equiv.Perm I) (c : ℝ) :
      (∑ i, c * f (u i) * g i) = ∑ i, f i * (c * g (u.symm i)) := by
    rw [← Equiv.sum_comp u (fun i => f i * (c * g (u.symm i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Equiv.symm_apply_apply]
    ring
  simp only [tri, add_mul, mul_add, Finset.sum_add_distrib, h]

omit [Fintype I] in
theorem swap_tri (hc : Function.Commute s t) (f : I → ℝ) :
    tri s.symm t.symm a b (tri s t a b f) = tri s t a b (tri s.symm t.symm a b f) := by
  have aux (u v : Equiv.Perm I) (h : Function.Commute u v) (i : I) :
      u (v.symm i) = v.symm (u i) := by
    apply v.injective
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  funext i
  simp only [tri, aux s t hc, aux t s hc.symm, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]
  ring

theorem balanced (hc : Function.Commute s t) (f : I → ℝ) :
    size (tri s.symm t.symm a b f) = size (tri s t a b f) := by
  have h := transpose s t a b f (tri s t a b f)
  rw [swap_tri s t a b hc] at h
  have h' := transpose s.symm t.symm a b f (tri s.symm t.symm a b f)
  simp only [Equiv.symm_symm] at h'
  simpa [size, sq] using congrArg Real.sqrt (h'.trans h.symm)

theorem normal_solution (g : I → ℝ) :
    ∃ u, tri s.symm t.symm a b (tri s t a b u) = tri s.symm t.symm a b g := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun u => tri s.symm t.symm a b (tri s t a b u)
      map_add' := by intro a b; ext; simp only [tri, Pi.add_apply]; ring
      map_smul' := by intro c v; ext; simp [tri]; ring }
  change tri s.symm t.symm a b g ∈ LinearMap.range L
  by_contra hn
  obtain ⟨φ, hφ, hv⟩ := Submodule.exists_le_ker_of_notMem hn
  let e (i j : I) : ℝ := if i = j then 1 else 0
  let z := fun i => φ (e i)
  have repr (f : I → ℝ) : φ f = ∑ i, f i * z i := by
    have h : (∑ i, f i • e i) = f := by
      ext j
      simp [Finset.sum_apply, e]
    conv => lhs; rw [← h]
    simp [z, map_sum]
  have hz : φ (tri s.symm t.symm a b (tri s t a b z)) = 0 :=
    hv (LinearMap.mem_range_self L z)
  rw [repr, transpose] at hz
  simp only [Equiv.symm_symm] at hz
  have hb : size (tri s t a b z) = 0 := by
    unfold size
    simp only [sq, hz, Real.sqrt_zero]
  apply hφ
  rw [repr, transpose]
  simp only [Equiv.symm_symm, size_zero hb, mul_zero, Finset.sum_const_zero]

/-- Take a preimage of the adjoint output with no increase in energy. -/
theorem dual (hc : Function.Commute s t) (g : I → ℝ) :
    ∃ h, tri s t a b h = tri s.symm t.symm a b g ∧ size h ≤ size g := by
  obtain ⟨u, hu⟩ := normal_solution s t a b g
  refine ⟨tri s.symm t.symm a b u, (swap_tri s t a b hc u).symm.trans hu, ?_⟩
  rw [balanced s t a b hc]
  have he : size (tri s t a b u)^2 ≤ size (tri s t a b u) * size g := by
    rw [size_sq]
    simp only [sq]
    rw [transpose, hu, ← transpose]
    exact (le_abs_self _).trans (pair_le _ _)
  nlinarith [size_nn g]

end
end Dilation

namespace Dilation
noncomputable section

variable {I : Type*}

/-- Bound on the change of a weight in one lattice direction. -/
def Step (s : Equiv.Perm I) (w b : I → ℝ) : Prop :=
  ∀ i, |w (s i) - w i| ≤ b i ∧ b (s i) = b i

variable {s t : Equiv.Perm I} {w b c : I → ℝ}

theorem Step.rev (h : Step s w b) : Step s.symm w b := by
  intro i
  have ⟨h₁,h₂⟩ := h (s.symm i)
  rw [Equiv.apply_symm_apply] at h₁ h₂
  exact ⟨by rw [abs_sub_comm, h₂]; exact h₁, h₂.symm⟩

variable [Fintype I]

theorem size_three (u v y : I → ℝ) :
    size (fun i => u i + v i + y i) ≤ size u + size v + size y :=
  (size_add (u + v) y).trans (by gcongr; exact size_add _ _)

theorem contract {a : ℝ} (ha : |a| ≤ 1) (f : I → ℝ) :
    size (fun i => a * f i) ≤ size f := by
  apply size_mono
  intro i
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)

theorem size_tri (s t : Equiv.Perm I) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (f : I → ℝ) : size (tri s t a b f) ≤ 3 * size f := by
  have h := size_three f (fun i => a * f (s i)) (fun i => b * f (t i))
  have p := contract ha (fun i => f (s i))
  have q := contract hb (fun i => f (t i))
  rw [size_perm] at p q
  exact h.trans (by linarith)

theorem Step.flux (h : Step s w b) (f : I → ℝ) :
    size (fun i => (w (s i) - w i) * f (s i)) ≤ size (b*f) := by
  rw [← size_perm (b*f) s]
  apply size_mono
  intro i
  rw [abs_mul, Pi.mul_apply, abs_mul, (h i).2]
  exact mul_le_mul_of_nonneg_right ((h i).1.trans (le_abs_self _)) (abs_nonneg _)

theorem Step.back (h : Step s w b) (f : I → ℝ) :
    size (fun i => (w i - w (s i)) * f (s i)) ≤ size (b*f) := by
  refine le_trans (size_mono _ _ ?_) (h.flux f)
  intro i
  rw [abs_mul, abs_mul, abs_sub_comm]

theorem weighted_tri {α β : ℝ} (ha : |α| ≤ 1) (hb₀ : |β| ≤ 1)
    (hs : Step s w b) (ht : Step t w c) (f : I → ℝ) :
    size (w * tri s t α β f) ≤ size (tri s t α β (w*f)) + size (b*f) + size (c*f) := by
  have h := size_three (tri s t α β (w*f)) (fun i => α * ((w i-w (s i))*f (s i)))
    (fun i => β * ((w i-w (t i))*f (t i)))
  have he : w * tri s t α β f = fun i => tri s t α β (w*f) i +
      α * ((w i-w (s i))*f (s i)) + β * ((w i-w (t i))*f (t i)) := by
    ext; simp only [tri, Pi.mul_apply]; ring
  rw [he]
  exact h.trans (add_le_add (add_le_add le_rfl ((contract ha _).trans (hs.back f))) ((contract hb₀ _).trans (ht.back f)))

theorem tri_weighted {α β : ℝ} (ha : |α| ≤ 1) (hb₀ : |β| ≤ 1)
    (hs : Step s w b) (ht : Step t w c) (f : I → ℝ) :
    size (tri s t α β (w*f)) ≤ size (w * tri s t α β f) + size (b*f) + size (c*f) := by
  have h := size_three (w * tri s t α β f) (fun i => α * ((w (s i)-w i)*f (s i)))
    (fun i => β * ((w (t i)-w i)*f (t i)))
  have he : tri s t α β (w*f) = fun i => (w * tri s t α β f) i +
      α * ((w (s i)-w i)*f (s i)) + β * ((w (t i)-w i)*f (t i)) := by
    ext; simp only [tri, Pi.mul_apply]; ring
  rw [he]
  exact h.trans (add_le_add (add_le_add le_rfl ((contract ha _).trans (hs.flux f))) ((contract hb₀ _).trans (ht.flux f)))

theorem weighted_balance {α β : ℝ} (ha : |α| ≤ 1) (hb₀ : |β| ≤ 1)
    (hc : Function.Commute s t)
    (hs : Step s w b) (ht : Step t w c) (f : I → ℝ) :
    size (w * tri s.symm t.symm α β f) ≤
    size (w * tri s t α β f) + 2 * (size (b*f) + size (c*f)) := by
  have h := weighted_tri ha hb₀ hs.rev ht.rev f
  rw [balanced s t α β hc] at h
  linarith only [h, tri_weighted ha hb₀ hs ht f]

theorem weighted_growth {α β : ℝ} (ha : |α| ≤ 1) (hb₀ : |β| ≤ 1)
    (hs : Step s w b) (ht : Step t w c)
    (hb : ∀ i, |b i| ≤ |w i|) (he : ∀ i, |c i| ≤ |w i|) (f : I → ℝ) :
    size (w * tri s t α β f) ≤ 5 * size (w*f) := by
  have aux (z : I → ℝ) (hz : ∀ i, |z i| ≤ |w i|) :
      size (z*f) ≤ size (w*f) := by
    apply size_mono
    intro i
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
  linarith only [weighted_tri ha hb₀ hs ht f, size_tri s t ha hb₀ (w*f), aux b hb, aux c he]

end
end Dilation

namespace Dilation
noncomputable section
variable {I : Type*} {s t : Equiv.Perm I} {x y : I → ℝ}

structure Grid (s t : Equiv.Perm I) (x y : I → ℝ) (o : I) : Prop where
  comm : Function.Commute s t
  xo : x o = 1
  yo : y o = 1
  xp : ∀ i, 1 ≤ x i
  yp : ∀ i, 1 ≤ y i
  sx : ∀ i, |x (s i) - x i| ≤ 1
  sy : ∀ i, y (s i) = y i
  tx : ∀ i, x (t i) = x i
  ty : ∀ i, |y (t i) - y i| ≤ 1

variable {o : I}

theorem Grid.flip (d : Grid s t x y o) : Grid t s y x o :=
  ⟨d.comm.symm, d.yo, d.xo, d.yp, d.xp, d.ty, d.tx, d.sy, d.sx⟩

theorem Grid.step (d : Grid s t x y o) : Step s (x*y) y := by
  intro i
  refine ⟨?_, d.sy i⟩
  simp only [Pi.mul_apply, d.sy, ← sub_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ y i by linarith [d.yp i])]
  exact (mul_le_mul_of_nonneg_right (d.sx i) (by linarith [d.yp i])).trans_eq (one_mul _)

theorem Grid.dom (d : Grid s t x y o) (i : I) : |y i| ≤ |(x*y) i| := by
  rw [Pi.mul_apply, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) ((d.xp i).trans (le_abs_self _))

variable [Fintype I]

theorem Grid.coord (d : Grid s t x y o) {a b : ℝ}
    (ha₀ : |a| ≤ 1) (hb₀ : |b| ≤ 1) (g h : I → ℝ)
    (he : tri s t a b h = tri s.symm t.symm a b g) (hh : size h ≤ 1)
    (hx : size (x*g) ≤ 1) : size (x * tri s.symm t.symm a b h) ≤ 7 := by
  have hs : Step s x 1 := fun i => ⟨d.sx i,rfl⟩
  have ht : Step t x 0 := fun i => ⟨by simp [d.tx],rfl⟩
  have h₁ := weighted_balance ha₀ hb₀ d.comm hs ht h
  rw [he, one_mul, zero_mul] at h₁
  have h₂ := weighted_growth ha₀ hb₀ hs.rev ht.rev
    (fun i => (show |(1 : I → ℝ) i| ≤ |x i| by
      simpa using (d.xp i).trans (le_abs_self _)))
    (fun i => by simp) g
  have hu : size (0 : I → ℝ) = 0 := by simp [size]
  linarith

omit [Fintype I] in
theorem tri_swap (s t : Equiv.Perm I) (a b : ℝ) (f : I → ℝ) : tri s t a b f = tri t s b a f := by
  ext
  simp only [tri]
  ring

theorem Grid.kernel (d : Grid s t x y o) {a b : ℝ}
    (ha₀ : |a| ≤ 1) (hb₀ : |b| ≤ 1) (g h : I → ℝ)
    (he : tri s t a b h = tri s.symm t.symm a b g) (hh : size h ≤ 1)
    (hx : size (x*g) ≤ 1) (hy : size (y*g) ≤ 1) (hw : size ((x*y)*g) ≤ 1) :
    size ((x*y) * tri s.symm t.symm a b (tri s.symm t.symm a b h)) ≤ 53 := by
  have ax := d.coord ha₀ hb₀ g h he hh hx
  have ay := d.flip.coord hb₀ ha₀ g h (by rw [tri_swap t s b a, tri_swap t.symm s.symm b a, he]) hh hy
  rw [tri_swap t.symm s.symm b a] at ay
  have ht : Step t (x*y) x := by rw [mul_comm]; exact d.flip.step
  have hdom : ∀ i, |x i| ≤ |(x*y) i| := by rw [mul_comm]; exact d.flip.dom
  have grow := weighted_growth ha₀ hb₀ d.step.rev ht.rev d.dom hdom
  have h₁ := weighted_balance ha₀ hb₀ d.comm d.step ht (tri s.symm t.symm a b h)
  rw [← swap_tri s t a b d.comm, he] at h₁
  linarith only [h₁, ax, ay, grow g, grow (tri s.symm t.symm a b g), hw]

theorem Grid.evaluate (d : Grid s t x y o) {a b : ℝ}
    (ha₀ : |a| ≤ 1) (hb₀ : |b| ≤ 1) (f : I → ℝ)
    (hsrc : size (fun i => tri s.symm t.symm a b f i / (x*y) i) ≤ 5) :
    |tri s t a b (tri s t a b (tri s t a b f)) o| ≤ 265 := by
  classical
  let g : I → ℝ := fun i => if i = o then 1 else 0
  have hg : size g ≤ 1 := by simp [size, g]
  have hx : x * g = g := by ext i; by_cases h : i = o <;> simp [g,h,d.xo]
  have hy : y * g = g := by ext i; by_cases h : i = o <;> simp [g,h,d.yo]
  obtain ⟨h, he, hh⟩ := dual s t a b d.comm g
  have hk := d.kernel ha₀ hb₀ g h he (hh.trans hg) (by rwa [hx]) (by rwa [hy])
    (by rwa [mul_assoc, hy, hx])
  let v := tri s.symm t.symm a b (tri s.symm t.symm a b h)
  have eff : tri s t a b (tri s t a b (tri s t a b f)) o =
      ∑ i, (tri s.symm t.symm a b f i / (x*y) i) * ((x*y)*v) i := by
    calc
      _ = ∑ i, tri s t a b (tri s t a b (tri s t a b f)) i * g i := by simp [g]
      _ = ∑ i, tri s.symm t.symm a b f i * v i := by
        have ha := transpose s.symm t.symm a b (tri s t a b (tri s t a b f)) h
        simp only [Equiv.symm_symm] at ha
        rw [transpose, ← he, ← ha]
        rw [swap_tri s t a b d.comm, swap_tri s t a b d.comm, transpose, transpose]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hp : (x*y) i ≠ 0 :=
          mul_ne_zero (by linarith [d.xp i] : x i ≠ 0) (by linarith [d.yp i] : y i ≠ 0)
        rw [Pi.mul_apply (x*y), ← mul_assoc, div_mul_cancel₀ _ hp]
  rw [eff]
  exact (pair_le _ _).trans ((mul_le_mul hsrc hk (size_nn _) (by norm_num)).trans (by norm_num))

end
end Dilation

namespace Dilation
noncomputable section
open Finset

abbrev Side (n : ℕ) := Fin (n+n+1)
abbrev Sheet (n : ℕ) := Side n × Side n

def w (n i : ℕ) : ℝ := (((n-i)+(i-n) : ℕ) : ℝ) + 1

theorem w_lb (n i : ℕ) : 1 ≤ w n i := by
  unfold w
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem w_step (n : ℕ) (i : Side n) :
    |w n ((finRotate _ i).val) - w n i.val| ≤ 1 := by
  rw [coe_finRotate]
  split
  · subst i
    simp [w, Fin.val_last]
  · unfold w
    rw [abs_le]
    constructor <;> linarith only [show
      ((((n-(i.val+1))+(i.val+1-n) : ℕ) : ℝ)) ≤
        (((n-i.val)+(i.val-n) : ℕ) : ℝ) + 1 by exact_mod_cast (by omega :
          n-(i.val+1)+(i.val+1-n) ≤ n-i.val+(i.val-n)+1), show
      (((n-i.val)+(i.val-n) : ℕ) : ℝ) ≤
        (((n-(i.val+1))+(i.val+1-n) : ℕ) : ℝ) + 1 by exact_mod_cast (by omega :
          n-i.val+(i.val-n) ≤ n-(i.val+1)+(i.val+1-n)+1)]

private theorem sum_half (m : ℕ) :
    ∑ i ∈ range m, (1 / ((i : ℝ)+1))^2 ≤ 2 := by
  let a := fun j : ℕ => 2 / ((j : ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range m, (a i - a (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold a
      push_cast
      field_simp
      linarith
    _ = a 0 - a m := sum_range_sub' a m
    _ ≤ 2 := by unfold a; simp; positivity

theorem sum_side (n : ℕ) : ∑ i : Side n, (1 / w n i.val)^2 ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / w n i)^2),
    show n+n+1 = (n+1)+n by omega, sum_range_add]
  have h : (∑ i ∈ range (n+1), (1/w n i)^2) ≤ 2 := by
    calc
      _ = ∑ i ∈ range (n+1), (1/(((n+1-1-i : ℕ) : ℝ)+1))^2 := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        unfold w
        rw [show (n-i)+(i-n) = n+1-1-i by omega]
      _ ≤ 2 := (sum_range_reflect (fun i => (1/((i:ℝ)+1))^2) (n+1)).le.trans (sum_half _)
  have h' : (∑ i ∈ range n, (1/w n (n+1+i))^2) ≤ 2 := by
    refine le_trans (sum_le_sum ?_) (sum_half n)
    intro i _
    unfold w
    rw [show (n-(n+1+i))+(n+1+i-n) = i+1 by omega]
    push_cast
    gcongr
    linarith
  linarith

def dx (n : ℕ) : Equiv.Perm (Sheet n) := (finRotate _).prodCongr (Equiv.refl _)
def dy (n : ℕ) : Equiv.Perm (Sheet n) := (Equiv.refl _).prodCongr (finRotate _)
def centre (n : ℕ) : Side n := ⟨n, by omega⟩
def wx (n : ℕ) (p : Sheet n) := w n p.1.val
def wy (n : ℕ) (p : Sheet n) := w n p.2.val

theorem square (n : ℕ) : Grid (dx n) (dy n) (wx n) (wy n) (centre n, centre n) :=
  ⟨fun _ => rfl, by simp [centre, wx, w], by simp [centre, wy, w],
    fun i => w_lb _ _, fun i => w_lb _ _, fun i => w_step n i.1,
    fun _ => rfl, fun _ => rfl, fun i => w_step n i.2⟩

end
end Dilation

namespace Dilation
noncomputable section
open Finset

private theorem edge_bound {x y z a : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2*a^2 ≤ z) (hc : a^2 ≤ 1 ∨ x = z ∨ y = z) :
    (a / (x*y))^2 ≤ (1/x)^2 * (1/y)^2 +
      ((1/x)^2 + (1/y)^2) / (2*z) := by
  field_simp
  rcases hc with h|rfl|rfl
  · nlinarith [mul_le_mul_of_nonneg_left h hz.le, sq_nonneg x, sq_nonneg y]
  · nlinarith [mul_le_mul_of_nonneg_left ha hx.le, sq_nonneg y]
  · nlinarith [mul_le_mul_of_nonneg_left ha hy.le, sq_nonneg x]

theorem square_mass (n : ℕ) (a : Sheet n → ℝ)
    (hall : ∀ p, 2 * (a p)^2 ≤ (n : ℝ) + 1)
    (hint : ∀ i j : Side n, i ≠ 0 → j ≠ 0 → (a (i,j))^2 ≤ 1) :
    size (fun i => a i / (wx n * wy n) i) ≤ 5 := by
  let v := fun i : Side n => (1 / w n i.val)^2
  have h : (∑ i, v i) ≤ 4 := sum_side n
  have h0 : 0 ≤ ∑ i, v i := sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : ((Fintype.card (Side n) : ℝ) * ∑ i, v i) /
      (2 * ((n : ℝ) + 1)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    unfold Side
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [size_sq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Side n, ∑ j : Side n, (v i * v j +
        (v i + v j) / (2*((n : ℝ)+1))) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hx : 0 < w n i.val := lt_of_lt_of_le zero_lt_one (w_lb n _)
      have hy : 0 < w n j.val := lt_of_lt_of_le zero_lt_one (w_lb n _)
      refine edge_bound hx hy (by positivity) (hall (i,j)) ?_
      by_cases hi : i = 0
      · right; left; simp [hi,wx,w]
      by_cases hj : j = 0
      · right; right; simp [hj,wy,w]
      exact Or.inl (hint i j hi hj)
    _ = (∑ i, v i)^2 + ((Fintype.card (Side n) : ℝ) * ∑ i, v i) /
        (2*((n : ℝ)+1)) + ((Fintype.card (Side n) : ℝ) * ∑ i, v i) /
        (2*((n : ℝ)+1)) := by
      simp only [sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul, sum_const,
        card_univ, nsmul_eq_mul, add_div]
      ring
    _ ≤ _ := by nlinarith

end
end Dilation

/-! A finite test rules out bounded solutions on the whole lattice. -/
namespace Dilation
noncomputable section

def forward (f : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := f i j + f (i+1) j + f i (j+1)

def stepSum (a b : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  f i j + a * f (i+1) j + b * f i (j+1)

def tile (n : ℕ) (f : ℤ → ℤ → ℝ) (p : Sheet n) : ℝ :=
  f ((p.1.val : ℤ)-n) ((p.2.val : ℤ)-n)

def room (n k : ℕ) (p : Sheet n) : Prop :=
  p.1.val+k ≤ n+n ∧ p.2.val+k ≤ n+n

variable {a b : ℝ}

theorem room.step {n k : ℕ} {p : Sheet n} (h : room n (k+1) p) (f : ℤ → ℤ → ℝ) :
    tri (dx n) (dy n) a b (tile n f) p = tile n (stepSum a b f) p ∧
    room n k p ∧ room n k (dx n p) ∧ room n k (dy n p) := by
  unfold room at *
  simp only [tri, dx, dy, tile, stepSum, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  have h₁ : p.1 ≠ Fin.last (n+n) := by
    intro h₁
    have hv := congrArg Fin.val h₁
    rw [Fin.val_last] at hv
    omega
  have h₂ : p.2 ≠ Fin.last (n+n) := by
    intro h₂
    have hv := congrArg Fin.val h₂
    rw [Fin.val_last] at hv
    omega
  rw [coe_finRotate_of_ne_last h₁, coe_finRotate_of_ne_last h₂]
  push_cast
  simp only [add_sub_right_comm]
  exact ⟨trivial, by constructor <;> omega, by constructor <;> omega, by constructor <;> omega⟩

theorem room.three {n : ℕ} {p : Sheet n} (h : room n 3 p) (f : ℤ → ℤ → ℝ) :
    let Q := tri (dx n) (dy n) a b
    Q (Q (Q (tile n f))) p = tile n (stepSum a b (stepSum a b (stepSum a b f))) p := by
  intro Q
  have aux (u : Sheet n) (hu : room n 2 u) :
      Q (Q (tile n f)) u = tile n (stepSum a b (stepSum a b f)) u := by
    obtain ⟨hv,ha,hb,hc⟩ := hu.step (a:=a) (b:=b) (stepSum a b f)
    rw [← hv]
    change Q (tile n f) u + a * Q (tile n f) (dx n u) + b * Q (tile n f) (dy n u) = _
    unfold Q
    rw [(ha.step f).1, (hb.step f).1, (hc.step f).1]
    rfl
  obtain ⟨hv,ha,hb,hc⟩ := h.step (a:=a) (b:=b) (stepSum a b (stepSum a b f))
  rw [← hv]
  change Q (Q (tile n f)) p + a * Q (Q (tile n f)) (dx n p) + b * Q (Q (tile n f)) (dy n p) = _
  rw [aux _ ha, aux _ hb, aux _ hc]
  rfl

theorem back {n : ℕ} {i : Side n} (h : i ≠ 0) :
    (((finRotate _).symm i).val : ℤ) - n = (i.val : ℤ) - n - 1 := by
  have hi : i.val ≠ 0 := by intro h0; exact h (Fin.ext h0)
  rw [coe_finRotate_symm_of_ne_zero h]
  omega

/-- Any bounded function on the plane lattice with backward three-term
sums of magnitude at most one satisfies a forward test on just ten samples. -/
theorem plane_contract (ha : |a| ≤ 1) (hb' : |b| ≤ 1)
    (f : ℤ → ℤ → ℝ) (M : ℝ) (hb : ∀ i j, |f i j| ≤ M)
    (hp : ∀ i j, |f i j + a * f (i-1) j + b * f i (j-1)| ≤ 1) :
    |stepSum a b (stepSum a b (stepSum a b f)) 0 0| ≤ 265 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (18 * M ^ 2 + 3)
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3 : ℝ) ≤ n by nlinarith [sq_nonneg M])
  have hw : size (fun p => tri (dx n).symm (dy n).symm a b (tile n f) p /
      (wx n * wy n) p) ≤ 5 := by
    apply square_mass
    · intro p
      have he (i : Sheet n) : |tile n f i| ≤ M := hb _ _
      have hev (q : ℝ) (hq : |q| ≤ 1) (i : Sheet n) : |q * tile n f i| ≤ M := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans ((one_mul _).le.trans (he i))
      have ht : |tri (dx n).symm (dy n).symm a b (tile n f) p| ≤ 3 * M := by
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add ((abs_add_le _ _).trans (add_le_add (he _) (hev a ha _))) (hev b hb' _)).trans ?_
        linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hsq
      nlinarith
    · intro i j hi hj
      change (f ((i.val : ℤ)-n) ((j.val : ℤ)-n) +
        a * f ((((finRotate _).symm i).val : ℤ)-n) ((j.val : ℤ)-n) +
        b * f ((i.val : ℤ)-n) ((((finRotate _).symm j).val : ℤ)-n))^2 ≤ 1
      rw [back hi, back hj]
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hp
        ((i.val : ℤ)-n) ((j.val : ℤ)-n)) 2
  have h := (square n).evaluate ha hb' (tile n f) hw
  have hr : room n 3 (centre n, centre n) := by
    simp only [room, centre]; constructor <;> omega
  have he := hr.three (a:=a) (b:=b) f
  dsimp only at he
  rw [he] at h
  simpa [tile, centre] using h

theorem plane_bound (f : ℤ → ℤ → ℝ) (M : ℝ) (hb : ∀ i j, |f i j| ≤ M)
    (hp : ∀ i j, |f i j + f (i-1) j + f i (j-1)| ≤ 1) :
    |forward (forward (forward f)) 0 0| ≤ 265 := by
  have one : |(1 : ℝ)| ≤ 1 := by norm_num
  simpa only [stepSum, forward, one_mul] using
    plane_contract one one f M hb (by simpa only [one_mul] using hp)

end
end Dilation

/-! An integer certificate for escape in a divide-and-conquer recursion. -/

namespace Dilation
noncomputable section

def sweep (g : ℕ → ℤ) (n : ℕ) := g n + g (2*n) + g (3*n)

def test (g : ℕ → ℤ) : ℕ → ℤ := sweep (sweep (sweep g))

def lifted (x : ℝ) (g : ℕ → ℤ) (m : ℕ) (i j : ℤ) :=
  (g ⌊(m:ℝ)*2^i*3^j⌋₊ : ℝ) / x

theorem forward_lift {x : ℝ} {g : ℕ → ℤ} {m : ℕ}
    (i j : ℕ) :
    forward (lifted x g m) i j = lifted x (sweep g) m i j := by
  let v := m * 2^i * 3^j
  have h₀ : (m:ℝ)*2^(i:ℤ)*3^(j:ℤ) = ↑v := by simp [v]
  have h₁ : (m:ℝ)*2^((i:ℤ)+1)*3^(j:ℤ) = ↑(2*v) := by
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
    push_cast
    simp only [v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
    ring
  have h₂ : (m:ℝ)*2^(i:ℤ)*3^((j:ℤ)+1) = ↑(3*v) := by
    rw [zpow_add₀ (by norm_num : (3:ℝ) ≠ 0), zpow_one]
    push_cast
    simp only [v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
    ring
  simp only [forward, lifted, h₀, h₁, h₂, Nat.floor_natCast, sweep, Int.cast_add, add_div]

theorem lift_test (x : ℝ) (g : ℕ → ℤ) (m : ℕ) :
    forward (forward (forward (lifted x g m))) 0 0 = (test g m : ℝ) / x := by
  have aux {p q : ℤ → ℤ → ℝ} (h : ∀ i j : ℕ, p i j = q i j) (i j : ℕ) :
      forward p i j = forward q i j := by
    simp only [forward, ← Int.natCast_succ, h]
  have h := aux (aux (forward_lift (x := x) (g := g) (m := m))) 0 0
  rw [aux (forward_lift (g := sweep g)) 0 0, forward_lift 0 0] at h
  simpa [test, lifted] using h

theorem lift_back (x : ℝ) (g : ℕ → ℤ) (m : ℕ)
    (i j : ℤ) :
    let n := ⌊(m:ℝ)*2^i*3^j⌋₊
    lifted x g m i j + lifted x g m (i-1) j + lifted x g m i (j-1) =
      ((g n + g (n/2) + g (n/3) : ℤ) : ℝ) / x := by
  have h₁ : (m:ℝ)*2^(i-1)*3^j = (m:ℝ)*2^i*3^j / 2 := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]; ring
  have h₂ : (m:ℝ)*2^i*3^(j-1) = (m:ℝ)*2^i*3^j / 3 := by
    rw [zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0), zpow_one]; ring
  simp only [lifted, h₁, h₂, Nat.floor_div_ofNat, Int.cast_add, add_div]

/-- If the three-term error stays small, one large ten-point stencil
certifies that the original sequence escapes every bounded interval. -/
theorem escape {g : ℕ → ℤ} {d : ℤ} (hd : 0 < d)
    (herr : ∀ n, |g n + g (n/2) + g (n/3)| ≤ d)
    (m : ℕ) (hit : 265 * d < |test g m|) :
    ∀ R : ℤ, ∃ n, R < |g n| := by
  intro R
  by_contra! hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h := plane_bound (lifted d g m) ((R : ℝ) / d)
    (fun i j => by
      rw [lifted, abs_div, abs_of_pos hd']
      apply div_le_div_of_nonneg_right _ hd'.le
      exact_mod_cast hb _)
    (fun i j => by
      rw [lift_back, abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul]
      exact_mod_cast herr _)
  rw [lift_test, abs_div, abs_of_pos hd', div_le_iff₀ hd'] at h
  exact (not_le_of_gt hit) (by exact_mod_cast h)

end
end Dilation

/-! A continuous family of finite witnesses on the two-scale lattice. -/

namespace Dilation
noncomputable section

def location (m : ℕ) (i j : ℤ) : ℝ := (m : ℝ) * 2^i * 3^j

def damp (d : ℝ) (m : ℕ) (g : ℕ → ℤ) (s : ℝ) (i j : ℤ) : ℝ :=
  lifted d g m i j / location m i j ^ s

def vary (u : ℝ → ℤ → ℤ → ℝ) (s : ℝ) :=
  stepSum (1 / (2:ℝ)^s) (1 / (3:ℝ)^s) (u s)

def signal (d : ℝ) (m : ℕ) (g : ℕ → ℤ) (s : ℝ) : ℝ :=
  vary (vary (vary (damp d m g))) s 0 0

variable {m : ℕ} {g : ℕ → ℤ}

theorem location_pos (hm : 0 < m) (i j : ℤ) : 0 < location m i j := by
  unfold location
  positivity

private theorem vary_cont {u : ℝ → ℤ → ℤ → ℝ}
    (hu : ∀ i j, Continuous fun s => u s i j) (i j : ℤ) :
    Continuous fun s => vary u s i j := by
  unfold vary stepSum
  have h (x : ℝ) (hx : 0 < x) : Continuous fun s : ℝ => 1 / x^s :=
    continuous_const.div (Real.continuous_const_rpow hx.ne')
      (fun s => (Real.rpow_pos_of_pos hx s).ne')
  exact ((hu i j).add ((h 2 (by norm_num)).mul (hu _ _))).add
    ((h 3 (by norm_num)).mul (hu _ _))

theorem signal_cont (d : ℝ) (hm : 0 < m) (g : ℕ → ℤ) :
    Continuous (signal d m g) := by
  have h (i j : ℤ) : Continuous fun s => damp d m g s i j := by
    have hp := location_pos hm i j
    exact continuous_const.div (Real.continuous_const_rpow hp.ne')
      (fun s => (Real.rpow_pos_of_pos hp s).ne')
  exact vary_cont (vary_cont (vary_cont h)) 0 0

theorem signal_zero (d : ℝ) (m : ℕ) (g : ℕ → ℤ) :
    signal d m g 0 = (test g m : ℝ) / d := by
  rw [← lift_test d g m]
  simp only [signal, vary, stepSum, damp, Real.rpow_zero, div_one, one_mul, forward]

def crop (g : ℕ → ℤ) (N n : ℕ) := if n ≤ N then g n else 0

private def agrees (k : ℕ) (u v : ℝ → ℤ → ℤ → ℝ) : Prop :=
  ∀ s (i j : ℕ), i+j ≤ k → u s i j = v s i j

private theorem agree_step {u v : ℝ → ℤ → ℤ → ℝ} {k : ℕ} (h : agrees (k+1) u v) :
    agrees k (vary u) (vary v) := by
  intro s i j hij
  simp only [vary, stepSum, ← Int.natCast_succ]
  rw [h s i j (by omega), h s (i+1) j (by omega), h s i (j+1) (by omega)]

theorem signal_crop (d : ℝ) {N : ℕ} (hn : 27*m ≤ N) (s : ℝ) :
    signal d m (crop g N) s = signal d m g s := by
  have h : agrees 3 (damp d m (crop g N)) (damp d m g) := by
    intro t i j hij
    have he : (m : ℝ)*2^(i:ℤ)*3^(j:ℤ) = ↑(m * 2^i * 3^j) := by simp
    have hb : m * 2^i * 3^j ≤ N := by
      calc
        _ ≤ m * 3^i * 3^j := by gcongr; norm_num
        _ = m * 3^(i+j) := by rw [mul_assoc, pow_add]
        _ ≤ m * 3^3 := by gcongr
        _ ≤ N := by simpa [Nat.mul_comm] using hn
    simp only [damp, lifted, he, Nat.floor_natCast, crop, ite_eq_left hb]
  exact agree_step (agree_step (agree_step h)) s 0 0 le_rfl

theorem damp_back {s d : ℝ} (hm : 0 < m) (g : ℕ → ℤ) (i j : ℤ) :
    let n := ⌊location m i j⌋₊
    damp d m g s i j + 1 / (2:ℝ)^s * damp d m g s (i-1) j +
      1 / (3:ℝ)^s * damp d m g s i (j-1) =
      ((g n + g (n/2) + g (n/3) : ℤ) : ℝ) / d / location m i j ^ s := by
  have h₂ : location m (i-1) j = location m i j / 2 := by
    unfold location
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
    ring
  have h₃ : location m i (j-1) = location m i j / 3 := by
    unfold location
    rw [zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0), zpow_one]
    ring
  have scale (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
      1 / y^s * (z / (x/y)^s) = z / x^s := by
    rw [Real.div_rpow hx.le hy.le]
    field_simp
  dsimp only
  unfold damp
  rw [h₂, h₃, scale _ _ _ (location_pos hm i j) (by norm_num),
    scale _ _ _ (location_pos hm i j) (by norm_num), ← add_div, ← add_div,
    lift_back]
  rfl

end
end Dilation

/-! An absolute three-step test gives a power-sized error on every scale.
No complex zeros or assumptions on the growth of the sequence are needed. -/

namespace Dilation
noncomputable section
open Filter Topology

variable {m N : ℕ} {g : ℕ → ℤ} {d : ℤ} {s : ℝ}

private theorem damp_bounded (d : ℝ) (hm : 0 < m) (hz : g 0 = 0) (N : ℕ) (hs : 0 ≤ s) :
    ∃ M, ∀ i j, |damp d m (crop g N) s i j| ≤ M := by
  let W := fun k => |(g k : ℝ) / d|
  let M := ∑ k ∈ Finset.range (N+1), W k
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨M, fun i j => ?_⟩
  let x := location m i j
  have hx : 0 < x := location_pos hm i j
  let n := ⌊x⌋₊
  change |(crop g N n : ℝ) / d / x ^ s| ≤ M
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  by_cases h : n ≤ N
  · rw [crop, ite_eq_left h]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simpa [hn, hz] using hM
    have h₁ : 1 ≤ x := le_trans (by exact_mod_cast hn : (1 : ℝ) ≤ ↑n) (Nat.floor_le hx.le)
    refine (div_le_self (abs_nonneg _) (Real.one_le_rpow h₁ hs)).trans ?_
    exact Finset.single_le_sum (f := W) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · simpa [crop,h] using hM

private theorem crop_small (hd : 0 < d) (hz : g 0 = 0) (hs : 0 < s)
    (herr : ∀ n, |g n + g (n/2) + g (n/3)| ≤ d)
    (small : ∀ k, N/3 ≤ k → k ≤ N → 2 * |(g k : ℝ)| ≤ d * (k:ℝ)^s)
    (n : ℕ) :
    |(crop g N n : ℝ) + crop g N (n/2) + crop g N (n/3)| ≤ d * (n:ℝ)^s := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  by_cases h : n ≤ N
  · simp only [crop, ite_eq_left h, ite_eq_left (show n/2 ≤ N by omega),
      ite_eq_left (show n/3 ≤ N by omega)]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [hz, Real.zero_rpow hs.ne']
    have hp := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ ↑n) hs.le
    have := mul_le_mul_of_nonneg_left hp hd'.le
    rw [mul_one] at this
    exact le_trans (by exact_mod_cast herr n : |(g n:ℝ) + g (n/2) + g (n/3)| ≤ d) this
  have aux (k : ℕ) (h₁ : N/3 ≤ k) (h₂ : k ≤ n) :
      2 * |(crop g N k : ℝ)| ≤ d * (n:ℝ)^s := by
    by_cases h₃ : k ≤ N
    · rw [crop, ite_eq_left h₃]
      exact (small k h₁ h₃).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₂) hs.le) hd'.le)
    · rw [crop, ite_eq_right h₃]
      simp only [Int.cast_zero, abs_zero, mul_zero]
      positivity
  rw [crop, ite_eq_right h, Int.cast_zero, zero_add]
  exact (abs_add_le _ _).trans (by
    linarith only [aux (n/2) (by omega) (by omega), aux (n/3) (by omega) (by omega)])

private theorem small_signal (hd : 0 < d) (hm : 0 < m) (hz : g 0 = 0) (hs : 0 < s)
    (herr : ∀ n, |g n + g (n/2) + g (n/3)| ≤ d)
    (hn : 27*m ≤ N)
    (small : ∀ k, N/3 ≤ k → k ≤ N → 2 * |(g k : ℝ)| ≤ d * (k:ℝ)^s) :
    |signal d m g s| ≤ 265 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have weight (x : ℝ) (hx : 1 ≤ x) : |1/x^s| ≤ 1 := by
    have h := Real.one_le_rpow hx hs.le
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one h
  obtain ⟨M,hM⟩ := damp_bounded d hm hz N hs.le
  rw [← signal_crop d hn]
  apply plane_contract (weight 2 (by norm_num)) (weight 3 (by norm_num)) _ M hM
  intro i j
  rw [damp_back hm]
  have hx := location_pos hm i j
  have hw := Real.rpow_pos_of_pos hx s
  simp only [Int.cast_add, abs_div, abs_of_pos hw, abs_of_pos hd', div_le_iff₀ hw,
    div_le_iff₀ hd', one_mul]
  rw [mul_comm _ (d:ℝ)]
  exact (crop_small hd hz hs herr small _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx.le) hs.le) hd'.le)

/-- A finite certificate rules out subpower behaviour even on individual
multiplicative windows. The exponent is uniform over all their endpoints. -/
theorem power_window (hd : 0 < d) (hz : g 0 = 0)
    (herr : ∀ n, |g n + g (n/2) + g (n/3)| ≤ d)
    (hm : 0 < m) (hit : 265*d < |test g m|) :
    ∃ s : ℝ, 0 < s ∧ ∀ N : ℕ, 27*m ≤ N →
      ∃ k : ℕ, N/3 ≤ k ∧ k ≤ N ∧ (d:ℝ) * (k:ℝ)^s < 2 * |(g k : ℝ)| := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : 265 < |signal d m g 0| := by
    rw [signal_zero, abs_div, abs_of_pos hd', lt_div_iff₀ hd']
    exact_mod_cast hit
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 265 < |signal d m g s| :=
    (((signal_cont d hm g).abs.tendsto 0).eventually
      (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hh⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨s,hs,?_⟩
  intro N hn
  by_contra! small
  exact hh.not_ge (small_signal hd hm hz hs herr hn small)

end
end Dilation
