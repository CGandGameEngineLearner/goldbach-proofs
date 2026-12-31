import Mathlib

namespace U05CubicLevels
open Filter Topology ComplexConjugate

theorem realEq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ᶠ x : ℝ in cofinite, f x = g x) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (ht.frequently ((h.filter_mono (nhdsNE_le_cofinite _)).frequently))

theorem polar {f g : ℂ → ℂ → ℂ}
    (hf : ∀ a b : ℂ → ℂ, Differentiable ℂ a → Differentiable ℂ b →
      Differentiable ℂ fun t => f (a t) (b t))
    (hg : ∀ a b : ℂ → ℂ, Differentiable ℂ a → Differentiable ℂ b →
      Differentiable ℂ fun t => g (a t) (b t))
    (h : ∀ z, f z (conj z) = g z (conj z)) (z w : ℂ) : f z w = g z w := by
  let A := (z + conj w) / 2
  let B := (conj w - z) * Complex.I / 2
  let a := fun t : ℂ => A + B * t
  let b := fun t : ℂ => conj A + conj B * t
  have ha : Differentiable ℂ a := by unfold a; fun_prop
  have hb : Differentiable ℂ b := by unfold b; fun_prop
  have e := realEq (hf a b ha hb) (hg a b ha hb) (Eventually.of_forall (fun x => by
    have he : b x = conj (a x) := by simp [a,b]
    rw [he,h]))
  have e₁ : a Complex.I = z := by
    unfold a A B
    linear_combination ((conj w - z)/2) * Complex.I_sq
  have e₂ : b Complex.I = w := by
    simp only [b,A,B,map_div₀,map_add,map_mul,map_sub,map_ofNat,starRingEnd_self_apply,
      Complex.conj_I]
    linear_combination ((conj z - w)/2) * Complex.I_sq
  simpa only [e₁,e₂] using congrFun e Complex.I

variable {n : ℕ}

noncomputable def F (f : Fin n → ℂ → ℂ) (z w : ℂ) := ∑ j, f j z * w^j.val

noncomputable def refl (f : Fin n → ℂ → ℂ) (j : Fin n) (w : ℂ) := conj (f j (conj w))

theorem dF {f : Fin n → ℂ → ℂ} (df : ∀ j, Differentiable ℂ (f j))
    (a b : ℂ → ℂ) (da : Differentiable ℂ a) (db : Differentiable ℂ b) :
    Differentiable ℂ fun t => F f (a t) (b t) :=
  Differentiable.fun_sum fun j _ => ((df j).comp da).mul (db.fun_pow j.val)

theorem dR {f : Fin n → ℂ → ℂ} (df : ∀ j, Differentiable ℂ (f j)) (j) :
    Differentiable ℂ (refl f j) := by
  intro w
  have h := (df j (conj w)).conj_conj
  rw [starRingEnd_self_apply] at h
  exact h

theorem coeffs {f : Fin n → ℂ → ℂ} (df : ∀ j, Differentiable ℂ (f j))
    (h : ∀ z, F f z (conj z) = 0) : ∀ j z, f j z = 0 := by
  intro j z
  have hF := polar (g := fun _ _ => 0) (dF df)
    (fun _ _ _ _ => differentiable_const _) h z
  have e : (∑ i, Polynomial.C (f i z) * Polynomial.X ^ i.val) = 0 := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finsetSum,F] using hF x
  have e' := congrArg (fun p : Polynomial ℂ => p.coeff j.val) e
  simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using e'

noncomputable def T : Module.End ℂ (ℂ → ℂ) where
  toFun h w := h (w+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def mode (c : ℂ) (j : ℕ) (w : ℂ) := Complex.exp (c*w) * w^j

theorem gen (c : ℂ) (j : ℕ) : mode c j ∈ T.maxGenEigenspace (Complex.exp c) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let L := T - Complex.exp c • (1 : Module.End ℂ (ℂ → ℂ))
    have e : L (mode c j) = ∑ i ∈ Finset.range j,
        (Complex.exp c * (j.choose i : ℂ)) • mode c i := by
      funext w
      change Complex.exp (c*(w+1)) * (w+1)^j - Complex.exp c * (Complex.exp (c*w)*w^j) = _
      rw [mul_add,mul_one,Complex.exp_add,add_pow,Finset.sum_range_succ,Finset.sum_apply]
      simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,Pi.smul_apply,smul_eq_mul,mode]
      rw [mul_add,show Complex.exp (c*w) * Complex.exp c * w^j = Complex.exp c * (Complex.exp (c*w)*w^j) by ring, add_sub_cancel_right,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have em : L (mode c j) ∈ T.maxGenEigenspace (Complex.exp c) := by
      rw [e]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (ih i (Finset.mem_range.mp hi))
    obtain ⟨k,hk⟩ := (T.mem_maxGenEigenspace _ _).mp em
    exact (T.mem_maxGenEigenspace _ _).mpr ⟨k+1, by rw [pow_succ,mul_apply_eq_comp]; exact hk⟩

noncomputable def E (g : Fin n → ℂ → ℂ) (z w : ℂ) :=
  Complex.exp ((Real.pi:ℂ)*z*w) * F g z w

theorem eig (g : Fin n → ℂ → ℂ) (z : ℂ) :
    E g z ∈ T.maxGenEigenspace (Complex.exp ((Real.pi:ℂ)*z)) := by
  have e : E g z = ∑ j, (g j z) • mode ((Real.pi:ℂ)*z) j.val := by
    funext w
    simp only [E,F,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mode]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (gen _ _)

noncomputable def row (f : Fin n → ℂ → ℂ) (i : Fin n × Fin n × Fin n) (w : ℂ) :=
  w^i.1.val * w^i.2.1.val * refl f i.2.2 w

theorem span (f : Fin n → ℂ → ℂ) (z : ℂ) :
    (fun w => F f z w ^ 2 * F (refl f) w z) ∈ Submodule.span ℂ (Set.range (row f)) := by
  have e : (fun w => F f z w ^ 2 * F (refl f) w z) =
      ∑ i : Fin n, ∑ j, ∑ k : Fin n, (f k z * f j z * z^i.val) • row f (k,j,i) := by
    funext w
    simp only [F,sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,row]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k,j,i),rfl⟩)

theorem vanish {f g : Fin n → ℂ → ℂ} (df : ∀ j, Differentiable ℂ (f j))
    (dg : ∀ j, Differentiable ℂ (g j))
    (h : ∀ z, F f z (conj z) ^ 2 * F (refl f) (conj z) z = E g z (conj z)) :
    ∀ z w, F g z w = 0 := by
  have hp := polar (f := fun z w => F f z w ^ 2 * F (refl f) w z) (g := E g)
    (fun a b da db => ((dF df a b da db).fun_pow 2).mul (dF (dR df) b a db da))
    (fun a b da db => (Complex.differentiable_exp.comp
      (((differentiable_const (Real.pi:ℂ)).mul da).mul db)).mul (dF dg a b da db)) h
  let S := {x : ℝ | E g x ≠ 0}
  let c : S → ℂ := fun x => Complex.exp ((Real.pi:ℂ) * (x.val:ℂ))
  have ci : Function.Injective c := by
    intro x y e
    dsimp [c] at e
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_exp] at e
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero
      (Real.exp_injective (Complex.ofReal_injective e)))
  let r : S → ℂ → ℂ := fun x => E g x.val
  have li : LinearIndependent ℂ r :=
    (T.independent_maxGenEigenspace.comp ci).linearIndependent _ (fun x => eig _ _)
      (fun x => x.property)
  have hs : S.Finite := by
    apply li.finite_of_le_span_finite r (Set.range (row f))
    rintro _ ⟨x,rfl⟩
    have e : r x = (fun w => F f x.val w ^ 2 * F (refl f) w x.val) := (funext (hp x.val)).symm
    rw [e]
    exact span f _
  intro z w
  have he := realEq (dF dg id (fun _ => w) differentiable_id (differentiable_const _))
    (differentiable_const 0) (by
      filter_upwards [hs.compl_mem_cofinite] with x hx
      have e : E g x = 0 := not_ne_iff.mp hx
      have ew := congrFun e w
      simpa [E,Complex.exp_ne_zero] using ew)
  exact congrFun he z

theorem norm2 (z : ℂ) : (‖z‖:ℂ)^2 = z * conj z := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.mul_conj]

theorem cancelG (z a b : ℂ)
    (h : let d := Complex.exp (-(Real.pi:ℂ)*(‖z‖:ℂ)^2/2)
         (‖d*a‖:ℂ)^2 * (d*a) = d*b) :
    a^2 * conj a = Complex.exp ((Real.pi:ℂ)*z*conj z) * b := by
  let d := Complex.exp (-(Real.pi:ℂ)*(‖z‖:ℂ)^2/2)
  have hd : conj d = d := by simp [d,← Complex.exp_conj,map_ofNat]
  have hi : Complex.exp ((Real.pi:ℂ)*z*conj z) * d * d = 1 := by
    unfold d
    rw [← Complex.exp_add,← Complex.exp_add,norm2]
    convert Complex.exp_zero using 2
    ring
  change (‖d*a‖:ℂ)^2 * (d*a) = d*b at h
  rw [norm2,map_mul,hd] at h
  apply mul_left_cancel₀ (show d ≠ 0 from Complex.exp_ne_zero _)
  calc
    _ = d * (a^2 * conj a) * (Complex.exp ((Real.pi:ℂ)*z*conj z) * d * d) := by rw [hi,mul_one]
    _ = Complex.exp ((Real.pi:ℂ)*z*conj z) * (d*a*(d*conj a)*(d*a)) := by ring
    _ = _ := by rw [h]; ring

end U05CubicLevels

open U05CubicLevels ComplexConjugate

theorem Conjectures.EdgePublic.GeoFiniteLandauCubicObstruction : (by
  classical
  exact (∀ (n : ℕ) (f g : Fin (n+1) → ℂ → ℂ),
 (∀ j, Differentiable ℂ (f j) ∧ Differentiable ℂ (g j)) →
 let A := fun (h : Fin (n+1) → ℂ → ℂ) (z : ℂ) =>
  Complex.exp (-(Real.pi:ℂ)*(‖z‖:ℂ)^2/2) *
  ∑ j, h j z * (star z)^j.val
 (∀ z, (‖A f z‖:ℂ)^2 * A f z = A g z) → ∀ j z, f j z = 0)) := by
  classical
  intro n f g d A h
  have hf : ∀ z, F f z (conj z) ^ 2 * F (refl f) (conj z) z = E g z (conj z) := by
    intro z
    have he : F (refl f) (conj z) z = conj (F f z (conj z)) := by
      simp [F,U05CubicLevels.refl,map_sum]
    rw [he]
    exact cancelG z _ _ (h z)
  have hg := vanish (fun j => (d j).1) (fun j => (d j).2) hf
  apply coeffs (fun j => (d j).1)
  intro z
  have ez : F (refl f) (conj z) z = conj (F f z (conj z)) := by simp [F,U05CubicLevels.refl,map_sum]
  have eq := hf z
  rw [ez,E,hg,mul_zero] at eq
  simpa using eq
