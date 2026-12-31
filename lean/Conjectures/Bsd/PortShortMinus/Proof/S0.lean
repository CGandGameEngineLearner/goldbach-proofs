import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Goldbach.Bsd386Hasse
import Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCountingA
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis

-- Frobenius
section
noncomputable section
open Real Conjectures.Bsd.SeedEc Conjectures.Bsd.SeedTests.Window
namespace ShortFrob
abbrev reduce (a b : ℤ) (p : Nat.Primes) : WeierstrassCurve (ZMod p.val) :=
  (shortCurve a b).map (Int.castRingHom (ZMod p.val))
theorem smooth (a b : ℤ) (p : Nat.Primes) (h5 : 5 ≤ p.val)
    (hd : ¬ (p.val : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) : (reduce a b p).Δ ≠ 0 := by
  have hΔ : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  simp only [reduce, WeierstrassCurve.map_Δ, hΔ, eq_intCast]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h16 : ¬ (p.val : ℤ) ∣ -16 := by
    intro h
    have : (p.val : ℤ) ∣ 16 := (dvd_neg).mp h
    have h' : p.val ∣ 2 ^ 4 := by exact_mod_cast this
    have h2 : p.val ∣ 2 := p.prop.dvd_of_dvd_pow h'
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  exact ((Nat.prime_iff_prime_int.mp p.prop).dvd_or_dvd h0).elim h16 hd
theorem eqn {a b : ℤ} {p : Nat.Primes} (s : (reduce a b p).Δ ≠ 0)
    (x y : ZMod p.val) :
    (reduce a b p).toAffine.Nonsingular x y ↔ y^2 = x^3 + a*x + b := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero s,
    WeierstrassCurve.Affine.equation_iff]
  simp [reduce, shortCurve]
def points {a b : ℤ} {p : Nat.Primes} (s : (reduce a b p).Δ ≠ 0) :
    (reduce a b p).toAffine.Point ≃
      Option (Σ x : ZMod p.val, {y | y^2 = x^3 + a*x + b}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x,y,(eqn s _ _).mp h⟩
  invFun
    | none => .zero
    | some ⟨x,y,hy⟩ => .some x y ((eqn s _ _).mpr hy)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl
theorem trace_formula {a b : ℤ} {p : Nat.Primes} (h5 : 5 ≤ p.val)
    (s : (reduce a b p).Δ ≠ 0) :
    curveTrace (shortCurve a b) p =
      -∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 + a*x + b) := by
  have two : ringChar (ZMod p.val) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  change p.val + 1 - (Nat.card (reduce a b p).toAffine.Point : ℤ) = _
  rw [Nat.card_congr (points s),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  simp_rw [← Set.toFinset_card, quadraticChar_card_sqrts two]
  rw [Finset.sum_add_distrib]
  simp
theorem disc_twist (a b d : ℤ) :
    4*(d^2*a)^3 + 27*(d^3*b)^2 = d^6 * (4*a^3 + 27*b^2) := by ring
theorem tr_twist {a b d : ℤ} {p : Nat.Primes} (h5 : 5 ≤ p.val)
    (hg : ¬ (p.val : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) (hd : ¬ (p.val : ℤ) ∣ d) :
    curveTrace (shortCurve (d^2*a) (d^3*b)) p =
      quadraticChar (ZMod p.val) d * curveTrace (shortCurve a b) p := by
  have hprime := Nat.prime_iff_prime_int.mp p.prop
  have hd0 : (d : ZMod p.val) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  have s := smooth (d^2*a) (d^3*b) p h5 (by
    rw [disc_twist]
    exact fun h => (hprime.dvd_or_dvd h).elim (fun h => hd (hprime.dvd_of_dvd_pow h)) hg)
  rw [trace_formula h5 s,trace_formula h5 (smooth a b p h5 hg),mul_neg,Finset.mul_sum,neg_inj]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ _ hd0)
  intro x
  change _ = quadraticChar (ZMod p.val) ((d*x)^3 + _*(d*x) + _)
  rw [show (d*x)^3 + ((d^2*a:ℤ):(ZMod p.val))*(d*x) + ((d^3*b:ℤ):(ZMod p.val))
    = d^3 * (x^3 + a*x + b) by push_cast; ring, map_mul,map_pow,
    pow_succ (quadraticChar (ZMod p.val) d) 2,quadraticChar_sq_one hd0,one_mul]
theorem tr_cos (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) :
    2 * √(p.val : ℝ) * cos (e.θ p) = e.tr p := by
  have hg := e.clean_good p hp
  let W := reduce e.a e.b p
  have : W.IsCharNeTwoNF := ⟨by simp [W, reduce, shortCurve], by simp [W, reduce, shortCurve]⟩
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (smooth e.a e.b p hg.1 hg.2)⟩
  have bound := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF W
  rw [Nat.card_zmod] at bound
  have pos : 0 < 2 * √(p.val : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast p.prop.pos))
  have sq : (e.tr p : ℝ) ^ 2 ≤ (2 * √(p.val : ℝ)) ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num]
    have h : (e.tr p)^2 ≤ 4 * (p.val:ℤ) := bound
    exact_mod_cast h
  have ab : |(e.tr p : ℝ)| ≤ 2 * √(p.val : ℝ) :=
    (sq_le_sq.mp sq).trans (abs_of_pos pos).le
  rw [Model.θ,Real.cos_arccos, mul_div_cancel₀ _ pos.ne']
  · rw [le_div_iff₀ pos,neg_one_mul]; exact (abs_le.mp ab).1
  · rw [div_le_one pos]; exact (abs_le.mp ab).2
def curve (e : Env) (twisted : Bool) : WeierstrassCurve ℤ :=
  if twisted then shortCurve (e.rad^2*e.a) (e.rad^3*e.b) else shortCurve e.a e.b
def tint (e : Env) (twisted : Bool) : Color := if twisted then e.flip else clear
theorem curve_cos (e : Env) (twisted : Bool) (p : Nat.Primes) (hp : p ∉ e.bad) :
    2 * √(p.val : ℝ) * cos (colored e.θ (tint e twisted) p) =
      (curveTrace (curve e twisted) p : ℝ) := by
  cases twisted
  · exact tr_cos e p hp
  have hg := e.clean_good p hp
  have hd : (e.rad : ZMod p.val) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (e.clean_rad p hp)
  simp only [curve, tint, ite_true, colored, tr_twist hg.1 hg.2 (e.clean_rad p hp)]
  split
  · rename_i h
    have hn := quadraticChar_neg_one_iff_not_isSquare (a:=(e.rad : ZMod p.val)) |>.mpr
      (by simpa [Base.flip] using h)
    rw [Real.cos_add_pi,mul_neg,tr_cos e p hp,hn,neg_one_mul,Int.cast_neg]
    rfl
  · rename_i h
    have hn := (quadraticChar_one_iff_isSquare hd).mpr (by simpa [Base.flip] using h)
    rw [tr_cos e p hp,hn,one_mul]
    rfl
end ShortFrob
end
end

-- GeoBound
section
section
noncomputable section
open Real Finset
namespace FlipGeo
variable {ι : Type*}
theorem exp_sum (s : Finset ι) (x : ι → ℝ)
    (sp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|)
    (y : ℝ) (hy : ∀ j ∈ s, x j ≤ y) :
    ∑ j ∈ s, exp ((x j - y)/2) ≤ 2 := by
  classical
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨k,hk,hmax⟩ := s.exists_max_image x hs
    have hm : ∀ j ∈ s.erase k, x j ≤ y - 100 := by
      intro j hj
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      have gap := sp j hj' k hk hn
      rw [abs_of_nonpos (sub_nonpos.mpr (hmax j hj'))] at gap
      linarith [hy k hk]
    have small := ih (s.erase k) (erase_ssubset hk)
      (fun i hi j hj => sp i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) (y-100) hm
    have he : exp (-50) * 2 ≤ 1 := by
      rw [exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp 50]
    rw [← Finset.add_sum_erase s _ hk]
    have tail : ∑ j ∈ s.erase k, exp ((x j - y)/2) ≤ 1 := by
      calc
        _ = exp (-50) * ∑ j ∈ s.erase k, exp ((x j-(y-100))/2) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i _
          rw [← exp_add]
          congr 1
          ring
        _ ≤ exp (-50) * 2 := mul_le_mul_of_nonneg_left small (exp_pos _).le
        _ ≤ _ := he
    linarith only [tail, exp_le_one_iff.mpr (show (x k-y)/2 ≤ 0 by linarith [hy k hk])]
def near (L x y : ℝ) : ℝ :=
  if |x-y| ≤ L then exp (|x-y|/2) else 0
lemma near_nn (L x y : ℝ) : 0 ≤ near L x y := by
  unfold near
  split
  · exact (exp_pos _).le
  · exact le_rfl
lemma near_symm (L x y : ℝ) : near L x y = near L y x := by
  unfold near
  rw [abs_sub_comm]
theorem row (s : Finset ι) (x : ι → ℝ)
    (sp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|) (L c : ℝ) :
    ∑ j ∈ s, near L c (x j) ≤ 4 * exp (L/2) := by
  classical
  let u := s.filter (fun j => |c - x j| ≤ L)
  have sub : u ⊆ s := filter_subset _ _
  have su : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → 100 < |x i - x j| :=
    fun i hi j hj => sp i (sub hi) j (sub hj)
  have su' : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → 100 < |-x i - -x j| := by
    intro i hi j hj hn
    rw [neg_sub_neg]
    exact su j hj i hi hn.symm
  have h₁ := exp_sum u x su (c+L) (by
    intro i hi
    linarith [(abs_le.mp (mem_filter.mp hi).2).1])
  have h₂ := exp_sum u (fun j => -x j) su' (L-c) (by
    intro i hi
    linarith [(abs_le.mp (mem_filter.mp hi).2).2])
  unfold near
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ j ∈ u, (exp ((x j - c)/2) + exp ((c - x j)/2)) := by
      apply sum_le_sum
      intro j _
      rcases le_total (x j) c with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact le_add_of_nonneg_left (exp_pos _).le
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact le_add_of_nonneg_right (exp_pos _).le
    _ = exp (L/2) * ((∑ j ∈ u, exp ((x j-(c+L))/2)) +
        (∑ j ∈ u, exp ((-x j-(L-c))/2))) := by
      rw [← sum_add_distrib, Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_add, ← exp_add, ← exp_add]
      congr 2 <;> ring
    _ ≤ exp (L/2) * (2+2) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le
    _ = _ := by ring
/-- Apply the row-sum bound to a symmetric nonnegative majorant. -/
theorem weighted (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ)
    {K : ℝ} (hn : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i)
    (hrow : ∀ i, ∑ j ∈ s, F i j ≤ K) :
    ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j ≤ K * ∑ i ∈ s, m i ^ 2 := by
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, m i ^ 2 * F i j ≤ K * ∑ i ∈ s, m i ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, m j ^ 2 * F i j ≤ K * ∑ i ∈ s, m i ^ 2 := by
    rw [Finset.sum_comm]
    apply le_trans _ h₁
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact (congrArg (m i ^ 2 * ·) (hs j i)).le
  have h : 2 * (∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, m i ^ 2 * F i j) +
      (∑ i ∈ s, ∑ j ∈ s, m j ^ 2 * F i j) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    linarith only [mul_nonneg (sq_nonneg (m i-m j)) (hn i j)]
  linarith only [h,h₁,h₂]
end FlipGeo
end
end
end

-- CellShortReduction
section
noncomputable section
namespace ShortLine
open scoped RealInnerProductSpace
abbrev Line := EuclideanSpace ℝ (Fin 1)
def along {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →+ Line where
  toFun x := EuclideanSpace.single (0 : Fin 1) (inner ℝ u x / ‖u‖)
  map_zero' := by simp [EuclideanSpace.single]
  map_add' x y := by
    simp only [inner_add_right, add_div, EuclideanSpace.single, PiLp.single_add]
lemma along_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : 0 < ‖u‖) :
    along u u = EuclideanSpace.single (0 : Fin 1) ‖u‖ := by
  change EuclideanSpace.single (0 : Fin 1) (inner ℝ u u / ‖u‖) = _
  rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hu.ne']
lemma step (v : Line) {a : ℝ} (ha : 0 < a) :
    ∃ m : ℤ, dist (m • EuclideanSpace.single (0 : Fin 1) a) v ≤ a := by
  let m := ⌊v 0 / a⌋
  have l : (m:ℝ)*a ≤ v 0 := (le_div_iff₀ ha).mp (Int.floor_le _)
  have h : v 0 < ((m:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
  have ev : v = EuclideanSpace.single (0 : Fin 1) (v 0) := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [EuclideanSpace.single]
  have em : m • EuclideanSpace.single (0 : Fin 1) a =
      EuclideanSpace.single (0 : Fin 1) ((m:ℝ)*a) := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [EuclideanSpace.single, zsmul_eq_mul]
  refine ⟨m, ?_⟩
  rw [em, ev]
  simpa only [EuclideanSpace.single, PiLp.dist_single_same, Real.dist_eq] using
    (show |(m:ℝ)*a - v 0| ≤ a from abs_le.mpr ⟨by linarith, by linarith⟩)
theorem extract {A : Type} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (H : AddSubgroup A) (f : A →+ EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hc : 0 < C) (hd : ∀ v, ∃ p ∈ H, dist (f p) v ≤ C) :
    ∃ p ∈ H, 0 < ‖f p‖ ∧ ∃ g : A →+ Line,
      (∀ x ∈ AddSubgroup.zmultiples p, ‖g x‖ = ‖f x‖) ∧
      ∀ v, ∃ x ∈ AddSubgroup.zmultiples p, dist (g x) v ≤ 3*C := by
  let w := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (2*C)
  have hw : ‖w‖ = 2*C := by
    simp only [w, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*C)]
  obtain ⟨p,hp,hh⟩ := hd w
  have hdiff : |‖f p‖ - ‖w‖| ≤ C := by
    rw [dist_eq_norm] at hh
    exact (abs_norm_sub_norm_le (f p) w).trans hh
  have hlo : 0 < ‖f p‖ := by linarith [(abs_le.mp hdiff).1]
  have hhi : ‖f p‖ ≤ 3*C := by linarith [(abs_le.mp hdiff).2]
  let g := (along (f p)).comp f
  have hg : g p = EuclideanSpace.single (0 : Fin 1) ‖f p‖ := along_self hlo
  refine ⟨p,hp,hlo,g,?_,?_⟩
  · intro x hx
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [map_zsmul, map_zsmul, hg, norm_zsmul ℝ, norm_zsmul ℝ]
    simp [EuclideanSpace.single]
  · intro v
    obtain ⟨m,hm⟩ := step v hlo
    refine ⟨m • p, AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩,?_⟩
    rw [map_zsmul, hg]
    exact hm.trans hhi
end ShortLine
end
noncomputable section
namespace FlipReduction
open Conjectures.Bsd SeedEc SeedTests.Window
/-- 截取一个循环种子群。域塔不变，所需坐标只会减少。 -/
theorem cyclic (e : Env) :
    ∃ f : Env, f.r = 1 ∧ (∃ p, f.seed = AddSubgroup.zmultiples p) ∧
      f.θ = e.θ ∧ f.bad = e.bad ∧ f.flip = e.flip := by
  have cp : 0 < (e.C : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 0 < 100 by decide) e.C_large
  obtain ⟨p,hp,_,g,he,hd⟩ := ShortLine.extract e.r_pos e.seed e.vec cp e.dense
  have hsub : AddSubgroup.zmultiples p ≤ e.seed := AddSubgroup.zmultiples_le.mpr hp
  have large : e.C ≤ 3 * e.C := by omega
  have largeR : (e.C : ℝ) ≤ ((3 * e.C : ℕ) : ℝ) := by exact_mod_cast large
  let b : Base := {
    toGeo := e.toGeo
    r := 1
    r_pos := Nat.zero_lt_one
    seed := AddSubgroup.zmultiples p
    seed_torsion := fun q hq => e.seed_torsion q (hsub hq)
    seed_fixed := fun σ q hq => e.seed_fixed σ q (hsub hq)
    vec := g
    arch_seed := fun σ q hq => (e.arch_seed σ q (hsub hq)).trans (congrArg (· ^ 2) (he q hq).symm)
    fin_seed := fun σ q hq => e.fin_seed σ q (hsub hq)
    ell := e.ell
    ell_large := e.ell_large
    ell_good := e.ell_good
    ell_seed := fun σ q hq => e.ell_seed σ q (hsub hq)
    rad := e.rad
    rad_ne := e.rad_ne
    ell_rad := e.ell_rad
    root := e.root
    root_sq := e.root_sq
    bad := e.bad
    ell_bad := e.ell_bad
    clean_good := e.clean_good
    clean_large := e.clean_large
    clean_rad := e.clean_rad
    C := 3 * e.C
    C_large := e.C_large.trans large
    C_dom := by
      have h := e.C_dom
      have hr := e.r_pos
      omega
    bad_le := fun q hq => (e.bad_le q hq).trans large
    dense := by push_cast; exact hd
    sep := fun q hq σ u hu ht =>
      (one_div_le_one_div_of_le cp largeR).trans (e.sep q hq σ u hu ht) }
  have had : ∀ k, b.C ≤ k → Adequate b k (e.sub k) := by
    intro k hk
    have h := e.adequate k (large.trans hk)
    have sub : b.level (fullLevel b k) ≤ e.level (fullLevel e.toBase k) := by
      intro x hx
      exact hsub (show (fullLevel e.toBase k) • x ∈ AddSubgroup.zmultiples p from hx)
    refine ⟨h.nf,h.gal,h.unr,?_,h.roots,h.root,?_,?_,?_,?_⟩
    · apply h.degree.trans
      exact Nat.mul_dvd_mul (dvd_mul_left e.C 3) (pow_dvd_pow _ (Nat.mul_le_mul_left k large))
    · exact fun x hx => h.x x (sub hx)
    · exact fun x hx => h.y x (sub hx)
    · exact fun z hz => h.sigma z (sub hz)
    · exact fun z w hz hw => h.phase z w (sub hz) (sub hw)
  exact ⟨⟨b,e.sub,had⟩,rfl,⟨p,rfl⟩,rfl,rfl,rfl⟩
/-- 用平方扭转保留 r、θ、bad 等几何数据，同时使 rad ≠ 1。 -/
def squareTwist (e : SeedEc.Env) : SeedEc.Env := by
  have four (p : Nat.Primes) (hp : 11 ≤ p.val) : ¬(p.val : ℤ) ∣ 4 := by
    have h : ¬p.val ∣ 4 := fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 4) d
      omega
    exact_mod_cast h
  have large : e.C ≤ 2 * e.C := by omega
  have largeR : (e.C : ℝ) ≤ ((2 * e.C : ℕ) : ℝ) := by exact_mod_cast large
  let b : SeedEc.Base := { e.toBase with
    rad := 4
    rad_ne := by norm_num
    ell_rad := four _ e.ell_large
    root := 2
    root_sq := by norm_num
    clean_rad := fun p hp => four p (e.clean_large p hp)
    C := 2 * e.C
    C_large := e.C_large.trans large
    C_dom := by
      have h := e.C_dom
      have hg := e.C_large
      norm_num
      omega
    bad_le := fun p hp => (e.bad_le p hp).trans large
    dense := by
      intro v
      obtain ⟨P,hP,h⟩ := e.dense v
      exact ⟨P,hP,h.trans largeR⟩
    sep := by
      intro p hp g P hP ht
      exact (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < e.C from
        lt_of_lt_of_le (show 0 < 100 by decide) e.C_large)) largeR).trans (e.sep p hp g P hP ht) }
  refine ⟨b,e.sub,?_⟩
  intro k hk
  have h := e.adequate k (large.trans hk)
  refine ⟨h.nf,h.gal,h.unr,?_,h.roots,?_,h.x,h.y,h.sigma,h.phase⟩
  · apply h.degree.trans
    exact Nat.mul_dvd_mul (dvd_mul_left e.C 2) (pow_dvd_pow _ (Nat.mul_le_mul_left k large))
  · change (2 : ℂ) ∈ e.sub k
    simp
theorem squareTwist_color (e : Env) : (squareTwist e).flip = clear := by
  funext p
  have hs : IsSquare (((squareTwist e).rad : ℤ) : ZMod p.val) := by
    change IsSquare ((4 : ℤ) : ZMod p.val)
    exact ⟨2, by norm_num⟩
  simp [Base.flip, clear, hs]
theorem squareTwist_ne (e : Env) : ¬ (squareTwist e).Untwisted := by
  change ¬(4 : ℤ) = 1
  norm_num
open Filter
def HalfShort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → (P.n : ℝ) ≤ Real.exp (2*X) →
    ∀ ζ : ℝ, ζ = 1 ∨ ζ = -1 → CellBound S θ χ true P X X (X^10/2) 0 ζ
def FlipGoal : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → FlipReduction.HalfShort S e.θ e.flip
def ClearGoal : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → FlipReduction.HalfShort S e.θ Conjectures.Bsd.SeedTests.Window.clear
/-- 单独剩下的特例。-/
def RankOneInput : Prop :=
  ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) → ¬e.Untwisted →
    ∀ S : Set Nat.Primes, (∀ p ∈ S, p ∉ e.bad) → Sᶜ.Finite → FlipReduction.HalfShort S e.θ e.flip
theorem clear_of_rankOne (h : RankOneInput) : ClearGoal := by
  intro e S hg hs
  obtain ⟨f,hr,hc,hθ,hb,_⟩ := cyclic e
  have hg' : ∀ p ∈ S, p ∉ f.bad := by rw [hb]; exact hg
  have z := h (squareTwist f) hr hc (squareTwist_ne f) S hg' hs
  rw [squareTwist_color] at z
  rw [← hθ]
  exact z
theorem flip_of_rankOne (h : RankOneInput) : FlipGoal := by
  intro e S hg hs
  obtain ⟨f,hr,hc,hθ,hb,hχ⟩ := cyclic e
  have hg' : ∀ p ∈ S, p ∉ f.bad := by rw [hb]; exact hg
  rw [← hθ, ← hχ]
  by_cases hu : f.Untwisted
  · have hc' : f.flip = clear := by
      funext p
      have hs' : IsSquare ((f.rad : ℤ) : ZMod p.val) := by
        rw [show f.rad = 1 from hu]
        exact ⟨1, by simp⟩
      simp [Base.flip, clear, hs']
    rw [hc']
    exact clear_of_rankOne h f S hg' hs
  · exact h f hr hc hu S hg' hs
theorem flip_iff : FlipGoal ↔ RankOneInput :=
  ⟨fun hf e _ _ _ => hf e, flip_of_rankOne⟩
theorem both_iff : (FlipGoal ∧ ClearGoal) ↔ RankOneInput :=
  ⟨fun hh => flip_iff.mp hh.1, fun h => ⟨flip_of_rankOne h, clear_of_rankOne h⟩⟩
end FlipReduction
end
noncomputable section
open Filter Real
open Conjectures.Bsd.SeedTests.Window
namespace FlipReduction
/-- Packing by the bins [100k, 100(k+1)). -/
theorem count_bound {ι : Type*} {s : Finset ι} {x : ι → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hr : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (hs : Spaced s x) :
    (s.card : ℝ) - 1 ≤ X / 100 := by
  have hc : s.card ≤ (Finset.range (⌊X / 100⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⌊x i / 100⌋₊) ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right (hr i hi).2 (by norm_num))))
    · intro i hi j hj h
      change ⌊x i / 100⌋₊ = ⌊x j / 100⌋₊ at h
      have hi₀ := Nat.floor_le (div_nonneg (hr i hi).1 (by norm_num : (0 : ℝ) ≤ 100))
      have hj₀ := Nat.floor_le (div_nonneg (hr j hj).1 (by norm_num : (0 : ℝ) ≤ 100))
      have hi₁ := Nat.lt_floor_add_one (x i / 100)
      have hj₁ := Nat.lt_floor_add_one (x j / 100)
      rw [h] at hi₀ hi₁
      by_contra hne
      apply (hs i hi j hj hne).not_ge
      rw [abs_le]
      constructor <;> linarith
  rw [Finset.card_range] at hc
  have hc' : (s.card : ℝ) ≤ ⌊X / 100⌋₊ + (1:ℝ) := by exact_mod_cast hc
  linarith [Nat.floor_le (div_nonneg hX (by norm_num : (0 : ℝ) ≤ 100))]
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
  {P : Palette} {X : ℝ} {R : Tracks S θ}
/-- Any fixed polynomial is eventually absorbed by any positive fraction
of exp(d/2). The polynomial and fraction may depend on X and P. -/
theorem pow_absorb (C : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ d : ℝ, D ≤ d → C * d^n ≤ δ * exp (d / 2) := by
  have h := (tendsto_exp_div_pow_atTop n).eventually
    (eventually_ge_atTop (C * (2:ℝ)^n / δ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨max (2*N) 1, ?_⟩
  intro d hd
  have hd' : 0 < d / 2 := by linarith [(le_max_right (2*N) 1).trans hd]
  have hc := hN (d/2) (by linarith [(le_max_left (2*N) 1).trans hd])
  have hc' : C * (2:ℝ)^n * (d / 2)^n ≤ exp (d / 2) * δ :=
    (div_le_div_iff₀ hδ (pow_pos hd' n)).mp hc
  rw [mul_assoc, ← mul_pow, show 2 * (d/2) = d by ring, mul_comm (exp _)] at hc'
  exact hc'
end FlipReduction
end
noncomputable section
open Filter MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
namespace Conjectures.Bsd.SeedTests.Window
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
variable {f g : α → ℝ} {c : ℝ}
lemma intable_of_bound (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ g x) : Integrable f μ := by
  exact hg.mono' hf (Eventually.of_forall h)
lemma intable_c [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  intable_of_bound _ (integrable_const c) hf h
lemma abs_int_bound (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ x, |f x| ≤ g x) (h' : ∫ x, g x ∂μ ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg (Eventually.of_forall h)).trans h'
lemma Palette.meas_fp (P : Palette) : Measurable P.c := P.meas
namespace Palette
open Set
variable (P : Palette)
lemma n_real : 1 ≤ (P.n : ℝ) := by exact_mod_cast P.np
lemma period_le : P.period ≤ width := div_le_self width_pos.le P.n_real
lemma wrap_mem (x : ℝ) : P.wrap x ∈ Ioc 0 P.period := by
  simpa [wrap] using toIocMod_mem_Ioc P.period_pos 0 x
lemma measurable_wrap : Measurable P.wrap := by
  unfold wrap
  simp_rw [show toIocMod P.period_pos 0 = (fun x => _) from
    funext (toIocMod_eq_sub_fract_mul P.period_pos 0)]
  (have := @Palette.meas_fp; fun_prop)
instance : IsProbabilityMeasure P.unif := by
  constructor
  simp [unif]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr P.period_pos).ne'
    ENNReal.ofReal_ne_top
lemma z_lower (x : ℝ) : 1 ≤ P.z x := one_le_exp (half_pos (P.wrap_mem x).1).le
lemma z_upper (x : ℝ) : P.z x ≤ 1 + P.period := by
  unfold z
  apply le_trans (b := exp (P.period / 2))
  · gcongr; exact (P.wrap_mem x).2
  have hp := P.period_pos
  have hu := P.period_le.trans_lt width_lt_half
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith
lemma z_le (x : ℝ) : P.z x ≤ 2 :=
  (P.z_upper _).trans (by linarith [P.period_le, width_lt_half])
lemma C_pos (a : Style) : 0 < P.C a :=
  mul_pos (zero_lt_one.trans_le (P.z_lower _)) (P.mem _).1
lemma C_le (a : Style) : P.C a ≤ 2*P.cap :=
  mul_le_mul (P.z_le _) (P.mem _).2 (P.mem _).1.le (by norm_num)
lemma expWrap_le (x : ℝ) : exp (-P.wrap x) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (P.wrap_mem _).1.le)
lemma norm_ge : 1/2 ≤ P.norm := calc
  _ = ∫ _x, (1/2:ℝ) ∂P.unif := by simp
  _ ≤ _ := by
    unfold norm
    refine integral_mono (integrable_const _) (intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; fun_prop)) 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact P.expWrap_le x)) ?_
    intro x
    linarith [add_one_le_exp (-P.wrap x), (P.wrap_mem x).2, P.period_le, width_lt_half]
lemma norm_pos : 0 < P.norm := (by norm_num : (0:ℝ) < 1/2).trans_le P.norm_ge
lemma f_pos (x : ℝ) : 0 < P.f x := div_pos (exp_pos _) P.norm_pos
lemma f_le (x : ℝ) : P.f x ≤ 2 :=
  (div_le_iff₀ P.norm_pos).mpr (by linarith [P.expWrap_le x, P.norm_ge])
end Palette
namespace Rail
variable {d θ : ℝ} (R : Rail d θ)
lemma fst : MeasurePreserving Prod.fst R.μ volume := by
  have h := measurePreserving_fst.comp R.marginal
  exact h
lemma strip_univ {s : Set ℝ} (hs : MeasurableSet s) :
    R.strip s Set.univ = volume s := by
  rw [strip, Measure.restrict_apply_univ]
  exact R.fst.measure_preimage hs.nullMeasurableSet
lemma strip_finite {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    IsFiniteMeasure (R.strip s) :=
  ⟨by rw [R.strip_univ hs]; exact hf.lt_top⟩
instance (a b : ℝ) : IsFiniteMeasure (R.strip (Set.Ioc a b)) :=
  R.strip_finite measurableSet_Ioc measure_Ioc_lt_top.ne
end Rail
lemma clip_comm (a x : ℝ) : clip a x = clip x a := by
  rw [clip, clip, add_comm, abs_sub_comm]
lemma clip_zero (a : ℝ) : clip a 0 = 0 := by simp [clip]
lemma clip_sub_le (a x y : ℝ) : |clip a x - clip a y| ≤ |x-y| := by
  have h₁ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a+x) (a+y))
  have h₂ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a-y) (a-x))
  rw [show a+x-(a+y)=x-y by ring] at h₁
  rw [show a-y-(a-x)=x-y by ring] at h₂
  rw [clip, clip, abs_le]
  constructor <;> linarith
lemma clip_le (a x : ℝ) : |clip a x| ≤ |x| := by
  simpa [clip_zero] using clip_sub_le a x 0
lemma clip_le_left (a x : ℝ) : |clip a x| ≤ |a| := by
  rw [clip_comm]; exact clip_le ..
lemma clip_prod_le (a b x y : ℝ) :
    |clip a x * clip b y| ≤ |a| * |b| := by
  rw [abs_mul]; gcongr 1 <;> exact clip_le_left ..
lemma bank_nonneg (X : ℝ) : 0 ≤ bank X := by unfold bank; positivity
lemma jitter_pos (X : ℝ) : 0 < jitter X := by unfold jitter; positivity
lemma jitWeight_nonneg (X : ℝ) : 0 ≤ jitWeight X := by unfold jitWeight; positivity
namespace Palette
variable (P : Palette) (X : ℝ)
lemma ff_pos (a : Two) : 0 < P.ff a := mul_pos (P.f_pos _) (P.f_pos _)
lemma ff_le (a : Two) : P.ff a ≤ 2*2 :=
  mul_le_mul (P.f_le _) (P.f_le _) (P.f_pos _).le (by norm_num)
lemma b_nonneg (a : Style) : 0 ≤ P.b X a :=
  mul_nonneg (bank_nonneg _) (zero_le_one.trans (P.z_lower _))
lemma abs_b (a : Style) : |P.b X a| ≤ bank X * 2 := by
  rw [abs_of_nonneg (P.b_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (P.z_le _) (bank_nonneg _)
end Palette
end Conjectures.Bsd.SeedTests.Window
namespace FlipReduction
theorem reward_bound : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Tracks S θ) (P : Palette) (χ : Color) (q : PPIdx) (X x y i t : ℝ) (a : Two), q.1 ∈ S → 1 ≤ X → P.cap ≤ 4 * X^4 → |i| ≤ 1 → |P.reward X R χ q x y i t a| ≤ 10^12 * X^8 * width) := by
  classical
  open Conjectures.Bsd.SeedTests.Window MeasureTheory in
    intro S θ R P χ q X x y i t a hp hX hP hi
    have hx : 0 < X := by linarith
    have hue1 : |i * hue χ q| ≤ 1 := by
      rw [abs_mul, hue, abs_pow]
      split <;> simpa using hi
    have bound (s : Style) : |P.C s| ≤ 8 * X^4 := by
      rw [abs_of_pos (P.C_pos s)]
      linarith [P.C_le s]
    have hj := jitter_pos X
    have est (b : Two) (u v : ℝ) : |P.payoff X (i * hue χ q) b u v| ≤ 10^12 * X^8 := by
      have base : |P.b X b.1 * P.b X b.2| ≤ (bank X * 2) ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (P.abs_b X _) (P.abs_b X _) (abs_nonneg _)
          (mul_nonneg (bank_nonneg X) (by norm_num))
      have cc := mul_le_mul (bound b.1) (bound b.2) (abs_nonneg _) (by positivity)
      have main : |i * hue χ q * (clip (P.C b.1) u * clip (P.C b.2) v)| ≤
          1 * (8 * X^4 * (8 * X^4)) := by
        rw [abs_mul]
        exact mul_le_mul hue1 ((clip_prod_le ..).trans cc) (abs_nonneg _) zero_le_one
      have err : |jitWeight X * (clip (P.C b.1 / jitter X) u *
          clip (P.C b.2 / jitter X) v)| ≤ 8 * X^4 * (8 * X^4) / 3 := by
        rw [abs_mul, abs_of_nonneg (jitWeight_nonneg X)]
        refine (mul_le_mul_of_nonneg_left (clip_prod_le ..) (jitWeight_nonneg X)).trans ?_
        rw [abs_div, abs_div, abs_of_pos hj, jitWeight]
        calc
          _ = |P.C b.1| * |P.C b.2| / 3 := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right cc (by norm_num)
      rw [Palette.payoff, abs_mul, abs_of_pos (P.ff_pos _)]
      refine (mul_le_mul (P.ff_le b)
        ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add base main))
          err)) (abs_nonneg _) (by norm_num)).trans ?_
      unfold bank
      linarith [show 0 ≤ X^8 by positivity]
    rw [Palette.reward, Tracks.strip, dite_eq_left hp]
    unfold stripe
    refine abs_int_bound (fun _ => 10^12 * X^8) (integrable_const _) (fun z => est _ _ _) ?_
    rw [integral_const, smul_eq_mul, Measure.real, Rail.strip_univ _ measurableSet_Ioc,
        Real.volume_Ioc, ENNReal.toReal_ofReal', mul_comm]
    refine mul_le_mul_of_nonneg_left (max_le ?_ width_pos.le) (by positivity)
    linarith [show min x (y - shift q) ≤ max x (y - shift q) from min_le_max]
theorem mass_bound (S : Set Nat.Primes) (_hS : Sᶜ.Finite) (d : ℝ) :
    ∑ q ∈ patch S d, weight q ≤ 2 * (log 4 + 4) * exp (3/2) * exp (d/2) := by
  classical
  open Finset in
    let T := patch S d
    let X := exp (d + 1)
    let g : PPIdx → ℕ × Bool := fun q => (q.1.val, q.2)
    have bd (q : PPIdx) (hq : q ∈ T) : |d - shift q| ≤ 1 :=
      (show q.1 ∈ S ∧ |d - shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).2
    have sub : T.image g ⊆ (⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool)) := by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      refine mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,q.1.property⟩,mem_univ _⟩
      change (q.1.val : ℝ) ≤ exp (d+1)
      have h : logp q.1 ≤ d + 1 := by linarith [(abs_le.mp (bd q hq)).1,logp_le_shift q]
      exact (Real.log_le_iff_le_exp (by exact_mod_cast q.1.property.pos)).mp h
    have inj : Function.Injective g := by
      rintro ⟨p,b⟩ ⟨r,c⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : ℕ × Bool => z.2) h)
    have tot : (∑ q ∈ T, logp q.1) ≤ 2 * ((log 4 + 4) * X) := by
      calc
        _ = ∑ t ∈ T.image g, log (t.1 : ℝ) := (sum_image inj.injOn).symm
        _ ≤ ∑ t ∈ ⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool), log (t.1 : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg sub ?_
          intro t ht _
          have hp := (Nat.mem_primesLE.mp (mem_product.mp ht).1).2
          exact log_nonneg (by exact_mod_cast hp.one_le)
        _ = 2 * Chebyshev.theta X := by
          rw [sum_product,Chebyshev.theta_eq_sum_primesLE,mul_sum]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Chebyshev.theta_le_psi X).trans
          (Chebyshev.psi_le_const_mul_self (exp_pos _).le)) (by norm_num)
    calc
      _ ≤ ∑ q ∈ T, logp q.1 * exp ((1-d)/2) := by
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr ?_) (logp_pos _).le
        linarith [(abs_le.mp (bd q hq)).2]
      _ = (∑ q ∈ T, logp q.1) * exp ((1-d)/2) := (sum_mul _ _ _).symm
      _ ≤ 2 * ((log 4 + 4) * X) * exp ((1-d)/2) :=
        mul_le_mul_of_nonneg_right tot (exp_pos _).le
      _ = _ := by
        dsimp [X]
        rw [mul_assoc (2 * (log 4 + 4)),← exp_add,← mul_assoc 2,
            mul_assoc (2 * (log 4 + 4)),← exp_add]
        ring_nf
/-- Explicit cutoff for the elementary, short-distance part of the estimate. -/
def localScale : ℝ := 10^9 * (2 * (log 4 + 4) * exp (3/2))
theorem localScale_pos : 0 < localScale := by
  have h : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold localScale
  positivity
theorem charge_nonneg (P : Palette) (X d : ℝ) (a : Two) : 0 ≤ P.charge X d a := by
  have aux (A : Style) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ P.moment X A f := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (mul_nonneg (P.f_pos _).le (P.b_nonneg _ _)) (hf x)
  unfold Palette.charge
  exact add_nonneg
    (mul_nonneg (exp_pos _).le (mul_nonneg
      (aux _ _ (fun _ => (exp_pos _).le)) (aux _ _ (fun _ => (exp_pos _).le))))
    (mul_nonneg (exp_pos _).le (mul_nonneg
      (aux _ _ (fun _ => (exp_pos _).le)) (aux _ _ (fun _ => (exp_pos _).le))))
end FlipReduction
end
end

-- analytic.EchoWindow
section
noncomputable section
open Filter Real
open Conjectures.Bsd.SeedTests.Window
namespace FlipReduction
private theorem echo_rot_preserving (θ : ℝ) :
    MeasureTheory.MeasurePreserving (rot θ)
      ((gauss).prod gauss)
      ((gauss).prod gauss) := by
  have h : rot θ
      = ⇑(ContinuousLinearMap.rotation (E := ℝ) θ) := by
    funext v
    rfl
  rw [h]
  refine ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).measurable, ?_⟩
  exact ProbabilityTheory.IsGaussian.map_rotation_eq_self
    (by simp [ProbabilityTheory.integral_id_gaussianReal]) θ
/-- Canonical Gaussian rails, independent of the scale, palette, signs and gap. -/
def echoTracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Tracks S θ where
  rail p _ := {
    μ := MeasureTheory.volume.prod (gauss.prod gauss)
    marginal := (MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
      MeasureTheory.measurePreserving_fst
    invariant := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (logp p)).prod
      (echo_rot_preserving (θ p)) }
theorem cell_score_bound {S : Set Nat.Primes} (hS : Sᶜ.Finite)
    {θ : Nat.Primes → ℝ} (R : Tracks S θ) (χ : Color) (P : Palette)
    (X x y i t : ℝ) (a : Two) (hX : 1 ≤ X) (hcap : P.cap ≤ 4*X^4)
    (hi : |i| ≤ 1) :
    P.cellScore X R χ x y i t a ≤ exp ((y-x)/2) * localScale * (100 * X^8) := by
  let c := 2 * (log 4 + 4) * exp (3/2)
  unfold Palette.cellScore
  apply (sub_le_self _ (charge_nonneg P X (y-x) a)).trans
  calc
    _ ≤ ∑ q ∈ patch S (y-x), weight q * (10^12 * X^8 * width) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hp : q.1 ∈ S :=
        (show q.1 ∈ S ∧ |y - x - shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).1
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (reward_bound S θ R P χ q X x y i t a hp hX hcap hi)) (weight_pos _).le
    _ = (∑ q ∈ patch S (y-x), weight q) * (10^12 * X^8 * width) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (c * exp ((y-x)/2)) * (10^12 * X^8 * width) :=
      mul_le_mul_of_nonneg_right (mass_bound S hS (y-x))
        (by have hw := width_pos; positivity)
    _ = (exp ((y-x)/2) * localScale) * (100 * X^8) := by
      unfold localScale width c
      ring
/-- The attenuation removes the gap from both translated exponentials. -/
theorem echo_score_bound {S : Set Nat.Primes} (hS : Sᶜ.Finite)
    {θ : Nat.Primes → ℝ} (R : Tracks S θ) (χ : Color) (P : Palette)
    (X ζ g x y i t : ℝ) (a : Two) (hX : 1 ≤ X) (hcap : P.cap ≤ 4*X^4)
    (hζ : |ζ| = 1) (hi : |i| ≤ 1) :
    P.echoScore X R χ ζ g x y i t a ≤ 3 * exp (|y-x|/2) * localScale * (100 * X^8) := by
  have hi' : |ζ*i| ≤ 1 := by rw [abs_mul, hζ, one_mul]; exact hi
  let B := localScale * (100 * X^8)
  have hB : 0 ≤ B := by have := localScale_pos; unfold B; positivity
  have h₀ := cell_score_bound hS R χ P X x y i t a hX hcap hi
  have h₁ := cell_score_bound hS R χ P X (x-g) y _ t a hX hcap hi'
  have h₂ := cell_score_bound hS R χ P X (y-g) x _ t a.swap hX hcap hi'
  have h₃ : exp (-g/2) * exp ((y-(x-g))/2) = exp ((y-x)/2) := by
    rw [← exp_add]; congr 1; ring
  have h₄ : exp (-g/2) * exp ((x-(y-g))/2) = exp ((x-y)/2) := by
    rw [← exp_add]; congr 1; ring
  have hy : exp ((y-x)/2) ≤ exp (|y-x|/2) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))
  have hx : exp ((x-y)/2) ≤ exp (|y-x|/2) :=
    exp_le_exp.mpr (by rw [abs_sub_comm]; gcongr; exact le_abs_self _)
  rw [Palette.echoScore]
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le)).trans ?_
  calc
    _ = (exp ((y-x)/2) + exp (-g/2) * exp ((y-(x-g))/2) +
        exp (-g/2) * exp ((x-(y-g))/2)) * B := by unfold B; ring
    _ ≤ (3 * exp (|y-x|/2)) * B := by
      rw [h₃, h₄]
      exact mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by unfold B; ring
end FlipReduction
end
end

-- GeoFull
section
noncomputable section
open Filter Real Finset
open Conjectures.Bsd.SeedTests.Window
open FlipGeo
namespace FlipReduction
theorem geo_off {ι : Type*} (s : Finset ι) (x m : ι → ℝ) (F : ι → ι → ℝ)
    (hm : ∀ i, 0 < m i) (hsp : Spaced s x)
    {L B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i j ≤ D + B * near L (x i) (x j)) :
    off s m F ≤ ((s.card : ℝ)*D + B * (4 * exp (L/2))) * ∑ i ∈ s, m i^2 := by
  classical
  let G := fun i j => D + B * near L (x i) (x j)
  have gn (i j) : 0 ≤ G i j := add_nonneg hd (mul_nonneg hb (near_nn _ _ _))
  have gs (i j) : G i j = G j i := by unfold G; rw [near_symm L (x i) (x j)]
  have gr (i) : ∑ j ∈ s, G i j ≤ (s.card : ℝ)*D + B * (4 * exp (L/2)) := by
    unfold G
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (row s x hsp L (x i)) hb)
  apply le_trans _ (weighted s m G gn gs gr)
  calc
    _ ≤ ∑ p ∈ s.offDiag, m p.1 * m p.2 * G p.1 p.2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hp
      exact mul_le_mul_of_nonneg_left (h _ hi _ hj hne) (mul_pos (hm _) (hm _)).le
    _ ≤ ∑ p ∈ s ×ˢ s, m p.1 * m p.2 * G p.1 p.2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hp
        exact mem_product.mpr ⟨hi,hj⟩
      · intro p _ _
        exact mul_nonneg (mul_pos (hm _) (hm _)).le (gn _ _)
    _ = _ := by rw [sum_product]
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
  {P : Palette} {R : Tracks S θ} {X ζ : ℝ}
/-- For an arbitrary gap, decay of the echoes cancels its effect on the
crude estimate. No denominator or sign restriction on the prime is needed. -/
lemma sorted_majorant (hS : Sᶜ.Finite) (R : Tracks S θ) (χ : Color)
    (P : Palette) (X ζ g u v i t : ℝ) (a : Two) (hX : 1 ≤ X)
    (hcap : P.cap ≤ 4*X^4) (hζ : |ζ| = 1) (hi : |i| ≤ 1) :
    P.sortedScore X R χ ζ g u v i t a + (width^2 * 0 - X⁻¹/4) ≤
    300 * localScale * X^8 * exp (|u-v|/2) := by
  have hb : width^2 * 0 - X⁻¹/4 ≤ 0 := by
    rw [mul_zero, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  apply (add_le_of_nonpos_right hb).trans
  unfold Palette.sortedScore
  split
  · apply (echo_score_bound hS R χ P X ζ g u v i t a hX hcap hζ hi).trans
    rw [abs_sub_comm]
    exact le_of_eq (by ring)
  · apply (echo_score_bound hS R χ P X ζ g v u i t a.swap hX hcap hζ hi).trans
    exact le_of_eq (by ring)
end FlipReduction
end
end

-- direct.BankSources
section
noncomputable section
open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank
def bankReward (P : Palette) (X : ℝ) (q : PPIdx) (x y t : ℝ) (a : Two) : ℝ :=
  ∫ z in stripe x y q t, P.fb X (P.atStyle (z-(t+x)) a.1) *
    P.fb X (P.atStyle (z+shift q-(t+y)) a.2)
def bankPair (S : Set Nat.Primes) (P : Palette) (X x y t : ℝ) (a : Two) : ℝ :=
  (∑ q ∈ patch S (y-x), weight q * bankReward P X q x y t a) - P.charge X (y-x) a
def bankEcho (S : Set Nat.Primes) (P : Palette) (X g x y t : ℝ) (a : Two) : ℝ :=
  bankPair S P X x y t a + exp (-g/2) *
    (bankPair S P X (x-g) y t a + bankPair S P X (y-g) x t a.swap)
def bankSorted (S : Set Nat.Primes) (P : Palette) (X g x y t : ℝ) (a : Two) : ℝ :=
  if x < y then bankEcho S P X g x y t a else bankEcho S P X g y x t a.swap
variable {C X U g : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
def remainder (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) : ℝ :=
  ∑ q ∈ patch S (y-x), weight q *
    (P.reward X R χ q x y i t a - bankReward P X q x y t a)
def remEcho (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  remainder P X R χ x y i t a + exp (-g/2) *
    (remainder P X R χ (x-g) y (ζ*i) t a + remainder P X R χ (y-g) x (ζ*i) t a.swap)
def remSorted (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  if x < y then remEcho P X R χ ζ g x y i t a else remEcho P X R χ ζ g y x i t a.swap
theorem pair_split (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) :
    P.cellScore X R χ x y i t a = bankPair S P X x y t a + remainder P X R χ x y i t a := by
  unfold Palette.cellScore remainder bankPair
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
theorem echo_split (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) :
    P.echoScore X R χ ζ g x y i t a =
      bankEcho S P X g x y t a + remEcho P X R χ ζ g x y i t a := by
  unfold Palette.echoScore remEcho bankEcho
  rw [pair_split, pair_split, pair_split]
  ring
theorem sorted_split (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) :
    P.sortedScore X R χ ζ g x y i t a =
      bankSorted S P X g x y t a + remSorted P X R χ ζ g x y i t a := by
  unfold Palette.sortedScore remSorted bankSorted
  split <;> exact echo_split .. 
end FlipBank
end
noncomputable section
namespace FlipBank
def xiValue (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1)
end FlipBank
end
end

-- analytic.ClipFull
section
noncomputable section
open Filter Real MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace Conjectures.Bsd.SeedTests.Window
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
lemma int_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (h : MeasurePreserving φ μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at *
  exact (integral_map h.measurable.aemeasurable hg).symm
lemma gauss_mean : ∫ x, x ∂gauss = 0 :=
  integral_id_gaussianReal
lemma gauss_sq : ∫ x, x^2 ∂gauss = 2 := by
  rw [← variance_of_integral_eq_zero (by fun_prop) gauss_mean,
    gauss, variance_fun_id_gaussianReal]
  norm_num
lemma gauss_intable_sq : Integrable (fun x => x^2) gauss := by
  by_contra h
  have := gauss_sq
  rw [integral_undef h] at this
  norm_num at this
lemma rot_rot (θ φ : ℝ) (v : ℝ × ℝ) : rot θ (rot φ v) = rot (θ + φ) v := by
  simp only [rot, cos_add, sin_add]
  congr 1 <;> ring
lemma rot_zero (v : ℝ × ℝ) : rot 0 v = v := by simp [rot]
namespace Rail
variable {d θ : ℝ} (R : Rail d θ)
lemma step (n : ℕ) : MeasurePreserving (railShift (n*d) (n*θ)) R.μ R.μ := by
  induction n with
  | zero =>
    have : railShift ((0:ℕ)*d) ((0:ℕ)*θ) = id := by
      funext z; simp [railShift, rot_zero]
    rw [this]
    exact MeasurePreserving.id _
  | succ n ih =>
    have : railShift (n.succ*d) (n.succ*θ) = railShift (n*d) (n*θ) ∘ railShift d θ := by
      funext z
      simp [railShift, add_mul, rot_rot]
      ring
    rw [this]
    exact ih.comp R.invariant
lemma rot_marginal (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1)) R.μ (volume.prod gauss) := by
  have h := ((measurePreserving_add_right volume (-(n*d))).prod
    (MeasurePreserving.id gauss)).comp (R.marginal.comp (R.step n))
  simpa only [Function.comp_def, Prod.map_apply, railShift, id_eq, add_neg_cancel_right] using h
lemma strip_fst {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving Prod.fst (R.strip s) (volume.restrict s) :=
  R.fst.restrict_preimage hs
lemma strip_rot {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  have h := (R.rot_marginal n).restrict_preimage (hs.preimage measurable_fst)
  rw [show (volume.prod gauss).restrict (Prod.fst ⁻¹' s)
    = (volume.restrict s).prod gauss by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]] at h
  exact h
lemma strip_marginal {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (fun z => (z.1,z.2.1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  simpa [rot_zero] using R.strip_rot hs 0
end Rail
end Conjectures.Bsd.SeedTests.Window
namespace FlipBank
private theorem clip_product_sq (u v a b h : ℝ) (hh : |h| ≤ 1) :
    |h * (clip a u * clip b v)| ≤ (u^2 + v^2) / 2 := by
  rw [abs_mul, abs_mul]
  apply (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hh).trans
  apply (mul_le_mul (clip_le a u) (clip_le b v) (abs_nonneg _) (abs_nonneg _)).trans
  linarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
private theorem marginal_moment {μ : Measure RailPoint} {ν : Measure ℝ}
    [IsFiniteMeasure ν] (u : RailPoint → ℝ)
    (hu : MeasurePreserving (fun z => (z.1, u z)) μ (ν.prod gauss)) :
    Integrable (fun z => u z ^ 2) μ ∧ (∫ z, u z ^ 2 ∂μ) = ν.real Set.univ * 2 := by
  constructor
  · exact hu.integrable_comp_of_integrable (gauss_intable_sq.comp_snd ν)
  · exact (int_map hu (fun z => z.2 ^ 2) (by fun_prop)).trans
      (by rw [integral_fun_snd (fun x : ℝ => x^2), gauss_sq, smul_eq_mul])
private theorem fb_bounded (P : Palette) (X : ℝ) (a : Style) :
    |P.fb X a| ≤ 2 * (bank X * 2) := by
  rw [Palette.fb, abs_mul, abs_of_pos (P.f_pos _)]
  exact mul_le_mul (P.f_le _) (P.abs_b _ _) (abs_nonneg _) (by norm_num)
def pairStyle (P : Palette) (q : PPIdx) (x y t : ℝ) (a : Two) (w : ℝ) : Two :=
  (P.atStyle (w - (t+x)) a.1, P.atStyle (w + shift q - (t+y)) a.2)
def pairClip (P : Palette) (q : PPIdx) (x y t : ℝ) (a : Two) (θ : Nat.Primes → ℝ)
    (b : ℝ) (z : RailPoint) : ℝ :=
  let A := pairStyle P q x y t a z.1
  P.ff A * (clip (P.C A.1 / b) z.2.1 *
    clip (P.C A.2 / b) (rot (ppAngle θ q) z.2).1)
/-- One common angular contribution, parametrized by the radius scale. -/
def clipReward {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (R : Tracks S θ) (q : PPIdx) (x y t : ℝ) (a : Two) (b : ℝ) : ℝ :=
  ∫ z, pairClip P q x y t a θ b z ∂R.strip q.1 (stripe x y q t)
private theorem pairClip_bound (P : Palette) (q : PPIdx) (x y t : ℝ) (a : Two)
    (θ : Nat.Primes → ℝ) (b : ℝ) (z : RailPoint) :
    |pairClip P q x y t a θ b z| ≤ 2 * (z.2.1^2 + (rot (ppAngle θ q) z.2).1^2) := by
  let A := pairStyle P q x y t a z.1
  have h := clip_product_sq z.2.1 (rot (ppAngle θ q) z.2).1
    (P.C A.1 / b) (P.C A.2 / b) 1 (by norm_num)
  rw [one_mul] at h
  unfold pairClip
  dsimp only
  rw [abs_mul, abs_of_pos (P.ff_pos _)]
  apply (mul_le_mul (P.ff_le A) h (abs_nonneg _) (by norm_num)).trans
  exact le_of_eq (by ring)
private theorem pairClip_meas (P : Palette) (q : PPIdx) (x y t : ℝ) (a : Two)
    (θ : Nat.Primes → ℝ) (b : ℝ) : Measurable (pairClip P q x y t a θ b) := by
  have mw := P.measurable_wrap
  have mc := P.meas
  unfold pairClip pairStyle Palette.ff Palette.f Palette.C Palette.z Palette.atStyle clip rot
  fun_prop
theorem clipReward_estimate {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (R : Tracks S θ) (q : PPIdx) (x y t : ℝ) (a : Two)
    (hp : q.1 ∈ S) (b : ℝ) :
    Integrable (pairClip P q x y t a θ b) (R.strip q.1 (stripe x y q t)) ∧
      |clipReward P R q x y t a b| ≤ 8 * width := by
  let s := stripe x y q t
  have hs : MeasurableSet s := measurableSet_Ioc
  let r := R.rail q.1 hp
  let μ := r.strip s
  let ν := volume.restrict s
  let _ : IsFiniteMeasure ν := by unfold ν s stripe; infer_instance
  let u (z : RailPoint) := z.2.1
  let v (z : RailPoint) := (rot (ppAngle θ q) z.2).1
  have hu : MeasurePreserving (fun z => (z.1, u z)) μ (ν.prod gauss) := r.strip_marginal hs
  have hv : MeasurePreserving (fun z => (z.1, v z)) μ (ν.prod gauss) := r.strip_rot hs (ppow q)
  obtain ⟨iu, eu⟩ := marginal_moment u hu
  obtain ⟨iv, ev⟩ := marginal_moment v hv
  have hvol : ν.real Set.univ ≤ width := by
    unfold ν s stripe
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal']
    apply max_le _ width_pos.le
    linarith [show min x (y - shift q) ≤ max x (y - shift q) from min_le_max]
  have ig : Integrable (fun z => 2 * (u z^2 + v z^2)) μ := (iu.add iv).const_mul _
  unfold clipReward
  rw [Tracks.strip, dite_eq_left hp]
  refine ⟨intable_of_bound _ ig (pairClip_meas P q x y t a θ b).aestronglyMeasurable (pairClip_bound P q x y t a θ b),
    abs_int_bound _ ig (pairClip_bound P q x y t a θ b) ?_⟩
  rw [integral_const_mul, integral_add iu iv, eu, ev]
  linarith
set_option maxHeartbeats 1200000 in
theorem reward_exact {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (P : Palette) (χ : Color) (q : PPIdx) (X x y i t : ℝ) (a : Two)
    (hp : q.1 ∈ S) :
    P.reward X R χ q x y i t a = bankReward P X q x y t a +
      i * hue χ q * clipReward P R q x y t a 1 +
      jitWeight X * clipReward P R q x y t a (jitter X) := by
  let s := stripe x y q t
  let μ := R.strip q.1 s
  let ν := volume.restrict s
  let _ : IsFiniteMeasure ν := by unfold ν s stripe; infer_instance
  let A := pairStyle P q x y t a
  let B (w : ℝ) := P.fb X (A w).1 * P.fb X (A w).2
  have mw := P.measurable_wrap
  have mb : Measurable B := by
    unfold B A pairStyle Palette.fb Palette.f Palette.b Palette.z Palette.atStyle
    fun_prop
  have ib : Integrable B ν := by
    refine intable_c mb.aestronglyMeasurable (2 * (bank X * 2) * (2 * (bank X * 2))) ?_
    intro w
    unfold B
    rw [abs_mul]
    exact mul_le_mul (fb_bounded P X _) (fb_bounded P X _) (abs_nonneg _)
      (by have := bank_nonneg X; positivity)
  have mp : MeasurePreserving Prod.fst μ ν := by
    unfold μ
    rw [Tracks.strip, dite_eq_left hp]
    exact (R.rail q.1 hp).strip_fst measurableSet_Ioc
  have ib' : Integrable (fun z => B z.1) μ := mp.integrable_comp_of_integrable ib
  have evalB : bankReward P X q x y t a = ∫ z, B z.1 ∂μ :=
    (int_map mp B mb.aestronglyMeasurable).symm
  have i₁ := (clipReward_estimate P R q x y t a hp 1).1.const_mul (i * hue χ q)
  have i₂ := (clipReward_estimate P R q x y t a hp (jitter X)).1.const_mul (jitWeight X)
  have ib₁ : Integrable (fun z => B z.1 + (i * hue χ q) * pairClip P q x y t a θ 1 z) μ :=
    ib'.add i₁
  unfold clipReward Palette.reward
  rw [evalB, ← integral_const_mul, ← integral_const_mul, ← integral_add ib' i₁,
    ← integral_add ib₁ i₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only [B, A, pairClip, pairStyle, Palette.payoff, Palette.fb, Palette.ff]
    rw [div_one, div_one]
    ring
end FlipBank
end
end

-- BankGeo
section
noncomputable section
open Filter Real
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
/-- Signed angular term, independent of X at fixed P and R. -/
def angular (P : Palette) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) : ℝ :=
  ∑ q ∈ patch S (y-x), weight q * (i * hue χ q * clipReward P R q x y t a 1)
def errorConstant : ℝ := 2 * (log 4 + 4) * exp (3/2) * (8 * width)
theorem errorConstant_pos : 0 < errorConstant := by
  have hw := width_pos
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold errorConstant
  positivity
/-- From the Radial Part2 jitter estimate, retaining exponential slack. -/
theorem jitter_weight_bound {X : ℝ} (hx : 0 ≤ X) : |jitWeight X| ≤ exp (-X) := by
  have hj : jitter X ≤ exp (-(100*X)) := by
    rw [jitter, exp_neg]
    gcongr
    exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  rw [abs_of_nonneg (jitWeight_nonneg X)]
  calc
    _ ≤ jitter X ^ 2 := div_le_self (by positivity) (by norm_num)
    _ ≤ exp (-(100*X)) ^ 2 := pow_le_pow_left₀ (jitter_pos _).le hj _
    _ ≤ _ := by rw [sq, ← exp_add]; gcongr; linarith
theorem correction_minus_angular (hS : Sᶜ.Finite) (P : Palette) (X : ℝ)
    (R : Tracks S θ) (χ : Color) (x y i t : ℝ) (a : Two) (hX : 0 ≤ X) :
    |remainder P X R χ x y i t a - angular P R χ x y i t a| ≤
      errorConstant * exp ((y-x)/2 - X) := by
  have hw := width_pos
  let C := 2 * (log 4 + 4) * exp (3/2)
  unfold remainder angular
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ q ∈ patch S (y-x), weight q * (exp (-X) * (8 * width)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hp : q.1 ∈ S :=
        (show q.1 ∈ S ∧ |y-x-shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).1
      rw [reward_exact R P χ q X x y i t a hp, ← mul_sub]
      rw [show ∀ a b c : ℝ, a + b + c - a - b = c from fun _ _ _ => by ring,
        abs_mul, abs_of_pos (weight_pos _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (jitter_weight_bound hX) (clipReward_estimate P R q x y t a hp _).2
          (abs_nonneg _) (exp_pos _).le) (weight_pos _).le
    _ = (∑ q ∈ patch S (y-x), weight q) * (exp (-X) * (8 * width)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (C * exp ((y-x)/2)) * (exp (-X) * (8 * width)) :=
      mul_le_mul_of_nonneg_right (FlipReduction.mass_bound S hS _) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg ((y-x)/2) X, exp_add]
      unfold errorConstant C
      ring
def double (F : ℝ → ℝ → ℝ → ℝ → Two → ℝ)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  F x y i t a + exp (-g / 2) * (F (x-g) y (ζ*i) t a + F (y-g) x (ζ*i) t a.swap)
theorem echo_minus_angular (hS : Sᶜ.Finite) (P : Palette) (X : ℝ)
    (R : Tracks S θ) (χ : Color) (ζ g x y i t : ℝ) (a : Two) (hX : 0 ≤ X) :
    |remEcho P X R χ ζ g x y i t a - double (angular P R χ) ζ g x y i t a| ≤
      3 * errorConstant * exp (|y-x|/2-X) := by
  let F := remainder P X R χ
  let G := angular P R χ
  have h (u v j : ℝ) (A : Two) :
      |F u v j t A - G u v j t A| ≤ errorConstant * exp ((v-u)/2-X) :=
    correction_minus_angular hS P X R χ u v j t A hX
  have ha : (y-x)/2-X ≤ |y-x|/2-X := by linarith [le_abs_self (y-x)]
  have hb : (x-y)/2-X ≤ |y-x|/2-X := by linarith [neg_le_abs (y-x)]
  have hc := errorConstant_pos
  unfold double remEcho
  rw [add_sub_add_comm, ← mul_sub, add_sub_add_comm (F (x-g) y (ζ*i) t a)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (exp_pos _)]
  refine (add_le_add (h x y i a) (mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add (h (x-g) y (ζ*i) a) (h (y-g) x (ζ*i) a.swap)))
      (exp_pos _).le)).trans ?_
  have e₁ : exp (-g/2) * exp ((y-(x-g))/2-X) = exp ((y-x)/2-X) := by
    rw [← exp_add]; congr 1; ring
  have e₂ : exp (-g/2) * exp ((x-(y-g))/2-X) = exp ((x-y)/2-X) := by
    rw [← exp_add]; congr 1; ring
  have k₁ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) hc.le
  have k₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) hc.le
  linear_combination 2 * k₁ + k₂ + errorConstant * e₁ + errorConstant * e₂
/-- For the full target span U=X, the entire jitter contribution, including
both echoes at any gap g, fits the existing 1/(4X) debit. -/
theorem jitter_full_span :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Set Nat.Primes), Sᶜ.Finite →
      ∀ {θ : Nat.Primes → ℝ} (P : Palette) (R : Tracks S θ) (χ : Color)
        (ζ g x y i t : ℝ) (a : Two), |y-x| ≤ X →
        |remEcho P X R χ ζ g x y i t a - double (angular P R χ) ζ g x y i t a| ≤
          X⁻¹/4 := by
  obtain ⟨D,hD⟩ := FlipReduction.pow_absorb (12 * errorConstant) 1 (δ:=1) one_pos
  filter_upwards [eventually_ge_atTop D, eventually_gt_atTop (0:ℝ)] with X hd hx
  intro S hs θ P R χ ζ g x y i t a hxy
  apply (echo_minus_angular hs P X R χ ζ g x y i t a hx.le).trans
  have hc := errorConstant_pos
  calc
    _ ≤ 3 * errorConstant * exp (-(X/2)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ _ := by
      have h := hD X hd
      rw [pow_one, one_mul] at h
      rw [exp_neg]
      field_simp
      linarith
/-- Signed angular sum including both echoes, oriented like sortedScore. -/
def angularSorted (P : Palette) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  if x < y then double (angular P R χ) ζ g x y i t a
  else double (angular P R χ) ζ g y x i t a.swap
theorem sorted_no_jitter :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Set Nat.Primes), Sᶜ.Finite →
      ∀ {θ : Nat.Primes → ℝ} (P : Palette) (R : Tracks S θ) (χ : Color)
        (ζ g x y i t : ℝ) (a : Two), |y-x| ≤ X →
        P.sortedScore X R χ ζ g x y i t a + (width^2 * 0 - X⁻¹/4) ≤
          bankSorted S P X g x y t a + angularSorted P R χ ζ g x y i t a := by
  filter_upwards [jitter_full_span] with X h
  intro S hS θ P R χ ζ g x y i t a hd
  rw [sorted_split, mul_zero, zero_sub, add_assoc]
  apply add_le_add le_rfl
  unfold remSorted angularSorted
  split
  · have h₀ := (abs_le.mp (h S hS P R χ ζ g x y i t a hd)).2
    linarith only [h₀]
  · have h₀ := (abs_le.mp (h S hS P R χ ζ g y x i t a.swap
      ((abs_sub_comm x y).le.trans hd))).2
    linarith only [h₀]
end FlipBank
end
noncomputable section
open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank
def patchScale : ℝ := 2 * (Real.log 4 + 4) * exp (3/2)
theorem patchScale_pos : 0 < patchScale := by unfold patchScale; positivity
theorem mass_bound (S : Set Nat.Primes) (d : ℝ) :
    ∑ q ∈ patch S d, weight q ≤ patchScale * exp (d/2) := by
  classical
  unfold patchScale
  open Real Finset in
    let T := patch S d
    let X := exp (d + 1)
    let g : PPIdx → ℕ × Bool := fun q => (q.1.val, q.2)
    have bd (q : PPIdx) (hq : q ∈ T) : |d - shift q| ≤ 1 :=
      (show q.1 ∈ S ∧ |d - shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).2
    have sub : T.image g ⊆ (⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool)) := by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      refine mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,q.1.property⟩,mem_univ _⟩
      change (q.1.val : ℝ) ≤ exp (d+1)
      have h : logp q.1 ≤ d + 1 := by linarith [(abs_le.mp (bd q hq)).1,logp_le_shift q]
      exact (Real.log_le_iff_le_exp (by exact_mod_cast q.1.property.pos)).mp h
    have inj : Function.Injective g := by
      rintro ⟨p,b⟩ ⟨r,c⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : ℕ × Bool => z.2) h)
    have tot : (∑ q ∈ T, logp q.1) ≤ 2 * ((log 4 + 4) * X) := by
      calc
        _ = ∑ t ∈ T.image g, log (t.1 : ℝ) := (sum_image inj.injOn).symm
        _ ≤ ∑ t ∈ ⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool), log (t.1 : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg sub ?_
          intro t ht _
          have hp := (Nat.mem_primesLE.mp (mem_product.mp ht).1).2
          exact log_nonneg (by exact_mod_cast hp.one_le)
        _ = 2 * Chebyshev.theta X := by
          rw [sum_product,Chebyshev.theta_eq_sum_primesLE,mul_sum]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Chebyshev.theta_le_psi X).trans
          (Chebyshev.psi_le_const_mul_self (exp_pos _).le)) (by norm_num)
    calc
      _ ≤ ∑ q ∈ T, logp q.1 * exp ((1-d)/2) := by
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr ?_) (logp_pos _).le
        linarith [(abs_le.mp (bd q hq)).2]
      _ = (∑ q ∈ T, logp q.1) * exp ((1-d)/2) := (sum_mul _ _ _).symm
      _ ≤ 2 * ((log 4 + 4) * X) * exp ((1-d)/2) :=
        mul_le_mul_of_nonneg_right tot (exp_pos _).le
      _ = _ := by
        dsimp [X]
        rw [mul_assoc (2 * (log 4 + 4)),← exp_add,← mul_assoc 2,
            mul_assoc (2 * (log 4 + 4)),← exp_add]
        ring_nf
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
end FlipBank
end
noncomputable section
namespace FlipBank
open Filter Real Finset FlipGeo FlipReduction
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
variable {C B X U g : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
def reach (B X : ℝ) := 20 * log X - 2 * log (128 * B)
lemma reach_eq (hb : 0 < B) (hx : 0 < X) : B * (4 * exp (reach B X/2)) = X^10/32 := by
  have hl : reach B X/2 = log (X^10) - log (128*B) := by
    rw [log_pow]
    unfold reach
    norm_num
    <;> ring
  rw [hl, exp_sub, exp_log (by positivity : 0 < X^10), exp_log (by positivity : 0 < 128*B)]
  field_simp
  <;> ring
end FlipBank
end
noncomputable section
open Filter Real Finset FlipReduction
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
namespace FlipBank
end FlipBank
end
noncomputable section
open Filter Real Finset FlipReduction
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
namespace FlipBank.Short
private lemma mem_patch' (S : Set Nat.Primes) {d : ℝ} {q : PPIdx} :
    q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _
private abbrev C : ℝ := (Real.log 4 + 4) * Real.exp 1
private def Q (S : Set Nat.Primes) (d : ℝ) : Finset PPIdx :=
  (patch S d).filter (fun q => q.2 = true)
private lemma mass_le (S : Set Nat.Primes) (d : ℝ) :
    ∑ q ∈ Q S d, weight q ≤ C := by
  classical
  let a := exp ((d-1)/2)
  let b := exp ((d+1)/2)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hba : b = exp 1 * a := by dsimp [a,b]; rw [← Real.exp_add]; congr 1; ring
  have hq {q : PPIdx} (hq : q ∈ Q S d) :
      q.2 = true ∧ a ≤ (q.1.val : ℝ) ∧ (q.1.val : ℝ) ≤ b ∧
      weight q = logp q.1 / (q.1.val : ℝ) := by
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hq
    have hs := ((mem_patch' S).mp hm).2
    have hshift : shift q = 2 * logp q.1 := by simp [shift,ppow,ht]
    rw [hshift, abs_le] at hs
    have hp : (0 : ℝ) < (q.1.val : ℝ) := by exact_mod_cast q.1.property.pos
    have he : exp (logp q.1) = (q.1.val : ℝ) := Real.exp_log hp
    refine ⟨ht, ?_, ?_, ?_⟩
    · rw [← he]; exact exp_le_exp.mpr (by linarith [hs.1, hs.2])
    · rw [← he]; exact exp_le_exp.mpr (by linarith [hs.1, hs.2])
    · rw [weight, hshift, show -(2 * logp q.1) / 2 = -logp q.1 by ring,
        Real.exp_neg, he, div_eq_mul_inv]
  let f := fun q : PPIdx => q.1.val
  have hinj : Set.InjOn f (↑(Q S d)) := by
    intro i hi j hj he
    exact Prod.ext (Subtype.ext he) ((hq hi).1.trans (hq hj).1.symm)
  have hsub : (Q S d).image f ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor ((hq hq').2.2.1)), q.1.property⟩
  have hlogs : ∑ q ∈ Q S d, logp q.1 ≤ Chebyshev.theta b := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    calc
      _ = ∑ n ∈ (Q S d).image f, Real.log (n : ℝ) := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro n hn _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_le))
  have hmul : (∑ q ∈ Q S d, weight q) * a ≤ ∑ q ∈ Q S d, logp q.1 := by
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro q h
    rw [(hq h).2.2.2]
    have hp : 0 < (q.1.val : ℝ) := by exact_mod_cast q.1.property.pos
    calc
      _ ≤ (logp q.1 / (q.1.val : ℝ)) * q.1.val :=
        mul_le_mul_of_nonneg_left (hq h).2.1 (div_nonneg (logp_pos _).le hp.le)
      _ = _ := div_mul_cancel₀ _ hp.ne'
  have hl := hmul.trans (hlogs.trans (Chebyshev.theta_le_log4_mul_x hb.le))
  rw [hba, ← mul_assoc] at hl
  exact (le_of_mul_le_mul_right hl ha).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
private lemma weighted {S : Set Nat.Primes} {d : ℝ} {f : PPIdx → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q ∈ Q S d, |f q| ≤ K) :
    |∑ q ∈ Q S d, weight q * f q| ≤ K * C := by
  calc
    _ ≤ ∑ q ∈ Q S d, |weight q * f q| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ q ∈ Q S d, weight q * K := by
      apply sum_le_sum; intro q hq; rw [abs_mul, abs_of_pos (weight_pos q)]
      exact mul_le_mul_of_nonneg_left (h q hq) (weight_pos q).le
    _ ≤ K*C := by rw [← Finset.sum_mul, mul_comm K]; gcongr; exact mass_le S d
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
def first (P : Palette) (R : Tracks S θ) (χ : Color)
    (u v : ℝ) (a : Two) : ℝ :=
  ∑ q ∈ (patch S (v-u)).filter (fun q => q.2 = false),
      weight q * (hue χ q * clipReward P R q u v 0 a 1)
lemma shift_clip (P : Palette) (R : Tracks S θ)
    (q : PPIdx) (x y t : ℝ) (a : Two) :
    clipReward P R q (t+x) (t+y) 0 a 1 = clipReward P R q x y t a 1 := by
  have eq : stripe (t+x) (t+y) q 0 = stripe x y q t := by
    simp only [stripe, zero_add, add_sub_assoc t y (shift q), max_add_add_left, min_add_add_left]
  simp only [clipReward, pairClip, pairStyle, eq, zero_add]
lemma square (P : Palette) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) (hi : |i| = 1) :
    |angular P R χ x y i t a - i * first P R χ (t+x) (t+y) a| ≤ 8 * width * C := by
  let F := fun q : PPIdx => weight q * (i * hue χ q * clipReward P R q x y t a 1)
  have ht : t + y - (t + x) = y - x := by ring
  have eq : (∑ q ∈ Q S (y-x), F q) +
      (∑ q ∈ (patch S (y-x)).filter (fun q => q.2 = false), F q)
        = ∑ q ∈ patch S (y-x), F q := by
    simpa only [Q, Bool.eq_false_eq_not_eq_true] using
      (sum_filter_add_sum_filter_not (patch S (y-x)) (fun q => q.2 = true) F)
  have hs : i * first P R χ (t+x) (t+y) a =
      ∑ q ∈ (patch S (y-x)).filter (fun q => q.2 = false), F q := by
    unfold first
    rw [ht, mul_sum]
    apply sum_congr rfl
    intro q _
    rw [shift_clip]
    unfold F
    ring
  have hh : 0 ≤ 8 * width := by have := width_pos; positivity
  have h := weighted (S:=S) (d:=y-x)
    (f:=fun q => i * hue χ q * clipReward P R q x y t a 1) hh (by
      intro q hq
      have hp := ((mem_patch' S).mp (mem_filter.mp hq).1).1
      have hu : |hue χ q| = 1 := by rw [hue,abs_pow]; split <;> simp
      rw [abs_mul, abs_mul, hi, hu, one_mul, one_mul]
      exact (clipReward_estimate P R q x y t a hp 1).2)
  change |(∑ q ∈ patch S (y-x), F q) - i * first P R χ (t+x) (t+y) a| ≤ _
  rw [hs, ← eq, add_sub_cancel_right]
  exact h
end FlipBank.Short
end
noncomputable section
open Filter Real Finset FlipReduction MeasureTheory
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
namespace FlipBank.Short
theorem origin_clip (θ : Nat.Primes → ℝ) (P : Palette) (q : PPIdx)
    (u v : ℝ) (a : Two) :
    clipReward P (echoTracks Set.univ θ) q u v 0 a 1 =
      clipReward P (echoTracks Set.univ θ) q 0 (v-u) 0 a 1 := by
  let μ : Measure RailPoint := volume.prod (gauss.prod gauss)
  let T : RailPoint → RailPoint := fun z => (z.1 + u,z.2)
  have ht : MeasurePreserving T μ μ :=
    (measurePreserving_add_right volume u).prod (MeasurePreserving.id _)
  have eq : T ⁻¹' (Prod.fst ⁻¹' stripe u v q 0) = Prod.fst ⁻¹' stripe 0 (v-u) q 0 := by
    ext z
    simp only [T, Set.mem_preimage, stripe, Set.mem_Ioc, zero_add, max_lt_iff,
      ← min_add_add_right]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₃
      exact ⟨⟨by linarith,by linarith⟩,le_min (by linarith) (by linarith)⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₃
      exact ⟨⟨by linarith,by linarith⟩,le_min (by linarith) (by linarith)⟩
  have ht' := ht.restrict_preimage
    (show MeasurableSet (Prod.fst ⁻¹' stripe u v q 0 : Set RailPoint)
      from measurableSet_Ioc.preimage measurable_fst)
  rw [eq] at ht'
  have ha := (clipReward_estimate P (echoTracks Set.univ θ) q u v 0 a (Set.mem_univ _) 1).1
  simp only [Tracks.strip, dite_eq_left (Set.mem_univ q.1)] at ha
  have hm := int_map ht' (pairClip P q u v 0 a θ 1) ha.aestronglyMeasurable
  have he (z : RailPoint) : pairClip P q u v 0 a θ 1 (T z) =
      pairClip P q 0 (v-u) 0 a θ 1 z := by
    simp only [pairClip, pairStyle, T, zero_add, add_sub_cancel_right, sub_zero,
      show z.1 + u + shift q - v = z.1 + shift q - (v-u) by ring]
  simp_rw [he] at hm
  simp only [clipReward, Tracks.strip, dite_eq_left (Set.mem_univ q.1)]
  exact hm.symm
theorem origin_first (θ : Nat.Primes → ℝ) (χ : Color) (P : Palette) (u v : ℝ) (a : Two) :
    first P (echoTracks Set.univ θ) χ u v a =
      first P (echoTracks Set.univ θ) χ 0 (v-u) a := by
  unfold first
  rw [sub_zero]
  apply sum_congr rfl
  intro q _
  rw [origin_clip θ P q u v a]
end Short
end FlipBank
end
end

-- Family
section
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Petite
private lemma neg_clip (a x : ℝ) : clip a (-x) = -clip a x := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]
  linarith
private theorem centered (a : ℝ) : (∫ u, clip a u ∂gauss) = 0 := by
  have hr : MeasurePreserving (fun u => -u) gauss gauss :=
    ⟨by fun_prop, by rw [gauss, gaussianReal_map_neg, neg_zero]⟩
  have h := int_map hr (clip a) (by unfold clip; fun_prop)
  simp_rw [neg_clip, integral_neg] at h
  linarith
theorem inner_bound (φ a b : ℝ) :
    |∫ v : ℝ × ℝ, clip a v.1 * clip b (rot φ v).1 ∂gauss.prod gauss| ≤
      2 * |cos φ| := by
  let μ := gauss.prod gauss
  let F : ℝ × ℝ → ℝ := fun v => clip a v.1 * clip b (rot φ v).1
  let H : ℝ × ℝ → ℝ := fun v => clip a v.1 * clip b (sin φ * v.2)
  have iz : (∫ v, H v ∂μ) = 0 := by
    dsimp only [H,μ]
    rw [integral_prod_mul (clip a) (fun v => clip b (sin φ*v)),centered,zero_mul]
  have ib (f : (ℝ × ℝ) → ℝ) (hf : Measurable f) :
      Integrable (fun v => clip a v.1 * clip b (f v)) μ := by
    refine intable_c (by unfold clip; fun_prop) (|a| * |b|) ?_
    intro v
    rw [abs_mul]
    exact mul_le_mul (clip_le_left ..) (clip_le_left ..) (abs_nonneg _) (abs_nonneg _)
  have iff' : Integrable F μ := ib (fun v => (rot φ v).1) (by unfold rot; fun_prop)
  have ih : Integrable H μ := ib (fun v => sin φ * v.2) (by fun_prop)
  change |∫ v, F v ∂μ| ≤ _
  rw [← sub_zero (∫ v, F v ∂μ), ← iz, ← integral_sub iff' ih]
  refine abs_int_bound (fun v => |cos φ| * v.1^2)
    ((gauss_intable_sq.comp_fst gauss).const_mul _) ?_ ?_
  · intro v
    dsimp only [F,H,rot]
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul (clip_le _ _) (clip_sub_le _ _ _) (abs_nonneg _) (abs_nonneg _)).trans
    rw [add_sub_cancel_right,abs_mul]
    exact le_of_eq (by rw [mul_left_comm, ← sq, sq_abs])
  · dsimp only [μ]
    rw [integral_const_mul,integral_fun_fst (fun u : ℝ => u^2),gauss_sq,probReal_univ,one_smul,mul_comm]
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
def Canonical (R : Tracks S θ) : Prop :=
  ∀ p hp, (R.rail p hp).μ = volume.prod (gauss.prod gauss)
end Petite
end FlipBank
end
end

-- Count
section
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
def sgn (φ : ℝ) : ℝ := if cos φ < 0 then -1 else 1
def folded (φ : ℝ) : ℝ := if cos φ < 0 then π - φ else φ
def cov (φ a b : ℝ) : ℝ :=
  ∫ v : ℝ × ℝ, clip a v.1 * clip b (rot φ v).1 ∂gauss.prod gauss
private lemma negclip (x y : ℝ) : clip x (-y) = -clip x y := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]; linarith
theorem cov_flip (φ a b : ℝ) : cov (π-φ) a b = -cov φ a b := by
  have hr : MeasurePreserving (fun u => -u) gauss gauss :=
    ⟨by fun_prop, by rw [gauss, gaussianReal_map_neg, neg_zero]⟩
  have hh := int_map (hr.prod (MeasurePreserving.id gauss))
    (fun v : ℝ × ℝ => clip a v.1 * clip b (rot (π-φ) v).1)
    (by unfold rot clip; fun_prop)
  unfold cov
  rw [← hh, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  change clip a (-v.1) * clip b (rot (π-φ) (-v.1,v.2)).1 = _
  simp only [rot, cos_pi_sub, sin_pi_sub, negclip, neg_mul, mul_neg, neg_neg]
theorem cov_signed (φ a b : ℝ) : cov φ a b = sgn φ * cov (folded φ) a b := by
  unfold sgn folded
  split
  · rw [cov_flip]; ring
  · rw [one_mul]
end FlipBank.Angle
end
noncomputable section
open MeasureTheory Real Finset FlipReduction
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
namespace FlipBank.Angle
def profile (P : Palette) (q : PPIdx) (x y : ℝ) (a : Two) (φ : ℝ) :=
  ∫ w in stripe x y q 0,
    P.ff (pairStyle P q x y 0 a w) *
      cov φ (P.C (pairStyle P q x y 0 a w).1) (P.C (pairStyle P q x y 0 a w).2)
theorem clip_signed {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {R : Tracks S θ}
    (hR : Petite.Canonical R) (P : Palette) (q : PPIdx) (hp : q.1 ∈ S) (x y : ℝ) (a : Two) :
    clipReward P R q x y 0 a 1 =
      sgn (ppAngle θ q) * profile P q x y a (folded (ppAngle θ q)) := by
  let ν := volume.restrict (stripe x y q 0)
  have hstrip : R.strip q.1 (stripe x y q 0) = ν.prod (gauss.prod gauss) := by
    rw [Tracks.strip, dite_eq_left hp, Rail.strip, hR]
    rw [show Prod.fst ⁻¹' stripe x y q 0 = stripe x y q 0 ×ˢ
        (Set.univ : Set (ℝ × ℝ)) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hi := (clipReward_estimate P R q x y 0 a hp 1).1
  rw [hstrip] at hi
  haveI : IsFiniteMeasure ν := by unfold ν stripe; infer_instance
  rw [clipReward,hstrip,integral_prod _ hi,profile,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  let A := pairStyle P q x y 0 a z
  change (∫ v : ℝ × ℝ, P.ff A * (clip (P.C A.1 / 1) v.1 *
    clip (P.C A.2 / 1) (rot (ppAngle θ q) v).1) ∂gauss.prod gauss) = _
  simp only [div_one, integral_const_mul]
  change P.ff A * cov (ppAngle θ q) (P.C A.1) (P.C A.2) = _
  rw [cov_signed (ppAngle θ q), mul_left_comm]
end Angle
end FlipBank
end
end

-- Signed
section
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
theorem cov_pair_intable (a b : ℝ) (f : (ℝ × ℝ) → ℝ) (hf : Measurable f) :
    Integrable (fun v => clip a v.1 * clip b (f v)) (gauss.prod gauss) := by
  refine intable_c (by unfold clip; fun_prop) (|a| * |b|) ?_
  intro v
  rw [abs_mul]
  exact mul_le_mul (clip_le_left ..) (clip_le_left ..) (abs_nonneg _) (abs_nonneg _)
end FlipBank.Angle
end
noncomputable section
open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
theorem wrap_step (P : Palette) (x y : ℝ) (h : x ≤ y) :
    P.wrap y - P.wrap x ≤ y-x := by
  rcases le_total P.period (P.wrap x + (y-x)) with k|k
  · linarith [(P.wrap_mem y).2]
  have ht : P.wrap x + (y-x) ∈ Set.Ioc 0 P.period :=
    ⟨by linarith [(P.wrap_mem x).1], k⟩
  have hw (t : ℝ) (ht : t ∈ Set.Ioc 0 P.period) : P.wrap t = t := by
    exact toIocMod_eq_self P.period_pos |>.mpr (by simpa using ht)
  have eq : y = P.wrap x + (y-x) + toIocDiv P.period_pos 0 x • P.period := by
    have he := toIocMod_add_toIocDiv_zsmul P.period_pos 0 x
    change P.wrap x + _ = x at he
    rw [add_right_comm, he]
    ring
  have hm : P.wrap y = P.wrap (P.wrap x + (y-x)) := by
    conv => lhs; rw [eq]
    exact toIocMod_add_zsmul .. 
  rw [hm,hw _ ht]
  linarith
theorem wrap_total (P : Palette) (t : ℝ) :
    (∫ w in Set.Ioc 0 width, P.wrap (t+w)) = ∫ w in Set.Ioc 0 width, P.wrap w := by
  have hp : Function.Periodic P.wrap P.period := toIocMod_periodic P.period_pos 0
  have hn : (P.n : ℝ) ≠ 0 := by exact_mod_cast P.np.ne'
  have he : P.n • P.period = width := by
    rw [nsmul_eq_mul,Palette.period,mul_div_cancel₀ _ hn]
  have hw := hp.nsmul P.n
  rw [he] at hw
  rw [← intervalIntegral.integral_of_le width_pos.le, ← intervalIntegral.integral_of_le width_pos.le,
      intervalIntegral.integral_comp_add_left P.wrap, add_zero, hw.intervalIntegral_add_eq _ 0, zero_add]
theorem wrap_integrable (P : Palette) (t : ℝ) :
    Integrable (fun w => P.wrap (t+w)) (volume.restrict (Set.Ioc 0 width)) := by
  have hh := P.measurable_wrap
  refine intable_c (hh.comp (measurable_const.add measurable_id)).aestronglyMeasurable P.period ?_
  intro w
  rw [abs_of_pos (P.wrap_mem _).1]
  exact (P.wrap_mem _).2
theorem wrap_dist_of_le (P : Palette) (t s : ℝ) (hle : t ≤ s) :
    (∫ w in Set.Ioc 0 width, |P.wrap (s+w) - P.wrap (t+w)|) ≤ 2 * width * |s-t| := by
  have hi : Integrable (fun w => P.wrap (s+w) - P.wrap (t+w)) (volume.restrict (Set.Ioc 0 width)) := (wrap_integrable P s).sub (wrap_integrable P t)
  have hc : Integrable (fun _ : ℝ => 2*(s-t)) (volume.restrict (Set.Ioc 0 width)) :=
    integrable_const _
  apply (integral_mono hi.abs (hc.sub hi) ?_).trans
  · dsimp only [Pi.sub_apply]
    rw [integral_sub hc hi, integral_sub (wrap_integrable P s) (wrap_integrable P t),
      wrap_total P s, wrap_total P t, sub_self, sub_zero, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le width_pos.le, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact le_of_eq (by ring)
  · intro w
    change |P.wrap (s+w)-P.wrap (t+w)| ≤ 2*(s-t) - (P.wrap (s+w)-P.wrap (t+w))
    have h := wrap_step P (t+w) (s+w) (by linarith)
    rw [abs_le]
    constructor <;> linarith
theorem wrap_dist (P : Palette) (t s : ℝ) :
    (∫ w in Set.Ioc 0 width, |P.wrap (s+w) - P.wrap (t+w)|) ≤ 2 * width * |s-t| := by
  rcases le_total t s with h|h
  · exact wrap_dist_of_le P _ _ h
  · simp_rw [abs_sub_comm s t, abs_sub_comm (P.wrap (s+_)) (P.wrap (t+_))]
    exact wrap_dist_of_le P _ _ h
end FlipBank.Angle
end
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
theorem clip_scale (a x k : ℝ) (hk : 0 ≤ k) :
    clip (k*a) (k*x) = k * clip a x := by
  rw [clip,clip, ← mul_add, ← mul_sub, abs_mul,abs_mul,abs_of_nonneg hk]
  ring
theorem wrap_f (P : Palette) (x : ℝ) :
    P.wrap (P.wrap x) = P.wrap x := (toIocMod_eq_self _).mpr (by simpa using P.wrap_mem x)
def weightedClip (P : Palette) (x c u : ℝ) := P.f x * clip (P.C (x,c)) u
theorem weightedClip_dist_of_le (P : Palette) (x y c u : ℝ)
    (h : P.wrap x ≤ P.wrap y) :
    |weightedClip P y c u - weightedClip P x c u| ≤ 2 * |P.wrap y - P.wrap x| * |u| := by
  let k := exp ((P.wrap x - P.wrap y) / 2)
  have hk : 0 ≤ k := (exp_pos _).le
  have hu : k ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he : 2 * (1-k) ≤ |P.wrap y - P.wrap x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    unfold k
    linarith [add_one_le_exp ((P.wrap x - P.wrap y)/2)]
  have hf : P.f y = P.f x * k * k := by
    unfold Palette.f k
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
    congr 2
    ring
  have hz : P.C (x,c) = k * P.C (y,c) := by
    simp only [Palette.C,Palette.z,k]
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  have eq : weightedClip P y c u - weightedClip P x c u =
      P.f x * (k * (clip (P.C (x,c)) (k*u) - clip (P.C (x,c)) u) +
        (k-1)*clip (P.C (x,c)) u) := by
    unfold weightedClip
    rw [hf,hz,clip_scale _ _ _ hk]
    ring
  rw [eq,abs_mul,abs_of_pos (P.f_pos _)]
  apply (mul_le_mul (P.f_le _) (abs_add_le ..) (abs_nonneg _) (by norm_num)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hk, abs_of_nonpos (sub_nonpos.mpr hu)]
  have hc := clip_sub_le (P.C (x,c)) (k*u) u
  rw [← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hu)] at hc
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hu hc (abs_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (clip_le _ _) (by linarith))) (by norm_num : (0:ℝ) ≤ 2)).trans
  nlinarith only [mul_le_mul_of_nonneg_right he (abs_nonneg u)]
theorem weightedClip_dist (P : Palette) (x y c u : ℝ) :
    |weightedClip P y c u - weightedClip P x c u| ≤ 2 * |P.wrap y - P.wrap x| * |u| := by
  rcases le_total (P.wrap x) (P.wrap y) with h|h
  · exact weightedClip_dist_of_le P x y c u h
  · rw [abs_sub_comm, abs_sub_comm (P.wrap y)]
    exact weightedClip_dist_of_le P y x c u h
end FlipBank.Angle
end
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
def density (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (φ w : ℝ) :=
  P.ff (pairStyle P q 0 d 0 a w) *
    cov φ (P.C (pairStyle P q 0 d 0 a w).1) (P.C (pairStyle P q 0 d 0 a w).2)
theorem density_bound (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (φ w : ℝ) :
    |density P q d a φ w| ≤ 8 := by
  rw [density,abs_mul,abs_of_pos (P.ff_pos _)]
  apply (mul_le_mul (P.ff_le _) (Petite.inner_bound φ _ _) (abs_nonneg _) (by norm_num)).trans
  linarith [abs_cos_le_one φ]
theorem density_integrable (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (φ : ℝ) :
    Integrable (density P q d a φ) (volume.restrict (Set.Ioc 0 width)) := by
  refine intable_c ?_ 8 (density_bound P q d a φ)
  let A := pairStyle P q 0 d 0 a
  have mw := P.measurable_wrap
  have mc := P.meas
  have hm : Measurable (fun z : ℝ × ℝ × ℝ =>
      clip (P.C (A z.1).1) z.2.1 * clip (P.C (A z.1).2) (rot φ z.2).1) := by
    unfold A pairStyle Palette.C Palette.z Palette.atStyle clip rot
    fun_prop
  have hf : Measurable (fun w => P.ff (A w)) := by
    unfold A pairStyle Palette.ff Palette.f Palette.atStyle
    fun_prop
  exact (hf.stronglyMeasurable.mul (hm.stronglyMeasurable.integral_prod_right'
     (ν:=gauss.prod gauss))).aestronglyMeasurable
def disp (q : PPIdx) (d : ℝ) (a : Two) : ℝ := shift q - d + a.2.1
end FlipBank.Angle
end
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
def edge (l r : ℝ) := (Set.Ioc (min l r) (max l r)).indicator (fun _ => (8:ℝ))
theorem edge_nn (l r w : ℝ) : 0 ≤ edge l r w := by
  simp only [edge, Set.indicator]
  split <;> norm_num
theorem edge_int (l r : ℝ) : Integrable (edge l r) (volume.restrict (Set.Ioc 0 width)) :=
  (integrable_const _).indicator measurableSet_Ioc
theorem edge_total (l r : ℝ) :
    (∫ w in Set.Ioc 0 width, edge l r w) ≤ 8 * |l-r| := by
  rw [edge, setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (measureReal_mono Set.inter_subset_right measure_Ioc_lt_top.ne).trans
  rw [volume_real_Ioc_of_le min_le_max]
  rcases le_total l r with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
def cut (l : ℝ) (F : ℝ → ℝ) := (Set.Ioc l (l+width)).indicator F
theorem cut_swap (l r : ℝ) (F : ℝ → ℝ) (w : ℝ) (h : |F w| ≤ 8) :
    |cut l F w - cut r F w| ≤ edge l r w + edge (l+width) (r+width) w := by
  have aux (x y : ℝ) (hx : w ∈ Set.Ioc x (x+width)) (hy : w ∉ Set.Ioc y (y+width)) :
      |F w| ≤ edge x y w + edge (x+width) (y+width) w := by
    rw [Set.mem_Ioc, not_and_or] at hy
    rcases hy with hn | hn
    · have he : w ∈ Set.Ioc (min x y) (max x y) :=
        ⟨(min_le_left _ _).trans_lt hx.1, (le_of_not_gt hn).trans (le_max_right _ _)⟩
      unfold edge
      rw [Set.indicator_of_mem he]
      exact h.trans (le_add_of_nonneg_right (edge_nn _ _ _))
    · have he : w ∈ Set.Ioc (min (x+width) (y+width)) (max (x+width) (y+width)) :=
        ⟨(min_le_right _ _).trans_lt (lt_of_not_ge hn), hx.2.trans (le_max_left _ _)⟩
      unfold edge
      rw [Set.indicator_of_mem he]
      exact h.trans (le_add_of_nonneg_left (edge_nn _ _ _))
  have hp := add_nonneg (edge_nn l r w) (edge_nn (l+width) (r+width) w)
  unfold cut
  by_cases hx : w ∈ Set.Ioc l (l+width) <;> by_cases hy : w ∈ Set.Ioc r (r+width)
  · simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, sub_self, abs_zero] using hp
  · rw [Set.indicator_of_mem hx,Set.indicator_of_notMem hy,sub_zero]
    exact aux _ _ hx hy
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_mem hy,zero_sub,abs_neg]
    simpa only [edge,min_comm r l,max_comm r l,min_comm (r+width) (l+width),
      max_comm (r+width) (l+width)] using aux _ _ hy hx
  · simpa only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, sub_self, abs_zero] using hp
theorem profile_eq (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (φ : ℝ) :
    profile P q 0 d a φ =
      ∫ w in Set.Ioc 0 width, cut (d-shift q) (density P q d a φ) w := by
  rw [cut,setIntegral_indicator measurableSet_Ioc]
  have heq : Set.Ioc 0 width ∩ Set.Ioc (d-shift q) (d-shift q + width) = stripe 0 d q 0 := by
    ext w
    simp only [stripe,zero_add,Set.mem_inter_iff,Set.mem_Ioc,max_lt_iff,← min_add_add_right,
      le_min_iff]
    tauto
  rw [heq]
  rfl
end Angle
end FlipBank
end
end

-- Gaussian
section
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace Quaternion
open Conjectures.Bsd.SeedTests.Window
namespace ShortGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (E) in
/-- Centered Gaussian of covariance 2 times the identity. -/
def law : Measure E := (stdGaussian E).map (fun x : E => √2 • x)
instance : IsProbabilityMeasure (law E) :=
  by unfold law; infer_instance
theorem char_law (t : E) : charFun (law E) t = Complex.exp (- (‖t‖:ℂ)^2) := by
  rw [law,charFun_map_smul,charFun_stdGaussian,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < √(2:ℝ)),Complex.ofReal_mul,mul_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  congr 1
  ring
private theorem char_gauss (t : ℝ) :
    charFun gauss t = Complex.exp (-(t:ℂ)^2) := by
  rw [gauss,charFun_gaussianReal]
  congr 1
  norm_num
private theorem dual_sum (L : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    L (x,y) = L (1,0)*x + L (0,1)*y := by
  calc
    _ = L (x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ)) := by simp
    _ = _ := by rw [map_add,map_smul,map_smul]; simp [mul_comm]
private theorem char_joint (u v : E) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((law E).map (fun w => (⟪w,u⟫,⟪w,v⟫))) L =
      Complex.exp (- (‖L (1,0) • u + L (0,1) • v‖:ℂ)^2) := by
  rw [charFunDual_apply,integral_map (by fun_prop) (by fun_prop),
    ← char_law,charFun_apply]
  apply integral_congr_ae
  filter_upwards with w
  rw [dual_sum,inner_add_right,real_inner_smul_right,real_inner_smul_right]
private theorem char_pair (φ : ℝ) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (pair φ) L =
      Complex.exp ( - ((L (1,0) + L (0,1) * cos φ:ℝ):ℂ)^2 -
        ((L (0,1)*sin φ:ℝ):ℂ)^2) := by
  let a := L (1,0) + L (0,1)*cos φ
  let b := L (0,1)*sin φ
  have he (z : ℝ × ℝ) : L (pairAt φ z) = a*z.1 + b*z.2 := by
    unfold a b pairAt
    rw [dual_sum]
    ring
  have hm : charFunDual (pair φ) L = charFun gauss a * charFun gauss b := by
    rw [charFunDual_apply,pair,integral_map (by unfold pairAt; fun_prop) (by fun_prop),
      charFun_apply_real,charFun_apply_real,← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul, add_mul,Complex.exp_add]
  rw [hm,char_gauss,char_gauss,← Complex.exp_add,sub_eq_add_neg]
theorem joint {u v : E} {φ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ = cos φ) :
    (law E).map (fun w => (⟪w,u⟫,⟪w,v⟫)) = pair φ := by
  let _ : IsProbabilityMeasure (pair φ) := by unfold pair; infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  rw [char_joint,char_pair]
  congr 1
  let a := L (1,0)
  let b := L (0,1)
  have he : ‖a • u + b • v‖ ^ 2 = (a+b*cos φ)^2 + (b*sin φ)^2 := by
    rw [norm_add_sq_real,norm_smul,norm_smul,hu,hv,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,
      real_inner_smul_right,h]
    nlinarith only [congrArg (fun z => b^2 * z) (Real.sin_sq_add_cos_sq φ)]
  rw [← Complex.ofReal_pow,he,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  unfold a b
  ring
theorem projection {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun w => ⟪w,u⟫) (law E) gauss := by
  have h : ⟪u,u⟫ = cos 0 := by rw [real_inner_self_eq_norm_sq,hu,one_pow,cos_zero]
  have hm : MeasurePreserving (fun w => (⟪w,u⟫,⟪w,u⟫)) (law E) (pair 0) :=
    ⟨by fun_prop,joint hu hu h⟩
  have hp : MeasurePreserving Prod.fst (pair 0) gauss := by
    refine ⟨measurable_fst,?_⟩
    rw [pair,Measure.map_map measurable_fst (by unfold pairAt; fun_prop)]
    exact (measurePreserving_fst (μ := gauss) (ν := gauss)).map_eq
  exact hp.comp hm
theorem second {u : E} (hu : ‖u‖ = 1) : (∫ w, ⟪w,u⟫ ^ 2 ∂law E) = 2 :=
  (int_map (projection hu) (fun x => x^2) (by fun_prop)).trans gauss_sq
end ShortGaussian
end
end

-- TailSquare
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare

variable {ι : Type*}
theorem cs (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ)
    {K : ℝ} (k : 0 ≤ K) (h : ∑ p ∈ s.offDiag, (F p.1 p.2)^2 ≤ K^2) :
    off s m F ≤ K * ∑ i ∈ s, m i ^ 2 := by
  have a : ∑ p ∈ s.offDiag, (m p.1 * m p.2)^2 ≤ (∑ i ∈ s, m i ^ 2)^2 := by
    calc
      _ ≤ ∑ p ∈ s ×ˢ s, (m p.1 * m p.2)^2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro p hp
        obtain ⟨i,j,_⟩ := mem_offDiag.mp hp
        exact mem_product.mpr ⟨i,j⟩
      _ = _ := by
        rw [sum_product, pow_two, sum_mul]
        simp_rw [Finset.mul_sum,mul_pow]
  have e := Finset.sum_mul_sq_le_sq_mul_sq s.offDiag
    (fun p => m p.1 * m p.2) (fun p => F p.1 p.2)
  apply le_of_sq_le_sq _ (mul_nonneg k (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_pow,mul_comm]
  exact e.trans (mul_le_mul a h (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
def excess (L D : ℝ) (x : ι → ℝ) (F : ι → ι → ℝ) (i j : ι) :=
  if L < |x i - x j| then max (F i j - D) 0 else 0
theorem geo (s : Finset ι) (x m : ι → ℝ) (F : ι → ι → ℝ)
    (hm : ∀ i, 0 < m i) (sp : Spaced s x)
    {B L D K : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (short : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |x i - x j| ≤ L →
      F i j ≤ B * exp (|x i - x j|/2))
    (sq : ∑ p ∈ s.offDiag, (excess L D x F p.1 p.2)^2 ≤ K^2) :
    off s m F ≤ ((s.card:ℝ)*D + B*(4*exp (L/2)) + K) * ∑ i ∈ s, m i ^ 2 := by
  let A := excess L D x F
  have b := geo_off s x m (fun i j => F i j - A i j) hm sp (L := L) hb hd (by
    intro i hi j hj ne
    by_cases e : |x i - x j| ≤ L
    · simp only [A,excess,near,ite_eq_left e,ite_eq_right (not_lt.mpr e),sub_zero]
      exact (short i hi j hj ne e).trans (le_add_of_nonneg_left hd)
    · simp only [A,excess,near,ite_eq_right e,ite_eq_left (lt_of_not_ge e),mul_zero,add_zero]
      linarith [le_max_left (F i j - D) 0])
  have sub : off s m (fun i j => F i j - A i j) = off s m F - off s m A := by
    simp only [off,mul_sub,sum_sub_distrib]
  rw [sub] at b
  rw [add_mul]
  exact (sub_le_iff_le_add.mp b).trans (add_le_add le_rfl (cs s m A hk sq))
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {X ζ g B C : ℝ}
/-- Tests only simultaneous exceptional entries of the matrix. No weights,
    budget, or pointwise estimate on any individual long pair is assumed. -/
def Tail (X B : ℝ) (F : ℝ → ℝ → ℝ → ℝ → Two → ℝ) : Prop :=
  ∀ {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℝ) (σ : Fin N → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 X) → Separated s x →
    ∀ t (a : Fin N → Style),
    ∑ p ∈ s.offDiag,
      (excess (reach B X) (25 * X^9) x
        (fun i j => F (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j)) p.1 p.2)^2 ≤
      (X^10/8)^2
theorem score_layout (hS : Sᶜ.Finite) (R : Tracks S θ) (χ : Color)
    (P : Palette) (hx : 400 ≤ X) (hc : P.cap ≤ 4*X^4) (hz : |ζ| = 1)
    (tail : Tail X (300 * localScale * X^8)
      (fun u v i t a => P.sortedScore X R χ ζ g u v i t a + (width^2 * 0 - X⁻¹/4))) :
    LayoutBound S θ χ true P X X (X^10/2) 0 ζ g := by
  have hx0 : 0 < X := by linarith
  have hB : 0 < 300 * localScale * X^8 := by have := localScale_pos; positivity
  refine ⟨R,?_⟩
  intro N s x m σ hr hs hm t a
  refine (geo s x m _ hm hs.spaced hB.le (by positivity) (by positivity) ?_
    (tail s x σ hr hs t a)).trans ?_
  · intro i _ j _ _ _
    have mk : |mark true (σ i) (σ j)| ≤ 1 := by unfold mark; split <;> norm_num
    exact sorted_majorant hS R χ P X ζ g _ _ _ t _ (by linarith) hc hz mk
  · rw [reach_eq hB hx0]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    have n : (s.card:ℝ) ≤ X/100+1 := by linarith [count_bound hx0.le hr hs.spaced]
    nlinarith only [mul_le_mul_of_nonneg_right n (show 0 ≤ X^9 by positivity),
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ X^9 by positivity),show 0 ≤ X^10 by positivity]
/-- Full scores at distances beyond 4 log X minus an absolute constant.
    Only a positive-part second moment is needed, with no scalar bank input. -/
def ScoreTail (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∀ ζ : ℝ, |ζ| = 1 → ∃ T δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2*k*θ p) - -ζ| < δ →
        ∃ R : Tracks S θ, Tail X (300 * localScale * X^8)
          (fun u v i t a => P.sortedScore X R χ ζ (2*k*logp p) u v i t a + (width^2 * 0 - X⁻¹/4))
theorem cell (hS : Sᶜ.Finite) (χ : Color) (tail : ScoreTail S θ χ) :
    FlipReduction.HalfShort S θ χ := by
  filter_upwards [eventually_ge_atTop (400:ℝ),tail] with X hx h P hc hn ζ hz
  have z : |ζ| = 1 := by rcases hz with rfl|rfl <;> norm_num
  obtain ⟨T,δ,hδ,k⟩ := h P hc hn ζ z
  refine ⟨T,δ,hδ,?_⟩
  intro p hp hl n hn he
  obtain ⟨R,hr⟩ := k p hp hl n hn he
  exact score_layout hS R χ P hx hc z hr
theorem both (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → ∀ S : Set Nat.Primes, (∀ p ∈ S, p ∉ e.bad) → Sᶜ.Finite →
      ScoreTail S e.θ e.flip) : FlipGoal ∧ ClearGoal := by
  apply both_iff.mpr
  intro e h1 ht hu S hs hf
  exact cell hf e.flip (h e h1 ht hu S hs hf)
end TailSquare
end ShortPhase
end
end

-- EchoTriangle
section
noncomputable section
namespace ShortPhase.EchoTriangle
open Real
def echo (R T : ℝ → ℝ) (d g : ℝ) := R d + exp (-g/2) * (R (d+g) + T (g-d))
lemma reverse {T : ℝ → ℝ} {B d g : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hg : 100 < g-d)
    (hT : ∀ s : ℝ, 100 < s → -B ≤ exp (-s/2) * T s) :
    -B ≤ exp (-g/2) * T (g-d) := by
  rw [show -g/2 = -d/2 + -(g-d)/2 by ring,exp_add,mul_assoc]
  exact le_trans (show -B ≤ exp (-d/2) * -B by
    nlinarith [exp_le_one_iff.mpr (show -d/2 ≤ 0 by linarith)])
    (mul_le_mul_of_nonneg_left (hT _ hg) (exp_pos _).le)
lemma fixed {R T : ℝ → ℝ} {B C : ℝ} (hb : 0 ≤ B)
    (hR : ∀ s : ℝ, 100 < s → -B ≤ exp (-s/2) * R s)
    (hT : ∀ s : ℝ, 100 < s → -B ≤ exp (-s/2) * T s)
    (h : echo T R 101 202 ≤ C) :
    T 101 ≤ C + (exp (101/2) + 1)*B := by
  have h1 := reverse (g := 202) (d := 101) hb (by norm_num) (by norm_num) hR
  have h2 := mul_le_mul_of_nonneg_left (hT (101+202) (by norm_num)) (exp_pos (101/2)).le
  rw [← mul_assoc,← exp_add,show (101:ℝ)/2 + -(101+202)/2 = -202/2 by ring] at h2
  unfold echo at h
  linarith
theorem bound {R T : ℝ → ℝ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hR : ∀ s : ℝ, 100 < s → -B ≤ exp (-s/2) * R s)
    (hT : ∀ s : ℝ, 100 < s → -B ≤ exp (-s/2) * T s)
    (h : ∀ d g : ℝ, 100 < d → d+100 < g → |echo R T d g| ≤ C)
    (h' : echo T R 101 202 ≤ C)
    (d : ℝ) (hd : 100 < d) : R d ≤ 2*C + (exp (101/2)+3)*B := by
  let g := d + 101
  let k := d + g + 101
  have hg : d + 100 < g := by unfold g; linarith
  have hk : d + g + 100 < k := by unfold k; linarith
  have a := (abs_le.mp (h d g hd hg)).2
  have b := (abs_le.mp (h d (g+k) hd (by linarith))).2
  have c := (abs_le.mp (h (d+g) k (by linarith) hk)).1
  have z := mul_le_mul_of_nonneg_left c (exp_pos (-g/2)).le
  have r := reverse (d := d) (g := g) hb (by linarith) (by linarith) hT
  have s := reverse (d := d) (g := g+k) hb (by linarith) (by linarith) hT
  have f := fixed hb hR hT h'
  have y := mul_le_mul_of_nonneg_left f (exp_pos (-(g+k)/2)).le
  have p := y.trans (mul_le_of_le_one_left (by positivity)
    (exp_le_one_iff.mpr (by linarith)))
  have v := mul_le_of_le_one_left hc (exp_le_one_iff.mpr (show -g/2 ≤ 0 by linarith))
  unfold echo at z a b
  rw [mul_add,← mul_assoc (exp _ ) (exp _),← exp_add,
    show -g/2 + -k/2 = -(g+k)/2 by ring,
    show k-(d+g) = 101 by unfold k; ring, add_assoc d g k] at z
  linarith only [z,a,b,r,s,p,v,hb,mul_nonneg (exp_pos (101/2)).le hb]
end EchoTriangle
end ShortPhase
end
end

-- EndpointPair
section
noncomputable section
open Real Finset
namespace ShortPhase.EchoTriangle

structure Band where
  l : ℝ
  r : ℝ
  hl : 0 ≤ l
  hr : r ≤ 1/10
  h : l ≤ r
def rect (G : ℝ → ℝ) (A B : Band) (d : ℝ) : ℝ :=
  -(G (d+B.l-A.l)-G (d+B.r-A.l)-G (d+B.l-A.r)+G (d+B.r-A.r))
def kernel (G : ℝ → ℝ) (g d : ℝ) := G d + exp (-g/2) * (G (d-g)+G (d+g))
def Grouped (G : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (x : I → ℝ)
    (b : E → I) (t a : E → ℝ) (U g : ℝ), 0 ≤ U →
    (∀ j, 0 ≤ x j ∧ x j ≤ U) → (∀ j k, j ≠ k → 100 < |x j-x k|) →
    (∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i)+1/10) →
    (∀ j, (∑ i, if b i=j then a i else 0) = 0) → U+100 < g →
    -(∑ i, ∑ j, a i*a j*kernel G g (t i-t j)) ≤
      C*(∑ j,(∑ i,if b i=j then |a i| else 0)^2)
lemma split_rect {G : ℝ → ℝ} (ev : ∀ x, G (-x) = G x) (A B : Band) (d g : ℝ) :
    rect (kernel G g) A B d = echo (rect G A B) (rect G B A) d g := by
  have m (a b : ℝ) : G (d+b-a-g) = G (g-d+a-b) := by
    rw [show d+b-a-g = -(g-d+a-b) by ring, ev]
  have p (a b : ℝ) : d+b-a+g = d+g+b-a := by ring
  unfold echo rect kernel
  simp only [m,p]
  ring
lemma two_groups {G : ℝ → ℝ} {C : ℝ} (ev : ∀ x, G (-x) = G x)
    (H : Grouped G C) (A B : Band) (d g : ℝ) (hd : 100 < d) (hg : d+100 < g)
    (z : ℝ) (hz : |z| = 1) :
    rect (kernel G g) A A 0 + z^2*rect (kernel G g) B B 0 +
      2*z*rect (kernel G g) A B d ≤ C*8 := by
  let x (i : Bool) := if i then d else (0:ℝ)
  let t (i : Bool × Bool) := if i.1 then (if i.2 then d+B.r else d+B.l)
    else (if i.2 then A.r else A.l)
  let a (i : Bool × Bool) := if i.1 then (if i.2 then -z else z)
    else (if i.2 then -1 else 1)
  have w := H Bool (Bool × Bool) x Prod.fst t a d g (by linarith)
    (by intro i; cases i <;> simp [x] <;> linarith)
    (by intro i j; cases i <;> cases j <;> simp [x,abs_of_pos (show 0 < d by linarith)] <;> linarith)
    (by rintro ⟨i,j⟩; cases i <;> cases j <;> simp [x,t] <;>
      constructor <;> linarith [A.hl,A.hr,A.h,B.hl,B.hr,B.h])
    (by intro j; cases j <;> simp [Fintype.sum_prod_type,a]) hg
  have e (u v : ℝ) : kernel G g (u-v) = kernel G g (v-u) := by
    unfold kernel
    rw [show u-v-g = -(v-u+g) by ring,show u-v+g = -(v-u-g) by ring,
      show u-v = -(v-u) by ring,ev,ev,ev]
    ring
  simp [Fintype.sum_prod_type,t,a,hz] at w
  unfold rect
  simp only [zero_add,sub_self] 
  simp only [e A.l A.r,e B.l B.r,e A.l (d+B.l),e A.r (d+B.l),
    e A.l (d+B.r),e A.r (d+B.r)] at w ⊢
  linarith only [w]
theorem uniform_rect {G : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C) (ev : ∀ x, G (-x) = G x)
    (H : Grouped G C)
    (h0 : ∀ A, -32 ≤ rect G A A 0)
    (hl : ∀ A B s, 100 < s → -32 ≤ exp (-s/2) * rect G A B s)
    (A B : Band) (d : ℝ) (hd : 100 < d) :
    rect G A B d ≤ 2*(4*C+96) + (exp (101/2)+3)*32 := by
  have diag (A : Band) (g : ℝ) (hg : 100 < g) : -96 ≤ rect (kernel G g) A A 0 := by
    rw [split_rect ev]
    unfold echo
    rw [zero_add,sub_zero]
    linarith only [h0 A,hl A A g hg]
  have both (A B : Band) (u g : ℝ) (hu : 100 < u) (hg : u+100 < g) :
      |echo (rect G A B) (rect G B A) u g| ≤ 4*C+96 := by
    rw [← split_rect ev]
    have p := two_groups ev H A B u g hu hg 1 (by norm_num)
    have n := two_groups ev H A B u g hu hg (-1) (by norm_num)
    have a := diag A g (by linarith)
    have b := diag B g (by linarith)
    rw [abs_le]
    constructor <;> linarith only [p,n,a,b]
  exact bound (by norm_num) (by positivity) (hl A B) (hl B A) (both A B)
    (abs_le.mp (both B A 101 202 (by norm_num) (by norm_num))).2 d hd
end EchoTriangle
end ShortPhase
end
end
