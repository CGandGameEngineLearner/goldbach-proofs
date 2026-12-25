import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Kernel

open Finset Polynomial
noncomputable section
namespace SunLow

def form {R : Type} [CommRing R] (x y : R) := x^4 + (y * (x + 6*y))^2

def polar {R : Type} [CommRing R] (x y u v : R) :=
  (4*x^3 + 2*y^2*(x+6*y))*u + (2*y*(x+6*y)*(x+12*y))*v

lemma scaleForm {R : Type} [CommRing R] (x y u : R) :
    form (u*x) (u*y) = u^4*form x y := by unfold form;ring

variable {F : Type} [Field F]

lemma transverse (x y u v : F) (hL : (16:F)*3*577 ≠ 0)
    (hd : x*v-y*u ≠ 0) (hf : form x y = 0) : polar x y u v ≠ 0 := by
  intro h
  have he : polar x y x y = 0 := by unfold polar;unfold form at hf;linear_combination 4*hf
  unfold polar at h he
  have h1 : 4*x^3 + 2*y^2*(x+6*y) = 0 := by
    apply (mul_eq_zero.mp (show (4*x^3+2*y^2*(x+6*y))*(x*v-y*u) = 0 by
      linear_combination v*he - y*h)).resolve_right hd
  have h2 : 2*y*(x+6*y)*(x+12*y) = 0 := by
    apply (mul_eq_zero.mp (show 2*y*(x+6*y)*(x+12*y)*(x*v-y*u) = 0 by
      linear_combination x*h - u*he)).resolve_right hd
  obtain ⟨hx,hy⟩ := SunD.smooth_field _ _ hL h1 h2
  exact hd (by rw [hx,hy];ring)

def quartic (a b u v : F) : F[X] := form (C a+C u*X) (C b+C v*X)

lemma quartic_eval (a b u v t : F) :
    (quartic a b u v).eval t = form (a+u*t) (b+v*t) := by
  simp [quartic,form]

lemma quartic_degree (a b u v : F) (hL : (16:F)*3*577 ≠ 0) (hd : a*v-b*u = 1) :
    3 ≤ (quartic a b u v).natDegree ∧ (quartic a b u v).natDegree ≤ 4 := by
  let m := 6*a^2*u^2 + (b*(u+6*v)+v*(a+6*b))^2 + 2*(b*(a+6*b))*(v*(u+6*v))
  have he : quartic a b u v = C (form a b) + C (polar a b u v)*X + C m*X^2 +
      C (polar u v a b)*X^3 + C (form u v)*X^4 := by
    unfold quartic form polar m
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  constructor
  · by_contra! h
    have hf : form u v = 0 := by
      have h4 := coeff_eq_zero_of_natDegree_lt (show (quartic a b u v).natDegree < 4 by omega)
      simpa [he,coeff_add,coeff_C_mul_X_pow] using h4
    have hp : polar u v a b = 0 := by
      have h3 := coeff_eq_zero_of_natDegree_lt h
      simpa [he,coeff_add,coeff_C_mul_X_pow] using h3
    exact transverse u v a b hL (by rw [show u*b-v*a = -(a*v-b*u) by ring,hd];simp) hf hp
  · rw [he]
    compute_degree!

lemma quartic_sep (a b u v : F) (hL : (16:F)*3*577 ≠ 0) (hd : a*v-b*u = 1) :
    (quartic a b u v).Separable := by
  have he : derivative (quartic a b u v) =
      polar (C a + C u*X) (C b + C v*X) (C u) (C v) := by
    unfold quartic form polar
    simp only [derivative_add,derivative_pow,derivative_mul,derivative_C,derivative_X,
      derivative_ofNat,map_natCast]
    norm_num [map_ofNat, map_natCast]
    <;> ring
  rw [separable_def,he]
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) (quartic a b u v) _).mpr
  intro x
  let f := algebraMap F (AlgebraicClosure F)
  have hc : (16:AlgebraicClosure F)*3*577 ≠ 0 := by
    simpa only [map_mul,map_ofNat] using (show f (16*3*577) ≠ 0 from (map_ne_zero_iff f f.injective).mpr hL)
  have h1 : f a * f v - f b * f u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  have h2 : (f a+f u*x)*f v - (f b+f v*x)*f u ≠ 0 := by
    rw [show (f a+f u*x)*f v - (f b+f v*x)*f u = f a*f v - f b*f u by ring,h1]
    exact one_ne_zero
  have hh := transverse _ _ _ _ hc h2
  simp only [quartic,form,polar,map_add,map_mul,map_pow,map_ofNat,aeval_C,aeval_X]
  exact or_iff_not_imp_left.mpr (fun h => hh (not_not.mp h))

def curve [Fintype F] [DecidableEq F] (n : F) :=
  univ.filter (fun z : F × F => form z.1 z.2 = n)

def cover [Fintype F] [DecidableEq F] (g : F[X]) (n : F) :=
  univ.filter (fun z : F × F => z.2 ≠ 0 ∧ g.eval z.1 = n * z.2^4)

def lin (h k : F) (x : F × F) := h*x.1 + k*x.2
def side (a b : F) (x : F × F) := a*x.2-b*x.1

lemma reconstruct {a b h k : F} (hd : a*h+b*k=1) (x : F × F) :
    x = (a*lin h k x - k*side a b x,b*lin h k x + h*side a b x) := by
  unfold lin side
  exact Prod.ext (by dsimp;linear_combination -x.1*hd) (by dsimp;linear_combination -x.2*hd)

variable [Fintype F] [DecidableEq F]

lemma line_bound {a b h k n : F} (hd : a*h+b*k=1) (hn : n ≠ 0) :
    ((curve n).filter (fun z => lin h k z = 0)).card ≤ 4 := by
  let g := C (form (-k) h) * (X:F[X])^4 - C n
  have hg : g ≠ 0 := by
    intro he
    have := congrArg (eval 0) he
    simp [g,hn] at this
  have hdeg : g.natDegree ≤ 4 := by unfold g;compute_degree!
  refine le_trans (b:=g.roots.toFinset.card) ?_
    (g.roots.toFinset_card_le.trans ((card_roots' g).trans hdeg))
  refine card_le_card_of_injOn (side a b) ?_ ?_
  · intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have he := reconstruct hd x
    rw [hl,mul_zero,mul_zero,zero_sub,zero_add,← neg_mul,mul_comm (-k),mul_comm h] at he
    have hf := (mem_filter.mp hx).2
    have ht : form (side a b x * -k) (side a b x * h) = n :=
      (congrArg (fun y : F × F => form y.1 y.2) he.symm).trans hf
    rw [scaleForm] at ht
    change side a b x ∈ g.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hg,IsRoot.def]
    simp only [g,eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero]
    rw [mul_comm]; exact ht
  · intro x hx y hy he
    have hl := (mem_filter.mp hx).2
    have hl' := (mem_filter.mp hy).2
    exact (reconstruct hd x).trans (by rw [hl,he,← hl']; exact (reconstruct hd y).symm)

lemma cover_sum {a b h k n : F} (hd : a*h+b*k=1) (ψ : F → ℂ) :
    ∑ z ∈ (curve n).filter (fun z => lin h k z ≠ 0), ψ (lin h k z) =
    ∑ z ∈ cover (quartic a b (-k) h) n, ψ z.2⁻¹ := by
  let f := fun x => (side a b x / lin h k x, (lin h k x)⁻¹)
  let g := fun y : F × F => ((y.2)⁻¹*(a+(-k)*y.1),(y.2)⁻¹*(b+h*y.1))
  have hg (y : F × F) : lin h k (g y) = y.2⁻¹ ∧ side a b (g y) = y.2⁻¹*y.1 := by
    unfold g lin side
    dsimp
    constructor
    · linear_combination y.2⁻¹*hd
    · linear_combination y.2⁻¹*y.1*hd
  have he (x : F × F) (hx : lin h k x ≠ 0) : g (f x) = x := by
    refine Eq.trans ?_ (reconstruct hd x).symm
    simp only [g,f,inv_inv,Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  refine sum_nbij' f g ?_ ?_ (fun x hx => he x (mem_filter.mp hx).2) ?_ ?_
  · intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have hf := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, inv_ne_zero hl,?_⟩
    rw [quartic_eval]
    have ht : form (g (f x)).1 (g (f x)).2 = n := by rw [he x hl];exact hf
    simp only [g,f,inv_inv,scaleForm] at ht
    dsimp only [f]
    rw [← ht]
    field_simp
  · intro y hy
    obtain ⟨_,hn,hm⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [(hg y).1];exact inv_ne_zero hn⟩
    dsimp only [g]
    rw [scaleForm,← quartic_eval,hm]
    field_simp
  · intro y hy
    have hn := (mem_filter.mp hy).2.1
    simp only [f,(hg y).1,(hg y).2,inv_inv]
    exact Prod.ext (by dsimp;field_simp) rfl
  · intro x _
    simp only [f,inv_inv]

variable {p : ℕ} [Fact p.Prime]

lemma kernel_curve (N h k : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z p) :
    kernel p N z h k =
      ∑ x ∈ curve (N:ZMod p), z ^ (lin (h:ZMod p) (k:ZMod p) x).val := by
  have hs (x : SunD.Pt) : form (x.1:ZMod p) (x.2:ZMod p) = (N:ZMod p) ↔
      SunD.F x.1 x.2 % p = N % p := by
    have he := ZMod.natCast_eq_natCast_iff (SunD.F x.1 x.2) N p
    unfold SunD.F at he
    push_cast at he
    exact he
  refine sum_nbij' (fun x => ((x.1:ZMod p),(x.2:ZMod p)))
    (fun x => (x.1.val,x.2.val)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hs x).mpr (SunD.mem_sol.mp hx).2⟩
  · intro x hx
    refine SunD.mem_sol.mpr ⟨⟨ZMod.val_lt _,ZMod.val_lt _⟩,
      (hs (x.1.val,x.2.val)).mp ?_⟩
    simp only [ZMod.natCast_zmod_val]
    exact (mem_filter.mp hx).2
  · intro x hx
    obtain ⟨⟨h1,h2⟩,_⟩ := SunD.mem_sol.mp hx
    exact Prod.ext (ZMod.val_natCast_of_lt h1) (ZMod.val_natCast_of_lt h2)
  · intro x _
    exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
  · intro x _
    change z ^ (h*x.1+k*x.2) =
      z ^ (((h:ZMod p)*x.1+(k:ZMod p)*x.2):ZMod p).val
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast,pmod hz.pow_eq_one]

def KummerBound : Prop :=
  ∃ J : ℕ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ (g : Polynomial (ZMod p)) (n : ZMod p), 3 ≤ g.natDegree → g.natDegree ≤ 4 →
      g.Separable → n ≠ 0 → ∀ z : ℂ, IsPrimitiveRoot z p →
      ‖∑ xy ∈ cover g n, z ^ (xy.2⁻¹ : ZMod p).val‖ ≤ (2:ℝ)^J * Real.sqrt p

theorem prime_of_kummer (hb : KummerBound) : PrimeBound := by
  obtain ⟨j,hj⟩ := hb
  refine ⟨j+3,?_⟩
  intro q N hq hc z hz i l hnl
  let _ : Fact q.Prime := ⟨hq⟩
  have hL := hc.coprime_mul_right_right
  have hN := hc.coprime_mul_left_right
  have h1 : 3 < q := by
    by_contra! hq'
    have := hq.two_le
    have h : q = 2 ∨ q = 3 := by omega
    rcases h with rfl|rfl <;> revert hL <;> decide
  have h2 : (16:ZMod q)*3*577 ≠ 0 := by
    have h : (SunD.L:ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact hq.coprime_iff_not_dvd.mp hL
    unfold SunD.L at h
    push_cast at h
    norm_num;exact h
  have hn : (N:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp hN
  let h := (i:ZMod q)
  let k := (l:ZMod q)
  obtain ⟨a,b,hd⟩ : ∃ a b : ZMod q, a*h+b*k=1 := by
    by_cases hi : h = 0
    · have hk : k ≠ 0 := fun ht => hnl ⟨(ZMod.natCast_eq_zero_iff _ _).mp hi,
        (ZMod.natCast_eq_zero_iff _ _).mp ht⟩
      exact ⟨0,k⁻¹,by simp [hk]⟩
    · exact ⟨h⁻¹,0,by simp [hi]⟩
  have hd' : a*h - b*(-k) = 1 := by linear_combination hd
  obtain ⟨hl,hu⟩ := quartic_degree a b (-k) h h2 hd'
  have ht := hj q h1 _ _ hl hu (quartic_sep a b (-k) h h2 hd') hn z hz
  let ψ := fun t : ZMod q => z^t.val
  have hl0 : ‖∑ x ∈ (curve (N:ZMod q)).filter (fun x => lin h k x = 0), ψ (lin h k x)‖ ≤ 4 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [ψ,norm_pow,hz.norm'_eq_one hq.ne_zero,one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast line_bound hd hn
  rw [kernel_curve N i l hz]
  change ‖∑ x ∈ curve (N:ZMod q), ψ (lin h k x)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun x => lin h k x = 0),cover_sum hd ψ]
  refine (norm_add_le _ _).trans ((add_le_add hl0 ht).trans ?_)
  have h3 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq.one_le)
  have h4 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [pow_add]
  nlinarith

end SunLow
