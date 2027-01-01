import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace PinMatrix

variable {k : Type} [Field k] {n r : ℕ}
abbrev X (r : ℕ) := Fin r → ℤ
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

def pair (x y : X r) := ∑ i, x i * y i
def ev (t : Fin r → kˣ) (x : X r) := ∏ i, t i ^ x i
def T (w : Fin n → X r) (t : Fin r → kˣ) : Mat k n :=
  Matrix.diagonal fun i => (ev t (w i)).val

def refl (a b x : X r) : X r := fun i => x i - pair x b * a i
def twist (t : Fin r → kˣ) (a b : X r) : Fin r → kˣ :=
  fun i => t i / ev t a ^ b i

lemma prod_zpow_sum (z : kˣ) (f : X r) (s : Finset (Fin r)) :
    ∏ i ∈ s, z ^ f i = z ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

lemma ev_twist (t : Fin r → kˣ) (a b x : X r) :
    ev (twist t a b) x = ev t (refl a b x) := by
  have rhs : ev t (refl a b x) = ev t x / ev t a ^ pair x b := by
    unfold refl ev
    simp_rw [zpow_sub, mul_comm (pair x b), zpow_mul]
    simp_rw [← div_eq_mul_inv]
    rw [Finset.prod_div_distrib, Finset.prod_zpow]
  rw [rhs]
  change (∏ i, (t i / ev t a ^ b i) ^ x i) = _
  simp_rw [div_zpow, ← zpow_mul]
  rw [Finset.prod_div_distrib, prod_zpow_sum (ev t a) (fun i => b i * x i)]
  have hsum : (∑ i, b i * x i) = pair x b := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  rfl


lemma all_zpow_one [IsAlgClosed k] {m : ℤ}
    (hm : ∀ z : kˣ, z ^ m = 1) : m = 0 := by
  classical
  by_contra h
  let d := m.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr h
  have ht : ∀ z : kˣ, z ^ d = 1 := by
    intro z
    rw [← zpow_natCast, show (d : ℤ) = |m| by exact Int.natCast_natAbs _]
    rcases le_total 0 m with h1|h1
    · rw [abs_of_nonneg h1, hm]
    · rw [abs_of_nonpos h1, zpow_neg, hm, inv_one]
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u hd
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at hz
    exact hu.1 hz.symm
  have h1 := congrArg Units.val (ht (Units.mk0 z h0))
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, hz] at h1
  exact hu.2 h1

lemma ev_single (j : Fin r) (u : kˣ) (x : X r) :
    ev (fun i => if i = j then u else 1) x = u ^ x j := by
  unfold ev
  rw [Finset.prod_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp

lemma ev_inj [IsAlgClosed k] {x y : X r}
    (hxy : ∀ t : Fin r → kˣ, ev t x = ev t y) : x = y := by
  funext j
  apply sub_eq_zero.mp
  apply all_zpow_one (k := k)
  intro u
  rw [zpow_sub, ← div_eq_mul_inv, div_eq_one]
  simpa only [ev_single] using hxy (fun i => if i = j then u else 1)

lemma row_support (g : (Mat k n)ˣ) (i : Fin n) :
    ∃ j, g.val i j ≠ 0 := by
  by_contra! h
  have hi := congrArg (fun z : Mat k n => z i i) g.val_inv
  simp [Matrix.mul_apply, h] at hi

lemma stable [IsAlgClosed k] {w : Fin n → X r} {a b : X r} (g : (Mat k n)ˣ)
    (hg : ∀ t, g.val * T w t * g.inv = T w (twist t a b)) (i : Fin n) :
    ∃ j, w j = refl a b (w i) := by
  obtain ⟨j,hj⟩ := row_support g i
  refine ⟨j,ev_inj (k := k) ?_⟩
  intro t
  have he := congrArg (fun z : Mat k n => (z * g.val) i j) (hg t)
  simp only [Matrix.mul_assoc, g.inv_val, Matrix.mul_one, T, Matrix.mul_diagonal,
    Matrix.diagonal_mul, ev_twist] at he
  apply Units.ext
  exact mul_left_cancel₀ hj (he.trans (mul_comm _ _))


lemma pair_refl (a b x y : X r) :
    pair (refl a b x) y = pair x y - pair x b * pair a y := by
  change (∑ i, (x i - pair x b * a i) * y i) =
    (∑ i, x i * y i) - pair x b * ∑ i, a i * y i
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def discrepancy (b c x : X r) := pair x b - pair x c

lemma refl_discrepancy {a b c : X r} (hb : pair a b = 2) (hc : pair a c = 2)
    (x : X r) : discrepancy b c (refl a b x) = discrepancy b c x ∧
      discrepancy b c (refl a c x) = discrepancy b c x := by
  unfold discrepancy
  simp only [pair_refl, hb, hc]
  constructor <;> ring

lemma finite_reflections {w : Fin n → X r} {a b c : X r}
    (hb : pair a b = 2) (hc : pair a c = 2)
    (sb : ∀ i, ∃ j, w j = refl a b (w i))
    (sc : ∀ i, ∃ j, w j = refl a c (w i)) (i : Fin n) :
    pair (w i) b = pair (w i) c := by
  let S := Finset.univ.filter fun j => discrepancy b c (w j) = discrepancy b c (w i)
  have hi : i ∈ S := by simp [S]
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun j => pair (w j) b) ⟨i,hi⟩
  have he : discrepancy b c (w j) = discrepancy b c (w i) :=
    (Finset.mem_filter.mp hj).2
  obtain ⟨k,hk⟩ := sb j
  obtain ⟨l,hl⟩ := sc k
  obtain ⟨m,hm⟩ := sc j
  obtain ⟨t,ht⟩ := sb m
  have h1 := hmax l (by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hl, (refl_discrepancy hb hc _).2,hk,(refl_discrepancy hb hc _).1,he])
  have h2 := hmax t (by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [ht, (refl_discrepancy hb hc _).1,hm,(refl_discrepancy hb hc _).2,he])
  simp only [hl,hk,ht,hm,pair_refl,hb,hc] at h1 h2
  unfold discrepancy at he
  omega

lemma generated_detects {w : Fin n → X r} {b c : X r}
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (h : ∀ i, pair (w i) b = pair (w i) c) : b = c := by
  have heq (x : X r) : pair x b = pair x c := by
    obtain ⟨e,he⟩ := hspan x
    have hx (y : X r) : pair x y = ∑ i, e i * pair (w i) y := by
      unfold pair
      simp_rw [he,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hx b,hx c]
    exact Finset.sum_congr rfl (fun i _ => by rw [h])
  funext j
  simpa [pair] using heq (fun i => if i = j then 1 else 0)

theorem coroot_unique [IsAlgClosed k] {w : Fin n → X r} {a b c : X r}
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (hb : pair a b = 2) (hc : pair a c = 2)
    (g f : (Mat k n)ˣ)
    (hg : ∀ t, g.val * T w t * g.inv = T w (twist t a b))
    (hf : ∀ t, f.val * T w t * f.inv = T w (twist t a c)) :
    b = c :=
  generated_detects hspan (finite_reflections hb hc (stable g hg) (stable f hf))


/- Thin entry points for the two matrix definitions used by the FullLevi proof. -/
abbrev Slot (n : ℕ) := Bool × Fin n × Fin n
abbrev Regular (n : ℕ) (k : Type) [Field k] := MvPolynomial (Slot n) k

def pt (g : (Mat k n)ˣ) (i : Slot n) : k :=
  if i.1 then g.val i.2.1 i.2.2 else g.inv i.2.1 i.2.2

def van (G : Subgroup (Mat k n)ˣ) (f : Regular n k) :=
  ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0

lemma nilpotent_bound (M : Mat k n) (h : IsNilpotent M) : M ^ n = 0 := by
  have hz := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have hp := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hz)
  have hh := Matrix.aeval_self_charpoly M
  rw [hp, map_pow, Polynomial.aeval_X, Fintype.card_fin] at hh
  exact hh

lemma geometric_entry (G : Subgroup (Mat k n)ˣ)
    (hprime : ∀ f h, van G (f*h) → van G f ∨ van G h)
    (hclosed : ∀ g : (Mat k n)ˣ, (∀ f, van G f → MvPolynomial.eval (pt g) f = 0) → g ∈ G)
    (hrad : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥) :
    (∀ g : (Mat k n)ˣ, (∀ f, van G f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
    (∀ f h : Regular n k, (∃ g ∈ G, MvPolynomial.eval (pt g) f ≠ 0) →
      (∃ g ∈ G, MvPolynomial.eval (pt g) h ≠ 0) →
      ∃ g ∈ G, MvPolynomial.eval (pt g) f ≠ 0 ∧ MvPolynomial.eval (pt g) h ≠ 0) ∧
    (∀ U : Subgroup (Mat k n)ˣ, U ≤ G →
      (∀ g ∈ G, ∀ x ∈ U, g*x*g⁻¹ ∈ U) →
      (∀ x ∈ U, IsNilpotent (x.val - 1)) → U = ⊥) := by
  refine ⟨hclosed,?_,?_⟩
  · rintro f h ⟨x,hx,hf⟩ ⟨y,hy,hh⟩
    by_contra! he
    have hp : van G (f*h) := by
      intro u hu
      rw [map_mul, mul_eq_zero]
      by_cases hfu : MvPolynomial.eval (pt u) f = 0
      · exact Or.inl hfu
      exact Or.inr (he u hu hfu)
    exact (hprime f h hp).elim (fun hf' => hf (hf' x hx)) (fun hh' => hh (hh' y hy))
  intro U hle hnormal hnil
  let N := U.comap G.subtype
  have hn : N.Normal := by
    constructor
    intro x hx g
    exact hnormal g.val g.property x.val hx
  have ht : N = ⊥ := hrad N hn (fun g hg => nilpotent_bound _ (hnil g.val hg))
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : (⟨x,hle hx⟩ : G) ∈ N := hx
  rw [ht, Subgroup.mem_bot] at hx'
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')

lemma ev_prod_lemma (s : Finset (Fin n)) (w : Fin n → X r) (e : Fin n → ℤ)
    (t : Fin r → kˣ) :
    ev t (fun j => ∑ i ∈ s, e i * w i j) = ∏ i ∈ s, (ev t (w i)) ^ e i := by
  unfold ev
  simp_rw [← prod_zpow_sum, mul_comm (e _), zpow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_zpow]

noncomputable def monomial (k : Type) [Field k] (e : Fin n → ℤ) : Regular n k :=
  ∏ i, (MvPolynomial.X (true,i,i) ^ (e i).toNat *
        MvPolynomial.X (false,i,i) ^ (-(e i)).toNat)

lemma inverse_eval {w : Fin n → X r} {t : Fin r → kˣ} {g : (Mat k n)ˣ}
    (h : g.val = T w t) (i : Fin n) : g.inv i i = ((ev t (w i))⁻¹).val := by
  have h1 := congrArg (fun z : Mat k n => z i i) g.val_inv
  simp only [h,T,Matrix.diagonal_mul,Matrix.one_apply_eq] at h1
  apply mul_left_cancel₀ (Units.ne_zero (ev t (w i)))
  exact h1.trans (ev t (w i)).val_inv.symm

lemma eval_monomial {w : Fin n → X r} {t : Fin r → kˣ} {g : (Mat k n)ˣ}
    (h : g.val = T w t) (e : Fin n → ℤ) :
    MvPolynomial.eval (pt g) (monomial k e) = ((∏ i, ev t (w i) ^ e i) : kˣ).val := by
  unfold monomial
  rw [map_prod]
  have hprod (s : Finset (Fin n)) :
      (∏ i ∈ s, (ev t (w i)) ^ e i : kˣ).val = ∏ i ∈ s, ((ev t (w i)) ^ e i).val := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Units.val_mul, ih]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : g.val i i = (ev t (w i)).val := by rw [h,T,Matrix.diagonal_apply_eq]
  simp only [map_mul, map_pow, MvPolynomial.eval_X, pt, Bool.false_eq_true, ↓reduceIte,hi,
    inverse_eval h]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  apply congrArg Units.val
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_sub]
  exact congrArg (fun z : ℤ => ev t (w i) ^ z) (by omega)

lemma torus_polynomial {w : Fin n → X r}
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (x : X r) : ∃ f : Regular n k, ∀ (t : Fin r → kˣ) (g : (Mat k n)ˣ),
      g.val = T w t → MvPolynomial.eval (pt g) f = (ev t x).val := by
  obtain ⟨e,he⟩ := hspan x
  refine ⟨monomial k e,fun t g hg => ?_⟩
  rw [eval_monomial hg, ← ev_prod_lemma, show x = (fun j => ∑ i, e i * w i j) from funext he]


lemma ev_mul (u v : Fin r → kˣ) (x : X r) : ev (u*v) x = ev u x * ev v x := by
  simp only [ev, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

lemma torus_hom (G : Subgroup (Mat k n)ˣ) (w : Fin n → X r)
    (hmem : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = T w t) :
    ∃ τ : (Fin r → kˣ) →* (Mat k n)ˣ, τ.range ≤ G ∧ ∀ t, (τ t).val = T w t := by
  choose z hz he using hmem
  have hone : z 1 = 1 := by
    apply Units.ext
    rw [he]
    simp [T, ev]
  have hmul (t s) : z (t*s) = z t * z s := by
    apply Units.ext
    rw [he, Units.val_mul, he, he]
    simp only [T, Matrix.diagonal_mul_diagonal, ev_mul, Units.val_mul]
  refine ⟨⟨⟨z,hone⟩,hmul⟩,?_,he⟩
  rintro _ ⟨t,rfl⟩
  exact hz t

lemma torus_entry (G : Subgroup (Mat k n)ˣ) (w : Fin n → X r)
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (hmem : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = T w t)
    (hmax : ∀ g ∈ G, (∀ t : Fin r → kˣ, Commute g.val (T w t)) → ∃ t, g.val = T w t) :
    ∃ τ : (Fin r → kˣ) →* (Mat k n)ˣ,
      (∀ t, (τ t).val = T w t) ∧ τ.range ≤ G ∧ Function.Injective τ ∧
      (∀ i j, ∃ (s : Finset (X r)) (c : X r → k),
        ∀ t, (τ t).val i j = ∑ x ∈ s, c x * (ev t x : k)) ∧
      (∀ i, ∃ p : Regular n k, ∀ t, MvPolynomial.eval (pt (τ t)) p = (t i : k)) ∧
      (∀ g ∈ G, (∀ t, g * τ t = τ t * g) → g ∈ τ.range) := by
  obtain ⟨τ,hG,hτ⟩ := torus_hom G w hmem
  have hinv (i : Fin r) :
      ∃ p : Regular n k, ∀ t, MvPolynomial.eval (pt (τ t)) p = (t i : k) := by
    obtain ⟨p,hp⟩ := torus_polynomial (k := k) hspan (fun j => if j = i then 1 else 0)
    refine ⟨p,fun t => ?_⟩
    rw [hp t _ (hτ t)]
    simp [ev]
  refine ⟨τ,hτ,hG,?_,?_,hinv,?_⟩
  · intro t s h
    funext i
    apply Units.ext
    obtain ⟨p,hp⟩ := hinv i
    rw [← hp, h, hp]
  · intro i j
    by_cases h : i = j
    · subst j
      refine ⟨{w i},fun _ => 1,fun t => ?_⟩
      simp [hτ,T]
    · refine ⟨∅,fun _ => 0,fun t => ?_⟩
      simp [hτ,T,h]
  intro g hg hc
  obtain ⟨t,ht⟩ := hmax g hg fun t => by
    have h := congrArg Units.val (hc t)
    rw [Units.val_mul, Units.val_mul, hτ] at h
    exact h
  exact ⟨t,Units.ext ((hτ t).trans ht.symm)⟩


lemma ev_add (t : Fin r → kˣ) (x y : X r) :
    ev t (x+y) = ev t x * ev t y := by
  simp only [ev,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem weight_iff [IsAlgClosed k] {w : Fin n → X r}
    (τ : (Fin r → kˣ) →* (Mat k n)ˣ) (hτ : ∀ t, (τ t).val = T w t)
    (a : X r) (Y : Mat k n) :
    (∀ i j, Y i j ≠ 0 → w i - w j = a) ↔
      ∀ t, (τ t).val * Y * (τ t).inv = (ev t a).val • Y := by
  constructor
  · intro hw t
    have he : (τ t).val * Y = ((ev t a).val • Y) * (τ t).val := by
      ext i j
      rw [hτ,T,Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
          smul_eq_mul]
      by_cases hz : Y i j = 0
      · simp [hz]
      rw [sub_eq_iff_eq_add.mp (hw i j hz),ev_add,Units.val_mul]
      ring
    rw [he, Matrix.mul_assoc,Units.val_inv, Matrix.mul_one]
  intro h i j hij
  apply sub_eq_iff_eq_add.mpr
  apply ev_inj (k := k)
  intro t
  have he := congrArg (fun Z : Mat k n => (Z * (τ t).val) i j) (h t)
  simp only [Matrix.mul_assoc,Units.inv_val,Matrix.mul_one] at he
  simp only [hτ,T,Matrix.diagonal_mul,
      Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] at he
  rw [ev_add]
  apply Units.ext
  rw [Units.val_mul]
  exact mul_right_cancel₀ hij (he.trans (by ring))

noncomputable section

def coord {R : Type} (A B : Mat R n) (i : Slot n) : R :=
  if i.1 then A i.2.1 i.2.2 else B i.2.1 i.2.2

def probe (Y : Mat k n) (i : Slot n) : Polynomial k :=
  Polynomial.C (coord (1 : Mat k n) 1 i) + Polynomial.X * Polynomial.C (coord Y (-Y) i)

def tracePoly (Y : Mat k n) (p : Regular n k) : Polynomial k :=
  MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k) (probe Y) p

lemma trace_const (Y : Mat k n) (p : Regular n k) :
    (tracePoly Y p).coeff 0 = MvPolynomial.eval (pt 1) p := by
  change Polynomial.constantCoeff (MvPolynomial.eval₂ _ (probe Y) p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.constantCoeff : Polynomial k →+* k).comp Polynomial.C = RingHom.id k := by
    ext x
    simp
  have hv : Polynomial.constantCoeff ∘ probe Y = pt (1 : (Mat k n)ˣ) := by
    funext i
    simp [probe,coord,pt]
  rw [hc,hv]
  rfl

def jetI (k : Type) [Field k] : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
abbrev Jet (k : Type) [Field k] := Polynomial k ⧸ (jetI k)^2
def jetMap (k : Type) [Field k] : Polynomial k →+* Jet k := Ideal.Quotient.mk _
def ε (k : Type) [Field k] : Jet k := jetMap k Polynomial.X
def perturb (Y : Mat k n) : Mat (Jet k) n := ε k • Y.map (algebraMap k (Jet k))

lemma jet_zero (p : Polynomial k) :
    jetMap k p = 0 ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  rw [jetMap,Ideal.Quotient.eq_zero_iff_mem,jetI,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff]
  constructor
  · exact fun h => ⟨h 0 (by decide),h 1 (by decide)⟩
  rintro ⟨h₀,h₁⟩ d hd
  rcases show d = 0 ∨ d = 1 by omega with rfl|rfl <;> assumption

lemma epsilon_sq (k : Type) [Field k] : ε k * ε k = 0 := by
  rw [ε,← pow_two, ← map_pow, jetMap, Ideal.Quotient.eq_zero_iff_mem,jetI,
     Ideal.span_singleton_pow,Ideal.mem_span_singleton]

lemma perturb_sq (Y : Mat k n) : perturb Y * perturb Y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [perturb,Matrix.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,epsilon_sq,zero_mul]

def jetUnit (Y : Mat k n) : (Mat (Jet k) n)ˣ where
  val := 1 + perturb Y
  inv := 1 - perturb Y
  val_inv := by rw [mul_sub,mul_one,add_mul,one_mul,perturb_sq,add_zero,add_sub_cancel_right]
  inv_val := by rw [mul_add,mul_one,sub_mul,one_mul,perturb_sq,sub_zero,sub_add_cancel]

def jetPoint (g : (Mat (Jet k) n)ˣ) (i : Slot n) : Jet k := coord g.val g.inv i

lemma jet_coord (Y : Mat k n) :
    jetMap k ∘ probe Y = jetPoint (jetUnit Y) := by
  funext i
  have hc (x : k) : jetMap k (Polynomial.C x) = algebraMap k (Jet k) x := rfl
  have hone (a b : Fin n) : algebraMap k (Jet k) ((1 : Mat k n) a b) =
      (1 : Mat (Jet k) n) a b := by
    simp [Matrix.one_apply]
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [probe, coord, jetPoint, jetUnit, perturb, hc, hone, ε, sub_eq_add_neg] <;> exact mul_comm _ _

theorem jet_iff (G : Subgroup (Mat k n)ˣ) (Y : Mat k n) :
    (∀ p, van G p → (tracePoly Y p).coeff 1 = 0) ↔
    ∃ g : (Mat (Jet k) n)ˣ, (∀ p : Regular n k,
      (∀ h : G, MvPolynomial.eval (pt h.val) p = 0) → MvPolynomial.aeval (jetPoint g) p = 0)
      ∧ g.val = 1 + perturb Y := by
  have he (p : Regular n k) : jetMap k (tracePoly Y p) =
      MvPolynomial.aeval (jetPoint (jetUnit Y)) p := by
    rw [tracePoly,MvPolynomial.eval₂_comp_left,jet_coord]
    rfl
  constructor
  · intro h
    refine ⟨jetUnit Y,?_,rfl⟩
    intro p hp
    rw [← he,jet_zero,trace_const]
    exact ⟨hp 1,h p (fun u hu => hp ⟨u,hu⟩)⟩
  rintro ⟨g,hg,hY⟩ p hp
  have hu : g = jetUnit Y := Units.ext hY
  subst g
  exact ((jet_zero _).mp ((he p).trans (hg _ (fun u => hp u.val u.property)))).2

end
end PinMatrix





/- Direct construction for models whose points are all diagonal torus points. -/
namespace PinMatrix
noncomputable section

variable {k : Type} [Field k] {n r : ℕ} {Γ : Type} [Group Γ]

abbrev Sym (r : ℕ) := X r ≃ₗ[ℤ] X r

def basis (i : Fin r) : X r := fun j => if i = j then 1 else 0
def transform (u : Sym r) (t : Fin r → kˣ) : Fin r → kˣ :=
  fun i => ev t (u⁻¹ (basis i))

lemma ev_transform (u : Sym r) (t : Fin r → kˣ) (x : X r) :
    ev (transform u t) x = ev t (u⁻¹ x) := by
  have hx : (∑ i, x i • (basis i : X r)) = x := by
    funext j
    simp [Finset.sum_apply, basis]
  have hxy : u⁻¹ x = (fun j => ∑ i, x i * u⁻¹ (basis i) j) := by
    have h := congrArg (fun v => u⁻¹ v) hx
    simp only [map_sum, map_smul] at h
    rw [← h]
    funext j
    simp [Finset.sum_apply]
  rw [hxy]
  exact (ev_prod_lemma Finset.univ (fun i => u⁻¹ (basis i)) x t).symm

lemma transform_comp (u v : Sym r) (t : Fin r → kˣ) :
    transform u (transform v t) = transform (u*v) t := by
  funext i
  change ev (transform v t) _ = ev t _
  rw [ev_transform,mul_inv_rev]
  rfl

lemma transform_id (t : Fin r → kˣ) : transform (1 : Sym r) t = t := by
  funext i
  simp [transform,ev,basis]

def charAction : Sym r →* MulAut (Fin r → kˣ) where
  toFun u :=
    { toFun := transform u
      invFun := transform u⁻¹
      left_inv := fun t => by rw [transform_comp, inv_mul_cancel, transform_id]
      right_inv := fun t => by rw [transform_comp, mul_inv_cancel, transform_id]
      map_mul' := fun t s => funext fun i => ev_mul t s _ }
  map_one' := by ext t i; exact congrArg (fun z => (z i : kˣ).val) (transform_id t)
  map_mul' := by
    intro u v
    ext t i
    exact congrArg (fun z => (z i : kˣ).val) (transform_comp u v t).symm

noncomputable def intMono (e : Fin n → ℤ) : MvPolynomial (Slot n) ℤ :=
  ∏ i, (MvPolynomial.X (true,i,i) ^ (e i).toNat *
        MvPolynomial.X (false,i,i) ^ (-(e i)).toNat)

lemma int_torus_polynomial {w : Fin n → X r}
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (x : X r) : ∃ f : MvPolynomial (Slot n) ℤ, ∀ (t : Fin r → kˣ) (g : (Mat k n)ˣ),
      g.val = T w t → MvPolynomial.eval₂ (Int.castRingHom k) (pt g) f = (ev t x).val := by
  obtain ⟨e,he⟩ := hspan x
  refine ⟨intMono e,fun t g hg => ?_⟩
  have e1 : MvPolynomial.map (Int.castRingHom k) (intMono e) = monomial k e := by
    simp [intMono,monomial]
  rw [MvPolynomial.eval₂_eq_eval_map,e1,eval_monomial hg, ← ev_prod_lemma,
    show x = (fun j => ∑ i, e i * w i j) from funext he]

theorem torus_action [IsAlgClosed k] (G : Subgroup (Mat k n)ˣ) (w : Fin n → X r)
    (hspan : ∀ x : X r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (hmem : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = T w t)
    (hall : ∀ g ∈ G, ∃ t, g.val = T w t)
    (a : Γ →* Sym r) (hfin : Finite ↥a.range) :
    ∃ α : Γ →* MulAut G,
      (∀ g (x : G) t, x.val.val = T w t →
        (α g x).val.val = T (fun i => (a g)⁻¹ (w i)) t) ∧
      (∀ β : Γ →* MulAut G, (∀ g (x : G) t, x.val.val = T w t →
        (β g x).val.val = T (fun i => (a g)⁻¹ (w i)) t) → β = α) ∧
      Finite ↥α.range ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
      (∃ Q : Γ → Slot n → MvPolynomial (Slot n) ℤ, ∀ g (x : G) j,
        MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j) := by
  obtain ⟨τ,hτ,hinside,hinj,_⟩ := torus_entry G w hspan hmem (fun g hg _ => hall g hg)
  let p : (Fin r → kˣ) →* G := τ.codRestrict G (fun t => hinside ⟨t,rfl⟩)
  have pp (t : Fin r → kˣ) : (p t).val.val = T w t := hτ t
  have hbij : Function.Bijective p := by
    constructor
    · exact fun s t he => hinj (congrArg Subtype.val he)
    intro x
    obtain ⟨t,ht⟩ := hall _ x.property
    exact ⟨t,Subtype.ext (Units.ext ((pp t).trans ht.symm))⟩
  let E := MulEquiv.ofBijective p hbij
  let ρ : Sym r →* MulAut G :=
    { toFun := fun u => (E.symm.trans (charAction u)).trans E
      map_one' := by
        apply MulEquiv.ext
        intro x
        simp
      map_mul' := by
        intro u v
        apply MulEquiv.ext
        intro x
        simp }
  let α := ρ.comp a
  have hact (g : Γ) (x : G) (t : Fin r → kˣ) (ht : x.val.val = T w t) :
      (α g x).val.val = T (fun i => (a g)⁻¹ (w i)) t := by
    have ex : x = E t := Subtype.ext (Units.ext (ht.trans (pp t).symm))
    rw [ex]
    change (E (transform (a g) (E.symm (E t)))).val.val = _
    rw [E.symm_apply_apply]
    change (p _).val.val = _
    rw [pp]
    simp only [T,ev_transform]
  refine ⟨α,hact,?_,?_,?_,?_⟩
  · intro β hβ
    apply MonoidHom.ext
    intro g
    apply MulEquiv.ext
    intro x
    obtain ⟨t,ht⟩ := hall _ x.property
    exact Subtype.ext (Units.ext ((hβ g x t ht).trans (hact g x t ht).symm))
  · let q : a.range → α.range := fun u => ⟨ρ u.val,by
      obtain ⟨g,hg⟩ := u.property
      exact ⟨g,congrArg ρ hg⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,g,rfl⟩
    exact ⟨⟨a g,g,rfl⟩,rfl⟩
  · intro g
    constructor
    · intro hg
      have ht (t : Fin r → kˣ) : transform (a g) t = t := by
        apply E.injective
        have he : α g (E t) = E t := by rw [hg]; rfl
        change E (transform (a g) (E.symm (E t))) = E t at he
        rwa [E.symm_apply_apply] at he
      have ha : (a g)⁻¹ = 1 := by
        apply LinearEquiv.ext
        intro x
        apply ev_inj (k := k)
        intro t
        rw [← ev_transform,ht]
        rfl
      exact inv_eq_one.mp ha
    · intro hg
      change ρ (a g) = 1
      rw [hg,map_one]
  · choose R hR using int_torus_polynomial (k := k) hspan
    refine ⟨fun g j => if j.2.1 = j.2.2 then
        R (if j.1 then (a g)⁻¹ (w j.2.1) else -((a g)⁻¹ (w j.2.1))) else 0,?_⟩
    rintro g x ⟨b,i,j⟩
    obtain ⟨t,ht⟩ := hall _ x.property
    have h := hact g x t ht
    have h' (i j : Fin n) : (α g x).val.inv i j =
        if i = j then ((ev t ((a g)⁻¹ (w i)))⁻¹).val else 0 := by
      by_cases hij : i = j
      · simp only [ite_eq_left hij]
        subst j
        exact inverse_eval h i
      rw [ite_eq_right hij]
      have hh := congrArg (fun z : Mat k n => z i j) (α g x).val.val_inv
      simp only [h,T,Matrix.diagonal_mul,Matrix.one_apply,hij,↓reduceIte] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Units.ne_zero _)
    by_cases hij : i = j
    · subst j
      cases b <;> simp [pt,h,h',T,hR _ t _ ht,ev,Finset.prod_inv_distrib]
    cases b <;> simp [pt,h,h',T,hij]


theorem no_root_on_torus (G : Subgroup (Mat k n)ˣ) (w : Fin n → X r)
    (hall : ∀ g ∈ G, ∃ t, g.val = T w t)
    {a : X r} (ha : a ≠ 0) (Y : Mat k n)
    (hw : ∀ i j, Y i j ≠ 0 → w i - w j = a)
    (hY : ∀ p, van G p → (tracePoly Y p).coeff 1 = 0) : Y = 0 := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_contra h
    exact ha (by simpa using (hw i i h).symm)
  let p : Regular n k := MvPolynomial.X (true,i,j)
  have hp : van G p := by
    intro g hg
    obtain ⟨t,ht⟩ := hall g hg
    simp [p,pt,ht,T,hij]
  simpa [tracePoly, p, MvPolynomial.eval₂_X,probe,coord] using hY p hp

theorem diagonal_implies_torus (G : Subgroup (Mat k n)ˣ) (w : Fin n → X r)
    (hdiag : ∀ g ∈ G, ∀ i j, g.val i j ≠ 0 → w i = w j)
    (hmax : ∀ g ∈ G, (∀ t : Fin r → kˣ, Commute g.val (T w t)) → ∃ t, g.val = T w t) :
    ∀ g ∈ G, ∃ t, g.val = T w t := by
  intro g hg
  apply hmax g hg
  intro t
  change g.val * T w t = T w t * g.val
  ext i j
  rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hij : g.val i j = 0
  · simp [hij]
  rw [hdiag g hg i j hij, mul_comm]
end
end PinMatrix
