import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Pencils

/-!
# Simultaneous interpolation at the marks

Translate a single polynomial at all chosen centers. The contact
identities glue by local division. At the halfway point they also
apply to any proposed extra mark without a further correction.
Differentiating on generators records all remaining holes.
-/

/-! A translation invariant polynomial attached to the finite field. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

def frobNorm (q : ℕ) : Ring3 K :=
  (X .x ^ q - X .x) * (X .y ^ q - X .y) + (X .z ^ q - X .z)^2

variable [Fintype K]

lemma card_add_pow (a b : Ring3 K) :
    (a+b)^Fintype.card K = a^Fintype.card K + b^Fintype.card K := by
  obtain ⟨n,hp,e⟩ := FiniteField.card K (ringChar K)
  let _ : Fact (ringChar K).Prime := ⟨hp⟩
  rw [e, add_pow_expChar_pow]

lemma card_cast_zero : (Fintype.card K : K) = 0 := by
  obtain ⟨n,hp,e⟩ := FiniteField.card K (ringChar K)
  rw [e, Nat.cast_pow, ringChar.Nat.cast_ringChar, zero_pow n.ne_zero]

lemma pow_shift (a : Ring3 K) (b : K) :
    (a+C b)^Fintype.card K - (a+C b) = a^Fintype.card K - a := by
  rw [card_add_pow, ← map_pow, FiniteField.pow_card]
  ring

@[simp] lemma shift_frobNorm (a : Pt K) :
    shiftBy a (frobNorm (Fintype.card K)) = frobNorm (K:=K) (Fintype.card K) := by
  simp only [shiftBy, frobNorm, map_add, map_sub, map_pow, map_mul, valAt_x, valAt_y,
    valAt_z, pow_shift]

@[simp] lemma point_frobNorm (a : Pt K) :
    point a (frobNorm (Fintype.card K)) = 0 := by
  simp [point, frobNorm, FiniteField.pow_card]

lemma ray_frobNorm (a : Pt K) (r : K) : ray a r (frobNorm (Fintype.card K)) = 0 := by
  rw [← ray_shift, shift_frobNorm]
  have h : (-Polynomial.C (r ^ 2)) ^ Fintype.card K = -Polynomial.C (r ^ 2) := by
    rw [← map_neg, ← map_pow, FiniteField.pow_card]
  have h' : Polynomial.C r ^ Fintype.card K = Polynomial.C r := by
    rw [← map_pow, FiniteField.pow_card]
  simp only [ray, frobNorm, map_add, map_sub, map_mul, map_pow, valAt_x, valAt_y, valAt_z,
    Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, zero_sub]
  simp only [map_pow] at h
  rw [← neg_mul, mul_pow, h, mul_pow (Polynomial.C r), h']
  ring

end ConeFlocks

end

/-! The leading term shared by all centers. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

def seed (h : ℕ) : Ring3 K := X .z * (X .x ^ h - (-X .y) ^ h)
def localSeed (h : ℕ) (a : Pt K) : Ring3 K := shiftBy (-a) (seed h)

lemma Bound.linear_pow {f : Ring3 K} (df : Bound 1 f) (n : ℕ) : Bound n (f^n) := by
  simpa using df.pow n

lemma seed_bound (h : ℕ) : Bound (h+1) (seed (K:=K) h) :=
  (((Bound.var .x).linear_pow h).sub ((Bound.var .y).neg.linear_pow h)).coord .z

lemma diff_pow (f g : Ring3 K) (df : Bound 1 f) (dg : Bound 1 g)
    (de : Bound 0 (f-g)) (h : ℕ) : Below h (f^h-g^h) := by
  induction h with
  | zero => simpa using (Below.zero (K:=K) 0)
  | succ n ih =>
    apply Below.succ
    cases n with
    | zero => simpa using de
    | succ k =>
      have ht : Bound (k+1) ((f^(k+1)-g^(k+1))*g) := ih.1.mul dg
      have hu : Bound (k+1) (f^(k+1)*(f-g)) := (df.linear_pow (k+1)).mul de
      exact (ht.add hu).trans (by ring)

lemma seed_diff (h : ℕ) (a : Pt K) : Bound h (localSeed h a - seed h) := by
  let x : Ring3 K := X .x
  let y : Ring3 K := -X .y
  let x' := x - C a.1
  let y' := y + C a.2.1
  have hx : Bound 1 x' := Bound.shift _ _
  have hy : Bound 1 y' := (Bound.var .y).neg.add (Bound.c _ _)
  have ex : Bound 0 (x' - x) := (Bound.c 0 (-a.1)).trans (by simp [x'])
  have ey : Bound 0 (y' - y) := (Bound.c 0 a.2.1).trans (by simp [y'])
  have hi : Below h (x'^h - x^h) := diff_pow _ _ hx (Bound.var .x) ex h
  have hj : Below h (y'^h - y^h) := diff_pow _ _ hy (Bound.var .y).neg ey h
  have d := ((hx.linear_pow h).sub (hy.linear_pow h)).smul a.2.2
  refine (((hi.coord .z).1.sub (hj.coord .z).1).sub d).trans ?_
  simp only [x', y', x, y, seed, localSeed, shiftBy, valAt_x, valAt_y, valAt_z, Prod.fst_neg,
    Prod.snd_neg, map_sub, map_mul, map_neg, map_pow, neg_add,
    neg_neg]
  simp only [sub_eq_add_neg]
  ring

end ConeFlocks

end

/-! The Frobenius norm restricts to a square on every marked cone. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

private lemma mixed (h : ℕ) : ∃ g, Bound (2*h) g ∧
    (X Axis.z : Ring3 K)^2 * (((X Axis.z : Ring3 K)^2)^h - ((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))^h) = quad K * g := by
  have hz : Bound 2 ((X Axis.z : Ring3 K)^2) := (Bound.var Axis.z).linear_pow 2
  induction h with
  | zero => exact ⟨0,Bound.zero _,by simp⟩
  | succ h ih =>
    obtain ⟨g,hg,e⟩ := ih
    have ha : Bound (2*h) (((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))^h) := by
      simpa only [show 1+1=2 by rfl, Nat.mul_comm h 2] using ((Bound.var Axis.x).mul (Bound.var Axis.y).neg).pow h
    refine ⟨_,(hz.mul (hg.add ha)).mono (by omega),?_⟩
    rw [show (X Axis.z : Ring3 K)^2 * (((X Axis.z : Ring3 K)^2)^(h+1) - ((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))^(h+1)) =
      (X Axis.z : Ring3 K)^2 * ((X Axis.z : Ring3 K)^2*(((X Axis.z : Ring3 K)^2)^h-((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))^h) + quad K * ((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))^h) by
      unfold quad; rw [pow_succ ((X Axis.z : Ring3 K)^2), pow_succ ((X Axis.x : Ring3 K) * -(X Axis.y : Ring3 K))]; ring, e]
    ring

variable [Fintype K] {h : ℕ}

lemma origin_identity (q : Fintype.card K = 2*h+1) :
    ∃ R : Ring3 K, Bound (2*h) R ∧ frobNorm (Fintype.card K) - seed h ^ 2 = quad K * R := by
  obtain ⟨g,hg,e⟩ := mixed (K:=K) h
  have hp : (quad K)^Fintype.card K = (X Axis.x : Ring3 K)^Fintype.card K * (X Axis.y : Ring3 K)^Fintype.card K + ((X Axis.z : Ring3 K)^2)^Fintype.card K := by
    rw [quad, card_add_pow, mul_pow]
  have hs := (((Bound.quadric (K:=K)).linear_pow (2*h)).add (Bound.one _)).sub
    ((Bound.var Axis.x).linear_pow (2*h))
  have hu := (hs.sub ((Bound.var Axis.y).linear_pow (2*h))).sub (hg.add hg)
  refine ⟨_,hu,?_⟩
  rw [q] at hp
  unfold frobNorm seed
  rw [q]
  rw [show quad K * (quad K ^ (2*h) + 1 - (X Axis.x : Ring3 K) ^ (2*h) - (X Axis.y : Ring3 K) ^ (2*h) - (g+g)) =
    (quad K)^(2*h+1) + (quad K) * (1 - (X Axis.x : Ring3 K) ^ (2*h) - (X Axis.y : Ring3 K) ^ (2*h)) - (quad K*g+quad K*g)
    by ring, hp, ← e]
  unfold quad
  have e1 : (-1 : Ring3 K) ^ (h*2) = 1 := by rw [mul_comm, pow_mul]; simp
  ring_nf
  rw [e1, mul_one]

lemma center_identity (q : Fintype.card K = 2*h+1) (a : Pt K) :
    cone a ∣ frobNorm (Fintype.card K) - localSeed h a ^ 2 := by
  obtain ⟨g,_,e⟩ := origin_identity q
  exact ⟨shiftBy (-a) g, by simpa [localSeed] using congrArg (shiftBy (-a)) e⟩

lemma center_zero (q : Fintype.card K = 2*h+1) (a : Pt K) (r : K) :
    ray a r (localSeed h a) = 0 := by
  have e := map_dvd (ray a r) (center_identity q a)
  simpa [ray_frobNorm] using e

end ConeFlocks

end

/-! Interpolation data at the marked centers. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

structure Fitted (h : ℕ) (T : Finset (Pt K)) (B : Ring3 K) : Prop where
  leading : Bound h (B - seed h)
  matchesAt : ∀ a ∈ T, cone a ∣ B - localSeed h a

variable [Fintype K] {h : ℕ} {T : Finset (Pt K)} {B : Ring3 K}

lemma Fitted.factors (f : Fitted h T B) (q : Fintype.card K = 2*h+1) (a : Pt K) (ha : a ∈ T) :
    cone a ∣ frobNorm (Fintype.card K) - B^2 := by
  have e := dvd_mul_of_dvd_left (f.matchesAt a ha) (B+localSeed h a)
  convert dvd_sub (center_identity q a) e using 1
  ring

lemma Fitted.on_ray (f : Fitted h T B) (q : Fintype.card K = 2*h+1)
    (a : Pt K) (ha : a ∈ T) (r : K) : ray a r B = 0 := by
  simpa [center_zero q] using map_dvd (ray a r) (f.matchesAt a ha)

lemma Fitted.on_point (f : Fitted h T B) (q : Fintype.card K = 2*h+1)
    (b : Pt K) (hb : b ∈ T) (M : Pt K) (e : point M (cone b) = 0) : point M B = 0 := by
  have d := map_dvd (point M) (f.factors q b hb)
  rw [e] at d
  simpa using d

lemma Fitted.shared (f : Fitted h T B) (q : Fintype.card K = 2*h+1) (hT : Admits T)
    {a : Pt K} (ha : ∀ b ∈ T, Apart a b) :
    Share a T.card (B - localSeed h a) (product T) := by
  classical
  intro r
  refine ⟨T.image (foot a r),card_image_of_injOn (product_feet hT ha r),?_⟩
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  refine ⟨(ha b hb).foot_ne r,?_,product_foot ha r b hb⟩
  rw [map_sub, center_zero q,sub_zero,origin_ray_eq]
  apply f.on_point q b hb
  rw [← origin_ray_eq]
  exact (ha b hb).at_foot r

omit [Fintype K] in
lemma Fitted.lower (f : Fitted h T B) (a : Pt K) : Bound h (B - localSeed h a) :=
  (f.leading.sub (seed_diff h a)).trans (by ring)

end ConeFlocks

end

/-! The marked sections determine the same interpolation at all possible additions. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {h : ℕ} {T : Finset (Pt K)} {B : Ring3 K}

lemma Fitted.change (f : Fitted h T B) (q : Fintype.card K = 2*h+1) (hT : Admits T)
    {a : Pt K} (ha : ∀ b ∈ T, Apart a b) :
    ∃ V, Bound h (product T * V) ∧ cone a ∣ B - product T * V - localSeed h a := by
  obtain ⟨V,dv,hv⟩ := splice (f.lower a) (product_bound T) (product_unit ha) (f.shared q hT ha)
  obtain ⟨g,_,eg⟩ := ((f.lower a).sub dv).divide (by omega) a hv
  exact ⟨V,dv,g,by rw [sub_right_comm]; exact eg⟩

lemma glue (q : Fintype.card K = 2*h+1) (hT : Admits T) : ∃ B, Fitted h T B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨seed h,by constructor <;> simp [Bound.zero]⟩
  | @insert a T ha ih =>
    have hh : Admits T := Set.Pairwise.mono (by simp) hT
    have u : ∀ b ∈ T, Apart a b := by
      intro b hb
      exact hT (mem_insert_self a T) (mem_insert_of_mem hb) (by rintro rfl; contradiction)
    obtain ⟨B,f⟩ := ih hh
    obtain ⟨V,dv,hv⟩ := f.change q hh u
    refine ⟨B - product T * V, (f.leading.sub dv).trans (by ring),?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hv
    rw [sub_right_comm]
    exact dvd_sub (f.matchesAt b hb) (dvd_mul_of_dvd_left (dvd_prod_of_mem _ hb) _)

lemma Fitted.extra (f : Fitted h T B) (q : Fintype.card K = 2*h+1) (hT : Admits T)
    (enough : h < T.card) {a : Pt K} (ha : ∀ b ∈ T, Apart a b) :
    cone a ∣ B - localSeed h a := by
  have eq : ∀ r, ray a r (B - localSeed h a) = 0 := by
    intro r
    obtain ⟨S,hS,hs⟩ := f.shared q hT ha r
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _
      (((f.lower a).onRay a r).trans_lt (by omega))
    exact fun t ht => (hs t ht).2.1
  obtain ⟨g,_,hg⟩ := (f.lower a).divide (by omega) a eq
  exact ⟨g,hg⟩

end ConeFlocks

end

/-! Global factorization with a controlled residual. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

lemma pencil_ne {a b : Pt K} (ne : a ≠ b) : pencil a (cone b) ≠ 0 := by
  intro e
  have h (r : K) : ray a r (cone b) = 0 := by rw [← pencil_at, e, Polynomial.map_zero]
  have g : norm (a-b) = 0 := by
    rw [← point_cone, ← ray_base a 0, h]
    simp
  have u (r : K) : row a r = row b r := by
    have z := h r
    rw [ray_cone, g, map_zero, zero_add] at z
    have hz := (mul_eq_zero.mp z).resolve_right Polynomial.X_ne_zero
    exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp hz)
  have hx : a.1 = b.1 := by simpa [row] using u 0
  have hz : a.2.2 = b.2.2 := by simpa [norm,hx,sub_eq_zero] using g
  have hy : a.2.1 = b.2.1 := by simpa [row,hx,hz] using u 1
  exact ne (Prod.ext hx (Prod.ext hy hz))

lemma pencil_self (a : Pt K) : pencil a (cone a) = 0 := by simp [pencil_cone]

/-- Successive division by distinct cones. -/
lemma divide_all {n : ℕ} {F : Ring3 K} (d : Bound n F) (T : Finset (Pt K))
    (hv : ∀ a ∈ T, cone a ∣ F) :
    ∃ D, Bound (n-T.card) D ∧ F = product T * D := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨F,by simpa using d,by simp [product]⟩
  | @insert a T ha hi =>
    obtain ⟨V,hV,e⟩ := hi (fun b hb => hv _ (mem_insert_of_mem hb))
    have hz := map_dvd (pencil a) (hv a (mem_insert_self _ _))
    rw [pencil_self, zero_dvd_iff, e, map_mul] at hz
    have hne : pencil a (product T) ≠ 0 := by
      rw [product, map_prod]
      exact prod_ne_zero_iff.mpr (fun b hb => pencil_ne (by rintro rfl; contradiction))
    obtain ⟨D,hd,hD⟩ := hV.divide_generic a ((mul_eq_zero.mp hz).resolve_left hne)
    refine ⟨D,?_,?_⟩
    · rw [card_insert_of_notMem ha, ← Nat.sub_sub]
      exact hd.1
    · rw [e,hD,product,product,prod_insert ha]; ring

variable [Fintype K] {h : ℕ} {T : Finset (Pt K)} {B : Ring3 K}

def residual (B : Ring3 K) := frobNorm (Fintype.card K) - B^2

lemma Fitted.cost (f : Fitted h T B) (q : Fintype.card K = 2*h+1) :
    Bound (Fintype.card K) (residual B) := by
  obtain ⟨R,dR,e⟩ := origin_identity q
  have bd := ((seed_bound (K:=K) h).add f.leading.up).trans
    (show B = seed h+(B-seed h) by ring)
  unfold residual
  rw [show frobNorm (Fintype.card K) - B^2 =
    frobNorm (Fintype.card K) - seed h^2 - (B-seed h)*(B+seed h) by ring, e]
  apply Bound.sub
  · exact (Bound.quadric.mul dR).mono (by omega)
  · exact (f.leading.mul (bd.add (seed_bound h))).mono (by omega)

lemma Fitted.divide (f : Fitted h T B) (q : Fintype.card K = 2*h+1) :
    ∃ D, Bound (Fintype.card K - T.card) D ∧ residual B = product T * D :=
  divide_all (f.cost q) T (f.factors q)

end ConeFlocks

end

/-! All missing values in each marked pencil occur with multiplicity one. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K]

lemma sweep_norm (a : Pt K) (u : Option K) : sweep a u (frobNorm (Fintype.card K)) = 0 := by
  cases u with
  | some r => exact ray_frobNorm a r
  | none =>
    rw [← sweep_shift,shift_frobNorm]
    simp [sweep,frobNorm,Fintype.card_pos.ne']

lemma poly_card_cast : (Fintype.card K : Ring3 K) = 0 := by
  rw [← map_natCast (C : K →+* Ring3 K), card_cast_zero, map_zero]

lemma sweep_frob (a : Pt K) (u : Option K) :
    sweep a u (pderiv (axisFor u) (frobNorm (Fintype.card K))) = (Polynomial.X : Polynomial K) - (Polynomial.X : Polynomial K)^Fintype.card K := by
  have ex : pderiv Axis.x (frobNorm (K:=K) (Fintype.card K)) = X .y - X .y^Fintype.card K := by
    rw [frobNorm, map_add, pderiv_mul, pderiv_pow]
    simp [poly_card_cast,pderiv_X]
  have ey : pderiv Axis.y (frobNorm (K:=K) (Fintype.card K)) = X .x - X .x^Fintype.card K := by
    rw [frobNorm, map_add, pderiv_mul, pderiv_pow]
    simp [poly_card_cast,pderiv_X]
  have shift (i : Axis) (c : K) :
      (X i + C c - (X i + C c)^Fintype.card K : Ring3 K) = X i - X i^Fintype.card K := by
    linear_combination -pow_shift (X i) c
  cases u with
  | some t =>
    rw [axisFor, ex, ← sweep_shift]
    simp [shiftBy,shift,sweep,ray]
  | none =>
    rw [axisFor, ey, ← sweep_shift]
    simp [shiftBy,shift,sweep]

/-- After one factor has been removed, every projected direction yields all nonzero values. -/
lemma complement {B D : Ring3 K} (a : Pt K) (u : Option K)
    (e : residual B = cone a * D) :
    sweep a u D = 1 - (Polynomial.X : Polynomial K)^(Fintype.card K - 1) := by
  have hb := congrArg (sweep a u) e
  simp only [residual, map_sub, map_pow, map_mul, sweep_norm, sweep_self, zero_mul,
    zero_sub, neg_eq_zero, sq_eq_zero_iff] at hb
  have ed := congrArg (pderiv (axisFor u)) e
  rw [residual,map_sub,pderiv_pow,pderiv_mul] at ed
  have z := congrArg (sweep a u) ed
  rw [map_sub,sweep_frob,map_mul,map_mul,map_pow,hb,map_add,map_mul,sweep_dcone,
    map_mul,sweep_self] at z
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R:=K))
  rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel Fintype.card_pos]
  simpa using z.symm

end ConeFlocks

end

/-! Separation for compatible data and the unique maximal enlargement. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {T : Finset (Pt K)}

lemma Admits.mono {U : Finset (Pt K)} (h : Admits U) (s : T ⊆ U) : Admits T :=
  fun _ ha _ hb ne => h (s ha) (s hb) ne

lemma Admits.size [Fintype K] (h : Admits T) : T.card ≤ Fintype.card K := by
  classical
  have r : Set.InjOn (fun a : Pt K => a.2.1) T :=
    fun _ ha _ hb e => Classical.byContradiction (fun n => (h ha hb n).1 e)
  rw [← card_image_of_injOn r]
  exact card_le_univ _

lemma Admits.near (h : Admits T) (a : Pt K) (ha : a ∈ T) [DecidableEq K] :
    ∀ b ∈ T.erase a, Apart a b :=
  fun _ hb => h ha (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm

variable [Fintype K] {h : ℕ} {B : Ring3 K}

omit [Fintype K] in
lemma power_degree (n : ℕ) : (1 - Polynomial.X^n : Polynomial K).natDegree = n := by
  rw [Polynomial.natDegree_sub, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]

lemma Fitted.admits (f : Fitted h T B) (q : Fintype.card K = 2*h+1) : Admits T := by
  classical
  intro a ha b hb ne
  have p : Fitted h {a,b} B := by
    refine ⟨f.leading, fun w hw => f.matchesAt w ?_⟩
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨D,dD,e⟩ := p.divide q
  have n : 1 < Fintype.card K := Fintype.one_lt_card
  have hs : a ∉ ({b} : Finset (Pt K)) := by simp [ne]
  rw [product, prod_insert hs, prod_singleton, mul_assoc] at e
  rw [card_insert_of_notMem hs, card_singleton] at dD
  rw [view_apart]
  intro u hu
  have z := complement a u e
  rw [map_mul,sweep_cone,hu,sub_self,map_zero,zero_mul,add_zero] at z
  have m : (Polynomial.C (norm (a-b))*sweep a u D).natDegree ≤
      (Polynomial.C (norm (a-b))).natDegree + (sweep a u D).natDegree := Polynomial.natDegree_mul_le
  rw [z,power_degree,Polynomial.natDegree_C] at m
  have := dD.onSweep a u
  omega

/-- Above the halfway threshold all individual additions work simultaneously. -/
lemma simultaneous (q : Fintype.card K = 2*h+1) (hT : Admits T) (big : h < T.card) :
    ∃ U : Finset (Pt K), T ⊆ U ∧ Admits U ∧ ∀ V, T ⊆ V → Admits V → V ⊆ U := by
  classical
  obtain ⟨B,f⟩ := glue q hT
  let U := univ.filter fun a : Pt K => cone a ∣ B - localSeed h a
  have hf : Fitted h U B := ⟨f.leading,fun _ ha => (mem_filter.mp ha).2⟩
  refine ⟨U,fun a ha => mem_filter.mpr ⟨mem_univ _, f.matchesAt a ha⟩,hf.admits q,?_⟩
  intro V sub hV a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hm : a ∈ T
  · exact f.matchesAt a hm
  apply f.extra q hT big
  intro b hb
  exact hV ha (sub hb) (by rintro rfl; contradiction)

end ConeFlocks

end

/-! The rational roots left over after the marked factors. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T : Finset (Pt K)} {B D : Ring3 K} {a : Pt K}

lemma separate_center [DecidableEq K] (e : residual B = product T * D) (ha : a ∈ T) :
    residual B = cone a * (product (T.erase a) * D) := by
  rw [e, ← mul_assoc, product, product, mul_prod_erase _ _ ha]

lemma ray_complement [DecidableEq K] (e : residual B = product T * D) (ha : a ∈ T) (r : K) :
    ray a r (product (T.erase a)) * ray a r D = 1 - (Polynomial.X : Polynomial K)^(Fintype.card K - 1) := by
  rw [← map_mul]
  exact complement a (some r) (separate_center e ha)

lemma unit_center (e : residual B = product T * D) (ha : a ∈ T) : point a D ≠ 0 := by
  classical
  have z := congrArg (Polynomial.eval 0) (ray_complement e ha 0)
  have hn := Fintype.one_lt_card (α:=K)
  rw [Polynomial.eval_mul, ray_base, ray_base, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), sub_zero] at z
  exact right_ne_zero_of_mul_eq_one z

omit [Fintype K] in
lemma product_clear [DecidableEq K] {r t : K} (hT : Admits T) (ha : a ∈ T)
    (s : t ∉ (T.erase a).image (foot a r)) :
    (ray a r (product (T.erase a))).eval t ≠ 0 := by
  rw [product,map_prod,Polynomial.eval_prod]
  apply prod_ne_zero_iff.mpr
  intro b hb eq
  apply s
  refine mem_image.mpr ⟨b,hb,?_⟩
  rw [foot,div_eq_iff (sub_ne_zero.mpr ((hT.near a ha b hb).2 r).symm)]
  rw [ray_cone, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_C] at eq
  linear_combination eq

lemma holes [DecidableEq K] (e : residual B = product T * D) (hT : Admits T)
    (ha : a ∈ T) (r : K) :
    ∃ S : Finset K, S.card = Fintype.card K - T.card ∧
    ∀ t ∈ S, t ≠ 0 ∧ (ray a r D).eval t = 0 ∧ (ray a r (product (T.erase a))).eval t ≠ 0 := by
  let E := (T.erase a).image (foot a r)
  have he : E.card = T.card - 1 := by
    unfold E
    rw [card_image_of_injOn
      (product_feet (hT.mono (erase_subset a T)) (hT.near a ha) r),card_erase_of_mem ha]
  have hs : E ⊆ univ.erase 0 := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact mem_erase.mpr ⟨(hT.near a ha b hb).foot_ne r,mem_univ _⟩
  refine ⟨(univ.erase 0) \ E, ?_,?_⟩
  · rw [card_sdiff_of_subset hs,he,card_erase_of_mem (mem_univ _),card_univ]
    have := card_pos.mpr ⟨a,ha⟩
    omega
  intro t ht
  obtain ⟨ht,hb⟩ := mem_sdiff.mp ht
  have hn := (mem_erase.mp ht).1
  have hne := product_clear hT ha hb
  have eq := congrArg (Polynomial.eval t) (ray_complement e ha r)
  rw [Polynomial.eval_mul, Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_X,FiniteField.pow_card_sub_one_eq_one t hn, sub_self] at eq
  exact ⟨hn,(mul_eq_zero.mp eq).resolve_left hne,hne⟩

end ConeFlocks

end
