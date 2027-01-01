import NeutralSpectrum
import Conjectures.GeneralizedRamanujan.UnipotentIrreducible

/- EDGE-Public IV C3. Zariski closure and optimal integral gradings.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceHull
open ResearchSupport.Defs.Ramanujan.C3
namespace GRHull
noncomputable section
open MvPolynomial
variable {m : ℕ} {K : Type} [Field K]

def leftSlots (a : MatGroup m K) (i : MatrixSlot m) : Reg m K :=
  if i.1 then ∑ j, C (a.val i.2.1 j) * X (true,j,i.2.2)
  else ∑ j, X (false,i.2.1,j) * C ((a⁻¹).val j i.2.2)

theorem eval_leftSlots (a x : MatGroup m K) (i : MatrixSlot m) :
    eval (entriesInv x) (leftSlots a i) = entriesInv (a*x) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [entriesInv,leftSlots,Matrix.mul_apply]

theorem eval_leftShift (a x : MatGroup m K) (p : Reg m K) :
    eval (entriesInv x) (bind₁ (leftSlots a) p) = eval (entriesInv (a*x)) p := by
  have h := aeval_bind₁ (entriesInv x) (leftSlots a) p
  simpa only [aeval_eq_eval,eval_leftSlots] using h
def reverseSlots (i : MatrixSlot m) : Reg m ℂ := X (!i.1,i.2)

theorem reverse_eval (p : Reg m ℂ) (x : GLPoints m ℂ) :
    eval (entriesInv x) (bind₁ reverseSlots p) = eval (entriesInv x⁻¹) p := by
  have e (i : MatrixSlot m) : eval (entriesInv x) (reverseSlots i) = entriesInv x⁻¹ i := by
    rcases i with ⟨b,j,k⟩
    cases b <;> simp [reverseSlots,entriesInv]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ (entriesInv x) reverseSlots p

def rightShift (p : Reg m ℂ) (y : GLPoints m ℂ) :=
  bind₁ reverseSlots (bind₁ (leftSlots y⁻¹) (bind₁ reverseSlots p))

theorem eval_rightShift (p : Reg m ℂ) (x y : GLPoints m ℂ) :
    eval (entriesInv x) (rightShift p y) = eval (entriesInv (x*y)) p := by
  rw [rightShift,reverse_eval,eval_leftShift,reverse_eval,_root_.mul_inv_rev,inv_inv,inv_inv]
open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

def zHull (L : Subgroup (GLPoints m ℂ)) : Subgroup (GLPoints m ℂ) where
  carrier := {x | ∀ p : Reg m ℂ, (∀ y ∈ L, eval (entriesInv y) p = 0) → eval (entriesInv x) p = 0}
  one_mem' := fun _ h => h _ L.one_mem
  inv_mem' := by
    intro x hx p hp
    rw [← reverse_eval]
    apply hx
    intro g hg
    rw [reverse_eval]
    exact hp _ (L.inv_mem hg)
  mul_mem' := by
    intro x y hx hy p hp
    rw [← eval_rightShift]
    apply hx
    intro g hg
    rw [eval_rightShift,← eval_leftShift]
    apply hy
    intro u hu
    rw [eval_leftShift]
    exact hp _ (L.mul_mem hg hu)

theorem le_zHull (L : Subgroup (GLPoints m ℂ)) : L ≤ zHull L :=
  fun _ h _ hp => hp _ h

theorem zHull_le (hk : ZClosed K) (h : L ≤ K) : zHull L ≤ K :=
  fun x hx => hk x (fun p hp => hx p (fun g hg => hp g (h hg)))

theorem zHull_closed (L : Subgroup (GLPoints m ℂ)) : ZClosed (zHull L) :=
  fun _ h p hp => h p (fun _ k => k p hp)

theorem zHull_nonzero {p : Reg m ℂ} (h : ∃ x ∈ zHull L, eval (entriesInv x) p ≠ 0) :
    ∃ x ∈ L, eval (entriesInv x) p ≠ 0 := by
  obtain ⟨x,hx,he⟩ := h
  by_contra! k
  exact he (hx p k)

theorem zHull_irreducible (h : ZIrreducible L) : ZIrreducible (zHull L) := by
  intro p q hp hq
  obtain ⟨x,hx,e⟩ := h p q (zHull_nonzero hp) (zHull_nonzero hq)
  exact ⟨x,le_zHull L hx,e⟩

end
end GRHull
end SourceHull

section SourceNeutralRed
open ResearchSupport.Defs.Ramanujan.C3 GRPoint MvPolynomial
namespace GRHull
noncomputable section
variable {m : ℕ} {L K : Subgroup (GLPoints m ℂ)}

theorem hull_normal (h : NormalIn L K) (hk : ZClosed K) : NormalIn (zHull L) K := by
  refine ⟨zHull_le hk h.1,?_⟩
  intro g hg x hx p hp
  rw [← eval_rightShift,← eval_leftShift]
  apply hx
  intro y hy
  rw [eval_leftShift,eval_rightShift]
  exact hp _ (h.2 g hg y hy)

theorem nil_bound {M : Matrix (Fin m) (Fin m) ℂ} (h : IsNilpotent M) : M ^ m = 0 := by
  let e := Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)
  have he := LinearMap.aeval_self_charpoly (e M)
  rw [(h.map e).charpoly_eq_X_pow_finrank,map_pow,Polynomial.aeval_X] at he
  apply e.injective
  rw [map_pow,map_zero]
  simpa using he

abbrev mat (m : ℕ) : Matrix (Fin m) (Fin m) (Reg m ℂ) :=
  Matrix.of fun i j => X (true,i,j)

theorem nil_test (x : GLPoints m ℂ) (i j : Fin m) :
    eval (entriesInv x) (((mat m - 1)^m) i j) = ((x.val - 1)^m) i j := by
  let e := (eval (entriesInv x)).mapMatrix (m := Fin m)
  have h : e (mat m) = x.val := by
    ext a b
    exact eval_X (true,a,b)
  change e ((mat m - 1)^m) i j = _
  rw [map_pow,map_sub,h,map_one]

theorem hull_unipotent (h : AllUnipotent L) : AllUnipotent (zHull L) := by
  intro x hx
  refine ⟨m, ?_⟩
  ext i j
  rw [← nil_test]
  apply hx
  intro y hy
  rw [nil_test,nil_bound (h y hy)]
  rfl

theorem trivial (h : GeomReductive K) (hn : NormalIn L K) (hu : AllUnipotent L) :
    L = ⊥ := by
  have hi : ZIrreducible L := Conjectures.GeneralizedRamanujan.UnipotentIrreducible m L hu
  have he := h.2.2 _ (zHull_closed L) (zHull_irreducible hi)
    (hull_normal hn h.1) (hull_unipotent hu)
  exact eq_bot_iff.mpr (he ▸ le_zHull L)

variable {F : Type} [Field F] {B : MatrixFrame F m}

theorem neutral_reduced (h : GeomReductive (neutral B)) :
    ∀ H, normalPart H B.J → unipotentPart H → H = ⊥ := by
  intro H hn hu
  let P := H.comap (asGL m).toMonoidHom
  have hp : NormalIn P (neutral B) := by
    refine ⟨fun _ hx => hn.1 hx,?_⟩
    intro g hg x hx
    change asGL m (g * x * g⁻¹) ∈ H
    rw [map_mul,map_mul,map_inv]
    exact hn.2 _ hg _ hx
  have hq : AllUnipotent P := by
    intro x hx
    let e := Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)
    have hy : IsNilpotent (e (x.val - 1)) := by
      rw [map_sub,map_one]
      exact hu _ hx
    simpa using hy.map e.symm
  have eq := trivial h hp hq
  refine eq_bot_iff.mpr fun u hu' => ?_
  have hm : (asGL m).symm u ∈ P := by
    change (asGL m) ((asGL m).symm u) ∈ H
    rwa [MulEquiv.apply_symm_apply]
  rw [eq,Subgroup.mem_bot] at hm
  exact Subgroup.mem_bot.mpr ((asGL m).symm.injective (hm.trans (map_one _).symm))

theorem neutral_split (h : GeomReductive (neutral B)) (n : ℕ) :
    SplitFiniteTranslations B.G B.J n :=
  GRMirror.split_inside B (neutral_reduced h) n


end
end GRHull
end SourceNeutralRed

section SourceShift
open Module GRPoint
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
abbrev Frame (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] := Basis (Fin m) ℂ V
abbrev Weights (m : ℕ) := Fin m → ℤ

def Shift (b : Frame m V) (w : Weights m) (c : Frame m V) (v : Weights m)
    (X : End ℂ V) (d : ℤ) := ∀ i j, b.coord i (X (c j)) ≠ 0 → v j + d ≤ w i

def contracts (U : Subgroup (End ℂ V)ˣ) (b : Frame m V) (w : Weights m) (d : ℤ) :=
  ∀ u ∈ U, Shift b w b w (u.val - 1) d

def Scale (b : Frame m V) (w : Weights m) (g : (End ℂ V)ˣ) :=
  ∀ i, g.val (b i) = (2:ℂ) ^ (-w i) • b i

variable {b c e : Frame m V} {w v t : Weights m} {X Y : End ℂ V} {d k : ℤ}
    {g h : (End ℂ V)ˣ} {G J U : Subgroup (End ℂ V)ˣ}

theorem Shift.mul (hx : Shift b w c v X d) (hy : Shift c v e t Y k) :
    Shift b w e t (X*Y) (k+d) := by
  intro i j hij
  by_contra hn
  apply hij
  rw [mul_apply_eq_comp,← c.sum_repr (Y (e j)),map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul,map_smul,smul_eq_mul]
  by_cases h : c.coord a (Y (e j)) = 0
  · exact mul_eq_zero_of_left h _
  have he := hy a j h
  apply mul_eq_zero_of_right
  by_contra ha
  have := hx i a ha
  omega

theorem Scale.mul (hx : Scale b w g) (hy : Scale b v h) : Scale b (w+v) (g*h) := by
  intro i
  rw [Units.val_mul,mul_apply_eq_comp,hy,map_smul,hx,smul_smul,Pi.add_apply,
    neg_add_rev,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem Shift.add (hx : Shift b w b w X d) (hy : Shift b v b v X k) :
    Shift b (w+v) b (w+v) X (d+k) := by
  intro i j h
  simp only [Pi.add_apply]
  have := hx i j h
  have := hy i j h
  omega

def adapted (b : Frame m V) (w : Weights m) (c : Frame m V) (v : Weights m)
    (a : (End ℂ V)ˣ) :=
  Shift c v b w a.val 0 ∧ Shift b w c v (a⁻¹).val 0

theorem adapted.transport {a : (End ℂ V)ˣ} (ha : adapted b w c v a)
    (hu : contracts U b w d)
    (hn : ∀ x ∈ U, a⁻¹ * x * a ∈ U) : contracts U c v d := by
  intro u h
  have he := (ha.1.mul (hu _ (hn u h))).mul ha.2
  have eq : a.val * ((a⁻¹ * u * a).val - 1) * (a⁻¹).val = u.val - 1 := by
    rw [mul_sub,sub_mul,← Units.val_mul,← Units.val_mul]
    simp [mul_assoc]
  rwa [eq,add_zero,zero_add] at he

def apartment (J : Subgroup (End ℂ V)ˣ) (b : Frame m V) (w : Weights m)
    (a : (End ℂ V)ˣ) :=
  ∃ (c : Frame m V) (p q : Equiv.Perm (Fin m)) (g h : J),
    Scale c (w ∘ p) g.val ∧ Scale c (w ∘ q) h.val ∧
    adapted b w c (w ∘ p) 1 ∧ adapted b w c (w ∘ q) a


end GRHull
end
end SourceShift

section SourceOptimal
open Module GRPoint
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b c : Frame m V} {w v : Weights m} {d k : ℤ}
    {G J U : Subgroup (End ℂ V)ˣ}

def energy (w : Weights m) : ℤ := ∑ i, (w i)^2

theorem energy_perm (w : Weights m) (p : Equiv.Perm (Fin m)) :
    energy (w ∘ p) = energy w := Equiv.sum_comp p (fun i => (w i)^2)

theorem convex (h : energy w = energy v) (he : 4 * energy w ≤ energy (w+v)) : w = v := by
  have eq : energy (w+v) + energy (w-v) = 2 * energy w + 2 * energy v := by
    unfold energy
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have hn : 0 ≤ energy (w-v) := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : energy (w-v) = 0 := by omega
  funext i
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg ((w-v) j))).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)

def optimal (J U : Subgroup (End ℂ V)ˣ) (b : Frame m V) (w : Weights m) (d : ℤ) :=
  0 < d ∧ contracts U b w d ∧ (∃ g : J, Scale b w g.val) ∧
  ∀ (c : Frame m V) (v : Weights m) (k : ℤ), 0 < k → contracts U c v k →
    (∃ h : J, Scale c v h.val) → energy w * k^2 ≤ energy v * d^2

theorem optimal.normalizes (h : optimal J U b w d) {a : (End ℂ V)ˣ}
    (hap : apartment J b w a) (ha : ∀ x ∈ U, a⁻¹ * x * a ∈ U) :
    Shift b w b w a.val 0 := by
  obtain ⟨c,p,q,g,r,hg,hr,hp,hq⟩ := hap
  have cp := hp.transport h.2.1 (fun x hx => by simpa)
  have cq := hq.transport h.2.1 ha
  have ht : contracts U c ((w ∘ p) + (w ∘ q)) (d+d) :=
    fun x hx => (cp x hx).add (cq x hx)
  have hd := h.1
  have he := h.2.2.2 c _ _ (by omega) ht ⟨g*r,hg.mul hr⟩
  rw [show energy w * (d+d)^2 = (4 * energy w) * d^2 by ring] at he
  have e : w ∘ p = w ∘ q := by
    apply convex
    · rw [energy_perm,energy_perm]
    rw [energy_perm]
    exact le_of_mul_le_mul_right he (by positivity)
  rw [← e] at hq
  have hh := hp.2.mul hq.1
  simpa using hh


end GRHull
end
end SourceOptimal

section SourceBands
open Module GRPoint
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b : Frame m V} {w : Weights m} {d : ℤ}
    {G J U : Subgroup (End ℂ V)ˣ}

def band (b : Frame m V) (w : Weights m) (t : ℤ) : End ℂ V :=
  b.constr ℂ fun i => if w i = t then b i else 0

theorem band_basis (b : Frame m V) (w : Weights m) (t : ℤ) (i : Fin m) :
    band b w t (b i) = if w i = t then b i else 0 := by rw [band,Basis.constr_basis]

theorem killed {X : End ℂ V} (h : Shift b w b w X d) {a t : ℤ} (ht : a < t+d) :
    band b w a * X * band b w t = 0 := by
  apply b.ext
  intro j
  rw [mul_apply_eq_comp,band_basis]
  split
  next hj =>
    rw [mul_apply_eq_comp,← b.sum_repr (X (b j)),map_sum,LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,band_basis]
    split
    next hi =>
      have he : b.coord i (X (b j)) = 0 := by
        by_contra hn
        have := h i j hn
        omega
      rw [Basis.coord_apply] at he
      rw [he,zero_smul]
    next => rw [smul_zero]
  next => rw [map_zero,LinearMap.zero_apply]

def levels (w : Weights m) := Finset.univ.image w
def value (w : Weights m) := (levels w).orderEmbOfFin rfl

def grading {g : G} (b : Frame m V) (w : Weights m) (hg : Scale b w g.val) :
    Grading g (levels w).card where
  p i := band b w (value w i)
  c i := (2 : ℂ) ^ (-value w i)
  sum := by
    apply b.ext
    intro i
    have h : w i ∈ Set.range (value w) := by
      rw [value,Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := h
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [band_basis,hj,ite_true,one_apply_eq_self]
    · intro k _ hk
      have h : w i ≠ value w k := fun he => hk ((value w).injective (he.symm.trans hj.symm))
      simp [band_basis,h]
  nz i := zpow_ne_zero _ (by norm_num)
  left i := by
    apply b.ext
    intro j
    rw [mul_apply_eq_comp,LinearMap.smul_apply,band_basis]
    split
    next h => rw [hg,h]
    next => rw [map_zero,smul_zero]
  right i := by
    apply b.ext
    intro j
    rw [mul_apply_eq_comp,hg,map_smul,LinearMap.smul_apply,band_basis]
    split
    next h => rw [h]
    next => rw [smul_zero,smul_zero]
  down i j h := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (zpow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))),
      norm_zpow,norm_zpow]
    exact zpow_lt_zpow_right₀ (by norm_num) (neg_lt_neg ((value w).strictMono h))

def Common (G J : Subgroup (End ℂ V)ˣ) (m : ℕ) :=
  ∀ (b : Frame m V) (w : Weights m), (∃ g : J, Scale b w g.val) →
    ∀ a : G, apartment J b w a.val

def Minima (G J : Subgroup (End ℂ V)ˣ) (m : ℕ) :=
  ∀ U : Subgroup (End ℂ V)ˣ, U ≤ G → U ≠ ⊥ → unipotentPart U →
    ∃ (b : Frame m V) (w : Weights m) (d : ℤ), optimal J U b w d

theorem parabolic (sub : J ≤ G) (ha : Common G J m) (hm : Minima G J m) : ParabolicLaw G J := by
  intro U hu hne hp
  obtain ⟨b,w,d,h⟩ := hm U hu hne hp
  obtain ⟨g,hg⟩ := h.2.2.1
  let x : G := ⟨g.val,sub g.property⟩
  refine ⟨x,g.property,_,grading (g := x) b w hg,?_,?_⟩
  · intro a _ hn i j hij
    have hs := h.normalizes (ha b w h.2.2.1 a) hn
    exact killed hs (by simpa using (value w).strictMono hij)
  · intro u hU i j hij
    exact killed (h.2.1 _ hU) (lt_of_le_of_lt ((value w).monotone hij)
      (lt_add_of_pos_right _ h.1))


end GRHull
end
end SourceBands

section SourceEquations
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b : Frame m V} {w v : Weights m} {g : (End ℂ V)ˣ}

def diag (b : Frame m V) (w : Weights m) : End ℂ V :=
  b.constr ℂ fun i => (2:ℂ)^(-w i) • b i

theorem diag_basis (b : Frame m V) (w : Weights m) (i : Fin m) :
    diag b w (b i) = (2:ℂ)^(-w i) • b i := by rw [diag,Basis.constr_basis]

theorem diag_mul (b : Frame m V) (w v : Weights m) : diag b (w+v) = diag b w * diag b v := by
  apply b.ext
  intro i
  rw [mul_apply_eq_comp,diag_basis,diag_basis,map_smul,diag_basis,smul_smul,Pi.add_apply,
    neg_add_rev,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem diag_zero (b : Frame m V) : diag b 0 = 1 := by
  apply b.ext
  intro i
  simp [diag_basis]

def tor (b : Frame m V) (w : Weights m) : (End ℂ V)ˣ :=
  ⟨diag b w,diag b (-w),by rw [← diag_mul,add_neg_cancel,diag_zero],
    by rw [← diag_mul,neg_add_cancel,diag_zero]⟩

theorem tor_scale (b : Frame m V) (w : Weights m) : Scale b w (tor b w) := diag_basis b w

theorem scale_iff : Scale b w g ↔ tor b w = g := by
  refine ⟨fun h => Units.ext (b.ext fun i => (diag_basis b w i).trans (h i).symm),?_⟩
  rintro rfl
  exact tor_scale _ _

theorem tor_pow (b : Frame m V) (w : Weights m) (n : ℕ) :
    tor b (n • w) = tor b w ^ n := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact Units.ext (diag_zero b)
  | succ n ih =>
    rw [succ_nsmul,pow_succ,← ih]
    exact Units.ext (diag_mul _ _ _)

abbrev Equation (V : Type) [AddCommGroup V] [Module ℂ V] := TuplePolynomial (End ℂ V) 1
def test (p : Equation V) (x : (End ℂ V)ˣ) := tupleEval p (fun _ => x)

lemma finite_vanishing {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (T : Subgroup Aˣ) (S : Set (Fin 1 → T)) :
    ∃ s : Finset (regularTuples T 1), Ideal.span (s : Set _) = vanishesOn S := by
  have := regular_finite_type T 1
  exact (isNoetherianRing_iff_ideal_fg _).mp
    (Algebra.FiniteType.isNoetherianRing ℂ (regularTuples T 1)) (vanishesOn S)

variable [FiniteDimensional ℂ V] {J : Subgroup (End ℂ V)ˣ}
theorem finite_equations (h : UnitClosed J) :
    ∃ s : Finset (Equation V), ∀ x, x ∈ J ↔ ∀ p ∈ s, test p x = 0 := by
  classical
  let T : Subgroup (End ℂ V)ˣ := ⊤
  let a := fun x : (End ℂ V)ˣ => fun _ : Fin 1 => (⟨x,Subgroup.mem_top _⟩ : T)
  let S := a '' (J : Set (End ℂ V)ˣ)
  obtain ⟨s,hs⟩ := finite_vanishing T S
  choose p hp using fun f : regularTuples T 1 => f.property
  have e (f : regularTuples T 1) (x) : test (p f) x = f.val (a x) := congrFun (hp f) (a x)
  refine ⟨s.image p,fun x => ⟨fun hx q hq => ?_, fun hx => ?_⟩⟩
  · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
    have he : f ∈ vanishesOn S := hs ▸ Ideal.subset_span (show f ∈ (s : Set _) from hf)
    rw [e]
    exact he _ ⟨x,hx,rfl⟩
  · have hl : vanishesOn S ≤ vanishesOn {a x} := by
      rw [← hs,Ideal.span_le]
      intro f hf y hy
      rw [Set.mem_singleton_iff.mp hy,← e]
      exact hx _ (Finset.mem_image_of_mem _ hf)
    apply h
    intro q hq
    have hm : polynomialSlot (G := T) q ∈ vanishesOn S := by
      rintro _ ⟨z,hz,rfl⟩
      exact hq z hz
    have he : polynomialSlot (G := T) q ∈ vanishesOn {a x} := hl hm
    exact he (a x) (Set.mem_singleton _)


end GRHull
end
end SourceEquations

section SourceExpansion
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3 MvPolynomial
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}

abbrev Form (m : ℕ) := Weights m →ₗ[ℤ] ℤ
def Expansion (m : ℕ) (p : Equation V) :=
  ∃ (I : Type) (_ : Fintype I) (A : I → Form m),
    ∀ b : Frame m V, ∃ c : I → ℂ, ∀ w : Weights m,
      test p (tor b w) = ∑ i, c i * (2 : ℂ)^(A i w)

lemma diagonal_eval (b : Frame m V) (w : Weights m) (l : Dual ℂ (End ℂ V)) :
    l (diag b w) = ∑ i, l ((b.coord i).smulRight (b i)) * (2:ℂ)^(-w i) := by
  have e : diag b w = ∑ i, ((2:ℂ)^(-w i)) • (b.coord i).smulRight (b i) := by
    apply b.ext
    intro i
    rw [diag_basis,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [Basis.coord_apply]
    · intro j _ hj
      simp [Basis.coord_apply,hj]
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma expand_slot (m : ℕ) (j : Fin 1 × Bool × Dual ℂ (End ℂ V)) :
    Expansion m (V := V) (X j) := by
  obtain ⟨j,r,l⟩ := j
  cases r
  · refine ⟨Fin m,inferInstance,fun i => LinearMap.proj i,fun b =>
      ⟨fun i => l ((b.coord i).smulRight (b i)),fun w => ?_⟩⟩
    unfold test tupleEval
    rw [eval_X]
    change l (diag b (-w)) = _
    simp only [diagonal_eval,Pi.neg_apply,neg_neg,LinearMap.proj_apply]
  · refine ⟨Fin m,inferInstance,fun i => -LinearMap.proj i,fun b =>
      ⟨fun i => l ((b.coord i).smulRight (b i)),fun w => ?_⟩⟩
    unfold test tupleEval
    rw [eval_X]
    exact diagonal_eval b w l

lemma expand (m : ℕ) (p : Equation V) : Expansion m p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit,inferInstance,fun _ => 0,fun _ => ⟨fun _ => a,fun w => ?_⟩⟩
    simp [test,tupleEval]
  | add p q hp hq =>
    obtain ⟨I,_,A,ha⟩ := hp
    obtain ⟨J,_,B,hb⟩ := hq
    refine ⟨I ⊕ J,inferInstance,Sum.elim A B,fun b => ?_⟩
    obtain ⟨u,hu⟩ := ha b
    obtain ⟨v,hv⟩ := hb b
    refine ⟨Sum.elim u v,fun w => ?_⟩
    rw [Fintype.sum_sum_type,show test (p+q) (tor b w) = test p (tor b w) + test q (tor b w)
      from map_add (eval _) _ _,hu,hv]
    rfl
  | mul_X p j hp =>
    obtain ⟨I,_,A,ha⟩ := hp
    obtain ⟨J,_,B,hb⟩ := expand_slot m j
    refine ⟨I × J,inferInstance,fun i => A i.1 + B i.2,fun b => ?_⟩
    obtain ⟨u,hu⟩ := ha b
    obtain ⟨v,hv⟩ := hb b
    refine ⟨fun i => u i.1 * v i.2,fun w => ?_⟩
    rw [Fintype.sum_prod_type,show test (p*X j) (tor b w) = test p (tor b w) * test (X j) (tor b w)
      from map_mul (eval _) _ _,hu,hv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [LinearMap.add_apply,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)]
    ring


end GRHull
end
end SourceExpansion

section SourcePatterns
open Module GRPoint
noncomputable section
namespace GRHull

lemma moment {I : Type} (s : Finset I) (x y c : I → ℂ)
    (h : ∀ n : ℕ, ∑ i ∈ s, c i * (x i)^n = 0)
    (e : ∀ i j, x i = x j → y i = y j) :
    ∑ i ∈ s, c i * y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing y c with
  | empty => simp
  | @insert a s ha ih =>
    let d := fun i => c i * (x i - x a)
    let z := fun i => (y i - y a) / (x i - x a)
    have hm (n : ℕ) : ∑ i ∈ s, d i * x i ^ n = 0 := by
      have eq : ∑ i ∈ insert a s, d i * x i ^ n =
          (∑ i ∈ insert a s, c i * x i ^ (n+1)) -
            (∑ i ∈ insert a s, c i * x i ^ n) * x a := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      rw [h,h,zero_mul,sub_zero,Finset.sum_insert ha] at eq
      simpa [d] using eq
    have hz := ih z d hm (fun i j hx => by simp only [z,e i j hx,hx])
    have hd (i) : d i * z i = c i * y i - c i * y a := by
      by_cases hx : x i = x a
      · simp [d,z,hx,e i a hx]
      unfold d z
      have hh := sub_ne_zero.mpr hx
      field_simp
    have ht : ∑ i ∈ insert a s, d i * z i = 0 := by
      rw [Finset.sum_insert ha,hz]
      simp [d]
    simp only [hd,Finset.sum_sub_distrib,← Finset.sum_mul] at ht
    have hc : ∑ i ∈ insert a s, c i = 0 := by simpa using h 0
    rwa [hc,zero_mul,sub_zero] at ht

lemma dyadic_inj : Function.Injective (fun z : ℤ => (2:ℂ)^z) := by
  intro a b e
  have he := congrArg norm e
  simp only [norm_zpow] at he
  exact (show StrictMono (fun z : ℤ => ‖(2:ℂ)‖^z) from
    fun _ _ h => zpow_lt_zpow_right₀ (by norm_num) h).injective he

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
abbrev Lattice (m : ℕ) := Submodule ℤ (Weights m)

def sufficient (p : Equation V) (L : Lattice m) (b : Frame m V) :=
  ∀ w ∈ L, test p (tor b w) = 0

theorem finite_patterns (m : ℕ) (p : Equation V) :
    ∃ S : Set (Lattice m), S.Finite ∧ ∀ (b : Frame m V) (w : Weights m),
      (∀ n : ℕ, test p (tor b w ^ n) = 0) →
      ∃ L ∈ S, w ∈ L ∧ sufficient p L b := by
  classical
  obtain ⟨I,hi,A,hA⟩ := expand m p
  let L := fun R : Set (I × I) => ⨅ r ∈ R, LinearMap.ker (A r.1 - A r.2)
  refine ⟨Set.range L, Set.finite_range _,fun b w h => ?_⟩
  let R : Set (I × I) := {r | A r.1 w = A r.2 w}
  refine ⟨L R,⟨R,rfl⟩,?_,?_⟩
  · simp only [L,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact fun _ h => h
  intro v hv
  obtain ⟨c,hc⟩ := hA b
  rw [hc]
  apply moment _ (fun i => (2:ℂ)^(A i w))
  · intro n
    have hn := h n
    rw [← tor_pow,hc] at hn
    simp only [map_nsmul] at hn
    simpa only [nsmul_eq_mul,mul_comm (n:ℤ),zpow_mul,zpow_natCast] using hn
  · intro i j he
    have hr : (i,j) ∈ R := dyadic_inj he
    simp only [L,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at hv
    exact congrArg (fun z : ℤ => (2:ℂ)^z) (hv (i,j) hr)


end GRHull
end
end SourcePatterns

section SourceLattices
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {G J U : Subgroup (End ℂ V)ˣ}

lemma simultaneous (m : ℕ) (s : Finset (Equation V)) :
    ∃ S : Set (Lattice m), S.Finite ∧ ∀ (b : Frame m V) (w : Weights m),
      (∀ p ∈ s, ∀ n : ℕ, test p (tor b w ^ n) = 0) →
      ∃ L ∈ S, w ∈ L ∧ ∀ p ∈ s, sufficient p L b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{⊤},Set.finite_singleton _,fun b w _ =>
      ⟨⊤,rfl,Submodule.mem_top,by simp⟩⟩
  | @insert a s _ ih =>
    obtain ⟨P,hp,hP⟩ := finite_patterns m a
    obtain ⟨Q,hq,hQ⟩ := ih
    refine ⟨Set.image2 (· ⊓ ·) P Q, Set.Finite.image2 _ hp hq, fun b w h => ?_⟩
    obtain ⟨L,hl,hw,he⟩ := hP b w (h _ (Finset.mem_insert_self _ _))
    obtain ⟨M,hm,hv,hf⟩ := hQ b w (fun p hp => h p (Finset.mem_insert_of_mem hp))
    refine ⟨L ⊓ M,⟨L,hl,M,hm,rfl⟩,⟨hw,hv⟩,?_⟩
    intro p h v hV
    rcases Finset.mem_insert.mp h with rfl | h
    · exact he v hV.1
    · exact hf _ h v hV.2

variable [FiniteDimensional ℂ V]

theorem lattices (m : ℕ) (hc : UnitClosed J) :
    ∃ S : Set (Lattice m), S.Finite ∧ ∀ (b : Frame m V) (w : Weights m), tor b w ∈ J →
      ∃ L ∈ S, w ∈ L ∧ ∀ v ∈ L, tor b v ∈ J := by
  obtain ⟨s,hs⟩ := finite_equations hc
  obtain ⟨S,hS,h⟩ := simultaneous m s
  refine ⟨S,hS,fun b w hw => ?_⟩
  obtain ⟨L,hl,e,hp⟩ := h b w fun p h n => (hs _).mp (J.pow_mem hw n) p h
  exact ⟨L,hl,e,fun v hv => (hs _).mpr fun p h => hp p h v hv⟩

def edges (U : Subgroup (End ℂ V)ˣ) (b : Frame m V) : Set (Fin m × Fin m) :=
  {e | ∃ u ∈ U, b.coord e.1 ((u.val - 1) (b e.2)) ≠ 0}

omit [FiniteDimensional ℂ V] in
lemma contract_iff (b : Frame m V) (w : Weights m) (d : ℤ) :
    contracts U b w d ↔ ∀ e ∈ edges U b, w e.2 + d ≤ w e.1 := by
  constructor
  · rintro h e ⟨u,hu,he⟩
    exact h u hu _ _ he
  · intro h u hu i j hij
    exact h (i,j) ⟨u,hu,hij⟩

def OptimalLaw : Prop := by
  classical
  exact ∀ (m : ℕ) (L : Submodule ℤ (Fin m → ℤ)) (E : Set (Fin m × Fin m)),
    let ok := fun (w : Fin m → ℤ) (d : ℤ) =>
      0 < d ∧ w ∈ L ∧ ∀ e ∈ E, w e.2 + d ≤ w e.1
    let energy := fun w : Fin m → ℤ => ∑ i, (w i)^2
    (∃ w d, ok w d) →
    ∃ w d, ok w d ∧ ∀ v k, ok v k → energy w * k^2 ≤ energy v * d^2

def initial (G J : Subgroup (End ℂ V)ˣ) (m : ℕ) :=
  ∀ U : Subgroup (End ℂ V)ˣ, U ≤ G → U ≠ ⊥ → unipotentPart U →
    ∃ (b : Frame m V) (w : Weights m), tor b w ∈ J ∧ contracts U b w 1


end GRHull
end
end SourceLattices

section SourceMinima
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {G J U : Subgroup (End ℂ V)ˣ}

abbrev Pattern (m : ℕ) := Lattice m × Set (Fin m × Fin m)
def feasible (P : Pattern m) (w : Weights m) (d : ℤ) :=
  0 < d ∧ w ∈ P.1 ∧ ∀ e ∈ P.2, w e.2 + d ≤ w e.1

def usable (U J : Subgroup (End ℂ V)ˣ) (S : Set (Lattice m)) : Set (Pattern m) :=
  {P | P.1 ∈ S ∧ (∃ b : Frame m V, P.2 = edges U b ∧ ∀ v ∈ P.1, tor b v ∈ J) ∧
      ∃ w d, feasible P w d}

def rate (w : Weights m) (d : ℤ) : ℚ := (energy w : ℚ) / (d:ℚ)^2

lemma rate_le {w v : Weights m} {d k : ℤ} (hd : 0 < d) (hk : 0 < k) :
    rate w d ≤ rate v k ↔ energy w * k^2 ≤ energy v * d^2 := by
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

lemma choose_min (law : OptimalLaw) (S : Set (Lattice m)) (hs : S.Finite)
    (h : (usable U J S).Nonempty) :
    ∃ P ∈ usable U J S, ∃ w d, feasible P w d ∧
      ∀ Q ∈ usable U J S, ∀ v k, feasible Q v k → rate w d ≤ rate v k := by
  classical
  have hf : (usable U J S).Finite :=
    (hs.prod (Set.finite_univ (α := Set (Fin m × Fin m)))).subset
      (fun _ hp => ⟨hp.1,Set.mem_univ _⟩)
  have best (P : usable U J S) : ∃ w d, feasible P.val w d ∧
      ∀ v k, feasible P.val v k → rate w d ≤ rate v k := by
    obtain ⟨w,d,hw,e⟩ := law m P.val.1 P.val.2 P.property.2.2
    exact ⟨w,d,hw,fun v k hv => (rate_le hw.1 hv.1).mpr (e v k hv)⟩
  choose w d hb hm using best
  let _ := hf.to_subtype
  let f := fun p => rate (w p) (d p)
  obtain ⟨p,_,hp⟩ := Set.exists_min_image Set.univ f Set.finite_univ
    ⟨⟨h.choose,h.choose_spec⟩,Set.mem_univ _⟩
  exact ⟨p.val,p.property,w p,d p,hb p,fun Q hQ v k hV =>
    (hp ⟨Q,hQ⟩ (Set.mem_univ _)).trans (hm ⟨Q,hQ⟩ v k hV)⟩

variable [FiniteDimensional ℂ V]
theorem minima (law : OptimalLaw) (hc : UnitClosed J) (hi : initial G J m) : Minima G J m := by
  intro U hu hn hp
  obtain ⟨S,hs,hS⟩ := lattices m hc
  have good (b : Frame m V) (w : Weights m) (d : ℤ) (hd : 0 < d) (hw : tor b w ∈ J)
      (h : contracts U b w d) : ∃ P ∈ usable U J S, feasible P w d := by
    obtain ⟨L,hL,hl,hv⟩ := hS b w hw
    have he : feasible (L,edges U b) w d := ⟨hd,hl,(contract_iff _ _ _).mp h⟩
    exact ⟨_,⟨hL,⟨b,rfl,hv⟩,w,d,he⟩,he⟩
  obtain ⟨b,w,hw,h⟩ := hi U hu hn hp
  obtain ⟨P,hp,_⟩ := good b w 1 (by decide) hw h
  obtain ⟨Q,hQ,v,d,hv,hm⟩ := choose_min law S hs (U := U) (J := J) ⟨P,hp⟩
  obtain ⟨c,he,ht⟩ := hQ.2.1
  refine ⟨c,v,d,hv.1,(contract_iff _ _ _).mpr ?_,⟨⟨_,ht v hv.2.1⟩,tor_scale _ _⟩,?_⟩
  · rw [← he]; exact hv.2.2
  · rintro a z k hk hz ⟨g,hg⟩
    have ht : tor a z ∈ J := (scale_iff.mp hg).symm ▸ g.property
    obtain ⟨R,hr,hR⟩ := good a z k hk ht hz
    exact (rate_le hv.1 hk).mp (hm R hr z k hR)

theorem reduce_parabolic (law : OptimalLaw) (hc : UnitClosed J) (sub : J ≤ G)
    (ha : Common G J m) (hi : initial G J m) : ParabolicLaw G J :=
  parabolic sub ha (minima law hc hi)


end GRHull
end
end SourceMinima
