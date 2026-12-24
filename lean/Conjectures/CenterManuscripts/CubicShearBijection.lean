import Mathlib
open MvPolynomial
private abbrev Term3 := ℤ × ℕ × ℕ
private abbrev P3 := MvPolynomial (Fin 2) ℤ
private noncomputable def mon3 (t : Term3) : P3 :=
  C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2
private def homogeneousV (l : List Term3) (x y z : ℚ) :=
  ((l.filter (fun t => t.2.1+t.2.2 ≤ 3)).map (fun t =>
    (t.1 : ℚ)*x^t.2.1*y^t.2.2*z^(3-(t.2.1+t.2.2)))).sum

private lemma cutoff (l : List Term3) :
    (∑ i ∈ Finset.range 4, homogeneousComponent i (l.map mon3).sum) =
      ((l.filter (fun t => t.2.1+t.2.2 ≤ 3)).map mon3).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have hm : (mon3 t).IsHomogeneous (t.2.1+t.2.2) :=
      (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
    rw [List.map_cons,List.sum_cons]
    simp only [map_add, Finset.sum_add_distrib, ih, homogeneousComponent_of_mem hm]
    by_cases h : t.2.1+t.2.2 ≤ 3
    · have hh : t.2.1+t.2.2 < 4 := by omega
      simp [h,hh,List.filter]
    · have hh : ¬t.2.1+t.2.2 < 4 := by omega
      simp [h,hh,List.filter]

private lemma hv_aff (l : List Term3) (h : (l.map mon3).sum.totalDegree = 3) (x y : ℚ) :
    homogeneousV l x y 1 = aeval ![x,y] (l.map mon3).sum := by
  have ht := sum_homogeneousComponent (l.map mon3).sum
  rw [h, show 3+1=4 from rfl,cutoff] at ht
  rw [← ht]
  unfold homogeneousV
  generalize l.filter _ = ts
  clear h ht
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,map_add,ih]; simp [mon3]

private lemma hv_dir (l : List Term3) (x y : ℚ) :
    homogeneousV l x y 0 = ((l.filter (fun t => t.2.1+t.2.2 == 3)).map
       (fun t => (t.1 : ℚ)*x^t.2.1*y^t.2.2)).sum := by
  unfold homogeneousV
  induction l with
  | nil => simp
  | cons t l ih =>
    rcases lt_trichotomy (t.2.1+t.2.2) 3 with h|h|h
    · have hz : 3-(t.2.1+t.2.2) ≠ 0 := by omega
      simp [List.filter,h.le,beq_eq_false_iff_ne.mpr h.ne,zero_pow hz,ih]
    · simp [List.filter,h,ih]
    · simp [List.filter,not_le.mpr h,beq_eq_false_iff_ne.mpr h.ne',ih]

private lemma hv_scale (l : List Term3) (x y z r : ℚ) :
    homogeneousV l (x*r) (y*r) (z*r) = homogeneousV l x y z * r^3 := by
  unfold homogeneousV
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases h : t.2.1+t.2.2 ≤ 3
    · have he : r^t.2.1*r^t.2.2*r^(3-(t.2.1+t.2.2)) = r^3 := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le h]
      simp only [List.filter_cons,decide_eq_true h,↓reduceIte,List.map_cons,List.sum_cons,
        ih,add_mul]
      congr 1
      simp only [mul_pow]
      linear_combination ((t.1 : ℚ)*x^t.2.1*y^t.2.2*z^(3-(t.2.1+t.2.2))) * he
    · simp [List.filter,h,ih]

private noncomputable def shear3 (l : List Term3) (m : ℤ) : P3 :=
  let h := 1 - C m * (X 0 : P3) - C (m^2) * X 1
  ((l.filter (fun t => t.2.1+t.2.2 ≤ 3)).map (fun t =>
      mon3 t * h^(3-(t.2.1+t.2.2)))).sum

private lemma hv_shear (l : List Term3) (m : ℤ) (x y : ℚ) :
    aeval ![x,y] (shear3 l m) = homogeneousV l x y (1-m*x-(m:ℚ)^2*y) := by
  unfold shear3 homogeneousV
  generalize l.filter _ = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,map_add,ih]
    simp [mon3]

private abbrev Chart3 := (ℚ × ℚ) ⊕ Option ℚ
private def xc : Chart3 → ℚ
  | .inl p => p.1
  | .inr none => 0
  | .inr (some _) => 1
private def yc : Chart3 → ℚ
  | .inl p => p.2
  | .inr none => 1
  | .inr (some t) => t
private def zc : Chart3 → ℚ
  | .inl _ => 1
  | .inr _ => 0

private lemma reps_unique (p q : Chart3) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : xc p * a = xc q * b) (hy : yc p * a = yc q * b)
    (hz : zc p * a = zc q * b) : p = q := by
  rcases p with ⟨x,y⟩|(_|t) <;> rcases q with ⟨u,v⟩|(_|s) <;>
    simp [xc,yc,zc] at hx hy hz ⊢ <;> grind

private lemma reps_cover (x y z : ℚ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ (p : Chart3) (r : ℚ), r ≠ 0 ∧ xc p*r = x ∧ yc p*r = y ∧ zc p*r = z := by
  by_cases hz : z = 0
  · by_cases hx : x = 0
    · have hy : y ≠ 0 := by tauto
      exact ⟨.inr none,y,hy,by simp [xc,hx],by simp [yc],by simp [zc,hz]⟩
    · exact ⟨.inr (some (y/x)),x,hx,by simp [xc],div_mul_cancel₀ y hx,by simp [zc,hz]⟩
  · exact ⟨.inl (x/z,y/z),z,hz,div_mul_cancel₀ x hz,div_mul_cancel₀ y hz,one_mul _⟩

private lemma chart_bij (l : List Term3) (m : ℚ) (P : Type)
    (j : P → Chart3) (hj : Function.Injective j)
    (hp : ∀ p, homogeneousV l (xc (j p)) (yc (j p)) (zc (j p)) = 0)
    (hs : ∀ q : Chart3, homogeneousV l (xc q) (yc q) (zc q) = 0 → ∃ p, j p = q)
    (hd : ∀ p, zc (j p)+m*xc (j p)+m^2*yc (j p) ≠ 0) :
    Nonempty ({u : ℚ × ℚ | homogeneousV l u.1 u.2 (1-m*u.1-m^2*u.2) = 0} ≃ P) := by
  let r := fun p => (zc (j p)+m*xc (j p)+m^2*yc (j p))⁻¹
  have hr (p) : r p ≠ 0 := inv_ne_zero (hd p)
  have he (p) : 1-m*(xc (j p)*r p)-m^2*(yc (j p)*r p) = zc (j p)*r p := by
    have h : (zc (j p)+m*xc (j p)+m^2*yc (j p))*r p = 1 := mul_inv_cancel₀ (hd p)
    linear_combination -h
  let f : P → {u : ℚ × ℚ | homogeneousV l u.1 u.2 (1-m*u.1-m^2*u.2) = 0} := fun p =>
    ⟨(xc (j p)*r p,yc (j p)*r p), by
      change homogeneousV l (xc (j p)*r p) (yc (j p)*r p) (1-m*(xc (j p)*r p)-m^2*(yc (j p)*r p)) = 0
      rw [he, hv_scale,hp,zero_mul]⟩
  suffices Function.Bijective f from ⟨(Equiv.ofBijective f this).symm⟩
  constructor
  · intro p q h
    have hx : xc (j p)*r p = xc (j q)*r q := congrArg Prod.fst (congrArg Subtype.val h)
    have hy : yc (j p)*r p = yc (j q)*r q := congrArg Prod.snd (congrArg Subtype.val h)
    apply hj
    apply reps_unique _ _ (hr p) (hr q) hx hy
    rw [← he,← he,hx,hy]
  · rintro ⟨⟨x,y⟩,h⟩
    let z := 1-m*x-m^2*y
    change homogeneousV l x y z = 0 at h
    have hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
      by_contra! h0
      simp [z,h0.1,h0.2.1] at h0
    obtain ⟨q,s,hne,hx,hy,hz⟩ := reps_cover x y z hn
    have hq : homogeneousV l (xc q) (yc q) (zc q) = 0 := by
      rw [← hx,← hy,← hz,hv_scale] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hne)
    obtain ⟨p,rfl⟩ := hs q hq
    have hh : (zc (j p)+m*xc (j p)+m^2*yc (j p))*s = 1 := by
      rw [add_mul,add_mul,mul_assoc,mul_assoc,hx,hy,hz]
      unfold z
      ring
    have heq : r p = s := inv_eq_of_mul_eq_one_right hh
    refine ⟨p, Subtype.ext ?_⟩
    change (xc (j p)*r p,yc (j p)*r p) = (x,y)
    rw [heq,hx,hy]

set_option maxHeartbeats 1200000 in
theorem Conjectures.CenterManuscripts.CubicShearBijection : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; let move := fun (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) => let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let safe := fun l (m : ℤ) => (∀ u ∈ Z l, 1 + (m : ℚ)*u.1 + (m : ℚ)^2*u.2 ≠ 0) ∧ (∀ t ∈ D l, (m : ℚ)*(if t.isSome then 1 else 0) + (m : ℚ)^2*t.getD 1 ≠ 0); ∀ (l w : List (ℤ × ℕ × ℕ)) (m : ℤ), (poly l).totalDegree = 3 → move l w m → safe l m → Nonempty (Z w ≃ (↥(Z l) ⊕ ↥(D l)))) := by

  classical
  intro poly Z absq high K par one bad C D move safe l w m deg hm hs
  have hz (x y : ℚ) : (x,y) ∈ Z l ↔ homogeneousV l x y 1 = 0 := by
    rw [hv_aff l deg]
    rfl
  have hd (t : Option ℚ) : t ∈ D l ↔ homogeneousV l (xc (.inr t)) (yc (.inr t)) 0 = 0 := by
    rw [hv_dir]
    cases t <;> rfl
  have hw : Z w = {u : ℚ × ℚ | homogeneousV l u.1 u.2 (1-m*u.1-(m:ℚ)^2*u.2) = 0} := by
    apply Set.ext
    intro u
    change aeval ![u.1,u.2] (poly w) = 0 ↔ _
    rw [show poly w = shear3 l m from hm,hv_shear]
    rfl
  rw [hw]
  let j : (↥(Z l) ⊕ ↥(D l)) → Chart3 := Sum.map Subtype.val Subtype.val
  apply chart_bij l m _ j
  · rintro (p|p) (q|q) <;> simp [j, Subtype.val_inj]
  · rintro (p|p)
    · exact (hz p.val.1 p.val.2).mp p.property
    · have := (hd p.val).mp p.property
      rcases p with ⟨_|t,h⟩ <;> exact this
  · rintro (p|p) h
    · exact ⟨.inl ⟨p, (hz _ _).mpr h⟩,rfl⟩
    · refine ⟨.inr ⟨p, (hd p).mpr ?_⟩,rfl⟩
      cases p <;> exact h
  · rintro (p|p)
    · exact hs.1 p.val p.property
    · rw [show zc (j (.inr p)) = 0 from rfl,zero_add]
      rcases p with ⟨_|t,h⟩
      · exact hs.2 none h
      · exact hs.2 (some t) h
