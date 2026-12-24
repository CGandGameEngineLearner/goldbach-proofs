import Mathlib
import Conjectures.CenterManuscripts.IntegralSplitPoleValues
import Conjectures.CenterManuscripts.FieldValidityTest

/- Descend the two conjugate poles by a certified quadratic extension.
   The coordinate change and sparse arithmetic are imported from IntegralSplitPoleValues.
   The inverse fractional ideal argument handles an arbitrary integral support ring. -/
namespace Twin
open FieldSysCommon Polynomial SplitPoleTable SplitCoordinates NumberField
open scoped nonZeroDivisors Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {l m : A} {a : K} {z : L} {q : P} {F : List P} {inv : Inv}

section Descent
omit [NumberField L]
abbrev Lattice (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

def hull (R : Subalgebra ℤ K) (e : K →+* L) (y : L) :=
  ∃ I : Lattice K, (∀ t ∈ I, t ∈ R) ∧ y ∈ Submodule.span (𝓞 L) (e '' (I : Set K))

variable {R : Subalgebra ℤ K} {e : K →+* L} {y v : L}

lemma hull.image (integers : ∀ t, IsIntegral ℤ t → t ∈ R) (e : K →+* L)
    {x : K} (hx : x ∈ R) : hull R e (e x) := by
  refine ⟨FractionalIdeal.spanSingleton _ x,?_,Submodule.subset_span
    ⟨x,FractionalIdeal.mem_spanSingleton_self _ _,rfl⟩⟩
  intro t ht
  obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp ht
  exact R.mul_mem (integers _ r.2) hx

lemma hull.add (hy : hull R e y) (hv : hull R e v) : hull R e (y+v) := by
  obtain ⟨I,hI,hy⟩ := hy
  obtain ⟨J,hJ,hv⟩ := hv
  refine ⟨I+J,?_,Submodule.add_mem _
    (Submodule.span_mono (Set.image_mono ?_) hy) (Submodule.span_mono (Set.image_mono ?_) hv)⟩
  · intro t ht
    obtain ⟨x,hx,w,hw,rfl⟩ := (FractionalIdeal.mem_add ..).mp ht
    exact R.add_mem (hI _ hx) (hJ _ hw)
  · intro x hx
    exact (FractionalIdeal.mem_add ..).mpr ⟨x,hx,0,J.zero_mem,add_zero _⟩
  intro x hx
  exact (FractionalIdeal.mem_add ..).mpr ⟨0,I.zero_mem,x,hx,zero_add _⟩

lemma hull.mul (hy : hull R e y) (hv : hull R e v) : hull R e (y*v) := by
  obtain ⟨I,hI,hy⟩ := hy
  obtain ⟨J,hJ,hv⟩ := hv
  refine ⟨I*J,fun t ht => FractionalIdeal.mul_induction_on (C := fun z => z ∈ R) ht
    (fun i hi j hj => R.mul_mem (hI _ hi) (hJ _ hj)) (fun _ _ => R.add_mem),?_⟩
  have h := Submodule.mul_mem_mul hy hv
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  exact ⟨i*j,FractionalIdeal.mul_mem_mul hi hj,map_mul e _ _⟩


lemma hull.integer (integers : ∀ t, IsIntegral ℤ t → t ∈ R) (e : K →+* L)
    (hy : IsIntegral ℤ y) : hull R e y := by
  refine ⟨1,?_,?_⟩
  · intro t ht
    obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ht
    exact integers _ r.2
  have h : (1 : L) ∈ Submodule.span (𝓞 L) (e '' (↑(1 : Lattice K) : Set K)) :=
    Submodule.subset_span ⟨1,FractionalIdeal.one_mem_one _,map_one _⟩
  have k := Submodule.smul_mem _ (⟨y,hy⟩ : 𝓞 L) h
  rw [← mul_one y]
  exact k

omit [NumberField K] in
lemma int_map (e : K →+* L) (x : K) : IsIntegral ℤ (e x) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff e.toIntAlgHom e.injective

/- Every expression lives in an extended fractional ideal I contained in R.
   The inverse ideal detects descent even when I is not principal. -/
lemma hull.reflect (integers : ∀ t, IsIntegral ℤ t → t ∈ R) {x : K}
    (hx : hull R e (e x)) : x ∈ R := by
  obtain ⟨I,hI,h⟩ := hx
  let J := I + 1
  have ne : J ≠ 0 := by
    have h1 : (1 : K) ∈ J :=
      (FractionalIdeal.mem_add ..).mpr ⟨0,I.zero_mem,1,FractionalIdeal.one_mem_one _,zero_add _⟩
    intro h0
    simp [h0] at h1
  have hJ : ∀ t ∈ J, t ∈ R := by
    intro t ht
    obtain ⟨i,hi,w,hw,rfl⟩ := (FractionalIdeal.mem_add ..).mp ht
    obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hw
    exact R.add_mem (hI _ hi) (integers _ r.2)
  have hmul (b : K) (hb : b ∈ J⁻¹) : IsIntegral ℤ (b*x) := by
    rw [← int_map e, map_mul]
    generalize e x = w at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i,hi,rfl⟩ := ht
      have hi' : i ∈ J := (FractionalIdeal.mem_add ..).mpr
        ⟨i,hi,0,FractionalIdeal.zero_mem _,add_zero _⟩
      obtain ⟨r,hr⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff ne).mp hb i hi')
      rw [← map_mul,int_map,← hr]
      exact r.2
    | zero => rw [mul_zero]; exact isIntegral_zero
    | add i j _ _ hi hj => rw [mul_add]; exact hi.add hj
    | smul t i _ hi =>
      rw [mul_smul_comm]
      exact IsIntegral.mul (show IsIntegral ℤ (t : L) from t.2) hi
  have h1 : (1 : K) ∈ J * J⁻¹ := by
    rw [mul_inv_cancel₀ ne]
    exact FractionalIdeal.one_mem_one _
  have aux : (1 : K)*x ∈ R := by
    refine FractionalIdeal.mul_induction_on (C := fun z => z*x ∈ R) h1 ?_ ?_
    · intro i hi b hb
      rw [mul_assoc]
      exact R.mul_mem (hJ _ hi) (integers _ (hmul b hb))
    · intro i j h k
      rw [add_mul]
      exact R.add_mem h k
  rwa [one_mul] at aux

theorem adjoin_reflect (S : Set K) (e : K →+* L) (x : K) :
    e x ∈ Algebra.adjoin ℤ (e '' S ∪ {z : L | IsIntegral ℤ z}) ↔
      x ∈ Algebra.adjoin ℤ (S ∪ {z : K | IsIntegral ℤ z}) := by
  let A := Algebra.adjoin ℤ (S ∪ {z : K | IsIntegral ℤ z})
  let B := Algebra.adjoin ℤ (e '' S ∪ {z : L | IsIntegral ℤ z})
  have ints : ∀ t, IsIntegral ℤ t → t ∈ A := fun _ ht => Algebra.subset_adjoin (Or.inr ht)
  constructor
  · intro h
    apply hull.reflect (e := e) ints
    refine Algebra.adjoin_induction (p := fun y _ => hull A e y) ?_ ?_
      (fun _ _ _ _ => hull.add) (fun _ _ _ _ => hull.mul) h
    · rintro y (⟨t,ht,rfl⟩|hy)
      · exact hull.image ints e (Algebra.subset_adjoin (Or.inl ht))
      · exact hull.integer ints e hy
    · exact fun n => hull.integer ints e (isIntegral_algebraMap)
  intro h
  refine Algebra.adjoin_induction (p := fun t _ => e t ∈ B) ?_ ?_ ?_ ?_ h
  · rintro t (ht|ht)
    · exact Algebra.subset_adjoin (Or.inl ⟨t,ht,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ((int_map e t).mpr ht))
  · intro n
    exact Algebra.subset_adjoin (Or.inr ((int_map e _).mpr isIntegral_algebraMap))
  · intro i j _ _ hi hj
    rw [map_add]; exact B.add_mem hi hj
  · intro i j _ _ hi hj
    rw [map_mul]; exact B.mul_mem hi hj
end Descent

section Transport
variable (a)
lemma map_val (e : K →+* L) (x : A) : e (val a x) = val (e a) x := by
  induction x with
  | nil => simp
  | cons t l ih => simp [val_cons,ih]

lemma map_read {M : Type} [Field M] [CharZero M] (e : K →+* M) (x : U) :
    (read a x).map e = (x.map fun t => C (aeval (e a) (pol t.1)) * X^t.2).sum := by
  induction x with
  | nil => simp
  | cons t p ih =>
    have hv : e (val a t.1) = aeval (e a) (pol t.1) := by
      let b : K →ₐ[ℚ] M := e.toRatAlgHom
      change b (aeval a _) = aeval (b a) _
      rw [aeval_algHom]
      rfl
    rw [cons_read, Polynomial.map_add, ih, Polynomial.map_mul, Polynomial.map_C, hv,
      Polynomial.map_pow, Polynomial.map_X,List.map_cons,List.sum_cons]

lemma map_line (e : K →+* L) (x : P) :
    (line a x).map e = line (e a) x := map_read a e _

lemma map_eval (e : K →+* L) (p : P) (x : K) :
    e (eval x (line a p)) = eval (e x) (line (e a) p) := by
  rw [← map_line,eval_map,eval₂_at_apply]


end Transport

def substA (b v : A) := v.foldr (fun t r => addA [t] (mulA r b)) []
def rise (b : A) (p : P) : P := p.map fun t => (substA b t.1,t.2)
def liftList (b : A) (s : B) : B := s.map (substA b)

lemma subst_eval (z : L) (b v : A) : val z (substA b v) = val (val z b) v := by
  induction v with
  | nil => simp [substA]
  | cons t u ih =>
    change val z (addA [t] (mulA (substA b u) b)) = _
    simp [val_cons,val_addA,val_mulA,ih]


section Maps
variable {b : A} {e : K →+* L} (hb : val z b = e a)

include hb in
theorem val_up (x : A) : val z (substA b x) = e (val a x) := by
  rw [subst_eval,hb,map_val]

include hb in
lemma line_up (p : P) : line z (rise b p) = (line a p).map e := by
  rw [map_line]
  induction p with
  | nil => rfl
  | cons t p ih =>
    change read z ((mulA (substA b t.1) (powA [] t.2.2),t.2.1) :: univar (rise b p)) =
      read (e a) ((mulA t.1 (powA [] t.2.2),t.2.1) :: univar p)
    unfold line at ih
    rw [cons_read,cons_read,ih,val_mulA,val_mulA,val_up hb,map_val]
    simp [val_powA]

include hb in
lemma list_up (s : B) : (liftList b s).map (val z) = (s.map (val a)).map e := by
  simp only [liftList,List.map_map,Function.comp_def,val_up hb]

include hb in
lemma ring_up (s : B) (x : K) : e x ∈ ringAt z (liftList b s) ↔ x ∈ ringAt a s := by
  classical
  unfold ringAt
  rw [list_up hb]
  convert adjoin_reflect (↑(s.map (val a)).toFinset) e x using 4
  ext t
  simp

lemma carry {i : AlgebraicClosure L →+* AlgebraicClosure K}
    (h : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x) (hb : val z b = e a)
    (p : P) : (uni z (rise b p)).map i = uni a p := by
  have eq : (i.comp (algebraMap L (AlgebraicClosure L))).comp e = algebraMap K _ :=
    RingHom.ext h
  change ((line z (rise b p)).map _).map _ = (line a p).map _
  rw [line_up hb,Polynomial.map_map,Polynomial.map_map,eq]

end Maps

section Orbit
abbrev Cl (K : Type) [Field K] := AlgebraicClosure K
abbrev Action (K : Type) [Field K] := Cl K ≃ₐ[K] Cl K

lemma permutes (g : Action K) {x : Cl K} (hx : some x ∈ poles a q F) :
    some (g x) ∈ poles a q F := by
  have k (p : P) : (uni a p).map g.toRingEquiv.toRingHom = uni a p := by
    unfold uni
    rw [Polynomial.map_map,show g.toRingEquiv.toRingHom.comp (algebraMap K (Cl K)) =
      algebraMap K _ from RingHom.ext g.commutes]
  have h (p : P) : rootMultiplicity (g x) (uni a p) = rootMultiplicity x (uni a p) := by
    conv => rhs; rw [eq_rootMultiplicity_map g.toRingEquiv.toRingHom.injective x,k]
    rfl
  obtain ⟨p,hp,hz,ht⟩ := hx
  exact ⟨p,hp,hz,show rootMultiplicity (g x) (uni a p) < rootMultiplicity (g x) (uni a q)
    by rw [h,h]; exact ht⟩

def pair (a : K) (q : P) (F : List P) (r s : Cl K) :=
  r ≠ s ∧ some r ∈ poles a q F ∧ some s ∈ poles a q F ∧
    ∀ t ∈ poles a q F, t = some r ∨ t = some s

lemma pair_exists (hn : uni a q ≠ 0) (hf : few a q F) (hs : ¬ rational a q F) :
    ∃ (g : Action K) (r : Cl K), pair a q F r (g r) := by
  classical
  unfold rational at hs
  push Not at hs
  obtain ⟨r,hr,hr'⟩ := hs
  have hm : ¬ ∀ g : Action K, g r = r := by
    intro h
    obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).mpr h
    exact hr' x hx
  push Not at hm
  obtain ⟨g,hg⟩ := hm
  have hk := permutes g hr
  refine ⟨g,r,Ne.symm hg,hr,hk,?_⟩
  intro t ht
  by_contra! h
  exact hf ⟨hn,(Set.two_lt_ncard_iff (finite_poles hn F)).mpr
    ⟨t,_,_,ht,hr,hk,h.1,h.2,fun e => hg (Option.some.inj e.symm)⟩⟩

variable {r s : Cl K}
lemma exchange (hp : pair a q F r s) (g : Action K) :
    g r = r ∧ g s = s ∨ g r = s ∧ g s = r := by
  have h := hp.2.2.2 _ (permutes g hp.2.1)
  have k := hp.2.2.2 _ (permutes g hp.2.2.1)
  simp only [Option.some.injEq] at h k
  have hne := g.injective.ne hp.1
  grind

noncomputable def room (r s : Cl K) := IntermediateField.adjoin K ({r,s} : Set (Cl K))

omit [NumberField K] in
lemma room_rules (g : Action K) (hr : g r = s) (hs : g s = r)
    {x : Cl K} (hx : x ∈ room r s) :
    g x ∈ room r s ∧ g (g x) = x ∧
    ∀ f : Action K, (f r = r ∧ f s = s → f x = x) ∧ (f r = s ∧ f s = r → f x = g x) := by
  have rr : r ∈ room r s := IntermediateField.subset_adjoin _ _ (by simp)
  have ss : s ∈ room r s := IntermediateField.subset_adjoin _ _ (by simp)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [hr]; exact ss, by rw [hr,hs],fun f => ⟨And.left,fun e => e.1.trans hr.symm⟩⟩
    · exact ⟨by rw [hs]; exact rr, by rw [hs,hr],fun f => ⟨And.right,fun e => e.2.trans hs.symm⟩⟩
  | algebraMap x =>
    simp only [AlgEquiv.commutes]
    exact ⟨(room r s).algebraMap_mem x,trivial,fun _ => ⟨fun _ => trivial,fun _ => trivial⟩⟩
  | add x y _ _ i j =>
    simp only [map_add,i.2.1,j.2.1]
    exact ⟨(room r s).add_mem i.1 j.1,trivial,fun f =>
      ⟨fun h => congrArg₂ (·+·) ((i.2.2 f).1 h) ((j.2.2 f).1 h),
       fun h => congrArg₂ (·+·) ((i.2.2 f).2 h) ((j.2.2 f).2 h)⟩⟩
  | mul x y _ _ i j =>
    simp only [map_mul,i.2.1,j.2.1]
    exact ⟨(room r s).mul_mem i.1 j.1,trivial,fun f =>
      ⟨fun h => congrArg₂ (·*·) ((i.2.2 f).1 h) ((j.2.2 f).1 h),
       fun h => congrArg₂ (·*·) ((i.2.2 f).2 h) ((j.2.2 f).2 h)⟩⟩
  | inv x _ i =>
    simp only [map_inv₀,i.2.1]
    exact ⟨(room r s).inv_mem i.1,trivial,fun f =>
      ⟨fun h => congrArg Inv.inv ((i.2.2 f).1 h),fun h => congrArg Inv.inv ((i.2.2 f).2 h)⟩⟩

def quadratic {L : Type} [Field L] [CharZero L] (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  (∀ x, σ (e x) = e x) ∧ (∀ t, σ (σ t) = t) ∧
    ∀ t, σ t = t → ∃ x, e x = t

lemma restriction (hp : pair a q F r s) (g : Action K) (hr : g r = s) :
    ∃ σ : (room r s) ≃ₐ[ℚ] (room r s), quadratic (algebraMap K (room r s)) σ ∧
      ∀ x, (σ x : Cl K) = g x := by
  have hs : g s = r := ((exchange hp g).resolve_left (fun h => hp.1 (h.1.symm.trans hr))).2
  let E := room r s
  let u := (g.toAlgHom.comp E.val).codRestrict E.toSubalgebra
    (fun y => (room_rules g hr hs y.2).1)
  have h : Function.Involutive u := fun y => Subtype.ext (room_rules g hr hs y.2).2.1
  let σ := (AlgEquiv.ofBijective u h.bijective).toRingEquiv
  let f := AlgEquiv.ofBijective σ.toRingHom.toRatAlgHom σ.bijective
  refine ⟨f,⟨fun x => Subtype.ext (g.commutes x),h,?_⟩,fun x => rfl⟩
  intro t ht
  have he : g t = t := congrArg Subtype.val ht
  have he' : ∀ k : Action K, k t = t := by
    intro k
    have w := (room_rules g hr hs t.2).2.2 k
    exact (exchange hp k).elim w.1 (fun c => (w.2 c).trans he)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) t.val).mpr he'
  exact ⟨x,Subtype.ext hx⟩


lemma transferred {i : Cl L →+* Cl K} {e : K →+* L} {b : A}
    (hi : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x)
    (hb : val z b = e a)
    (t : Option (Cl L)) (ht : t ∈ poles z (rise b q) (F.map (rise b))) :
    t.map i ∈ poles a q F := by
  obtain ⟨p,hp,hz,h⟩ := ht
  obtain ⟨p,hpF,rfl⟩ := List.mem_map.mp hp
  refine ⟨p,hpF,?_,?_⟩
  · rw [← carry hi hb p]
    exact (Polynomial.map_ne_zero_iff i.injective).mpr hz
  rw [← carry hi hb p,← carry hi hb q]
  cases t with
  | none => simpa only [Option.map_none,natDegree_map] using h
  | some t =>
    simpa only [Option.map_some,← eq_rootMultiplicity_map i.injective] using h

lemma hit {e : K →+* L} {j : L →+* Cl K} {b : A}
    (hj : ∀ x, j (e x) = algebraMap K _ x) (hb : val z b = e a) (hn : uni a q ≠ 0)
    {x : L} (hx : some (j x) ∈ poles a q F) : eval x (line z (rise b q)) = 0 := by
  have h := root_at hn hx
  apply j.injective
  rw [map_zero,line_up hb,← eval₂_at_apply,← eval_map,Polynomial.map_map,
    show j.comp e = algebraMap K _ from RingHom.ext hj]
  exact h

lemma orbitChart {i : Cl L →+* Cl K} {e : K →+* L} {b : A}
    (hi : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x)
    (hb : val z b = e a) (hn : uni a q ≠ 0)
    {x y : L} (hp : pair a q F (i (algebraMap L _ x)) (i (algebraMap L _ y))) :
    chart z (rise b q) (F.map (rise b)) true x (x-y) 1 := by
  let j := i.comp (algebraMap L (Cl L))
  have ne : x ≠ y := mt (congrArg j) hp.1
  have hx := hit (j := j) hi hb hn hp.2.1
  have hy := hit (j := j) hi hb hn hp.2.2.1
  refine ⟨by simp [allowed,sub_ne_zero.mpr ne,hx,hy],?_,?_⟩
  · intro _ he
    simpa using hp.2.2.2 _ (transferred hi hb _ he)
  intro t ht
  simpa [i.injective.eq_iff] using hp.2.2.2 _ (transferred hi hb _ ht)

end Orbit

noncomputable def clLift (E M : Type) [Field E] [Field M] [Algebra E M] [IsAlgClosed M] :
    Cl E →ₐ[E] M := IsAlgClosed.lift

lemma realize (hn : uni a q ≠ 0) (hf : few a q F) (hs : ¬ rational a q F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L) (x : L),
      quadratic e σ ∧ x ≠ σ x ∧ ∀ (z : L) (b : A), val z b = e a →
      chart z (rise b q) (F.map (rise b)) true x (x-σ x) 1 := by
  obtain ⟨g,r,hp⟩ := pair_exists hn hf hs
  let E := room r (g r)
  have ht : Finite ({r,g r} : Set (Cl K)) := by infer_instance
  have : Module.Finite K E :=
    IntermediateField.finiteDimensional_adjoin (fun b _ => Algebra.IsIntegral.isIntegral b)
  have : NumberField E := NumberField.of_module_finite K E
  obtain ⟨σ,hσ,he⟩ := restriction hp g rfl
  let x : E := ⟨r,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have nx : x ≠ σ x := fun e => hp.1 ((congrArg E.val e).trans (he x))
  refine ⟨E,inferInstance,inferInstance,algebraMap K E,σ,x,hσ,nx,?_⟩
  intro z b hb
  let i := clLift E (Cl K)
  have hi (y : E) : i.toRingHom (algebraMap E _ y) = (y : Cl K) := i.commutes _
  apply orbitChart (i := i.toRingHom) (fun t => (hi _).trans (E.val.commutes t)) hb hn
  rw [hi,hi,he x]
  exact hp

lemma present (L : Type) [Field L] [NumberField L] :
    ∃ (z : L) (m : A), goodField z m := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m,hm⟩ := FieldRect.pol_onto (minpoly ℚ z)
  refine ⟨z,m,hm.symm,?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z),hz]
  rfl

lemma extend {y : L} (ha : goodField a l) (hy : val y l = 0) :
    ∃ e : K →+* L, e a = y := by
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2
  have hb : B.gen = a := rfl
  have h : aeval y (minpoly ℚ B.gen) = 0 := by rw [hb,ha.1]; exact hy
  exact ⟨(B.lift y h).toRingHom,B.lift_gen y h⟩


lemma pack_rows (ha : goodField a l) (hq : line a q ≠ 0) (f : Frame)
    (hc : chart a q F f.1 (val a f.2.1) (val a f.2.2.1) (val a f.2.2.2)) :
    ∃ w : List Entry, faithful a q F (f,w) := by
  have row (p : P) (hp : p ∈ F) : ∃ e : Entry, e.1 = p ∧ represented a q f e := by
    obtain ⟨m,n,w,hm,hw,he⟩ := row_witness ha hq hc hp
    refine ⟨(p,m,n,w),rfl,hm,hw,?_⟩
    simp only [left_val,right_val]
    exact he
  have rows (G : List P) (hg : ∀ p ∈ G, p ∈ F) :
      ∃ w : List Entry, w.map Prod.fst = G ∧ ∀ e ∈ w, represented a q f e := by
    induction G with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons p g ih =>
      obtain ⟨e,rfl,he⟩ := row p (hg p List.mem_cons_self)
      obtain ⟨w,rfl,hw⟩ := ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))
      exact ⟨e::w,rfl,List.forall_mem_cons.mpr ⟨he,hw⟩⟩
  obtain ⟨w,h₁,h₂⟩ := rows F (fun _ h => h)
  exact ⟨w,hc.1,h₁,h₂⟩



section Verification
lemma fixes (ha : goodField a l) {e : K →+* L} {f : L →+* L}
    (hb : f (e a) = e a) (x : K) : f (e x) = e x := by
  obtain ⟨v,rfl⟩ := val_onto a ha.2 x
  rw [map_val,map_val,hb]

lemma linear (hz : goodField z m) {e : K →+* L} {w : L} {t n : K}
    (ht : z + w = e t) (hn : z * w = e n) (y : L) :
    ∃ u v : K, y = e u + e v * z := by
  obtain ⟨p,rfl⟩ := val_onto z hz.2 y
  induction p with
  | nil => exact ⟨0,0,by simp⟩
  | cons r p ih =>
    obtain ⟨u,v,hu⟩ := ih
    refine ⟨r-v*n,u+v*t,?_⟩
    rw [val_cons,hu,map_sub,map_add,map_ratCast,map_mul,map_mul,← ht,← hn,show algebraMap ℚ L r = (r : L) from rfl]
    ring

lemma recover (ha : goodField a l) (hz : goodField z m) {e : K →+* L} {w : L} {t n : K}
    {b : A} (hw : val w m = 0) (ne : w ≠ z) (eq : val z b = e a)
    (hb : val w b = e a)
    (ht : z + w = e t) (hn : z * w = e n) :
    ∃ σ : L ≃ₐ[ℚ] L, σ z = w ∧ quadratic e σ := by
  obtain ⟨f,hf⟩ := extend hz hw
  have hfa : f (e a) = e a := by
    conv => lhs; rw [← eq,map_val,hf]
    exact hb
  have hf' := fixes ha hfa
  have hs : f w = z := by
    have h := congrArg f ht
    rw [map_add,hf,hf',← ht] at h
    exact add_left_cancel (h.trans (add_comm ..))
  have inv : Function.Involutive f := by
    intro y
    obtain ⟨v,rfl⟩ := val_onto z hz.2 y
    rw [map_val,map_val,hf,hs]
  refine ⟨AlgEquiv.ofBijective f.toRatAlgHom inv.bijective,hf,hf',inv,?_⟩
  intro y hy
  change f y = y at hy
  obtain ⟨u,v,rfl⟩ := linear hz ht hn y
  rw [map_add,map_mul,hf',hf',hf] at hy
  have h : e v = 0 := by
    by_contra h
    exact ne (mul_left_cancel₀ h (add_left_cancel hy))
  exact ⟨u,by rw [h,zero_mul,add_zero]⟩
end Verification

/- The certificate records a primitive polynomial, a base embedding, the conjugate
   of the generator and two base coefficients for its trace and norm. -/
abbrev Seed := (A × A) × A × A × A
abbrev Plan := Seed × A × List Entry

def Xcode : A := [0,1]

lemma vx (z : L) : val z Xcode = z := by simp [Xcode,val_cons]

def pretest (legal : A → Bool) (l : A) (u : Seed) : Bool :=
  legal u.1.1 && (isZeroA u.1.1 (substA u.1.2 l) &&
    isZeroA u.1.1 (substA u.2.1 u.1.1))

def moveTest (u : Seed) :=
  (!eqA u.1.1 u.2.1 Xcode) && eqA u.1.1 (substA u.2.1 u.1.2) u.1.2

def postTest (u : Seed) :=
  eqA u.1.1 (addA Xcode u.2.1) (substA u.1.2 u.2.2.1) &&
    eqA u.1.1 (mulA Xcode u.2.1) (substA u.1.2 u.2.2.2)

def seedTest (legal : A → Bool) (l : A) (u : Seed) : Bool :=
  pretest legal l u && (moveTest u && postTest u)

def stands (a : K) (u : Seed) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  goodField z u.1.1 ∧ val z u.1.2 = e a ∧ val z u.2.1 = σ z ∧ σ z ≠ z ∧ quadratic e σ

def rightLegal (f : A → Bool) :=
  ∀ m, f m = true ↔ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L), goodField z m

variable {f : A → Bool} {b d t n : A} {e : K →+* L} {σ : L ≃ₐ[ℚ] L}

lemma seed_vals (hz : goodField z m) :
    seedTest f l ((m,b),d,t,n) = true ↔ f m = true ∧ val (val z b) l = 0 ∧
      val (val z d) m = 0 ∧ val z d ≠ z ∧ val (val z d) b = val z b ∧
      z + val z d = val (val z b) t ∧ z * val z d = val (val z b) n := by
  simp only [seedTest,pretest,moveTest,postTest,and_assoc,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,eqA_iff z hz.1,
    isZeroA_iff z hz.1,subst_eval,vx,val_addA,val_mulA]

lemma interpret (hf : rightLegal f) (ha : goodField a l) {u : Seed}
    (h : seedTest f l u = true) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L) (e : K →+* L)
      (σ : L ≃ₐ[ℚ] L), stands a u z e σ := by
  rcases u with ⟨⟨m,b⟩,d,t,n⟩
  obtain ⟨L,i,j,z,hz⟩ := (hf m).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (seed_vals hz).mp h
  obtain ⟨e,he⟩ := extend ha h₁
  rw [← he] at h₄ h₅ h₆
  rw [← map_val] at h₅ h₆
  obtain ⟨σ,hs,hq⟩ := recover ha hz h₂ h₃ he.symm h₄ h₅ h₆
  exact ⟨L,i,j,z,e,σ,hz,he.symm,hs.symm,hs.symm ▸ h₃,hq⟩

lemma record (hf : rightLegal f) (ha : goodField a l) (hz : goodField z m)
    (hq : quadratic e σ) (hx : ∃ x, x ≠ σ x) :
    ∃ u, seedTest f l u = true ∧ stands a u z e σ := by
  obtain ⟨b,hb⟩ := val_onto z hz.2 (e a)
  obtain ⟨d,hd⟩ := val_onto z hz.2 (σ z)
  obtain ⟨T,hT⟩ := hq.2.2 (z + σ z) (by rw [map_add,hq.2.1,add_comm])
  obtain ⟨N,hN⟩ := hq.2.2 (z * σ z) (by rw [map_mul,hq.2.1,mul_comm])
  obtain ⟨t,rfl⟩ := val_onto a ha.2 T
  obtain ⟨n,rfl⟩ := val_onto a ha.2 N
  have hne : σ z ≠ z := by
    intro h
    obtain ⟨x,hx⟩ := hx
    obtain ⟨v,rfl⟩ := val_onto z hz.2 x
    apply hx
    change val z v = σ.toRingEquiv.toRingHom (val z v)
    rw [map_val,show σ.toRingEquiv.toRingHom z = z from h]
  refine ⟨((m,b),d,t,n),(seed_vals hz).mpr ?_,hz,hb,hd,hne,hq⟩
  rw [hb,hd]
  refine ⟨(hf m).mpr ⟨L,_,_,z,hz⟩,?_,?_,hne,?_,?_,?_⟩
  · rw [← map_val,val,← ha.1,minpoly.aeval,map_zero]
  · change val (σ.toRingEquiv.toRingHom z) m = 0
    rw [← map_val,val,← hz.1,minpoly.aeval,map_zero]
  · change val (σ.toRingEquiv.toRingHom z) b = e a
    rw [← map_val,hb]
    exact hq.1 a
  · rw [← map_val,hT]
  · rw [← map_val,hN]

def frame (d u : A) : Frame := (true,u,minus u (substA d u),[1])
def charts (p : Plan) : Pack := (frame p.1.2.1 p.2.1,p.2.2)
def liftInput (t : Input) (u : Seed) : Input :=
  (u.1.1,rise u.1.2 t.2.1,t.2.2.map (rise u.1.2))
def test (f : A → Bool) (inv : Inv) (t : Input) (p : Plan) :=
  seedTest f t.1 p.1 && ok inv (liftInput t p.1) (charts p)

open Computable

lemma substC : Computable₂ substA := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (addAC.comp (list_cons.comp (fst.comp snd) (const []))
    (mulAC.comp (snd.comp snd) (fst.comp fst))).to₂


lemma riseC : Computable₂ rise := by
  refine Computable₂.mk ?_
  exact mapC snd ((substC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

lemma liftsC : Computable₂ liftList := by
  refine Computable₂.mk ?_
  exact mapC snd (substC.comp (fst.comp fst) snd).to₂

lemma pretestC (cf : Computable f) : Computable₂ (pretest f) := by
  have cm : Computable (fun v : A × Seed => v.2.1.1) := fst.comp (fst.comp snd)
  have cb : Computable (fun v : A × Seed => v.2.1.2) := snd.comp (fst.comp snd)
  have cd : Computable (fun v : A × Seed => v.2.2.1) := fst.comp (snd.comp snd)
  refine Computable₂.mk ?_
  exact bothC (cf.comp cm) (bothC (isZeroAC.comp cm (substC.comp cb fst))
    (isZeroAC.comp cm (substC.comp cd cm)))

lemma equalAt {V : Type} [Primcodable V] {l u v : V → A}
    (cl : Computable l) (cu : Computable u) (cv : Computable v) :
    Computable (fun t => eqA (l t) (u t) (v t)) := by
  have h := eqAC.comp (cl.pair (cu.pair cv))
  exact h

lemma moveC : Computable moveTest := by
  have cm : Computable (fun v : Seed => v.1.1) := fst.comp fst
  have cb : Computable (fun v : Seed => v.1.2) := snd.comp fst
  have cd : Computable (fun v : Seed => v.2.1) := fst.comp snd
  have h := equalAt cm cd (const Xcode)
  have k := equalAt cm (substC.comp cd cb) cb
  exact bothC (Primrec.not.to_comp.comp h) k

lemma postC : Computable postTest := by
  have cm : Computable (fun v : Seed => v.1.1) := fst.comp fst
  have cb : Computable (fun v : Seed => v.1.2) := snd.comp fst
  have cd : Computable (fun v : Seed => v.2.1) := fst.comp snd
  have ct : Computable (fun v : Seed => v.2.2.1) := fst.comp (snd.comp snd)
  have cn : Computable (fun v : Seed => v.2.2.2) := snd.comp (snd.comp snd)
  have h := equalAt cm (addAC.comp (const Xcode) cd) (substC.comp cb ct)
  have k := equalAt cm (mulAC.comp (const Xcode) cd) (substC.comp cb cn)
  exact bothC h k

lemma seedC (cf : Computable f) : Computable₂ (seedTest f) :=
  (bothC (pretestC cf) ((bothC moveC postC).comp snd)).to₂

lemma chartsC : Computable charts := by
  have cu : Computable (fun v : Plan => v.2.1) := fst.comp snd
  have cd : Computable (fun v : Plan => v.1.2.1) := fst.comp (snd.comp fst)
  exact ((const true).pair (cu.pair ((minusC.comp cu (substC.comp cd cu)).pair (const [1])))).pair
    (snd.comp snd)

lemma liftC : Computable₂ liftInput := by
  have cb : Computable (fun v : Input × Seed => v.2.1.2) := snd.comp (fst.comp snd)
  refine Computable₂.mk ?_
  exact (fst.comp (fst.comp snd)).pair ((riseC.comp cb (fst.comp (snd.comp fst))).pair
    (mapC (snd.comp (snd.comp fst)) (riseC.comp (cb.comp fst) snd).to₂))

lemma testC (cf : Computable f) (ci : Computable₂ inv) : Computable₂ (test f inv) := by
  refine Computable₂.mk ?_
  exact bothC ((seedC cf).comp (fst.comp fst) (fst.comp snd))
    ((okC ci).comp (liftC.comp fst (fst.comp snd)) (chartsC.comp snd))

def consistent (a : K) (q : P) (F : List P) (p : Plan) (z : L)
    (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  stands a p.1 z e σ ∧ faithful z (rise p.1.1.2 q) (F.map (rise p.1.1.2)) (charts p)

lemma frame_val (hd : val z d = σ z) (u : A) :
    val z (frame d u).2.2.1 = val z u - σ (val z u) := by
  change val z (minus u (substA d u)) = _ - σ.toRingEquiv.toRingHom (val z u)
  rw [minus_val,subst_eval,map_val,hd]
  rfl


lemma chart_frame (hz : goodField z m) (hn : line z q ≠ 0)
    (hd : val z d = σ z) {u : A}
    (h : chart z q F true (val z u) (val z u - σ (val z u)) 1) :
    ∃ w, faithful z q F (frame d u,w) := by
  apply pack_rows hz hn
  rw [frame_val hd, show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons]]
  exact h

lemma existsPlan (hf : rightLegal f) (ha : goodField a l)
    (hi : ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A), goodField z m → rightInv z m inv)
    (hn : uni a q ≠ 0) (hF : few a q F) (hs : ¬ rational a q F) :
    ∃ p, test f inv (l,q,F) p = true := by
  obtain ⟨L,i,j,e,σ,x,hσ,hx,h⟩ := realize hn hF hs
  obtain ⟨z,m,hz⟩ := present L
  obtain ⟨s,ht,hw⟩ := record hf ha hz hσ ⟨_,hx⟩
  obtain ⟨u,rfl⟩ := val_onto z hz.2 x
  have nz : line z (rise s.1.2 q) ≠ 0 := by
    rw [line_up hw.2.1,Polynomial.map_ne_zero_iff e.injective]
    exact (Polynomial.map_ne_zero_iff (algebraMap K (Cl K)).injective).mp hn
  obtain ⟨w,hw'⟩ := chart_frame hw.1 nz hw.2.2.1 (h z s.1.2 hw.2.1)
  exact ⟨(s,u,w),Bool.and_eq_true_iff.mpr ⟨ht,
    (ok_spec hw.1 (hi L z _ hw.1) _).mpr hw'⟩⟩

def invOK (inv : Inv) :=
  ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A), goodField z m → rightInv z m inv

theorem find (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ g : Input →. Plan, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A),
      goodField a l → ∀ q F, uni a q ≠ 0 → few a q F → ¬ rational a q F →
      ∃ p ∈ g (l,q,F), ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L)
        (e : K →+* L) (σ : L ≃ₐ[ℚ] L), consistent a q F p z e σ := by
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldValidityTest
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (testC cf ci)
  refine ⟨g,cg,?_⟩
  intro K _ _ a l ha q F hn hF hs
  obtain ⟨p,hp,h⟩ := hg (l,q,F) (existsPlan hf ha hi hn hF hs)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨L,i,j,z,e,σ,hz⟩ := interpret hf ha h₁
  exact ⟨p,hp,L,i,j,z,e,σ,hz,(ok_spec hz.1 (hi L z _ hz.1) _).mp h₂⟩


section Norm
variable {s D W : B} {p : Plan}

lemma ev_up (hb : val z b = e a) (x : K) (p : P) :
    eval (e x) (line z (rise b p)) = e (eval x (line a p)) := by
  rw [line_up hb,eval_map,eval₂_at_apply]

lemma source_up (hb : val z b = e a) (x : K) :
    e x ∈ source z (liftList b s) (rise b q) (F.map (rise b)) (liftList b D) ↔
      x ∈ source a s q F D := by
  simp only [source,Set.mem_ofPred_eq,list_up hb,List.mem_map_of_injective e.injective,
    ev_up hb,map_ne_zero_iff _ e.injective,List.forall_mem_map,← map_div₀,ring_up hb]

lemma act (hd : val z d = σ z) (u : A) (y : L) :
    σ (forward z (frame d u) y) =
      (σ y - σ (val z u)) / (σ (val z u) - σ (σ (val z u)) + (σ y - σ (val z u))) := by
  unfold forward
  rw [frame_val hd,show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons],
    one_mul,map_div₀,map_add,map_sub,map_sub]
  rfl

lemma conjugate (hd : val z d = σ z) (hσ : ∀ t, σ (σ t) = t) (u : A) (y : L) :
    σ (forward z (frame d u) y) = (forward z (frame d u) (σ y))⁻¹ := by
  rw [act hd]
  unfold forward
  rw [frame_val hd,show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons],
    one_mul,inv_div,hσ]
  change (_ / _ : L) = (_ + (σ y - val z u)) / (σ y - val z u)
  congr 1 <;> ring

omit [NumberField K] in
lemma norm_fixed (hc : consistent a q F p z e σ) (x : K)
    (hx : forward z (charts p).1 (e x) ≠ 0) :
    forward z (charts p).1 (e x) * σ (forward z (charts p).1 (e x)) = 1 := by
  have hσ := hc.1.2.2.2.2
  have h : σ (forward z (charts p).1 (e x)) =
      (forward z (charts p).1 (σ (e x)))⁻¹ :=
    conjugate hc.1.2.2.1 hσ.2.1 _ _
  rw [h,hσ.1,mul_inv_cancel₀ hx]

omit [NumberField K] in
lemma fixed_restore (hc : consistent a q F p z e σ) {t : L} (hn : t * σ t = 1)
    (ht : forward z (charts p).1 (restore z (charts p).1 t) = t)
    (hq : eval (restore z (charts p).1 t) (line z (rise p.1.1.2 q)) ≠ 0) :
    ∃ x, e x = restore z (charts p).1 t := by
  have hσ := hc.1.2.2.2.2
  apply hσ.2.2
  let y := restore z (charts p).1 t
  have he : forward z (charts p).1 y = t := ht
  have hf : σ (forward z (charts p).1 y) =
      (forward z (charts p).1 (σ y))⁻¹ := conjugate hc.1.2.2.1 hσ.2.1 _ _
  rw [he,eq_inv_of_mul_eq_one_right hn] at hf
  have hf' := (inv_injective hf).symm
  exact unique_fiber hc.2.1 hq (hf'.trans he.symm)

def normSet (z : L) (s : B) (w : Pack) (E : B) (σ : L ≃ₐ[ℚ] L) :=
  {t | t ∈ target z s w.1.1 (arguments w) E ∧ t * σ t = 1}

def matchesOn (X : Set L) (Y : Set L) (f g : L → L) :=
  (∀ x ∈ X, f x ∈ Y ∧ g (f x) = x) ∧
  (∀ y ∈ Y, g y ∈ X ∧ f (g y) = y)

lemma orbitMatch (hc : consistent a q F p z e σ) (hi : invOK inv)
    (he : exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) W) :
    matchesOn (e '' source a s q F D)
      (normSet z (liftList p.1.1.2 s) (charts p) (delete inv p.1.1.1 (charts p).1 W) σ)
      (forward z (charts p).1) (restore z (charts p).1) := by
  have hz := hc.1.1
  have hj := hi L z _ hz
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := (source_up hc.1.2.1 x).mpr hx
    have ht := project_source hz hj hc.2 he hx'
    exact ⟨⟨ht,norm_fixed hc x (ht.1 rfl)⟩,(unproject hc.2.1 hx'.2.1).2⟩
  rintro t ⟨ht,hn⟩
  obtain ⟨hy,h⟩ := restore_target hz hj hc.2 he ht
  obtain ⟨x,hx⟩ := fixed_restore hc hn h hy.2.1
  exact ⟨⟨x,(source_up hc.1.2.1 x).mp (hx.symm ▸ hy),hx⟩,h⟩

lemma changeValues {X Y : Set L} {r : Result} {w : Pack} (hi : rightInv z m inv)
    (hw : matchesOn X Y (forward z w.1) (restore z w.1)) (hr : quality z Y r) :
    quality z X (convertAnswer inv m w.1 r) := by
  obtain ⟨k,h⟩ := hw
  rcases r with ⟨_|u,y⟩
  · change Y.Infinite ∧ val z y ∈ Y at hr
    change X.Infinite ∧ val z (back inv m w.1 y) ∈ X
    rw [back_val hi]
    refine ⟨fun hx => hr.1 ((hx.image (forward z w.1)).subset ?_), (h _ hr.2).1⟩
    intro t ht
    exact ⟨_,(h _ ht).1,(h _ ht).2⟩
  · change (u.map (val z)).Nodup ∧ ∀ t, t ∈ u.map (val z) ↔ t ∈ Y at hr
    let v := (u.map (back inv m w.1)).map (val z)
    change v.Nodup ∧ ∀ x, x ∈ v ↔ x ∈ X
    have eq : v = (u.map (val z)).map (restore z w.1) := by
      simp [v,Function.comp_def,back_val hi]
    rw [eq]
    constructor
    · apply List.Nodup.map_on _ hr.1
      intro t ht y₂ hz e
      have h₁ := (h _ ((hr.2 _).mp ht)).2
      have h₂ := (h _ ((hr.2 _).mp hz)).2
      exact h₁.symm.trans ((congrArg (forward z w.1) e).trans h₂)
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (h t ((hr.2 _).mp ht)).1
    · intro hx
      exact ⟨_,(hr.2 _).mpr (k _ hx).1,(k _ hx).2⟩


end Norm

/- Recovering a finite list or one infinite-set witness is the same computational
   problem: search for a base answer whose canonical embedded values agree. -/
def normal (m : A) (r : Result) : Result :=
  (r.1.map (List.map (fun x => canon (m,x))),bif r.1.isSome then [] else canon (m,r.2))

def send (b : A) (r : Result) : Result :=
  (r.1.map (liftList b),substA b r.2)

abbrev Return := (A × A) × Result

def compareValues (v : Return) (r : Result) :=
  decide (normal v.1.1 (send v.1.2 r) = normal v.1.1 v.2)

lemma normal_iff (hz : goodField z m) {X : Set L} (r : Result) :
    quality z X (normal m r) ↔ quality z X r := by
  have h (x : A) := (canon_spec z hz.1 x).1
  rcases r with ⟨_|v,y⟩ <;> simp [normal,quality,Function.comp_def,h]

lemma send_down (hb : val z b = e a) {X : Set K} {r : Result}
    (h : quality z (e '' X) (send b r)) : quality a X r := by
  rcases r with ⟨_|v,y⟩
  · change (e '' X).Infinite ∧ val z (substA b y) ∈ e '' X at h
    rw [val_up hb,e.injective.mem_set_image] at h
    exact ⟨fun he => h.1 (he.image _),h.2⟩
  · change ((liftList b v).map (val z)).Nodup ∧
      ∀ t, t ∈ (liftList b v).map (val z) ↔ t ∈ e '' X at h
    rw [list_up hb] at h
    refine ⟨List.Nodup.of_map e h.1,fun x => ?_⟩
    simpa only [List.mem_map_of_injective e.injective,
      e.injective.mem_set_image] using h.2 (e x)

lemma has_preimage (hz : goodField z m) (ha : goodField a l) (hb : val z b = e a)
    {X : Set K} {r : Result} (h : quality z (e '' X) r) :
    ∃ u, compareValues ((m,b),r) u = true := by
  have pre (v : A) (hv : val z v ∈ e '' X) :
      ∃ y, canon (m,substA b y) = canon (m,v) := by
    obtain ⟨x,_,hx⟩ := hv
    obtain ⟨y,rfl⟩ := val_onto a ha.2 x
    refine ⟨y,(canon_eq_iff z hz.1 ..).mpr ?_⟩
    exact (val_up hb y).trans hx
  rcases r with ⟨_|v,y⟩
  · change (e '' X).Infinite ∧ val z y ∈ e '' X at h
    obtain ⟨x,hx⟩ := pre y h.2
    exact ⟨(none,x),by simp [compareValues,send,normal,hx]⟩
  · change (v.map (val z)).Nodup ∧ ∀ t, t ∈ v.map (val z) ↔ t ∈ e '' X at h
    have aux (w : B) (hw : ∀ t ∈ w, t ∈ v) :
        ∃ u, (liftList b u).map (fun t => canon (m,t)) = w.map (fun t => canon (m,t)) := by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons t w ih =>
        obtain ⟨x,hx⟩ := pre t ((h.2 _).mp (List.mem_map_of_mem (hw t List.mem_cons_self)))
        obtain ⟨u,hu⟩ := ih (fun _ h => hw _ (List.mem_cons_of_mem _ h))
        exact ⟨x::u,congrArg₂ List.cons hx hu⟩
    obtain ⟨w,hw⟩ := aux v (fun _ h => h)
    exact ⟨(some w,[]),by simp only [compareValues,send,normal,Option.map_some,Option.isSome_some,
      Bool.cond_true,hw,decide_eq_true_eq]⟩

lemma normalC : Computable₂ normal := by
  have cm : Computable (fun v : A × Result => v.1) := fst
  have cc : Computable₂ (fun v : A × Result => List.map (fun x => canon (v.1,x))) := by
    refine Computable₂.mk ?_
    exact mapC snd (canonC.comp ((cm.comp (fst.comp fst)).pair snd)).to₂
  refine Computable₂.mk ?_
  exact (option_map (fst.comp snd) cc).pair (Computable.cond
    (Primrec.option_isSome.to_comp.comp (fst.comp snd)) (const [])
    (canonC.comp (cm.pair (snd.comp snd))))

lemma sendC : Computable₂ send := by
  refine Computable₂.mk ?_
  exact (option_map (fst.comp snd) (liftsC.comp (fst.comp fst) snd).to₂).pair
    (substC.comp fst (snd.comp snd))

lemma compareC : Computable₂ compareValues := by
  have h : Computable (fun v : Return × Result => v.1.1.1) := fst.comp (fst.comp fst)
  refine Computable₂.mk ?_
  exact Primrec.eq.decide.to_comp.comp
    (normalC.comp h (sendC.comp (snd.comp (fst.comp fst)) snd))
    (normalC.comp h (snd.comp fst))

theorem down :
    ∃ g : Return →. Result, Partrec g ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L]
      [NumberField L] (a : K) (l : A) (z : L) (m b : A) (e : K →+* L),
      goodField a l → goodField z m → val z b = e a → ∀ X r,
      quality z (e '' X) r → ∃ u ∈ g ((m,b),r), quality a X u := by
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search compareC
  refine ⟨g,cg,?_⟩
  intro K L _ _ _ _ a l z m b e ha hz hb X r h
  obtain ⟨u,hu,he⟩ := hg ((m,b),r) (has_preimage hz ha hb h)
  have eq : normal m (send b u) = normal m r := of_decide_eq_true he
  refine ⟨u,hu,send_down hb ((normal_iff hz _).mp ?_)⟩
  rw [eq]
  exact (normal_iff hz _).mpr h

abbrev Call := (A × A) × A × Prepared

def runInput (inv : Inv) (v : Call) : Big :=
  let t := makeQuery inv v.2.2
  (t.1,t.2.1,t.2.2.2.1,t.2.2.2.2,some v.2.1)

def build (s D : B) (p : Plan) (u : B) : Call :=
  let b := p.1.1.2
  (p.1.1,p.1.2.1,p.1.1.1,liftList b s,charts p,liftList b D ++ u)

def respond (inv : Inv) (v : Call) (r : Result) : Return :=
  (v.1,convertAnswer inv v.2.2.1 v.2.2.2.2.1.1 r)

lemma runC (ci : Computable₂ inv) : Computable (runInput inv) := by
  have h : Computable (fun v : Call => makeQuery inv v.2.2) := (queryC ci).comp (snd.comp snd)
  have c := snd.comp (snd.comp (snd.comp h))
  exact (fst.comp h).pair ((fst.comp (snd.comp h)).pair ((fst.comp c).pair
    ((snd.comp c).pair (option_some.comp (fst.comp snd)))))

lemma respondC (ci : Computable₂ inv) : Computable₂ (respond inv) := by
  refine Computable₂.mk ?_
  exact (fst.comp fst).pair ((convertC ci).comp (snd.comp (snd.comp fst)) snd)

def Unitary :=
  ∃ g : Big →. Result, Partrec g ∧ ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A),
    goodField z m → ∀ s (w : Pack) E d (σ : L ≃ₐ[ℚ] L), w.1.1 = true →
    (∀ t, σ (σ t) = t) → val z d = σ z → σ z ≠ z →
    ∃ r ∈ g (m,s,arguments w,E,some d), quality z (normSet z s w E σ) r

lemma dispatch (H : Unitary) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ g : Call →. Result, Partrec g ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L]
      [NumberField L] (a : K) (l : A) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L),
      goodField a l → ∀ s q F D p u, consistent a q F p z e σ →
      exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) (liftList p.1.1.2 D ++ u) →
      ∃ r ∈ g (build s D p u), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := H
  obtain ⟨g,cg,hg⟩ := down
  refine ⟨_,((cf.comp (runC ci)).map (respondC ci)).bind (cg.comp snd).to₂,?_⟩
  intro K L _ _ _ _ a l z e σ ha s q F D p u hc he
  have hz := hc.1.1
  let E := delete inv p.1.1.1 (charts p).1 (liftList p.1.1.2 D ++ u)
  obtain ⟨r,hr,h⟩ := hf L z _ hz (liftList p.1.1.2 s) (charts p) E p.1.2.1 σ rfl
    hc.1.2.2.2.2.2.1 hc.1.2.2.1 hc.1.2.2.2.1
  have h' := changeValues (hi L z _ hz) (orbitMatch hc hi he) h
  obtain ⟨t,ht,ht'⟩ := hg K L a l z _ _ e ha hz hc.1.2.1 _ _ h'
  exact ⟨t,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (respond inv (build s D p u)) hr,ht⟩,ht'⟩

def task (u : Job) : Input := (u.1,u.2.2.1,u.2.2.2.1)

lemma taskC : Computable task :=
  fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))

lemma buildC :
    Computable₂ (fun v : Job × Plan => build v.1.2.1 v.1.2.2.2.2 v.2) := by
  have p : Computable (fun t : (Job × Plan) × B => t.1.2) := snd.comp fst
  have j : Computable (fun t : (Job × Plan) × B => t.1.1) := fst.comp fst
  have mb := fst.comp (fst.comp p)
  have cs := liftsC.comp (snd.comp mb) (fst.comp (snd.comp j))
  have cd := liftsC.comp (snd.comp mb) (snd.comp (snd.comp (snd.comp (snd.comp j))))
  refine Computable₂.mk ?_
  exact mb.pair ((fst.comp (snd.comp (fst.comp p))).pair ((fst.comp mb).pair
    (cs.pair ((chartsC.comp p).pair (list_append.comp cd snd)))))

lemma nz (hs : ¬ rational a q F) : uni a q ≠ 0 := by
  intro h
  apply hs
  rintro t ⟨p,_,_,hm⟩
  change rootMultiplicity t (uni a p) < rootMultiplicity t (uni a q) at hm
  simp [h] at hm

lemma gather (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ g : Job →. Call, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A),
      goodField a l → ∀ s q F D, few a q F → ¬ rational a q F →
      ∃ p u, build s D p u ∈ g (l,s,q,F,D) ∧
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L)
          (e : K →+* L) (σ : L ≃ₐ[ℚ] L), consistent a q F p z e σ ∧
          exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) (liftList p.1.1.2 D ++ u) := by
  obtain ⟨f,cf,hf⟩ := find ci hi
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have c : Computable (fun v : Job × Plan =>
      (v.2.1.1.1,univar (rise v.2.1.1.2 v.1.2.2.1))) := by
    have mb : Computable (fun v : Job × Plan => v.2.1.1) := fst.comp (fst.comp snd)
    exact (fst.comp mb).pair
      (univarC.comp (riseC.comp (snd.comp mb) (fst.comp (snd.comp (snd.comp fst)))))
  refine ⟨_,(cf.comp taskC).bind ((cg.comp c).map buildC).to₂,?_⟩
  intro K _ _ a l ha s q F D hF hs
  obtain ⟨p,hp,L,i,j,z,e,σ,hz⟩ := hf K a l ha q F (nz hs) hF hs
  have hn : line z (rise p.1.1.2 q) ≠ 0 := by
    rw [line_up hz.1.2.1,Polynomial.map_ne_zero_iff e.injective]
    exact (Polynomial.map_ne_zero_iff (algebraMap K (Cl K)).injective).mp (nz hs)
  obtain ⟨u,hu,_,ht⟩ := hg L z _ hz.1.1.1 hz.1.1.2 (univar (rise p.1.1.2 q)) hn
  refine ⟨p,u,Part.mem_bind_iff.mpr ⟨p,hp,Part.mem_map (build s D p) hu⟩,L,i,j,z,e,σ,hz,?_⟩
  intro x
  rw [List.map_append,List.mem_append,ht]
  rfl

theorem solve (H : Unitary) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l →
      ∀ s q F D, few a q F → ¬ rational a q F →
        ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  obtain ⟨f,cf,hf⟩ := gather ci hi
  obtain ⟨g,cg,hg⟩ := dispatch H ci hi
  refine ⟨_,cf.bind (cg.comp snd).to₂,?_⟩
  intro K _ _ a l ha s q F D hF hs
  obtain ⟨p,u,hp,L,i,j,z,e,σ,hc,he⟩ := hf K a l ha s q F D hF hs
  obtain ⟨r,hr,h⟩ := hg K L a l z e σ ha s q F D p u hc he
  exact ⟨r,Part.mem_bind_iff.mpr ⟨_,hp,hr⟩,h⟩
end Twin

theorem Conjectures.CenterManuscripts.IntegralConjugatePoleValues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; let split := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; ∀ x : AlgebraicClosure K, (∃ p ∈ F, uni a p ≠ 0 ∧ (uni a p).rootMultiplicity x < Q.rootMultiplicity x) → ∃ t : K, algebraMap K (AlgebraicClosure K) t = x; (∃ f : A × B × List P × B × Option A →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,D,b), answer a {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s} r) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ¬ many a q F → ¬ split a q F → ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r)) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many split J
  have qual (K : Type) [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) :
      answer a Y r ↔ SplitCoordinates.quality a Y r := by
    rcases r with ⟨_|u,y⟩ <;> rfl
  have hJ : Twin.Unitary := by
    obtain ⟨g,cg,hg⟩ := J
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s w D d σ hw hs hd hn
    obtain ⟨r,hr,h⟩ := hg K a l ha s (SplitCoordinates.arguments w) D (some d) σ hs
      (by simp only [Option.mem_some_iff]; rintro _ rfl; exact ⟨hd,hn⟩)
    refine ⟨r,hr,?_⟩
    have h' := (qual K a _ r).mp h
    convert h' using 1
    ext x
    simp only [Twin.normSet,SplitCoordinates.target,Set.mem_ofPred_eq,hw,
      true_implies,SplitCoordinates.other,Bool.cond_true,Option.isSome_some]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  obtain ⟨f,cf,hf⟩ := Twin.solve hJ
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D hm hs
  have e : uni a = SplitCoordinates.uni a := funext fun p => (SplitCoordinates.uni_eq a p).symm
  unfold many at hm
  unfold split at hs
  rw [e] at hm hs
  have few : SplitCoordinates.few a q F := by
    rintro ⟨hn,hc⟩
    apply hm
    refine ⟨hn,?_⟩
    convert hc using 2
    ext t
    cases t <;> rfl
  obtain ⟨r,hr,h⟩ := hf K a l ha s q F D few hs
  refine ⟨r,hr,?_⟩
  unfold SplitCoordinates.source at h
  simp only [SplitCoordinates.line_eval] at h
  exact (qual K a _ r).mpr h
