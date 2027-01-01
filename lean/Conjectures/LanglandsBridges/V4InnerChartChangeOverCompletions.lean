import Mathlib
namespace ICv
variable {I R T : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing T]
abbrev M (I R : Type) := Matrix I I R
abbrev G (I R : Type) [Fintype I] [DecidableEq I] [CommRing R] := (M I R)ˣ
abbrev Z (I : Type) := Bool × I × I
def coord (g : G I R) (z : Z I) := if z.1 then g.val z.2.1 z.2.2 else g.inv z.2.1 z.2.2
noncomputable def ev (g : G I R) (f : MvPolynomial (Z I) ℤ) :=
  MvPolynomial.eval₂ (Int.castRingHom R) (coord g) f
def good (S : Set (MvPolynomial (Z I) ℤ)) (g : G I R) := ∀ f∈S, ev g f = 0
noncomputable def mp (e : R →+* T) : G I R →* G I T :=
  Units.map e.mapMatrix.toMonoidHom

theorem evmap (e : R →+* T) (g : G I R) (f : MvPolynomial (Z I) ℤ) :
    e (ev g f) = ev (mp e g) f := by
  have he : (fun i => e (coord g i)) = coord (mp e g) := by
    funext i
    unfold coord
    split <;> rfl
  rw [show ev g f = MvPolynomial.eval₂Hom (Int.castRingHom R) (coord g) f from rfl,
    MvPolynomial.map_eval₂Hom,RingHom.ext_int (e.comp (Int.castRingHom R)) (Int.castRingHom T),he]
  rfl

variable {B E : Type} [Field B] [IsAlgClosed B] [Field E] [Algebra B E]
theorem point (B A : Type) [Field B] [IsAlgClosed B] [CommRing A] [Nontrivial A] [Algebra B A] [Algebra.FiniteType B A] : Nonempty (A →+* B) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing B (A ⧸ m)
  let t : A ⧸ m →ₐ[B] B := IsAlgClosed.lift
  exact ⟨t.toRingHom.comp (Ideal.Quotient.mk m)⟩

theorem lift (A : Subalgebra B E) (x : G I E) (hm : ∀ i, coord x i ∈ A) :
    ∃ y : G I A,mp A.val.toRingHom y = x := by
  let a : M I A := Matrix.of fun i j => ⟨_,hm (true,i,j)⟩
  let b : M I A := Matrix.of fun i j => ⟨_,hm (false,i,j)⟩
  let r : M I A →+* M I E := A.val.toRingHom.mapMatrix
  have hi : Function.Injective r := fun u v h => Matrix.ext fun i j =>
    Subtype.ext (congrArg (fun m : M I E => m i j) h)
  have ha : r a = x.val := rfl
  have hb : r b = x.inv := rfl
  have ab : a*b=1 := hi (by rw [map_mul,ha,hb,x.val_inv,map_one])
  have ba : b*a=1 := hi (by rw [map_mul,hb,ha,x.inv_val,map_one])
  exact ⟨⟨a,b,ab,ba⟩,Units.ext ha⟩

theorem go {S : Set (MvPolynomial (Z I) ℤ)} (e : R →+* T) {x : G I R} (h : good S x) :
    good S (mp e x) := fun f hf => by rw [←evmap,h f hf,map_zero]

set_option maxHeartbeats 1900000 in
theorem div (ι : B →+* E) (S : Set (MvPolynomial (Z I) ℤ))
    (G₀ : Subgroup (G I B)) (hG : ∀ g, g∈G₀ ↔ good S g)
    {x y : G I E} (hx : good S x) (hy : good S y) : good S (x*y⁻¹) := by
  classical
  intro f hf
  by_contra he
  letI := ι.toAlgebra
  let t := ev (x*y⁻¹) f
  let D := insert t⁻¹ (Set.range (coord x) ∪ Set.range (coord y))
  let A := Algebra.adjoin B D
  haveI : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_range _).union (Set.finite_range _)).insert _)
  let i := A.val.toRingHom
  obtain ⟨a,ha⟩ := lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_range_self z))))
  obtain ⟨b,hb⟩ := lift A y (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self z))))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : good S a := fun p hp => inj (by rw [evmap,show mp i a = x from ha,hx p hp,map_zero])
  have bb : good S b := fun p hp => inj (by rw [evmap,show mp i b = y from hb,hy p hp,map_zero])
  obtain ⟨φ⟩ := point B A
  have m := G₀.mul_mem ((hG _).mpr (go φ aa)) (G₀.inv_mem ((hG _).mpr (go φ bb)))
  have m0 : φ (ev (a*b⁻¹) f) = 0 := by
    rw [evmap,map_mul,map_inv]; exact (hG _).mp m f hf
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have r : ev (a*b⁻¹) f * u = 1 := inj (by
    rw [map_mul,evmap,map_mul,map_inv,show mp i a = x from ha,show mp i b = y from hb,map_one]
    exact mul_inv_cancel₀ he)
  have z := congrArg φ r
  rw [map_mul,m0,zero_mul,map_one] at z
  exact zero_ne_one z

theorem groupE (ι : B →+* E) (S : Set (MvPolynomial (Z I) ℤ))
    (G₀ : Subgroup (G I B)) (hG : ∀ g,g∈G₀ ↔ good S g) :
    ∃ Q : Subgroup (G I E), ∀ x,x∈Q ↔ good S x := by
  have ho : good S (1 : G I E) := by simpa using go ι ((hG _).mp G₀.one_mem)
  have inv {x : G I E} (h : good S x) : good S x⁻¹ := by simpa using div ι S G₀ hG ho h
  let Q : Subgroup (G I E) :=
    { carrier := {x | good S x}
      one_mem' := ho
      inv_mem' := fun h => inv h
      mul_mem' := fun a b => by simpa using div ι S G₀ hG a (inv b) }
  exact ⟨Q,fun _ => Iff.rfl⟩
variable [TopologicalSpace E] [T2Space E] [IsTopologicalRing E]
theorem cl (S : Set (MvPolynomial (Z I) ℤ)) : IsClosed {x : G I E | good S x} := by
  have h : Continuous (coord (I:=I) (R:=E)) := by
    apply continuous_pi
    intro i
    unfold coord
    split
    · exact Units.continuous_val.matrix_elem _ _
    · exact (Units.continuous_val.comp continuous_inv).matrix_elem _ _
  rw [show {x : G I E | good S x} = ⋂ f∈S,{x | ev x f = 0} by ext;simp [good]]
  apply isClosed_biInter
  intro f hf
  simp only [ev,MvPolynomial.eval₂_eq_eval_map]
  exact isClosed_eq ((MvPolynomial.continuous_eval _).comp h) continuous_const

theorem equiv {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (a : A)
    (H : Subgroup A) (h : ∀ x,x∈H ↔ a*x*a⁻¹∈H) :
    ∃ e : H ≃ₜ* H, ∀ x : H,(e x).val=a*x.val*a⁻¹ := by
  let f : H → H := fun x => ⟨a*x.val*a⁻¹,(h _).mp x.property⟩
  let g : H → H := fun x => ⟨a⁻¹*x.val*a,(h _).mpr (by simpa [mul_assoc] using x.property)⟩
  let e : H ≃ₜ* H :=
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (by simp [f,g,mul_assoc])
      right_inv := fun x => Subtype.ext (by simp [f,g,mul_assoc])
      map_mul' := fun x y => Subtype.ext (by simp [f,mul_assoc])
      continuous_toFun := by unfold f;fun_prop
      continuous_invFun := by unfold g;fun_prop }
  exact ⟨e,fun _ => rfl⟩

theorem dc {A : Type} [Group A] [TopologicalSpace A] (K K' : Subgroup A)
    (e : A ≃ₜ* A) (h : ∀ x, x∈K' ↔ e x∈K) (x y : A) :
    y∈DoubleCoset.doubleCoset x K' K' ↔ e y∈DoubleCoset.doubleCoset (e x) K K := by
  rw [DoubleCoset.mem_doubleCoset,DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨e a,(h a).mp ha,e b,(h b).mp hb,by rw [map_mul,map_mul]⟩
  · rintro ⟨a,ha,b,hb,he⟩
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    exact ⟨u,(h u).mpr ha,v,(h v).mpr hb,e.injective (by rw [map_mul,map_mul,he])⟩
end ICv
open ICv
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions : (by
  classical
  exact
    ∀ (n:ℕ) (B E:Type) [Field B] [IsAlgClosed B] [Field E]
      [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] (_ι:B →+* E),
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    ∀ (S:Set (MvPolynomial Z ℤ)) (G:Subgroup (M B)ˣ),
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    (∀ g,g∈G↔eqs g) →
    (∃ Q:Subgroup (M E)ˣ, IsClosed (Q:Set (M E)ˣ) ∧ (∀ x,x∈Q↔eqs x)) ∧
    ∀ (D P:Set (M E)) (j:(M E)ˣ) (H:Subgroup (M E)ˣ) (K K':Subgroup H),
    let qs:=fun a:(M E)ˣ=>eqs a∧∀ x:(M E)ˣ,eqs x →
      (a.inv*x.val*a.val∈D↔x.val∈P)
    let change:=fun a:(M E)ˣ=>eqs a ∧
      (∀ x, x∈H ↔ a*x*a⁻¹∈H) ∧
      (∀ x:H, x∈K' ↔ a*x.val*a⁻¹∈K.map H.subtype)
    eqs j → (∀ x,x∈H↔eqs x∧j.inv*x.val*j.val∈D) →
    (∃ a,change a) →
    ∃ (a:(M E)ˣ) (e:H ≃ₜ* H), change a ∧
      (K'=K → a=1 ∧ ∀ x,e x=x) ∧
      eqs (a*j) ∧ (qs (a*j) ↔ qs j) ∧
      (∀ x,x∈H↔eqs x∧(a*j).inv*x.val*(a*j).val∈D) ∧
      (∀ x:H,(e x).val=a*x.val*a⁻¹) ∧
      (∀ x:H,x∈K' ↔ e x∈K) ∧
      (∀ x:H,∀ y:M E,
        (e x).val.val=(a*j).val*y*(a*j).inv ↔ x.val.val=j.val*y*j.inv) ∧
      (∀ x:H,∀ y:H, y∈DoubleCoset.doubleCoset x K' K' ↔
        e y∈DoubleCoset.doubleCoset (e x) K K) ∧
      (IsCompact (K':Set H) ↔ IsCompact (K:Set H)) ∧
      (IsOpen (K':Set H) ↔ IsOpen (K:Set H))) := by
  classical
  intro n B E fb ac fe te t2 rt ι I M Z coord S G eqs hG
  letI : Algebra B E := ι.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE ι S G hG
  have closed : IsClosed (Q : Set (M E)ˣ) := by
    rw [show (Q:Set (M E)ˣ) = {x | ICv.good S x} by ext;exact hQ _]
    exact ICv.cl S
  refine ⟨⟨Q,closed,hQ⟩,?_⟩
  intro D P j H K K' qs ch hj hh hc
  have eq (x : H) : x.val ∈ K.map H.subtype ↔ x∈K := by
    exact ⟨by rintro ⟨y,hy,h⟩;exact (show y=x from Subtype.ext h) ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  have ex : ∃ a, ch a ∧ (K'=K → a=1) := by
    by_cases h : K'=K
    · subst K'
      exact ⟨1,⟨(hQ _).mp Q.one_mem,by simp,fun x => by simpa using (eq x).symm⟩,fun _ => rfl⟩
    obtain ⟨a,ha⟩ := hc
    exact ⟨a,ha,fun e => (h e).elim⟩
  obtain ⟨a,ha,aid⟩ := ex
  obtain ⟨e,he⟩ := ICv.equiv a H ha.2.1
  have hK (x : H) : x∈K' ↔ e x∈K := by rw [ha.2.2,←eq (e x),he]
  have hk : (K':Set H) = e.toHomeomorph ⁻¹' (K : Set H) := Set.ext hK
  have haj : eqs (a*j) := (hQ _).mp (Q.mul_mem ((hQ _).mpr ha.1) ((hQ _).mpr hj))
  have rev (x : (M E)ˣ) : a⁻¹*x*a∈H ↔ x∈H := by
    simpa [mul_assoc] using ha.2.1 (a⁻¹*x*a)
  have alt (x : (M E)ˣ) : x ∈ H ↔ eqs x ∧ (a*j).inv*x.val*(a*j).val∈D := by
    rw [←rev x,hh]
    have q : a∈Q := (hQ _).mpr ha.1
    have p : eqs (a⁻¹*x*a) ↔ eqs x := by
      change ICv.good S _ ↔ ICv.good S _
      rw [←hQ,←hQ]
      exact ⟨fun h => by simpa [mul_assoc] using Q.mul_mem (Q.mul_mem q h) (Q.inv_mem q),
        fun h => Q.mul_mem (Q.mul_mem (Q.inv_mem q) h) q⟩
    rw [p]
    change (_ ∧ j.inv*(a.inv*x.val*a.val)*j.val∈D) ↔ (_ ∧ j.inv*a.inv*x.val*(a.val*j.val)∈D)
    simp only [mul_assoc]
  refine ⟨a,e,ha,fun h => ⟨aid h,fun x => Subtype.ext (by rw [he,aid h];simp)⟩,haj,?_,alt,he,hK,?_,
    ICv.dc K K' e hK,by rw [hk,e.toHomeomorph.isCompact_preimage],by rw [hk,e.toHomeomorph.isOpen_preimage]⟩
  · have w (x : (M E)ˣ) (hx : eqs x) : (a*j).inv*x.val*(a*j).val∈D ↔ j.inv*x.val*j.val∈D :=
      ⟨fun h => ((hh x).mp ((alt x).mpr ⟨hx,h⟩)).2,fun h => ((alt x).mp ((hh x).mpr ⟨hx,h⟩)).2⟩
    exact ⟨fun h => ⟨hj,fun x hx => (w x hx).symm.trans (h.2 x hx)⟩,
      fun h => ⟨haj,fun x hx => (w x hx).trans (h.2 x hx)⟩⟩
  · intro x y
    rw [he]
    change a.val*x.val.val*(↑(a⁻¹) : M E) = a.val*j.val*y*(j.inv*(↑(a⁻¹) : M E)) ↔ _
    rw [←mul_assoc,Units.mul_left_inj]
    simp only [mul_assoc,Units.mul_right_inj]
