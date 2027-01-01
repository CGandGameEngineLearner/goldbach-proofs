import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Roots
import Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions

/- Equations over the base field. The specialization arguments for units adapt
   the integral-coefficient ICv.div proof from V4InnerChartChangeOverCompletions. -/
noncomputable section
namespace SCCut
open ICv
variable {B K R T : Type} [Field B] [IsAlgClosed B] [Field K] [CommRing R] [CommRing T]
variable {n : ℕ} {P : Subgroup (G (Fin n) B)} {H : Subgroup (G (Fin n) K)}
abbrev Pol (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Z (Fin n)) R
def value (f : B →+* R) (x : G (Fin n) R) (p : Pol n B) :=
  MvPolynomial.eval₂ f (coord x) p
def eqs (S : Finset (Pol n B)) (f : B →+* R) (x : G (Fin n) R) :=
  ∀ p ∈ S, value f x p = 0
omit [IsAlgClosed B] in
theorem tr (f : B →+* R) (e : R →+* T) (g : B →+* T) (he : e.comp f = g)
    (x : G (Fin n) R) (p : Pol n B) : e (value f x p) = value g (mp e x) p := by
  have hx : (fun i => e (coord x i)) = coord (mp e x) := by
    funext i
    unfold coord
    split <;> rfl
  change e (MvPolynomial.eval₂Hom f (coord x) p) = _
  rw [MvPolynomial.map_eval₂Hom,he,hx]
  rfl
theorem move (S : Finset (Pol n B)) (f : B →+* R) (e : R →+* T) (g : B →+* T)
    (he : e.comp f = g) (x : G (Fin n) R) (h : eqs S f x) : eqs S g (mp e x) :=
  fun p hp => by rw [← tr f e g he,h p hp,map_zero]
variable (S : Finset (Pol n B)) (f : B →+* K)
theorem spread (x y : G (Fin n) K) (hx : eqs S f x) (hy : eqs S f y)
    (p : Pol n B)
    (base : ∀ u v : G (Fin n) B, eqs S (RingHom.id B) u → eqs S (RingHom.id B) v →
        value (RingHom.id B) (u*v⁻¹) p = 0) : value f (x*y⁻¹) p = 0 := by
  classical
  by_contra he
  let := f.toAlgebra
  let t := value f (x*y⁻¹) p
  let D := insert t⁻¹ (Set.range (coord x) ∪ Set.range (coord y))
  let A := Algebra.adjoin B D
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_range _).union (Set.finite_range _)).insert _)
  let i := A.val.toRingHom
  let j := algebraMap B A
  have e : i.comp j = f := by ext; rfl
  obtain ⟨a,ha⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_range_self z))))
  obtain ⟨b,hb⟩ := ICv.lift A y (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self z))))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : eqs S j a := fun q hq => inj (by rw [tr j i f e,show mp i a = x from ha,hx q hq,map_zero])
  have bb : eqs S j b := fun q hq => inj (by rw [tr j i f e,show mp i b = y from hb,hy q hq,map_zero])
  obtain ⟨φ,hφ⟩ := SatakeData.alg_specialization B A
  have ef : φ.comp j = RingHom.id B := RingHom.ext hφ
  have m0 : φ (value j (a*b⁻¹) p) = 0 := by
    rw [tr j φ _ ef,map_mul,map_inv]
    exact base _ _ (move S j φ _ ef _ aa) (move S j φ _ ef _ bb)
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have r : value j (a*b⁻¹) p * u = 1 := inj (by
    rw [map_mul,tr j i f e,map_mul,map_inv,show mp i a = x from ha,show mp i b = y from hb,map_one]
    exact mul_inv_cancel₀ he)
  have z := congrArg φ r
  rw [map_mul,m0,zero_mul,map_one] at z
  exact zero_ne_one z
theorem group (hG : ∀ g, g∈P ↔ eqs S (RingHom.id B) g) :
    ∃ Q : Subgroup (G (Fin n) K), ∀ x,x∈Q ↔ eqs S f x := by
  have ho : eqs S f (1 : G (Fin n) K) := by
    simpa only [map_one] using move S (RingHom.id B) f f rfl 1 ((hG _).mp P.one_mem)
  have div {x y : G (Fin n) K} (hx : eqs S f x) (hy : eqs S f y) : eqs S f (x*y⁻¹) :=
    fun p hp => spread S f x y hx hy p (fun _ _ hu hv =>
      (hG _).mp (P.mul_mem ((hG _).mpr hu) (P.inv_mem ((hG _).mpr hv))) p hp)
  have inv {x : G (Fin n) K} (h : eqs S f x) : eqs S f x⁻¹ := by simpa using div ho h
  let Q : Subgroup (G (Fin n) K) :=
    { carrier := {x | eqs S f x}
      one_mem' := ho
      inv_mem' := fun h => inv h
      mul_mem' := fun a b => by simpa using div a (inv b) }
  exact ⟨Q,fun _ => Iff.rfl⟩
theorem vup (hG : ∀ g, g∈P ↔ eqs S (RingHom.id B) g) (hH : ∀ g, g∈H ↔ eqs S f g)
    (p : Pol n B) (hp : ∀ x∈P, MvPolynomial.eval (coord x) p = 0) :
    ∀ x∈H, value f x p = 0 := by
  intro x hx
  have h := spread S f x 1 ((hH _).mp hx) ((hH _).mp H.one_mem) p
    (fun _ _ hu hv => hp _ (P.mul_mem ((hG _).mpr hu) (P.inv_mem ((hG _).mpr hv))))
  simpa using h


theorem peval (e : R →+* T) (x : G (Fin n) R) (p : Pol n R) :
    e (MvPolynomial.eval (coord x) p) =
      MvPolynomial.eval (coord (mp e x)) (MvPolynomial.map e p) := by
  have hx : (fun i => e (coord x i)) = coord (mp e x) := by
    funext i
    unfold coord
    split <;> rfl
  change e (MvPolynomial.eval₂Hom (RingHom.id R) (coord x) p) = _
  rw [MvPolynomial.map_eval₂Hom,hx,MvPolynomial.eval_map]
  rfl
omit [IsAlgClosed B] in
theorem cmp (j : B →+* R) (e : R →+* T) (g : B →+* T) (he : e.comp j = g)
    (x : G (Fin n) B) : mp e (mp j x) = mp g x := by
  apply Units.ext
  ext a b
  exact DFunLike.congr_fun he (x.val a b)
def van {R : Type} [CommRing R] (U : Subgroup (G (Fin n) R)) (p : Pol n R) :=
  ∀ x∈U, MvPolynomial.eval (coord x) p = 0
theorem asc (hG : ∀ g, g∈P ↔ eqs S (RingHom.id B) g) (hH : ∀ g, g∈H ↔ eqs S f g) :
    ∀ g∈P, mp f g ∈ H :=
  fun g hg => (hH _).mpr (move S _ f _ rfl g ((hG _).mp hg))
omit [IsAlgClosed B] in
theorem closed (hH : ∀ g, g∈H ↔ eqs S f g) :
    ∀ x : G (Fin n) K, (∀ p, van H p → MvPolynomial.eval (coord x) p = 0) → x ∈ H := by
  intro x hx
  apply (hH _).mpr
  intro p hp
  unfold value
  rw [MvPolynomial.eval₂_eq_eval_map]
  apply hx
  intro y hy
  rw [MvPolynomial.eval_map]
  exact (hH _).mp hy p hp
set_option maxHeartbeats 1850000 in
theorem integral (hG : ∀ g, g∈P ↔ eqs S (RingHom.id B) g) (hH : ∀ g, g∈H ↔ eqs S f g)
    (h : ∀ p q,van P (p*q) → van P p ∨ van P q) :
    ∀ p q,van H (p*q) → van H p ∨ van H q := by
  classical
  intro p q hpq
  by_contra! hn
  obtain ⟨hnp,hnq⟩ := hn
  unfold van at hnp hnq
  push Not at hnp hnq
  obtain ⟨x,hx,ex⟩ := hnp
  obtain ⟨y,hy,ey⟩ := hnq
  let := f.toAlgebra
  let u := MvPolynomial.eval (coord x) p * MvPolynomial.eval (coord y) q
  let W : Set K := (Set.range (coord x) ∪ Set.range (coord y)) ∪
    ((p.coeffs : Set K) ∪ (q.coeffs : Set K))
  let A := Algebra.adjoin B (insert u⁻¹ W)
  have hw : W.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    (p.coeffs.finite_toSet.union q.coeffs.finite_toSet)
  have : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite (hw.insert _)
  let i := A.val.toRingHom
  let j := algebraMap B A
  have e : i.comp j = f := by ext; rfl
  have m : ∀ z ∈ W, z ∈ A := fun z hz => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hz)
  obtain ⟨a,ha⟩ := ICv.lift A x (fun z => m _ (.inl (.inl (Set.mem_range_self z))))
  obtain ⟨b,hb⟩ := ICv.lift A y (fun z => m _ (.inl (.inr (Set.mem_range_self z))))
  obtain ⟨v,hv⟩ : p ∈ Set.range (MvPolynomial.map i) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (fun z hz => ⟨⟨z,m z (.inr (.inl hz))⟩,rfl⟩)
  obtain ⟨w,hw'⟩ : q ∈ Set.range (MvPolynomial.map i) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (fun z hz => ⟨⟨z,m z (.inr (.inr hz))⟩,rfl⟩)
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : eqs S j a := fun q hq => inj (by rw [tr j i f e,show mp i a = x from ha,(hH _).mp hx q hq,map_zero])
  have bb : eqs S j b := fun q hq => inj (by rw [tr j i f e,show mp i b = y from hb,(hH _).mp hy q hq,map_zero])
  obtain ⟨φ,hφ⟩ := SatakeData.alg_specialization B A
  have ef : φ.comp j = RingHom.id B := RingHom.ext hφ
  have hz : van P (MvPolynomial.map φ v * MvPolynomial.map φ w) := by
    intro z hZ
    have hg := asc S f hG hH z hZ
    have hd : MvPolynomial.eval (coord (mp j z)) (v*w) = 0 := by
      apply inj
      rw [peval,cmp j i f e,map_mul,hv,hw',hpq _ hg,map_zero]
    have hd' := congrArg φ hd
    rw [peval,cmp j φ _ ef,map_mul,map_zero] at hd'
    exact hd'
  have eh : φ (MvPolynomial.eval (coord a) v * MvPolynomial.eval (coord b) w) = 0 := by
    rw [map_mul,peval,peval]
    rcases h _ _ hz with hp|hq
    · rw [hp _ ((hG _).mpr (move S j φ _ ef _ aa)),zero_mul]
    · rw [hq _ ((hG _).mpr (move S j φ _ ef _ bb)),mul_zero]
  let c : A := ⟨u⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hh : (MvPolynomial.eval (coord a) v * MvPolynomial.eval (coord b) w) * c = 1 := by
    apply inj
    rw [map_mul,map_mul,peval,peval,show mp i a = x from ha,show mp i b = y from hb,hv,hw',map_one]
    exact mul_inv_cancel₀ (mul_ne_zero ex ey)
  have he := congrArg φ hh
  rw [map_mul,eh,zero_mul,map_one] at he
  exact zero_ne_one he
end SCCut
end

namespace SCNorm
noncomputable section

variable {B K : Type} [Field B] [Field K] {n : ℕ}
  {G : Subgroup (ICv.G (Fin n) B)} {H : Subgroup (ICv.G (Fin n) K)}
  (S : Finset (MvPolynomial (ICv.Z (Fin n)) B)) (f : B →+* K)
  (hG : ∀ g, g ∈ G ↔ ∀ h ∈ S, MvPolynomial.eval₂ (RingHom.id B) (ICv.coord g) h = 0)
  (hH : ∀ g, g ∈ H ↔ ∀ h ∈ S, MvPolynomial.eval₂ f (ICv.coord g) h = 0)
  (hN : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n=0) → N=⊥)

lemma natural {A T : Type} [CommRing A] [CommRing T] (η : A →+* T)
    (ι : B →+* A) (φ : B →+* T) (hη : ∀ a, η (ι a) = φ a)
    (g : ICv.G (Fin n) A) (P : MvPolynomial (ICv.Z (Fin n)) B) :
    η (MvPolynomial.eval₂ ι (ICv.coord g) P) =
      MvPolynomial.eval₂ φ (ICv.coord (ICv.mp η g)) P := by
  have e : η.comp ι = φ := RingHom.ext hη
  have hc : η ∘ ICv.coord g = ICv.coord (ICv.mp η g) := by
    funext i
    simp only [Function.comp_apply, ICv.coord]
    split <;> rfl
  rw [MvPolynomial.eval₂_comp_left, e, hc]

include hG hH hN in
set_option maxHeartbeats 1900000 in
lemma contracted {A : Type} [CommRing A] (ι : B →+* A) (η : A →+* K)
    (ψ : A →+* B) (hi : Function.Injective η) (hη : ∀ a, η (ι a) = f a)
    (hψ : ∀ a, ψ (ι a) = a) (N : Subgroup H) (hn : N.Normal)
    (hu : ∀ g ∈ N, (g.val.val - 1)^n=0) (x : ICv.G (Fin n) A)
    (hx : ICv.mp η x ∈ N.map H.subtype) : ICv.mp ψ x = 1 := by
  let Q := (N.map H.subtype).comap (ICv.mp η)
  let P := (Q.map (ICv.mp ψ)).comap G.subtype
  have NormalP : P.Normal := by
    constructor
    intro z hz g
    change z.val ∈ Q.map (ICv.mp ψ) at hz
    obtain ⟨u,hu',e⟩ := hz
    let y := ICv.mp ι g.val
    have hy : ICv.mp ψ y = g.val := by
      apply Units.ext
      ext i j
      exact hψ _
    have hyH : ICv.mp η y ∈ H := by
      apply (hH _).mpr
      intro h hh
      rw [← natural η ι f hη, ← natural ι (RingHom.id B) ι (fun _ => rfl),
        (hG _).mp g.property h hh, map_zero, map_zero]
    change g.val * z.val * g.val⁻¹ ∈ Q.map (ICv.mp ψ)
    refine ⟨y * u * y⁻¹, ?_, by rw [map_mul, map_mul, map_inv, e, hy]⟩
    change ICv.mp η u ∈ N.map H.subtype at hu'
    obtain ⟨v,hv,ev⟩ := hu'
    change ICv.mp η (y * u * y⁻¹) ∈ N.map H.subtype
    rw [map_mul, map_mul, map_inv, ← ev]
    exact ⟨_, hn.conj_mem v hv ⟨_,hyH⟩, rfl⟩
  have unP : ∀ g ∈ P, (g.val.val-1)^n=0 := by
    intro g hg
    change g.val ∈ Q.map (ICv.mp ψ) at hg
    obtain ⟨u,hu',e⟩ := hg
    change ICv.mp η u ∈ N.map H.subtype at hu'
    obtain ⟨v,hv,ev⟩ := hu'
    have inj : Function.Injective (η.mapMatrix : ICv.M (Fin n) A →+* ICv.M (Fin n) K) :=
      fun _ _ h => Matrix.ext fun i j => hi (congrArg (fun m => m i j) h)
    have hzero : (u.val-1)^n=0 := by
      apply inj
      rw [map_zero, map_pow, map_sub, map_one]
      change ((ICv.mp η u).val - 1)^n=0
      rw [←ev]
      exact hu v hv
    rw [←e]
    have he := congrArg (ψ.mapMatrix : ICv.M (Fin n) A →+* ICv.M (Fin n) B) hzero
    rw [map_zero, map_pow, map_sub, map_one] at he
    exact he
  have xG : ICv.mp ψ x ∈ G := by
    obtain ⟨v,_,ev⟩ := hx
    have hv : ICv.mp η x ∈ H := ev ▸ v.property
    apply (hG _).mpr
    intro h hh
    have hzero : MvPolynomial.eval₂ ι (ICv.coord x) h = 0 := by
      apply hi
      rw [natural η ι f hη, map_zero]
      exact (hH _).mp hv h hh
    rw [← natural ψ ι (RingHom.id B) hψ, hzero, map_zero]
  have hmem : (⟨_,xG⟩ : G) ∈ P := show ICv.mp ψ x ∈ Q.map (ICv.mp ψ) from ⟨x,hx,rfl⟩
  rw [hN P NormalP unP, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

include hG hH hN in
set_option maxHeartbeats 1900000 in
lemma ascend [IsAlgClosed B] :
    ∀ N : Subgroup H, N.Normal → (∀ g ∈ N, (g.val.val-1)^n=0) → N=⊥ := by
  intro N hn hu
  apply eq_bot_iff.mpr
  intro x hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  ext i j
  change x.val.val i j = (1 : ICv.M (Fin n) K) i j
  by_contra hne
  let := f.toAlgebra
  let t := x.val.val i j - (1 : ICv.M (Fin n) K) i j
  let D₀ := insert t⁻¹ (Set.range (ICv.coord x.val))
  let A := Algebra.adjoin B D₀
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let η := A.val.toRingHom
  have inj : Function.Injective η := fun _ _ h => Subtype.ext h
  obtain ⟨y,hy⟩ := ICv.lift A x.val (fun p => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_range_self p)))
  have hval : η (y.val i j) = x.val.val i j :=
    congrArg (fun g : ICv.G (Fin n) K => g.val i j) hy
  obtain ⟨ψ,hψ⟩ := SatakeData.alg_specialization B A
  have hp : ICv.mp ψ y = 1 := contracted S f hG hH hN (algebraMap B A) η ψ inj
    (fun _ => rfl) hψ N hn hu y ⟨x,hx,hy.symm⟩
  let d : A := y.val i j - (1 : ICv.M (Fin n) A) i j
  let e : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hd : η d = t := by
    unfold d
    rw [map_sub,hval,SatakeData.map_identity_entry]
  have hde : d * e = 1 := by
    apply inj
    rw [map_mul,map_one,hd]
    exact mul_inv_cancel₀ (show t ≠ 0 from sub_ne_zero.mpr hne)
  have hp' : ψ d = 0 := by
    unfold d
    rw [map_sub,SatakeData.map_identity_entry,sub_eq_zero]
    exact congrArg (fun g : ICv.G (Fin n) B => g.val i j) hp
  have he := congrArg ψ hde
  rw [map_mul,hp',zero_mul,map_one] at he
  exact zero_ne_one he

end
end SCNorm

namespace SCP
noncomputable section
open MvPolynomial Orbit4
variable {B K : Type} [Field B] [Field K] {I:Type} {n r:ℕ}
  {G:Subgroup (Sq B n)ˣ} {H:Subgroup (Sq K n)ˣ}

section Lin
variable [Algebra B K]

lemma proj_mul (L:K →ₗ[B] B) (x:B) (y:K) : L (algebraMap B K x*y) = x*L y := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

lemma pull (L:K →ₗ[B] B) (P:MvPolynomial I K) :
    ∃ Q:MvPolynomial I B,
      (∀ x:I→B,eval x Q = L (eval (fun i => algebraMap B K (x i)) P)) ∧
      (∀ x v:I→B,jet x v Q = L (jet (fun i => algebraMap B K (x i))
        (fun i => algebraMap B K (v i)) P)) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨C (L z),fun _ => ?_,fun _ _ => ?_⟩
    · rw [eval_C,eval_C]
    rw [jet_C,jet_C,map_zero]
  | add p q ip iq =>
    obtain ⟨a,ha,ha'⟩ := ip
    obtain ⟨b,hb,hb'⟩ := iq
    refine ⟨a+b,fun x => ?_,fun x v => ?_⟩
    · rw [map_add,map_add,map_add,ha,hb]
    rw [jet_add,jet_add,map_add,ha',hb']
  | mul_X p i ip =>
    obtain ⟨a,ha,ha'⟩ := ip
    refine ⟨a*X i,fun x => ?_,fun x v => ?_⟩
    · rw [map_mul,map_mul,eval_X,eval_X,ha,mul_comm,mul_comm _ (algebraMap B K _),proj_mul]
    rw [jet_mul,jet_mul,jet_X,jet_X,eval_X,eval_X,map_add,ha,ha']
    congr 1
    · rw [mul_comm,mul_comm _ (algebraMap B K _),proj_mul]
    rw [mul_comm,mul_comm _ (algebraMap B K _),proj_mul]

lemma push (L:K →ₗ[B] B) (x:I→B) (v:I→K) (P:MvPolynomial I B) :
    jet x (fun i => L (v i)) P =
      L (jet (fun i => algebraMap B K (x i)) v (MvPolynomial.map (algebraMap B K) P)) := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [map_C,jet_C,jet_C,map_zero]
  | add p q ip iq => rw [map_add,jet_add,jet_add,ip,iq,map_add]
  | mul_X p i ip =>
    have h : eval (fun i => algebraMap B K (x i)) (MvPolynomial.map (algebraMap B K) p) =
        algebraMap B K (eval x p) := by
      rw [eval_map]
      exact (hom_eval₂ p (RingHom.id B) (algebraMap B K) x).symm
    rw [map_mul,map_X,jet_mul,jet_mul,jet_X,jet_X,eval_X,eval_X,map_add,h,proj_mul,ip]
    rw [mul_comm _ (x i),mul_comm _ (algebraMap B K _),proj_mul]
end Lin

lemma base_map (f:B→+*K) :
    (fun i => f (base B n i)) = base K n := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [base,point,Matrix.one_apply,apply_ite f]

set_option maxHeartbeats 750000 in
lemma pin_iff (f:B →+* K)
    (hg:∀ g∈G,ICv.mp f g ∈ H)
    (hv:∀ p:MvPolynomial (Idx n) B, (∀ g∈G,eval (point g) p=0) →
      ∀ x∈H,eval₂ f (point x) p=0)
    (w:Fin n→Fin r→ℤ) (a:Fin r→ℤ) :
    (∃ A,pinning G w a A) ↔ ∃ A,pinning H w a A := by
  let := f.toAlgebra
  constructor
  · rintro ⟨A,hA,hw,hj⟩
    refine ⟨A.map f,?_,?_,?_⟩
    · intro h
      apply hA
      ext i j
      apply f.injective
      simpa using congrArg (fun T:Sq K n => T i j) h
    · intro i j h
      exact hw i j (fun e => h (by simp [e]))
    intro P hP
    by_contra hn
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero B hn
    obtain ⟨Q,hQ,hQ'⟩ := pull L P
    have van : ∀ x∈G,eval (point x) Q = 0 := by
      intro x hx
      rw [hQ]
      have h : (fun i => algebraMap B K (point x i)) = point (ICv.mp f x) := by
        funext i
        unfold point
        split <;> rfl
      rw [h,hP _ (hg x hx),map_zero]
    have hd : (fun i => algebraMap B K (dir A i)) = dir (A.map f) := by
      change (fun i => f (dir A i)) = _
      funext i
      rcases i with ⟨b,i,j⟩
      cases b <;> simp [dir]
    have e := hj Q van
    rw [hQ',base_map,hd] at e
    exact hL e
  rintro ⟨A,hA,hw,hj⟩
  obtain ⟨i,j,hij⟩ : ∃ i j,A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero B hij
  refine ⟨A.map L,?_,?_,?_⟩
  · intro e
    exact hL (congrArg (fun T:Sq B n => T i j) e)
  · intro i j h
    exact hw i j (fun e => h (by simp [e]))
  intro P hP
  have van : ∀ x∈H,eval (point x) (MvPolynomial.map (algebraMap B K) P) = 0 := by
    intro x hx
    rw [eval_map]
    exact hv _ hP x hx
  have hd : dir (A.map L) = fun i => L (dir A i) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [dir]
  rw [hd,push,base_map,hj _ van,map_zero]

end
end SCP

noncomputable section
namespace SCTorus
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {n r : ℕ} {B K : Type} [Field B] [Field K]
  {G : Subgroup (M B n)ˣ} {H : Subgroup (M K n)ˣ}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

set_option maxHeartbeats 1850000 in
lemma extA [IsAlgClosed B] [Algebra B K] {s : Set K} (hs : s.Finite)
    {x y : Algebra.adjoin B s}
    (h : ∀ φ : Algebra.adjoin B s →+* B,
      (∀ c, φ (algebraMap B _ c) = c) → φ x = φ y) : x=y := by
  let A := Algebra.adjoin B s
  by_contra hn
  let z := x.val - y.val
  let C := Algebra.adjoin B (insert z⁻¹ s)
  have : Algebra.FiniteType B C := Algebra.FiniteType.adjoin_of_finite (hs.insert _)
  obtain ⟨ψ,hψ⟩ := alg_specialization B C
  let ι : A →ₐ[B] C := Subalgebra.inclusion (Algebra.adjoin_mono (Set.subset_insert _ _))
  have eq := h (ψ.comp ι.toRingHom) (fun c => by
    change ψ (ι (algebraMap B A c)) = c
    rw [ι.commutes,hψ])
  let e : C := ⟨z⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hu : (ι x - ι y) * e = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (show z ≠ 0 from sub_ne_zero.mpr (fun h => hn (Subtype.ext h)))
  have he := congrArg ψ hu
  change ψ (ι x) = ψ (ι y) at eq
  rw [map_mul,map_sub,eq,sub_self,zero_mul,map_one] at he
  exact zero_ne_one he

def cut (S : Finset (MvPolynomial (Bi n) B)) {R : Type} [CommRing R]
    (f : B →+* R) (x : (M R n)ˣ) := ∀ p∈S,MvPolynomial.eval₂ f (ICv.coord x) p = 0

set_option maxHeartbeats 1850000 in
lemma eval_map {R T : Type} [CommRing R] [CommRing T]
    (e : R →+* T) (f:B →+* R) (x:(M R n)ˣ) (p:MvPolynomial (Bi n) B) :
    e (MvPolynomial.eval₂ f (ICv.coord x) p) =
      MvPolynomial.eval₂ (e.comp f) (ICv.coord (ICv.mp e x)) p := by
  have he : (fun i => e (ICv.coord x i)) = ICv.coord (ICv.mp e x) := by
    funext i
    unfold ICv.coord
    split <;> rfl
  rw [show MvPolynomial.eval₂ f (ICv.coord x) p =
    MvPolynomial.eval₂Hom f (ICv.coord x) p from rfl,MvPolynomial.map_eval₂Hom,he]
  rfl

variable (S : Finset (MvPolynomial (Bi n) B)) (f : B →+* K)
  (hG : ∀ g,g ∈ G ↔ cut S (RingHom.id B) g)
  (hH : ∀ g,g ∈ H ↔ cut S f g)

include hG hH in
set_option maxHeartbeats 1850000 in
lemma up {x:(M B n)ˣ} (hx : x∈G) : ICv.mp f x ∈ H := by
  apply (hH _).mpr
  intro p hp
  simpa using (eval_map f (RingHom.id B) x p).symm.trans
    ((congrArg f ((hG x).mp hx p hp)).trans (map_zero f))

include hG hH in
set_option maxHeartbeats 1850000 in
lemma down [Algebra B K] (hf:algebraMap B K=f) {A:Subalgebra B K} {x:(M K n)ˣ}
    (hx:x∈H) {y:(M A n)ˣ} (hy:ICv.mp A.val.toRingHom y=x)
    (φ:A →+* B) (hφ:∀ c,φ (algebraMap B A c)=c) : ICv.mp φ y ∈ G := by
  apply (hG _).mpr
  intro p hp
  have he : MvPolynomial.eval₂ (algebraMap B A) (ICv.coord y) p = 0 := by
    apply (show Function.Injective A.val.toRingHom from fun _ _ e => Subtype.ext e)
    rw [eval_map,hy,map_zero]
    change MvPolynomial.eval₂ (algebraMap B K) _ p = 0
    rw [hf]
    exact (hH x).mp hx p hp
  have he' := eval_map φ (algebraMap B A) y p
  rw [he,map_zero,show φ.comp (algebraMap B A) = RingHom.id B from RingHom.ext hφ] at he'
  exact he'.symm
end SCTorus
end

noncomputable section
namespace SCTorus
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {n r : ℕ} {B K : Type} [Field B] [Field K]
  {G : Subgroup (M B n)ˣ} {H : Subgroup (M K n)ˣ}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
variable (S : Finset (MvPolynomial (Bi n) B)) (f : B →+* K)
  (hG : ∀ g,g ∈ G ↔ cut S (RingHom.id B) g)
  (hH : ∀ g,g ∈ H ↔ cut S f g)
set_option maxHeartbeats 1850000 in
lemma p_ext {x y : Lattice r} (h : ∀ a, pairing x a = pairing y a) : x=y := by
  funext i
  simpa [pairing,Pi.single_apply] using h (Pi.single i 1)

variable {k:Type} [Field k] {u:Fin n → Lattice r} {a b:Lattice r}
set_option maxHeartbeats 1850000 in
lemma reflect_matrix [Infinite k] (x : (M k n)ˣ) :
    (∀ t : Fin r → kˣ, x.val * tor u t * x.inv = tor u (reflectParam a b t)) ↔
    (∀ i j, x.val i j ≠ 0 → u j = u i - pairing (u i) b • a) := by
  constructor
  · intro he i j hij
    apply p_ext
    intro y
    rw [pairing_sub,pair_flip (_ • a),pair_right_smul,pair_flip y]
    apply zpow_eq_ext (k:=k)
    intro c
    let t : Fin r → kˣ := fun l => c ^ y l
    have hm : x.val * tor u t = tor u (reflectParam a b t) * x.val := by
      rw [← he,Matrix.mul_assoc,x.inv_val,mul_one]
    have hχ : chi t (u j) = chi (reflectParam a b t) (u i) := by
      apply Units.ext
      have h0 := congrArg (fun z : M k n => z i j) hm
      change (x.val * tor u t) i j = (tor u (reflectParam a b t) * x.val) i j at h0
      rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (x.val i j)] at h0
      exact mul_right_cancel₀ hij h0
    rw [chi_reflect] at hχ
    simp only [t,chi_pow] at hχ
    rw [← zpow_mul,div_eq_mul_inv,← zpow_sub,mul_comm (pairing a y)] at hχ
    exact congrArg Units.val hχ
  · intro hs t
    have hm : x.val * tor u t = tor u (reflectParam a b t) * x.val := by
      ext i j
      rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (x.val i j)]
      by_cases hij : x.val i j = 0
      · rw [hij,mul_zero,mul_zero]
      rw [hs i j hij,chi_reflect]
      have he : chi t (u i - pairing (u i) b • a) = chi t (u i) / chi t a ^ pairing (u i) b := by
        simp only [chi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zpow_sub,
          ← div_eq_mul_inv,Finset.prod_div_distrib,← Finset.prod_zpow]
        congr 1
        apply Finset.prod_congr rfl
        intro l _
        rw [← zpow_mul,mul_comm]
      rw [he]
    rw [hm,Matrix.mul_assoc,x.val_inv,mul_one]

set_option maxHeartbeats 1850000 in
lemma comm_iff [Infinite k] (x:(M k n)ˣ) :
    (∀ t : Fin r → kˣ, Commute x.val (tor u t)) ↔ (∀ i j,x.val i j ≠ 0 → u j = u i) := by
  have he : reflectParam (0:Lattice r) 0 (k:=k) = id := by
    funext z i
    simp [reflectParam]
  have hm := reflect_matrix (a:=(0:Lattice r)) (b:=0) (u:=u) x
  simp only [he,id_eq,smul_zero,sub_zero] at hm
  rw [←hm]
  constructor
  · intro h t
    rw [(h t).eq,Matrix.mul_assoc,x.val_inv,mul_one]
  · intro h t
    change x.val * tor u t = tor u t * x.val
    conv => rhs; rw [←h t,Matrix.mul_assoc,x.inv_val,mul_one]

include hG hH in
set_option maxHeartbeats 1850000 in
lemma reflection [IsAlgClosed B] [IsAlgClosed K] (w:Fin n→Lattice r) (a b:Lattice r) :
    (∃ g ∈ G,∀ t:Fin r → Bˣ,g.val * tor w t * g.inv = tor w (reflectParam a b t)) ↔
    (∃ g ∈ H,∀ t:Fin r → Kˣ,g.val * tor w t * g.inv = tor w (reflectParam a b t)) := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨_,up S f hG hH hx,(reflect_matrix _).mpr ?_⟩
    intro i j hij
    exact (reflect_matrix x).mp he i j (fun e => hij ((congrArg f e).trans (map_zero f)))
  · rintro ⟨x,hx,he⟩
    let := f.toAlgebra
    let A := Algebra.adjoin B (Set.range (ICv.coord x))
    have : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
    obtain ⟨y,hy⟩ := ICv.lift A x (fun p => Algebra.subset_adjoin (Set.mem_range_self p))
    obtain ⟨φ,hφ⟩ := alg_specialization B A
    refine ⟨_,down S f hG hH rfl hx hy φ hφ,(reflect_matrix _).mpr ?_⟩
    intro i j hij
    apply (reflect_matrix x).mp he i j
    intro hj
    have h0 : (y.val i j).val = x.val i j := congrArg (fun g:(M K n)ˣ=>g.val i j) hy
    exact hij ((congrArg φ (show y.val i j = 0 from Subtype.ext (h0.trans hj))).trans (map_zero φ))
end SCTorus
end

noncomputable section
namespace SCTorus
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {n r : ℕ} {B K : Type} [Field B] [Field K]
  {G : Subgroup (M B n)ˣ} {H : Subgroup (M K n)ˣ}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
variable (S : Finset (MvPolynomial (Bi n) B)) (f : B →+* K)
  (hG : ∀ g,g ∈ G ↔ cut S (RingHom.id B) g)
  (hH : ∀ g,g ∈ H ↔ cut S f g)

variable {R T : Type} [CommRing R] [CommRing T]

def uc (t : Fin r → Rˣ) (x : Lattice r) := ∏ i,t i ^ x i

def um (f:R →+* T) : Rˣ →* Tˣ := Units.map f.toMonoidHom

set_option maxHeartbeats 1850000 in
lemma map_uc (e:R →+* T) (t:Fin r→Rˣ) (x:Lattice r) :
    um e (uc t x) = uc (fun i => um e (t i)) x := by
  simp [uc,map_prod,map_zpow]

def ut (w:Fin n→Lattice r) (t:Fin r→Rˣ) : (M R n)ˣ where
  val := Matrix.diagonal (fun i => (uc t (w i)).val)
  inv := Matrix.diagonal (fun i => (uc t (w i)).inv)
  val_inv := by rw [Matrix.diagonal_mul_diagonal];simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal];simp

set_option maxHeartbeats 1850000 in
lemma map_ut (e:R →+* T) (w:Fin n→Lattice r) (t:Fin r→Rˣ) :
    ICv.mp e (ut w t) = ut w (fun i => um e (t i)) := by
  apply Units.ext
  ext i j
  change e ((ut w t).val i j) = _
  simp only [ut,Matrix.diagonal_apply]
  split
  · exact congrArg Units.val (map_uc _ _ _)
  · exact map_zero e

include hG hH in
set_option maxHeartbeats 1850000 in
lemma tor_in [IsAlgClosed B] (hg:model G w D) :
    ∀ t:Fin r → Kˣ, ∃ g∈H,g.val = tor w t := by
  intro t
  let := f.toAlgebra
  let s := Set.range (fun i => (t i).val) ∪ Set.range (fun i => (t i).inv)
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let A := Algebra.adjoin B s
  let y : Fin r → Aˣ := fun i =>
    ⟨⟨(t i).val,Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)⟩,
      ⟨(t i).inv,Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)⟩,
      Subtype.ext (t i).val_inv,Subtype.ext (t i).inv_val⟩
  have hy : ICv.mp A.val.toRingHom (ut w y) = ut w t := by
    rw [map_ut]
    exact congrArg (ut w) (funext fun i => Units.ext rfl)
  refine ⟨ut w t,(hH _).mpr ?_,rfl⟩
  intro p hp
  have he : MvPolynomial.eval₂ (algebraMap B A) (ICv.coord (ut w y)) p = 0 := by
    apply extA hs
    intro φ hφ
    rw [eval_map,map_zero,map_ut,
      show φ.comp (algebraMap B A) = RingHom.id B from RingHom.ext hφ]
    obtain ⟨g,hg',e⟩ := hg.2.2.2.2.1 (fun i => um φ (y i))
    have h1 : g = ut w (fun i => um φ (y i)) := Units.ext e
    rw [←h1]
    exact (hG g).mp hg' p hp
  have h2 := congrArg A.val.toRingHom he
  rw [eval_map,hy,map_zero] at h2
  exact h2

end SCTorus
end

noncomputable section
namespace SCTorus
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {n r : ℕ} {B K : Type} [Field B] [Field K]
  {G : Subgroup (M B n)ˣ} {H : Subgroup (M K n)ˣ}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
variable (S : Finset (MvPolynomial (Bi n) B)) (f : B →+* K)
  (hG : ∀ g,g ∈ G ↔ cut S (RingHom.id B) g)
  (hH : ∀ g,g ∈ H ↔ cut S f g)

include hG hH in
set_option maxHeartbeats 1850000 in
lemma tor_cen [IsAlgClosed B] [IsAlgClosed K] (hg:model G w D) :
    ∀ g∈H,(∀ t:Fin r → Kˣ,Commute g.val (tor w t)) → ∃ t,g.val = tor w t := by
  intro x hx hc
  let := f.toAlgebra
  let s := Set.range (ICv.coord x)
  have hs : s.Finite := Set.finite_range _
  let A := Algebra.adjoin B s
  obtain ⟨y,hy⟩ := ICv.lift A x (fun p => Algebra.subset_adjoin (Set.mem_range_self p))
  have hval (i j) : (y.val i j).val = x.val i j :=
    congrArg (fun g:(M K n)ˣ => g.val i j) hy
  have spec (φ:A →+* B) (hφ:∀ c,φ (algebraMap B A c)=c) :
      ∃ t:Fin r → Bˣ,(ICv.mp φ y).val = tor w t := by
    apply hg.2.2.2.2.2.1 _ (down S f hG hH rfl hx hy φ hφ)
    apply (comm_iff _).mpr
    intro i j hij
    apply (comm_iff x).mp hc i j
    intro hj
    exact hij ((congrArg φ (show y.val i j = 0 from Subtype.ext ((hval i j).trans hj))).trans
      (map_zero φ))
  have hd : y.val = Matrix.diagonal (fun i => y.val i i) := by
    apply Matrix.ext
    intro i j
    by_cases he : i=j
    · subst j; rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ he]
    apply extA hs
    intro φ hφ
    obtain ⟨t,ht⟩ := spec φ hφ
    rw [map_zero]
    change (ICv.mp φ y).val i j = 0
    rw [ht,tor,Matrix.diagonal_apply_ne _ he]
  have hi (i:Fin n) : y.val i i * y.inv i i = 1 := by
    have e : (y.val * y.inv) i i = (1:M A n) i i :=
      congrArg (fun g:M A n => g i i) y.val_inv
    rw [hd,Matrix.diagonal_mul,Matrix.one_apply_eq] at e
    exact e
  let v : Fin n → Aˣ := fun i =>
    ⟨y.val i i,y.inv i i,hi i,(mul_comm _ _).trans (hi i)⟩
  choose c hc' using fun j:Fin r => hg.2.2.2.1 (Pi.single j 1)
  let u := fun j => uc v (c j)
  have form (φ:A →+* B) (hφ:∀ a,φ (algebraMap B A a)=a) :
      ICv.mp φ y = ICv.mp φ (ut w u) := by
    obtain ⟨t,ht⟩ := spec φ hφ
    have hdiag (i) : um φ (v i) = chi t (w i) := by
      apply Units.ext
      change (ICv.mp φ y).val i i = _
      rw [ht,tor,Matrix.diagonal_apply_eq]
    have eq : (fun j => um φ (u j)) = t := by
      funext j
      unfold u
      rw [map_uc]
      simp only [hdiag]
      change (∏ i,chi t (w i) ^ c j i) = t j
      rw [←chi_combo,←show (Pi.single j 1 : Lattice r) = _ from funext (hc' j)]
      simp [chi,Pi.single_apply]
    rw [map_ut,eq]
    exact Units.ext ht
  have he : y = ut w u := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply extA hs
    intro φ hφ
    exact congrArg (fun g:(M B n)ˣ => g.val i j) (form φ hφ)
  rw [he,map_ut] at hy
  exact ⟨_,congrArg Units.val hy.symm⟩
end SCTorus
end

set_option maxHeartbeats 1900000 in
theorem Conjectures.LanglandsBridges.V4SplitModelScalarExtension : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∀ (n:ℕ) (w:Fin n → X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) B)),
    let cut:=fun {K:Type} [Field K] (f:B →+* K) (g:(M K n)ˣ)=>
      ∀ h∈S,MvPolynomial.eval₂ f (coord g.val g.inv) h=0
    0 < n → model G w D → (∀ g, g∈G ↔ cut (RingHom.id B) g) →
    ∀ (K:Type) [Field K] [IsAlgClosed K] (f:B →+* K),
    ∃ H:Subgroup (M K n)ˣ, model H w D ∧ (∀ g, g∈H ↔ cut f g)) := by
  classical
  intro r B hB haB J X pair D M Z ev T coord pin model n w G S cut hn hm hG K hK haK f
  have hg : SatakeData.model G w D := hm
  obtain ⟨H,hH⟩ := SCCut.group (P:=G) S f hG
  refine ⟨H,?_,hH⟩
  change SatakeData.model H w D
  refine ⟨SCCut.integral (P:=G) S f hG hH hg.1, SCCut.closed S f hH,
    SCNorm.ascend (G:=G) S f hG hH hg.2.2.1, hg.2.2.2.1,
    SCTorus.tor_in (G:=G) S f hG hH hg, ?_, ?_⟩
  swap
  · intro a b
    have pa := SCP.pin_iff f (SCCut.asc (P:=G) S f hG hH) (SCCut.vup (P:=G) S f hG hH) w a
    have ra : SatakeData.root G w a ↔ SatakeData.root H w a := and_congr Iff.rfl pa
    exact (hg.2.2.2.2.2.2 a b).trans (and_congr ra
      (and_congr Iff.rfl (SCTorus.reflection (G:=G) (H:=H) S f hG hH w a b)))
  exact SCTorus.tor_cen (G:=G) S f hG hH hg
