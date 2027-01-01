import Mathlib
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Instability
import Conjectures.LanglandsBridges.BridgeV1WeylSatakeInvariantAlgebra
import Conjectures.LanglandsBridges.SatakeInvariantSpectrumLift

namespace Spherical
open SatakeSection DoubleCoset
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V}

set_option maxHeartbeats 3000000 in
lemma shift {f : H → ℂ} (hf : ∀ x t, t ∈ K → f (x*t) = f x)
    (hR : Reps K a R) (hS : Reps K b S) (k : H) (hk : k ∈ K) :
    (∑ x ∈ R, ∑ y ∈ S, f (k*(x*y))) = ∑ x ∈ R, ∑ y ∈ S, f (x*y) := by
  have hi : ∀ x t, t ∈ K → (∑ y ∈ S, f (x*t*y)) = ∑ y ∈ S, f (x*y) := by
    intro x t ht
    simp only [mul_assoc]
    exact reindex (f:=fun y => f (x*y)) (fun y z hz => by rw [←mul_assoc,hf _ _ hz])
      ht hS hS
  simp only [← mul_assoc]
  exact reindex (f:=fun x => ∑ y ∈ S, f (x*y)) hi hk hR hR

def count (K : Subgroup H) (R S : Finset H) (x : H) :=
   ∑ u ∈ R, ∑ v ∈ S, if x⁻¹*(u*v) ∈ K then (1:ℂ) else 0

set_option maxHeartbeats 3000000 in
lemma count_eq (hR : Reps K a R) (hS : Reps K b S) {c x : H}
    (hx : x ∈ doubleCoset c K K) : count K R S x = count K R S c := by
  obtain ⟨k,hk,l,hl,rfl⟩ := mem_doubleCoset.mp hx
  let f : H → ℂ := fun y => if c⁻¹*y ∈ K then 1 else 0
  have hi : ∀ x t, t ∈ K → f (x*t) = f x := by
    intro x t ht
    simp only [f,←mul_assoc,K.mul_mem_cancel_right ht]
  have e := shift hi hR hS k⁻¹ (K.inv_mem hk)
  simp only [count,mul_inv_rev,mul_assoc,K.mul_mem_cancel_left (K.inv_mem hl)]
  simpa only [f,mul_assoc] using e

set_option maxHeartbeats 3000000 in
lemma orbit_zero (hR : Reps K a R) (hS : Reps K b S)
    (hf : ∀ x t, t ∈ K → F (x*t) = F x)
    {c : H} {T : Finset H} (hc : Reps K c T) (hz : (∑ z ∈ T, F z) = 0) :
    (∑ x ∈ R, ∑ y ∈ S, if mk K K (x*y) = mk K K c then F (x*y) else 0) = 0 := by
  have hstep (t : H) :
      (if mk K K t = mk K K c then F t else 0) =
      ∑ z ∈ T, (if z⁻¹*t ∈ K then (1:ℂ) else 0) • F z := by
    by_cases h : mk K K t = mk K K c
    · rw [ite_eq_left h]
      obtain ⟨z,hz₀,hunique⟩ := hc.2 t (mem_doubleCoset.mpr (DoubleCoset.eq.mp h.symm))
      rw [Finset.sum_eq_single_of_mem z.val z.property,ite_eq_left hz₀,one_smul]
      · simpa using hf z.val _ hz₀
      intro l hl ne
      have hn : l⁻¹*t ∉ K := fun hh => ne (congrArg Subtype.val (hunique ⟨l,hl⟩ hh))
      rw [ite_eq_right hn,zero_smul]
    rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun z hz => ?_
    have hn : z⁻¹*t ∉ K := by
      intro hz'
      apply h
      have he : mk K K c = mk K K z := DoubleCoset.eq.mpr (mem_doubleCoset.mp (hc.1 z hz))
      exact (he.trans (DoubleCoset.eq.mpr ⟨1,K.one_mem,z⁻¹*t,hz',by simp⟩)).symm
    rw [ite_eq_right hn,zero_smul]
  simp_rw [hstep]
  calc
    _ = ∑ z ∈ T, count K R S z • F z := by
      simp only [count, Finset.sum_smul]
      conv_lhs =>
        arg 2; ext
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ z ∈ T, count K R S c • F z :=
      Finset.sum_congr rfl fun z hz => by rw [count_eq hR hS (hc.1 z hz)]
    _ = 0 := by rw [←Finset.smul_sum,hz,smul_zero]

set_option maxHeartbeats 3000000 in
lemma product_zero (hR : Reps K a R) (hS : Reps K b S)
    (hf : ∀ x t, t ∈ K → F (x*t) = F x)
    (hz : ∀ c, ∃ T, Reps K c T ∧ (∑ z ∈ T, F z) = 0) :
    (∑ x ∈ R, ∑ y ∈ S, F (x*y)) = 0 := by
  let D := (R ×ˢ S).image (fun z => mk K K (z.1*z.2))
  have hs (x : H) (hx : x ∈ R) (y : H) (hy : y ∈ S) :
      F (x*y) = ∑ d ∈ D, if mk K K (x*y) = d then F (x*y) else 0 := by
    have hm : mk K K (x*y) ∈ D :=
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    simp [hm]
  calc
    _ = ∑ d ∈ D, ∑ x ∈ R, ∑ y ∈ S, if mk K K (x*y) = d then F (x*y) else 0 := by
      rw [Finset.sum_comm (s:=D)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm (s:=D)]
      exact Finset.sum_congr rfl (hs x hx)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨T,ht,he⟩ := hz (x*y)
      exact orbit_zero hR hS hf ht he
end
end Spherical

namespace Spherical
open SatakeSection DoubleCoset
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V}

variable {X W : Type} [CommGroup X] [Group W] [Fintype W]
  {p P : H → MonoidAlgebra ℂ X}

def Stable (K : Subgroup H) (f : H → V) := ∀ x t, t∈K → f (x*t)=f x
def Bi (K : Subgroup H) (f : H → V) := ∀ x y, mk K K x = mk K K y → f x = f y

structure SphericalFamily (K : Subgroup H) (p P : H → MonoidAlgebra ℂ X) : Prop where
  reps : ∀ a, ∃ R, Reps K a R
  stable : Stable K p
  bi : Bi K P
  one : P 1 = 1
  sum : ∀ a R, Reps K a R → ∑ x ∈ R, p x = P a
  mul : ∀ a b R S, Reps K a R → Reps K b S →
    (∑ x ∈ R, ∑ y ∈ S, p (x*y)) = P a * P b

structure TopTerms (K : Subgroup H) (P : H → MonoidAlgebra ℂ X)
    (σ : W →* MulAut X) (ht : X → ℕ) (tor : X → H) : Prop where
  covers : ∀ b, ∃ i, mk K K (tor i) = mk K K b
  same : ∀ w i, mk K K (tor (σ w i)) = mk K K (tor i)
  grade : ∀ w i, ht (σ w i) = ht i
  inv : ∀ a w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P a) = P a
  lead : ∀ i, (P (tor i)).coeff i ≠ 0 ∧ ∀ x, (P (tor i)).coeff x ≠ 0 →
    ht x < ht i ∨ ∃ w, x = σ w i

variable {σ : W →* MulAut X} {ht : X → ℕ} {tor : X → H}

set_option maxHeartbeats 3000000 in
lemma lin_indep (hP : Bi K P) (h : TopTerms K P σ ht tor) :
    LinearIndependent ℂ (fun j : DoubleCoset.Quotient K K => P j.out) := by
  classical
  let Q := DoubleCoset.Quotient (K : Set H) K
  choose key hk using fun j : Q => h.covers j.out
  have hj (j : Q) : mk K K (tor (key j)) = j := (hk j).trans (out_eq' _)
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let t := s.filter (fun j => g j ≠ 0)
  obtain ⟨j,hj',hm⟩ := Finset.exists_max_image t (fun j => ht (key j))
    ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨hjs,hnj⟩ := Finset.mem_filter.mp hj'
  have hz := congrArg (fun A : MonoidAlgebra ℂ X => A.coeff (key j)) he
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hz
  rw [Finset.sum_eq_single_of_mem j hjs] at hz
  · rw [← hP _ _ (hk j)] at hz
    exact mul_ne_zero hnj (h.lead (key j)).1 hz
  intro l hl ne
  by_cases hgl : g l = 0
  · exact mul_eq_zero_of_left hgl _
  have hle : ht (key l) ≤ ht (key j) := hm l (Finset.mem_filter.mpr ⟨hl,hgl⟩)
  rw [← hP _ _ (hk l)]
  by_contra hh
  have hne := right_ne_zero_of_mul hh
  obtain ⟨a,ha⟩ := ((h.lead _).2 _ hne).resolve_left (not_lt.mpr hle)
  exact ne ((hj l).symm.trans ((h.same a (key l)).symm.trans ((congrArg (fun k => mk K K (tor k)) ha.symm).trans (hj j))))

set_option maxHeartbeats 3000000 in
lemma linearize (hP : Bi K P) (h : TopTerms K P σ ht tor) (hF : Bi K F) :
    ∃ L : MonoidAlgebra ℂ X →ₗ[ℂ] V, ∀ a, L (P a) = F a := by
  classical
  let Q := DoubleCoset.Quotient (K : Set H) K
  let f := Finsupp.linearCombination ℂ (fun j : Q => P j.out)
  let g := Finsupp.linearCombination ℂ (fun j : Q => F j.out)
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (lin_indep hP h))
  refine ⟨g.comp l, fun a => ?_⟩
  let j := mk K K a
  have he := out_eq' j
  have eq : l (P j.out) = Finsupp.single j 1 := by
    have hm := LinearMap.congr_fun hl (Finsupp.single j 1)
    simpa [f] using hm
  rw [LinearMap.comp_apply,← hP _ _ he,← hF _ _ he,eq]
  simp [g]

set_option maxHeartbeats 3000000 in
lemma paired (sys : SphericalFamily K p P) (hR : Reps K a R) (hS : Reps K b S)
    (hf : Stable K F) (L : MonoidAlgebra ℂ X →ₗ[ℂ] V)
    (hv : ∀ x T, Reps K x T → L (P x) = ∑ y ∈ T, F y) :
    (∑ x ∈ R, ∑ y ∈ S, F (x*y)) = L (P a * P b) := by
  let f := fun x => F x - L (p x)
  have h₁ : Stable K f := fun x t ht => by simp only [f,hf x t ht,sys.stable x t ht]
  have h₂ (c : H) : ∃ T, Reps K c T ∧ ∑ z ∈ T, f z = 0 := by
    obtain ⟨T,hT⟩ := sys.reps c
    refine ⟨T,hT,?_⟩
    simp only [f, Finset.sum_sub_distrib,←map_sum,sys.sum c T hT,hv c T hT,sub_self]
  have e := product_zero hR hS h₁ h₂
  simp only [f,Finset.sum_sub_distrib,←map_sum,sys.mul a b R S hR hS,sub_eq_zero] at e
  exact e
end
end Spherical

namespace Spherical
open SatakeSection DoubleCoset
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V}

variable {X W : Type} [CommGroup X] [Group W] [Fintype W]
  {p P : H → MonoidAlgebra ℂ X}
  {σ : W →* MulAut X} {ht : X → ℕ} {tor : X → H}

def invAlg (σ : W →* MulAut X) : Subalgebra ℂ (MonoidAlgebra ℂ X) :=
  { add_mem' := by
      intro x y hx hy w
      rw [map_add,hx w,hy w]
    carrier := {a | ∀ w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom a = a}
    mul_mem' := by
      intro x y hx hy w
      rw [map_mul,hx w,hy w]
    zero_mem' := fun _ => map_zero _
    one_mem' := fun _ => map_one _
    algebraMap_mem' := fun x _ => AlgHom.commutes _ x }

set_option maxHeartbeats 3000000 in
lemma lin_lift (sys : SphericalFamily K p P) (h : TopTerms K P σ ht tor)
    (L : MonoidAlgebra ℂ X →ₗ[ℂ] ℂ) (hl : L (P 1) = 1)
    (hm : ∀ a b, L (P a * P b) = L (P a) * L (P b)) :
    ∃ f : X →* ℂˣ, ∀ a, MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp f) (P a) = L (P a) := by
  have sp (x) (hx : x ∈ invAlg σ) : x ∈ Submodule.span ℂ (Set.range P) :=
    (span261 σ P ht h.grade h.inv (fun m => ⟨tor m,h.lead m⟩) x).mp hx
  have mul (x y) (hx : x ∈ Submodule.span ℂ (Set.range P))
      (hy : y ∈ Submodule.span ℂ (Set.range P)) : L (x*y) = L x * L y := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a,rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b,rfl⟩ := hv
        exact hm a b
      | zero => simp
      | add r s _ _ hr hs => rw [mul_add,map_add,hr,hs,map_add,mul_add]
      | smul c r _ hr => rw [mul_smul_comm,map_smul,hr,map_smul,mul_smul_comm]
    | zero => simp
    | add r s _ _ hr hs => rw [add_mul,map_add,hr,hs,map_add,add_mul]
    | smul c r _ hr => rw [smul_mul_assoc,map_smul,hr,map_smul,smul_mul_assoc]
  rw [sys.one] at hl
  let g : invAlg σ →ₐ[ℂ] ℂ :=
    { toFun := fun x => L x.val
      map_zero' := map_zero L
      map_add' := fun x y => map_add L x.val y.val
      map_one' := hl
      map_mul' := fun x y => mul x.val y.val (sp _ x.property) (sp _ y.property)
      commutes' := by
        intro c
        change L (algebraMap ℂ (MonoidAlgebra ℂ X) c) = c
        rw [Algebra.algebraMap_eq_smul_one,map_smul,hl,smul_eq_mul,mul_one] }
  obtain ⟨f,hf,_⟩ := Conjectures.LanglandsBridges.SatakeInvariantSpectrumLift
    X W σ (invAlg σ) (fun _ => Iff.rfl) g
  exact ⟨f,fun a => (hf ⟨P a,h.inv a⟩).symm⟩

set_option maxHeartbeats 3000000 in
lemma same_reps (hR : Reps K a R) (he : mk K K a = mk K K b) : Reps K b R := by
  have eq : doubleCoset b K K = doubleCoset a K K :=
    doubleCoset_eq_of_mem (mem_doubleCoset.mpr (DoubleCoset.eq.mp he))
  unfold Reps
  rw [eq]
  exact hR

set_option maxHeartbeats 3000000 in
lemma lift_chi (sys : SphericalFamily K p P) (h : TopTerms K P σ ht tor)
    (d : H → ℕ) (χ : H → ℂ)
    (hd : ∀ b R, Reps K b R → d b = R.card) (hone : χ 1 = 1)
    (hb : ∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b)
    (hm : ∀ a b R S, Reps K a R → Reps K b S →
        (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) :
    ∃ f : X →* ℂˣ, ∀ a, MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp f) (P a) = χ a := by
  have hχ : Bi K χ := by
    intro a b e
    obtain ⟨k,hk,l,hl,rfl⟩ := DoubleCoset.eq.mp e
    exact (hb a k hk l hl).symm
  have hd' : Bi K d := by
    intro a b e
    obtain ⟨R,hR⟩ := sys.reps a
    exact (hd a R hR).trans (hd b R (same_reps hR e)).symm
  let F := fun a => χ a / (d a : ℂ)
  have hf : Bi K F := fun a b e => by simp only [F,hχ a b e,hd' a b e]
  have hf' : Stable K F := fun x t ht => hf _ _ (mk_mul_mem (K:=K) (H:=K) ⟨t,ht⟩ x)
  obtain ⟨L,hl⟩ := linearize sys.bi h hχ
  have hv (a R) (hR : Reps K a R) : L (P a) = ∑ y ∈ R, F y := by
    obtain ⟨y,_⟩ := (hR.2 a (mem_doubleCoset_self K K a)).exists
    have hn : (R.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨y.val,y.property⟩).ne'
    rw [hl,Finset.sum_congr (s₂:=R) (g:=fun _ => F a) rfl
      (fun x hx => hf _ _ (mk_eq_of_doubleCoset_eq (doubleCoset_eq_of_mem (hR.1 x hx)))),
      Finset.sum_const,nsmul_eq_mul]
    unfold F
    rw [hd a R hR,mul_div_cancel₀ _ hn]
  have mul (a b) : L (P a * P b) = L (P a) * L (P b) := by
    obtain ⟨R,hR⟩ := sys.reps a
    obtain ⟨S,hS⟩ := sys.reps b
    rw [← paired sys hR hS hf' L hv,hl,hl]
    exact hm a b R S hR hS
  obtain ⟨f,hf⟩ := lin_lift sys h L ((hl 1).trans hone) mul
  exact ⟨f,fun a => (hf a).trans (hl a)⟩
end
end Spherical

namespace Spherical
open SatakeData
variable {n r : ℕ}
def fixedGroup (w : Fin n → Lattice r) (σ : Equiv.Perm (Fin n)) : AddSubgroup (Lattice r) :=
  { add_mem' := by
      intro a b ha hb i
      change StableDegree w σ a at ha
      change StableDegree w σ b at hb
      change pairing _ (a+b) = pairing _ (a+b)
      rw [pair_right_add,pair_right_add,show pairing (w (σ i)) a = pairing (w i) a from ha i,
        show pairing (w (σ i)) b = pairing (w i) b from hb i]
    carrier := {e | StableDegree w σ e}
    zero_mem' := fun _ => by simp [SatakeData.grade,pairing]
    neg_mem' := by
      intro a ha i
      have he := (show StableDegree w σ a from ha) i
      simpa [SatakeData.grade,pairing,Finset.sum_neg_distrib] using congrArg Neg.neg he }

abbrev Xi (w : Fin n → Lattice r) (σ : Equiv.Perm (Fin n)) := Multiplicative (fixedGroup w σ)
end Spherical

noncomputable section
namespace Spherical
open SatakeData SatakeData.Reverse LiuWeyl.WG LiuWeyl.WY
variable {k : Type} [Field k] {n r : ℕ} {w : Fin n → Lattice r} {σ : Equiv.Perm (Fin n)}

def t (ι : k ≃+* ℂ) (z : Fin r → kˣ) : Xi w σ →* ℂˣ :=
  MonoidHom.mk' (fun i : Xi w σ => Units.map ι.toMonoidHom (chi z i.toAdd.val)) (by
    intro i j
    change Units.map ι.toMonoidHom (chi z (i.toAdd.val + j.toAdd.val)) = _
    rw [chi_add,map_mul])

set_option maxHeartbeats 3000000 in
lemma t_val (ι : k ≃+* ℂ) (z : Fin r → kˣ) (i : Xi w σ) :
    (t ι z i).val = ι (chi z i.toAdd.val).val := rfl

set_option maxHeartbeats 3000000 in
/-- Every character on the fixed cocharacters is obtained by restriction. -/
lemma exists_t (ι : k ≃+* ℂ) (f : Xi w σ →* ℂˣ) :
    ∃ z : Fin r → kˣ, t ι z = f := by
  letI := TcV.divNat ℂ
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  haveI : Module.Injective ℤ (Additive ℂˣ) := (Module.Baer.of_divisible _).injective
  let g : fixedGroup w σ →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun x => Additive.ofMul (f (Multiplicative.ofAdd x))) (by
      intro x y
      exact congrArg Additive.ofMul (map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)))
  let i := (fixedGroup w σ).subtype.toIntLinearMap
  obtain ⟨h,he⟩ := Module.Injective.out i (fun _ _ e => Subtype.ext e) g.toIntLinearMap
  obtain ⟨s,hs⟩ := all_characters h
  let z := fun j => Units.map ι.symm.toMonoidHom (s j)
  have eq (a : Lattice r) : Units.map ι.toMonoidHom (chi z a) = chi s a := by
    unfold chi
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_zpow]
    have hz : Units.map ι.toMonoidHom (z j) = s j := Units.ext (ι.apply_symm_apply _)
    rw [hz]
  refine ⟨z,MonoidHom.ext fun x => ?_⟩
  change Units.map ι.toMonoidHom (chi z x.toAdd.val) = f x
  rw [eq,←hs]
  exact congrArg Additive.toMul (he x.toAdd)

private def monomial (ι : k ≃+* ℂ) (x : Xi w σ) : (Fin r → kˣ) →* ℂ where
  toFun z := (t ι z x).val
  map_one' := by simp [t_val,chi]
  map_mul' a b := by
    rw [t_val,t_val,t_val]
    have e : chi (a * b) x.toAdd.val = chi a x.toAdd.val * chi b x.toAdd.val := by
      simp only [chi,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
    rw [e,Units.val_mul,map_mul]

set_option maxHeartbeats 3000000 in
private lemma monomial_injective (ι : k ≃+* ℂ) :
    Function.Injective (monomial (w:=w) (σ:=σ) ι) := by
  haveI : Infinite k := Infinite.of_injective ι.symm ι.symm.injective
  intro x y he
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  apply zpow_eq_ext (k:=k)
  intro c
  let z := fun j : Fin r => if j = i then c else 1
  have e (a : Lattice r) : chi z a = c ^ (a i) := by
    unfold chi
    rw [Finset.prod_eq_single i]
    · simp [z]
    · intro j _ hn
      simp [z,hn]
    · simp
  have hz := DFunLike.congr_fun he z
  change ι (chi z x.toAdd.val).val = ι (chi z y.toAdd.val).val at hz
  rw [e,e] at hz
  exact ι.injective hz

set_option maxHeartbeats 3000000 in
theorem ext_t (ι : k ≃+* ℂ) {P Q : MonoidAlgebra ℂ (Xi w σ)}
    (he : ∀ z, MonoidAlgebra.lift ℂ ℂ (Xi w σ) ((Units.coeHom ℂ).comp (t ι z)) P =
      MonoidAlgebra.lift ℂ ℂ (Xi w σ) ((Units.coeHom ℂ).comp (t ι z)) Q) : P = Q := by
  have h := (linearIndependent_monoidHom (Fin r → kˣ) ℂ).comp
    (monomial (w:=w) (σ:=σ) ι) (monomial_injective ι)
  apply MonoidAlgebra.coeff_injective
  apply h.finsuppLinearCombination_injective
  funext z
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  have hz := he z
  rw [MonoidAlgebra.lift_apply,MonoidAlgebra.lift_apply] at hz
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply]
  exact hz
end Spherical
end

namespace Spherical
open SatakeSection DoubleCoset
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V}

open SatakeData
variable {n r : ℕ} {w : Fin n → Lattice r} {σ : Equiv.Perm (Fin n)}
  {k : Type} [Field k]
def evalAt (ι : k ≃+* ℂ) (z : Fin r → kˣ) :
    MonoidAlgebra ℂ (Xi w σ) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ _ ((Units.coeHom ℂ).comp (t ι z))

set_option maxHeartbeats 3000000 in
lemma mk_sys (ι : k ≃+* ℂ) (p : H → MonoidAlgebra ℂ (Xi w σ))
    (reps : ∀ a, ∃ R, Reps K a R)
    (laws : ∀ z : Fin r → kˣ, SectionLaw K (fun x => evalAt ι z (p x))) :
    ∃ P, SphericalFamily K p P := by
  choose R hR using reps
  let P := fun a => ∑ x ∈ R a, p x
  have hv (z : Fin r → kˣ) (b) (T : Finset H) (hT : Reps K b T) :
      evalAt ι z (∑ x ∈ T, p x) = value (fun x => evalAt ι z (p x)) (Reps K b) := by
    rw [value_eq (laws z) hT,map_sum]
  have hs (a S) (hS : Reps K a S) : ∑ x ∈ S, p x = P a := by
    apply ext_t ι
    intro z
    exact (hv z a S hS).trans (hv z a (R a) (hR a)).symm
  refine ⟨P,(fun a => ⟨R a,hR a⟩),?_,?_,?_,hs,?_⟩
  · intro a k hk
    exact ext_t ι (fun z => (laws z).2.1 a k hk)
  · intro a b he
    exact (hs b (R a) (same_reps (hR a) he))
  · rw [←hs 1 _ (reps_one K),Finset.sum_singleton]
    apply ext_t ι
    exact fun z => (laws z).1.trans (map_one (evalAt ι z)).symm
  · intro a b S T hS hT
    rw [← hs a S hS,← hs b T hT]
    apply ext_t ι
    intro z
    change evalAt ι z _ = evalAt ι z _
    simp only [map_sum,map_mul]
    rw [mul_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => eigen (laws z) hT x
end
end Spherical

noncomputable section
namespace Spherical
open SatakeData SatakeData.Reverse LiuWeyl.WG LiuWeyl.WY
variable {k : Type} [Field k] {n r : ℕ} {w : Fin n → Lattice r} {σ : Equiv.Perm (Fin n)}

open LiuWeyl DoubleCoset
variable {K B E : Type} [Field K] [Field B] [Field E]
  {G : Subgroup (M B n)ˣ} {D : Finset (Lattice r × Lattice r)}

def toIndex (i : Xi w σ) : Index w σ := ⟨i.toAdd.val,i.toAdd.property⟩

def wact [Infinite B] (hg : model G w D) (σ : Equiv.Perm (Fin n)) (f : B →+* B) :
    weyl hg σ f →* MulAut (Xi w σ) where
  toFun p := {
    toFun := fun i => Multiplicative.ofAdd (p.val (toIndex i))
    invFun := fun i => Multiplicative.ofAdd (p.val.symm i.toAdd)
    left_inv := fun i => congrArg Multiplicative.ofAdd (p.val.symm_apply_apply i.toAdd)
    right_inv := fun i => congrArg Multiplicative.ofAdd (p.val.apply_symm_apply i.toAdd)
    map_mul' := by
      intro i j
      obtain ⟨_,_,_,_,A,_,hA⟩ := (show Represents _ _ _ _ p.val from p.property)
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (p.val (toIndex (i*j))).val = (p.val (toIndex i)).val + (p.val (toIndex j)).val
      rw [hA,hA,hA,←map_add]
      rfl
  }
  map_one' := by ext i; rfl
  map_mul' := by intro p q; ext i; rfl

set_option maxHeartbeats 3000000 in
lemma wact_val [Infinite B] (hg : model G w D) (σ : Equiv.Perm (Fin n)) (f : B →+* B)
    (p : weyl hg σ f) (i : Xi w σ) :
    (wact hg σ f p i).toAdd.val = (p.val (toIndex i)).val := rfl

set_option maxHeartbeats 3000000 in
lemma wact_grade [Infinite B] (hg : model G w D) (σ : Equiv.Perm (Fin n)) (f : B →+* B)
    (p : weyl hg σ f) (i : Xi w σ) :
    energy w (wact hg σ f p i).toAdd.val = energy w i.toAdd.val := by
  obtain ⟨y,hy,_,_,A,ha,he⟩ := (show Represents _ _ _ _ p.val from p.property)
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  unfold energy
  rw [wact_val,he,←Equiv.sum_comp π (fun k => grade w i.toAdd.val k ^ 2)]
  exact congrArg Int.toNat (Finset.sum_congr rfl fun j _ => congrArg (fun x : ℤ => x ^ 2)
    (ha _ _ _ (hπ j)))

set_option maxHeartbeats 3000000 in
lemma wact_same [IsAlgClosed B] [IsAlgClosed K] (P : PlaceData K E n)
    (hg : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (hd : P.Diagonals w) (t : P.Fˣ)
    (p : weyl hg P.σ f) (i : Xi w P.σ) :
    mk P.C P.C (P.torEl hd t (wact hg P.σ f p i).toAdd) = mk P.C P.C (P.torEl hd t i.toAdd) := by
  obtain ⟨y,hy,hyn,hyt,A,hA,he⟩ := (show Represents _ _ _ _ p.val from p.property)
  have hfA := degree_iff P.σ f hyt hA
  let Y : P.H := ⟨ICv.mp j y,P.lift_y hS α j hj f hq hf hf' hy hyt⟩
  have hY (e i k) (hn : Y.val.val i k ≠ 0) : pairing (w i) (A e) = pairing (w k) e :=
    hA e i k (fun hz => hn (by change j (y.val i k) = 0;rw [hz,map_zero]))
  have aux (a : (M B n)ˣ) (ha : twistMap P.σ f a = a) (i k) : j (a.val i k) ∈ P.O := by
    obtain ⟨z,hz⟩ := twist_const α P.σ f hq hf ha i k
    rw [←hz,←RingHom.comp_apply,←hj]
    exact (P.ringLang.const _).2
  have hmem : Y ∈ P.C := (P.compact_mem _).mpr (fun i k =>
    ⟨aux y hyt i k,aux y⁻¹ (by rw [map_inv,hyt]) i k⟩)
  have eq : (wact hg P.σ f p i).toAdd = indexMap A hfA i.toAdd := Subtype.ext (he _)
  rw [eq]
  exact (DoubleCoset.eq.mpr ⟨Y,hmem,Y⁻¹,P.C.inv_mem hmem,
    (P.torEl_action hd hfA hY t i.toAdd).symm⟩).symm

end Spherical
end

namespace Spherical

set_option maxHeartbeats 3000000 in
lemma lead_sum {A : Type} {X W : Type} [CommGroup X] [Group W]
    {σ : W →* MulAut X} {ht : X → ℕ} (i : X) (R : Finset A)
    (idx : A → X) (v : X → ℝ) (hv : ∀ x, 0 < v x)
    (htop : (∀ x ∈ R, ht (idx x) < ht i ∨ ∃ g : W, idx x = σ g i) ∧
      ∃ x ∈ R, idx x = i) :
    let P : MonoidAlgebra ℂ X := ∑ x ∈ R, MonoidAlgebra.single (idx x) (v (idx x) : ℂ)
    P.coeff i ≠ 0 ∧ ∀ x, P.coeff x ≠ 0 → ht x < ht i ∨ ∃ w, x = σ w i := by
  classical
  intro P
  have e (m : X) : P.coeff m = ∑ x ∈ R, if idx x = m then (v (idx x) : ℂ) else 0 := by
    simp only [P,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single,Finsupp.single_apply]
  constructor
  · have hp : 0 < (P.coeff i).re := by
      rw [e,Complex.re_sum]
      apply Finset.sum_pos'
      · intro x _
        split
        · rw [Complex.ofReal_re];exact (hv _).le
        · exact le_rfl
      · obtain ⟨x,hx,hxi⟩ := htop.2
        exact ⟨x,hx,by rw [ite_eq_left hxi,Complex.ofReal_re];exact hv _⟩
    intro he
    rw [he,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · intro m hm
    by_contra hn
    apply hm
    rw [e]
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun hxm => hn ?_
    rw [←hxm]
    exact htop.1 x hx

end Spherical

namespace Spherical
open SatakeSection DoubleCoset
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V}
  {X W : Type} [CommGroup X] [Group W] [Fintype W]
  {p P : H → MonoidAlgebra ℂ X}
  {σ : W →* MulAut X} {ht : X → ℕ} {tor : X → H}

set_option maxHeartbeats 3000000 in
lemma reindex_vector (hF : Stable K F) {k : H} (hk : k ∈ K)
    (hR : Reps K b R) (hS : Reps K b S) :
    (∑ x ∈ R, F (k*x)) = ∑ y ∈ S, F y := by
  rw [←sub_eq_zero,←Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub,sub_eq_zero,map_sum,map_sum]
  exact reindex (f := fun x => ℓ (F x)) (fun x t ht => congrArg ℓ (hF x t ht)) hk hR hS

set_option maxHeartbeats 3000000 in
lemma stable_linear (sys : SphericalFamily K p P) (h : TopTerms K P σ ht tor) (hF : Stable K F) :
    ∃ L : MonoidAlgebra ℂ X →ₗ[ℂ] V, ∀ x T, Reps K x T → L (P x) = ∑ y ∈ T, F y := by
  choose reps hr using sys.reps
  let g := fun x => ∑ y ∈ reps x, F y
  have he (x : H) (T : Finset H) (hT : Reps K x T) : g x = ∑ y ∈ T, F y := by
    simpa only [one_mul] using reindex_vector hF K.one_mem (hr x) hT
  have hg : Bi K g := by
    intro x y hxy
    have hmem : y ∈ doubleCoset x K K := mem_doubleCoset.mpr (DoubleCoset.eq.mp hxy)
    apply he x (reps y)
    unfold Reps
    rw [←doubleCoset_eq_of_mem hmem]
    exact hr y
  obtain ⟨L,hL⟩ := linearize sys.bi h hg
  exact ⟨L,fun x T hT => (hL x).trans (he x T hT)⟩

set_option maxHeartbeats 3000000 in
lemma actions (sys : SphericalFamily K p P) (h : TopTerms K P σ ht tor)
    (Y : Type) [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ H Y) :
    let fixed := fun y : Y => ∀ a ∈ K, π a y = y
    let op := fun (R : Finset H) (y : Y) => ∑ a ∈ R, π a y
    ∀ y, fixed y → ∀ a b R S, Reps K a R → Reps K b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y) := by
  dsimp only
  intro y hy a b R S hR hS
  let F : H → Y := fun g => π g y
  have hF : Stable K F := by
    intro x t ht
    simp only [F,map_mul,mul_apply_eq_comp,hy t ht]
  constructor
  · intro k hk
    rw [map_sum]
    simpa only [F,map_mul,mul_apply_eq_comp] using reindex_vector hF hk hR hR
  · obtain ⟨L,hL⟩ := stable_linear sys h hF
    have e := (paired sys hR hS hF L hL).trans
      ((congrArg L (mul_comm (P a) (P b))).trans (paired sys hS hR hF L hL).symm)
    simpa only [F,map_mul,mul_apply_eq_comp,map_sum] using e

end Spherical

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

open Reverse
namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}


open Spherical

def freq (q : ℕ) (D : Finset (Lattice r × Lattice r)) (h : Lattice r)
    (hd : P.Diagonals w) (t : P.Fˣ)
    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t)) (x : P.H) :
    MonoidAlgebra ℂ (Xi w P.σ) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (C.idx (cls P.C x))) (scale q D h (C.idx (cls P.C x)) : ℂ)

set_option maxHeartbeats 3000000 in
lemma eval_freq (hd : P.Diagonals w)
    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t))
    (ι : k ≃+* ℂ) {z : Fin r → kˣ} {φ : P.H → ℂ}
    (hφ : P.normSection w h t φ (weight ι q D h z)) (x : P.H) :
    evalAt ι z (P.freq q D h hd t C x) = φ x := by
  rw [Chart.eval_idx C (P.normalize hd hφ),weight_chi]
  unfold evalAt freq
  rw [MonoidAlgebra.lift_single]
  change algebraMap ℂ ℂ _ * ι (chi z (C.idx (cls P.C x)).val).val = _
  rw [Algebra.algebraMap_self_apply,mul_comm]
  exact congrArg (fun c : ℂ => ι (chi z (C.idx (cls P.C x)).val).val * c) (Complex.ofReal_zpow _ _)

set_option maxHeartbeats 3000000 in
lemma laws_freq (hq : 1 < q) (hc : P.Cover w h t) (hd : P.Diagonals w)
    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t))
    (ι : k ≃+* ℂ)
    (wt : ∀ z, ∃ φ, P.normSection w h t φ (weight ι q D h z)) (z : Fin r → kˣ) :
    SatakeSection.SectionLaw P.C (fun x => evalAt ι z (P.freq q D h hd t C x)) := by
  obtain ⟨φ,hφ⟩ := wt z
  rw [show (fun x => evalAt ι z (P.freq q D h hd t C x)) = φ from funext (P.eval_freq hd C ι hφ)]
  have hpos : 0 < q := by omega
  have hq' : (Real.sqrt (q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have ht : t.val.val ≠ 0 := fun e => t.ne_zero (Subtype.ext e)
  exact SatakeSection.normalized (w:=w) (h:=h) ι z hq'
    (D.filter fun d => 0 < pairing d.1 h) ht hc φ hφ

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

open Reverse
namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}

set_option maxHeartbeats 3000000 in
theorem sphere_inv (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap)) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) 
    (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (ι : k ≃+* ℂ)
    (wt : ∀ z, ∃ φ, P.normSection w h t φ (weight ι q D h z))

    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl (P.diagonals hG hS j) t))
    {b : P.H} {R : Finset P.H} (hR : RepData P.C b R) (g : weyl hG P.σ f) :
    let A : MonoidAlgebra ℂ (Spherical.Xi w P.σ) := ∑ x ∈ R,
      MonoidAlgebra.single (Multiplicative.ofAdd (C.idx (cls P.C x)))
        (scale q D h (C.idx (cls P.C x)) : ℂ)
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Spherical.wact hG P.σ f g).toMonoidHom A = A := by
  intro A
  apply Spherical.ext_t ι
  intro z
  obtain ⟨φ,hφ⟩ := wt z
  let hd := P.diagonals hG hS j
  have hm := P.moved p hG hS hr hf hsG α j hj f hq hpw hf' ht ht' hu dec hc hd C ι hφ hR
  have he := (hm g).trans (hm 1).symm
  have hs (i : Spherical.Xi w P.σ) (a : ℂ) :
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Spherical.wact hG P.σ f g).toMonoidHom (MonoidAlgebra.single i a) =
        MonoidAlgebra.single (Spherical.wact hG P.σ f g i) a := by
    change MonoidAlgebra.mapDomain (Spherical.wact hG P.σ f g) (MonoidAlgebra.single i a) = _
    rw [MonoidAlgebra.mapDomain_single]
  unfold A
  simp only [map_sum,hs,MonoidAlgebra.lift_single,smul_eq_mul]
  exact he

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

open Reverse Spherical DoubleCoset
namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}

set_option maxHeartbeats 3000000 in
theorem sphere_data (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap)) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) 
    (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (ι : k ≃+* ℂ)
    (wt : ∀ z, ∃ φ, P.normSection w h t φ (weight ι q D h z))
    (reps : ∀ b:P.H, ∃ R, RepData P.C b R)
    (cartan : ∀ b:P.H, ∃ i:Index w P.σ, b∈DoubleCoset.doubleCoset (P.torEl (P.diagonals hG hS j) t i) P.C P.C) :
    letI := weyl_finite hG P.σ f
    letI := Fintype.ofFinite (weyl hG P.σ f)
    let hd := P.diagonals hG hS j
    ∃ (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t))
      (A : P.H → MonoidAlgebra ℂ (Xi w P.σ)),
      SphericalFamily P.C (P.freq q D h hd t C) A ∧ TopTerms P.C A (wact hG P.σ f)
        (fun i => energy w i.toAdd.val) (fun i => P.torEl hd t i.toAdd) := by
  classical
  letI := weyl_finite hG P.σ f
  letI := Fintype.ofFinite (weyl hG P.σ f)
  intro hd
  obtain ⟨C⟩ := (P.chart hd hG ht ht' hc).coordinates
  obtain ⟨A,sys⟩ := mk_sys ι (P.freq q D h hd t C) (K:=P.C) reps (P.laws_freq hq hc hd C ι wt)
  refine ⟨C,A,sys,?_,?_,wact_grade hG P.σ f,?_,?_⟩
  · intro b
    obtain ⟨i,hi⟩ := cartan b
    exact ⟨Multiplicative.ofAdd i,(mk_eq_of_doubleCoset_eq (doubleCoset_eq_of_mem hi)).symm⟩
  · exact wact_same P hG hS α j hj f hq hpw hf' hd t
  · intro b g
    obtain ⟨R,hR⟩ := reps b
    rw [←sys.sum b R hR]
    exact P.sphere_inv p hG hL hS hr hf hsG α j hj f hq hpw hf' ht ht' hu dec hc W hwg hi hA hO O ho ι wt C hR g
  · intro i
    obtain ⟨R,hR⟩ := reps (P.torEl hd t i.toAdd)
    rw [←sys.sum _ R hR]
    have hα (x) : f (α x) = α (P.f x) := by rw [hpw,hf',map_pow]
    have tri := triangle P α f hα W hwg hi hA hO O ho hG hS hr hf hsG hL hq hpw hd t ht ht'
      hc C i.toAdd R hR
    apply lead_sum (ht:=fun e => energy w e.toAdd.val) (σ:=wact hG P.σ f) i R
      (fun x => Multiplicative.ofAdd (C.idx (cls P.C x))) (fun e => scale q D h (toIndex e))
      (fun e => scale_pos (show 0 < q by omega) (toIndex e))
    refine ⟨?_,?_⟩
    · intro x hx
      rcases tri.1 x hx with hh | ⟨g,hg⟩
      · exact Or.inl hh
      · exact Or.inr ⟨g,congrArg Multiplicative.ofAdd hg⟩
    · obtain ⟨x,hx,he⟩ := tri.2
      exact ⟨x,hx,congrArg Multiplicative.ofAdd he⟩

set_option maxHeartbeats 3000000 in
theorem solve_sphere (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap)) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) 
    (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (ι : k ≃+* ℂ)
    (wt : ∀ z, ∃ φ, P.normSection w h t φ (weight ι q D h z))
    (reps : ∀ b:P.H, ∃ R, RepData P.C b R)
    (cartan : ∀ b:P.H, ∃ i:Index w P.σ, b∈DoubleCoset.doubleCoset (P.torEl (P.diagonals hG hS j) t i) P.C P.C) :
    (∀ (d:P.H → ℕ) (χ:P.H → ℂ),
      (∀ b R, RepData P.C b R → d b=R.card) → χ 1=1 →
      (∀ b, ∀ a∈P.C, ∀ c∈P.C, χ (a*b*c) = χ b) →
      (∀ a b R S, RepData P.C a R → RepData P.C b S →
        (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) →
      ∃ z, ∃ φ, P.normSection w h t φ (weight ι q D h z) ∧ ∀ b R, RepData P.C b R → (∑ y∈R, φ y) = χ b) ∧
    ∀ (Y:Type) [AddCommGroup Y] [Module ℂ Y] (π:Representation ℂ P.H Y),
    let fixed := fun y:Y => ∀ a∈P.C, π a y=y
    let op := fun (R:Finset P.H) (y:Y) => ∑ a∈R, π a y
    (∀ y, fixed y → ∀ a b R S, RepData P.C a R → RepData P.C b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y)) := by
  classical
  letI := weyl_finite hG P.σ f
  letI := Fintype.ofFinite (weyl hG P.σ f)
  obtain ⟨C,A,sys,hTop⟩ := P.sphere_data p hG hL hS hr hf hsG α j hj f hq hpw hf' ht ht'
    hu dec hc W hwg hi hA hO O ho ι wt reps cartan
  refine ⟨?_,actions sys hTop⟩
  intro d χ hd h1 hb hm
  obtain ⟨u,hu⟩ := lift_chi sys hTop d χ hd h1 hb hm
  obtain ⟨z,rfl⟩ := exists_t ι u
  obtain ⟨φ,hφ⟩ := wt z
  refine ⟨z,φ,hφ,?_⟩
  intro b R hR
  rw [←hu b,←sys.sum b R hR,map_sum]
  exact Finset.sum_congr rfl fun x _ => (P.eval_freq _ C ι hφ x).symm

end PlaceData
end SatakeData
end
end
