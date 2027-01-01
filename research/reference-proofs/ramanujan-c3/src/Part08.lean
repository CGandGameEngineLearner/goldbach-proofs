import Part07

section SourceStrongTrace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}


def StrongTrace (ρ : Γ →* Module.End ℂ V) :=
  ∃ S : Submodule ℂ (Module.End ℂ V), S ≠ ⊥ ∧ RepStable (repConj ρ) S ∧
    (∀ X ∈ S, (∀ Y ∈ S, LinearMap.trace ℂ V (X * Y) = 0) → X = 0) ∧
    S ≤ Submodule.span ℂ (Set.range (fun g => ρ g - 1))

theorem strong_transfer {H : Type} [Group H] (i : H →* Γ) (h : StrongTrace (ρ.comp i))
    (hc : ∀ g : Γ, ∃ a : H, ∀ x, g * i x * g⁻¹ = i (a * x * a⁻¹)) :
    TraceSpace ρ := by
  obtain ⟨S,hs,hg,ht,hspan⟩ := h
  refine ⟨S,hs,?_,ht,?_⟩
  · intro g X hx
    obtain ⟨a,ha⟩ := hc g
    have e : repConj ρ g X = repConj (ρ.comp i) a X := by
      have hx' := hspan hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem Y hy =>
        obtain ⟨x,rfl⟩ := hy
        change ρ g * (ρ (i x) - 1) * ρ g⁻¹ = ρ (i a) * (ρ (i x) - 1) * ρ (i a⁻¹)
        simp only [mul_sub,sub_mul,mul_one,← map_mul,mul_inv_cancel,ha,map_one]
      | zero => simp
      | add X Y _ _ hX hY => rw [map_add,map_add,hX,hY]
      | smul c X _ hX => rw [map_smul,map_smul,hX]
    rw [e]
    exact hg a X hx
  · intro N hn X hx v
    have hx' := hspan hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨x,rfl⟩ := hy
      exact hn (i x) v
    | zero => exact N.zero_mem
    | add X Y _ _ hX hY => exact N.add_mem hX hY
    | smul c X _ hX => exact N.smul_mem c hX

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStrongTrace


section SourcePairFactor
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

def factorIn (H : Type) [Group H] (j : Fin 2) : H →* (Fin 2 → H) where
  toFun x i := if i = j then x else 1
  map_one' := by ext; simp
  map_mul' a b := by ext i; by_cases h : i = j <;> simp [h]

theorem factor_conj {H : Type} [Group H] (j : Fin 2) (g : Fin 2 → H) :
    ∃ a : H, ∀ x, g * factorIn H j x * g⁻¹ = factorIn H j (a * x * a⁻¹) := by
  refine ⟨g j,fun x => ?_⟩
  funext i
  by_cases h : i = j <;> simp [factorIn,h]

def RationalSingle (ρ : inside G J →* Module.End ℂ V) :=
  ∀ x : V, ∀ l : Dual ℂ V, ∃ f : regularTuples G 1,
    ∀ a : inside G J, f.val (fun _ => a.val) = l (ρ a x)

theorem rational_factor (hr : RationalPair σ) (j : Fin 2) :
    RationalSingle (σ.comp (factorIn _ j)) := by
  intro x l
  obtain ⟨f,hf⟩ := pair_mem.mp (hr x l)
  let s := fun t : Fin 1 → G => factorIn G j (t 0)
  have hs (i : Fin 2) : RegularSlot (fun t => s t i) := by
    by_cases h : i = j
    · simpa [s,factorIn,h] using (RegularSlot.coord (G := G) (0 : Fin 1))
    simp only [s,factorIn,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_right h]
    exact ⟨fun l => (regularTuples G 1).algebraMap_mem (l (1 : G).val.val),
      fun l => (regularTuples G 1).algebraMap_mem (l ((1 : G).val⁻¹).val)⟩
  refine ⟨⟨f.val ∘ s,?_⟩,fun a => ?_⟩
  · rw [← f.property.choose_spec]
    exact regular_substitute hs _
  · have e : s (fun _ => a.val) = fun i => (factorIn (inside G J) j a i).val := by
      funext i
      change (if i = j then a.val else 1) = (if i = j then a else 1).val
      split <;> rfl
    exact (congrArg f.val e).trans (hf _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairFactor


section SourceSingleTraceLaw
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

def SingleTraceLaw (G J : Subgroup Aˣ) :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : inside G J →* Module.End ℂ V), RationalSingle ρ →
      (∀ g x, ρ g x = x) ∨ StrongTrace ρ

theorem SingleTraceLaw.pair (h : SingleTraceLaw G J) : PairTraceLaw G J := by
  intro V _ _ _ σ hr
  rcases h V _ (rational_factor hr 0) with h₀ | h₀
  · rcases h V _ (rational_factor hr 1) with h₁ | h₁
    · left
      intro g x
      have e : g = factorIn _ 0 (g 0) * factorIn _ 1 (g 1) := by
        funext i
        change g i = (if i = 0 then g 0 else 1) * (if i = 1 then g 1 else 1)
        fin_cases i
        · exact (mul_one _).symm
        · exact (one_mul _).symm
      rw [e,map_mul,mul_apply_eq_comp]
      exact (congrArg (σ (factorIn _ 0 (g 0))) (h₁ (g 1) x)).trans (h₀ (g 0) x)
    · exact Or.inr (strong_transfer _ h₁ (factor_conj 1))
  · exact Or.inr (strong_transfer _ h₀ (factor_conj 0))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleTraceLaw


section SourceScalarProbe
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

structure Probe (X : Type) where
  read : (X → ℂ) → ℂ → ℂ → Prop
  const : ∀ a, read (fun _ => a) a 0
  add : ∀ {f g a b c d}, read f a b → read g c d → read (fun x => f x + g x) (a+c) (b+d)
  mul : ∀ {f g a b c d}, read f a b → read g c d → read (fun x => f x * g x) (a*c) (b*c+a*d)
  zero : ∀ {a b}, read (fun _ => 0) a b → a = 0 ∧ b = 0

variable (j : Probe X)

def Probe.matrix (f : X → A) (a b : A) : Prop :=
  ∀ l : A →ₗ[ℂ] ℂ, j.read (fun x => l (f x)) (l a) (l b)

theorem Probe.smul {f : X → ℂ} {a b : ℂ} (c : ℂ) (h : j.read f a b) :
    j.read (fun x => c * f x) (c * a) (c * b) := by
  simpa only [zero_mul,zero_add] using j.mul (j.const c) h

theorem Probe.sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} {a b : ι → ℂ}
    (h : ∀ i ∈ s, j.read (f i) (a i) (b i)) :
    j.read (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using j.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact j.add (h i (Finset.mem_insert_self _ _)) (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

variable {j} {f g : X → A} {a b c d : A}

theorem Probe.matrix.sum {ι : Type} (s : Finset ι) {f : ι → X → A} {a b : ι → A}
    (h : ∀ i ∈ s, j.matrix (f i) (a i) (b i)) :
    j.matrix (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro l
  simp only [map_sum]
  exact j.sum s (f := fun i x => l (f i x)) (fun i hi => h i hi l)

theorem Probe.matrix.smul (h : j.matrix f a b) (z : ℂ) :
    j.matrix (fun x => z • f x) (z • a) (z • b) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact j.smul z (h l)

theorem Probe.matrix_const (j : Probe X) (a : A) : j.matrix (fun _ => a) a 0 :=
  fun l => by rw [map_zero]; exact j.const _


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceScalarProbe


section SourceMatrixProbe
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

variable {j : Probe X} {f g : X → A} {a b c d : A}

theorem Probe.matrix.unique [Module.Finite ℂ A] (h : j.matrix f a b) (k : j.matrix f c d) :
    a = c ∧ b = d := by
  have e (l : A →ₗ[ℂ] ℂ) : l a = l c ∧ l b = l d := by
    have h' := j.add (h l) (j.smul (-1) (k l))
    simp only [neg_one_mul,add_neg_cancel] at h'
    simpa only [← sub_eq_add_neg,sub_eq_zero] using j.zero h'
  constructor
  · apply (Module.finBasis ℂ A).repr.injective
    ext i
    exact (e ((Module.finBasis ℂ A).coord i)).1
  · apply (Module.finBasis ℂ A).repr.injective
    ext i
    exact (e ((Module.finBasis ℂ A).coord i)).2

theorem Probe.matrix.mul [Module.Finite ℂ A] (h : j.matrix f a b) (k : j.matrix g c d) :
    j.matrix (fun x => f x * g x) (a*c) (b*c+a*d) := by
  intro l
  let B := Module.finBasis ℂ A
  let R := fun i => l.comp (LinearMap.mul ℂ A (B i))
  have e (u v : A) : l (u*v) = ∑ i, B.coord i u * R i v := by
    conv_lhs => rw [← B.sum_repr u]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,R,
      LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl
  simp only [map_add,e,← Finset.sum_add_distrib]
  exact j.sum Finset.univ (f := fun i x => B.coord i (f x) * R i (g x))
    (fun i _ => j.mul (h _) (k _))


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceMatrixProbe


section SourceEulerFrobenius
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]

def readPowers (p : ℂ[X]) (u : ℕ → A) : A :=
  ∑ i ∈ p.support, p.coeff i • u i

theorem read_eval (p : ℂ[X]) (a : A) : readPowers p (fun i => a ^ i) = aeval a p := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [readPowers,map_sum,map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def]

theorem read_euler (p : ℂ[X]) (a : A) :
    readPowers p (fun i => i • a ^ i) = aeval a (derivative p) * a := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_C_mul_X_pow,map_mul,aeval_C,map_pow,aeval_X,Nat.succ_sub_one,
      mul_assoc,← pow_succ,← Algebra.smul_def,mul_smul,Nat.cast_smul_eq_nsmul]

theorem euler_rigid (p : ℂ[X]) (u : Aˣ) (hp : p.Separable) (he : aeval u.val p = 0)
    {z : A} (h : readPowers p (fun i => (i • z) * u.val ^ i) = 0) : z = 0 := by
  have hz : z * readPowers p (fun i => i • u.val ^ i) = 0 := by
    simpa only [readPowers,Finset.mul_sum,mul_smul_comm,smul_mul_assoc] using h
  rw [read_euler,← mul_assoc] at hz
  have h1 := (u.isUnit.mul_left_eq_zero.mp hz)
  obtain ⟨a,b,hb⟩ := hp
  have hh := congrArg (aeval u.val) hb
  rw [map_add,map_mul,map_mul,he,mul_zero,zero_add,map_one] at hh
  rw [← mul_one z,← hh,← map_mul,mul_comm b,map_mul,← mul_assoc,h1,zero_mul]


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceEulerFrobenius


section SourcePowerTangent
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
open Integration
variable (p : ℂ[X]) (u : Aˣ)

def PowerTangent (b : A) : Prop :=
  ∃ f : ℕ → A, f 0 = 0 ∧ (∀ i, f (i+1) = b + conjMap u (f i)) ∧
    readPowers p (fun i => f i * u.val ^ i) = 0

theorem PowerTangent.sub {x y : A} (hx : PowerTangent p u x) (hy : PowerTangent p u y) :
    PowerTangent p u (x-y) := by
  obtain ⟨f,f0,fs,hf⟩ := hx
  obtain ⟨g,g0,gs,hg⟩ := hy
  refine ⟨fun i => f i - g i,by simp [f0,g0],fun i => ?_,?_⟩
  · simp only [fs,gs,map_sub]
    abel
  · simpa only [readPowers,sub_mul,smul_sub,Finset.sum_sub_distrib] using
      (show readPowers p (fun i => f i * u.val ^ i) - readPowers p (fun i => g i * u.val ^ i) = 0
        by rw [hf,hg,sub_zero])

theorem tangent_inner (he : aeval u.val p = 0) (x : A) :
    PowerTangent p u (x - conjMap u x) := by
  refine ⟨fun i => x - conjMap (u ^ i) x,by simp [conj_apply],fun i => ?_,?_⟩
  · simp only [map_sub,Integration.conj_mul,pow_succ']
    abel
  · have e (i : ℕ) : (x - conjMap (u ^ i) x) * u.val ^ i = x * u.val ^ i - u.val ^ i * x := by
      rw [sub_mul,conj_apply,← Units.val_pow_eq_pow_val,mul_assoc,Units.inv_mul,mul_one]
    simp only [e]
    have h := read_eval p u.val
    rw [he] at h
    have h' : x * readPowers p (fun i => u.val ^ i) - readPowers p (fun i => u.val ^ i) * x = 0 := by
      rw [h,mul_zero,zero_mul,sub_zero]
    simpa only [readPowers,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      smul_sub,Finset.sum_sub_distrib] using h'

theorem tangent_fixed (hp : p.Separable) (he : aeval u.val p = 0)
    {z : A} (hz : PowerTangent p u z) (hf : conjMap u z = z) : z = 0 := by
  obtain ⟨f,h0,hs,h⟩ := hz
  have e (i : ℕ) : f i = i • z := by
    induction i with
    | zero => simp [h0]
    | succ i ih => rw [hs,ih,map_nsmul,hf,succ_nsmul,add_comm]
  apply euler_rigid p u hp he
  simpa only [e] using h


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourcePowerTangent


section SourceInnerFrobenius
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
open Integration
variable (p : ℂ[X]) (u : Aˣ)

variable (L : Submodule ℂ A) [Module.Finite ℂ L]

theorem inner_frobenius (hp : p.Separable) (he : aeval u.val p = 0)
    (hs : ∀ z ∈ L, conjMap u z ∈ L) {b : A} (hb : b ∈ L) (ht : PowerTangent p u b) :
    ∃ z ∈ L, b = z - conjMap u z := by
  let D : Module.End ℂ L :=
    (LinearMap.id - conjMap u).restrict (p := L) (q := L) (fun x hx => L.sub_mem hx (hs x hx))
  have e (x : L) : (D x).val = x.val - conjMap u x.val := rfl
  have fix (x : L) (hx : x ∈ LinearMap.ker D) : conjMap u x.val = x.val :=
    (sub_eq_zero.mp ((e x).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))).symm
  have hdis : Disjoint (LinearMap.range D) (LinearMap.ker D) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ h
    apply Subtype.ext
    apply tangent_fixed p u hp he _ (fix _ h)
    rw [e]
    exact tangent_inner p u he _
  have htop : LinearMap.range D ⊔ LinearMap.ker D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D) (LinearMap.ker D)
    rwa [hdis.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_add_finrank_ker] at h
  obtain ⟨_,⟨x,rfl⟩,y,hy,ey⟩ := Submodule.mem_sup.mp
    (show (⟨b,hb⟩ : L) ∈ LinearMap.range D ⊔ LinearMap.ker D by rw [htop];trivial)
  have eq : x.val - conjMap u x.val + y.val = b := congrArg Subtype.val ey
  have ht' : PowerTangent p u y.val := by
    rw [show y.val = b - (x.val - conjMap u x.val) by rw [← eq];abel]
    exact PowerTangent.sub p u ht (tangent_inner p u he _)
  rw [tangent_fixed p u hp he ht' (fix y hy),add_zero] at eq
  exact ⟨x.val,x.property,eq.symm⟩


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceInnerFrobenius


section SourceFrobeniusProjector
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem commuting_projection (u : (Module.End ℂ V)ˣ) (h : u.val.IsSemisimple)
    (S : Submodule ℂ V) (hs : ∀ x ∈ S, u.val x ∈ S) :
    ∃ p : Module.End ℂ V, LinearMap.IsProj S p ∧ conjMap u p = p := by
  obtain ⟨T,ht,hc⟩ := Module.End.isSemisimple_iff.mp h S (fun {x} hx => hs x hx)
  let p := S.projection T hc
  have hp : LinearMap.IsProj S p :=
    ⟨fun x => Submodule.projection_apply_mem hc x,fun _ hx => Submodule.projection_apply_of_mem_left hc hx⟩
  refine ⟨p,hp,?_⟩
  have he : u.val * p = p * u.val := by
    ext x
    obtain ⟨s,h₁,t,h₂,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ T by rw [hc.sup_eq_top]; trivial)
    change u.val (p (s+t)) = p (u.val (s+t))
    have e : p t = 0 := Submodule.projection_apply_of_mem_right hc h₂
    have e' : p (u.val t) = 0 := Submodule.projection_apply_of_mem_right hc (ht h₂)
    rw [map_add p,map_add u.val s t,map_add p,e,e',add_zero,add_zero,
      show p s = s from Submodule.projection_apply_of_mem_left hc h₁,
      show p (u.val s) = _ from Submodule.projection_apply_of_mem_left hc (hs s h₁)]
  rw [conj_apply,he,mul_assoc,Units.mul_inv,mul_one]


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrobeniusProjector


section SourceInertiaProjector
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {W : Type} [Group W] [TopologicalSpace W] [Module.Finite ℂ V]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

omit [Module.Finite ℂ V] in
theorem projector_average {ι : Type} [Fintype ι] [Nonempty ι]
    (S : Submodule ℂ V) (f : ι → Module.End ℂ V)
    (h : ∀ i, LinearMap.IsProj S (f i)) :
    LinearMap.IsProj S ((Fintype.card ι : ℂ)⁻¹ • ∑ i, f i) := by
  constructor
  · intro x
    simp only [LinearMap.smul_apply,LinearMap.sum_apply]
    exact S.smul_mem _ (S.sum_mem (fun i _ => (h i).map_mem x))
  · intro x hx
    have he (i : ι) : f i x = x := (h i).map_id x hx
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,he,Finset.sum_const,
      Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hn,one_smul]

omit [Module.Finite ℂ V] in
theorem LocalWD.conjugate_projector (S : Submodule ℂ V)
    (hs : ∀ w x, x ∈ S → (P.r w).val.val x ∈ S)
    {p : Module.End ℂ V} (hp : LinearMap.IsProj S p)
    (i : inertiaImage P.r D.degree.ker) : LinearMap.IsProj S (conjMap i.val.val p) := by
  obtain ⟨u,hu⟩ := i.property
  change P.r u.val = i.val at hu
  rw [← hu]
  have hi (x : V) (hx : x ∈ S) : ((P.r u.val).val⁻¹).val x ∈ S := by
    simpa only [map_inv,Subgroup.coe_inv] using hs u.val⁻¹ x hx
  constructor
  · intro x
    exact hs _ _ (hp.map_mem _)
  · intro x hx
    change (P.r u.val).val.val (p (((P.r u.val).val⁻¹).val x)) = x
    rw [hp.map_id _ (hi x hx)]
    exact DFunLike.congr_fun (Units.mul_inv (P.r u.val).val) x


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInertiaProjector


section SourceWeilAverage
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

theorem LocalWD.conj_generators {p : Module.End ℂ V}
    (hf : conjMap (P.r D.frob).val p = p)
    (hi : ∀ i : inertiaImage P.r D.degree.ker, conjMap i.val.val p = p) :
    ∀ w, conjMap (P.r w).val p = p := by
  let H : Subgroup W :=
    { carrier := {w | conjMap (P.r w).val p = p}
      one_mem' := by simp [conj_apply]
      mul_mem' := by
        intro x y hx hy
        change conjMap (P.r (x*y)).val p = p
        rw [map_mul,Subgroup.coe_mul,← Integration.conj_mul,show conjMap (P.r y).val p = p from hy]
        exact hx
      inv_mem' := by
        intro x hx
        change conjMap (P.r x⁻¹).val p = p
        calc
          _ = conjMap (P.r x⁻¹).val (conjMap (P.r x).val p) :=
            congrArg _ (show conjMap (P.r x).val p = p from hx).symm
          _ = p := by simp [conj_apply,mul_assoc] }
  intro w
  let a := WeilSection.split D.degree D.frob D.degree_frob w
  have ha : a.val ∈ H := hi ⟨P.r a.val,a,rfl⟩
  have h := H.mul_mem ha (H.zpow_mem (show D.frob ∈ H from hf) (D.degree w).toAdd)
  change w ∈ H
  simpa only [a,WeilSection.split,inv_mul_cancel_right] using h

theorem LocalWD.fixed_sum [Fintype (inertiaImage P.r D.degree.ker)]
    {p : Module.End ℂ V} (hf : conjMap (P.r D.frob).val p = p) :
    ∀ w, conjMap (P.r w).val (∑ i : inertiaImage P.r D.degree.ker, conjMap i.val.val p) =
      ∑ i : inertiaImage P.r D.degree.ker, conjMap i.val.val p := by
  let f := fun i : inertiaImage P.r D.degree.ker => conjMap i.val.val p
  apply P.conj_generators
  · let e := inertiaPerm P.r D.degree.ker D.frob
    rw [map_sum,← Equiv.sum_comp e f]
    apply Finset.sum_congr rfl
    intro i _
    rw [Integration.conj_mul,← Subgroup.coe_mul,inertiaLaw,Subgroup.coe_mul,← Integration.conj_mul,hf]
  · intro i
    rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft i) f]
    apply Finset.sum_congr rfl
    intro j _
    rw [Integration.conj_mul]
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilAverage


section SourceWeilSemisimple
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

theorem LocalWD.weil_projector (S : Submodule ℂ V)
    (hs : ∀ w x, x ∈ S → (P.r w).val.val x ∈ S) :
    ∃ p : Module.End ℂ V, LinearMap.IsProj S p ∧ ∀ w, conjMap (P.r w).val p = p := by
  obtain ⟨p,hp,hf⟩ := commuting_projection _ P.frobeniusSemisimple S (hs D.frob)
  let := P.inertiaFinite
  let := Fintype.ofFinite (inertiaImage P.r D.degree.ker)
  refine ⟨_,projector_average S _ (P.conjugate_projector S hs hp),fun w => ?_⟩
  rw [map_smul,P.fixed_sum hf w]

abbrev LocalWD.weilAction : Representation ℂ W V :=
  (Units.coeHom _).comp (B.G.subtype.comp P.r)

theorem LocalWD.weil_semisimple : Representation.IsSemisimpleRepresentation P.weilAction := by
  rw [Representation.IsSemisimpleRepresentation,complementedLattice_iff]
  intro S
  obtain ⟨p,hp,he⟩ := P.weil_projector S.toSubmodule (fun w _ hx => S.apply_mem_toSubmodule w hx)
  have hk (w : W) {x : V} (hx : x ∈ LinearMap.ker p) : P.weilAction w x ∈ LinearMap.ker p := by
    have hc : p * (P.r w).val.val = (P.r w).val.val * p := by
      calc
        _ = conjMap (P.r w).val p * (P.r w).val.val := by rw [he]
        _ = _ := by rw [conj_apply,mul_assoc,Units.inv_mul,mul_one]
    change (p * (P.r w).val.val) x = 0
    rw [hc,mul_apply_eq_comp,LinearMap.mem_ker.mp hx,map_zero]
  let T : Subrepresentation P.weilAction := ⟨LinearMap.ker p,fun w _ hx => hk w hx⟩
  refine ⟨T,?_⟩
  rw [isCompl_iff,disjoint_iff,codisjoint_iff]
  exact ⟨Subrepresentation.toSubmodule_injective hp.isCompl.inf_eq_bot,
    Subrepresentation.toSubmodule_injective hp.isCompl.sup_eq_top⟩


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilSemisimple


section SourceWeilImageTuple
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {W V : Type} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

theorem LocalWD.tuple_generates :
    Subgroup.closure (Set.range P.weilTuple) = P.r.range := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact ⟨D.frob,rfl⟩
    | some i =>
      obtain ⟨u,hu⟩ := i.property
      exact ⟨u.val,hu⟩
  · rintro _ ⟨w,rfl⟩
    let a := WeilSection.split D.degree D.frob D.degree_frob w
    let i : inertiaImage P.r D.degree.ker := ⟨P.r a.val,a,rfl⟩
    let H := Subgroup.closure (Set.range P.weilTuple)
    have hf : P.r D.frob ∈ H := Subgroup.subset_closure ⟨none,rfl⟩
    have hi : P.r a.val ∈ H := Subgroup.subset_closure ⟨some i,rfl⟩
    have h := H.mul_mem hi (H.zpow_mem hf (D.degree w).toAdd)
    rw [← map_zpow,← map_mul] at h
    simpa only [a,WeilSection.split,inv_mul_cancel_right] using h

abbrev matrixAction {G : Subgroup (Module.End ℂ V)ˣ} (H : Subgroup G) :
    Representation ℂ H V := (Units.coeHom _).comp (G.subtype.comp H.subtype)

theorem LocalWD.tuple_semisimple :
    Representation.IsSemisimpleRepresentation (matrixAction (Subgroup.closure (Set.range P.weilTuple))) := by
  rw [P.tuple_generates,Representation.IsSemisimpleRepresentation,complementedLattice_iff]
  intro S
  let U : Subrepresentation P.weilAction := ⟨S.toSubmodule,fun w _ hx =>
    S.apply_mem_toSubmodule ⟨P.r w,w,rfl⟩ hx⟩
  have := P.weil_semisimple
  obtain ⟨T,ht⟩ := exists_isCompl U
  have hT (g : P.r.range) {v : V} (hv : v ∈ T.toSubmodule) :
      matrixAction P.r.range g v ∈ T.toSubmodule := by
    obtain ⟨g,w,rfl⟩ := g
    exact T.apply_mem_toSubmodule w hv
  refine ⟨⟨T.toSubmodule,fun g _ hx => hT g hx⟩,?_⟩
  rw [isCompl_iff,disjoint_iff,codisjoint_iff]
  have h1 := congrArg Subrepresentation.toSubmodule ht.inf_eq_bot
  have h2 := congrArg Subrepresentation.toSubmodule ht.sup_eq_top
  exact ⟨Subrepresentation.toSubmodule_injective h1,Subrepresentation.toSubmodule_injective h2⟩


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilImageTuple


section SourceAffineCocycle
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
open Integration
variable (p : ℂ[X]) (u : Aˣ)

variable (L : Submodule ℂ A) [Module.Finite ℂ L]

variable {W : Type} [Group W] {G : Subgroup Aˣ}
  (r : W →* G) (b : W → A)
  (coc : ∀ g h, b (g*h) = b g + conjMap (r g).val (b h))

def affineAction (r : W →* G) (b : W → A) (g : W) (x : A) := b g + conjMap (r g).val x

include coc in
theorem affine_mul (g h : W) (x : A) :
    affineAction r b (g*h) x = affineAction r b g (affineAction r b h x) := by
  simp only [affineAction,coc,map_mul,Subgroup.coe_mul,map_add,Integration.conj_mul,add_assoc]

include coc in
theorem affine_one (x : A) : affineAction r b 1 x = x := by
  have h := coc 1 1
  simp [conj_apply] at h
  simp [affineAction,h,conj_apply]

include coc in
def affine_stabilizer (x : A) : Subgroup W where
  carrier := {g | affineAction r b g x = x}
  one_mem' := affine_one r b coc x
  mul_mem' := by
    intro a d ha hd
    change affineAction r b (a*d) x = x
    rw [affine_mul r b coc,show affineAction r b d x = x from hd]
    exact ha
  inv_mem' := by
    intro a ha
    change affineAction r b a⁻¹ x = x
    calc
      _ = affineAction r b a⁻¹ (affineAction r b a x) :=
        congrArg _ (show affineAction r b a x = x from ha).symm
      _ = x := by rw [← affine_mul r b coc,inv_mul_cancel,affine_one r b coc]

theorem affine_mean {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → A) (w : W)
    (e : Equiv.Perm ι) (h : ∀ i, affineAction r b w (v i) = v (e i)) :
    affineAction r b w ((Fintype.card ι : ℂ)⁻¹ • ∑ i, v i) =
      (Fintype.card ι : ℂ)⁻¹ • ∑ i, v i := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd := congrArg (fun f : ι → A => (Fintype.card ι : ℂ)⁻¹ • ∑ i, f i) (funext h)
  simpa only [affineAction,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,
    Equiv.sum_comp,map_smul,map_sum] using hd


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceAffineCocycle


section SourceAffineInertia
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
open Integration
variable (p : ℂ[X]) (u : Aˣ)

variable (L : Submodule ℂ A) [Module.Finite ℂ L]

variable {W : Type} [Group W] {G : Subgroup Aˣ}
  (r : W →* G) (b : W → A)
  (coc : ∀ g h, b (g*h) = b g + conjMap (r g).val (b h))


variable (r₀ : W →* G) (same : ∀ g h, r₀ g = r₀ h → r g = r h ∧ b g = b h)
  (U : Subgroup W) [U.Normal] [Finite (inertiaImage r₀ U)]
  (f : W)

omit [Module.Finite ℂ L] in
include coc same U in
theorem inertia_average (hb : ∀ g, b g ∈ L)
    (hs : ∀ g x, x ∈ L → conjMap (r g).val x ∈ L)
    (x : A) (hx : x ∈ L) (hf : affineAction r b f x = x) :
    ∃ y ∈ L, affineAction r b f y = y ∧ ∀ i ∈ U, affineAction r b i y = y := by
  let := Fintype.ofFinite (inertiaImage r₀ U)
  have h (i : inertiaImage r₀ U) : ∃ w : U, r₀ w.val = i.val := i.property
  choose s es using h
  let v := fun i => affineAction r b (s i).val x
  have hv (w : W) (i : inertiaImage r₀ U) (e : r₀ w = i.val) : affineAction r b w x = v i := by
    have he := e.trans (es i).symm
    unfold v affineAction
    rw [(same _ _ he).2,(same _ _ he).1]
  refine ⟨(Fintype.card (inertiaImage r₀ U) : ℂ)⁻¹ • ∑ i, v i,
    L.smul_mem _ (L.sum_mem (fun i _ => L.add_mem (hb _) (hs _ _ hx))),?_,?_⟩
  · apply affine_mean r b v f (inertiaPerm r₀ U f)
    intro i
    have h' : r₀ (f * (s i).val * f⁻¹) = (inertiaPerm r₀ U f i).val := by
      rw [map_mul,map_mul,map_inv,es]
      rfl
    rw [← hv _ _ h',affine_mul r b coc]
    have hfix : affineAction r b f⁻¹ x = x :=
      (affine_stabilizer r b coc x).inv_mem (show f ∈ affine_stabilizer r b coc x from hf)
    rw [hfix,affine_mul r b coc]
  · intro w hw
    let j : inertiaImage r₀ U := ⟨r₀ w,⟨w,hw⟩,rfl⟩
    apply affine_mean r b v w (Equiv.mulLeft j)
    intro i
    unfold v
    rw [← affine_mul r b coc]
    apply hv
    rw [map_mul,es]
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceAffineInertia


section SourceWeilCocycle
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
open Integration
variable (p : ℂ[X]) (u : Aˣ)

variable (L : Submodule ℂ A) [Module.Finite ℂ L]

variable {W : Type} [Group W] {G : Subgroup Aˣ}
  (r : W →* G) (b : W → A)
  (coc : ∀ g h, b (g*h) = b g + conjMap (r g).val (b h))


variable (r₀ : W →* G) (same : ∀ g h, r₀ g = r₀ h → r g = r h ∧ b g = b h)

variable [TopologicalSpace W] (D : WeilFrame W)

include coc same in
theorem weil_cocycle [Finite (inertiaImage r₀ D.degree.ker)]
    (hb : ∀ g, b g ∈ L) (hs : ∀ g x, x ∈ L → conjMap (r g).val x ∈ L)
    (hp : p.Separable) (he : aeval (r D.frob).val.val p = 0)
    (ht : readPowers p (fun i => b (D.frob ^ i) * (r D.frob).val.val ^ i) = 0) :
    ∃ x ∈ L, ∀ g, b g = x - conjMap (r g).val x := by
  have h : PowerTangent p (r D.frob).val (b D.frob) := by
    refine ⟨fun i => b (D.frob ^ i),?_,fun i => ?_,ht⟩
    · have h0 := coc 1 1
      simpa [conj_apply] using h0
    · simp only [pow_succ',coc]
  obtain ⟨x,hx,e⟩ := inner_frobenius p _ L hp he (hs D.frob) (hb D.frob) h
  obtain ⟨y,hy,hf,hi⟩ := inertia_average L r b coc r₀ same D.degree.ker D.frob hb hs x hx
    (eq_sub_iff_add_eq.mp e)
  refine ⟨y,hy,fun g => eq_sub_iff_add_eq.mpr ?_⟩
  let H := affine_stabilizer r b coc y
  let a := WeilSection.split D.degree D.frob D.degree_frob g
  have ha : a.val ∈ H := hi _ a.property
  have hc := H.mul_mem ha (H.zpow_mem (show D.frob ∈ H from hf) (D.degree g).toAdd)
  change g ∈ H
  simpa only [a,WeilSection.split,inv_mul_cancel_right] using hc


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceWeilCocycle


section SourceFamilyDifferential
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration Polynomial
variable [Module.Finite ℂ A] {W : Type} [Group W] {G : Subgroup Aˣ}
  {j : Probe X} {r : X → W →* G} {s : W →* G} {v : W → A}
  (h : ∀ g, j.matrix (fun x => (r x g).val.val) (s g).val.val (v g))

def logSpeed (s : W →* G) (v : W → A) (g : W) := v g * ((s g).val⁻¹).val

include h in
theorem velocity_mul (g k : W) :
    v (g*k) = v g * (s k).val.val + (s g).val.val * v k := by
  have e := h (g*k)
  simp only [map_mul,Subgroup.coe_mul,Units.val_mul] at e
  exact (e.unique ((h g).mul (h k))).2

include h in
theorem logSpeed_mul (g k : W) :
    logSpeed s v (g*k) = logSpeed s v g + conjMap (s g).val (logSpeed s v k) := by
  simp only [logSpeed,velocity_mul h,map_mul,Subgroup.coe_mul,mul_inv_rev,
    Units.val_mul,conj_apply,add_mul,mul_assoc,Units.mul_inv_cancel_left]

include h in
theorem probe_same (g k : W) (e : ∀ x, r x g = r x k) :
    s g = s k ∧ logSpeed s v g = logSpeed s v k := by
  have q := h g
  simp only [e] at q
  obtain ⟨u,v'⟩ := q.unique (h k)
  have eq : s g = s k := Subtype.ext (Units.ext u)
  exact ⟨eq,by rw [logSpeed,logSpeed,v',eq]⟩

include h in
theorem probe_relation (p : ℂ[X]) (g : W) (hp : ∀ x, aeval (r x g).val.val p = 0) :
    aeval (s g).val.val p = 0 ∧
    readPowers p (fun i => logSpeed s v (g^i) * (s g).val.val ^ i) = 0 := by
  have h' : j.matrix (fun x => readPowers p (fun i => (r x g).val.val ^ i))
      (readPowers p (fun i => (s g).val.val ^ i)) (readPowers p (fun i => v (g^i))) := by
    apply Probe.matrix.sum p.support (f := fun i x => p.coeff i • (r x g).val.val ^ i)
    intro i _
    simpa only [map_pow,Subgroup.coe_pow,Units.val_pow_eq_pow_val] using (h (g^i)).smul (p.coeff i)
  simp only [read_eval,hp] at h'
  have eq (i : ℕ) : logSpeed s v (g^i) * (s g).val.val ^ i = v (g^i) := by
    rw [logSpeed,map_pow,Subgroup.coe_pow,← Units.val_pow_eq_pow_val,mul_assoc,Units.inv_mul,mul_one]
  simp only [eq]
  exact h'.unique (j.matrix_const 0)


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceFamilyDifferential


section SourcePolynomialProbe
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration MvPolynomial
variable {j : Probe X}

theorem Probe.poly {I : Type} (F : I → X → ℂ) (z v : I → ℂ)
    (h : ∀ i, j.read (F i) (z i) (v i)) (p : MvPolynomial I ℂ) :
    ∃ b, j.read (fun x => eval (fun i => F i x) p) (eval z p) b ∧
      HasDerivAt (fun t : ℂ => eval (fun i => z i + t * v i) p) b 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact ⟨0,j.const c,hasDerivAt_const _ _⟩
  | add p q hp hq =>
    obtain ⟨a,ha,da⟩ := hp
    obtain ⟨b,hb,db⟩ := hq
    simp only [map_add]
    exact ⟨_,j.add ha hb,da.fun_add db⟩
  | mul_X p i hp =>
    obtain ⟨a,ha,da⟩ := hp
    simp only [map_mul,eval_X]
    refine ⟨_,j.mul ha (h i),?_⟩
    have db : HasDerivAt (fun t : ℂ => z i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (z i)
    simpa only [zero_mul,add_zero] using da.fun_mul db


theorem Probe.vanish {I : Type} (F : I → X → ℂ) (z v : I → ℂ)
    (h : ∀ i, j.read (F i) (z i) (v i)) (p : MvPolynomial I ℂ)
    (he : ∀ x, eval (fun i => F i x) p = 0) :
    eval z p = 0 ∧ HasDerivAt (fun t : ℂ => eval (fun i => z i + t * v i) p) 0 0 := by
  obtain ⟨b,hb,hd⟩ := j.poly F z v h p
  rw [funext he] at hb
  exact ⟨(j.zero hb).1,(j.zero hb).2 ▸ hd⟩

theorem Probe.matrix.vanish {f : X → A} {a b : A} (h : j.matrix f a b)
    (p : MvPolynomial (Module.Dual ℂ A) ℂ)
    (he : ∀ x, eval (fun l => l (f x)) p = 0) :
    eval (fun l => l a) p = 0 ∧ HasDerivAt (fun t : ℂ => eval (fun l => l (a + t • b)) p) 0 0 := by
  simp only [map_add,map_smul,smul_eq_mul]
  exact j.vanish (I := Module.Dual ℂ A) (fun l x => l (f x)) (fun l => l a) (fun l => l b) h p he

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem Probe.in_group (hc : RelativelyClosed J) {f : X → (Module.End ℂ V)ˣ}
    (hf : ∀ x, f x ∈ J) {a : (Module.End ℂ V)ˣ} {b : Module.End ℂ V}
    (h : j.matrix (fun x => (f x).val) a.val b) : a ∈ J :=
  hc a fun p hp => (h.vanish p fun x => hp _ (hf x)).1

theorem Probe.at_one {f : X → (Module.End ℂ V)ˣ}
    (hf : ∀ x, f x ∈ J) {b : Module.End ℂ V}
    (h : j.matrix (fun x => (f x).val) 1 b) : Tangent J b :=
  fun p hp => (h.vanish p fun x => hp _ (hf x)).2


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourcePolynomialProbe


section SourceProbeComponent
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V}
  {j : Probe X} {r : X → W →* B.G} {s : W →* B.G} {v : W → Module.End ℂ V}
  (h : ∀ g, j.matrix (fun x => (r x g).val.val) (s g).val.val (v g))

attribute [local instance] DualFrame.groupDelta
include h in
theorem component_probe (g : W) (u : B.G) (he : ∀ x, B.proj (r x g) = B.proj u) :
    B.proj (s g) = B.proj u := by
  have hf (x : X) : (r x g * u⁻¹).val ∈ B.J := by
    rw [← B.kernel,map_mul,map_inv,he,mul_inv_cancel]
  have ht := (h g).mul (j.matrix_const (u⁻¹).val.val)
  have hm : (s g * u⁻¹).val ∈ B.J :=
    j.in_group B.closed (f := fun x => (r x g * u⁻¹).val) hf
      (a := (s g * u⁻¹).val) ht
  rwa [← B.kernel,map_mul,map_inv,mul_inv_eq_one] at hm

include h in
theorem logSpeed_tangent (g : W) (u : B.G) (he : ∀ x, B.proj (r x g) = B.proj u) :
    Tangent B.J (logSpeed s v g) := by
  have hf (x : X) : (r x g * (s g)⁻¹).val ∈ B.J := by
    rw [← B.kernel,map_mul,map_inv,he,component_probe h g u he,mul_inv_cancel]
  have ht := (h g).mul (j.matrix_const ((s g).val⁻¹).val)
  rw [Units.mul_inv,mul_zero,add_zero] at ht
  exact j.at_one (f := fun x => (r x g * (s g)⁻¹).val) hf ht


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceProbeComponent


section SourceOrbitPolynomial
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V}
  {j : Probe X} {r : X → W →* B.G} {s : W →* B.G} {v : W → Module.End ℂ V}
  (h : ∀ g, j.matrix (fun x => (r x g).val.val) (s g).val.val (v g))
attribute [local instance] DualFrame.groupDelta

open Polynomial
variable {D : WeilFrame W} (P : LocalWD D B)

theorem conj_aeval {H : Subgroup Aˣ} (a z : H) (p : ℂ[X]) :
    aeval (a*z*a⁻¹).val.val p = conjMap a.val (aeval z.val.val p) := by
  rw [← read_eval,← read_eval]
  unfold readPowers
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : (a*z*a⁻¹)^i = a*z^i*a⁻¹ := (map_pow (MulAut.conj a) z i).symm
  dsimp only
  rw [map_smul,← Units.val_pow_eq_pow_val,← Subgroup.coe_pow,e,conj_apply]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Subgroup.coe_pow,Units.val_pow_eq_pow_val]

include h in
theorem orbit_polynomial (hc : ∀ x, ∃ a : B.G, a.val ∈ B.J ∧ ∀ g, r x g = a * P.r g * a⁻¹) :
    ∃ p : ℂ[X], p.Separable ∧ aeval (s D.frob).val.val p = 0 ∧
      readPowers p (fun i => logSpeed s v (D.frob^i) * (s D.frob).val.val ^ i) = 0 := by
  let p := minpoly ℂ (P.r D.frob).val.val
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr
    P.frobeniusSemisimple.minpoly_squarefree
  refine ⟨p,hp,probe_relation h p D.frob ?_⟩
  intro x
  obtain ⟨a,_,ha⟩ := hc x
  rw [ha,conj_aeval,minpoly.aeval,map_zero]


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitPolynomial


section SourceWeilOrbitRigidity
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V}
  {j : Probe X} {r : X → W →* B.G} {s : W →* B.G} {v : W → Module.End ℂ V}
  (h : ∀ g, j.matrix (fun x => (r x g).val.val) (s g).val.val (v g))
attribute [local instance] DualFrame.groupDelta

open Polynomial
variable {D : WeilFrame W} (P : LocalWD D B)

  (hc : ∀ x, ∃ a : B.G, a.val ∈ B.J ∧ ∀ g, r x g = a * P.r g * a⁻¹)

include h hc in
theorem orbit_rigidity :
    ∃ Y, Tangent B.J Y ∧ ∀ g, v g = Y * (s g).val.val - (s g).val.val * Y := by
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ B.J
  have h₁ (g k : W) (e : P.r g = P.r k) :
      s g = s k ∧ logSpeed s v g = logSpeed s v k := by
    apply probe_same h
    intro x
    obtain ⟨a,_,ha⟩ := hc x
    rw [ha,e,ha]
  have h₂ (g : W) : logSpeed s v g ∈ L := by
    apply (hL _).mpr
    apply logSpeed_tangent h g (P.r g)
    intro x
    obtain ⟨a,ha,he⟩ := hc x
    rw [he,map_mul,map_mul,map_inv,(B.kernel a).mpr ha,inv_one,one_mul,mul_one]
  have h₃ (g : W) (z) (hz : z ∈ L) : conjMap (s g).val z ∈ L :=
    (hL _).mpr (Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J (s g).val
      (B.normal _ (s g).property) z ((hL _).mp hz))
  obtain ⟨p,hp,he,ht⟩ := orbit_polynomial h P hc
  let := P.inertiaFinite
  obtain ⟨Y,hY,hv⟩ := weil_cocycle p L s _ (logSpeed_mul h) P.r h₁ D h₂ h₃ hp he ht
  refine ⟨Y,(hL _).mp hY,fun g => ?_⟩
  have e := congrArg (fun z => z * (s g).val.val) (hv g)
  simpa only [logSpeed,sub_mul,conj_apply,mul_assoc,Units.inv_mul,mul_one] using e


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceWeilOrbitRigidity


section SourceOrbitDerivations
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R] (χ : R →ₐ[ℂ] ℂ) (I : Ideal R)
local notation "mχ" => RingHom.ker χ

def LiftsAt : Prop :=
  ∀ d : R →ₗ[ℂ] ℂ, (∀ a b, d (a*b) = d a * χ b + χ a * d b) →
    ∃ D : Derivation ℂ R R, (∀ x, χ (D x) = d x) ∧ ∀ x ∈ I, D x ∈ I

def centered : R →ₗ[ℂ] R := LinearMap.id - (Algebra.linearMap ℂ R).comp χ.toLinearMap

theorem centered_eval (a : R) : centered χ a = a - χ a • (1 : R) := by
  change a - algebraMap ℂ R (χ a) = _
  rw [Algebra.smul_def,mul_one]

theorem centered_mem (a : R) : centered χ a ∈ mχ := by
  rw [RingHom.mem_ker,centered_eval,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]

theorem point_rule (d : R →ₗ[ℂ] ℂ) (h1 : d 1 = 0) (h : ∀ a b, a ∈ mχ → b ∈ mχ → d (a*b) = 0)
    (a b : R) : d (a*b) = d a * χ b + χ a * d b := by
  have he := h _ _ (centered_mem χ a) (centered_mem χ b)
  simp only [centered_eval,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    map_sub,map_smul,h1,smul_eq_mul] at he
  linear_combination he

theorem first_residual (E : Derivation ℂ R R) (hE : ∀ x, E x ∈ mχ)
    (l : R →ₗ[ℂ] ℂ) (hl : ∀ x ∈ (mχ ^ 2 : Ideal R), l x = 0) :
    ∃ d : R →ₗ[ℂ] ℂ, (∀ a b, d (a*b) = d a * χ b + χ a * d b) ∧
      ∀ x ∈ mχ, d x = l (x - E x) := by
  let d := l.comp (centered χ - E.toLinearMap)
  have he (x : R) (hx : x ∈ mχ) : d x = l (x - E x) := by
    change l (centered χ x - E x) = _
    rw [centered_eval,RingHom.mem_ker.mp hx,zero_smul,sub_zero]
  refine ⟨d,point_rule χ d ?_ ?_,he⟩
  · change l (centered χ 1 - E 1) = _
    simp [centered_eval]
  · intro a b ha hb
    rw [he _ (Ideal.mul_mem_left _ _ hb),map_sub,E.leibniz,smul_eq_mul,smul_eq_mul,map_add]
    rw [sq] at hl
    rw [hl _ (Ideal.mul_mem_mul ha hb),hl _ (Ideal.mul_mem_mul ha (hE b)),
      hl _ (Ideal.mul_mem_mul hb (hE a)),add_zero,sub_zero]


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitDerivations


section SourceOrbitEulerStep
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R] (χ : R →ₐ[ℂ] ℂ) (I : Ideal R)
local notation "mχ" => RingHom.ker χ

local notation "m₂" => (mχ ^ 2 : Ideal R)

theorem separate_residue {z : R} (hz : z ∉ m₂) :
    ∃ l : R →ₗ[ℂ] ℂ, l z = 1 ∧ ∀ x ∈ m₂, l x = 0 := by
  have h : z ∉ (m₂).restrictScalars ℂ := hz
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(f z)⁻¹ • f,inv_mul_cancel₀ hf,fun x hx => ?_⟩
  have hv : f x ∈ Submodule.map f ((m₂).restrictScalars ℂ) := ⟨x,hx,rfl⟩
  rw [he,Submodule.mem_bot] at hv
  rw [LinearMap.smul_apply,hv,smul_zero]

theorem scaled_residual {z : R} (hz : z ∈ mχ) (a : R) (c : ℂ) (ha : χ a = c) :
    z * a - c • z ∈ m₂ := by
  rw [sq,← ha]
  have he := Ideal.mul_mem_mul hz (centered_mem χ a)
  rwa [centered_eval,mul_sub,mul_smul_comm,mul_one] at he

theorem euler_step (lift : LiftsAt χ I)
    (E : Derivation ℂ R R) (hE : ∀ x, E x ∈ mχ) (hI : ∀ x ∈ I, E x ∈ mχ * I)
    {a : R} (ha : a ∈ mχ) :
    ∃ F : Derivation ℂ R R, (∀ x, F x ∈ mχ) ∧ (∀ x ∈ I, F x ∈ mχ * I) ∧
      a - F a ∈ m₂ ∧ ∀ x ∈ mχ, x - E x ∈ m₂ → x - F x ∈ m₂ := by
  by_cases he : a - E a ∈ m₂
  · exact ⟨E,hE,hI,he,fun _ _ h => h⟩
  obtain ⟨l,hl,hl'⟩ := separate_residue χ he
  obtain ⟨d,hd,hd'⟩ := first_residual χ E hE l hl'
  obtain ⟨D,hD,hD'⟩ := lift d hd
  let z := a - E a
  have hz : z ∈ mχ := (mχ).sub_mem ha (hE a)
  refine ⟨E + z • D,fun x => (mχ).add_mem (hE x) (Ideal.mul_mem_right _ _ hz),
    fun x hx => (mχ * I).add_mem (hI x hx) (Ideal.mul_mem_mul hz (hD' x hx)),?_,?_⟩
  · change a - (E a + z * D a) ∈ m₂
    have h := scaled_residual χ hz (D a) 1 ((hD a).trans ((hd' a ha).trans hl))
    rw [one_smul] at h
    rw [← sub_sub,← neg_sub]
    exact (m₂).neg_mem h
  · intro x hx he'
    change x - (E x + z * D x) ∈ m₂
    have h := scaled_residual χ hz (D x) 0 ((hD x).trans ((hd' x hx).trans (hl' _ he')))
    rw [zero_smul,sub_zero] at h
    rw [← sub_sub]
    exact (m₂).sub_mem he' h


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitEulerStep


section SourceOrbitEuler
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R] (χ : R →ₐ[ℂ] ℂ) (I : Ideal R)
local notation "mχ" => RingHom.ker χ

local notation "m₂" => (mχ ^ 2 : Ideal R)

theorem euler_finite (lift : LiftsAt χ I) (s : Finset R) (hs : ∀ x ∈ s, x ∈ mχ) :
    ∃ E : Derivation ℂ R R, (∀ x, E x ∈ mχ) ∧ (∀ x ∈ I, E x ∈ mχ * I) ∧ ∀ x ∈ s, x - E x ∈ m₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,fun _ => (mχ).zero_mem,fun _ _ => (mχ * I).zero_mem,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨E,hE,hI,he⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨F,hF,hJ,hf,hg⟩ := euler_step χ I lift E hE hI (hs a (Finset.mem_insert_self _ _))
    refine ⟨F,hF,hJ,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hf
    · exact hg x (hs x hx) (he x h)

theorem euler_field [IsNoetherianRing R] (lift : LiftsAt χ I) :
    ∃ E : Derivation ℂ R R, (∀ x, E x ∈ mχ) ∧ (∀ x ∈ I, E x ∈ mχ * I) ∧ ∀ x ∈ mχ, x - E x ∈ m₂ := by
  obtain ⟨s,hs⟩ := (mχ).fg_of_isNoetherianRing
  have h : ∀ x ∈ s, x ∈ mχ := fun x hx => hs ▸ Submodule.subset_span (R := R) (s := (s : Set R)) hx
  obtain ⟨E,hE,hI,he⟩ := euler_finite χ I lift s h
  refine ⟨E,hE,hI,fun x hx => ?_⟩
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact he a ha
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,add_sub_add_comm]
    exact (m₂).add_mem hx hy
  | smul c y hy ih =>
    change y ∈ Ideal.span (s : Set R) at hy
    rw [hs] at hy
    have hm := Ideal.mul_mem_mul hy (hE c)
    rw [← sq] at hm
    rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul,← sub_sub,← mul_sub]
    exact (m₂).sub_mem ((m₂).mul_mem_left c ih) hm


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitEuler


section SourceOrbitOrder
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R] (χ : R →ₐ[ℂ] ℂ) (I : Ideal R)
local notation "mχ" => RingHom.ker χ

local notation "m₂" => (mχ ^ 2 : Ideal R)

theorem euler_order (E : Derivation ℂ R R) (hE : ∀ x, E x ∈ mχ)
    (he : ∀ x ∈ mχ, x - E x ∈ m₂) (n : ℕ) :
    ∀ x ∈ (mχ)^n, n • x - E x ∈ (mχ)^(n+1) := by
  induction n with
  | zero =>
    intro x _
    rw [zero_smul,zero_sub,pow_one]
    exact (mχ).neg_mem (hE x)
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h₁ := Ideal.mul_mem_mul ha (ih b hb)
      have h₂ := Ideal.mul_mem_mul (he a ha) hb
      rw [← pow_succ'] at h₁
      rw [← pow_add,show 2+n = n+1+1 by omega] at h₂
      rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul]
      convert ((mχ)^(n+1+1)).add_mem h₁ h₂ using 1
      rw [succ_nsmul,mul_sub,sub_mul,mul_smul_comm,mul_comm (E a)]
      abel
    · intro a b ha hb
      rw [map_add,smul_add,add_sub_add_comm]
      exact ((mχ)^(n+1+1)).add_mem ha hb

theorem orbit_ideal_zero [IsNoetherianRing R] [IsDomain R] (lift : LiftsAt χ I)
    (h : I ≤ mχ) : I = ⊥ := by
  obtain ⟨E,hE,hI,he⟩ := euler_field χ I lift
  have hs (n : ℕ) : I ≤ (mχ)^(n+1) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro x hx
      have hm := euler_order χ E hE he (n+1) x (ih hx)
      have ht : E x ∈ (mχ)^(n+1+1) := by
        rw [pow_succ']
        exact (mul_le_mul_right ih (mχ)) (hI x hx)
      have hl := ((mχ)^(n+1+1)).add_mem hm ht
      rw [sub_add_cancel,← Nat.cast_smul_eq_nsmul ℂ] at hl
      have hk : ((↑(n+1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hc := (((mχ)^(n+1+1) : Ideal R).restrictScalars ℂ).smul_mem
        (↑(n+1 : ℕ) : ℂ)⁻¹ hl
      rw [smul_smul,inv_mul_cancel₀ hk,one_smul] at hc
      exact hc
  have hpow (n : ℕ) : I ≤ (mχ)^n := by
    cases n with
    | zero => simp
    | succ n => exact hs n
  have ne : (mχ) ≠ ⊤ := (RingHom.ker_isPrime χ).ne_top
  exact bot_unique ((le_iInf hpow).trans_eq (Ideal.iInf_pow_eq_bot_of_isDomain (mχ) ne))


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitOrder


section SourceOrbitRing
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

def entry (J : Subgroup Aˣ) (z : A) (l : Module.Dual ℂ A) (x : J) : ℂ :=
  l (conjMap x.val z)

def orbitRing (J : Subgroup Aˣ) (u : ι → G) : Subalgebra ℂ (J → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i : ι × Module.Dual ℂ A => entry J (u i.1).val.val i.2)

theorem entry_mem (u : ι → G) (i : ι) (l : Module.Dual ℂ A) :
    entry J (u i).val.val l ∈ orbitRing J u :=
  Algebra.subset_adjoin ⟨(i,l),rfl⟩

variable [Module.Finite ℂ A]

theorem orbit_finite [Finite ι] (J : Subgroup Aˣ) (u : ι → G) :
    Algebra.FiniteType ℂ (orbitRing J u) := by
  classical
  let := Fintype.ofFinite ι
  let B := Module.finBasis ℂ A
  let v := fun i : ι × Fin (Module.finrank ℂ A) => entry J (u i.1).val.val (B.coord i.2)
  let S := Algebra.adjoin ℂ (Set.range v)
  apply (Subalgebra.fg_iff_finiteType _).mp
  refine ⟨Finset.univ.image v,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact entry_mem u _ _
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,l⟩,rfl⟩
  change entry J (u i).val.val l ∈ S
  have e : entry J (u i).val.val l = ∑ k, l (B k) • v (i,k) := by
    funext t
    unfold entry
    conv_lhs => rw [← B.sum_repr (conjMap t.val (u i).val.val),map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,v,entry,Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact S.sum_mem fun k _ => S.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,k))) _


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitRing


section SourceOrbitSubalgebra
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable [Module.Finite ℂ A] (J : Subgroup Aˣ) (u : ι → G)

def readable : Subalgebra ℂ A where
  carrier := {z | ∀ l, entry J z l ∈ orbitRing J u}
  add_mem' := by
    intro a b ha hb l
    have e : entry J (a+b) l = entry J a l + entry J b l := by
      ext x
      simp [entry]
    rw [e]
    exact add_mem (ha l) (hb l)
  algebraMap_mem' := by
    intro c l
    have e : entry J (algebraMap ℂ A c) l = algebraMap ℂ (J → ℂ) (l (algebraMap ℂ A c)) := by
      funext x
      change l (conjMap x.val _) = l _
      rw [conj_apply,← Algebra.commutes,mul_assoc,Units.mul_inv,mul_one]
    rw [e]
    exact (orbitRing J u).algebraMap_mem _
  mul_mem' := by
    intro a b ha hb l
    let B := Module.finBasis ℂ A
    let R := fun i => l.comp (LinearMap.mul ℂ A (B i))
    have e : entry J (a*b) l = ∑ i, entry J a (B.coord i) * entry J b (R i) := by
      funext x
      have he : conjMap x.val (a*b) = conjMap x.val a * conjMap x.val b := by
        simp only [conj_apply,mul_assoc,Units.inv_mul_cancel_left]
      simp only [entry,he,Finset.sum_apply,Pi.mul_apply]
      conv_lhs => rw [← B.sum_repr (conjMap x.val a)]
      simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,R,
        LinearMap.comp_apply,Module.Basis.coord_apply]
      rfl
    rw [e]
    exact (orbitRing J u).sum_mem fun i _ => mul_mem (ha _) (hb _)

theorem inverse_in_finite (S : Subalgebra ℂ A) (z : Aˣ) (hz : z.val ∈ S) :
    (z⁻¹).val ∈ S := by
  let f := LinearMap.mulLeft ℂ (⟨z.val,hz⟩ : S)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (z.isUnit.mul_left_cancel (congrArg Subtype.val h))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  have e : z.val * x.val = 1 := congrArg Subtype.val hx
  rw [show (z⁻¹).val = x.val by rw [← Units.inv_mul_cancel_left z x.val,e,mul_one]]
  exact x.property


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitSubalgebra


section SourceOrbitCharacterProbe
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable [Module.Finite ℂ A] {u : ι → G} (χ : orbitRing J u →ₐ[ℂ] ℂ)
  (d : orbitRing J u →ₗ[ℂ] ℂ)
  (hd : ∀ a b, d (a*b) = d a * χ b + χ a * d b)

theorem generated_readable (z : G) (hz : z ∈ Subgroup.closure (Set.range u)) :
    z.val.val ∈ readable J u := by
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact entry_mem u i
  | one => exact (readable J u).one_mem
  | mul a b _ _ ha hb => exact (readable J u).mul_mem ha hb
  | inv a _ ha => exact inverse_in_finite _ a.val ha

def pointProbe {X : Type} {R : Subalgebra ℂ (X → ℂ)} (φ : R →ₐ[ℂ] ℂ)
    (δ : R →ₗ[ℂ] ℂ) (hδ : ∀ a b, δ (a*b) = δ a * φ b + φ a * δ b) : Probe X where
  read f a b := ∃ x : R, x.val = f ∧ φ x = a ∧ δ x = b
  const a := by
    have h := hδ 1 1
    simp at h
    refine ⟨algebraMap ℂ R a,rfl,φ.commutes a,?_⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h,smul_zero]
  add := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl,rfl⟩ ⟨y,rfl,rfl,rfl⟩
    exact ⟨x+y,rfl,map_add _ _ _,map_add _ _ _⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl,rfl⟩ ⟨y,rfl,rfl,rfl⟩
    exact ⟨x*y,rfl,map_mul _ _ _,hδ x y⟩
  zero := by
    rintro _ _ ⟨x,hx,rfl,rfl⟩
    rw [show x = 0 from Subtype.ext hx,map_zero,map_zero]
    exact ⟨rfl,rfl⟩

def matrixRead (z : A) (hz : z ∈ readable J u) : A :=
  let B := Module.finBasis ℂ A
  ∑ i, d ⟨_,hz (B.coord i)⟩ • B i

theorem matrixRead_apply (z : A) (hz : z ∈ readable J u) (l : Module.Dual ℂ A) :
    l (matrixRead d z hz) = d ⟨_,hz l⟩ := by
  let B := Module.finBasis ℂ A
  have e : (⟨_,hz l⟩ : orbitRing J u) =
      ∑ i, l (B i) • (⟨_,hz (B.coord i)⟩ : orbitRing J u) := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : J => ℂ) t).comp (orbitRing J u).val
    change l (conjMap t.val z) = ev _
    rw [map_sum]
    conv_lhs => rw [← B.sum_repr (conjMap t.val z),map_sum]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e,map_sum]
  unfold matrixRead
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem probe_read (z : A) (hz : z ∈ readable J u) :
    (pointProbe χ d hd).matrix (fun t => conjMap t.val z)
      (matrixRead χ.toLinearMap z hz) (matrixRead d z hz) :=
  fun l => ⟨⟨_,hz l⟩,rfl,(matrixRead_apply χ.toLinearMap z hz l).symm,(matrixRead_apply d z hz l).symm⟩


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitCharacterProbe


section SourceProbeRepresentation
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
variable {X A : Type} [Ring A] [Algebra ℂ A]

open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V}
  {j : Probe X} {r : X → W →* B.G} {s : W →* B.G} {v : W → Module.End ℂ V}

attribute [local instance] DualFrame.groupDelta

theorem probe_representation (P : W →* B.G)
    (hc : ∀ x, ∃ a : B.G, a.val ∈ B.J ∧ ∀ g, r x g = a * P g * a⁻¹)
    {q : W → Module.End ℂ V}
    (h : ∀ g, j.matrix (fun x => (r x g).val.val) (q g) (v g)) :
    ∃ σ : W →* B.G, ∀ g, (σ g).val.val = q g := by
  have h1 : q 1 = 1 := by
    have h' := h 1
    simp only [map_one,Subgroup.coe_one,Units.val_one] at h'
    exact (h'.unique (j.matrix_const 1)).1
  have hm (a b : W) : q (a*b) = q a * q b := by
    have h' := h (a*b)
    simp only [map_mul,Subgroup.coe_mul,Units.val_mul] at h'
    exact (h'.unique ((h a).mul (h b))).1
  let f : W →* Module.End ℂ V := ⟨⟨q,h1⟩,hm⟩
  have hf (g : W) : f.toHomUnits g ∈ B.G := by
    have ht (x : X) : (r x g * (P g)⁻¹).val ∈ B.J := by
      obtain ⟨a,ha,e⟩ := hc x
      rw [← B.kernel,e,map_mul,map_mul,map_mul,map_inv,map_inv,(B.kernel a).mpr ha,
        inv_one,one_mul,mul_one,mul_inv_cancel]
    have hh : f.toHomUnits g * (P g).val⁻¹ ∈ B.J :=
      j.in_group B.closed (f := fun x => (r x g * (P g)⁻¹).val) ht
        (a := f.toHomUnits g * (P g).val⁻¹) ((h g).mul (j.matrix_const ((P g).val⁻¹).val))
    simpa using B.G.mul_mem (B.sub hh) (P g).property
  exact ⟨f.toHomUnits.codRestrict B.G hf,fun _ => rfl⟩


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceProbeRepresentation


section SourceWeilRingTangent
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

def commTest (Y : A) (l : Module.Dual ℂ A) : Module.Dual ℂ A :=
  l.comp (LinearMap.mulLeft ℂ Y - LinearMap.mulRight ℂ Y)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W} (P : LocalWD D B)

theorem weil_ring_tangent (χ : orbitRing B.J P.weilTuple →ₐ[ℂ] ℂ)
    (d : orbitRing B.J P.weilTuple →ₗ[ℂ] ℂ)
    (hd : ∀ a b, d (a*b) = d a * χ b + χ a * d b) :
    ∃ Y, Tangent B.J Y ∧ ∀ i l,
      d ⟨_,entry_mem P.weilTuple i l⟩ = χ ⟨_,entry_mem P.weilTuple i (commTest Y l)⟩ := by
  let j := pointProbe χ d hd
  have hr (g : W) : (P.r g).val.val ∈ readable B.J P.weilTuple := by
    apply generated_readable
    rw [P.tuple_generates]
    exact ⟨g,rfl⟩
  let v := fun g => matrixRead d _ (hr g)
  let q := fun g => matrixRead χ.toLinearMap _ (hr g)
  let r := fun x : B.J => rebaseWeil (⟨x.val,B.sub x.property⟩ : B.G) P.r
  have hc (x : B.J) : ∃ a : B.G, a.val ∈ B.J ∧ ∀ g, r x g = a * P.r g * a⁻¹ :=
    ⟨⟨x.val,B.sub x.property⟩,x.property,fun g => rfl⟩
  have h (g : W) : j.matrix (fun x => (r x g).val.val) (q g) (v g) :=
    probe_read χ d hd _ (hr g)
  obtain ⟨σ,hσ⟩ := probe_representation P.r hc h
  have h' (g : W) : j.matrix (fun x => (r x g).val.val) (σ g).val.val (v g) := by
    rw [hσ]; exact h g
  obtain ⟨Y,hY,he⟩ := orbit_rigidity h' P hc
  refine ⟨Y,hY,fun i l => ?_⟩
  have hi : P.weilTuple i ∈ P.r.range := by
    rw [← P.tuple_generates]
    exact Subgroup.subset_closure ⟨i,rfl⟩
  obtain ⟨g,hg⟩ := hi
  have eq : l (v g) = commTest Y l (q g) := by rw [he,hσ]; rfl
  unfold v q at eq
  rw [matrixRead_apply,matrixRead_apply] at eq
  have e1 : (⟨_,hr g l⟩ : orbitRing B.J P.weilTuple) = ⟨_,entry_mem P.weilTuple i l⟩ :=
    Subtype.ext (congrArg (fun a : B.G => entry B.J a.val.val l) hg)
  have e2 : (⟨_,hr g (commTest Y l)⟩ : orbitRing B.J P.weilTuple) =
      ⟨_,entry_mem P.weilTuple i (commTest Y l)⟩ :=
    Subtype.ext (congrArg (fun a : B.G => entry B.J a.val.val (commTest Y l)) hg)
  rw [e1,e2] at eq
  exact eq


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceWeilRingTangent


section SourceOrbitTranslate
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable (u : ι → G)

theorem ring_induction {C : orbitRing J u → Prop}
    (gen : ∀ i l, C ⟨_,entry_mem u i l⟩)
    (constant : ∀ z, C (algebraMap ℂ _ z))
    (add : ∀ f g, C f → C g → C (f+g)) (mul : ∀ f g, C f → C g → C (f*g))
    (f : orbitRing J u) : C f := by
  obtain ⟨f,hf⟩ := f
  unfold orbitRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨⟨i,l⟩,rfl⟩ := h
    exact gen i l
  | algebraMap c => exact constant c
  | add a b _ _ ha hb => exact add _ _ ha hb
  | mul a b _ _ ha hb => exact mul _ _ ha hb

theorem translate_mem (a : J) (f : orbitRing J u) :
    (fun t => f.val (a*t)) ∈ orbitRing J u := by
  induction f using ring_induction u with
  | gen i l =>
    have he : (fun t : J => entry J (u i).val.val l (a*t)) =
        entry J (u i).val.val (l.comp (conjMap a.val)) := by
      funext t
      simp only [entry,LinearMap.comp_apply,Integration.conj_mul,Subgroup.coe_mul]
    exact he.symm ▸ entry_mem u i (l.comp (conjMap a.val))
  | constant c => exact (orbitRing J u).algebraMap_mem c
  | add f g hf hg => exact add_mem hf hg
  | mul f g hf hg => exact mul_mem hf hg

def shiftBy (a : J) : orbitRing J u →ₐ[ℂ] orbitRing J u where
  toFun f := ⟨_,translate_mem u a f⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem shift_one (f : orbitRing J u) : shiftBy u 1 f = f := by
  apply Subtype.ext
  funext t
  exact congrArg f.val (one_mul t)

theorem shift_comp (a b : J) (f : orbitRing J u) :
    shiftBy u a (shiftBy u b f) = shiftBy u (b*a) f := by
  apply Subtype.ext
  funext t
  exact congrArg f.val (mul_assoc b a t).symm


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitTranslate


section SourceOrbitFlow
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G J : Subgroup (Module.End ℂ V)ˣ} (u : ι → G) (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (hY : Tangent J Y)

def movingPoint (hc : RelativelyClosed J) (hY : Tangent J Y) (t : ℂ) : J :=
  ⟨_,exponential_mem hc hY t⟩

theorem moving_zero : movingPoint hc hY 0 = 1 :=
  Subtype.ext (Units.ext (expLine_zero Y))

def FlowRead (hc : RelativelyClosed J) (hY : Tangent J Y) (f g : orbitRing J u) :=
  ∀ χ : orbitRing J u →ₐ[ℂ] ℂ,
    HasDerivAt (fun t : ℂ => χ (shiftBy u (movingPoint hc hY t) f)) (χ g) 0

theorem flow_entry (i : ι) (l : Module.Dual ℂ (Module.End ℂ V)) :
    FlowRead u hc hY ⟨_,entry_mem u i l⟩ ⟨_,entry_mem u i (commTest Y l)⟩ := by
  intro χ
  have hm : (u i).val.val ∈ readable J u := entry_mem u i
  let Z := matrixRead χ.toLinearMap _ hm
  have he (t : ℂ) :
      χ (shiftBy u (movingPoint hc hY t) ⟨_,entry_mem u i l⟩) =
        l (conjMap (exponentialUnit Y t) Z) := by
    let a := movingPoint hc hY t
    have e : shiftBy u a (⟨_,entry_mem u i l⟩ : orbitRing J u) =
        ⟨_,hm (l.comp (conjMap a.val))⟩ := by
      apply Subtype.ext
      funext x
      change l (conjMap (a*x).val _) = l (conjMap a.val (conjMap x.val _))
      rw [Subgroup.coe_mul,Integration.conj_mul]
    rw [e]
    exact (matrixRead_apply χ.toLinearMap _ hm (l.comp (conjMap a.val))).symm
  simp_rw [he]
  have h : χ ⟨_,entry_mem u i (commTest Y l)⟩ = l (Y*Z - Z*Y) :=
    (matrixRead_apply χ.toLinearMap _ hm (commTest Y l)).symm
  rw [h]
  exact conjugation_velocity Y Z l


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitFlow


section SourceOrbitVectorField
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G J : Subgroup (Module.End ℂ V)ˣ} (u : ι → G) (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (hY : Tangent J Y)

variable {u hc hY} {f g r s : orbitRing J u}

theorem FlowRead.add (hf : FlowRead u hc hY f r) (hg : FlowRead u hc hY g s) :
    FlowRead u hc hY (f+g) (r+s) := by
  intro χ
  simp only [map_add]
  exact (hf χ).fun_add (hg χ)

theorem FlowRead.mul (hf : FlowRead u hc hY f r) (hg : FlowRead u hc hY g s) :
    FlowRead u hc hY (f*g) (r*g+f*s) := by
  intro χ
  simpa only [map_mul,map_add,moving_zero,shift_one] using (hf χ).fun_mul (hg χ)

theorem FlowRead.smul (hf : FlowRead u hc hY f r) (c : ℂ) :
    FlowRead u hc hY (c • f) (c • r) := by
  intro χ
  simp only [map_smul,smul_eq_mul]
  exact (hf χ).const_mul c

theorem FlowRead.unique (hf : FlowRead u hc hY f r) (hg : FlowRead u hc hY f s) : r = s := by
  apply Subtype.ext
  funext x
  let ev := (Pi.evalAlgHom ℂ (fun _ : J => ℂ) x).comp (orbitRing J u).val
  exact (hf ev).unique (hg ev)

theorem flow_exists (u : ι → G) (hc : RelativelyClosed J) (hY : Tangent J Y)
    (f : orbitRing J u) : ∃ r, FlowRead u hc hY f r := by
  induction f using ring_induction u with
  | gen i l => exact ⟨_,flow_entry u hc hY i l⟩
  | constant c =>
    refine ⟨0,fun χ => ?_⟩
    simp only [AlgHom.commutes,map_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg => exact ⟨_,hf.choose_spec.add hg.choose_spec⟩
  | mul f g hf hg => exact ⟨_,hf.choose_spec.mul hg.choose_spec⟩

theorem flow_derivation (u : ι → G) (hc : RelativelyClosed J) (hY : Tangent J Y) :
    ∃ D : Derivation ℂ (orbitRing J u) (orbitRing J u), ∀ f, FlowRead u hc hY f (D f) := by
  choose d hd using flow_exists u hc hY
  let L : orbitRing J u →ₗ[ℂ] orbitRing J u :=
    { toFun := d
      map_add' := fun f g => (hd _).unique ((hd f).add (hd g))
      map_smul' := fun c f => (hd _).unique ((hd f).smul c) }
  have h (f g : orbitRing J u) : L (f*g) = f • L g + g • L f := by
    rw [smul_eq_mul,smul_eq_mul,add_comm,mul_comm g]
    exact (hd _).unique ((hd f).mul (hd g))
  exact ⟨Derivation.mk' L h,hd⟩


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitVectorField


section SourceOrbitVanishing
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable {u : ι → G} (χ : orbitRing J u →ₐ[ℂ] ℂ)

def orbitIdeal : Ideal (orbitRing J u) :=
  ⨅ a : J, RingHom.ker (χ.comp (shiftBy u a))

theorem mem_orbitIdeal {f : orbitRing J u} :
    f ∈ orbitIdeal χ ↔ ∀ a : J, χ (shiftBy u a f) = 0 := by
  simp only [orbitIdeal,Submodule.mem_iInf,RingHom.mem_ker,AlgHom.comp_apply]

theorem orbitIdeal_le : orbitIdeal χ ≤ RingHom.ker χ := by
  intro f hf
  simpa only [RingHom.mem_ker,shift_one] using (mem_orbitIdeal χ).mp hf 1

theorem derivation_entries (D : Derivation ℂ (orbitRing J u) (orbitRing J u))
    (d : orbitRing J u →ₗ[ℂ] ℂ) (hd : ∀ a b, d (a*b) = d a * χ b + χ a * d b)
    (e : ∀ i l, χ (D ⟨_,entry_mem u i l⟩) = d ⟨_,entry_mem u i l⟩)
    (f : orbitRing J u) : χ (D f) = d f := by
  induction f using ring_induction u with
  | gen i l => exact e i l
  | constant c =>
    have h := hd 1 1
    simp at h
    rw [D.map_algebraMap,map_zero,Algebra.algebraMap_eq_smul_one,map_smul,h,smul_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul f g hf hg =>
    rw [hd,D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,hg]
    ring


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitVanishing


section SourceWeilOrbitLift
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G J : Subgroup (Module.End ℂ V)ˣ} (u : ι → G) (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (hY : Tangent J Y)

variable {W : Type} [Group W] [TopologicalSpace W]
  {B : DualFrame W V} {D : WeilFrame W} (P : LocalWD D B)

theorem flow_preserves (χ : orbitRing J u →ₐ[ℂ] ℂ)
    {f g : orbitRing J u} (h : FlowRead u hc hY f g) (hf : f ∈ orbitIdeal χ) :
    g ∈ orbitIdeal χ := by
  apply (mem_orbitIdeal χ).mpr
  intro a
  have he := h (χ.comp (shiftBy u a))
  have eq (t : ℂ) : χ (shiftBy u a (shiftBy u (movingPoint hc hY t) f)) = 0 := by
    rw [shift_comp]
    exact (mem_orbitIdeal χ).mp hf _
  simp only [AlgHom.comp_apply,eq] at he
  exact he.unique (hasDerivAt_const _ _)

theorem weil_lifts (χ : orbitRing B.J P.weilTuple →ₐ[ℂ] ℂ) :
    LiftsAt χ (orbitIdeal χ) := by
  intro d hd
  obtain ⟨Z,hZ,he⟩ := weil_ring_tangent P χ d hd
  obtain ⟨F,hF⟩ := flow_derivation P.weilTuple B.closed hZ
  refine ⟨F,derivation_entries χ F d hd ?_,fun f hf => flow_preserves _ _ _ χ (hF f) hf⟩
  intro i l
  rw [(hF _).unique (flow_entry _ _ _ i l),he]

theorem weil_orbit_dense [IsDomain (orbitRing B.J P.weilTuple)]
    (χ : orbitRing B.J P.weilTuple →ₐ[ℂ] ℂ) : orbitIdeal χ = ⊥ := by
  let := P.finite_tuple
  let := orbit_finite B.J P.weilTuple
  let := Algebra.FiniteType.isNoetherianRing ℂ (orbitRing B.J P.weilTuple)
  exact orbit_ideal_zero χ _ (weil_lifts P χ) (orbitIdeal_le χ)


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceWeilOrbitLift


section SourceOrbitMorphism
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
variable [Module.Finite ℂ A] (J : Subgroup Aˣ) (u : ι → G)

theorem pull_regular (f : orbitRing J u) :
    (fun t : Fin 1 → J => f.val (t 0)) ∈ regularTuples J 1 := by
  induction f using ring_induction u with
  | gen i l =>
    have h := RegularSlot.coord (G := J) (n := 1) 0
    have hc : RegularElement (fun _ : Fin 1 → J => (u i).val.val) :=
      fun q => (regularTuples J 1).algebraMap_mem _
    exact ((h.1.mul hc).mul h.2) l
  | constant c => exact (regularTuples J 1).algebraMap_mem c
  | add f g hf hg => exact add_mem hf hg
  | mul f g hf hg => exact mul_mem hf hg

def pullOrbit : orbitRing J u →ₐ[ℂ] regularTuples J 1 where
  toFun f := ⟨_,pull_regular J u f⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pull_injective : Function.Injective (pullOrbit J u) := by
  intro f g h
  apply Subtype.ext
  funext t
  exact congrArg (fun z : regularTuples J 1 => z.val (fun _ => t)) h

theorem pull_domain [IsDomain (regularTuples J 1)] : IsDomain (orbitRing J u) :=
  Function.Injective.isDomain (pullOrbit J u) (pull_injective J u)

theorem regular_evaluation (hc : UnitClosed J) (χ : regularTuples J 1 →ₐ[ℂ] ℂ) :
    ∃ t : J, ∀ f : regularTuples J 1, χ f = f.val (fun _ => t) := by
  let t : Fin 1 → J := fun j => ⟨tupleUnit χ j,tupleUnit_mem hc χ j⟩
  refine ⟨t 0,fun f => ?_⟩
  have ht : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  rw [ht]
  obtain ⟨p,hp⟩ := f.property
  rw [← show polynomialSlot p = f from Subtype.ext hp]
  exact evaluate_character χ p


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitMorphism


section SourceOrbitDensePoint
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
variable [Module.Finite ℂ A] (J : Subgroup Aˣ) (u : ι → G)

theorem dense_point [Finite ι] [IsDomain (regularTuples J 1)] (hc : UnitClosed J)
    (χ : orbitRing J u →ₐ[ℂ] ℂ) (hd : orbitIdeal χ = ⊥) :
    ∃ t : J, ∀ f : orbitRing J u, χ f = f.val t := by
  let := regular_finite_type J 1
  let := orbit_finite J u
  let := Algebra.FiniteType.isNoetherianRing ℂ (orbitRing J u)
  obtain ⟨p,hp,h⟩ := Reynolds.point_patch (pullOrbit J u)
  have he : ∃ a : J, χ (shiftBy u a p) ≠ 0 := by
    by_contra! hn
    have hmem := (mem_orbitIdeal χ).mpr hn
    rw [hd,Submodule.mem_bot] at hmem
    exact hp (by rw [hmem,map_zero])
  obtain ⟨a,ha⟩ := he
  let φ := χ.comp (shiftBy u a)
  have hk : RingHom.ker (pullOrbit J u) ≤ RingHom.ker φ := by
    intro f hf
    have eq := pull_injective J u ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
    rw [eq]
    exact Submodule.zero_mem _
  obtain ⟨g,hg⟩ := h φ hk ha
  obtain ⟨t,ht⟩ := regular_evaluation J hc g
  refine ⟨a⁻¹ * t,fun f => ?_⟩
  have ef := DFunLike.congr_fun hg (shiftBy u a⁻¹ f)
  simp only [φ,AlgHom.comp_apply,shift_comp,inv_mul_cancel,shift_one] at ef
  exact ef.symm.trans (ht _)

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [Group W] [TopologicalSpace W] (B : DualFrame W V)

omit [Module.Finite ℂ A] in
theorem neutral_unit_closed : UnitClosed B.J := by
  intro x hx
  apply B.closed
  intro p hp
  have h (a : (Module.End ℂ V)ˣ) : tupleEval (moveTest 1 p) (fun _ => a) = test p a.val := by
    rw [moveTest_eval,mul_one]
  rw [← h]
  exact hx _ (fun y hy => (h y).trans (hp _ hy))


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitDensePoint


section SourceOrbitPresentation
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

open MvPolynomial
variable (J : Subgroup Aˣ) (u : ι → G)

def coordinates : MvPolynomial (ι × Module.Dual ℂ A) ℂ →ₐ[ℂ] orbitRing J u :=
  aeval (fun i => ⟨_,entry_mem u i.1 i.2⟩)

theorem coordinates_X (i : ι) (l : Module.Dual ℂ A) :
    coordinates J u (X (i,l)) = ⟨_,entry_mem u i l⟩ := aeval_X _ _

theorem coordinates_surjective : Function.Surjective (coordinates J u) := by
  intro f
  induction f using ring_induction u with
  | gen i l => exact ⟨X (i,l),coordinates_X J u i l⟩
  | constant c => exact ⟨algebraMap ℂ _ c,(coordinates J u).commutes c⟩
  | add f g hf hg =>
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨p+q,map_add _ _ _⟩
  | mul f g hf hg =>
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨p*q,map_mul _ _ _⟩

theorem coordinates_eval (p : MvPolynomial (ι × Module.Dual ℂ A) ℂ) (t : J) :
    (coordinates J u p).val t =
    eval (fun i => i.2 (conjMap t.val (u i.1).val.val)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C]
    change (coordinates J u (algebraMap ℂ _ c)).val t = c
    rw [AlgHom.commutes];rfl
  | add p q hp hq =>
    rw [map_add,map_add,← hp,← hq]
    rfl
  | mul_X p i hp =>
    obtain ⟨i,l⟩ := i
    rw [map_mul,map_mul,eval_X,coordinates_X,← hp]
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitPresentation


section SourceClosedWeilOrbit
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

open MvPolynomial
variable (J : Subgroup Aˣ) (u : ι → G)

theorem closed_of_evaluation [Module.Finite ℂ A] (hj : J ≤ G)
    (h : ∀ χ : orbitRing J u →ₐ[ℂ] ℂ, ∃ t : J, ∀ f : orbitRing J u, χ f = f.val t) :
    ClosedConjugacyTest u J := by
  intro z hz
  let Z : ι × Module.Dual ℂ A → ℂ := fun i => i.2 (z i.1)
  have hk : RingHom.ker (coordinates J u).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) Z).toRingHom := by
    intro p hp
    have e : coordinates J u p = 0 := RingHom.mem_ker.mp hp
    change aeval Z p = 0
    rw [aeval_eq_eval]
    apply hz
    intro a ha
    have ht := coordinates_eval J u p ⟨a.val,ha⟩
    rw [e] at ht
    exact ht.symm
  let φ := AlgHom.liftOfSurjective (coordinates J u) (coordinates_surjective J u)
    (aeval Z) hk
  obtain ⟨t,ht⟩ := h φ
  refine ⟨⟨t.val,hj t.property⟩,t.property,fun i => ?_⟩
  apply (Module.finBasis ℂ A).repr.injective
  ext k
  let l := (Module.finBasis ℂ A).coord k
  have e := ht (coordinates J u (X (i,l)))
  unfold φ at e
  rw [AlgHom.liftOfSurjective_apply,aeval_X,coordinates_X] at e
  exact e

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W} (P : LocalWD D B)

theorem closed_weil_orbit [IsDomain (regularTuples B.J 1)] :
    ClosedConjugacyTest P.weilTuple B.J := by
  let := P.finite_tuple
  let := pull_domain B.J P.weilTuple
  apply closed_of_evaluation _ _ B.sub
  intro χ
  exact dense_point B.J _ (neutral_unit_closed B) χ (weil_orbit_dense P χ)


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceClosedWeilOrbit


section SourceNeutralCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Reynolds MvPolynomial
variable {F : Type} [Field F] {m : ℕ} (B : MatrixFrame F m)

def neutralSlots (i : Fin 1 × Bool × Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) : Reg m ℂ :=
  rename (fun j : MatrixSlot m => (i.2.1,j.2)) (testSlot i.2.2)

theorem neutral_poly (p : TuplePolynomial (Module.End ℂ (Fin m → ℂ)) 1) (g : GLPoints m ℂ) :
    eval (entriesInv g) (bind₁ neutralSlots p) = tupleEval p (fun _ => asGL m g) := by
  have e (i : Fin 1 × Bool × Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) :
      eval (entriesInv g) (neutralSlots i) =
        i.2.2 (if i.2.1 then (asGL m g).val else ((asGL m g)⁻¹).val) := by
    rcases i with ⟨i,b,l⟩
    cases b <;> rw [neutralSlots,eval_rename,eval_testSlot] <;> rfl
  simpa only [aeval_eq_eval,e,tupleEval] using aeval_bind₁ (entriesInv g) neutralSlots p

theorem neutral_nonzero (f : regularTuples B.J 1) (hf : f ≠ 0) :
    ∃ p : Reg m ℂ, (∃ g ∈ neutral B, eval (entriesInv g) p ≠ 0) ∧
      ∀ g, ∀ h : g ∈ neutral B, eval (entriesInv g) p = f.val (fun _ => ⟨asGL m g,h⟩) := by
  obtain ⟨q,hq⟩ := f.property
  have e (g) (h : g ∈ neutral B) :
      eval (entriesInv g) (bind₁ neutralSlots q) = f.val (fun _ => ⟨asGL m g,h⟩) := by
    rw [neutral_poly,← hq];rfl
  refine ⟨_,?_,e⟩
  by_contra! hn
  apply hf
  apply Subtype.ext
  funext t
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
  rw [ht]
  obtain ⟨z,hz⟩ := t 0
  obtain ⟨g,rfl⟩ := (asGL m).surjective z
  exact (e g hz).symm.trans (hn g hz)


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceNeutralCoordinates


section SourceSingleEntries
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

def fromNeutral (B : MatrixFrame F m) : neutral B →* inside B.G B.J where
  toFun a := ⟨⟨asGL m a.val,B.sub a.property⟩,a.property⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

theorem fromNeutral_surjective (B : MatrixFrame F m) : Function.Surjective (fromNeutral B) := by
  rintro ⟨⟨x,hx⟩,h⟩
  obtain ⟨y,rfl⟩ := (asGL m).surjective x
  exact ⟨⟨y,h⟩,rfl⟩

theorem RationalSingle.read (h : RationalSingle ρ) (l : Dual ℂ (Module.End ℂ V)) :
    ∃ f : regularTuples B.G 1, ∀ a : inside B.G B.J, f.val (fun _ => a.val) = l (ρ a) := by
  have hl : l ∈ Submodule.span ℂ (Set.range (endRead (V := V))) := by rw [endRead_span];trivial
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,k⟩,rfl⟩ := hx
    exact h v k
  | zero => exact ⟨0,fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun a => congrArg₂ (· + ·) (hf a) (hg a)⟩
  | smul c x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,fun a => congrArg (c • ·) (hf a)⟩

theorem RationalSingle.poly (h : RationalSingle ρ) (l : Dual ℂ (Module.End ℂ V)) :
    ∃ p : Reg m ℂ, ∀ a : neutral B, MvPolynomial.eval (entriesInv a.val) p =
      l (ρ (fromNeutral B a)) := by
  obtain ⟨⟨_,p,rfl⟩,hp⟩ := h.read l
  exact ⟨_,fun a => (WeilRigidity.neutral_poly p a.val).trans (hp (fromNeutral B a))⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleEntries


section SourceSingleDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem single_curve_eval (p : Reg m ℂ) (u : ℂ → GLPoints m ℂ)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) :
    HasDerivAt (fun z => MvPolynomial.eval (entriesInv (u z)) p) (matrixDiff p Y) 0 := by
  have h (i j : Fin m) : HasDerivAt (fun z => (u z).val i j) (Y i j) 0 := by
    change HasDerivAt (fun z i j => (u z).val i j) (fun i j => Y i j) 0 at hd
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  apply diff_curve p Y (fun t => entriesInv (u t)) (by rw [h0];rfl)
  rintro ⟨b,i,j⟩
  cases b
  · change HasDerivAt (fun t => ((u t)⁻¹).val i j) (-Y i j) 0
    simp_rw [hi]
    have k : HasDerivAt (fun z => (u z).val i j) (Y i j) (-0) := by rw [neg_zero];exact h i j
    simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
  · exact h i j

def SingleDiff (ρ : inside B.G B.J →* Module.End ℂ V)
    (d : Square m →ₗ[ℂ] Module.End ℂ V) :=
  ∀ (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ neutral B), u 0 = 1 →
    (∀ z, (u z)⁻¹ = u (-z)) → ∀ Y : Square m,
    HasDerivAt (fun z => (u z).val) Y 0 →
    Velocity (fun z => ρ (fromNeutral B ⟨u z,hu z⟩)) (d Y)

theorem single_derivative (h : RationalSingle ρ) :
    ∃ d : Square m →ₗ[ℂ] Module.End ℂ V, SingleDiff ρ d := by
  let b := finBasis ℂ (Module.End ℂ V)
  choose p hp using fun i => h.poly (b.coord i)
  let d := ∑ i, (matrixDiff (p i)).smulRight (b i)
  refine ⟨d,?_⟩
  intro u hu h0 hi Y hd l
  let R := fun z => ρ (fromNeutral B ⟨u z,hu z⟩)
  have e (z : ℂ) : l (R z) = ∑ i, MvPolynomial.eval (entriesInv (u z)) (p i) * l (b i) := by
    conv_lhs => rw [← b.sum_repr (R z),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i ⟨u z,hu z⟩,map_smul]
    rfl
  change HasDerivAt (fun z => l (R z)) (l (d Y)) 0
  simp only [e,d,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (single_curve_eval (p i) u h0 hi Y hd).mul_const _


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleDerivative


section SourceDifferentialCovariance
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

theorem exp_in_neutral (hY : Y ∈ lieSpace (neutral B)) (z : ℂ) : expMatrix Y z ∈ neutral B := by
  change asGL m ((asGL m).symm _) ∈ B.J
  rw [MulEquiv.apply_symm_apply]
  exact exponential_mem B.closed (lie_tangent hY) z

theorem exp_at_zero (Y : Square m) : expMatrix Y 0 = 1 := by
  have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
  rw [expMatrix,e,map_one]

theorem exp_inverse (Y : Square m) (z : ℂ) : (expMatrix Y z)⁻¹ = expMatrix Y (-z) := by
  rw [expMatrix,expMatrix,← map_inv]
  exact congrArg (asGL m).symm (Units.ext rfl)

def expInside (hY : Y ∈ lieSpace (neutral B)) (z : ℂ) : inside B.G B.J :=
  fromNeutral B ⟨_,exp_in_neutral hY z⟩

theorem expInside_zero (hY : Y ∈ lieSpace (neutral B)) : expInside hY 0 = 1 :=
  (congrArg (fromNeutral B) (show (⟨_,exp_in_neutral hY 0⟩ : neutral B) = 1 from
    Subtype.ext (exp_at_zero Y))).trans (map_one _)

omit [FiniteDimensional ℂ V] in
theorem SingleDiff.exp (hd : SingleDiff ρ d) (hY : Y ∈ lieSpace (neutral B)) :
    Velocity (fun z => ρ (expInside hY z)) (d Y) :=
  hd _ (exp_in_neutral hY) (exp_at_zero _) (exp_inverse _) _ (expMatrix_deriv _)

theorem SingleDiff.covariant (hd : SingleDiff ρ d) (hY : Y ∈ lieSpace (neutral B))
    (g : neutral B) :
    d (actMatrix g.val Y) = repConj ρ (fromNeutral B g) (d Y) := by
  let f := fun z => g.val * expMatrix Y z * g.val⁻¹
  have hf (z) : f z ∈ neutral B := (neutral B).mul_mem
    ((neutral B).mul_mem g.property (exp_in_neutral hY z)) ((neutral B).inv_mem g.property)
  have h0 : f 0 = 1 := by simp [f,exp_at_zero]
  have hi (z) : (f z)⁻¹ = f (-z) := by simp [f,exp_inverse,mul_assoc]
  have hx := hd f hf h0 hi (actMatrix g.val Y)
    (((expMatrix_deriv Y).const_mul g.val.val).mul_const (g.val⁻¹).val)
  apply hx.unique
  have e (z : ℂ) : ρ (fromNeutral B ⟨f z,hf z⟩) =
      repConj ρ (fromNeutral B g) (ρ (expInside hY z)) := by
    rw [show (⟨f z,hf z⟩ : neutral B) = g * ⟨_,exp_in_neutral hY z⟩ * g⁻¹ from rfl,
      map_mul,map_mul,map_inv,map_mul,map_mul]
    rfl
  simp_rw [e]
  exact fun l => hd.exp hY (l.comp (repConj ρ (fromNeutral B g)))


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDifferentialCovariance


section SourceStableWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

def StableDirections (B : MatrixFrame F m) (K : Submodule ℂ (Square m)) :=
  ∀ g ∈ neutral B, ∀ X ∈ K, actMatrix g X ∈ K

theorem StableDirections.component (h : StableDirections B K) (hX : X ∈ K)
    (A : OrbitExpansion T X) (b : Weight r) (hb : b ∈ A.support) : A.coeff b ∈ K := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hl
  apply A.zero (fun a => l (A.coeff a)) _ b hb
  intro t
  have hm : l (actMatrix (T.t t) X) ∈ K.map l :=
    ⟨_,h _ (T.inside ⟨t,rfl⟩) X hX,rfl⟩
  rw [he,Submodule.mem_bot,A.matrix_sum,map_sum] at hm
  refine Eq.trans (Finset.sum_congr rfl ?_) hm
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem StableDirections.commutator (h : StableDirections B K) (hX : X ∈ K)
    (hY : Y ∈ lieSpace (neutral B)) : X*Y - Y*X ∈ K := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let f := fun z => actMatrix (expMatrix Y z) X
  have hf (z) : l (f z) = 0 := by
    have hm : l (f z) ∈ K.map l := ⟨_,h _ (exp_in_neutral hY z) X hX,rfl⟩
    rwa [he,Submodule.mem_bot] at hm
  let l' := l.comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  have e (z : ℂ) : l' (conjMap (exponentialUnit (lin Y) z) (lin X)) = l (f z) := by
    have ha : lin (f z) = conjMap (exponentialUnit (lin Y) z) (lin X) := by
      change lin ((expMatrix Y z).val * X * ((expMatrix Y z)⁻¹).val) = _
      simp only [lin,map_mul]
      change conjMap (asGL m (expMatrix Y z)) (lin X) = _
      rw [expMatrix,MulEquiv.apply_symm_apply]
    rw [← ha];exact congrArg l (Matrix.toLinAlgEquiv'.symm_apply_apply _)
  have hz := zero_slope (conjugation_velocity (lin Y) (lin X) l') (fun z => (e z).trans (hf z))
  have hh : l (Y*X-X*Y) = 0 := by
    rw [← show l' (lin (Y*X-X*Y)) = _ from congrArg l (Matrix.toLinAlgEquiv'.symm_apply_apply _)]
    simpa only [lin,map_sub,map_mul] using hz
  apply hl
  rw [← neg_sub,map_neg,hh,neg_zero]


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStableWeights


section SourceStableRootReduction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem root_bracket_fixed {b : Weight r} {u v : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    actMatrix (T.t t) (velocity u * velocity v - velocity v * velocity u) =
      velocity u * velocity v - velocity v * velocity u := by
  have h := (fixed_bracket hu hv t).eq
  have e : (T.t t).val * (velocity u * velocity v - velocity v * velocity u) =
      (velocity u * velocity v - velocity v * velocity u) * (T.t t).val := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,map_sub,map_mul,map_mul]
    exact h
  rw [actMatrix,e,mul_assoc,Units.mul_inv,mul_one]

theorem StableDirections.root_into (hK : StableDirections B K)
    (hL : StableDirections B L) (hr : GeomReductive (neutral B))
    (hf : ∀ X ∈ K, (∀ t, actMatrix (T.t t) X = X) → X ∈ L)
    {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) (hx : velocity u ∈ K) : velocity u ∈ L := by
  obtain ⟨v,a,hv,hs⟩ := reductive_triple
    Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
    Conjectures.GeneralizedRamanujan.UnipotentIrreducible hr hu
  obtain ⟨c,hc,he⟩ := triple_scale hu hv hs
  have k := hK.commutator hx (tangent_to_lie (root_tangent hv))
  have l := hf _ k (root_bracket_fixed hu hv)
  have hl := hL.commutator l (tangent_to_lie (root_tangent hu))
  dsimp only at he
  rw [he] at hl
  exact (L.smul_mem_iff hc).mp hl

theorem StableDirections.into (hK : StableDirections B K)
    (hL : StableDirections B L) (hr : GeomReductive (neutral B))
    (hk : K ≤ lieSpace (neutral B))
    (hf : ∀ X ∈ K, (∀ t, actMatrix (T.t t) X = X) → X ∈ L) : K ≤ L := by
  intro Z hz
  let A := orbitExpansion T Z
  rw [A.total]
  apply L.sum_mem
  intro b hb
  have h := hK.component hz A b hb
  by_cases e : b = 0
  · apply hf _ h
    intro t
    rw [A.eigen t b hb]
    simp [e,wtEval]
  by_cases h0 : A.coeff b = 0
  · rw [h0];exact L.zero_mem
  have hu := nonzero_weight_root (T := T) (hk h) h0 b e (fun t => A.eigen t b hb)
  rw [← exp_velocity (A.coeff b)]
  exact hK.root_into hL hr hf hu (by rwa [exp_velocity])


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStableRootReduction


section SourceDifferentialSpan
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem SingleDiff.in_span (hd : SingleDiff ρ d) (hX : X ∈ lieSpace (neutral B)) :
    d X ∈ Submodule.span ℂ (Set.range fun g => ρ g - 1) := by
  by_contra hn
  obtain ⟨l,hl,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have e (g) : l (ρ g) = l 1 := by
    have he : l (ρ g - 1) ∈ Submodule.map l (Submodule.span ℂ (Set.range fun g => ρ g - 1)) :=
      ⟨_,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
    rwa [h,Submodule.mem_bot,map_sub,sub_eq_zero] at he
  apply hl
  have h' := hd.exp hX l
  simp_rw [e] at h'
  exact h'.unique (hasDerivAt_const _ _)

theorem SingleDiff.image_stable (hd : SingleDiff ρ d) :
    RepStable (repConj ρ) ((lieSpace (neutral B)).map d) := by
  rintro g _ ⟨Z,hZ,rfl⟩
  obtain ⟨a,rfl⟩ := fromNeutral_surjective B g
  exact ⟨_,lie_conjugate _ _ a.property Z hZ,hd.covariant hZ a⟩

def traceNull (d : Square m →ₗ[ℂ] Module.End ℂ V) (B : MatrixFrame F m) :
    Submodule ℂ (Square m) where
  carrier := {X | X ∈ lieSpace (neutral B) ∧
    ∀ Y ∈ lieSpace (neutral B), LinearMap.trace ℂ V (d X * d Y) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨add_mem ha hb,fun Y hy => by rw [map_add,add_mul,map_add,ea Y hy,eb Y hy,add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha,ea⟩
    exact ⟨Submodule.smul_mem _ c ha,fun Y hy => by rw [map_smul,smul_mul_assoc,map_smul,ea Y hy,smul_zero]⟩

theorem SingleDiff.kernel_stable (hd : SingleDiff ρ d) :
    StableDirections B (lieSpace (neutral B) ⊓ LinearMap.ker d) := by
  rintro g hg Z ⟨hz,he⟩
  exact ⟨lie_conjugate _ _ hg Z hz,LinearMap.mem_ker.mpr
    ((hd.covariant hz ⟨g,hg⟩).trans (by rw [LinearMap.mem_ker.mp he,map_zero]))⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDifferentialSpan


section SourceSingleKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem expInside_add (hX : X ∈ lieSpace (neutral B)) (z t : ℂ) :
    expInside hX (z+t) = expInside hX z * expInside hX t := by
  unfold expInside
  rw [← map_mul]
  apply congrArg (fromNeutral B)
  apply Subtype.ext
  change expMatrix X (z+t) = expMatrix X z * expMatrix X t
  unfold expMatrix
  rw [← map_mul]
  exact congrArg (asGL m).symm (Units.ext (expLine_add _ _ _))

theorem SingleDiff.exp_trivial (hd : SingleDiff ρ d) (hX : X ∈ lieSpace (neutral B)) (he : d X = 0)
    (z : ℂ) : ρ (expInside hX z) = 1 := by
  have hv := hd.exp hX
  rw [he] at hv
  exact congrFun (UniCurve.line_velocity_unique _ (fun _ => 1) 0 hv (Velocity.const 1)
    (by rw [expInside_zero,map_one]) rfl (fun x y => by rw [expInside_add,map_mul])
    (fun _ _ => (one_mul _).symm)) z

def singleKernel (ρ : inside B.G B.J →* Module.End ℂ V) :=
  (ρ.comp (fromNeutral B)).ker.map (neutral B).subtype

omit [FiniteDimensional ℂ V] in
theorem in_singleKernel {a : neutral B} :
    a.val ∈ singleKernel ρ ↔ ρ (fromNeutral B a) = 1 := by
  constructor
  · rintro ⟨b,hb,h⟩
    have e : b = a := Subtype.ext h
    subst b
    exact hb
  · exact fun h => ⟨a,h,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem singleKernel_le : singleKernel ρ ≤ neutral B := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

theorem singleKernel_closed (h : RationalSingle ρ) (hc : ZClosed (neutral B)) :
    ZClosed (singleKernel ρ) := by
  intro g hg
  have hmem := hc g (fun p hp => hg p (fun x hx => hp x (singleKernel_le hx)))
  let a : neutral B := ⟨g,hmem⟩
  apply (in_singleKernel (a := a)).mpr
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨p,hp⟩ := h.poly l
  rw [map_sub,← hp]
  have he := hg (p - MvPolynomial.C (l 1)) (by
    rintro _ ⟨b,hb,rfl⟩
    change ρ (fromNeutral B b) = 1 at hb
    rw [map_sub,MvPolynomial.eval_C]
    exact sub_eq_zero.mpr ((hp b).trans (congrArg l hb)))
  rw [map_sub,MvPolynomial.eval_C] at he
  exact he


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleKernel


section SourceSingleRadical
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem SingleDiff.trivial (hd : SingleDiff ρ d) (h : RationalSingle ρ)
    (hr : GeomReductive (neutral B))
    (he : (lieSpace (neutral B)).map d = ⊥) : ∀ g x, ρ g x = x := by
  have hl : lieSpace (neutral B) ≤ lieSpace (singleKernel ρ) := by
    intro Z hZ
    have hz : d Z ∈ (lieSpace (neutral B)).map d := ⟨_,hZ,rfl⟩
    rw [he,Submodule.mem_bot] at hz
    apply curve_lie _ (expMatrix Z) _ (exp_at_zero _) (exp_inverse _) _ (expMatrix_deriv Z)
    intro z
    exact (in_singleKernel (a := ⟨_,exp_in_neutral hZ z⟩)).mpr (hd.exp_trivial hZ hz z)
  have hk := subgroup_of_lie _ _ hr.1 hr.2.1 (singleKernel_closed h hr.1) singleKernel_le hl
  intro g x
  obtain ⟨a,rfl⟩ := fromNeutral_surjective B g
  rw [(in_singleKernel (a := a)).mp (hk a.property)]
  rfl

theorem SingleDiff.radical_stable (hd : SingleDiff ρ d) : StableDirections B (traceNull d B) := by
  rintro g hg Z ⟨hZ,hq⟩
  refine ⟨lie_conjugate _ _ hg Z hZ,?_⟩
  intro W hw
  let a := fromNeutral B ⟨g,hg⟩
  let u : neutral B := ⟨g,hg⟩
  have h' := hq _ (lie_conjugate _ _ (u⁻¹ : neutral B).property W hw)
  rw [hd.covariant hw (u⁻¹),map_inv] at h'
  rw [hd.covariant hZ u]
  change LinearMap.trace ℂ V (ρ a * d Z * ρ a⁻¹ * d W) = _
  change LinearMap.trace ℂ V (d Z * (ρ a⁻¹ * d W * ρ (a⁻¹)⁻¹)) = 0 at h'
  rw [inv_inv,← mul_assoc,← mul_assoc] at h'
  rw [mul_assoc,mul_assoc,LinearMap.trace_mul_comm ℂ (ρ a)]
  simpa only [mul_assoc] using h'


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleRadical


section SourceSingleWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

def torusInside (T : TorusChart r (neutral B)) : SplitPoints r ℂ →* inside B.G B.J :=
  (fromNeutral B).comp (T.t.codRestrict (neutral B) fun t => T.inside ⟨t,rfl⟩)

omit [FiniteDimensional ℂ V] in
theorem torus_coeff_regular (h : RationalSingle ρ) (x : V) (l : Dual ℂ V) :
    (fun t => l (ρ (torusInside T₀ t) x)) ∈ weightSpan ℂ r := by
  obtain ⟨f,hf⟩ := h x l
  exact (show (fun t => f.val (fun _ => torusPoint T₀ t)) =
    (fun t => l (ρ (torusInside T₀ t) x)) from funext fun t => hf (torusInside T₀ t)) ▸
      torus_regular T₀ f

theorem torus_vec_sum (h : RationalSingle ρ) (x : V) :
    ∃ (s : Finset (Weight r)) (v : Weight r → V),
      ∀ t, ρ (torusInside T₀ t) x = ∑ a ∈ s, weightCharacter ℂ a t • v a := by
  classical
  let b := finBasis ℂ V
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (torus_coeff_regular T₀ h x (b.coord i))
  let s := Finset.univ.biUnion fun i => (c i).support
  refine ⟨s,fun a => ∑ i, (c i) a • b i,fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr (ρ (torusInside T₀ t) x)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrFun (hc i) t
  change b.coord i _ • _ = _
  rw [← he]
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]
  rw [← Finset.sum_subset (show (c i).support ⊆ s from Finset.subset_biUnion_of_mem (fun j => (c j).support) hi)
    (f := fun a => (weightCharacter ℂ a t * (c i) a) • b i) (by
      intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha])]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleWeights


section SourceSingleEigenbasis
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

omit [FiniteDimensional ℂ V] in
theorem torus_vec_eigen (x : V) {s : Finset (Weight r)} {v : Weight r → V}
    (he : ∀ t, ρ (torusInside T₀ t) x = ∑ a ∈ s, weightCharacter ℂ a t • v a)
    (a : Weight r) (ha : a ∈ s) (t : SplitPoints r ℂ) :
    ρ (torusInside T₀ t) (v a) = weightCharacter ℂ a t • v a := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply linearIndependent_iff'.mp hi s (fun b =>
    l (ρ (torusInside T₀ t) (v b) - weightCharacter ℂ b t • v b)) _ a ha
  funext u
  have h := congrArg l (he (t*u))
  rw [map_mul,map_mul,mul_apply_eq_comp,he] at h
  simp only [map_sum,map_smul,smul_eq_mul,map_mul] at h
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    map_sub,map_smul,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro i _;ring
  · intro i _;ring

theorem torus_eigenbasis (h : RationalSingle ρ) :
    ∃ (ι : Type) (_ : Finite ι) (b : Basis ι ℂ V) (a : ι → Weight r),
      ∀ i t, ρ (torusInside T₀ t) (b i) = weightCharacter ℂ (a i) t • b i := by
  let S : Set V := {x | ∃ a : Weight r, ∀ t,
    ρ (torusInside T₀ t) x = weightCharacter ℂ a t • x}
  have hs : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨s,v,he⟩ := torus_vec_sum T₀ h x
    have eq := he 1
    simp only [map_one,one_apply_eq_self,one_smul] at eq
    rw [eq]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span
      ⟨i,torus_vec_eigen T₀ x he i hi⟩
  obtain ⟨s,sub,span,ind⟩ := exists_linearIndependent ℂ S
  let b := Basis.mk ind (by rw [Subtype.range_coe];exact hs.ge.trans span.ge)
  choose a ha using fun i : s => show ∃ a : Weight r, ∀ t,
    ρ (torusInside T₀ t) i.val = weightCharacter ℂ a t • i.val from sub i.property
  exact ⟨s,Module.Finite.finite_basis b,b,a,fun i t => by simpa only [b,Basis.mk_apply] using ha i t⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleEigenbasis


section SourceTorusMirror
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

theorem torus_lift (hx : X ∈ lieSpace (neutral B))
    (hf : ∀ s, actMatrix (T₀.t s) X = X) :
    ∃ t : ℂ → SplitPoints r ℂ, (∀ z, T₀.t (t z) = expMatrix X z) ∧
      t 0 = 1 ∧ ∀ z, (t z)⁻¹ = t (-z) := by
  have he (s) : Commute (asGL m (T₀.t s)).val (lin X) := by
    have eq := congrArg (fun M : Square m => M * (T₀.t s).val) (hf s)
    simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at eq
    change lin (T₀.t s).val * lin X = lin X * lin (T₀.t s).val
    rw [← map_mul,← map_mul,eq]
  choose t ht using fun z => exp_in_torus (T := T₀) (lie_tangent hx) he z
  have e (z) : T₀.t (t z) = expMatrix X z := (asGL m).eq_symm_apply.mpr (ht z)
  refine ⟨t,e,T₀.injective ?_,fun z => T₀.injective ?_⟩
  · rw [e,exp_at_zero,map_one]
  · rw [map_inv,e,e,exp_inverse]

theorem torus_param_diff (ht : ∀ z, T₀.t (t z) = expMatrix X z) (i : Fin r) :
    DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0 := by
  obtain ⟨p,hp⟩ := T₀.inverse i
  have hd := single_curve_eval p (expMatrix X) (exp_at_zero X) (exp_inverse X) X (expMatrix_deriv X)
  have e (z : ℂ) : MvPolynomial.eval (entriesInv (expMatrix X z)) p = (t z i : ℂ) := by
    rw [← ht];exact hp (t z)
  simp_rw [e] at hd
  exact hd.differentiableAt

def mirror (t : ℂ → SplitPoints r ℂ) (z : ℂ) : SplitPoints r ℂ :=
  fun i => Units.map (starRingEnd ℂ).toMonoidHom (t (conj z) i)

theorem weight_product (a : Weight r) (s : SplitPoints r ℂ) :
    weightCharacter ℂ a s = ∏ i, (s i : ℂ) ^ a i := by
  change Units.coeHom ℂ (∏ i, s i ^ a i) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => Units.val_zpow_eq_zpow_val _ _

theorem mirror_weight (a : Weight r) (z : ℂ) :
    weightCharacter ℂ a (mirror t z) = conj (weightCharacter ℂ a (t (conj z))) := by
  simp only [weight_product,map_prod,map_zpow₀,mirror]
  rfl

theorem weight_diff (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)
    (a : Weight r) : DifferentiableAt ℂ (fun z => weightCharacter ℂ a (t z)) 0 := by
  simp only [weight_product]
  apply DifferentiableAt.fun_finsetProd
  exact fun i _ => (ht i).zpow (Or.inl (Units.ne_zero _))


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusMirror
