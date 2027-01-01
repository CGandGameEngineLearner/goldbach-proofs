import Part01

section SourceWordFirstOrder
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration MvPolynomial
variable {A : Type} [AddCommGroup A] [Module ℂ A] {I : Type}

theorem first_order (p : MvPolynomial I ℂ) (b : I → ℂ) (d : I → Module.Dual ℂ A) :
    ∃ l : Module.Dual ℂ A, ∀ (x : A) (f : ℂ → I → ℂ), f 0 = b →
      (∀ i, HasDerivAt (fun t => f t i) (d i x) 0) →
      HasDerivAt (fun t => eval (f t) p) (l x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun x f _ _ => ?_⟩
    simpa using hasDerivAt_const (𝕜 := ℂ) 0 c
  | add p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨l+m, fun x f e h => by simpa using (hl x f e h).fun_add (hm x f e h)⟩
  | mul_X p i hp =>
    obtain ⟨l,hl⟩ := hp
    refine ⟨(b i) • l + (eval b p) • d i,fun x f e h => ?_⟩
    have hv := (hl x f e h).fun_mul (h i)
    rw [e,mul_comm (l x)] at hv
    simpa using hv

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem velocity_tangent {Y : Module.End ℂ V} (f : ℂ → (Module.End ℂ V)ˣ)
    (hf : ∀ z, f z ∈ J) (h0 : (f 0).val = 1) (hv : Velocity (fun z => (f z).val) Y) :
    Tangent J Y := by
  intro p hp
  obtain ⟨l,hl⟩ := first_order p (fun i => i 1) (fun i => i)
  have e := hl Y (fun z i => i (f z).val) (by rw [h0]) hv
  have ez : l Y = 0 := by
    have he : (fun z => eval (fun i => i (f z).val) p) = fun _ => 0 :=
      funext fun z => hp (f z) (hf z)
    rw [he] at e
    exact e.unique (hasDerivAt_const _ _)
  nth_rw 1 [← ez]
  apply hl Y (fun z i => i (1 + z • Y)) (by simp)
  intro i
  simpa using (hasDerivAt_const (𝕜 := ℂ) 0 (i 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (i Y))

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceWordFirstOrder


section SourceConstantInertia
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField IsLocalRing
variable {k L F : Type} [Field k] [Finite k] [Field L] [Algebra k L]
  [Field F] [Algebra F L] (A : ValuationSubring L)

theorem val_constant {x : L} (h : IsAlgebraic k x) (hx : x ≠ 0) : A.valuation x = 1 := by
  let K := IntermediateField.adjoin k ({x} : Set L)
  have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional h.isIntegral
  let := Fintype.ofFinite k
  let := Module.fintypeOfFintype (Module.finBasis k K)
  let y : K := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun e => hx (congrArg (fun z : K => z.val) e)
  have hm : x ^ (Fintype.card K - 1) = 1 := by
    exact congrArg (fun z : K => z.val) (FiniteField.pow_card_sub_one_eq_one y hy)
  have hn : Fintype.card K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ A.valuation x from zero_le) hn).mp
  rw [← map_pow,hm,map_one]

theorem constant_mem {x : L} (h : IsAlgebraic k x) : x ∈ A := by
  by_cases hx : x = 0
  · exact hx.symm ▸ A.zero_mem
  · rw [← A.valuation_le_one_iff,val_constant A h hx]

theorem constant_residue_injective {x y : A} (hx : IsAlgebraic k (x : L))
    (hy : IsAlgebraic k (y : L)) (e : residue A x = residue A y) : x = y := by
  by_contra ne
  have h : x-y ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff,map_sub,e,sub_self]
  have lt := (A.valuation_lt_one_iff _).mp h
  have hn : ((x-y : A) : L) ≠ 0 := fun he => sub_ne_zero.mpr ne (Subtype.ext he)
  exact lt.ne (val_constant A (hx.sub hy) hn)

variable [Algebra k F] [IsScalarTower k F L]
theorem inertia_constants (g : A.inertiaSubgroup F) {x : L} (h : IsAlgebraic k x) :
    g.val.val x = x := by
  let y : A := ⟨x,constant_mem A h⟩
  have e : residue A (g.val • y) = residue A y := by
    rw [ResidueField.residue_smul]
    have he : MulSemiringAction.toRingAut (A.decompositionSubgroup F) (ResidueField A)
      g.val = 1 := g.property
    exact DFunLike.congr_fun he (residue A y)
  have hx : IsAlgebraic k ((g.val • y : A) : L) := h.algHom (g.val.val.toAlgHom.restrictScalars k)
  exact congrArg (fun t : A => t.val) (constant_residue_injective A hx h e)

end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
end SourceConstantInertia


section SourceFrobeniusConstants
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField IsLocalRing
variable {k : Type} [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {v : Place F} (p : PlaceLift v)

theorem inverse_frob_constants {x : AlgebraicClosure F} (h : IsAlgebraic k x) :
    (p.frob⁻¹).val x = x ^ Nat.card (ResidueField v.val) := by
  let y : p.A := ⟨x,constant_mem p.A h⟩
  let q := Nat.card (ResidueField v.val)
  have e : residue p.A (p.frob⁻¹ • y) = residue p.A (y ^ q) := by
    rw [ResidueField.residue_smul,map_pow]
    exact p.geometric _
  have hx : IsAlgebraic k ((p.frob⁻¹ • y : p.A) : AlgebraicClosure F) :=
    h.algHom ((p.frob⁻¹).val.toAlgHom.restrictScalars k)
  have hy : IsAlgebraic k ((y ^ q : p.A) : AlgebraicClosure F) := by
    change IsAlgebraic k (p.A.subtype (y ^ q))
    rw [map_pow]
    exact h.pow _
  have eq := congrArg (fun t : p.A => t.val) (constant_residue_injective p.A hx hy e)
  exact eq.trans (map_pow p.A.subtype y q)

theorem geometric_frob_constants {x : AlgebraicClosure F} (h : IsAlgebraic k x) :
    (p.frob.val x) ^ Nat.card (ResidueField v.val) = x := by
  have hx : IsAlgebraic k (p.frob.val x) := h.algHom (p.frob.val.toAlgHom.restrictScalars k)
  rw [← inverse_frob_constants p hx]
  exact p.frob.val.symm_apply_apply x

end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
end SourceFrobeniusConstants


section SourceWeilSection
namespace ResearchSupport.Defs.Ramanujan.C3.WeilSection
variable {W : Type} [Group W] (d : W →* Multiplicative ℤ) (f : W)
    (hf : (d f).toAdd = 1)
def split (hf : (d f).toAdd = 1) (w : W) : d.ker :=
  ⟨w * (f ^ (d w).toAdd)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow]
    have he : d f ^ (d w).toAdd = d w := by
      apply Multiplicative.toAdd.injective
      simp [hf]
    rw [he,mul_inv_cancel]⟩

def twist (j : ℤ) (a : d.ker) : d.ker :=
  ⟨f^j * a.val * (f^j)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show d a.val = 1 from a.property,
      mul_one,mul_inv_cancel]⟩

theorem split_mul (u v : W) : split d f hf (u*v) =
    split d f hf u * twist d f (d u).toAdd (split d f hf v) := by
  apply Subtype.ext
  simp only [split,twist,Subgroup.coe_mul,map_mul,toAdd_mul,zpow_add]
  group

theorem split_frob : split d f hf f = 1 := by
  apply Subtype.ext
  simp [split,hf]

theorem split_inertia (a : d.ker) : split d f hf a.val = a := by
  apply Subtype.ext
  simp [split,show d a.val = 1 from a.property]

end ResearchSupport.Defs.Ramanujan.C3.WeilSection
end SourceWeilSection


section SourceWeilGenerator
namespace ResearchSupport.Defs.Ramanujan.C3.WeilSection
variable {W H : Type} [Group W] [Group H] (d : W →* Multiplicative ℤ) (f : W)
    (hf : (d f).toAdd = 1) (u : d.ker →* H) (g : H)
    (law : ∀ j : ℤ, ∀ a, u (twist d f j a) = g^j * u a * (g^j)⁻¹)

theorem twist_succ (j : ℤ) (a : d.ker) :
    twist d f (j+1) a = twist d f 1 (twist d f j a) := by
  apply Subtype.ext
  simp only [twist,zpow_add]
  group

theorem generator (h : ∀ a, u (twist d f 1 a) = g * u a * g⁻¹) (j : ℤ) (a : d.ker) :
    u (twist d f j a) = g^j * u a * (g^j)⁻¹ := by
  have step (k : ℤ) : u (twist d f (k+1) a) = g * u (twist d f k a) * g⁻¹ := by
    rw [twist_succ,h]
  induction j using Int.induction_on with
  | zero =>
    have hz : twist d f 0 a = a := by apply Subtype.ext; simp [twist]
    simp [hz]
  | succ n ih =>
    rw [step,ih,zpow_add]
    group
  | pred n ih =>
    have he := step (-(n : ℤ)-1)
    rw [sub_add_cancel,ih] at he
    rw [show u (twist d f (-(n : ℤ)-1) a) =
        g⁻¹ * (g^(-(n : ℤ)) * u a * (g^(-(n : ℤ)))⁻¹) * g by rw [he]; group]
    group

end ResearchSupport.Defs.Ramanujan.C3.WeilSection
end SourceWeilGenerator


section SourceWeilExtend
namespace ResearchSupport.Defs.Ramanujan.C3.WeilSection
variable {W H : Type} [Group W] [Group H] (d : W →* Multiplicative ℤ) (f : W)
    (hf : (d f).toAdd = 1) (u : d.ker →* H) (g : H)
    (law : ∀ j : ℤ, ∀ a, u (twist d f j a) = g^j * u a * (g^j)⁻¹)

def extend (law : ∀ j : ℤ, ∀ a, u (twist d f j a) = g^j * u a * (g^j)⁻¹) : W →* H where
  toFun w := u (split d f hf w) * g ^ (d w).toAdd
  map_one' := by
    have h : split d f hf 1 = 1 := split_inertia d f hf 1
    simp [h]
  map_mul' x y := by
    rw [split_mul,map_mul,law,map_mul,toAdd_mul,zpow_add]
    group

theorem extend_frob : extend d f hf u g law f = g := by
  change u (split d f hf f) * g ^ (d f).toAdd = g
  rw [split_frob,map_one,hf,zpow_one,one_mul]

theorem extend_inertia (a : d.ker) : extend d f hf u g law a.val = u a := by
  change u (split d f hf a.val) * g ^ (d a.val).toAdd = u a
  simp [split_inertia,show d a.val = 1 from a.property]

end ResearchSupport.Defs.Ramanujan.C3.WeilSection
end SourceWeilExtend


section SourceInertiaSmooth
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

theorem finite_inertia_smooth (hf : Finite (s.inertiaRep p).range) :
    IsOpen ((s.inertiaRep p).ker : Set p.frame.degree.ker) := by
  let c : B.G → V → Module.Dual ℂ V → PadicAlgCl ℓ :=
    fun g x l => ι.symm (l (g.val.val x))
  have hi : Function.Injective c := by
    intro g h e
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro x
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    exact ι.symm.injective (congrFun (congrFun e x) l)
  have hc : Continuous (c ∘ s.inertiaRep p) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro l
    exact (s.continuous x l).comp (show Continuous (fun a : p.frame.degree.ker =>
      a.val.val.2.val) by fun_prop)
  let Z := ((s.inertiaRep p).range : Set B.G) \ {1}
  have hz : Z.Finite := (Set.finite_coe_iff.mp hf).sdiff
  have he : ((s.inertiaRep p).ker : Set p.frame.degree.ker) =
      (c ∘ s.inertiaRep p) ⁻¹' (c '' Z)ᶜ := by
    ext a
    change s.inertiaRep p a = 1 ↔ c (s.inertiaRep p a) ∉ c '' Z
    constructor
    · rintro e ⟨b,hb,h⟩
      exact hb.2 ((hi h).trans e)
    · intro h
      by_contra hn
      exact h ⟨_,⟨⟨a,rfl⟩,hn⟩,rfl⟩
  rw [he]
  exact (hz.image c).isClosed.isOpen_compl.preimage hc

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInertiaSmooth


section SourceOpenInertiaKernel
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

theorem finite_range_of_open {H : Type} [Group H] (u : p.frame.degree.ker →* H)
    (ho : IsOpen (u.ker : Set p.frame.degree.ker)) : Finite u.range := by
  let : CompactSpace p.frame.degree.ker := isCompact_iff_compactSpace.mp p.frame.compactInertia
  have := u.ker.quotient_finite_of_isOpen ho
  exact Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange u).surjective

theorem inertia_finite_iff_smooth [Module.Finite ℂ V] :
    Finite (s.inertiaRep p).range ↔ IsOpen ((s.inertiaRep p).ker : Set p.frame.degree.ker) :=
  ⟨finite_inertia_smooth s p,finite_range_of_open p _⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOpenInertiaKernel


section SourceLocalExponentialKernel
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

open scoped Topology
theorem local_exp_smooth (t : TameSystem p ℓ) (r : p.weil →* B.G)
    (N : Module.End ℂ V) (n : ℕ)
    (ha : ∀ a : p.frame.degree.ker, (s.inertiaRep p a).val.val =
      (r a.val).val.val * truncated n N (tameValue t ι a))
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) :
    IsOpen ((r.comp p.frame.degree.ker.subtype).ker : Set p.frame.degree.ker) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [ho] with a h
  change r a.val = 1
  have e : s.inertiaRep p a = r a.val * s.inertiaRep p a := by
    apply Subtype.ext
    apply Units.ext
    change (s.inertiaRep p a).val.val = (r a.val).val.val * (s.inertiaRep p a).val.val
    exact (ha a).trans (congrArg (fun y => (r a.val).val.val * y) h.symm)
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalExponentialKernel


section SourceLocalExponentialWD
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

open scoped Topology
theorem restriction_of_exp (t : TameSystem p ℓ) (r : p.weil →* B.G)
    (N : Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n) (hnil : N ^ n = 0)
    (hproj : ∀ w, B.proj (r w) = B.action (p.toGlobal w))
    (ht : Tangent B.J N)
    (hcov : ∀ w, conjMap (r w).val N = (p.frame.half w : ℂ)^2 • N)
    (hf : FrobeniusPart (r p.geometricFrob).val.val (s.σ (p.toGlobal p.geometricFrob)).val.val)
    (ha : ∀ a : p.frame.degree.ker, (s.inertiaRep p a).val.val =
      (r a.val).val.val * truncated n N (tameValue t ι a))
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) :
    ∃ P : LocalWD p.frame (localDual B p), P.r = r ∧ P.N = N ∧ WDRestriction s p t P := by
  have hop := local_exp_smooth s p t r N n ha ho
  let P : LocalWD p.frame (localDual B p) := {
    r := r
    overAction := hproj
    inertiaFinite := finite_range_of_open p _ hop
    inertiaSmooth := hop
    frobeniusSemisimple := hf.1
    N := N
    tangent := ht
    nilpotent := ⟨n,hnil⟩
    covariance := hcov }
  exact ⟨P,rfl,rfl,hf,n,hn,hnil,ha⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalExponentialWD


section SourceWeilCovariance
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

open WeilSection

theorem covariance_generators (r : p.weil →* B.G) (N : Module.End ℂ V)
    (hf : conjMap (r p.frame.frob).val N = (p.frame.half p.frame.frob : ℂ)^2 • N)
    (hi : ∀ a : p.frame.degree.ker,
      conjMap (r a.val).val N = (p.frame.half a.val : ℂ)^2 • N) (w : p.weil) :
    conjMap (r w).val N = (p.frame.half w : ℂ)^2 • N := by
  let H : Subgroup p.weil := {
    carrier := {x | conjMap (r x).val N = (p.frame.half x : ℂ)^2 • N}
    one_mem' := by simp [conj_apply]
    mul_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at *
      rw [map_mul,map_mul,Subgroup.coe_mul,← Integration.conj_mul,hb,map_smul,ha,Units.val_mul,mul_pow,
        mul_smul,smul_comm]
    inv_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq] at *
      have e := congrArg (conjMap (r a).val⁻¹) ha
      rw [Integration.conj_mul,inv_mul_cancel,map_smul] at e
      rw [map_inv,map_inv,Subgroup.coe_inv,Units.val_inv_eq_inv_val,inv_pow]
      have hn := (p.frame.half a).ne_zero
      rw [← inv_smul_eq_iff₀ (pow_ne_zero 2 hn)] at e
      simpa [conj_apply] using e.symm }
  have h : Subgroup.closure (insert p.frame.frob (p.frame.degree.ker : Set p.weil)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact hf
    · exact hi ⟨a,ha⟩
  rw [inertiaGenerates _ _ p.frame.degree_frob] at h
  exact h (Subgroup.mem_top w)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilCovariance


section SourceWeilFromInertia
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

open WeilSection

open scoped Topology
theorem restriction_from_inertia (t : TameSystem p ℓ) (u : p.frame.degree.ker →* B.G)
    (g : B.G) (N : Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n) (hnil : N ^ n = 0)
    (hgen : ∀ a, u (twist p.frame.degree p.frame.frob 1 a) = g * u a * g⁻¹)
    (hg : B.proj g = B.action (p.toGlobal p.frame.frob))
    (hu : ∀ a : p.frame.degree.ker, B.proj (u a) = B.action (p.toGlobal a.val))
    (ht : Tangent B.J N)
    (hcg : conjMap g.val N = (p.frame.half p.frame.frob : ℂ)^2 • N)
    (hcu : ∀ a : p.frame.degree.ker, conjMap (u a).val N = (p.frame.half a.val : ℂ)^2 • N)
    (hf : FrobeniusPart g.val.val (s.σ (p.toGlobal p.geometricFrob)).val.val)
    (ha : ∀ a : p.frame.degree.ker, (s.inertiaRep p a).val.val =
      (u a).val.val * truncated n N (tameValue t ι a))
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) :
    ∃ P : LocalWD p.frame (localDual B p), P.r p.frame.frob = g ∧
      (∀ a : p.frame.degree.ker, P.r a.val = u a) ∧ P.N = N ∧ WDRestriction s p t P := by
  let _ := B.groupDelta
  let r := extend _ _ p.frame.degree_frob u g (generator _ _ _ _ hgen)
  have ef : r p.frame.frob = g := extend_frob _ _ _ _ _ _
  have ei (a : p.frame.degree.ker) : r a.val = u a := extend_inertia _ _ _ _ _ _ a
  have ep : ∀ w, B.proj (r w) = B.action (p.toGlobal w) := by
    have e : Subgroup.closure (insert p.frame.frob (p.frame.degree.ker : Set p.weil)) ≤
        (B.proj.comp r).eqLocus (B.action.comp p.toGlobal) := by
      rw [Subgroup.closure_le]
      rintro w (rfl|hw)
      · exact (congrArg B.proj ef).trans hg
      · exact (congrArg B.proj (ei ⟨w,hw⟩)).trans (hu ⟨w,hw⟩)
    rw [inertiaGenerates _ _ p.frame.degree_frob] at e
    exact fun w => e (Subgroup.mem_top w)
  obtain ⟨P,er,hN,hP⟩ := restriction_of_exp s p t r N n hn hnil ep ht
    (covariance_generators p r N (by rw [ef];exact hcg) (fun a => by rw [ei];exact hcu a))
    (by change FrobeniusPart (r p.frame.frob).val.val _;rw [ef];exact hf)
    (fun a => by rw [ei];exact ha a) ho
  exact ⟨P,by rw [er]; exact ef,fun a => by rw [er]; exact ei a,hN,hP⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilFromInertia


section SourceTameExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

variable (t : TameSystem p ℓ) (N : Module.End ℂ V) (n : ℕ)

local instance : Module ℚ (Module.End ℂ V) :=
  Module.compHom (Module.End ℂ V) (algebraMap ℚ ℂ)

theorem truncated_add (hn : N^n = 0) (x y : ℂ) :
    truncated n N (x+y) = truncated n N x * truncated n N y := by
  have nil (a : ℂ) : IsNilpotent (a • N) := ⟨n,by rw [smul_pow,hn,smul_zero]⟩
  simp only [← expTruncated N n hn,add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left x).smul_right y)
    (nil x) (nil y)

theorem tame_exponential (B : DualFrame (absoluteGaloisGroup F) V) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ht : Tangent B.J N) (hn : N^n = 0) :
    ∃ E : p.frame.degree.ker →* B.G, ∀ a, (E a).val ∈ B.J ∧
      (E a).val.val = truncated n N (tameValue t ι a) := by
  choose e he heq using fun a => tangentUnit B.J B.closed N ht n hn (tameValue t ι a)
  let f (a) : B.G := ⟨e a,B.sub (he a)⟩
  have mul (x y) : f (x*y) = f x * f y := by
    apply Subtype.ext
    apply Units.ext
    change (e (x*y)).val = (e x).val * (e y).val
    rw [(heq _).1,(heq _).1,(heq _).1,← truncated_add N n hn]
    simp [tameValue]
  exact ⟨{ toFun := f, map_mul' := mul, map_one' := by apply mul_left_cancel (a := f 1); rw [← mul,one_mul,mul_one] },fun a => ⟨he a,(heq a).1⟩⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTameExponential


section SourceRemoveExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

variable (t : TameSystem p ℓ) (N : Module.End ℂ V) (n : ℕ)

theorem strip_commuting {H K : Type} [Group H] [Group K] (R E : H →* K)
    (h : ∀ x y, Commute (R x) (E y)) (hh : ∀ x y, Commute (E x) (E y)) :
    ∃ u : H →* K, ∀ a, R a = u a * E a := by
  let u : H →* K := {
    toFun a := R a * (E a)⁻¹
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul,map_mul,(hh x y).eq,mul_inv_rev,← mul_assoc,mul_assoc (R x),
        (h y x).inv_right.eq]
      simp only [mul_assoc] }
  exact ⟨u,fun a => (inv_mul_cancel_right (R a) (E a)).symm⟩

theorem remove_exponential (ht : Tangent B.J N) (hn : N^n = 0)
    (hc : ∀ a, conjMap (s.inertiaRep p a).val N = N) :
    ∃ u : p.frame.degree.ker →* B.G, ∀ a,
      B.proj (u a) = B.action (p.toGlobal a.val) ∧
      (s.inertiaRep p a).val.val = (u a).val.val * truncated n N (tameValue t ι a) := by
  obtain ⟨E,hE⟩ := tame_exponential p t N n B ι ht hn
  let R := s.inertiaRep p
  have h (x y) : Commute (R x) (E y) := by
    apply mul_inv_eq_iff_eq_mul.mp
    apply Subtype.ext
    apply Units.ext
    change conjMap (s.inertiaRep p x).val (E y).val.val = (E y).val.val
    rw [(hE y).2,conjugate_truncated,hc]
  have hh (x y) : Commute (E x) (E y) := by
    apply Subtype.ext
    apply Units.ext
    change (E x).val.val * (E y).val.val = (E y).val.val * (E x).val.val
    rw [(hE x).2,(hE y).2,← truncated_add N n hn,← truncated_add N n hn,add_comm]
  obtain ⟨u,hu⟩ := strip_commuting R E h hh
  refine ⟨u,fun a => ⟨?_,?_⟩⟩
  · let _ := B.groupDelta
    have he := congrArg B.proj (hu a)
    rw [map_mul,(B.kernel _).mpr (hE a).1,mul_one] at he
    exact he.symm.trans (s.overAction _)
  · rw [← (hE a).2]
    exact congrArg (fun b : B.G => b.val.val) (hu a)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceRemoveExponential


section SourceResidualInertia
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

variable (t : TameSystem p ℓ) (N : Module.End ℂ V) (n : ℕ)

open scoped Topology

theorem extract_inertia (ht : Tangent B.J N) (hn : N^n = 0)
    (hc : ∀ a, conjMap (s.inertiaRep p a).val N = N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) :
    ∃ u : p.frame.degree.ker →* B.G, Finite u.range ∧ IsOpen (u.ker : Set p.frame.degree.ker) ∧
      ∀ a, B.proj (u a) = B.action (p.toGlobal a.val) ∧
      (s.inertiaRep p a).val.val = (u a).val.val * truncated n N (tameValue t ι a) := by
  obtain ⟨u,hu⟩ := remove_exponential s p t N n ht hn hc
  have hop : IsOpen (u.ker : Set p.frame.degree.ker) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [ho] with a h
    change u a = 1
    have e : s.inertiaRep p a = u a * s.inertiaRep p a := by
      apply Subtype.ext
      apply Units.ext
      exact (hu a).2.trans (congrArg (fun y => (u a).val.val * y) h.symm)
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  exact ⟨u,finite_range_of_open p u hop,hop,hu⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceResidualInertia


section SourceSmallTame
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (p : PlaceLift v) (t : TameSystem p ℓ)

open scoped Topology

theorem small_tame (ht : ∃ a, tameValue t ι a ≠ 0)
    {P : p.frame.degree.ker → Prop} (ho : ∀ᶠ a in 𝓝 1, P a) :
    ∃ U : Subgroup p.frame.degree.ker, (∀ a : U, P a.val) ∧
      ∃ a : U, tameValue t ι a.val ≠ 0 := by
  have : CompactSpace p.frame.degree.ker := isCompact_iff_compactSpace.mp p.frame.compactInertia
  obtain ⟨Z,⟨hc,h1⟩,hz⟩ := (nhds_basis_isClopen (1 : p.frame.degree.ker)).mem_iff.mp
    (show {a | P a} ∈ 𝓝 1 from ho)
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hc h1
  refine ⟨U.toSubgroup,fun a => hz (hU a.property),?_⟩
  by_contra! hn
  have hop : IsOpen ((tameHom t ι).ker : Set p.frame.degree.ker) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply Filter.mem_of_superset (U.isOpen.mem_nhds U.one_mem)
    intro a ha
    exact Multiplicative.toAdd.injective (hn ⟨a,ha⟩)
  have := finite_range_of_open p _ hop
  obtain ⟨a,ha⟩ := ht
  let R := (tameHom t ι).rangeRestrict
  have h : R (a ^ orderOf (R a)) = 1 := by rw [map_pow,pow_orderOf_eq_one]
  exact tame_pow_nonzero p t a ha _ (orderOf_pos _).ne'
    (congrArg (fun z => Multiplicative.toAdd z.val) h)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSmallTame


section SourceLocalLogUnique
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (p : PlaceLift v) (t : TameSystem p ℓ)

open scoped Topology

theorem local_log_unique (ht : ∃ a, tameValue t ι a ≠ 0)
    (N M : Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, truncated n N (tameValue t ι a) =
      truncated n M (tameValue t ι a)) : N = M := by
  obtain ⟨U,hU,a,ha⟩ := small_tame p t ht ho
  let r : U →* (Module.End ℂ V)ˣ := 1
  have : Finite r.range := by
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_singleton (1 : (Module.End ℂ V)ˣ)).subset
    rintro _ ⟨x,rfl⟩
    rfl
  exact (inertiaUnique r r ((tameHom t ι).comp U.subtype) ⟨a,ha⟩ N M n n hn hn
    (fun x => congrArg (fun z => (r x).val * z) (hU x))).1

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalLogUnique


section SourceLocalLogCentral
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (p : PlaceLift v) (t : TameSystem p ℓ)

open scoped Topology

variable (s : GlobalLabel F ℓ ι B)
theorem local_log_central (ht : ∃ a, tameValue t ι a ≠ 0)
    (N : Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) (b : p.frame.degree.ker) :
    conjMap (s.inertiaRep p b).val N = N := by
  apply local_log_unique p t ht _ _ n hn
  have hc : Filter.Tendsto (fun a : p.frame.degree.ker => b * a * b⁻¹) (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt] using (show Continuous (fun a : p.frame.degree.ker => b * a * b⁻¹) by fun_prop).continuousAt
      (x := 1)
  filter_upwards [ho,hc.eventually ho] with a ha hb
  have he : tameValue t ι (b*a*b⁻¹) = tameValue t ι a := by
    simp [tameValue]
  change (s.inertiaRep p (b*a*b⁻¹)).val.val = truncated n N (tameValue t ι (b*a*b⁻¹)) at hb
  rw [map_mul,map_mul,map_inv,he] at hb
  rw [← conjugate_truncated,← ha]
  exact hb.trans ha.symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalLogCentral


section SourceInertiaFromGerm
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

variable (t : TameSystem p ℓ) (N : Module.End ℂ V) (n : ℕ)

open scoped Topology

theorem inertia_from_germ (ht : Tangent B.J N) (hn : N^n = 0)
    (h2 : 2 ≤ n)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a)) :
    ∃ u : p.frame.degree.ker →* B.G, Finite u.range ∧ IsOpen (u.ker : Set p.frame.degree.ker) ∧
      ∀ a, B.proj (u a) = B.action (p.toGlobal a.val) ∧
      (s.inertiaRep p a).val.val = (u a).val.val * truncated n N (tameValue t ι a) := by
  have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
  exact extract_inertia s p t N n ht hn (local_log_central p t s nz N n h2 ho) ho

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInertiaFromGerm


section SourceKummerRatio
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

theorem kummer_power (n : ℕ) :
    t.roots n ^ (ℓ^n) = algebraMap F (AlgebraicClosure F) t.uniformizer.val := by
  induction n with
  | zero => simpa using t.first
  | succ n ih => rw [pow_succ',pow_mul,t.compatible,ih]

omit [Finite k] in
theorem kummer_ratio (g : p.A.decompositionSubgroup F) (n : ℕ) :
    IsAlgebraic k (g.val (t.roots n) / t.roots n) := by
  apply IsAlgebraic.of_pow (pow_pos (Fact.out : Nat.Prime ℓ).pos n)
  rw [div_pow,← map_pow,kummer_power,g.val.commutes,div_self]
  · exact isAlgebraic_one
  · exact (map_ne_zero _).mpr (fun e => t.nonzero (Subtype.ext e))

include k in
theorem inertia_constant (a : p.frame.degree.ker) {x : AlgebraicClosure F}
    (h : IsAlgebraic k x) : a.val.val.2.val x = x := by
  obtain ⟨g,hg⟩ := (Set.ext_iff.mp p.inertiaRange a.val).mpr a.property
  rw [← hg]
  exact inertia_constants p.A g h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerRatio


section SourceKummerConjugation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)


abbrev rootAction (a : p.frame.degree.ker) (n : ℕ) :=
  t.zeta n ^ (PadicInt.toZModPow n (t.tame a).toAdd).val

include k in
theorem moved_root (a : p.frame.degree.ker) (g : p.A.decompositionSubgroup F) (n : ℕ) :
    a.val.val.2.val (g.val (t.roots n)) = rootAction p t a n * g.val (t.roots n) := by
  have h := inertia_constant k p a (kummer_ratio k p t g n)
  rw [map_div₀] at h
  rw [div_eq_iff (by exact (map_ne_zero _).mpr (TameSystem.roots_ne_zero p t n) :
    a.val.val.2.val (t.roots n) ≠ 0) ] at h
  exact h.trans (by rw [t.kummer]; unfold rootAction; field_simp [TameSystem.roots_ne_zero p t n])

include k in
theorem conjugate_root_action (a : p.frame.degree.ker) (n : ℕ) :
    rootAction p t (twist p.frame.degree p.frame.frob 1 a) n =
      p.frob.val (rootAction p t a n) := by
  apply mul_right_cancel₀ (TameSystem.roots_ne_zero p t n)
  rw [show rootAction p t (twist p.frame.degree p.frame.frob 1 a) n * t.roots n = _
    from (t.kummer _ n).symm]
  simp only [twist,zpow_one]
  change p.frob.val (a.val.val.2.val ((p.frob⁻¹).val (t.roots n))) = _
  rw [moved_root k p t a,map_mul]
  exact congrArg _ (p.frob.val.apply_symm_apply (t.roots n))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerConjugation


section SourceKummerScale
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)


include k in
theorem scale_tame_int (a : p.frame.degree.ker) :
    (t.tame (twist p.frame.degree p.frame.frob 1 a)).toAdd * (p.frame.q : ℤ_[ℓ]) =
      (t.tame a).toAdd := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hz : IsAlgebraic k (t.zeta n) := by
    apply IsAlgebraic.of_pow (pow_pos (Fact.out : Nat.Prime ℓ).pos n)
    rw [(t.primitive n).pow_eq_one]
    exact isAlgebraic_one
  have he : rootAction p t (twist p.frame.degree p.frame.frob 1 a) n ^ p.frame.q =
      rootAction p t a n := by
    rw [conjugate_root_action k]
    exact geometric_frob_constants p (hz.pow _)
  unfold rootAction at he
  rw [← pow_mul] at he
  rw [map_mul,map_natCast]
  apply ZMod.val_injective
  apply (t.primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  refine Eq.trans (pow_eq_pow_of_modEq ?_ (t.primitive n).pow_eq_one) he
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerScale


section SourceKummerHalf
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)


open ResearchSupport.Defs.Ramanujan.Integration
include k in
theorem scale_tame (ι : PadicAlgCl ℓ ≃+* ℂ) (a : p.frame.degree.ker) :
    tameValue t ι (twist p.frame.degree p.frame.frob 1 a) =
      (p.frame.half p.frame.frob : ℂ)^2 * tameValue t ι a := by
  have e := congrArg (fun x : ℤ_[ℓ] => ι (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (x : ℚ_[ℓ])))
    (scale_tame_int k p t a)
  have hq : (p.frame.q : ℂ) ≠ 0 := by exact_mod_cast (Nat.lt_trans Nat.zero_lt_one p.frame.q_gt).ne'
  unfold WeilFrame.half
  rw [halfNorm_frobenius _ _ _ _ p.frame.degree_frob,Complex.ofReal_natCast,
    mul_comm,← div_eq_mul_inv,eq_div_iff hq]
  simpa [tameValue] using e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerHalf


section SourceFrobTwist
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)


theorem exp_scalar (N : Module.End ℂ V) (n : ℕ) (c z : ℂ) :
    truncated n (c • N) z = truncated n N (c*z) := by
  unfold truncated
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_pow,smul_smul,mul_pow]
  congr 1
  ring

theorem twist_inertia (a : p.frame.degree.ker) :
    s.inertiaRep p (twist p.frame.degree p.frame.frob 1 a) =
      s.σ (p.toGlobal p.frame.frob) * s.inertiaRep p a * (s.σ (p.toGlobal p.frame.frob))⁻¹ := by
  change s.σ (p.toGlobal (p.frame.frob^ (1 : ℤ) * a.val * (p.frame.frob^(1 : ℤ))⁻¹)) = _
  rw [zpow_one,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv]
  rfl

theorem twist_at_one :
    Filter.Tendsto (twist p.frame.degree p.frame.frob 1) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (twist p.frame.degree p.frame.frob 1) := by
    unfold twist
    fun_prop
  have he : twist p.frame.degree p.frame.frob 1 1 = 1 := by
    apply Subtype.ext
    simp [twist]
  simpa [ContinuousAt,he] using hc.continuousAt (x := 1)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrobTwist


section SourceResidualFormula
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))
variable (u : p.frame.degree.ker →* B.G)
    (ha : ∀ a : p.frame.degree.ker, (s.inertiaRep p a).val.val =
      (u a).val.val * truncated n N (tameValue t ι a))

include hn h2 ha in
theorem residual_formula (a : p.frame.degree.ker) :
    (u a).val.val = (s.inertiaRep p a).val.val * truncated n N (-tameValue t ι a) := by
  rw [ha,mul_assoc,← truncated_add N n hn,add_neg_cancel,truncated_zero_time n h2,mul_one]

include hn h2 ht ha ho in
theorem residual_central [Module.Finite ℂ V] (a : p.frame.degree.ker) :
    conjMap (u a).val N = (p.frame.half a.val : ℂ)^2 • N := by
  have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
  have hc := local_log_central p t s nz N n h2 ho a
  obtain ⟨w,_,he,hi⟩ := tangentUnit B.J B.closed N ht n hn (tameValue t ι a)
  have eq : (u a).val = (s.inertiaRep p a).val * w⁻¹ := by
    apply Units.ext
    rw [Units.val_mul,hi,residual_formula p t s N n h2 hn u ha]
  have hh : p.frame.half a.val = 1 := halfNorm_inertia _ _ _ a
  rw [hh,Units.val_one,one_pow,one_smul,eq,← Integration.conj_mul]
  have hw : conjMap w⁻¹ N = N := by
    rw [conj_apply,inv_inv,hi,he]
    have hm : Commute (truncated n N (-tameValue t ι a)) N := by
      unfold truncated
      exact Commute.sum_left _ _ _ (fun i _ => ((Commute.refl N).pow_left i).smul_left _)
    rw [hm.eq,mul_assoc,← truncated_add N n hn,neg_add_cancel,truncated_zero_time n h2,mul_one]
  rwa [hw]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceResidualFormula


section SourceFrobLog
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

include k h2 ho in
theorem frob_log :
    conjMap (s.σ (p.toGlobal p.frame.frob)).val N =
      (p.frame.half p.frame.frob : ℂ)^2 • N := by
  have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
  apply local_log_unique p t nz _ _ n h2
  filter_upwards [ho,(twist_at_one p).eventually ho] with a ha hb
  rw [twist_inertia,scale_tame k] at hb
  rw [← conjugate_truncated,← ha,exp_scalar]
  exact hb

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrobLog


section SourceResidualTwist
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))
variable (u : p.frame.degree.ker →* B.G)
    (ha : ∀ a : p.frame.degree.ker, (s.inertiaRep p a).val.val =
      (u a).val.val * truncated n N (tameValue t ι a))

include k hn h2 ha ho in
theorem residual_twist (a : p.frame.degree.ker) :
    u (twist p.frame.degree p.frame.frob 1 a) =
      s.σ (p.toGlobal p.frame.frob) * u a * (s.σ (p.toGlobal p.frame.frob))⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change (u _).val.val = conjMap (s.σ (p.toGlobal p.frame.frob)).val (u a).val.val
  rw [residual_formula p t s N n h2 hn u ha,residual_formula p t s N n h2 hn u ha,
    twist_inertia,scale_tame k,conjugate_product,conjugate_truncated,
    frob_log k p t s N n h2 ho,exp_scalar,mul_neg]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceResidualTwist


section SourceExponentialTests
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

include h2 in
theorem exponential_test_poly (P : MatrixTest V) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, q.eval z = test P (truncated n N z) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,fun z => by simp [test]⟩
  | add P Q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun z => by rw [Polynomial.eval_add,hf,hg];simp [test]⟩
  | mul_X P i hp =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
      (Module.End ℂ V) N n h2 i).1
    exact ⟨f*g,fun z => by rw [Polynomial.eval_mul,hf,← hg];simp [test,truncated]⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceExponentialTests


section SourceGermInDual
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

theorem eventually_in_dual :
    ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val ∈ B.J := by
  let _ := B.groupDelta
  have hc : Continuous (fun a : p.frame.degree.ker => p.toGlobal a.val) := by
    change Continuous (fun a : p.frame.degree.ker => a.val.val.2.val)
    fun_prop
  have he : p.toGlobal (1 : p.frame.degree.ker).val ∈ B.action.ker := by
    simp
  filter_upwards [(B.locallyConstant.preimage hc).mem_nhds
    (show (1 : p.frame.degree.ker) ∈ (fun a : p.frame.degree.ker => p.toGlobal a.val) ⁻¹'
      (B.action.ker : Set (absoluteGaloisGroup F)) from he)] with a ha
  exact (B.kernel _).mp ((s.overAction _).trans ha)

include ho h2 in
theorem exponential_test_zero (P : MatrixTest V) (hp : Vanishes B.J P) (z : ℂ) :
    test P (truncated n N z) = 0 := by
  have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
  obtain ⟨U,hU,a,ha⟩ := small_tame p t nz (ho.and (eventually_in_dual p s))
  obtain ⟨q,hq⟩ := exponential_test_poly N n h2 P
  suffices he : q = 0 by rw [← hq,he,Polynomial.eval_zero]
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun j : ℕ => j • tameValue t ι a.val) := by
    intro i j e
    simpa [nsmul_eq_mul,ha] using e
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨j,rfl⟩
  change q.eval (j • tameValue t ι a.val) = Polynomial.eval (j • tameValue t ι a.val) 0
  have he : j • tameValue t ι a.val = tameValue t ι (a^j).val := by simp [tameValue]
  rw [he,hq,Polynomial.eval_zero,← (hU (a^j)).1]
  exact hp _ (hU (a^j)).2

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceGermInDual


section SourceGermTangent
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

include ho h2 in
theorem germ_tangent : Tangent B.J N := by
  intro P hp
  obtain ⟨l,hl⟩ := UniCurve.first_order P (fun i => i 1) (fun i => i)
  have e := hl N (fun z i => i (truncated n N z)) (by rw [truncated_zero_time n h2])
    (fun i => (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ N n h2 i).2)
  have ez : l N = 0 := by
    have he : (fun z => MvPolynomial.eval (fun i => i (truncated n N z)) P) = fun _ => 0 :=
      funext (exponential_test_zero p t s N n h2 ho P hp)
    rw [he] at e
    exact e.unique (hasDerivAt_const _ _)
  nth_rw 1 [← ez]
  apply hl N (fun z i => i (1 + z • N)) (by simp)
  intro i
  simpa using (hasDerivAt_const (𝕜 := ℂ) 0 (i 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (i N))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceGermTangent


section SourceJordanAction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

open Integration
variable [Module.Finite ℂ V] {x g : (Module.End ℂ V)ˣ}

theorem FrobeniusPart.eigen_action (hf : FrobeniusPart g.val x.val)
    (a : ℂ) (y : Module.End ℂ V) (h : conjMap x y = a • y) : conjMap g y = a • y := by
  obtain ⟨hs,u,hn,hc,he⟩ := hf
  have e : g.val + g.val * (u - 1) = x.val := by rw [mul_sub,mul_one,add_sub_cancel,he]
  have eq : x.val * y = a • (y * x.val) := by
    have := congrArg (fun z => z * x.val) h
    simpa [conj_apply,mul_assoc,smul_mul_assoc] using this
  have h' := hc.sub_right (Commute.one_right g.val)
  rw [← e] at eq
  rw [conj_apply,jordan_intertwiner ((Commute.refl _).mul_right h') (h'.isNilpotent_mul_left hn) hs a eq]
  simp [mul_assoc]

theorem FrobeniusPart.periodic_action (hf : FrobeniusPart g.val x.val)
    (y : Module.End ℂ V) (n : ℕ) (hn : 0 < n) (hy : (conjMap x ^ n) y = y) :
    conjMap g y = conjMap x y :=
  periodic_read _ _ hf.eigen_action y n hn hy

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanAction


section SourceJordanFiniteOrbit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

open Integration
variable [Module.Finite ℂ V] {x g : (Module.End ℂ V)ˣ}

theorem FrobeniusPart.finite_action (hf : FrobeniusPart g.val x.val)
    {I : Type} [Finite I] (f : I → Module.End ℂ V) (hi : Function.Injective f)
    (h : ∀ i, ∃ j, conjMap x (f i) = f j) (i : I) :
    conjMap g (f i) = conjMap x (f i) := by
  choose b hb using h
  have inj : Function.Injective b := by
    intro a c he
    apply hi
    apply conjugate_injective x
    rw [hb,hb,he]
  let e : Equiv.Perm I := Equiv.ofBijective b ⟨inj,Finite.surjective_of_injective inj⟩
  have hp (k : ℕ) : (conjMap x ^ k) (f i) = f ((e^k) i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,hb]
      rfl
  apply hf.periodic_action _ (orderOf e) (orderOf_pos e)
  rw [hp,pow_orderOf_eq_one]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanFiniteOrbit


section SourceJordanInertia
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

theorem jordan_inertia (u : p.frame.degree.ker →* B.G)
    (hu : Finite u.range) (g x : B.G) (hf : FrobeniusPart g.val.val x.val.val)
    (he : ∀ a, u (twist p.frame.degree p.frame.frob 1 a) = x * u a * x⁻¹)
    (a : p.frame.degree.ker) : u (twist p.frame.degree p.frame.frob 1 a) = g * u a * g⁻¹ := by
  let f : u.range → Module.End ℂ V := fun i => i.val.val.val
  have hi : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Subtype.ext (Units.ext h))
  have h (i : u.range) : ∃ j, conjMap x.val (f i) = f j := by
    obtain ⟨b,hb⟩ := i.property
    refine ⟨u.rangeRestrict (twist p.frame.degree p.frame.frob 1 b),?_⟩
    change conjMap x.val i.val.val.val = (u _).val.val
    rw [← hb,he]
    rfl
  have eq := FrobeniusPart.finite_action (g := g.val) (x := x.val) hf f hi h (u.rangeRestrict a)
  rw [he]
  exact Subtype.ext (Units.ext eq.symm)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanInertia


section SourceJordanRestriction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

include k hn h2 ho in
theorem restriction_of_germ (g : B.G)
    (hg : B.proj g = B.action (p.toGlobal p.frame.frob))
    (hf : FrobeniusPart g.val.val (s.σ (p.toGlobal p.frame.frob)).val.val) :
    ∃ P : LocalWD p.frame (localDual B p), P.r p.frame.frob = g ∧
      P.N = N ∧ WDRestriction s p t P := by
  have ht' := germ_tangent p t s N n h2 ho
  obtain ⟨u,hu',_,hu⟩ := inertia_from_germ s p t N n ht' hn h2 ho
  have ha := fun a => (hu a).2
  let x := s.σ (p.toGlobal p.frame.frob)
  have hgen := jordan_inertia p u hu' g x hf (residual_twist k p t s N n h2 hn ho u ha)
  have hcov := FrobeniusPart.eigen_action (g := g.val) (x := x.val) hf _ N
    (frob_log k p t s N n h2 ho)
  obtain ⟨P,hf',_,hN,hP⟩ := restriction_from_inertia s p t u g N n h2 hn hgen
    hg (fun a => (hu a).1) ht' hcov (residual_central p t s N n h2 hn ht' ho u ha) hf ha ho
  exact ⟨P,hf',hN,hP⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanRestriction


section SourceDualJordan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

open UniCurve
theorem dual_jordan (x : B.G) :
    ∃ g : B.G, B.proj g = B.proj x ∧ FrobeniusPart g.val.val x.val.val := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  obtain ⟨S,U,hs,⟨m,hm⟩,hc,he⟩ := unit_jordan x.val
  let d := orderOf (B.proj x)
  have hx : (U*S)^d ∈ B.J := by
    rw [← he,← Subgroup.coe_pow,← B.kernel,map_pow]
    exact pow_orderOf_eq_one _
  have hu := power_coset S U hs hm B.J B.closed hc d (orderOf_pos _).ne' hx
  let u : B.G := ⟨U,B.sub hu⟩
  let g := u⁻¹ * x
  have eg : g.val = S := by
    change U⁻¹ * x.val = S
    rw [he,inv_mul_cancel_left]
  refine ⟨g,?_,?_⟩
  · change B.proj (u⁻¹ * x) = B.proj x
    rw [map_mul,map_inv,(B.kernel u).mpr hu,inv_one,one_mul]
  · rw [eg]
    refine ⟨hs,U.val,⟨m,hm⟩,?_,?_⟩
    · exact congrArg Units.val hc.symm.eq
    · rw [he,hc.eq,Units.val_mul]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDualJordan


section SourceGermCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field LegGeometry WeilSection
variable (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} (p : PlaceLift v) (t : TameSystem p ℓ)

open ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
    {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V] (N : Module.End ℂ V) (n : ℕ)
    (h2 : 2 ≤ n) (hn : N^n = 0) (ht : Tangent B.J N)
    (ho : ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated n N (tameValue t ι a))

def InertiaGerm : Prop :=
  ∃ (M : Module.End ℂ V) (m : ℕ), 2 ≤ m ∧ M^m = 0 ∧
    ∀ᶠ a : p.frame.degree.ker in 𝓝 1, (s.inertiaRep p a).val.val =
      truncated m M (tameValue t ι a)

include k in
theorem restriction_of_inertia_germ (h : InertiaGerm p t s) :
    ∃ P, WDRestriction s p t P := by
  obtain ⟨M,m,hm,hnil,he⟩ := h
  obtain ⟨g,hg,hf⟩ := dual_jordan (B := B) (s.σ (p.toGlobal p.frame.frob))
  obtain ⟨P,_,_,hp⟩ := restriction_of_germ k p t s M m hm hnil he g (hg.trans (s.overAction _)) hf
  exact ⟨P,hp⟩

omit [Module.Finite ℂ V] in
theorem inertia_germ_of_restriction (P : LocalWD p.frame (localDual B p)) (h : WDRestriction s p t P) :
    InertiaGerm p t s := by
  obtain ⟨_,m,hm,hz,he⟩ := h
  refine ⟨P.N,m,hm,hz,?_⟩
  filter_upwards [P.inertiaSmooth.mem_nhds (P.r.comp p.frame.degree.ker.subtype).ker.one_mem] with a ha
  change P.r a.val = 1 at ha
  change (s.σ (p.toGlobal a.val)).val.val = _
  rw [he,ha]
  exact one_mul _

include k in
theorem restriction_iff_germ : (∃! P, WDRestriction s p t P) ↔ InertiaGerm p t s := by
  constructor
  · rintro ⟨P,hP,_⟩
    exact inertia_germ_of_restriction p t s P hP
  · intro h
    obtain ⟨P,hP⟩ := restriction_of_inertia_germ k p t s h
    refine ⟨P,hP,fun Q hQ => ?_⟩
    have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
    obtain ⟨hn',hr⟩ := restrictionUnique s p t nz Q P hQ hP
    cases Q
    cases P
    congr

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceGermCriterion


section SourceLineVelocityUnique
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem line_velocity_unique {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (f g : ℂ → A) (X : A) (hf : Velocity f X) (hg : Velocity g X)
    (f0 : f 0 = 1) (g0 : g 0 = 1)
    (fm : ∀ a b, f (a+b) = f a * f b) (gm : ∀ a b, g (a+b) = g a * g b) :
    f = g := by
  have hv : Velocity (fun t => f t * g (-t)) 0 := by
    have h := hf.mul (hg.reparam (f := fun t => -t) neg_zero (hasDerivAt_id' (0 : ℂ)).neg)
    simpa [f0,g0] using h
  funext z
  suffices h : f z * g (-z) = 1 by
    rw [← mul_one (f z),← g0,← neg_add_cancel z,gm,← mul_assoc,h,one_mul]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let r := fun t => l (f t * g (-t))
  have hd (x : ℂ) : HasDerivAt r 0 x := by
    let m := l.comp ((LinearMap.mulRight ℂ (g (-x))).comp (LinearMap.mulLeft ℂ (f x)))
    have h : HasDerivAt (fun y => m (f y * g (-y))) 0 0 := by simpa using hv m
    have he : (fun y => m (f y * g (-y))) = fun y => r (x+y) := by
      funext y
      simp [r,m,fm,neg_add_rev,gm,mul_assoc]
    rw [he] at h
    have h' : HasDerivAt (fun y => r (x+y)) 0 (x-x) := by simpa using h
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun y => y-x) x h' ((hasDerivAt_id' x).sub_const x)
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) z 0
  simpa [r,f0,g0,map_sub,sub_eq_zero] using e

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceLineVelocityUnique


section SourcePathLogarithm
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Module.Finite ℂ V] in
theorem path_log (D : Module.End ℂ V) (n : ℕ) (hn : D^n = 0) :
    ∃ X, X^n = 0 ∧ Velocity (path D n) X := by
  let c := fun i : ℕ => fun z : ℂ => (descPochhammer ℂ i).eval z / (i.factorial : ℂ)
  have hd (i : ℕ) : HasDerivAt (c i) (deriv (c i) 0) 0 :=
    (((descPochhammer ℂ i).differentiableAt (x := 0)).div_const _).hasDerivAt
  let Y := ∑ i ∈ Finset.range n, deriv (c i) 0 • D^(i-1)
  have hY : Commute Y D :=
    Commute.sum_left _ _ _ (fun i _ => ((Commute.refl D).pow_left _).smul_left _)
  refine ⟨Y * D,by rw [hY.mul_pow,hn,mul_zero],?_⟩
  have he : Y * D = ∑ i ∈ Finset.range n, deriv (c i) 0 • D^i := by
    unfold Y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | zero => simp [c]
    | succ j => rw [smul_mul_assoc,Nat.succ_sub_one,pow_succ]
  rw [he]
  intro l
  simp only [path,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (hd i).mul_const _

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePathLogarithm


section SourceUnipotentGenerator
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem generator_powers (u : Module.End ℂ V) (h : IsNilpotent (u-1))
    (c : ℂ) (hc : c ≠ 0) :
    ∃ (M : Module.End ℂ V) (n : ℕ), 2 ≤ n ∧ M^n = 0 ∧
      ∀ j : ℕ, u^j = truncated n M ((j : ℂ)*c) := by
  obtain ⟨d,hd⟩ := h
  let n := d+2
  have hn : 2 ≤ n := by unfold n;omega
  have hz : (u-1)^n = 0 := by rw [show n = d+2 from rfl,pow_add,hd,zero_mul]
  obtain ⟨X,hX,hv⟩ := path_log _ _ hz
  have e := line_velocity_unique (path (u-1) n) (truncated n X) X hv
    (fun l => (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ X n hn l).2)
    (by simpa using path_nat hz 0) (truncated_zero_time _ hn _) (path_add hz)
    (truncated_add X n hX)
  refine ⟨c⁻¹ • X,n,hn,by rw [smul_pow,hX,smul_zero],fun j => ?_⟩
  rw [exp_scalar, mul_comm (j : ℂ),inv_mul_cancel_left₀ hc,← e,path_nat hz,sub_add_cancel]

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceUnipotentGenerator


section SourceTameContinuity
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)

theorem tame_near_zero (n : ℕ) :
    ∀ᶠ a : p.frame.degree.ker in 𝓝 1, PadicInt.toZModPow n (t.tame a).toAdd = 0 := by
  let f : p.frame.degree.ker → (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    fun a => a.val.val.2.val
  have hf : Continuous f := by unfold f;fun_prop
  let U := MulAction.stabilizer (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (t.roots n)
  have hu : IsOpen (U : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := stabilizer_isOpen_of_isIntegral (t.roots n)
  filter_upwards [(hu.preimage hf).mem_nhds (show (1 : p.frame.degree.ker) ∈
    f ⁻¹' (U : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) from U.one_mem)] with a ha
  exact (root_fixed_iff p t a n).mp ha

theorem tame_continuous : Continuous (fun a => (t.tame a).toAdd) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hc : Filter.Tendsto (fun y => y * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa using (continuousAt_id (x := x)).tendsto.mul_const x⁻¹
  filter_upwards [hc.eventually (tame_near_zero p t n)] with y hy
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker]
  simpa [sub_eq_add_neg] using hy

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTameContinuity


section SourceTameClosed
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

theorem exp_coordinate (M : Module.End ℂ V) (n : ℕ) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (x : V) (l : Module.Dual ℂ V) :
    Continuous (fun a => ι.symm (l (truncated n M (tameValue t ι a) x))) := by
  have hc : Continuous (fun a => ι.symm (tameValue t ι a)) := by
    simp only [tameValue,RingEquiv.symm_apply_apply]
    exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (continuous_subtype_val.comp (tame_continuous p t))
  simp only [truncated,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul,map_mul,map_div₀,map_pow]
  fun_prop

theorem exponential_closed (M : Module.End ℂ V) (n : ℕ) :
    IsClosed {a | (s.inertiaRep p a).val.val = truncated n M (tameValue t ι a)} := by
  let f := fun a x (l : Module.Dual ℂ V) => ι.symm (l ((s.inertiaRep p a).val.val x))
  let g := fun a x (l : Module.Dual ℂ V) => ι.symm (l (truncated n M (tameValue t ι a) x))
  have hf : Continuous f := continuous_pi fun x => continuous_pi fun l =>
    (s.continuous x l).comp (show Continuous (fun a : p.frame.degree.ker =>
      a.val.val.2.val) by fun_prop)
  have hg : Continuous g := continuous_pi fun x => continuous_pi fun l => exp_coordinate p t M n ι x l
  convert isClosed_eq hf hg using 1
  ext a
  constructor
  · intro h
    change f a = g a
    unfold f g
    rw [show (s.inertiaRep p a).val.val = _ from h]
  · intro h
    apply LinearMap.ext
    intro x
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    exact ι.symm.injective (congrFun (congrFun h x) l)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTameClosed


section SourceTamePowerClosure
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

theorem local_divisible (c : ℤ_[ℓ]) (hc : c ≠ 0) :
    ∀ᶠ a : p.frame.degree.ker in 𝓝 1, c ∣ (t.tame a).toAdd := by
  have he : ‖(t.tame 1).toAdd‖ < ‖c‖ := by simpa using norm_pos_iff.mpr hc
  filter_upwards [(isOpen_lt (tame_continuous p t).norm (continuous_const (y := ‖c‖))).mem_nhds he]
    with a ha
  let x := (t.tame a).toAdd
  have hn := PadicInt.coe_ne_zero.mpr hc
  have hx : ‖(x : ℚ_[ℓ]) / (c : ℚ_[ℓ])‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hn),PadicInt.norm_coe,PadicInt.norm_coe]
    exact le_of_lt ha
  refine ⟨⟨_,hx⟩,Subtype.ext ?_⟩
  exact (mul_div_cancel₀ (x : ℚ_[ℓ]) hn).symm

theorem tame_power_lift (b : p.frame.degree.ker) (y : ℤ_[ℓ]) :
    ∃ a ∈ closure (Set.range (fun j : ℕ => b^j)),
      (t.tame a).toAdd = (t.tame b).toAdd * y := by
  have : CompactSpace p.frame.degree.ker := isCompact_iff_compactSpace.mp p.frame.compactInertia
  let U := closure (Set.range (fun j : ℕ => b^j))
  let C := (fun a => (t.tame a).toAdd) '' U
  have hC : IsClosed C := (isClosed_closure.isCompact.image (tame_continuous p t)).isClosed
  have h : ∀ z : ℤ_[ℓ], (t.tame b).toAdd * z ∈ C := by
    intro z
    apply closure_minimal _ (hC.preimage (continuous_const.mul continuous_id)) (PadicInt.denseRange_natCast z)
    rintro _ ⟨j,rfl⟩
    exact ⟨b^j,subset_closure ⟨j,rfl⟩,by simp [nsmul_eq_mul,mul_comm]⟩
  exact h y

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTamePowerClosure


section SourceCyclicExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)
variable [Module.Finite ℂ V]

theorem cyclic_exponential (b : p.frame.degree.ker) (hb : (t.tame b).toAdd ≠ 0)
    (hu : IsNilpotent ((s.inertiaRep p b).val.val - 1)) :
    ∃ (M : Module.End ℂ V) (n : ℕ), 2 ≤ n ∧ M^n = 0 ∧
      ∀ a ∈ closure (Set.range (fun j : ℕ => b^j)),
        (s.inertiaRep p a).val.val = truncated n M (tameValue t ι a) := by
  have hc : tameValue t ι b ≠ 0 := by simpa [tameValue] using hb
  obtain ⟨M,n,hn,hM,he⟩ := generator_powers _ hu _ hc
  refine ⟨M,n,hn,hM,?_⟩
  suffices h : Set.range (fun j : ℕ => b^j) ⊆
      {a | (s.inertiaRep p a).val.val = truncated n M (tameValue t ι a)} from
    fun _ ha => closure_minimal h (exponential_closed p t s M n) ha
  rintro _ ⟨j,rfl⟩
  change (s.inertiaRep p (b^j)).val.val = _
  rw [map_pow,Subgroup.coe_pow,Units.val_pow_eq_pow_val,he]
  simp [tameValue,nsmul_eq_mul]

theorem germ_from_generator (U : OpenSubgroup p.frame.degree.ker)
    (hU : ∀ a ∈ U, (t.tame a).toAdd = 0 → s.inertiaRep p a = 1)
    (b : p.frame.degree.ker) (hbu : b ∈ U) (hb : (t.tame b).toAdd ≠ 0)
    (hu : IsNilpotent ((s.inertiaRep p b).val.val - 1)) : InertiaGerm p t s := by
  obtain ⟨M,n,hn,hM,he⟩ := cyclic_exponential p t s b hb hu
  refine ⟨M,n,hn,hM,?_⟩
  filter_upwards [U.isOpen.mem_nhds U.one_mem,local_divisible p t _ hb] with a ha hd
  obtain ⟨y,hy⟩ := hd
  obtain ⟨w,hw,ht⟩ := tame_power_lift p t b y
  have hwU : w ∈ U := closure_minimal (by
    rintro _ ⟨j,rfl⟩
    exact U.pow_mem hbu j) U.isClosed hw
  have e := hy.trans ht.symm
  have h := hU (a*w⁻¹) (U.mul_mem ha (U.inv_mem hwU)) (by simp [e])
  rw [map_mul,map_inv,mul_inv_eq_one] at h
  rw [h,he w hw]
  simp [tameValue,e]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCyclicExponential


section SourceConjugatePowerEigen
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End UniCurve
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (x f : (Module.End ℂ V)ˣ) (q : ℕ)

omit [Module.Finite ℂ V] in
theorem conjugate_power_eigen (he : x * f = f * x^q) (c : ℂ) (hc : x.val.HasEigenvalue c) :
    x.val.HasEigenvalue (c^q) := by
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  apply hasEigenvalue_of_hasEigenvector (x := f.val v)
  refine ⟨mem_eigenspace_iff.mpr ?_,fun h => hv.2 ?_⟩
  · have e : x.val * f.val = f.val * x.val^q := by
      simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using congrArg Units.val he
    rw [← mul_apply_eq_comp,e,mul_apply_eq_comp,hv.pow_apply,map_smul]
  · simpa [← mul_apply_eq_comp] using congrArg (fun z => (f⁻¹).val z) h

theorem eigen_order (he : x * f = f * x^q) (hq : 1 < q)
    (c : ℂ) (hc : x.val.HasEigenvalue c) : IsOfFinOrder c := by
  have hp (i : ℕ) : x.val.HasEigenvalue (c^(q^i)) := by
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      rw [pow_succ,pow_mul]
      exact conjugate_power_eigen x f q he _ ih
  have hn : c ≠ 0 := by
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    intro h
    apply hv.2
    simpa [h,← mul_apply_eq_comp] using congrArg (fun z => (x⁻¹).val z) hv.apply_eq_smul
  let a (i : ℕ) : x.val.Eigenvalues := ⟨_,hp i⟩
  obtain ⟨i,j,hij,heq⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite a)
  have aux (r s : ℕ) (hlt : r < s) (e : c^r = c^s) : IsOfFinOrder c := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨s-r,Nat.sub_pos_of_lt hlt,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero r hn)
    rw [← pow_add,Nat.add_sub_of_le hlt.le,mul_one,e]
  have e : c^(q^i) = c^(q^j) := congrArg Subtype.val hij
  rcases lt_or_gt_of_ne heq with h|h
  · exact aux _ _ (pow_right_strictMono₀ hq h) e
  · exact aux _ _ (pow_right_strictMono₀ hq h) e.symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceConjugatePowerEigen


section SourceJordanEigenPower
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End UniCurve
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (x f : (Module.End ℂ V)ˣ) (q : ℕ)

omit [Module.Finite ℂ V] in
theorem part_eigen (S : Module.End ℂ V) (h : FrobeniusPart S x.val)
    (c : ℂ) (hc : S.HasEigenvalue c) : x.val.HasEigenvalue c := by
  obtain ⟨hs,u,hn,hu,he⟩ := h
  have hd := hu.sub_right (Commute.one_right S)
  have eq := nil_shift_space ((Commute.refl S).mul_right hd) (hd.isNilpotent_mul_left hn) hs c
  rw [mul_sub,mul_one,add_sub_cancel,← he,genEigenspace_top] at eq
  by_contra hne
  apply hc
  change S.eigenspace c = ⊥
  rw [← eq]
  apply le_bot_iff.mp
  apply iSup_le
  intro j
  by_contra h'
  exact hne (hasEigenvalue_of_hasGenEigenvalue (k := j) (fun e => h' e.le))

theorem jordan_power_one (he : x * f = f * x^q) (hq : 1 < q) (S : Module.End ℂ V)
    (h : FrobeniusPart S x.val) : ∃ d : ℕ, 0 < d ∧ S^d = 1 := by
  classical
  let d := ∏ c : S.Eigenvalues, orderOf c.val
  have hp (c : S.Eigenvalues) : 0 < orderOf c.val :=
    (eigen_order x f q he hq _ (part_eigen x S h c.val c.property)).orderOf_pos
  refine ⟨d,Finset.prod_pos (fun c _ => hp c),?_⟩
  rw [← sub_eq_zero,← LinearMap.ker_eq_top,← top_le_iff,← h.1.iSup_eigenspace_eq_top]
  apply iSup_le
  intro c v hv
  by_cases hz : v = 0
  · rw [hz];exact Submodule.zero_mem _
  have hv' : S.HasEigenvector c v := ⟨hv,hz⟩
  let z : S.Eigenvalues := ⟨c,hasEigenvalue_of_hasEigenvector hv'⟩
  have hd : orderOf c ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ z)
  rw [LinearMap.mem_ker,LinearMap.sub_apply,hv'.pow_apply,orderOf_dvd_iff_pow_eq_one.mp hd,
    one_smul,one_apply_eq_self,sub_self]

theorem power_conjugate_unipotent (he : x * f = f * x^q) (hq : 1 < q) :
    ∃ d : ℕ, 0 < d ∧ IsNilpotent ((x^d).val - 1) := by
  obtain ⟨S,U,hs,hn,hc,hx⟩ := unit_jordan x
  have hf : FrobeniusPart S.val x.val := by
    refine ⟨hs,U.val,hn,congrArg Units.val hc.symm.eq,?_⟩
    rw [hx,hc.eq,Units.val_mul]
  obtain ⟨d,hd,hd'⟩ := jordan_power_one x f q he hq S.val hf
  have h1 : S^d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val,hd'];rfl)
  exact ⟨d,hd,by rw [hx,hc.mul_pow,h1,mul_one];exact unipotent_pow U hn d⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanEigenPower


section SourceTameConjugacy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)
variable [Module.Finite ℂ V]
variable (k : Type) [Field k] [Finite k] [Algebra k F]

omit [Module.Finite ℂ V] in
include k in
theorem tame_conjugacy (U : OpenSubgroup p.frame.degree.ker)
    (hU : ∀ a ∈ U, (t.tame a).toAdd = 0 → s.inertiaRep p a = 1)
    (a : p.frame.degree.ker) (ha : a ∈ U)
    (hb : twist p.frame.degree p.frame.frob 1 a ∈ U) :
    (s.inertiaRep p a).val * (s.σ (p.toGlobal p.frame.frob)).val =
      (s.σ (p.toGlobal p.frame.frob)).val * (s.inertiaRep p a).val ^ p.frame.q := by
  let b := twist p.frame.degree p.frame.frob 1 a
  have he : (t.tame (b^p.frame.q)).toAdd = (t.tame a).toAdd := by
    rw [map_pow,toAdd_pow,nsmul_eq_mul,mul_comm]
    exact scale_tame_int k p t a
  have e := hU (b^p.frame.q * a⁻¹) (U.mul_mem (U.pow_mem hb _) (U.inv_mem ha))
    (by rw [map_mul,toAdd_mul,he,map_inv,toAdd_inv,add_neg_cancel])
  rw [map_mul,map_inv,mul_inv_eq_one,map_pow,show b = twist p.frame.degree p.frame.frob 1 a from rfl,twist_inertia] at e
  rw [conj_pow] at e
  nth_rw 1 [← e]
  simp [mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTameConjugacy


section SourceGermTameKernel
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)
variable [Module.Finite ℂ V]
variable (k : Type) [Field k] [Finite k] [Algebra k F]

include k in
theorem germ_from_tame_kernel (U : OpenSubgroup p.frame.degree.ker)
    (hU : ∀ a ∈ U, (t.tame a).toAdd = 0 → s.inertiaRep p a = 1) :
    InertiaGerm p t s := by
  have ho : ∀ᶠ a in 𝓝 (1 : p.frame.degree.ker), a ∈ U := U.isOpen.mem_nhds U.one_mem
  have nz := Conjectures.GeneralizedRamanujan.KummerInertiaNonzero F v p ℓ t ι
  obtain ⟨L,hL,b,hb⟩ := small_tame p t nz (ho.and ((twist_at_one p).eventually ho))
  have h := tame_conjugacy p t s k U hU b.val (hL b).1 (hL b).2
  obtain ⟨d,hd,hd'⟩ := power_conjugate_unipotent _ _ _ h p.frame.q_gt
  apply germ_from_generator p t s U hU (b.val^d) (U.pow_mem (hL b).1 d)
  · intro hz
    exact tame_pow_nonzero p t b.val hb d hd.ne' (by unfold tameValue;rw [hz];simp)
  · rw [map_pow,Subgroup.coe_pow]
    exact hd'

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceGermTameKernel


section SourceLiftedUniformizer
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry

theorem lifted_unit (u : v.valˣ) :
    p.A.valuation (algebraMap F (AlgebraicClosure F) (u.val : F)) = 1 := by
  have h (w : v.valˣ) :
      p.A.valuation (algebraMap F (AlgebraicClosure F) (w.val : F)) ≤ 1 := by
    rw [p.A.valuation_le_one_iff]
    change (w.val : F) ∈ p.A.comap (algebraMap F (AlgebraicClosure F))
    rw [show p.A.comap _ = v.val from p.above]
    exact w.val.property
  apply le_antisymm (h u)
  have he : (u.val : F) * ((u⁻¹).val : F) = 1 := congrArg Subtype.val u.val_inv
  have e := mul_le_mul_right (h u⁻¹) (p.A.valuation (algebraMap F (AlgebraicClosure F) (u.val : F)))
  simpa only [← map_mul,he,map_one,mul_one] using e

theorem lifted_power (x : F) (hx : x ≠ 0) :
    ∃ d : ℤ, p.A.valuation (algebraMap F (AlgebraicClosure F) x) =
      (p.A.valuation (algebraMap F (AlgebraicClosure F) t.uniformizer.val))^d := by
  let _ := v.property
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer t.uniformizer).mpr t.generates.symm
  obtain ⟨d,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hi hx
  refine ⟨d,?_⟩
  rw [hu,Units.smul_def,Algebra.smul_def,map_mul,map_mul]
  change p.A.valuation (algebraMap F (AlgebraicClosure F) (u.val : F)) * _ = _
  rw [lifted_unit,one_mul,map_zpow₀,map_zpow₀]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLiftedUniformizer


section SourceKummerNormalize
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry

theorem normalize_value (y : AlgebraicClosure F) (hy : y ≠ 0) :
    ∃ (m n : ℕ) (d : ℤ), ℓ.Coprime m ∧ p.A.valuation (y^m / t.roots n ^ d) = 1 := by
  obtain ⟨e,r,he,_,hr⟩ := p.A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) y)
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hr
    exact pow_ne_zero _ ((map_ne_zero _).mpr hy) hr
  obtain ⟨d,hd⟩ := lifted_power p t r hr0
  have hp := (Fact.out : Nat.Prime ℓ)
  obtain ⟨n,m,hm,hm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' ℓ hp.ne_one
  refine ⟨m,n,d,hp.coprime_iff_not_dvd.mpr hm,?_⟩
  refine (pow_left_strictMonoOn₀ (show ℓ^n ≠ 0 from pow_ne_zero n hp.ne_zero)).injOn
    (Set.mem_Ici.mpr zero_le) (Set.mem_Ici.mpr zero_le_one) ?_
  rw [one_pow,← map_pow,div_pow,← pow_mul,mul_comm m,← hm',
    ← zpow_natCast (t.roots n ^ d),← zpow_mul,mul_comm d,zpow_mul,zpow_natCast,kummer_power,
    map_div₀,map_pow,hr,hd,map_zpow₀,div_self]
  exact zpow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr (fun h => t.nonzero (Subtype.ext h))))


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerNormalize


section SourceResidueMultiplier
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry
variable (k : Type) [Field k] [Finite k] [Algebra k F]

theorem inertia_residue (a : p.frame.degree.ker) (z : p.A) :
    residue p.A (a.val.val.2 • z) = residue p.A z := by
  obtain ⟨g,hg⟩ := (Set.ext_iff.mp p.inertiaRange a.val).mpr a.property
  rw [← hg]
  change residue p.A (g.val • z) = _
  rw [ResidueField.residue_smul]
  have hh : residueAction F p.A g.val = 1 := g.property
  exact DFunLike.congr_fun hh (residue p.A z)

include k in
theorem unit_multiplier (a : p.frame.degree.ker) {y c : AlgebraicClosure F}
    (hy : p.A.valuation y = 1) (hc : IsAlgebraic k c)
    (he : a.val.val.2.val y = c * y) : c = 1 := by
  let z : p.A := ⟨y,(p.A.valuation_le_one_iff _).mp hy.le⟩
  let b : p.A := ⟨c,constant_mem p.A hc⟩
  have hz : residue p.A z ≠ 0 := by
    intro heq
    exact hy.not_lt ((p.A.valuation_lt_one_iff z).mp ((residue_eq_zero_iff z).mp heq))
  have hv := inertia_residue p a z
  have eq : a.val.val.2 • z = b * z := Subtype.ext he
  rw [eq,map_mul] at hv
  have hb : residue p.A b = residue p.A 1 := by
    rw [map_one]
    exact mul_right_cancel₀ hz (hv.trans (one_mul _).symm)
  have e : b = 1 := constant_residue_injective p.A (x := b) (y := 1) hc isAlgebraic_one hb
  exact congrArg (fun x : p.A => x.val) e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceResidueMultiplier


section SourceKernelEigen
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry
variable (k : Type) [Field k] [Finite k] [Algebra k F]

include k in
theorem kernel_eigen (a : p.frame.degree.ker) (ha : t.tame a = 1)
    {y c : AlgebraicClosure F} (hy : y ≠ 0) (hc : IsPrimitiveRoot c ℓ)
    (he : a.val.val.2.val y = c * y) : False := by
  have hp := (Fact.out : Nat.Prime ℓ)
  have hz : IsAlgebraic k c := by
    apply IsAlgebraic.of_pow hp.pos
    rw [hc.pow_eq_one]
    exact isAlgebraic_one
  obtain ⟨m,n,d,hm,hv⟩ := normalize_value p t y hy
  have hf := (tame_zero_iff_fixed p t a).mp (by rw [ha];rfl) n
  have h := unit_multiplier p k a hv (hz.pow m) (by
    rw [map_div₀,map_zpow₀,map_pow,hf,he,mul_pow,mul_div_assoc])
  exact (hp.coprime_iff_not_dvd.mp hm) ((hc.pow_eq_one_iff_dvd m).mp h)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKernelEigen


section SourceKernelPeriod
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry
variable (k : Type) [Field k] [Finite k] [Algebra k F]

open Function
include k in
theorem kernel_period (a : p.frame.degree.ker) (ha : t.tame a = 1)
    (x : AlgebraicClosure F) : ℓ.Coprime (minimalPeriod a.val.val.2.val x) := by
  let g := a.val.val.2.val
  let c := t.zeta 1
  have hp : IsPrimitiveRoot c ℓ := by simpa [c] using t.primitive 1
  have hl := (Fact.out : Nat.Prime ℓ)
  apply hl.coprime_iff_not_dvd.mpr
  intro hd
  have he : g c = c := by
    apply inertia_constant k p a
    apply IsAlgebraic.of_pow hl.pos
    rw [hp.pow_eq_one]
    exact isAlgebraic_one
  have hn := algebraic_period g x (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨j,hj⟩ := weight_exists g x c hn
  have eq := weight_shift g x c _ j (isPeriodicPt_minimalPeriod g x)
    ((hp.pow_eq_one_iff_dvd _).mpr hd) he
  apply kernel_eigen p t k a ha hj hp.inv
  have h := congrArg (fun z => c⁻¹ * z) eq
  simpa [inv_mul_cancel_left₀ (hp.ne_zero hl.pos.ne')] using h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKernelPeriod


section SourceKernelApproximation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
open IsLocalRing LegGeometry
variable (k : Type) [Field k] [Finite k] [Algebra k F]

open Function
include k in
theorem kernel_power_near (a : p.frame.degree.ker) (ha : t.tame a = 1)
    {U : Set (absoluteGaloisGroup F)} (ho : U ∈ 𝓝 1) :
    ∃ d : ℕ, ℓ.Coprime d ∧ (p.toGlobal a.val)^d ∈ U := by
  obtain ⟨E,hE,hU⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) U).mp ho
  let g := a.val.val.2.val
  let b := Module.finBasis F E
  let m := fun i => minimalPeriod g (b i).val
  let d := ∏ i, m i
  refine ⟨d,Nat.Coprime.prod_right (fun i _ => kernel_period p t k a ha _),hU ?_⟩
  change g^d ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  let r := E.val.toLinearMap
  have e : (g^d).toLinearMap.comp r = r := by
    apply b.ext
    intro i
    have hm : m i ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    change (g^d) (b i).val = (b i).val
    have he (n : ℕ) : (g^n) (b i).val = g^[n] (b i).val := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',iterate_succ_apply',← ih];rfl
    rw [he]
    exact (isPeriodicPt_minimalPeriod g (b i).val).trans_dvd hm
  intro x hx
  exact DFunLike.congr_fun e ⟨x,hx⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKernelApproximation


section SourceUltrametricPower
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open IsUltrametricDist
variable {K I : Type} [NormedField K] [IsUltrametricDist K] [Fintype I] [DecidableEq I]
  (A : Matrix I I K) {r : ℝ}

theorem power_error (hr : 0 ≤ r) (hr' : r ≤ 1) (h : ∀ i j, ‖(A-1) i j‖ ≤ r) (n : ℕ) :
    (∀ i j, ‖(A^n-1) i j‖ ≤ r) ∧ (∀ i j, ‖(A^n-1-n • (A-1)) i j‖ ≤ r^2) := by
  induction n with
  | zero => simp [hr]
  | succ n ih =>
    have hm (i j) : ‖((A^n-1)*(A-1)) i j‖ ≤ r^2 := by
      rw [Matrix.mul_apply]
      apply norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _)
      intro k _
      rw [norm_mul,sq]
      exact mul_le_mul (ih.1 i k) (h k j) (norm_nonneg _) hr
    have e : A^(n+1)-1 = (A^n-1) + (A-1) + (A^n-1)*(A-1) := by
      rw [pow_succ,mul_sub,sub_mul,one_mul,mul_one]
      abel
    rw [e]
    constructor
    · intro i j
      simp only [Matrix.add_apply]
      apply (norm_add_le_max _ _).trans
      exact max_le ((norm_add_le_max _ _).trans (max_le (ih.1 i j) (h i j)))
        ((hm i j).trans (by nlinarith))
    · rw [show (A^n-1) + (A-1) + (A^n-1)*(A-1) - (n+1) • (A-1) =
          (A^n-1-n • (A-1)) + (A^n-1)*(A-1) by rw [add_smul,one_smul];abel]
      intro i j
      rw [Matrix.add_apply]
      exact (norm_add_le_max _ _).trans (max_le (ih.2 i j) (hm i j))


theorem small_matrix_trivial (h : ∀ i j, ‖(A-1) i j‖ < 1)
    (near : ∀ i j, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖(n : K)‖ = 1 ∧ ‖(A^n-1) i j‖ < ε) :
    A = 1 := by
  by_contra hn
  obtain ⟨i,hi⟩ := not_forall.mp (mt Matrix.ext hn)
  obtain ⟨j,hj⟩ := not_forall.mp hi
  obtain ⟨⟨a,b⟩,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (I × I))
    (fun z => ‖(A-1) z.1 z.2‖) ⟨(i,j),Finset.mem_univ _⟩
  let r := ‖(A-1) a b‖
  have hr : 0 < r := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hj)) (hm (i,j) (Finset.mem_univ _))
  have hu : r < 1 := h a b
  obtain ⟨n,hk,he⟩ := near a b r hr
  have ht := (power_error A hr.le hu.le (fun i j => hm (i,j) (Finset.mem_univ _)) n).2 a b
  have hl : ‖(n • (A-1)) a b‖ < r := by
    have eq : n • (A-1) = (A^n-1) - (A^n-1-n • (A-1)) := by abel
    rw [eq,Matrix.sub_apply,sub_eq_add_neg]
    apply lt_of_le_of_lt (norm_add_le_max _ _)
    rw [norm_neg]
    exact max_lt he (lt_of_le_of_lt ht (by nlinarith))
  rw [Matrix.smul_apply,nsmul_eq_mul,norm_mul,hk,one_mul] at hl
  exact (lt_irrefl r) hl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceUltrametricPower


section SourceAdicLabelMatrix
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V]

abbrev LabelIdx (V : Type) [AddCommGroup V] [Module ℂ V] := Fin (Module.finrank ℂ V)

def labelMatrix : absoluteGaloisGroup F →* Matrix (LabelIdx V) (LabelIdx V) (PadicAlgCl ℓ) where
  toFun g := ι.symm.toRingHom.mapMatrix (LinearMap.toMatrix (Module.finBasis ℂ V)
    (Module.finBasis ℂ V) (s.σ g).val.val)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,Subgroup.coe_mul,Units.val_mul,LinearMap.toMatrix_mul,map_mul]

theorem label_entry (i j : LabelIdx V) : Continuous (fun g => labelMatrix s g i j) := by
  simpa [labelMatrix, LinearMap.toMatrix_apply] using s.continuous ((Module.finBasis ℂ V) j) ((Module.finBasis ℂ V).coord i)

theorem label_matrix_faithful (g : absoluteGaloisGroup F) (h : labelMatrix s g = 1) :
    s.σ g = 1 := by
  rw [← map_one (labelMatrix s)] at h
  rw [← map_one s.σ]
  apply Subtype.ext
  apply Units.ext
  apply (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V)).injective
  ext i j
  exact ι.symm.injective (congrFun (congrFun h i) j)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceAdicLabelMatrix


section SourceSmallKernelAction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V]

variable (k : Type) [Field k] [Finite k] [Algebra k F]

theorem label_small (i j : LabelIdx V) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ g : absoluteGaloisGroup F in 𝓝 1, ‖(labelMatrix s g - 1) i j‖ < ε := by
  have hc : Continuous (fun g => ‖(labelMatrix s g - 1) i j‖) :=
    ((label_entry s i j).sub (continuous_const (y := (1 : Matrix (LabelIdx V) (LabelIdx V) (PadicAlgCl ℓ)) i j))).norm
  exact (isOpen_lt hc continuous_const).mem_nhds (by simp [he])

theorem padic_alg_norm (d : ℕ) (h : ℓ.Coprime d) : ‖(d : PadicAlgCl ℓ)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)),norm_algebraMap',Padic.norm_natCast_eq_one_iff]
  exact h

include k in
theorem small_kernel_action (a : p.frame.degree.ker) (ha : t.tame a = 1)
    (h : ∀ i j, ‖(labelMatrix s (p.toGlobal a.val) - 1) i j‖ < 1) :
    s.inertiaRep p a = 1 := by
  apply label_matrix_faithful s (p.toGlobal a.val)
  apply small_matrix_trivial _ h
  intro i j ε he
  obtain ⟨d,hd,hh⟩ := kernel_power_near p t k a ha (label_small s i j ε he)
  refine ⟨d,padic_alg_norm d hd,?_⟩
  rw [← map_pow]
  exact hh


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSmallKernelAction


section SourceLocalMonodromy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration UniCurve WeilSection
open scoped Topology
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
  (p : PlaceLift v) (t : TameSystem p ℓ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V]

variable (k : Type) [Field k] [Finite k] [Algebra k F]

include k in
theorem label_germ : InertiaGerm p t s := by
  have h : ∀ᶠ g : absoluteGaloisGroup F in 𝓝 1, ∀ i j, ‖(labelMatrix s g - 1) i j‖ < 1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => label_small s i j 1 one_pos
  have hc : Continuous (fun a : p.frame.degree.ker => p.toGlobal a.val) := by
    change Continuous (fun a : p.frame.degree.ker => a.val.val.2.val)
    fun_prop
  have ht : Filter.Tendsto (fun a : p.frame.degree.ker => p.toGlobal a.val) (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt] using hc.continuousAt (x := 1)
  have : CompactSpace p.frame.degree.ker := isCompact_iff_compactSpace.mp p.frame.compactInertia
  obtain ⟨W,⟨hw,h1⟩,he'⟩ := (nhds_basis_isClopen (1 : p.frame.degree.ker)).mem_iff.mp
    (ht.eventually h)
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hw h1
  exact germ_from_tame_kernel p t s k U (fun a ha he =>
    small_kernel_action p t s k a (Multiplicative.toAdd.injective he) (he' (hU ha)))

include k in
theorem local_monodromy : ∃! P, WDRestriction s p t P :=
  (restriction_iff_germ k p t s).mpr (label_germ p t s k)


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalMonodromy


section SourceOrbitRead
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]


theorem orbit_read (x : Fin n → G) (z : A)
    (h : z ∈ Submodule.span ℂ (Set.range fun i => (x i).val.val)) :
    ∃ f : (Fin n → G) → A, RegularElement f ∧
      ∀ a b : G, f (fun i => a * x i * b) = a.val.val * z * b.val.val := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨_,(RegularSlot.coord i).1,fun _ _ => rfl⟩
  | zero => exact ⟨fun _ => 0,fun l => by simp only [map_zero]; exact zero_mem _,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf,ef⟩ := hu
    obtain ⟨g,hg,eg⟩ := hv
    refine ⟨fun y => f y + g y,fun l => ?_,fun a b => by simp only [ef,eg,mul_add,add_mul]⟩
    simp only [map_add]
    exact add_mem (hf l) (hg l)
  | smul c u _ hu =>
    obtain ⟨f,hf,ef⟩ := hu
    refine ⟨fun y => c • f y,fun l => ?_,fun a b => by simp only [ef,mul_smul_comm,smul_mul_assoc]⟩
    simp only [map_smul]
    exact (regularTuples G n).smul_mem (hf l) c


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitRead


section SourceOrbitEquations
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

omit [Module.Finite ℂ A] in
theorem orbit_poly {I : Type} (f : I → (Fin n → G) → ℂ)
    (hf : ∀ i, f i ∈ regularTuples G n) (p : MvPolynomial I ℂ) :
    (fun z => MvPolynomial.eval (fun i => f i z) p) ∈ regularTuples G n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact (regularTuples G n).algebraMap_mem c
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact mul_mem hp (hf i)

omit [Module.Finite ℂ A] in
theorem regular_one : RegularElement (fun _ : Fin n → G => (1 : A)) :=
  fun l => (regularTuples G n).algebraMap_mem (l 1)

theorem orbit_equation (hy : ∀ f ∈ vanishesOn (doubleOrbit J x), f.val y = 0)
    {u v : (Fin n → G) → A} (hu : RegularElement u) (hv : RegularElement v)
    (e : ∀ a b : G, u (fun i => a * x i * b) = v (fun i => a * x i * b)) :
    u y = v y := by
  apply (Module.finBasis ℂ A).repr.injective
  ext i
  let l := (Module.finBasis ℂ A).coord i
  apply sub_eq_zero.mp
  apply hy (⟨_,sub_mem (hu l) (hv l)⟩ : regularTuples G n)
  rintro z ⟨a,b,_,_,he⟩
  change l (u z) - l (v z) = 0
  rw [← funext he,e,sub_self]


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitEquations


section SourceOrbitInverse
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

include hs in
theorem orbit_inverse (j : Fin n) :
    ∃ d : (Fin n → G) → A, RegularElement d ∧
      ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val := by
  obtain ⟨r,hr,er⟩ := orbit_read (σ ∘ t) _ (hs (t j * t j))
  let h := (RegularSlot.coord (G := G) j).2
  refine ⟨_,(h.mul hr).mul h,?_⟩
  intro a b
  change ((a * σ (t j) * b).val⁻¹).val * r (fun i => a * (σ ∘ t) i * b) *
    ((a * σ (t j) * b).val⁻¹).val = _
  rw [er,map_mul]
  suffices e : (a * σ (t j) * b)⁻¹ * (a * (σ (t j) * σ (t j)) * b) *
      (a * σ (t j) * b)⁻¹ = (a * b)⁻¹ from congrArg (fun g : G => g.val.val) e
  group

omit [Module.Finite ℂ A] in
include hs in
theorem orbit_product :
    ∃ c : (Fin n → G) → A, RegularElement c ∧
      ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val := by
  obtain ⟨r,hr,er⟩ := orbit_read (σ ∘ t) _ (hs 1)
  refine ⟨r,hr,fun a b => ?_⟩
  simpa only [Function.comp_apply,Subgroup.coe_mul,Units.val_mul,map_one,Subgroup.coe_one,Units.val_one,mul_one] using er a b


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitInverse


section SourceOrbitProductUnit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

include hc hd ec ed hy in
theorem orbit_product_unit
    (hj : ∀ u : Aˣ, (∀ p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      (∀ v ∈ J, MvPolynomial.eval (fun l => l v.val) p = 0) →
      MvPolynomial.eval (fun l => l u.val) p = 0) → u ∈ J) :
    ∃ u : Aˣ, u ∈ J ∧ u.val = c y ∧ (u⁻¹).val = d y := by
  have e : c y * d y = 1 := by
    apply orbit_equation hy (hc.mul hd) regular_one
    intro a b
    exact (congrArg₂ (· * ·) (ec a b) (ed a b)).trans (Units.mul_inv (a*b).val)
  have e' : d y * c y = 1 := by
    apply orbit_equation hy (hd.mul hc) regular_one
    intro a b
    exact (congrArg₂ (· * ·) (ed a b) (ec a b)).trans (Units.inv_mul (a*b).val)
  refine ⟨⟨_,_,e,e'⟩,hj _ ?_,rfl,rfl⟩
  intro p hp
  apply hy ⟨_,orbit_poly (fun (l : A →ₗ[ℂ] ℂ) z => l (c z)) hc p⟩
  rintro z ⟨a,b,ha,hb,he⟩
  change MvPolynomial.eval (fun l => l (c z)) p = 0
  have ez : z = (fun i => a * σ (t i) * b) := (funext he).symm
  rw [ez,ec]
  exact hp _ (J.mul_mem ha hb)


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitProductUnit


section SourceOrbitCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

def ClosedConjugacyTest {ι : Type} (u : ι → G) (J : Subgroup Aˣ) : Prop :=
  ∀ z : ι → A, (∀ p : MvPolynomial (ι × (A →ₗ[ℂ] ℂ)) ℂ,
    (∀ a : G, a.val ∈ J → MvPolynomial.eval (fun i => i.2 (a * u i.1 * a⁻¹).val.val) p = 0) →
    MvPolynomial.eval (fun i => i.2 (z i.1)) p = 0) →
    ∃ a : G, a.val ∈ J ∧ ∀ i, z i = (a * u i * a⁻¹).val.val

omit [Module.Finite ℂ A] [Algebra ℂ A] in
include er ed in
theorem normalized_eval (g : Γ) (a b : G) :
    r g (fun i => a * σ (t i) * b) * d (fun i => a * σ (t i) * b) =
      (a * σ g * a⁻¹).val.val := by
  rw [er,ed]
  exact congrArg (fun u : G => u.val.val)
    (show (a * σ g * b) * (a*b)⁻¹ = a * σ g * a⁻¹ by group)

include hr er hd ed hy in
theorem orbit_character {ι : Type} (w : ι → Γ) (hw : ClosedConjugacyTest (σ ∘ w) J) :
    ∃ a : G, a.val ∈ J ∧ ∀ i, r (w i) y * d y = (a * σ (w i) * a⁻¹).val.val := by
  apply hw (fun i => r (w i) y * d y)
  intro p hp
  apply hy ⟨_,orbit_poly (fun (i : ι × (A →ₗ[ℂ] ℂ)) z => i.2 (r (w i.1) z * d z))
    (fun i => ((hr _).mul hd) i.2) p⟩
  rintro z ⟨a,b,ha,_,he⟩
  change MvPolynomial.eval (fun i => i.2 (r (w i.1) z * d z)) p = 0
  have ez : z = (fun i => a * σ (t i) * b) := (funext he).symm
  simp only [ez,normalized_eval σ t ed er]
  exact hp a ha


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitCharacter


section SourceTranslateClosedTest
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {ι : Type}

theorem translate_closed_test {u : ι → G} (c : ι → G)
    (hc : ∀ i (a : G), a.val ∈ J → Commute (c i) a)
    (ho : ClosedConjugacyTest u J) : ClosedConjugacyTest (fun i => c i * u i) J := by
  intro z hz
  let y (i : ι) := ((c i).val⁻¹).val * z i
  have eq (i : ι) (a : G) (ha : a.val ∈ J) :
      a * (c i * u i) * a⁻¹ = c i * (a * u i * a⁻¹) := by
    rw [← mul_assoc a, ← (hc i a ha).eq, mul_assoc, mul_assoc, mul_assoc]
  have hy : ∃ a : G, a.val ∈ J ∧ ∀ i, y i = (a * u i * a⁻¹).val.val := by
    apply ho
    intro p hp
    let f (i : ι × (A →ₗ[ℂ] ℂ)) := (i.1, i.2.comp (LinearMap.mulLeft ℂ ((c i.1).val⁻¹).val))
    have h := hz (rename f p)
    rw [eval_rename] at h
    apply h
    intro a ha
    rw [eval_rename]
    convert hp a ha using 2
    congr 1
    funext i
    change i.2 (((c i.1).val⁻¹).val * (a * (c i.1 * u i.1) * a⁻¹).val.val) = _
    rw [eq _ a ha, Subgroup.coe_mul, Units.val_mul, Units.inv_mul_cancel_left]
  obtain ⟨a,ha,h⟩ := hy
  refine ⟨a,ha,fun i => ?_⟩
  rw [eq i a ha, Subgroup.coe_mul, Units.val_mul, ← h]
  exact (Units.mul_inv_cancel_left _ _).symm


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTranslateClosedTest


section SourceOrbitRepresentation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

include hr er hd ed hy in
theorem orbit_representation :
    ∃ ρ : Γ →* A, (∀ g, ρ g = r g y * d y) ∧ ∀ g h, σ g = σ h → ρ g = ρ h := by
  let f := fun g z => r g z * d z
  have hf (g : Γ) : RegularElement (f g) := (hr g).mul hd
  have ef (g : Γ) (a b : G) :
      f g (fun i => a * (σ ∘ t) i * b) = (a * σ g * a⁻¹).val.val :=
    normalized_eval σ t ed er g a b
  have h1 : f 1 y = 1 := by
    apply orbit_equation hy (hf 1) regular_one
    intro a b
    rw [ef,map_one,mul_one,mul_inv_cancel]
    rfl
  have hm (g h : Γ) : f (g*h) y = f g y * f h y := by
    apply orbit_equation hy (hf _) ((hf g).mul (hf h))
    intro a b
    simp only [ef,map_mul]
    exact congrArg (fun u : G => u.val.val)
      (show a * (σ g * σ h) * a⁻¹ = (a * σ g * a⁻¹) * (a * σ h * a⁻¹) by group)
  refine ⟨⟨⟨fun g => f g y,h1⟩,hm⟩,fun g => rfl,?_⟩
  intro g h e
  apply orbit_equation hy (hf g) (hf h)
  intro a b
  rw [ef,ef,e]

include hr er hy in
theorem orbit_coordinates (i : Fin n) : r (t i) y = (y i).val.val := by
  apply orbit_equation hy (hr _) (RegularSlot.coord i).1
  exact fun a b => er (t i) a b


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitRepresentation


section SourceOrbitGenerators
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

omit [Algebra ℂ A] [Module.Finite ℂ A] in
theorem orbit_generators {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (ρ : Γ →* A) (hρ : ∀ g h, σ g = σ h → ρ g = ρ h)
    (a : G) (he : ∀ i, ρ (w i) = (a * σ (w i) * a⁻¹).val.val) :
    ∀ g, ρ g = (a * σ g * a⁻¹).val.val := by
  let f : Γ →* Aˣ := G.subtype.comp ((MulAut.conj a).toMonoidHom.comp σ)
  have h (g : Γ) (hg : g ∈ Subgroup.closure (Set.range w)) : ρ.toHomUnits g = f g := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Units.ext (he i)
    | one => rw [map_one,map_one]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
    | inv x _ hx => rw [map_inv,map_inv,hx]
  intro g
  obtain ⟨u,hu,e⟩ := gen g
  rw [hρ g u e,e]
  exact congrArg Units.val (h u hu)

include hr er hd ed hy in
theorem orbit_all_words {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (hw : ClosedConjugacyTest (σ ∘ w) J) :
    ∃ a : G, a.val ∈ J ∧ ∀ i, (y i).val.val * d y = (a * σ (t i) * a⁻¹).val.val := by
  obtain ⟨a,ha,e⟩ := orbit_character σ t hd ed hy hr er w hw
  obtain ⟨ρ,hρ,hf⟩ := orbit_representation σ t hd ed hy hr er
  have h := orbit_generators σ w gen ρ hf a (fun i => (hρ _).trans (e i))
  refine ⟨a,ha,fun i => ?_⟩
  rw [← orbit_coordinates σ t hy hr er i,← hρ,h]


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitGenerators
