import Mathlib

namespace TupleDer
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n : ℕ}
abbrev R (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n × Fin n) k
abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
def gen : M k n →ₗ[k] ((Fin n × Fin n) → R k n) where
  toFun A t := ∑ i, A i t.2 • (X (t.1,i) : R k n)
  map_add' A B := by funext t; simp [add_smul,Finset.sum_add_distrib]
  map_smul' c A := by funext t; simp [Finset.smul_sum,smul_smul]

def d : M k n →ₗ[k] Derivation k (R k n) (R k n) :=
  (mkDerivationEquiv k).toLinearMap.comp gen

theorem act (A : M k n) (t : Fin n × Fin n) :
    d A (X t) = ∑ i, A i t.2 • (X (t.1,i) : R k n) := mkDerivation_X k (gen A) t

theorem prod (A B : M k n) (t : Fin n × Fin n) :
    d A (d B (X t)) = d (A*B) (X t) := by
  simp only [act,map_sum,Derivation.map_smul,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem comm (A B : M k n) : ⁅d A,d B⁆ = d ⁅A,B⁆ := by
  apply MvPolynomial.derivation_ext
  intro t
  rw [Derivation.commutator_apply,prod,prod,Ring.lie_def,map_sub]
  rfl
def van (H : Subgroup (M k n)ˣ) (p : R k n) :=
  ∀ g : H, eval (fun t => g.val.val t.1 t.2) p = 0

local instance : LieRing (M k n) := LieRing.ofAssociativeRing

def lie (H : Subgroup (M k n)ˣ) : LieSubalgebra k (M k n) :=
  ⟨⟨⟨⟨{A | ∀ p, van H p → van H (d A p)}, by
      intro A B ha hb p hp g
      rw [map_add,add_apply,map_add,ha p hp g,hb p hp g,add_zero]⟩,by
      intro p _ g
      rw [map_zero,zero_apply,map_zero]⟩,by
      intro a A ha p hp g
      rw [map_smul,smul_apply,Algebra.smul_def,map_mul,ha p hp g,mul_zero]⟩,by
      intro A B ha hb p hp g
      rw [← comm,Derivation.commutator_apply,map_sub,ha _ (hb p hp) g,hb _ (ha p hp) g,sub_self]⟩

def right (g : M k n) : R k n →ₐ[k] R k n := aeval (gen g)
theorem right_X (g : M k n) (t : Fin n × Fin n) :
    right g (X t) = d g (X t) := by rw [right,aeval_X,act];rfl

theorem right_eval (g x : M k n) (p : R k n) :
    eval (fun t => x t.1 t.2) (right g p) = eval (fun t => (x*g) t.1 t.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [right]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp =>
    simp only [map_mul,hp,right_X,act]
    simp [Algebra.smul_def,Matrix.mul_apply,mul_comm]
theorem right_lin (g B : M k n) (t : Fin n × Fin n) :
    right g (d B (X t)) = d (g*B) (X t) := by
  rw [← prod]
  simp only [act,map_sum,map_smul,Derivation.map_smul,right_X]

theorem right_diff (g : (M k n)ˣ) (A : M k n) (f : R k n) :
    d A (right g.val f) = right g.val (d ((↑g⁻¹ : M k n)*A*g.val) f) := by
  have hx (t) : d A (right g.val (X t)) =
      right g.val (d ((↑g⁻¹ : M k n)*A*g.val) (X t)) := by
    rw [right_X,prod,right_lin,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]
  induction f using MvPolynomial.induction_on with
  | C c =>
    change d A (right g.val (algebraMap k (R k n) c)) = _
    rw [AlgHom.commutes,Derivation.map_algebraMap]
    change _ = right g.val (d _ (algebraMap k (R k n) c))
    rw [Derivation.map_algebraMap,map_zero]
  | add f h hf hh => simp only [map_add,hf,hh]
  | mul_X f i ih => simp only [map_mul,Derivation.leibniz,smul_eq_mul,hx,ih,map_add]

theorem right_van {H : Subgroup (M k n)ˣ} (g : H) {p : R k n} (hp : van H p) :
    van H (right g.val.val p) := by
  intro u
  rw [right_eval]
  exact hp (u*g)

theorem invariant {H : Subgroup (M k n)ˣ} (g : H) {A : M k n} (ha : A ∈ lie H) :
    (↑g.val⁻¹ : M k n) * A * g.val ∈ lie H := by
  intro p hp u
  have hh := ha _ (right_van g hp) (u*g⁻¹)
  rw [right_diff g.val A, right_eval] at hh
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one] using hh
end
end TupleDer

namespace SpecLift
open Module Module.End
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem scale (T : End k V) (h : (⨆ t : k, T.maxGenEigenspace t) = ⊤) (w : k → k) :
    ∃ B : End k V, ∀ t : k, ∀ x ∈ T.maxGenEigenspace t, B x = w t • x := by
  classical
  let S := T.maxGenEigenspace
  have hh : DirectSum.IsInternal S :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.independent_maxGenEigenspace h
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hh
  let d := DirectSum.toModule k k V (fun i => w i • (S i).subtype)
  refine ⟨d.comp e.symm.toLinearMap,fun t x hx => ?_⟩
  let y : S t := ⟨x,hx⟩
  have a : e (DirectSum.lof k k (fun i => S i) t y) = x :=
    DirectSum.coeLinearMap_of S t y
  change d (e.symm x) = _
  rw [e.symm_apply_eq.mpr a.symm,DirectSum.toModule_lof]
  rfl

theorem push (T : End k V) (U : End k W) (L : V →ₗ[k] W) (h : ∀ x, U (L x) = L (T x))
    (t : k) {x : V} (hx : x ∈ T.maxGenEigenspace t) : L x ∈ U.maxGenEigenspace t := by
  obtain ⟨n,hn⟩ := (T.mem_maxGenEigenspace t _).mp hx
  have p (m : ℕ) : ((U - t • 1)^m) (L x) = L (((T - t • 1)^m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,h,map_sub,map_smul]
  exact (U.mem_maxGenEigenspace t _).mpr ⟨n,by rw [p,hn,map_zero]⟩

def joint (T B : End k V) (w : k → k) :=
  {x : V | ∃ t, x ∈ T.maxGenEigenspace t ∧ B x = w t • x}

theorem preserve (T B : End k V) (w : k → k)
    (full : ∀ x, x ∈ Submodule.span k (joint T B w))
    (P : Submodule k V) (h : ∀ x ∈ P, T x ∈ P) : ∀ x ∈ P, B x ∈ P := by
  let U : End k (V ⧸ P) := P.mapQ P T (fun {x} hx => h x hx)
  have p := push T U P.mkQ (fun _ => rfl)
  have top : (⨆ t : k, U.maxGenEigenspace t) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨x,rfl⟩ := P.mkQ_surjective z
    have hx := full x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,ht,_⟩ := hx
      exact Submodule.mem_iSup_of_mem t (p t ht)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul];exact Submodule.smul_mem _ _ ha
  obtain ⟨F,hF⟩ := scale U top w
  have key (x : V) : P.mkQ (B x) = F (P.mkQ x) := by
    have hx := full x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,ht,hb⟩ := hx
      rw [hF _ _ (p t ht),hb,map_smul]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add,ha,hb]
    | smul c a _ ha => simp only [map_smul,ha]
  intro x hx
  have hz : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hx
  exact (Submodule.Quotient.mk_eq_zero P).mp ((key x).trans (by rw [hz,map_zero]))


variable {R : Type} [CommRing R] [Algebra k R]

theorem step (T : End k V) (r : k) (v : V) :
    (T - r • 1) v ∈ T.maxGenEigenspace r → v ∈ T.maxGenEigenspace r := by
  simp only [mem_maxGenEigenspace]
  rintro ⟨m,hm⟩
  exact ⟨m+1,by rw [pow_succ,mul_apply_eq_comp,hm]⟩

theorem mult (D : Derivation k R R) (s t : k) {x y : R}
    (hx : x ∈ maxGenEigenspace D.toLinearMap s) (hy : y ∈ maxGenEigenspace D.toLinearMap t) :
    x*y ∈ maxGenEigenspace D.toLinearMap (s+t) := by
  let T : End k R := D.toLinearMap
  have aux (a b : ℕ) (x y : R) (ha : ((T-s • 1)^a) x = 0)
      (hb : ((T-t • 1)^b) y = 0) : x*y ∈ T.maxGenEigenspace (s+t) := by
    induction a generalizing b x y with
    | zero => simp at ha; simp [ha]
    | succ a ih =>
      induction b generalizing y with
      | zero => simp at hb; simp [hb]
      | succ b jh =>
        rw [pow_succ,mul_apply_eq_comp] at hb
        have u := ih (b+1) ((T-s • 1) x) y (by rwa [pow_succ,mul_apply_eq_comp] at ha)
          (by rw [pow_succ,mul_apply_eq_comp,hb])
        have v := jh _ hb
        apply step
        have eq : (T-(s+t) • 1) (x*y) = (T-s • 1) x * y + x * (T-t • 1) y := by
          change D (x*y) - (s+t) • (x*y) = (D x - s • x)*y + x*(D y - t • y)
          rw [D.leibniz,smul_eq_mul,smul_eq_mul,add_smul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
          ring
        rw [eq]
        exact Submodule.add_mem _ u v
  obtain ⟨a,ha⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨b,hb⟩ := (mem_maxGenEigenspace _ _ _).mp hy
  exact aux a b x y ha hb
end SpecLift
namespace SpecLift
open Module Module.End TupleDer MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

def row (i : Fin n) : (Fin n → k) →ₗ[k] R k n where
  toFun v := ∑ j, v j • (X (i,j) : R k n)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,smul_smul]

theorem row_std (i j : Fin n) : row (k:=k) i (Pi.single j 1) = X (i,j) := by
  simp [row,Pi.single_apply]

theorem row_d (A : M k n) (i : Fin n) (x : Fin n → k) :
    d A (row i x) = row i (A.toLin' x) := by
  simp only [row,LinearMap.coe_mk,AddHom.coe_mk,Matrix.toLin'_apply,Matrix.mulVec,
    dotProduct,map_sum,Derivation.map_smul,act,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem whole [IsAlgClosed k] (A B : M k n) (w : k →+ k)
    (hb : ∀ t, ∀ x ∈ maxGenEigenspace A.toLin' t, B.toLin' x = w t • x) :
    ∀ p : R k n, p ∈ Submodule.span k (joint (d A).toLinearMap (d B).toLinearMap w) := by
  let J := joint (d A).toLinearMap (d B).toLinearMap w
  let V := Submodule.span k J
  have row_ok (i) (x : Fin n → k) : row i x ∈ V := by
    have hx : x ∈ ⨆ t, maxGenEigenspace A.toLin' t := by
      rw [iSup_maxGenEigenspace_eq_top];trivial
    refine Submodule.iSup_induction _ (motive := fun v => row i v ∈ V) hx ?_ ?_ ?_
    · intro t y hy
      refine Submodule.subset_span ⟨t,push A.toLin' (d A).toLinearMap (row i) (row_d A i) _ hy,?_⟩
      change d B (row i y) = _
      rw [row_d,hb t y hy,map_smul]
    · simp
    · intro a b ha hc; rw [map_add];exact V.add_mem ha hc
  have vmul (u v : R k n) (hu : u ∈ V) (hv : v ∈ V) : u*v ∈ V := by
    induction hu, hv using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨s,hx,hs⟩ := hx
      obtain ⟨t,hy,ht⟩ := hy
      refine Submodule.subset_span ⟨s+t,mult (d A) s t hx hy,?_⟩
      change d B (x*y) = _
      change d B x = w s • x at hs
      change d B y = w t • y at ht
      rw [Derivation.leibniz,hs,ht,map_add,add_smul,smul_eq_mul,smul_eq_mul,
        mul_smul_comm,mul_smul_comm,mul_comm y x,add_comm]
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul];exact V.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add];exact V.add_mem h₁ h₂
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc];exact V.smul_mem _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm];exact V.smul_mem _ h
  intro p
  change p ∈ V
  induction p using MvPolynomial.induction_on with
  | C c =>
    have ha : d A (C c) = 0 := (d A).map_algebraMap c
    have hc : d B (C c) = 0 := (d B).map_algebraMap c
    refine Submodule.subset_span ⟨0, (mem_maxGenEigenspace _ _ _).mpr ⟨1,?_⟩,?_⟩
    · rw [pow_one,zero_smul,sub_zero];exact ha
    rw [map_zero,zero_smul];exact hc
  | add p q hp hq => exact V.add_mem hp hq
  | mul_X p i hp =>
    apply vmul _ _ hp
    rw [← row_std i.1 i.2]
    exact row_ok _ _
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem tangent [IsAlgClosed k] (H : Subgroup (M k n)ˣ) (A B : M k n) (ha : A ∈ TupleDer.lie H)
    (w : k →+ k) (hb : ∀ t, ∀ x ∈ maxGenEigenspace A.toLin' t, B.toLin' x = w t • x) :
    B ∈ TupleDer.lie H := by
  let P : Submodule k (R k n) := ⨅ g : H,
    LinearMap.ker (aeval (R:=k) (fun t : Fin n × Fin n => g.val.val t.1 t.2)).toLinearMap
  have iff (p) : p ∈ P ↔ van H p := by
    simp only [P,Submodule.mem_iInf,LinearMap.mem_ker,AlgHom.toLinearMap_apply,aeval_eq_eval]
    rfl
  intro p hp
  apply (iff _).mp
  exact preserve (d A).toLinearMap (d B).toLinearMap w (whole A B w hb) P
    (fun x hx => (iff _).mpr (ha x ((iff x).mp hx))) p ((iff p).mpr hp)
end
end SpecLift
namespace TraceWeight
open Module Module.End LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
open scoped Classical

theorem formula [IsAlgClosed k] (A B : Module.End k V) (w : k → k)
    (hb : ∀ t, ∀ x ∈ A.maxGenEigenspace t, B x = w t • x) :
    trace k V (B ∘ₗ A) =
    ∑ t ∈ (WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace).toFinset,
      (finrank k (A.maxGenEigenspace t) : k) * w t * t := by
  have ha (t : k) := A.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) t
  have hs (t : k) : Set.MapsTo (B ∘ₗ A) (A.maxGenEigenspace t) (A.maxGenEigenspace t) := by
    intro x hx
    rw [LinearMap.comp_apply,hb t _ (ha t hx)]
    exact Submodule.smul_mem _ _ (ha t hx)
  have ds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top
  rw [trace_eq_sum_trace_restrict' ds
    (WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace) hs]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have same : (B ∘ₗ A).restrict (hs t) = w t • A.restrict (ha t) := by
    ext x
    exact hb t (A x) (ha t x.property)
  rw [same,map_smul,smul_eq_mul]
  have nil := A.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap t
  have ht := trace_comp_eq_mul_of_commute_of_isNilpotent t
    (Commute.one_left (A.restrict (ha t))) nil
  simp only [Module.End.one_eq_id,LinearMap.id_comp,LinearMap.trace_id] at ht
  rw [ht]
  ring

theorem vanish [IsAlgClosed k] [CharZero k] (A : Module.End k V)
    (hyp : ∀ w : k →+ k, ∃ B : Module.End k V,
      (∀ t, ∀ x ∈ A.maxGenEigenspace t, B x = w t • x) ∧ trace k V (B ∘ₗ A) = 0) :
    IsNilpotent A := by
  let S := (WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace).toFinset
  have hz (t : k) (ht : A.maxGenEigenspace t ≠ ⊥) : t = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℚ t).mp
    intro φ
    let w : k →+ k := (algebraMap ℚ k).toAddMonoidHom.comp φ.toAddMonoidHom
    obtain ⟨B,hb,tr⟩ := hyp w
    rw [formula A B w hb] at tr
    let d (u : k) := finrank k (A.maxGenEigenspace u)
    have eq : ∑ i ∈ S, ((d i : ℚ) * φ i) • i = (0 : k) := by
      simpa [S,d,w,Algebra.smul_def] using tr
    have he : ∑ i ∈ S, (d i : ℚ) * (φ i)^2 = 0 := by
      simpa only [map_sum,map_smul,smul_eq_mul,mul_assoc,pow_two,map_zero] using congrArg φ eq
    have hd : (d t : ℚ) ≠ 0 := by
      exact_mod_cast (mt Submodule.finrank_eq_zero.mp ht)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (s:=S) (f:=fun i => (d i : ℚ) * (φ i)^2) (fun _ _ => by positivity)).mp he t
        (by simpa [S] using ht)
    exact eq_zero_of_pow_eq_zero (n:=2) ((mul_eq_zero.mp h0).resolve_left hd)
  have htop : A.maxGenEigenspace 0 = ⊤ := by
    refine top_unique ?_
    rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun t => ?_
    by_cases ht : A.maxGenEigenspace t = ⊥
    · exact ht.le.trans bot_le
    rw [hz t ht]
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at htop
  refine ⟨finrank k V,?_⟩
  ext v
  have hv := mem_genEigenspace_nat.mp (show v ∈ A.genEigenspace 0 (finrank k V) by rw [htop];trivial)
  simpa using hv
end TraceWeight
namespace TupleDer
open Module Module.End
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem closedWeights (H : Subgroup (M k n)ˣ) (A : M k n) (ha : A ∈ lie H) (w : k →+ k) :
    ∃ B ∈ lie H, ∀ t, ∀ x ∈ maxGenEigenspace A.toLin' t, B.toLin' x = w t • x := by
  obtain ⟨T,hT⟩ := SpecLift.scale A.toLin' (iSup_maxGenEigenspace_eq_top _) w
  let B := LinearMap.toMatrix' T
  have he : ∀ t, ∀ x ∈ maxGenEigenspace A.toLin' t, B.toLin' x = w t • x := by
    simpa only [B,Matrix.toLin'_toMatrix'] using hT
  exact ⟨B,SpecLift.tangent H A B ha w he,he⟩

theorem radical [CharZero k] (H : Subgroup (M k n)ˣ) (A : M k n) (ha : A ∈ lie H)
    (hz : ∀ B ∈ lie H, Matrix.trace (A * B) = 0) : IsNilpotent A := by
  have hn : IsNilpotent A.toLin' := by
    apply TraceWeight.vanish
    intro w
    obtain ⟨B,hb,wt⟩ := closedWeights H A ha w
    refine ⟨B.toLin',wt,?_⟩
    rw [← Matrix.toLin'_mul,Matrix.trace_toLin'_eq,Matrix.trace_mul_comm]
    exact hz B hb
  obtain ⟨d,hd⟩ := hn
  refine ⟨d,Matrix.toLin'.injective ?_⟩
  rwa [Matrix.toLin'_pow,map_zero]
end TupleDer

namespace LieWeyl

open LieAlgebra Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
local instance : LieRing (Module.End k V) := LieRing.ofAssociativeRing

lemma stable {U : LieSubalgebra k (Module.End k V)}
    (x : Module.End k V) (hx : x ∈ U.normalizer)
    (n : ℕ) (y : V) (hy : y ∈ LieModule.lowerCentralSeries k U V n) :
    ⁅x,y⁆ ∈ LieModule.lowerCentralSeries k U V n := by
  induction n generalizing y with
  | zero => exact LieSubmodule.mem_top _
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ] at hy ⊢
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,_,v,hv,rfl⟩ := ha
      change ⁅x,⁅u.val,v⁆⁆ ∈ _
      rw [leibniz_lie]
      apply add_mem
      · exact LieSubmodule.lie_mem_lie
          (LieSubmodule.mem_top (⟨⁅x,u.val⁆, (U.mem_normalizer_iff x).mp hx _ u.property⟩ : U)) hv
      · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (ih v hv)
    | zero => rw [lie_zero]; exact LieSubmodule.zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact SMulMemClass.smul_mem c ha

theorem nil_ideal {k V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L I : Submodule k (Module.End k V))
    (_lie : ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ L) (le : I ≤ L)
    (ideal : ∀ x ∈ L, ∀ y ∈ I, x*y-y*x ∈ I)
    (nil : ∀ x ∈ I, IsNilpotent x) (x) (hx : x ∈ I) (y) (hy : y ∈ L) :
    LinearMap.trace k V (x*y) = 0 := by
  let U : LieSubalgebra k (Module.End k V) := ⟨I,fun ha hb => ideal _ (le ha) _ hb⟩
  have hyU : y ∈ U.normalizer := (U.mem_normalizer_iff y).mpr (fun _ h => ideal _ hy _ h)
  have e : LieModule.IsNilpotent U V :=
    (LieModule.isNilpotent_iff_forall' (R:=k) (L:=U) (M:=V)).mpr (fun u => nil _ u.property)
  obtain ⟨n,hz⟩ := (LieModule.isNilpotent_iff k U V).mp e
  have hit (i : ℕ) (v : V) : ((x*y)^i) v ∈ LieModule.lowerCentralSeries k U V i := by
    induction i with
    | zero => exact LieSubmodule.mem_top _
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨x,hx⟩ : U)) (stable y hyU i _ ih)
  have np : IsNilpotent (x*y) := by
    refine ⟨n, LinearMap.ext (fun v => ?_)⟩
    have z := hit n v
    rw [hz,LieSubmodule.mem_bot] at z
    exact z
  exact (LinearMap.isNilpotent_trace_of_isNilpotent np).eq_zero

end LieWeyl
