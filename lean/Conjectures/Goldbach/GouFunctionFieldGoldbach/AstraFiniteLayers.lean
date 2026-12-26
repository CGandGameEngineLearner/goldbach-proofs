import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.PID
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraML
section
section
open CategoryTheory Opposite
namespace AstraUCT
theorem chooseSeq {X : ℕ → Type 1} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (p : ∀ n, X (n+1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, p n (x (n+1)) = x n := by
  let t : ∀ n, X (n+1) ⟶ X n := fun n => TypeCat.ofHom (p n)
  let F := Functor.ofOpSequence t
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => inferInstanceAs (Finite (X j.unop))
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => inferInstanceAs (Nonempty (X j.unop))
  obtain ⟨x,hx⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => x (op n),fun n => ?_⟩
  have h := @hx (op (n+1)) (op n) (homOfLE (Nat.le_add_right n 1)).op
  unfold F at h
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraUCTRed
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

variable (r m : ℕ) (T : Type 1) [AddCommGroup T]
set_option maxHeartbeats 1200000 in
abbrev L := (Fin r → ℤ_[2]) × T
set_option maxHeartbeats 1200000 in
abbrev Q := (Fin r → ZMod (2^m)) × T
set_option maxHeartbeats 1200000 in
def red : L r T →+ Q r m T where
  toFun x := (fun i => PadicInt.toZModPow m (x.1 i), x.2)
  map_zero' := Prod.ext (funext (fun i => map_zero _)) rfl
  map_add' x y := Prod.ext (funext (fun i => map_add _ _ _)) rfl
set_option maxHeartbeats 1200000 in
theorem onto : Function.Surjective (red r m T) := by
  rintro ⟨x,t⟩
  choose a ha using fun i => ZMod.ringHom_surjective
    (PadicInt.toZModPow m : ℤ_[2] →+* ZMod (2^m)) (x i)
  exact ⟨(a,t), Prod.ext (funext ha) rfl⟩
set_option maxHeartbeats 1200000 in
theorem redker (ht : ∀ t : T, (2^m:ℕ) • t = 0) (x : L r T) :
    red r m T x = 0 ↔ ∃ y : L r T, (2^m:ℕ) • y = x := by
  constructor
  · intro h
    have h₁ (i : Fin r) : (2:ℤ_[2])^m ∣ x.1 i := by
      rw [← Ideal.mem_span_singleton, ← Nat.cast_ofNat (R := ℤ_[2]) (n := 2), ← PadicInt.ker_toZModPow (p := 2), RingHom.mem_ker]
      exact congrFun (congrArg Prod.fst h) i
    choose a ha using h₁
    refine ⟨(a,0), Prod.ext (funext ?_) ?_⟩
    · intro i
      change (2^m:ℕ) • a i = x.1 i
      rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← ha]
    · change (2^m:ℕ) • (0:T) = x.2
      rw [smul_zero]; exact (congrArg Prod.snd h).symm
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    refine Prod.ext (funext ?_) (ht _)
    intro i
    change (2^m:ℕ) • (red r m T y).1 i = 0
    rw [nsmul_eq_mul,CharP.cast_eq_zero (ZMod (2^m)) (2^m),zero_mul]

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraUCTSize
section
section
namespace AstraUCT
noncomputable section

variable (r m : ℕ) (T U H : Type 1) [AddCommGroup T] [AddCommGroup U] [AddCommGroup H]
set_option maxHeartbeats 1400000 in
theorem size (ht : ∀ t : T, (2^m:ℕ) • t = 0)
    (f : L r T →+ H) (g : H →+ U)
    (hf : ∀ x, f x = 0 ↔ ∃ y : L r T, (2^m:ℕ) • y = x)
    (hg : Function.Exact f g) (he : Function.Surjective g) :
    Nat.card H = Nat.card U * ((2^m)^r * Nat.card T) := by
  have h₁ : f.ker = (red r m T).ker := by
    ext x
    exact (hf x).trans (redker r m T ht x).symm
  have h₂ : g.ker = f.range := by
    ext x; exact hg x
  have hc : Nat.card f.range = Nat.card (Q r m T) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
        h₁, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto r m T)).toEquiv]
  rw [g.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g he).toEquiv,
      h₂, hc]
  unfold Q
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGrowth
section
section
namespace AstraUCT
noncomputable section
structure UCT (H : ℕ → Type 1) [∀ m, AddCommGroup (H m)] (r : ℕ) where
  T : Type 1
  U : Type 1
  [tA : AddCommGroup T]
  [uA : AddCommGroup U]
  [tF : Finite T]
  [uF : Finite U]
  b : ℕ
  kill : ∀ m ≥ b, ∀ t : T, (2^m:ℕ) • t = 0
  exact : ∀ m ≥ b, ∃ (f : L r T →+ H m) (g : H m →+ U),
    (∀ x, f x = 0 ↔ ∃ y : L r T, (2^m:ℕ) • y = x) ∧
    Function.Exact f g ∧ Function.Surjective g
instance {Hg : ℕ → Type 1} [∀ n, AddCommGroup (Hg n)] {rg : ℕ} (ug : UCT Hg rg) :
    AddCommGroup ug.T := ug.tA
instance {Hg : ℕ → Type 1} [∀ n, AddCommGroup (Hg n)] {rg : ℕ} (ug : UCT Hg rg) :
    AddCommGroup ug.U := ug.uA
instance {Hg : ℕ → Type 1} [∀ n, AddCommGroup (Hg n)] {rg : ℕ} (ug : UCT Hg rg) :
    Finite ug.T := ug.tF
instance {Hg : ℕ → Type 1} [∀ n, AddCommGroup (Hg n)] {rg : ℕ} (ug : UCT Hg rg) :
    Finite ug.U := ug.uF
variable {H J : ℕ → Type 1} [∀ m, AddCommGroup (H m)] [∀ m, AddCommGroup (J m)] {r s : ℕ}
theorem ratio (h : UCT H r) (m : ℕ) (hm : h.b ≤ m) :
    0 < Nat.card (H m) ∧ Nat.card (H (m+1)) = Nat.card (H m) * 2^r := by
  have aux (n : ℕ) (hn : h.b ≤ n) : Nat.card (H n) = Nat.card h.U * ((2^n)^r * Nat.card h.T) := by
    obtain ⟨f,g,a,b,c⟩ := h.exact n hn
    exact size r n h.T h.U (H n) (h.kill n hn) f g a b c
  rw [aux m hm, aux (m+1) (by omega),pow_succ,mul_pow]
  constructor
  · exact Nat.mul_pos Nat.card_pos (Nat.mul_pos (by positivity) Nat.card_pos)
  · ac_rfl
theorem sameRank (h : UCT H r) (j : UCT J s)
    (e : ∀ m, 0 < m → Nonempty (H m ≃ J m)) : r = s := by
  let n := h.b + j.b + 1
  obtain ⟨p,a⟩ := ratio h n (by unfold n; omega)
  obtain ⟨_,b⟩ := ratio j n (by unfold n; omega)
  have c (m : ℕ) (hm : 0 < m) := Nat.card_congr (e m hm).some
  rw [← c n (by unfold n; omega), ← c (n+1) (by omega), a] at b
  exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left p b)

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDimTorsion
section
section
open Submodule

theorem rank_quotient_eq_of_le_torsion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {M' : Submodule R M} (hN : M' ≤ torsion R M) : Module.rank R (M ⧸ M') = Module.rank R M :=
  (rank_quotient_le M').antisymm <| by
    nontriviality R
    rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ ↦ LinearIndependent.cardinal_le_rank (v := (M'.mkQ ·)) ?_
    rw [LinearIndepOn, linearIndependent_iff'] at hs
    simp_rw [linearIndependent_iff', ← map_smul, ← map_sum, mkQ_apply, Quotient.mk_eq_zero]
    intro t g hg i hi
    obtain ⟨r, hg⟩ := hN hg
    simp_rw [Finset.smul_sum, Submonoid.smul_def, smul_smul] at hg
    exact r.prop.2 _ (mul_comm (g i) r ▸ hs t _ hg i hi)

theorem finrank_quotient_eq_of_le_torsion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {M' : Submodule R M} (hN : M' ≤ torsion R M) :
    Module.finrank R (M ⧸ M') = Module.finrank R M :=
  congrArg Cardinal.toNat (rank_quotient_eq_of_le_torsion hN)



theorem finrank_quotient_torsion_eq {M : Type*} [AddCommGroup M] :
    Module.finrank ℤ (M ⧸ (AddCommGroup.torsion M).toIntSubmodule) = Module.finrank ℤ M :=
  finrank_quotient_eq_of_le_torsion <| le_of_eq <| by
    rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule]

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTorsion
section
section
open scoped Padic
open Submodule Module
namespace AstraUCT
noncomputable section

variable (M : Type 1) [AddCommGroup M] [Module ℤ_[2] M] [Module.Finite ℤ_[2] M]
set_option maxHeartbeats 1400000 in
theorem bound (h : Module.IsTorsion ℤ_[2] M) :
    ∃ b : ℕ, ∀ m ≥ b, ∀ x : M, (2^m:ℕ) • x = 0 := by
  obtain ⟨a,ha,hne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors h
  have hn : a ≠ 0 := nonZeroDivisors.ne_zero hne
  refine ⟨a.valuation,fun m hm x => ?_⟩
  have hax : a • x = 0 := Submodule.mem_annihilator.mp ha x (by simp)
  have hx : (2:ℤ_[2])^a.valuation • x = 0 := by
    rw [PadicInt.unitCoeff_spec hn,mul_smul] at hax
    have hh := congrArg (fun z : M => (↑(PadicInt.unitCoeff hn)⁻¹ : ℤ_[2]) • z) hax
    simpa [← mul_smul] using hh
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2],Nat.cast_pow,Nat.cast_ofNat,
    ← Nat.sub_add_cancel hm, pow_add,mul_smul,hx,smul_zero]

set_option maxHeartbeats 1400000 in
theorem finiteT (h : Module.IsTorsion ℤ_[2] M) : Finite M := by
  obtain ⟨b,hb⟩ := bound M h
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ_[2] M
  choose a ha using hf
  let u : M → (Fin n → ZMod (2^b)) := fun x i => PadicInt.toZModPow b (a x i)
  apply Finite.of_injective u
  intro x y e
  have hdiv (i : Fin n) : (2:ℤ_[2])^b ∣ (a x - a y) i := by
    rw [← Ideal.mem_span_singleton, ← Nat.cast_ofNat (R := ℤ_[2]) (n := 2),
      ← PadicInt.ker_toZModPow (p := 2), RingHom.mem_ker, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun e i
  choose t ht using hdiv
  have hxy : a x - a y = (2^b:ℕ) • t := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact ht i
  apply sub_eq_zero.mp
  rw [← ha x, ← ha y, ← map_sub,hxy,map_nsmul,hb b le_rfl]

set_option maxHeartbeats 1400000 in
theorem split :
    Nonempty (M ≃ₗ[ℤ_[2]] L (Module.finrank ℤ_[2] M) (torsion ℤ_[2] M)) := by
  let T := torsion ℤ_[2] M
  obtain ⟨n, ⟨g⟩⟩ := @Module.basisOfFiniteTypeTorsionFree' ℤ_[2] _ (M ⧸ T) _ _ _ _ _ _
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  let e : M ≃ₗ[ℤ_[2]] T × (M ⧸ T) := (lequivProdOfRightSplitExact T.injective_subtype
    (by rw [range_subtype,ker_mkQ]) hf).symm
  let u : (M ⧸ T) ≃ₗ[ℤ_[2]] (Fin n → ℤ_[2]) := g.trans (Finsupp.linearEquivFunOnFinite _ _ _)
  have hn : Module.finrank ℤ_[2] M = n := by
    rw [← finrank_quotient_eq_of_le_torsion (show T ≤ torsion ℤ_[2] M from le_rfl),
      u.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  rw [hn]
  exact ⟨(e.trans (LinearEquiv.prodComm ℤ_[2] T (M ⧸ T))).trans
      (u.prodCongr (LinearEquiv.refl ℤ_[2] T))⟩



end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBockstein
section
section
open scoped Padic
open Submodule Module
namespace AstraUCT
noncomputable section

variable (M P : Type 1) [AddCommGroup M] [AddCommGroup P] [Module ℤ_[2] M] [Module ℤ_[2] P]
    [Module.Finite ℤ_[2] M] [Module.Finite ℤ_[2] P]
    (H : ℕ → Type 1) [∀ m, AddCommGroup (H m)]
set_option maxHeartbeats 1600000 in
def Bockstein : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (f : M →+ H m) (g : H m →+ P),
    (∀ x, f x = 0 ↔ ∃ y : M, (2^m:ℕ) • y = x) ∧
    Function.Exact f g ∧ (∀ z : P, (2^m:ℕ) • z = 0 ↔ ∃ y, g y = z)

set_option maxHeartbeats 1600000 in
theorem fromBockstein (h : Bockstein M P H) :
    Nonempty (UCT H (Module.finrank ℤ_[2] M)) := by
  let T := torsion ℤ_[2] M
  let U := torsion ℤ_[2] P
  have ht : Module.IsTorsion ℤ_[2] T := torsion_isTorsion
  have hu : Module.IsTorsion ℤ_[2] U := torsion_isTorsion
  obtain ⟨t,kt⟩ := bound T ht
  obtain ⟨u,ku⟩ := bound U hu
  obtain ⟨e⟩ := split M
  have : Finite T := finiteT T ht
  have : Finite U := finiteT U hu
  refine ⟨⟨T,U,t+u+1,fun m hm => kt m (by omega),?_⟩⟩
  intro m hm
  obtain ⟨f,g,hf,hg,hz⟩ := h m (by omega)
  have hmem (y : H m) : g y ∈ U := by
    have hy := (hz (g y)).mpr ⟨y,rfl⟩
    refine ⟨⟨((2^m:ℕ):ℤ_[2]),mem_nonZeroDivisors_of_ne_zero (by push_cast; exact pow_ne_zero _ (by norm_num))⟩,?_⟩
    rw [Submonoid.smul_def]
    exact (Nat.cast_smul_eq_nsmul ℤ_[2] _ _).trans hy
  let l : H m →+ U :=
    { toFun := fun y => ⟨g y,hmem y⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add g x y) }
  refine ⟨f.comp e.symm.toAddEquiv.toAddMonoidHom,l,?_,?_,?_⟩
  · intro x
    change f (e.symm x) = 0 ↔ _
    rw [hf]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨e y,by rw [← map_nsmul,hy,e.apply_symm_apply]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,(map_nsmul _ _ _).symm⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (hg x).mp (congrArg Subtype.val hx)
      exact ⟨e y, by change f (e.symm (e y)) = x; rw [e.symm_apply_apply,hy]⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext ((hg _).mpr ⟨e.symm y,rfl⟩)
  · intro z
    obtain ⟨y,hy⟩ := (hz z.val).mp (congrArg Subtype.val (ku m (by omega) z))
    exact ⟨y,Subtype.ext hy⟩

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraNak
section
section
open scoped Padic
open Submodule Module
namespace AstraUCT
noncomputable section


variable (M : Type 1) [AddCommGroup M] [Module (ℤ_[2]) M]
set_option maxHeartbeats 1500000 in
theorem approx {ι : Type 1} (f : (ι → (ℤ_[2])) →ₗ[(ℤ_[2])] M)
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y : M, (2:(ℤ_[2]))^n • y = x) → x = 0)
    (step : ∀ x : M, ∃ (a : ι → (ℤ_[2])) (y : M), x = f a + (2:(ℤ_[2])) • y) :
    Function.Surjective f := by
  choose a y hy using step
  intro x
  let z : ℕ → M := Nat.rec x (fun _ t => y t)
  let s : ℕ → ι → (ℤ_[2]) := Nat.rec 0 (fun n t => t + (2:(ℤ_[2]))^n • a (z n))
  have hs (n : ℕ) : s (n+1) = s n + (2:(ℤ_[2]))^n • a (z n) := rfl
  have hx (n : ℕ) : x = f (s n) + (2:(ℤ_[2]))^n • z n := by
    induction n with
    | zero => simp [s,z]
    | succ n ih =>
      calc
        x = f (s n) + (2:(ℤ_[2]))^n • (f (a (z n)) + (2:(ℤ_[2])) • z (n+1)) :=
          ih.trans (congrArg (fun w => f (s n) + (2:(ℤ_[2]))^n • w) (hy (z n)))
        _ = _ := by rw [hs,map_add,map_smul,smul_add,← mul_smul,← pow_succ,add_assoc]
  have lim (i : ι) : ∃ l : (ℤ_[2]), ∀ n : ℕ, (2:(ℤ_[2]))^n ∣ s n i - l := by
    have p := (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal (ℤ_[2])) (ℤ_[2]))
    have c := p.prec (f := fun n => s n i)
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,Ideal.mem_span_singleton,
      Nat.cast_ofNat] at c
    apply c
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_sub]
      exact dvd_sub ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _)
  choose l hl using lim
  refine ⟨l, (sub_eq_zero.mp (sep (x-f l) ?_)).symm⟩
  intro n
  choose t ht using fun i => hl i n
  have e : s n - l = (2:(ℤ_[2]))^n • t := funext ht
  refine ⟨t |> f |> (· + z n),?_⟩
  calc
    _ = f (s n - l) + (2:(ℤ_[2]))^n • z n := by rw [smul_add,e,map_smul]
    _ = x - f l := by rw [map_sub,sub_add_eq_add_sub,← hx n]

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFG
section
section
open scoped Padic
open Submodule Module
namespace AstraUCT
noncomputable section


variable (M : Type 1) [AddCommGroup M] [Module (ℤ_[2]) M]
set_option maxHeartbeats 1500000 in
theorem finite_first {A : Type 1} [AddCommGroup A] [Finite A] (π : M →+ A)
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y : M, (2:(ℤ_[2]))^n • y = x) → x = 0)
    (ker : ∀ x : M, π x = 0 → ∃ y : M, (2:ℕ) • y = x) : Module.Finite (ℤ_[2]) M := by
  classical
  let ι := Set.range π
  letI : Fintype ι := Fintype.ofFinite _
  choose a ha using fun i : ι => i.property
  let f := (Finsupp.linearCombination (ℤ_[2]) a).comp
    (Finsupp.linearEquivFunOnFinite (ℤ_[2]) (ℤ_[2]) ι).symm.toLinearMap
  apply Module.Finite.of_surjective f
  apply approx M f sep
  intro x
  let i : ι := ⟨π x,x,rfl⟩
  obtain ⟨y,hy⟩ := ker (x - a i) (by rw [map_sub,ha,sub_eq_zero])
  refine ⟨Finsupp.linearEquivFunOnFinite (ℤ_[2]) (ℤ_[2]) ι (Finsupp.single i 1),y,?_⟩
  change x = Finsupp.linearCombination (ℤ_[2]) a ((Finsupp.linearEquivFunOnFinite (ℤ_[2]) (ℤ_[2]) ι).symm
    ((Finsupp.linearEquivFunOnFinite (ℤ_[2]) (ℤ_[2]) ι) (Finsupp.single i 1))) + (2:(ℤ_[2])) • y
  rw [LinearEquiv.symm_apply_apply,Finsupp.linearCombination_single,one_smul]
  rw [← Nat.cast_smul_eq_nsmul (ℤ_[2]),Nat.cast_ofNat] at hy
  rw [hy,add_sub_cancel]

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMLTower
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

set_option maxHeartbeats 1200000 in
structure Tower where
  H : ℕ → Type 1
  [ab : ∀ n, AddCommGroup (H n)]
  [fin : ∀ n, Finite (H n)]
  M : Type 1
  [abM : AddCommGroup M]
  [mo : Module ℤ_[2] M]
  π : ∀ n, M →+ H n
  p : ∀ n, H (n+1) →+ H n
  comp : ∀ n x, p n (π (n+1) x) = π n x
  kill : ∀ n (x : H n), (2^n:ℕ) • x = 0
  ext : ∀ x y, (∀ n, π n x = π n y) → x = y
  lift : ∀ x : (∀ n, H n), (∀ n, p n (x (n+1)) = x n) → ∃ z, ∀ n, π n z = x n
instance (tg : Tower) (ng : ℕ) : AddCommGroup (tg.H ng) := tg.ab ng
instance (tg : Tower) (ng : ℕ) : Finite (tg.H ng) := tg.fin ng
instance (tg : Tower) : AddCommGroup tg.M := tg.abM
instance (tg : Tower) : Module ℤ_[2] tg.M := tg.mo
namespace Tower
variable (A : Tower)
set_option maxHeartbeats 1200000 in
theorem separated (x : A.M) (h : ∀ n : ℕ, ∃ y : A.M, (2:ℤ_[2])^n • y = x) : x = 0 := by
  apply A.ext
  intro n
  obtain ⟨y,hy⟩ := h n
  rw [← hy,← Nat.cast_ofNat (R := ℤ_[2]) (n := 2),← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul,map_nsmul,map_zero,A.kill]
set_option maxHeartbeats 1200000 in
def assemble {B : Type 1} [AddCommGroup B] (δ : ∀ n, B →+ A.H n)
    (c : ∀ n x, A.p n (δ (n+1) x) = δ n x) : B →+ A.M where
  toFun x := (A.lift (fun n => δ n x) (fun n => c n x)).choose
  map_zero' := A.ext _ _ (fun n => by
    rw [(A.lift (fun j => δ j 0) (fun j => c j 0)).choose_spec n,map_zero,map_zero])
  map_add' x y := A.ext _ _ (fun n => by
    rw [(A.lift (fun j => δ j (x+y)) (fun j => c j (x+y))).choose_spec n,map_add,map_add,
      (A.lift (fun j => δ j x) (fun j => c j x)).choose_spec n,
      (A.lift (fun j => δ j y) (fun j => c j y)).choose_spec n])
set_option maxHeartbeats 1200000 in
theorem assemble_spec {B : Type 1} [AddCommGroup B] (δ : ∀ n, B →+ A.H n)
    (c : ∀ n x, A.p n (δ (n+1) x) = δ n x) (x : B) (n : ℕ) :
    A.π n (A.assemble δ c x) = δ n x :=
  (A.lift (fun j => δ j x) (fun j => c j x)).choose_spec n
end Tower

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSlice
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

set_option maxHeartbeats 1600000 in
structure Slice (A : Tower) (m : ℕ) where
  i : ∀ n, A.H n →+ A.H (m+n)
  r : ∀ n, A.H (m+n) →+ A.H m
  p : ∀ n, A.H (m+n) →+ A.H n
  ci : ∀ n x, A.p (m+n) (i (n+1) x) = i n (A.p n x)
  cr : ∀ n x, r n (A.p (m+n) x) = r (n+1) x
  cp : ∀ n x, A.p n (p (n+1) x) = p n (A.p (m+n) x)
  rp : ∀ n x, r n (A.π (m+n) x) = A.π m x
  pp : ∀ n x, p n (A.π (m+n) x) = A.π n x
  diag : r m = p m
  pi : ∀ n x, p n (i n x) = (2^m:ℕ) • x
  ip : ∀ n x, i n (p n x) = (2^m:ℕ) • x
  exact : ∀ n, Function.Exact (i n) (r n)
variable {A B : Tower} {m : ℕ}
set_option maxHeartbeats 1600000 in
theorem coherent {X : ℕ → Type 1} [∀ n, Finite (X n)]
    (p : ∀ n, X (n+1) → X n) (P : ∀ n, X n → Prop)
    (e : ∀ n, ∃ x, P n x) (c : ∀ n x, P (n+1) x → P n (p n x)) :
    ∃ y : ∀ n, X n, (∀ n, p n (y (n+1)) = y n) ∧ ∀ n, P n (y n) := by
  let Y (n : ℕ) := {x : X n // P n x}
  have : ∀ n, Nonempty (Y n) := fun n => ⟨⟨(e n).choose,(e n).choose_spec⟩⟩
  let t : ∀ n, Y (n+1) → Y n := fun n x => ⟨p n x.val,c n x.val x.property⟩
  obtain ⟨y,hy⟩ := chooseSeq t
  exact ⟨fun n => (y n).val,fun n => congrArg Subtype.val (hy n),fun n => (y n).property⟩
set_option maxHeartbeats 1600000 in
theorem Slice.kernel (s : Slice A m) (x : A.M) :
    A.π m x = 0 ↔ ∃ y : A.M, (2^m:ℕ) • y = x := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := coherent (X := A.H) (fun n => A.p n)
      (fun n z => s.i n z = A.π (m+n) x)
      (fun n => (s.exact n _).mp ((s.rp n x).trans h))
      (fun n z hz => by rw [← s.ci,hz];exact A.comp (m+n) x)
    obtain ⟨z,hz⟩ := A.lift y hy
    refine ⟨z,A.ext _ _ ?_⟩
    intro n
    rw [map_nsmul,hz,← s.pi,e,s.pp]
  · rintro ⟨y,rfl⟩; rw [map_nsmul,A.kill]
set_option maxHeartbeats 1600000 in
theorem Slice.fg (s : Slice A 1) : Module.Finite ℤ_[2] A.M := by
  apply finite_first A.M (A.π 1) A.separated
  intro x h
  simpa using (s.kernel x).mp h

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPair
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

set_option maxHeartbeats 1600000 in
structure Pair (A B : Tower) (m : ℕ) where
  a : Slice A m
  b : Slice B m
  δ : ∀ n, A.H m →+ B.H n
  c : ∀ n x, B.p n (δ (n+1) x) = δ n x
  left : ∀ n, Function.Exact (a.r n) (δ n)
  right : ∀ n, Function.Exact (δ n) (b.i n)
variable {A B : Tower} {m : ℕ}
set_option maxHeartbeats 1600000 in
theorem Pair.middle (s : Pair A B m) :
    Function.Exact (A.π m) (B.assemble s.δ s.c) := by
  intro x
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := coherent (X := fun n => A.H (m+n)) (fun n => A.p (m+n))
      (fun n z => s.a.r n z = x)
      (fun n => (s.left n x).mp (by rw [← B.assemble_spec s.δ s.c,h,map_zero]))
      (fun n z hz => (s.a.cr n z).trans hz)
    obtain ⟨z,hz⟩ := A.lift (fun n => s.a.p n (y n))
      (fun n => by rw [s.a.cp,hy])
    exact ⟨z,(hz m).trans (by rw [← s.a.diag,e])⟩
  · rintro ⟨y,rfl⟩
    apply B.ext
    intro n
    rw [B.assemble_spec,map_zero]
    exact (s.left n _).mpr ⟨_,s.a.rp n y⟩
set_option maxHeartbeats 1600000 in
theorem Pair.last (s : Pair A B m) (x : B.M) :
    (2^m:ℕ) • x = 0 ↔ ∃ y, B.assemble s.δ s.c y = x := by
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := coherent (X := fun _ => A.H m) (fun _ => id)
      (fun n z => s.δ n z = B.π n x)
      (fun n => (s.right n _).mp (by rw [← s.b.pp n, s.b.ip,← map_nsmul,h,map_zero]))
      (fun n y hy => by change s.δ n y = _; rw [← s.c,hy,B.comp])
    have hconst (n : ℕ) : z n = z 0 := by
      induction n with
      | zero => rfl
      | succ n ih => exact (hz n).trans ih
    refine ⟨z 0,B.ext _ _ ?_⟩
    intro n
    rw [B.assemble_spec,← hconst n,e]
  · rintro ⟨y,rfl⟩
    apply B.ext
    intro n
    rw [map_nsmul,B.assemble_spec,map_zero,← s.b.pi]
    have h := (s.right n (s.δ n y)).mpr ⟨y,rfl⟩
    rw [h,map_zero]
set_option maxHeartbeats 1600000 in
theorem fromPairs (s : ∀ m, 0 < m → Pair A B m) :
    Nonempty (UCT A.H (Module.finrank ℤ_[2] A.M)) := by
  have := (s 1 (by decide)).a.fg
  have := (s 1 (by decide)).b.fg
  apply fromBockstein A.M B.M A.H
  intro m hm
  let w := s m hm
  exact ⟨A.π m,B.assemble w.δ w.c,w.a.kernel,w.middle,w.last⟩

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLim
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

variable (H : ℕ → Type 1) [∀ n, AddCommGroup (H n)] [∀ n, Finite (H n)]
    (p : ∀ n, H (n+1) →+ H n) (kill : ∀ n (x : H n), (2^n:ℕ) • x = 0)
set_option maxHeartbeats 1200000 in
def limTower : Tower := by
  letI z (n : ℕ) : Module (ZMod (2^n)) (H n) := AddCommGroup.zmodModule (kill n)
  letI a (n : ℕ) : Module ℤ_[2] (H n) := Module.compHom _ (PadicInt.toZModPow n)
  have hp (n : ℕ) (r : ℤ_[2]) (x : H (n+1)) : p n (r • x) = r • p n x := by
    let u := PadicInt.toZModPow (n+1) r
    change p n (u • x) = (PadicInt.toZModPow n r) • p n x
    have hr : PadicInt.toZModPow n r = (u.val : ZMod (2^n)) := by
      rw [← PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n),RingHom.comp_apply]
      exact (congrArg (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2^n)))
        (ZMod.natCast_zmod_val u).symm).trans (map_natCast _ _)
    rw [hr, Nat.cast_smul_eq_nsmul,← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod (2^(n+1))),
      ZMod.natCast_zmod_val]
  let M : Submodule ℤ_[2] (∀ n, H n) :=
    { carrier := {x | ∀ n, p n (x (n+1)) = x n}
      zero_mem' := fun n => map_zero _
      , add_mem' := fun {x y} hx hy n => (map_add (p n) _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
      smul_mem' := fun r x hx n => (hp n r _).trans (congrArg (r • ·) (hx n)) }
  exact {
    H := H
    M := M
    π := fun n => { toFun := fun x => x.val n, map_add' := fun _ _ => rfl, map_zero' := rfl }
    p := p
    comp := fun n x => x.property n
    kill := kill
    ext := fun x y h => Subtype.ext (funext h)
    lift := fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩ }

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraModLaws
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraMod
noncomputable section

set_option maxHeartbeats 350000 in
theorem pp (a b c : ℕ) (u : a ≤ b) (v : b ≤ c) :
    p b c v ≫ p a b u = p a c (u.trans v) := by
  apply ext; intro x; rw [ModuleCat.comp_apply,p_num,p_num,p_num]
set_option maxHeartbeats 350000 in
theorem ci (m n : ℕ) : i m (n+1) ≫ p (m+n) (m+(n+1)) (by omega) =
    p n (n+1) (by omega) ≫ i m n := by
  apply ext; intro x; rw [ModuleCat.comp_apply,ModuleCat.comp_apply,i_num,p_num,p_num,i_num]
set_option maxHeartbeats 350000 in
theorem pi (m n : ℕ) : i m n ≫ p n (m+n) (by omega) = (2^m:ℕ) • 𝟙 (C n) := by
  apply ext; intro x; rw [ModuleCat.comp_apply,i_num,p_num]
  change _ = (2^m:ℕ) • num n x
  rw [smulnum]
set_option maxHeartbeats 350000 in
theorem ip (m n : ℕ) : p n (m+n) (by omega) ≫ i m n = (2^m:ℕ) • 𝟙 (C (m+n)) := by
  apply ext; intro x; rw [ModuleCat.comp_apply,p_num,i_num]
  change _ = (2^m:ℕ) • num (m+n) x
  rw [smulnum]
set_option maxHeartbeats 350000 in
theorem kill (n : ℕ) : (2^n:ℕ) • 𝟙 (C n) = 0 := by
  apply ext; intro x
  change (2^n:ℕ) • num n x = 0
  rw [smulnum,num_zero]
  exact dvd_mul_right _ _
set_option maxHeartbeats 350000 in
def sMap (m n : ℕ) : S m (n+1) ⟶ S m n :=
  ShortComplex.homMk (p n (n+1) (by omega)) (p (m+n) (m+(n+1)) (by omega)) (𝟙 (C m))
    (ci m n).symm ((pp m (m+n) (m+(n+1)) (by omega) (by omega)).trans (Category.comp_id _).symm)

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMap
section
section
open CategoryTheory CategoryTheory.Limits AstraUCT
namespace AstraMod
noncomputable section

variable (F : ModuleCat.{1} I ⥤ ModuleCat.{1} I) [F.Additive]
    [fin : ∀ n, Finite (F.obj (C n))]
set_option maxHeartbeats 1400000 in
theorem annih (n : ℕ) (x : F.obj (C n)) : (2^n:ℕ) • x = 0 := by
  have h := congrArg F.map (kill n)
  rw [F.map_nsmul, F.map_id,F.map_zero] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
set_option maxHeartbeats 1400000 in
def T : Tower := limTower (fun n => F.obj (C n))
  (fun n => (F.map (p n (n+1) (by omega))).hom.toAddMonoidHom) (annih F)
set_option maxHeartbeats 1400000 in
lemma proj (n t : ℕ) (h : n ≤ t) (x : (T F).M) :
    F.map (p n t h) ((T F).π t x) = (T F).π n x := by
  induction t,h using Nat.le_induction with
  | base =>
    have e : p n n le_rfl = 𝟙 _ := by apply ext; intro y; rw [p_num]; rfl
    rw [e,F.map_id]; rfl
  | succ t ht ih =>
    rw [← pp n t (t+1) ht (by omega),F.map_comp]
    have e : F.map (p t (t+1) (by omega)) ((T F).π (t+1) x) = (T F).π t x := (T F).comp t x
    exact (congrArg (fun y : F.obj (C t) => F.map (p n t ht) y) e).trans ih
set_option maxHeartbeats 1400000 in
def sl (m : ℕ) (ex : ∀ n, Function.Exact (F.map (i m n)) (F.map (p m (m+n) (by omega)))) :
    Slice (T F) m where
  i n := (F.map (i m n)).hom.toAddMonoidHom
  r n := (F.map (p m (m+n) (by omega))).hom.toAddMonoidHom
  p n := (F.map (p n (m+n) (by omega))).hom.toAddMonoidHom
  ci n x := by
    have h := congrArg F.map (ci m n)
    rw [F.map_comp,F.map_comp] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  cr n x := by
    have h := congrArg F.map (pp m (m+n) (m+n+1) (by omega) (by omega))
    rw [F.map_comp] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  cp n x := by
    have h := congrArg F.map ((pp n (n+1) (m+n+1) (by omega) (by omega)).trans
      (pp n (m+n) (m+n+1) (by omega) (by omega)).symm)
    rw [F.map_comp,F.map_comp] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  rp n := proj F m (m+n) (by omega)
  pp n := proj F n (m+n) (by omega)
  diag := rfl
  pi n x := by
    have h := congrArg F.map (pi m n)
    rw [F.map_comp,F.map_nsmul,F.map_id] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  ip n x := by
    have h := congrArg F.map (ip m n)
    rw [F.map_comp,F.map_nsmul,F.map_id] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  exact := ex

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLES
section
section
open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped CategoryTheory.Functor
namespace AstraMod
noncomputable section

set_option maxHeartbeats 1600000 in
abbrev Cat := ModuleCat.{1} I
variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (U : Cat ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated]
  (G : B ⥤ Cat) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (q : ℤ)
open DerivedCategory
set_option maxHeartbeats 1600000 in
abbrev coho := U ⋙ singleFunctor A 0 ⋙ R ⋙ homologyFunctor B q ⋙ G
set_option maxHeartbeats 1600000 in
def tri (m n : ℕ) := R.mapTriangle.obj ((ses m n).map_of_exact U).singleTriangle
set_option maxHeartbeats 1600000 in
theorem dist (m n : ℕ) : tri U R m n ∈ distTriang _ :=
  R.map_distinguished _ ((ses m n).map_of_exact U).singleTriangle_distinguished
set_option maxHeartbeats 1600000 in
def delta (m n : ℕ) : (coho U R G q).obj (C m) ⟶ (coho U R G (q+1)).obj (C n) :=
  G.map (HomologySequence.δ (tri U R m n) q (q+1) rfl)
set_option maxHeartbeats 1600000 in
theorem e₂ (m n : ℕ) : Function.Exact ((coho U R G q).map (i m n))
    ((coho U R G q).map (p m (m+n) (by omega))) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((HomologySequence.exact₂ _ (dist U R m n) q).map G)
set_option maxHeartbeats 1600000 in
theorem e₃ (m n : ℕ) : Function.Exact ((coho U R G q).map (p m (m+n) (by omega)))
    (delta U R G q m n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((HomologySequence.exact₃ _ (dist U R m n) q (q+1) rfl).map G)
set_option maxHeartbeats 1600000 in
theorem e₁ (m n : ℕ) : Function.Exact (delta U R G q m n)
    ((coho U R G (q+1)).map (i m n)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((HomologySequence.exact₁ _ (dist U R m n) q (q+1) rfl).map G)
set_option maxHeartbeats 1600000 in
theorem compat (m n : ℕ) : delta U R G q m (n+1) ≫
    (coho U R G (q+1)).map (p n (n+1) (by omega)) = delta U R G q m n := by
  let w : tri U R m (n+1) ⟶ tri U R m n :=
    R.mapTriangle.map (ShortComplex.ShortExact.singleTriangle.map
      ((ses m (n+1)).map_of_exact U) ((ses m n).map_of_exact U) (U.mapShortComplex.map (sMap m n)))
  have h := (homologyFunctor B 0).homologySequenceδ_naturality w q (q+1) rfl
  have z := congrArg G.map h
  rw [G.map_comp,G.map_comp] at z
  have u : (coho U R G q).map (𝟙 (C m)) ≫ delta U R G q m n =
      delta U R G q m (n+1) ≫ (coho U R G (q+1)).map (p n (n+1) (by omega)) := z
  rw [(coho U R G q).map_id,Category.id_comp] at u
  exact u.symm

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSystem
section
section
open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped CategoryTheory.Functor
namespace AstraMod
noncomputable section

open AstraUCT
variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (U : Cat ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated]
  (G : B ⥤ Cat) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (q : ℤ)
open DerivedCategory
variable [∀ n, Finite ((coho U R G q).obj (C n))]
    [∀ n, Finite ((coho U R G (q+1)).obj (C n))]
set_option maxHeartbeats 1600000 in
def pairs (m : ℕ) : Pair (T (coho U R G q)) (T (coho U R G (q+1))) m where
  a := sl _ m (e₂ U R G q m)
  b := sl _ m (e₂ U R G (q+1) m)
  δ n := (delta U R G q m n).hom.toAddMonoidHom
  c n x := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (compat U R G q m n)) x
  left := e₃ U R G q m
  right := e₁ U R G q m
set_option maxHeartbeats 1600000 in
theorem finrankUCT :
    Nonempty (UCT (T (coho U R G q)).H
      (Module.finrank (PadicInt 2) (T (coho U R G q)).M)) :=
  fromPairs (fun m _ => pairs U R G q m)

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
section
section
open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor
namespace AstraMod
noncomputable section
theorem finite_mid {X Y Z : AstraMod.Cat} [Finite X] [Finite Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Function.Exact f g) : Finite Y := by
  classical
  choose t ht using fun z : Set.range g => z.property
  apply Finite.of_surjective (fun a : X × Set.range g => f a.1 + t a.2)
  intro y
  let z : Set.range g := ⟨g y,y,rfl⟩
  obtain ⟨x,hx⟩ := (h (y - t z)).mp (by rw [map_sub,ht,sub_eq_zero])
  exact ⟨(x,z),by change f x + t z = y;rw [hx,sub_add_cancel]⟩
variable (F : AstraMod.Cat ⥤ AstraMod.Cat) [F.Additive]
theorem finite_layers (h : Finite (F.obj (C 1)))
    (ex : ∀ n, Function.Exact (F.map (i 1 n)) (F.map (p 1 (1+n) (by omega)))) :
    ∀ n, Finite (F.obj (C n)) := by
  intro n
  induction n with
  | zero =>
    have z : ∀ x : F.obj (C 0), x = 0 := by
      intro x
      have z := congrArg F.map (kill 0)
      rw [pow_zero,one_smul,F.map_id,F.map_zero] at z
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom z) x
    have : Subsingleton (F.obj (C 0)) := ⟨fun x y => (z x).trans (z y).symm⟩
    infer_instance
  | succ n ih =>
    rw [Nat.add_comm]
    exact finite_mid _ _ (ex n)

end
end AstraMod

end
end
