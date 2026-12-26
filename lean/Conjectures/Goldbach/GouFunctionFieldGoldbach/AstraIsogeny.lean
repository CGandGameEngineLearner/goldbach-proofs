import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.GroupTheory.OrderOfElement
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRational
section
section
open scoped Padic TensorProduct nonZeroDivisors
namespace AstraUCT
theorem rational (M : Type 1) [AddCommGroup M] [Module ℤ_[2] M] :
    Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] M) = Module.finrank ℤ_[2] M := by
  rw [IsFractionRing.finrank_right_eq ℤ_[2] ℚ_[2] _]
  exact IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ_[2])
    (TensorProduct.mk ℤ_[2] ℚ_[2] M 1) le_rfl

end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraModBound
section
section
open scoped Padic
namespace AstraUCT
noncomputable section
theorem exactBound {M N P : Type 1} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Finite M] [Finite N] [Finite P] (f : M →+ N) (g : N →+ P)
    (h : Function.Exact f g) : Nat.card N ≤ Nat.card M * Nat.card P := by
  classical
  choose u hu using fun y : Set.range g => y.property
  let a := fun w : M × Set.range g => f w.1 + u w.2
  have ha : Function.Surjective a := by
    intro x
    let z : Set.range g := ⟨g x,x,rfl⟩
    obtain ⟨b,hb⟩ := (h (x - u z)).mp (by rw [map_sub,hu,sub_eq_zero])
    exact ⟨(b,z), by change f b + u z = x; rw [hb,sub_add_cancel]⟩
  apply (Nat.card_le_card_of_surjective _ ha).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem rank_bound {A B : Tower} (s : ∀ m, 0 < m → Pair A B m) :
    2 ^ Module.finrank ℤ_[2] A.M ≤ Nat.card (A.H 1) := by
  obtain ⟨u⟩ := fromPairs s
  obtain ⟨hp,h⟩ := ratio u u.b le_rfl
  have h₀ := exactBound _ _ ((s 1 (by decide)).a.exact u.b)
  rw [Nat.add_comm 1 u.b,h] at h₀
  exact Nat.le_of_mul_le_mul_left h₀ hp

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKillByTwo
section
section
namespace AstraUCT
noncomputable section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
theorem killByTwo (e : A →+ B) (t : B →+ A) (d : B →+ B)
    (he : ∀ x, t (e x) = (2:ℕ) • x) (hd : ∀ x, d (e x) = 0)
    (hc : Nat.card A = Nat.card B) (hk : Nat.card {x:A // (2:ℕ) • x = 0} ≤ 2) :
    ∀ x, (2:ℕ) • d x = 0 := by
  have h₀ : Nat.card e.ker ≤ 2 := by
    refine le_trans (Nat.card_le_card_of_injective (fun x : e.ker =>
      (⟨x.val, (he x.val).symm.trans (by rw [show e x.val = 0 from x.property,map_zero])⟩ :
        {x : A // (2 : ℕ) • x = 0})) ?_) hk
    exact fun x y h => Subtype.ext (congrArg (fun z : {x:A // (2:ℕ) • x=0} => z.val) h)
  have h₁ : Nat.card (B ⧸ e.range) = Nat.card e.ker := by
    rw [e.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange e).toEquiv,
      e.range.card_eq_card_quotient_mul_card_addSubgroup,mul_comm] at hc
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hc).symm
  have h₂ : Nat.card (B ⧸ e.range) ∣ 2 := by
    rw [h₁]
    have hpos : 0 < Nat.card e.ker := Nat.card_pos
    rcases (by omega : Nat.card e.ker = 1 ∨ Nat.card e.ker = 2) with z|z
    · rw [z]; exact one_dvd _
    · rw [z]
  intro x
  have hmem : (2:ℕ) • x ∈ e.range := by
    rw [←QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_nsmul]
    obtain ⟨r,hr⟩ := h₂
    rw [hr,mul_comm,mul_smul,card_nsmul_eq_zero',smul_zero]
  obtain ⟨a,ha⟩ := hmem
  rw [←map_nsmul,←ha,hd]

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKillMap
section
section
open CategoryTheory
namespace AstraOdd
noncomputable section
theorem killMap {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (e : X ⟶ Y) (t : Y ⟶ X) (d : Y ⟶ Y)
    (he : e ≫ t = (2:ℕ) • 𝟙 _) (hd : e ≫ d = 0)
    {Λ : Type 1} [CommRing Λ] (F : C ⥤ ModuleCat.{1} Λ) [F.Additive]
    (hi : Nonempty (F.obj X ≅ F.obj Y))
    (h : Finite (F.obj X) ∧ Nat.card {x : F.obj X // (2:ℕ) • x = 0} ≤ 2) :
    (2:ℕ) • F.map d = 0 := by
  obtain ⟨i⟩ := hi
  let u := i.toLinearEquiv.toEquiv
  have := h.1
  have : Finite (F.obj Y) := Finite.of_injective _ u.symm.injective
  have a : F.map e ≫ F.map t = (2:ℕ) • 𝟙 _ := by rw [← F.map_comp,he,Functor.map_nsmul,F.map_id]
  have b : F.map e ≫ F.map d = 0 := by rw [← F.map_comp,hd,F.map_zero]
  have z := AstraUCT.killByTwo (F.map e).hom.toAddMonoidHom (F.map t).hom.toAddMonoidHom
    (F.map d).hom.toAddMonoidHom
    (fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom a) x)
    (fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom b) x)
    (Nat.card_congr u) h.2
  apply ModuleCat.hom_ext
  exact LinearMap.ext z

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIsogeny
section
section
open scoped Padic
namespace AstraUCT
noncomputable section

variable {H J : ℕ → Type 1} [∀ m, AddCommGroup (H m)] [∀ m, AddCommGroup (J m)]
    [∀ m, Finite (J m)] {r s : ℕ}

set_option maxHeartbeats 1300000 in
theorem lowerBound (h : UCT H r) (m t : ℕ) (hm : h.b ≤ m+t)
    (e : H (m+t) →+ J (m+t)) (d : J (m+t) →+ H (m+t))
    (he : ∀ x, d (e x) = (2^t:ℕ) • x) :
    (2^m)^r ≤ Nat.card (J (m+t)) := by
  obtain ⟨f,_,hf,_,_⟩ := h.exact (m+t) hm
  choose v hv using fun z : ZMod (2^m) => ZMod.ringHom_surjective
    (PadicInt.toZModPow m : ℤ_[2] →+* ZMod (2^m)) z
  let x := fun z : Fin r → ZMod (2^m) => ((fun i => v (z i)), (0 : h.T))
  have hx' (z : Fin r → ZMod (2^m)) (i : Fin r) :
      PadicInt.toZModPow m ((x z).1 i) = z i := hv (z i)
  let u := fun z => e (f (x z))
  have hu : Function.Injective u := by
    intro z w hw
    have hz : f ((2^t:ℕ) • (x z - x w)) = 0 := by
      rw [map_nsmul, ← he, map_sub, map_sub, show e (f (x z)) = e (f (x w)) from hw,
        sub_self, map_zero]
    obtain ⟨y,hy⟩ := (hf _).mp hz
    funext i
    have hc : (2^(m+t):ℕ) • y.1 i = (2^t:ℕ) • ((x z).1 i - (x w).1 i) :=
      congrFun (congrArg Prod.fst hy) i
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      Nat.add_comm m t, pow_add, mul_assoc] at hc
    have hc' := mul_left_cancel₀ (pow_ne_zero t (by exact_mod_cast (by decide : (2:ℕ) ≠ 0)) : (2:ℤ_[2])^t ≠ 0) hc
    rw [←hx' z i,←hx' w i, ←sub_eq_zero,←map_sub,←hc',map_mul,map_pow,map_ofNat]
    have a : (2:ZMod (2^m))^m = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod (2^m)) (2^m)
    rw [a,zero_mul]
  have h₀ := Nat.card_le_card_of_injective u hu
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at h₀
  exact h₀

set_option maxHeartbeats 1300000 in
lemma twoPowBound (a : ℕ) : a < 2^a := by
  induction a with
  | zero => decide
  | succ a h => rw [pow_succ];omega

set_option maxHeartbeats 1300000 in
theorem rank_le (h : UCT H r) (j : UCT J s) (t : ℕ)
    (e : ∀ m, 0 < m → ∃ (α : H m →+ J m) (β : J m →+ H m),
      ∀ x, β (α x) = (2^t:ℕ) • x) : r ≤ s := by
  by_contra! hlt
  let c := Nat.card j.U * (2^t)^s * Nat.card j.T
  let m := c + h.b + j.b + 1
  obtain ⟨α,β,hα⟩ := e (m+t) (by unfold m; omega)
  have ha := lowerBound (J := J) h m t (by unfold m; omega) α β hα
  have hj : j.b ≤ m+t := by unfold m; omega
  obtain ⟨f,g,hf,hg,he⟩ := j.exact _ hj
  have hb : Nat.card (J (m+t)) = (2^m)^s * c := by
    rw [size s (m+t) j.T j.U _ (j.kill _ hj) f g hf hg he,pow_add,mul_pow]
    unfold c
    ac_rfl
  have hc : c < 2^m := lt_of_le_of_lt (by unfold m;omega : c ≤ m) (twoPowBound m)
  have h₁ : (2^m)^s * c < (2^m)^(s+1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hc (by positivity)
  have h₂ := Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^m) hlt
  exact (Nat.not_le_of_gt (h₁.trans_le h₂)) (ha.trans_eq hb)


end
end AstraUCT

end
end
