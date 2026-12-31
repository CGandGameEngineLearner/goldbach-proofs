
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.PrimitiveLefschetz
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.TensorFiltration
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.ChebotarevDensity
import Mathlib.GroupTheory.Perm.Fin


/-! Regressions over the rationals. A Jordan string is tested at every
weight, including nonvanishing in the quotient. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Regression
open Module LinearMap Artin
open scoped TensorProduct

abbrev Block (n : ℕ) := Fin n → ℚ

def J (n : ℕ) : Module.End ℚ (Block n) where
  toFun x i := if h : i.val+1 < n then x ⟨i.val+1,h⟩ else 0
  map_add' x y := by ext i; simp; split <;> simp
  map_smul' c x := by ext i; simp

theorem shift (n a : ℕ) (x : Block n) (i : Fin n) :
    (J n ^ a) x i = if h : i.val+a < n then x ⟨i.val+a,h⟩ else 0 := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (if h : i.val+1 < n then (J n ^ a) x ⟨i.val+1,h⟩ else 0) = _
    split
    · rw [ih]
      simp only [show i.val+1+a = i.val+(a+1) by omega]
    rw [dite_eq_right (by omega)]

theorem nil (n : ℕ) : J n ^ n = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [shift,dite_eq_right (by omega)]
  rfl

theorem survives (r : ℕ) : (J (r+1) ^ r) (fun _ => 1) ≠ 0 := by
  intro he
  have hh := congrFun he ⟨0,by omega⟩
  simp [shift] at hh

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {N : Module.End ℚ V}
  {x : V} {r : ℕ}

theorem string (hn : N ^ (r+1) = 0) (hx : (N ^ r) x ≠ 0) (j : ℕ) (hj : j ≤ r) :
    (N ^ j) x ∈ M N (r-2*(j : ℤ)) ∧ (N ^ j) x ∉ M N (r-2*(j : ℤ)-1) ∧
      summand N (r-2*(j : ℤ)) j ≠ ⊥ := by
  have h : (N ^ (r+1)) x = 0 := by rw [hn]; rfl
  have ht := kernel h
  have low := lower (a := j) rfl ht
  have hnz : (N ^ j) x ∉ M N (r-2*(j : ℤ)-1) := by
    intro he
    have hh := lower (a := r-j) (l := -(r : ℤ)-1) (by omega) he
    rw [← iter, Nat.sub_add_cancel hj, bottom hn] at hh
    exact hx hh
  refine ⟨low,hnz, (Submodule.ne_bot_iff _).mpr ⟨cls _ low,?_,fun he => hnz (cls_zero.mp he)⟩⟩
  rw [summand_eq (r := r) rfl]
  exact ⟨cls x ht, prim_iff.mpr (by rw [h]; exact Submodule.zero_mem _), rfl⟩

def Check (N : Module.End ℚ V) (r : ℕ) :=
  Deligne N r (M N) ∧ (∀ k, DirectSum.IsInternal (summand N k)) ∧
    ∀ j ≤ r, summand N (r - 2*(j : ℤ)) j ≠ ⊥

theorem checkString (hn : N ^ (r+1) = 0) (hx : (N ^ r) x ≠ 0) : Check N r :=
  ⟨canonical hn,primitiveDecomposition hn,fun j hj => (string hn hx j hj).2.2⟩

theorem three : Check (J 3) 2 := checkString (nil 3) (survives 2)
theorem four : Check (J 4) 3 := checkString (nil 4) (survives 3)

def mixed : Module.End ℚ (Block 2 × Block 3) := (J 2).prodMap (J 3)

theorem mixed_nil : mixed ^ 3 = 0 := by
  have e (a : ℕ) (x : Block 2 × Block 3) :
      (mixed ^ a) x = ((J 2 ^ a) x.1,(J 3 ^ a) x.2) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', pow_succ' (J 2), pow_succ' (J 3), mul_apply_eq_comp, ih]
      rfl
  apply LinearMap.ext
  intro x
  simp [e, nil 3, pow_eq_zero_of_le (by decide : 2 ≤ 3) (nil 2)]

theorem twoPlusThree : Deligne mixed 2 (M mixed) ∧
    (∀ k, M mixed k = (M (J 2) k).prod (M (J 3) k)) ∧
    (∀ k, DirectSum.IsInternal (summand mixed k)) ∧
    primitive mixed 1 ≠ ⊥ ∧ primitive mixed 2 ≠ ⊥ := by
  refine ⟨canonical mixed_nil, directSum _ _, primitiveDecomposition mixed_nil, ?_, ?_⟩
  · let x : Block 2 × Block 3 := (fun _ => 1,0)
    have hk : (mixed ^ (1+1)) x = 0 := by
      rw [pow_two,mul_apply_eq_comp]
      change ((J 2) ((J 2) (fun _ => 1)),  (J 3) ((J 3) 0)) = _
      rw [← mul_apply_eq_comp, ← pow_two, nil, map_zero, map_zero]
      rfl
    refine (Submodule.ne_bot_iff _).mpr ⟨cls x (kernel hk),
      prim_iff.mpr (by rw [hk]; exact Submodule.zero_mem _), ?_⟩
    intro he
    have h := cls_zero.mp he
    rw [mixed,directSum] at h
    exact (string (nil 2) (survives 1) 0 (by decide)).2.1 (by simpa using h.1)
  · let x : Block 2 × Block 3 := (0,fun _ => 1)
    have hk : (mixed ^ (2+1)) x = 0 := by rw [mixed_nil]; rfl
    refine (Submodule.ne_bot_iff _).mpr ⟨cls x (kernel hk),
      prim_iff.mpr (by rw [hk]; exact Submodule.zero_mem _), ?_⟩
    intro he
    have h := cls_zero.mp he
    rw [mixed,directSum] at h
    exact (string (nil 3) (survives 2) 0 (by decide)).2.1 (by simpa using h.2)

def tensor := tensorN (J 2) (J 3)

theorem tensor_cube :
    (tensor ^ 3) ((fun _ => 1) ⊗ₜ[ℚ] (fun _ => 1)) ≠ 0 := by
  intro he
  let f : Dual ℚ (Block 2) := LinearMap.proj 0
  have h := congrArg (fun z : Block 2 ⊗[ℚ] Block 3 => contract f z (0 : Fin 3)) he
  norm_num [tensor,pow_succ',mul_apply_eq_comp,tensor_apply,contract_apply,J,f] at h

theorem twoTensorThree : Check tensor 3 ∧
    ∀ k, M tensor k = convolution (J 2) (J 3) k :=
  ⟨checkString (tensor_nil (m := 1) (n := 2) (nil 2) (nil 3)) tensor_cube,
    tensorCompatibility (m := 1) (n := 2) (nil 2) (nil 3)⟩

abbrev S3 := Equiv.Perm (Fin 3)

theorem thresholds :
    threshold 5 (Fintype.card S3) 1 0 = 6 ∧
    threshold 5 (Fintype.card S3) 1 (6*4) = 8 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

theorem s3 {I P : Type*} [Fintype I] [DecidableEq I] {T : Table S3 I}
    {X : Places S3 P} {A : Euler T X} {d : ℕ} {D : Constants S3 d}
    (H : Weil A D 5 1 (6*4)) (c : I) (n : ℕ) (hc : D.compatible T c n)
    (hn : 8 ≤ n) : 1 ≤ X.piC T c n := H.positive c hc (thresholds.2.trans_le hn)

end LanglandsGaloisGeo.WeightsChebotarev.Regression
