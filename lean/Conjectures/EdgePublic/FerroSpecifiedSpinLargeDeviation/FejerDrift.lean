import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.FejerMeas

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

def IsSupportedOn (l : ℕ) (S : Finset (X l)) (A : Mat l) : Prop :=
  (∀ η ζ : Cfg l, (∃ x : X l, x ∉ S ∧ η x ≠ ζ x) → A η ζ = 0) ∧
  (∀ x : X l, x ∉ S → ∀ η ζ : Cfg l, η x = ζ x → ∀ b : Bool,
    A (Function.update η x b) (Function.update ζ x b) = A η ζ)

lemma isSupportedOn_mono {l : ℕ} {S T : Finset (X l)} (hST : S ⊆ T) {A : Mat l}
    (hA : IsSupportedOn l S A) : IsSupportedOn l T A :=
  ⟨fun η ζ ⟨x, hx, hne⟩ => hA.1 η ζ ⟨x, fun h => hx (hST h), hne⟩,
   fun x hx => hA.2 x (fun h => hx (hST h))⟩

lemma isSupportedOn_one (l : ℕ) (S : Finset (X l)) : IsSupportedOn l S (1 : Mat l) := by
  refine ⟨fun η ζ ⟨x, _, hne⟩ => ?_, fun x _ η ζ hxz b => ?_⟩
  · rw [Matrix.one_apply, if_neg]; intro heq; subst heq; exact hne rfl
  · simp only [Matrix.one_apply]
    have hiff : Function.update η x b = Function.update ζ x b ↔ η = ζ := by
      constructor
      · intro h; funext y
        by_cases hy : y = x
        · subst hy; exact hxz
        · have h1 := congr_fun h y; simpa [Function.update_of_ne hy] using h1
      · intro h; rw [h]
    by_cases h : η = ζ
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

lemma isSupportedOn_add {l : ℕ} {S : Finset (X l)} {A Y : Mat l}
    (hA : IsSupportedOn l S A) (hY : IsSupportedOn l S Y) : IsSupportedOn l S (A + Y) :=
  ⟨fun η ζ h => by rw [Matrix.add_apply, hA.1 η ζ h, hY.1 η ζ h, add_zero],
   fun x hx η ζ hxz b => by rw [Matrix.add_apply, Matrix.add_apply, hA.2 x hx η ζ hxz b, hY.2 x hx η ζ hxz b]⟩

lemma isSupportedOn_sub {l : ℕ} {S : Finset (X l)} {A Y : Mat l}
    (hA : IsSupportedOn l S A) (hY : IsSupportedOn l S Y) : IsSupportedOn l S (A - Y) :=
  ⟨fun η ζ h => by rw [Matrix.sub_apply, hA.1 η ζ h, hY.1 η ζ h, sub_zero],
   fun x hx η ζ hxz b => by rw [Matrix.sub_apply, Matrix.sub_apply, hA.2 x hx η ζ hxz b, hY.2 x hx η ζ hxz b]⟩

lemma isSupportedOn_smul {l : ℕ} {S : Finset (X l)} (c : ℂ) {A : Mat l}
    (hA : IsSupportedOn l S A) : IsSupportedOn l S (c • A) :=
  ⟨fun η ζ h => by rw [Matrix.smul_apply, hA.1 η ζ h, smul_zero],
   fun x hx η ζ hxz b => by rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 x hx η ζ hxz b]⟩

lemma isSupportedOn_sum {l : ℕ} {ι : Type*} (s : Finset ι) {S : Finset (X l)} {f : ι → Mat l}
    (hf : ∀ i ∈ s, IsSupportedOn l S (f i)) : IsSupportedOn l S (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isSupportedOn_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isSupportedOn_mul {l : ℕ} {S T : Finset (X l)} {A Y : Mat l}
    (hA : IsSupportedOn l S A) (hY : IsSupportedOn l T Y) : IsSupportedOn l (S ∪ T) (A * Y) := by
  refine ⟨?_, ?_⟩
  · intro η ζ ⟨x, hx, hne⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    have hxS : x ∉ S := fun h => hx (Finset.mem_union_left T h)
    have hxT : x ∉ T := fun h => hx (Finset.mem_union_right S h)
    by_cases h1 : η x = ξ x
    · have h2 : ξ x ≠ ζ x := by rw [← h1]; exact hne
      rw [hY.1 ξ ζ ⟨x, hxT, h2⟩, mul_zero]
    · rw [hA.1 η ξ ⟨x, hxS, h1⟩, zero_mul]
  · intro x hx η ζ hxz b
    have hxS : x ∉ S := fun h => hx (Finset.mem_union_left T h)
    have hxT : x ∉ T := fun h => hx (Finset.mem_union_right S h)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let swapB : Equiv.Perm Bool := Equiv.swap (η x) b
    let eCfg : Cfg l ≃ Cfg l :=
      { toFun := fun ξ => Function.update ξ x (swapB (ξ x))
        invFun := fun ξ => Function.update ξ x (swapB (ξ x))
        left_inv := fun ξ => by
          funext y; by_cases hy : y = x
          · subst hy; simp [swapB]
          · simp [Function.update_of_ne hy]
        right_inv := fun ξ => by
          funext y; by_cases hy : y = x
          · subst hy; simp [swapB]
          · simp [Function.update_of_ne hy] }
    rw [← Equiv.sum_comp eCfg]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hξ : η x = ξ x
    · have he : eCfg ξ = Function.update ξ x b := by
        change Function.update ξ x (swapB (ξ x)) = Function.update ξ x b
        rw [← hξ, Equiv.swap_apply_left]
      rw [he, hA.2 x hxS η ξ hξ b, hY.2 x hxT ξ ζ (hξ.symm.trans hxz) b]
    · have hne1 : Function.update η x b x ≠ eCfg ξ x := by
        change Function.update η x b x ≠ Function.update ξ x (swapB (ξ x)) x
        simp only [Function.update_self]
        intro h
        have h2 : ξ x = η x := by
          have := congr_arg swapB h
          simp only [swapB, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact this.symm
        exact hξ h2.symm
      rw [hA.1 _ _ ⟨x, hxS, hne1⟩, hA.1 _ _ ⟨x, hxS, hξ⟩, zero_mul, zero_mul]

lemma isSupportedOn_siteOp (l : ℕ) (x : X l) (f : Mat2) :
    IsSupportedOn l {x} (siteOp l x f) := by
  refine ⟨?_, ?_⟩
  · intro η ζ ⟨y, hy, hne⟩
    unfold siteOp
    have hyx : y ≠ x := by simpa using hy
    rw [if_neg]; intro hall; exact hne (hall y hyx)
  · intro y hy η ζ hyz b
    have hyx : y ≠ x := by simpa using hy
    unfold siteOp
    have hiff : (∀ z : X l, z ≠ x → Function.update η y b z = Function.update ζ y b z) ↔
        (∀ z : X l, z ≠ x → η z = ζ z) := by
      constructor
      · intro h z hz
        by_cases hzy : z = y
        · subst hzy; exact hyz
        · have := h z hz; simpa [Function.update_of_ne hzy] using this
      · intro h z hz
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [Function.update_of_ne hzy, h z hz]
    have hx1 : Function.update η y b x = η x := Function.update_of_ne hyx.symm _ _
    have hx2 : Function.update ζ y b x = ζ x := Function.update_of_ne hyx.symm _ _
    rw [hx1, hx2]
    by_cases h : ∀ z : X l, z ≠ x → η z = ζ z
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

lemma isSupportedOn_sigma (l : ℕ) (x : X l) (a : Fin 3) :
    IsSupportedOn l {x} (sigma l x a) :=
  isSupportedOn_siteOp l x (pauli2 a)

lemma isSupportedOn_P_swap (l : ℕ) (x y : X l) :
    IsSupportedOn l {x, y} (P_swap l x y) := by
  refine ⟨?_, ?_⟩
  · intro η ζ ⟨z, hz, hne⟩
    unfold P_swap P_perm
    rw [if_neg]
    intro h; apply hne
    have h1 := congr_fun h z
    have hzx : z ≠ x := fun heq => hz (by simp [heq])
    have hzy : z ≠ y := fun heq => hz (by simp [heq])
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy] at h1
    exact h1
  · intro z hz η ζ hzz b
    have hzx : z ≠ x := fun heq => hz (by simp [heq])
    have hzy : z ≠ y := fun heq => hz (by simp [heq])
    unfold P_swap P_perm
    have hiff : (Function.update η z b = Function.update ζ z b ∘ Equiv.swap x y) ↔
        (η = ζ ∘ Equiv.swap x y) := by
      constructor
      · intro h; funext w
        by_cases hw : w = z
        · subst hw
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
          exact hzz
        · have h1 := congr_fun h w
          have hsw : Equiv.swap x y w ≠ z := by
            intro heq
            have : w = Equiv.swap x y z := by rw [← heq, Equiv.swap_apply_self]
            rw [Equiv.swap_apply_of_ne_of_ne hzx hzy] at this
            exact hw this
          simp only [Function.comp_apply, Function.update_of_ne hw, Function.update_of_ne hsw] at h1
          exact h1
      · intro h; funext w
        by_cases hw : w = z
        · subst hw
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, Function.update_self]
        · have hsw : Equiv.swap x y w ≠ z := by
            intro heq
            have : w = Equiv.swap x y z := by rw [← heq, Equiv.swap_apply_self]
            rw [Equiv.swap_apply_of_ne_of_ne hzx hzy] at this
            exact hw this
          simp only [Function.comp_apply, Function.update_of_ne hw, Function.update_of_ne hsw]
          exact congr_fun h w
    by_cases h : η = ζ ∘ Equiv.swap x y
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

lemma isSupportedOn_h_bond (l : ℕ) (x y : X l) :
    IsSupportedOn l {x, y} (h_bond l x y) := by
  unfold h_bond
  exact isSupportedOn_smul _ (isSupportedOn_sub (isSupportedOn_one l _) (isSupportedOn_P_swap l x y))

lemma isSupportedOn_J_bond (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    IsSupportedOn l {x, y} (J_bond l x y a) := by
  rw [J_bond_eq_swap l hxy a]
  have h1 : IsSupportedOn l {x, y} (spinOp l x a) := by
    unfold spinOp
    exact isSupportedOn_smul _ (isSupportedOn_mono (by intro z hz; simp at hz ⊢; left; exact hz) (isSupportedOn_sigma l x a))
  have h2 : IsSupportedOn l {x, y} (spinOp l y a) := by
    unfold spinOp
    exact isSupportedOn_smul _ (isSupportedOn_mono (by intro z hz; simp at hz ⊢; right; exact hz) (isSupportedOn_sigma l y a))
  have h3 := isSupportedOn_mul (isSupportedOn_sub h1 h2) (isSupportedOn_P_swap l x y)
  rw [Finset.union_idempotent] at h3
  exact isSupportedOn_smul _ h3

lemma isSupportedOn_siteProd_conj {l : ℕ} {S : Finset (X l)} {A : Mat l}
    (hA : IsSupportedOn l S A) (u : X l → Mat2)
    (hu : ∀ x, mat2Mul (mat2Dag (u x)) (u x) = mat2One) :
    IsSupportedOn l S ((siteProd l u)ᴴ * A * siteProd l u) := by
  have hfactor : ∀ x0 : X l, x0 ∉ S → ∀ η ζ : Cfg l,
      ((siteProd l u)ᴴ * A * siteProd l u) η ζ =
      mat2One (η x0) (ζ x0) *
        ∑ g : {x : X l // x ≠ x0} → Bool, ∑ g' : {x : X l // x ≠ x0} → Bool,
          ((∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x)
              (if h : x = x0 then true else g' ⟨x, h⟩)) *
            A (fun x => if h : x = x0 then true else g' ⟨x, h⟩)
              (fun x => if h : x = x0 then true else g ⟨x, h⟩) *
           (∏ x ∈ Finset.univ.erase x0, u x
              (if h : x = x0 then true else g ⟨x, h⟩) (ζ x))) := fun x0 hx0 η ζ => by
    let splitCfg : Cfg l ≃ Bool × ({x : X l // x ≠ x0} → Bool) :=
      { toFun := fun ξ => (ξ x0, fun x => ξ x.1)
        invFun := fun p x => if h : x = x0 then p.1 else p.2 ⟨x, h⟩
        left_inv := fun ξ => by funext x; by_cases h : x = x0 <;> simp [h]
        right_inv := fun ⟨b, f⟩ => by
          ext1
          · simp
          · funext ⟨x, hx⟩; simp [hx] }
    have hreidx : ∀ f : Cfg l → ℂ, ∑ ξ : Cfg l, f ξ =
        ∑ b : Bool, ∑ g : {x : X l // x ≠ x0} → Bool, f (splitCfg.symm (b, g)) := fun f => by
      rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
    rw [siteProd_conjTranspose, Matrix.mul_apply]
    have hexp : ∀ ξ : Cfg l,
        (siteProd l (fun x => mat2Dag (u x)) * A) η ξ * siteProd l u ξ ζ =
        ∑ ξ' : Cfg l, (∏ x : X l, mat2Dag (u x) (η x) (ξ' x)) * A ξ' ξ *
          (∏ x : X l, u x (ξ x) (ζ x)) := fun ξ => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ' _ => rfl
    trans ∑ ξ : Cfg l, ∑ ξ' : Cfg l,
        (∏ x : X l, mat2Dag (u x) (η x) (ξ' x)) * A ξ' ξ * (∏ x : X l, u x (ξ x) (ζ x))
    · exact Finset.sum_congr rfl fun ξ _ => hexp ξ
    · rw [hreidx]
      simp_rw [hreidx]
      have hbody : ∀ b : Bool,
          ∑ g : {x : X l // x ≠ x0} → Bool,
          ∑ b' : Bool, ∑ g' : {x : X l // x ≠ x0} → Bool,
            (∏ x : X l, mat2Dag (u x) (η x) (splitCfg.symm (b', g') x)) *
            A (splitCfg.symm (b', g')) (splitCfg.symm (b, g)) *
            (∏ x : X l, u x (splitCfg.symm (b, g) x) (ζ x)) =
          (mat2Dag (u x0) (η x0) b * u x0 b (ζ x0)) *
          ∑ g : {x : X l // x ≠ x0} → Bool, ∑ g' : {x : X l // x ≠ x0} → Bool,
            ((∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x)
                (if h : x = x0 then true else g' ⟨x, h⟩)) *
              A (fun x => if h : x = x0 then true else g' ⟨x, h⟩)
                (fun x => if h : x = x0 then true else g ⟨x, h⟩) *
             (∏ x ∈ Finset.univ.erase x0, u x
                (if h : x = x0 then true else g ⟨x, h⟩) (ζ x))) := fun b => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single b, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun g' _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x0),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x0)]
          have h01 : splitCfg.symm (b, g') x0 = b := by simp [splitCfg]
          have h02 : splitCfg.symm (b, g) x0 = b := by simp [splitCfg]
          rw [h01, h02]
          have hAeq : A (splitCfg.symm (b, g')) (splitCfg.symm (b, g)) =
              A (fun x => if h : x = x0 then true else g' ⟨x, h⟩)
                (fun x => if h : x = x0 then true else g ⟨x, h⟩) := by
            have hup1 : Function.update (splitCfg.symm (b, g')) x0 true =
                fun x => if h : x = x0 then true else g' ⟨x, h⟩ := by
              funext x; by_cases hx : x = x0 <;> simp [splitCfg, hx]
            have hup2 : Function.update (splitCfg.symm (b, g)) x0 true =
                fun x => if h : x = x0 then true else g ⟨x, h⟩ := by
              funext x; by_cases hx : x = x0 <;> simp [splitCfg, hx]
            rw [← hup1, ← hup2]
            exact (hA.2 x0 hx0 _ _ (by rw [h01, h02]) true).symm
          have hp1 : ∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x) (splitCfg.symm (b, g') x) =
              ∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x)
                (if h : x = x0 then true else g' ⟨x, h⟩) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ x0 := Finset.ne_of_mem_erase hx
            simp [splitCfg, hne]
          have hp2 : ∏ x ∈ Finset.univ.erase x0, u x (splitCfg.symm (b, g) x) (ζ x) =
              ∏ x ∈ Finset.univ.erase x0, u x
                (if h : x = x0 then true else g ⟨x, h⟩) (ζ x) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ x0 := Finset.ne_of_mem_erase hx
            simp [splitCfg, hne]
          rw [hAeq, hp1, hp2]; ring
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun g' _ => ?_
          have hne : splitCfg.symm (b', g') x0 ≠ splitCfg.symm (b, g) x0 := by
            simp [splitCfg, hb']
          rw [hA.1 _ _ ⟨x0, hx0, hne⟩, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      trans ∑ b : Bool, (mat2Dag (u x0) (η x0) b * u x0 b (ζ x0)) *
          ∑ g : {x : X l // x ≠ x0} → Bool, ∑ g' : {x : X l // x ≠ x0} → Bool,
            ((∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x)
                (if h : x = x0 then true else g' ⟨x, h⟩)) *
              A (fun x => if h : x = x0 then true else g' ⟨x, h⟩)
                (fun x => if h : x = x0 then true else g ⟨x, h⟩) *
             (∏ x ∈ Finset.univ.erase x0, u x
                (if h : x = x0 then true else g ⟨x, h⟩) (ζ x)))
      · exact Finset.sum_congr rfl fun b _ => hbody b
      · rw [← Finset.sum_mul]
        have hu0 := congr_fun (congr_fun (hu x0) (η x0)) (ζ x0)
        unfold mat2Mul at hu0
        rw [Fintype.sum_bool, hu0]
  refine ⟨?_, ?_⟩
  · intro η ζ ⟨x0, hx0, hne⟩
    rw [hfactor x0 hx0 η ζ]
    simp [mat2One, hne]
  · intro x0 hx0 η ζ hxz b
    rw [hfactor x0 hx0 (Function.update η x0 b) (Function.update ζ x0 b), hfactor x0 hx0 η ζ]
    simp only [Function.update_self, mat2One, ↓reduceIte, hxz, one_mul]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
    have hp1 : ∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (Function.update η x0 b x)
        (if h : x = x0 then true else g' ⟨x, h⟩) =
        ∏ x ∈ Finset.univ.erase x0, mat2Dag (u x) (η x)
          (if h : x = x0 then true else g' ⟨x, h⟩) :=
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hp2 : ∏ x ∈ Finset.univ.erase x0, u x
        (if h : x = x0 then true else g ⟨x, h⟩) (Function.update ζ x0 b x) =
        ∏ x ∈ Finset.univ.erase x0, u x
          (if h : x = x0 then true else g ⟨x, h⟩) (ζ x) :=
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hp1, hp2]

lemma isSupportedOn_fejerForget {l : ℕ} {S : Finset (X l)} {A : Mat l}
    (hA : IsSupportedOn l S A) (w : X l → ℝ) (a : Fin 3) (M : ℕ) :
    IsSupportedOn l S (fejerForget l w a M A) := by
  rw [fejerForget_eq_rot_avg]
  refine isSupportedOn_sum _ fun j _ => isSupportedOn_smul _ ?_
  have h1 : fejerU l w a (j : ℝ) * A * (fejerU l w a (j : ℝ))ᴴ =
      (siteProd l (fun x => mat2ExpPauli a ((-(j : ℝ)) * w x)))ᴴ * A *
        siteProd l (fun x => mat2ExpPauli a ((-(j : ℝ)) * w x)) := by
    rw [← fejerU, ← fejerU_dag, fejerU_dag, fejerU_dag, neg_neg]
  rw [h1]
  exact isSupportedOn_siteProd_conj hA _ fun x => mat2ExpPauli_unitary a _

noncomputable def diagProjS (l : ℕ) (S : Finset (X l)) (b : S → Bool) : Mat l :=
  Matrix.diagonal (fun η : Cfg l => if ∀ x : S, η x.1 = b x then (1 : ℂ) else 0)

lemma diagProjS_opNorm_le (l : ℕ) (S : Finset (X l)) (b : S → Bool) :
    opNorm (diagProjS l S b) ≤ 1 := by
  unfold diagProjS
  refine opNorm_diagonal_le _ zero_le_one fun η => ?_
  split_ifs <;> simp

lemma fejerForget_diff_opNorm_of_supp {l : ℕ} {S : Finset (X l)} {A : Mat l}
    (w1 w2 : X l → ℝ) (a : Fin 3) (M : ℕ)
    (hA : IsSupportedOn l S A) :
    opNorm (fejerForget l w1 a M A - fejerForget l w2 a M A) ≤
      (∑ b : S → Bool, ∑ b' : S → Bool,
        |fejerPhi M (∑ x : S, w1 x.1 * (sVal (b x) - sVal (b' x))) -
         fejerPhi M (∑ x : S, w2 x.1 * (sVal (b x) - sVal (b' x)))|) * opNorm A := by
  set At : Mat l := (diagU l a)ᴴ * A * diagU l a
  have hAt_supp : IsSupportedOn l S At :=
    isSupportedOn_siteProd_conj hA (fun _ => rotToZ a) (fun _ => rotToZ_unitary a)
  have hnormA : opNorm At = opNorm A := by
    dsimp only [At]
    rw [opNorm_unitary_mul_right _ _ (diagU_unitary_right l a),
      opNorm_unitary_mul_left _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact diagU_unitary_right l a)]
  have hconj : (diagU l a)ᴴ * (fejerForget l w1 a M A - fejerForget l w2 a M A) * diagU l a =
      ∑ b : S → Bool, ∑ b' : S → Bool,
        ((fejerPhi M (∑ x : S, w1 x.1 * (sVal (b x) - sVal (b' x))) -
          fejerPhi M (∑ x : S, w2 x.1 * (sVal (b x) - sVal (b' x))) : ℝ) : ℂ) •
        (diagProjS l S b * At * diagProjS l S b') := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    ext η ζ
    rw [Matrix.sub_apply, diagU_conj_fejerForget_apply, diagU_conj_fejerForget_apply,
      Matrix.sum_apply]
    have hdiag_entry : ∀ b b' : S → Bool,
        (diagProjS l S b * At * diagProjS l S b') η ζ =
        if (∀ x : S, η x.1 = b x) ∧ (∀ x : S, ζ x.1 = b' x) then At η ζ else 0 := fun b b' => by
      unfold diagProjS
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h1 : ∀ x : S, η x.1 = b x <;> by_cases h2 : ∀ x : S, ζ x.1 = b' x
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; ring
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]; ring
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; ring
    have hrhs : (∑ b : S → Bool, (∑ b' : S → Bool,
        ((fejerPhi M (∑ x : S, w1 x.1 * (sVal (b x) - sVal (b' x))) -
          fejerPhi M (∑ x : S, w2 x.1 * (sVal (b x) - sVal (b' x))) : ℝ) : ℂ) •
        (diagProjS l S b * At * diagProjS l S b')) η ζ) =
        ((fejerPhi M (∑ x : S, w1 x.1 * (sVal (η x.1) - sVal (ζ x.1))) -
          fejerPhi M (∑ x : S, w2 x.1 * (sVal (η x.1) - sVal (ζ x.1))) : ℝ) : ℂ) * At η ζ := by
      let bη : S → Bool := fun x => η x.1
      let bζ : S → Bool := fun x => ζ x.1
      rw [Finset.sum_eq_single bη]
      · rw [Matrix.sum_apply, Finset.sum_eq_single bζ]
        · rw [Matrix.smul_apply, smul_eq_mul, hdiag_entry, if_pos ⟨fun _ => rfl, fun _ => rfl⟩]
        · intro b' _ hb'
          rw [Matrix.smul_apply, smul_eq_mul, hdiag_entry, if_neg]
          · simp
          · rintro ⟨_, h2⟩; exact hb' (funext fun x => (h2 x).symm)
        · intro h; exact absurd (Finset.mem_univ bζ) h
      · intro b _ hb
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, hdiag_entry, if_neg]
        · simp
        · rintro ⟨h1, _⟩; exact hb (funext fun x => (h1 x).symm)
      · intro h; exact absurd (Finset.mem_univ bη) h
    rw [hrhs]
    by_cases hagree : ∀ x : X l, x ∉ S → η x = ζ x
    · have heig : ∀ w : X l → ℝ,
          eigF l w η - eigF l w ζ = ∑ x : S, w x.1 * (sVal (η x.1) - sVal (ζ x.1)) := fun w => by
        unfold eigF
        rw [← Finset.sum_sub_distrib]
        have hsub : ∑ x : X l, (w x * sVal (η x) - w x * sVal (ζ x)) =
            ∑ x ∈ S, (w x * sVal (η x) - w x * sVal (ζ x)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
          rw [hagree x hx, sub_self]
        rw [hsub, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heig w1, heig w2]
      push_cast; ring
    · push_neg at hagree
      have h0 : At η ζ = 0 := hAt_supp.1 η ζ hagree
      simp [At, h0]
  have hnorm_eq : opNorm (fejerForget l w1 a M A - fejerForget l w2 a M A) =
      opNorm ((diagU l a)ᴴ * (fejerForget l w1 a M A - fejerForget l w2 a M A) * diagU l a) := by
    rw [opNorm_unitary_mul_right _ _ (diagU_unitary_right l a),
      opNorm_unitary_mul_left _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact diagU_unitary_right l a)]
  rw [hnorm_eq, hconj, Finset.sum_mul]
  refine (opNorm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul]
  refine (opNorm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b' _ => ?_
  rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := opNorm_mul_le (diagProjS l S b * At) (diagProjS l S b')
  have h2 := opNorm_mul_le (diagProjS l S b) At
  have hp1 := diagProjS_opNorm_le l S b
  have hp2 := diagProjS_opNorm_le l S b'
  rw [hnormA] at h2
  nlinarith [opNorm_nonneg At, opNorm_nonneg (diagProjS l S b * At), opNorm_nonneg A]

lemma fejerForget_zero_weight (l : ℕ) (a : Fin 3) (M : ℕ) (A : Mat l) :
    fejerForget l (fun _ => 0) a M A = A := by
  rw [fejerForget_eq_rot_avg]
  have hU0 : ∀ j : ℤ, fejerU l (fun _ => 0) a (j : ℝ) = 1 := fun j => by
    unfold fejerU
    have h : (fun x : X l => mat2ExpPauli a ((j : ℝ) * 0)) = fun _ => mat2One := by
      funext x; rw [mul_zero, mat2ExpPauli_zero]
    rw [h, siteProd_one]
  trans ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) • A
  · refine Finset.sum_congr rfl fun j _ => by
      rw [hU0 j, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, fejerA_sq_sum, Complex.ofReal_one, one_smul]

lemma fejerPhi_zero (M : ℕ) : fejerPhi M 0 = 1 := by
  unfold fejerPhi
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact fejerA_sq_sum M

lemma fejerForget_drift_supp {l : ℕ} {S : Finset (X l)} {A : Mat l}
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (hA : IsSupportedOn l S A) :
    opNorm (fejerForget l w a M A - A) ≤
      2 * (4 : ℝ) ^ S.card * (M : ℝ) ^ 2 * (∑ x ∈ S, |w x|) ^ 2 * opNorm A := by
  have h0 := fejerForget_diff_opNorm_of_supp w (fun _ => 0) a M hA
  rw [fejerForget_zero_weight] at h0
  refine h0.trans ?_
  have hterm : ∀ b b' : S → Bool,
      |fejerPhi M (∑ x : S, w x.1 * (sVal (b x) - sVal (b' x))) -
       fejerPhi M (∑ x : S, (0 : ℝ) * (sVal (b x) - sVal (b' x)))| ≤
      2 * (M : ℝ) ^ 2 * (∑ x ∈ S, |w x|) ^ 2 := fun b b' => by
    simp only [zero_mul, Finset.sum_const_zero, fejerPhi_zero]
    refine (abs_fejerPhi_sub_one_le M _).trans ?_
    have habs : |∑ x : S, w x.1 * (sVal (b x) - sVal (b' x))| ≤ 2 * ∑ x ∈ S, |w x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_attach S]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul]
      have hdiff : |sVal (b x) - sVal (b' x)| ≤ 2 := by
        cases b x <;> cases b' x <;> simp [sVal] <;> norm_num
      nlinarith [abs_nonneg (w x.1)]
    have hsq : (∑ x : S, w x.1 * (sVal (b x) - sVal (b' x))) ^ 2 ≤ (2 * ∑ x ∈ S, |w x|) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ x : S, w x.1 * (sVal (b x) - sVal (b' x)))]
    nlinarith [sq_nonneg (M : ℝ)]
  have hsum : ∑ b : S → Bool, ∑ b' : S → Bool,
      |fejerPhi M (∑ x : S, w x.1 * (sVal (b x) - sVal (b' x))) -
       fejerPhi M (∑ x : S, (0 : ℝ) * (sVal (b x) - sVal (b' x)))| ≤
      (4 : ℝ) ^ S.card * (2 * (M : ℝ) ^ 2 * (∑ x ∈ S, |w x|) ^ 2) := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => hterm b b').trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_bool]
    push_cast
    have h4 : (2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card = (4 : ℝ) ^ S.card := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, h4]
  exact (mul_le_mul_of_nonneg_right hsum (opNorm_nonneg A)).trans_eq (by ring)

lemma fejerForget_eq_self_of_disjoint {l : ℕ} {S : Finset (X l)} {A : Mat l}
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (hA : IsSupportedOn l S A) (hw : ∀ x ∈ S, w x = 0) :
    fejerForget l w a M A = A := by
  have h0 := fejerForget_drift_supp w a M hA
  have hsum0 : ∑ x ∈ S, |w x| = 0 := Finset.sum_eq_zero fun x hx => by rw [hw x hx, abs_zero]
  rw [hsum0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul] at h0
  have hle : opNorm (fejerForget l w a M A - A) = 0 := le_antisymm h0 (opNorm_nonneg _)
  have hclm : toEucCLM (fejerForget l w a M A - A) = 0 := by
    unfold opNorm at hle
    exact norm_eq_zero.mp hle
  have hsub0 : fejerForget l w a M A - A = 0 := toEucCLM_injective (by rw [hclm, toEucCLM_zero])
  exact sub_eq_zero.mp hsub0

lemma P_swap_comm_diagU (l : ℕ) (x y : X l) (a : Fin 3) :
    P_swap l x y * diagU l a = diagU l a * P_swap l x y := by
  ext η ζ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  unfold P_swap P_perm diagU siteProd
  have h1 : ∑ ξ : Cfg l, (if η = ξ ∘ Equiv.swap x y then (1 : ℂ) else 0) *
      (∏ z : X l, rotToZ a (ξ z) (ζ z)) =
      ∏ z : X l, rotToZ a (η (Equiv.swap x y z)) (ζ z) := by
    rw [Finset.sum_eq_single (η ∘ Equiv.swap x y)]
    · have hsw2 : η = (η ∘ Equiv.swap x y) ∘ Equiv.swap x y := by funext z; simp
      rw [if_pos hsw2, one_mul]; rfl
    · intro ξ _ hne
      rw [if_neg]; · simp
      intro h; apply hne
      funext z; have := congr_fun h (Equiv.swap x y z); simp only [Function.comp_apply, Equiv.swap_apply_self] at this
      exact this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ ξ : Cfg l, (∏ z : X l, rotToZ a (η z) (ξ z)) *
      (if ξ = ζ ∘ Equiv.swap x y then (1 : ℂ) else 0) =
      ∏ z : X l, rotToZ a (η z) (ζ (Equiv.swap x y z)) := by
    rw [Finset.sum_eq_single (ζ ∘ Equiv.swap x y)]
    · simp [Function.comp_apply]
    · intro ξ _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  have hcomp := Equiv.prod_comp (Equiv.swap x y) (fun z : X l => rotToZ a (η z) (ζ (Equiv.swap x y z)))
  refine (Finset.prod_congr rfl fun z _ => ?_).trans hcomp
  simp only [Equiv.swap_apply_self]

lemma fejerForget_h_bond_drift (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {x y : X l} (hxy : x ≠ y) :
    opNorm (fejerForget l w a M (h_bond l x y) - h_bond l x y) ≤ (M : ℝ) ^ 2 * (w x - w y) ^ 2 := by
  have hconj_hb : (diagU l a)ᴴ * h_bond l x y * diagU l a = h_bond l x y := by
    unfold h_bond
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      diagU_unitary, mul_assoc (diagU l a)ᴴ, P_swap_comm_diagU, ← mul_assoc, diagU_unitary,
      Matrix.one_mul]
  set c : ℝ := -(1 / 2 : ℝ) * (fejerPhi M (2 * (w x - w y)) - 1)
  set Q : Mat l := P_swap l x y * Matrix.diagonal (fun η : Cfg l => if η x ≠ η y then (1 : ℂ) else 0)
  have hconj_diff : (diagU l a)ᴴ * (fejerForget l w a M (h_bond l x y) - h_bond l x y) * diagU l a =
      (c : ℂ) • Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    ext η ζ
    rw [Matrix.sub_apply, diagU_conj_fejerForget_apply, hconj_hb, Matrix.smul_apply, smul_eq_mul]
    dsimp only [Q]
    rw [Matrix.mul_diagonal]
    unfold h_bond
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    unfold P_swap P_perm
    by_cases hηζ : η = ζ
    · subst hηζ
      have he0 : eigF l w η - eigF l w η = 0 := sub_self _
      rw [he0, fejerPhi_zero]
      by_cases hxy_eq : η x = η y
      · simp [hxy_eq]
      · have hne_sw : η ≠ η ∘ Equiv.swap x y := by
          intro h; have := congr_fun h x; simp at this; exact hxy_eq this
        simp [hne_sw]
    · by_cases hsw : η = ζ ∘ Equiv.swap x y
      · have hxy_ne : ζ x ≠ ζ y := by
          intro heq; apply hηζ; rw [hsw]; funext z
          by_cases hzx : z = x
          · subst hzx; simp [heq]
          · by_cases hzy : z = y
            · subst hzy; simp [heq]
            · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        have hdiff_eig : eigF l w η - eigF l w ζ =
            (w x - w y) * (sVal (ζ y) - sVal (ζ x)) := by
          unfold eigF
          rw [← Finset.sum_sub_distrib, hsw]
          have hsub : ∑ z : X l, (w z * sVal ((ζ ∘ Equiv.swap x y) z) - w z * sVal (ζ z)) =
              ∑ z ∈ ({x, y} : Finset (X l)), (w z * sVal ((ζ ∘ Equiv.swap x y) z) - w z * sVal (ζ z)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
            have hzx : z ≠ x := fun h => hz (by simp [h])
            have hzy : z ≠ y := fun h => hz (by simp [h])
            simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          rw [hsub, Finset.sum_pair hxy]
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        have hphi_eq : fejerPhi M (eigF l w η - eigF l w ζ) = fejerPhi M (2 * (w x - w y)) := by
          rw [hdiff_eig]
          cases hzx : ζ x <;> cases hzy : ζ y
          · exact absurd (hzx.trans hzy.symm) hxy_ne
          · simp only [sVal, ↓reduceIte, Bool.false_eq_true]
            congr 1; ring
          · simp only [sVal, ↓reduceIte, Bool.false_eq_true]
            unfold fejerPhi
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show (j : ℝ) * ((w x - w y) * (-1 - 1)) = -((j : ℝ) * (2 * (w x - w y))) by ring,
              Real.cos_neg]
          · exact absurd (hzx.trans hzy.symm) hxy_ne
        rw [if_neg hηζ, if_pos hsw, if_pos hxy_ne, hphi_eq]
        dsimp only [c]; push_cast; ring
      · rw [if_neg hηζ, if_neg hsw]; simp
  have hnorm_eq : opNorm (fejerForget l w a M (h_bond l x y) - h_bond l x y) = opNorm ((c : ℂ) • Q) := by
    rw [← hconj_diff, opNorm_unitary_mul_right _ _ (diagU_unitary_right l a),
      opNorm_unitary_mul_left _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact diagU_unitary_right l a)]
  rw [hnorm_eq, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hQ_le : opNorm Q ≤ 1 := by
    dsimp only [Q]
    have hP_unit : (P_swap l x y)ᴴ * P_swap l x y = 1 := by
      rw [(P_swap_herm l x y).eq, P_swap_sq]
    rw [opNorm_unitary_mul_left _ _ hP_unit]
    refine opNorm_diagonal_le _ zero_le_one fun η => ?_
    split_ifs <;> simp
  have hc_le : |c| ≤ (M : ℝ) ^ 2 * (w x - w y) ^ 2 := by
    dsimp only [c]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := abs_fejerPhi_sub_one_le M (2 * (w x - w y))
    nlinarith [sq_nonneg (M : ℝ), sq_nonneg (w x - w y)]
  nlinarith [abs_nonneg c, opNorm_nonneg Q]

lemma P_swap_conj_J_bond (l : ℕ) {x y : X l} (hxy : x ≠ y) (c : Fin 3) :
    P_swap l x y * J_bond l x y c * P_swap l x y = -J_bond l x y c := by
  rw [J_bond_eq_swap l hxy c, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  refine congrArg ((Complex.I / 2) • ·) ?_
  have hPx : P_swap l x y * spinOp l x c = spinOp l y c * P_swap l x y := by
    unfold spinOp P_swap sigma
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
    rw [P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_left]
  have hPy : P_swap l x y * spinOp l y c = spinOp l x c * P_swap l x y := by
    unfold spinOp P_swap sigma
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
    rw [P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_right]
  calc P_swap l x y * ((spinOp l x c - spinOp l y c) * P_swap l x y) * P_swap l x y
      = (P_swap l x y * (spinOp l x c - spinOp l y c)) * (P_swap l x y * P_swap l x y) := by
          simp only [mul_assoc]
    _ = (P_swap l x y * spinOp l x c - P_swap l x y * spinOp l y c) * (P_swap l x y * P_swap l x y) := by
          rw [Matrix.mul_sub]
    _ = (spinOp l y c * P_swap l x y - spinOp l x c * P_swap l x y) * 1 := by
          rw [hPx, hPy, P_swap_sq]
    _ = -((spinOp l x c - spinOp l y c) * P_swap l x y) := by
          rw [Matrix.mul_one, ← Matrix.sub_mul]
          ext η ζ; simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ξ _ => by ring

lemma P_swap_comm_fejerU_of_eq (l : ℕ) {w : X l → ℝ} {x y : X l} (hweq : w x = w y)
    (a : Fin 3) (θ : ℝ) :
    P_swap l x y * fejerU l w a θ = fejerU l w a θ * P_swap l x y := by
  ext η ζ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  unfold P_swap P_perm fejerU siteProd
  have h1 : ∑ ξ : Cfg l, (if η = ξ ∘ Equiv.swap x y then (1 : ℂ) else 0) *
      (∏ z : X l, mat2ExpPauli a (θ * w z) (ξ z) (ζ z)) =
      ∏ z : X l, mat2ExpPauli a (θ * w z) (η (Equiv.swap x y z)) (ζ z) := by
    rw [Finset.sum_eq_single (η ∘ Equiv.swap x y)]
    · have hsw2 : η = (η ∘ Equiv.swap x y) ∘ Equiv.swap x y := by funext z; simp
      rw [if_pos hsw2, one_mul]; rfl
    · intro ξ _ hne
      rw [if_neg]; · simp
      intro h; apply hne
      funext z; have := congr_fun h (Equiv.swap x y z); simp only [Function.comp_apply, Equiv.swap_apply_self] at this
      exact this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ ξ : Cfg l, (∏ z : X l, mat2ExpPauli a (θ * w z) (η z) (ξ z)) *
      (if ξ = ζ ∘ Equiv.swap x y then (1 : ℂ) else 0) =
      ∏ z : X l, mat2ExpPauli a (θ * w z) (η z) (ζ (Equiv.swap x y z)) := by
    rw [Finset.sum_eq_single (ζ ∘ Equiv.swap x y)]
    · simp [Function.comp_apply]
    · intro ξ _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  have hcomp := Equiv.prod_comp (Equiv.swap x y)
    (fun z : X l => mat2ExpPauli a (θ * w z) (η z) (ζ (Equiv.swap x y z)))
  refine (Finset.prod_congr rfl fun z _ => ?_).trans hcomp
  have hwz : w (Equiv.swap x y z) = w z := by
    by_cases hzx : z = x
    · subst hzx; simp [hweq]
    · by_cases hzy : z = y
      · subst hzy; simp [hweq]
      · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  rw [hwz, Equiv.swap_apply_self]

lemma abs_qExpR_le_two_opNorm_sqrt_h_bond (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {x y : X l} {Y : Mat l} (hodd : P_swap l x y * Y * P_swap l x y = -Y) :
    |qExpR τ Y| ≤ 2 * opNorm Y * Real.sqrt (qExpR τ (h_bond l x y)) := by
  set P : Mat l := P_swap l x y
  set H : Mat l := h_bond l x y
  have hP2 : P * P = 1 := P_swap_sq l x y
  have hH2 : H * H = H := h_bond_sq l x y
  have hH_herm : Hᴴ = H := (h_bond_herm l x y).eq
  have h1H_herm : (1 - H)ᴴ = 1 - H := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH_herm]
  have h1H2 : (1 - H) * (1 - H) = 1 - H := proj_comp_idemp hH2
  have hPY : P * Y = -(Y * P) := by
    have h := congr_arg (· * P) hodd
    simp only [mul_assoc, hP2, Matrix.mul_one] at h
    rw [h, Matrix.neg_mul]
  have hH_eq : H = ((1 / 2 : ℝ) : ℂ) • (1 - P) := rfl
  have hHYH : H * Y * H = 0 := by
    rw [hH_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [show P * Y * P = -Y from hodd, hPY]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have h1HY1H : (1 - H) * Y * (1 - H) = 0 := by
    have h1H : 1 - H = ((1 / 2 : ℝ) : ℂ) • (1 + P) := by
      rw [hH_eq]
      ext η ζ; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast; ring
    rw [h1H, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [show P * Y * P = -Y from hodd, hPY]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hdecomp : Y = H * (Y * (1 - H)) + ((1 - H) * Y) * H := by
    have h1 : Y = (H + (1 - H)) * Y * (H + (1 - H)) := by
      have hsum1 : H + (1 - H) = 1 := by ext η ζ; simp
      rw [hsum1, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hHYH, h1HY1H,
      zero_add, add_zero] at h1
    calc Y = H * Y * (1 - H) + (1 - H) * Y * H := h1
      _ = H * (Y * (1 - H)) + ((1 - H) * Y) * H := by simp only [mul_assoc]
  have hcs1 : ‖qExp τ (H * (Y * (1 - H)))‖ ≤ opNorm Y * Real.sqrt (qExpR τ H) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd H (Y * (1 - H))
    rw [hH_herm, hH2] at hcs
    have hB : qExpR τ ((Y * (1 - H))ᴴ * (Y * (1 - H))) ≤ opNorm Y ^ 2 := by
      refine ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ?_
      have h1 : opNorm ((Y * (1 - H))ᴴ * (Y * (1 - H))) ≤ opNorm (Y * (1 - H)) * opNorm (Y * (1 - H)) := by
        refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_conjTranspose]
      have h1H_op : opNorm (1 - H) ≤ 1 := by
        refine opNorm_le_of_mulVec zero_le_one fun v => ?_
        have h1H_psd : (1 - H).PosSemidef := by
          have heq : 1 - H = (1 - H)ᴴ * (1 - H) := by rw [h1H_herm, h1H2]
          rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - H)
        have hdiff : (1 - (1 - H)).PosSemidef := by
          rw [show (1 : Mat l) - (1 - H) = H by ext η ζ; simp]; exact h_bond_psd l x y
        have hle := opNorm_posSemidef_le_of_le_one h1H_psd hdiff
        have hv := norm_mulVec_le_opNorm (1 - H) v
        nlinarith [norm_nonneg v]
      have h2 : opNorm (Y * (1 - H)) ≤ opNorm Y :=
        (opNorm_mul_le Y (1 - H)).trans (by nlinarith [opNorm_nonneg Y])
      nlinarith [opNorm_nonneg (Y * (1 - H)), opNorm_nonneg Y]
    have hsqB : Real.sqrt (qExpR τ ((Y * (1 - H))ᴴ * (Y * (1 - H)))) ≤ opNorm Y :=
      (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (opNorm_nonneg Y))
    nlinarith [Real.sqrt_nonneg (qExpR τ H)]
  have hcs2 : ‖qExp τ (((1 - H) * Y) * H)‖ ≤ opNorm Y * Real.sqrt (qExpR τ H) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd ((1 - H) * Y) H
    rw [hH_herm, hH2] at hcs
    have hA : qExpR τ (((1 - H) * Y) * ((1 - H) * Y)ᴴ) ≤ opNorm Y ^ 2 := by
      refine ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ?_
      have h1 : opNorm (((1 - H) * Y) * ((1 - H) * Y)ᴴ) ≤ opNorm ((1 - H) * Y) * opNorm ((1 - H) * Y) := by
        refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_conjTranspose]
      have h1H_op : opNorm (1 - H) ≤ 1 := by
        have h1H_psd : (1 - H).PosSemidef := by
          have heq : 1 - H = (1 - H)ᴴ * (1 - H) := by rw [h1H_herm, h1H2]
          rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - H)
        have hdiff : (1 - (1 - H)).PosSemidef := by
          rw [show (1 : Mat l) - (1 - H) = H by ext η ζ; simp]; exact h_bond_psd l x y
        exact opNorm_posSemidef_le_of_le_one h1H_psd hdiff
      have h2 : opNorm ((1 - H) * Y) ≤ opNorm Y :=
        (opNorm_mul_le (1 - H) Y).trans (by nlinarith [opNorm_nonneg Y])
      nlinarith [opNorm_nonneg ((1 - H) * Y), opNorm_nonneg Y]
    have hsqA : Real.sqrt (qExpR τ (((1 - H) * Y) * ((1 - H) * Y)ᴴ)) ≤ opNorm Y :=
      (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (opNorm_nonneg Y))
    nlinarith [Real.sqrt_nonneg (qExpR τ H)]
  have hre : |qExpR τ Y| ≤ ‖qExp τ Y‖ := Complex.abs_re_le_norm (qExp τ Y)
  have hadd : qExp τ Y = qExp τ (H * (Y * (1 - H))) + qExp τ (((1 - H) * Y) * H) := by
    conv_lhs => rw [hdecomp]
    unfold qExp; rw [Matrix.mul_add, Matrix.trace_add]
  have htri : ‖qExp τ Y‖ ≤ ‖qExp τ (H * (Y * (1 - H)))‖ + ‖qExp τ (((1 - H) * Y) * H)‖ := by
    rw [hadd]; exact norm_add_le _ _
  linarith

lemma fejerForget_J_bond_drift (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) {x y : X l} (hxy : x ≠ y) (c : Fin 3) :
    |qExpR τ (fejerForget l w a M (J_bond l x y c) - J_bond l x y c)| ≤
      128 * (M : ℝ) ^ 2 * (max |w x| |w y|) ^ 2 * Real.sqrt (qExpR τ (h_bond l x y)) +
      64 * (M : ℝ) ^ 2 * max |w x| |w y| * |w x - w y| := by
  set W : ℝ := max |w x| |w y|
  have hW_nn : 0 ≤ W := le_trans (abs_nonneg _) (le_max_left _ _)
  have hwx : |w x| ≤ W := le_max_left _ _
  have hwy : |w y| ≤ W := le_max_right _ _
  let w' : X l → ℝ := Function.update w y (w x)
  have hw'_eq : w' x = w' y := by
    dsimp only [w']; rw [Function.update_self, Function.update_of_ne hxy]
  let J : Mat l := J_bond l x y c
  have hJ_supp : IsSupportedOn l {x, y} J := isSupportedOn_J_bond l hxy c
  have hJ_norm : opNorm J ≤ 1 / 2 := J_bond_opNorm_le l hxy c
  let T1 : Mat l := fejerForget l w a M J - fejerForget l w' a M J
  let T2 : Mat l := fejerForget l w' a M J - J
  have hsplit : fejerForget l w a M J - J = T1 + T2 := by
    dsimp only [T1, T2]; ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hq_split : qExpR τ (fejerForget l w a M J - J) = qExpR τ T1 + qExpR τ T2 := by
    rw [hsplit]; unfold qExpR; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hT1 : |qExpR τ T1| ≤ 64 * (M : ℝ) ^ 2 * W * |w x - w y| := by
    refine (abs_qExpR_le_opNorm hτ T1).trans ?_
    have hdiff := fejerForget_diff_opNorm_of_supp w w' a M hJ_supp
    refine hdiff.trans ?_
    have hterm : ∀ b b' : ({x, y} : Finset (X l)) → Bool,
        |fejerPhi M (∑ z : ({x, y} : Finset (X l)), w z.1 * (sVal (b z) - sVal (b' z))) -
         fejerPhi M (∑ z : ({x, y} : Finset (X l)), w' z.1 * (sVal (b z) - sVal (b' z)))| ≤
        8 * (M : ℝ) ^ 2 * W * |w x - w y| := fun b b' => by
      set t1 : ℝ := ∑ z : ({x, y} : Finset (X l)), w z.1 * (sVal (b z) - sVal (b' z))
      set t2 : ℝ := ∑ z : ({x, y} : Finset (X l)), w' z.1 * (sVal (b z) - sVal (b' z))
      refine (abs_fejerPhi_sub_fejerPhi_le M t1 t2).trans ?_
      have hs_le : ∀ z : ({x, y} : Finset (X l)), |sVal (b z) - sVal (b' z)| ≤ 2 := fun z => by
        cases b z <;> cases b' z <;> simp [sVal] <;> norm_num
      have ht1 : |t1| ≤ 4 * W := by
        dsimp only [t1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ z : ({x, y} : Finset (X l)), |w z.1 * (sVal (b z) - sVal (b' z))| ≤ 2 * W := fun z => by
          rw [abs_mul]
          have hwz : |w z.1| ≤ W := by
            rcases Finset.mem_insert.mp z.2 with hzx | hzy
            · rw [hzx]; exact hwx
            · rw [Finset.mem_singleton.mp hzy]; exact hwy
          nlinarith [hs_le z, abs_nonneg (w z.1)]
        refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hxy, nsmul_eq_mul]
        norm_num; linarith
      have ht2 : |t2| ≤ 4 * W := by
        dsimp only [t2]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ z : ({x, y} : Finset (X l)), |w' z.1 * (sVal (b z) - sVal (b' z))| ≤ 2 * W := fun z => by
          rw [abs_mul]
          have hwz : |w' z.1| ≤ W := by
            rcases Finset.mem_insert.mp z.2 with hzx | hzy
            · dsimp only [w']; rw [hzx, Function.update_of_ne hxy]; exact hwx
            · dsimp only [w']; rw [Finset.mem_singleton.mp hzy, Function.update_self]; exact hwx
          nlinarith [hs_le z, abs_nonneg (w' z.1)]
        refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hxy, nsmul_eq_mul]
        norm_num; linarith
      have hmax : max |t1| |t2| ≤ 4 * W := max_le ht1 ht2
      have hdt : |t1 - t2| ≤ 2 * |w x - w y| := by
        dsimp only [t1, t2]
        rw [← Finset.sum_sub_distrib]
        have hpair_sum : ∀ f : ({x, y} : Finset (X l)) → ℝ,
            ∑ z : ({x, y} : Finset (X l)), f z =
            f ⟨x, Finset.mem_insert_self x {y}⟩ + f ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩ := fun f => by
          have huniv : (Finset.univ : Finset ({x, y} : Finset (X l))) =
              {⟨x, Finset.mem_insert_self x {y}⟩, ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩} := by
            ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
            exact Finset.mem_insert.mp hz |>.imp id Finset.mem_singleton.mp
          rw [huniv, Finset.sum_pair]
          intro heq; exact hxy (congr_arg Subtype.val heq)
        rw [hpair_sum]
        dsimp only [w']
        rw [Function.update_of_ne hxy, Function.update_self, sub_self, zero_add,
          show w y * (sVal (b ⟨y, _⟩) - sVal (b' ⟨y, _⟩)) - w x * (sVal (b ⟨y, _⟩) - sVal (b' ⟨y, _⟩)) =
            -(w x - w y) * (sVal (b ⟨y, _⟩) - sVal (b' ⟨y, _⟩)) by ring,
          abs_mul, abs_neg]
        nlinarith [hs_le ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩, abs_nonneg (w x - w y)]
      have h1 : (M : ℝ) ^ 2 * max |t1| |t2| * |t1 - t2| ≤ (M : ℝ) ^ 2 * (4 * W) * (2 * |w x - w y|) := by
        have hm2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
        have h1a : (M : ℝ) ^ 2 * max |t1| |t2| ≤ (M : ℝ) ^ 2 * (4 * W) := mul_le_mul_of_nonneg_left hmax hm2
        have h1b : 0 ≤ (M : ℝ) ^ 2 * (4 * W) := by positivity
        nlinarith [abs_nonneg (t1 - t2), abs_nonneg (w x - w y), h1a, hdt]
      linarith
    have hsum : ∑ b : ({x, y} : Finset (X l)) → Bool, ∑ b' : ({x, y} : Finset (X l)) → Bool,
        |fejerPhi M (∑ z : ({x, y} : Finset (X l)), w z.1 * (sVal (b z) - sVal (b' z))) -
         fejerPhi M (∑ z : ({x, y} : Finset (X l)), w' z.1 * (sVal (b z) - sVal (b' z)))| ≤
        16 * (8 * (M : ℝ) ^ 2 * W * |w x - w y|) := by
      refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => hterm b b').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_bool, Finset.card_pair hxy]
      norm_num; linarith
    have hsum_nn : 0 ≤ ∑ b : ({x, y} : Finset (X l)) → Bool, ∑ b' : ({x, y} : Finset (X l)) → Bool,
        |fejerPhi M (∑ z : ({x, y} : Finset (X l)), w z.1 * (sVal (b z) - sVal (b' z))) -
         fejerPhi M (∑ z : ({x, y} : Finset (X l)), w' z.1 * (sVal (b z) - sVal (b' z)))| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith [hsum, hJ_norm, opNorm_nonneg J, hsum_nn]
  have hT2 : |qExpR τ T2| ≤ 128 * (M : ℝ) ^ 2 * W ^ 2 * Real.sqrt (qExpR τ (h_bond l x y)) := by
    have hodd : P_swap l x y * T2 * P_swap l x y = -T2 := by
      dsimp only [T2]
      rw [Matrix.mul_sub, Matrix.sub_mul, P_swap_conj_J_bond l hxy c]
      have hcomm_ff : P_swap l x y * fejerForget l w' a M J * P_swap l x y =
          fejerForget l w' a M (P_swap l x y * J * P_swap l x y) := by
        rw [fejerForget_eq_rot_avg, fejerForget_eq_rot_avg, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        refine congrArg (((fejerA M j ^ 2 : ℝ) : ℂ) • ·) ?_
        have hc1 := P_swap_comm_fejerU_of_eq l hw'_eq a (j : ℝ)
        have hc2 : (fejerU l w' a (j : ℝ))ᴴ * P_swap l x y = P_swap l x y * (fejerU l w' a (j : ℝ))ᴴ := by
          rw [fejerU_dag]; exact (P_swap_comm_fejerU_of_eq l hw'_eq a (-(j : ℝ))).symm
        calc P_swap l x y * (fejerU l w' a (j : ℝ) * J * (fejerU l w' a (j : ℝ))ᴴ) * P_swap l x y
            = (P_swap l x y * fejerU l w' a (j : ℝ)) * J * ((fejerU l w' a (j : ℝ))ᴴ * P_swap l x y) := by
                simp only [mul_assoc]
          _ = (fejerU l w' a (j : ℝ) * P_swap l x y) * J * (P_swap l x y * (fejerU l w' a (j : ℝ))ᴴ) := by
                rw [hc1, hc2]
          _ = fejerU l w' a (j : ℝ) * (P_swap l x y * J * P_swap l x y) * (fejerU l w' a (j : ℝ))ᴴ := by
                simp only [mul_assoc]
      rw [hcomm_ff, P_swap_conj_J_bond l hxy c, show -J = (-1 : ℂ) • J by simp,
        fejerForget_smul]
      ext η ζ; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hbd := abs_qExpR_le_two_opNorm_sqrt_h_bond l hτ hodd
    have hT2_op : opNorm T2 ≤ 64 * (M : ℝ) ^ 2 * W ^ 2 := by
      have h1 := fejerForget_drift_supp w' a M hJ_supp
      rw [Finset.card_pair hxy, Finset.sum_pair hxy] at h1
      dsimp only [w'] at h1
      rw [Function.update_of_ne hxy, Function.update_self] at h1
      have hsq : (|w x| + |w x|) ^ 2 ≤ (2 * W) ^ 2 := by nlinarith [abs_nonneg (w x)]
      have h2 : 2 * (4 : ℝ) ^ 2 * (M : ℝ) ^ 2 * (|w x| + |w x|) ^ 2 * opNorm J ≤
          2 * 16 * (M : ℝ) ^ 2 * (4 * W ^ 2) * (1 / 2) := by
        have hm2 : 0 ≤ 2 * (4 : ℝ) ^ 2 * (M : ℝ) ^ 2 := by positivity
        have hstep1 : 2 * (4 : ℝ) ^ 2 * (M : ℝ) ^ 2 * (|w x| + |w x|) ^ 2 ≤
            2 * 16 * (M : ℝ) ^ 2 * (4 * W ^ 2) := by
          have : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
          norm_num at hm2 ⊢
          nlinarith [sq_nonneg (M : ℝ)]
        have hstep2 : 0 ≤ 2 * 16 * (M : ℝ) ^ 2 * (4 * W ^ 2) := by positivity
        nlinarith [hstep1, hJ_norm, opNorm_nonneg J, sq_nonneg (|w x| + |w x|)]
      linarith
    nlinarith [hbd, hT2_op, Real.sqrt_nonneg (qExpR τ (h_bond l x y))]
  have htri : |qExpR τ (fejerForget l w a M J - J)| ≤ |qExpR τ T1| + |qExpR τ T2| := by
    rw [hq_split]; exact abs_add_le _ _
  linarith


end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
